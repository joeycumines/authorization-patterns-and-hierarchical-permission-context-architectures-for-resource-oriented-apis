// Package server serves an API on two ports: gRPC for programs, and JSON over
// HTTP for browsers and everybody else. Both lead to the same handlers through
// the same gate, and a caller gets the same answer on either.
package server

import (
	"cmp"
	"context"
	"errors"
	"fmt"
	"log/slog"
	"maps"
	"net"
	"net/http"
	"reflect"
	"slices"
	"strings"
	"sync"
	"time"

	"github.com/grpc-ecosystem/grpc-gateway/v2/runtime"
	"github.com/joeycumines/go-eventloop"
	"github.com/joeycumines/go-inprocgrpc"
	"google.golang.org/grpc"
	"google.golang.org/grpc/health"
	"google.golang.org/grpc/health/grpc_health_v1"
	"google.golang.org/grpc/keepalive"
	"google.golang.org/grpc/reflection"
	"google.golang.org/protobuf/reflect/protoreflect"
	"google.golang.org/protobuf/reflect/protoregistry"

	"example.com/authz"
	"example.com/authz/authn"
	"example.com/authz/authzv1"
	"example.com/authz/gate"
)

// MaxBody is the most that a request can bring.
const MaxBody = 4 << 20

// Config is what a server has to know of an API. F is the type of the facts
// that its authenticators return.
type Config[F any] struct {
	// API is what the descriptors declare. An RPC that they declare and nobody
	// registers, or the other way around, is an error.
	API *authz.Interpretation
	// Register registers every service of the API. Health checks, reflection
	// and the permission contexts are there without it.
	Register func(to grpc.ServiceRegistrar)
	// Route registers the handlers that grpc-gateway has generated for clients.
	Route func(ctx context.Context, mux *runtime.ServeMux, conn grpc.ClientConnInterface) error
	// Open has what anybody can get by HTTP without credentials, by its path as it
	// reads once decoded. No path ends in a slash.
	Open   map[string]http.Handler
	Logger *slog.Logger
	// Native and Web know the callers of the two ports.
	Native, Web authn.Chain[F]
	// Grace is how long calls may take to end once the server has to stop. Zero
	// stands for ten seconds. Streams end at once, but for one whose client does
	// not take what it was sent.
	Grace time.Duration
	// IsLocal is for a server that lets whoever brings no credentials do
	// something. It then takes calls from its own computer only, and none that a
	// browser sends for the page of another site, also under a name that leads
	// here (DNS rebinding).
	IsLocal bool
}

// Server is an API, ready to be served.
type Server[F any] struct {
	gate    *gate.Gate[F]
	health  *health.Server
	native  *grpc.Server
	web     *http.Server
	loop    *eventloop.Loop
	channel *inprocgrpc.Channel
	stopped chan error
	close   func() error
	config  Config[F]
}

// New prepares a server. It refuses every call until [Server.Deploy] has said
// what decides them. [Server.Serve] or [Server.Close] has to follow.
func New[F any](config Config[F]) (*Server[F], error) {
	if config.API == nil || config.Register == nil || config.Route == nil || config.Logger == nil {
		return nil, errors.New("a server needs an API, its services, its routes and a logger")
	}
	for path := range config.Open {
		if strings.ContainsAny(path, "%?#") || !hasOneReading(path) {
			return nil, fmt.Errorf("nobody can ask for the open path %q", path)
		}
	}
	if config.Grace == 0 {
		config.Grace = 10 * time.Second
	}
	loop, err := eventloop.New()
	if err != nil {
		return nil, err
	}
	s := &Server[F]{config: config, health: health.NewServer(), loop: loop, stopped: make(chan error, 1)}
	s.close = sync.OnceValue(s.end)
	s.gate = gate.New[F](config.API, config.Logger,
		grpc_health_v1.Health_ServiceDesc.ServiceName, "grpc.reflection.v1.ServerReflection", "grpc.reflection.v1alpha.ServerReflection")
	s.health.Shutdown()
	s.native = grpc.NewServer(append(s.gate.Native(config.Native),
		grpc.MaxRecvMsgSize(MaxBody),
		grpc.KeepaliveParams(keepalive.ServerParameters{MaxConnectionIdle: 5 * time.Minute}),
	)...)
	s.channel = newChannel(s.gate, loop)
	for _, to := range []grpc.ServiceRegistrar{s.gate.Registrar(s.native), s.channel} {
		config.Register(to)
		authzv1.RegisterPermissionContextServiceServer(to, gate.PermissionContexts())
	}
	grpc_health_v1.RegisterHealthServer(s.native, s.health)
	reflection.Register(s.native)
	if err := s.checkRoster(); err != nil {
		return nil, errors.Join(err, loop.Close())
	}
	router, err := s.router()
	if err != nil {
		return nil, errors.Join(err, loop.Close())
	}
	s.web = &http.Server{
		Handler: s.guard(open(config.Open, s.protect(router))), MaxHeaderBytes: 64 << 10,
		ReadHeaderTimeout: 10 * time.Second, ReadTimeout: time.Minute, IdleTimeout: 2 * time.Minute,
		ErrorLog: slog.NewLogLogger(config.Logger.Handler(), slog.LevelWarn),
	}
	go func() { s.stopped <- loop.Run(context.Background()) }()
	return s, nil
}

// open serves some paths to everybody, and the rest by the next handler.
func open(paths map[string]http.Handler, next http.Handler) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if handler := paths[r.URL.Path]; handler != nil {
			handler.ServeHTTP(w, r)
			return
		}
		next.ServeHTTP(w, r)
	})
}

// checkRoster compares what is registered with what is declared. An RPC that
// one port has and the other lacks would be a different API there.
func (s *Server[F]) checkRoster() error {
	served, native := inOrder(s.channel.GetServiceInfo()), inOrder(s.native.GetServiceInfo())
	var errs []error
	for name, info := range served {
		if !reflect.DeepEqual(info, native[name]) {
			errs = append(errs, fmt.Errorf("%s is not the same on both ports", name))
		}
	}
	for name := range native {
		if _, both := served[name]; !both && !s.gate.IsPublic("/"+name+"/") {
			errs = append(errs, fmt.Errorf("%s is on the gRPC port only", name))
		}
	}
	registered := map[string]bool{}
	for name, info := range served {
		for _, method := range info.Methods {
			registered[name+"/"+method.Name] = true
		}
	}
	// It answers each caller about itself, which no API has to declare.
	delete(registered, authzv1.PermissionContextService_ServiceDesc.ServiceName+"/QueryPermissionContexts")
	for _, method := range s.config.API.Methods {
		if !registered[method.RPC] {
			errs = append(errs, fmt.Errorf("%s is declared and not served", method.RPC))
		}
		delete(registered, method.RPC)
	}
	for _, rpc := range slices.Sorted(maps.Keys(registered)) {
		errs = append(errs, fmt.Errorf("%s is served and not declared", rpc))
	}
	return errors.Join(errs...)
}

func inOrder(services map[string]grpc.ServiceInfo) map[string]grpc.ServiceInfo {
	for _, info := range services {
		slices.SortFunc(info.Methods, func(a, b grpc.MethodInfo) int { return cmp.Compare(a.Name, b.Name) })
	}
	return services
}

func (s *Server[F]) router() (*runtime.ServeMux, error) {
	var services []protoreflect.ServiceDescriptor
	for name := range s.channel.GetServiceInfo() {
		found, err := protoregistry.GlobalFiles.FindDescriptorByName(protoreflect.FullName(name))
		if err != nil {
			return nil, fmt.Errorf("%s: %w", name, err)
		}
		services = append(services, found.(protoreflect.ServiceDescriptor))
	}
	mux := s.mux(services)
	ctx := context.Background()
	return mux, errors.Join(
		authzv1.RegisterPermissionContextServiceHandlerClient(ctx, mux, authzv1.NewPermissionContextServiceClient(s.channel)),
		s.config.Route(ctx, mux, s.channel),
	)
}

// Deploy puts a revision into force, for all calls that begin after it and for
// every stream that is open.
func (s *Server[F]) Deploy(deployment gate.Deployment[F]) error {
	if err := s.gate.Deploy(deployment); err != nil {
		return err
	}
	s.health.Resume()
	return nil
}

// Serve takes calls on both ports until the context ends, the server is closed
// or one port fails.
// Calls that have begun may end within the time of grace.
func (s *Server[F]) Serve(ctx context.Context, native, web net.Listener) error {
	for _, listener := range []net.Listener{native, web} {
		if address := listener.Addr(); s.config.IsLocal && !isLocal(address.String()) {
			err := fmt.Errorf("a local server cannot listen at %s", address)
			return errors.Join(err, native.Close(), web.Close(), s.Close())
		}
	}
	failed := make(chan error, 2)
	go func() { failed <- s.native.Serve(native) }()
	go func() { failed <- s.web.Serve(web) }()
	var err error
	select {
	case err = <-failed:
		// Somebody else has closed the server, maybe before it took any call.
		if errors.Is(err, http.ErrServerClosed) || errors.Is(err, grpc.ErrServerStopped) {
			err = nil
		}
	case <-ctx.Done():
	}
	return errors.Join(err, s.Close())
}

// isLocal reports whether a host, with or without a port, is this computer.
func isLocal(address string) bool {
	host, _, err := net.SplitHostPort(address)
	if err != nil {
		host = strings.Trim(address, "[]")
	}
	return host == "localhost" || net.ParseIP(host).IsLoopback()
}

// Close ends the server and all of its calls. Another one returns the same.
func (s *Server[F]) Close() error { return s.close() }

func (s *Server[F]) end() error {
	s.health.Shutdown()
	s.gate.Stop()
	ctx, cancel := context.WithTimeout(context.Background(), s.config.Grace)
	defer cancel()
	graceful := make(chan struct{})
	go func() {
		s.native.GracefulStop()
		close(graceful)
	}()
	var errs []error
	if err := s.web.Shutdown(ctx); errors.Is(err, context.DeadlineExceeded) {
		// A client that does not let go is no failure of the server.
		s.config.Logger.Warn("calls by HTTP were cut off")
		errs = append(errs, s.web.Close())
	} else {
		errs = append(errs, err)
	}
	select {
	case <-graceful:
	case <-ctx.Done():
		s.config.Logger.Warn("calls by gRPC were cut off")
		s.native.Stop()
	}
	// The loop has none of its own work left, whatever time there was for calls.
	ctx, cancel = context.WithTimeout(context.Background(), 10*time.Second)
	defer cancel()
	for _, err := range []error{s.loop.Shutdown(ctx), <-s.stopped} {
		// If it had not begun yet, it never does.
		if !errors.Is(err, eventloop.ErrLoopTerminated) {
			errs = append(errs, err)
		}
	}
	return errors.Join(errs...)
}
