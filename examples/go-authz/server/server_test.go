package server_test

import (
	"context"
	"encoding/json"
	"errors"
	"io"
	"log/slog"
	"net"
	"net/http"
	"strings"
	"testing"
	"time"

	"cloud.google.com/go/longrunning/autogen/longrunningpb"
	"github.com/grpc-ecosystem/grpc-gateway/v2/runtime"
	"google.golang.org/genproto/googleapis/rpc/errdetails"
	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/health/grpc_health_v1"
	"google.golang.org/grpc/metadata"
	reflectionpb "google.golang.org/grpc/reflection/grpc_reflection_v1"
	"google.golang.org/grpc/status"

	"example.com/authz/authn"
	"example.com/authz/gate"
	"example.com/authz/internal/testapi"
	"example.com/authz/server"
)

// named takes the token, or else the cookie, for the name of the caller. If
// there is neither, it is a visitor.
type named struct{}

func (named) Authenticate(_ context.Context, credentials authn.Credentials) (testapi.Facts, bool, error) {
	facts := testapi.Facts{Subject: credentials.Token + credentials.Cookie, Expiry: time.Now().Add(time.Hour)}
	switch facts.Subject {
	case "broken":
		panic("a token that nobody has thought of")
	case "":
		facts.Subject = "visitor"
	case "stranger":
		return facts, true, authn.ErrRefused
	}
	return facts, true, nil
}

func configure(t *testing.T) server.Config[testapi.Facts] {
	t.Helper()
	api := testapi.Interpretation(t)
	chain := authn.Chain[testapi.Facts]{named{}}
	return server.Config[testapi.Facts]{
		API: api, Native: chain, Web: chain, Logger: slog.New(slog.DiscardHandler), Grace: 5 * time.Second,
		Register: func(to grpc.ServiceRegistrar) { server.RegisterOperations(to, &testapi.Operations{}) },
		Route: func(_ context.Context, mux *runtime.ServeMux, conn grpc.ClientConnInterface) error {
			return server.RouteOperations(mux, conn, "/v1")
		},
		Open: map[string]http.Handler{"/v1/manifest.json": server.Manifest(api)},
	}
}

// running is a server on real ports.
type running struct {
	*testing.T
	server *server.Server[testapi.Facts]
	conn   *grpc.ClientConn
	url    string
}

func start(t *testing.T, config server.Config[testapi.Facts]) *running {
	t.Helper()
	s, err := server.New(config)
	if err != nil {
		t.Fatal(err)
	}
	native, web := listen(t, "127.0.0.1:0"), listen(t, "127.0.0.1:0")
	ctx, stop := context.WithCancel(context.Background())
	done := make(chan error, 1)
	go func() { done <- s.Serve(ctx, native, web) }()
	conn, err := grpc.NewClient(native.Addr().String(), grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		conn.Close()
		stop()
		if err := <-done; err != nil {
			t.Error("serve:", err)
		}
	})
	return &running{t, s, conn, "http://" + web.Addr().String()}
}

func listen(t *testing.T, address string) net.Listener {
	t.Helper()
	listener, err := net.Listen("tcp", address)
	if err != nil {
		t.Fatal(err)
	}
	return listener
}

func (r *running) deploy(owners ...string) {
	r.Helper()
	err := r.server.Deploy(gate.Deployment[testapi.Facts]{Engine: testapi.Engine(r, testapi.Interpretation(r), 1, owners...), Caller: testapi.Caller})
	if err != nil {
		r.Fatal(err)
	}
}

// answer is an HTTP response, and its error in the form of AIP-193.
type answer struct {
	http.Header
	Error struct {
		Status  codes.Code
		Message string
		Details []struct{ Reason, Domain string }
		Code    int
	}
	Name   string
	status int
}

// request sends a path as it is written here. A header can be "Host".
func (r *running) request(method, path, body string, headers ...string) answer {
	r.Helper()
	request, err := http.NewRequestWithContext(r.Context(), method, r.url, strings.NewReader(body))
	if err != nil {
		r.Fatal(err)
	}
	request.URL.Opaque = path
	for i := 0; i < len(headers); i += 2 {
		if headers[i] == "Host" {
			request.Host = headers[i+1]
		}
		request.Header.Add(headers[i], headers[i+1])
	}
	response, err := (&http.Transport{DisableKeepAlives: true}).RoundTrip(request)
	if err != nil {
		r.Fatal(err)
	}
	defer response.Body.Close()
	data, err := io.ReadAll(response.Body)
	if err != nil {
		r.Fatal(err)
	}
	got := answer{Header: response.Header, status: response.StatusCode}
	if err := json.Unmarshal(data, &got); err != nil {
		r.Fatalf("%s: %v", data, err)
	}
	if e := got.Error; got.status != http.StatusOK && (e.Code != got.status || len(e.Details) != 1 || e.Details[0].Domain != testapi.API || e.Details[0].Reason == "") {
		r.Errorf("%s %s: %s is no error as in AIP-193", method, path, data)
	}
	return got
}

const one = "/v1/operations/1"

func TestBothPorts(t *testing.T) {
	r := start(t, configure(t))
	client, health := longrunningpb.NewOperationsClient(r.conn), grpc_health_v1.NewHealthClient(r.conn)
	get := func(caller string) (string, codes.Code) {
		ctx := metadata.AppendToOutgoingContext(t.Context(), "authorization", "Bearer "+caller)
		operation, err := client.GetOperation(ctx, &longrunningpb.GetOperationRequest{Name: "operations/1"})
		for _, detail := range status.Convert(err).Details() {
			if info, ok := detail.(*errdetails.ErrorInfo); !ok || info.GetDomain() != testapi.API {
				t.Errorf("%s: got the detail %v", caller, detail)
			}
		}
		return operation.GetName(), status.Code(err)
	}
	expect := func(caller string, want codes.Code) {
		t.Helper()
		name, code := get(caller)
		over := r.request("GET", one, "", "Authorization", "Bearer "+caller)
		if code != want || over.Error.Status != want || name != over.Name || (name == "operations/1") != (want == codes.OK) {
			t.Errorf("%s: got %q and %v by gRPC, %q and %v by HTTP, want %v", caller, name, code, over.Name, over.Error.Status, want)
		}
	}
	ready := func(want grpc_health_v1.HealthCheckResponse_ServingStatus) {
		t.Helper()
		if got, err := health.Check(t.Context(), &grpc_health_v1.HealthCheckRequest{}); err != nil || got.GetStatus() != want {
			t.Errorf("health: got %v and %v, want %v", got, err, want)
		}
	}
	ready(grpc_health_v1.HealthCheckResponse_NOT_SERVING)
	expect("ada", codes.Unavailable)
	r.deploy("ada")
	ready(grpc_health_v1.HealthCheckResponse_SERVING)
	expect("ada", codes.OK)
	expect("ben", codes.PermissionDenied)
	expect("stranger", codes.Unauthenticated)
	expect("broken", codes.Internal)
	r.deploy("ben")
	expect("ada", codes.PermissionDenied)
}

// Nothing can be read in two ways, and nothing that was sent is passed over.
func TestStrictRequests(t *testing.T) {
	r := start(t, configure(t))
	r.deploy("ada", "visitor")
	ada := []string{"Authorization", "Bearer ada"}
	for about, c := range map[string]struct {
		method, path, body string
		headers            []string
		want               codes.Code
	}{
		"as it should be":          {"GET", one, "", ada, codes.OK},
		"a cancellation":           {"POST", one + ":cancel", "", ada, codes.Unimplemented},
		"an escaped letter":        {"GET", "/v1/operations/%31", "", ada, codes.OK},
		"an escaped slash":         {"GET", "/v1/operations%2F1", "", ada, codes.InvalidArgument},
		"an escaped backslash":     {"GET", "/v1/operations/%5c", "", ada, codes.InvalidArgument},
		"two slashes":              {"GET", "/v1//operations/1", "", ada, codes.InvalidArgument},
		"a step up":                {"GET", "/v1/other/../operations/1", "", ada, codes.InvalidArgument},
		"an escaped step up":       {"GET", "/v1/other/%2e%2E/operations/1", "", ada, codes.InvalidArgument},
		"bytes that are no text":   {"GET", "/v1/operations/%ff", "", ada, codes.InvalidArgument},
		"nothing of the kind":      {"GET", "/v1/other", "", ada, codes.PermissionDenied},
		"another verb":             {"PUT", one, "", ada, codes.PermissionDenied},
		"a verb in a header":       {"POST", one, "", append([]string{"X-HTTP-Method-Override", "GET"}, ada...), codes.PermissionDenied},
		"two callers":              {"GET", one, "", append([]string{"Authorization", "Bearer ben"}, ada...), codes.Unauthenticated},
		"another scheme":           {"GET", one, "", []string{"Authorization", "Basic ada"}, codes.Unauthenticated},
		"a cookie":                 {"GET", one, "", []string{"Cookie", server.SessionCookie + "=ada"}, codes.OK},
		"two cookies":              {"GET", one, "", []string{"Cookie", server.SessionCookie + "=ada; " + server.SessionCookie + "=ada"}, codes.Unauthenticated},
		"a cookie without a name":  {"GET", one, "", []string{"Cookie", server.SessionCookie}, codes.Unauthenticated},
		"a cookie without a token": {"GET", one, "", []string{"Cookie", server.SessionCookie + "="}, codes.Unauthenticated},
		"a cookie with any byte":   {"GET", one, "", []string{"Cookie", server.SessionCookie + "=\xe9"}, codes.Unauthenticated},
		"another with any byte":    {"GET", one, "", []string{"Cookie", "theme=\xe9; " + server.SessionCookie + "=ada"}, codes.OK},
		"a header beats it":        {"GET", one, "", []string{"Authorization", "Bearer ben", "Cookie", server.SessionCookie + "=ada"}, codes.PermissionDenied},
		"for another site":         {"POST", one + ":cancel", "", []string{"Cookie", server.SessionCookie + "=ada", "Sec-Fetch-Site", "cross-site"}, codes.PermissionDenied},
		"from an older browser":    {"POST", one + ":cancel", "", []string{"Cookie", server.SessionCookie + "=ada", "Origin", "https://other.example"}, codes.PermissionDenied},
	} {
		got := r.request(c.method, c.path, c.body, c.headers...)
		if got.Error.Status != c.want || (got.status == http.StatusOK) != (c.want == codes.OK) {
			t.Errorf("%s: got %d and %v, want %v", about, got.status, got.Error.Status, c.want)
		}
		if got.Get("Cache-Control") != "no-store" || got.Get("X-Content-Type-Options") != "nosniff" {
			t.Errorf("%s: got the headers %v", about, got.Header)
		}
	}
}

// Whoever can reach a local server is its operator. A page of another site that
// has given its own name this address cannot use that.
func TestLocalServers(t *testing.T) {
	config := configure(t)
	config.IsLocal = true
	r := start(t, config)
	r.deploy("visitor")
	for host, want := range map[string]codes.Code{
		"localhost:8080": codes.OK, "localhost": codes.OK, "127.0.0.1:1": codes.OK, "[::1]:8080": codes.OK, "[::1]": codes.OK,
		"rebound.example:8080": codes.PermissionDenied, "localhost.example": codes.PermissionDenied, "192.0.2.1": codes.PermissionDenied,
	} {
		if got := r.request("GET", one, "", "Host", host); got.Error.Status != want {
			t.Errorf("%s: got %v, want %v", host, got.Error.Status, want)
		}
	}
	for about, c := range map[string]struct {
		headers []string
		want    codes.Code
	}{
		"for another site":          {[]string{"Host", "localhost:1", "Sec-Fetch-Site", "cross-site"}, codes.PermissionDenied},
		"for another port":          {[]string{"Host", "localhost:1", "Sec-Fetch-Site", "same-site", "Origin", "http://localhost:2"}, codes.PermissionDenied},
		"from an older browser":     {[]string{"Host", "localhost:1", "Origin", "https://other.example"}, codes.PermissionDenied},
		"from a page of its own":    {[]string{"Host", "localhost:1", "Sec-Fetch-Site", "same-origin", "Origin", "http://localhost:1"}, codes.OK},
		"from the bar of a browser": {[]string{"Host", "localhost:1", "Sec-Fetch-Site", "none"}, codes.OK},
	} {
		if got := r.request("GET", one, "", c.headers...); got.Error.Status != c.want {
			t.Errorf("%s: got %v, want %v", about, got.Error.Status, c.want)
		}
	}

	exposed, err := server.New(config)
	if err != nil {
		t.Fatal(err)
	}
	if err := exposed.Serve(t.Context(), listen(t, "127.0.0.1:0"), listen(t, "0.0.0.0:0")); err == nil || !strings.Contains(err.Error(), "local server") {
		t.Errorf("it listens to everybody: %v", err)
	}
}

// What is served and what is declared have to be the same.
func TestRosters(t *testing.T) {
	for about, change := range map[string]func(*server.Config[testapi.Facts]){
		"nothing registered": func(c *server.Config[testapi.Facts]) { c.Register = func(grpc.ServiceRegistrar) {} },
		"an extra service": func(c *server.Config[testapi.Facts]) {
			register := c.Register
			c.Register = func(to grpc.ServiceRegistrar) {
				register(to)
				to.RegisterService(&grpc.ServiceDesc{ServiceName: "other.v1.Other", HandlerType: (*any)(nil), Methods: []grpc.MethodDesc{{MethodName: "Do"}}}, struct{}{})
			}
		},
		"one port only": func(c *server.Config[testapi.Facts]) {
			register := c.Register
			native := true // It is the first.
			c.Register = func(to grpc.ServiceRegistrar) {
				if native {
					register(to)
				}
				native = false
			}
		},
		"no logger": func(c *server.Config[testapi.Facts]) { c.Logger = nil },
	} {
		config := configure(t)
		change(&config)
		if _, err := server.New(config); err == nil {
			t.Error(about, "was accepted")
		}
	}
}

// Documents are for everybody, and only those.
func TestDocuments(t *testing.T) {
	config := configure(t)
	r := start(t, config)
	got := r.request("GET", "/v1/manifest.json", "")
	if got.status != http.StatusOK || got.Get("ETag") != config.API.ETag {
		t.Errorf("got %d and the ETag %s, want %s", got.status, got.Get("ETag"), config.API.ETag)
	}
	if got := r.request("GET", "/v1/manifest.json/more", ""); got.Error.Status != codes.Unavailable {
		t.Errorf("beside it: got %v", got.Error.Status)
	}
}

// A server ends once, when it is told to, and as soon as it can.
func TestEnding(t *testing.T) {
	for about, grace := range map[string]time.Duration{"some time": 5 * time.Second, "none given": 0, "hardly any": time.Nanosecond} {
		config := configure(t)
		config.Grace = grace
		for range 20 {
			unused, err := server.New(config)
			if err != nil {
				t.Fatal(err)
			}
			if err := errors.Join(unused.Close(), unused.Close()); err != nil {
				t.Fatalf("%s: a server that never served: %v", about, err)
			}
		}
		r := start(t, config)
		r.deploy("ada")
		// Anybody can open these and leave them open.
		health, err := grpc_health_v1.NewHealthClient(r.conn).Watch(t.Context(), &grpc_health_v1.HealthCheckRequest{})
		if err != nil {
			t.Fatal(err)
		}
		services, err := reflectionpb.NewServerReflectionClient(r.conn).ServerReflectionInfo(t.Context())
		if err != nil {
			t.Fatal(err)
		}
		if _, err := health.Recv(); err != nil {
			t.Fatal(err)
		}
		if err := services.Send(&reflectionpb.ServerReflectionRequest{MessageRequest: &reflectionpb.ServerReflectionRequest_ListServices{}}); err != nil {
			t.Fatal(err)
		}
		if _, err := services.Recv(); err != nil {
			t.Fatal(err)
		}
		began := time.Now()
		if err := r.server.Close(); err != nil {
			t.Errorf("%s: %v", about, err)
		}
		if took := time.Since(began); took > 2*time.Second {
			t.Errorf("%s: it took %v", about, took)
		}
	}
}

// A handler that does not come to an end is cut off, and that is no failure.
func TestCuttingOff(t *testing.T) {
	config := configure(t)
	config.Grace = 50 * time.Millisecond
	reached := make(chan struct{}, 2)
	config.Register = func(to grpc.ServiceRegistrar) {
		server.RegisterOperations(to, &testapi.Operations{Serve: func(ctx context.Context) error {
			reached <- struct{}{}
			<-ctx.Done()
			return ctx.Err()
		}})
	}
	r := start(t, config)
	r.deploy("ada")
	ctx := metadata.AppendToOutgoingContext(t.Context(), "authorization", "Bearer ada")
	done := make(chan struct{}, 2)
	go func() {
		longrunningpb.NewOperationsClient(r.conn).GetOperation(ctx, &longrunningpb.GetOperationRequest{Name: "operations/1"})
		done <- struct{}{}
	}()
	go func() {
		request, _ := http.NewRequestWithContext(t.Context(), http.MethodGet, r.url+one, nil)
		request.Header.Set("Authorization", "Bearer ada")
		if response, err := http.DefaultClient.Do(request); err == nil {
			response.Body.Close()
		}
		done <- struct{}{}
	}()
	<-reached
	<-reached
	if err := r.server.Close(); err != nil {
		t.Error(err)
	}
	<-done
	<-done
}

// Without a time of grace there is the usual one, and a call can end in it.
func TestUsualGrace(t *testing.T) {
	config := configure(t)
	config.Grace = 0
	reached, stopping := make(chan struct{}), make(chan struct{})
	config.Register = func(to grpc.ServiceRegistrar) {
		server.RegisterOperations(to, &testapi.Operations{Serve: func(ctx context.Context) error {
			close(reached)
			<-stopping
			time.Sleep(50 * time.Millisecond)
			return ctx.Err()
		}})
	}
	r := start(t, config)
	r.deploy("ada")
	done := make(chan error, 1)
	go func() {
		ctx := metadata.AppendToOutgoingContext(t.Context(), "authorization", "Bearer ada")
		_, err := longrunningpb.NewOperationsClient(r.conn).GetOperation(ctx, &longrunningpb.GetOperationRequest{Name: "operations/1"})
		done <- err
	}()
	<-reached
	close(stopping)
	if err := errors.Join(r.server.Close(), <-done); err != nil {
		t.Error(err)
	}
}

// A server that was closed before it took calls ends as any other.
func TestServingAfterTheEnd(t *testing.T) {
	for range 20 {
		s, err := server.New(configure(t))
		if err != nil {
			t.Fatal(err)
		}
		err = errors.Join(s.Close(), s.Serve(t.Context(), listen(t, "127.0.0.1:0"), listen(t, "127.0.0.1:0")))
		if err != nil {
			t.Fatal(err)
		}
	}
}

// A path that the guard refuses would be one that nobody ever reaches.
func TestOpenPaths(t *testing.T) {
	for path, isFine := range map[string]bool{"/": false, "/app/": false, "app": false, "/a//b": false, "/app/index.html": true, "/app/a%20b": false, "/app/a b": true, "/app?a": false} {
		config := configure(t)
		config.Open[path] = http.NotFoundHandler()
		s, err := server.New(config)
		if (err == nil) != isFine {
			t.Errorf("%q: got %v", path, err)
		}
		if err == nil {
			s.Close()
		}
	}
}
