package app

import (
	"context"
	"crypto/ed25519"
	"encoding/json"
	"io"
	"log/slog"
	"net"
	"net/http"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/golang-jwt/jwt/v5"
	"google.golang.org/genproto/googleapis/rpc/errdetails"
	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/metadata"
	"google.golang.org/grpc/status"

	"example.com/authz/authn"
	"example.com/library/internal/access"
	"example.com/library/internal/credentials"
	"example.com/library/internal/library"
)

const (
	issuer   = "https://issuer.example"
	audience = "https://library.example"
)

// running is a server on real ports, with the demo library.
type running struct {
	*Server
	*testing.T
	url    string
	conn   *grpc.ClientConn
	stop   context.CancelFunc
	config Config
	// provider is where callers sign in, and where their facts change.
	provider *credentials.Directory
	signer   ed25519.PrivateKey
}

// people is the part of the shared table that says who can sign in, and what
// the library gives to teams.
type people struct {
	Bindings json.RawMessage
	SignIns  map[string]json.RawMessage
}

func readPeople(t *testing.T) people {
	t.Helper()
	data, err := os.ReadFile("../../../../tests/fixtures/library.mapping.json")
	if err != nil {
		t.Fatal(err)
	}
	var p people
	if err := json.Unmarshal(data, &p); err != nil {
		t.Fatal(err)
	}
	return p
}

// start runs a server with everybody signed in and the bindings in force.
func start(t *testing.T) *running {
	t.Helper()
	r := prepare(t)
	r.publish(string(readPeople(t).Bindings))
	return r
}

// prepare runs a server that has no bindings yet.
func prepare(t *testing.T, changes ...func(*Config)) *running {
	t.Helper()
	db, err := library.Open(t.Context(), filepath.Join(t.TempDir(), "library.db"))
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { db.Close() })
	if err := library.Fill(t.Context(), db, library.Demo()); err != nil {
		t.Fatal(err)
	}
	public, private, err := ed25519.GenerateKey(nil)
	if err != nil {
		t.Fatal(err)
	}
	provider := &credentials.Directory{}
	config := Config{
		DB: db, Logger: slog.New(slog.NewTextHandler(t.Output(), nil)), Provider: provider, Former: provider,
		Delegated: &credentials.Delegated{Key: public, Issuer: issuer, Audience: audience},
		Machines:  &credentials.Machines{},
	}
	config.Machines.Set(map[string]string{authn.Digest("machine-north"): "north"})
	for _, change := range changes {
		change(&config)
	}
	r := serve(t, config)
	r.provider, r.signer = provider, private
	for token, facts := range readPeople(t).SignIns {
		r.signIn(token, string(facts))
	}
	return r
}

// serve runs a server on ports of its own.
func serve(t *testing.T, config Config) *running {
	t.Helper()
	s, err := New(config)
	if err != nil {
		t.Fatal(err)
	}
	native, web := listen(t), listen(t)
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
	return &running{Server: s, T: t, config: config, conn: conn, stop: stop, url: "http://" + web.Addr().String()}
}

func listen(t *testing.T) net.Listener {
	t.Helper()
	listener, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	return listener
}

// signIn has a token stand for other facts from now on.
func (r *running) signIn(token, facts string) {
	r.Helper()
	known, err := access.ReadFacts([]byte(facts), time.Now().Add(time.Hour))
	if err != nil {
		r.Fatal(err)
	}
	r.provider.SignIn(token, known)
}

func (r *running) publish(bindings string) {
	r.Helper()
	if err := r.Publish(r.Context(), []byte(bindings)); err != nil {
		r.Fatal(err)
	}
}

// as returns the context of a gRPC call by somebody who has signed in.
func (r *running) as(name string) context.Context { return withToken(r.Context(), "session-"+name) }

func withToken(ctx context.Context, token string) context.Context {
	return metadata.AppendToOutgoingContext(ctx, "authorization", "Bearer "+token)
}

// delegated signs a token for an agent of ada, who manages a branch.
func (r *running) delegated(change func(jwt.MapClaims)) string {
	r.Helper()
	claims := adaAgrees()
	if change != nil {
		change(claims)
	}
	token, err := jwt.NewWithClaims(jwt.SigningMethodEdDSA, claims).SignedString(r.signer)
	if err != nil {
		r.Fatal(err)
	}
	return token
}

func adaAgrees() jwt.MapClaims {
	return jwt.MapClaims{
		"iss": issuer, "aud": audience, "exp": time.Now().Add(time.Hour).Unix(), "jti": "1", "sub": "ada",
		"act": map[string]string{"sub": "helper"}, "scope": "books.read", "amr": []string{"pwd", "mfa"},
		"memberships": []any{map[string]string{"branch": "north", "role": "manager", "plan": "full"}},
	}
}

// answer is what an HTTP client gets.
type answer struct {
	header http.Header
	body   string
	status int
}

func (r *running) http(method, path, token, body string, headers ...string) answer {
	r.Helper()
	request, err := http.NewRequestWithContext(r.Context(), method, r.url, strings.NewReader(body))
	if err != nil {
		r.Fatal(err)
	}
	// As it is written here, without any cleaning.
	request.URL.Opaque = path
	if token != "" {
		request.Header.Set("Authorization", "Bearer "+token)
	}
	for i := 0; i < len(headers); i += 2 {
		request.Header.Set(headers[i], headers[i+1])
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
	return answer{response.Header, string(data), response.StatusCode}
}

// failure is the part of an error that callers can depend on.
type failure struct {
	Code       codes.Code
	Message    string
	Reason     string
	Domain     string
	Permission string
	Resource   string
}

func denied(permission, resource string) failure {
	message := "Permission "
	if permission != "" {
		message += "'" + permission + "' "
	}
	if resource == "" {
		message += "denied (or the resource might not exist)."
	} else {
		message += "denied on resource '" + resource + "' (or it might not exist)."
	}
	return failure{codes.PermissionDenied, message, "PERMISSION_DENIED", "library.example", permission, resource}
}

var (
	invalid         = failure{Code: codes.InvalidArgument, Message: "Invalid argument.", Reason: "INVALID_ARGUMENT", Domain: "library.example"}
	exists          = failure{Code: codes.AlreadyExists, Message: "Resource already exists.", Reason: "ALREADY_EXISTS", Domain: "library.example"}
	missing         = failure{Code: codes.NotFound, Message: "Resource not found.", Reason: "NOT_FOUND", Domain: "library.example"}
	unauthenticated = failure{Code: codes.Unauthenticated, Message: "Not authenticated.", Reason: "UNAUTHENTICATED", Domain: "library.example"}
	fault           = failure{Code: codes.Internal, Message: "Authorization unavailable.", Reason: "AUTHORIZATION_ERROR", Domain: "library.example"}
	unavailable     = failure{Code: codes.Unavailable, Message: "Service unavailable.", Reason: "UNAVAILABLE", Domain: "library.example"}
	unimplemented   = failure{Code: codes.Unimplemented, Message: "Method not implemented.", Reason: "UNIMPLEMENTED", Domain: "library.example"}
)

// failureOf returns the zero value if there is no error.
func failureOf(t *testing.T, err error) failure {
	t.Helper()
	st, ok := status.FromError(err)
	if !ok {
		t.Fatalf("%v is not a status", err)
	}
	if st == nil || st.Code() == codes.OK {
		return failure{}
	}
	f := failure{Code: st.Code(), Message: st.Message()}
	for _, detail := range st.Details() {
		if info, ok := detail.(*errdetails.ErrorInfo); ok {
			f.Reason, f.Domain = info.GetReason(), info.GetDomain()
			f.Permission, f.Resource = info.GetMetadata()["permission"], info.GetMetadata()["resource"]
		}
	}
	return f
}

// failure reads an error in the form of AIP-193.
func (a answer) failure(t *testing.T) failure {
	t.Helper()
	if a.status == http.StatusOK {
		return failure{}
	}
	var envelope struct {
		Error struct {
			Message string
			Status  codes.Code
			Details []struct {
				Type     string `json:"@type"`
				Reason   string
				Domain   string
				Metadata map[string]string
			}
			Code int
		}
	}
	if err := json.Unmarshal([]byte(a.body), &envelope); err != nil {
		t.Fatalf("%d %q: %v", a.status, a.body, err)
	}
	e := envelope.Error
	if e.Code != a.status || len(e.Details) != 1 || e.Details[0].Type != "type.googleapis.com/google.rpc.ErrorInfo" {
		t.Fatalf("%d %q is not an error as in AIP-193", a.status, a.body)
	}
	info := e.Details[0]
	return failure{e.Status, e.Message, info.Reason, info.Domain, info.Metadata["permission"], info.Metadata["resource"]}
}
