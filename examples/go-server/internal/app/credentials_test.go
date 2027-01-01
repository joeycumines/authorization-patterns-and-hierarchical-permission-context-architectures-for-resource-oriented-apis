package app

import (
	"context"
	"crypto/ed25519"
	"encoding/base64"
	"encoding/json/v2"
	"errors"
	"fmt"
	"net/http"
	"strings"
	"testing"
	"time"

	"github.com/golang-jwt/jwt/v5"
	"google.golang.org/grpc/metadata"

	"example.com/authz/authn"
	"example.com/library/internal/access"
	pb "example.com/library/internal/gen/library/v1"
)

// An agent has what its person has and has agreed to, and never more.
func TestDelegatedCallers(t *testing.T) {
	r := start(t)
	client := pb.NewLibraryServiceClient(r.conn)
	name := fiction + "/books/emma"
	set := func(claim string, value any) func(jwt.MapClaims) {
		return func(claims jwt.MapClaims) { claims[claim] = value }
	}
	drop := func(claim string) func(jwt.MapClaims) {
		return func(claims jwt.MapClaims) { delete(claims, claim) }
	}
	noGet, noUpdate := denied("books.get", name), denied("books.update", name)
	for about, c := range map[string]struct {
		change      func(jwt.MapClaims)
		get, update failure
	}{
		"agreed to reading":         {nil, failure{}, noUpdate},
		"agreed to writing":         {set("scope", "books.write"), noGet, failure{}},
		"agreed to both":            {set("scope", "openid books.write books.read"), failure{}, failure{}},
		"agreed to nothing":         {set("scope", ""), noGet, noUpdate},
		"agreed to something else":  {set("scope", "books.reads"), noGet, noUpdate},
		"somebody without a branch": {drop("memberships"), noGet, noUpdate},
		"a plan that is not known":  {set("memberships", []any{map[string]string{"branch": "north", "role": "manager", "plan": "gold"}}), fault, fault},
		"a subject with a slash":    {set("sub", "machines/north"), fault, fault},
		"no scope":                  {drop("scope"), unauthenticated, unauthenticated},
		"scopes as a list":          {set("scope", []string{"books.read"}), unauthenticated, unauthenticated},
		"no agent":                  {drop("act"), unauthenticated, unauthenticated},
		"an agent without a name":   {set("act", map[string]string{}), unauthenticated, unauthenticated},
		"no person":                 {drop("sub"), unauthenticated, unauthenticated},
		"no name of its own":        {drop("jti"), unauthenticated, unauthenticated},
		"no end":                    {drop("exp"), unauthenticated, unauthenticated},
		"has ended":                 {set("exp", time.Now().Add(-time.Minute).Unix()), unauthenticated, unauthenticated},
		"not before later":          {set("nbf", time.Now().Add(time.Minute).Unix()), unauthenticated, unauthenticated},
		"of another issuer":         {set("iss", "https://other.example"), unauthenticated, unauthenticated},
		"for another service":       {set("aud", "https://other.example"), unauthenticated, unauthenticated},
		"for the holder of a key":   {set("cnf", map[string]string{"jkt": "1"}), unauthenticated, unauthenticated},
		"with details":              {set("authorization_details", []any{map[string]string{"type": "book"}}), unauthenticated, unauthenticated},
		"a suspended member": {
			set("memberships", []any{map[string]any{"branch": "north", "role": "manager", "plan": "full", "suspended": true}}),
			unauthenticated, unauthenticated,
		},
	} {
		t.Run(about, func(t *testing.T) {
			ctx := withToken(t.Context(), r.delegated(c.change))
			_, err := client.GetBook(ctx, &pb.GetBookRequest{Name: name})
			if got := failureOf(t, err); got != c.get {
				t.Errorf("get: got %+v, want %+v", got, c.get)
			}
			_, err = client.UpdateBook(ctx, &pb.UpdateBookRequest{Book: &pb.Book{Name: name, Title: "Emma"}})
			if got := failureOf(t, err); got != c.update {
				t.Errorf("update: got %+v, want %+v", got, c.update)
			}
		})
	}
}

func TestForgedTokens(t *testing.T) {
	r := start(t)
	client := pb.NewLibraryServiceClient(r.conn)
	_, other, err := ed25519.GenerateKey(nil)
	if err != nil {
		t.Fatal(err)
	}
	claims := adaAgrees()
	unsigned, err := jwt.NewWithClaims(jwt.SigningMethodNone, claims).SignedString(jwt.UnsafeAllowNoneSignatureType)
	if err != nil {
		t.Fatal(err)
	}
	foreign, err := jwt.NewWithClaims(jwt.SigningMethodEdDSA, claims).SignedString(other)
	if err != nil {
		t.Fatal(err)
	}
	// The public key, taken for a shared secret.
	confused, err := jwt.NewWithClaims(jwt.SigningMethodHS256, claims).SignedString([]byte(r.config.Delegated.Key))
	if err != nil {
		t.Fatal(err)
	}
	// It asks for something that nobody here knows (RFC 7515, section 4.1.11).
	bound := jwt.NewWithClaims(jwt.SigningMethodEdDSA, claims)
	bound.Header["crit"], bound.Header["bound"] = []string{"bound"}, "1"
	critical, err := bound.SignedString(r.signer)
	if err != nil {
		t.Fatal(err)
	}
	for about, token := range map[string]string{
		"critical": critical, "unsigned": unsigned, "signed by another": foreign, "signed with the public key": confused,
		"no token at all": "", "an unknown session": "session-nobody", "an unknown machine": "machine-none", "neither": "ada",
	} {
		_, err := client.GetBook(withToken(t.Context(), token), &pb.GetBookRequest{Name: fiction + "/books/emma"})
		if got := failureOf(t, err); got != unauthenticated {
			t.Errorf("%s: got %+v", about, got)
		}
		if got := r.http(http.MethodGet, "/v1/"+fiction+"/books/emma", token, ""); got.failure(t) != unauthenticated {
			t.Errorf("%s by HTTP: got %s", about, got.body)
		}
	}
	twice := metadata.AppendToOutgoingContext(r.as("ada"), "authorization", "Bearer session-ben")
	_, err = client.GetBook(twice, &pb.GetBookRequest{Name: fiction + "/books/emma"})
	if got := failureOf(t, err); got != unauthenticated {
		t.Errorf("two callers at once: got %+v", got)
	}
}

// A claim has one name and is there once (RFC 7519, section 4). Otherwise one
// that comes later could lift a limit.
func TestTokensWithTwoReadings(t *testing.T) {
	r := start(t)
	client := pb.NewLibraryServiceClient(r.conn)
	read := func(header, more string) failure {
		t.Helper()
		claims, err := json.Marshal(adaAgrees())
		if err != nil {
			t.Fatal(err)
		}
		// What is added comes last.
		text := strings.TrimSuffix(string(claims), "}") + more + "}"
		encode := base64.RawURLEncoding.EncodeToString
		token := encode([]byte(header)) + "." + encode([]byte(text))
		token += "." + encode(ed25519.Sign(r.signer, []byte(token)))
		_, err = client.GetBook(withToken(t.Context(), token), &pb.GetBookRequest{Name: fiction + "/books/emma"})
		return failureOf(t, err)
	}
	const plain = `{"alg":"EdDSA","typ":"JWT"}`
	for _, more := range []string{"", `,"nbf":1`, `,"SCOPE":"","nickname":"ada"`} {
		if got := read(plain, more); got != (failure{}) {
			t.Errorf("%s: got %+v", more, got)
		}
	}
	later := time.Now().Add(time.Minute).Unix()
	for _, more := range []string{
		`,"cnf":{"jkt":"1"},"cnf":null`, `,"authorization_details":[{}],"authorization_details":null`,
		fmt.Sprintf(`,"nbf":%d,"nbf":1`, later), fmt.Sprintf(`,"nbf":%d,"NBF":1`, later), `,"nbf":1e30`, `,"nbf":9223372036854775807`,
		`,"exp":1e30`, `,"scope":"books.read books.write"`, `,"act":{"sub":"someone"}`, `,"memberships":[]`, `,"amr":[]`,
	} {
		if got := read(plain, more); got != unauthenticated {
			t.Errorf("%s: got %+v", more, got)
		}
	}
	for _, header := range []string{`{"alg":"EdDSA","crit":null}`, `{"alg":"EdDSA","b":1,"crit":["b"],"crit":null}`} {
		if got := read(header, ""); got != unauthenticated {
			t.Errorf("%s: got %+v", header, got)
		}
	}
}

// unreachable is an issuer that gives no answer.
type unreachable struct{}

func (unreachable) Lookup(context.Context, string) (access.Facts, error) {
	return nil, errors.New("no route to the identity provider")
}

// Credentials that cannot be looked up may be good, so nobody is told that they
// are not.
func TestAnIssuerThatDoesNotAnswer(t *testing.T) {
	r := prepare(t, func(c *Config) { c.Provider = unreachable{} })
	r.publish(`{}`)
	name := fiction + "/books/emma"
	_, err := pb.NewLibraryServiceClient(r.conn).GetBook(r.as("ada"), &pb.GetBookRequest{Name: name})
	if got := failureOf(t, err); got != fault {
		t.Errorf("by gRPC: got %+v", got)
	}
	if got := r.http("GET", "/v1/"+name, "session-ada", ""); got.failure(t) != fault {
		t.Errorf("by HTTP: got %d %s", got.status, got.body)
	}
}

// Somebody of the former catalogue goes on with the token from there, as an
// editor at the most. It is no cookie here.
func TestFormerCallers(t *testing.T) {
	r := start(t)
	client := pb.NewLibraryServiceClient(r.conn)
	ann := withToken(t.Context(), "former-ann")
	emma := south + "/books/emma"
	if _, err := client.UpdateBook(ann, &pb.UpdateBookRequest{Book: &pb.Book{Name: emma, Title: "Emma"}, AllowMissing: true}); err != nil {
		t.Error(err)
	}
	if _, err := client.DeleteBook(ann, &pb.DeleteBookRequest{Name: emma}); failureOf(t, err) != denied("books.delete", emma) {
		t.Errorf("a deletion: got %v", err)
	}
	if _, err := client.GetBook(ann, &pb.GetBookRequest{Name: fiction + "/books/emma"}); failureOf(t, err) != denied("books.get", fiction+"/books/emma") {
		t.Errorf("another branch: got %v", err)
	}
	if got := r.http("GET", "/v1/"+emma, "former-ann", ""); got.status != http.StatusOK {
		t.Errorf("by HTTP: got %s", got.body)
	}
	if got := r.http("GET", "/v1/"+emma, "", "", "Cookie", "__Host-session=former-ann"); got.failure(t) != unauthenticated {
		t.Errorf("as a cookie: got %s", got.body)
	}
}

// A local server takes whoever brings nothing for its operator. Credentials
// that are wrong stay wrong.
func TestLocalCallers(t *testing.T) {
	r := prepare(t, func(c *Config) { c.IsLocal = true })
	r.publish(`{}`)
	emma := "/v1/" + fiction + "/books/emma"
	if got := r.http("DELETE", emma, "", ""); got.status != http.StatusOK {
		t.Errorf("without credentials: got %s", got.body)
	}
	for _, token := range []string{"session-nobody", "ada"} {
		if got := r.http("GET", emma, token, ""); got.failure(t) != unauthenticated {
			t.Errorf("with %s: got %s", token, got.body)
		}
	}
}

// Machines have their own port, and only they can report the stock.
func TestMachines(t *testing.T) {
	r := start(t)
	client := pb.NewStockServiceClient(r.conn)
	north := withToken(t.Context(), "machine-north")
	if _, err := client.ReportStock(north, &pb.ReportStockRequest{Branch: "branches/north", BookCount: 3}); err != nil {
		t.Error(err)
	}
	_, err := client.ReportStock(north, &pb.ReportStockRequest{Branch: "branches/south", BookCount: 3})
	if got, want := failureOf(t, err), denied("", "branches/south"); got != want {
		t.Errorf("another branch: got %+v, want %+v", got, want)
	}
	_, err = client.ReportStock(north, &pb.ReportStockRequest{Branch: "branches/north", BookCount: -3})
	if got := failureOf(t, err); got != invalid {
		t.Errorf("a negative count: got %+v", got)
	}
	for name, want := range map[string]failure{fiction + "/books/emma": {}, south + "/books/emma": denied("books.get", south+"/books/emma")} {
		_, err = pb.NewLibraryServiceClient(r.conn).GetBook(north, &pb.GetBookRequest{Name: name})
		if got := failureOf(t, err); got != want {
			t.Errorf("%s: got %+v, want %+v", name, got, want)
		}
	}
	if got := r.http(http.MethodPost, "/v1/branches/north:reportStock", "machine-north", `{"bookCount":4}`); got.failure(t) != unauthenticated {
		t.Errorf("by HTTP: got %s", got.body)
	}
	// A key that was lost stops working while the server runs.
	r.config.Machines.Set(map[string]string{authn.Digest("machine-new"): "north"})
	for token, want := range map[string]failure{"machine-north": unauthenticated, "machine-new": {}} {
		_, err := client.ReportStock(withToken(t.Context(), token), &pb.ReportStockRequest{Branch: "branches/north", BookCount: 3})
		if got := failureOf(t, err); got != want {
			t.Errorf("%s after the change: got %+v, want %+v", token, got, want)
		}
	}
}
