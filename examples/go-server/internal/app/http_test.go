package app

import (
	"net/http"
	"os"
	"strings"
	"testing"

	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/types/descriptorpb"

	"example.com/authz"
)

// A path that two readers could take apart differently is refused before
// anything reads it (§3.4).
func TestPathsWithTwoReadings(t *testing.T) {
	r := start(t)
	for path, want := range map[string]failure{
		"/v1/" + fiction + "/books/emma":              {},
		"/v1/" + fiction + "/books/emm%61":            {},
		"/v1/" + fiction + "/books/emma?a=%2F&b=//..": invalid, // The parameters are unknown.
		"/v1/" + fiction + "/books/emma/":             invalid,
		"/v1/" + fiction + "//books/emma":             invalid,
		"//v1/" + fiction + "/books/emma":             invalid,
		"/v1/" + fiction + "/books/../books/emma":     invalid,
		"/v1/" + fiction + "/books/./emma":            invalid,
		"/v1/" + fiction + "/books/%2e%2E/books/emma": invalid,
		"/v1/" + fiction + "/books%2Femma":            invalid,
		"/v1/" + fiction + "%2fbooks/emma":            invalid,
		"/v1/" + fiction + "/books/x%5Cemma":          invalid,
		"/v1/" + fiction + "/books/%ff":               invalid,
		"/v1/" + fiction + "/books/v1..2":             missing,
		"/v1/" + fiction + "/books/v%2e1":             missing,
		"/v1/" + fiction + "/books/%252F":             denied("books.get", fiction+"/books/%2F"),
		"/":                                           invalid,
		"/v2":                                         denied("", ""),
	} {
		if got := r.http(http.MethodGet, path, "session-ada", ""); got.failure(t) != want {
			t.Errorf("%s: got %d %s, want %+v", path, got.status, got.body, want)
		}
	}
}

func TestStrictRequests(t *testing.T) {
	r := start(t)
	emma := "/v1/" + fiction + "/books/emma"
	for about, c := range map[string]struct {
		method, path, body string
		headers            []string
		want               failure
	}{
		"an unknown field":        {"PATCH", emma, `{"cover":"red"}`, nil, invalid},
		"not JSON":                {"PATCH", emma, `{"title":`, nil, invalid},
		"two values":              {"PATCH", emma, `{"title":"a","title":"b"}`, nil, invalid},
		"an unknown parameter":    {"GET", emma + "?cover=red", "", nil, invalid},
		"too much":                {"PATCH", emma, `{"title":"` + strings.Repeat("a", 5<<20) + `"}`, nil, invalid},
		"another method":          {"POST", emma, `{}`, []string{"X-HTTP-Method-Override", "DELETE", "Content-Type", "application/x-www-form-urlencoded"}, denied("", "")},
		"a form instead of a GET": {"POST", emma, ``, []string{"Content-Type", "application/x-www-form-urlencoded"}, denied("", "")},
		"metadata in a header":    {"GET", "/v1/" + south + "/books/emma", "", []string{"Grpc-Metadata-Authorization", "Bearer session-dan"}, denied("books.get", south+"/books/emma")},
	} {
		if got := r.http(c.method, c.path, "session-ada", c.body, c.headers...); got.failure(t) != c.want {
			t.Errorf("%s: got %d %s, want %+v", about, got.status, got.body, c.want)
		}
	}
}

// A browser sends the cookie by itself, even if another site has made it call.
func TestCookies(t *testing.T) {
	r := start(t)
	emma := "/v1/" + fiction + "/books/emma"
	cookie := []string{"Cookie", "__Host-session=session-ada"}
	if got := r.http("PATCH", emma, "", `{"title":"Emma"}`, append(cookie, "Sec-Fetch-Site", "same-origin")...); got.status != http.StatusOK {
		t.Errorf("from the same site: got %d %s", got.status, got.body)
	}
	if got := r.http("PATCH", emma, "", `{"title":"Emma"}`, append(cookie, "Sec-Fetch-Site", "cross-site")...); got.failure(t) != denied("", "") {
		t.Errorf("from another site: got %d %s", got.status, got.body)
	}
	// A header names the caller, whatever the browser adds to it.
	if got := r.http("GET", emma, "session-nobody", "", cookie...); got.failure(t) != unauthenticated {
		t.Errorf("with an invalid token: got %d %s", got.status, got.body)
	}
}

// Clients interpret what this server interprets, and see when it changes.
func TestDescriptors(t *testing.T) {
	r := start(t)
	fixture, err := os.ReadFile("../../../../tests/fixtures/library.pb")
	if err != nil {
		t.Fatal(err)
	}
	set := &descriptorpb.FileDescriptorSet{}
	if err := proto.Unmarshal(fixture, set); err != nil {
		t.Fatal(err)
	}
	shared, err := authz.Interpret(set, "library.v1.LibraryService", "library.options.v1")
	if err != nil {
		t.Fatal(err)
	}
	descriptors, described := "/v1/descriptors.pb", "/v1/manifest.json"
	sent := r.http("GET", descriptors, "", "")
	set.Reset()
	if err := proto.Unmarshal([]byte(sent.body), set); err != nil {
		t.Fatal(err)
	}
	served, err := authz.Interpret(set, "library.v1.LibraryService", "library.options.v1")
	if err != nil {
		t.Fatal(err)
	}
	if without(served) != without(shared) {
		t.Errorf("the server was built from other descriptors:\ngot  %s\nwant %s", without(served), without(shared))
	}
	manifest := r.http("GET", described, "", "")
	if manifest.body != string(served.Manifest()) {
		t.Errorf("the manifest is not that of the descriptors: %s", manifest.body)
	}
	for _, path := range []string{descriptors, described} {
		first := r.http("GET", path, "", "")
		etag := first.header.Get("ETag")
		if etag != served.ETag {
			t.Errorf("%s: got the ETag %s, want %q", path, etag, served.ETag)
		}
		if again := r.http("GET", path, "", "", "If-None-Match", etag); again.status != http.StatusNotModified || again.body != "" {
			t.Errorf("%s: got %d %q for what the client has", path, again.status, again.body)
		}
		if other := r.http("GET", path, "", "", "If-None-Match", `"other"`); other.status != http.StatusOK || other.body != first.body {
			t.Errorf("%s: got %d for another version", path, other.status)
		}
	}
}

// without returns the manifest except for the digest of the descriptors.
func without(in *authz.Interpretation) string {
	return strings.Replace(string(in.Manifest()), in.ETag, "", 1)
}
