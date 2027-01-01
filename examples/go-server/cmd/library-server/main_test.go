package main

import (
	"context"
	"encoding/json"
	"fmt"
	"log/slog"
	"net/http"
	"os"
	"path/filepath"
	"strings"
	"syscall"
	"testing"
	"time"

	"cloud.google.com/go/longrunning/autogen/longrunningpb"
	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/metadata"
	"google.golang.org/grpc/status"

	"example.com/authz/authn"
)

// people has who is signed in, and the bindings.
const people = "../../../../tests/fixtures/library.mapping.json"

// messages has the attributes of what the program logs.
type messages chan map[string]string

func (m messages) Write(line []byte) (int, error) {
	var record map[string]any
	if err := json.Unmarshal(line, &record); err != nil {
		return 0, err
	}
	texts := map[string]string{}
	for name, value := range record {
		if text, ok := value.(string); ok {
			texts[name] = text
		}
	}
	m <- texts
	return len(line), nil
}

func (m messages) wait(t *testing.T, message string) map[string]string {
	t.Helper()
	for {
		select {
		case got := <-m:
			if got["msg"] == message {
				return got
			}
		case <-time.After(10 * time.Second):
			t.Fatal("it never says: ", message)
		}
	}
}

// write puts a file in place at once, as a program that manages it does.
func write(t *testing.T, path string, data []byte) {
	t.Helper()
	if err := os.WriteFile(path+".new", data, 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.Rename(path+".new", path); err != nil {
		t.Fatal(err)
	}
}

func TestServingAndReloading(t *testing.T) {
	document, err := os.ReadFile(people)
	if err != nil {
		t.Fatal(err)
	}
	path, machines := filepath.Join(t.TempDir(), "people.json"), filepath.Join(t.TempDir(), "machines.json")
	write(t, path, document)
	write(t, machines, []byte(`{}`))
	logged := make(messages, 64)
	ctx, stop := context.WithCancel(t.Context())
	done := make(chan error, 1)
	go func() {
		done <- run(ctx, settings{
			grpc: "127.0.0.1:0", http: "127.0.0.1:0", demo: path, machines: machines,
			database: filepath.Join(t.TempDir(), "library.db"),
		}, slog.New(slog.NewJSONHandler(logged, nil)))
	}()
	ports := logged.wait(t, "serving")
	url := "http://" + ports["http"] + "/v1/branches/north/shelves/fiction/books/emma"
	expect := func(token string, want int) {
		t.Helper()
		request, err := http.NewRequestWithContext(t.Context(), http.MethodGet, url, nil)
		if err != nil {
			t.Fatal(err)
		}
		request.Header.Set("Authorization", "Bearer "+token)
		response, err := http.DefaultClient.Do(request)
		if err != nil {
			t.Fatal(err)
		}
		response.Body.Close()
		if response.StatusCode != want {
			t.Errorf("%s: got %s, want %d", token, response.Status, want)
		}
	}
	expect("session-ben", http.StatusOK)
	expect("session-zoe", http.StatusUnauthorized)

	conn, err := grpc.NewClient(ports["grpc"], grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		t.Fatal(err)
	}
	defer conn.Close()
	// A machine has no right to query what does not exist, but it is known.
	expectMachine := func(want codes.Code) {
		t.Helper()
		ctx := metadata.AppendToOutgoingContext(t.Context(), "authorization", "Bearer machine-a")
		_, err := longrunningpb.NewOperationsClient(conn).GetOperation(ctx, &longrunningpb.GetOperationRequest{Name: "operations/1"})
		if status.Code(err) != want {
			t.Errorf("a machine: got %v, want %v", err, want)
		}
	}

	reload := func(path, document, message string) {
		t.Helper()
		write(t, path, []byte(document))
		if err := syscall.Kill(syscall.Getpid(), syscall.SIGHUP); err != nil {
			t.Fatal(err)
		}
		logged.wait(t, message)
	}
	const partly, entirely = "not all files could be read again", "the files are in force as they are now"
	reload(path, `{"bindings": {"teams": [{"team": "inspectors", "role": "none", "scope": ""}]}}`, partly)
	expect("session-ben", http.StatusOK)
	expectMachine(codes.Unauthenticated)
	// The machines are right, and the bindings still are not.
	known := fmt.Sprintf(`{"%s": "north"}`, authn.Digest("machine-a"))
	reload(machines, known, partly)
	expectMachine(codes.PermissionDenied)
	reload(machines, known[:len(known)-1]+`, "a": "north", "a": "south"}`, partly)
	expectMachine(codes.PermissionDenied)
	// Without bindings, or with some twice, nothing says which are meant.
	for _, bindings := range []string{`{}`, `{"bindings": null}`, `{"bindings": {}, "bindings": {}}`, `{"bindings": {"teams": [], "teams": []}}`} {
		reload(path, bindings, partly)
		expect("session-ben", http.StatusOK)
	}
	// The other way around.
	reload(path, `{"bindings": {}}`, partly)
	expect("session-ben", http.StatusForbidden)
	reload(machines, `{}`, entirely)
	expectMachine(codes.Unauthenticated)

	stop()
	if err := <-done; err != nil {
		t.Error(err)
	}
}

func TestSettingsThatCannotWork(t *testing.T) {
	directory := t.TempDir()
	machines := filepath.Join(directory, "machines.json")
	write(t, machines, []byte(`["north"]`))
	broken := filepath.Join(directory, "broken.json")
	write(t, broken, []byte(`{"team": []}`))
	bindings := filepath.Join(directory, "bindings.json")
	write(t, bindings, []byte(`{"teams": []}`))
	for about, one := range map[string]struct {
		change func(*settings)
		want   string
	}{
		"no bindings":             {func(s *settings) { s.bindings = "" }, "no such file"},
		"misspelled bindings":     {func(s *settings) { s.bindings = broken }, `unknown object member name "team"`},
		"local and for everybody": {func(s *settings) { s.local, s.http = true, "0.0.0.0:0" }, "a local server cannot listen"},
		"machines as a list":      {func(s *settings) { s.machines = machines }, "machines.json: "},
		"a key that is no key":    {func(s *settings) { s.issuer, s.issuerKey = "https://issuer.example", "AAAA" }, "-issuer-key"},
		"an address that is not":  {func(s *settings) { s.http = "127.0.0.1:x" }, "unknown port"},
	} {
		s := settings{
			grpc: "127.0.0.1:0", http: "127.0.0.1:0", bindings: bindings,
			database: filepath.Join(t.TempDir(), "library.db"),
		}
		one.change(&s)
		err := run(t.Context(), s, slog.New(slog.DiscardHandler))
		if err == nil || !strings.Contains(err.Error(), one.want) {
			t.Errorf("%s: got %v", about, err)
		}
	}
}
