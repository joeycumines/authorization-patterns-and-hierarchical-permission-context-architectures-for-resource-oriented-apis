package authz_test

import (
	"bytes"
	"context"
	"encoding/json"
	"os"
	"path/filepath"
	"slices"
	"testing"
	"time"

	"google.golang.org/protobuf/encoding/protojson"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protodesc"
	"google.golang.org/protobuf/reflect/protoreflect"
	"google.golang.org/protobuf/types/descriptorpb"
	"google.golang.org/protobuf/types/dynamicpb"

	"example.com/authz"
	"example.com/authz/authzv1"
)

// The files that every implementation in this repository is tested with.
const fixtures = "../../tests/fixtures"

func readFixture(t testing.TB, name string) []byte {
	t.Helper()
	data, err := os.ReadFile(filepath.Join(fixtures, name))
	if err != nil {
		t.Fatal(err)
	}
	return data
}

func descriptorSet(t testing.TB) *descriptorpb.FileDescriptorSet {
	t.Helper()
	set := new(descriptorpb.FileDescriptorSet)
	if err := proto.Unmarshal(readFixture(t, "library.pb"), set); err != nil {
		t.Fatal(err)
	}
	return set
}

type scenario struct {
	Service       string
	OptionPackage string
	Roles         map[string][]string
	Views         []struct {
		About   string
		Subject string
		Reply   json.RawMessage
	}
}

func library(t testing.TB) (*authz.Interpretation, scenario) {
	t.Helper()
	var s scenario
	if err := json.Unmarshal(readFixture(t, "library.scenario.json"), &s); err != nil {
		t.Fatal(err)
	}
	in, err := authz.Interpret(descriptorSet(t), s.Service, s.OptionPackage)
	if err != nil {
		t.Fatal(err)
	}
	return in, s
}

// message reads a message of the library from its JSON form.
func message(t testing.TB, name protoreflect.FullName, text string) proto.Message {
	t.Helper()
	files, err := protodesc.NewFiles(descriptorSet(t))
	if err != nil {
		t.Fatal(err)
	}
	found, err := files.FindDescriptorByName(name)
	if err != nil {
		t.Fatal(err)
	}
	made := dynamicpb.NewMessage(found.(protoreflect.MessageDescriptor))
	if err := protojson.Unmarshal([]byte(text), made); err != nil {
		t.Fatal(err)
	}
	return made
}

func TestManifestIsThatOfTheCrate(t *testing.T) {
	in, _ := library(t)
	var got, want map[string]any
	for _, part := range []struct {
		into *map[string]any
		data []byte
	}{{&got, in.Manifest()}, {&want, readFixture(t, "library.manifest.json")}} {
		if err := json.Unmarshal(part.data, part.into); err != nil {
			t.Fatal(err)
		}
		// Every implementation tags its own output (§3.7).
		if (*part.into)["descriptorEtag"] == "" {
			t.Error("the manifest has no ETag")
		}
		delete(*part.into, "descriptorEtag")
	}
	gotText, _ := json.MarshalIndent(got, "", " ")
	wantText, _ := json.MarshalIndent(want, "", " ")
	if !bytes.Equal(gotText, wantText) {
		t.Errorf("manifest:\n%s\nwant:\n%s", gotText, wantText)
	}
}

func TestRepliesAreThoseOfTheScenario(t *testing.T) {
	in, s := library(t)
	engine := newEngine(t, in, policy(t))
	for _, view := range s.Views {
		t.Run(view.Subject+": "+view.About, func(t *testing.T) {
			want := new(authzv1.QueryPermissionContextsResponse)
			if err := protojson.Unmarshal(view.Reply, want); err != nil {
				t.Fatal(err)
			}
			got, err := engine.Query(t.Context(), stored(view.Subject),
				&authzv1.QueryPermissionContextsRequest{
					Service: in.API, MaxProfile: want.Profile,
					Anchors: []*authzv1.Anchor{{Target: &authzv1.Anchor_ServiceRoot{ServiceRoot: &authzv1.ServiceRoot{}}}},
				})
			if err != nil {
				t.Fatal(err)
			}
			if got.Service != in.API || got.DescriptorEtag != in.ETag || got.SubjectContextId != stored(view.Subject).Context || got.SnapshotToken == "" {
				t.Errorf("envelope: %v", got)
			}
			want.Service, want.DescriptorEtag, want.SubjectContextId = got.Service, got.DescriptorEtag, got.SubjectContextId
			want.SnapshotToken, want.ExpireTime = got.SnapshotToken, got.ExpireTime
			if !proto.Equal(got, want) {
				t.Errorf("got  %v\nwant %v", got, want)
			}
		})
	}
}

func TestRolesHoldTheirKeys(t *testing.T) {
	in, s := library(t)
	for role, keys := range s.Roles {
		p := policy(t)
		p.Assignments = []authz.Assignment{{Subject: "sam", Grant: authz.Grant{Roles: []string{role}}}}
		reply, err := newEngine(t, in, p).Query(t.Context(), stored("sam"),
			&authzv1.QueryPermissionContextsRequest{Service: in.API, Anchors: []*authzv1.Anchor{
				{Target: &authzv1.Anchor_ServiceRoot{ServiceRoot: &authzv1.ServiceRoot{}}},
			}})
		if err != nil {
			t.Fatal(err)
		}
		if len(reply.KeySets) != 1 || !slices.Equal(reply.KeySets[0].Keys, keys) {
			t.Errorf("%s holds %v, want %v", role, reply.KeySets, keys)
		}
	}
}

// stored is a caller that holds what the policy assigns to it.
func stored(subject string) *authz.Caller {
	return &authz.Caller{Subject: subject, Context: "1", Expiry: never, Stored: true}
}

// never is after every test.
var never = time.Now().Add(24 * time.Hour)

func policy(t testing.TB) *authz.Policy {
	t.Helper()
	p, err := authz.ParsePolicy(readFixture(t, "library.policy.json"))
	if err != nil {
		t.Fatal(err)
	}
	return p
}

func newEngine(t testing.TB, in *authz.Interpretation, p *authz.Policy) *authz.Engine {
	t.Helper()
	engine, err := tryEngine(in, p)
	if err != nil {
		t.Fatal(err)
	}
	return engine
}

func tryEngine(in *authz.Interpretation, p *authz.Policy, more ...authz.EngineOption) (*authz.Engine, error) {
	opts := []authz.EngineOption{
		authz.WithPredicates("book_owner"),
		authz.WithHandlerPolicy("operation_creator", denyAll),
		authz.WithHandlerPolicy("book_importer", denyAll),
		authz.WithHandlerPolicy("author_or_editor", denyAll),
		authz.WithHandlerPolicy("branch_controller", denyAll),
	}
	for _, m := range in.Methods {
		if m.Disposition == authz.ByRequirements {
			opts = append(opts, authz.WithSettling(m.RPC))
		}
	}
	return authz.New(in, p, append(opts, more...)...)
}

func denyAll(_ context.Context, engine *authz.Engine, _ *authz.Caller, _ string, _ proto.Message) error {
	return engine.Deny("", "")
}
