package main

import (
	"os"
	"slices"
	"strings"
	"testing"
)

const (
	fixtures   = "../../tests/fixtures"
	contextSet = "../../.rust-out/proto/authz_descriptors.pb"
)

// agrees is the rule by which authz-fuzz compares the two values.
func agrees(crate, peer value) bool {
	switch {
	case peer.String() == unstated.String():
		return true
	case crate.kind != peer.kind || crate.name != peer.name || len(crate.args) != len(peer.args):
		return false
	}
	return string(crate.text) == string(peer.text) && slices.EqualFunc(crate.args, peer.args, agrees)
}

// run gives the peer a trace, a call and then a value on each line, and
// reports whether it agrees with the last value.
func run(t *testing.T, trace string) bool {
	t.Helper()
	set, err := os.ReadFile(contextSet)
	if err != nil {
		t.Fatalf("run `gmake buf.descriptor-set` first: %v", err)
	}
	made, err := newPeer(set, fixtures)
	if err != nil {
		t.Fatal(err)
	}
	var out strings.Builder
	if err := made.serve(strings.NewReader("reset\n"+trace+"\n"), &out); err != nil {
		t.Fatal(err)
	}
	last := func(lines string) value {
		lines = strings.TrimSpace(lines)
		answer, isValue := strings.CutPrefix(lines[strings.LastIndexByte(lines, '\n')+1:], "= ")
		if !isValue {
			t.Fatalf("%s: no value", lines)
		}
		read, err := (&parser{line: answer}).value()
		if err != nil {
			t.Fatalf("%s: %v", answer, err)
		}
		return read
	}
	return agrees(last(trace), last(out.String()))
}

type check struct {
	name, call, value string
	agree             bool
}

func checkAll(t *testing.T, before string, checks []check) {
	t.Helper()
	for _, c := range checks {
		t.Run(c.name, func(t *testing.T) {
			if got := run(t, before+c.call+"\n= "+c.value); got != c.agree {
				t.Errorf("agrees with %s: %t", c.value, got)
			}
		})
	}
}

func TestValuesPrintAsTheyWereRead(t *testing.T) {
	for _, line := range []string{
		`name::Name::parse "a/b" -3 [] [#1 !2 (some "\x00\"\\")]`,
		`&store::Store::catalog (server::Server::store #0) none`,
	} {
		read, err := (&parser{line: line}).call()
		if err != nil {
			t.Fatal(err)
		}
		if got := strings.TrimSuffix(strings.TrimPrefix(read.String(), "("), ")"); got != line {
			t.Errorf("%s printed as %s", line, got)
		}
	}
	for _, line := range []string{`f (some`, `f "a`, `f "\x0`, `f ]`, ``, `"a"`} {
		if read, err := (&parser{line: line}).call(); err == nil {
			t.Errorf("%s read as %s", line, read)
		}
	}
	joined, err := (&parser{line: `(cat "a" "\x01")`}).value()
	if err != nil || joined.String() != `"a\x01"` {
		t.Errorf("joined %s, %v", joined, err)
	}
}

func TestQueries(t *testing.T) {
	const binary = `context::Query::decode_protobuf "\x0a\x01s\x12\x02\x0a\x00"`
	const json = `context::Query::decode_protojson "{\"service\":\"s\",\"anchors\":[{\"resource\":\"a/b\"}],\"maxProfile\":2}"`
	const written = `context::Query::encode_protobuf (Query "s" [(Name "a/b" ["a" "b"])] ScopedClaims none)`
	checkAll(t, "", []check{
		{"an omitted maximum is grant-shaped", binary, `(Ok (Query "s" [(Name "" [])] GrantShaped none))`, true},
		{"and nothing else", binary, `(Ok (Query "s" [(Name "" [])] ScopedClaims none))`, false},
		{"a good query is read", binary, `(Err MalformedWire)`, false},
		{"an enum can be a number", json, `(Ok (Query "s" [(Name "a/b" ["a" "b"])] ScopedClaims none))`, true},
		{"another anchor", json, `(Ok (Query "s" [(Name "a/c" ["a" "c"])] ScopedClaims none))`, false},
		{"a query has an anchor", `context::Query::decode_protobuf "\x0a\x01s"`, `(Err InvalidQuery)`, true},
		{"so it is refused without", `context::Query::decode_protobuf "\x0a\x01s"`, `(Ok (Query "s" [] GrantShaped none))`, false},
		{"what is written reads back", written, `"\x0a\x01s\x12\x05\x12\x03a/b\x18\x02"`, true},
		{"as what it was", written, `"\x0a\x01s\x12\x05\x12\x03a/b\x18\x01"`, false},
	})
}

func TestReplies(t *testing.T) {
	const (
		stamp = `{\"service\":\"s\",\"descriptorEtag\":\"e\",\"subjectContextId\":\"u\",\"snapshotToken\":\"t\",\"expireTime\":\"1970-01-01T00:00:01Z\",\"profile\":1,`
		read  = `context::Response::decode_protojson "` + stamp
		reply = `(Ok (Response (Stamp "s" "e" "u" "t" (Timestamp 1 0)) GrantShaped [] `
		root  = `(Context (Name "" []) [] [] false)`
	)
	checkAll(t, "", []check{
		{"a context", read + `\"contexts\":[{\"anchor\":{\"serviceRoot\":{}}}]}"`, reply + `[` + root + `] 0))`, true},
		{"two contexts for one anchor", read + `\"contexts\":[{\"anchor\":{\"serviceRoot\":{}}},{\"anchor\":{\"serviceRoot\":{}}}]}"`, `(Err MalformedWire)`, true},
		{"which nobody takes", read + `\"contexts\":[{\"anchor\":{\"serviceRoot\":{}}},{\"anchor\":{\"serviceRoot\":{}}}]}"`, reply + `[` + root + ` ` + root + `] 0))`, false},
		{"a context without an anchor is dropped", read + `\"contexts\":[{},{\"anchor\":{\"serviceRoot\":{}}}]}"`, reply + `[` + root + `] 1))`, true},
		{"and is counted", read + `\"contexts\":[{},{\"anchor\":{\"serviceRoot\":{}}}]}"`, reply + `[` + root + `] 0))`, false},
		{"a good one is not dropped", read + `\"contexts\":[{\"anchor\":{\"serviceRoot\":{}}}]}"`, reply + `[] 1))`, false},
		{"keys are in order", read + `\"keySets\":[{\"id\":1,\"keys\":[\"b\",\"a\"]}]}"`, `(Err MalformedWire)`, true},
		{"and good ones are taken", read + `\"keySets\":[{\"id\":1,\"keys\":[\"a\",\"b\"]}]}"`, `(Err MalformedWire)`, false},
		{"an exponent needs digits", read + `\"keySets\":[{\"id\":1E,\"keys\":[\"a\"]}]}"`, `(Err MalformedWire)`, true},
	})
}

const server = `descriptor::Catalog::interpret @"archetypes_core.pb" "widgets.v1.WidgetService"
= (Ok #0)
store::Store::new #0 (Policy [] [] [] [] [] [] []) Direct
= (Ok #1)
server::Server::register #1 (Handlers [] [] [] [] [] []) FailClosed
= (Ok #2)
`

func TestBodies(t *testing.T) {
	update := func(form, body string) string {
		return `server::Pin::authorize (server::Server::pin #2 #3 "r1") (Call "widgets.v1.WidgetService/UpdateWidget" ` + form + ` "` + body + `")`
	}
	ready := func(paths string) string {
		return `(Ok (Ready (new #4 (Ready [] [] [] (some (Plan [] none [(WriteSelection none "widget" (some [` + paths + `]) [] false false [])] 0 false false none)) [] none))))`
	}
	const json = `{\"widget\":{\"name\":\"companies/A\",\"owner\":\"x\",\"displayName\":\"y\"}}`
	checkAll(t, server, []check{
		{"the fields of a write", update("ProtoJson", json), ready(`"owner" "display_name"`), true},
		{"all of them", update("ProtoJson", json), ready(`"owner"`), false},
		{"and no other", update("ProtoJson", json), ready(`"owner" "display_name" "name"`), false},
		{"nobody reads this", update("ProtoJson", `{`), `(Err (new #4 (Status InvalidArgument "" "" "" "" "" [] [])))`, true},
		{"so it has no plan", update("ProtoJson", `{`), ready(``), false},
		{"nor has this", update("Protobuf", `\x0a\x05x`), ready(``), false},
	})
}

func TestRoutes(t *testing.T) {
	made := func(verb, template, body string) string {
		return `request::gateway::Gateway::new (store::Store::catalog (server::Server::store #2)) "widgets.v1.WidgetService/GetWidget" ` + verb + ` "` + template + `" ` + body
	}
	route := made("Get", "/v1/{name=companies/*}", "none")
	sent := func(target string) string {
		return `request::gateway::Gateway::normalize (` + route + `) Get "` + target + `" "" []`
	}
	normal := func(name string) string {
		return `(Ok (GatewayRequest (EncodedCall "widgets.v1.WidgetService/GetWidget" ProtoJson "{\"name\":\"` + name + `\"}") []))`
	}
	checkAll(t, server, []check{
		{"a route", "&" + route, `(Ok _)`, true},
		{"that nobody refuses", "&" + route, `(Err InvalidTemplate)`, false},
		{"a variable that is no field", "&" + made("Get", "/v1/{other=companies/*}", "none"), `(Ok _)`, false},
		{"a body for a read", "&" + made("Get", "/v1/{name=companies/*}", `(some "*")`), `(Ok _)`, false},
		{"a field bound twice", "&" + made("Post", "/v1/{name=companies/*}", `(some "name")`), `(Ok _)`, false},
		{"a segment of no name", "&" + made("Get", "/v1/../{name=companies/*}", "none"), `(Ok _)`, false},
	})
	checkAll(t, server+"&"+route+"\n= (Ok _)\n", []check{
		{"what the path binds", sent("/v1/companies/a%62"), normal(`companies/ab`), true},
		{"and not another name", sent("/v1/companies/A"), normal(`companies/B`), false},
		{"a path of another route", sent("/v1/teams/A"), `(Err NoRoute)`, true},
		{"which nobody takes", sent("/v1/teams/A"), normal(`teams/A`), false},
		{"a path of this route", sent("/v1/companies/A"), `(Err NoRoute)`, false},
		{"an encoded separator", sent("/v1/companies/a%2Fb"), `(Err NoRoute)`, true},
		{"an encoded percent sign", sent("/v1/companies/a%252Fb"), normal(`companies/a%2Fb`), true},
		{"a field given twice", sent("/v1/companies/A?name=companies/B"), `(Err ConflictingField)`, true},
		{"and only then", sent("/v1/companies/A"), `(Err ConflictingField)`, false},
		{"a parameter that does not decode", sent("/v1/companies/A?name=%zz"), normal(`companies/A`), false},
	})
}
