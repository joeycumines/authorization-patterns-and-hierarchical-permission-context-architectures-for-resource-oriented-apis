package main

import (
	"bytes"
	"cmp"
	stdcontext "context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"maps"
	"net/http"
	"net/http/httptest"
	"net/url"
	"regexp"
	"slices"
	"strings"
	"unicode/utf8"

	"connectrpc.com/connect/v2"
	"connectrpc.com/connect/v2/connectproto"
	"connectrpc.com/vanguard"
	"google.golang.org/genproto/googleapis/api/annotations"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protoreflect"
	"google.golang.org/protobuf/types/dynamicpb"
)

// route is one HTTP binding of an RPC, served by vanguard.
type route struct {
	handler http.Handler
	message *dynamicpb.Message
	schema  *schema
	rule    *annotations.HttpRule
	input   protoreflect.MessageDescriptor
	verb    string
}

var (
	// variable is the name of a template's variable, up to its pattern.
	variable = regexp.MustCompile(`\{([a-zA-Z0-9_.]+)=`)
	// capital begins a mask path in JSON whose field begins with an underscore.
	// AIP-140 has no such name.
	capital   = regexp.MustCompile(`"([^"]*[,.])?([A-Z]|\\u00[45])[^"]*"`)
	nested    = regexp.MustCompile(`\{[^}]*\{`)
	fieldPath = regexp.MustCompile(`^[a-zA-Z_][a-zA-Z0-9_]*(\.[a-zA-Z_][a-zA-Z0-9_]*)*$`)
	// spaced is a mask in JSON with space in it, which the library trims.
	// ProtoJSON has no such mask.
	spaced = regexp.MustCompile(`"update_?[mM]ask"\s*:\s*"[^"]*\s[^"]*"`)
	// lenient is a refusal of a value that ProtoJSON has, or does not rule out.
	lenient = regexp.MustCompile(strings.Join([]string{
		// An integer such as 1.0 or 10e-1.
		`(value for type \\?"([su]?int|s?fixed)\d+\\?"|unknown enum|value for ([su]?int|s?fixed)\d+ key): \\?"?-?\d+[.eE]`,
		// A map key that is given twice, and a duration that begins with a zero.
		`duplicate map key`, `Duration value \\?"-?0\d`,
		// A number beyond the range of the field, which the crate does not hold.
		`value for (float|double) field \w+: -?\d`,
	}, "|"))
	// customVerb ends the path of a custom method (AIP-136).
	customVerb = regexp.MustCompile(`:([a-zA-Z][a-zA-Z0-9]*)?$`)
)

// openRoute reports a route on which the two sides may differ. The grammar in
// google/api/http.proto does not say which characters a literal can hold, and
// an HttpRule cannot tell an empty body from none.
func openRoute(template string, body value) bool {
	literals := customVerb.ReplaceAllString(variable.ReplaceAllString(template, ""), "")
	return body.is("some") && len(body.arg(0).text) == 0 ||
		strings.ContainsFunc(literals, func(r rune) bool { return r >= 0x80 || strings.ContainsRune("%!$&'()+,;:=@", r) })
}

// Handle keeps the handler that vanguard mounts, so that no other router
// rewrites a path before it.
func (r *route) Handle(_ string, handler http.Handler) { r.handler = handler }

var (
	errNoMethod = errors.New("no such method")
	errTwice    = errors.New("the path and the body bind the same field (google/api/http.proto)")
	errLeaf     = errors.New("a variable that is a whole message (google/api/http.proto)")
	errSegment  = errors.New("a segment that two readers could take for another (§3.4)")
	errNested   = errors.New("a variable within a variable (google/api/http.proto)")
	errQuery    = errors.New("a parameter that is not a path of fields (google/api/http.proto)")
	errBody     = errors.New("the body is not a JSON value")
)

// newRoute mounts the route that the arguments of Gateway::new describe.
func (s *schema) newRoute(rpc, verb, template string, body value) (*route, error) {
	method := s.method(rpc)
	if method == nil {
		return nil, errNoMethod
	}
	rule := &annotations.HttpRule{Selector: string(method.FullName()), Body: string(body.arg(0).text)}
	switch verb {
	case "Get":
		rule.Pattern = &annotations.HttpRule_Get{Get: template}
	case "Post":
		rule.Pattern = &annotations.HttpRule_Post{Post: template}
	case "Put":
		rule.Pattern = &annotations.HttpRule_Put{Put: template}
	case "Patch":
		rule.Pattern = &annotations.HttpRule_Patch{Patch: template}
	case "Delete":
		rule.Pattern = &annotations.HttpRule_Delete{Delete: template}
	default:
		return nil, fmt.Errorf("unknown verb %s", verb)
	}
	if nested.MatchString(template) {
		return nil, errNested
	}
	literals := customVerb.ReplaceAllString(variable.ReplaceAllString(template, ""), "")
	if !named(strings.ReplaceAll(literals, "}", "")) {
		return nil, errSegment
	}
	for _, bound := range variable.FindAllStringSubmatch(template, -1) {
		if bound[1] == rule.Body {
			return nil, errTwice
		}
		if field := method.Input().Fields().ByName(protoreflect.Name(bound[1])); field != nil && field.Message() != nil {
			return nil, errLeaf
		}
	}
	made := &route{schema: s, rule: rule, input: method.Input(), verb: customVerb.FindString(template)}
	server := connect.NewServer()
	server.Register(connect.Method{
		Spec: connect.Spec{Schema: method, Procedure: "/" + rpc},
		Handler: func(_ stdcontext.Context, _ connect.Spec, stream connect.ServerStream) error {
			message := dynamicpb.NewMessage(method.Input())
			if err := stream.Receive(message); err != nil {
				return err
			}
			made.message = message
			return stream.Send(dynamicpb.NewMessage(method.Output()))
		},
	})
	strict := func(resolver connectproto.TypeResolver) vanguard.RESTCodec {
		codec := vanguard.NewJSONCodec(resolver)
		codec.UnmarshalOptions.DiscardUnknown = false
		return codec
	}
	err := vanguard.Mount(made, server, vanguard.WithTypeResolver(s.types), vanguard.WithRules(rule), vanguard.WithCodec(strict))
	return made, err
}

// named reports a path that everybody splits into the same segments, each
// decoded once (§3.4). Whether a name can have them is for the method to say.
func named(path string) bool {
	for part := range strings.SplitSeq(strings.TrimPrefix(path, "/"), "/") {
		part, err := url.PathUnescape(part)
		if err != nil || !utf8.ValidString(part) || part == "" || part == "." || part == ".." || strings.ContainsAny(part, `/\`) {
			return false
		}
	}
	return true
}

// request sends one HTTP request and returns the message that arrived.
func (r *route) request(verb, target string, body []byte) (*dynamicpb.Message, error) {
	where, err := url.ParseRequestURI(target)
	if err != nil {
		return nil, err
	}
	// The library drops a parameter that it cannot decode, takes one that ends
	// in a dot, and puts the text of a body between braces to read a scalar.
	given, err := url.ParseQuery(where.RawQuery)
	if err != nil {
		return nil, err
	}
	for name := range given {
		if !fieldPath.MatchString(name) {
			return nil, errQuery
		}
	}
	if len(body) > 0 && !json.Valid(body) {
		return nil, errBody
	}
	if path, _, _ := strings.Cut(target, "?"); !named(strings.TrimSuffix(path, r.verb)) {
		return nil, errSegment
	}
	request, err := http.NewRequest(strings.ToUpper(verb), "http://host", bytes.NewReader(body))
	if err != nil {
		return nil, err
	}
	request.URL.Path, request.URL.RawPath, request.URL.RawQuery = where.Path, where.RawPath, where.RawQuery
	request.Header.Set("Content-Type", "application/json")
	r.message = nil
	reply := httptest.NewRecorder()
	r.handler.ServeHTTP(reply, request)
	if r.message == nil {
		answer, _ := io.ReadAll(reply.Body)
		return nil, fmt.Errorf("%d %s", reply.Code, answer)
	}
	// A parameter can put a string in the message that is not UTF-8.
	_, err = proto.Marshal(r.message)
	return r.message, err
}

// empty is a body that gives no value to the field it stands for.
func (r *route) empty() []byte {
	if r.rule.Body == "" {
		return nil
	}
	if field := r.field(); field != nil && (field.Message() == nil || field.IsList()) {
		return []byte("null")
	}
	return []byte("{}")
}

// field is the one that the body stands for, or nil if that is every other.
func (r *route) field() protoreflect.FieldDescriptor {
	return r.input.Fields().ByName(protoreflect.Name(r.rule.Body))
}

// exempt gives the reason that one side alone may take a request.
func (r *route) exempt(target string, body []byte, said value, refusal error) bool {
	path, query, _ := strings.Cut(target, "?")
	switch {
	case refusal == nil && r.rule.Body == "*" && query != "":
		// A body that is the whole message leaves no field for a parameter
		// (google/api/http.proto).
		return true
	case refusal == nil && said.arg(0).is("ConflictingField"):
		return r.twice(query, body)
	case refusal == nil && (capital.Match(body) || spaced.Match(body) || capitalMask(query)):
		return true
	case refusal == nil && query == "":
		return false
	case refusal == nil:
		// No document says what an empty parameter is. The library reads a value
		// that is no string as JSON, which can have space around it.
		return slices.Contains(strings.Split(query, "&"), "") || strings.Contains(query, "+")
	case strings.HasPrefix(refusal.Error(), "404 "):
		// There, `**` also matches no segment at all. It does not say whether a
		// colon can belong to the last segment of a route without a verb.
		return strings.Contains(fmt.Sprint(r.rule.Pattern), "**") || r.verb == "" && strings.Contains(path[strings.LastIndexByte(path, '/'):], ":")
	}
	// The mask that the library refuses and AIP-134 allows. ProtoJSON has a null
	// that leaves a field unset.
	return strings.Contains(refusal.Error(), "*") || inAny(body) || lenient.MatchString(refusal.Error()) || string(bytes.TrimSpace(body)) == "null"
}

// capitalMask is capital for a mask among the parameters.
func capitalMask(query string) bool {
	given, _ := url.ParseQuery(query)
	for _, values := range given {
		if slices.ContainsFunc(values, func(value string) bool { return capital.MatchString(`"` + value + `"`) }) {
			return true
		}
	}
	return false
}

// twice reports a request that gives one field in two places. For the library
// one of them wins.
func (r *route) twice(query string, body []byte) bool {
	var bound []string
	for _, match := range variable.FindAllStringSubmatch(fmt.Sprint(r.rule.Pattern), -1) {
		bound = append(bound, match[1])
	}
	given, _ := url.ParseQuery(query)
	carried := map[string]json.RawMessage{r.rule.Body: nil}
	if r.rule.Body == "*" {
		_ = json.Unmarshal(body, &carried)
	}
	places := map[protoreflect.FieldDescriptor]int{}
	for _, names := range [][]string{bound, slices.Collect(maps.Keys(given)), slices.Collect(maps.Keys(carried))} {
		found := map[protoreflect.FieldDescriptor]bool{}
		for _, name := range names {
			name, _, _ = strings.Cut(name, ".")
			if field := cmp.Or(r.input.Fields().ByName(protoreflect.Name(name)), r.input.Fields().ByJSONName(name)); field != nil {
				found[field] = true
			}
		}
		for field := range found {
			if places[field]++; places[field] > 1 {
				return true
			}
		}
	}
	return false
}

// normalized checks that the call the crate makes of an HTTP request holds the
// message that vanguard delivers.
func (r *route) normalized(verb, target string, body []byte, headers bool, said value) value {
	blank := len(body) == 0
	if blank {
		body = r.empty()
	}
	want, err := r.request(verb, target, body)
	switch {
	case err != nil && said.is("Ok") && r.exempt(target, body, said, err):
		return unstated
	case err != nil:
		return refused(said, err.Error())
	case said.is("Err") && (headers || r.exempt(target, body, said, nil)):
		return unstated // The headers are not sent.
	case said.is("Err"):
		return ok(shown(want))
	}
	encoded := said.arg(0).arg(0)
	got := dynamicpb.NewMessage(want.Descriptor())
	if err := r.schema.read(encoded.arg(1).name, encoded.arg(2).text, got, false); err != nil {
		return refused(said, err.Error())
	}
	if field := r.field(); blank && field != nil {
		// An empty body leaves the field unset for one side, and empty for the other.
		want.Clear(field)
		got.Clear(field)
	}
	if !proto.Equal(want, got) {
		return ok(shown(want))
	}
	return ok(unstated)
}
