package server

import (
	"net/http"
	"net/url"
	"regexp"
	"slices"
	"strings"

	"github.com/grpc-ecosystem/grpc-gateway/v2/runtime"
	"google.golang.org/genproto/googleapis/api/annotations"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protoreflect"
)

// route is what an HTTP rule leaves to the query parameters.
type route struct {
	input protoreflect.MessageDescriptor
	// body is the field that the body has, or "*" for every field that is not
	// in the path.
	body string
}

// A router writes every variable with its pattern.
var bareVariable = regexp.MustCompile(`\{([^{}=]+)\}`)

// routes finds the rules of some services by their method and by their path as
// a router writes it.
func routes(services []protoreflect.ServiceDescriptor) map[string]route {
	found := map[string]route{}
	for _, service := range services {
		for i := range service.Methods().Len() {
			method := service.Methods().Get(i)
			rule, _ := proto.GetExtension(method.Options(), annotations.E_Http).(*annotations.HttpRule)
			for _, rule := range slices.Concat(rule.GetAdditionalBindings(), []*annotations.HttpRule{rule}) {
				verb, path := pathOf(rule)
				found[verb+" "+bareVariable.ReplaceAllString(path, "{$1=*}")] = route{method.Input(), rule.GetBody()}
			}
		}
	}
	return found
}

func pathOf(rule *annotations.HttpRule) (verb, path string) {
	switch pattern := rule.GetPattern().(type) {
	case *annotations.HttpRule_Get:
		return http.MethodGet, pattern.Get
	case *annotations.HttpRule_Post:
		return http.MethodPost, pattern.Post
	case *annotations.HttpRule_Put:
		return http.MethodPut, pattern.Put
	case *annotations.HttpRule_Patch:
		return http.MethodPatch, pattern.Patch
	case *annotations.HttpRule_Delete:
		return http.MethodDelete, pattern.Delete
	default:
		return rule.GetCustom().GetKind(), rule.GetCustom().GetPath()
	}
}

// strictQuery refuses a query parameter that would have no effect. The router
// ignores one, and a caller who has misspelled validate_only would never know.
// A route that somebody has registered by hand has no rule, and takes none.
func (s *Server[F]) strictQuery(services []protoreflect.ServiceDescriptor) runtime.Middleware {
	known := routes(services)
	return func(next runtime.HandlerFunc) runtime.HandlerFunc {
		return func(w http.ResponseWriter, r *http.Request, captured map[string]string) {
			pattern, _ := runtime.HTTPPattern(r.Context())
			rule := known[r.Method+" "+pattern.String()]
			query, err := url.ParseQuery(r.URL.RawQuery)
			for name := range query {
				if err == nil && !rule.takes(name, captured) {
					err = status.Error(codes.InvalidArgument, "")
				}
			}
			if err != nil {
				s.fail(r.Context(), w, status.Error(codes.InvalidArgument, ""))
				return
			}
			next(w, r, captured)
		}
	}
}

// takes reports whether a parameter sets a field that nothing else does. The
// names in it can be those of the fields or their JSON names.
func (r route) takes(parameter string, captured map[string]string) bool {
	if r.input == nil || r.body == "*" {
		return false
	}
	message := r.input
	var path []string
	for name := range strings.SplitSeq(parameter, ".") {
		if message == nil {
			return false
		}
		// The key of a map entry follows in brackets.
		name, _, _ = strings.Cut(name, "[")
		field := message.Fields().ByTextName(name)
		if field == nil {
			field = message.Fields().ByJSONName(name)
		}
		if field == nil {
			return false
		}
		path = append(path, string(field.Name()))
		message = nil
		if !field.IsMap() && !field.IsList() {
			message = field.Message()
		}
	}
	if path[0] == r.body {
		return false
	}
	_, inPath := captured[strings.Join(path, ".")]
	return !inPath
}
