package server

import (
	"context"
	"encoding/json"
	"net/http"
	"net/url"
	"strings"
	"unicode/utf8"

	"github.com/grpc-ecosystem/grpc-gateway/v2/runtime"
	"google.golang.org/genproto/googleapis/rpc/code"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/encoding/protojson"
	"google.golang.org/protobuf/reflect/protoreflect"

	"example.com/authz/authn"
)

// SessionCookie has the token of a signed-in browser.
const SessionCookie = "__Host-session"

// mux returns the router that turns HTTP requests into calls of these services.
// Whatever it refuses by itself looks like a refusal of the gate.
func (s *Server[F]) mux(services []protoreflect.ServiceDescriptor) *runtime.ServeMux {
	strict := &runtime.JSONPb{UnmarshalOptions: protojson.UnmarshalOptions{DiscardUnknown: false}}
	nothing := func(string) (string, bool) { return "", false }
	return runtime.NewServeMux(
		runtime.WithMarshalerOption(runtime.MIMEWildcard, strict),
		runtime.WithUnescapingMode(runtime.UnescapingModeAllExceptSlash),
		runtime.WithDisableHTTPMethodOverride(),
		runtime.WithDisablePathLengthFallback(),
		runtime.WithMiddlewares(s.strictQuery(services)),
		// No header of a client becomes metadata, and no metadata a header.
		runtime.WithIncomingHeaderMatcher(nothing),
		runtime.WithOutgoingHeaderMatcher(nothing),
		runtime.WithErrorHandler(func(ctx context.Context, _ *runtime.ServeMux, _ runtime.Marshaler, w http.ResponseWriter, _ *http.Request, err error) {
			s.fail(ctx, w, err)
		}),
		runtime.WithStreamErrorHandler(func(ctx context.Context, err error) *status.Status {
			return s.gate.Tell(ctx, err)
		}),
		runtime.WithRoutingErrorHandler(func(ctx context.Context, _ *runtime.ServeMux, _ runtime.Marshaler, w http.ResponseWriter, _ *http.Request, httpStatus int) {
			if httpStatus == http.StatusBadRequest {
				s.fail(ctx, w, status.Error(codes.InvalidArgument, ""))
				return
			}
			// There is no such method, or not at this path (§4.3).
			s.fail(ctx, w, s.gate.Unknown())
		}),
	)
}

// protect puts in front of a router what every request has to pass before it
// is routed: a bounded body and a caller.
func (s *Server[F]) protect(router http.Handler) http.Handler {
	crossOrigin := http.NewCrossOriginProtection()
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if err := crossOrigin.Check(r); err != nil || s.config.IsLocal && (!isLocal(r.Host) || isForeign(r)) {
			s.fail(r.Context(), w, s.gate.Unknown())
			return
		}
		credentials, err := credentialsOf(r)
		if err != nil {
			s.fail(r.Context(), w, s.gate.Unauthenticated(r.Context(), err))
			return
		}
		ctx, err := s.gate.Attach(r.Context(), s.config.Web, credentials)
		if err != nil {
			s.fail(r.Context(), w, err)
			return
		}
		r = r.Clone(ctx)
		// The router would copy them into the metadata of the call.
		r.Header.Del("Authorization")
		r.Header.Del("Cookie")
		r.Body = http.MaxBytesReader(w, r.Body, MaxBody)
		router.ServeHTTP(w, r)
	})
}

// isForeign reports whether a browser sends this for the page of another site. A
// local server has no credentials that the page would lack, so it takes nothing
// from one, not even what only reads.
func isForeign(r *http.Request) bool {
	switch r.Header.Get("Sec-Fetch-Site") {
	case "", "none", "same-origin":
		origin := r.Header.Get("Origin")
		return origin != "" && origin != "http://"+r.Host && origin != "https://"+r.Host
	default:
		return true
	}
}

// credentialsOf reads the header, and the cookie only if there is none. A
// browser adds the cookie by itself to whatever a page asks for.
func credentialsOf(r *http.Request) (authn.Credentials, error) {
	credentials, err := authn.Bearer(r.Header.Values("Authorization"))
	if err != nil || credentials.Token != "" {
		return credentials, err
	}
	// net/http leaves out a cookie that it cannot read. A session that is wrong is
	// not as if it were missing.
	var sessions []string
	for _, header := range r.Header.Values("Cookie") {
		for cookie := range strings.SplitSeq(header, ";") {
			if name, value, _ := strings.Cut(cookie, "="); strings.TrimSpace(name) == SessionCookie {
				sessions = append(sessions, strings.TrimSpace(value))
			}
		}
	}
	switch {
	case len(sessions) == 0:
		return credentials, nil
	case len(sessions) == 1 && sessions[0] != "" && utf8.ValidString(sessions[0]):
		return authn.Credentials{Cookie: sessions[0]}, nil
	default:
		return credentials, authn.ErrRefused
	}
}

// guard refuses paths that two readers could split or resolve differently
// (§3.4). It sees the path as it was sent, before anything has cleaned it.
func (s *Server[F]) guard(next http.Handler) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("X-Content-Type-Options", "nosniff")
		w.Header().Set("Cache-Control", "no-store")
		if !hasOneReading(r.RequestURI) {
			s.fail(r.Context(), w, status.Error(codes.InvalidArgument, ""))
			return
		}
		next.ServeHTTP(w, r)
	})
}

func hasOneReading(uri string) bool {
	path, _, _ := strings.Cut(uri, "?")
	path, absolute := strings.CutPrefix(path, "/")
	if !absolute {
		return false
	}
	for segment := range strings.SplitSeq(path, "/") {
		text, err := url.PathUnescape(segment)
		if err != nil || text == "" || text == "." || text == ".." || strings.ContainsAny(text, `/\`) || !utf8.ValidString(text) {
			return false
		}
	}
	return true
}

// fail answers with an error in the form of AIP-193.
func (s *Server[F]) fail(ctx context.Context, w http.ResponseWriter, err error) {
	st := s.gate.Tell(ctx, err)
	httpStatus := runtime.HTTPStatusFromCode(st.Code())
	body, err := marshalError(st, httpStatus)
	if err != nil {
		s.config.Logger.ErrorContext(ctx, "an error could not be written", "error", err)
		httpStatus = http.StatusInternalServerError
	}
	w.Header().Set("Content-Type", "application/json")
	if st.Code() == codes.Unauthenticated {
		w.Header().Set("WWW-Authenticate", "Bearer")
	}
	w.WriteHeader(httpStatus)
	// The client has gone if this fails.
	_, _ = w.Write(body)
}

func marshalError(st *status.Status, httpStatus int) ([]byte, error) {
	details := make([]json.RawMessage, 0, len(st.Proto().GetDetails()))
	for _, detail := range st.Proto().GetDetails() {
		text, err := protojson.Marshal(detail)
		if err != nil {
			return nil, err
		}
		details = append(details, text)
	}
	return json.Marshal(map[string]any{"error": map[string]any{
		"code": httpStatus, "message": st.Message(), "status": code.Code(st.Code()).String(), "details": details,
	}})
}
