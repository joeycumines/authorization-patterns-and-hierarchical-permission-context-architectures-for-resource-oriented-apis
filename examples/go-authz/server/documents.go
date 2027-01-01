package server

import (
	"bytes"
	"net/http"
	"time"

	"example.com/authz"
)

// Descriptors serves what an API was interpreted from, for clients that
// interpret it themselves. It tells nothing about any caller.
func Descriptors(in *authz.Interpretation) http.Handler {
	return document("application/x-protobuf", in.Descriptors(), in.ETag)
}

// Manifest serves the interpretation itself, for browsers.
func Manifest(in *authz.Interpretation) http.Handler {
	return document("application/json", in.Manifest(), in.ETag)
}

// document serves something that only changes with a new release.
func document(contentType string, body []byte, etag string) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodGet && r.Method != http.MethodHead {
			w.Header().Set("Allow", "GET, HEAD")
			w.WriteHeader(http.StatusMethodNotAllowed)
			return
		}
		header := w.Header()
		header.Set("Cache-Control", "public, no-cache")
		header.Set("Content-Type", contentType)
		header.Set("ETag", etag)
		http.ServeContent(w, r, "", time.Time{}, bytes.NewReader(body))
	})
}
