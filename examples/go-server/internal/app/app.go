// Package app puts the library server together: who its callers can be, what
// they come to, and the handlers.
package app

import (
	"context"
	"crypto/sha256"
	"database/sql"
	"encoding/hex"
	"io"
	"log/slog"
	"os"
	"sync"

	"example.com/authz"
	"example.com/authz/authn"
	"example.com/authz/gate"
	"example.com/authz/server"
	"example.com/library/internal/access"
	"example.com/library/internal/credentials"
	"example.com/library/internal/library"
)

// Config is what a server cannot find out by itself. Every way to authenticate
// that is missing here is one that the server does not accept.
type Config struct {
	DB *sql.DB
	// Provider knows the sessions of people.
	Provider credentials.Issuer
	// Former knows those of the catalogue that the library has had before.
	Former credentials.Issuer
	// Delegated accepts agents that act for somebody.
	Delegated *credentials.Delegated
	// Machines knows the devices of the branches. They can use the gRPC port only.
	Machines *credentials.Machines
	Logger   *slog.Logger
	// IsLocal makes whoever brings no credentials the operator, and has the server
	// take calls from its own computer only.
	IsLocal bool
}

// Server is the library server.
type Server struct {
	*server.Server[access.Facts]
	api        *authz.Interpretation
	service    *library.Service
	config     Config
	release    string
	publishing sync.Mutex
}

// New prepares a server. It refuses every call until [Server.Publish] has given
// it the first bindings.
func New(config Config) (*Server, error) {
	api, err := library.API()
	if err != nil {
		return nil, err
	}
	release, err := program()
	if err != nil {
		return nil, err
	}
	s := &Server{api: api, service: library.New(config.DB), config: config, release: release}
	// The tables of the release are wrong for everybody or for nobody, so it
	// is better not to start.
	engine, err := s.service.Engine(api, access.Policy())
	if err != nil {
		return nil, err
	}
	if err := access.Check(engine); err != nil {
		return nil, err
	}
	s.Server, err = server.New(library.Configure(s.service, api, server.Config[access.Facts]{
		Native: s.chain(true), Web: s.chain(false), Logger: config.Logger, IsLocal: config.IsLocal,
	}))
	return s, err
}

// program returns the digest of this executable. What callers come to depends on
// its tables and on its code, so another one starts with a revision of its own.
func program() (string, error) {
	path, err := os.Executable()
	if err != nil {
		return "", err
	}
	file, err := os.Open(path)
	if err != nil {
		return "", err
	}
	defer file.Close()
	digest := sha256.New()
	if _, err := io.Copy(digest, file); err != nil {
		return "", err
	}
	return hex.EncodeToString(digest.Sum(nil)), nil
}

// chain returns the ways to authenticate on a port, in their order. An agent's
// token says who it is for, so it comes before a session. No credentials at all
// come last.
func (s *Server) chain(isNative bool) authn.Chain[access.Facts] {
	var chain authn.Chain[access.Facts]
	if s.config.Delegated != nil {
		chain = append(chain, s.config.Delegated)
	}
	if s.config.Provider != nil {
		chain = append(chain, &credentials.Opaque{Issuer: s.config.Provider, Prefix: "session-", Cookie: true})
	}
	if s.config.Former != nil {
		chain = append(chain, &credentials.Opaque{Issuer: s.config.Former, Prefix: "former-"})
	}
	if isNative && s.config.Machines != nil {
		chain = append(chain, s.config.Machines)
	}
	if s.config.IsLocal {
		chain = append(chain, credentials.Local{})
	}
	return chain
}

// Publish stores bindings and puts them into force, for all calls that begin
// after it and for every open stream. If anything is wrong with them, those
// before stay.
func (s *Server) Publish(ctx context.Context, document []byte) error {
	// The bindings with the higher revision have to be those that stay.
	s.publishing.Lock()
	defer s.publishing.Unlock()
	bindings, err := access.ParseBindings(document)
	if err != nil {
		return err
	}
	draft, err := s.service.Engine(s.api, access.Policy())
	if err != nil {
		return err
	}
	if err := bindings.Check(draft); err != nil {
		return err
	}
	revision, err := library.Publish(ctx, s.config.DB, s.release, document)
	if err != nil {
		return err
	}
	engine, err := s.service.Engine(s.api, access.Policy(), authz.WithRevision(revision), authz.WithLogger(s.config.Logger))
	if err != nil {
		return err
	}
	return s.Deploy(gate.Deployment[access.Facts]{Engine: engine, Caller: func(facts access.Facts) (*authz.Caller, error) {
		caller, ignored, err := bindings.Caller(facts)
		if len(ignored) > 0 {
			s.config.Logger.Warn("facts about a caller have no effect", "subject", caller.Subject, "ignored", ignored)
		}
		return caller, err
	}})
}
