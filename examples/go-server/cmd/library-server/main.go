// Library-server serves the example library by gRPC and by HTTP.
//
//	library-server -demo ../../tests/fixtures/library.mapping.json
//
// With -demo the library has a few books, and the people in the file are signed
// in with the tokens that it names, as in "Authorization: Bearer session-ada".
// What they can do follows from what the file says about them and from its
// bindings.
//
// Otherwise the bindings come from a file of their own, and callers bring tokens
// of an issuer or the keys of machines. With -local whoever can reach the server
// is its operator. SIGHUP has the files of bindings and machines read again.
package main

import (
	"context"
	"crypto/ed25519"
	"encoding/base64"
	"encoding/json/jsontext"
	"encoding/json/v2"
	"errors"
	"flag"
	"fmt"
	"log/slog"
	"net"
	"os"
	"os/signal"
	"syscall"
	"time"

	"example.com/authz"
	"example.com/library/internal/access"
	"example.com/library/internal/app"
	"example.com/library/internal/credentials"
	"example.com/library/internal/library"
)

type settings struct {
	grpc, http, database        string
	bindings, demo              string
	machines                    string
	issuer, issuerKey, audience string
	local                       bool
}

func main() {
	var s settings
	flag.StringVar(&s.grpc, "grpc", "127.0.0.1:8081", "address of the gRPC port")
	flag.StringVar(&s.http, "http", "127.0.0.1:8080", "address of the HTTP port, which has to be behind TLS unless it is local")
	flag.StringVar(&s.database, "database", "library.db", "file of the database")
	flag.StringVar(&s.bindings, "bindings", "", `JSON file with the roles of teams, as in {"teams": [{"team": "inspectors", "role": "reader", "scope": ""}]}`)
	flag.StringVar(&s.demo, "demo", "", "JSON file with people to sign in and with bindings; it also replaces the contents by a few books")
	flag.StringVar(&s.machines, "machines", "", `JSON file with the branch of each machine by the SHA-256 of its key, as in {"ba78…": "north"}`)
	flag.StringVar(&s.issuer, "issuer", "", "issuer of delegated tokens; none are accepted without one")
	flag.StringVar(&s.issuerKey, "issuer-key", "", "Ed25519 public key of the issuer, in base64")
	flag.StringVar(&s.audience, "audience", "https://library.example", "audience that a delegated token has to name")
	flag.BoolVar(&s.local, "local", false, "take whoever brings no credentials for the operator, and calls from this computer only")
	flag.Parse()
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	defer stop()
	if err := run(ctx, s, slog.New(slog.NewTextHandler(os.Stderr, nil))); err != nil {
		fmt.Fprintln(os.Stderr, "library-server:", err)
		os.Exit(1)
	}
}

func run(ctx context.Context, s settings, logger *slog.Logger) (err error) {
	db, err := library.Open(ctx, s.database)
	if err != nil {
		return err
	}
	defer func() { err = errors.Join(err, db.Close()) }()
	config := app.Config{DB: db, Logger: logger, IsLocal: s.local}
	if s.machines != "" {
		config.Machines = &credentials.Machines{}
	}
	if s.issuer != "" {
		key, err := base64.StdEncoding.DecodeString(s.issuerKey)
		if err != nil || len(key) != ed25519.PublicKeySize {
			return errors.New("-issuer-key is not an Ed25519 public key in base64")
		}
		config.Delegated = &credentials.Delegated{Key: key, Issuer: s.issuer, Audience: s.audience}
	}
	read := func() ([]byte, error) { return os.ReadFile(s.bindings) }
	if s.demo != "" {
		if read, err = demonstrate(ctx, s.demo, &config); err != nil {
			return err
		}
	}
	native, err := net.Listen("tcp", s.grpc)
	if err != nil {
		return err
	}
	web, err := net.Listen("tcp", s.http)
	if err != nil {
		return errors.Join(err, native.Close())
	}
	server, err := app.New(config)
	if err != nil {
		return errors.Join(err, native.Close(), web.Close())
	}
	// What is wrong with one file does not keep the other from being read.
	load := func() error {
		machines := s.readMachines(config.Machines)
		bindings, err := read()
		if err == nil {
			err = server.Publish(ctx, bindings)
		}
		return errors.Join(machines, err)
	}
	if err := load(); err != nil {
		return errors.Join(err, native.Close(), web.Close(), server.Close())
	}
	go reload(ctx, load, logger)
	logger.InfoContext(ctx, "serving", "grpc", native.Addr().String(), "http", web.Addr().String())
	return server.Serve(ctx, native, web)
}

func (s *settings) readMachines(machines *credentials.Machines) error {
	if s.machines == "" {
		return nil
	}
	var branches map[string]string
	if err := readFile(s.machines, &branches, authz.ParseStrict); err != nil {
		return err
	}
	machines.Set(branches)
	return nil
}

func readFile(path string, into any, parse func(data []byte, into any) error) error {
	data, err := os.ReadFile(path)
	if err != nil {
		return err
	}
	if err := parse(data, into); err != nil {
		return fmt.Errorf("%s: %w", path, err)
	}
	return nil
}

// demonstrate fills the library and signs in the people of a file for a day.
// A directory in memory stands in for their identity provider. It returns how
// the bindings of the file are read.
func demonstrate(ctx context.Context, path string, config *app.Config) (func() ([]byte, error), error) {
	// The file says more than this, for the tests.
	type demonstration struct {
		SignIns  map[string]jsontext.Value `json:"signIns"`
		Bindings jsontext.Value            `json:"bindings"`
	}
	parse := func(data []byte, into any) error { return json.Unmarshal(data, into) }
	var file demonstration
	if err := readFile(path, &file, parse); err != nil {
		return nil, err
	}
	directory := &credentials.Directory{}
	for token, text := range file.SignIns {
		facts, err := access.ReadFacts(text, time.Now().Add(24*time.Hour))
		if err != nil {
			return nil, fmt.Errorf("%s: %s: %w", path, token, err)
		}
		directory.SignIn(token, facts)
	}
	config.Provider, config.Former = directory, directory
	read := func() ([]byte, error) {
		var file demonstration
		err := readFile(path, &file, parse)
		return file.Bindings, err
	}
	return read, library.Fill(ctx, config.DB, library.Demo())
}

// reload reads the files again at each SIGHUP. Whatever is not valid leaves in
// force what was there before.
func reload(ctx context.Context, load func() error, logger *slog.Logger) {
	hangups := make(chan os.Signal, 1)
	signal.Notify(hangups, syscall.SIGHUP)
	defer signal.Stop(hangups)
	for {
		select {
		case <-ctx.Done():
			return
		case <-hangups:
		}
		if err := load(); err != nil {
			logger.ErrorContext(ctx, "not all files could be read again", "error", err)
			continue
		}
		logger.InfoContext(ctx, "the files are in force as they are now")
	}
}
