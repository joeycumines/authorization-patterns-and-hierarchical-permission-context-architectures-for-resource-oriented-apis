// Library-peer runs the library's handlers on the same gate, engine and ports as
// the library server, for a program that checks them from the outside. It reads
// one JSON request on each line and answers with one line.
//
// What differs is who says what a caller may do. Here the program that checks
// does, with each call, so that it can try whatever a mapping could come to. The
// mapping of the library server has tests of its own.
//
// A deployment has a policy and what the library holds. A call has the caller,
// the method and the bytes of the message, or the HTTP request. The answer is
// what the client of that port gets. The peer is not told what is expected,
// and it states nothing but what the server did.
package main

import (
	"bufio"
	"context"
	"database/sql"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"log/slog"
	"net"
	"net/http"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/encoding"
	"google.golang.org/grpc/mem"
	"google.golang.org/grpc/metadata"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/encoding/protojson"
	"google.golang.org/protobuf/proto"

	"example.com/authz"
	"example.com/authz/authn"
	"example.com/authz/gate"
	"example.com/authz/server"
	pb "example.com/library/internal/gen/library/v1"
	"example.com/library/internal/library"
)

// Version is that of the exchange described here.
const Version = 2

type request struct {
	Hello  *struct{} `json:"hello"`
	Deploy *deploy   `json:"deploy"`
	Call   *call     `json:"call"`
}

// deploy replaces the policy and, if there are shelves, all that the library
// holds.
type deploy struct {
	Policy  json.RawMessage   `json:"policy"`
	Shelves []string          `json:"shelves"`
	Books   []json.RawMessage `json:"books"`
	// Revision is the number of the policy in the store.
	Revision uint64 `json:"revision"`
}

// caller is who calls. Its grants are those of the policy, or its own instead of
// them, or both if it has a supplement.
type caller struct {
	Ceiling        *authz.Ceiling        `json:"ceiling"`
	Subject        string                `json:"subject"`
	ScopedCeilings []authz.ScopedCeiling `json:"scopedCeilings"`
	Grants         []authz.Grant         `json:"grants"`
	// Lifetime is how many seconds the credential holds from now on.
	Lifetime   int  `json:"lifetime"`
	Supplement bool `json:"supplement"`
}

// call has a message for the gRPC port, or a path for the HTTP port.
type call struct {
	RPC     string `json:"rpc"`
	Verb    string `json:"verb"`
	Path    string `json:"path"`
	Body    string `json:"body"`
	Message []byte `json:"message"`
	Caller  caller `json:"caller"`
}

type answer struct {
	// OutOfScope says why the server need not take the request.
	OutOfScope string `json:"outOfScope,omitempty"`
	Hello      *hello `json:"hello,omitempty"`
	Error      string `json:"error,omitempty"`  // why the policy was refused
	Body       string `json:"body,omitempty"`   // of the HTTP response
	Status     []byte `json:"status,omitempty"` // google.rpc.Status of a failed gRPC call
	Message    []byte `json:"message,omitzero"` // the response to a gRPC call
	Code       int    `json:"code,omitempty"`   // of the HTTP response
}

type hello struct {
	Name         string   `json:"name"`
	Profile      string   `json:"profile"`
	Capabilities []string `json:"capabilities"`
	Version      int      `json:"version"`
}

func main() {
	if err := run(os.Stdin, os.Stdout); err != nil {
		fmt.Fprintln(os.Stderr, "library-peer:", err)
		os.Exit(1)
	}
}

// maxMessage is what a gRPC server takes unless it is told otherwise.
const maxMessage = 4 << 20

// brought are the facts about a caller, which are that it may do what it says.
type brought struct {
	expiry time.Time
	Caller caller
}

// callers knows the tokens that the peer has made.
type callers struct{ known sync.Map }

func (c *callers) Authenticate(_ context.Context, credentials authn.Credentials) (*brought, bool, error) {
	if facts, ok := c.known.Load(credentials.Token); ok {
		return facts.(*brought), true, nil
	}
	return nil, false, nil
}

// take is a mapping that believes its caller. No service can have that one.
func take(b *brought) (*authz.Caller, error) {
	return &authz.Caller{
		Subject: b.Caller.Subject, Expiry: b.expiry, Ceiling: b.Caller.Ceiling, ScopedCeilings: b.Caller.ScopedCeilings,
		Grants: b.Caller.Grants, Stored: b.Caller.Grants == nil || b.Caller.Supplement,
	}, nil
}

// peer is one server and its clients.
type peer struct {
	server  *server.Server[*brought]
	service *library.Service
	api     *authz.Interpretation
	db      *sql.DB
	conn    *grpc.ClientConn
	url     string
	callers callers
	calls   int
}

func run(in io.Reader, out io.Writer) (err error) {
	ctx, stop := context.WithCancel(context.Background())
	defer stop()
	directory, err := os.MkdirTemp("", "library-peer")
	if err != nil {
		return err
	}
	defer func() { err = errors.Join(err, os.RemoveAll(directory)) }()
	db, err := library.Open(ctx, filepath.Join(directory, "library.db"))
	if err != nil {
		return err
	}
	defer func() { err = errors.Join(err, db.Close()) }()
	api, err := library.API()
	if err != nil {
		return err
	}
	p := &peer{db: db, api: api, service: library.New(db)}
	chain := authn.Chain[*brought]{&p.callers}
	srv, err := server.New(library.Configure(p.service, api, server.Config[*brought]{
		Native: chain, Web: chain, Logger: slog.New(slog.DiscardHandler),
	}))
	if err != nil {
		return err
	}
	native, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		return errors.Join(err, srv.Close())
	}
	web, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		return errors.Join(err, native.Close(), srv.Close())
	}
	served := make(chan error, 1)
	go func() { served <- srv.Serve(ctx, native, web) }()
	p.server, p.url = srv, "http://"+web.Addr().String()
	p.conn, err = grpc.NewClient(native.Addr().String(), grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		return err
	}
	lines := bufio.NewReader(in)
	encoder := json.NewEncoder(out)
	encoder.SetEscapeHTML(false)
	for {
		line, err := lines.ReadBytes('\n')
		if errors.Is(err, io.EOF) && len(line) == 0 {
			break
		}
		if err != nil {
			return err
		}
		var r request
		if err := json.Unmarshal(line, &r); err != nil {
			return err
		}
		a, err := p.answer(ctx, &r)
		if err != nil {
			return err
		}
		if err := encoder.Encode(a); err != nil {
			return err
		}
	}
	err = p.conn.Close()
	stop()
	return errors.Join(err, <-served)
}

func (p *peer) answer(ctx context.Context, r *request) (*answer, error) {
	switch {
	case r.Hello != nil:
		return &answer{Hello: &hello{
			Name: "go-server", Profile: "server", Version: Version,
			Capabilities: []string{"enforcement", "projection", "scoped-claims", "revisions", "field-guards", "own-grants", "grpc", "http"},
		}}, nil
	case r.Deploy != nil:
		return p.deploy(ctx, r.Deploy)
	case r.Call != nil && r.Call.Path != "":
		return p.callHTTP(ctx, r.Call)
	case r.Call != nil:
		return p.callNative(ctx, r.Call)
	default:
		return nil, errors.New("the request asks for nothing")
	}
}

func (p *peer) deploy(ctx context.Context, d *deploy) (*answer, error) {
	if d.Shelves != nil {
		contents := library.Contents{Shelves: d.Shelves}
		for _, text := range d.Books {
			book := &pb.Book{}
			if err := protojson.Unmarshal(text, book); err != nil {
				return nil, err
			}
			contents.Books = append(contents.Books, book)
		}
		if err := library.Fill(ctx, p.db, contents); err != nil {
			return nil, err
		}
	}
	policy, err := authz.ParsePolicy(d.Policy)
	if err != nil {
		return &answer{Error: err.Error()}, nil
	}
	engine, err := p.service.Engine(p.api, policy, authz.WithLogger(slog.New(slog.DiscardHandler)), authz.WithRevision(authz.Revision{Authority: "library", Epoch: 1, Number: d.Revision}))
	if err != nil {
		return &answer{Error: err.Error()}, nil
	}
	return &answer{}, p.server.Deploy(gate.Deployment[*brought]{Engine: engine, Caller: take})
}

// token returns credentials that the server knows this caller by.
func (p *peer) token(c *caller) string {
	p.calls++
	token := strconv.Itoa(p.calls)
	p.callers.known.Clear()
	facts := &brought{time.Now().Add(time.Duration(c.Lifetime) * time.Second), *c}
	facts.Caller.Lifetime = 0 // It says nothing about the caller's rights.
	p.callers.known.Store(token, facts)
	return token
}

// bytesCodec sends and receives messages as they are.
type bytesCodec struct{ encoding.CodecV2 }

func (bytesCodec) Marshal(message any) (mem.BufferSlice, error) {
	return mem.BufferSlice{mem.SliceBuffer(*message.(*[]byte))}, nil
}

func (bytesCodec) Unmarshal(data mem.BufferSlice, message any) error {
	copied := make([]byte, data.Len()) // not nil, as there is a message
	data.CopyTo(copied)
	*message.(*[]byte) = copied
	return nil
}

func (p *peer) callNative(ctx context.Context, c *call) (*answer, error) {
	ctx, stop := context.WithTimeout(metadata.AppendToOutgoingContext(ctx, "authorization", "Bearer "+p.token(&c.Caller)), time.Minute)
	defer stop()
	if len(c.Message) > maxMessage {
		return &answer{OutOfScope: "gRPC takes no message of this size"}, nil
	}
	a := &answer{}
	var err error
	codec := grpc.ForceCodecV2(bytesCodec{encoding.GetCodecV2("proto")})
	if !strings.HasSuffix(c.RPC, "/WatchBook") {
		err = p.conn.Invoke(ctx, "/"+c.RPC, &c.Message, &a.Message, codec)
	} else {
		// The first message of the stream, or why there is none.
		var stream grpc.ClientStream
		stream, err = p.conn.NewStream(ctx, &grpc.StreamDesc{ServerStreams: true}, "/"+c.RPC, codec)
		if err == nil {
			err = errors.Join(stream.SendMsg(&c.Message), stream.CloseSend())
		}
		if err == nil {
			err = stream.RecvMsg(&a.Message)
		}
	}
	if err != nil {
		a.Message = nil
		a.Status, err = proto.Marshal(status.Convert(err).Proto())
	}
	return a, err
}

func (p *peer) callHTTP(ctx context.Context, c *call) (*answer, error) {
	r, err := http.NewRequestWithContext(ctx, c.Verb, p.url, strings.NewReader(c.Body))
	if err != nil {
		return nil, err
	}
	r.URL.Opaque = c.Path
	r.Header.Set("Authorization", "Bearer "+p.token(&c.Caller))
	response, err := http.DefaultClient.Do(r)
	if err != nil {
		return nil, err
	}
	defer response.Body.Close()
	if strings.HasSuffix(c.Path, ":watch") && response.StatusCode == http.StatusOK {
		line, err := bufio.NewReader(response.Body).ReadString('\n')
		return &answer{Code: response.StatusCode, Body: line}, err
	}
	body, err := io.ReadAll(response.Body)
	return &answer{Code: response.StatusCode, Body: string(body)}, err
}
