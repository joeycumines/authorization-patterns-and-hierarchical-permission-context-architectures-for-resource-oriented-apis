// Command wire-peer checks the Protobuf, ProtoJSON and HTTP readings in fuzz
// traces with protobuf-go and vanguard-go. It reads a call and then the
// crate's value, each on a line, and answers `= value`. The answer holds `_`
// for each part that the libraries say nothing about.
package main

import (
	"bufio"
	"errors"
	"fmt"
	"io"
	"os"
	"strings"
)

func main() {
	if len(os.Args) != 3 {
		fmt.Fprintln(os.Stderr, "usage: wire-peer <context descriptor set> <fixtures>")
		os.Exit(2)
	}
	set, err := os.ReadFile(os.Args[1])
	if err == nil {
		var made *peer
		if made, err = newPeer(set, os.Args[2]); err == nil {
			err = made.serve(os.Stdin, os.Stdout)
		}
	}
	if err != nil {
		fmt.Fprintln(os.Stderr, "wire-peer:", err)
		os.Exit(1)
	}
}

type peer struct {
	contexts contexts
	// slots holds the descriptors behind each catalog, store and server.
	slots map[int]*schema
	// sets holds the descriptor sets that were already read.
	sets     map[string]*schema
	routes   map[string]*route
	fixtures string
}

func newPeer(set []byte, fixtures string) (*peer, error) {
	services, err := newSchema(set)
	if err != nil {
		return nil, err
	}
	return &peer{
		contexts: contexts{services},
		slots:    map[int]*schema{},
		sets:     map[string]*schema{},
		routes:   map[string]*route{},
		fixtures: fixtures,
	}, nil
}

func (p *peer) serve(in io.Reader, out io.Writer) error {
	lines, answers := bufio.NewReader(in), bufio.NewWriter(out)
	next := func() (string, error) {
		line, err := lines.ReadString('\n')
		return strings.TrimSuffix(line, "\n"), err
	}
	for {
		line, err := next()
		if errors.Is(err, io.EOF) {
			return nil
		}
		if err != nil {
			return err
		}
		if line == "reset" {
			clear(p.slots)
			clear(p.routes)
			continue
		}
		told, err := next()
		if err != nil {
			return err
		}
		answer, err := p.answer(line, told)
		if err != nil {
			fmt.Fprintf(answers, "! %q\n", err)
		} else {
			fmt.Fprintf(answers, "= %s\n", answer)
		}
		if err := answers.Flush(); err != nil {
			return err
		}
	}
}

// answer reads a call and the value the crate gave it.
func (p *peer) answer(line, told string) (value, error) {
	call, err := (&parser{fixtures: p.fixtures, line: line}).call()
	if err != nil {
		return value{}, err
	}
	said, err := (&parser{fixtures: p.fixtures, line: strings.TrimPrefix(told, "= ")}).value()
	if err != nil {
		return value{}, err
	}
	// A call whose value only borrows from its arguments is marked with `&`.
	call.name = strings.TrimPrefix(call.name, "&")
	switch call.name {
	case "context::Query::encode_protobuf", "context::Response::encode_protobuf":
		return p.contexts.encoded(call.arg(0), formBinary, said), nil
	case "context::Query::encode_protojson", "context::Response::encode_protojson":
		return p.contexts.encoded(call.arg(0), formJSON, said), nil
	case "context::Query::decode_protobuf":
		return p.contexts.decoded(queryName, formBinary, call.arg(0).text, said), nil
	case "context::Query::decode_protojson":
		return p.contexts.decoded(queryName, formJSON, call.arg(0).text, said), nil
	case "context::Response::decode_protobuf":
		return p.contexts.decoded(responseName, formBinary, call.arg(0).text, said), nil
	case "context::Response::decode_protojson":
		return p.contexts.decoded(responseName, formJSON, call.arg(0).text, said), nil
	case "descriptor::Catalog::interpret":
		p.interpret(call, line, said)
	case "store::Store::new", "server::Server::register":
		if said.is("Ok") {
			p.slots[said.arg(0).slot] = p.schema(call.arg(0))
		}
	case "server::Pin::authorize":
		if known := p.schema(call.arg(0)); known != nil {
			return known.body(call.arg(1), said), nil
		}
	case "request::gateway::Gateway::new":
		return p.route(call, said), nil
	case "request::gateway::Gateway::normalize":
		if route := p.routes[call.arg(0).String()]; route != nil {
			return route.normalized(call.arg(1).name, string(call.arg(2).text), call.arg(3).text, len(call.arg(4).args) > 0, said), nil
		}
	}
	return unstated, nil
}

// interpret keeps the descriptors of a catalog. The library refuses some that
// the crate reads, such as a file that does not import what it uses. Nothing
// is stated about those.
func (p *peer) interpret(call value, line string, said value) {
	if !said.is("Ok") {
		return
	}
	set, known := p.sets[line]
	if !known {
		set, _ = newSchema(call.arg(0).text)
		if len(p.sets) > 64 {
			clear(p.sets)
		}
		p.sets[line] = set
	}
	p.slots[said.arg(0).slot] = set
}

// schema returns the descriptors behind an object, or nil if they are unknown.
// The first argument of a call that borrows from an object is that object.
func (p *peer) schema(v value) *schema {
	for v.kind == kindCon && len(v.args) > 0 {
		v = v.args[0]
	}
	if v.kind != kindSlot {
		return nil
	}
	return p.slots[v.slot]
}

// route checks that both sides take the same routes.
func (p *peer) route(call, said value) value {
	known, template := p.schema(call.arg(0)), string(call.arg(3).text)
	if known == nil {
		return unstated
	}
	verb, body := call.arg(2).name, call.arg(4)
	made, err := known.newRoute(string(call.arg(1).text), verb, template, body)
	if err == nil {
		p.routes[call.String()] = made
	}
	switch {
	case openRoute(template, body):
		return unstated
	case err != nil:
		return refused(said, err.Error())
	case body.is("some") && (verb == "Get" || verb == "Delete"):
		return refused(said, "a body for "+verb+" (AIP-131, AIP-135)")
	}
	return ok(unstated)
}
