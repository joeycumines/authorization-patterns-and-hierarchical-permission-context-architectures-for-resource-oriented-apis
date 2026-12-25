package main

import (
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strconv"
	"strings"
)

type kind uint8

const (
	kindBytes kind = iota
	kindNumber
	kindList
	kindCon
	kindSlot
	kindUpdate
)

// value is one value of a trace, as tests/supplemental/trace/val.rs writes it.
type value struct {
	// name is a constructor's or a function's name, or the digits of a number.
	name string
	text []byte
	args []value
	slot int
	kind kind
}

func con(name string, args ...value) value { return value{kind: kindCon, name: name, args: args} }
func text(s string) value                  { return value{kind: kindBytes, text: []byte(s)} }
func ok(v value) value                     { return con("Ok", v) }

// refused agrees with a refusal for any reason, and shows its own if the crate
// accepted the same input.
func refused(said value, reason string) value {
	if said.is("Err") {
		return con("Err", unstated)
	}
	return con("Err", text(reason))
}

// unstated stands for each part that this peer has no reading of.
var unstated = con("_")

// arg is an argument, or a value that matches nothing if there are too few.
func (v value) arg(i int) value {
	if i < len(v.args) {
		return v.args[i]
	}
	return value{kind: kindCon}
}

func (v value) is(name string) bool { return v.kind == kindCon && v.name == name }

// find returns every outermost constructor of that name.
func (v value) find(name string) []value {
	if v.is(name) {
		return []value{v}
	}
	var found []value
	for _, arg := range v.args {
		found = append(found, arg.find(name)...)
	}
	return found
}

func (v value) String() string {
	var out strings.Builder
	v.write(&out)
	return out.String()
}

func (v value) write(out *strings.Builder) {
	open, end := "(", ")"
	switch v.kind {
	case kindBytes:
		out.WriteByte('"')
		for _, b := range v.text {
			switch {
			case b == '"' || b == '\\':
				out.WriteByte('\\')
				out.WriteByte(b)
			case b >= 0x20 && b < 0x7f:
				out.WriteByte(b)
			default:
				fmt.Fprintf(out, `\x%02x`, b)
			}
		}
		out.WriteByte('"')
		return
	case kindNumber:
		out.WriteString(v.name)
		return
	case kindSlot, kindUpdate:
		mark := "#"
		if v.kind == kindUpdate {
			mark = "!"
		}
		out.WriteString(mark + strconv.Itoa(v.slot))
		return
	case kindCon:
		if len(v.args) == 0 {
			out.WriteString(v.name)
			return
		}
		open += v.name + " "
	case kindList:
		open, end = "[", "]"
	}
	out.WriteString(open)
	for i, arg := range v.args {
		if i > 0 {
			out.WriteByte(' ')
		}
		arg.write(out)
	}
	out.WriteString(end)
}

var errUnterminated = errors.New("unterminated value")

// parser reads the values on one line. Files come from fixtures.
type parser struct {
	fixtures string
	line     string
}

// call reads a line that holds a function and its arguments.
func (p *parser) call() (value, error) {
	args, err := p.until("")
	if err != nil {
		return value{}, err
	}
	if len(args) == 0 || args[0].kind != kindCon {
		return value{}, errors.New("a call has a name")
	}
	return con(args[0].name, args[1:]...), nil
}

// until reads values up to end, or up to the end of the line if it is empty.
func (p *parser) until(end string) ([]value, error) {
	var out []value
	for {
		p.line = strings.TrimLeft(p.line, " ")
		if p.line == "" {
			if end == "" {
				return out, nil
			}
			return nil, errUnterminated
		}
		if end != "" && strings.HasPrefix(p.line, end) {
			p.line = p.line[len(end):]
			return out, nil
		}
		next, err := p.value()
		if err != nil {
			return nil, err
		}
		out = append(out, next)
	}
}

func (p *parser) word() string {
	end := strings.IndexAny(p.line, " ()[]\"")
	if end < 0 {
		end = len(p.line)
	}
	word := p.line[:end]
	p.line = p.line[end:]
	return word
}

func (p *parser) value() (value, error) {
	p.line = strings.TrimLeft(p.line, " ")
	if p.line == "" {
		return value{}, errUnterminated
	}
	switch p.line[0] {
	case '"':
		quoted, err := p.quoted()
		return value{kind: kindBytes, text: quoted}, err
	case '[':
		p.line = p.line[1:]
		args, err := p.until("]")
		return value{kind: kindList, args: args}, err
	case '(':
		p.line = p.line[1:]
		name := p.word()
		args, err := p.until(")")
		if err != nil || name != "cat" {
			return con(name, args...), err
		}
		var joined []byte
		for _, arg := range args {
			joined = append(joined, arg.text...)
		}
		return value{kind: kindBytes, text: joined}, nil
	case '@':
		p.line = p.line[1:]
		name, err := p.quoted()
		if err != nil {
			return value{}, err
		}
		contents, err := os.ReadFile(filepath.Join(p.fixtures, filepath.Base(string(name))))
		return value{kind: kindBytes, text: contents}, err
	case '#', '!':
		token := p.word()
		slot, err := strconv.Atoi(token[1:])
		if token[0] == '!' {
			return value{kind: kindUpdate, slot: slot}, err
		}
		return value{kind: kindSlot, slot: slot}, err
	}
	token := p.word()
	if token == "" {
		return value{}, fmt.Errorf("unexpected %q", p.line[0])
	}
	if digits := strings.TrimPrefix(token, "-"); digits != "" && strings.Trim(digits, "0123456789") == "" {
		return value{kind: kindNumber, name: token}, nil
	}
	return con(token), nil
}

func (p *parser) quoted() ([]byte, error) {
	out := []byte{}
	for i := 1; i < len(p.line); i++ {
		switch b := p.line[i]; b {
		case '"':
			p.line = p.line[i+1:]
			return out, nil
		case '\\':
			i++
			if i < len(p.line) && p.line[i] != 'x' {
				out = append(out, p.line[i])
				continue
			}
			if i+2 >= len(p.line) {
				return nil, errUnterminated
			}
			hex, err := strconv.ParseUint(p.line[i+1:i+3], 16, 8)
			if err != nil {
				return nil, err
			}
			out = append(out, byte(hex))
			i += 2
		default:
			out = append(out, b)
		}
	}
	return nil, errUnterminated
}
