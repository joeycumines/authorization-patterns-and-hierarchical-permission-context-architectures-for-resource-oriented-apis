package main

import (
	"encoding/json"
	"fmt"
	"regexp"
	"strconv"

	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protoreflect"
	"google.golang.org/protobuf/types/dynamicpb"
)

// fields says what to set in a message: scalars, slices, and fields again for
// a message.
type fields map[protoreflect.Name]any

func fill(message protoreflect.Message, set fields) {
	for name, part := range set {
		field := message.Descriptor().Fields().ByName(name)
		switch part := part.(type) {
		case fields:
			fill(message.Mutable(field).Message(), part)
		case []fields:
			list := message.Mutable(field).List()
			for _, one := range part {
				fill(list.AppendMutable().Message(), one)
			}
		case []string:
			list := message.Mutable(field).List()
			for _, one := range part {
				list.Append(protoreflect.ValueOfString(one))
			}
		default:
			message.Set(field, protoreflect.ValueOf(part))
		}
	}
}

func number[T int32 | int64 | protoreflect.EnumNumber](v value, bits int) T {
	n, err := strconv.ParseInt(v.name, 10, bits)
	if err != nil {
		panic(fmt.Sprintf("%s is not a %d-bit number", v, bits))
	}
	return T(n)
}

func each[T any](list value, one func(value) T) []T {
	out := make([]T, len(list.args))
	for i, arg := range list.args {
		out[i] = one(arg)
	}
	return out
}

func enum(v value, names ...string) protoreflect.EnumNumber {
	for i, name := range names {
		if v.is(name) {
			return protoreflect.EnumNumber(i + 1)
		}
	}
	panic(v.String() + " is not one of the values")
}

func profile(v value) protoreflect.EnumNumber { return enum(v, "GrantShaped", "ScopedClaims") }

func anchor(name value) fields {
	if resource := string(name.arg(0).text); resource != "" {
		return fields{"resource": resource}
	}
	return fields{"service_root": fields{}}
}

func scope(v value) fields {
	if v.is("Collection") {
		return fields{"collection": string(v.arg(0).arg(0).text)}
	}
	return anchor(v.arg(0))
}

func claim(v value) fields {
	return fields{
		"scope":   scope(v.arg(0)),
		"key_set": number[int32](v.arg(1), 32),
		"kind":    enum(v.arg(2), "Allow", "Deny", "Conditional"),
		"holes":   each(v.arg(3), scope),
	}
}

func context(v value) fields {
	return fields{
		"anchor":              anchor(v.arg(0)),
		"requested_anchors":   each(v.arg(1), anchor),
		"claims":              each(v.arg(2), claim),
		"descendants_omitted": v.arg(3).is("true"),
	}
}

func keySet(v value) fields {
	return fields{
		"id":   number[int32](v.arg(0), 32),
		"keys": each(v.arg(1), func(key value) string { return string(key.text) }),
	}
}

func query(v value) fields {
	return fields{
		"service":            string(v.arg(0).text),
		"anchors":            each(v.arg(1), anchor),
		"max_profile":        profile(v.arg(2)),
		"min_snapshot_token": string(v.arg(3).arg(0).text),
	}
}

func response(v value) fields {
	stamp, expires := v.arg(0), v.arg(0).arg(4)
	return fields{
		"service":            string(stamp.arg(0).text),
		"descriptor_etag":    string(stamp.arg(1).text),
		"subject_context_id": string(stamp.arg(2).text),
		"snapshot_token":     string(stamp.arg(3).text),
		"expire_time":        fields{"seconds": number[int64](expires.arg(0), 64), "nanos": number[int32](expires.arg(1), 32)},
		"profile":            profile(v.arg(1)),
		"key_sets":           each(v.arg(2), keySet),
		"contexts":           each(v.arg(3), context),
	}
}

const (
	queryName    protoreflect.FullName = "authz.v1.QueryPermissionContextsRequest"
	responseName protoreflect.FullName = "authz.v1.QueryPermissionContextsResponse"
)

// contexts reads the messages of the permission context service.
type contexts struct{ schema *schema }

// message returns the message that a Query or a Response stands for.
func (c contexts) message(v value) *dynamicpb.Message {
	if v.is("Response") {
		message := c.empty(responseName)
		fill(message, response(v))
		return message
	}
	message := c.empty(queryName)
	fill(message, query(v))
	return message
}

func (c contexts) empty(name protoreflect.FullName) *dynamicpb.Message {
	message, err := c.schema.message(name)
	if err != nil {
		panic(err)
	}
	return message
}

// encoded checks that what the crate wrote reads back as the value it had.
func (c contexts) encoded(v value, form string, said value) value {
	for _, name := range append(v.find("Resource"), v.find("Collection")...) {
		if len(name.arg(0).arg(0).text) == 0 {
			return unstated // No message can hold a scope that names nothing.
		}
	}
	want := c.message(v)
	got := dynamicpb.NewMessage(want.Descriptor())
	if err := c.schema.read(form, said.text, got, true); err != nil {
		return refused(said, err.Error())
	}
	if !proto.Equal(want, got) {
		return shown(got)
	}
	return said
}

// shortHour is a time that the library reads and RFC 3339 does not have.
var shortHour = regexp.MustCompile(`"expire(Time|_time)"\s*:\s*"[^"]*T\d:`)

// decoded checks what the crate read. A context with an error in it is left
// out and counted (§4.4), so only the others are compared.
func (c contexts) decoded(name protoreflect.FullName, form string, body []byte, said value) value {
	got := c.empty(name)
	err := c.schema.read(form, body, got, true)
	read := said.arg(0)
	dropped := read.is("Response") && read.arg(4).name != "0"
	switch {
	case shortHour.Match(body):
		return refused(said, "an hour of one digit (RFC 3339)")
	case form == formJSON && !json.Valid(body) && said.is("Err"):
		return refused(said, "invalid JSON (RFC 8259)")
	case said.is("Err"):
		strict := c.empty(name)
		if c.schema.read(form, body, strict, false) == nil && !suspicious.faulty(strict) && !trusting.faulty(strict) {
			return ok(shown(strict))
		}
		return refused(said, "")
	case err != nil && dropped:
		return ok(unstated)
	case err != nil:
		return refused(said, err.Error())
	case suspicious.faulty(got) && trusting.faulty(got):
		return refused(said, string(shown(got).text))
	}
	want := c.message(read)
	if name == queryName && !has(got, "max_profile") {
		// An omitted maximum is the grant-shaped profile (§4.1).
		got.Set(got.Descriptor().Fields().ByName("max_profile"), protoreflect.ValueOfEnum(1))
	}
	if dropped {
		if !withheld(want, got, number[int64](read.arg(4), 64)) {
			return ok(shown(got))
		}
		contexts := got.Descriptor().Fields().ByName("contexts")
		want.Clear(contexts)
		got.Clear(contexts)
	}
	if !proto.Equal(want, got) {
		return ok(shown(got))
	}
	return said
}

// withheld reports whether want has the contexts of got in order, without as
// many as were dropped, none of which is plainly good.
func withheld(want, got *dynamicpb.Message, dropped int64) bool {
	kept, all := messages(want, "contexts"), messages(got, "contexts")
	if int64(len(kept))+dropped != int64(len(all)) {
		return false
	}
	at := 0
	for _, context := range all {
		if at < len(kept) && proto.Equal(kept[at].Interface(), context.Interface()) {
			at++
		} else if plainlyGood(context) {
			return false
		}
	}
	return at == len(kept)
}
