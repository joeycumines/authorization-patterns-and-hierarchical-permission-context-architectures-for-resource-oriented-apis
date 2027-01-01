package authz

import (
	"cmp"
	"strings"

	"google.golang.org/genproto/googleapis/rpc/errdetails"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
)

// Error is a refusal as the caller may see it (§4.3). It says nothing that
// would tell a hidden resource from one that does not exist.
type Error struct {
	// Failed has the errors of the items of a batch of which every one failed.
	Failed map[int]*Error
	// Message is made only of what the caller sent.
	Message string
	Domain  string
	// Permission and Resource are what a denial names. They can be empty.
	Permission string
	Resource   string
	Code       codes.Code
}

func (e *Error) Error() string { return e.Message }

// GRPCStatus returns the status with its ErrorInfo.
func (e *Error) GRPCStatus() *status.Status {
	info := &errdetails.ErrorInfo{Reason: reasons[e.Code], Domain: e.Domain}
	if e.Code == codes.PermissionDenied {
		// A key that some denials have is on every one (AIP-193).
		info.Metadata = map[string]string{"permission": e.Permission, "resource": e.Resource}
	}
	st, err := status.New(e.Code, e.Message).WithDetails(info)
	if err != nil {
		return status.New(e.Code, e.Message)
	}
	return st
}

var reasons = map[codes.Code]string{
	codes.PermissionDenied:   "PERMISSION_DENIED",
	codes.InvalidArgument:    "INVALID_ARGUMENT",
	codes.NotFound:           "NOT_FOUND",
	codes.AlreadyExists:      "ALREADY_EXISTS",
	codes.FailedPrecondition: "FAILED_PRECONDITION",
	codes.Unimplemented:      "UNIMPLEMENTED",
	codes.Unavailable:        "UNAVAILABLE",
	codes.Unauthenticated:    "UNAUTHENTICATED",
	codes.ResourceExhausted:  "RESOURCE_EXHAUSTED",
	codes.Canceled:           "CANCELLED",
	codes.DeadlineExceeded:   "DEADLINE_EXCEEDED",
	codes.Aborted:            "ABORTED",
	codes.Internal:           "AUTHORIZATION_ERROR",
}

var messages = map[codes.Code]string{
	codes.InvalidArgument:    "Invalid argument.",
	codes.NotFound:           "Resource not found.",
	codes.AlreadyExists:      "Resource already exists.",
	codes.FailedPrecondition: "Failed precondition.",
	codes.Unimplemented:      "Method not implemented.",
	codes.Unavailable:        "Service unavailable.",
	codes.Unauthenticated:    "Not authenticated.",
	codes.ResourceExhausted:  "Too much was sent.",
	codes.Canceled:           "The call was cancelled.",
	codes.DeadlineExceeded:   "The deadline has passed.",
	codes.Internal:           "Authorization unavailable.",
}

// Fail returns the error of a code, without anything that the caller did not
// send. A denial is made by [Engine.Deny], and any code without a text of its
// own is a fault.
func (e *Engine) Fail(code codes.Code) *Error { return Fail(e.in.API, code) }

// Fail returns the error of a code for an API, which a server needs before it
// has an engine. Any code that no caller is told becomes Internal.
func Fail(api string, code codes.Code) *Error {
	if messages[code] == "" {
		code = codes.Internal
	}
	return &Error{Code: code, Message: messages[code], Domain: api}
}

// Deny returns the refusal of a permission on a name as the caller supplied
// it. Both can be empty.
func (e *Engine) Deny(permission, supplied string) *Error {
	resource := printable(supplied)
	message := "Permission "
	if permission != "" {
		message += "'" + permission + "' "
	}
	message += "denied "
	if resource == "" {
		message += "(or the resource might not exist)."
	} else {
		message += "on resource '" + resource + "' (or it might not exist)."
	}
	return &Error{
		Code: codes.PermissionDenied, Message: message, Domain: e.in.API,
		Permission: permission, Resource: resource,
	}
}

func (e *Engine) deny(c *check) *Error {
	name := c.supplied
	if c.target.Kind == OnParentOf {
		if parsed, err := ParseName(name); err == nil {
			name = string(parsed.Parent())
		}
	}
	return e.Deny(c.permission.Key, name)
}

// allFailed returns the error of a partial batch without any success.
func (e *Engine) allFailed(b *Batch, failed map[int]*Error) *Error {
	message := "None of the requests succeeded."
	if b.Metadata != "" {
		message = "None of the requests succeeded, refer to the " + b.Metadata +
			".failed_requests for individual error details"
	}
	return &Error{Code: codes.Aborted, Message: message, Domain: e.in.API, Failed: failed}
}

const maxPrintable = 1024

var escapes = map[rune]string{'\n': `\n`, '\r': `\r`, '\'': `\'`, '\\': `\\`}

// printable escapes a name for a status and bounds it, so that it can forge
// neither a line of a log nor the end of the name in the message.
func printable(text string) string {
	var out strings.Builder
	cut := 0 // where the text ends if "..." has to follow
	for _, r := range text {
		piece := cmp.Or(escapes[r], string(r))
		if piece == string(r) && (r < ' ' || r == 0x7f) {
			piece = "?"
		}
		if out.Len()+len(piece) > maxPrintable {
			return out.String()[:cut] + "..."
		}
		out.WriteString(piece)
		if out.Len() <= maxPrintable-len("...") {
			cut = out.Len()
		}
	}
	return out.String()
}
