// Package authz decides who may call what on an API with annotated
// descriptors. It is a native implementation of the server's part of the
// specification: it reads the declarations of the API ([Interpret]), binds the
// targets of a request, evaluates the grants of the caller, and projects those
// grants into the permission contexts that clients ask for.
//
// Who a caller is, and what that comes to, is the service's own: a function
// makes a [Caller] from whatever authentication has verified. Its grants can
// come with the caller, or from the [Policy], or from both.
//
//   - Package authn finds out who calls.
//   - Package gate puts that function and the engine before every handler.
//   - Package server serves an API by gRPC and by HTTP with such a gate.
//
// It knows no transport and no storage. [Engine.Authorize] decides as much as
// the request and the policy alone can say. What is left depends on stored
// rows, and the handler has [Call.Settle] ask for them inside the transaction
// that has the effect.
package authz
