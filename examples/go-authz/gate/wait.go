package gate

import (
	"context"
	"time"

	"google.golang.org/grpc/codes"
)

// recheck is the longest that a stream goes on by what was known of its caller.
// Somebody who has signed out, or has lost a membership, sees nothing after it.
const recheck = time.Minute

// Again decides the call anew, with the same request: by what is in force now,
// for credentials that are verified once more. From then on it is this one that
// counts, and its Call has to be settled before anything more is sent. After an
// error the call is over, even if a later revision would allow it, and the error
// is what the caller is told.
func (a *Admission) Again(ctx context.Context) (*Admission, error) { return a.again(ctx) }

// isStale reports whether it is time to decide again.
func (a *Admission) isStale() bool {
	select {
	case <-a.replaced:
		return true
	default:
		now := time.Now()
		return now.Sub(a.since) > recheck || !a.Caller.Expiry.After(now)
	}
}

// Wait holds a stream until it has to look at its resource again, and decides
// the call anew for that. A change is one reason, and the others are another
// deployment and the time that has passed. It fails once the credentials have
// ended, the client has gone or the server has to stop.
//
//	admission := gate.Admitted(ctx)
//	for {
//		// Settle admission.Call, read the resource and send it if it is new.
//		if admission, err = admission.Wait(ctx, changed); err != nil {
//			return err
//		}
//	}
func (a *Admission) Wait(ctx context.Context, changed <-chan struct{}) (*Admission, error) {
	// Once the credentials have ended, they may have been prolonged.
	timer := time.NewTimer(min(time.Until(a.Caller.Expiry), recheck))
	defer timer.Stop()
	select {
	case <-ctx.Done():
		return nil, ctx.Err()
	case <-a.stopping:
		return nil, a.Engine.Fail(codes.Unavailable)
	case <-changed:
	case <-a.replaced:
	case <-timer.C:
	}
	return a.again(ctx)
}
