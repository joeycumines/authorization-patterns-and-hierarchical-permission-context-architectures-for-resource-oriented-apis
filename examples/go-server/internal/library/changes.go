package library

import "sync"

// changes tells the open streams that a book may have changed. A stream then
// looks for itself, so several changes in a row can count as one.
type changes struct {
	watchers map[string]map[chan struct{}]bool
	mutex    sync.Mutex
}

// watch returns a channel that has a value after each change to a book, until
// stop is called.
func (c *changes) watch(name string) (changed <-chan struct{}, stop func()) {
	watcher := make(chan struct{}, 1)
	c.mutex.Lock()
	defer c.mutex.Unlock()
	if c.watchers == nil {
		c.watchers = map[string]map[chan struct{}]bool{}
	}
	if c.watchers[name] == nil {
		c.watchers[name] = map[chan struct{}]bool{}
	}
	c.watchers[name][watcher] = true
	return watcher, func() {
		c.mutex.Lock()
		defer c.mutex.Unlock()
		delete(c.watchers[name], watcher)
		if len(c.watchers[name]) == 0 {
			delete(c.watchers, name)
		}
	}
}

func (c *changes) announce(names []string) {
	c.mutex.Lock()
	defer c.mutex.Unlock()
	for _, name := range names {
		c.wake(name)
	}
}

func (c *changes) wake(name string) {
	for watcher := range c.watchers[name] {
		select {
		case watcher <- struct{}{}:
		default: // It has not looked since the last change.
		}
	}
}
