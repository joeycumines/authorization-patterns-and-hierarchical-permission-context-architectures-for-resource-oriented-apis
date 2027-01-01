// Resource names of one service, as §3.4 of the specification reads them.

const MAX_BYTES = 65_536;
const MAX_SEGMENTS = 256;

const encoder = new TextEncoder();

/** The length of a text in UTF-8. */
export function byteLength(text: string): number {
  return encoder.encode(text).length;
}

/** Whether a text can stand between two slashes of a name. */
export function isSegment(text: string): boolean {
  return (
    text !== "" &&
    text !== "." &&
    text !== ".." &&
    text !== "-" &&
    !/[%/\\]/.test(text) &&
    text.isWellFormed()
  );
}

/**
 * A relative resource name such as `branches/north/shelves/s1`, or the service
 * root. Names are compared segment by segment, exactly as written.
 */
export class Name {
  /** What is above every resource. It has no segments and no spelling. */
  static readonly root = new Name([]);

  readonly segments: readonly string[];
  readonly path: string;

  private constructor(segments: readonly string[]) {
    this.segments = segments;
    this.path = segments.join("/");
  }

  /** `undefined` if the text is not a name. The root is never written. */
  static parse(text: string): Name | undefined {
    if (text.length > MAX_BYTES || byteLength(text) > MAX_BYTES) return undefined;
    const segments = text.split("/");
    if (segments.length > MAX_SEGMENTS || !segments.every(isSegment)) return undefined;
    return new Name(segments);
  }

  get isRoot(): boolean {
    return this.segments.length === 0;
  }

  /** Whether `other` is this name or below it. */
  covers(other: Name): boolean {
    return (
      this.segments.length <= other.segments.length &&
      this.segments.every((segment, at) => segment === other.segments[at])
    );
  }

  equals(other: Name): boolean {
    return this.path === other.path;
  }

  /** The parent of a resource: without its ID and collection, or its singleton. */
  parent(): Name {
    const drop = this.segments.length % 2 === 0 ? 2 : 1;
    return new Name(this.segments.slice(0, -drop));
  }

  toString(): string {
    return this.path;
  }
}

export { MAX_BYTES, MAX_SEGMENTS };
