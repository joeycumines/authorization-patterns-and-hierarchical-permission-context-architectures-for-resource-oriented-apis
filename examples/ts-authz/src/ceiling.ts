// The limit of a delegated credential, and what it rules out for good (§3.2).

import type { Method } from "./interpretation.ts";
import type { AccessClass } from "./manifest.ts";

/** What a credential may be used for at most, whatever its owner may do. */
export interface Ceiling {
  readonly entries: readonly {
    /** A full type such as `library.example/Book`, or `*` for every type. */
    readonly resourceType: string;
    readonly accessClass: AccessClass;
  }[];
}

export function permits(
  ceiling: Ceiling | undefined,
  permission: { readonly resourceType: string; readonly accessClass: AccessClass },
): boolean {
  return (
    ceiling === undefined ||
    ceiling.entries.some(
      ({ resourceType, accessClass }) =>
        accessClass === permission.accessClass &&
        (resourceType === "*" || resourceType === permission.resourceType),
    )
  );
}

/** Also of a ceiling without entries. */
export function isReadOnly(ceiling: Ceiling | undefined): boolean {
  return ceiling !== undefined && ceiling.entries.every(({ accessClass }) => accessClass === "READ");
}

/** Why no request to a method can succeed. */
export type Unavailable =
  /** The service never serves it. */
  | "UNIMPLEMENTED"
  /** The credential lacks what every call needs. */
  | "CEILING"
  /** The credential can only read, and the method may do more. */
  | "EFFECT";

/** Whether to show a method at all. It needs no permissions to be loaded. */
export function unavailable(
  method: Method | undefined,
  ceiling: Ceiling | undefined,
): Unavailable | undefined {
  if (method?.disposition === "UNIMPLEMENTED") return "UNIMPLEMENTED";
  if (method?.disposition === "REQUIREMENTS") {
    const outside = method.requirements.some(
      ({ condition, permission }) => condition === undefined && !permits(ceiling, permission),
    );
    if (outside) return "CEILING";
  }
  // What an undeclared method does is unknown, whatever it says.
  const effect = method?.disposition === "UNDECLARED" ? undefined : method?.effect;
  return isReadOnly(ceiling) && effect !== "READ_ONLY" ? "EFFECT" : undefined;
}
