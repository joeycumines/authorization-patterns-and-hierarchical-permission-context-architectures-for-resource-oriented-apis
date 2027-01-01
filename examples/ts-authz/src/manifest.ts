// The interpretation manifest (§4.2): what a service derived from its own
// descriptors, as JSON for its own browser application.

/** Reads one value of a JSON document, or throws. `at` says where it is. */
type Reader<T> = (value: unknown, at: string) => T;
type Read<R> = R extends Reader<infer T> ? T : never;
type Shape = Readonly<Record<string, Reader<unknown>>>;
type Members<S extends Shape> = { readonly [K in keyof S]: Read<S[K]> };

export class ManifestError extends Error {
  override name = "ManifestError";
}

function fail(at: string, expected: string): never {
  throw new ManifestError(`${at}: expected ${expected}`);
}

const string: Reader<string> = (value, at) =>
  typeof value === "string" ? value : fail(at, "a string");

const boolean: Reader<boolean> = (value, at) =>
  typeof value === "boolean" ? value : fail(at, "true or false");

const integer: Reader<number> = (value, at) =>
  typeof value === "number" && Number.isInteger(value) ? value : fail(at, "an integer");

const oneOf =
  <const T extends string>(...words: readonly T[]): Reader<T> =>
  (value, at) =>
    words.find((word) => word === value) ?? fail(at, `one of ${words.join(", ")}`);

const list =
  <T>(item: Reader<T>): Reader<readonly T[]> =>
  (value, at) =>
    Array.isArray(value) ? value.map((entry, i) => item(entry, `${at}[${i}]`)) : fail(at, "a list");

/** An object. Members that this version does not know are ignored. */
const object =
  <R extends Shape, O extends Shape = Record<never, never>>(
    required: R,
    optional?: O,
  ): Reader<Members<R> & Partial<Members<O>>> =>
  (value, at) => {
    if (typeof value !== "object" || value === null || Array.isArray(value)) {
      return fail(at, "an object");
    }
    const members: Record<string, unknown> = {};
    for (const [name, reader] of Object.entries(required)) {
      members[name] = reader(Reflect.get(value, name), `${at}.${name}`);
    }
    for (const [name, reader] of Object.entries(optional ?? {})) {
      const member: unknown = Reflect.get(value, name);
      if (member !== undefined) members[name] = reader(member, `${at}.${name}`);
    }
    return members as Members<R> & Partial<Members<O>>;
  };

const accessClass = oneOf("READ", "CREATE", "UPDATE", "DELETE", "ADMIN", "EXECUTE");

/** Exactly one member is set. */
const target: Reader<Target> = (value, at) => {
  const { serviceRoot, resource, parent, parentOf } = object(
    {},
    { serviceRoot: boolean, resource: string, parent: string, parentOf: string },
  )(value, at);
  if (serviceRoot === true) return { kind: "serviceRoot" };
  if (resource !== undefined) return { kind: "resource", path: resource };
  if (parent !== undefined) return { kind: "parent", path: parent };
  if (parentOf !== undefined) return { kind: "parentOf", path: parentOf };
  return fail(at, "a target");
};

const binding = object({
  target,
  patterns: list(string),
  perItem: boolean,
  wildcardVariables: list(string),
});

const requirement = object({ key: string, binding }, { condition: string });

const writeField = object(
  { name: string, collection: boolean, writable: boolean },
  { child: integer, oneof: string, guard: string },
);

const method = object(
  {
    rpc: string,
    input: string,
    disposition: oneOf("REQUIREMENTS", "HANDLER_POLICY", "UNIMPLEMENTED", "UNDECLARED"),
    effect: oneOf("READ_ONLY", "MUTATING", "DESTRUCTIVE", "UNKNOWN"),
    serverStreaming: boolean,
    requirements: list(requirement),
  },
  {
    handlerPolicy: string,
    itemFilter: string,
    address: object(
      {
        operation: oneOf(
          "GET",
          "LIST",
          "CREATE",
          "UPDATE",
          "DELETE",
          "BATCH_GET",
          "BATCH_CREATE",
          "BATCH_UPDATE",
          "BATCH_DELETE",
        ),
        resourceType: string,
        binding,
      },
      { idField: string },
    ),
    batch: object(
      {
        items: string,
        hoistedFields: list(string),
        partialSuccess: oneOf("NEVER", "ALWAYS", "REQUEST_SELECTED"),
      },
      { parent: binding, itemId: string },
    ),
    writer: object({
      operation: oneOf("CREATE", "UPDATE", "REPLACE"),
      body: string,
      allowMissing: boolean,
      binding,
      messages: list(list(writeField)),
    }),
  },
);

const field = object(
  { name: string, jsonName: string, kind: string, repeated: boolean, explicit: boolean },
  { type: string, oneof: string },
);

const manifest = object(
  {
    schemaVersion: integer,
    descriptorEtag: string,
    service: string,
    enabledExtensions: list(string),
    resources: list(object({ type: string, plural: string, patterns: list(string) })),
    keys: list(
      object({
        key: string,
        resourceType: string,
        operation: string,
        accessClass,
        explicitGrantOnly: boolean,
        patterns: list(string),
      }),
    ),
    methods: list(method),
    messages: list(object({ name: string, mapEntry: boolean, fields: list(field) })),
    enums: list(
      object({
        name: string,
        closed: boolean,
        values: list(object({ name: string, number: integer })),
      }),
    ),
  },
  { apiService: string, anyTypes: list(string) },
);

/** Where a requirement finds the name that it applies to. */
export type Target =
  | { readonly kind: "serviceRoot" }
  /** The resource that the field names. */
  | { readonly kind: "resource"; readonly path: string }
  /** The parent that the field names. */
  | { readonly kind: "parent"; readonly path: string }
  /** The parent of the resource that the field names. */
  | { readonly kind: "parentOf"; readonly path: string };

export type AccessClass = Read<typeof accessClass>;
export type Manifest = Read<typeof manifest>;
export type ManifestMethod = Read<typeof method>;
export type ManifestBinding = Read<typeof binding>;
export type ManifestField = Read<typeof field>;
export type ManifestWriteField = Read<typeof writeField>;

/** Read a manifest from its JSON text. */
export function parseManifest(text: string): Manifest {
  let document: unknown;
  try {
    document = JSON.parse(text);
  } catch {
    throw new ManifestError("manifest: not JSON");
  }
  const read = manifest(document, "manifest");
  if (read.schemaVersion !== 1) fail("manifest.schemaVersion", "1");
  return read;
}
