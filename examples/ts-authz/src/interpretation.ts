// What a client knows of an API before it asks for any permission.

import type {
  AccessClass,
  Manifest,
  ManifestBinding,
  ManifestField,
  ManifestMethod,
  ManifestWriteField,
  Target,
} from "./manifest.ts";
import { ManifestError, parseManifest } from "./manifest.ts";
import type { Name } from "./name.ts";
import { Pattern } from "./pattern.ts";

export interface Permission {
  /** For example `books.get`. */
  readonly key: string;
  readonly resourceType: string;
  readonly accessClass: AccessClass;
  /** Every name that some method checks this permission on. */
  readonly patterns: readonly Pattern[];
}

/** Where a request names what a permission is checked on. */
export interface Binding {
  readonly target: Target;
  /** The names that the field can hold. */
  readonly patterns: readonly Pattern[];
  readonly perItem: boolean;
  /** The variables that the request can give as `-`. */
  readonly wildcards: ReadonlySet<string>;
}

export interface Requirement {
  readonly permission: Permission;
  readonly binding: Binding;
  /** The request's boolean field that makes it apply. */
  readonly condition: string | undefined;
}

export interface WriteField extends Omit<ManifestWriteField, "guard"> {
  readonly guard?: Permission;
}

/** What a standard Create or Update writes. */
export interface Writer {
  readonly operation: "CREATE" | "UPDATE" | "REPLACE";
  /** The request's field with the resource. */
  readonly body: string;
  readonly binding: Binding;
  /** The fields of the resource, first, and of the messages in it. */
  readonly messages: readonly (readonly WriteField[])[];
}

export interface Batch {
  /** The repeated field with the items. */
  readonly items: string;
  readonly parent: Binding | undefined;
  /** Fields of the batch that count for every item too. */
  readonly hoisted: ReadonlySet<string>;
  readonly partial: "NEVER" | "ALWAYS" | "REQUEST_SELECTED";
  readonly itemId: string | undefined;
}

export interface Address {
  readonly operation: NonNullable<ManifestMethod["address"]>["operation"];
  readonly resourceType: string;
  readonly binding: Binding;
  readonly idField: string | undefined;
}

export interface Method {
  /** For example `library.v1.LibraryService/GetBook`. */
  readonly rpc: string;
  readonly input: string;
  readonly disposition: ManifestMethod["disposition"];
  readonly effect: ManifestMethod["effect"];
  readonly requirements: readonly Requirement[];
  readonly filtered: boolean;
  readonly address: Address | undefined;
  readonly batch: Batch | undefined;
  readonly writer: Writer | undefined;
}

export interface MessageType {
  readonly name: string;
  readonly mapEntry: boolean;
  readonly fields: readonly ManifestField[];
}

export interface EnumType {
  readonly closed: boolean;
  readonly values: ReadonlyMap<string, number>;
}

/** Interpret the manifest that a service serves for its own web application. */
export function interpretManifest(json: string): Interpretation {
  return new Interpretation(parseManifest(json));
}

/** An API's methods, permissions and names, however the client learned them. */
export class Interpretation {
  /** The name to ask permissions for, such as `library.example`. */
  readonly service: string;
  readonly etag: string;
  readonly manifest: Manifest;
  readonly permissions: ReadonlyMap<string, Permission>;
  readonly methods: ReadonlyMap<string, Method>;
  readonly messages: ReadonlyMap<string, MessageType>;
  readonly enums: ReadonlyMap<string, EnumType>;
  readonly #resources: ReadonlyMap<string, readonly Pattern[]>;

  constructor(manifest: Manifest) {
    if (manifest.apiService === undefined) {
      throw new ManifestError("manifest.apiService: this API has no permissions to ask for");
    }
    this.service = manifest.apiService;
    this.etag = manifest.descriptorEtag;
    this.manifest = manifest;
    this.#resources = new Map(
      manifest.resources.map((entry) => [entry.type, patterns(entry.patterns)]),
    );
    this.permissions = new Map(
      manifest.keys.map((entry) => [entry.key, { ...entry, patterns: patterns(entry.patterns) }]),
    );
    this.methods = new Map(manifest.methods.map((entry) => [entry.rpc, this.#method(entry)]));
    this.messages = new Map(manifest.messages.map((entry) => [entry.name, entry]));
    this.enums = new Map(
      manifest.enums.map((entry) => [
        entry.name,
        {
          closed: entry.closed,
          values: new Map(entry.values.map((value) => [value.name, value.number])),
        },
      ]),
    );
  }

  /** The patterns of a resource type. */
  patternsOf(type: string): readonly Pattern[] {
    return this.#resources.get(type) ?? [];
  }

  /** Whether a name is a resource, or the parent of one that is not declared. */
  isResource(name: Name): boolean {
    return !name.isRoot && this.#hasPrefix(name, (next) => next !== "id");
  }

  /** Whether a name is a collection, such as `branches/north/shelves`. */
  isCollection(name: Name): boolean {
    return name.segments.length % 2 === 1 && this.#hasPrefix(name, (next) => next === "id");
  }

  #hasPrefix(name: Name, ends: (next: "id" | "literal" | undefined) => boolean): boolean {
    const depth = name.segments.length;
    return [...this.#resources.values()].some((declared) =>
      declared.some((pattern) => pattern.reaches(name) && ends(pattern.atoms[depth]?.kind)),
    );
  }

  #permission(key: string): Permission {
    const found = this.permissions.get(key);
    if (found === undefined) throw new ManifestError(`manifest.keys: ${key} is missing`);
    return found;
  }

  #method(entry: ManifestMethod): Method {
    const { address, batch, writer } = entry;
    return {
      rpc: entry.rpc,
      input: entry.input,
      disposition: entry.disposition,
      effect: entry.effect,
      requirements: entry.requirements.map((requirement) => ({
        permission: this.#permission(requirement.key),
        binding: bind(requirement.binding),
        condition: requirement.condition,
      })),
      filtered: entry.itemFilter !== undefined,
      address: address && {
        operation: address.operation,
        resourceType: address.resourceType,
        binding: bind(address.binding),
        idField: address.idField,
      },
      batch: batch && {
        items: batch.items,
        parent: batch.parent && bind(batch.parent),
        hoisted: new Set(batch.hoistedFields),
        partial: batch.partialSuccess,
        itemId: batch.itemId,
      },
      writer: writer && {
        operation: writer.operation,
        body: writer.body,
        binding: bind(writer.binding),
        messages: writer.messages.map((fields) =>
          fields.map(({ guard, ...field }) =>
            guard === undefined ? field : { ...field, guard: this.#permission(guard) },
          ),
        ),
      },
    };
  }
}

function patterns(texts: readonly string[]): Pattern[] {
  return texts.map((text) => {
    const pattern = Pattern.parse(text);
    if (pattern === undefined) throw new ManifestError(`manifest: "${text}" is not a pattern`);
    return pattern;
  });
}

function bind(binding: ManifestBinding): Binding {
  return {
    target: binding.target,
    patterns: patterns(binding.patterns),
    perItem: binding.perItem,
    wildcards: new Set(binding.wildcardVariables),
  };
}
