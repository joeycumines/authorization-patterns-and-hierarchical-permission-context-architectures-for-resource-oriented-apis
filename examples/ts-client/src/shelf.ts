// What the page of a shelf shows to its user. Every button stands for a call,
// and the page has the button if the call could succeed.

import { create, type DescMessage, type DescMethod, type MessageInitShape } from "@bufbuild/protobuf";
import { type Advice, type Ceiling, type EncodedRequest, messageRequest, type Offer } from "authz-client";
import { LibraryService } from "./gen/library_pb.ts";

export interface Button {
  readonly label: string;
  /** With `maybe`, it depends on the book, and the server decides. */
  readonly shown: "yes" | "maybe" | "no";
}

interface Call {
  readonly label: string;
  readonly rpc: string;
  readonly request: EncodedRequest;
}

function call<Input extends DescMessage>(
  label: string,
  method: DescMethod & { readonly input: Input },
  fields: MessageInitShape<Input>,
): Call {
  const request = messageRequest(method.input, create(method.input, fields));
  return { label, rpc: `${method.parent.typeName}/${method.name}`, request };
}

/** What the page of a shelf can do with one of its books. */
function calls(shelf: string, book: string): Call[] {
  const { createBook, updateBook, lendBooks, deleteBook } = LibraryService.method;
  return [
    call("Add a book", createBook, { parent: shelf, book: {} }),
    call("Edit", updateBook, { book: { name: book }, updateMask: { paths: ["title"] } }),
    call("Change the owner", updateBook, { book: { name: book }, updateMask: { paths: ["owner"] } }),
    call("Lend", lendBooks, { parent: shelf, names: [book] }),
    call("Delete", deleteBook, { name: book }),
  ];
}

export function buttons(advice: Advice, shelf: string, book: string, ceiling?: Ceiling): Button[] {
  return calls(shelf, book).map(({ label, rpc, request }) => ({
    label,
    shown: shown(advice.offer(rpc, request, { ceiling })),
  }));
}

function shown(offer: Offer): Button["shown"] {
  // This page asks for one book at a time, so no offer is about several items.
  if (offer.kind !== "request") return "no";
  switch (offer.verdict) {
    case "ALLOW":
      return "yes";
    case "CONDITIONAL":
    case "DEFER":
      return "maybe";
    default:
      return "no";
  }
}

/** The buttons as text. */
export function draw(all: readonly Button[]): string {
  const visible = all.filter(({ shown }) => shown !== "no");
  return visible.map(({ label, shown }) => `[${label}${shown === "maybe" ? "?" : ""}]`).join(" ") || "no buttons";
}
