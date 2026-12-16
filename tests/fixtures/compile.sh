#!/bin/sh
# The first release lacks precisely the List RPC. Compile both APIs under
# the same proto path so even the descriptor file identity is unchanged.
set -eu
cd "$(dirname "$0")"
: "${GOOGLEAPIS:?path containing google/api}"
: "${PROTOBUF_INCLUDE:?path containing google/protobuf}"
out=${1:?destination directory}
mkdir -p "$out"
tmp=$(mktemp -d)
trap 'rm -f "$tmp/widgets.proto" "$tmp/file.pb" "$tmp/joined.pb"; rmdir "$tmp"' EXIT

compile() {
    protoc -I "$1" -I ../../proto -I "$GOOGLEAPIS" -I "$PROTOBUF_INCLUDE" \
        --include_imports --descriptor_set_out="$out/$2.pb" "$1/widgets.proto"
}

sed '/^  rpc ListWidgets(/,/^  }$/d' widgets.proto > "$tmp/widgets.proto"
compile "$tmp" get
compile . widgets
protoc -I . -I ../../proto -I "$GOOGLEAPIS" -I "$PROTOBUF_INCLUDE" \
    --include_imports --descriptor_set_out="$out/edition.pb" edition.proto
protoc -I . -I ../../proto -I "$GOOGLEAPIS" -I "$PROTOBUF_INCLUDE" \
    --include_imports --descriptor_set_out="$out/suite.pb" suite.proto

# Independently establish the file order and byte ranges in DescriptorCheck.
single() {
    protoc -I . -I ../../proto -I "$GOOGLEAPIS" -I "$PROTOBUF_INCLUDE" \
        --descriptor_set_out="$tmp/file.pb" "$1"
    test "$(wc -c < "$tmp/file.pb")" -eq "$2"
    cat "$tmp/file.pb" >> "$tmp/joined.pb"
}
single google/protobuf/descriptor.proto 14059
single authz/v1/annotations.proto 1609
single google/api/resource.proto 1010
single google/api/field_behavior.proto 487
single widgets.proto 785
cmp "$tmp/joined.pb" "$out/widgets.pb"
