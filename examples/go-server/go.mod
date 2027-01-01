module example.com/library

go 1.27.5

require (
	cloud.google.com/go/longrunning v0.7.0
	example.com/authz v0.0.0
	github.com/golang-jwt/jwt/v5 v5.4.0
	github.com/grpc-ecosystem/grpc-gateway/v2 v2.35.0
	google.golang.org/genproto/googleapis/api v0.0.0-20261214173527-5f09e1c32006
	google.golang.org/genproto/googleapis/rpc v0.0.0-20261208174415-ec42e8b014cb
	google.golang.org/grpc v1.86.0
	google.golang.org/protobuf v1.36.12
	modernc.org/sqlite v1.64.0
)

require (
	github.com/dustin/go-humanize v1.1.0 // indirect
	github.com/google/uuid v1.6.0 // indirect
	github.com/joeycumines/go-catrate v0.0.0-20260914042225-9038431973e1 // indirect
	github.com/joeycumines/go-eventloop v0.1.0 // indirect
	github.com/joeycumines/go-inprocgrpc v0.1.0 // indirect
	github.com/joeycumines/goroutineid v1.1.1 // indirect
	github.com/joeycumines/logiface v0.7.0 // indirect
	github.com/mattn/go-isatty v0.0.24 // indirect
	github.com/ncruces/go-strftime v1.1.0 // indirect
	github.com/remyoudompheng/bigfft v0.0.0-20230129092748-24d4a6f8daec // indirect
	go.yaml.in/yaml/v4 v4.0.0 // indirect
	golang.org/x/exp v0.0.0-20260908205506-85c1c2202aba // indirect
	golang.org/x/net v0.63.0 // indirect
	golang.org/x/sys v0.50.0 // indirect
	golang.org/x/text v0.45.0 // indirect
	google.golang.org/grpc/cmd/protoc-gen-go-grpc v1.6.2 // indirect
	modernc.org/libc v1.80.1 // indirect
	modernc.org/mathutil v1.7.1 // indirect
	modernc.org/memory v1.12.1 // indirect
)

tool (
	github.com/grpc-ecosystem/grpc-gateway/v2/protoc-gen-grpc-gateway
	google.golang.org/grpc/cmd/protoc-gen-go-grpc
	google.golang.org/protobuf/cmd/protoc-gen-go
)

// Both modules are in this repository.
replace example.com/authz => ../go-authz
