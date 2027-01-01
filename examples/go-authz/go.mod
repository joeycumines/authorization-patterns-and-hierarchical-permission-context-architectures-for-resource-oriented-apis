module example.com/authz

go 1.27.5

require (
	cloud.google.com/go/longrunning v0.7.0
	github.com/grpc-ecosystem/grpc-gateway/v2 v2.35.0
	github.com/joeycumines/go-eventloop v0.1.0
	github.com/joeycumines/go-inprocgrpc v0.1.0
	google.golang.org/genproto/googleapis/api v0.0.0-20261214173527-5f09e1c32006
	google.golang.org/genproto/googleapis/rpc v0.0.0-20261208174415-ec42e8b014cb
	google.golang.org/grpc v1.86.0
	google.golang.org/protobuf v1.36.12
)

require (
	github.com/joeycumines/go-catrate v0.0.0-20260914042225-9038431973e1 // indirect
	github.com/joeycumines/goroutineid v1.1.1 // indirect
	github.com/joeycumines/logiface v0.7.0 // indirect
	go.yaml.in/yaml/v4 v4.0.0 // indirect
	golang.org/x/exp v0.0.0-20260908205506-85c1c2202aba // indirect
	golang.org/x/net v0.63.0 // indirect
	golang.org/x/sys v0.50.0 // indirect
	golang.org/x/text v0.45.0 // indirect
	google.golang.org/grpc/cmd/protoc-gen-go-grpc v1.6.2 // indirect
)

tool (
	github.com/grpc-ecosystem/grpc-gateway/v2/protoc-gen-grpc-gateway
	google.golang.org/grpc/cmd/protoc-gen-go-grpc
	google.golang.org/protobuf/cmd/protoc-gen-go
)
