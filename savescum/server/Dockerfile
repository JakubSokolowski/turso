FROM rust:1.88.0-slim-bookworm AS builder

RUN apt-get update \
    && apt-get install -y --no-install-recommends \
        build-essential \
        ca-certificates \
        clang \
        git \
        libclang-dev \
        libssl-dev \
        pkg-config \
    && rm -rf /var/lib/apt/lists/*

WORKDIR /app
COPY . .

ENV CARGO_PROFILE_RELEASE_LTO=false
ENV CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
RUN cargo build --release --locked --package tursopg --bin tursopg

FROM debian:bookworm-slim AS runtime

RUN apt-get update \
    && apt-get install -y --no-install-recommends \
        ca-certificates \
        libssl3 \
    && rm -rf /var/lib/apt/lists/*

RUN mkdir -p /var/lib/turso
COPY --from=builder /app/target/release/tursopg /usr/local/bin/tursopg

ENV RUST_BACKTRACE=1
ENV RUST_LOG=info
ENV TZ=UTC

EXPOSE 5432

ENTRYPOINT ["/usr/local/bin/tursopg"]
