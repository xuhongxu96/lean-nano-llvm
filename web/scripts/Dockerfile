FROM ubuntu:24.04
ARG EMSDK_VERSION=4.0.22
RUN dpkg --add-architecture i386 \
    && apt-get update \
    && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
        ca-certificates curl git cmake make clang gcc-multilib g++-multilib \
        libuv1-dev:i386 pkg-config python3 xz-utils \
    && rm -rf /var/lib/apt/lists/*
RUN git clone --depth=1 --branch "${EMSDK_VERSION}" https://github.com/emscripten-core/emsdk.git /opt/emsdk \
    && /opt/emsdk/emsdk install "${EMSDK_VERSION}" \
    && /opt/emsdk/emsdk activate "${EMSDK_VERSION}"
