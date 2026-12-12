{
  description = "Verified Bitcoin protocol components in Lean 4";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    # Tag v4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9.
    lean4 = {
      url = "github:leanprover/lean4/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9";
      flake = false;
    };
    mathlib = {
      url = "github:leanprover-community/mathlib4/fc4f59e577feb1a4956671bc04ac18aaaf8cd842";
      flake = false;
    };
    plausible = {
      url = "github:leanprover-community/plausible/054b228ce0ac61d767c6e71ba73a24728f191b72";
      flake = false;
    };
    LeanSearchClient = {
      url = "github:leanprover-community/LeanSearchClient/4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9";
      flake = false;
    };
    importGraph = {
      url = "github:leanprover-community/import-graph/8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0";
      flake = false;
    };
    proofwidgets = {
      url = "github:leanprover-community/ProofWidgets4/2f0f3520daeac2d9310ff25b7a877a0e5cdaa203";
      flake = false;
    };
    aesop = {
      url = "github:leanprover-community/aesop/66ff77cf0c4c898799e4b94d14db55f7a02d0c5a";
      flake = false;
    };
    Qq = {
      url = "github:leanprover-community/quote4/ff055a2fcc835935e0ae607339b455a5f5896b4b";
      flake = false;
    };
    batteries = {
      url = "github:leanprover-community/batteries/b4b25a3886a16daacaf6615c2eea7170a6e8f458";
      flake = false;
    };
    Cli = {
      url = "github:leanprover/lean4-cli/50810f72af7618bee62fe9800dc26e806c188703";
      flake = false;
    };
    # Lean 4.36 root CMakeLists.txt GIT_TAG v3.4.5.
    mimalloc = {
      url = "github:microsoft/mimalloc/v3.4.5";
      flake = false;
    };
    # Lean 4.36 root CMakeLists.txt GIT_TAG rel-2.1.2.
    cadicalSrc = {
      url = "github:arminbiere/cadical/rel-2.1.2";
      flake = false;
    };
  };

  outputs = {
    nixpkgs,
    lean4,
    mathlib,
    plausible,
    LeanSearchClient,
    importGraph,
    proofwidgets,
    aesop,
    Qq,
    batteries,
    Cli,
    mimalloc,
    cadicalSrc,
    ...
  }:
    let
      systems = [
        "x86_64-linux"
        "aarch64-linux"
        "x86_64-darwin"
        "aarch64-darwin"
      ];
      forAllSystems = nixpkgs.lib.genAttrs systems;
      linuxSystem = "x86_64-linux";
      pkgsLinux = import nixpkgs { system = linuxSystem; };
      inherit (pkgsLinux) lib;

      # CaDiCaL via Lean's src/cadical.mk (PIC, hidden visibility, NCLOSEFROM).
      # cadical.mk writes ../../cadical and ../../libcadical.a, so this
      # recreates Lean's ExternalProject PREFIX cadical layout (BUILD_IN_SOURCE).
      cadicalForLean = pkgsLinux.stdenv.mkDerivation {
        pname = "cadical-for-lean4";
        version = "2.1.2";
        src = cadicalSrc;
        dontConfigure = true;
        enableParallelBuilding = true;
        buildPhase = ''
          runHook preBuild
          export CXXFLAGS="-fPIC -fvisibility=hidden -DNCLOSEFROM $CXXFLAGS"
          mkdir -p "$NIX_BUILD_TOP/cadical/src"
          cp -R --no-preserve=mode . "$NIX_BUILD_TOP/cadical/src/cadical"
          chmod -R u+w "$NIX_BUILD_TOP/cadical/src/cadical"
          make -C "$NIX_BUILD_TOP/cadical/src/cadical" \
            -f ${lean4}/src/cadical.mk \
            -j''${NIX_BUILD_CORES:-1} \
            CXX="$CXX" \
            AR="$AR" \
            CXXFLAGS="$CXXFLAGS"
          runHook postBuild
        '';
        installPhase = ''
          runHook preInstall
          mkdir -p $out/bin $out/lib $out/include
          cp "$NIX_BUILD_TOP/cadical/cadical" $out/bin/
          cp "$NIX_BUILD_TOP/cadical/libcadical.a" $out/lib/
          cp "$NIX_BUILD_TOP/cadical/src/cadical/src/cadical.hpp" $out/include/
          runHook postInstall
        '';
      };

      lakeGitPackages = [
        {
          inherit (mathlib) rev;
          name = "mathlib";
          src = mathlib;
          url = "https://github.com/leanprover-community/mathlib4";
          inputRev = "v4.36.0";
          inherited = false;
          configFile = "lakefile.lean";
        }
        {
          inherit (plausible) rev;
          name = "plausible";
          src = plausible;
          url = "https://github.com/leanprover-community/plausible";
          inputRev = "main";
          inherited = true;
          configFile = "lakefile.toml";
        }
        {
          inherit (LeanSearchClient) rev;
          name = "LeanSearchClient";
          src = LeanSearchClient;
          url = "https://github.com/leanprover-community/LeanSearchClient";
          inputRev = "main";
          inherited = true;
          configFile = "lakefile.toml";
        }
        {
          inherit (importGraph) rev;
          name = "importGraph";
          src = importGraph;
          url = "https://github.com/leanprover-community/import-graph";
          inputRev = "main";
          inherited = true;
          configFile = "lakefile.toml";
        }
        {
          inherit (proofwidgets) rev;
          name = "proofwidgets";
          src = proofwidgets;
          url = "https://github.com/leanprover-community/ProofWidgets4";
          inputRev = "main";
          inherited = true;
          configFile = "lakefile.lean";
        }
        {
          inherit (aesop) rev;
          name = "aesop";
          src = aesop;
          url = "https://github.com/leanprover-community/aesop";
          inputRev = "master";
          inherited = true;
          configFile = "lakefile.toml";
        }
        {
          inherit (Qq) rev;
          name = "Qq";
          src = Qq;
          url = "https://github.com/leanprover-community/quote4";
          inputRev = "master";
          inherited = true;
          configFile = "lakefile.toml";
        }
        {
          inherit (batteries) rev;
          name = "batteries";
          src = batteries;
          url = "https://github.com/leanprover-community/batteries";
          inputRev = "main";
          inherited = true;
          configFile = "lakefile.toml";
        }
        {
          inherit (Cli) rev;
          name = "Cli";
          src = Cli;
          url = "https://github.com/leanprover/lean4-cli";
          inputRev = "v4.36.0";
          inherited = true;
          configFile = "lakefile.toml";
        }
      ];

      copyPkg = { name, src, ... }: ''
        cp -R --no-preserve=mode ${src} .lake/packages/${name}
        chmod -R u+w .lake/packages/${name}
      '';

      pathManifest = { name, packages }:
        pkgsLinux.writeText "lake-manifest.json" (builtins.toJSON {
          version = "1.3.0";
          packagesDir = ".lake/packages";
          packages = map (pkg: {
            inherit (pkg) name url rev inherited configFile inputRev;
            type = "path";
            subDir = null;
            scope = if pkg.name == "Cli" then "leanprover" else "leanprover-community";
            manifestFile = "lake-manifest.json";
            dir = ".lake/packages/${pkg.name}";
          }) packages;
          inherit name;
          lakeDir = ".lake";
        });

      lakeEnv = {
        HOME = "/build";
        ELAN_HOME = "/nonexistent";
        MATHLIB_NO_CACHE_ON_UPDATE = "1";
        LAKE_NO_CACHE = "1";
      };

      btcSrc = lib.cleanSourceWith {
        src = ./.;
        filter = path: type:
          let base = baseNameOf path;
          in lib.cleanSourceFilter path type
          && base != ".lake"
          && base != "result"
          && base != "fixtures";
      };

      # Kernel/abi.toml revision and header_sha256. Prefetch so
      # KernelBuild.authenticateHeader does not curl in the sandbox.
      bitcoinkernelHeader = pkgsLinux.fetchurl {
        name = "bitcoinkernel.h";
        url = "https://raw.githubusercontent.com/bitcoin/bitcoin/fc6923cec5b440b611700f6629d8c6a61c6f11bd/src/kernel/bitcoinkernel.h";
        hash = "sha256-1oK/2s35cpFJIjhQR/ZPMjabfcwBw9xNmT3CS4M8tDg=";
      };

      block481824Raw = pkgsLinux.fetchurl {
        name = "block-0000000000000000001c8018d9cb3b742ef25114f27563e3fc4a1902167f9893.bin";
        url = "https://blockstream.info/api/block/0000000000000000001c8018d9cb3b742ef25114f27563e3fc4a1902167f9893/raw";
        hash = "sha256-s0OCY8jobQw6ORRHeEVZ+9QPCQi2HGAUH0m87Y9jo/Y=";
      };

      lean4pkg = pkgsLinux.stdenv.mkDerivation {
        pname = "lean4";
        version = "4.36.0";
        src = lean4;
        nativeBuildInputs = [
          pkgsLinux.cmake
          pkgsLinux.pkg-config
          pkgsLinux.gitMinimal
          pkgsLinux.leangz
          pkgsLinux.makeWrapper
        ];
        buildInputs = [
          pkgsLinux.gmp
          pkgsLinux.libuv
          pkgsLinux.openssl
        ];
        dontUseCmakeBuildDir = false;
        doCheck = false;
        enableParallelBuilding = true;
        cmakeFlags = [
          "-GUnix Makefiles"
          "-DCMAKE_BUILD_TYPE=Release"
          "-DLEAN_EXTRA_CXX_FLAGS=-fPIC"
          "-DCMAKE_POSITION_INDEPENDENT_CODE=ON"
          "-DUSE_MIMALLOC=ON"
          "-DUSE_GITHASH=OFF"
          "-DCCACHE=OFF"
          "-DINSTALL_CADICAL=OFF"
          "-DINSTALL_LEANTAR=OFF"
          "-DFETCHCONTENT_FULLY_DISCONNECTED=ON"
          "-DFETCHCONTENT_TRY_FIND_PACKAGE_MODE=NEVER"
          "-DCADICAL=${cadicalForLean}/bin/cadical"
          "-DCADICAL_LIB=${cadicalForLean}/lib/libcadical.a"
          "-DCADICAL_INCLUDE_DIR=${cadicalForLean}/include"
        ];
        preConfigure = ''
          export LEAN_NUM_THREADS=''${NIX_BUILD_CORES:-1}
          patchShebangs stage0/src/bin/ src/bin/ || true
          rm -rf src/lake/examples/git
          # CMakeLists FetchContent SOURCE_DIR is CMAKE_BINARY_DIR/mimalloc/src/mimalloc.
          mkdir -p build/mimalloc/src
          cp -R --no-preserve=mode ${mimalloc} build/mimalloc/src/mimalloc
          chmod -R u+w build/mimalloc/src/mimalloc
          cmakeFlagsArray+=(
            "-DFETCHCONTENT_SOURCE_DIR_MIMALLOC=$PWD/build/mimalloc/src/mimalloc"
          )
        '';
        postFixup = ''
          wrapProgram $out/bin/lean --prefix PATH : ${cadicalForLean}/bin
        '';
        meta = {
          description = "Lean 4.36.0 built from the flake pin";
          platforms = [ "x86_64-linux" ];
        };
      };

      btcVerified = pkgsLinux.stdenv.mkDerivation {
        pname = "btc-verified";
        version = "0.1.0";
        src = btcSrc;
        inherit (lakeEnv)
          HOME
          ELAN_HOME
          MATHLIB_NO_CACHE_ON_UPDATE
          LAKE_NO_CACHE;
        inherit block481824Raw bitcoinkernelHeader;
        # stdenv.cc is required: lake run kernel-check compiles the C ABI
        # client with CC (lakefile.lean KernelBuild.authenticateHeader).
        nativeBuildInputs = [ lean4pkg ];
        buildInputs = [ pkgsLinux.stdenv.cc ];
        enableParallelBuilding = true;
        doCheck = true;
        # Pass Nix --cores at least half the builder cores. Lake follows
        # LEAN_NUM_THREADS, which tracks NIX_BUILD_CORES here.
        buildPhase = ''
          runHook preBuild
          export LEAN_NUM_THREADS=''${NIX_BUILD_CORES:-1}
          export CC=${pkgsLinux.stdenv.cc}/bin/cc
          export HOME=$(mktemp -d)
          mkdir -p .lake/packages
          ${lib.concatMapStrings copyPkg lakeGitPackages}
          cp ${pathManifest {
            name = "«btc-verified»";
            packages = lakeGitPackages;
          }} lake-manifest.json
          lake --offline build BtcVerified Tests Tests.AxiomAudit ModuleAudit Kernel KernelTests Fuzz tests module-audit
          runHook postBuild
        '';
        checkPhase = ''
          runHook preCheck
          export LEAN_NUM_THREADS=''${NIX_BUILD_CORES:-1}
          export CC=${pkgsLinux.stdenv.cc}/bin/cc
          export HOME=$(mktemp -d)
          mkdir -p Tests/fixtures
          cp "$block481824Raw" Tests/fixtures/block-0000000000000000001c8018d9cb3b742ef25114f27563e3fc4a1902167f9893.bin
          mkdir -p .lake/build/kernel/include
          cp "$bitcoinkernelHeader" .lake/build/kernel/include/bitcoinkernel.h
          lake --offline test
          lake --offline lint
          lake --offline exe module-audit
          lake --offline run kernel-check
          runHook postCheck
        '';
        installPhase = ''
          runHook preInstall
          mkdir -p $out/bin
          cp .lake/build/bin/tests $out/bin/btc-verified-tests
          cp .lake/build/bin/module-audit $out/bin/btc-verified-module-audit
          runHook postInstall
        '';
        meta = {
          description = "Verified Bitcoin protocol components in Lean 4";
          platforms = [ "x86_64-linux" ];
        };
      };
    in {
      packages.${linuxSystem} = {
        lean4 = lean4pkg;
        btc_verified = btcVerified;
      };

      devShells = forAllSystems (system:
        let
          pkgs = import nixpkgs { inherit system; };
        in {
          default = pkgs.mkShell {
            # Match the minimum of the native libraries bundled with Lean.
            buildInputs = pkgs.lib.optionals pkgs.stdenv.hostPlatform.isDarwin [
              (pkgs.darwinMinVersionHook "15.0")
            ];
            packages = with pkgs; [
              cacert
              curl
              git
              stdenv.cc
              # Configure and build Core's kernel-only CMake target.
              cmake
              ninja
              # The kernel target directly links Boost's header interface.
              boost
              # Instrument both providers and supply the libFuzzer runtime.
              llvmPackages_19.clang

              # elan is used instead of nixpkgs#lean4 so this shell follows
              # leanprover/lean4:v4.36.0 from lean-toolchain. From-source Lean
              # is packages.x86_64-linux.lean4, not this shell.
              elan
            ];

            shellHook = ''
              # Use Nix's certificate bundle for HTTPS fetches from tools such
              # as curl, git, elan, and Lake.
              export SSL_CERT_FILE="${pkgs.cacert}/etc/ssl/certs/ca-bundle.crt"
              export GIT_SSL_CAINFO="$SSL_CERT_FILE"
              # Match the compiler major used by the pinned Lean toolchain so
              # both providers register coverage with one libFuzzer runtime.
              export FUZZ_CC="${pkgs.llvmPackages_19.clang}/bin/clang"
              export FUZZ_CXX="${pkgs.llvmPackages_19.clang}/bin/clang++"

              # Print the repository-pinned Lean toolchain and the usual build
              # command when entering the shell from the project root.
              if [ -f lean-toolchain ]; then
                echo "btc-verified dev shell"
                echo "Lean toolchain: $(cat lean-toolchain)"
                echo "Run: lake exe cache get && lake build"
              fi
            '';
          };
        });
    };
}
