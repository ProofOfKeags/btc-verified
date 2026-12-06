# btc-verified

[![CI](https://github.com/ProofOfKeags/btc-verified/actions/workflows/ci.yml/badge.svg?branch=master)](https://github.com/ProofOfKeags/btc-verified/actions/workflows/ci.yml?query=branch%3Amaster)

Machine-checked components of the Bitcoin protocol, in Lean 4.

Consensus code is the kind of software testing alone cannot secure: every
node must reach the same verdict on every byte, a divergence between
implementations is a chain split, and the failures that matter are exactly
the inputs no test suite thought to include. This repository builds Bitcoin's
core in a proof assistant instead — the data structures, their serialization,
the hash commitments that link them, the ledger they act on, and, ahead, the
validity rules, the monetary guarantee, and fork choice — so that the
properties Bitcoin depends on are theorems a machine re-checks on every
build, not claims a reader has to take on trust.

The repo grows as small "proof leaves": each module builds cleanly, states
exactly what it proves, and makes the next claim easier to state. The proofs
stay anchored to the real network — the verified decoders and computable
hashes run against actual mainnet blocks at build time, and an axiom audit
fails CI if any headline theorem depends on an unproved assumption.

The consensus model is a separate, executable reasoning substrate: Core's
design strongly influences its initial boundaries, but Core's C++ is not the
definition. Implementation-shaped models live under `Impl/`; the intended
connection is a proved equivalence over accepted raw block extensions and their
state transitions. This keeps the model useful to Bitcoin Core and its forks
while giving other implementations one common protocol object to compare
against.

The ambition, laid out in the roadmap below, is machine-checked proofs of
the guarantees Bitcoin is valued for: that its rules cap issuance below 21
million coins, and that the fork-choice rule selects the valid chain backed
by the most work.

## Current proof leaves

What is proved so far, by directory. Each directory's README carries the
precise checked claims, theorem by theorem; each line here is the plain
statement of what stands.

- [`Serialize/`](BtcVerified/Serialize/README.md) — Every encoder/decoder
  pair carries machine-checked proofs that decoding inverts encoding and that
  each value has exactly one accepted encoding, including Bitcoin's
  CompactSize integers.
- [`Crypto/`](BtcVerified/Crypto/README.md) — A computable SHA-256 checked
  against published test vectors, and Bitcoin's merkle tree with proofs of
  exactly what a merkle root does and does not commit to, including the
  defense against the CVE-2012-2459 duplication attack.
- [`Transaction/`](BtcVerified/Transaction/README.md) — Bitcoin transactions,
  including the degenerate empty object Core decodes plus ordinary legacy and
  SegWit forms, with verified serialization in both directions and proofs that
  transaction ids are binding commitments to the transaction.
- [`Block/`](BtcVerified/Block/README.md) — Every byte of a block parses
  through a verified codec (checked against real mainnet blocks), block
  hashes are proved binding, the coinbase's SegWit witness commitment
  provably binds every witness in the block, and a chain's tip hash provably
  commits to the entire history behind it.
- [`Script/`](BtcVerified/Script/README.md) — Bitcoin Script programs
  modeled as the raw bytes consensus actually validates, with the boundary
  between parsing and execution drawn where the protocol draws it.
- [`Chainstate/`](BtcVerified/Chainstate/README.md) — The set of spendable
  coins and the single action every transaction performs on it, with the
  accounting identity the supply-limit theorem will be built on.
- [`Consensus/`](BtcVerified/Consensus/README.md) — The reusable transaction
  requirements, composable height-activated checks, block subsidy schedule,
  the monetary block-application model (transaction validity, coinbase
  finality, parameterized pre-block BIP30, subsidy + fee cap, and genesis
  omission; block headers, PoW, merkle roots, block weight, and witness
  commitments belong to separate layers), and the machine-checked proof that
  every accepted chain keeps circulating supply strictly below 21 million
  bitcoins.
- [`Impl/`](BtcVerified/Impl/README.md) — Functions transcribed from Bitcoin
  Core's own source code and proved to satisfy the specification, starting
  with its merkle-root computation.
- [`Packed/`](BtcVerified/Packed/README.md) — A fast packed-byte form of
  every serializer, proved to compute exactly what the specification
  computes and measured at hundreds of times the spec decoder's speed on a
  real mainnet block.
- [`BitVM/`](BtcVerified/BitVM/README.md) — An abstract model of BitVM's bit
  commitments, with a proof that equivocating on a committed bit yields a
  hash collision.

## Roadmap

The trail toward the larger artifacts is tracked as
[GitHub milestones](https://github.com/ProofOfKeags/btc-verified/milestones),
in dependency order. Each milestone page states its claims precisely and
tracks the work items; in outline:

1. [Consensus guards: transaction and block validity](https://github.com/ProofOfKeags/btc-verified/milestone/1)
   — Write down the rules that decide whether a transaction or block is
   valid, and prove that every valid block updates the set of spendable
   coins exactly as specified.
2. [The supply limit theorem](https://github.com/ProofOfKeags/btc-verified/milestone/2)
   — Prove that under those validity rules, the total number of bitcoins
   that can ever exist stays below 21 million.
3. [Proof of work and cumulative work](https://github.com/ProofOfKeags/btc-verified/milestone/3)
   — Define what it means for a block to prove work — the hash target its
   header must meet — and prove how that work adds up along a chain.
4. [The block tree and fork choice](https://github.com/ProofOfKeags/btc-verified/milestone/4)
   — Prove that when competing chains exist, Bitcoin's rule for choosing
   between them selects the valid chain backed by the most total work.
5. [The Core transcription track](https://github.com/ProofOfKeags/btc-verified/milestone/5)
   — Translate consensus-critical functions from Bitcoin Core's actual
   source code into Lean and prove they satisfy the specification, as is
   already done for its merkle-root computation.
6. [Script: tokenization and the execution core](https://github.com/ProofOfKeags/btc-verified/milestone/6)
   — Build a verified interpreter for the core of Bitcoin's Script
   language, and prove the standard payment types accept exactly the
   spends that present a correct signature.
7. [ByteArray transport and the full-chain demo](https://github.com/ProofOfKeags/btc-verified/milestone/7)
   — Make the verified components efficient enough for real use, and
   demonstrate it by checking actual Bitcoin mainnet history with them.

## Build

The separate [Lean kernel boundary](Kernel/README.md) adapts this specification
to a small, pinned slice of the public `bitcoinkernel.h` C interface.
`lake build kernel` builds the optional native library; its Lean operations
and transport proofs are part of the default build. This is not yet a complete
kernel replacement or a differential comparison with Core.

With Nix, enter the development shell first:

```
nix develop
```

```
lake exe cache get     # fetch the mathlib cache (first build only)
lake build             # the library, plus the golden vectors and axiom audit
lake test              # block 481824 through the block codec (fetched on first run)
lake lint
lake exe module-audit  # one type per module and instance ownership
```

`lake build` also elaborates `Tests/`: golden vectors that run the verified
decoder over real mainnet bytes (the first Bitcoin payment, the SegWit
activation coinbase, the first SegWit spend, the genesis block, block 170,
and the genesis → block 1 chain link) and an axiom audit that fails the
build if any headline theorem depends on `sorry` or an unexpected axiom.
`lake exe module-audit` checks the compiled library's module discipline.
For project-defined classes, instances live with the target type when that
type belongs to this project, or with the class when the type comes from a
dependency. The checker selects a single type argument and rejects cases
where it cannot determine an owner; it needs no per-instance allowlist.
`lake test` decodes the full SegWit activation block,
fetching it from a block explorer on first run and caching it locally (it is
public chain data, so it is not committed). See `CONTRIBUTING.md` for the
contribution workflow.

## License

Licensed under the Apache License, Version 2.0 — matching the Lean and Mathlib
ecosystem this builds on, and carrying an explicit patent grant. See
[`LICENSE`](LICENSE).

## About

`btc-verified` is built by Keagan McClelland ([@ProofOfKeags](https://x.com/ProofOfKeags),
[proofofkeags.com](https://proofofkeags.com)) — an independent Bitcoin/Lightning
engineer working toward verified cores for the protocol's correctness-critical
surfaces.

The thesis behind the work — why AI-assisted authorship is making formal
verification the defensible posture for protocol engineering, rather than a
luxury — is laid out in
[Formal Vibefication](https://proofofkeags.com/research/2026-05-12-formal-vibefication.html).
