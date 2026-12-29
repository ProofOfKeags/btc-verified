import Tests.GoldenVectors
/-!
  # Block fixtures

  The inline golden vectors stay small enough to read; a full real block does
  not. This module checks fixture blocks — raw mainnet bytes — through the
  verified block codec: decode, spot-check, re-encode byte-for-byte.

  A block is public chain data, reconstructible from any Bitcoin node, so
  fixtures are not committed: the test driver fetches each one on first run
  (from an esplora HTTP endpoint, by block hash) and caches it under
  `Tests/fixtures/`, which is gitignored. The download is authenticated end
  to end: the decoded header must double-SHA-256 to the requested block
  hash (so the 80 header bytes carry their proof of work), the merkle
  commitment pins every transaction's txid to that header, the BIP141
  witness commitment pins every witness byte to the coinbase the txid tree
  covers, and the spot-checks additionally pin the embedded transactions
  they name byte-for-byte. Up to double-SHA-256 collisions, no byte of a
  fixture can differ from the mainnet block.

  The one fixture so far is block 481824, the SegWit activation block: 1866
  transactions mixing the legacy and SegWit serializations, the SegWit
  coinbase, multi-input and multi-output spends, and CompactSize counts past
  the `0xfd` marker — every parsing corner a real block can exercise at once.

  Fetching and reading files is `IO`, so these checks run in the `tests`
  executable (`lake test`), not as elaboration-time `#guard`s.
-/

namespace Tests.BlockFixtures

open Tests.GoldenVectors BtcVerified BtcVerified.Serialize

/-- The bytes of a `ByteArray` as a list, in order. Tail-recursive (walks
backward, consing forward), so megabyte arrays are fine. -/
def byteArrayToList (u : ByteArray) : List UInt8 :=
  go u.size []
where
  /-- Cons `u[i-1] :: … :: u[size-1]` onto `acc`, from the back. -/
  go (i : Nat) (acc : List UInt8) : List UInt8 :=
    match i with
    | 0 => acc
    | i + 1 => go i (u.get! i :: acc)

/-- Decode a fixture block and check that it consumed every byte, that it
re-encodes to exactly the input, and that its header double-SHA-256s to the
expected block hash (given in display order, i.e. byte-reversed) — then apply
the fixture's own spot-checks.

The same block also runs through the packed codec, which must agree: same
decoded block, nothing unconsumed, byte-for-byte re-encoding. The agreement
theorems prove this for every input, which is why the packed codecs need no
elaboration-time `#guard` vectors of their own; running the fixture through
the *compiled* packed code checks the one link the theorems do not cover,
the Lean compiler. -/
def blockFixtureChecksOut (displayHash : String) (bytes : ByteArray)
    (spot : Block → Bool) : Bool :=
  let byteList := byteArrayToList bytes
  match hexBytes? displayHash, Codec.decode (α := Block) byteList with
  | some _, some (b, rest) =>
    rest == []
    && Codec.encode b == byteList
    && b.header.hash == hashOfDisplay displayHash
    && spot b
    && (match Packed.PackedCodec.decode (α := Block) bytes with
        | some (pb, prest) => pb == b && prest.size == 0
        | none => false)
    && Packed.PackedCodec.encode b == bytes
  | _, _ => false

/-- Spot-checks for block 481824 (2017-08-24), hash
`0000000000000000001c8018d9cb3b742ef25114f27563e3fc4a1902167f9893` — the
SegWit activation block. Header facts are from the block explorer; the
coinbase and the first SegWit spend must be byte-identical to the standalone
transaction vectors, tying the fixture to the inline `#guard`s. -/
def block481824Checks (b : Block) : Bool :=
  b.header.version == 0x20000002
  && b.header.prevBlockHash
    == hashOfDisplay "000000000000000000cbeff0b533f8e1189cf09dfbebf57a8ebe349362811b80"
  && b.header.merkleRoot
    == hashOfDisplay "6438250cad442b982801ae6994edb8a9ec63c0a0ba117779fbe7ef7f07cad140"
  && b.header.time == 1503539857
  && b.header.bits == 0x18013ce9
  && b.header.nonce == 575995682
  && b.txs.val.length == 1866
  -- The coinbase is the standalone SegWit-coinbase vector, byte for byte.
  && (match b.txs.val with
      | coinbase :: _ => some (Codec.encode coinbase) == hexBytes? segwitCoinbaseHex
      | _ => false)
  -- The first SegWit spend is one of this block's transactions, byte for byte.
  && (match hexBytes? firstSegwitSpendHex with
      | some spend => b.txs.val.any fun tx => Codec.encode tx == spend
      | none => false)
  -- Both serialization eras appear in the same block.
  && b.txs.val.any Tx.isSegWit
  && (b.txs.val.any fun tx => !tx.isSegWit)
  -- The header commits to all 1866 transaction ids through the merkle root,
  -- and the txid list is canonical. With the header-hash check above, every
  -- non-witness transaction byte is pinned: txids → merkle root → header →
  -- proof-of-work hash.
  && decide b.merkleCommits
  -- Bitcoin Core's own algorithm accepts the block: run on the real txid list,
  -- its `mutated` flag is clear — the model agrees with Core, which accepted
  -- block 481824 into the chain.
  && !(Impl.BitcoinCore.computeMerkleRoot (b.txs.val.map Tx.txid)).2
  -- The BIP141 witness commitment: wtxids → witness root → commitment
  -- output in the coinbase, whose bytes the txid tree pins. Witness bytes
  -- are all the txid tree misses, so with `merkleCommits` above every byte
  -- of the block is now authenticated, up to double-SHA-256 collisions.
  && decide b.witnessCommits
  -- SPV Merkle branch checks on real mainnet block 481824 (1866 txs, depth 11):
  -- verify coinbase (0), tx 1, first SegWit spend, and last tx (1865), and
  -- confirm that phantom duplicated-tail index 1866 recomputes the exact same
  -- merkle root yet is rejected by `Branch.verify` and `verifyTxInclusion`.
  && (let txids := b.txs.val.map Tx.txid
      let root := b.header.merkleRoot
      let checkIdx (i : Nat) : Bool :=
        match b.txs.val[i]? with
        | some tx => verifyTxInclusion (Merkle.Branch.ofList txids i) tx root
        | none => false
      let segwitIdx := match hexBytes? firstSegwitSpendHex with
        | some spend => b.txs.val.findIdx fun tx => Codec.encode tx == spend
        | none => b.txs.val.length
      let phantom1866 : Merkle.Branch :=
        ⟨1866, (Merkle.Branch.ofList txids 1864).siblings⟩
      let phantomRejected := match b.txs.val[1864]? with
        | some tx1864 =>
          phantom1866.computeRoot tx1864.txid == root
          && !phantom1866.verify tx1864.txid root
          && !verifyTxInclusion phantom1866 tx1864 root
        | none => false
      checkIdx 0 && checkIdx 1 && checkIdx segwitIdx && checkIdx 1865
      && phantomRejected)

/-- Where a fixture block is cached locally, by display hash. Gitignored. -/
def fixturePath (blockHash : String) : System.FilePath :=
  System.FilePath.mk "Tests" / "fixtures" / s!"block-{blockHash}.bin"

/-- The URL serving a block's raw bytes. Any esplora instance (or any Bitcoin
node via REST) serves the same bytes; blockstream.info is just a default. -/
def fixtureUrl (blockHash : String) : String :=
  s!"https://blockstream.info/api/block/{blockHash}/raw"

/-- Fetch a block's raw bytes into the local fixture cache if not already
present. Uses `curl`, since core Lean has no HTTP client. -/
def fetchFixture (blockHash : String) : IO System.FilePath := do
  let path := fixturePath blockHash
  if ← path.pathExists then
    return path
  if let some dir := path.parent then
    IO.FS.createDirAll dir
  let url := fixtureUrl blockHash
  IO.println s!"fetching block {blockHash}\n  from {url}\n  into {path}"
  let out ← IO.Process.output {
    cmd := "curl"
    args := #["--silent", "--show-error", "--fail", "--location",
              "--max-time", "120", "--output", path.toString, url]
  }
  unless out.exitCode == 0 do
    throw <| IO.userError
      s!"could not fetch fixture block {blockHash} (is the network up? is \
         curl installed?): {out.stderr}"
  return path

/-- Fetch (or reuse) a fixture block and run it through
`blockFixtureChecksOut`, reporting the result on stdout/stderr. Returns
`true` on success. -/
def checkFixture (blockHash : String) (spot : Block → Bool) : IO Bool := do
  let path ← fetchFixture blockHash
  let bytes ← IO.FS.readBinFile path
  if blockFixtureChecksOut blockHash bytes spot then
    IO.println s!"block {blockHash}: decoded, header hash verified, \
                  spot-checked, re-encoded byte-for-byte, packed codec agrees"
    return true
  else
    IO.eprintln s!"block {blockHash}: FAILED (cached at {path})"
    return false

end Tests.BlockFixtures
