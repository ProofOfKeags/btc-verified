import BtcVerified.Consensus.Subsidy
import BtcVerified.Consensus.BlockApply
import Tests.TransactionFixtures
import Tests.GoldenVectors
/-!
  # Subsidy schedule and monetary block-application spot checks

  Concrete elaboration-time `#guard` checks covering:
  * `Consensus.blockSubsidy` at historical and asymptotic halving boundaries.
  * Coinbase absolute lock-time finality (`IsFinalTx` on coinbase).
  * Coinbase-first connection order, whole-block pre-block BIP30 freshness vs.
    `enforceBip30 = false` historical carve-outs (including rejecting a
    same-block spend of an overwritten mature coinbase as immature, accepting
    direct coinbase overwrite, and rejecting `[cb, spend(T:0), T]` under
    `enforceBip30 = true`).
  * Accumulated block-fee `maxMoney` check (`bad-txns-accumulated-fee-outofrange`).
  * Omission of the mainnet genesis block's coinbase from the UTXO set.
-/

namespace Tests.SubsidyAndBlockApply

open BtcVerified BtcVerified.Consensus BtcVerified.Serialize
open Tests.TransactionFixtures Tests.GoldenVectors

set_option linter.hashCommand false

/-! ## Subsidy halving boundaries -/

-- Era 0 (genesis through block 209,999): 50 BTC.
#guard blockSubsidy 0 == 5_000_000_000
#guard blockSubsidy 209_999 == 5_000_000_000

-- Era 1 (first halving, block 210,000): 25 BTC.
#guard blockSubsidy 210_000 == 2_500_000_000

-- Era 2 (second halving, block 420,000): 12.5 BTC.
#guard blockSubsidy 420_000 == 1_250_000_000

-- Era 3 (third halving, block 630,000): 6.25 BTC.
#guard blockSubsidy 630_000 == 625_000_000

-- Era 4 (fourth halving, block 840,000): 3.125 BTC.
#guard blockSubsidy 840_000 == 312_500_000

-- Era 10 (first integer truncation, 5_000_000_000 >>> 10): 4_882_812 satoshis.
#guard blockSubsidy (10 * halvingInterval) == 4_882_812

-- Final nonzero era (era 32): 1 satoshi per block.
#guard blockSubsidy (32 * halvingInterval) == 1
#guard blockSubsidy (33 * halvingInterval - 1) == 1

-- Era 33 and beyond (including Core's 64-halving guard): 0 satoshis.
#guard blockSubsidy (33 * halvingInterval) == 0
#guard blockSubsidy (64 * halvingInterval) == 0
#guard blockSubsidy (100 * halvingInterval) == 0

/-! ## Monetary block-application regression checks -/

private def dummyHeader : BlockHeader :=
  { version := 1
    prevBlockHash := 0
    merkleRoot := 0
    time := 0
    bits := 0
    nonce := 0 }

private def mkBlock (txs : List Tx) (h : txs.length < 2 ^ 64 := by decide) : Block :=
  { header := dummyHeader, txs := ⟨txs, h⟩ }

private def acceptAllScripts : ScriptCheck := fun _ _ _ => true

private def ctxAt (h : Nat) : TxContext :=
  { height := h, blockTime := 1_700_000_000, medianTimePast := 1_700_000_000 }

private def fiftyBtcOut : TxOut :=
  { value := 5_000_000_000
    scriptPubKey := ⟨⟨[0x51], by decide⟩⟩ }

private def nonFinalCoinbase : Tx :=
  let inp : TxIn :=
    { prevout := OutPoint.null
      scriptSig := ⟨⟨[0x01, 0x02], by decide⟩⟩
      sequence := 0 }
  legacyTx [inp] [fiftyBtcOut] 101

private def finalOverrideCoinbase : Tx :=
  let inp : TxIn :=
    { prevout := OutPoint.null
      scriptSig := ⟨⟨[0x01, 0x02], by decide⟩⟩
      sequence := Consensus.sequenceFinal }
  legacyTx [inp] [fiftyBtcOut] 101

-- A non-final coinbase (lockTime = 101, sequence = 0) is rejected at height 100,
-- but accepted at height 102 or when overridden by `sequenceFinal`.
#guard (UtxoSet.empty.applyBlockChecked acceptAllScripts .blockTime true
  (ctxAt 100) (mkBlock [nonFinalCoinbase])).isNone
#guard (UtxoSet.empty.applyBlockChecked acceptAllScripts .blockTime true
  (ctxAt 102) (mkBlock [nonFinalCoinbase])).isSome
#guard (UtxoSet.empty.applyBlockChecked acceptAllScripts .blockTime true
  (ctxAt 100) (mkBlock [finalOverrideCoinbase])).isSome

-- Coinbase-first connection order + pre-block BIP30 check vs.
-- `enforceBip30 = false`:
-- A mature coinbase outpoint `dupOutPoint` exists in the pre-block UTXO set,
-- and a non-coinbase transaction in the same block tries to spend it.
-- With `enforceBip30 = true`, pre-block BIP30 rejects the block; with
-- `enforceBip30 = false`, applying the coinbase first overwrites `dupOutPoint`'s
-- provenance to `⟨100, true⟩`, so the later spend at height 100 is now immature
-- (`100 - 100 = 0 < 100`) and MUST ALSO be rejected, matching Bitcoin Core.
private def dupCoinbase : Tx :=
  legacyTx [coinbaseInput 2] [fiftyBtcOut]

private def dupOutPoint : OutPoint :=
  { txid := dupCoinbase.body.txid, vout := 0 }

private def preBlockWithMatureDup : UtxoSet :=
  UtxoSet.empty.insert dupOutPoint ⟨fiftyBtcOut, ⟨0, true⟩⟩

private def spendDupTx : Tx :=
  let inp : TxIn :=
    { prevout := dupOutPoint
      scriptSig := ⟨⟨[0x51], by decide⟩⟩
      sequence := Consensus.sequenceFinal }
  let out : TxOut :=
    { value := 4_999_999_000
      scriptPubKey := ⟨⟨[0x51, 0x51], by decide⟩⟩ }
  legacyTx [inp] [out]

private def spendSameBlockDup : Block :=
  mkBlock [dupCoinbase, spendDupTx]

#guard (preBlockWithMatureDup.applyBlockChecked acceptAllScripts .blockTime true
  (ctxAt 100) spendSameBlockDup).isNone

#guard (preBlockWithMatureDup.applyBlockChecked acceptAllScripts .blockTime false
  (ctxAt 100) spendSameBlockDup).isNone

-- Direct duplicate coinbase overwrite without spending it in the same block
-- (modeling historical mainnet blocks 91,842 and 91,880): rejected when
-- `enforceBip30 = true`, accepted when `enforceBip30 = false` with the
-- monetary bound preserved.
#guard (preBlockWithMatureDup.applyBlockChecked acceptAllScripts .blockTime true
  (ctxAt 100) (mkBlock [dupCoinbase])).isNone

#guard match preBlockWithMatureDup.applyBlockChecked acceptAllScripts .blockTime false
    (ctxAt 100) (mkBlock [dupCoinbase]) with
  | some next =>
      next.totalValue ≤ preBlockWithMatureDup.totalValue + blockSubsidy 100
      && next.totalValue == 5_000_000_000
  | none => false

-- Whole-block pre-block BIP30 scan: a block `[cb, spend(T:0), T]` where `T:0`
-- exists in the pre-block UTXO set is rejected when `enforceBip30 = true` even
-- though `cb` is fresh and `spend(T:0)` spends `T:0` before `T` executes.
-- Disabling `enforceBip30` accepts the same block, confirming pre-block BIP30
-- is the sole rejecting check.
private def bip30SeedOutPoint : OutPoint :=
  ordinaryInput.prevout

private def bip30RecreatedTx : Tx :=
  let inp : TxIn :=
    { prevout := bip30SeedOutPoint
      scriptSig := ⟨⟨[0x51], by decide⟩⟩
      sequence := Consensus.sequenceFinal }
  let out : TxOut :=
    { value := 900
      scriptPubKey := ⟨⟨[0x51], by decide⟩⟩ }
  legacyTx [inp] [out]

private def bip30RecreatedOutPoint : OutPoint :=
  { txid := bip30RecreatedTx.body.txid, vout := 0 }

private def bip30SpendFirstTx : Tx :=
  let inp : TxIn :=
    { prevout := bip30RecreatedOutPoint
      scriptSig := ⟨⟨[0x51], by decide⟩⟩
      sequence := Consensus.sequenceFinal }
  let out : TxOut :=
    { value := 800
      scriptPubKey := ⟨⟨[0x51, 0x51], by decide⟩⟩ }
  legacyTx [inp] [out]

private def preBlockWithRecreatedTx : UtxoSet :=
  let seedOut : TxOut := { value := 1000, scriptPubKey := ⟨⟨[0x51], by decide⟩⟩ }
  let recreatedOut : TxOut := { value := 900, scriptPubKey := ⟨⟨[0x51], by decide⟩⟩ }
  (UtxoSet.empty.insert bip30SeedOutPoint ⟨seedOut, ⟨0, false⟩⟩).insert
    bip30RecreatedOutPoint ⟨recreatedOut, ⟨0, false⟩⟩

private def bip30WholeBlock : Block :=
  mkBlock [dupCoinbase, bip30SpendFirstTx, bip30RecreatedTx]

#guard (preBlockWithRecreatedTx.applyBlockChecked acceptAllScripts .blockTime true
  (ctxAt 100) bip30WholeBlock).isNone

#guard (preBlockWithRecreatedTx.applyBlockChecked acceptAllScripts .blockTime false
  (ctxAt 100) bip30WholeBlock).isSome

-- Accumulated block-fee `maxMoney` check (`bad-txns-accumulated-fee-outofrange`):
-- on an arbitrary UTXO set with two `maxMoney` coins, two non-coinbase txs each
-- paying fee `maxMoney` both pass per-tx admissibility (total fees `2 * maxMoney`),
-- yet `applyBlockChecked` rejects the block while accepting either tx alone.
private def zeroSatOut : TxOut :=
  { value := 0, scriptPubKey := ⟨⟨[0x51], by decide⟩⟩ }

private def feeOutPoint1 : OutPoint :=
  { txid := ordinaryInput.prevout.txid, vout := 0 }

private def feeOutPoint2 : OutPoint :=
  { txid := ordinaryInput.prevout.txid, vout := 1 }

private def maxMoneyFeeTx1 : Tx :=
  let inp : TxIn :=
    { prevout := feeOutPoint1
      scriptSig := ⟨⟨[0x51], by decide⟩⟩
      sequence := Consensus.sequenceFinal }
  legacyTx [inp] [zeroSatOut]

private def maxMoneyFeeTx2 : Tx :=
  let inp : TxIn :=
    { prevout := feeOutPoint2
      scriptSig := ⟨⟨[0x51], by decide⟩⟩
      sequence := Consensus.sequenceFinal }
  legacyTx [inp] [zeroSatOut]

private def preBlockWithTwoMaxMoneyCoins : UtxoSet :=
  (UtxoSet.empty.insert feeOutPoint1 ⟨maxMoneyOutput, ⟨0, false⟩⟩).insert
    feeOutPoint2 ⟨maxMoneyOutput, ⟨0, false⟩⟩

#guard ((preBlockWithTwoMaxMoneyCoins.apply ⟨100, true⟩ dupCoinbase.body).applyNonCoinbaseTxs
  acceptAllScripts .blockTime (ctxAt 100) [maxMoneyFeeTx1, maxMoneyFeeTx2]).isSome

#guard (preBlockWithTwoMaxMoneyCoins.applyBlockChecked acceptAllScripts .blockTime true
  (ctxAt 100) (mkBlock [dupCoinbase, maxMoneyFeeTx1])).isSome

#guard (preBlockWithTwoMaxMoneyCoins.applyBlockChecked acceptAllScripts .blockTime true
  (ctxAt 100) (mkBlock [dupCoinbase, maxMoneyFeeTx1, maxMoneyFeeTx2])).isNone

-- Genesis block: accepted at height 0, but its 50 BTC coinbase output is NOT
-- inserted into the UTXO set (`totalValue == 0`), matching Bitcoin Core.
#guard match hexBytes? genesisBlockHex >>= Codec.decode (α := Block) with
  | some (genesis, []) =>
      match applyChainChecked (fun _ => acceptAllScripts) (fun _ => .blockTime)
          (fun _ => true) (fun _ => genesis.header.time.toNat)
          (fun _ => genesis.header.time.toNat) [genesis] with
      | some final =>
          final.totalValue == 0
          && match genesis.txs.val with
             | cb :: _ => (final.lookup ⟨cb.body.txid, 0⟩).isNone
             | [] => false
      | none => false
  | _ => false

-- A malformed genesis block (empty transaction list) is still rejected.
#guard (applyChainChecked (fun _ => acceptAllScripts) (fun _ => .blockTime)
  (fun _ => true) (fun _ => 0) (fun _ => 0) [mkBlock []]).isNone

end Tests.SubsidyAndBlockApply
