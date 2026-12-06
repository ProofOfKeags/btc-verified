import BtcVerified.Block.Block
import BtcVerified.Consensus.ApplyChecked
import BtcVerified.Consensus.CoinbaseStateless
import BtcVerified.Consensus.Subsidy
/-!
  # Monetary block-application model and the 21-million supply limit

  Composes the per-transaction guarded step (`UtxoSet.applyChecked`), the
  coinbase transaction-local premises (`Tx.CoinbaseWellFormed`), coinbase
  absolute lock-time finality (`TxBody.isLockTimeSatisfied`), parameterized
  pre-block BIP30 freshness (`enforceBip30`), and the block subsidy schedule
  (`Consensus.blockSubsidy`) into a checked monetary block-extension step and a
  checked chain fold starting from `UtxoSet.empty`.

  Scope boundary: `applyBlockChecked` and `applyChainChecked` formalize the
  **monetary block-application model** (transaction stateless and contextual
  validity, coinbase well-formedness and finality, parameterized pre-block
  BIP30 freshness, the subsidy-plus-fees coinbase cap, and omission of the
  genesis coinbase from the UTXO set). Block header checks, proof of work,
  merkle roots, block weight, and witness commitments are outside this leaf and
  belong to separate layers.

  Each block is checked in Bitcoin Core's `ConnectBlock` order: first verify the
  coinbase transaction's stateless premises, absolute lock-time finality
  ([Bitcoin Core v28.0, `validation.cpp` lines
  4231–4237](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L4231-L4237)),
  and — when `enforceBip30` is enabled — whole-block pre-block BIP30 freshness
  across every transaction in `block.txs.val` against the pre-block UTXO set
  `utxos` ([Bitcoin Core v28.0, `validation.cpp` lines
  2561–2577](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L2561-L2577));
  next apply the coinbase first with coinbase provenance at the block's height
  (`afterCb := utxos.apply ⟨ctx.height, true⟩ cb.body`), fold every non-coinbase
  transaction starting from `afterCb` through `UtxoSet.applyChecked` (recording
  the exact cumulative fees dropped from `afterCb`), and enforce both the
  accumulated-fee range bound (`fees ≤ Consensus.maxMoney`, matching Core's
  `bad-txns-accumulated-fee-outofrange`) and the coinbase output cap
  (`subsidy + fees`). Parameterizing `enforceBip30 : Nat → Bool` follows this
  repository's activation-parameter discipline: setting
  `enforceBip30 91842 = false` and `enforceBip30 91880 = false` admits the two
  historical mainnet duplicate-coinbase blocks without embedding mainnet heights
  into consensus premises.

  In `applyChainChecked`, height `0` (genesis) is handled explicitly to match
  Bitcoin Core ([Bitcoin Core v28.0, `validation.cpp` lines
  2448–2454](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L2448-L2454)):
  the genesis block is validated, but its coinbase output is never inserted into
  the UTXO set, leaving `UtxoSet.empty` for height `1` onward.

  From the per-transaction accounting identity and the unconditional machine
  bound `UtxoSet.totalValue_apply_le_add_outputs`, every accepted block
  increases `totalValue` by at most `Consensus.blockSubsidy ctx.height` (the
  block delta invariant), regardless of `enforceBip30`. Inducting along any
  accepted chain of any length from `UtxoSet.empty` bounds `totalValue` by the
  post-genesis cumulative subsidy, hence by `2_099_994_997_690_000` satoshis
  (`20_999_949.9769` BTC, reflecting the unspendable 50 BTC genesis coinbase),
  by `2_099_999_997_690_000` satoshis (`20_999_999.9769` BTC), and strictly
  below `Consensus.maxMoney` (21 million BTC).

  Checked claims:

  * `UtxoSet.applyNonCoinbaseTxs_eq_some_iff`: the non-coinbase fold succeeds
    exactly when each transaction is sequentially well-formed and admissible,
    and then agrees with the guard-free sequential application.
  * `UtxoSet.totalValue_applyNonCoinbaseTxs`: after a successful non-coinbase
    fold, total value plus cumulative fees equals total value before
    (subtraction-free in `Nat`).
  * `UtxoSet.totalValue_applyNonCoinbaseTxs_le`: a successful non-coinbase fold
    never increases the total value held in the UTXO set.
  * `UtxoSet.applyBlockChecked_eq_some_iff`: checked block application succeeds
    with `next` exactly when the block begins with a well-formed,
    lock-time-final coinbase, whole-block pre-block BIP30 freshness holds
    against `utxos` when `enforceBip30 = true`, folding the non-coinbase
    transactions from `utxos.apply ⟨ctx.height, true⟩ cb.body` yields `next`,
    accumulated block fees stay within `Consensus.maxMoney`, and the coinbase
    output sum stays within subsidy plus fees.
  * `UtxoSet.totalValue_applyBlockChecked_le`: the block delta invariant — a
    checked block extension at height `ctx.height` increases `totalValue` by at
    most `Consensus.blockSubsidy ctx.height`, for any `enforceBip30 : Bool`.
  * `supply_limit_le_sum_subsidy_from_one` / `supply_limit_le_sum_subsidy`: for
    any accepted chain of `n` blocks starting from genesis, `totalValue` is at
    most the sum of block subsidies over heights `1 .. n - 1` (and hence over
    `0 .. n - 1`).
  * `supply_limit_le_spendable_exact` / `supply_limit_le_exact`: for any
    accepted chain of any length, `totalValue` is at most
    `2_099_994_997_690_000` satoshis (excluding the unspendable genesis
    coinbase) and at most `2_099_999_997_690_000` satoshis.
  * `supply_limit_lt_maxMoney`: the 21-million supply limit theorem — for any
    accepted chain of any length, `totalValue < Consensus.maxMoney`.
-/

namespace BtcVerified

/-! ## Non-coinbase transaction fold -/

/-- The satoshi fee of a transaction relative to a UTXO set: total value spent
minus total value created in `Nat`. Meaningful when inputs cover outputs. -/
def UtxoSet.txFee (utxos : UtxoSet) (tx : Tx) : Nat :=
  (tx.body.spends.map utxos.valueAt).sum
    - (tx.body.outputs.val.map fun output => output.value.toNat).sum

/-- The cumulative fees of a list of non-coinbase transactions as each
executes sequentially against the UTXO set left by the preceding ones under
non-coinbase provenance at `height`. -/
def UtxoSet.blockFees (utxos : UtxoSet) (height : Nat) : List Tx → Nat
  | [] => 0
  | tx :: rest =>
      utxos.txFee tx + (utxos.apply ⟨height, false⟩ tx.body).blockFees height rest

/-- Sequential guard-free application of a list of non-coinbase transactions
under non-coinbase provenance at `height`. -/
def UtxoSet.applyNonCoinbaseTxsUnchecked (utxos : UtxoSet) (height : Nat) :
    List Tx → UtxoSet
  | [] => utxos
  | tx :: rest =>
      (utxos.apply ⟨height, false⟩ tx.body).applyNonCoinbaseTxsUnchecked height rest

/-- The specification proposition for sequential non-coinbase transaction
validity: each transaction is well-formed and admissible against the UTXO set
produced by the preceding transactions. -/
def UtxoSet.NonCoinbaseTxsValid (scriptOk : ScriptCheck) (utxos : UtxoSet)
    (clock : LockTimeClock) (ctx : TxContext) : List Tx → Prop
  | [] => True
  | tx :: rest =>
      tx.WellFormed
        ∧ Tx.Admissible scriptOk utxos clock ctx tx
        ∧ (utxos.apply ⟨ctx.height, false⟩ tx.body).NonCoinbaseTxsValid
            scriptOk clock ctx rest

/-- Checked sequential fold of a block's non-coinbase transactions through
`UtxoSet.applyChecked`. Returns `none` if any transaction fails its stateless
or contextual premises. -/
def UtxoSet.applyNonCoinbaseTxs (scriptOk : ScriptCheck) (utxos : UtxoSet)
    (clock : LockTimeClock) (ctx : TxContext) : List Tx → Option UtxoSet
  | [] => some utxos
  | tx :: rest =>
      match utxos.applyChecked scriptOk clock ctx tx with
      | some mid => mid.applyNonCoinbaseTxs scriptOk clock ctx rest
      | none => none

/-- The checked non-coinbase fold succeeds with `after` iff every transaction
in the list is sequentially well-formed and admissible and `after` equals the
guard-free sequential application. -/
theorem UtxoSet.applyNonCoinbaseTxs_eq_some_iff {scriptOk : ScriptCheck}
    {utxos after : UtxoSet} {clock : LockTimeClock} {ctx : TxContext}
    {txs : List Tx} :
    utxos.applyNonCoinbaseTxs scriptOk clock ctx txs = some after
      ↔ utxos.NonCoinbaseTxsValid scriptOk clock ctx txs
          ∧ after = utxos.applyNonCoinbaseTxsUnchecked ctx.height txs := by
  induction txs generalizing utxos with
  | nil =>
      simp only [applyNonCoinbaseTxs, NonCoinbaseTxsValid, applyNonCoinbaseTxsUnchecked,
        Option.some.injEq, true_and, eq_comm]
  | cons tx rest ih =>
      simp only [applyNonCoinbaseTxs, NonCoinbaseTxsValid, applyNonCoinbaseTxsUnchecked]
      cases hstep : utxos.applyChecked scriptOk clock ctx tx with
      | none =>
          refine iff_of_false (fun h => by cases h) ?_
          rintro ⟨⟨hwf, hadm, -⟩, -⟩
          have hsome : utxos.applyChecked scriptOk clock ctx tx
              = some (utxos.apply ⟨ctx.height, false⟩ tx.body) :=
            applyChecked_eq_some_iff.mpr ⟨hwf, hadm, rfl⟩
          rw [hstep] at hsome
          cases hsome
      | some mid =>
          obtain ⟨hwf, hadm, rfl⟩ := applyChecked_eq_some_iff.mp hstep
          rw [ih]
          exact ⟨fun ⟨hrest, hafter⟩ => ⟨⟨hwf, hadm, hrest⟩, hafter⟩,
            fun ⟨⟨_, _, hrest⟩, hafter⟩ => ⟨hrest, hafter⟩⟩

/-- Accounting identity for the non-coinbase fold, subtraction-free in `Nat`:
total value after the fold plus cumulative fees equals total value before. -/
theorem UtxoSet.totalValue_applyNonCoinbaseTxs {scriptOk : ScriptCheck}
    {utxos after : UtxoSet} {clock : LockTimeClock} {ctx : TxContext}
    {txs : List Tx}
    (h : utxos.applyNonCoinbaseTxs scriptOk clock ctx txs = some after) :
    after.totalValue + utxos.blockFees ctx.height txs = utxos.totalValue := by
  induction txs generalizing utxos with
  | nil =>
      simp only [applyNonCoinbaseTxs, Option.some.injEq] at h
      subst h
      simp [blockFees]
  | cons tx rest ih =>
      simp only [applyNonCoinbaseTxs] at h
      cases hstep : utxos.applyChecked scriptOk clock ctx tx with
      | none =>
          rw [hstep] at h
          cases h
      | some mid =>
          rw [hstep] at h
          obtain ⟨hwf, hadm, rfl⟩ := applyChecked_eq_some_iff.mp hstep
          have hrest := ih h
          have htx := totalValue_apply_of_admissible hwf hadm
            (provenance := ⟨ctx.height, false⟩)
          have hcover := hadm.values_cover
          unfold blockFees txFee
          omega

/-- A successful non-coinbase fold never increases the total value held by the
UTXO set. -/
theorem UtxoSet.totalValue_applyNonCoinbaseTxs_le {scriptOk : ScriptCheck}
    {utxos after : UtxoSet} {clock : LockTimeClock} {ctx : TxContext}
    {txs : List Tx}
    (h : utxos.applyNonCoinbaseTxs scriptOk clock ctx txs = some after) :
    after.totalValue ≤ utxos.totalValue := by
  have hid := totalValue_applyNonCoinbaseTxs h
  omega

/-- Under a successful non-coinbase fold, cumulative fees equal the drop in
total UTXO value. -/
theorem UtxoSet.blockFees_eq_sub_of_applyNonCoinbaseTxs {scriptOk : ScriptCheck}
    {utxos after : UtxoSet} {clock : LockTimeClock} {ctx : TxContext}
    {txs : List Tx}
    (h : utxos.applyNonCoinbaseTxs scriptOk clock ctx txs = some after) :
    utxos.blockFees ctx.height txs = utxos.totalValue - after.totalValue := by
  have hid := totalValue_applyNonCoinbaseTxs h
  omega

/-! ## Checked block application and the block delta invariant -/

/-- Checked monetary block-extension step on the UTXO set, matching Bitcoin
Core's `ConnectBlock` connection order: require a non-empty block whose first
transaction is a well-formed, lock-time-final coinbase ([Bitcoin Core v28.0,
`validation.cpp` lines
4231–4237](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L4231-L4237));
when `enforceBip30 = true`, check whole-block pre-block BIP30 freshness across
every transaction in `block.txs.val` against the pre-block UTXO set `utxos`
([Bitcoin Core v28.0, `validation.cpp` lines
2561–2577](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L2561-L2577));
apply the coinbase first with coinbase provenance at `ctx.height`; fold the
remaining non-coinbase transactions from that post-coinbase UTXO set through
`applyNonCoinbaseTxs`; and check both that accumulated block fees do not exceed
`Consensus.maxMoney` (`bad-txns-accumulated-fee-outofrange`) and that the
coinbase output sum does not exceed `blockSubsidy ctx.height` plus collected
fees. Block header checks, PoW, merkle roots, block weight, and witness
commitments are outside this monetary transition step. -/
def UtxoSet.applyBlockChecked (scriptOk : ScriptCheck) (utxos : UtxoSet)
    (clock : LockTimeClock) (enforceBip30 : Bool) (ctx : TxContext)
    (block : Block) : Option UtxoSet :=
  match block.txs.val with
  | [] => none
  | cb :: nonCoinbase =>
      if decide cb.CoinbaseWellFormed
          && cb.body.isLockTimeSatisfied clock ctx
          && (!enforceBip30
              || block.txs.val.all (fun tx =>
                  tx.body.creates.all (fun entry => (utxos.lookup entry.1).isNone))) then
        let afterCb := utxos.apply ⟨ctx.height, true⟩ cb.body
        match afterCb.applyNonCoinbaseTxs scriptOk clock ctx nonCoinbase with
        | none => none
        | some final =>
            let cbOut := (cb.body.outputs.val.map fun o => o.value.toNat).sum
            let fees := afterCb.blockFees ctx.height nonCoinbase
            if decide (fees ≤ Consensus.maxMoney)
                && decide (cbOut ≤ Consensus.blockSubsidy ctx.height + fees) then
              some final
            else
              none
      else
        none

/-- Exact characterization of checked block application: it returns `some next`
iff the block consists of a well-formed, lock-time-final coinbase followed by
`nonCoinbase`, every transaction's created outpoints are absent from the
pre-block UTXO set `utxos` whenever `enforceBip30 = true`, folding `nonCoinbase`
from `utxos.apply ⟨ctx.height, true⟩ cb.body` yields `next`, accumulated block
fees stay within `Consensus.maxMoney`, and the coinbase output sum is at most
the block subsidy plus collected fees. -/
theorem UtxoSet.applyBlockChecked_eq_some_iff {scriptOk : ScriptCheck}
    {utxos next : UtxoSet} {clock : LockTimeClock} {enforceBip30 : Bool}
    {ctx : TxContext} {block : Block} :
    utxos.applyBlockChecked scriptOk clock enforceBip30 ctx block = some next
      ↔ ∃ cb nonCoinbase,
          block.txs.val = cb :: nonCoinbase
          ∧ cb.CoinbaseWellFormed
          ∧ cb.body.LockTimeSatisfied clock ctx
          ∧ (enforceBip30 = true →
              ∀ tx ∈ block.txs.val, ∀ o ∈ tx.body.creates.map Prod.fst, o ∉ utxos)
          ∧ (utxos.apply ⟨ctx.height, true⟩ cb.body).applyNonCoinbaseTxs
              scriptOk clock ctx nonCoinbase = some next
          ∧ (utxos.apply ⟨ctx.height, true⟩ cb.body).blockFees ctx.height nonCoinbase
              ≤ Consensus.maxMoney
          ∧ (cb.body.outputs.val.map fun o => o.value.toNat).sum
              ≤ Consensus.blockSubsidy ctx.height
                + (utxos.apply ⟨ctx.height, true⟩ cb.body).blockFees ctx.height nonCoinbase := by
  unfold applyBlockChecked
  cases htxs : block.txs.val with
  | nil =>
      refine iff_of_false (fun h => by cases h) ?_
      rintro ⟨_, _, hcons, -⟩
      cases hcons
  | cons cb nonCoinbase =>
      dsimp only
      constructor
      · intro h
        split at h
        · next hcb =>
            simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
              decide_eq_true_eq, TxBody.isLockTimeSatisfied_iff, List.all_eq_true] at hcb
            obtain ⟨⟨hcbwf, hcbfinal⟩, hbip30⟩ := hcb
            cases hfold :
                (utxos.apply ⟨ctx.height, true⟩ cb.body).applyNonCoinbaseTxs
                  scriptOk clock ctx nonCoinbase with
            | none =>
                rw [hfold] at h
                cases h
            | some final =>
                rw [hfold] at h
                dsimp only at h
                split at h
                · next hbounds =>
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
                    obtain ⟨hfees, hcap⟩ := hbounds
                    simp only [Option.some.injEq] at h
                    subst h
                    refine ⟨cb, nonCoinbase, rfl, hcbwf, hcbfinal, ?_, hfold, hfees, hcap⟩
                    intro henf tx htx o ho
                    rcases hbip30 with hfalse | hall
                    · rw [henf] at hfalse
                      cases hfalse
                    · obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp ho
                      have hnone := hall tx htx entry hentry
                      rw [Option.isNone_iff_eq_none, Finmap.lookup_eq_none] at hnone
                      exact hnone
                · cases h
        · cases h
      · rintro ⟨cb', nonCoinbase', hcons, hcbwf, hcbfinal, hbip30, hfold, hfees, hcap⟩
        cases hcons
        have hcb :
            (decide cb.CoinbaseWellFormed
              && cb.body.isLockTimeSatisfied clock ctx
              && (!enforceBip30
                  || (cb :: nonCoinbase).all (fun tx =>
                      tx.body.creates.all (fun entry => (utxos.lookup entry.1).isNone))))
              = true := by
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
            decide_eq_true_eq, TxBody.isLockTimeSatisfied_iff, List.all_eq_true]
          refine ⟨⟨hcbwf, hcbfinal⟩, ?_⟩
          cases enforceBip30 with
          | false => exact Or.inl rfl
          | true =>
              refine Or.inr fun tx htx entry hentry => ?_
              rw [Option.isNone_iff_eq_none, Finmap.lookup_eq_none]
              exact hbip30 rfl tx htx _ (List.mem_map_of_mem hentry)
        rw [if_pos hcb, hfold]
        dsimp only
        rw [if_pos (by simp [hfees, hcap])]

/-- The block delta invariant: if a checked block extension at height
`ctx.height` transitions `utxos` to `next`, then `next.totalValue` exceeds
`utxos.totalValue` by at most `Consensus.blockSubsidy ctx.height`. Holds
unconditionally for every `enforceBip30 : Bool` (including historical
duplicate-coinbase blocks where `enforceBip30 = false`), because overwriting an
existing coin in `UtxoSet.apply` only removes value before inserting. -/
theorem UtxoSet.totalValue_applyBlockChecked_le {scriptOk : ScriptCheck}
    {utxos next : UtxoSet} {clock : LockTimeClock} {enforceBip30 : Bool}
    {ctx : TxContext} {block : Block}
    (h : utxos.applyBlockChecked scriptOk clock enforceBip30 ctx block = some next) :
    next.totalValue ≤ utxos.totalValue + Consensus.blockSubsidy ctx.height := by
  obtain ⟨cb, nonCoinbase, _, _, _, _, hfold, _, hcap⟩ :=
    applyBlockChecked_eq_some_iff.mp h
  have hnoncb := totalValue_applyNonCoinbaseTxs hfold
  have hcb := totalValue_apply_le_add_outputs (utxos := utxos)
    (provenance := ⟨ctx.height, true⟩) (body := cb.body)
  omega

/-! ## Valid chain fold and the 21-million supply limit theorem -/

/-- Checked chain fold starting at `startHeight` from UTXO set `utxos`,
advancing the height by one for each block in chronological order. Evaluation
parameters (`scriptOk`, `clock`, `enforceBip30`, `blockTime`, `medianTimePast`)
may vary by height to accommodate soft-fork activations, historical BIP30
carve-outs (setting `enforceBip30 91842 = false` and
`enforceBip30 91880 = false` on mainnet), and per-block timestamps. -/
def UtxoSet.applyChainCheckedFrom (scriptOk : Nat → ScriptCheck)
    (clock : Nat → LockTimeClock) (enforceBip30 : Nat → Bool)
    (blockTime medianTimePast : Nat → Nat)
    (startHeight : Nat) (utxos : UtxoSet) : List Block → Option UtxoSet
  | [] => some utxos
  | block :: rest =>
      let ctx : TxContext := ⟨startHeight, blockTime startHeight, medianTimePast startHeight⟩
      match utxos.applyBlockChecked (scriptOk startHeight) (clock startHeight)
          (enforceBip30 startHeight) ctx block with
      | some next =>
          next.applyChainCheckedFrom scriptOk clock enforceBip30 blockTime medianTimePast
            (startHeight + 1) rest
      | none => none

/-- Checked chain fold starting from height `0` (genesis) and the empty UTXO
set (`UtxoSet.empty`). Matches Bitcoin Core's genesis special case ([Bitcoin
Core v28.0, `validation.cpp` lines
2448–2454](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L2448-L2454)):
the genesis block at height `0` is validated, but its coinbase output is not
inserted into the UTXO set, leaving `UtxoSet.empty` (`totalValue = 0`) when
connecting height `1` onward. -/
def applyChainChecked (scriptOk : Nat → ScriptCheck)
    (clock : Nat → LockTimeClock) (enforceBip30 : Nat → Bool)
    (blockTime medianTimePast : Nat → Nat)
    (blocks : List Block) : Option UtxoSet :=
  match blocks with
  | [] => some UtxoSet.empty
  | genesis :: rest =>
      let ctx0 : TxContext := ⟨0, blockTime 0, medianTimePast 0⟩
      match UtxoSet.empty.applyBlockChecked (scriptOk 0) (clock 0)
          (enforceBip30 0) ctx0 genesis with
      | some _ =>
          UtxoSet.empty.applyChainCheckedFrom scriptOk clock enforceBip30
            blockTime medianTimePast 1 rest
      | none => none

/-- Inducting the block delta invariant across any valid chain segment shows
that total value grows by at most the sum of block subsidies over the segment's
heights. -/
theorem UtxoSet.totalValue_applyChainCheckedFrom_le
    {scriptOk : Nat → ScriptCheck} {clock : Nat → LockTimeClock}
    {enforceBip30 : Nat → Bool} {blockTime medianTimePast : Nat → Nat}
    {startHeight : Nat} {utxos final : UtxoSet} {blocks : List Block}
    (h : utxos.applyChainCheckedFrom scriptOk clock enforceBip30 blockTime medianTimePast
      startHeight blocks = some final) :
    final.totalValue ≤
      utxos.totalValue
        + (Finset.range blocks.length).sum
            (fun i => Consensus.blockSubsidy (startHeight + i)) := by
  induction blocks generalizing startHeight utxos with
  | nil =>
      simp only [applyChainCheckedFrom, Option.some.injEq] at h
      subst h
      simp
  | cons block rest ih =>
      simp only [applyChainCheckedFrom] at h
      cases hblk : utxos.applyBlockChecked (scriptOk startHeight) (clock startHeight)
          (enforceBip30 startHeight)
          ⟨startHeight, blockTime startHeight, medianTimePast startHeight⟩ block with
      | none =>
          rw [hblk] at h
          cases h
      | some next =>
          rw [hblk] at h
          have hdelta := totalValue_applyBlockChecked_le hblk
          dsimp only at hdelta
          have hrest := ih h
          have hsum :
              (Finset.range (block :: rest).length).sum
                  (fun i => Consensus.blockSubsidy (startHeight + i))
                = Consensus.blockSubsidy startHeight
                    + (Finset.range rest.length).sum
                        (fun i => Consensus.blockSubsidy (startHeight + 1 + i)) := by
            rw [List.length_cons, Finset.sum_range_succ', Nat.add_zero, Nat.add_comm]
            congr 1
            refine Finset.sum_congr rfl ?_
            intro i _
            congr 1
            omega
          omega

/-- Because the genesis block's coinbase is omitted from the UTXO set, any
accepted chain of `blocks.length` blocks holds at most the cumulative block
subsidy over post-genesis heights `1 .. blocks.length - 1`. -/
theorem supply_limit_le_sum_subsidy_from_one
    {scriptOk : Nat → ScriptCheck} {clock : Nat → LockTimeClock}
    {enforceBip30 : Nat → Bool} {blockTime medianTimePast : Nat → Nat}
    {blocks : List Block} {utxos : UtxoSet}
    (h : applyChainChecked scriptOk clock enforceBip30 blockTime medianTimePast blocks
      = some utxos) :
    utxos.totalValue ≤
      (Finset.range (blocks.length - 1)).sum
        (fun i => Consensus.blockSubsidy (1 + i)) := by
  cases blocks with
  | nil =>
      simp only [applyChainChecked, Option.some.injEq] at h
      subst h
      simp [UtxoSet.totalValue_empty]
  | cons genesis rest =>
      simp only [applyChainChecked] at h
      cases h0 : UtxoSet.empty.applyBlockChecked (scriptOk 0) (clock 0)
          (enforceBip30 0) ⟨0, blockTime 0, medianTimePast 0⟩ genesis with
      | none =>
          rw [h0] at h
          cases h
      | some _ =>
          rw [h0] at h
          have hle := UtxoSet.totalValue_applyChainCheckedFrom_le h
          rw [UtxoSet.totalValue_empty, Nat.zero_add] at hle
          simpa only [List.length_cons, Nat.add_sub_cancel] using hle

/-- For any accepted chain of `blocks.length` blocks starting from the empty
UTXO set, the resulting UTXO set holds at most the cumulative block subsidy
across those heights. -/
theorem supply_limit_le_sum_subsidy
    {scriptOk : Nat → ScriptCheck} {clock : Nat → LockTimeClock}
    {enforceBip30 : Nat → Bool} {blockTime medianTimePast : Nat → Nat}
    {blocks : List Block} {utxos : UtxoSet}
    (h : applyChainChecked scriptOk clock enforceBip30 blockTime medianTimePast blocks
      = some utxos) :
    utxos.totalValue ≤ (Finset.range blocks.length).sum Consensus.blockSubsidy := by
  have h1 := supply_limit_le_sum_subsidy_from_one h
  cases blocks with
  | nil =>
      simpa using h1
  | cons genesis rest =>
      have hsplit :
          (Finset.range (genesis :: rest).length).sum Consensus.blockSubsidy
            = (Finset.range rest.length).sum (fun i => Consensus.blockSubsidy (1 + i))
                + Consensus.blockSubsidy 0 := by
        rw [List.length_cons, Finset.sum_range_succ']
        congr 1
        refine Finset.sum_congr rfl ?_
        intro i _
        congr 1
        omega
      simp only [List.length_cons, Nat.add_sub_cancel] at h1
      omega

/-- Exact spendable satoshi supply cap reflecting the unspendable 50 BTC
genesis coinbase: for any accepted chain of any length, the resulting UTXO set
holds at most `2_099_994_997_690_000` satoshis (`20_999_949.9769` BTC). -/
theorem supply_limit_le_spendable_exact
    {scriptOk : Nat → ScriptCheck} {clock : Nat → LockTimeClock}
    {enforceBip30 : Nat → Bool} {blockTime medianTimePast : Nat → Nat}
    {blocks : List Block} {utxos : UtxoSet}
    (h : applyChainChecked scriptOk clock enforceBip30 blockTime medianTimePast blocks
      = some utxos) :
    utxos.totalValue ≤ 2_099_994_997_690_000 := by
  have h1 := supply_limit_le_sum_subsidy_from_one h
  cases blocks with
  | nil =>
      simp only [List.length_nil, Nat.zero_sub, Finset.range_zero, Finset.sum_empty] at h1
      omega
  | cons genesis rest =>
      simp only [List.length_cons, Nat.add_sub_cancel] at h1
      have hsplit :
          (Finset.range (rest.length + 1)).sum Consensus.blockSubsidy
            = (Finset.range rest.length).sum (fun i => Consensus.blockSubsidy (1 + i))
                + Consensus.blockSubsidy 0 := by
        rw [Finset.sum_range_succ']
        congr 1
        refine Finset.sum_congr rfl ?_
        intro i _
        congr 1
        omega
      have hexact := Consensus.sum_blockSubsidy_le_exact (rest.length + 1)
      have h0 : Consensus.blockSubsidy 0 = 5_000_000_000 := by decide
      omega

/-- Exact satoshi supply cap: for any accepted chain of any length starting
from the empty UTXO set, the resulting UTXO set holds at most
`2_099_999_997_690_000` satoshis (`20_999_999.9769` BTC). -/
theorem supply_limit_le_exact
    {scriptOk : Nat → ScriptCheck} {clock : Nat → LockTimeClock}
    {enforceBip30 : Nat → Bool} {blockTime medianTimePast : Nat → Nat}
    {blocks : List Block} {utxos : UtxoSet}
    (h : applyChainChecked scriptOk clock enforceBip30 blockTime medianTimePast blocks
      = some utxos) :
    utxos.totalValue ≤ 2_099_999_997_690_000 :=
  Nat.le_trans (supply_limit_le_sum_subsidy h)
    (Consensus.sum_blockSubsidy_le_exact blocks.length)

/-- The 21-million supply limit theorem: for any accepted chain of any length
starting from the empty UTXO set, the total satoshis in circulation is strictly
less than `Consensus.maxMoney` (`21_000_000 * 100_000_000` satoshis). -/
theorem supply_limit_lt_maxMoney
    {scriptOk : Nat → ScriptCheck} {clock : Nat → LockTimeClock}
    {enforceBip30 : Nat → Bool} {blockTime medianTimePast : Nat → Nat}
    {blocks : List Block} {utxos : UtxoSet}
    (h : applyChainChecked scriptOk clock enforceBip30 blockTime medianTimePast blocks
      = some utxos) :
    utxos.totalValue < Consensus.maxMoney :=
  Nat.lt_of_le_of_lt (supply_limit_le_sum_subsidy h)
    (Consensus.sum_blockSubsidy_lt_maxMoney blocks.length)

end BtcVerified
