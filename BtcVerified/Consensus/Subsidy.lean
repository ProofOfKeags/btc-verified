import BtcVerified.Consensus.Limits
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
/-!
  # Block subsidy schedule

  Bitcoin's deterministic issuance schedule: `GetBlockSubsidy` from
  [Bitcoin Core v28.0, `validation.cpp` lines
  1923–1932](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L1923-L1932).
  Starting at 50 BTC (`5_000_000_000` satoshis) at height 0, the subsidy halves
  by integer right-shift every `210_000` blocks (`halvingInterval`), with Core's
  explicit guard returning zero once `halvings ≥ 64`.

  Because `5_000_000_000 < 2 ^ 33`, the integer shift already reaches zero at
  halving 33 (block height `6_930_000`). Summing the 33 nonzero halving eras
  gives the exact asymptotic cumulative subsidy of `2_099_999_997_690_000`
  satoshis (`20_999_999.9769` BTC) — strictly below `Consensus.maxMoney`
  (`2_100_000_000_000_000` satoshis).

  Checked claims:

  * `Consensus.blockSubsidy_zero_of_ge`: at height `33 * halvingInterval` and
    above, the block subsidy is zero.
  * `Consensus.blockSubsidy_le_initialSubsidy` / `Consensus.blockSubsidy_le_maxMoney`:
    every block subsidy is bounded by `initialSubsidy` and by `maxMoney`.
  * `Consensus.sum_blockSubsidy_eq_of_ge`: summing the subsidy over any prefix
    of at least `33 * halvingInterval` blocks yields exactly
    `2_099_999_997_690_000` satoshis.
  * `Consensus.sum_blockSubsidy_le_exact`: cumulative subsidy over any prefix
    of blocks is at most `2_099_999_997_690_000` satoshis.
  * `Consensus.sum_blockSubsidy_lt_maxMoney`: cumulative subsidy over any prefix
    of blocks is strictly below `Consensus.maxMoney` (21 million BTC).
-/

namespace BtcVerified.Consensus

/-- The number of blocks in each subsidy halving era
([Bitcoin Core v28.0, `chainparams.cpp` `nSubsidyHalvingInterval`](https://github.com/bitcoin/bitcoin/blob/v28.0/src/kernel/chainparams.cpp#L66)). -/
def halvingInterval : Nat := 210_000

/-- The initial block subsidy at genesis: 50 BTC in satoshis
([Bitcoin Core v28.0, `validation.cpp` lines
1923–1932](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L1923-L1932)). -/
def initialSubsidy : Nat := 50 * 100_000_000

/-- The subsidy emitted per block during halving era `k`: `initialSubsidy`
right-shifted by `k`, or zero once `k ≥ 64`. -/
def eraSubsidy (halvings : Nat) : Nat :=
  if halvings ≥ 64 then 0 else initialSubsidy >>> halvings

/-- The block subsidy permitted at `height`, matching Bitcoin Core's
`GetBlockSubsidy` ([Bitcoin Core v28.0, `validation.cpp` lines
1923–1932](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L1923-L1932)). -/
def blockSubsidy (height : Nat) : Nat :=
  let halvings := height / halvingInterval
  if halvings ≥ 64 then 0 else initialSubsidy >>> halvings

/-- The block subsidy at `height` depends only on its halving era. -/
theorem blockSubsidy_eq_eraSubsidy (height : Nat) :
    blockSubsidy height = eraSubsidy (height / halvingInterval) :=
  rfl

/-- From halving era 33 onward, the per-block subsidy is zero because
`initialSubsidy < 2 ^ 33`. -/
theorem eraSubsidy_zero_of_ge {k : Nat} (hk : 33 ≤ k) : eraSubsidy k = 0 := by
  unfold eraSubsidy
  split
  · rfl
  · rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_eq_of_lt
    have hpow : 2 ^ 33 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    unfold initialSubsidy
    omega

/-- From height `33 * halvingInterval` (`6_930_000`) onward, the block subsidy
is zero. -/
theorem blockSubsidy_zero_of_ge {h : Nat} (hh : 33 * halvingInterval ≤ h) :
    blockSubsidy h = 0 := by
  rw [blockSubsidy_eq_eraSubsidy]
  apply eraSubsidy_zero_of_ge
  exact Nat.le_div_iff_mul_le (by decide : 0 < halvingInterval) |>.mpr hh

/-- Every block's subsidy is at most the initial 50 BTC subsidy. -/
theorem blockSubsidy_le_initialSubsidy (h : Nat) :
    blockSubsidy h ≤ initialSubsidy := by
  rw [blockSubsidy_eq_eraSubsidy]
  unfold eraSubsidy
  split
  · exact Nat.zero_le _
  · rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_self _ _

/-- Every block's subsidy is at most `Consensus.maxMoney`. -/
theorem blockSubsidy_le_maxMoney (h : Nat) :
    blockSubsidy h ≤ maxMoney := by
  have hle := blockSubsidy_le_initialSubsidy h
  unfold initialSubsidy maxMoney at *
  omega

/-- Summing `blockSubsidy` across one complete halving era `k` multiplies the
era's per-block subsidy by `halvingInterval`. -/
theorem sum_blockSubsidy_era (k : Nat) :
    (Finset.range halvingInterval).sum (fun i => blockSubsidy (k * halvingInterval + i))
      = halvingInterval * eraSubsidy k := by
  have hconst : ∀ i ∈ Finset.range halvingInterval,
      blockSubsidy (k * halvingInterval + i) = eraSubsidy k := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [blockSubsidy_eq_eraSubsidy]
    have hdiv : (k * halvingInterval + i) / halvingInterval = k := by
      rw [Nat.mul_comm, Nat.mul_add_div (by decide : 0 < halvingInterval),
        Nat.div_eq_of_lt hi, Nat.add_zero]
    rw [hdiv]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range]
  rfl

/-- Summing `blockSubsidy` over the first `m` complete halving eras equals
`halvingInterval` times the sum of the first `m` era subsidies. -/
theorem sum_blockSubsidy_eras (m : Nat) :
    (Finset.range (m * halvingInterval)).sum blockSubsidy
      = halvingInterval * (Finset.range m).sum eraSubsidy := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, sum_blockSubsidy_era,
      Finset.sum_range_succ, Nat.mul_add]

/-- The exact sum of the 33 nonzero halving eras multiplied by `halvingInterval`
is `2_099_999_997_690_000` satoshis. -/
private theorem sum_eraSubsidy_33 :
    halvingInterval * (Finset.range 33).sum eraSubsidy = 2_099_999_997_690_000 := by
  decide

/-- Summing the block subsidy over the first `33 * halvingInterval` blocks
yields exactly `2_099_999_997_690_000` satoshis. -/
theorem sum_blockSubsidy_33_eras :
    (Finset.range (33 * halvingInterval)).sum blockSubsidy = 2_099_999_997_690_000 := by
  rw [sum_blockSubsidy_eras, sum_eraSubsidy_33]

/-- Summing the block subsidy over any prefix of at least `33 * halvingInterval`
blocks yields exactly `2_099_999_997_690_000` satoshis. -/
theorem sum_blockSubsidy_eq_of_ge {n : Nat} (hn : 33 * halvingInterval ≤ n) :
    (Finset.range n).sum blockSubsidy = 2_099_999_997_690_000 := by
  rw [← sum_blockSubsidy_33_eras]
  symm
  refine Finset.sum_subset (Finset.range_mono hn) ?_
  intro x _ hx
  rw [Finset.mem_range, Nat.not_lt] at hx
  exact blockSubsidy_zero_of_ge hx

/-- Cumulative block subsidy over any prefix of `n` blocks is at most
`2_099_999_997_690_000` satoshis. -/
theorem sum_blockSubsidy_le_exact (n : Nat) :
    (Finset.range n).sum blockSubsidy ≤ 2_099_999_997_690_000 := by
  by_cases hn : n ≤ 33 * halvingInterval
  · have hsplit : 33 * halvingInterval = n + (33 * halvingInterval - n) := by omega
    rw [← sum_blockSubsidy_33_eras, hsplit, Finset.sum_range_add]
    exact Nat.le_add_right _ _
  · rw [sum_blockSubsidy_eq_of_ge (by omega)]

/-- Cumulative block subsidy over any prefix of `n` blocks is strictly below
`Consensus.maxMoney` (21 million BTC). -/
theorem sum_blockSubsidy_lt_maxMoney (n : Nat) :
    (Finset.range n).sum blockSubsidy < maxMoney := by
  have hle := sum_blockSubsidy_le_exact n
  unfold maxMoney
  omega

end BtcVerified.Consensus
