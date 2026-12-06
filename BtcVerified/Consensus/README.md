# BtcVerified/Consensus

The rules layer: the central, legible statement of what Bitcoin consensus
demands, stated over the `Chainstate/` machine and never inside it (rules
import the machine; the machine never imports rules). The root consensus
judgment is whether a candidate block extends a parent-chain state under the
active ruleset, not whether a transaction is valid in isolation. Rules
therefore separate along two axes — their scope (transaction-local premises
vs block-wide conditions) and what they need (nothing beyond the object vs
chain state and position). This directory currently supplies the reusable transaction premises, the
non-coinbase transaction transition step, the block subsidy schedule, and the
monetary block-application model with the 21-million supply-limit proof. Block
headers, proof of work, merkle roots, block weight, witness commitments, and a
complete network ruleset remain separate layers.

Three disciplines hold everywhere. First, this is an abstract reasoning model:
its rules are factored to make protocol behavior and Bitcoin-level theorems
legible, not to reproduce Core's C++ control flow definitionally. Core strongly
influences the initial boundaries, and every claim about its behavior carries a
release-pinned source citation. Implementation-shaped transcriptions belong in
`Impl/`, where they can be proved equivalent to this model at the observable
boundary — accepted block extensions and the state transitions they produce —
and other implementations or forks can be compared against the same object.
Second, no premise embeds an activation height: premises take evaluation
context (the admitting block's height, block time, and median-time-past) plus
an explicit lock-time-clock choice. The activation leaves assemble applicability
outside those premises; a complete network ruleset remains separate (#38).
Third, enforced premises have named `Prop`
specifications and executable decisions. An optimized `Bool` checker carries a
proved equivalence to its specification; derived properties (conservation, the supply
limit) are theorems only, never runtime checks.

## The shape of a rule

`Rule.lean` packages an independently stated requirement with its checker and
an equivalence proof. `Rule.when` composes applicability with enforcement.
The [activation leaves](Activation/README.md) use that boundary to select
requirements, starting with established activation heights. Existing named
transaction predicates remain available to downstream proofs.

For a fixed input type, rules form a partial order: `stronger ≤ weaker` means
that satisfying the stronger requirement implies the weaker one. Conjunction
is meet (`⊓`); top (`⊤`) accepts every input. The
[composition leaves](Rule/README.md) use these standard mathlib structures for
finite bundles and context projection.

`Rule.ext` identifies rules whose requirements are pointwise equivalent:
`check_iff` then determines the same Boolean result for every input. This is
extensional equality of rules and checkers; it does not assert equal runtime
cost or evaluation order.

Downstream code needing categorical language can import
`Mathlib.CategoryTheory.Category.Preorder` to obtain the standard thin category
from this order. The rule layer needs no separate category hierarchy or
category import.

Checked claims:

- `Rule.ofDecidable`: the packaged checker decides the supplied predicate.
- `Rule.when`: conditional enforcement retains checker/specification agreement.
- `Rule.ext`: equivalent requirements determine equal checked rules.
- `instPartialOrderRule`, `instSemilatticeInfRule`, and `instOrderTopRule`:
  implication, conjunction, and universal acceptance satisfy the standard
  order laws.
- `Rule.check_inf` and `Rule.check_top`: meet uses Boolean conjunction and
  top's checker always accepts.

Why it matters: applicability can change without changing a requirement's
statement, while standard algebraic laws compose the rules and their proofs.

## Existing transaction requirements

`Limits.lean` holds the numeric constants (`maxMoney`, `coinbaseMaturity`,
`maxStrippedTransactionSize`, `maxBlockWeight`, `witnessScaleFactor`, `lockTimeThreshold`,
`sequenceFinal`, `minCoinbaseScriptSigSize`, `maxCoinbaseScriptSigSize`), each citing
its Core counterpart. `LockTime.lean` interprets
the raw transaction lock-time field as disabled, an absolute block height, or
an absolute time; BIP68 relative locks remain the separate sequence-field leaf
#46. `TxContext.lean` carries the admitting height plus separately named block
time and median-time-past values. `LockTimeClock` (`LockTimeClock.lean`)
selects which one measures
absolute time locks: BIP113 changed that choice without changing `IsFinalTx`
([Bitcoin Core v28.0, `validation.cpp` lines
4224–4238](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L4224-L4238)),
so #38's ruleset mapping owns the explicit clock choice. `ScriptCheck.lean` is the
script-validity parameter: no formal script model exists yet, so these
premises take an abstract judgment over (all spent coins, input index,
spending transaction) — wide in the coin list because taproot signature
hashes commit to every spent output — with widening combinators (`ofCoinFree`,
`ofPerInput`) so narrower judgments are stated at their natural scope. A
zipper or other focus-by-construction API is deliberately deferred until the
script model can determine the interface it actually needs; the current
indexed interface is backed by a pointwise alignment theorem.

## Transaction-local premises

`TxStateless.lean`: what a non-coinbase transaction must satisfy before any chain
state is consulted — Core's [`CheckTransaction`, Bitcoin Core v28.0,
`tx_check.cpp` lines
11–59](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_check.cpp#L11-L59).
Empty inputs are an explicit premise: the syntax now admits the degenerate
empty-input/output object Core's witness-aware decoder accepts
([`transaction.h` lines
220–252](https://github.com/bitcoin/bitcoin/blob/v28.0/src/primitives/transaction.h#L220-L252)).
Negative amounts remain unrepresentable, and in `Nat` one total-value bound
subsumes Core's per-output and running-total `MoneyRange` checks. The
one-million-byte stripped-size ceiling is also a transaction-local
rule. Current Core expresses the equivalent predicate in block-weight units;
`Tx.strippedSize_bound_iff_core` records that implementation correspondence
without making the semantic rule depend on SegWit constants. Coinbase placement
remains a block rule (#37); its transaction-local premises are specified below.

The six reusable predicates name the logical premises independently of their
Boolean evaluation:

- `Tx.InputsNonempty` and `Tx.OutputsNonempty`: nonempty input and output lists.
- `Tx.AllInputOutpointsDistinct`: no repeated outpoint within one transaction.
- `Tx.AllInputOutpointsNeNull`: every input outpoint differs from `OutPoint.null`.
- `Tx.TotalOutputValueLeMaxMoney`: summed output value ≤ `Consensus.maxMoney`.
- `Tx.StrippedSizeLeMaxStrippedTransactionSize`: witness-stripped bytes ≤
  `Consensus.maxStrippedTransactionSize`.

`Tx.WellFormed` collects these propositions, and `Tx.isWellFormed` decides them.
Each proof field mirrors its predicate's name with a lowercase initial:
`inputsNonempty : tx.InputsNonempty`, for example.
Nonemptiness concerns the transaction's own lists, not the availability of
referenced outputs in a UTXO set. Distinctness is transaction-local, and both numeric
bounds include equality. The kernel reuses this vocabulary and proves its packed
size measurement leaves the checker unchanged.

Checked claims:

- `Tx.strippedSize_bound_iff_core`: the semantic stripped transaction-size
  bound is exactly equivalent to Core v28's weight-unit expression.
- `Tx.isWellFormed_iff`: the stateless checker accepts a transaction exactly
  when some input and output exist, no outpoint is spent twice, no input claims
  the null outpoint, the outputs create at most `maxMoney` satoshis, and the
  stripped serialization fits within the one-million-byte ceiling.
- `Tx.WellFormed.outputs_length_le`: that stripped-size rule implies every
  accepted transaction has at most `2 ^ 32` outputs, so its `UInt32` output
  indices cannot wrap.
Why it matters: these are reusable premises a block validator establishes for
every transaction before it ever reads the UTXO set, and the null-outpoint
rule excludes coinbase-shaped transactions from the non-coinbase judgment.

## Coinbase transaction-local premises

`CoinbaseStateless.lean` separates classification from well-formedness.
`Tx.Coinbase` means exactly one null-prevout input, following Core's
[`IsCoinBase`](https://github.com/bitcoin/bitcoin/blob/fc6923cec5b440b611700f6629d8c6a61c6f11bd/src/primitives/transaction.h#L341-L344).
A malformed coinbase still satisfies that classification.

`Tx.CoinbaseWellFormed` collects the classification, `OutputsNonempty`,
`TotalOutputValueLeMaxMoney`, `StrippedSizeLeMaxStrippedTransactionSize`, and:

- `AllScriptSigSizesGeMinCoinbaseScriptSigSize`: every input scriptSig has at
  least `Consensus.minCoinbaseScriptSigSize` bytes (2).
- `AllScriptSigSizesLeMaxCoinbaseScriptSigSize`: every input scriptSig has at
  most `Consensus.maxCoinbaseScriptSigSize` bytes (100).

Both bounds are inclusive. The single-input classification makes these bounds
apply to the coinbase's sole scriptSig and already ensures nonempty, distinct
inputs. Proof fields mirror the predicates' names, as in `Tx.WellFormed`.

Checked claims:

- `Tx.coinbaseWellFormed_iff`: the specification record holds exactly when
  its six named premises hold; these premises supply its decision procedure.

Why it matters: coinbase transaction-local semantics now live in the main
specification. The [kernel](../../Kernel/README.md) proves its packed checker
decides these premises. Block position, height commitments, subsidy, and fees
are outside this judgment (#37/#38); it does not establish full validity.

## Contextual transaction premises

`TxContextual.lean`: what a non-coinbase transaction must satisfy relative to the
UTXO set and the admitting block — Core's [`Consensus::CheckTxInputs`, Bitcoin
Core v28.0, `tx_verify.cpp` lines
164–204](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_verify.cpp#L164-L204)
and [`IsFinalTx`, lines
17–37](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_verify.cpp#L17-L37),
script validity as the parameter, plus
`creates_do_not_overwrite`: no created outpoint may currently hold an unspent
coin. Input value and fee retain Core's explicit `MoneyRange` checks over
arbitrary UTXO sets ([Bitcoin Core v28.0, `tx_verify.cpp` lines
184–200](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_verify.cpp#L184-L200)); #50
tracks proving them redundant on reachable states once #37 supplies the
supply invariant. The no-overwrite rule is BIP30's content in current-state
vocabulary — recreating a fully-spent outpoint stays legal; the two 2010
duplicate-coinbase blocks and Core's post-BIP34 skip of the scan are activation
history ([Bitcoin Core v28.0, `validation.cpp` lines
2495–2575](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L2495-L2575))
(#38/#39), not rule content. BIP68 relative lock times need median-time-past
history no leaf provides yet and are deferred ([Bitcoin Core v28.0,
`tx_verify.cpp` lines
39–109](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_verify.cpp#L39-L109)).

Checked claims:

- `Coin.isMature_iff`: the maturity checker accepts a coin at a height
  exactly when it is non-coinbase or at least `coinbaseMaturity` blocks
  deep.
- `TxBody.isLockTimeSatisfied_iff`: the absolute lock-time checker accepts
  exactly when the lock is disabled, already past on its selected axis, or
  overridden by every input carrying `sequenceFinal`.
- `Tx.spentCoins_aligned`: under the existence premise, each spent coin is
  exactly the lookup of the outpoint named by the corresponding input.
- `Tx.spentCoins_length`: the aligned input and coin lists have equal length.
- `Tx.isAdmissible_iff`: the contextual checker accepts exactly when inputs
  exist, coinbase spends are mature, cumulative input value and fee remain
  within `maxMoney`, inputs cover outputs, the absolute lock-time condition is
  satisfied, no created outpoint is currently unspent, and every input passes
  the script judgment.

Why it matters: the specification record's fields are, by construction, the
hypotheses of the machine's action theorems. They are the contextual premises
the block fold consumes, stated in exactly the vocabulary the ledger
accounting uses.

## Guarded non-coinbase transaction step

`ApplyChecked.lean`: where transaction premises meet the machine. The
discharge lemma converts an admissible transaction's guarantees into the
action theorems'
hypotheses, the gated conservation theorems specialize the accounting
identity with every local machine obligation discharged, and `applyChecked`
is the internal non-coinbase transaction step that #37's block fold will iterate.
It is not a root consensus interface: only the complete fold, coinbase
epilogue, and block-wide premises establish a valid extension. Fees are not
spec objects: conservation is the accounting identity, and "the total drops
by exactly the fee" is its English reading.

Checked claims:

- `Tx.creates_do_not_overwrite_after_spend`: an admissible transaction's
  created outpoints remain fresh after its spends are erased.
- `UtxoSet.totalValue_apply_of_admissible`: for a premise-passing transaction,
  total value after plus value spent equals total value before plus value
  created.
- `UtxoSet.totalValue_apply_le_of_admissible`: a premise-passing transaction
  never increases the total value the set holds.
- `UtxoSet.applyChecked_eq_some_iff`: the internal step succeeds exactly when
  its transaction premises hold and then agrees with the guard-free action.

Why it matters: this is the per-transaction step the block fold (#37)
iterates. The delta invariant — a block grows the total by at most the
subsidy — and from it the 21-million supply bound are inductions over
exactly these theorems, and the ruleset mapping (#38) attaches exactly these
rules to heights.

## Block subsidy schedule

`Subsidy.lean`: Bitcoin's deterministic issuance schedule, matching
[`GetBlockSubsidy`, Bitcoin Core v28.0, `validation.cpp` lines
1923–1932](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L1923-L1932).
Starting at `initialSubsidy` (`5_000_000_000` satoshis), the per-block subsidy
right-shifts once every `halvingInterval` (`210_000`) blocks, reaching zero at
halving 33 (`height = 6_930_000`) and keeping Core's explicit `halvings ≥ 64`
zero guard.

Checked claims:

- `Consensus.blockSubsidy_zero_of_ge`: at height `33 * halvingInterval` and
  above, the block subsidy is zero.
- `Consensus.blockSubsidy_le_initialSubsidy` /
  `Consensus.blockSubsidy_le_maxMoney`: every block subsidy is bounded by
  `initialSubsidy` and `maxMoney`.
- `Consensus.sum_blockSubsidy_eq_of_ge`: summing the subsidy over any prefix of
  at least `33 * halvingInterval` blocks yields exactly
  `2_099_999_997_690_000` satoshis.
- `Consensus.sum_blockSubsidy_le_exact` /
  `Consensus.sum_blockSubsidy_lt_maxMoney`: cumulative subsidy over any prefix
  of blocks is at most `2_099_999_997_690_000` satoshis and strictly below
  `Consensus.maxMoney` (21 million BTC).

Why it matters: the subsidy schedule supplies the per-block monetary ceiling
that `BlockApply.lean` enforces on coinbase outputs and sums across arbitrary
valid chains to bound total supply.

## Monetary block-application model and the 21-million supply limit

`BlockApply.lean`: formalizes the **monetary block-application model** by
composing `UtxoSet.applyChecked`, `Tx.CoinbaseWellFormed`, coinbase absolute
lock-time finality (`TxBody.isLockTimeSatisfied`; [Bitcoin Core v28.0,
`validation.cpp` lines
4231–4237](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L4231-L4237)),
parameterized whole-block pre-block BIP30 freshness across all transactions in
the block ([Bitcoin Core v28.0, `validation.cpp` lines
2561–2577](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L2561-L2577)),
coinbase-first connection order (`ConnectBlock`), the accumulated block-fee
`maxMoney` range check (`bad-txns-accumulated-fee-outofrange`),
`Consensus.blockSubsidy`, and genesis coinbase omission ([Bitcoin Core v28.0,
`validation.cpp` lines
2448–2454](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L2448-L2454))
into a checked non-coinbase fold (`UtxoSet.applyNonCoinbaseTxs`), a checked
monetary block-extension step (`UtxoSet.applyBlockChecked`), and a checked
chain fold starting from `UtxoSet.empty` (`applyChainChecked`). Evaluation
parameters (`scriptOk`, `clock`, `enforceBip30`, `blockTime`, `medianTimePast`)
may vary per height — setting `enforceBip30 91842 = false` and
`enforceBip30 91880 = false` admits the two historical mainnet duplicate-coinbase
blocks while keeping the supply bound unconditional. Block headers, proof of
work, merkle roots, block weight, and witness commitments are outside this leaf
and belong to separate layers.

Checked claims:

- `UtxoSet.applyNonCoinbaseTxs_eq_some_iff`: the non-coinbase fold succeeds
  exactly when each transaction is sequentially well-formed and admissible, and
  then agrees with guard-free sequential application.
- `UtxoSet.totalValue_applyNonCoinbaseTxs` /
  `UtxoSet.totalValue_applyNonCoinbaseTxs_le`: total value after a successful
  non-coinbase fold plus cumulative fees equals total value before, so
  non-coinbase transactions never increase total value.
- `UtxoSet.applyBlockChecked_eq_some_iff`: checked block application succeeds
  with `next` iff the block starts with a well-formed, lock-time-final coinbase,
  whole-block pre-block BIP30 freshness holds across `block.txs.val` against
  `utxos` when `enforceBip30 = true`, applying the coinbase first and folding
  the non-coinbase transactions yields `next`, accumulated block fees stay
  within `Consensus.maxMoney`, and coinbase outputs stay within
  `blockSubsidy + fees`.
- `UtxoSet.totalValue_applyBlockChecked_le`: the block delta invariant — a
  checked block extension at height `ctx.height` increases `totalValue` by at
  most `Consensus.blockSubsidy ctx.height`, unconditionally for every
  `enforceBip30 : Bool`.
- `supply_limit_le_sum_subsidy_from_one` / `supply_limit_le_sum_subsidy` /
  `supply_limit_le_spendable_exact` / `supply_limit_le_exact` /
  `supply_limit_lt_maxMoney`: for any accepted chain of any length starting
  from genesis (whose 50 BTC coinbase is omitted from the UTXO set), total
  circulating satoshis are bounded by the post-genesis cumulative block
  subsidy, at most `2_099_994_997_690_000` satoshis (`20_999_949.9769` BTC),
  at most `2_099_999_997_690_000` satoshis (`20_999_999.9769` BTC), and
  strictly less than `Consensus.maxMoney`.

Why it matters: this discharges the monetary-conservation guarantee of
Bitcoin's UTXO accounting model — no accepted chain of any length can ever
produce 21 million or more bitcoins, independent of script rules, lock-time
clocks, or BIP30 activation history.
