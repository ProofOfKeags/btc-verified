import BtcVerified.Crypto.MerkleBranch
import BtcVerified.Transaction.Txid
/-!
  # SPV transaction inclusion verification

  Connects `Merkle.Branch` to transactions and closes both known Bitcoin SPV
  Merkle failure modes with executable checks rather than hypotheses
  (issues #270 `LC4` and #14):

  1. **Phantom duplicated-tail indices (CVE-2012-2459 branch analogue):**
     enforced by `Merkle.Branch.noRightDuplicate` inside `Merkle.Branch.verify`.
  2. **64-byte leaf/internal-node confusion (issue #14):**
     * A shorter branch (`d < k`) tries to pass a transaction off as a 64-byte
       internal Merkle node. Rejecting any claimed transaction whose stripped
       body serialization is 64 bytes (`(Codec.encode tx.body).length ≠ 64`)
       forces a concrete double-SHA-256 collision between `Codec.encode tx.body`
       and the tree's 64-byte internal preimage.
     * A deeper branch (`d > k`) tries to split a 64-byte transaction in the
       block into synthetic child hashes. Checking that no 64-byte internal
       preimage along the branch decodes as a complete `TxBody`
       (`Merkle.Branch.noInternalNodeIsTxBody`) forces a concrete
       double-SHA-256 collision between that internal preimage and the real
       block transaction's body — without needing a BIP-54 assumption on other
       transactions in the block.

  Checked claims:

  * `verifyTxInclusion_sound`: for any nonempty block transaction list `txs`,
    if `verifyTxInclusion b tx (Merkle.root (txs.map Tx.txid)) = true`, then
    either `tx.body` is the body of `txs[b.index]` (with `b.index < txs.length`),
    or a concrete double-SHA-256 collision occurs between compared preimages
    explicitly tied to `b`, `tx`, and `txs` (no equal-depth or `Canonical`
    hypothesis).
-/

namespace BtcVerified

open BtcVerified.Serialize

/-- True when `bytes` decodes cleanly as a complete `TxBody` serialization with
no trailing bytes. -/
def isEncodedTxBody (bytes : List UInt8) : Bool :=
  match Codec.decode (α := TxBody) bytes with
  | some (_, []) => true
  | _ => false

/-- Every `Codec.encode body` is recognized by `isEncodedTxBody`. -/
theorem isEncodedTxBody_encode (body : TxBody) :
    isEncodedTxBody (Codec.encode body) = true := by
  have h : Codec.decode (α := TxBody) (Codec.encode body) = some (body, []) := by
    simpa using Codec.decode_encode body []
  simp [isEncodedTxBody, h]

/-- Walk a Merkle branch bottom-up and check that no 64-byte internal preimage
hashed along the branch decodes as a complete `TxBody` serialization. -/
def Merkle.Branch.noInternalNodeIsTxBodyAux : Nat → List Hash256 → Hash256 → Bool
  | _, [], _ => true
  | idx, sib :: rest, acc =>
    let right := idx % 2 == 1
    let preimage := if right then sib.val ++ acc.val else acc.val ++ sib.val
    let next := if right then Merkle.combine sib acc else Merkle.combine acc sib
    !isEncodedTxBody preimage && noInternalNodeIsTxBodyAux (idx / 2) rest next

/-- Check that no 64-byte internal node preimage along the branch decodes as a
complete `TxBody` serialization. -/
def Merkle.Branch.noInternalNodeIsTxBody (b : Merkle.Branch) (leaf : Hash256) : Bool :=
  noInternalNodeIsTxBodyAux b.index b.siblings leaf

/-- Splitting `noInternalNodeIsTxBodyAux` at an appended sibling list. -/
private theorem noInternalNodeIsTxBodyAux_append (idx : Nat) :
    ∀ (as bs : List Hash256) (acc : Hash256),
      Merkle.Branch.noInternalNodeIsTxBodyAux idx (as ++ bs) acc =
        (Merkle.Branch.noInternalNodeIsTxBodyAux idx as acc &&
          Merkle.Branch.noInternalNodeIsTxBodyAux (idx / 2 ^ as.length) bs
            (Merkle.Branch.computeRootAux idx as acc))
  | [], bs, acc => by simp [Merkle.Branch.noInternalNodeIsTxBodyAux, Merkle.Branch.computeRootAux]
  | s :: rest, bs, acc => by
    simp only [List.cons_append, List.length_cons,
      Merkle.Branch.noInternalNodeIsTxBodyAux, Merkle.Branch.computeRootAux]
    rw [noInternalNodeIsTxBodyAux_append (idx / 2) rest bs _]
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ', Bool.and_assoc]

/-- If `b.noInternalNodeIsTxBody leaf = true`, then for every depth
`j < b.siblings.length`, the branch's internal preimage `b.inputAtDepth leaf j`
fails `isEncodedTxBody`. -/
theorem Merkle.Branch.not_isEncodedTxBody_inputAtDepth {b : Merkle.Branch} {leaf : Hash256}
    (hno : b.noInternalNodeIsTxBody leaf = true) {j : Nat} (hj : j < b.siblings.length) :
    isEncodedTxBody (b.inputAtDepth leaf j) = false := by
  let lvl := b.siblings.length - 1 - j
  have hlvl : lvl < b.siblings.length := by omega
  have hsplit : b.siblings =
      b.siblings.take lvl ++ b.siblings[lvl] :: b.siblings.drop (lvl + 1) := by
    conv_lhs => rw [← List.take_append_drop lvl b.siblings, List.drop_eq_getElem_cons hlvl]
  have hlen_take : (b.siblings.take lvl).length = lvl := by
    rw [List.length_take]; omega
  have hno' := hno
  unfold Merkle.Branch.noInternalNodeIsTxBody at hno'
  rw [hsplit, noInternalNodeIsTxBodyAux_append, hlen_take] at hno'
  simp only [Merkle.Branch.noInternalNodeIsTxBodyAux, Bool.and_eq_true, Bool.not_eq_true'] at hno'
  simpa [Merkle.Branch.inputAtDepth, dif_pos hj, lvl] using hno'.2.1

/-- Executable SPV transaction inclusion verifier: rejects 64-byte stripped
transaction bodies, checks the Merkle branch (including index bounds and
phantom-index protection), and rejects any branch whose internal 64-byte
preimage decodes as a `TxBody`. -/
def verifyTxInclusion (b : Merkle.Branch) (tx : Tx) (merkleRoot : Hash256) : Bool :=
  (Codec.encode tx.body).length != 64
    && b.verify tx.txid merkleRoot
    && b.noInternalNodeIsTxBody tx.txid

/-- Left-hand double-SHA-256 preimage at each comparison site for
`verifyTxInclusion_sound`: internal branch preimages at common top levels
`Fin (min d k)`, plus the boundary preimage at `Sum.inr ()` (the claimed
transaction body when `d ≤ k`, or the branch's depth-`k` internal preimage when
`k < d`). -/
def txInclusionLeftInput (b : Merkle.Branch) (tx : Tx) (txs : List Tx) :
    Fin (min b.siblings.length (Nat.clog 2 txs.length)) ⊕ Unit → List UInt8
  | .inl j => b.inputAtDepth tx.txid j.1
  | .inr () =>
    let k := Nat.clog 2 txs.length
    if k < b.siblings.length then b.inputAtDepth tx.txid k
    else Codec.encode tx.body

/-- Right-hand double-SHA-256 preimage at each comparison site for
`verifyTxInclusion_sound`: tree preimages at common top levels `Fin (min d k)`,
plus the boundary preimage at `Sum.inr ()` (the block transaction body at
`b.index` when `d = k`, the tree's 64-byte internal preimage at `indexPath`
when `d < k`, or the block transaction body at `b.index / 2 ^ (d - k)` when
`k < d`). -/
def txInclusionRightInput (b : Merkle.Branch) (txs : List Tx) :
    Fin (min b.siblings.length (Nat.clog 2 txs.length)) ⊕ Unit → List UInt8
  | .inl j =>
    (Merkle.tree (txs.map Tx.txid)).inputAt
      ((Merkle.indexPath b.index b.siblings.length).take j.1)
  | .inr () =>
    let d := b.siblings.length
    let k := Nat.clog 2 txs.length
    if d = k then
      if h : b.index < txs.length then Codec.encode txs[b.index].body else []
    else if d < k then
      (Merkle.tree (txs.map Tx.txid)).inputAt (Merkle.indexPath b.index d)
    else
      if h : b.index / 2 ^ (d - k) < txs.length then
        Codec.encode txs[b.index / 2 ^ (d - k)].body
      else []

/-- Unconditional SPV transaction inclusion soundness: for any nonempty list of
block transactions `txs`, if `verifyTxInclusion b tx (Merkle.root (txs.map Tx.txid))`
succeeds, then either `tx.body` is the body of `txs[b.index]` (with
`b.index < txs.length`), or a concrete double-SHA-256 collision occurs between
corresponding preimages of `b`, `tx`, and `txs`. Neither an equal-depth
hypothesis nor `Merkle.Canonical` is required. -/
theorem verifyTxInclusion_sound {txs : List Tx} {b : Merkle.Branch} {tx : Tx}
    (h0 : txs ≠ [])
    (hver : verifyTxInclusion b tx (Merkle.root (txs.map Tx.txid)) = true) :
    (∃ h : b.index < txs.length, txs[b.index].body = tx.body) ∨
      CollisionAt Sha256.sha256d
        (txInclusionLeftInput b tx txs)
        (txInclusionRightInput b txs) := by
  simp only [verifyTxInclusion, Bool.and_eq_true, bne_iff_ne, ne_eq] at hver
  obtain ⟨⟨hnot64, hbver⟩, hnoTx⟩ := hver
  have h0' : txs.map Tx.txid ≠ [] := by simpa using h0
  have hlen_map : (txs.map Tx.txid).length = txs.length := by simp
  rcases Merkle.Branch.verify_sound h0' hbver with
    ⟨hdk, hidx_lt, htxid⟩ | ⟨hdk, h64, hsha⟩ | ⟨hdk, hidx_lt, h64, hsha⟩ | ⟨j, hc⟩
  · rw [hlen_map] at hdk
    have hidx : b.index < txs.length := by simpa [hlen_map] using hidx_lt
    have htxid' : tx.txid = txs[b.index].txid := by
      simpa [List.getElem_map] using htxid.symm
    rcases Tx.txid_binding htxid' with hbody | hc
    · exact Or.inl ⟨hidx, hbody.symm⟩
    · refine Or.inr ⟨Sum.inr (), ?_⟩
      simpa [txInclusionLeftInput, txInclusionRightInput, hdk, hidx] using hc
  · rw [hlen_map] at hdk
    refine Or.inr ⟨Sum.inr (), ?_⟩
    have hne : Codec.encode tx.body ≠
        (Merkle.tree (txs.map Tx.txid)).inputAt (Merkle.indexPath b.index b.siblings.length) := by
      intro heq
      exact hnot64 (by rw [heq]; exact h64)
    have hhash : Sha256.sha256d (Codec.encode tx.body) =
        Sha256.sha256d ((Merkle.tree (txs.map Tx.txid)).inputAt
          (Merkle.indexPath b.index b.siblings.length)) := by
      rw [hsha]; rfl
    have hnotgt : ¬ Nat.clog 2 txs.length < b.siblings.length := by omega
    have hneq : b.siblings.length ≠ Nat.clog 2 txs.length := by omega
    simpa [txInclusionLeftInput, txInclusionRightInput, hnotgt, hneq, hdk] using
      (⟨hne, hhash⟩ : Sha256.Collision _ _)
  · simp only [hlen_map] at hdk hidx_lt h64 hsha
    have hnotBody : isEncodedTxBody (b.inputAtDepth tx.txid (Nat.clog 2 txs.length)) = false :=
      Merkle.Branch.not_isEncodedTxBody_inputAtDepth hnoTx hdk
    have hne : b.inputAtDepth tx.txid (Nat.clog 2 txs.length) ≠
        Codec.encode txs[b.index / 2 ^ (b.siblings.length - Nat.clog 2 txs.length)].body := by
      intro heq
      rw [heq, isEncodedTxBody_encode] at hnotBody
      cases hnotBody
    have hhash : Sha256.sha256d (b.inputAtDepth tx.txid (Nat.clog 2 txs.length)) =
        Sha256.sha256d
          (Codec.encode txs[b.index / 2 ^ (b.siblings.length - Nat.clog 2 txs.length)].body) := by
      simpa [List.getElem_map, Tx.txid, TxBody.txid] using hsha
    have hneq : b.siblings.length ≠ Nat.clog 2 txs.length := by omega
    have hnotlt : ¬ b.siblings.length < Nat.clog 2 txs.length := by omega
    refine Or.inr ⟨Sum.inr (), ?_⟩
    simpa [txInclusionLeftInput, txInclusionRightInput, hdk, hneq, hnotlt, hidx_lt] using
      (⟨hne, hhash⟩ : Sha256.Collision _ _)
  · refine Or.inr ⟨Sum.inl ⟨j.1, by simpa [hlen_map] using j.2⟩, ?_⟩
    simpa [txInclusionLeftInput, txInclusionRightInput] using hc

end BtcVerified
