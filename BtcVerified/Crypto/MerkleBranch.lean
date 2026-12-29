import BtcVerified.Crypto.Merkle
/-!
  # Merkle inclusion branches

  A Merkle branch lets a light client verify that a digest sits at a claimed
  position in a block's Merkle tree without holding the rest of the leaves.
  The branch carries a zero-based `index` and the sibling hashes from the leaf
  level up to the root's child level.

  Two Bitcoin-specific subtleties govern soundness:

  1. **Phantom duplicated-tail indices (CVE-2012-2459 branch analogue).**
     Because Bitcoin pads an odd level by hashing its last node with itself,
     padding can duplicate an entire trailing power-of-two-aligned subtree,
     allowing a phantom index `i ≥ xs.length` in the enclosing power-of-two
     width to hash to the same root as the corresponding real leaf in that
     copied subtree. Every such phantom index ascends from the right side
     (`idx % 2 = 1`) of at least one padding node where both children carry the
     same hash. `Branch.noRightDuplicate` rejects any right step whose sibling
     equals the running digest, ensuring that at equal depth any verifying
     phantom index yields a scoped double-SHA-256 collision along the branch
     path without requiring `Canonical` as a separate hypothesis.
  2. **Cross-depth leaf/internal-node ambiguity (issue #14).**
     At equal depth (`b.siblings.length = Nat.clog 2 xs.length`), a verifying
     branch places `leaf` at `b.index` in `xs` or exhibits a double-SHA-256
     collision along the branch path (`Branch.verify_sound_of_depth_eq`).
     Across depths, `Branch.verify_sound` makes the exact trichotomy explicit
     instead of hiding it behind an equal-depth hypothesis: a shorter branch
     (`d < k`) equates `leaf` with a 64-byte internal tree node, and a deeper
     branch (`d > k`) equates a 64-byte internal branch node with a real leaf
     at `b.index / 2 ^ (d - k)`. `BtcVerified.Block.TxInclusion` closes both
     cross-depth cases for transactions with executable checks.

  Checked claims:

  * `Branch.computeRoot_ofList`: extracting the branch for `xs[i]` recomputes
    `Merkle.root xs`.
  * `Branch.verify_ofList`: when no genuine interior node in `tree xs` joins
    two equal-root children, the extracted branch for every real index passes
    `Branch.verify`.
  * `Branch.verify_sound_of_depth_eq`: at equal tree depth, a verifying branch
    places `leaf` at `b.index` in `xs`, or branch and tree inputs collide at a
    common depth along the branch path.
  * `Branch.verify_sound`: without an equal-depth hypothesis, a verifying
    branch yields the exact three-way depth trichotomy or a scoped collision
    along the common top levels.
-/

namespace BtcVerified.Merkle

/-- A Merkle inclusion branch: the leaf's zero-based position in the leaf list
and the sibling hashes ordered from the leaf level up to just below the root. -/
structure Branch where
  /-- Zero-based position of the leaf in the leaf list. -/
  index : Nat
  /-- Sibling hashes from bottom (leaf level) to top (just below the root). -/
  siblings : List Hash256
  deriving DecidableEq

/-- Root-to-leaf path of length `depth` for `index` (`false` = left,
`true` = right, most-significant bit first), matching `Tree.inputAt`. -/
def indexPath (index : Nat) : Nat → List Bool
  | 0 => []
  | k + 1 => decide ((index / 2 ^ k) % 2 = 1) :: indexPath index k

/-- The path produced by `indexPath` has length equal to the requested depth. -/
theorem indexPath_length (index : Nat) : ∀ k, (indexPath index k).length = k
  | 0 => rfl
  | k + 1 => by simp [indexPath, indexPath_length index k]

/-- Only the low `k` bits of `index` affect `indexPath index k`. -/
theorem indexPath_mod (index : Nat) :
    ∀ k, indexPath (index % 2 ^ k) k = indexPath index k
  | 0 => rfl
  | k + 1 => by
    simp only [indexPath]
    have htop : (index % 2 ^ (k + 1) / 2 ^ k) % 2 = (index / 2 ^ k) % 2 := by
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
      rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mod]
    have hlow : (index % 2 ^ (k + 1)) % 2 ^ k = index % 2 ^ k := by
      have hdvd : 2 ^ k ∣ 2 ^ (k + 1) := ⟨2, by rw [Nat.pow_succ]⟩
      exact Nat.mod_mod_of_dvd index hdvd
    rw [htop, ← indexPath_mod (index % 2 ^ (k + 1)) k, hlow, indexPath_mod index k]

/-- Subtracting `2 ^ k` from an index in `[2 ^ k, 2 ^ (k + 1))` preserves its
low `k` bits and therefore its length-`k` path. -/
theorem indexPath_sub_pow {index k : Nat} (hge : 2 ^ k ≤ index) :
    indexPath (index - 2 ^ k) k = indexPath index k := by
  rw [← indexPath_mod (index - 2 ^ k) k, ← indexPath_mod index k]
  have hmod : (index - 2 ^ k) % 2 ^ k = index % 2 ^ k := by
    have : index = (index - 2 ^ k) + 2 ^ k := (Nat.sub_add_cancel hge).symm
    conv_rhs => rw [this]
    rw [Nat.add_mod_right]
  rw [hmod]

/-- Shifting an index right by `m` bits takes the length-`k` prefix of its
length-`(k + m)` root-to-leaf path. -/
theorem indexPath_div_pow (index m : Nat) :
    ∀ k, indexPath (index / 2 ^ m) k = (indexPath index (k + m)).take k
  | 0 => by simp [indexPath]
  | k + 1 => by
    have hstep : k + 1 + m = (k + m) + 1 := by omega
    rw [hstep, indexPath, indexPath, List.take_succ_cons]
    congr 1
    · rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show m + k = k + m by omega]
    · exact indexPath_div_pow index m k

/-! ## Branch root computation and phantom-index guard -/

namespace Branch

/-- Fold sibling hashes from leaf level to root, combining left/right according
to the parity of the running index at each level. -/
def computeRootAux : Nat → List Hash256 → Hash256 → Hash256
  | _, [], acc => acc
  | idx, sib :: rest, acc =>
    let next := if idx % 2 == 1 then combine sib acc else combine acc sib
    computeRootAux (idx / 2) rest next

/-- Compute the Merkle root implied by placing `leaf` at `b.index` with
siblings `b.siblings`. -/
def computeRoot (b : Branch) (leaf : Hash256) : Hash256 :=
  computeRootAux b.index b.siblings leaf

/-- Walk the branch from leaf to root and reject any step that ascends from a
right child (`idx % 2 = 1`) whose sibling equals the running digest. When
`Branch.verify` succeeds at equal depth against `Merkle.root xs` for nonempty
`xs`, any phantom index `i ≥ xs.length` takes at least one right step through
a padding node where both children have equal digests, forcing a double-SHA-256
collision between the compared branch and tree preimages. -/
def noRightDuplicateAux : Nat → List Hash256 → Hash256 → Bool
  | _, [], _ => true
  | idx, sib :: rest, acc =>
    let right := idx % 2 == 1
    let ok := !right || acc != sib
    let next := if right then combine sib acc else combine acc sib
    ok && noRightDuplicateAux (idx / 2) rest next

/-- Executable phantom-index guard for a Merkle branch: no right-child step
combines a node with an equal left sibling. -/
def noRightDuplicate (b : Branch) (leaf : Hash256) : Bool :=
  noRightDuplicateAux b.index b.siblings leaf

/-- Verify a Merkle branch at the hash level: `b.index` lies in
`[0, 2 ^ b.siblings.length)`, no right step duplicates its sibling (so at equal
depth any accepted phantom padded index implies a scoped hash collision), and
the recomputed root equals `expectedRoot`. -/
def verify (b : Branch) (leaf expectedRoot : Hash256) : Bool :=
  decide (b.index < 2 ^ b.siblings.length)
    && b.noRightDuplicate leaf
    && b.computeRoot leaf == expectedRoot

/-- The 64-byte preimage hashed by `computeRoot` at depth `j` from the root
(`j = 0` is the final combine producing the root; `j ≥ b.siblings.length`
returns `[]`). -/
def inputAtDepth (b : Branch) (leaf : Hash256) (j : Nat) : List UInt8 :=
  if h : j < b.siblings.length then
    let lvl := b.siblings.length - 1 - j
    let sub := computeRootAux b.index (b.siblings.take lvl) leaf
    let sib := b.siblings[lvl]
    if (b.index / 2 ^ lvl) % 2 == 1 then sib.val ++ sub.val else sub.val ++ sib.val
  else []

/-- Every in-range branch preimage at depth `j < b.siblings.length` is 64 bytes
long. -/
theorem inputAtDepth_length (b : Branch) (leaf : Hash256) {j : Nat}
    (hj : j < b.siblings.length) :
    (b.inputAtDepth leaf j).length = 64 := by
  simp only [inputAtDepth, dif_pos hj]
  split <;> simp [List.length_append]

/-- Splitting `computeRootAux` at an appended sibling list. -/
theorem computeRootAux_append (idx : Nat) :
    ∀ (as bs : List Hash256) (acc : Hash256),
      computeRootAux idx (as ++ bs) acc =
        computeRootAux (idx / 2 ^ as.length) bs (computeRootAux idx as acc)
  | [], bs, acc => by simp [computeRootAux]
  | s :: rest, bs, acc => by
    simp only [List.cons_append, List.length_cons, computeRootAux]
    rw [computeRootAux_append (idx / 2) rest bs _]
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']

/-- `computeRootAux` over `sibs` depends only on `idx % 2 ^ sibs.length`. -/
theorem computeRootAux_mod (idx : Nat) :
    ∀ (sibs : List Hash256) (acc : Hash256),
      computeRootAux (idx % 2 ^ sibs.length) sibs acc = computeRootAux idx sibs acc
  | [], acc => rfl
  | s :: rest, acc => by
    simp only [List.length_cons, computeRootAux]
    have hbit : (idx % 2 ^ (rest.length + 1)) % 2 = idx % 2 := by
      have hdvd : 2 ∣ 2 ^ (rest.length + 1) := ⟨2 ^ rest.length, by rw [Nat.pow_succ']⟩
      exact Nat.mod_mod_of_dvd idx hdvd
    have hdiv : (idx % 2 ^ (rest.length + 1)) / 2 = (idx / 2) % 2 ^ rest.length := by
      rw [Nat.pow_succ, Nat.mod_mul_left_div_self]
    simp only [hbit, hdiv, computeRootAux_mod]

/-- Splitting `noRightDuplicateAux` at an appended sibling list. -/
theorem noRightDuplicateAux_append (idx : Nat) :
    ∀ (as bs : List Hash256) (acc : Hash256),
      noRightDuplicateAux idx (as ++ bs) acc =
        (noRightDuplicateAux idx as acc &&
          noRightDuplicateAux (idx / 2 ^ as.length) bs (computeRootAux idx as acc))
  | [], bs, acc => by simp [noRightDuplicateAux, computeRootAux]
  | s :: rest, bs, acc => by
    simp only [List.cons_append, List.length_cons, noRightDuplicateAux, computeRootAux]
    rw [noRightDuplicateAux_append (idx / 2) rest bs _]
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ', Bool.and_assoc]

/-- `noRightDuplicateAux` over `sibs` depends only on `idx % 2 ^ sibs.length`. -/
theorem noRightDuplicateAux_mod (idx : Nat) :
    ∀ (sibs : List Hash256) (acc : Hash256),
      noRightDuplicateAux (idx % 2 ^ sibs.length) sibs acc = noRightDuplicateAux idx sibs acc
  | [], acc => rfl
  | s :: rest, acc => by
    simp only [List.length_cons, noRightDuplicateAux]
    have hbit : (idx % 2 ^ (rest.length + 1)) % 2 = idx % 2 := by
      have hdvd : 2 ∣ 2 ^ (rest.length + 1) := ⟨2 ^ rest.length, by rw [Nat.pow_succ']⟩
      exact Nat.mod_mod_of_dvd idx hdvd
    have hdiv : (idx % 2 ^ (rest.length + 1)) / 2 = (idx / 2) % 2 ^ rest.length := by
      rw [Nat.pow_succ, Nat.mod_mul_left_div_self]
    simp only [hbit, hdiv, noRightDuplicateAux_mod]

/-- Depth-0 preimage of `Branch.mk idx (init ++ [topSib])`. -/
theorem inputAtDepth_zero_snoc (idx : Nat) (init : List Hash256) (topSib leaf : Hash256) :
    (Branch.mk idx (init ++ [topSib])).inputAtDepth leaf 0 =
      if (idx / 2 ^ init.length) % 2 == 1 then
        topSib.val ++ (computeRootAux idx init leaf).val
      else
        (computeRootAux idx init leaf).val ++ topSib.val := by
  have hlen : (init ++ [topSib]).length = init.length + 1 := by simp
  have h0 : 0 < (init ++ [topSib]).length := by omega
  simp only [inputAtDepth]
  rw [dif_pos h0]
  simp only [hlen, Nat.sub_zero, Nat.add_sub_cancel, List.take_left]
  have hget : (init ++ [topSib])[init.length]'(by omega) = topSib := by simp
  simp only [hget]

/-- The depth-0 preimage of a non-empty branch hashes under double-SHA-256 to
its computed root. -/
theorem sha256d_inputAtDepth_zero (idx : Nat) (init : List Hash256) (topSib leaf : Hash256) :
    Sha256.sha256d ((Branch.mk idx (init ++ [topSib])).inputAtDepth leaf 0) =
      ((Branch.mk idx (init ++ [topSib])).computeRoot leaf).val := by
  rw [inputAtDepth_zero_snoc]
  simp only [computeRoot, computeRootAux_append, computeRootAux]
  split <;> rfl

/-- Shifting depth by one peels the top sibling from `inputAtDepth`. -/
theorem inputAtDepth_succ_snoc (idx : Nat) (init : List Hash256) (topSib leaf : Hash256)
    (j : Nat) (hj : j < init.length) :
    (Branch.mk idx (init ++ [topSib])).inputAtDepth leaf (j + 1) =
      (Branch.mk (idx % 2 ^ init.length) init).inputAtDepth leaf j := by
  have hlen : (init ++ [topSib]).length = init.length + 1 := by simp
  have hj' : j + 1 < (init ++ [topSib]).length := by omega
  simp only [inputAtDepth, dif_pos hj', dif_pos hj]
  have hlvl : (init ++ [topSib]).length - 1 - (j + 1) = init.length - 1 - j := by omega
  have hlt : init.length - 1 - j < init.length := by omega
  have htake : (init ++ [topSib]).take (init.length - 1 - j) = init.take (init.length - 1 - j) := by
    rw [List.take_append_of_le_length (by omega)]
  have hget : (init ++ [topSib])[init.length - 1 - j]'(by omega) =
      init[init.length - 1 - j]'hlt := by
    rw [List.getElem_append_left hlt]
  have hsub : computeRootAux (idx % 2 ^ init.length) (init.take (init.length - 1 - j)) leaf =
      computeRootAux idx (init.take (init.length - 1 - j)) leaf := by
    have hltake : (init.take (init.length - 1 - j)).length = init.length - 1 - j := by
      rw [List.length_take]; omega
    rw [← computeRootAux_mod (idx % 2 ^ init.length), ← computeRootAux_mod idx, hltake]
    have hdvd : 2 ^ (init.length - 1 - j) ∣ 2 ^ init.length :=
      Nat.pow_dvd_pow 2 (by omega)
    rw [Nat.mod_mod_of_dvd idx hdvd]
  have hbit : ((idx % 2 ^ init.length) / 2 ^ (init.length - 1 - j)) % 2 =
      (idx / 2 ^ (init.length - 1 - j)) % 2 := by
    have hpow : 2 ^ init.length = 2 ^ (init.length - 1 - j) * 2 ^ (j + 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hdvd : 2 ∣ 2 ^ (j + 1) := ⟨2 ^ j, by rw [Nat.pow_succ']⟩
    rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hdvd]
  simp only [hlvl, htake, hget, hsub, hbit]

end Branch

/-! ## Branch extraction and completeness -/

/-- No genuine interior `node` joins two subtrees with equal roots (padding
nodes exempt, because a real leaf index never ascends from the right side of a
padding node). This is the exact tree-level condition satisfied by every leaf
list accepted by Bitcoin Core's `ComputeMerkleRoot` (`mutated = false`). -/
def Tree.noEqualChildren : Tree → Bool
  | .leaf _ => true
  | .pad t => t.noEqualChildren
  | .node l r => (l.root != r.root) && l.noEqualChildren && r.noEqualChildren

namespace Branch

/-- Extract the sibling hashes along the path to `index` in a width-`2 ^ k`
tree, ordered bottom-to-top. -/
def ofTree : Tree → Nat → Nat → List Hash256
  | .leaf _, _, _ => []
  | .pad t, k + 1, idx => ofTree t k (idx % 2 ^ k) ++ [t.root]
  | .node l r, k + 1, idx =>
    if idx < 2 ^ k then ofTree l k idx ++ [r.root]
    else ofTree r k (idx - 2 ^ k) ++ [l.root]
  | _, 0, _ => []

/-- Extract the Merkle branch for the leaf at `index` in `xs`. -/
def ofList (xs : List Hash256) (index : Nat) : Branch :=
  { index := index
    siblings := ofTree (tree xs) (Nat.clog 2 xs.length) index }

/-- Extracting from a width-`2 ^ k` `Merkle.ofList` tree yields `k` siblings. -/
theorem length_ofTree_ofList :
    ∀ (k : Nat) (xs : List Hash256) (idx : Nat),
      (ofTree (Merkle.ofList xs k) k idx).length = k
  | 0, _, _ => rfl
  | k + 1, xs, idx => by
    rw [Merkle.ofList]
    split
    · simp [ofTree, length_ofTree_ofList k]
    · simp only [ofTree]
      split <;> simp [length_ofTree_ofList k]

/-- The extracted branch for a real index `idx < xs.length` recomputes the
width-`2 ^ k` tree's root. -/
theorem computeRootAux_ofTree_ofList :
    ∀ (k : Nat) (xs : List Hash256) (idx : Nat) (hidx : idx < xs.length),
      xs.length ≤ 2 ^ k →
      computeRootAux idx (ofTree (Merkle.ofList xs k) k idx) xs[idx] =
        (Merkle.ofList xs k).root
  | 0, xs, idx, hidx, hle => by
    have hidx0 : idx = 0 := by omega
    subst hidx0
    cases xs with
    | nil => simp at hidx
    | cons x _ => rfl
  | k + 1, xs, idx, hidx, hle => by
    rw [Merkle.ofList]
    split
    · next hfit =>
      simp only [ofTree, Tree.root, computeRootAux_append, length_ofTree_ofList]
      have hmod : idx % 2 ^ k = idx := Nat.mod_eq_of_lt (by omega)
      have hdiv : idx / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
      rw [hmod, computeRootAux_ofTree_ofList k xs idx hidx hfit, hdiv]
      rfl
    · next hover =>
      simp only [ofTree, Tree.root]
      by_cases hlt : idx < 2 ^ k
      · rw [if_pos hlt, computeRootAux_append, length_ofTree_ofList]
        have hdiv : idx / 2 ^ k = 0 := Nat.div_eq_of_lt hlt
        have hlt_take : idx < (xs.take (2 ^ k)).length := by rw [List.length_take]; omega
        have hget : (xs.take (2 ^ k))[idx]'hlt_take = xs[idx] := List.getElem_take
        rw [← hget, computeRootAux_ofTree_ofList k (xs.take (2 ^ k)) idx hlt_take
          (by rw [List.length_take]; omega), hdiv]
        rfl
      · rw [if_neg hlt, computeRootAux_append, length_ofTree_ofList]
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := Nat.two_pow_succ k
        have hdiv : idx / 2 ^ k = 1 := by
          apply Nat.div_eq_of_lt_le <;> omega
        have hlt_drop : idx - 2 ^ k < (xs.drop (2 ^ k)).length := by
          rw [List.length_drop]; omega
        have hget : (xs.drop (2 ^ k))[idx - 2 ^ k]'hlt_drop = xs[idx] := by
          rw [List.getElem_drop]; congr 1; omega
        have hmod : idx % 2 ^ k = idx - 2 ^ k := by
          have : idx = (idx - 2 ^ k) + 2 ^ k := (Nat.sub_add_cancel (by omega)).symm
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [← computeRootAux_mod idx, length_ofTree_ofList, hmod, ← hget,
          computeRootAux_ofTree_ofList k (xs.drop (2 ^ k)) (idx - 2 ^ k) hlt_drop
            (by rw [List.length_drop]; omega), hdiv]
        rfl

/-- Extracting the branch for any leaf `xs[idx]` and folding it back up
recomputes `Merkle.root xs`. -/
theorem computeRoot_ofList {xs : List Hash256} {idx : Nat} (hidx : idx < xs.length) :
    (ofList xs idx).computeRoot xs[idx] = Merkle.root xs :=
  computeRootAux_ofTree_ofList (Nat.clog 2 xs.length) xs idx hidx
    (Nat.le_pow_clog (by decide) _)

/-- When `Merkle.ofList xs k` has no genuine interior node with equal-root
children, the extracted branch for any real index passes `noRightDuplicateAux`. -/
theorem noRightDuplicateAux_ofTree_ofList :
    ∀ (k : Nat) (xs : List Hash256) (idx : Nat) (hidx : idx < xs.length),
      xs.length ≤ 2 ^ k →
      (Merkle.ofList xs k).noEqualChildren = true →
      noRightDuplicateAux idx (ofTree (Merkle.ofList xs k) k idx) xs[idx] = true
  | 0, _, _, _, _, _ => rfl
  | k + 1, xs, idx, hidx, hle, hneq => by
    rw [Merkle.ofList] at hneq ⊢
    split at hneq
    · next hfit =>
      rw [if_pos hfit]
      simp only [ofTree, Tree.noEqualChildren] at hneq ⊢
      rw [noRightDuplicateAux_append, length_ofTree_ofList]
      have hmod : idx % 2 ^ k = idx := Nat.mod_eq_of_lt (by omega)
      have hdiv : idx / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
      rw [hmod, hdiv, noRightDuplicateAux_ofTree_ofList k xs idx hidx hfit hneq]
      rfl
    · next hover =>
      rw [if_neg hover]
      simp only [ofTree, Tree.noEqualChildren, Bool.and_eq_true, bne_iff_ne, ne_eq] at hneq ⊢
      obtain ⟨⟨hroot_ne, hL⟩, hR⟩ := hneq
      by_cases hlt : idx < 2 ^ k
      · rw [if_pos hlt, noRightDuplicateAux_append, length_ofTree_ofList]
        have hdiv : idx / 2 ^ k = 0 := Nat.div_eq_of_lt hlt
        have hlt_take : idx < (xs.take (2 ^ k)).length := by rw [List.length_take]; omega
        have hget : (xs.take (2 ^ k))[idx]'hlt_take = xs[idx] := List.getElem_take
        rw [hdiv, ← hget, noRightDuplicateAux_ofTree_ofList k (xs.take (2 ^ k)) idx hlt_take
          (by rw [List.length_take]; omega) hL]
        rfl
      · rw [if_neg hlt, noRightDuplicateAux_append, length_ofTree_ofList]
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := Nat.two_pow_succ k
        have hdiv : idx / 2 ^ k = 1 := by
          apply Nat.div_eq_of_lt_le <;> omega
        have hlt_drop : idx - 2 ^ k < (xs.drop (2 ^ k)).length := by
          rw [List.length_drop]; omega
        have hget : (xs.drop (2 ^ k))[idx - 2 ^ k]'hlt_drop = xs[idx] := by
          rw [List.getElem_drop]; congr 1; omega
        have hmod : idx % 2 ^ k = idx - 2 ^ k := by
          have : idx = (idx - 2 ^ k) + 2 ^ k := (Nat.sub_add_cancel (by omega)).symm
          conv_lhs => rw [this]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hsub_ok :
            noRightDuplicateAux idx
              (ofTree (Merkle.ofList (xs.drop (2 ^ k)) k) k (idx - 2 ^ k)) xs[idx] = true := by
          rw [← noRightDuplicateAux_mod idx, length_ofTree_ofList, hmod, ← hget]
          exact noRightDuplicateAux_ofTree_ofList k (xs.drop (2 ^ k)) (idx - 2 ^ k) hlt_drop
            (by rw [List.length_drop]; omega) hR
        have hsub_root :
            computeRootAux idx
              (ofTree (Merkle.ofList (xs.drop (2 ^ k)) k) k (idx - 2 ^ k)) xs[idx] =
              (Merkle.ofList (xs.drop (2 ^ k)) k).root := by
          rw [← computeRootAux_mod idx, length_ofTree_ofList, hmod, ← hget]
          exact computeRootAux_ofTree_ofList k (xs.drop (2 ^ k)) (idx - 2 ^ k) hlt_drop
            (by rw [List.length_drop]; omega)
        rw [hsub_ok, hsub_root, hdiv]
        simp [noRightDuplicateAux, Ne.symm hroot_ne]

/-- Every leaf in a list whose tree has no genuine equal-root sibling pair
produces a branch that passes `Branch.verify`. -/
theorem verify_ofList {xs : List Hash256} {idx : Nat} (hidx : idx < xs.length)
    (hneq : (tree xs).noEqualChildren = true) :
    (ofList xs idx).verify xs[idx] (Merkle.root xs) = true := by
  have hlen : (ofList xs idx).siblings.length = Nat.clog 2 xs.length :=
    length_ofTree_ofList (Nat.clog 2 xs.length) xs idx
  have hbound : idx < 2 ^ (ofList xs idx).siblings.length :=
    Nat.lt_of_lt_of_le hidx (hlen ▸ Nat.le_pow_clog (by decide) _)
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨hbound, noRightDuplicateAux_ofTree_ofList (Nat.clog 2 xs.length) xs idx hidx
    (Nat.le_pow_clog (by decide) _) hneq⟩, computeRoot_ofList hidx⟩

/-! ## Soundness (equal depth and general cross-depth trichotomy) -/

/-- A non-leaf `Merkle.ofList` tree's root input (`inputAt []`) is 64 bytes
long and double-SHA-256 hashes to the tree's root. -/
private theorem inputAt_nil_of_succ (k : Nat) (xs : List Hash256) :
    ((Merkle.ofList xs (k + 1)).inputAt []).length = 64 ∧
      Sha256.sha256d ((Merkle.ofList xs (k + 1)).inputAt []) =
        (Merkle.ofList xs (k + 1)).root.val := by
  rw [Merkle.ofList]
  split
  · refine ⟨?_, rfl⟩
    simp [Tree.inputAt, List.length_append]
  · refine ⟨?_, rfl⟩
    simp [Tree.inputAt, List.length_append]

/-- General soundness induction over a width-`2 ^ k` tree `Merkle.ofList xs k`:
if `b` verifies `leaf` against `(Merkle.ofList xs k).root` for nonempty `xs`
with `xs.length ≤ 2 ^ k`, then either:
* `b.siblings.length = k` and `leaf` sits at `b.index < xs.length` in `xs`,
* `b.siblings.length < k` and `leaf` equals the hash of the 64-byte internal
  node at `indexPath b.index b.siblings.length`,
* `k < b.siblings.length` and the branch's 64-byte internal node at depth `k`
  hashes to the real leaf `xs[b.index / 2 ^ (b.siblings.length - k)]`, or
* branch and tree preimages collide at a common depth `< min b.siblings.length k`. -/
theorem verify_ofList_sound :
    ∀ (k : Nat) (xs : List Hash256) (b : Branch) (leaf : Hash256),
      0 < xs.length → xs.length ≤ 2 ^ k →
      b.verify leaf (Merkle.ofList xs k).root = true →
      (b.siblings.length = k ∧ ∃ h : b.index < xs.length, xs[b.index] = leaf) ∨
      (b.siblings.length < k ∧
        ((Merkle.ofList xs k).inputAt (indexPath b.index b.siblings.length)).length = 64 ∧
        Sha256.sha256d ((Merkle.ofList xs k).inputAt (indexPath b.index b.siblings.length)) =
          leaf.val) ∨
      (k < b.siblings.length ∧
        ∃ h : b.index / 2 ^ (b.siblings.length - k) < xs.length,
          (b.inputAtDepth leaf k).length = 64 ∧
          Sha256.sha256d (b.inputAtDepth leaf k) =
            xs[b.index / 2 ^ (b.siblings.length - k)].val) ∨
      CollisionAt Sha256.sha256d
        (fun j : Fin (min b.siblings.length k) => b.inputAtDepth leaf j.1)
        (fun j => (Merkle.ofList xs k).inputAt ((indexPath b.index b.siblings.length).take j.1))
  | 0, xs, b, leaf, h0, hle, hver => by
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hver
    obtain ⟨⟨hbound, _⟩, hroot⟩ := hver
    have hx1 : xs.length = 1 := by omega
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hx1
    rcases List.eq_nil_or_concat b.siblings with hs | ⟨init, topSib, hs⟩
    · have hi0 : b.index = 0 := by simp [hs] at hbound; omega
      refine Or.inl ⟨by simp [hs], ⟨by simp [hi0], ?_⟩⟩
      simp [computeRoot, computeRootAux, hs, Merkle.ofList, Tree.root] at hroot
      simp [hi0, hroot]
    · rw [List.concat_eq_append] at hs
      right; right; left
      have hpos : 0 < (init ++ [topSib]).length := by simp
      have hdiv0 : b.index / 2 ^ (init ++ [topSib]).length = 0 :=
        Nat.div_eq_of_lt (by rw [← hs]; exact hbound)
      have hdiv_b : b.index / 2 ^ (b.siblings.length - 0) = 0 := by
        simpa [hs] using hdiv0
      refine ⟨by rw [hs]; exact hpos, by rw [hdiv_b]; exact Nat.zero_lt_one, ?_, ?_⟩
      · exact inputAtDepth_length b leaf (by rw [hs]; exact hpos)
      · have hb : b = Branch.mk b.index (init ++ [topSib]) := by
          cases b; simp only at hs; subst hs; rfl
        have hsha0 : Sha256.sha256d (b.inputAtDepth leaf 0) = (b.computeRoot leaf).val := by
          conv_lhs => rw [hb]
          rw [sha256d_inputAtDepth_zero, ← hb]
        rw [hsha0, hroot]
        simp [Merkle.ofList, Tree.root]
  | k + 1, xs, b, leaf, h0, hle, hver => by
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hver
    obtain ⟨⟨hbound, hnd⟩, hroot⟩ := hver
    rcases List.eq_nil_or_concat b.siblings with hs | ⟨init, topSib, hs⟩
    · right; left
      refine ⟨by simp [hs], ?_⟩
      simp only [hs, List.length_nil, indexPath]
      have hleaf : leaf = (Merkle.ofList xs (k + 1)).root := by
        simpa [computeRoot, computeRootAux, hs] using hroot
      have ⟨h64, hsha⟩ := inputAt_nil_of_succ k xs
      exact ⟨h64, by rw [hsha, ← hleaf]⟩
    · rw [List.concat_eq_append] at hs
      have hb : b = Branch.mk b.index (init ++ [topSib]) := by
        cases b; simp only at hs; subst hs; rfl
      have hlen : b.siblings.length = init.length + 1 := by simp [hs]
      have hpow_d : 2 ^ b.siblings.length = 2 ^ init.length + 2 ^ init.length := by
        rw [hlen, Nat.two_pow_succ]
      have hsub_root : b.computeRoot leaf =
          if (b.index / 2 ^ init.length) % 2 == 1 then
            combine topSib (computeRootAux b.index init leaf)
          else
            combine (computeRootAux b.index init leaf) topSib := by
        simp [computeRoot, hs, computeRootAux_append, computeRootAux]
      have hnd_split : noRightDuplicateAux b.index init leaf = true ∧
          (!((b.index / 2 ^ init.length) % 2 == 1) ||
            computeRootAux b.index init leaf != topSib) = true := by
        simpa [noRightDuplicate, hs, noRightDuplicateAux_append, noRightDuplicateAux,
          Bool.and_eq_true] using hnd
      have hsub_nd : noRightDuplicateAux (b.index % 2 ^ init.length) init leaf = true := by
        rw [noRightDuplicateAux_mod]; exact hnd_split.1
      have htop_bit_lt : b.index < 2 ^ init.length → (b.index / 2 ^ init.length) % 2 = 0 := by
        intro h; rw [Nat.div_eq_of_lt h]
      have htop_bit_ge : 2 ^ init.length ≤ b.index → (b.index / 2 ^ init.length) % 2 = 1 := by
        intro h
        have h1 : b.index / 2 ^ init.length = 1 :=
          Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [h1]
      have lift_collision : ∀ {ys : List Hash256} {idx' : Nat} {bit : Bool},
          indexPath b.index b.siblings.length = bit :: indexPath idx' init.length →
          idx' = b.index % 2 ^ init.length →
          (∀ p, (Merkle.ofList xs (k + 1)).inputAt (bit :: p) = (Merkle.ofList ys k).inputAt p) →
          CollisionAt Sha256.sha256d
            (fun j : Fin (min init.length k) => (Branch.mk idx' init).inputAtDepth leaf j.1)
            (fun j => (Merkle.ofList ys k).inputAt ((indexPath idx' init.length).take j.1)) →
          CollisionAt Sha256.sha256d
            (fun j : Fin (min b.siblings.length (k + 1)) => b.inputAtDepth leaf j.1)
            (fun j =>
              (Merkle.ofList xs (k + 1)).inputAt
                ((indexPath b.index b.siblings.length).take j.1)) := by
        intro ys idx' bit hpath hidx' hinp ⟨⟨j, hj⟩, hc⟩
        refine ⟨⟨j + 1, by omega⟩, ?_⟩
        dsimp only at hc ⊢
        have hstep_in : b.inputAtDepth leaf (j + 1) =
            (Branch.mk idx' init).inputAtDepth leaf j := by
          conv_lhs => rw [hb]
          rw [inputAtDepth_succ_snoc b.index init topSib leaf j (by omega), ← hidx']
        rw [hstep_in, hpath, List.take_succ_cons, hinp]
        exact hc
      have root_collision :
          Sha256.Collision (b.inputAtDepth leaf 0) ((Merkle.ofList xs (k + 1)).inputAt []) →
          CollisionAt Sha256.sha256d
            (fun j : Fin (min b.siblings.length (k + 1)) => b.inputAtDepth leaf j.1)
            (fun j =>
              (Merkle.ofList xs (k + 1)).inputAt
                ((indexPath b.index b.siblings.length).take j.1)) := by
        intro hc
        exact ⟨⟨0, by omega⟩, by simpa using hc⟩
      have hbi0_eq : b.inputAtDepth leaf 0 =
          if (b.index / 2 ^ init.length) % 2 == 1 then
            topSib.val ++ (computeRootAux b.index init leaf).val
          else
            (computeRootAux b.index init leaf).val ++ topSib.val := by
        conv_lhs => rw [hb]
        exact inputAtDepth_zero_snoc b.index init topSib leaf
      by_cases hfit : xs.length ≤ 2 ^ k
      · have htree : Merkle.ofList xs (k + 1) = .pad (Merkle.ofList xs k) := by
          rw [Merkle.ofList, if_pos hfit]
        have htree_root : (Merkle.ofList xs (k + 1)).root =
            combine (Merkle.ofList xs k).root (Merkle.ofList xs k).root := by
          rw [htree, Tree.root]
        by_cases hlt : b.index < 2 ^ init.length
        · have hbit0 := htop_bit_lt hlt
          have hcomb : combine (computeRootAux b.index init leaf) topSib =
              combine (Merkle.ofList xs k).root (Merkle.ofList xs k).root := by
            rw [← htree_root, ← hroot, hsub_root]
            simp [hbit0]
          rcases combine_binding hcomb with ⟨hsub_eq, _⟩ | hc
          · have hmod : b.index % 2 ^ init.length = b.index := Nat.mod_eq_of_lt hlt
            have hsub_ver :
                (Branch.mk b.index init).verify leaf (Merkle.ofList xs k).root = true := by
              simp only [verify, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
              exact ⟨⟨hlt, hnd_split.1⟩, hsub_eq⟩
            have hpath : indexPath b.index b.siblings.length =
                false :: indexPath b.index init.length := by
              rw [hlen, indexPath, hbit0]; rfl
            have hinp : ∀ p, (Merkle.ofList xs (k + 1)).inputAt (false :: p) =
                (Merkle.ofList xs k).inputAt p := fun p => by rw [htree, Tree.inputAt]
            rcases verify_ofList_sound k xs (Branch.mk b.index init) leaf h0 hfit hsub_ver with
              ⟨hdk, hmem⟩ | ⟨hdk, h64, hsha⟩ | ⟨hdk, hidx_lt, h64, hsha⟩ | hcol
            · dsimp only at hdk hmem
              exact Or.inl ⟨by omega, hmem⟩
            · dsimp only at hdk h64 hsha
              right; left
              refine ⟨by omega, ?_, ?_⟩
              · rw [hpath, hinp]; exact h64
              · rw [hpath, hinp]; exact hsha
            · dsimp only at hdk hidx_lt h64 hsha
              right; right; left
              have hsub_k : b.siblings.length - (k + 1) = init.length - k := by omega
              have hbi : b.inputAtDepth leaf (k + 1) =
                  (Branch.mk b.index init).inputAtDepth leaf k := by
                conv_lhs => rw [hb]
                rw [inputAtDepth_succ_snoc b.index init topSib leaf k hdk, hmod]
              refine ⟨by omega, by simpa [hsub_k] using hidx_lt, ?_, ?_⟩
              · rw [hbi]; exact h64
              · rw [hbi]; simpa [hsub_k] using hsha
            · right; right; right
              exact lift_collision hpath hmod.symm hinp hcol
          · right; right; right
            apply root_collision
            rw [hbi0_eq, htree, Tree.inputAt]
            simpa [hbit0] using hc
        · have hbit1 := htop_bit_ge (by omega)
          have hcomb : combine topSib (computeRootAux b.index init leaf) =
              combine (Merkle.ofList xs k).root (Merkle.ofList xs k).root := by
            rw [← htree_root, ← hroot, hsub_root]
            simp [hbit1]
          rcases combine_binding hcomb with ⟨hl, hr⟩ | hc
          · exfalso
            have hneq : computeRootAux b.index init leaf ≠ topSib := by
              simpa [hbit1] using hnd_split.2
            exact hneq (hr.trans hl.symm)
          · right; right; right
            apply root_collision
            rw [hbi0_eq, htree, Tree.inputAt]
            simpa [hbit1] using hc
      · have htree : Merkle.ofList xs (k + 1) =
            .node (Merkle.ofList (xs.take (2 ^ k)) k) (Merkle.ofList (xs.drop (2 ^ k)) k) := by
          rw [Merkle.ofList, if_neg hfit]
        have htree_root : (Merkle.ofList xs (k + 1)).root =
            combine (Merkle.ofList (xs.take (2 ^ k)) k).root
              (Merkle.ofList (xs.drop (2 ^ k)) k).root := by
          rw [htree, Tree.root]
        by_cases hlt : b.index < 2 ^ init.length
        · have hbit0 := htop_bit_lt hlt
          have hcomb : combine (computeRootAux b.index init leaf) topSib =
              combine (Merkle.ofList (xs.take (2 ^ k)) k).root
                (Merkle.ofList (xs.drop (2 ^ k)) k).root := by
            rw [← htree_root, ← hroot, hsub_root]
            simp [hbit0]
          rcases combine_binding hcomb with ⟨hsub_eq, _⟩ | hc
          · have hmod : b.index % 2 ^ init.length = b.index := Nat.mod_eq_of_lt hlt
            have hsub_ver : (Branch.mk b.index init).verify leaf
                (Merkle.ofList (xs.take (2 ^ k)) k).root = true := by
              simp only [verify, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
              exact ⟨⟨hlt, hnd_split.1⟩, hsub_eq⟩
            have hpath : indexPath b.index b.siblings.length =
                false :: indexPath b.index init.length := by
              rw [hlen, indexPath, hbit0]; rfl
            have hinp : ∀ p, (Merkle.ofList xs (k + 1)).inputAt (false :: p) =
                (Merkle.ofList (xs.take (2 ^ k)) k).inputAt p := fun p => by
              rw [htree, Tree.inputAt]
            have h0L : 0 < (xs.take (2 ^ k)).length := by
              rw [List.length_take]; have := Nat.pow_pos (a := 2) (n := k) (by decide); omega
            have hleL : (xs.take (2 ^ k)).length ≤ 2 ^ k := by rw [List.length_take]; omega
            rcases verify_ofList_sound k (xs.take (2 ^ k))
                (Branch.mk b.index init) leaf h0L hleL hsub_ver with
              ⟨hdk, hidx_lt, hget⟩ | ⟨hdk, h64, hsha⟩ | ⟨hdk, hidx_lt, h64, hsha⟩ | hcol
            · dsimp only at hdk hidx_lt hget
              left
              have hidx' : b.index < xs.length := by
                rw [List.length_take] at hidx_lt; omega
              refine ⟨by omega, hidx', ?_⟩
              simpa [List.getElem_take] using hget
            · dsimp only at hdk h64 hsha
              right; left
              refine ⟨by omega, ?_, ?_⟩
              · rw [hpath, hinp]; exact h64
              · rw [hpath, hinp]; exact hsha
            · dsimp only at hdk hidx_lt h64 hsha
              right; right; left
              have hsub_k : b.siblings.length - (k + 1) = init.length - k := by omega
              have hidx' : b.index / 2 ^ (b.siblings.length - (k + 1)) < xs.length := by
                rw [List.length_take] at hidx_lt; rw [hsub_k]; omega
              have hbi : b.inputAtDepth leaf (k + 1) =
                  (Branch.mk b.index init).inputAtDepth leaf k := by
                conv_lhs => rw [hb]
                rw [inputAtDepth_succ_snoc b.index init topSib leaf k hdk, hmod]
              refine ⟨by omega, hidx', ?_, ?_⟩
              · rw [hbi]; exact h64
              · rw [hbi]; simpa [hsub_k, List.getElem_take] using hsha
            · right; right; right
              exact lift_collision hpath hmod.symm hinp hcol
          · right; right; right
            apply root_collision
            rw [hbi0_eq, htree, Tree.inputAt]
            simpa [hbit0] using hc
        · have hbit1 := htop_bit_ge (by omega)
          have hcomb : combine topSib (computeRootAux b.index init leaf) =
              combine (Merkle.ofList (xs.take (2 ^ k)) k).root
                (Merkle.ofList (xs.drop (2 ^ k)) k).root := by
            rw [← htree_root, ← hroot, hsub_root]
            simp [hbit1]
          rcases combine_binding hcomb with ⟨_, hsub_eq⟩ | hc
          · have hmod : b.index % 2 ^ init.length = b.index - 2 ^ init.length := by
              have : b.index = (b.index - 2 ^ init.length) + 2 ^ init.length :=
                (Nat.sub_add_cancel (by omega)).symm
              conv_lhs => rw [this]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hsub_ver : (Branch.mk (b.index - 2 ^ init.length) init).verify leaf
                (Merkle.ofList (xs.drop (2 ^ k)) k).root = true := by
              simp only [verify, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
              refine ⟨⟨by omega, ?_⟩, ?_⟩
              · rw [← hmod]; exact hsub_nd
              · simp only [computeRoot]; rw [← hmod, computeRootAux_mod]; exact hsub_eq
            have hpath : indexPath b.index b.siblings.length =
                true :: indexPath (b.index - 2 ^ init.length) init.length := by
              rw [hlen, indexPath, hbit1, indexPath_sub_pow (by omega)]; rfl
            have hinp : ∀ p, (Merkle.ofList xs (k + 1)).inputAt (true :: p) =
                (Merkle.ofList (xs.drop (2 ^ k)) k).inputAt p := fun p => by
              rw [htree, Tree.inputAt]
            have hpow_k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := Nat.two_pow_succ k
            have h0R : 0 < (xs.drop (2 ^ k)).length := by rw [List.length_drop]; omega
            have hleR : (xs.drop (2 ^ k)).length ≤ 2 ^ k := by rw [List.length_drop]; omega
            rcases verify_ofList_sound k (xs.drop (2 ^ k))
                (Branch.mk (b.index - 2 ^ init.length) init) leaf h0R hleR hsub_ver with
              ⟨hdk, hidx_lt, hget⟩ | ⟨hdk, h64, hsha⟩ | ⟨hdk, hidx_lt, h64, hsha⟩ | hcol
            · dsimp only at hdk hidx_lt hget
              left
              have hidx' : b.index < xs.length := by
                rw [List.length_drop] at hidx_lt; rw [← hdk] at hidx_lt; omega
              refine ⟨by omega, hidx', ?_⟩
              rw [List.getElem_drop] at hget
              have hge_k : 2 ^ k ≤ b.index := by rw [← hdk]; omega
              simpa [hdk, Nat.add_sub_cancel' hge_k] using hget
            · dsimp only at hdk h64 hsha
              right; left
              refine ⟨by omega, ?_, ?_⟩
              · rw [hpath, hinp]; exact h64
              · rw [hpath, hinp]; exact hsha
            · dsimp only at hdk hidx_lt h64 hsha
              right; right; left
              have hsub_k : b.siblings.length - (k + 1) = init.length - k := by omega
              have hshift : b.index / 2 ^ (init.length - k) =
                  (b.index - 2 ^ init.length) / 2 ^ (init.length - k) + 2 ^ k := by
                have hpow_split : 2 ^ init.length = 2 ^ k * 2 ^ (init.length - k) := by
                  rw [← Nat.pow_add]; congr 1; omega
                have hpos : 0 < 2 ^ (init.length - k) := Nat.pow_pos (by decide)
                have hre : b.index =
                    (b.index - 2 ^ init.length) + 2 ^ k * 2 ^ (init.length - k) := by
                  rw [← hpow_split]; omega
                conv_lhs => rw [hre]
                rw [Nat.add_mul_div_right _ _ hpos]
              have hidx' : b.index / 2 ^ (b.siblings.length - (k + 1)) < xs.length := by
                rw [List.length_drop] at hidx_lt
                rw [hsub_k, hshift]; omega
              have hbi : b.inputAtDepth leaf (k + 1) =
                  (Branch.mk (b.index - 2 ^ init.length) init).inputAtDepth leaf k := by
                conv_lhs => rw [hb]
                rw [inputAtDepth_succ_snoc b.index init topSib leaf k hdk, hmod]
              refine ⟨by omega, hidx', ?_, ?_⟩
              · rw [hbi]; exact h64
              · rw [hbi]
                rw [List.getElem_drop] at hsha
                convert hsha using 3
                rw [hsub_k, hshift]; omega
            · right; right; right
              exact lift_collision hpath hmod.symm hinp hcol
          · right; right; right
            apply root_collision
            rw [hbi0_eq, htree, Tree.inputAt]
            simpa [hbit1] using hc

/-- General soundness of `Branch.verify` against `Merkle.root xs` without an
equal-depth or `Canonical` hypothesis: either the branch has matching depth and
places `leaf` at `b.index` in `xs`, or it falls into one of the two explicit
cross-depth 64-byte leaf/internal-node cases, or branch and tree inputs collide
at a common depth along the branch path. -/
theorem verify_sound {xs : List Hash256} {b : Branch} {leaf : Hash256}
    (h0 : xs ≠ []) (hver : b.verify leaf (Merkle.root xs) = true) :
    (b.siblings.length = Nat.clog 2 xs.length ∧ ∃ h : b.index < xs.length, xs[b.index] = leaf) ∨
    (b.siblings.length < Nat.clog 2 xs.length ∧
      ((tree xs).inputAt (indexPath b.index b.siblings.length)).length = 64 ∧
      Sha256.sha256d ((tree xs).inputAt (indexPath b.index b.siblings.length)) = leaf.val) ∨
    (Nat.clog 2 xs.length < b.siblings.length ∧
      ∃ h : b.index / 2 ^ (b.siblings.length - Nat.clog 2 xs.length) < xs.length,
        (b.inputAtDepth leaf (Nat.clog 2 xs.length)).length = 64 ∧
        Sha256.sha256d (b.inputAtDepth leaf (Nat.clog 2 xs.length)) =
          xs[b.index / 2 ^ (b.siblings.length - Nat.clog 2 xs.length)].val) ∨
    CollisionAt Sha256.sha256d
      (fun j : Fin (min b.siblings.length (Nat.clog 2 xs.length)) => b.inputAtDepth leaf j.1)
      (fun j => (tree xs).inputAt ((indexPath b.index b.siblings.length).take j.1)) :=
  verify_ofList_sound (Nat.clog 2 xs.length) xs b leaf
    (List.length_pos_iff.mpr h0) (Nat.le_pow_clog (by decide) _) hver

/-- Equal-depth soundness of `Branch.verify`: when a branch has the tree's
enclosing depth `Nat.clog 2 xs.length`, verifying against `Merkle.root xs`
places `leaf` at `b.index < xs.length` in `xs` — or branch and tree inputs
collide at a common depth along the branch path. No `Canonical` hypothesis is
needed because `noRightDuplicate` rejects all phantom padded indices. -/
theorem verify_sound_of_depth_eq {xs : List Hash256} {b : Branch} {leaf : Hash256}
    (h0 : xs ≠ []) (hdepth : b.siblings.length = Nat.clog 2 xs.length)
    (hver : b.verify leaf (Merkle.root xs) = true) :
    (∃ h : b.index < xs.length, xs[b.index] = leaf) ∨
    CollisionAt Sha256.sha256d
      (fun j : Fin b.siblings.length => b.inputAtDepth leaf j.1)
      (fun j => (tree xs).inputAt ((indexPath b.index b.siblings.length).take j.1)) := by
  rcases verify_sound h0 hver with ⟨_, hmem⟩ | ⟨hlt, _⟩ | ⟨hgt, _⟩ | ⟨⟨j, hj⟩, hc⟩
  · exact Or.inl hmem
  · omega
  · omega
  · exact Or.inr ⟨⟨j, by omega⟩, hc⟩

end Branch

end BtcVerified.Merkle
