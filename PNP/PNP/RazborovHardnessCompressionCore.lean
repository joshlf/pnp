/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SupercriticalResolutionCore

/-!
# Width-Bounded Prover–Adversary Games and Supercritical Depth for Parity Chains

This module proves the lower-bound half of a supercritical width–depth trade-off in the spirit
of Razborov's hardness compression (*A New Kind of Tradeoffs in Propositional Proof Complexity*,
J. ACM 63(2), 2016): many "virtual" chain variables `x t = ⊕ B t` are packed into few real
variables by letting the blocks `B t` overlap, and a width bound prevents a refutation from
exploiting the overlaps.

**Setting.** `P : ParityChainDesign` has blocks `B 0, …, B L` of size `k`; consecutive blocks are
disjoint and distinct blocks share at most `λ` variables (`SparseOverlap P λ s`, which also asks
`5λ + s + 2 ≤ k`). The parity chain CNF has a refutation of width `2k`
(`ParityChainDesign.narrow_refutation`).

**Theorem (`parityChain_width_depth_lb`).** Every tree-like refutation of width `≤ 2k + s` has
depth at least `M = (L - 1) / 2`.

**Proof idea (width-bounded Prover–Adversary game).** A clause of width `≤ 2k + s` is a memory of
at most `2k + s` variable values. Such a memory can contain at most two full blocks, and the
only parity facts it can determine are values of blocks and parities `x t ⊕ x u` of two blocks
(`three_blocks_false`, `block_pair_false`, `two_pairs_false`). The Adversary keeps the invariant
`Good p D a`: every determined fact is far (in units of chain steps) from a falsified chain
axiom, measured by `chainPot`/`pairPot`. Each query determines at most one new fact, whose value
the Adversary controls by the queried bit, and a case analysis on the chain (`choice_one`,
`choice_two`, `choice_pair`) shows that the potential drops by at most one per query
(`good_query`). The `DepthPotential` method of `SupercriticalResolutionCore` turns this into
the depth bound.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RazborovHardnessCompressionCore

open PNP.FiniteSearch PNP.PigeonholeTreeResolution PNP.DAGResolutionWidthSize
open PNP.SupercriticalResolutionCore

/-! ## Section 1: Arithmetic of the chain game -/

private theorem ite_t {α : Type} {c : Prop} [Decidable c] {x y : α} (h : c) :
    (if c then x else y) = x := by simp [h]

private theorem ite_f {α : Type} {c : Prop} [Decidable c] {x y : α} (h : ¬c) :
    (if c then x else y) = y := by simp [h]

/-- Potential of the fact `x t = b` in a chain of length `L` capped at `M`: the distance to the
end of the chain (for `b = true`) or to its start (for `b = false`). -/
def chainPot (L M t : Nat) (b : Bool) : Nat :=
  if b then min (L - 1 - t) M else min t M

/-- Potential of the fact `x t ⊕ x u = x`: the better of the two ways of resolving it. -/
def pairPot (L M t u : Nat) (x : Bool) : Nat :=
  max (min (chainPot L M t true) (chainPot L M u (xor true x)))
    (min (chainPot L M t false) (chainPot L M u (xor false x)))

/-- Resolving a pair fact into two block values never beats the pair potential. -/
theorem min_le_pairPot (L M t u : Nat) (ct cu : Bool) :
    min (chainPot L M t ct) (chainPot L M u cu) ≤ pairPot L M t u (xor ct cu) := by
  unfold pairPot
  cases ct <;> cases cu
  · exact Nat.le_max_right _ _
  · exact Nat.le_max_right _ _
  · exact Nat.le_max_left _ _
  · exact Nat.le_max_left _ _

/-- The pair potential is attained by one of the two resolutions. -/
theorem exists_eq_pairPot (L M t u : Nat) (x : Bool) :
    ∃ c, pairPot L M t u x = min (chainPot L M t c) (chainPot L M u (xor c x)) := by
  unfold pairPot
  rcases Nat.le_total (min (chainPot L M t true) (chainPot L M u (xor true x)))
    (min (chainPot L M t false) (chainPot L M u (xor false x))) with h | h
  · exact ⟨false, Nat.max_eq_right h⟩
  · exact ⟨true, Nat.max_eq_left h⟩

/-- The pair potential is symmetric. -/
theorem pairPot_comm (L M t u : Nat) (x : Bool) : pairPot L M t u x = pairPot L M u t x := by
  unfold pairPot
  cases x
  · simp only [Bool.xor_false]
    rw [Nat.min_comm (chainPot L M t true), Nat.min_comm (chainPot L M t false)]
  · simp only [Bool.xor_true, Bool.not_true, Bool.not_false]
    rw [Nat.max_comm, Nat.min_comm (chainPot L M t false), Nat.min_comm (chainPot L M t true)]

/-- From an empty memory, some value of a single block keeps the full budget. -/
theorem choice_none {L M p t : Nat} (hM : 2 * M ≤ L - 1) (hp : p + 1 ≤ M) (ht : t ≤ L) :
    ∃ c, p ≤ chainPot L M t c := by
  by_cases h : M ≤ L - 1 - t
  · exact ⟨true, by simp only [chainPot, ↓reduceIte]; omega⟩
  · exact ⟨false, by simp only [chainPot, Bool.false_eq_true, ↓reduceIte]; omega⟩

/-- **One known block.** If `x u = cu` is known with potential `> p`, then for any other block
`t` the Adversary can pick a value of `x t` with potential `≥ p` that does not falsify a chain
axiom between `t` and `u`. -/
theorem choice_one {L M p t u : Nat} {cu : Bool} (hM : 2 * M ≤ L - 1)
    (hu : p + 1 ≤ chainPot L M u cu) (hM' : p + 1 ≤ M) (ht : t ≤ L) (htu : t ≠ u) :
    ∃ c, p ≤ chainPot L M t c ∧ ¬(u + 1 = t ∧ cu = true ∧ c = false) ∧
      ¬(t + 1 = u ∧ c = true ∧ cu = false) := by
  cases cu with
  | true =>
      simp only [chainPot, ↓reduceIte] at hu
      by_cases h1 : t ≤ u + 1
      · exact ⟨true, by simp only [chainPot, ↓reduceIte]; omega, by simp, by simp⟩
      · by_cases h2 : M ≤ L - 1 - t
        · exact ⟨true, by simp only [chainPot, ↓reduceIte]; omega, by omega, by simp⟩
        · exact ⟨false, by simp only [chainPot, Bool.false_eq_true, ↓reduceIte]; omega,
            by omega, by simp⟩
  | false =>
      simp only [chainPot, Bool.false_eq_true, ↓reduceIte] at hu
      by_cases h1 : u ≤ t + 1
      · exact ⟨false, by simp only [chainPot, Bool.false_eq_true, ↓reduceIte]; omega,
          by simp, by simp⟩
      · by_cases h2 : M ≤ L - 1 - t
        · exact ⟨true, by simp only [chainPot, ↓reduceIte]; omega, by simp, by omega⟩
        · exact ⟨false, by simp only [chainPot, Bool.false_eq_true, ↓reduceIte]; omega,
            by simp, by simp⟩

/-- **A fresh pair fact.** For two distinct blocks the Adversary can pick the parity
`x t ⊕ x u` so that the pair potential is the full budget `M`. -/
theorem choice_pair {L M t u : Nat} (hM : 2 * M ≤ L - 1) (ht : t ≤ L) (hu : u ≤ L)
    (htu : t ≠ u) : ∃ x, M ≤ pairPot L M t u x := by
  have key : ∀ t u, t ≤ L → u ≤ L → t < u → ∃ x, M ≤ pairPot L M t u x := by
    intro t u ht hu hlt
    by_cases h1 : u + M ≤ L - 1
    · refine ⟨false, Nat.le_trans ?_ (min_le_pairPot L M t u true true)⟩
      simp only [chainPot, ↓reduceIte]
      omega
    · by_cases h2 : M ≤ t
      · refine ⟨false, Nat.le_trans ?_ (min_le_pairPot L M t u false false)⟩
        simp only [chainPot, Bool.false_eq_true, ↓reduceIte]
        omega
      · refine ⟨true, Nat.le_trans ?_ (min_le_pairPot L M t u true false)⟩
        simp only [chainPot, Bool.false_eq_true, ↓reduceIte]
        omega
  rcases Nat.lt_or_gt_of_ne htu with h | h
  · exact key t u ht hu h
  · obtain ⟨x, hx⟩ := key u t hu ht h
    exact ⟨x, by rw [pairPot_comm]; exact hx⟩

/-! ## Section 2: Blocks as finite sets and parities -/

/-- Block `t` of a design as a finite set of variables. -/
def blk (P : ParityChainDesign) (t : Nat) : Finset (Fin P.n) := (P.block t).toFinset

/-- Blocks have `k` elements. -/
theorem card_blk (P : ParityChainDesign) (t : Nat) : (blk P t).card = P.k := by
  rw [blk, List.toFinset_card_of_nodup (P.nodup t), P.length_eq]

/-- Membership in `blk` is membership in the block list. -/
theorem mem_blk {P : ParityChainDesign} {t : Nat} {v : Fin P.n} :
    v ∈ blk P t ↔ v ∈ P.block t :=
  List.mem_toFinset

/-- One step of `blockPar`. -/
theorem blockPar_cons {n : Nat} (a : Assignment n) (u : Fin n) (B : List (Fin n)) :
    blockPar a (u :: B) = xor (a u) (blockPar a B) := rfl

/-- Updating a variable outside a block does not change its parity. -/
theorem blockPar_setVar_of_not_mem {n : Nat} (a : Assignment n) {v : Fin n} (b : Bool)
    {B : List (Fin n)} (hv : v ∉ B) : blockPar (setVar a v b) B = blockPar a B :=
  blockPar_congr fun u hu => setVar_ne a (fun h => hv (by subst h; exact hu)) b

/-- Updating a variable inside a block flips its parity iff the value changes. -/
theorem blockPar_setVar_of_mem {n : Nat} (a : Assignment n) (v : Fin n) (b : Bool) :
    ∀ {B : List (Fin n)}, B.Nodup → v ∈ B →
      blockPar (setVar a v b) B = xor (blockPar a B) (xor (a v) b)
  | [], _, h => absurd h List.not_mem_nil
  | u :: B, hnd, h => by
      rw [blockPar_cons, blockPar_cons]
      by_cases huv : u = v
      · subst huv
        have hvB : u ∉ B := (List.nodup_cons.mp hnd).1
        rw [setVar_self, blockPar_setVar_of_not_mem a b hvB]
        cases a u <;> cases b <;> cases blockPar a B <;> rfl
      · have hvB : v ∈ B := by
          rcases List.mem_cons.mp h with h' | h'
          · exact absurd h'.symm huv
          · exact h'
        rw [setVar_ne a huv, blockPar_setVar_of_mem a v b (List.nodup_cons.mp hnd).2 hvB]
        cases a u <;> cases a v <;> cases b <;> cases blockPar a B <;> rfl

/-- The pointwise `xor` of two assignments. -/
def xorAssign {n : Nat} (a a' : Assignment n) : Assignment n := fun v => xor (a v) (a' v)

/-- `blockPar` is additive in the assignment. -/
theorem blockPar_xorAssign {n : Nat} (a a' : Assignment n) :
    ∀ B : List (Fin n), xor (blockPar a B) (blockPar a' B) = blockPar (xorAssign a a') B
  | [] => rfl
  | u :: B => by
      rw [blockPar_cons, blockPar_cons, blockPar_cons, ← blockPar_xorAssign a a' B]
      simp only [xorAssign]
      cases a u <;> cases a' u <;> cases blockPar a B <;> cases blockPar a' B <;> rfl

/-- Dropping variables on which `d` vanishes does not change the parity. -/
theorem blockPar_filter {n : Nat} (d : Assignment n) (q : Fin n → Bool) :
    ∀ B : List (Fin n), (∀ v ∈ B, q v = false → d v = false) →
      blockPar d B = blockPar d (B.filter q)
  | [], _ => rfl
  | u :: B, h => by
      have ih := blockPar_filter d q B (fun v hv => h v (List.mem_cons_of_mem _ hv))
      cases hq : q u
      · rw [List.filter_cons_of_neg (by simp [hq]), blockPar_cons, h u List.mem_cons_self hq,
          ih, Bool.false_xor]
      · rw [List.filter_cons_of_pos hq, blockPar_cons, blockPar_cons, ih]

/-- `blockPar` is invariant under permutations. -/
theorem blockPar_perm {n : Nat} (d : Assignment n) {B B' : List (Fin n)} (h : B.Perm B') :
    blockPar d B = blockPar d B' := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [blockPar_cons, blockPar_cons, ih]
  | swap x y l =>
      rw [blockPar_cons, blockPar_cons, blockPar_cons, blockPar_cons]
      cases d x <;> cases d y <;> cases blockPar d l <;> rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Pair parities are local:** `⊕ B ⊕ ⊕ B'` only depends on the assignment on the
symmetric difference of the two blocks. -/
theorem pairPar_congr {n : Nat} {B B' : List (Fin n)} (hB : B.Nodup) (hB' : B'.Nodup)
    {a a' : Assignment n} (h1 : ∀ v ∈ B, v ∉ B' → a v = a' v)
    (h2 : ∀ v ∈ B', v ∉ B → a v = a' v) :
    xor (blockPar a B) (blockPar a B') = xor (blockPar a' B) (blockPar a' B') := by
  have hz : ∀ v, a v = a' v → xorAssign a a' v = false := by
    intro v hv; simp only [xorAssign, hv, Bool.xor_self]
  have e1 : blockPar (xorAssign a a') B =
      blockPar (xorAssign a a') (B.filter fun v => decide (v ∈ B')) :=
    blockPar_filter _ _ B fun v hv hq => hz v (h1 v hv (by simpa using hq))
  have e2 : blockPar (xorAssign a a') B' =
      blockPar (xorAssign a a') (B'.filter fun v => decide (v ∈ B)) :=
    blockPar_filter _ _ B' fun v hv hq => hz v (h2 v hv (by simpa using hq))
  have hperm : (B.filter fun v => decide (v ∈ B')).Perm (B'.filter fun v => decide (v ∈ B)) := by
    refine (List.perm_ext_iff_of_nodup (hB.filter _) (hB'.filter _)).mpr fun v => ?_
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have key : blockPar (xorAssign a a') B = blockPar (xorAssign a a') B' := by
    rw [e1, e2]; exact blockPar_perm _ hperm
  rw [← blockPar_xorAssign, ← blockPar_xorAssign] at key
  revert key
  cases blockPar a B <;> cases blockPar a' B <;> cases blockPar a B' <;> cases blockPar a' B' <;>
    decide

/-! ## Section 3: Sparse-overlap designs and the shape of width-bounded memories -/

/-- **Sparse overlaps:** distinct blocks share at most `lam` variables, and blocks are large
compared with `lam` and the width slack `s`. -/
structure SparseOverlap (P : ParityChainDesign) (lam s : Nat) : Prop where
  -- Distinct blocks overlap in at most `lam` variables.
  inter : ∀ t u, t ≤ P.L → u ≤ P.L → t ≠ u → (blk P t ∩ blk P u).card ≤ lam
  -- Blocks are large: `5 lam + s + 2 ≤ k`.
  large : 5 * lam + s + 2 ≤ P.k

section Shapes

variable {P : ParityChainDesign} {lam s : Nat} (H : SparseOverlap P lam s)
include H

/-- `|B t \ B u| + lam ≥ k` for distinct blocks. -/
theorem card_sdiff_blk {t u : Nat} (ht : t ≤ P.L) (hu : u ≤ P.L) (htu : t ≠ u) :
    P.k ≤ (blk P t \ blk P u).card + lam := by
  have h1 := Finset.card_sdiff_add_card_inter (blk P t) (blk P u)
  have h2 := H.inter t u ht hu htu
  rw [card_blk] at h1
  omega

/-- The symmetric difference of distinct blocks has at least `2k - 2 lam` elements. -/
theorem card_symmDiff_blk {t u : Nat} (ht : t ≤ P.L) (hu : u ≤ P.L) (htu : t ≠ u) :
    2 * P.k ≤ ((blk P t \ blk P u) ∪ (blk P u \ blk P t)).card + 2 * lam := by
  have h0 : ((blk P t \ blk P u) ∩ (blk P u \ blk P t)).card = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun v hv => ?_)
    simp only [Finset.mem_inter, Finset.mem_sdiff] at hv
    exact hv.1.2 hv.2.1
  have h1 := Finset.card_union_add_card_inter (blk P t \ blk P u) (blk P u \ blk P t)
  have h2 := card_sdiff_blk H ht hu htu
  have h3 := card_sdiff_blk H hu ht (Ne.symm htu)
  omega

/-- **No memory of width `≤ 2k + s + 1` contains three distinct blocks.** -/
theorem three_blocks_false {T : Finset (Fin P.n)} (hT : T.card ≤ 2 * P.k + s + 1)
    {r t u : Nat} (hr : r ≤ P.L) (ht : t ≤ P.L) (hu : u ≤ P.L) (hrt : r ≠ t) (hru : r ≠ u)
    (htu : t ≠ u) (hrT : blk P r ⊆ T) (htT : blk P t ⊆ T) (huT : blk P u ⊆ T) : False := by
  have h1 := Finset.card_union_add_card_inter (blk P r) (blk P t)
  have h2 := Finset.card_union_add_card_inter (blk P r ∪ blk P t) (blk P u)
  have h3 : ((blk P r ∪ blk P t) ∩ blk P u).card ≤
      (blk P r ∩ blk P u).card + (blk P t ∩ blk P u).card := by
    rw [Finset.union_inter_distrib_right]; exact Finset.card_union_le _ _
  have h4 : (blk P r ∪ blk P t ∪ blk P u).card ≤ T.card :=
    Finset.card_le_card (Finset.union_subset (Finset.union_subset hrT htT) huT)
  have i1 := H.inter r t hr ht hrt
  have i2 := H.inter r u hr hu hru
  have i3 := H.inter t u ht hu htu
  have hk := H.large
  rw [card_blk, card_blk] at h1
  rw [card_blk] at h2
  omega

/-- **No memory of width `≤ 2k + s + 1` determines a block and an unrelated pair parity.** -/
theorem block_pair_false {T : Finset (Fin P.n)} (hT : T.card ≤ 2 * P.k + s + 1)
    {r x y : Nat} (hr : r ≤ P.L) (hx : x ≤ P.L) (hy : y ≤ P.L) (hrx : r ≠ x) (hry : r ≠ y)
    (hxy : x ≠ y) (hrT : blk P r ⊆ T) (hxT : blk P x \ blk P y ⊆ T)
    (hyT : blk P y \ blk P x ⊆ T) : False := by
  set X := (blk P x \ blk P y) ∪ (blk P y \ blk P x) with hXdef
  have hX := card_symmDiff_blk H hx hy hxy
  rw [← hXdef] at hX
  have h1 := Finset.card_union_add_card_inter (blk P r) X
  have h2 : (blk P r ∩ X).card ≤ (blk P r ∩ blk P x).card + (blk P r ∩ blk P y).card := by
    refine Nat.le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro v hv
    simp only [hXdef, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hv ⊢
    rcases hv with ⟨hvr, ⟨hvx, _⟩ | ⟨hvy, _⟩⟩
    · exact Or.inl ⟨hvr, hvx⟩
    · exact Or.inr ⟨hvr, hvy⟩
  have h3 : (blk P r ∪ X).card ≤ T.card :=
    Finset.card_le_card (Finset.union_subset hrT (Finset.union_subset hxT hyT))
  have i1 := H.inter r x hr hx hrx
  have i2 := H.inter r y hr hy hry
  have hk := H.large
  rw [card_blk] at h1
  omega

/-- **No memory of width `≤ 2k + s + 1` determines two different pair parities.** Here the
second pair `(x, y)` has `x ∉ {t, u}`. -/
theorem two_pairs_false {T : Finset (Fin P.n)} (hT : T.card ≤ 2 * P.k + s + 1)
    {t u x y : Nat} (ht : t ≤ P.L) (hu : u ≤ P.L) (hx : x ≤ P.L) (hy : y ≤ P.L)
    (htu : t ≠ u) (hxy : x ≠ y) (hxt : x ≠ t) (hxu : x ≠ u)
    (htT : blk P t \ blk P u ⊆ T) (huT : blk P u \ blk P t ⊆ T)
    (hxT : blk P x \ blk P y ⊆ T) : False := by
  set X := (blk P t \ blk P u) ∪ (blk P u \ blk P t) with hXdef
  set Z := (blk P x \ blk P y) \ (blk P t ∪ blk P u) with hZdef
  have hX := card_symmDiff_blk H ht hu htu
  rw [← hXdef] at hX
  have hZ1 := Finset.card_sdiff_add_card_inter (blk P x \ blk P y) (blk P t ∪ blk P u)
  have hZ2 : ((blk P x \ blk P y) ∩ (blk P t ∪ blk P u)).card ≤
      (blk P x ∩ blk P t).card + (blk P x ∩ blk P u).card := by
    refine Nat.le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro v hv
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hv ⊢
    rcases hv with ⟨⟨hvx, _⟩, hvt | hvu⟩
    · exact Or.inl ⟨hvx, hvt⟩
    · exact Or.inr ⟨hvx, hvu⟩
  have hZ3 := card_sdiff_blk H hx hy hxy
  have h0 : (X ∩ Z).card = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun v hv => ?_)
    simp only [hXdef, hZdef, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hv
    rcases hv with ⟨⟨hvt, _⟩ | ⟨hvu, _⟩, _, hno⟩
    · exact hno (Or.inl hvt)
    · exact hno (Or.inr hvu)
  have h1 := Finset.card_union_add_card_inter X Z
  have h2 : (X ∪ Z).card ≤ T.card := by
    refine Finset.card_le_card (Finset.union_subset (Finset.union_subset htT huT) ?_)
    exact Finset.Subset.trans Finset.sdiff_subset hxT
  have i1 := H.inter x t hx ht hxt
  have i2 := H.inter x u hx hu hxu
  have hk := H.large
  rw [← hZdef] at hZ1
  omega

end Shapes

/-! ## Section 4: The Adversary invariant -/

/-- The chain budget `M = (L - 1) / 2`. -/
def budget (P : ParityChainDesign) : Nat := (P.L - 1) / 2

/-- `2 M ≤ L - 1`. -/
theorem two_mul_budget_le (P : ParityChainDesign) : 2 * budget P ≤ P.L - 1 := by
  unfold budget
  have := Nat.div_mul_le_self (P.L - 1) 2
  omega

/-- The value of the virtual chain variable `x t = ⊕ B t` under `a`. -/
def par (P : ParityChainDesign) (a : Assignment P.n) (t : Nat) : Bool :=
  blockPar a (P.block t)

/-- **The Adversary invariant** for memory domain `D` and values `a`: every block determined
by `D` has chain potential `≥ p`, every pair parity determined by `D` has pair potential `≥ p`,
and (if `p > 0`) no chain step is visibly falsified. -/
structure Good (P : ParityChainDesign) (p : Nat) (D : Finset (Fin P.n)) (a : Assignment P.n) :
    Prop where
  -- The potential never exceeds the budget.
  le_budget : p ≤ budget P
  -- Determined blocks are far from the ends of the chain.
  block : ∀ t, t ≤ P.L → blk P t ⊆ D → p ≤ chainPot P.L (budget P) t (par P a t)
  -- Determined pair parities are harmless.
  pair : ∀ t u, t ≤ P.L → u ≤ P.L → t ≠ u → blk P t \ blk P u ⊆ D → blk P u \ blk P t ⊆ D →
    p ≤ pairPot P.L (budget P) t u (xor (par P a t) (par P a u))
  -- No determined chain step is falsified.
  step : 0 < p → ∀ t, t < P.L → blk P t ⊆ D → blk P (t + 1) ⊆ D →
    ¬(par P a t = true ∧ par P a (t + 1) = false)

/-- The invariant is downward closed in the potential. -/
theorem Good.pred {P : ParityChainDesign} {p : Nat} {D : Finset (Fin P.n)} {a : Assignment P.n}
    (h : Good P (p + 1) D a) : Good P p D a where
  le_budget := Nat.le_of_succ_le h.le_budget
  block t ht hD := Nat.le_of_succ_le (h.block t ht hD)
  pair t u ht hu htu h1 h2 := Nat.le_of_succ_le (h.pair t u ht hu htu h1 h2)
  step _ := h.step (Nat.succ_pos p)

/-- **Forgetting preserves the invariant.** -/
theorem Good.anti {P : ParityChainDesign} {p : Nat} {D D' : Finset (Fin P.n)}
    {a a' : Assignment P.n} (h : Good P p D a) (hsub : D' ⊆ D) (ha : ∀ v ∈ D', a' v = a v) :
    Good P p D' a' := by
  have hpar : ∀ t, blk P t ⊆ D' → par P a' t = par P a t := fun t ht =>
    blockPar_congr fun v hv => ha v (ht (mem_blk.mpr hv))
  refine ⟨h.le_budget, fun t ht hD => ?_, fun t u ht hu htu h1 h2 => ?_, fun hp t ht h1 h2 => ?_⟩
  · rw [hpar t hD]; exact h.block t ht (hD.trans hsub)
  · have e : xor (par P a' t) (par P a' u) = xor (par P a t) (par P a u) :=
      pairPar_congr (P.nodup t) (P.nodup u)
        (fun v hv hv' => ha v (h1 (Finset.mem_sdiff.mpr ⟨mem_blk.mpr hv, fun h => hv' (mem_blk.mp h)⟩)))
        (fun v hv hv' => ha v (h2 (Finset.mem_sdiff.mpr ⟨mem_blk.mpr hv, fun h => hv' (mem_blk.mp h)⟩)))
    rw [e]; exact h.pair t u ht hu htu (h1.trans hsub) (h2.trans hsub)
  · rw [hpar t h1, hpar (t + 1) h2]; exact h.step hp t ht (h1.trans hsub) (h2.trans hsub)

/-- Parity of a block after updating one variable. -/
theorem par_setVar (P : ParityChainDesign) (a : Assignment P.n) (v : Fin P.n) (b : Bool)
    (t : Nat) : par P (setVar a v b) t =
      if v ∈ blk P t then xor (par P a t) (xor (a v) b) else par P a t := by
  unfold par
  by_cases hv : v ∈ blk P t
  · rw [ite_t hv]; exact blockPar_setVar_of_mem a v b (P.nodup t) (mem_blk.mp hv)
  · rw [ite_f hv]; exact blockPar_setVar_of_not_mem a b (fun h => hv (mem_blk.mpr h))

/-- The empty memory has the full budget. -/
theorem good_empty {P : ParityChainDesign} {lam s : Nat} (H : SparseOverlap P lam s)
    (a : Assignment P.n) : Good P (budget P) ∅ a := by
  have hk := H.large
  refine ⟨Nat.le_refl _, fun t _ hD => ?_, fun t u ht hu htu h1 h2 => ?_, fun _ t _ hD _ => ?_⟩
  · have := Finset.card_le_card hD; rw [card_blk, Finset.card_empty] at this; omega
  · have h3 := card_symmDiff_blk H ht hu htu
    have h4 := Finset.card_le_card (Finset.union_subset h1 h2)
    rw [Finset.card_empty] at h4
    omega
  · have := Finset.card_le_card hD; rw [card_blk, Finset.card_empty] at this; omega

/-! ## Section 5: One query costs at most one unit -/

section Query

variable {P : ParityChainDesign} {lam s : Nat} (H : SparseOverlap P lam s)
include H

/-- **Key lemma (one query).** From a memory of width `≤ 2k + s` satisfying the invariant at
`p + 1`, the Adversary can answer a query of a fresh variable so that the invariant holds at
`p`. -/
theorem good_query {p : Nat} {D : Finset (Fin P.n)} {a : Assignment P.n}
    (hG : Good P (p + 1) D a) (hD : D.card ≤ 2 * P.k + s) {v : Fin P.n} (hv : v ∉ D) :
    ∃ b, Good P p (insert v D) (setVar a v b) := by
  have hT : (insert v D).card ≤ 2 * P.k + s + 1 :=
    Nat.le_trans (Finset.card_insert_le _ _) (by omega)
  have hM := two_mul_budget_le P
  -- sets inside `insert v D` avoiding `v` are inside `D`
  have hD_of : ∀ X : Finset (Fin P.n), X ⊆ insert v D → v ∉ X → X ⊆ D := by
    intro X hX hvX w hw
    rcases Finset.mem_insert.mp (hX hw) with h | h
    · exact absurd (h ▸ hw) hvX
    · exact h
  -- pair parities whose symmetric difference avoids `v` are unchanged by the answer
  have hpairVal : ∀ b t u, (v ∉ blk P t \ blk P u) → (v ∉ blk P u \ blk P t) →
      xor (par P (setVar a v b) t) (par P (setVar a v b) u) = xor (par P a t) (par P a u) := by
    intro b t u h1 h2
    refine pairPar_congr (P.nodup t) (P.nodup u) (fun w hw hw' => ?_) (fun w hw hw' => ?_)
    · refine setVar_ne a (fun h => h1 ?_) b
      subst h; exact Finset.mem_sdiff.mpr ⟨mem_blk.mpr hw, fun h => hw' (mem_blk.mp h)⟩
    · refine setVar_ne a (fun h => h2 ?_) b
      subst h; exact Finset.mem_sdiff.mpr ⟨mem_blk.mpr hw, fun h => hw' (mem_blk.mp h)⟩
  by_cases hN : ∃ t, t ≤ P.L ∧ blk P t ⊆ insert v D ∧ v ∈ blk P t
  · obtain ⟨t, ht, htT, hvt⟩ := hN
    by_cases hN2 : ∃ u, u ≤ P.L ∧ u ≠ t ∧ blk P u ⊆ insert v D ∧ v ∈ blk P u
    · -- Case A: two blocks are completed at once; their pair parity was already known.
      obtain ⟨u, hu, hut, huT, hvu⟩ := hN2
      have htuD : blk P t \ blk P u ⊆ D :=
        hD_of _ (Finset.Subset.trans Finset.sdiff_subset htT)
          (fun h => (Finset.mem_sdiff.mp h).2 hvu)
      have hutD : blk P u \ blk P t ⊆ D :=
        hD_of _ (Finset.Subset.trans Finset.sdiff_subset huT)
          (fun h => (Finset.mem_sdiff.mp h).2 hvt)
      have hp2 := hG.pair t u ht hu (Ne.symm hut) htuD hutD
      obtain ⟨c, hc⟩ := exists_eq_pairPot P.L (budget P) t u (xor (par P a t) (par P a u))
      refine ⟨xor (xor (a v) (par P a t)) c, ?_⟩
      have hpt : par P (setVar a v (xor (xor (a v) (par P a t)) c)) t = c := by
        rw [par_setVar, ite_t hvt]
        cases a v <;> cases par P a t <;> cases c <;> rfl
      have hpu : par P (setVar a v (xor (xor (a v) (par P a t)) c)) u =
          xor c (xor (par P a t) (par P a u)) := by
        rw [par_setVar, ite_t hvu]
        cases a v <;> cases par P a t <;> cases par P a u <;> cases c <;> rfl
      rw [hc] at hp2
      have hblocks : ∀ r, r ≤ P.L → blk P r ⊆ insert v D → r = t ∨ r = u := by
        intro r hr hrT
        by_contra hne
        simp only [not_or] at hne
        exact three_blocks_false H hT hr ht hu hne.1 hne.2 (Ne.symm hut) hrT htT huT
      refine ⟨Nat.le_of_succ_le hG.le_budget, fun r hr hrT => ?_,
        fun r1 r2 hr1 hr2 hne h1 h2 => ?_, fun _ r hr h1 h2 => ?_⟩
      · rcases hblocks r hr hrT with rfl | rfl
        · rw [hpt]; exact Nat.le_of_succ_le (Nat.le_trans hp2 (Nat.min_le_left _ _))
        · rw [hpu]; exact Nat.le_of_succ_le (Nat.le_trans hp2 (Nat.min_le_right _ _))
      · have e1 : t = r1 ∨ t = r2 := by
          by_contra hn; simp only [not_or] at hn
          exact block_pair_false H hT ht hr1 hr2 hn.1 hn.2 hne htT h1 h2
        have e2 : u = r1 ∨ u = r2 := by
          by_contra hn; simp only [not_or] at hn
          exact block_pair_false H hT hu hr1 hr2 hn.1 hn.2 hne huT h1 h2
        have hval : ∀ q, p + 1 ≤ q → q = pairPot P.L (budget P) t u
            (xor (par P a t) (par P a u)) → p ≤ q := fun q hq _ => Nat.le_of_succ_le hq
        have hgoal : p + 1 ≤ pairPot P.L (budget P) t u
            (xor (par P (setVar a v (xor (xor (a v) (par P a t)) c)) t)
              (par P (setVar a v (xor (xor (a v) (par P a t)) c)) u)) := by
          rw [hpt, hpu]
          refine Nat.le_trans hp2 ?_
          have := min_le_pairPot P.L (budget P) t u c (xor c (xor (par P a t) (par P a u)))
          revert this
          cases c <;> simp
        rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl
        · exact absurd rfl hut
        · exact Nat.le_of_succ_le hgoal
        · rw [pairPot_comm, Bool.xor_comm]; exact Nat.le_of_succ_le hgoal
        · exact absurd rfl hut
      · rcases hblocks r (by omega) h1 with h | h <;>
          rcases hblocks (r + 1) (by omega) h2 with h' | h'
        · omega
        · exact absurd hvu (by
            subst h; subst h'
            intro hvu'
            exact P.consec_disjoint r v (mem_blk.mp hvt) (mem_blk.mp hvu'))
        · exact absurd hvt (by
            subst h; subst h'
            intro hvt'
            exact P.consec_disjoint r v (mem_blk.mp hvu) (mem_blk.mp hvt'))
        · omega
    · -- Case B: exactly one block `t` is completed.
      simp only [not_exists, not_and] at hN2
      have hblocks : ∀ r, r ≤ P.L → blk P r ⊆ insert v D → r ≠ t → blk P r ⊆ D ∧ v ∉ blk P r := by
        intro r hr hrT hrt
        have hvr : v ∉ blk P r := fun h => hN2 r hr hrt hrT h
        exact ⟨hD_of _ hrT hvr, hvr⟩
      -- at most one old block `u`
      have hold : (∃ u, u ≤ P.L ∧ u ≠ t ∧ blk P u ⊆ D ∧
          ∀ r, r ≤ P.L → blk P r ⊆ insert v D → r = t ∨ r = u) ∨
          (∀ r, r ≤ P.L → blk P r ⊆ insert v D → r = t) := by
        by_cases hex : ∃ u, u ≤ P.L ∧ u ≠ t ∧ blk P u ⊆ insert v D
        · obtain ⟨u, hu, hut, huT⟩ := hex
          refine Or.inl ⟨u, hu, hut, (hblocks u hu huT hut).1, fun r hr hrT => ?_⟩
          by_contra hne; simp only [not_or] at hne
          exact three_blocks_false H hT hr ht hu hne.1 hne.2 (Ne.symm hut) hrT htT huT
        · simp only [not_exists, not_and] at hex
          refine Or.inr fun r hr hrT => ?_
          by_contra hne
          exact hex r hr hne hrT
      -- the target value of `x t`
      have hchoose : ∃ c, p ≤ chainPot P.L (budget P) t c ∧
          ∀ u, u ≤ P.L → u ≠ t → blk P u ⊆ D →
            p + 1 ≤ chainPot P.L (budget P) u (par P a u) ∧
            ¬(u + 1 = t ∧ par P a u = true ∧ c = false) ∧
            ¬(t + 1 = u ∧ c = true ∧ par P a u = false) := by
        rcases hold with ⟨u, hu, hut, huD, honly⟩ | honly
        · have hpu := hG.block u hu huD
          obtain ⟨c, hc1, hc2, hc3⟩ := choice_one hM hpu hG.le_budget ht (Ne.symm hut)
          refine ⟨c, hc1, fun u' hu' hu't hu'D => ?_⟩
          have : u' = u := by
            rcases honly u' hu' (hu'D.trans (Finset.subset_insert _ _)) with h | h
            · exact absurd h hu't
            · exact h
          subst this
          exact ⟨hpu, hc2, hc3⟩
        · obtain ⟨c, hc⟩ := choice_none hM hG.le_budget ht
          refine ⟨c, hc, fun u hu hut huD => ?_⟩
          exact absurd (honly u hu (huD.trans (Finset.subset_insert _ _))) hut
      obtain ⟨c, hc1, hc2⟩ := hchoose
      refine ⟨xor (xor (a v) (par P a t)) c, ?_⟩
      set b := xor (xor (a v) (par P a t)) c with hb
      have hpt : par P (setVar a v b) t = c := by
        rw [par_setVar, ite_t hvt, hb]
        cases a v <;> cases par P a t <;> cases c <;> rfl
      have hpo : ∀ r, v ∉ blk P r → par P (setVar a v b) r = par P a r := by
        intro r hvr; rw [par_setVar, ite_f hvr]
      refine ⟨Nat.le_of_succ_le hG.le_budget, fun r hr hrT => ?_,
        fun r1 r2 hr1 hr2 hne h1 h2 => ?_, fun _ r hr h1 h2 => ?_⟩
      · by_cases hrt : r = t
        · subst hrt; rw [hpt]; exact hc1
        · obtain ⟨hrD, hvr⟩ := hblocks r hr hrT hrt
          rw [hpo r hvr]; exact Nat.le_of_succ_le (hG.block r hr hrD)
      · -- every pair in the new memory involves `t` and an old block
        have e1 : t = r1 ∨ t = r2 := by
          by_contra hn; simp only [not_or] at hn
          exact block_pair_false H hT ht hr1 hr2 hn.1 hn.2 hne htT h1 h2
        have hcover : ∀ y, y ≤ P.L → blk P y \ blk P t ⊆ insert v D → blk P y ⊆ insert v D := by
          intro y _ hy w hw
          by_cases hwt : w ∈ blk P t
          · exact htT hwt
          · exact hy (Finset.mem_sdiff.mpr ⟨hw, hwt⟩)
        rcases e1 with rfl | rfl
        · have hr2T := hcover r2 hr2 h2
          obtain ⟨hr2D, hvr2⟩ := hblocks r2 hr2 hr2T (Ne.symm hne)
          obtain ⟨hpu, -, -⟩ := hc2 r2 hr2 (Ne.symm hne) hr2D
          rw [hpt, hpo r2 hvr2]
          refine Nat.le_trans ?_ (min_le_pairPot _ _ _ _ _ _)
          exact Nat.le_min.mpr ⟨hc1, Nat.le_of_succ_le hpu⟩
        · have hr1T := hcover r1 hr1 h1
          obtain ⟨hr1D, hvr1⟩ := hblocks r1 hr1 hr1T hne
          obtain ⟨hpu, -, -⟩ := hc2 r1 hr1 hne hr1D
          rw [hpt, hpo r1 hvr1]
          refine Nat.le_trans ?_ (min_le_pairPot _ _ _ _ _ _)
          exact Nat.le_min.mpr ⟨Nat.le_of_succ_le hpu, hc1⟩
      · intro hbad
        by_cases h0 : r = t
        · subst h0
          obtain ⟨hD1, hv1⟩ := hblocks (r + 1) (by omega) h2 (by omega)
          obtain ⟨-, -, hno⟩ := hc2 (r + 1) (by omega) (by omega) hD1
          rw [hpt, hpo (r + 1) hv1] at hbad
          exact hno ⟨rfl, hbad.1, hbad.2⟩
        · by_cases h0' : r + 1 = t
          · subst h0'
            obtain ⟨hD1, hv1⟩ := hblocks r (by omega) h1 (by omega)
            obtain ⟨-, hno, -⟩ := hc2 r (by omega) (by omega) hD1
            rw [hpt, hpo r hv1] at hbad
            exact hno ⟨rfl, hbad.1, hbad.2⟩
          · obtain ⟨hD1, hv1⟩ := hblocks r (by omega) h1 h0
            obtain ⟨hD2, hv2⟩ := hblocks (r + 1) (by omega) h2 h0'
            rw [hpo r hv1, hpo (r + 1) hv2] at hbad
            exact hG.step (Nat.succ_pos p) r hr hD1 hD2 hbad
  · -- no block is completed by the query
    simp only [not_exists, not_and] at hN
    have hblk : ∀ r, r ≤ P.L → blk P r ⊆ insert v D → blk P r ⊆ D ∧ v ∉ blk P r := by
      intro r hr hrT
      have hvr : v ∉ blk P r := fun h => hN r hr hrT h
      exact ⟨hD_of _ hrT hvr, hvr⟩
    have hpo : ∀ b r, v ∉ blk P r → par P (setVar a v b) r = par P a r := by
      intro b r hvr; rw [par_setVar, ite_f hvr]
    by_cases hP : ∃ t u, t ≤ P.L ∧ u ≤ P.L ∧ t ≠ u ∧ blk P t \ blk P u ⊆ insert v D ∧
        blk P u \ blk P t ⊆ insert v D ∧ (v ∈ blk P t \ blk P u ∨ v ∈ blk P u \ blk P t)
    · -- Case C: a fresh pair parity is completed; the memory has no other facts
      obtain ⟨t, u, ht, hu, htu, h1, h2, hvx⟩ := hP
      have hnoblock : ∀ r, r ≤ P.L → ¬ blk P r ⊆ insert v D := by
        intro r hr hrT
        have e1 : r = t ∨ r = u := by
          by_contra hn; simp only [not_or] at hn
          exact block_pair_false H hT hr ht hu hn.1 hn.2 htu hrT h1 h2
        have hvr := (hblk r hr hrT).2
        rcases e1 with rfl | rfl
        · rcases hvx with h | h
          · exact hvr (Finset.mem_sdiff.mp h).1
          · have huT : blk P u ⊆ insert v D := by
              intro w hw
              by_cases hwr : w ∈ blk P r
              · exact hrT hwr
              · exact h2 (Finset.mem_sdiff.mpr ⟨hw, hwr⟩)
            exact hN u hu huT (Finset.mem_sdiff.mp h).1
        · rcases hvx with h | h
          · have htT : blk P t ⊆ insert v D := by
              intro w hw
              by_cases hwr : w ∈ blk P r
              · exact hrT hwr
              · exact h1 (Finset.mem_sdiff.mpr ⟨hw, hwr⟩)
            exact hN t ht htT (Finset.mem_sdiff.mp h).1
          · exact hvr (Finset.mem_sdiff.mp h).1
      obtain ⟨x, hx⟩ := choice_pair hM ht hu htu
      -- `v` lies in exactly one of the two blocks, so the answer flips the pair parity
      have hflip : ∀ b, xor (par P (setVar a v b) t) (par P (setVar a v b) u) =
          xor (xor (par P a t) (par P a u)) (xor (a v) b) := by
        intro b
        rw [par_setVar, par_setVar]
        rcases hvx with h | h
        · obtain ⟨hvt, hvu⟩ := Finset.mem_sdiff.mp h
          rw [ite_t hvt, ite_f hvu]
          cases par P a t <;> cases par P a u <;> cases a v <;> cases b <;> rfl
        · obtain ⟨hvu, hvt⟩ := Finset.mem_sdiff.mp h
          rw [ite_f hvt, ite_t hvu]
          cases par P a t <;> cases par P a u <;> cases a v <;> cases b <;> rfl
      refine ⟨xor (xor (a v) (xor (par P a t) (par P a u))) x, ?_⟩
      have hval : xor (par P (setVar a v (xor (xor (a v) (xor (par P a t) (par P a u))) x)) t)
          (par P (setVar a v (xor (xor (a v) (xor (par P a t) (par P a u))) x)) u) = x := by
        rw [hflip]
        cases par P a t <;> cases par P a u <;> cases a v <;> cases x <;> rfl
      refine ⟨Nat.le_of_succ_le hG.le_budget, fun r hr hrT => absurd hrT (hnoblock r hr),
        fun r1 r2 hr1 hr2 hne g1 g2 => ?_, fun _ r hr g1 _ => absurd g1 (hnoblock r (by omega))⟩
      have hle : p ≤ budget P := Nat.le_of_succ_le hG.le_budget
      by_cases hr1t : r1 ≠ t ∧ r1 ≠ u
      · exact absurd (two_pairs_false H hT ht hu hr1 hr2 htu hne hr1t.1 hr1t.2 h1 h2 g1) id
      · by_cases hr2t : r2 ≠ t ∧ r2 ≠ u
        · exact absurd (two_pairs_false H hT ht hu hr2 hr1 htu (Ne.symm hne) hr2t.1 hr2t.2 h1 h2 g2)
            id
        · simp only [not_and_or, not_not] at hr1t hr2t
          rcases hr1t with rfl | rfl <;> rcases hr2t with rfl | rfl
          · exact absurd rfl hne
          · rw [hval]; exact Nat.le_trans hle hx
          · rw [Bool.xor_comm, hval, pairPot_comm]; exact Nat.le_trans hle hx
          · exact absurd rfl hne
    · -- Case D: nothing new is determined; any answer works
      simp only [not_exists, not_and] at hP
      refine ⟨false, Nat.le_of_succ_le hG.le_budget, fun r hr hrT => ?_,
        fun r1 r2 hr1 hr2 hne g1 g2 => ?_, fun _ r hr g1 g2 => ?_⟩
      · obtain ⟨hrD, hvr⟩ := hblk r hr hrT
        rw [hpo false r hvr]; exact Nat.le_of_succ_le (hG.block r hr hrD)
      · have hn1 : v ∉ blk P r1 \ blk P r2 := fun h => hP r1 r2 hr1 hr2 hne g1 g2 (Or.inl h)
        have hn2 : v ∉ blk P r2 \ blk P r1 := fun h => hP r1 r2 hr1 hr2 hne g1 g2 (Or.inr h)
        rw [hpairVal false r1 r2 hn1 hn2]
        exact Nat.le_of_succ_le (hG.pair r1 r2 hr1 hr2 hne (hD_of _ g1 hn1) (hD_of _ g2 hn2))
      · obtain ⟨hD1, hv1⟩ := hblk r (by omega) g1
        obtain ⟨hD2, hv2⟩ := hblk (r + 1) (by omega) g2
        rw [hpo false r hv1, hpo false (r + 1) hv2]
        exact hG.step (Nat.succ_pos p) r hr hD1 hD2

end Query

/-! ## Section 6: From memories to clauses: the width–depth lower bound -/

/-- The set of variables of a clause. -/
def clauseVars {n : Nat} (c : Clause n) : Finset (Fin n) := (c.map Lit.var).toFinset

/-- Membership in `clauseVars`. -/
theorem mem_clauseVars {n : Nat} {c : Clause n} {v : Fin n} :
    v ∈ clauseVars c ↔ ∃ l ∈ c, l.var = v := by
  simp only [clauseVars, List.mem_toFinset, List.mem_map]

/-- A clause mentions at most `clauseWidth c` variables. -/
theorem card_clauseVars_le {n : Nat} (c : Clause n) : (clauseVars c).card ≤ clauseWidth c := by
  have hsub : clauseVars c ⊆ ((dedupLits c).map Lit.var).toFinset := by
    intro v hv
    obtain ⟨l, hl, rfl⟩ := mem_clauseVars.mp hv
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, mem_dedupLits.mpr hl, rfl⟩)
  refine Nat.le_trans (Finset.card_le_card hsub) ?_
  have := List.toFinset_card_le ((dedupLits c).map Lit.var)
  rw [List.length_map] at this
  exact this

/-- A clause is non-tautological if it never contains both literals of a variable. -/
def NonTaut {n : Nat} (c : Clause n) : Prop :=
  ∀ v : Fin n, ¬((⟨v, true⟩ : Lit n) ∈ c ∧ (⟨v, false⟩ : Lit n) ∈ c)

/-- Adding a fresh literal to a clause updates the read-off assignment at that variable. -/
theorem clauseAssign_cons {n : Nat} (c : Clause n) (v : Fin n) (sg : Bool)
    (hv : (⟨v, true⟩ : Lit n) ∉ c) :
    clauseAssign (⟨v, sg⟩ :: c) = setVar (clauseAssign c) v (!sg) := by
  funext u
  simp only [clauseAssign, setVar, List.mem_cons, Lit.mk.injEq]
  by_cases huv : u = v
  · subst huv
    cases sg <;> simp [hv]
  · simp [huv]

/-- On the variables of a sub-clause of a non-tautological clause, the read-off assignments
agree. -/
theorem clauseAssign_sub {n : Nat} {c c' : Clause n} (hc : NonTaut c) (hsub : ∀ l ∈ c', l ∈ c) :
    ∀ u ∈ clauseVars c', clauseAssign c' u = clauseAssign c u := by
  intro u hu
  obtain ⟨l, hl, rfl⟩ := mem_clauseVars.mp hu
  simp only [clauseAssign]
  by_cases h1 : (⟨l.var, true⟩ : Lit n) ∈ c'
  · simp [h1, hsub _ h1]
  · have hl' : l = ⟨l.var, false⟩ := by
      cases l with
      | mk lv ls => cases ls with
        | false => rfl
        | true => exact absurd hl h1
    have h2 : (⟨l.var, true⟩ : Lit n) ∉ c := fun h => hc l.var ⟨h, hl' ▸ hsub l hl⟩
    simp [h1, h2]

/-- The clause-level invariant: potential `0`, or a non-tautological clause whose falsifying
memory satisfies `Good`. -/
def ClauseGood (P : ParityChainDesign) (p : Nat) (c : Clause P.n) : Prop :=
  p = 0 ∨ (NonTaut c ∧ Good P p (clauseVars c) (clauseAssign c))

/-- Blocks inside `litsOf vs a` are determined, with the values given by `a`. -/
theorem blk_subset_clauseVars_litsOf {P : ParityChainDesign} {t : Nat} {vs : List (Fin P.n)}
    (a : Assignment P.n) (h : ∀ v ∈ P.block t, v ∈ vs) : blk P t ⊆ clauseVars (litsOf vs a) := by
  intro v hv
  exact mem_clauseVars.mpr ⟨⟨v, !a v⟩, List.mem_map.mpr ⟨v, h v (mem_blk.mp hv), rfl⟩, rfl⟩

/-- **The width-bounded Prover–Adversary potential for parity chains.** -/
def chainPotential {P : ParityChainDesign} {lam s : Nat} (H : SparseOverlap P lam s) :
    DepthPotential P.cnf (2 * P.k + s) where
  G := ClauseGood P
  leaf := by
    intro p c hc hG
    rcases hG with h | ⟨_, hG⟩
    · exact absurd h (Nat.succ_ne_zero p)
    rcases P.mem_cnf_cases hc with ⟨a, rfl, ha⟩ | ⟨t, a, ht, rfl, ha1, ha2⟩ | ⟨a, rfl, ha⟩
    · have hsub := blk_subset_clauseVars_litsOf (P := P) (t := 0) a (fun v hv => hv)
      have h1 := hG.block 0 (Nat.zero_le _) hsub
      have e : par P (clauseAssign (litsOf (P.block 0) a)) 0 = false := by
        rw [← ha]; exact blockPar_congr (clauseAssign_litsOf _ a)
      rw [e] at h1
      simp [chainPot] at h1
    · have hs1 := blk_subset_clauseVars_litsOf (P := P) (t := t)
        (vs := P.block t ++ P.block (t + 1)) a (fun v hv => List.mem_append_left _ hv)
      have hs2 := blk_subset_clauseVars_litsOf (P := P) (t := t + 1)
        (vs := P.block t ++ P.block (t + 1)) a (fun v hv => List.mem_append_right _ hv)
      have e1 : par P (clauseAssign (litsOf (P.block t ++ P.block (t + 1)) a)) t = true := by
        rw [← ha1]
        exact blockPar_congr fun v hv => clauseAssign_litsOf _ a v (List.mem_append_left _ hv)
      have e2 : par P (clauseAssign (litsOf (P.block t ++ P.block (t + 1)) a)) (t + 1) =
          false := by
        rw [← ha2]
        exact blockPar_congr fun v hv => clauseAssign_litsOf _ a v (List.mem_append_right _ hv)
      exact hG.step (Nat.succ_pos p) t ht hs1 hs2 ⟨e1, e2⟩
    · have hsub := blk_subset_clauseVars_litsOf (P := P) (t := P.L) a (fun v hv => hv)
      have h1 := hG.block P.L (Nat.le_refl _) hsub
      have e : par P (clauseAssign (litsOf (P.block P.L) a)) P.L = true := by
        rw [← ha]; exact blockPar_congr (clauseAssign_litsOf _ a)
      rw [e] at h1
      simp [chainPot] at h1
  anti := by
    intro p c c' hsub hG
    rcases hG with h | ⟨hnt, hG⟩
    · exact Or.inl h
    · refine Or.inr ⟨fun v hv => hnt v ⟨hsub _ hv.1, hsub _ hv.2⟩, hG.anti ?_ ?_⟩
      · intro u hu
        obtain ⟨l, hl, rfl⟩ := mem_clauseVars.mp hu
        exact mem_clauseVars.mpr ⟨l, hsub l hl, rfl⟩
      · exact clauseAssign_sub hnt hsub
  query := by
    intro p c v hw hpos hneg hG
    rcases hG with h | ⟨hnt, hG⟩
    · exact absurd h (Nat.succ_ne_zero p)
    have hD : (clauseVars c).card ≤ 2 * P.k + s := Nat.le_trans (card_clauseVars_le c) hw
    have hv : v ∉ clauseVars c := by
      intro h
      obtain ⟨l, hl, hlv⟩ := mem_clauseVars.mp h
      cases l with
      | mk lv ls =>
        simp only at hlv
        subst hlv
        cases ls
        · exact hneg hl
        · exact hpos hl
    obtain ⟨b, hb⟩ := good_query H hG hD hv
    have hfresh : ∀ sg : Bool, NonTaut ((⟨v, sg⟩ : Lit P.n) :: c) := by
      intro sg u hu
      simp only [List.mem_cons, Lit.mk.injEq] at hu
      rcases hu with ⟨h1 | h1, h2 | h2⟩
      · exact absurd (h1.2.trans h2.2.symm) (by decide)
      · obtain ⟨rfl, -⟩ := h1; exact hneg h2
      · obtain ⟨rfl, -⟩ := h2; exact hpos h1
      · exact hnt u ⟨h1, h2⟩
    have hgood : ∀ sg : Bool, (!sg) = b → ClauseGood P p ((⟨v, sg⟩ : Lit P.n) :: c) := by
      intro sg hsg
      refine Or.inr ⟨hfresh sg, ?_⟩
      rw [clauseAssign_cons c v sg hpos, hsg]
      refine hb.anti ?_ (fun _ _ => rfl)
      intro u hu
      obtain ⟨l, hl, rfl⟩ := mem_clauseVars.mp hu
      rcases List.mem_cons.mp hl with h | h
      · subst h; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (mem_clauseVars.mpr ⟨l, h, rfl⟩)
    cases b
    · exact Or.inl (hgood true rfl)
    · exact Or.inr (hgood false rfl)

/-- **Width–depth lower bound for parity chains over sparse-overlap designs.** Every tree-like
refutation of `P.cnf` of width `≤ 2k + s` has depth at least `(L - 1) / 2`. -/
theorem parityChain_width_depth_lb {P : ParityChainDesign} {lam s : Nat}
    (H : SparseOverlap P lam s) (t : TreeResProof P.cnf) (hw : resWidth t.tree ≤ 2 * P.k + s) :
    budget P ≤ resDepth t.tree := by
  refine (chainPotential H).refutation_depth (p := budget P) ?_ t hw
  refine Or.inr ⟨fun v hv => List.not_mem_nil hv.1, ?_⟩
  have : clauseVars ([] : Clause P.n) = ∅ := rfl
  rw [this]
  exact good_empty H _

/-- The narrow refutation and the lower bound together: `P.cnf` is refutable in width `2k`
(depth `≤ (L + 1) k`), yet every refutation of width `≤ 2k + s` has depth `≥ (L - 1) / 2`. -/
theorem parityChain_width_depth_tradeoff {P : ParityChainDesign} {lam s : Nat}
    (H : SparseOverlap P lam s) :
    CNF.Unsatisfiable P.cnf ∧ TreeRefutableWD P.cnf (2 * P.k) ((P.L + 1) * P.k) ∧
      ∀ t : TreeResProof P.cnf, resWidth t.tree ≤ 2 * P.k + s → (P.L - 1) / 2 ≤ resDepth t.tree :=
  ⟨P.cnf_unsat, P.narrow_refutation, fun t hw => parityChain_width_depth_lb H t hw⟩

end PNP.RazborovHardnessCompressionCore
