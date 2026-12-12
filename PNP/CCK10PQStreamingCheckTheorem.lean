/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CCK10DyckAndPriorityQueueStreamingTheorem

/-!
# Exact Priority Queue Epoch and Block Verification (`CCK10` §4.1)

This module formalizes the deterministic `PQ-CHECK` and `SUB-CHECK` verification characterizations
from Section 4.1 of Amit Chakrabarti, Graham Cormode, Ranganath Kondapally, and Andrew McGregor,
*"Information Cost Tradeoffs for Augmented Index and Streaming Language Recognition"*,
*FOCS 2010* (`https://doi.org/10.1109/focs.2010.44`), *SICOMP 2013*
(`https://doi.org/10.1137/100816481`), `https://arxiv.org/abs/1004.3304v1`:

1. **Exact Epoch Verification (`PQ-CHECK`, `Algorithm 1`):**
   - Defines `ValidEpochForm`, `epochsToList`, `taggedOps`, `findMinEpoch`, `pqCheckInit`,
     `pqCheckStep`, `pqCheckRun`, `lem_4_6_pq_check_f` (`Lemma 4.6`), `lem_4_7_pq_check_inv`
     (`Lemma 4.7`), and exact characterization `thm_4_8_pq_check_exact` (`Theorem 4.8`).
2. **Local Block Reordering (`SUB-CHECK`, `Algorithm 2`):**
   - Defines `LocallyConsistent` (`Definition 4.9`), `sortNatList`, `SubCheckState`, `subCheckStep`,
     `subCheckRun`, `subCheckOut`, and exact local equivalence `lem_4_10_sub_check_exact`
     (`Lemma 4.10`).
-/

set_option autoImplicit false

namespace PNP.CCK10PQStreamingCheckTheorem

open PNP.CCK10DyckAndPriorityQueueStreamingTheorem

private theorem ite_tt {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp only [eq_true h, ↓reduceIte]

private theorem ite_ff {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp only [eq_false h, ↓reduceIte]

/-! ## Section 1: `PQ-CHECK` (`Algorithm 1`) & `SUB-CHECK` (`Algorithm 2`) -/


section PQCheckAndSubCheck

/-- An epoch pair `(σ_E, σ_I)` consisting of extract keys followed by insert keys. -/
abbrev Epoch : Type :=
  List Nat × List Nat

/-- Epoch-form predicate for `PQ-CHECK`: `r ≥ 1`, first extract segment `σ_E_0 = []`, last
insert segment `σ_I_{r-1} = []`, all keys in `1..U`, and each extract segment `σ_E_i` sorted in
non-decreasing order. -/
def ValidEpochForm (U r : Nat) (epochs : Fin r → Epoch) : Prop :=
  0 < r ∧
    (∀ h0 : 0 < r, (epochs ⟨0, h0⟩).1 = []) ∧
    (∀ hpos : 0 < r, (epochs ⟨r - 1, Nat.sub_lt hpos Nat.one_pos⟩).2 = []) ∧
    (∀ i : Fin r, (epochs i).1.Pairwise (· ≤ ·)) ∧
    (∀ i : Fin r, ∀ u ∈ (epochs i).1, 1 ≤ u ∧ u ≤ U) ∧
    (∀ i : Fin r, ∀ u ∈ (epochs i).2, 1 ≤ u ∧ u ≤ U)

/-- Flattens an epoch sequence into its `List PQOp`. -/
def epochsToList {r : Nat} (epochs : Fin r → Epoch) : List PQOp :=
  (List.finRange r).flatMap fun i =>
    ((epochs i).1.map PQOp.ext) ++ ((epochs i).2.map PQOp.ins)

/-- Tagged operations preserving epoch index `i : Fin r`, operation kind (`false = ext`,
`true = ins`), and key `u : Nat`. -/
def taggedOps {r : Nat} (epochs : Fin r → Epoch) : List (Fin r × Bool × Nat) :=
  (List.finRange r).flatMap fun i =>
    ((epochs i).1.map fun u => (i, false, u)) ++ ((epochs i).2.map fun u => (i, true, u))

/-- Converts a tagged operation back into a `PQOp`. -/
def taggedToPQOp {r : Nat} : Fin r × Bool × Nat → PQOp
  | (_, false, u) => PQOp.ext u
  | (_, true, u) => PQOp.ins u

/-- Stripping epoch tags from `taggedOps epochs` recovers `epochsToList epochs`. -/
@[simp] theorem taggedOps_map_toPQOp {r : Nat} (epochs : Fin r → Epoch) :
    (taggedOps epochs).map taggedToPQOp = epochsToList epochs := by
  unfold taggedOps epochsToList
  rw [List.map_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  simp [List.map_append, List.map_map, Function.comp_def, taggedToPQOp]

/-- Earliest epoch index `k : Fin r` satisfying `f k ≤ u` (defaulting to last epoch if none). -/
def findMinEpoch {r : Nat} [NeZero r] (f : Fin r → Nat) (u : Nat) : Fin r :=
  let rec aux : List (Fin r) → Fin r
    | [] => ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩
    | k :: ks => if f k ≤ u then k else aux ks
  aux (List.finRange r)

private theorem findMinEpoch_aux_le {r : Nat} [NeZero r] (f : Fin r → Nat) (u : Nat) :
    ∀ (l : List (Fin r)), (∃ k ∈ l, f k ≤ u) → f (findMinEpoch.aux f u l) ≤ u := by
  intro l
  induction l with
  | nil => rintro ⟨_, hk, _⟩; simp at hk
  | cons k ks ih =>
    rintro ⟨k', hk', hfk'⟩
    unfold findMinEpoch.aux
    by_cases hfk : f k ≤ u
    · simp [hfk]
    · simp only [hfk, ↓reduceIte]
      rcases List.mem_cons.mp hk' with rfl | hmem
      · exact absurd hfk' hfk
      · exact ih ⟨k', hmem, hfk'⟩

private theorem findMinEpoch_aux_min {r : Nat} [NeZero r] (f : Fin r → Nat) (u : Nat) :
    ∀ (l : List (Fin r)), l.Pairwise (fun a b => a.1 < b.1) →
      (∃ k ∈ l, f k ≤ u) →
      ∀ k' ∈ l, k'.1 < (findMinEpoch.aux f u l).1 → u < f k' := by
  intro l hpw hex k' hk' hlt
  induction l with
  | nil => simp at hk'
  | cons k ks ih =>
    unfold findMinEpoch.aux at hlt
    by_cases hfk : f k ≤ u
    · simp only [hfk, ↓reduceIte] at hlt
      rcases List.mem_cons.mp hk' with rfl | hmem
      · omega
      · have hgt : k.1 < k'.1 := (List.pairwise_cons.mp hpw).1 k' hmem
        omega
    · simp only [hfk, ↓reduceIte] at hlt
      rcases List.mem_cons.mp hk' with rfl | hmem
      · exact Nat.lt_of_not_le hfk
      · rcases hex with ⟨k₀, hk₀, hfk₀⟩
        rcases List.mem_cons.mp hk₀ with rfl | hmem₀
        · exact absurd hfk₀ hfk
        · exact ih (List.pairwise_cons.mp hpw).2 ⟨k₀, hmem₀, hfk₀⟩ hmem hlt

/-- If some epoch satisfies `f k ≤ u`, then `findMinEpoch f u` satisfies `f (findMinEpoch f u) ≤ u`. -/
theorem findMinEpoch_le {r : Nat} [NeZero r] (f : Fin r → Nat) (u : Nat)
    (hex : ∃ k : Fin r, f k ≤ u) : f (findMinEpoch f u) ≤ u :=
  findMinEpoch_aux_le f u (List.finRange r)
    (let ⟨k, hk⟩ := hex; ⟨k, List.mem_finRange k, hk⟩)

/-- Every epoch strictly earlier than `findMinEpoch f u` satisfies `u < f k'`. -/
theorem findMinEpoch_min {r : Nat} [NeZero r] (f : Fin r → Nat) (u : Nat)
    (hex : ∃ k : Fin r, f k ≤ u) (k' : Fin r) (hlt : k'.1 < (findMinEpoch f u).1) :
    u < f k' := by
  have hpw : (List.finRange r).Pairwise (fun a b : Fin r => a.1 < b.1) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa [List.getElem_finRange] using hij
  exact findMinEpoch_aux_min f u (List.finRange r) hpw
    (let ⟨k, hk⟩ := hex; ⟨k, List.mem_finRange k, hk⟩) k' (List.mem_finRange k') hlt

private theorem findMinEpoch_le_witness {r : Nat} [NeZero r] (f : Fin r → Nat) (u : Nat)
    {k : Fin r} (hk : f k ≤ u) : (findMinEpoch f u).1 ≤ k.1 := by
  by_contra hlt
  exact Nat.not_le.mpr (findMinEpoch_min f u ⟨k, hk⟩ k (Nat.lt_of_not_le hlt)) hk

private theorem findMinEpoch_mono_left {r : Nat} [NeZero r] {f₁ f₂ : Fin r → Nat} (u : Nat)
    (hle : ∀ k : Fin r, f₁ k ≤ f₂ k) (hex : ∃ k : Fin r, f₂ k ≤ u) :
    (findMinEpoch f₁ u).1 ≤ (findMinEpoch f₂ u).1 :=
  findMinEpoch_le_witness f₁ u (le_trans (hle (findMinEpoch f₂ u)) (findMinEpoch_le f₂ u hex))

/-- Exact net operation count `cnt(σ, u) = #{ins(u)} - #{ext(u)}` over a `PQOp` stream `σ`. -/
def opCnt (σ : List PQOp) (u : Nat) : Int :=
  (σ.count (.ins u) : Int) - (σ.count (.ext u) : Int)

/-- Empty operation list has zero net count for every key. -/
@[simp] theorem opCnt_nil (u : Nat) : opCnt [] u = 0 := rfl

/-- Net operation count is additive under stream concatenation. -/
theorem opCnt_append (σ₁ σ₂ : List PQOp) (u : Nat) :
    opCnt (σ₁ ++ σ₂) u = opCnt σ₁ u + opCnt σ₂ u := by
  unfold opCnt
  simp only [List.count_append, Nat.cast_add]
  ring

/-- Singleton insertion contributes `+1` to its own key's net count and `0` elsewhere. -/
@[simp] theorem opCnt_singleton_ins (v u : Nat) :
    opCnt [.ins v] u = if v = u then 1 else 0 := by
  unfold opCnt
  by_cases hv : v = u <;> simp [hv]

/-- Singleton extraction contributes `-1` to its own key's net count and `0` elsewhere. -/
@[simp] theorem opCnt_singleton_ext (v u : Nat) :
    opCnt [.ext v] u = if v = u then -1 else 0 := by
  unfold opCnt
  by_cases hv : v = u <;> simp [hv]

private theorem pqRun_append_some {σ₁ σ₂ : List PQOp} {s : Option (Multiset Nat)}
    {M : Multiset Nat} (h : pqRun s (σ₁ ++ σ₂) = some M) :
    ∃ M₁ : Multiset Nat, pqRun s σ₁ = some M₁ := by
  rw [pqRun_append] at h
  cases h1 : pqRun s σ₁ with
  | none => rw [h1, pqRun_none] at h; cases h
  | some M₁ => exact ⟨M₁, rfl⟩

private theorem pqRun_pos_implies_cnt :
    ∀ (σ : List PQOp) (_ : ∀ op ∈ σ, 1 ≤ op.val) (M₀ : Multiset Nat)
      (_ : ∀ v ∈ M₀, 1 ≤ v) (M₁ : Multiset Nat),
      pqRun (some M₀) σ = some M₁ →
      ∀ u : Nat, (M₁.count u : Int) = (M₀.count u : Int) + opCnt σ u := by
  intro σ
  induction σ with
  | nil =>
    intro _ M₀ _ M₁ h u
    cases h
    simp [opCnt]
  | cons op σ ih =>
    intro hσ M₀ hM₀ M₁ h u
    have hop : 1 ≤ op.val := hσ op (List.mem_cons_self ..)
    have htail : ∀ op' ∈ σ, 1 ≤ op'.val := fun op' ho => hσ op' (List.mem_cons_of_mem _ ho)
    cases op with
    | ins v =>
      have hpos : 0 < v := Nat.lt_of_lt_of_le Nat.zero_lt_one hop
      simp only [pqRun, List.foldl_cons, pqStep, hpos, ↓reduceIte] at h
      have hrec := ih htail (v ::ₘ M₀) (fun w hw => by
        rcases Multiset.mem_cons.mp hw with rfl | hw' <;> [exact hpos; exact hM₀ w hw']) M₁ h u
      have hcnt : opCnt (PQOp.ins v :: σ) u = opCnt [.ins v] u + opCnt σ u := by
        simpa using opCnt_append [.ins v] σ u
      rw [hrec, hcnt, opCnt_singleton_ins]
      by_cases hvu : v = u
      · subst hvu; simp; ring
      · simp [Ne.symm hvu, hvu]
    | ext v =>
      simp only [pqRun, List.foldl_cons, pqStep] at h
      split_ifs at h with hcond
      · have hrec := ih htail (M₀.erase v) (fun w hw => hM₀ w (Multiset.mem_of_mem_erase hw))
          M₁ h u
        have hcnt : opCnt (PQOp.ext v :: σ) u = opCnt [.ext v] u + opCnt σ u := by
          simpa using opCnt_append [.ext v] σ u
        rw [hrec, hcnt, opCnt_singleton_ext]
        by_cases hvu : v = u
        · subst hvu
          have hc : 1 ≤ M₀.count v := Multiset.count_pos.mpr hcond.1
          simp only [Multiset.count_erase_self, ↓reduceIte]
          omega
        · simp [Multiset.count_erase_of_ne (Ne.symm hvu), hvu]
      · rw [← show pqRun none σ = List.foldl pqStep none σ from rfl, pqRun_none] at h
        cases h

private theorem pqRun_first_none {s₀ : Option (Multiset Nat)} :
    ∀ (l : List PQOp), s₀ ≠ none → pqRun s₀ l = none →
      ∃ pref op suff M, l = pref ++ op :: suff ∧ pqRun s₀ pref = some M ∧ pqStep (some M) op = none := by
  intro l
  induction l generalizing s₀ with
  | nil => intro hs h; exfalso; exact hs h
  | cons op l ih =>
    intro hs h
    cases hs0 : s₀ with
    | none => exact absurd hs0 hs
    | some M =>
      cases hst : pqStep (some M) op with
      | none => exact ⟨[], op, l, M, rfl, rfl, hst⟩
      | some M' =>
        have hnext : pqRun (some M') l = none := by
          rw [hs0] at h
          rw [pqRun, List.foldl_cons, hst] at h; exact h
        obtain ⟨p, op', sf, M'', rfl, hp, hfail⟩ := ih (by simp) hnext
        exact ⟨op :: p, op', sf, M'', rfl, by simpa [pqRun, List.foldl_cons, hs0, hst] using hp, hfail⟩

/-- Full exact state of `PQ-CHECK` (`Algorithm 1` of `CCK10`): epoch watermarks `f`,
unmatched-before-extract count matrix `X`, extract-minus-matched-insert count matrix `Y`, and
running high-water mark matrix `Z` (stored over `Fin r × Fin (U + 1)`). -/
structure PQCheckState (r U : Nat) : Type where
  -- Current epoch high-water extract mark `f[k]`.
  f : Fin r → Nat
  -- Insertion counts assigned before the first extraction in epoch `k`.
  X : Fin r → Fin (U + 1) → Int
  -- Net extraction-minus-matched-insertion counts from the first extraction onward.
  Y : Fin r → Fin (U + 1) → Int
  -- Running peak balance `Z[k, u]` tracking maximum historical `Y[k, u]`.
  Z : Fin r → Fin (U + 1) → Int

/-- Initial zeroed `PQ-CHECK` state (`Algorithm 1`, Line 2). -/
def pqCheckInit (r U : Nat) : PQCheckState r U :=
  { f := fun _ => 0
    X := fun _ _ => 0
    Y := fun _ _ => 0
    Z := fun _ _ => 0 }

/-- Single tagged-operation step of `PQ-CHECK` (`Algorithm 1`, Lines 4–14). -/
def pqCheckStep {r U : Nat} [NeZero r] (st : PQCheckState r U) :
    Fin r × Bool × Nat → PQCheckState r U
  | (i, false, u) =>
      if hu : u ≤ U then
        let ℓ := findMinEpoch st.f u
        let uFin : Fin (U + 1) := ⟨u, Nat.lt_succ_of_le hu⟩
        let yNew := st.Y ℓ uFin + 1
        let zNew := max yNew (st.Z ℓ uFin)
        { f := fun k => if k.1 < i.1 then max u (st.f k) else st.f k
          X := st.X
          Y := fun k v => if k = ℓ ∧ v = uFin then yNew else st.Y k v
          Z := fun k v => if k = ℓ ∧ v = uFin then zNew else st.Z k v }
      else st
  | (_, true, u) =>
      if hu : u ≤ U then
        let ℓ := findMinEpoch st.f u
        let uFin : Fin (U + 1) := ⟨u, Nat.lt_succ_of_le hu⟩
        { f := st.f
          X := fun k v => if k = ℓ ∧ v = uFin ∧ st.f ℓ < u then st.X k v + 1 else st.X k v
          Y := fun k v => if k = ℓ ∧ v = uFin ∧ st.f ℓ = u then st.Y k v - 1 else st.Y k v
          Z := st.Z }
      else st

/-- Runs `PQ-CHECK` across a list of tagged operations. -/
def pqCheckRun {r U : Nat} [NeZero r] (st : PQCheckState r U)
    (ops : List (Fin r × Bool × Nat)) : PQCheckState r U :=
  ops.foldl pqCheckStep st

/-- Folding zero tagged operations leaves `PQCheckState` unchanged. -/
@[simp] theorem pqCheckRun_nil {r U : Nat} [NeZero r] (st : PQCheckState r U) :
    pqCheckRun st [] = st := rfl

/-- `pqCheckRun` is compositional over tagged operation concatenation. -/
theorem pqCheckRun_append {r U : Nat} [NeZero r] (st : PQCheckState r U)
    (ops₁ ops₂ : List (Fin r × Bool × Nat)) :
    pqCheckRun st (ops₁ ++ ops₂) = pqCheckRun (pqCheckRun st ops₁) ops₂ :=
  List.foldl_append

/-- Final acceptance test of `PQ-CHECK` (`Algorithm 1`, Line 16: `X = Z ∧ X = Y`). -/
def pqCheckAccepts {r U : Nat} (st : PQCheckState r U) : Bool :=
  (List.finRange r).all fun k =>
    (List.finRange (U + 1)).all fun u =>
      decide (st.X k u = st.Z k u ∧ st.X k u = st.Y k u)

/-- Characterization of `pqCheckAccepts = true` as entrywise `X = Z ∧ X = Y`. -/
theorem pqCheckAccepts_iff {r U : Nat} (st : PQCheckState r U) :
    pqCheckAccepts st = true ↔
      (∀ (k : Fin r) (u : Fin (U + 1)), st.X k u = st.Z k u ∧ st.X k u = st.Y k u) := by
  unfold pqCheckAccepts
  simp [List.all_eq_true]

/-- Single-step helper for `prefixMaxExt`. -/
def prefixMaxExtStep {r : Nat} (k : Fin r) (acc : Nat) : Fin r × Bool × Nat → Nat
  | (i, false, u) => if k.1 < i.1 then max u acc else acc
  | (_, true, _) => acc

/-- Maximum extracted key `f_t(k) := max{u : ext(u) after epoch k in prefix ops}` (`CCK10` §4.1). -/
def prefixMaxExt {r : Nat} (ops : List (Fin r × Bool × Nat)) (k : Fin r) : Nat :=
  ops.foldl (prefixMaxExtStep k) 0

private theorem prefixMaxExtStep_eq_max {r : Nat} (k : Fin r) (a : Nat) (op : Fin r × Bool × Nat) :
    prefixMaxExtStep k a op = max (prefixMaxExtStep k 0 op) a := by
  rcases op with ⟨i, b, u⟩
  cases b
  · dsimp [prefixMaxExtStep]; split_ifs <;> simp [max_comm]
  · exact (Nat.zero_max a).symm

private theorem foldl_prefixMaxExtStep {r : Nat} (k : Fin r) (ops : List (Fin r × Bool × Nat))
    (a : Nat) : ops.foldl (prefixMaxExtStep k) a = max a (prefixMaxExt ops k) := by
  induction ops generalizing a with
  | nil => simp [prefixMaxExt]
  | cons op ops ih =>
    simp only [prefixMaxExt, List.foldl_cons]
    rw [ih (prefixMaxExtStep k a op), ih (prefixMaxExtStep k 0 op), prefixMaxExtStep_eq_max]
    simp [max_comm, max_left_comm]

/-- **`CCK10 Lemma 4.6` (`lem_4_6_pq_check_f`):** For any prefix of tagged operations with keys
`≤ U`, `Algorithm 1` computes `f[k] = f_t(k)` and `f[k]` is monotonically non-decreasing along
further suffixes. -/
theorem lem_4_6_pq_check_f {r U : Nat} [NeZero r]
    (ops₁ ops₂ : List (Fin r × Bool × Nat)) (st₀ : PQCheckState r U)
    (hU : ∀ op ∈ ops₁, op.2.2 ≤ U) (hU₂ : ∀ op ∈ ops₂, op.2.2 ≤ U) :
    (∀ k : Fin r, (pqCheckRun st₀ ops₁).f k = max (st₀.f k) (prefixMaxExt ops₁ k)) ∧
      (∀ k : Fin r, (pqCheckRun st₀ ops₁).f k ≤ (pqCheckRun st₀ (ops₁ ++ ops₂)).f k) := by
  have hf : ∀ (l : List (Fin r × Bool × Nat)) (s0 : PQCheckState r U)
      (hl : ∀ op ∈ l, op.2.2 ≤ U) (k : Fin r),
      (l.foldl pqCheckStep s0).f k = l.foldl (prefixMaxExtStep k) (s0.f k) := by
    intro l
    induction l with
    | nil => intro _ _ _; rfl
    | cons op l ih =>
      intro s0 hl k
      have hop : op.2.2 ≤ U := hl op (List.mem_cons_self ..)
      have htl : ∀ op' ∈ l, op'.2.2 ≤ U := fun op' ho => hl op' (List.mem_cons_of_mem _ ho)
      rw [List.foldl_cons, List.foldl_cons, ih (pqCheckStep s0 op) htl k]
      congr 1
      rcases op with ⟨i, b, u⟩
      cases b <;> simp [pqCheckStep, hop, prefixMaxExtStep]
  have h1 : ∀ k : Fin r, (pqCheckRun st₀ ops₁).f k = max (st₀.f k) (prefixMaxExt ops₁ k) := fun k => by
    unfold pqCheckRun; rw [hf ops₁ st₀ hU k, foldl_prefixMaxExtStep]
  refine ⟨h1, fun k => ?_⟩
  rw [pqCheckRun_append]; unfold pqCheckRun; rw [hf ops₂ _ hU₂ k, foldl_prefixMaxExtStep]
  exact le_max_left _ _

private theorem list_split_append {α : Type} {a b c d : List α} {x : α}
    (hab : a ++ b = c ++ x :: d) :
    (∃ r, a = c ++ x :: r) ∨ (∃ p', c = a ++ p' ∧ b = p' ++ x :: d) := by
  induction a generalizing c with
  | nil => exact Or.inr ⟨c, rfl, hab⟩
  | cons y a ih =>
    cases c with
    | nil =>
      injection hab with hy hs
      subst hy
      exact Or.inl ⟨a, rfl⟩
    | cons z c =>
      injection hab with hy hs
      subst hy
      rcases ih hs with ⟨r, rfl⟩ | ⟨p', rfl, rfl⟩
      · exact Or.inl ⟨r, rfl⟩
      · exact Or.inr ⟨p', by simp⟩

private theorem taggedOps_split_props {U r : Nat} (epochs : Fin r → Epoch)
    (hform : ValidEpochForm U r epochs) {pref₁ : List (Fin r × Bool × Nat)}
    {i : Fin r} {isIns : Bool} {u : Nat} {suff₁ : List (Fin r × Bool × Nat)}
    (hsplit : taggedOps epochs = pref₁ ++ (i, isIns, u) :: suff₁) :
    (∀ op ∈ pref₁, op.1.1 ≤ i.1) ∧
    (isIns = false → 0 < i.1 ∧ (∀ v, (i, false, v) ∈ pref₁ → v ≤ u) ∧
      (∀ op ∈ pref₁, op.2.1 = true → op.1.1 < i.1)) := by
  have haux : ∀ (l : List (Fin r)) (p₁ s₁ : List (Fin r × Bool × Nat)),
      l.Pairwise (fun a b : Fin r => a.1 < b.1) →
      (l.flatMap fun k => ((epochs k).1.map fun x => (k, false, x)) ++
        ((epochs k).2.map fun x => (k, true, x))) = p₁ ++ (i, isIns, u) :: s₁ →
      (∀ op ∈ p₁, op.1.1 ≤ i.1) ∧
      (isIns = false → (∀ v, (i, false, v) ∈ p₁ → v ≤ u) ∧
        (∀ op ∈ p₁, op.2.1 = true → op.1.1 < i.1)) := by
    intro l
    induction l with
    | nil => intro p₁ _ _ h; cases p₁ <;> simp at h
    | cons k ks ih =>
      intro p₁ s₁ hpw h
      rw [List.flatMap_cons] at h
      let b₁ := (epochs k).1.map fun x => (k, false, x)
      let b₂ := (epochs k).2.map fun x => (k, true, x)
      have hfst : ∀ z ∈ b₁ ++ b₂, z.1 = k := by
        intro z hz; simp only [b₁, b₂, List.mem_append, List.mem_map] at hz
        rcases hz with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
      rcases list_split_append h with ⟨r, hr⟩ | ⟨p', hp', htail⟩
      · have hik : i = k := hfst (i, isIns, u) (by rw [hr]; simp)
        subst hik
        refine ⟨fun op ho => by
          have ho_b : op ∈ b₁ ++ b₂ := by rw [hr]; exact List.mem_append_left _ ho
          rw [hfst op ho_b], fun his0 => ?_⟩
        subst his0
        have hfalse_split : ∃ r₁, b₁ = p₁ ++ (i, false, u) :: r₁ := by
          rcases list_split_append hr with ⟨r₁, hr₁⟩ | ⟨p₂, _, hb2_eq⟩
          · exact ⟨r₁, hr₁⟩
          · exfalso
            have hu_b2 : (i, false, u) ∈ b₂ := by dsimp [b₂]; rw [hb2_eq]; simp
            simp only [b₂, List.mem_map] at hu_b2
            rcases hu_b2 with ⟨_, _, he⟩; cases congrArg (fun z => z.2.1) he
        rcases hfalse_split with ⟨r₁, hr₁⟩
        have hpair : b₁.Pairwise (fun a b => a.2.2 ≤ b.2.2) := by
          rw [List.pairwise_map]; exact (hform.2.2.2.1 i).imp fun hle => hle
        rw [hr₁, List.pairwise_append] at hpair
        refine ⟨fun v hv => hpair.2.2 (i, false, v) hv (i, false, u) (List.mem_cons_self ..),
          fun op hop htrue => ?_⟩
        have hop_b1 : op ∈ b₁ := by rw [hr₁]; exact List.mem_append_left _ hop
        simp only [b₁, List.mem_map] at hop_b1
        rcases hop_b1 with ⟨_, _, rfl⟩; simp at htrue
      · have hi_in_ks : ∃ m ∈ ks, (i, isIns, u) ∈
            (((epochs m).1.map fun x => (m, false, x)) ++
              ((epochs m).2.map fun x => (m, true, x))) := by
          have : (i, isIns, u) ∈ p' ++ (i, isIns, u) :: s₁ := by simp
          rwa [← htail, List.mem_flatMap] at this
        rcases hi_in_ks with ⟨m, hm, him⟩
        have him_eq : i = m := by
          simp only [List.mem_append, List.mem_map] at him
          rcases him with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> exact (congrArg Prod.fst h1).symm
        subst him_eq
        have hlt_ki : k.1 < i.1 := (List.pairwise_cons.mp hpw).1 i hm
        obtain ⟨hrec1, hrec2⟩ := ih p' s₁ (List.pairwise_cons.mp hpw).2 htail
        refine ⟨fun op hop => ?_, fun his0 => ⟨fun v hv => ?_, fun op hop htrue => ?_⟩⟩
        · rw [hp', List.mem_append] at hop
          rcases hop with hob | hop'
          · rw [hfst _ hob]; omega
          · exact hrec1 op hop'
        · rw [hp', List.mem_append] at hv
          rcases hv with hvb | hvp'
          · exact absurd (hfst _ hvb) (Fin.ne_of_gt hlt_ki)
          · exact (hrec2 his0).1 v hvp'
        · rw [hp', List.mem_append] at hop
          rcases hop with hob | hop'
          · rw [hfst _ hob]; exact hlt_ki
          · exact (hrec2 his0).2 op hop' htrue
  have hpw : (List.finRange r).Pairwise (fun a b : Fin r => a.1 < b.1) := by
    rw [List.pairwise_iff_getElem]; intro a b _ _ hab; simpa [List.getElem_finRange] using hab
  obtain ⟨h1, h2⟩ := haux (List.finRange r) pref₁ suff₁ hpw hsplit
  refine ⟨h1, fun his0 => ?_⟩
  subst his0
  have hi0 : 0 < i.1 := by
    by_contra h0
    have hi_mk : i = ⟨0, hform.1⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0)
    have hmem : (i, false, u) ∈ taggedOps epochs := by rw [hsplit]; simp
    unfold taggedOps at hmem; rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨k, _, hk⟩
    simp only [List.mem_append, List.mem_map] at hk
    rcases hk with ⟨v, hv, hveq⟩ | ⟨_, _, hveq⟩
    · have hki : k = i := congrArg Prod.fst hveq; subst hki
      rw [hi_mk, hform.2.1 hform.1] at hv; simp at hv
    · cases congrArg (fun z => z.2.1) hveq
  exact ⟨hi0, (h2 rfl).1, (h2 rfl).2⟩

private theorem taggedOps_epoch_order {U r : Nat} (epochs : Fin r → Epoch)
    (hform : ValidEpochForm U r epochs) {pref₁ : List (Fin r × Bool × Nat)}
    {i : Fin r} {isIns : Bool} {u : Nat} {suff₁ : List (Fin r × Bool × Nat)}
    (hsplit : taggedOps epochs = pref₁ ++ (i, isIns, u) :: suff₁) :
    ∀ op ∈ pref₁, op.1.1 ≤ i.1 :=
  (taggedOps_split_props epochs hform hsplit).1

private theorem taggedOps_ext_le {U r : Nat} (epochs : Fin r → Epoch)
    (hform : ValidEpochForm U r epochs) {pref₁ : List (Fin r × Bool × Nat)}
    {i : Fin r} {u : Nat} {suff₁ : List (Fin r × Bool × Nat)}
    (hsplit : taggedOps epochs = pref₁ ++ (i, false, u) :: suff₁) :
    0 < i.1 ∧ (∀ v, (i, false, v) ∈ pref₁ → v ≤ u) ∧
      (∀ op ∈ pref₁, op.2.1 = true → op.1.1 < i.1) :=
  (taggedOps_split_props epochs hform hsplit).2 rfl

/-- All tagged operations in `taggedOps epochs` carry keys in `1..U` under `ValidEpochForm`. -/
theorem taggedOps_all_keys {U r : Nat} (epochs : Fin r → Epoch)
    (hform : ValidEpochForm U r epochs) :
    ∀ op ∈ taggedOps epochs, 1 ≤ op.2.2 ∧ op.2.2 ≤ U := by
  intro op hop
  unfold taggedOps at hop; rw [List.mem_flatMap] at hop
  rcases hop with ⟨i, _, hi⟩
  simp only [List.mem_append, List.mem_map] at hi
  rcases hi with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · exact hform.2.2.2.2.1 i u hu
  · exact hform.2.2.2.2.2 i u hu

private theorem taggedOps_last_f_zero {r U : Nat} [NeZero r] (pref : List (Fin r × Bool × Nat))
    (i : Fin r) (hU : ∀ op ∈ pref, op.2.2 ≤ U) (hsub : ∀ op ∈ pref, op.1.1 ≤ i.1) :
    (pqCheckRun (pqCheckInit r U) pref).f i = 0 := by
  have hfold : ∀ l : List (Fin r × Bool × Nat),
      (∀ op ∈ l, op.1.1 ≤ i.1) → l.foldl (prefixMaxExtStep i) 0 = 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons op l ih =>
      intro hl; rw [List.foldl_cons]
      have hstep : prefixMaxExtStep i 0 op = 0 := by
        rcases op with ⟨k', b', v⟩
        cases b'
        · have hle := hl (k', false, v) (List.mem_cons_self ..)
          dsimp only at hle; dsimp [prefixMaxExtStep]
          exact ite_ff (Nat.not_lt.mpr hle)
        · rfl
      rw [hstep]; exact ih fun op' ho' => hl op' (List.mem_cons_of_mem _ ho')
  have hf := (lem_4_6_pq_check_f pref [] (pqCheckInit r U) hU (fun _ h => by simp at h)).1 i
  simpa [pqCheckInit, prefixMaxExt, hfold pref hsub] using hf

/-- Every tagged extract `(i, false, u)` has `findMinEpoch st.f u < i` and a witness `≤ u`. -/
theorem taggedOps_ext_findMin_lt {U r : Nat} [NeZero r] (epochs : Fin r → Epoch)
    (hform : ValidEpochForm U r epochs) {pref₁ : List (Fin r × Bool × Nat)}
    {i : Fin r} {u : Nat} {suff₁ : List (Fin r × Bool × Nat)}
    (hsplit : taggedOps epochs = pref₁ ++ (i, false, u) :: suff₁)
    (hU : ∀ op ∈ pref₁, op.2.2 ≤ U) :
    let st := pqCheckRun (pqCheckInit r U) pref₁
    (findMinEpoch st.f u).1 < i.1 ∧ (∃ k : Fin r, st.f k ≤ u) := by
  obtain ⟨hi_pos, hle_u, _⟩ := taggedOps_ext_le epochs hform hsplit
  have hord := taggedOps_epoch_order epochs hform hsplit
  let im1 : Fin r := ⟨i.1 - 1, by omega⟩
  have hzero : prefixMaxExt pref₁ im1 ≤ u := by
    have hfold : ∀ (l : List (Fin r × Bool × Nat)) (acc : Nat),
        acc ≤ u → (∀ op ∈ l, op.1.1 ≤ i.1) → (∀ v, (i, false, v) ∈ l → v ≤ u) →
        l.foldl (prefixMaxExtStep im1) acc ≤ u := by
      intro l
      induction l with
      | nil => intro acc hacc _ _; exact hacc
      | cons op l ih =>
        intro acc hacc hord_l hvu_l; apply ih
        · rcases op with ⟨k', b, v⟩
          cases b <;> dsimp [prefixMaxExtStep]
          · split_ifs with hlt
            · have hle := hord_l (k', false, v) (List.mem_cons_self ..)
              dsimp only [im1] at hle hlt
              have hk_eq : k' = i := Fin.ext (by omega)
              subst hk_eq; exact max_le (hvu_l v (by simp)) hacc
            · exact hacc
          · exact hacc
        · exact fun op' ho' => hord_l op' (List.mem_cons_of_mem _ ho')
        · exact fun v hv => hvu_l v (List.mem_cons_of_mem _ hv)
    exact hfold pref₁ 0 (Nat.zero_le u) hord hle_u
  have hfim1 : (pqCheckRun (pqCheckInit r U) pref₁).f im1 ≤ u := by
    have hf := (lem_4_6_pq_check_f pref₁ [] (pqCheckInit r U) hU (fun _ h => by simp at h)).1 im1
    simpa [pqCheckInit] using hf.trans_le hzero
  exact ⟨Nat.lt_of_le_of_lt (findMinEpoch_le_witness _ u hfim1) (by dsimp [im1]; omega), ⟨im1, hfim1⟩⟩

private theorem taggedOps_elem_findMin_le {U r : Nat} [NeZero r] (epochs : Fin r → Epoch)
    (hform : ValidEpochForm U r epochs) {pref₁ : List (Fin r × Bool × Nat)}
    {i : Fin r} {b : Bool} {u : Nat} {suff₁ : List (Fin r × Bool × Nat)}
    (hsplit : taggedOps epochs = pref₁ ++ (i, b, u) :: suff₁)
    (hU : ∀ op ∈ pref₁, op.2.2 ≤ U) :
    let st := pqCheckRun (pqCheckInit r U) pref₁
    st.f i = 0 ∧ (findMinEpoch st.f u).1 ≤ i.1 ∧ (∃ k : Fin r, st.f k ≤ u) := by
  have hfi := taggedOps_last_f_zero pref₁ i hU (taggedOps_epoch_order epochs hform hsplit)
  have hle : (pqCheckRun (pqCheckInit r U) pref₁).f i ≤ u := by rw [hfi]; omega
  exact ⟨hfi, findMinEpoch_le_witness _ u hle, ⟨i, hle⟩⟩

private theorem pqCheckRun_col0 {r U : Nat} [NeZero r]
    (l : List (Fin r × Bool × Nat)) (hl : ∀ op ∈ l, 1 ≤ op.2.2 ∧ op.2.2 ≤ U) (k : Fin r) :
    (pqCheckRun (pqCheckInit r U) l).X k 0 = 0 ∧
    (pqCheckRun (pqCheckInit r U) l).Y k 0 = 0 ∧
    (pqCheckRun (pqCheckInit r U) l).Z k 0 = 0 := by
  induction l using List.reverseRecOn with
  | nil => simp [pqCheckInit]
  | append_singleton l₀ op ih =>
    have ih₀ := ih (fun o ho => hl o (List.mem_append_left _ ho))
    rcases op with ⟨i, isIns, v⟩
    have hv := hl (i, isIns, v) (by simp)
    have hv1 : 1 ≤ v := hv.1
    have hvU : v ≤ U := hv.2
    have h0ne : (0 : Fin (U + 1)) ≠ ⟨v, Nat.lt_succ_of_le hvU⟩ := fun h => by
      have : (0 : Nat) = v := congrArg Fin.val h; omega
    have hrun1 : ∀ (st : PQCheckState r U) (op' : Fin r × Bool × Nat),
        pqCheckRun st [op'] = pqCheckStep st op' := fun _ _ => rfl
    rw [pqCheckRun_append, hrun1]
    cases isIns <;> simp [pqCheckStep, hvU, h0ne, ih₀.1, ih₀.2.1, ih₀.2.2]

/-- The sentinel final epoch `r - 1` always keeps `f (r - 1) = 0` along any prefix. -/
theorem pqCheckRun_prefix_has_zero {r U : Nat} [NeZero r] (pref : List (Fin r × Bool × Nat))
    (hU : ∀ op ∈ pref, op.2.2 ≤ U) :
    (pqCheckRun (pqCheckInit r U) pref).f ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩ = 0 :=
  taggedOps_last_f_zero pref _ hU fun op _ => Nat.le_pred_of_lt op.1.isLt

/-- **`CCK10 Lemma 4.7` (`lem_4_7_pq_check_inv`):** Along any valid `PQ` prefix of an epoch-form
stream, `Algorithm 1` maintains `X[k, u] - Y[k, u] = cnt(pref, u)` at `k = b(t, u)`,
`X[k, u] = Y[k, u]` for all earlier `k < b(t, u)`, `X = Y = Z = 0` for `k > b(t, u)`, and
`0 ≤ X`, `Y ≤ Z ≤ X` everywhere. -/
theorem lem_4_7_pq_check_inv {U r : Nat} [NeZero r] (epochs : Fin r → Epoch)
    (hform : ValidEpochForm U r epochs) (pref suff : List (Fin r × Bool × Nat))
    (hsplit : taggedOps epochs = pref ++ suff)
    (hvalid : ∃ M : Multiset Nat, pqRun (some 0) (pref.map taggedToPQOp) = some M) :
    let st := pqCheckRun (pqCheckInit r U) pref
    (∀ u : Nat, 1 ≤ u → ∀ hu : u ≤ U,
      let b := findMinEpoch st.f u
      let uFin : Fin (U + 1) := ⟨u, Nat.lt_succ_of_le hu⟩
      st.X b uFin - st.Y b uFin = opCnt (pref.map taggedToPQOp) u ∧
      (∀ k : Fin r, k.1 < b.1 → st.X k uFin = st.Y k uFin) ∧
      (∀ k : Fin r, b.1 < k.1 → st.X k uFin = 0 ∧ st.Y k uFin = 0 ∧ st.Z k uFin = 0)) ∧
    (∀ (k : Fin r) (u : Fin (U + 1)), 0 ≤ st.X k u ∧ st.Y k u ≤ st.Z k u ∧ st.Z k u ≤ st.X k u) := by
  induction pref using List.reverseRecOn generalizing suff with
  | nil =>
    intro st
    refine ⟨fun u _ hu => ?_, fun k u => ?_⟩
    · simp [st, pqCheckInit, opCnt]
    · simp [st, pqCheckInit]
  | append_singleton pref₀ op ih =>
    have hsplit₀ : taggedOps epochs = pref₀ ++ (op :: suff) := by
      simpa [List.append_assoc] using hsplit
    have hmap_app : ((pref₀ ++ [op]).map taggedToPQOp) =
        pref₀.map taggedToPQOp ++ [taggedToPQOp op] := by simp
    rcases hvalid with ⟨M₁, hM₁⟩
    rw [hmap_app] at hM₁
    obtain ⟨M₀, hM₀⟩ := pqRun_append_some hM₁
    obtain ⟨ih_inv, ih_ord⟩ := ih (op :: suff) hsplit₀ ⟨M₀, hM₀⟩
    have hkeys_all := taggedOps_all_keys epochs hform
    have hpref₀_keys : ∀ o ∈ pref₀, 1 ≤ o.2.2 ∧ o.2.2 ≤ U := fun o ho =>
      hkeys_all o (by rw [hsplit₀]; exact List.mem_append_left _ ho)
    have hpref_keys : ∀ o ∈ pref₀ ++ [op], 1 ≤ o.2.2 ∧ o.2.2 ≤ U := fun o ho =>
      hkeys_all o (by rw [hsplit]; exact List.mem_append_left _ ho)
    have hM₀_pos : ∀ w ∈ M₀, 1 ≤ w := pqRun_pos_invariant _ (fun q hq => by
      simp only [List.mem_map] at hq; rcases hq with ⟨o, ho, rfl⟩
      rcases o with ⟨_, b, w⟩; cases b <;> exact (hpref₀_keys _ ho).1) 0 (fun _ hm => by simp at hm) M₀ hM₀
    have hcnt_M₀ : ∀ w, (M₀.count w : Int) = opCnt (pref₀.map taggedToPQOp) w := fun w => by
      have hc := pqRun_pos_implies_cnt (pref₀.map taggedToPQOp) (fun q hq => by
        simp only [List.mem_map] at hq; rcases hq with ⟨o, ho, rfl⟩
        rcases o with ⟨_, b, y⟩; cases b <;> exact (hpref₀_keys _ ho).1) 0
        (fun _ hm => by simp at hm) M₀ hM₀ w
      simpa using hc
    rcases op with ⟨i, isIns, v⟩
    have hv1U : 1 ≤ v ∧ v ≤ U := hkeys_all (i, isIns, v) (by rw [hsplit]; simp)
    let st₀ := pqCheckRun (pqCheckInit r U) pref₀
    have hst₁ : pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, isIns, v)]) =
        pqCheckStep st₀ (i, isIns, v) := by
      rw [pqCheckRun_append]; rfl
    have hlast₀ := pqCheckRun_prefix_has_zero pref₀ (fun o ho => (hpref₀_keys o ho).2)
    have hlast₁ := pqCheckRun_prefix_has_zero (pref₀ ++ [(i, isIns, v)])
      (fun o ho => (hpref_keys o ho).2)
    let kLast : Fin r := ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩
    cases isIns with
    | true =>
      -- Insert `v`: `f` stays unchanged so `b` is unchanged.
      have hf_eq : (pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, true, v)])).f = st₀.f := by
        rw [hst₁]; simp [pqCheckStep, hv1U.2]
      refine ⟨fun u hu1 huU => ?_, fun k uFin => ?_⟩
      · obtain ⟨ih_b, ih_lt, ih_gt⟩ := ih_inv u hu1 huU
        by_cases hvu : v = u
        · subst hvu
          let b := findMinEpoch st₀.f v
          have hb1 : findMinEpoch (pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, true, v)])).f v = b := by
            rw [hf_eq]
          have hex_v : ∃ k : Fin r, st₀.f k ≤ v := ⟨kLast, by rw [hlast₀]; omega⟩
          have hfv : st₀.f b ≤ v := findMinEpoch_le st₀.f v hex_v
          have hcnt_step : opCnt ((pref₀ ++ [(i, true, v)]).map taggedToPQOp) v =
              opCnt (pref₀.map taggedToPQOp) v + 1 := by
            rw [hmap_app, opCnt_append, taggedToPQOp, opCnt_singleton_ins, ite_tt rfl]
          rw [hb1]
          refine ⟨?_, ?_, ?_⟩
          · rw [hst₁]
            dsimp only [b, st₀]
            simp only [pqCheckStep, hv1U.2, ↓reduceDIte]
            dsimp only [b, st₀] at hfv
            rcases Nat.lt_or_eq_of_le hfv with hlt | heq
            · have hne : ¬ (pqCheckRun (pqCheckInit r U) pref₀).f
                  (findMinEpoch (pqCheckRun (pqCheckInit r U) pref₀).f v) = v := Nat.ne_of_lt hlt
              rw [ite_tt ⟨trivial, trivial, hlt⟩, ite_ff (fun h => hne h.2.2)]
              rw [hcnt_step, ← ih_b]; ring
            · have hnlt : ¬ (pqCheckRun (pqCheckInit r U) pref₀).f
                  (findMinEpoch (pqCheckRun (pqCheckInit r U) pref₀).f v) < v := by omega
              rw [ite_ff (fun h => hnlt h.2.2), ite_tt ⟨trivial, trivial, heq⟩]
              rw [hcnt_step, ← ih_b]; ring
          · intro k hk
            have hne : k ≠ findMinEpoch st₀.f v := Fin.ne_of_lt hk
            rw [hst₁]
            simp only [pqCheckStep, hv1U.2, ↓reduceDIte]
            rw [ite_ff (fun h => hne h.1), ite_ff (fun h => hne h.1)]
            exact ih_lt k hk
          · intro k hk
            have hne : k ≠ findMinEpoch st₀.f v := Fin.ne_of_gt hk
            rw [hst₁]
            simp only [pqCheckStep, hv1U.2, ↓reduceDIte]
            rw [ite_ff (fun h => hne h.1), ite_ff (fun h => hne h.1)]
            exact ih_gt k hk
        · have hne_fin : (⟨u, Nat.lt_succ_of_le huU⟩ : Fin (U + 1)) ≠
              ⟨v, Nat.lt_succ_of_le hv1U.2⟩ := fun h => hvu (congrArg Fin.val h).symm
          have hcnt_step : opCnt ((pref₀ ++ [(i, true, v)]).map taggedToPQOp) u =
              opCnt (pref₀.map taggedToPQOp) u := by
            rw [hmap_app, opCnt_append, taggedToPQOp, opCnt_singleton_ins, ite_ff hvu, add_zero]
          rw [hf_eq, hcnt_step, hst₁]
          simpa [pqCheckStep, hv1U.2, hne_fin] using ⟨ih_b, ih_lt, ih_gt⟩
      · obtain ⟨hx0, hyz0, hzx0⟩ :
            0 ≤ st₀.X k uFin ∧ st₀.Y k uFin ≤ st₀.Z k uFin ∧ st₀.Z k uFin ≤ st₀.X k uFin :=
          ih_ord k uFin
        rw [hst₁]
        simp only [pqCheckStep, hv1U.2, ↓reduceDIte]
        split_ifs <;> omega
    | false =>
      -- Extract `v`: `pqStep (some M₀) (.ext v) = some M₁` succeeds!
      have hex_ext : pqStep (some M₀) (.ext v) = some M₁ := by
        simpa [pqRun, List.foldl_cons, List.foldl_nil, hM₀, taggedToPQOp] using
          (by rw [pqRun_append, hM₀] at hM₁; exact hM₁)
      have hv_M0 : v ∈ M₀ ∧ ∀ w ∈ M₀, v ≤ w := by
        simp only [pqStep] at hex_ext
        split_ifs at hex_ext with hc
        exact hc
      obtain ⟨hℓ_lt, hex_v⟩ := taggedOps_ext_findMin_lt epochs hform hsplit₀
        (fun o ho => (hpref₀_keys o ho).2)
      let ℓ := findMinEpoch st₀.f v
      have hfv_le : st₀.f ℓ ≤ v := findMinEpoch_le st₀.f v hex_v
      have hcnt_v : 1 ≤ opCnt (pref₀.map taggedToPQOp) v := by
        rw [← hcnt_M₀ v]; exact_mod_cast Multiset.count_pos.mpr hv_M0.1
      have hinv_v := ih_inv v hv1U.1 hv1U.2
      refine ⟨fun u hu1 huU => ?_, fun k uFin => ?_⟩
      · obtain ⟨ih_b, ih_lt, ih_gt⟩ := ih_inv u hu1 huU
        have hex_u₀ : ∃ k : Fin r, st₀.f k ≤ u := ⟨kLast, by rw [hlast₀]; omega⟩
        have hex_u₁ : ∃ k : Fin r,
            (pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, false, v)])).f k ≤ u :=
          ⟨kLast, by rw [hlast₁]; omega⟩
        by_cases hvu : v = u
        · subst hvu
          -- Case `v = u`: `findMinEpoch st₁.f v = ℓ = findMinEpoch st₀.f v`.
          have hb₁ : findMinEpoch (pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, false, v)])).f v =
              ℓ := by
            apply Fin.ext
            apply le_antisymm
            · apply findMinEpoch_le_witness _ v
              rw [hst₁]
              simp only [pqCheckStep, hv1U.2, ↓reduceDIte]
              rw [ite_tt hℓ_lt]
              exact max_le (le_refl v) hfv_le
            · exact findMinEpoch_mono_left v (fun k => by
                have := (lem_4_6_pq_check_f pref₀ [(i, false, v)] (pqCheckInit r U)
                  (fun o ho => (hpref₀_keys o ho).2) (fun o ho => by
                    simp only [List.mem_singleton] at ho; subst ho; exact hv1U.2)).2 k
                exact this) hex_u₁
          have hcnt_step : opCnt ((pref₀ ++ [(i, false, v)]).map taggedToPQOp) v =
              opCnt (pref₀.map taggedToPQOp) v - 1 := by
            rw [hmap_app, opCnt_append, taggedToPQOp, opCnt_singleton_ext, ite_tt rfl]; ring
          rw [hb₁]
          refine ⟨?_, ?_, ?_⟩
          · rw [hst₁]
            dsimp only [ℓ]
            simp only [pqCheckStep, hv1U.2, ↓reduceDIte, and_self, ↓reduceIte]
            dsimp only [st₀]
            rw [hcnt_step, ← ih_b]; ring
          · intro k hk
            have hne : k ≠ findMinEpoch st₀.f v := Fin.ne_of_lt hk
            rw [hst₁]
            simp only [pqCheckStep, hv1U.2, ↓reduceDIte]
            rw [ite_ff (fun h => hne h.1)]
            exact ih_lt k hk
          · intro k hk
            have hne : k ≠ findMinEpoch st₀.f v := Fin.ne_of_gt hk
            rw [hst₁]
            simp only [pqCheckStep, hv1U.2, ↓reduceDIte]
            rw [ite_ff (fun h => hne h.1), ite_ff (fun h => hne h.1)]
            exact ih_gt k hk
        · rcases Nat.lt_or_gt_of_ne hvu with hv_lt_u | hu_lt_v
          · -- Case `v < u`: `b` is unchanged (`findMinEpoch st₁.f u = findMinEpoch st₀.f u`)!
            have hne_fin : (⟨u, Nat.lt_succ_of_le huU⟩ : Fin (U + 1)) ≠
                ⟨v, Nat.lt_succ_of_le hv1U.2⟩ := fun h => hvu (congrArg Fin.val h).symm
            have hb₁ : findMinEpoch (pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, false, v)])).f u =
                findMinEpoch st₀.f u := by
              apply Fin.ext
              apply le_antisymm
              · apply findMinEpoch_le_witness _ u
                rw [hst₁]
                dsimp only [pqCheckStep]
                simp only [hv1U.2, ↓reduceDIte]
                split_ifs
                · exact max_le hv_lt_u.le (findMinEpoch_le st₀.f u hex_u₀)
                · exact findMinEpoch_le st₀.f u hex_u₀
              · exact findMinEpoch_mono_left u (fun k => by
                  have := (lem_4_6_pq_check_f pref₀ [(i, false, v)] (pqCheckInit r U)
                    (fun o ho => (hpref₀_keys o ho).2) (fun o ho => by
                      simp only [List.mem_singleton] at ho; subst ho; exact hv1U.2)).2 k
                  exact this) hex_u₁
            have hcnt_step : opCnt ((pref₀ ++ [(i, false, v)]).map taggedToPQOp) u =
                opCnt (pref₀.map taggedToPQOp) u := by
              rw [hmap_app, opCnt_append, taggedToPQOp, opCnt_singleton_ext, ite_ff hvu, add_zero]
            rw [hb₁, hcnt_step, hst₁]
            simpa [pqCheckStep, hv1U.2, hne_fin] using ⟨ih_b, ih_lt, ih_gt⟩
          · -- Case `u < v`: `u ∉ M₀` so `opCnt pref₀ u = 0`.
            have hu_not_M0 : u ∉ M₀ := fun hm => absurd (hv_M0.2 u hm) (Nat.not_le.mpr hu_lt_v)
            have hcnt_zero : opCnt (pref₀.map taggedToPQOp) u = 0 := by
              rw [← hcnt_M₀ u, Multiset.count_eq_zero.mpr hu_not_M0]; rfl
            have hcnt_step : opCnt ((pref₀ ++ [(i, false, v)]).map taggedToPQOp) u = 0 := by
              rw [hmap_app, opCnt_append, taggedToPQOp, opCnt_singleton_ext, ite_ff hvu, hcnt_zero]; rfl
            have hne_fin : (⟨u, Nat.lt_succ_of_le huU⟩ : Fin (U + 1)) ≠
                ⟨v, Nat.lt_succ_of_le hv1U.2⟩ := fun h => hvu (congrArg Fin.val h).symm
            let b₀ := findMinEpoch st₀.f u
            have hXYZ_eq : ∀ k : Fin r,
                (pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, false, v)])).X k
                    ⟨u, Nat.lt_succ_of_le huU⟩ = st₀.X k ⟨u, Nat.lt_succ_of_le huU⟩ ∧
                (pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, false, v)])).Y k
                    ⟨u, Nat.lt_succ_of_le huU⟩ = st₀.Y k ⟨u, Nat.lt_succ_of_le huU⟩ ∧
                (pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, false, v)])).Z k
                    ⟨u, Nat.lt_succ_of_le huU⟩ = st₀.Z k ⟨u, Nat.lt_succ_of_le huU⟩ := fun k => by
              rw [hst₁]; simp [pqCheckStep, hv1U.2, hne_fin]
            by_cases hbi : b₀.1 < i.1
            · -- When `b₀ < i`, all `k < i` get `f₁[k] ≥ v > u` and `f₁[i] = 0 ≤ u`, so `b₁ = i`.
              have hfi₀ : st₀.f i = 0 :=
                (taggedOps_elem_findMin_le epochs hform hsplit₀ (fun o ho => (hpref₀_keys o ho).2)).1
              have hb₁ : findMinEpoch (pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, false, v)])).f u =
                  i := by
                apply Fin.ext
                apply le_antisymm
                · apply findMinEpoch_le_witness _ u
                  rw [hst₁]; simp [pqCheckStep, hv1U.2, hfi₀]
                · by_contra hlt
                  have hklt := Nat.lt_of_not_le hlt
                  have hlt_u : u < (pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, false, v)])).f
                      (findMinEpoch (pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, false, v)])).f u) := by
                    have hklt' := hklt
                    rw [hst₁] at hklt' ⊢
                    simp only [pqCheckStep, hv1U.2, ↓reduceDIte] at hklt' ⊢
                    rw [ite_tt hklt']
                    exact Nat.lt_of_lt_of_le hu_lt_v (le_max_left _ _)
                  exact Nat.not_le.mpr hlt_u (findMinEpoch_le _ u hex_u₁)
              rw [hb₁, hcnt_step]
              have hbi_eq := ih_gt i hbi
              refine ⟨?_, ?_, ?_⟩
              · rw [(hXYZ_eq i).1, (hXYZ_eq i).2.1, hbi_eq.1, hbi_eq.2.1]; rfl
              · intro k hk
                rw [(hXYZ_eq k).1, (hXYZ_eq k).2.1]
                rcases Nat.lt_trichotomy k.1 b₀.1 with h1 | h2 | h3
                · exact ih_lt k h1
                · have hkb : k = b₀ := Fin.ext h2
                  subst hkb
                  rw [hcnt_zero] at ih_b
                  exact sub_eq_zero.mp ih_b
                · have hk_eq := ih_gt k h3
                  rw [hk_eq.1, hk_eq.2.1]
              · intro k hk
                have hbk : b₀.1 < k.1 := Nat.lt_trans hbi hk
                rw [(hXYZ_eq k).1, (hXYZ_eq k).2.1, (hXYZ_eq k).2.2]
                exact ih_gt k hbk
            · -- When `i ≤ b₀`, `st₁.f k = st₀.f k` for all `k ≥ i`, so `b₁ = b₀`!
              have hb₁ : findMinEpoch (pqCheckRun (pqCheckInit r U) (pref₀ ++ [(i, false, v)])).f u =
                  b₀ := by
                apply Fin.ext
                apply le_antisymm
                · apply findMinEpoch_le_witness _ u
                  rw [hst₁]
                  simp only [pqCheckStep, hv1U.2, ↓reduceDIte]
                  rw [ite_ff hbi]
                  exact findMinEpoch_le st₀.f u hex_u₀
                · exact findMinEpoch_mono_left u (fun k => by
                    have := (lem_4_6_pq_check_f pref₀ [(i, false, v)] (pqCheckInit r U)
                      (fun o ho => (hpref₀_keys o ho).2) (fun o ho => by
                        simp only [List.mem_singleton] at ho; subst ho; exact hv1U.2)).2 k
                    exact this) hex_u₁
              rw [hb₁, hcnt_step]
              refine ⟨?_, ?_, ?_⟩
              · rw [(hXYZ_eq b₀).1, (hXYZ_eq b₀).2.1, ih_b, hcnt_zero]
              · intro k hk; rw [(hXYZ_eq k).1, (hXYZ_eq k).2.1]; exact ih_lt k hk
              · intro k hk
                rw [(hXYZ_eq k).1, (hXYZ_eq k).2.1, (hXYZ_eq k).2.2]; exact ih_gt k hk
      · -- Order invariants `0 ≤ X ∧ Y ≤ Z ≤ X`:
        obtain ⟨hx0, hyz0, hzx0⟩ :
            0 ≤ st₀.X k uFin ∧ st₀.Y k uFin ≤ st₀.Z k uFin ∧ st₀.Z k uFin ≤ st₀.X k uFin :=
          ih_ord k uFin
        rw [hst₁]
        simp only [pqCheckStep, hv1U.2, ↓reduceDIte]
        by_cases hhit : k = findMinEpoch st₀.f v ∧ uFin = ⟨v, Nat.lt_succ_of_le hv1U.2⟩
        · rw [ite_tt hhit, ite_tt hhit]
          have hY_le_X : st₀.Y (findMinEpoch st₀.f v) ⟨v, Nat.lt_succ_of_le hv1U.2⟩ + 1 ≤
              st₀.X (findMinEpoch st₀.f v) ⟨v, Nat.lt_succ_of_le hv1U.2⟩ := by
            have hb_v : st₀.X (findMinEpoch st₀.f v) ⟨v, Nat.lt_succ_of_le hv1U.2⟩ -
                st₀.Y (findMinEpoch st₀.f v) ⟨v, Nat.lt_succ_of_le hv1U.2⟩ =
                opCnt (pref₀.map taggedToPQOp) v := hinv_v.1
            omega
          rw [hhit.1, hhit.2] at hx0 hyz0 hzx0 ⊢
          exact ⟨hx0, le_max_left _ _, max_le hY_le_X hzx0⟩
        · rw [ite_ff hhit, ite_ff hhit]
          exact ⟨hx0, hyz0, hzx0⟩

private theorem pqCheckRun_Z_mono {r U : Nat} [NeZero r]
    (l : List (Fin r × Bool × Nat)) (st₀ : PQCheckState r U)
    (k : Fin r) (u : Fin (U + 1)) :
    st₀.Z k u ≤ (pqCheckRun st₀ l).Z k u := by
  induction l generalizing st₀ with
  | nil => exact le_rfl
  | cons op l ih =>
    simp only [pqCheckRun, List.foldl_cons]
    refine le_trans (?_ : st₀.Z k u ≤ (pqCheckStep st₀ op).Z k u) (ih (pqCheckStep st₀ op))
    rcases op with ⟨i, isIns, v⟩
    cases isIns with
    | true =>
      by_cases hv : v ≤ U
      · simp only [pqCheckStep, hv, ↓reduceDIte]; exact le_rfl
      · simp only [pqCheckStep, hv, ↓reduceDIte]; exact le_rfl
    | false =>
      by_cases hv : v ≤ U
      · simp only [pqCheckStep, hv, ↓reduceDIte]
        split_ifs with hhit
        · rw [hhit.1, hhit.2]; exact le_max_right _ _
        · exact le_rfl
      · simp only [pqCheckStep, hv, ↓reduceDIte]; exact le_rfl

private theorem pqCheckRun_X_const_of_ge {r U : Nat} [NeZero r]
    (l : List (Fin r × Bool × Nat)) (hl : ∀ op ∈ l, op.2.2 ≤ U)
    (st₀ : PQCheckState r U) (k : Fin r) (u : Nat) (huU : u ≤ U) (hge : u ≤ st₀.f k) :
    (pqCheckRun st₀ l).X k ⟨u, Nat.lt_succ_of_le huU⟩ = st₀.X k ⟨u, Nat.lt_succ_of_le huU⟩ := by
  induction l generalizing st₀ with
  | nil => rfl
  | cons op l ih =>
    have hop : op.2.2 ≤ U := hl op (List.mem_cons_self ..)
    have htl : ∀ o ∈ l, o.2.2 ≤ U := fun o ho => hl o (List.mem_cons_of_mem _ ho)
    change (pqCheckRun (pqCheckStep st₀ op) l).X k ⟨u, Nat.lt_succ_of_le huU⟩ =
      st₀.X k ⟨u, Nat.lt_succ_of_le huU⟩
    have hstep : (pqCheckStep st₀ op).X k ⟨u, Nat.lt_succ_of_le huU⟩ =
        st₀.X k ⟨u, Nat.lt_succ_of_le huU⟩ ∧ u ≤ (pqCheckStep st₀ op).f k := by
      rcases op with ⟨i, isIns, v⟩
      dsimp only at hop
      refine ⟨?_, ?_⟩
      · cases isIns with
        | false => simp only [pqCheckStep, hop, ↓reduceDIte]
        | true =>
          simp only [pqCheckStep, hop, ↓reduceDIte]
          split_ifs with hhit
          · have hv_eq : v = u := (congrArg Fin.val hhit.2.1).symm
            subst hv_eq; rw [hhit.1] at hge
            exfalso; exact Nat.not_le.mpr hhit.2.2 hge
          · rfl
      · cases isIns with
        | false =>
          simp only [pqCheckStep, hop, ↓reduceDIte]
          split_ifs
          · exact le_max_of_le_right hge
          · exact hge
        | true => simp only [pqCheckStep, hop, ↓reduceDIte]; exact hge
    rw [ih htl (pqCheckStep st₀ op) hstep.2, hstep.1]

private theorem pqCheckRun_f_last_zero {r U : Nat} [NeZero r]
    (l : List (Fin r × Bool × Nat)) :
    (pqCheckRun (pqCheckInit r U) l).f ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩ = 0 := by
  have hfold : ∀ (m : List (Fin r × Bool × Nat)) (st₀ : PQCheckState r U),
      st₀.f ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩ = 0 →
      (pqCheckRun st₀ m).f ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩ = 0 := by
    intro m
    induction m with
    | nil => intro st₀ h; exact h
    | cons op m ih =>
      intro st₀ h
      apply ih
      rcases op with ⟨i, isIns, w⟩
      have hi : ¬ r - 1 < i.1 := by have := i.isLt; omega
      cases isIns <;> dsimp [pqCheckStep] <;> split_ifs <;> simp [h, hi]
  exact hfold l (pqCheckInit r U) rfl

private theorem pqCheckRun_XY_const_of_gt {r U : Nat} [NeZero r]
    (l : List (Fin r × Bool × Nat)) (hl : ∀ op ∈ l, op.2.2 ≤ U)
    (st₀ : PQCheckState r U) (k : Fin r) (v : Nat) (hvU : v ≤ U) (hgt : v < st₀.f k)
    (hlast : st₀.f ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩ = 0) :
    (pqCheckRun st₀ l).X k ⟨v, Nat.lt_succ_of_le hvU⟩ = st₀.X k ⟨v, Nat.lt_succ_of_le hvU⟩ ∧
    (pqCheckRun st₀ l).Y k ⟨v, Nat.lt_succ_of_le hvU⟩ = st₀.Y k ⟨v, Nat.lt_succ_of_le hvU⟩ := by
  induction l generalizing st₀ with
  | nil => exact ⟨rfl, rfl⟩
  | cons op l ih =>
    have hop : op.2.2 ≤ U := hl op (List.mem_cons_self ..)
    have htl : ∀ o ∈ l, o.2.2 ≤ U := fun o ho => hl o (List.mem_cons_of_mem _ ho)
    simp only [pqCheckRun, List.foldl_cons]
    let kLast : Fin r := ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩
    have hstep : (pqCheckStep st₀ op).X k ⟨v, Nat.lt_succ_of_le hvU⟩ =
        st₀.X k ⟨v, Nat.lt_succ_of_le hvU⟩ ∧
        (pqCheckStep st₀ op).Y k ⟨v, Nat.lt_succ_of_le hvU⟩ =
        st₀.Y k ⟨v, Nat.lt_succ_of_le hvU⟩ ∧
        v < (pqCheckStep st₀ op).f k ∧
        (pqCheckStep st₀ op).f kLast = 0 := by
      rcases op with ⟨i, isIns, w⟩
      dsimp only at hop
      have hex_w : ∃ j : Fin r, st₀.f j ≤ w := ⟨kLast, by rw [hlast]; omega⟩
      have hk_last : ¬ kLast.1 < i.1 := by have := i.isLt; dsimp [kLast]; omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · cases isIns with
        | false => simp only [pqCheckStep, hop, ↓reduceDIte]
        | true =>
          simp only [pqCheckStep, hop, ↓reduceDIte]
          split_ifs with h1
          · have hw : w = v := (congrArg Fin.val h1.2.1).symm
            subst hw
            have hle := findMinEpoch_le st₀.f w hex_w
            rw [← h1.1] at hle
            exfalso; exact Nat.not_le.mpr hgt hle
          · rfl
      · cases isIns with
        | false =>
          simp only [pqCheckStep, hop, ↓reduceDIte]
          split_ifs with hhit
          · have hw : w = v := (congrArg Fin.val hhit.2).symm
            subst hw
            have hk_eq : k = findMinEpoch st₀.f w := hhit.1
            have hle := findMinEpoch_le st₀.f w hex_w
            rw [← hk_eq] at hle
            exfalso; exact Nat.not_le.mpr hgt hle
          · rfl
        | true =>
          simp only [pqCheckStep, hop, ↓reduceDIte]
          split_ifs with h2
          · have hw : w = v := (congrArg Fin.val h2.2.1).symm
            subst hw
            have hle := findMinEpoch_le st₀.f w hex_w
            rw [← h2.1] at hle
            exfalso; exact Nat.not_le.mpr hgt hle
          · rfl
      · cases isIns with
        | false =>
          simp only [pqCheckStep, hop, ↓reduceDIte]
          split_ifs
          · exact lt_max_of_lt_right hgt
          · exact hgt
        | true => simp only [pqCheckStep, hop, ↓reduceDIte]; exact hgt
      · cases isIns with
        | false => simp only [pqCheckStep, hop, ↓reduceDIte]; rw [ite_ff hk_last, hlast]
        | true => simp only [pqCheckStep, hop, ↓reduceDIte]; exact hlast
    have hrec := ih htl (pqCheckStep st₀ op) hstep.2.2.1 hstep.2.2.2
    exact ⟨hrec.1.trans hstep.1, hrec.2.trans hstep.2.1⟩

private theorem pqCheckRun_XY_zero_of_lt_ins {r U : Nat} [NeZero r]
    (l : List (Fin r × Bool × Nat)) (i : Fin r) (v : Nat) (hvU : v ≤ U)
    (hl : ∀ op ∈ l, op.2.2 ≤ U)
    (hins : ∀ op ∈ l, op.2.1 = true → op.2.2 = v → op.1.1 < i.1)
    (hext : ∀ op ∈ l, op.2.1 = false → op.2.2 = v → op.1.1 ≤ i.1)
    (hf_le_i : ∀ (p₁ : List (Fin r × Bool × Nat)) (op : Fin r × Bool × Nat)
      (p₂ : List (Fin r × Bool × Nat)), l = p₁ ++ op :: p₂ →
      (op.2.1 = false → op.2.2 = v →
        (findMinEpoch (pqCheckRun (pqCheckInit r U) p₁).f v).1 < i.1) ∧
      (op.2.1 = true → op.2.2 = v →
        (findMinEpoch (pqCheckRun (pqCheckInit r U) p₁).f v).1 < i.1)) :
    ∀ k : Fin r, i.1 ≤ k.1 →
      (pqCheckRun (pqCheckInit r U) l).X k ⟨v, Nat.lt_succ_of_le hvU⟩ = 0 ∧
      (pqCheckRun (pqCheckInit r U) l).Y k ⟨v, Nat.lt_succ_of_le hvU⟩ = 0 := by
  induction l using List.reverseRecOn with
  | nil => intro _ _; simp [pqCheckInit]
  | append_singleton l₀ op ih =>
    intro k hk
    have hl₀ : ∀ o ∈ l₀, o.2.2 ≤ U := fun o ho => hl o (List.mem_append_left _ ho)
    have hins₀ : ∀ o ∈ l₀, o.2.1 = true → o.2.2 = v → o.1.1 < i.1 := fun o ho =>
      hins o (List.mem_append_left _ ho)
    have hext₀ : ∀ o ∈ l₀, o.2.1 = false → o.2.2 = v → o.1.1 ≤ i.1 := fun o ho =>
      hext o (List.mem_append_left _ ho)
    have hfi₀ : ∀ p₁ op' p₂, l₀ = p₁ ++ op' :: p₂ →
        (op'.2.1 = false → op'.2.2 = v →
          (findMinEpoch (pqCheckRun (pqCheckInit r U) p₁).f v).1 < i.1) ∧
        (op'.2.1 = true → op'.2.2 = v →
          (findMinEpoch (pqCheckRun (pqCheckInit r U) p₁).f v).1 < i.1) := fun p₁ op' p₂ heq =>
      hf_le_i p₁ op' (p₂ ++ [op]) (by rw [heq, List.append_assoc]; rfl)
    obtain ⟨ihX, ihY⟩ := ih hl₀ hins₀ hext₀ hfi₀ k hk
    have hsplit_op := hf_le_i l₀ op [] rfl
    rw [pqCheckRun_append, pqCheckRun]
    dsimp only [List.foldl_cons, List.foldl_nil]
    rcases op with ⟨j, b, w⟩
    have hwU : w ≤ U := hl (j, b, w) (by simp)
    by_cases hwv : w = v
    · subst hwv
      cases b with
      | false =>
        have hlt := hsplit_op.1 rfl rfl
        have hne : k ≠ findMinEpoch (pqCheckRun (pqCheckInit r U) l₀).f w :=
          Fin.ne_of_gt (lt_of_lt_of_le hlt hk)
        simp [pqCheckStep, hwU, hne, ihX, ihY]
      | true =>
        have hlt := hsplit_op.2 rfl rfl
        have hne : k ≠ findMinEpoch (pqCheckRun (pqCheckInit r U) l₀).f w :=
          Fin.ne_of_gt (lt_of_lt_of_le hlt hk)
        simp [pqCheckStep, hwU, hne, ihX, ihY]
    · have hne : (⟨v, Nat.lt_succ_of_le hvU⟩ : Fin (U + 1)) ≠ ⟨w, Nat.lt_succ_of_le hwU⟩ :=
        fun h => hwv (congrArg Fin.val h).symm
      cases b <;> simp [pqCheckStep, hwU, hne, ihX, ihY]

/-- **`CCK10 Theorem 4.8` (`thm_4_8_pq_check_exact`):** On any epoch-form input `epochs`
satisfying `ValidEpochForm U r epochs`, `PQ-CHECK` (`Algorithm 1`) accepts if and only if
`epochsToList epochs ∈ PQ`. -/
theorem thm_4_8_pq_check_exact {U r : Nat} [NeZero r] (epochs : Fin r → Epoch)
    (hform : ValidEpochForm U r epochs) :
    pqCheckAccepts (pqCheckRun (pqCheckInit r U) (taggedOps epochs)) = true ↔
      ValidPQ (epochsToList epochs) := by
  rw [pqCheckAccepts_iff]
  have hkeys := taggedOps_all_keys epochs hform
  constructor
  · intro hacc
    by_contra hbad
    unfold ValidPQ at hbad
    rw [← taggedOps_map_toPQOp] at hbad
    cases hrun : pqRun (some 0) ((taggedOps epochs).map taggedToPQOp) with
    | some M =>
      have hM0 : M ≠ 0 := by intro h; subst h; exact hbad hrun
      obtain ⟨v, hvM⟩ := Multiset.exists_mem_of_ne_zero hM0
      have hv_cnt := pqRun_pos_implies_cnt ((taggedOps epochs).map taggedToPQOp) (fun op hop => by
        simp only [List.mem_map] at hop; rcases hop with ⟨o, ho, rfl⟩
        rcases o with ⟨_, b, w⟩; cases b <;> exact (hkeys _ ho).1) 0
        (fun _ hm => by simp at hm) M hrun v
      have hv_pos_cnt : 1 ≤ opCnt ((taggedOps epochs).map taggedToPQOp) v := by
        simp only [Multiset.count_zero, Nat.cast_zero, zero_add] at hv_cnt
        rw [← hv_cnt]
        exact_mod_cast Multiset.count_pos.mpr hvM
      have hv_in_ops : PQOp.ins v ∈ (taggedOps epochs).map taggedToPQOp := by
        by_contra hnmem
        have hc0 : ((taggedOps epochs).map taggedToPQOp).count (PQOp.ins v) = 0 :=
          List.count_eq_zero.mpr hnmem
        unfold opCnt at hv_pos_cnt
        omega
      simp only [List.mem_map] at hv_in_ops
      rcases hv_in_ops with ⟨o, ho, hoeq⟩
      have hv1U : 1 ≤ v ∧ v ≤ U := by
        rcases o with ⟨i, b, w⟩
        cases b with
        | false => cases hoeq
        | true => cases hoeq; exact hkeys _ ho
      obtain ⟨hinv, _⟩ := lem_4_7_pq_check_inv epochs hform (taggedOps epochs) []
        (List.append_nil _).symm ⟨M, hrun⟩
      have hvb := (hinv v hv1U.1 hv1U.2).1
      have heq := (hacc (findMinEpoch (pqCheckRun (pqCheckInit r U) (taggedOps epochs)).f v)
        ⟨v, Nat.lt_succ_of_le hv1U.2⟩).2
      omega
    | none =>
      obtain ⟨mpref, op, msuff, M, hmap_eq, hm_pref, hfail⟩ :=
        pqRun_first_none ((taggedOps epochs).map taggedToPQOp) (by simp) hrun
      -- Match `mpref` back to a prefix `pref` of `taggedOps epochs`.
      have hm_take : ∃ pref suff : List (Fin r × Bool × Nat), ∃ tOp : Fin r × Bool × Nat,
          taggedOps epochs = pref ++ tOp :: suff ∧
          pref.map taggedToPQOp = mpref ∧ taggedToPQOp tOp = op := by
        have hlen : mpref.length < (taggedOps epochs).length := by
          have := congrArg List.length hmap_eq
          simp only [List.length_map, List.length_append, List.length_cons] at this
          omega
        let tOps := taggedOps epochs
        refine ⟨tOps.take mpref.length,
          tOps.drop (mpref.length + 1), tOps[mpref.length]'hlen, ?_, ?_, ?_⟩
        · conv_lhs => rw [← List.take_append_drop mpref.length (taggedOps epochs)]
          congr 1
          exact (List.getElem_cons_drop hlen).symm
        · have h1 := congrArg (List.take mpref.length) hmap_eq
          rw [List.take_left' rfl, ← List.map_take] at h1
          exact h1
        · have h2 := congrArg (fun l => l[mpref.length]?) hmap_eq
          simp only [List.getElem?_map, List.getElem?_eq_getElem hlen,
            List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero] at h2
          exact Option.some.inj h2
      rcases hm_take with ⟨pref, suff, ⟨i, isIns, u⟩, hsplit, hmap_pref, htop⟩
      subst hmap_pref
      have hu1U : 1 ≤ u ∧ u ≤ U := hkeys (i, isIns, u) (by rw [hsplit]; simp)
      cases isIns with
      | true =>
        dsimp [taggedToPQOp] at htop
        rw [← htop] at hfail
        have hu_pos : 0 < u := hu1U.1
        simp [pqStep, hu_pos] at hfail
      | false =>
        dsimp [taggedToPQOp] at htop
        rw [← htop] at hfail
        have hpref_keys : ∀ o ∈ pref, 1 ≤ o.2.2 ∧ o.2.2 ≤ U := fun o ho =>
          hkeys o (by rw [hsplit]; exact List.mem_append_left _ ho)
        have hsuff_keys : ∀ o ∈ suff, 1 ≤ o.2.2 ∧ o.2.2 ≤ U := fun o ho =>
          hkeys o (by rw [hsplit]; simp [ho])
        obtain ⟨hinv₀, _⟩ := lem_4_7_pq_check_inv epochs hform pref ((i, false, u) :: suff)
          hsplit ⟨M, hm_pref⟩
        let st₀ := pqCheckRun (pqCheckInit r U) pref
        let st₁ := pqCheckStep st₀ (i, false, u)
        let stEnd := pqCheckRun (pqCheckInit r U) (taggedOps epochs)
        have hstEnd : stEnd = pqCheckRun st₁ suff := by
          rw [show stEnd = pqCheckRun (pqCheckInit r U) (pref ++ ((i, false, u) :: suff)) from
            congrArg (pqCheckRun (pqCheckInit r U)) hsplit, pqCheckRun_append]
          rfl
        have hM_pos : ∀ w ∈ M, 1 ≤ w := pqRun_pos_invariant _ (fun q hq => by
          simp only [List.mem_map] at hq; rcases hq with ⟨o, ho, rfl⟩
          rcases o with ⟨_, b, w⟩; cases b <;> exact (hpref_keys _ ho).1) 0 (fun _ hm => by simp at hm) M hm_pref
        have hcnt_M : ∀ w, (M.count w : Int) = opCnt (pref.map taggedToPQOp) w := fun w => by
          simpa using pqRun_pos_implies_cnt (pref.map taggedToPQOp) (fun q hq => by
            simp only [List.mem_map] at hq; rcases hq with ⟨o, ho, rfl⟩
            rcases o with ⟨_, b, y⟩; cases b <;> exact (hpref_keys _ ho).1) 0
            (fun _ hm => by simp at hm) M hm_pref w
        by_cases huM : u ∈ M
        · -- Subcase 2b: `u ∈ M` but `∃ v ∈ M, v < u`.
          have hv_ex : ∃ v ∈ M, v < u := by
            by_contra hnone
            push Not at hnone
            rw [pqStep_ext_some huM hnone] at hfail
            cases hfail
          rcases hv_ex with ⟨v, hvM, hv_lt_u⟩
          have hv_pos_cnt : 1 ≤ opCnt (pref.map taggedToPQOp) v := by
            rw [← hcnt_M v]; exact_mod_cast Multiset.count_pos.mpr hvM
          have hv_in_pref : PQOp.ins v ∈ pref.map taggedToPQOp := by
            by_contra hnmem
            have hc0 : (pref.map taggedToPQOp).count (PQOp.ins v) = 0 :=
              List.count_eq_zero.mpr hnmem
            unfold opCnt at hv_pos_cnt; omega
          simp only [List.mem_map] at hv_in_pref
          rcases hv_in_pref with ⟨o, ho, hoeq⟩
          have hv1U : 1 ≤ v ∧ v ≤ U := by
            rcases o with ⟨_, b, w⟩
            cases b with
            | false => cases hoeq
            | true => cases hoeq; exact hpref_keys _ ho
          let k := findMinEpoch st₀.f v
          have hk_lt_i : k.1 < i.1 := by
            by_contra hge
            have hi_le_k : i.1 ≤ k.1 := Nat.le_of_not_lt hge
            obtain ⟨_, _, hpref_ins⟩ := taggedOps_ext_le epochs hform hsplit
            have hxy0 := pqCheckRun_XY_zero_of_lt_ins pref i v hv1U.2
              (fun o ho => (hpref_keys o ho).2)
              (fun o ho htrue _ => hpref_ins o ho htrue)
              (fun o ho _ _ => taggedOps_epoch_order epochs hform hsplit o ho)
              (fun p₁ op' p₂ hpeq => by
                rcases op' with ⟨i', b', w'⟩
                have hsplit' : taggedOps epochs =
                    p₁ ++ (i', b', w') :: (p₂ ++ (i, false, u) :: suff) := by
                  rw [hsplit, hpeq, List.append_assoc]; rfl
                have hp₁U : ∀ o ∈ p₁, o.2.2 ≤ U := fun o ho =>
                  (hkeys o (by rw [hsplit']; exact List.mem_append_left _ ho)).2
                refine ⟨fun hfa hwv => ?_, fun htr hwv => ?_⟩
                · subst hfa
                  have hsplit'' : taggedOps epochs =
                      p₁ ++ (i', false, v) :: (p₂ ++ (i, false, u) :: suff) := by
                    rw [← hwv]; exact hsplit'
                  have hi'_le : i'.1 ≤ i.1 :=
                    taggedOps_epoch_order epochs hform hsplit (i', false, w') (by rw [hpeq]; simp)
                  exact lt_of_lt_of_le (taggedOps_ext_findMin_lt epochs hform hsplit'' hp₁U).1 hi'_le
                · subst htr
                  have hsplit'' : taggedOps epochs =
                      p₁ ++ (i', true, v) :: (p₂ ++ (i, false, u) :: suff) := by
                    rw [← hwv]; exact hsplit'
                  have hi'_lt : i'.1 < i.1 := hpref_ins (i', true, w') (by rw [hpeq]; simp) rfl
                  exact lt_of_le_of_lt
                    (taggedOps_elem_findMin_le epochs hform hsplit'' hp₁U).2.1 hi'_lt)
              k hi_le_k
            have hsub := (hinv₀ v hv1U.1 hv1U.2).1
            dsimp [k, st₀] at hxy0 hsub
            omega
          have hxy_diff : st₁.Y k ⟨v, Nat.lt_succ_of_le hv1U.2⟩ <
              st₁.X k ⟨v, Nat.lt_succ_of_le hv1U.2⟩ := by
            have hv_ne_u : (⟨v, Nat.lt_succ_of_le hv1U.2⟩ : Fin (U + 1)) ≠
                ⟨u, Nat.lt_succ_of_le hu1U.2⟩ := fun h => hv_lt_u.ne (congrArg Fin.val h)
            have hsub := (hinv₀ v hv1U.1 hv1U.2).1
            dsimp only [st₁]
            simp only [pqCheckStep, hu1U.2, ↓reduceDIte, hv_ne_u, and_false, ↓reduceIte]
            dsimp [k, st₀] at hsub ⊢
            omega
          have hgt_v : v < st₁.f k := by
            dsimp only [st₁]
            simp only [pqCheckStep, hu1U.2, ↓reduceDIte]
            rw [ite_tt hk_lt_i]
            exact Nat.lt_of_lt_of_le hv_lt_u (le_max_left _ _)
          have hlast₁ : st₁.f ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩ = 0 := by
            have hlast₀ : st₀.f ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩ = 0 :=
              pqCheckRun_f_last_zero pref
            have hnot : ¬ r - 1 < i.1 := by have := i.isLt; omega
            dsimp only [st₁]
            simp only [pqCheckStep, hu1U.2, ↓reduceDIte]
            rw [ite_ff hnot, hlast₀]
          obtain ⟨hX_c, hY_c⟩ := pqCheckRun_XY_const_of_gt suff (fun o ho => (hsuff_keys o ho).2)
            st₁ k v hv1U.2 hgt_v hlast₁
          have hAcc := (hacc k ⟨v, Nat.lt_succ_of_le hv1U.2⟩).2
          change stEnd.X k ⟨v, Nat.lt_succ_of_le hv1U.2⟩ = stEnd.Y k ⟨v, Nat.lt_succ_of_le hv1U.2⟩ at hAcc
          rw [hstEnd, hX_c, hY_c] at hAcc
          omega
        · -- Subcase 2a: `u ∉ M`, so `opCnt pref u = 0` and `Z[k, u] > X[k, u]` forever.
          have hcnt_zero : opCnt (pref.map taggedToPQOp) u = 0 := by
            rw [← hcnt_M u, Multiset.count_eq_zero.mpr huM]; rfl
          let k := findMinEpoch st₀.f u
          obtain ⟨hk_lt, hex_u⟩ := taggedOps_ext_findMin_lt epochs hform hsplit
            (fun o ho => (hpref_keys o ho).2)
          have hxy0 : st₀.X k ⟨u, Nat.lt_succ_of_le hu1U.2⟩ =
              st₀.Y k ⟨u, Nat.lt_succ_of_le hu1U.2⟩ := by
            have h := (hinv₀ u hu1U.1 hu1U.2).1
            rw [hcnt_zero] at h
            exact sub_eq_zero.mp h
          have hZX : st₁.X k ⟨u, Nat.lt_succ_of_le hu1U.2⟩ <
              st₁.Z k ⟨u, Nat.lt_succ_of_le hu1U.2⟩ := by
            dsimp only [st₁]
            simp only [pqCheckStep, hu1U.2, ↓reduceDIte]
            dsimp only [k] at hxy0 ⊢
            rw [ite_tt ⟨rfl, trivial⟩, hxy0]
            exact lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
          have hfk_u : u ≤ st₁.f k := by
            dsimp only [st₁]
            simp only [pqCheckStep, hu1U.2, ↓reduceDIte]
            rw [ite_tt hk_lt]
            exact le_max_left _ _
          have hZ_mono := pqCheckRun_Z_mono suff st₁ k ⟨u, Nat.lt_succ_of_le hu1U.2⟩
          have hX_const := pqCheckRun_X_const_of_ge suff (fun o ho => (hsuff_keys o ho).2)
            st₁ k u hu1U.2 hfk_u
          have hAcc := (hacc k ⟨u, Nat.lt_succ_of_le hu1U.2⟩).1
          change stEnd.X k ⟨u, Nat.lt_succ_of_le hu1U.2⟩ = stEnd.Z k ⟨u, Nat.lt_succ_of_le hu1U.2⟩ at hAcc
          rw [hstEnd, hX_const] at hAcc
          omega
  · intro hvalid k uFin
    unfold ValidPQ at hvalid
    rw [← taggedOps_map_toPQOp] at hvalid
    obtain ⟨hinv, hord⟩ := lem_4_7_pq_check_inv epochs hform (taggedOps epochs) []
      (List.append_nil _).symm ⟨0, hvalid⟩
    have hXY : (pqCheckRun (pqCheckInit r U) (taggedOps epochs)).X k uFin =
        (pqCheckRun (pqCheckInit r U) (taggedOps epochs)).Y k uFin := by
      rcases Nat.eq_zero_or_pos uFin.1 with hu0 | hu_pos
      · have hu_mk : uFin = 0 := Fin.ext hu0
        subst hu_mk
        have hc0 := pqCheckRun_col0 (taggedOps epochs) hkeys k
        rw [hc0.1, hc0.2.1]
      · have huU : uFin.1 ≤ U := Nat.lt_succ_iff.mp uFin.isLt
        obtain ⟨hb, hlt, hgt⟩ := hinv uFin.1 hu_pos huU
        have hcnt0 : opCnt ((taggedOps epochs).map taggedToPQOp) uFin.1 = 0 := by
          have hc := pqRun_pos_implies_cnt ((taggedOps epochs).map taggedToPQOp) (fun op hop => by
            simp only [List.mem_map] at hop; rcases hop with ⟨o, ho, rfl⟩
            rcases o with ⟨_, b, w⟩; cases b <;> exact (hkeys _ ho).1) 0
            (fun _ hm => by simp at hm) 0 hvalid uFin.1
          simpa using hc.symm
        rw [hcnt0] at hb
        rcases Nat.lt_trichotomy k.1 (findMinEpoch
            (pqCheckRun (pqCheckInit r U) (taggedOps epochs)).f uFin.1).1 with h1 | h2 | h3
        · exact hlt k h1
        · exact sub_eq_zero.mp (by rw [Fin.ext h2]; exact hb)
        · have h := hgt k h3; rw [h.1, h.2.1]
    obtain ⟨_, hyz, hzx⟩ := hord k uFin
    have hXZ : (pqCheckRun (pqCheckInit r U) (taggedOps epochs)).X k uFin =
        (pqCheckRun (pqCheckInit r U) (taggedOps epochs)).Z k uFin := by
      omega
    exact ⟨hXZ, hXY⟩

/-- **`CCK10 Definition 4.9` (Local Consistency, `LocallyConsistent`):** A substring `σ` is locally
consistent iff (1) whenever `ins(u)` precedes `ext(v)` with `u < v`, the intervening slice has
`cnt < 0`, and (2) whenever `ext(u)` precedes `ext(v)` with `v < u`, the intervening slice has
`cnt > 0`. -/
def LocallyConsistent (σ : List PQOp) : Prop :=
  (∀ (i k u v : Nat), i < k → u < v →
    σ[i]? = some (.ins u) → σ[k]? = some (.ext v) →
    opCnt ((σ.drop (i + 1)).take (k - (i + 1))) u < 0) ∧
  (∀ (i k u v : Nat), i < k → v < u →
    σ[i]? = some (.ext u) → σ[k]? = some (.ext v) →
    0 < opCnt ((σ.drop (i + 1)).take (k - (i + 1))) v)

/-- Deterministic insertion into a sorted `List Nat` in non-decreasing order. -/
def insSortedNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insSortedNat x ys

/-- Deterministic sorting of a `List Nat` into non-decreasing order (`σ_d` of `SUB-CHECK`). -/
def sortNatList : List Nat → List Nat
  | [] => []
  | x :: xs => insSortedNat x (sortNatList xs)

private theorem insSortedNat_count (x y : Nat) (l : List Nat) :
    (insSortedNat x l).count y = l.count y + if x = y then 1 else 0 := by
  induction l with
  | nil => simp only [insSortedNat, List.count_cons, List.count_nil, beq_iff_eq]
  | cons z zs ih =>
    unfold insSortedNat
    by_cases hxy : x ≤ z
    · rw [ite_tt hxy]
      simp only [List.count_cons, beq_iff_eq]
    · rw [ite_ff hxy]
      simp only [List.count_cons, beq_iff_eq, ih]
      omega

private theorem sortNatList_count (l : List Nat) (y : Nat) :
    (sortNatList l).count y = l.count y := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sortNatList, insSortedNat_count, ih, List.count_cons, beq_iff_eq]

/-- `sortNatList` preserves list length. -/
theorem sortNatList_length (l : List Nat) : (sortNatList l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hlen : ∀ z (m : List Nat), (insSortedNat z m).length = m.length + 1 := fun z m => by
      induction m with
      | nil => rfl
      | cons a b ihb => unfold insSortedNat; split_ifs <;> simp [ihb]
    simp [sortNatList, hlen, ih]

/-- `sortNatList` preserves list membership. -/
theorem sortNatList_mem (l : List Nat) (y : Nat) : y ∈ sortNatList l ↔ y ∈ l := by
  rw [← List.count_pos_iff, sortNatList_count, List.count_pos_iff]

/-- `sortNatList` outputs a non-decreasing list. -/
theorem sortNatList_pairwise (l : List Nat) : (sortNatList l).Pairwise (· ≤ ·) := by
  have hins : ∀ x (m : List Nat), m.Pairwise (· ≤ ·) → (insSortedNat x m).Pairwise (· ≤ ·) := by
    intro x m hm
    induction m with
    | nil => simp [insSortedNat]
    | cons y ys ih =>
      unfold insSortedNat
      split_ifs with hxy
      · rw [List.pairwise_cons] at hm ⊢
        exact ⟨fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hzs
          · exact hxy
          · exact le_trans hxy (hm.1 z hzs), List.pairwise_cons.mpr hm⟩
      · rw [List.pairwise_cons] at hm ⊢
        refine ⟨fun z hz => ?_, ih hm.2⟩
        have hcnt : 0 < (insSortedNat x ys).count z := List.count_pos_iff.mpr hz
        rw [insSortedNat_count] at hcnt
        by_cases hzx : x = z
        · subst hzx; omega
        · simp only [hzx, ↓reduceIte, add_zero] at hcnt
          exact hm.1 z (List.count_pos_iff.mp hcnt)
  induction l with
  | nil => simp [sortNatList]
  | cons x xs ih => exact hins x (sortNatList xs) ih

/-- State of `SUB-CHECK` (`Algorithm 2` of `CCK10`): largest unmatched extraction `f`,
largest locally-matched key `w`, unmatched extractions `E` (non-decreasing), and unmatched
insertions `I`. -/
structure SubCheckState : Type where
  -- Largest unmatched extracted key seen so far (`0` if `E = []`).
  f : Nat
  -- Largest key inserted and later extracted within this block (`0` if none).
  w : Nat
  -- Unmatched extractions in ascending order.
  E : List Nat
  -- Unmatched insertions remaining in this block.
  I : List Nat
  deriving DecidableEq, Repr

/-- Initial empty state of `SUB-CHECK` (`Algorithm 2`, Line 2). -/
def subCheckInit : SubCheckState :=
  { f := 0, w := 0, E := [], I := [] }

/-- Single-operation step of `SUB-CHECK` (`Algorithm 2`, Lines 3–14); returns `none` on reject. -/
def subCheckStep (st : SubCheckState) : PQOp → Option SubCheckState
  | .ins u => if 0 < u then some { st with I := u :: st.I } else none
  | .ext v =>
      if 0 < v then
        if st.I.any (fun m => decide (m < v)) then none
        else if v ∈ st.I then some { st with w := max st.w v, I := st.I.erase v }
        else if v < max st.f st.w then none
        else some { st with f := v, E := st.E ++ [v] }
      else none

/-- Runs `SUB-CHECK` over a substring `σ'`. -/
def subCheckRun (st : Option SubCheckState) (σ : List PQOp) : Option SubCheckState :=
  σ.foldl (fun acc op => acc.bind (fun s => subCheckStep s op)) st

/-- Rejection state `none` persists across remaining `SUB-CHECK` operations. -/
@[simp] theorem subCheckRun_none (σ : List PQOp) : subCheckRun none σ = none := by
  induction σ with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- `subCheckRun` distributes over substring concatenation. -/
theorem subCheckRun_append (st : Option SubCheckState) (u v : List PQOp) :
    subCheckRun st (u ++ v) = subCheckRun (subCheckRun st u) v :=
  List.foldl_append

/-- First insertion-segment `σ_b` of `γ(σ')` (`[ins w]` when `0 < w`, empty otherwise). -/
def subCheckSegB (sc : SubCheckState) : List PQOp :=
  if 0 < sc.w then [PQOp.ins sc.w] else []

/-- Second extract-segment `σ_c` of `γ(σ')` (`[ext w]` when `0 < w`, empty otherwise). -/
def subCheckSegC (sc : SubCheckState) : List PQOp :=
  if 0 < sc.w then [PQOp.ext sc.w] else []

/-- Canonical 4-segment reordered output `γ(σ') = σ_a ++ σ_b ++ σ_c ++ σ_d` of `SUB-CHECK`. -/
def subCheckOut (sc : SubCheckState) : List PQOp :=
  sc.E.map PQOp.ext ++ subCheckSegB sc ++ subCheckSegC sc ++ (sortNatList sc.I).map PQOp.ins

private theorem list_count_erase (l : List Nat) (a b : Nat) :
    (l.erase a).count b = if b = a then l.count a - 1 else l.count b := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    unfold List.erase
    by_cases hxa : x == a
    · have h1 : x = a := by simpa using hxa
      subst h1
      simp only [beq_self_eq_true]
      by_cases hba : b = x
      · subst hba; simp
      · simp [hba, Ne.symm hba]
    · have h1 : x ≠ a := by simpa using hxa
      have hxa_f : (x == a) = false := Bool.eq_false_iff.mpr hxa
      simp only [hxa_f, List.count_cons, beq_iff_eq, ih]
      by_cases hba : b = a
      · subst hba; simp [h1]
      · by_cases hbx : b = x
        · subst hbx; simp [hba]
        · simp [hba]

private theorem subCheckStep_I_cnt_ge {sc sc' : SubCheckState} {op : PQOp}
    (hstep : subCheckStep sc op = some sc') (v : Nat) :
    (sc'.I.count v : Int) - (sc.I.count v : Int) ≥ opCnt [op] v := by
  cases op with
  | ins u =>
    simp only [subCheckStep] at hstep
    split_ifs at hstep with hu
    cases hstep
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]
  | ext u =>
    simp only [subCheckStep] at hstep
    split_ifs at hstep with hu hlt hmem hfw <;> cases hstep
    · rw [list_count_erase]
      by_cases huv : u = v
      · subst huv; have : 1 ≤ sc.I.count u := List.count_pos_iff.mpr hmem; simp; omega
      · simp [Ne.symm huv, huv]
    · simp only [opCnt_singleton_ext]
      split_ifs <;> omega

private theorem subCheckRun_I_cnt_ge :
    ∀ (q : List PQOp) (sc₁ sc₂ : SubCheckState),
      subCheckRun (some sc₁) q = some sc₂ →
      ∀ v : Nat, (sc₂.I.count v : Int) - (sc₁.I.count v : Int) ≥ opCnt q v := by
  intro q
  induction q with
  | nil => intro sc₁ sc₂ h v; cases h; simp
  | cons op q ih =>
    intro sc₁ sc₂ h v
    simp only [subCheckRun, List.foldl_cons, Option.bind_some] at h
    cases hst : subCheckStep sc₁ op with
    | none => rw [hst] at h; change subCheckRun none q = some sc₂ at h; rw [subCheckRun_none] at h; cases h
    | some sc_mid =>
      rw [hst] at h
      have h1 := subCheckStep_I_cnt_ge hst v
      have h2 := ih sc_mid sc₂ h v
      have hcnt : opCnt (op :: q) v = opCnt [op] v + opCnt q v := by
        simpa using opCnt_append [op] q v
      omega

private theorem locallyConsistent_subCheck_accepts {σ' : List PQOp}
    (hloc : LocallyConsistent σ') (hpos : ∀ op ∈ σ', 0 < op.val) :
    ∃ sc : SubCheckState, subCheckRun (some subCheckInit) σ' = some sc := by
  -- Track prefix invariants along `σ' = p ++ suff`.
  have hpref : ∀ (p suff : List PQOp), σ' = p ++ suff →
      ∃ sc : SubCheckState, subCheckRun (some subCheckInit) p = some sc ∧
        (∀ m ∈ sc.I, ∃ i < p.length, p[i]? = some (.ins m) ∧
          (sc.I.count m : Int) ≤ 1 + opCnt (p.drop (i + 1)) m) ∧
        (0 < sc.f → ∃ j < p.length, p[j]? = some (.ext sc.f) ∧
          ∃ scj : SubCheckState, subCheckRun (some subCheckInit) (p.take (j + 1)) = some scj ∧
          ∀ v < sc.f, scj.I.count v = 0) ∧
        (0 < sc.w → ∃ j < p.length, p[j]? = some (.ext sc.w) ∧
          ∃ scj : SubCheckState, subCheckRun (some subCheckInit) (p.take (j + 1)) = some scj ∧
          ∀ v < sc.w, scj.I.count v = 0) := by
    intro p
    induction p using List.reverseRecOn with
    | nil =>
      intro _ _
      exact ⟨subCheckInit, rfl, fun m hm => by simp [subCheckInit] at hm,
        fun hf => by simp [subCheckInit] at hf, fun hw => by simp [subCheckInit] at hw⟩
    | append_singleton p₀ op ih =>
      intro suff hsplit
      have hsplit₀ : σ' = p₀ ++ (op :: suff) := by simpa [List.append_assoc] using hsplit
      obtain ⟨sc₀, hrun₀, hI₀, hf₀, hw₀⟩ := ih (op :: suff) hsplit₀
      have hop_pos : 0 < op.val := hpos op (by rw [hsplit]; simp)
      cases op with
      | ins u =>
        have hu_pos : 0 < u := hop_pos
        have hstep : subCheckStep sc₀ (PQOp.ins u) = some { sc₀ with I := u :: sc₀.I } := by
          simp [subCheckStep, hu_pos]
        have hrun₁ : subCheckRun (some subCheckInit) (p₀ ++ [PQOp.ins u]) =
            some { sc₀ with I := u :: sc₀.I } := by
          rw [subCheckRun_append, hrun₀]; exact hstep
        refine ⟨{ sc₀ with I := u :: sc₀.I }, hrun₁, fun m hm => ?_, fun hf => ?_, fun hw => ?_⟩
        · simp only [List.mem_cons] at hm
          rcases hm with rfl | hm₀
          · by_cases hm_old : m ∈ sc₀.I
            · obtain ⟨i, hi, hget, hbd⟩ := hI₀ m hm_old
              refine ⟨i, by simp; omega, ?_, ?_⟩
              · rw [List.getElem?_append_left hi]; exact hget
              · have hdrop : (p₀ ++ [PQOp.ins m]).drop (i + 1) =
                    p₀.drop (i + 1) ++ [PQOp.ins m] := by
                  rw [List.drop_append_of_le_length (by omega)]
                dsimp only
                rw [hdrop, opCnt_append, opCnt_singleton_ins, ite_tt rfl]
                simp only [List.count_cons, beq_iff_eq]
                split_ifs <;> omega
            · have hc0 : sc₀.I.count m = 0 := List.count_eq_zero.mpr hm_old
              refine ⟨p₀.length, by simp, by simp, ?_⟩
              have hdrop : (p₀ ++ [PQOp.ins m]).drop (p₀.length + 1) = [] := by
                rw [List.drop_of_length_le (by simp)]
              simp [hdrop, hc0]
          · obtain ⟨i, hi, hget, hbd⟩ := hI₀ m hm₀
            refine ⟨i, by simp; omega, ?_, ?_⟩
            · rw [List.getElem?_append_left hi]; exact hget
            · have hdrop : (p₀ ++ [PQOp.ins u]).drop (i + 1) =
                  p₀.drop (i + 1) ++ [PQOp.ins u] := by
                rw [List.drop_append_of_le_length (by omega)]
              dsimp only
              rw [hdrop, opCnt_append, opCnt_singleton_ins]
              simp only [List.count_cons, beq_iff_eq]
              split_ifs <;> omega
        · obtain ⟨j, hj, hget, scj, htj, hzv⟩ := hf₀ hf
          refine ⟨j, by simp; omega, by rw [List.getElem?_append_left hj]; exact hget, scj, ?_, hzv⟩
          rwa [List.take_append_of_le_length (by omega)]
        · obtain ⟨j, hj, hget, scj, htj, hzv⟩ := hw₀ hw
          refine ⟨j, by simp; omega, by rw [List.getElem?_append_left hj]; exact hget, scj, ?_, hzv⟩
          rwa [List.take_append_of_le_length (by omega)]
      | ext v =>
        have hv_pos : 0 < v := hop_pos
        have hno_lt : sc₀.I.any (fun m => decide (m < v)) = false := by
          by_contra htrue
          have hex_lt : ∃ m ∈ sc₀.I, m < v := by simpa [List.any_eq_true] using htrue
          rcases hex_lt with ⟨m, hmI, hmv⟩
          obtain ⟨i, hi, hget, hbd⟩ := hI₀ m hmI
          have hσi : σ'[i]? = some (.ins m) := by
            rw [hsplit₀, List.getElem?_append_left hi]; exact hget
          have hσk : σ'[p₀.length]? = some (.ext v) := by
            rw [hsplit₀]; simp
          have hdrop_take : (σ'.drop (i + 1)).take (p₀.length - (i + 1)) = p₀.drop (i + 1) := by
            have h1 : σ'.drop (i + 1) = p₀.drop (i + 1) ++ (PQOp.ext v :: suff) := by
              rw [hsplit₀, List.drop_append_of_le_length (by omega)]
            rw [h1, List.take_append_of_le_length (by simp)]
            have hlen : (p₀.drop (i + 1)).length = p₀.length - (i + 1) := List.length_drop
            rw [← hlen, List.take_length]
          have hcond1 := hloc.1 i p₀.length m v hi hmv hσi hσk
          rw [hdrop_take] at hcond1
          have hc1 : 1 ≤ sc₀.I.count m := List.count_pos_iff.mpr hmI
          omega
        by_cases hvI : v ∈ sc₀.I
        · have hstep : subCheckStep sc₀ (PQOp.ext v) =
              some { sc₀ with w := max sc₀.w v, I := sc₀.I.erase v } := by
            simp [subCheckStep, hv_pos, hno_lt, hvI]
          have hrun₁ : subCheckRun (some subCheckInit) (p₀ ++ [PQOp.ext v]) =
              some { sc₀ with w := max sc₀.w v, I := sc₀.I.erase v } := by
            rw [subCheckRun_append, hrun₀]; exact hstep
          refine ⟨{ sc₀ with w := max sc₀.w v, I := sc₀.I.erase v }, hrun₁, ?_, ?_, ?_⟩
          · intro m hm
            have hc_pos : 1 ≤ (sc₀.I.erase v).count m := List.count_pos_iff.mpr hm
            rw [list_count_erase] at hc_pos
            have hv_cnt1 : 1 ≤ sc₀.I.count v := List.count_pos_iff.mpr hvI
            have hm₀ : m ∈ sc₀.I := by
              by_cases hmv : m = v
              · subst hmv; exact hvI
              · rw [ite_ff hmv] at hc_pos; exact List.count_pos_iff.mp hc_pos
            obtain ⟨i, hi, hget, hbd⟩ := hI₀ m hm₀
            refine ⟨i, by simp; omega, by rw [List.getElem?_append_left hi]; exact hget, ?_⟩
            have hdrop : (p₀ ++ [PQOp.ext v]).drop (i + 1) = p₀.drop (i + 1) ++ [PQOp.ext v] := by
              rw [List.drop_append_of_le_length (by omega)]
            dsimp only
            rw [hdrop, opCnt_append, opCnt_singleton_ext, list_count_erase]
            by_cases hmv : m = v
            · subst hmv; simp only [↓reduceIte]; omega
            · simp only [hmv, ↓reduceIte, Ne.symm hmv]; omega
          · intro hf
            obtain ⟨j, hj, hget, scj, htj, hzv⟩ := hf₀ hf
            refine ⟨j, by simp; omega, by rw [List.getElem?_append_left hj]; exact hget, scj, ?_, hzv⟩
            rwa [List.take_append_of_le_length (by omega)]
          · intro hw
            by_cases hle : v ≤ sc₀.w
            · have hmx : max sc₀.w v = sc₀.w := max_eq_left hle
              rw [hmx] at hw ⊢
              obtain ⟨j, hj, hget, scj, htj, hzv⟩ := hw₀ hw
              refine ⟨j, by simp; omega, by rw [List.getElem?_append_left hj]; exact hget,
                scj, ?_, hzv⟩
              rwa [List.take_append_of_le_length (by omega)]
            · have hlt_w : sc₀.w < v := Nat.lt_of_not_le hle
              have hmx : max sc₀.w v = v := max_eq_right hlt_w.le
              rw [hmx]
              refine ⟨p₀.length, by simp, by simp, { sc₀ with w := v, I := sc₀.I.erase v }, ?_, ?_⟩
              · have htake : (p₀ ++ [PQOp.ext v]).take (p₀.length + 1) =
                    p₀ ++ [PQOp.ext v] := by
                  rw [show p₀.length + 1 = (p₀ ++ [PQOp.ext v]).length by simp, List.take_length]
                rw [htake, hrun₁, hmx]
              · intro z hz
                have hz_not : z ∉ sc₀.I := fun hzm => by
                  have hbad : sc₀.I.any (fun m => decide (m < v)) = true :=
                    List.any_eq_true.mpr ⟨z, hzm, decide_eq_true hz⟩
                  rw [hno_lt] at hbad; cases hbad
                rw [list_count_erase, ite_ff hz.ne, List.count_eq_zero.mpr hz_not]
        · have hnot_fw : ¬ v < max sc₀.f sc₀.w := by
            intro hlt_fw
            have hex_u : ∃ j < p₀.length, p₀[j]? = some (.ext (max sc₀.f sc₀.w)) ∧
                ∃ scj, subCheckRun (some subCheckInit) (p₀.take (j + 1)) = some scj ∧
                ∀ z < max sc₀.f sc₀.w, scj.I.count z = 0 := by
              rcases le_max_iff.mp (le_refl (max sc₀.f sc₀.w)) with hf_ge | hw_ge
              · have hm_eq : max sc₀.f sc₀.w = sc₀.f := by omega
                rw [hm_eq]; exact hf₀ (lt_of_le_of_lt (Nat.zero_le v) (hm_eq ▸ hlt_fw))
              · have hm_eq : max sc₀.f sc₀.w = sc₀.w := by omega
                rw [hm_eq]; exact hw₀ (lt_of_le_of_lt (Nat.zero_le v) (hm_eq ▸ hlt_fw))
            rcases hex_u with ⟨j, hj, hget, scj, htj, hzv⟩
            let u := max sc₀.f sc₀.w
            have hσj : σ'[j]? = some (.ext u) := by
              rw [hsplit₀, List.getElem?_append_left hj]; exact hget
            have hσk : σ'[p₀.length]? = some (.ext v) := by
              rw [hsplit₀]; simp
            have hdrop_take : (σ'.drop (j + 1)).take (p₀.length - (j + 1)) = p₀.drop (j + 1) := by
              have h1 : σ'.drop (j + 1) = p₀.drop (j + 1) ++ (PQOp.ext v :: suff) := by
                rw [hsplit₀, List.drop_append_of_le_length (by omega)]
              rw [h1, List.take_append_of_le_length (by simp)]
              have hlen : (p₀.drop (j + 1)).length = p₀.length - (j + 1) := List.length_drop
              rw [← hlen, List.take_length]
            have hcond2 := hloc.2 j p₀.length u v hj hlt_fw hσj hσk
            rw [hdrop_take] at hcond2
            have hp₀_split : p₀ = p₀.take (j + 1) ++ p₀.drop (j + 1) :=
              (List.take_append_drop (j + 1) p₀).symm
            have hrun_split : subCheckRun (some scj) (p₀.drop (j + 1)) = some sc₀ := by
              have h := hrun₀
              conv_lhs at h => rw [hp₀_split, subCheckRun_append, htj]
              exact h
            have hdiff := subCheckRun_I_cnt_ge (p₀.drop (j + 1)) scj sc₀ hrun_split v
            have hzv_v : scj.I.count v = 0 := hzv v hlt_fw
            have hsc₀_v : sc₀.I.count v = 0 := List.count_eq_zero.mpr hvI
            omega
          have hstep : subCheckStep sc₀ (PQOp.ext v) =
              some { sc₀ with f := v, E := sc₀.E ++ [v] } := by
            simp [subCheckStep, hv_pos, hno_lt, hvI, hnot_fw]
          have hrun₁ : subCheckRun (some subCheckInit) (p₀ ++ [PQOp.ext v]) =
              some { sc₀ with f := v, E := sc₀.E ++ [v] } := by
            rw [subCheckRun_append, hrun₀]; exact hstep
          refine ⟨{ sc₀ with f := v, E := sc₀.E ++ [v] }, hrun₁, ?_, ?_, ?_⟩
          · intro m hm
            obtain ⟨i, hi, hget, hbd⟩ := hI₀ m hm
            refine ⟨i, by simp; omega, by rw [List.getElem?_append_left hi]; exact hget, ?_⟩
            have hdrop : (p₀ ++ [PQOp.ext v]).drop (i + 1) = p₀.drop (i + 1) ++ [PQOp.ext v] := by
              rw [List.drop_append_of_le_length (by omega)]
            have hm_ne_v : m ≠ v := fun h => by
              subst h; exact hvI hm
            dsimp only
            rw [hdrop, opCnt_append, opCnt_singleton_ext, ite_ff (Ne.symm hm_ne_v)]; omega
          · intro _
            refine ⟨p₀.length, by simp, by simp, { sc₀ with f := v, E := sc₀.E ++ [v] }, ?_, ?_⟩
            · have htake : (p₀ ++ [PQOp.ext v]).take (p₀.length + 1) =
                  p₀ ++ [PQOp.ext v] := by
                rw [show p₀.length + 1 = (p₀ ++ [PQOp.ext v]).length by simp, List.take_length]
              rw [htake, hrun₁]
            · intro z hz
              have hz_not : z ∉ sc₀.I := fun hzm => by
                have hbad : sc₀.I.any (fun m => decide (m < v)) = true :=
                  List.any_eq_true.mpr ⟨z, hzm, decide_eq_true hz⟩
                rw [hno_lt] at hbad; cases hbad
              exact List.count_eq_zero.mpr hz_not
          · intro hw
            obtain ⟨j, hj, hget, scj, htj, hzv⟩ := hw₀ hw
            refine ⟨j, by simp; omega, by rw [List.getElem?_append_left hj]; exact hget, scj, ?_, hzv⟩
            rwa [List.take_append_of_le_length (by omega)]
  obtain ⟨sc, hrun, _⟩ := hpref σ' [] (List.append_nil _).symm
  exact ⟨sc, hrun⟩

private theorem pqRun_ins_list (M₀ : Multiset Nat) (l : List Nat) (hl : ∀ u ∈ l, 0 < u) :
    pqRun (some M₀) (l.map PQOp.ins) = some (M₀ + Multiset.ofList l) := by
  induction l generalizing M₀ with
  | nil => simp [pqRun]
  | cons u l ih =>
    have hu : 0 < u := hl u (List.mem_cons_self ..)
    have htl : ∀ v ∈ l, 0 < v := fun v hv => hl v (List.mem_cons_of_mem _ hv)
    simp only [List.map_cons, pqRun, List.foldl_cons, pqStep, hu, ↓reduceIte]
    rw [show List.foldl pqStep (some (u ::ₘ M₀)) (l.map PQOp.ins) =
        pqRun (some (u ::ₘ M₀)) (l.map PQOp.ins) from rfl, ih (u ::ₘ M₀) htl]
    congr 1
    ext x
    by_cases hxu : x = u
    · subst hxu; simp; omega
    · simp [hxu, Ne.symm hxu]

private theorem pqRun_ext_list :
    ∀ (E : List Nat) (M₀ : Multiset Nat),
      E.Pairwise (· ≤ ·) → (∀ x, E.count x ≤ M₀.count x) →
      (∀ e ∈ E, ∀ y, y ∈ M₀ → E.count y < M₀.count y → e ≤ y) →
      pqRun (some M₀) (E.map PQOp.ext) = some (M₀ - Multiset.ofList E) := by
  intro E
  induction E with
  | nil => intro M₀ _ _ _; simp [pqRun]
  | cons e E ih =>
    intro M₀ hpw hle hmin
    have hc_e : 1 ≤ M₀.count e := by
      have h1 : 1 ≤ (e :: E).count e := by simp
      exact le_trans h1 (hle e)
    have he_M₀ : e ∈ M₀ := Multiset.count_pos.mp hc_e
    have hall_le : ∀ y ∈ M₀, e ≤ y := by
      intro y hyM
      by_cases hlt : (e :: E).count y < M₀.count y
      · exact hmin e (List.mem_cons_self ..) y hyM hlt
      · have hc_y : 1 ≤ (e :: E).count y := by
          have := Multiset.count_pos.mpr hyM
          have := hle y
          omega
        have hy_mem : y ∈ e :: E := List.count_pos_iff.mp hc_y
        rcases List.mem_cons.mp hy_mem with rfl | hyE
        · exact le_rfl
        · exact (List.pairwise_cons.mp hpw).1 y hyE
    have hstep : pqStep (some M₀) (.ext e) = some (M₀.erase e) :=
      pqStep_ext_some he_M₀ hall_le
    simp only [List.map_cons, pqRun, List.foldl_cons, hstep]
    have hrec := ih (M₀.erase e) (List.pairwise_cons.mp hpw).2
      (fun x => by
        by_cases hxe : x = e
        · subst hxe; rw [Multiset.count_erase_self]; have := hle x; rw [List.count_cons_self] at this; omega
        · rw [Multiset.count_erase_of_ne hxe]; have := hle x; simpa [Ne.symm hxe] using this)
      (fun e' he' y hy hlt => by
        have hlt' : (e :: E).count y < M₀.count y := by
          by_cases hye : y = e
          · subst hye
            rw [Multiset.count_erase_self] at hlt
            rw [List.count_cons_self]
            omega
          · rw [Multiset.count_erase_of_ne hye] at hlt
            simpa [Ne.symm hye] using hlt
        exact hmin e' (List.mem_cons_of_mem _ he') y (Multiset.mem_of_mem_erase hy) hlt')
    rw [show List.foldl pqStep (some (M₀.erase e)) (E.map PQOp.ext) =
        pqRun (some (M₀.erase e)) (E.map PQOp.ext) from rfl, hrec]
    congr 1
    ext x
    simp only [Multiset.count_sub, Multiset.coe_count, List.count_cons, beq_iff_eq]
    by_cases hxe : x = e
    · subst hxe; simp [Multiset.count_erase_self]; omega
    · simp [Multiset.count_erase_of_ne hxe, Ne.symm hxe]

private theorem pqRun_implies_subCheck {M₀ : Multiset Nat} (hM₀ : ∀ v ∈ M₀, 1 ≤ v) :
    ∀ (p : List PQOp) (_ : ∀ op ∈ p, 1 ≤ op.val) (M : Multiset Nat),
      pqRun (some M₀) p = some M →
      ∃ sc : SubCheckState, subCheckRun (some subCheckInit) p = some sc ∧
        (∀ x, M.count x + sc.E.count x = M₀.count x + sc.I.count x) ∧
        (∀ x, sc.I.count x ≤ M.count x) ∧
        (∀ v < max sc.f sc.w, M.count v = sc.I.count v) ∧
        sc.E.Pairwise (· ≤ ·) ∧ (∀ e ∈ sc.E, e ≤ sc.f) ∧
        (∀ e ∈ sc.E, 1 ≤ e) ∧ (∀ u ∈ sc.I, 1 ≤ u) ∧ (0 < sc.w → 1 ≤ sc.w) ∧
        sc.E.length + (if 0 < sc.w then 2 else 0) + sc.I.length ≤ p.length := by
  intro p
  induction p using List.reverseRecOn with
  | nil =>
    intro _ M hM
    cases hM
    exact ⟨subCheckInit, rfl, fun _ => rfl, fun _ => Nat.zero_le _, fun _ hv => by simp [subCheckInit] at hv,
      by simp [subCheckInit], fun _ he => by simp [subCheckInit] at he,
      fun _ he => by simp [subCheckInit] at he, fun _ hu => by simp [subCheckInit] at hu,
      fun hw => by simp [subCheckInit] at hw, le_rfl⟩
  | append_singleton p₀ op ih =>
    intro hp M hM
    rw [pqRun_append] at hM
    cases h₀ : pqRun (some M₀) p₀ with
    | none => rw [h₀, pqRun_none] at hM; cases hM
    | some M_mid =>
      rw [h₀] at hM
      have hp₀ : ∀ o ∈ p₀, 1 ≤ o.val := fun o ho => hp o (List.mem_append_left _ ho)
      have hop : 1 ≤ op.val := hp op (by simp)
      obtain ⟨sc₀, hrun₀, hcnt, hI_le, hlt_eq, hE_pw, hE_f, hE1, hI1, hw1, hlen⟩ := ih hp₀ M_mid h₀
      have hM_mid_pos : ∀ w ∈ M_mid, 1 ≤ w := pqRun_pos_invariant p₀ hp₀ M₀ hM₀ M_mid h₀
      cases op with
      | ins u =>
        have hpos : 0 < u := hop
        simp only [pqRun, List.foldl_cons, List.foldl_nil, pqStep, hpos, ↓reduceIte] at hM
        cases hM
        have hstep : subCheckStep sc₀ (.ins u) = some { sc₀ with I := u :: sc₀.I } := by
          simp [subCheckStep, hpos]
        refine ⟨{ sc₀ with I := u :: sc₀.I }, ?_, ?_, ?_, ?_, hE_pw, hE_f, hE1, ?_, hw1, ?_⟩
        · rw [subCheckRun_append, hrun₀]; exact hstep
        · intro x; dsimp only; simp only [Multiset.count_cons, List.count_cons, beq_iff_eq]
          have := hcnt x; split_ifs <;> omega
        · intro x; dsimp only; simp only [Multiset.count_cons, List.count_cons, beq_iff_eq]
          have := hI_le x; split_ifs <;> omega
        · intro v hv
          dsimp only
          simp only [List.count_cons, beq_iff_eq]
          by_cases hvu : u = v
          · subst hvu; simp [hlt_eq u hv]
          · simp [hvu, Ne.symm hvu, hlt_eq v hv]
        · intro z hz; rcases List.mem_cons.mp hz with rfl | hz₀; exact hpos; exact hI1 z hz₀
        · dsimp only; simp only [List.length_cons, List.length_append] at hlen ⊢; omega
      | ext v =>
        have hpos : 0 < v := hop
        by_cases hv_good : v ∈ M_mid ∧ ∀ w ∈ M_mid, v ≤ w
        · rw [pqRun, List.foldl_cons, List.foldl_nil, pqStep_ext_some hv_good.1 hv_good.2] at hM
          cases hM
          have hno_lt : sc₀.I.any (fun m => decide (m < v)) = false := by
            by_contra htrue
            have h1 : sc₀.I.any (fun m => decide (m < v)) = true := Bool.eq_true_of_not_eq_false htrue
            rcases List.any_eq_true.mp h1 with ⟨m, hmI, hmv⟩
            have hm_pos : 1 ≤ sc₀.I.count m := List.count_pos_iff.mpr hmI
            have hmM : m ∈ M_mid := Multiset.count_pos.mp (lt_of_lt_of_le hm_pos (hI_le m))
            exact Nat.not_le.mpr (of_decide_eq_true hmv) (hv_good.2 m hmM)
          by_cases hvI : v ∈ sc₀.I
          · have hstep : subCheckStep sc₀ (.ext v) =
                some { sc₀ with w := max sc₀.w v, I := sc₀.I.erase v } := by
              simp [subCheckStep, hpos, hno_lt, hvI]
            refine ⟨{ sc₀ with w := max sc₀.w v, I := sc₀.I.erase v }, ?_, ?_, ?_, ?_,
              hE_pw, hE_f, hE1, ?_, ?_, ?_⟩
            · rw [subCheckRun_append, hrun₀]; exact hstep
            · intro x
              dsimp only
              rw [list_count_erase]
              by_cases hxv : x = v
              · subst hxv
                have h1 : 1 ≤ sc₀.I.count x := List.count_pos_iff.mpr hvI
                have h2 : 1 ≤ M_mid.count x := le_trans h1 (hI_le x)
                rw [Multiset.count_erase_self, ite_tt rfl]
                have := hcnt x; omega
              · rw [Multiset.count_erase_of_ne hxv, ite_ff hxv]; exact hcnt x
            · intro x
              dsimp only
              rw [list_count_erase]
              by_cases hxv : x = v
              · subst hxv; rw [Multiset.count_erase_self, ite_tt rfl]; have := hI_le x; omega
              · rw [Multiset.count_erase_of_ne hxv, ite_ff hxv]; exact hI_le x
            · intro z hz
              dsimp only at hz ⊢
              rw [list_count_erase]
              by_cases hzv : z = v
              · subst hzv
                rw [Multiset.count_erase_self, ite_tt rfl]
                rcases lt_max_iff.mp hz with h1 | h2
                · rw [hlt_eq z (lt_max_of_lt_left h1)]
                · rcases lt_max_iff.mp h2 with h2a | h2b
                  · rw [hlt_eq z (lt_max_of_lt_right h2a)]
                  · exact absurd h2b (Nat.lt_irrefl z)
              · rw [Multiset.count_erase_of_ne hzv, ite_ff hzv]
                rcases Nat.lt_or_gt_of_ne hzv with hlt_v | hgt_v
                · have hcM : M_mid.count z = 0 := Multiset.count_eq_zero.mpr (fun hm =>
                    Nat.not_le.mpr hlt_v (hv_good.2 z hm))
                  have hcI : sc₀.I.count z = 0 := by have := hI_le z; omega
                  rw [hcM, hcI]
                · have hz_old : z < max sc₀.f sc₀.w := by
                    rcases lt_max_iff.mp hz with h1 | h2
                    · exact lt_max_of_lt_left h1
                    · rcases lt_max_iff.mp h2 with h2a | h2b
                      · exact lt_max_of_lt_right h2a
                      · omega
                  exact hlt_eq z hz_old
            · intro u hu
              dsimp only at hu
              have hv_cnt1 : 1 ≤ sc₀.I.count v := List.count_pos_iff.mpr hvI
              have hu₀ : u ∈ sc₀.I := by
                have hc : 1 ≤ (sc₀.I.erase v).count u := List.count_pos_iff.mpr hu
                rw [list_count_erase] at hc
                by_cases huv : u = v
                · subst huv; exact hvI
                · rw [ite_ff huv] at hc; exact List.count_pos_iff.mp hc
              exact hI1 u hu₀
            · intro _; dsimp only; exact le_trans hpos (le_max_right _ _)
            · dsimp only
              have hI_len : (sc₀.I.erase v).length = sc₀.I.length - 1 := List.length_erase_of_mem hvI
              have hI_pos : 1 ≤ sc₀.I.length := List.length_pos_iff_exists_mem.mpr ⟨v, hvI⟩
              have hmw_pos : 0 < max sc₀.w v := Nat.lt_of_lt_of_le hpos (le_max_right _ _)
              rw [ite_tt hmw_pos, hI_len]
              simp only [List.length_append, List.length_singleton] at hlen ⊢
              by_cases hw0 : 0 < sc₀.w
              · simp only [hw0, ↓reduceIte] at hlen; omega
              · simp only [hw0, ↓reduceIte] at hlen; omega
          · have hnot_fw : ¬ v < max sc₀.f sc₀.w := by
              intro hlt
              have hm_eq := hlt_eq v hlt
              have hcI : sc₀.I.count v = 0 := List.count_eq_zero.mpr hvI
              have hcM : 1 ≤ M_mid.count v := Multiset.count_pos.mpr hv_good.1
              omega
            have hstep : subCheckStep sc₀ (.ext v) =
                some { sc₀ with f := v, E := sc₀.E ++ [v] } := by
              simp [subCheckStep, hpos, hno_lt, hvI, hnot_fw]
            refine ⟨{ sc₀ with f := v, E := sc₀.E ++ [v] }, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hI1, hw1, ?_⟩
            · rw [subCheckRun_append, hrun₀]; exact hstep
            · intro x
              dsimp only
              by_cases hxv : x = v
              · subst hxv
                rw [Multiset.count_erase_self, List.count_append, List.count_singleton]
                have h1 : 1 ≤ M_mid.count x := Multiset.count_pos.mpr hv_good.1
                simp only [beq_self_eq_true, ↓reduceIte]
                have := hcnt x; omega
              · rw [Multiset.count_erase_of_ne hxv, List.count_append, List.count_singleton]
                simp [Ne.symm hxv, hcnt x]
            · intro x
              dsimp only
              by_cases hxv : x = v
              · subst hxv
                rw [Multiset.count_erase_self]
                have hc0 : sc₀.I.count x = 0 := List.count_eq_zero.mpr hvI
                omega
              · rw [Multiset.count_erase_of_ne hxv]; exact hI_le x
            · intro z hz
              dsimp only at hz ⊢
              have hzv : z < v := by
                rcases lt_max_iff.mp hz with h1 | h2
                · exact h1
                · exact lt_of_lt_of_le h2 (le_trans (le_max_right _ _) (Nat.le_of_not_lt hnot_fw))
              have hcM : (M_mid.erase v).count z = 0 := Multiset.count_eq_zero.mpr (fun hm =>
                Nat.not_le.mpr hzv (hv_good.2 z (Multiset.mem_of_mem_erase hm)))
              have hcI : sc₀.I.count z = 0 := by
                have hlt1 : M_mid.count z = 0 := Multiset.count_eq_zero.mpr (fun hm =>
                  Nat.not_le.mpr hzv (hv_good.2 z hm))
                have := hI_le z; omega
              rw [hcM, hcI]
            · dsimp only; rw [List.pairwise_append]
              exact ⟨hE_pw, by simp, fun a ha b hb => by
                simp only [List.mem_singleton] at hb; subst hb
                exact le_trans (hE_f a ha) (le_trans (le_max_left _ _) (Nat.le_of_not_lt hnot_fw))⟩
            · intro e he
              dsimp only at he ⊢
              simp only [List.mem_append, List.mem_singleton] at he
              rcases he with he₀ | rfl
              · exact le_trans (hE_f e he₀) (le_trans (le_max_left _ _) (Nat.le_of_not_lt hnot_fw))
              · exact le_rfl
            · intro e he
              dsimp only at he
              simp only [List.mem_append, List.mem_singleton] at he
              rcases he with he₀ | rfl
              · exact hE1 e he₀
              · exact hpos
            · dsimp only; simp only [List.length_append, List.length_singleton] at hlen ⊢; omega
        · rw [pqRun, List.foldl_cons, List.foldl_nil, pqStep_ext_none hv_good] at hM
          cases hM

/-- Monotonicity of `E`, `f`, and `w` across any successful `subCheckRun`. -/
theorem subCheck_E_mono_bound :
    ∀ (q : List PQOp) (sc₀ sc₁ : SubCheckState),
      subCheckRun (some sc₀) q = some sc₁ →
      ∃ E_rem : List Nat, sc₁.E = sc₀.E ++ E_rem ∧
        (∀ e ∈ E_rem, max sc₀.f sc₀.w ≤ e) ∧
        sc₀.f ≤ sc₁.f ∧ sc₀.w ≤ sc₁.w ∧
        E_rem.Pairwise (· ≤ ·) ∧ (E_rem ≠ [] → ∀ e ∈ E_rem, e ≤ sc₁.f) := by
  intro q
  induction q with
  | nil =>
    intro sc₀ sc₁ h
    cases h
    exact ⟨[], by simp, fun _ he => by simp at he, le_rfl, le_rfl, by simp, fun h => absurd rfl h⟩
  | cons op q ih =>
    intro sc₀ sc₁ h
    simp only [subCheckRun, List.foldl_cons, Option.bind_some] at h
    cases hst : subCheckStep sc₀ op with
    | none => rw [hst] at h; change subCheckRun none q = some sc₁ at h; rw [subCheckRun_none] at h; cases h
    | some sc_mid =>
      rw [hst] at h
      obtain ⟨E_rem, hE, hge, hf, hw, hpw, hle_f⟩ := ih sc_mid sc₁ h
      cases op with
      | ins u =>
        simp only [subCheckStep] at hst
        split_ifs at hst with hu
        cases hst
        exact ⟨E_rem, hE, hge, hf, hw, hpw, hle_f⟩
      | ext v =>
        simp only [subCheckStep] at hst
        split_ifs at hst with hv hlt hmem hfw
        · cases hst
          refine ⟨E_rem, hE, fun e he => le_trans (max_le_max_left _ (le_max_left _ _)) (hge e he),
            hf, le_trans (le_max_left _ _) hw, hpw, hle_f⟩
        · cases hst
          dsimp only at hE hge hf hw
          have hge_v : max sc₀.f sc₀.w ≤ v := Nat.le_of_not_lt hfw
          refine ⟨v :: E_rem, by simpa [List.append_assoc] using hE, ?_,
            le_trans (le_trans (le_max_left _ _) hge_v) hf, hw, ?_, ?_⟩
          · intro e he
            rcases List.mem_cons.mp he with rfl | he'
            · exact hge_v
            · exact le_trans hge_v (le_trans (le_max_left v sc₀.w) (hge e he'))
          · rw [List.pairwise_cons]
            exact ⟨fun e he => le_trans (le_max_left v sc₀.w) (hge e he), hpw⟩
          · intro _ e he
            rcases List.mem_cons.mp he with rfl | he'
            · exact hf
            · exact hle_f (fun h0 => by rw [h0] at he'; simp at he') e he'

/-- Key-property preservation across any successful `subCheckRun`. -/
theorem subCheck_keys_prop (P : Nat → Prop) :
    ∀ (l : List PQOp) (sc₀ sc₁ : SubCheckState),
      subCheckRun (some sc₀) l = some sc₁ →
      (∀ op ∈ l, P op.val) →
      (∀ e ∈ sc₀.E, P e) → (∀ u ∈ sc₀.I, P u) → (0 < sc₀.w → P sc₀.w) →
      (∀ e ∈ sc₁.E, P e) ∧ (∀ u ∈ sc₁.I, P u) ∧ (0 < sc₁.w → P sc₁.w) := by
  intro l
  induction l with
  | nil => intro _ _ h _ hE hI hw; cases h; exact ⟨hE, hI, hw⟩
  | cons op l ih =>
    intro sc₀ sc₁ h hl hE hI hw
    have hop : P op.val := hl op (List.mem_cons_self ..)
    have htl : ∀ o ∈ l, P o.val := fun o ho => hl o (List.mem_cons_of_mem _ ho)
    simp only [subCheckRun, List.foldl_cons, Option.bind_some] at h
    cases hst : subCheckStep sc₀ op with
    | none => rw [hst] at h; change subCheckRun none l = some sc₁ at h; rw [subCheckRun_none] at h; cases h
    | some sc_mid =>
      rw [hst] at h
      apply ih sc_mid sc₁ h htl
      · cases op with
        | ins _ => simp only [subCheckStep] at hst; split_ifs at hst; cases hst; exact hE
        | ext v =>
          simp only [subCheckStep] at hst
          split_ifs at hst with _ _ _ _ <;> cases hst
          · exact hE
          · intro e he
            dsimp only at he
            simp only [List.mem_append, List.mem_singleton] at he
            rcases he with he₀ | rfl
            · exact hE e he₀
            · exact hop
      · cases op with
        | ins u =>
          simp only [subCheckStep] at hst; split_ifs at hst; cases hst
          intro z hz
          dsimp only at hz
          rcases List.mem_cons.mp hz with rfl | hz₀
          · exact hop
          · exact hI z hz₀
        | ext v =>
          simp only [subCheckStep] at hst
          split_ifs at hst with _ _ hvI _ <;> cases hst
          · intro u hu
            dsimp only at hu
            have hv_cnt1 : 1 ≤ sc₀.I.count v := List.count_pos_iff.mpr hvI
            have hu₀ : u ∈ sc₀.I := by
              have hc : 1 ≤ (sc₀.I.erase v).count u := List.count_pos_iff.mpr hu
              rw [list_count_erase] at hc
              by_cases huv : u = v
              · subst huv; exact hvI
              · rw [ite_ff huv] at hc; exact List.count_pos_iff.mp hc
            exact hI u hu₀
          · exact hI
      · cases op with
        | ins _ => simp only [subCheckStep] at hst; split_ifs at hst; cases hst; exact hw
        | ext v =>
          simp only [subCheckStep] at hst
          split_ifs at hst with _ _ _ _ <;> cases hst
          · intro hmw
            dsimp only at hmw ⊢
            rcases le_max_iff.mp (le_refl (max sc₀.w v)) with hw_ge | hv_ge
            · have : max sc₀.w v = sc₀.w := by omega
              rw [this]; exact hw (this ▸ hmw)
            · have : max sc₀.w v = v := by omega
              rw [this]; exact hop
          · exact hw

/-- Structural invariants (`E` sorted, `E ≤ f`, buffer length bound) for `subCheckRun`. -/
theorem subCheckRun_invs :
    ∀ (l : List PQOp) (sc₀ sc₁ : SubCheckState),
      subCheckRun (some sc₀) l = some sc₁ →
      sc₀.E.Pairwise (· ≤ ·) → (∀ e ∈ sc₀.E, e ≤ sc₀.f) →
      sc₀.E.length + (if 0 < sc₀.w then 2 else 0) + sc₀.I.length ≤ l.length +
        (sc₀.E.length + (if 0 < sc₀.w then 2 else 0) + sc₀.I.length) ∧
      sc₁.E.Pairwise (· ≤ ·) ∧ (∀ e ∈ sc₁.E, e ≤ sc₁.f) ∧
      sc₁.E.length + (if 0 < sc₁.w then 2 else 0) + sc₁.I.length ≤
        l.length + (sc₀.E.length + (if 0 < sc₀.w then 2 else 0) + sc₀.I.length) := by
  intro l
  induction l with
  | nil =>
    intro sc₀ sc₁ h hpw hle
    cases h
    exact ⟨Nat.le_add_left _ _, hpw, hle, Nat.le_add_left _ _⟩
  | cons op l ih =>
    intro sc₀ sc₁ h hpw hle
    simp only [subCheckRun, List.foldl_cons, Option.bind_some] at h
    cases hst : subCheckStep sc₀ op with
    | none => rw [hst] at h; change subCheckRun none l = some sc₁ at h; rw [subCheckRun_none] at h; cases h
    | some sc_mid =>
      rw [hst] at h
      have hmid_step : sc_mid.E.Pairwise (· ≤ ·) ∧ (∀ e ∈ sc_mid.E, e ≤ sc_mid.f) ∧
          sc_mid.E.length + (if 0 < sc_mid.w then 2 else 0) + sc_mid.I.length ≤
            1 + (sc₀.E.length + (if 0 < sc₀.w then 2 else 0) + sc₀.I.length) := by
        cases op with
        | ins u =>
          simp only [subCheckStep] at hst; split_ifs at hst; cases hst
          exact ⟨hpw, hle, by simp; omega⟩
        | ext v =>
          simp only [subCheckStep] at hst
          split_ifs at hst with hv hlt hvI hfw <;> cases hst
          · dsimp only
            have hIlen : (sc₀.I.erase v).length = sc₀.I.length - 1 := List.length_erase_of_mem hvI
            have hIpos : 1 ≤ sc₀.I.length := List.length_pos_iff_exists_mem.mpr ⟨v, hvI⟩
            rw [hIlen]
            refine ⟨hpw, hle, ?_⟩
            by_cases hw0 : 0 < sc₀.w <;> by_cases hmw : 0 < max sc₀.w v <;>
              simp only [hw0, hmw, ↓reduceIte] <;> omega
          · refine ⟨List.pairwise_append.mpr ⟨hpw, by simp, fun a ha b hb => ?_⟩, ?_, by simp; omega⟩
            · simp only [List.mem_singleton] at hb; subst hb
              exact le_trans (hle a ha) (le_trans (le_max_left _ _) (Nat.le_of_not_lt hfw))
            · intro e he; simp only [List.mem_append, List.mem_singleton] at he
              rcases he with he₀ | rfl
              · exact le_trans (hle e he₀) (le_trans (le_max_left _ _) (Nat.le_of_not_lt hfw))
              · exact le_rfl
      obtain ⟨_, hpw₁, hle₁, hlen₁⟩ := ih sc_mid sc₁ h hmid_step.1 hmid_step.2.1
      refine ⟨Nat.le_add_left _ _, hpw₁, hle₁, ?_⟩
      simp only [List.length_cons]
      omega

private theorem pqRun_ext_list_last_ge :
    ∀ (E : List Nat) (M₀ M_E : Multiset Nat),
      pqRun (some M₀) (E.map PQOp.ext) = some M_E →
      ∀ e, E.getLast? = some e → ∀ y ∈ M_E, e ≤ y := by
  intro E
  induction E with
  | nil => intro _ _ _ _ h; simp at h
  | cons a E ih =>
    intro M₀ M_E hrun e hlast y hy
    simp only [List.map_cons, pqRun, List.foldl_cons] at hrun
    cases hst : pqStep (some M₀) (.ext a) with
    | none => rw [hst] at hrun; change pqRun none _ = some M_E at hrun; rw [pqRun_none] at hrun; cases hrun
    | some M_mid =>
      rw [hst] at hrun
      by_cases hc : a ∈ M₀ ∧ ∀ v ∈ M₀, a ≤ v
      · rw [pqStep_ext_some hc.1 hc.2] at hst
        cases hst
        cases E with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          subst hlast
          simp only [List.map_nil, List.foldl_nil, Option.some.injEq] at hrun
          subst hrun
          exact hc.2 y (Multiset.mem_of_mem_erase hy)
        | cons b E' =>
          have hlast' : (b :: E').getLast? = some e := by simpa using hlast
          exact ih (M₀.erase a) M_E hrun e hlast' y hy
      · rw [pqStep_ext_none hc] at hst; cases hst

/-- The last element of `E` equals `f` (and `E = []` implies `f = 0`) after `subCheckRun`. -/
theorem subCheck_E_last_eq_f :
    ∀ (p : List PQOp) (sc₀ sc₁ : SubCheckState),
      subCheckRun (some sc₀) p = some sc₁ →
      (∀ e, sc₀.E.getLast? = some e → e = sc₀.f) →
      (sc₀.E = [] → sc₀.f = 0) →
      (∀ e, sc₁.E.getLast? = some e → e = sc₁.f) ∧ (sc₁.E = [] → sc₁.f = 0) := by
  intro p
  induction p with
  | nil => intro _ _ h h1 h2; cases h; exact ⟨h1, h2⟩
  | cons op p ih =>
    intro sc₀ sc₁ h h1 h2
    simp only [subCheckRun, List.foldl_cons, Option.bind_some] at h
    cases hst : subCheckStep sc₀ op with
    | none => rw [hst] at h; change subCheckRun none p = some sc₁ at h; rw [subCheckRun_none] at h; cases h
    | some sc_mid =>
      rw [hst] at h
      apply ih sc_mid sc₁ h
      · cases op with
        | ins _ => simp only [subCheckStep] at hst; split_ifs at hst; cases hst; exact h1
        | ext v =>
          simp only [subCheckStep] at hst
          split_ifs at hst with _ _ _ _ <;> cases hst
          · exact h1
          · intro e he
            rw [List.getLast?_append_of_ne_nil _ (by simp)] at he
            simp only [List.getLast?_singleton, Option.some.injEq] at he
            exact he.symm
      · cases op with
        | ins _ => simp only [subCheckStep] at hst; split_ifs at hst; cases hst; exact h2
        | ext v =>
          simp only [subCheckStep] at hst
          split_ifs at hst with _ _ _ _ <;> cases hst
          · exact h2
          · intro he; simp at he

private theorem pqRun_subCheck_prefix_sim (M_E : Multiset Nat) (sc_end : SubCheckState)
    (hME_ge : ∀ y ∈ M_E, max sc_end.f sc_end.w ≤ y) :
    ∀ (q : List PQOp) (sc₀ : SubCheckState) (E_rem : List Nat),
      (∀ op ∈ q, 1 ≤ op.val) →
      subCheckRun (some sc₀) q = some sc_end →
      sc_end.E = sc₀.E ++ E_rem →
      pqRun (some (M_E + Multiset.ofList E_rem + Multiset.ofList sc₀.I)) q =
        some (M_E + Multiset.ofList sc_end.I) := by
  intro q
  induction q with
  | nil =>
    intro sc₀ E_rem _ hsub hE
    cases hsub
    have hE0 : E_rem = [] := by
      have hlen := congrArg List.length hE
      simp only [List.length_append] at hlen
      exact List.length_eq_zero_iff.mp (by omega)
    subst hE0; simp [pqRun]
  | cons op q ih =>
    intro sc₀ E_rem hq hsub hE
    have hop : 1 ≤ op.val := hq op (List.mem_cons_self ..)
    have htl : ∀ o ∈ q, 1 ≤ o.val := fun o ho => hq o (List.mem_cons_of_mem _ ho)
    simp only [subCheckRun, List.foldl_cons, Option.bind_some] at hsub
    cases hst : subCheckStep sc₀ op with
    | none =>
      rw [hst] at hsub
      change subCheckRun none q = some sc_end at hsub
      rw [subCheckRun_none] at hsub
      cases hsub
    | some sc_mid =>
      rw [hst] at hsub
      cases op with
      | ins u =>
        have hpos : 0 < u := hop
        simp only [subCheckStep, hpos, ↓reduceIte] at hst
        cases hst
        simp only [pqRun, List.foldl_cons, pqStep, hpos, ↓reduceIte]
        have hM_eq : u ::ₘ (M_E + Multiset.ofList E_rem + Multiset.ofList sc₀.I) =
            M_E + Multiset.ofList E_rem + Multiset.ofList (u :: sc₀.I) := by
          ext x; by_cases hx : x = u
          · subst hx; simp; omega
          · simp [hx, Ne.symm hx]
        rw [hM_eq]
        exact ih { sc₀ with I := u :: sc₀.I } E_rem htl hsub hE
      | ext v =>
        have hpos : 0 < v := hop
        simp only [subCheckStep, hpos, ↓reduceIte] at hst
        split_ifs at hst with hlt hvI hfw
        · cases hst
          have hno_lt : ∀ m ∈ sc₀.I, v ≤ m := fun m hm => by
            by_contra hmlt
            have hbad : sc₀.I.any (fun z => decide (z < v)) = true :=
              List.any_eq_true.mpr ⟨m, hm, decide_eq_true (Nat.lt_of_not_le hmlt)⟩
            exact hlt hbad
          obtain ⟨E_rem', hE', hge', hf', hw', _, _⟩ := subCheck_E_mono_bound q _ sc_end hsub
          have hE_eq : E_rem = E_rem' := List.append_cancel_left (hE.symm.trans hE')
          subst hE_eq
          have hv_mem : v ∈ M_E + Multiset.ofList E_rem + Multiset.ofList sc₀.I := by
            simp [hvI]
          have hv_min : ∀ y ∈ M_E + Multiset.ofList E_rem + Multiset.ofList sc₀.I, v ≤ y := by
            intro y hy
            simp only [Multiset.mem_add, Multiset.mem_coe] at hy
            rcases hy with (hyE | hyR) | hyI
            · exact le_trans (le_trans (le_max_right _ _) hw') (le_trans (le_max_right _ _) (hME_ge y hyE))
            · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hge' y hyR)
            · exact hno_lt y hyI
          have hstep : pqStep (some (M_E + Multiset.ofList E_rem + Multiset.ofList sc₀.I)) (.ext v) =
              some (M_E + Multiset.ofList E_rem + Multiset.ofList (sc₀.I.erase v)) := by
            rw [pqStep_ext_some hv_mem hv_min]
            congr 1
            ext x
            simp only [Multiset.count_add, Multiset.coe_count]
            by_cases hxv : x = v
            · subst hxv
              rw [Multiset.count_erase_self, list_count_erase, ite_tt rfl]
              have hc1 : 1 ≤ sc₀.I.count x := List.count_pos_iff.mpr hvI
              simp only [Multiset.count_add, Multiset.coe_count]; omega
            · rw [Multiset.count_erase_of_ne hxv, list_count_erase, ite_ff hxv]
              simp only [Multiset.count_add, Multiset.coe_count]
          simp only [pqRun, List.foldl_cons, hstep]
          exact ih { sc₀ with w := max sc₀.w v, I := sc₀.I.erase v } E_rem htl hsub hE'
        · cases hst
          have hno_lt : ∀ m ∈ sc₀.I, v ≤ m := fun m hm => by
            by_contra hmlt
            have hbad : sc₀.I.any (fun z => decide (z < v)) = true :=
              List.any_eq_true.mpr ⟨m, hm, decide_eq_true (Nat.lt_of_not_le hmlt)⟩
            exact hlt hbad
          obtain ⟨E_rem', hE', hge', hf', _, _, _⟩ := subCheck_E_mono_bound q _ sc_end hsub
          have hE_eq : E_rem = v :: E_rem' := by
            have he := hE.symm.trans hE'
            rw [List.append_assoc] at he
            exact List.append_cancel_left he
          subst hE_eq
          have hv_mem : v ∈ M_E + Multiset.ofList (v :: E_rem') + Multiset.ofList sc₀.I := by simp
          have hv_min : ∀ y ∈ M_E + Multiset.ofList (v :: E_rem') + Multiset.ofList sc₀.I,
              v ≤ y := by
            intro y hy
            simp only [Multiset.mem_add, Multiset.mem_coe, List.mem_cons] at hy
            rcases hy with (hyE | rfl | hyR) | hyI
            · exact le_trans hf' (le_trans (le_max_left _ _) (hME_ge y hyE))
            · exact le_rfl
            · exact le_trans (le_max_left _ _) (hge' y hyR)
            · exact hno_lt y hyI
          have hstep : pqStep (some (M_E + Multiset.ofList (v :: E_rem') + Multiset.ofList sc₀.I))
              (.ext v) = some (M_E + Multiset.ofList E_rem' + Multiset.ofList sc₀.I) := by
            rw [pqStep_ext_some hv_mem hv_min]
            congr 1
            ext x
            by_cases hxv : x = v
            · subst hxv
              rw [Multiset.count_erase_self]
              simp only [Multiset.count_add, Multiset.coe_count, List.count_cons, beq_self_eq_true,
                ↓reduceIte]
              omega
            · rw [Multiset.count_erase_of_ne hxv]
              simp only [Multiset.count_add, Multiset.coe_count, List.count_cons, beq_iff_eq,
                Ne.symm hxv, ↓reduceIte, add_zero]
          simp only [pqRun, List.foldl_cons, hstep]
          exact ih { sc₀ with f := v, E := sc₀.E ++ [v] } E_rem' htl hsub hE'

private theorem subCheck_accept_fwd {M₀ : Multiset Nat} (hM₀ : ∀ v ∈ M₀, 1 ≤ v)
    (σ' : List PQOp) (hσ' : ∀ op ∈ σ', 1 ≤ op.val)
    (sc : SubCheckState) (hsub : subCheckRun (some subCheckInit) σ' = some sc)
    (M_dst : Multiset Nat) (hout : pqRun (some M₀) (subCheckOut sc) = some M_dst) :
    pqRun (some M₀) σ' = some M_dst := by
  have hpos_sc := subCheck_keys_prop (fun x => 1 ≤ x) σ' subCheckInit sc hsub
    (fun op hop => hσ' op hop) (fun _ h => by simp [subCheckInit] at h)
    (fun _ h => by simp [subCheckInit] at h) (fun h => by simp [subCheckInit] at h)
  unfold subCheckOut at hout
  rw [pqRun_append] at hout
  cases hMC_eq : pqRun (some M₀) (sc.E.map PQOp.ext ++ subCheckSegB sc ++ subCheckSegC sc) with
  | none => rw [hMC_eq, pqRun_none] at hout; cases hout
  | some M_C =>
    rw [hMC_eq] at hout
    rw [pqRun_append] at hMC_eq
    cases hMB_eq : pqRun (some M₀) (sc.E.map PQOp.ext ++ subCheckSegB sc) with
    | none => rw [hMB_eq, pqRun_none] at hMC_eq; cases hMC_eq
    | some M_B =>
      rw [hMB_eq] at hMC_eq
      rw [pqRun_append] at hMB_eq
      cases hME_eq : pqRun (some M₀) (sc.E.map PQOp.ext) with
      | none => rw [hME_eq, pqRun_none] at hMB_eq; cases hMB_eq
      | some M_E =>
        rw [hME_eq] at hMB_eq
        have hE_last := subCheck_E_last_eq_f σ' subCheckInit sc hsub
          (fun _ h => by simp [subCheckInit] at h) (fun _ => rfl)
        have hf_min : ∀ y ∈ M_E, sc.f ≤ y := by
          intro y hy
          cases hE0 : sc.E.getLast? with
          | none => rw [hE_last.2 (List.getLast?_eq_none_iff.mp hE0)]; omega
          | some e => rw [← hE_last.1 e hE0]; exact pqRun_ext_list_last_ge sc.E M₀ M_E hME_eq e hE0 y hy
        have hw_min : ∀ y ∈ M_E, sc.w ≤ y := by
          intro y hy
          by_cases hw0 : 0 < sc.w
          · simp only [subCheckSegB, hw0, ↓reduceIte, subCheckSegC] at hMB_eq hMC_eq
            have h1 : M_B = sc.w ::ₘ M_E := by
              simp only [pqRun, List.foldl_cons, List.foldl_nil, pqStep, hw0, ↓reduceIte,
                Option.some.injEq] at hMB_eq
              exact hMB_eq.symm
            rw [h1] at hMC_eq
            rw [pqRun, List.foldl_cons, List.foldl_nil] at hMC_eq
            by_cases hc : sc.w ∈ sc.w ::ₘ M_E ∧ ∀ z ∈ sc.w ::ₘ M_E, sc.w ≤ z
            · exact hc.2 y (Multiset.mem_cons_of_mem hy)
            · rw [pqStep_ext_none hc] at hMC_eq; cases hMC_eq
          · omega
        have hME_ge : ∀ y ∈ M_E, max sc.f sc.w ≤ y := fun y hy => max_le (hf_min y hy) (hw_min y hy)
        have hBC_eq : M_C = M_E := by
          by_cases hw0 : 0 < sc.w
          · simp only [subCheckSegB, hw0, ↓reduceIte, subCheckSegC] at hMB_eq hMC_eq
            have h1 : M_B = sc.w ::ₘ M_E := by
              simp only [pqRun, List.foldl_cons, List.foldl_nil, pqStep, hw0, ↓reduceIte,
                Option.some.injEq] at hMB_eq
              exact hMB_eq.symm
            rw [h1] at hMC_eq
            rw [pqRun, List.foldl_cons, List.foldl_nil] at hMC_eq
            have hc1 : sc.w ∈ sc.w ::ₘ M_E := Multiset.mem_cons_self _ _
            have hc2 : ∀ z ∈ sc.w ::ₘ M_E, sc.w ≤ z := fun z hz => by
              rcases Multiset.mem_cons.mp hz with rfl | hz'; exact le_rfl; exact hw_min z hz'
            rw [pqStep_ext_some hc1 hc2] at hMC_eq
            cases hMC_eq
            ext x; by_cases hx : x = sc.w
            · subst hx; rw [Multiset.count_erase_self, Multiset.count_cons_self]; omega
            · rw [Multiset.count_erase_of_ne hx, Multiset.count_cons_of_ne hx]
          · simp only [subCheckSegB, hw0, ↓reduceIte, subCheckSegC, pqRun, List.foldl_nil] at hMB_eq hMC_eq
            cases hMB_eq; cases hMC_eq; rfl
        have hME_add : M_E + Multiset.ofList sc.E = M₀ := by
          have hcnt := pqRun_pos_implies_cnt (sc.E.map PQOp.ext) (fun op hop => by
            simp only [List.mem_map] at hop; rcases hop with ⟨e, he, rfl⟩; exact hpos_sc.1 e he)
            M₀ hM₀ M_E hME_eq
          have hext_cnt : ∀ x, ((sc.E.map PQOp.ext).count (.ins x) : Int) = 0 ∧
              ((sc.E.map PQOp.ext).count (.ext x) : Int) = sc.E.count x := fun x => by
            induction sc.E with
            | nil => simp
            | cons e E ihE =>
              by_cases hxe : e = x
              · subst hxe; simp [ihE]
              · simp [hxe, ihE]
          ext x
          have hx := hcnt x
          unfold opCnt at hx
          rw [(hext_cnt x).1, (hext_cnt x).2] at hx
          simp only [Multiset.count_add, Multiset.coe_count]
          omega
        have hsim := pqRun_subCheck_prefix_sim M_E sc hME_ge σ' subCheckInit sc.E hσ' hsub rfl
        simp only [subCheckInit, Multiset.coe_nil, add_zero, hME_add] at hsim
        have hins := pqRun_ins_list M_E (sortNatList sc.I) (fun u hu =>
          hpos_sc.2.1 u ((sortNatList_mem sc.I u).mp hu))
        rw [hBC_eq, hins] at hout
        have hsort_ms : Multiset.ofList (sortNatList sc.I) = Multiset.ofList sc.I := by
          ext x; simp [sortNatList_count]
        rw [hsort_ms] at hout
        exact hsim.trans hout

/-- **`CCK10 Lemma 4.10` (`lem_4_10_sub_check_exact`):**
1. Any locally consistent substring `σ'` with positive keys is accepted by `SUB-CHECK`.
2. If `SUB-CHECK` rejects `σ'`, no valid `PQ` stream can contain `σ'` as a substring.
3. If `SUB-CHECK` accepts `σ'` returning `sc`, then `γ(σ') := subCheckOut sc` has length
   `≤ σ'.length`, sorted extract/insert segments preserving positivity and universe bounds, and
   `ValidPQ (σ_pref ++ σ' ++ σ_suff) ↔ ValidPQ (σ_pref ++ subCheckOut sc ++ σ_suff)`. -/
theorem lem_4_10_sub_check_exact (σ' : List PQOp) (hpos : ∀ op ∈ σ', 1 ≤ op.val) :
    (LocallyConsistent σ' → (subCheckRun (some subCheckInit) σ').isSome = true) ∧
    (subCheckRun (some subCheckInit) σ' = none →
      ∀ (σ_pref σ_suff : List PQOp), (∀ op ∈ σ_pref, 1 ≤ op.val) →
        ¬ ValidPQ (σ_pref ++ σ' ++ σ_suff)) ∧
    (∀ sc : SubCheckState, subCheckRun (some subCheckInit) σ' = some sc →
      sc.E.Pairwise (· ≤ ·) ∧ (∀ e ∈ sc.E, 1 ≤ e) ∧ (∀ u ∈ sc.I, 1 ≤ u) ∧
      (0 < sc.w → 1 ≤ sc.w) ∧ (subCheckOut sc).length ≤ σ'.length ∧
      ∀ (σ_pref σ_suff : List PQOp), (∀ op ∈ σ_pref, 1 ≤ op.val) →
        (ValidPQ (σ_pref ++ σ' ++ σ_suff) ↔ ValidPQ (σ_pref ++ subCheckOut sc ++ σ_suff))) := by
  refine ⟨fun hloc => ?_, fun hnone σ_pref σ_suff hpref hval => ?_, fun sc hsc => ?_⟩
  · obtain ⟨sc, hsc⟩ := locallyConsistent_subCheck_accepts hloc hpos
    simp [hsc]
  · unfold ValidPQ at hval
    rw [List.append_assoc, pqRun_append] at hval
    cases hpref_run : pqRun (some 0) σ_pref with
    | none => rw [hpref_run, pqRun_none] at hval; cases hval
    | some M₀ =>
      rw [hpref_run, pqRun_append] at hval
      cases hmid_run : pqRun (some M₀) σ' with
      | none => rw [hmid_run, pqRun_none] at hval; cases hval
      | some M' =>
        have hM₀_pos : ∀ v ∈ M₀, 1 ≤ v :=
          pqRun_pos_invariant σ_pref hpref 0 (fun _ hm => by simp at hm) M₀ hpref_run
        obtain ⟨sc, hsc, _⟩ := pqRun_implies_subCheck hM₀_pos σ' hpos M' hmid_run
        rw [hsc] at hnone; cases hnone
  · have hpos_sc := subCheck_keys_prop (fun x => 1 ≤ x) σ' subCheckInit sc hsc hpos
      (fun _ h => by simp [subCheckInit] at h) (fun _ h => by simp [subCheckInit] at h)
      (fun h => by simp [subCheckInit] at h)
    obtain ⟨_, hpw, _, hlen⟩ := subCheckRun_invs σ' subCheckInit sc hsc
      (by simp [subCheckInit]) (fun _ h => by simp [subCheckInit] at h)
    have hlen_out : (subCheckOut sc).length ≤ σ'.length := by
      unfold subCheckOut subCheckSegB subCheckSegC
      dsimp only [subCheckInit] at hlen
      simp only [List.length_nil, Nat.not_lt_zero, ↓reduceIte, zero_add] at hlen
      by_cases hw0 : 0 < sc.w
      · simp only [hw0, ↓reduceIte, List.length_append, List.length_map, List.length_singleton,
          sortNatList_length] at hlen ⊢
        omega
      · simp only [hw0, ↓reduceIte, List.length_append, List.length_map, List.length_nil,
          sortNatList_length, add_zero] at hlen ⊢
        omega
    refine ⟨hpw, hpos_sc.1, hpos_sc.2.1, hpos_sc.2.2, hlen_out, fun σ_pref σ_suff hpref => ?_⟩
    unfold ValidPQ
    simp only [List.append_assoc, pqRun_append]
    cases hpref_run : pqRun (some 0) σ_pref with
    | none => simp
    | some M₀ =>
      have hM₀_pos : ∀ v ∈ M₀, 1 ≤ v :=
        pqRun_pos_invariant σ_pref hpref 0 (fun _ hm => by simp at hm) M₀ hpref_run
      constructor
      · intro hv
        cases hmid : pqRun (some M₀) σ' with
        | none => rw [hmid, pqRun_none] at hv; cases hv
        | some M₁ =>
          obtain ⟨sc', hsc', hcnt, hI_le, hlt_eq, hE_pw, hE_f, _, _, _, _⟩ :=
            pqRun_implies_subCheck hM₀_pos σ' hpos M₁ hmid
          have heq : sc' = sc := Option.some.inj (hsc'.symm.trans hsc)
          subst heq
          have hME_run : pqRun (some M₀) (sc'.E.map PQOp.ext) =
              some (M₀ - Multiset.ofList sc'.E) := by
            apply pqRun_ext_list sc'.E M₀ hE_pw
            · intro x; have := hcnt x; have := hI_le x; omega
            · intro e he y hy hlt
              by_contra hye
              have hy_lt : y < max sc'.f sc'.w :=
                lt_of_lt_of_le (Nat.lt_of_not_le hye) (le_trans (hE_f e he) (le_max_left _ _))
              have hmy := hlt_eq y hy_lt
              have hc := hcnt y
              omega
          have hM_E_ge : ∀ y ∈ M₀ - Multiset.ofList sc'.E, max sc'.f sc'.w ≤ y := by
            intro y hy
            by_contra hlt
            have hy_lt : y < max sc'.f sc'.w := Nat.lt_of_not_le hlt
            have hmy := hlt_eq y hy_lt
            have hc := hcnt y
            have hy_pos : 1 ≤ (M₀ - Multiset.ofList sc'.E).count y := Multiset.count_pos.mpr hy
            simp only [Multiset.count_sub, Multiset.coe_count] at hy_pos
            omega
          have hBC_run : pqRun (some (M₀ - Multiset.ofList sc'.E))
              (subCheckSegB sc' ++ subCheckSegC sc') = some (M₀ - Multiset.ofList sc'.E) := by
            by_cases hw0 : 0 < sc'.w
            · simp only [subCheckSegB, hw0, ↓reduceIte, subCheckSegC, List.singleton_append,
                pqRun, List.foldl_cons, List.foldl_nil]
              have hstep1 : pqStep (some (M₀ - Multiset.ofList sc'.E)) (PQOp.ins sc'.w) =
                  some (sc'.w ::ₘ (M₀ - Multiset.ofList sc'.E)) := by
                simp [pqStep, hw0]
              have hm : sc'.w ∈ sc'.w ::ₘ (M₀ - Multiset.ofList sc'.E) := Multiset.mem_cons_self _ _
              have hall : ∀ y ∈ sc'.w ::ₘ (M₀ - Multiset.ofList sc'.E), sc'.w ≤ y := by
                intro y hy
                rcases Multiset.mem_cons.mp hy with rfl | hy'
                · exact le_rfl
                · exact le_trans (le_max_right _ _) (hM_E_ge y hy')
              rw [hstep1, pqStep_ext_some hm hall]
              congr 1; ext x; by_cases hx : x = sc'.w
              · subst hx; rw [Multiset.count_erase_self, Multiset.count_cons_self]; omega
              · rw [Multiset.count_erase_of_ne hx, Multiset.count_cons_of_ne hx]
            · simp [subCheckSegB, hw0, subCheckSegC, pqRun]
          have hI_run := pqRun_ins_list (M₀ - Multiset.ofList sc'.E) (sortNatList sc'.I)
            (fun u hu => hpos_sc.2.1 u ((sortNatList_mem sc'.I u).mp hu))
          have hM₁_eq : (M₀ - Multiset.ofList sc'.E) + Multiset.ofList (sortNatList sc'.I) = M₁ := by
            ext x
            simp only [Multiset.count_add, Multiset.count_sub, Multiset.coe_count]
            rw [sortNatList_count]
            have := hcnt x; have := hI_le x; omega
          have hout_run : pqRun (some M₀) (subCheckOut sc') = some M₁ := by
            unfold subCheckOut
            rw [List.append_assoc _ (subCheckSegB sc') (subCheckSegC sc'),
              pqRun_append, pqRun_append, hME_run, hBC_run, hI_run, hM₁_eq]
          rw [hmid] at hv
          rw [hout_run]; exact hv
      · intro hv
        cases hout_run : pqRun (some M₀) (subCheckOut sc) with
        | none => rw [hout_run, pqRun_none] at hv; cases hv
        | some M_dst =>
          rw [subCheck_accept_fwd hM₀_pos σ' hpos sc hsc M_dst hout_run]
          rw [hout_run] at hv; exact hv

end PQCheckAndSubCheck

end PNP.CCK10PQStreamingCheckTheorem
