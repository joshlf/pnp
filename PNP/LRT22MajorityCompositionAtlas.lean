/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Ajtai05BooleanBPCore
import PNP.Boppana86MonotoneDepthCircuitCore
import PNP.Depth3ThresholdCircuitCore
import PNP.LRT22EntropyAndInfoTheoryCore
import PNP.LRT22CompositionAndPartialHWCore
import PNP.LRT22MajorityCompositionAndBPTheorem
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Composition Complexity of Majority and Bounded-Width Branching Programs Atlas

This module integrates the three core modules formalizing Victor Lecomte, Prasanna Ramakrishnan,
and Li-Yang Tan, *The Composition Complexity of Majority*, in *37th Computational Complexity
Conference (CCC 2022)*, LIPIcs vol. 234, pp. 19:1–19:26
(`https://doi.org/10.4230/LIPIcs.CCC.2022.19`, `https://doi.org/10.48550/arXiv.2205.02374`),
with the repository's circuit, branching-program, and complexity-barrier infrastructure:

1. **Depth-3 Compilation (`Section 1`):**
   - `compDecomp_to_depth3Circuit` compiles any `k`-local composition decomposition
     `C : CompDecomp k m f` into an explicit `PNP.Depth3ThresholdCircuitCore.Depth3Circuit (Fin n)`
     computing `f` with bottom `AND` fan-in at most `k` and size at most `2 ^ m * (1 + m * 2 ^ k)`,
     formalizing the structural `CC_k(f) = Ω(k^{-1} log S)` connection (`§1.2.2`, Eq. (1)).
   - `maj_depth3Circuit_ub` pairs `maj_compComplexity_ub` with `compDecomp_to_depth3Circuit` to
     produce explicit depth-3 threshold circuits for `PNP.Boppana86.maj n`.

2. **Unified Lower Bounds & Errata Regression Bundle (`Section 2`):**
   - `lrt22_unified_theorems` packages the unconditional `CC_k(Maj_n)` composition lower bound
     (`lrt22_theorem28_maj_composition_lb`, `lrt22_theorem1_maj_subpoly_lb`), the matching
     sharpness upper bounds (`parity_compComplexity_le`, `maj_compComplexity_ub`), and the
     bounded-width branching program `Ω_W(n log n)` length lower bound (`lrt22_theorem3_leveled_width_bp_lb`
     and `lrt22_theorem3_bounded_width_bp_length_lb`).
   - `lrt22_errata_regression_bundle` locks in concrete verified witnesses for every repaired
     subtlety (`C_0 = 23` / `C = 24` cutoff and `L1317` sign repair, integer floor `q = ⌊mk/(n-n')⌋`
     when `n ∤ mk`, even/odd central-band boundary ratio `≤ 2 / (2R + 1) < 1 / R`, and exact
     width-preserving `LeveledWidthBP` embedding vs total state count `(L + 1) * W`).

3. **Complexity-Barrier Synthesis (`Section 3`):**
   - Consistency-free bridges connect the unconditional `Maj_n` composition and bounded-width
     branching-program lower bounds with `three_barriers_p_vs_np_synthesis`,
     `v0_vtc0_vnc1_unconditional_witnessing_contrast`, and `seven_way_not_inP_satWord_equivalence`.
   - `lrt22_grand_barrier_synthesis` isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
     strictly to the final `four_barrier_and_escape_route_synthesis` capstone.
-/

set_option autoImplicit false

namespace PNP.LRT22MajorityCompositionAtlas

open Finset
open PNP.Boppana86
open PNP.Ajtai05BooleanBPCore
open PNP.Depth3ThresholdCircuitCore
open PNP.LRT22EntropyAndInfoTheoryCore
open PNP.LRT22CompositionAndPartialHWCore
open PNP.LRT22MajorityCompositionAndBPTheorem

/-! ## Section 1: Compiling `CompDecomp k m` into `Depth3Circuit` -/

section Depth3Compilation

private def atlasEncBit (m j : Nat) : Bool := decide ((m / 2 ^ j) % 2 = 1)

private def atlasDecBits {w : Nat} (u : Fin w → Bool) : Nat :=
  ∑ b : Fin w, if u b then 2 ^ b.1 else 0

private lemma atlasDecBits_lt {w : Nat} (u : Fin w → Bool) : atlasDecBits u < 2 ^ w := by
  induction w with
  | zero => simp [atlasDecBits]
  | succ w ih =>
      unfold atlasDecBits
      rw [Fin.sum_univ_succ]
      have htail : (∑ i : Fin w, if u i.succ then 2 ^ i.succ.1 else 0) =
          2 * atlasDecBits (fun i : Fin w => u i.succ) := by
        unfold atlasDecBits
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.val_succ, Nat.pow_succ']
        split_ifs <;> ring
      have hih := ih (fun i : Fin w => u i.succ)
      have hhead : (if u 0 then 2 ^ (0 : Fin (w + 1)).1 else 0) ≤ 1 := by
        cases u 0 <;> simp
      rw [htail, Nat.pow_succ']
      omega

private lemma atlasEncBit_decBits {w : Nat} (u : Fin w → Bool) (j : Fin w) :
    atlasEncBit (atlasDecBits u) j.1 = u j := by
  induction w with
  | zero => exact Fin.elim0 j
  | succ w ih =>
      have hsplit : atlasDecBits u =
          (if u 0 then 1 else 0) + 2 * atlasDecBits (fun b : Fin w => u b.succ) := by
        unfold atlasDecBits
        rw [Fin.sum_univ_succ, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.val_succ, Nat.pow_succ']
        split_ifs <;> ring
      refine Fin.cases ?_ ?_ j
      · rw [hsplit]
        dsimp only [atlasEncBit]
        simp only [Fin.val_zero, pow_zero, Nat.div_one]
        cases u 0 <;> simp
      · intro j'
        have hdiv2 : atlasDecBits u / 2 = atlasDecBits (fun b : Fin w => u b.succ) := by
          rw [hsplit]
          cases u 0
          · simp
          · simp; omega
        dsimp only [atlasEncBit]
        rw [Fin.val_succ, Nat.pow_succ', ← Nat.div_div_eq_div_mul, hdiv2]
        exact ih (fun b : Fin w => u b.succ) j'

private lemma atlasDecBits_encBit {w m : Nat} (hm : m < 2 ^ w) :
    atlasDecBits (fun b : Fin w => atlasEncBit m b.1) = m := by
  induction w generalizing m with
  | zero =>
      simp only [pow_zero] at hm
      have hm0 : m = 0 := by omega
      subst hm0; simp [atlasDecBits]
  | succ w ih =>
      unfold atlasDecBits
      rw [Fin.sum_univ_succ]
      have hm2 : m / 2 < 2 ^ w := by rw [pow_succ'] at hm; omega
      have htail : (∑ x : Fin w, if atlasEncBit m x.succ.1 then 2 ^ x.succ.1 else 0) =
          2 * atlasDecBits (fun b : Fin w => atlasEncBit (m / 2) b.1) := by
        unfold atlasDecBits
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have henc : atlasEncBit m x.succ.1 = atlasEncBit (m / 2) x.1 := by
          unfold atlasEncBit
          rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
        rw [henc, Fin.val_succ, pow_succ']
        split_ifs <;> ring
      rw [htail, ih hm2]
      have h0 : atlasEncBit m (0 : Fin (w + 1)).1 = decide (m % 2 = 1) := by simp [atlasEncBit]
      change (if atlasEncBit m (0 : Fin (w + 1)).1 = true then 2 ^ 0 else 0) + 2 * (m / 2) = m
      rw [h0]
      rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod <;> simp [hmod] <;> omega

private noncomputable def suppEquiv {n k m : Nat} {f : (Fin n → Bool) → Bool}
    (C : CompDecomp k m f) (j : Fin m) : Fin (C.supp j).card ≃ C.supp j :=
  (Finset.equivFin (C.supp j)).symm

private noncomputable def patternGate {n k m : Nat} {f : (Fin n → Bool) → Bool}
    (C : CompDecomp k m f) (j : Fin m) (b : Fin (C.supp j).card → Bool) : AndGate (Fin n) :=
  (List.finRange (C.supp j).card).map fun t =>
    { var := (suppEquiv C j t).1, pol := b t }

private lemma patternGate_length_le {n k m : Nat} {f : (Fin n → Bool) → Bool}
    (C : CompDecomp k m f) (j : Fin m) (b : Fin (C.supp j).card → Bool) :
    (patternGate C j b).length ≤ k := by
  dsimp only [patternGate]
  rw [List.length_map, List.length_finRange]
  exact C.supp_card j

private lemma patternGate_eval_eq_true {n k m : Nat} {f : (Fin n → Bool) → Bool}
    (C : CompDecomp k m f) (j : Fin m) (b : Fin (C.supp j).card → Bool) (x : Fin n → Bool) :
    (patternGate C j b).eval x = true ↔ ∀ t : Fin (C.supp j).card, x (suppEquiv C j t).1 = b t := by
  rw [AndGate.eval_eq_true_iff]
  simp only [patternGate, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]

private noncomputable def padPattern {n k m : Nat} {f : (Fin n → Bool) → Bool}
    (C : CompDecomp k m f) (j : Fin m) (b : Fin (C.supp j).card → Bool) : Fin n → Bool :=
  fun i => if hi : i ∈ C.supp j then b ((suppEquiv C j).symm ⟨i, hi⟩) else false

private lemma g_eq_padPattern_of_eval {n k m : Nat} {f : (Fin n → Bool) → Bool}
    (C : CompDecomp k m f) (j : Fin m) (b : Fin (C.supp j).card → Bool) (x : Fin n → Bool)
    (heval : (patternGate C j b).eval x = true) :
    C.g j x = C.g j (padPattern C j b) := by
  have hagree : ∀ i ∈ C.supp j, x i = padPattern C j b i := by
    intro i hi
    have hx := (patternGate_eval_eq_true C j b x).mp heval ((suppEquiv C j).symm ⟨i, hi⟩)
    simp only [Equiv.apply_symm_apply] at hx
    simp only [padPattern, hi, ↓reduceDIte]
    exact hx
  exact (C.g_depends j).eq_of_agree x (padPattern C j b) hagree

private noncomputable def badGatesForCoord {n k m : Nat} {f : (Fin n → Bool) → Bool}
    (C : CompDecomp k m f) (u : Fin m → Bool) (j : Fin m) : List (AndGate (Fin n)) :=
  (List.finRange (2 ^ (C.supp j).card)).filterMap fun p =>
    let b := fun t : Fin (C.supp j).card => atlasEncBit p.1 t.1
    if C.g j (padPattern C j b) != u j then some (patternGate C j b) else none

private noncomputable def badGatesFor {n k m : Nat} {f : (Fin n → Bool) → Bool}
    (C : CompDecomp k m f) (u : Fin m → Bool) : List (AndGate (Fin n)) :=
  (List.finRange m).flatMap (badGatesForCoord C u)

private lemma length_filterMap_le {α β : Type*} (l : List α) (g : α → Option β) :
    (l.filterMap g).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.filterMap_cons]
      cases g a with
      | none => exact le_trans ih (Nat.le_succ _)
      | some _ => simp only [List.length_cons]; omega

private lemma badGatesForCoord_length_le {n k m : Nat} {f : (Fin n → Bool) → Bool}
    (C : CompDecomp k m f) (u : Fin m → Bool) (j : Fin m) :
    (badGatesForCoord C u j).length ≤ 2 ^ k := by
  unfold badGatesForCoord
  refine le_trans (length_filterMap_le _ _) ?_
  rw [List.length_finRange]
  exact Nat.pow_le_pow_right (by decide) (C.supp_card j)

private lemma badGatesFor_mem_length_le {n k m : Nat} {f : (Fin n → Bool) → Bool}
    (C : CompDecomp k m f) (u : Fin m → Bool) (g : AndGate (Fin n))
    (hg : g ∈ badGatesFor C u) : g.length ≤ k := by
  unfold badGatesFor at hg
  rw [List.mem_flatMap] at hg
  obtain ⟨j, _, hg'⟩ := hg
  unfold badGatesForCoord at hg'
  rw [List.mem_filterMap] at hg'
  obtain ⟨p, _, hp⟩ := hg'
  dsimp only at hp
  split_ifs at hp with hne
  simp only [Option.some.injEq] at hp
  rw [← hp]
  exact patternGate_length_le C j _

private lemma badGatesFor_length_le {n k m : Nat} {f : (Fin n → Bool) → Bool}
    (C : CompDecomp k m f) (u : Fin m → Bool) :
    (badGatesFor C u).length ≤ m * 2 ^ k := by
  dsimp only [badGatesFor]
  rw [List.length_flatMap]
  have hmap : ∀ (xs : List (Fin m)),
      (xs.map fun j => (badGatesForCoord C u j).length).sum ≤ xs.length * 2 ^ k := by
    intro xs
    induction xs with
    | nil => simp
    | cons j rest ih =>
        have hlen := badGatesForCoord_length_le C u j
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        omega
  simpa [List.length_finRange] using hmap (List.finRange m)

private lemma badGatesFor_eval_iff {n k m : Nat} {f : (Fin n → Bool) → Bool}
    (C : CompDecomp k m f) (u : Fin m → Bool) (x : Fin n → Bool) :
    (∀ g ∈ badGatesFor C u, g.eval x = false) ↔ (∀ j : Fin m, C.g j x = u j) := by
  constructor
  · intro hall j
    by_contra hne
    let bx : Fin (C.supp j).card → Bool := fun t => x (suppEquiv C j t).1
    let px : Fin (2 ^ (C.supp j).card) := ⟨atlasDecBits bx, atlasDecBits_lt bx⟩
    let b' : Fin (C.supp j).card → Bool := fun t => atlasEncBit px.1 t.1
    have hb'_eq : b' = bx := funext fun t => atlasEncBit_decBits bx t
    have heval_gate : (patternGate C j b').eval x = true :=
      (patternGate_eval_eq_true C j b' x).mpr fun t => by rw [hb'_eq]
    have hg_eq : C.g j x = C.g j (padPattern C j b') := g_eq_padPattern_of_eval C j b' x heval_gate
    have hmem : patternGate C j b' ∈ badGatesFor C u := by
      unfold badGatesFor
      rw [List.mem_flatMap]
      refine ⟨j, List.mem_finRange j, ?_⟩
      unfold badGatesForCoord
      rw [List.mem_filterMap]
      refine ⟨px, List.mem_finRange px, ?_⟩
      have hne' : C.g j (padPattern C j b') ≠ u j := by rw [← hg_eq]; exact hne
      simp [b', hne']
    have hfalse := hall _ hmem
    rw [heval_gate] at hfalse
    cases hfalse
  · intro heq g hg
    unfold badGatesFor at hg
    rw [List.mem_flatMap] at hg
    obtain ⟨j, _, hg'⟩ := hg
    unfold badGatesForCoord at hg'
    rw [List.mem_filterMap] at hg'
    obtain ⟨p, _, hp⟩ := hg'
    dsimp only at hp
    split_ifs at hp with hne
    simp only [Option.some.injEq] at hp
    subst hp
    cases hev : (patternGate C j fun t => atlasEncBit p.1 t.1).eval x with
    | false => rfl
    | true =>
        exfalso
        have hgx := g_eq_padPattern_of_eval C j _ x hev
        rw [heq j] at hgx
        simp only [bne_iff_ne, ne_eq] at hne
        exact hne hgx.symm

/-- Compile any explicit `CompDecomp k m f` into a `Depth3Circuit (Fin n)` computing `f` with
bottom `AND` fan-in at most `k` and total size at most `2 ^ m * (1 + m * 2 ^ k)`. -/
noncomputable def compDecomp_to_depth3Circuit {n k m : Nat} {f : (Fin n → Bool) → Bool}
    (C : CompDecomp k m f) : Depth3Circuit (Fin n) where
  s := 2 ^ m
  mid idx :=
    let u := fun j : Fin m => atlasEncBit idx.1 j.1
    let l := badGatesFor C u
    { fanin := l.length
      ands := fun a => l[a.1]'a.isLt
      φ := fun c => decide (c = 0) }
  wt idx := if C.h (fun j : Fin m => atlasEncBit idx.1 j.1) then 1 else 0
  θ := 1

/-- `compDecomp_to_depth3Circuit` preserves exact Boolean evaluation (`C'.Computes f`),
bottom fan-in (`C'.BottomFaninLe k`), and the exponential-in-`m` size bound
`C'.size ≤ 2 ^ m * (1 + m * 2 ^ k)`. -/
theorem compDecomp_to_depth3Circuit_spec {n k m : Nat} {f : (Fin n → Bool) → Bool}
    (C : CompDecomp k m f) :
    let D3 := compDecomp_to_depth3Circuit C
    D3.Computes f ∧ D3.BottomFaninLe k ∧ D3.size ≤ 2 ^ m * (1 + m * 2 ^ k) := by
  intro D3
  have hmid_iff : ∀ (idx : Fin (2 ^ m)) (x : Fin n → Bool),
      (D3.mid idx).eval x = true ↔ ∀ j : Fin m, C.g j x = atlasEncBit idx.1 j.1 := by
    intro idx x
    dsimp only [D3, compDecomp_to_depth3Circuit, MidGate.eval]
    rw [decide_eq_true_iff]
    unfold MidGate.count
    dsimp only
    rw [Finset.card_eq_zero]
    constructor
    · intro hempty
      exact (badGatesFor_eval_iff C _ x).mp fun g hg => by
        obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hg
        let l := badGatesFor C fun j => atlasEncBit idx.1 j.1
        by_contra hne
        have hmem : (⟨a, ha⟩ : Fin l.length) ∈
            Finset.univ.filter fun i : Fin l.length => (l[i.1]'i.isLt).eval x = true :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hne⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty _ hmem
    · intro heq
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      rw [Finset.mem_filter] at ha
      let l := badGatesFor C fun j => atlasEncBit idx.1 j.1
      have hfalse : (l[a.1]'a.isLt).eval x = false :=
        (badGatesFor_eval_iff C _ x).mpr heq (l[a.1]'a.isLt) (List.getElem_mem a.isLt)
      exact absurd (ha.2.symm.trans hfalse) (by decide)
  refine ⟨fun x => ?_, fun idx a => ?_, ?_⟩
  · let ux : Fin m → Bool := fun j => C.g j x
    let px : Fin (2 ^ m) := ⟨atlasDecBits ux, atlasDecBits_lt ux⟩
    have hlin : D3.linForm x = boolInt (f x) := by
      unfold Depth3Circuit.linForm
      change (∑ idx : Fin (2 ^ m), D3.wt idx * boolInt ((D3.mid idx).eval x)) = boolInt (f x)
      have hsingle : ∑ idx : Fin (2 ^ m), D3.wt idx * boolInt ((D3.mid idx).eval x) =
          D3.wt px * boolInt ((D3.mid px).eval x) := by
        refine Finset.sum_eq_single px (fun idx _ hne => ?_) (fun hnot => absurd (Finset.mem_univ px) hnot)
        have hnot_true : (D3.mid idx).eval x = false := by
          apply Bool.eq_false_iff.mpr
          intro htrue
          have heq := (hmid_iff idx x).mp htrue
          apply hne
          apply Fin.ext
          dsimp only [px]
          have : (fun j => atlasEncBit idx.1 j.1) = ux := funext fun j => (heq j).symm
          rw [← this]
          exact (atlasDecBits_encBit idx.isLt).symm
        simp [hnot_true, boolInt]
      rw [hsingle]
      have hmid_px : (D3.mid px).eval x = true :=
        (hmid_iff px x).mpr fun j => (atlasEncBit_decBits ux j).symm
      have hupx : (fun j : Fin m => atlasEncBit px.1 j.1) = ux :=
        funext fun j => atlasEncBit_decBits ux j
      rw [hmid_px]
      dsimp only [D3, compDecomp_to_depth3Circuit]
      rw [hupx, ← C.computes x]
      cases f x <;> simp [boolInt]
    unfold Depth3Circuit.eval
    rw [hlin]
    dsimp only [D3, compDecomp_to_depth3Circuit]
    cases f x <;> simp [boolInt]
  · dsimp only [D3, compDecomp_to_depth3Circuit]
    exact badGatesFor_mem_length_le C _ _ (List.getElem_mem _)
  · dsimp only [D3, compDecomp_to_depth3Circuit, Depth3Circuit.size]
    have hsum : (∑ idx : Fin (2 ^ m), (badGatesFor C fun j => atlasEncBit idx.1 j.1).length) ≤
        2 ^ m * (m * 2 ^ k) := by
      calc (∑ idx : Fin (2 ^ m), (badGatesFor C fun j => atlasEncBit idx.1 j.1).length)
          ≤ ∑ _idx : Fin (2 ^ m), (m * 2 ^ k) :=
              Finset.sum_le_sum fun idx _ => badGatesFor_length_le C _
        _ = 2 ^ m * (m * 2 ^ k) := by simp
    calc 2 ^ m + ∑ idx : Fin (2 ^ m), (badGatesFor C fun j => atlasEncBit idx.1 j.1).length
        ≤ 2 ^ m + 2 ^ m * (m * 2 ^ k) := Nat.add_le_add_left hsum (2 ^ m)
      _ = 2 ^ m * (1 + m * 2 ^ k) := by ring

/-- Concrete depth-3 threshold circuit upper bound for `PNP.Boppana86.maj n` induced by any
`k`-local composition complexity upper bound (`maj_compComplexity_ub`). -/
theorem maj_depth3Circuit_ub {n k : Nat} (hk : 1 ≤ k) :
    let m := compComplexity k (maj n)
    ∃ D3 : Depth3Circuit (Fin n),
      D3.Computes (maj n) ∧ D3.BottomFaninLe k ∧ D3.size ≤ 2 ^ m * (1 + m * 2 ^ k) := by
  intro m
  obtain ⟨C⟩ := exists_optimal_compDecomp (maj n) ⟨n, exists_compDecomp_of_pos hk _⟩
  exact ⟨compDecomp_to_depth3Circuit C, compDecomp_to_depth3Circuit_spec C⟩

end Depth3Compilation

/-! ## Section 2: Unified Theorems & Cold-P2 Errata Regression Bundle -/

section UnifiedAndRegression

/-- **Unified LRT '22 Composition & Bounded-Width Branching Program Suite:**
collects together the composition lower bounds for `Maj_n` (`lrt22_theorem28_maj_composition_lb`,
`lrt22_theorem1_maj_subpoly_lb`), the matching sharpness upper bounds (`parity_compComplexity_le`,
`maj_compComplexity_ub`), and both bounded-width branching-program `Ω_W(n log n)` lower bounds
(`lrt22_theorem3_leveled_width_bp_lb`, `lrt22_theorem3_bounded_width_bp_length_lb`). -/
theorem lrt22_unified_theorems :
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (n k : ℕ), 1 ≤ k → k ≤ n →
      c₀ * ((n : ℝ) / k) * min (Real.log k) (Real.log ((n : ℝ) / k)) ≤
        (compComplexity k (maj n) : ℝ)) ∧
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (n k : ℕ), 1 ≤ k → k ^ 2 ≤ n →
      c₁ * ((n : ℝ) / k) * Real.log k ≤ (compComplexity k (maj n) : ℝ)) ∧
    (∀ (n k : ℕ), 1 ≤ k →
      compComplexity k (fun x : Fin n → Bool => decide (hammingWeight x % 2 = 1)) ≤
        (n + k - 1) / k) ∧
    (∀ (n k : ℕ), 1 ≤ k →
      compComplexity k (maj n) ≤ ((n + k - 1) / k) * Nat.clog 2 (k + 1)) ∧
    (∀ {W : ℕ}, 2 ≤ W → ∃ cW : ℝ, 0 < cW ∧ ∀ (n L : ℕ), 4 ≤ n →
      ∀ (B : LeveledWidthBP n W L), B.Computes (maj n) →
        cW * (n : ℝ) * Real.log (n : ℝ) ≤ (L : ℝ)) ∧
    (∀ {W : ℕ}, 2 ≤ W → ∃ cW : ℝ, 0 < cW ∧ ∀ (n L : ℕ), 4 ≤ n →
      ∀ (B : BoolBP n), BoolBPHasLayeredWidth B W L → B.Computes (maj n) →
        cW * (n : ℝ) * Real.log (n : ℝ) ≤ (L : ℝ)) :=
  ⟨lrt22_theorem28_maj_composition_lb,
   lrt22_theorem1_maj_subpoly_lb,
   fun n k hk => parity_compComplexity_le n k hk,
   maj_compComplexity_ub,
   fun hW => lrt22_theorem3_leveled_width_bp_lb hW,
   fun hW => lrt22_theorem3_bounded_width_bp_length_lb hW⟩

/-- **Cold-P2 Errata Regression Bundle (`[LRT22-E1..E3]` & `[P2-LRT22-Q-NONINT]`):**
machine-checked witnesses pinning down every repaired edge case across the paper:
1. **`[LRT22-E1]`**: at `q = 1`, `2^{-10q} > 2^{-6q-16}`, whereas the unified `C₀ = 23` cutoff
   satisfies `2^{-23q+1} ≤ 2^{-6q-16}` and `2^{-10q+2} < 2^{-2q-3}` for all `q ≥ 1`.
2. **`[P2-LRT22-Q-NONINT]`**: for `n = 50, m = 7, k = 10`, `n ∤ mk`, while the integer floor
   `q = ⌊mk / (n - ⌊n/2⌋)⌋ = 2 ≥ 1` simultaneously satisfies `n q ≤ 2 m k ≤ 4 n q`.
3. **`[LRT22-E2]`**: at even `n_free = 200, R = 1`, the right endpoint `w_R = 101` strictly
   exceeds `w_L = 98` in binomial weight, yet `flip_out_of_centralBand_prob_le` holds uniformly
   with bound `< 1 / R` without Stirling's formula.
4. **`[LRT22-E3]`**: `LeveledWidthBP` embedding (`toBoolBP`) preserves exact layer width `W = 3`
   on `(L + 1) * W = 21` total states for `L = 6`, supporting segment step `⌊k / W⌋ = 2` at
   `k = 6` (`⌈L / 2⌉ * W * ⌈log₂ W⌉ = 18`). -/
theorem lrt22_errata_regression_bundle :
    -- (1) `[LRT22-E1]` cutoff failure at `q = 1` vs uniform repaired exponents for all `q ≥ 1`:
    (((2 : ℝ) ^ (-(6 * (1 : ℤ) + 16)) < (2 : ℝ) ^ (-(10 * (1 : ℤ)))) ∧
      (∀ q : ℕ, 1 ≤ q →
        (2 : ℝ) ^ (-(23 * (q : ℤ))) * 2 ≤ (2 : ℝ) ^ (-(6 * (q : ℤ) + 16)) ∧
        (2 : ℝ) ^ (-(10 * (q : ℤ)) + 2) < (2 : ℝ) ^ (-(2 * (q : ℤ) + 3))) ∧
      (∀ p : ℝ, 0 ≤ p → p ≤ 1 / 2 → binEntropy (1 / 2 - p) ≤ 1 - 2 * p ^ 2)) ∧
    -- (2) `[P2-LRT22-Q-NONINT]` non-divisible `n = 50, m = 7, k = 10` integer floor repair:
    ((¬ 50 ∣ (7 * 10)) ∧
      (let q := (7 * 10) / (50 - 50 / 2)
       1 ≤ q ∧ 50 * q ≤ 2 * (7 * 10) ∧ 7 * 10 ≤ 2 * 50 * q)) ∧
    -- (3) `[LRT22-E2]` even `n_free = 200, R = 1` endpoint flip & uniform `< 1 / R` central band bound:
    ((Nat.choose 200 98 < Nat.choose 200 101) ∧
      (∀ {m R : ℕ} (hR : 1 ≤ R), 2 * R + 1 ≤ m → ∀ i : Fin m,
        let D := centralBand m R
        (FinDist.uniform D (centralBand_nonempty (m := m) hR)).probEvent
          (fun x => flipBit x i ∉ D) < 1 / (R : ℝ))) ∧
    -- (4) `[LRT22-E3]` exact layered width `W = 3` on `(L + 1) * W = 21` states & step `⌊6 / 3⌋ = 2`:
    (∀ (n : ℕ) (hn : 0 < n) (B : LeveledWidthBP n 3 6) (f : Input n → Bool),
      B.Computes f →
      (B.toBoolBP hn).size = 21 ∧
      BoolBPHasLayeredWidth (B.toBoolBP hn) 3 6 ∧
      compComplexity 6 f ≤ ((6 + (6 / 3) - 1) / (6 / 3)) * 3 * Nat.clog 2 3) := by
  refine ⟨⟨?_, fun q hq => ⟨?_, ?_⟩, fun _ hp0 hp1 => binEntropy_half_sub_le hp0 hp1⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · norm_num
  · calc (2 : ℝ) ^ (-(23 * (q : ℤ))) * 2
        = (2 : ℝ) ^ (-(23 * (q : ℤ))) * (2 : ℝ) ^ (1 : ℤ) := by norm_num
      _ = (2 : ℝ) ^ (-(23 * (q : ℤ)) + 1) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      _ ≤ (2 : ℝ) ^ (-(6 * (q : ℤ) + 16)) := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  · exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  · decide
  · refine ⟨by decide, by decide, by decide⟩
  · refine Nat.lt_of_sub_pos ?_
    have h101 : Nat.choose 200 101 = Nat.choose 200 99 := by
      rw [← Nat.choose_symm (by decide : 101 ≤ 200)]
    have h98_lt : Nat.choose 200 98 < Nat.choose 200 99 := by
      have hpos : 0 < Nat.choose 200 98 := Nat.choose_pos (by decide : 98 ≤ 200)
      have heq := Nat.choose_succ_right_eq 200 98
      norm_num at heq
      nlinarith
    omega
  · intro m R hR h2R i
    have hfl := flip_out_of_centralBand_prob_le hR h2R i
    dsimp only at hfl ⊢
    refine lt_of_eq_of_lt ?_ hfl
    congr 1
    congr 1
    all_goals exact Subsingleton.elim _ _
  · intro n hn B f hcomp
    refine ⟨rfl, leveledWidthBP_toBoolBP_hasLayeredWidth hn B, ?_⟩
    simpa using leveledBP_segment_compComplexity_le (by decide : 3 ≤ 6) B hcomp

end UnifiedAndRegression

/-! ## Section 3: Complexity-Barrier Synthesis -/

section BarrierSynthesis

/-- **Consistency-Free Three-Barrier Bridge (`lrt22_with_three_barriers`):**
unites unconditional `CC_k(Maj_n) = Ω((n/k) min(log k, log(n/k)))` and width-`W` branching
program `Ω_W(n log n)` lower bounds with `three_barriers_p_vs_np_synthesis` with zero
arithmetic-consistency assumptions. -/
theorem lrt22_with_three_barriers :
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (n k : ℕ), 1 ≤ k → k ≤ n →
      c₀ * ((n : ℝ) / k) * min (Real.log k) (Real.log ((n : ℝ) / k)) ≤
        (compComplexity k (maj n) : ℝ)) ∧
    (∀ {W : ℕ}, 2 ≤ W → ∃ cW : ℝ, 0 < cW ∧ ∀ (n L : ℕ), 4 ≤ n →
      ∀ (B : BoolBP n), BoolBPHasLayeredWidth B W L → B.Computes (maj n) →
        cW * (n : ℝ) * Real.log (n : ℝ) ≤ (L : ℝ)) ∧
    ((∀ L : List Bool → Bool, PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
        PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) :=
  ⟨lrt22_theorem28_maj_composition_lb,
   fun hW => lrt22_theorem3_bounded_width_bp_length_lb hW,
   ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.1,
    PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.2.1⟩⟩

/-- **Consistency-Free Bounded-Arithmetic Witnessing Bridge (`lrt22_with_v0_vtc0_vnc1`):**
places the unconditional `Maj_n` composition and width-`W` branching-program lower bounds alongside
the `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` witnessing landscape (`v0_vtc0_vnc1_unconditional_witnessing_contrast`)
with zero arithmetic-consistency assumptions. -/
theorem lrt22_with_v0_vtc0_vnc1 :
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (n k : ℕ), 1 ≤ k → k ≤ n →
      c₀ * ((n : ℝ) / k) * min (Real.log k) (Real.log ((n : ℝ) / k)) ≤
        (compComplexity k (maj n) : ℝ)) ∧
    (∀ {W : ℕ}, 2 ≤ W → ∃ cW : ℝ, 0 < cW ∧ ∀ (n L : ℕ), 4 ≤ n →
      ∀ (B : BoolBP n), BoolBPHasLayeredWidth B W L → B.Computes (maj n) →
        cW * (n : ℝ) * Real.log (n : ℝ) ≤ (L : ℝ)) ∧
    ((∀ L Γ Δ,
        Nonempty (PNP.SecondOrderBoundedArith.V0CalcProof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ)) ∧
      Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) := by
  have hv := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1
  exact ⟨lrt22_theorem28_maj_composition_lb,
    fun hW => lrt22_theorem3_bounded_width_bp_length_lb hW,
    ⟨hv.1, hv.2.2.2.1, hv.2.2.2.2.2⟩⟩

/-- **Consistency-Free Equivalence Bridge (`lrt22_with_seven_way_not_inP`):**
packages the `Maj_n` composition lower bound and `seven_way_not_inP_satWord_equivalence` with zero
arithmetic-consistency assumptions. -/
theorem lrt22_with_seven_way_not_inP :
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (n k : ℕ), 1 ≤ k → k ≤ n →
      c₀ * ((n : ℝ) / k) * min (Real.log k) (Real.log ((n : ℝ) / k)) ≤
        (compComplexity k (maj n) : ℝ)) ∧
    (∀ {W : ℕ}, 2 ≤ W → ∃ cW : ℝ, 0 < cW ∧ ∀ (n L : ℕ), 4 ≤ n →
      ∀ (B : LeveledWidthBP n W L), B.Computes (maj n) →
        cW * (n : ℝ) * Real.log (n : ℝ) ≤ (L : ℝ)) ∧
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) :=
  ⟨lrt22_theorem28_maj_composition_lb,
   fun hW => lrt22_theorem3_leveled_width_bp_lb hW,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩

/-- **Sole Isolated `Peano` Consistency Capstone (`lrt22_grand_barrier_synthesis`):**
isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this final
synthesis theorem uniting the `Maj_n` composition lower bound, bounded-width `BoolBP` `Ω_W(n log n)`
lower bound, and `four_barrier_and_escape_route_synthesis`. -/
theorem lrt22_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (n k : ℕ), 1 ≤ k → k ≤ n →
      c₀ * ((n : ℝ) / k) * min (Real.log k) (Real.log ((n : ℝ) / k)) ≤
        (compComplexity k (maj n) : ℝ)) ∧
    (∀ (n k : ℕ), 1 ≤ k →
      compComplexity k (maj n) ≤ ((n + k - 1) / k) * Nat.clog 2 (k + 1)) ∧
    (∀ {W : ℕ}, 2 ≤ W → ∃ cW : ℝ, 0 < cW ∧ ∀ (n L : ℕ), 4 ≤ n →
      ∀ (B : BoolBP n), BoolBPHasLayeredWidth B W L → B.Computes (maj n) →
        cW * (n : ℝ) * Real.log (n : ℝ) ≤ (L : ℝ)) ∧
    (PNP.OracleCounterexample.RelativizedQ1 = PNP.OracleCounterexample.RelativizedQ1) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) := by
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨lrt22_theorem28_maj_composition_lb,
    maj_compComplexity_ub,
    fun hW => lrt22_theorem3_bounded_width_bp_length_lb hW,
    rfl,
    h4.1.1.2.2.2.2.2.2⟩

end BarrierSynthesis

end PNP.LRT22MajorityCompositionAtlas
