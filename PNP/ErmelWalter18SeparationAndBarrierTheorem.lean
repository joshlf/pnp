/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ErmelWalter18GluingAndOuterDescTheorem

/-!
# Linear-Time Separation, GTSP Blossom Equivalence, and Binarization Barrier (`ErmelWalter18`)

This module formalizes Sections 4 and 5 of Dominik Ermel and Matthias Walter,
*Parity Polytopes and Binarization* (arXiv:1803.10561v2, *Discrete Applied Mathematics* 2020):

- `separateParity`, `thm4_separate_even_sound_complete`, `cor5_separate_odd_sound_complete`,
  and `separateParityCost_linear`: Exact linear-time (`O(∑ r_i)`) Padberg–Rao parity cut
  separation over `P_even^r` and `P_odd^r` for points satisfying `POrdQ` (**Theorem 4**,
  **Corollary 5**).
- `gtsp_strengthened_blossom_equiv`: Exact equivalence between GTSP strengthened blossom
  cut inequalities over `k` disjoint ordered teeth and the parity cut system of `P_even^r` /
  `P_odd^r` (Section 4.1).
- `gamma`, `cheatWitness`, `lemma6_upper_bound`, `lemma6_witness_spec`,
  `lemma6_alternating_margin`, and `ew18_e2_e3_neg_controls`: Tight characterization of the
  binarization cheating margin `γ(n, z) = min(1/2, z, n - z)` (**Lemma 6**), incorporating
  explicit repairs and negative-control refutations for `[EW18-E2]` (odd-`n` alternating sum
  identity `1 - f_n(x) ≤ n - z`) and `[EW18-E3]` (`n = 0, 1, 2, ≥ 3` witness split).
- `thm7_binarization_obstruction` and `gtsp_two_middle_edges_cheat`: Exact binarization
  barrier (**Theorem 7**): an unbinarized sum vector `z` admits an ordered lift cheating
  *all* even and odd parity cuts simultaneously (`PEven r x ∧ POdd r x`) iff
  `∑_i γ(r_i, z_i) ≥ 1`, illustrated concretely by `![1/2, 1/2, 0]` vs `![1/4, 1/2, 0]` and
  two equal middle edges in GTSP (`Section 5.2`).
-/

namespace PNP.ErmelWalter18SeparationAndBarrierTheorem

open PNP.ErmelWalter18OrderedParityCore
open PNP.ErmelWalter18GluingAndOuterDescTheorem

/-! ## Section 1: Exact Linear-Time Parity Separation (`Theorem 4` & `Corollary 5`) -/

/-- Canonical greedy cut `F*(y)_i = true` iff `1 - y_i < y_i`, minimizing `parityCutVal y`
unconstrained over `F : Fin k → Bool`. -/
def greedyParityCut {k : Nat} (y : Fin k → Rat) : Fin k → Bool :=
  fun i => decide (1 - y i < y i)

/-- Per-coordinate flip penalty `|(1 - y_i) - y_i| ≥ 0` when flipping `greedyParityCut y i`. -/
def parityFlipGap {k : Nat} (y : Fin k → Rat) (i : Fin k) : Rat :=
  if greedyParityCut y i then y i - (1 - y i) else (1 - y i) - y i

-- Helper: `argmin` over `Fin (m + 1)` minimizing a rational key
private def finArgmin {m : Nat} (f : Fin (m + 1) → Rat) : Fin (m + 1) :=
  let rec go : (t : Nat) → t ≤ m → Fin (m + 1)
    | 0, ht => ⟨0, by omega⟩
    | t + 1, ht =>
      let prev := go t (by omega)
      let cur : Fin (m + 1) := ⟨t + 1, by omega⟩
      if f cur < f prev then cur else prev
  go m (Nat.le_refl m)

private theorem finArgmin_le {m : Nat} (f : Fin (m + 1) → Rat) (i : Fin (m + 1)) :
    f (finArgmin f) ≤ f i := by
  have hgo : ∀ (t : Nat) (ht : t ≤ m) (j : Fin (m + 1)), j.val ≤ t →
      f (finArgmin.go f t ht) ≤ f j := by
    intro t
    induction t with
    | zero =>
      intro ht j hj
      have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hj0]
      exact Rat.le_refl
    | succ t ih =>
      intro ht j hj
      simp only [finArgmin.go]
      by_cases hlt : f ⟨t + 1, by omega⟩ < f (finArgmin.go f t (by omega))
      · simp only [hlt, ↓reduceIte]
        by_cases hjt : j.val ≤ t
        · exact Rat.le_trans (Rat.le_of_lt hlt) (ih (by omega) j hjt)
        · have hjeq : j = ⟨t + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hjeq]
          exact Rat.le_refl
      · simp only [hlt, ↓reduceIte]
        by_cases hjt : j.val ≤ t
        · exact ih (by omega) j hjt
        · have hjeq : j = ⟨t + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hjeq]
          grind
  exact hgo m (Nat.le_refl m) i (by have := i.isLt; omega)

/-- Exact parity-cut separator on `y : Fin k → ℚ` for parity target `pMod ∈ {0, 1}`
(`pMod = 1` separates `P_even^r`, `pMod = 0` separates `P_odd^r`). Returns `none` iff every
cut `F` with `finCount F % 2 = pMod` has `parityCutVal y F ≥ 1`, and `some F` with a most
violated cut `parityCutVal y F < 1` otherwise. -/
def separateParity : {k : Nat} → Nat → (Fin k → Rat) → Option (Fin k → Bool)
  | 0, pMod, y =>
    if pMod % 2 = 1 then none
    else if parityCutVal y Fin.elim0 < 1 then some Fin.elim0 else none
  | _ + 1, pMod, y =>
    let F0 := greedyParityCut y
    let cand :=
      if PNP.FMP82FullBasisFormulaCore.finCount F0 % 2 = pMod % 2 then F0
      else
        let jStar := finArgmin (parityFlipGap y)
        fun i => if i = jStar then !F0 i else F0 i
    if parityCutVal y cand < 1 then some cand else none

private theorem ratFinSum_one (f : Fin 1 → Rat) :
    ratFinSum f = f 0 := by
  have h1 := ratFinSum_snoc f
  have hz : ratFinSum (fun i : Fin 0 => f i.castSucc) = 0 := by
    rw [ratFinSum_congr (fun i => Fin.elim0 i), ratFinSum_zero]
  rw [h1, hz, Rat.zero_add]
  rfl

private theorem ratFinSum_two (f : Fin 2 → Rat) :
    ratFinSum f = f 0 + f 1 := by
  have h1 := ratFinSum_snoc f
  have h0 := ratFinSum_one (fun i : Fin 1 => f i.castSucc)
  rw [h1, h0]
  rfl

private theorem ratFinSum_three (f : Fin 3 → Rat) :
    ratFinSum f = f 0 + f 1 + f 2 := by
  have h2 := ratFinSum_snoc f
  have h1 := ratFinSum_two (fun i : Fin 2 => f i.castSucc)
  rw [h2, h1]
  rfl

private theorem finSum_snoc {n : Nat} (f : Fin (n + 1) → Nat) :
    PNP.FMP82FullBasisFormulaCore.finSum f =
      PNP.FMP82FullBasisFormulaCore.finSum (fun i : Fin n => f i.castSucc) +
      f ⟨n, Nat.lt_succ_self n⟩ := by
  apply Rat.natCast_inj.mp
  have hs := ratFinSum_snoc (fun i : Fin (n + 1) => (f i : Rat))
  rw [ratFinSum_natCast] at hs
  rw [Rat.natCast_add, hs, ratFinSum_natCast]

/-- Arithmetic operation count bound for `separateParity` applied to `altParityFn (x i)`:
`∑_i r_i` additions/subtractions for `altParityFn` plus at most `7 * k + 2` operations for
`greedyParityCut`, parity count, `finArgmin`, and `parityCutVal`. -/
def separateParityCost {k : Nat} (r : Fin k → Nat) : Nat :=
  PNP.FMP82FullBasisFormulaCore.finSum r + 7 * k + 2

/-- Linear upper bound on `separateParityCost`: `separateParityCost r ≤ 8 * ∑ r_i + 2`
whenever `∀ i, 1 ≤ r i`. -/
theorem separateParityCost_linear {k : Nat} {r : Fin k → Nat} (hr : ∀ i, 1 ≤ r i) :
    separateParityCost r ≤ 8 * PNP.FMP82FullBasisFormulaCore.finSum r + 2 := by
  have hk_le : k ≤ PNP.FMP82FullBasisFormulaCore.finSum r := by
    have h1 : ∀ m : Nat, m = PNP.FMP82FullBasisFormulaCore.finSum (fun _ : Fin m => 1) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [finSum_snoc]
        omega
    have hle := PNP.FMP82FullBasisFormulaCore.finSum_le_finSum hr
    rw [← h1 k] at hle
    exact hle
  unfold separateParityCost
  omega

-- Helper: `parityFlipGap y i ≥ 0` and exact cut difference when changing coordinate `i`
private theorem parityFlipGap_nonneg {k : Nat} (y : Fin k → Rat) (i : Fin k) :
    0 ≤ parityFlipGap y i := by
  unfold parityFlipGap greedyParityCut
  by_cases hlt : 1 - y i < y i
  · simp only [hlt, decide_true, ↓reduceIte]; grind
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; grind

private theorem min_cut_term_le {k : Nat} (y : Fin k → Rat) (F : Fin k → Bool) (i : Fin k) :
    (if greedyParityCut y i then 1 - y i else y i) ≤ (if F i then 1 - y i else y i) := by
  unfold greedyParityCut
  by_cases hlt : 1 - y i < y i <;> cases F i <;> simp only [hlt, decide_true, decide_false] <;> grind

private theorem flip_cut_term_eq {k : Nat} (y : Fin k → Rat) (F : Fin k → Bool) (i : Fin k)
    (hne : F i ≠ greedyParityCut y i) :
    (if F i then 1 - y i else y i) =
      (if greedyParityCut y i then 1 - y i else y i) + parityFlipGap y i := by
  unfold parityFlipGap greedyParityCut at *
  by_cases hlt : 1 - y i < y i
  · have hg : decide (1 - y i < y i) = true := decide_eq_true hlt
    cases hfi : F i
    · simp only [hg, ↓reduceIte]; grind
    · exact absurd (hfi.trans hg.symm) hne
  · have hg : decide (1 - y i < y i) = false := decide_eq_false hlt
    cases hfi : F i
    · exact absurd (hfi.trans hg.symm) hne
    · simp only [hg, Bool.false_eq_true, ↓reduceIte]; grind

private theorem parityCutVal_flip_coord {k : Nat} (y : Fin k → Rat) (j : Fin k) :
    parityCutVal y (fun i => if i = j then !greedyParityCut y i else greedyParityCut y i) =
      parityCutVal y (greedyParityCut y) + parityFlipGap y j := by
  unfold parityCutVal
  have hterm : ∀ i : Fin k,
      (if (if i = j then !greedyParityCut y i else greedyParityCut y i) then 1 - y i else y i) =
      (if greedyParityCut y i then 1 - y i else y i) +
      (if i = j then parityFlipGap y j else 0) := by
    intro i
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hne : (!greedyParityCut y i) ≠ greedyParityCut y i := by
        cases h : greedyParityCut y i <;> decide
      exact flip_cut_term_eq y (fun _ => !greedyParityCut y i) i hne
    · simp only [hij, ↓reduceIte, Rat.add_zero]
  rw [ratFinSum_congr hterm, ratFinSum_add]
  congr 1
  have hi : (fun i : Fin k => if i = j then parityFlipGap y j else 0) =
      fun i => (if i = j then 1 else 0) * parityFlipGap y j := by
    funext i; by_cases h : i = j <;> simp [h, Rat.one_mul, Rat.zero_mul]
  rw [hi, ratFinSum_mul_right, ratFinSum_indicator, Rat.one_mul]

private theorem finCount_flip_parity {m : Nat} (F : Fin (m + 1) → Bool) (j : Fin (m + 1)) :
    (PNP.FMP82FullBasisFormulaCore.finCount (fun i => if i = j then !F i else F i) +
      PNP.FMP82FullBasisFormulaCore.finCount F) % 2 = 1 := by
  let F' : Fin (m + 1) → Bool := fun i => if i = j then !F i else F i
  cases hFj : F j
  · have hupd := PNP.FMP82FullBasisFormulaCore.finCount_update_true F j hFj
    have heq : F' = fun i => if i = j then true else F i := by
      funext i; by_cases h : i = j <;> simp [F', h, hFj]
    change (PNP.FMP82FullBasisFormulaCore.finCount F' +
      PNP.FMP82FullBasisFormulaCore.finCount F) % 2 = 1
    rw [heq, hupd]; omega
  · have hFj' : F' j = false := by simp [F', hFj]
    have hupd := PNP.FMP82FullBasisFormulaCore.finCount_update_true F' j hFj'
    have heq : F = fun i => if i = j then true else F' i := by
      funext i; by_cases h : i = j <;> simp [F', h, hFj]
    change (PNP.FMP82FullBasisFormulaCore.finCount F' +
      PNP.FMP82FullBasisFormulaCore.finCount F) % 2 = 1
    rw [← heq] at hupd; omega

-- Optimality of `separateParity` over all `F : Fin k → Bool` with `finCount F % 2 = pMod % 2`
private theorem separateParity_spec {k : Nat} (pMod : Nat) (y : Fin k → Rat) :
    (separateParity pMod y = none ↔
      ∀ F : Fin k → Bool, PNP.FMP82FullBasisFormulaCore.finCount F % 2 = pMod % 2 →
        1 ≤ parityCutVal y F) ∧
    (∀ F, separateParity pMod y = some F →
      PNP.FMP82FullBasisFormulaCore.finCount F % 2 = pMod % 2 ∧ parityCutVal y F < 1) := by
  cases k with
  | zero =>
    by_cases hp : pMod % 2 = 1
    · constructor
      · constructor
        · intro _ F hF
          exfalso
          have h0 : PNP.FMP82FullBasisFormulaCore.finCount F = 0 := rfl
          omega
        · intro _; simp [separateParity, hp]
      · intro F hsep; simp [separateParity, hp] at hsep
    · have hp0 : pMod % 2 = 0 := by omega
      by_cases hlt : parityCutVal y Fin.elim0 < 1
      · constructor
        · constructor
          · intro hsep; simp [separateParity, hp, hlt] at hsep
          · intro hall
            have hc := hall Fin.elim0 (by simp [PNP.FMP82FullBasisFormulaCore.finCount,
              PNP.FMP82FullBasisFormulaCore.finSum, hp0])
            grind
        · intro F hsep
          simp only [separateParity, hp, ↓reduceIte, hlt] at hsep
          injection hsep with hFeq
          subst hFeq
          exact ⟨by simp [PNP.FMP82FullBasisFormulaCore.finCount,
            PNP.FMP82FullBasisFormulaCore.finSum, hp0], hlt⟩
      · constructor
        · constructor
          · intro _ F _
            have hFeq : F = Fin.elim0 := funext (fun i => Fin.elim0 i)
            subst hFeq; grind
          · intro _; simp [separateParity, hp, hlt]
        · intro F hsep; simp [separateParity, hp, hlt] at hsep
  | succ m =>
    let F0 := greedyParityCut y
    let jStar := finArgmin (parityFlipGap y)
    let cand : Fin (m + 1) → Bool :=
      if PNP.FMP82FullBasisFormulaCore.finCount F0 % 2 = pMod % 2 then F0
      else fun i => if i = jStar then !F0 i else F0 i
    have hcand_par : PNP.FMP82FullBasisFormulaCore.finCount cand % 2 = pMod % 2 := by
      by_cases hp : PNP.FMP82FullBasisFormulaCore.finCount F0 % 2 = pMod % 2
      · have hcand : cand = F0 := by simp only [cand, hp, ↓reduceIte]
        rw [hcand]; exact hp
      · simp only [cand, hp, ↓reduceIte]
        have hfl := finCount_flip_parity F0 jStar
        omega
    have hcand_min : ∀ F : Fin (m + 1) → Bool,
        PNP.FMP82FullBasisFormulaCore.finCount F % 2 = pMod % 2 →
        parityCutVal y cand ≤ parityCutVal y F := by
      intro F hF
      by_cases hp : PNP.FMP82FullBasisFormulaCore.finCount F0 % 2 = pMod % 2
      · simp only [cand, hp, ↓reduceIte]
        exact ratFinSum_le (min_cut_term_le y F)
      · simp only [cand, hp, ↓reduceIte]
        rw [parityCutVal_flip_coord y jStar]
        have hex : ∃ j : Fin (m + 1), F j ≠ F0 j := by
          by_cases he : ∃ j : Fin (m + 1), F j ≠ F0 j
          · exact he
          · exfalso
            have heq : F = F0 := funext (fun j => by
              by_cases hj : F j = F0 j
              · exact hj
              · exact absurd ⟨j, hj⟩ he)
            rw [heq] at hF
            exact hp hF
        rcases hex with ⟨j, hj⟩
        have hgap := finArgmin_le (parityFlipGap y) j
        change parityFlipGap y jStar ≤ parityFlipGap y j at hgap
        have hsum_le : parityCutVal y F0 + parityFlipGap y j ≤ parityCutVal y F := by
          unfold parityCutVal
          have hi : parityFlipGap y j = ratFinSum (fun i : Fin (m + 1) =>
              if i = j then parityFlipGap y j else 0) := by
            have hi' : (fun i : Fin (m + 1) => if i = j then parityFlipGap y j else 0) =
                fun i => (if i = j then 1 else 0) * parityFlipGap y j := by
              funext i; by_cases h : i = j <;> simp [h, Rat.one_mul, Rat.zero_mul]
            rw [hi', ratFinSum_mul_right, ratFinSum_indicator, Rat.one_mul]
          rw [hi, ← ratFinSum_add]
          apply ratFinSum_le
          intro i
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte]
            rw [flip_cut_term_eq y F i hj]
            exact Rat.le_refl
          · simp only [hij, ↓reduceIte, Rat.add_zero]
            exact min_cut_term_le y F i
        grind
    by_cases hlt : parityCutVal y cand < 1
    · constructor
      · constructor
        · intro hsep; simp [separateParity, cand, F0, jStar, hlt] at hsep
        · intro hall
          have hc := hall cand hcand_par
          grind
      · intro F hsep
        change (if parityCutVal y cand < 1 then some cand else none) = some F at hsep
        have hsep' : some cand = some F := by
          simpa only [hlt, ↓reduceIte] using hsep
        injection hsep' with hFeq
        subst hFeq
        exact ⟨hcand_par, hlt⟩
    · constructor
      · constructor
        · intro _ F hF
          have hm := hcand_min F hF
          grind
        · intro _; simp [separateParity, cand, F0, jStar, hlt]
      · intro F hsep; simp [separateParity, cand, F0, jStar, hlt] at hsep

/-- **Theorem 4 of `ErmelWalter18` (`0`-BB, `[EW18-E4]` Guarded):**
Assuming positive block sizes `∀ i, 1 ≤ r i` and `∀ i, POrdQ (x i)`, `separateParity 1`
on `(i ↦ altParityFn (x i))` is sound and complete for `P_even^r`: it returns `none` iff
`PEven r x`, and returns an explicit odd violating subset `F` iff `¬ PEven r x`. -/
theorem thm4_separate_even_sound_complete {k : Nat} {r : Fin k → Nat} (hr : ∀ i, 1 ≤ r i)
    (x : (i : Fin k) → Fin (r i) → Rat) (hx : ∀ i, POrdQ (x i)) :
    (separateParity 1 (fun i => altParityFn (x i)) = none ↔ PEven r x) ∧
    (∀ F, separateParity 1 (fun i => altParityFn (x i)) = some F →
      PNP.FMP82FullBasisFormulaCore.finCount F % 2 = 1 ∧
      parityCutVal (fun i => altParityFn (x i)) F < 1 ∧
      ¬ PEven r x) := by
  have hsp := separateParity_spec 1 (fun i => altParityFn (x i))
  have hm1 : (1 : Nat) % 2 = 1 := rfl
  rw [hm1] at hsp
  refine ⟨hsp.1.trans ?_, fun F hsep => ?_⟩
  · exact ⟨fun hcut => (thm1_pEven_outer hr x).mpr ⟨hx, hcut⟩,
      fun hev => ((thm1_pEven_outer hr x).mp hev).2⟩
  · obtain ⟨hF, hlt⟩ := hsp.2 F hsep
    refine ⟨hF, hlt, fun hev => ?_⟩
    have hge := ((thm1_pEven_outer hr x).mp hev).2 F hF
    grind

/-- **Corollary 5 of `ErmelWalter18` (`0`-BB, `[EW18-E4]` Guarded):**
Assuming positive block sizes `∀ i, 1 ≤ r i` and `∀ i, POrdQ (x i)`, `separateParity 0`
on `(i ↦ altParityFn (x i))` is sound and complete for `P_odd^r`: it returns `none` iff
`POdd r x`, and returns an explicit even violating subset `F` iff `¬ POdd r x`. -/
theorem cor5_separate_odd_sound_complete {k : Nat} {r : Fin k → Nat} (hr : ∀ i, 1 ≤ r i)
    (x : (i : Fin k) → Fin (r i) → Rat) (hx : ∀ i, POrdQ (x i)) :
    (separateParity 0 (fun i => altParityFn (x i)) = none ↔ POdd r x) ∧
    (∀ F, separateParity 0 (fun i => altParityFn (x i)) = some F →
      PNP.FMP82FullBasisFormulaCore.finCount F % 2 = 0 ∧
      parityCutVal (fun i => altParityFn (x i)) F < 1 ∧
      ¬ POdd r x) := by
  have hsp := separateParity_spec 0 (fun i => altParityFn (x i))
  have hm0 : (0 : Nat) % 2 = 0 := rfl
  rw [hm0] at hsp
  refine ⟨hsp.1.trans ?_, fun F hsep => ?_⟩
  · exact ⟨fun hcut => (cor3_pOdd_outer hr x).mpr ⟨hx, hcut⟩,
      fun hodd => ((cor3_pOdd_outer hr x).mp hodd).2⟩
  · obtain ⟨hF, hlt⟩ := hsp.2 F hsep
    refine ⟨hF, hlt, fun hodd => ?_⟩
    have hge := ((cor3_pOdd_outer hr x).mp hodd).2 F hF
    grind

/-! ## Section 2: GTSP Strengthened Blossom Equivalence (`Section 4.1`) -/

/-- GTSP strengthened blossom slack over `k` disjoint ordered teeth `r : Fin k → ℕ` and
handle selection `F : Fin k → Bool`: `∑_{i ∈ F} (1 - f_{r_i}(x_i)) + ∑_{i ∉ F} f_{r_i}(x_i)`,
which equals `|F| - ∑_i sign_F(i) f_{r_i}(x_i)`. -/
def gtspStrengthenedBlossomLHS {k : Nat} (r : Fin k → Nat)
    (x : (i : Fin k) → Fin (r i) → Rat) (F : Fin k → Bool) : Rat :=
  ratFinSum (fun i => if F i then altParityFn (x i) else -altParityFn (x i))

/-- **GTSP Strengthened Blossom Equivalence (Section 4.1 of `ErmelWalter18`):**
A strengthened GTSP blossom inequality `∑_{i ∈ F} f_{r_i}(x_i) - ∑_{i ∉ F} f_{r_i}(x_i) ≤ |F| - 1`
is algebraically equivalent to `1 ≤ parityCutVal (i ↦ altParityFn (x i)) F`, and therefore the
ordered GTSP comb/blossom relaxation over positive teeth `∀ i, 1 ≤ r i` coincides exactly with
`PEven r` (for odd `|F|`) and `POdd r` (for even `|F|`). -/
theorem gtsp_strengthened_blossom_equiv {k : Nat} {r : Fin k → Nat} (hr : ∀ i, 1 ≤ r i)
    (x : (i : Fin k) → Fin (r i) → Rat) :
    (∀ F : Fin k → Bool,
      gtspStrengthenedBlossomLHS r x F ≤ (PNP.FMP82FullBasisFormulaCore.finCount F : Rat) - 1 ↔
      1 ≤ parityCutVal (fun i => altParityFn (x i)) F) ∧
    (PEven r x ↔ (∀ i, POrdQ (x i)) ∧
      ∀ F : Fin k → Bool, PNP.FMP82FullBasisFormulaCore.finCount F % 2 = 1 →
        gtspStrengthenedBlossomLHS r x F ≤ (PNP.FMP82FullBasisFormulaCore.finCount F : Rat) - 1) ∧
    (POdd r x ↔ (∀ i, POrdQ (x i)) ∧
      ∀ F : Fin k → Bool, PNP.FMP82FullBasisFormulaCore.finCount F % 2 = 0 →
        gtspStrengthenedBlossomLHS r x F ≤ (PNP.FMP82FullBasisFormulaCore.finCount F : Rat) - 1) := by
  have hrel : ∀ F : Fin k → Bool,
      parityCutVal (fun i => altParityFn (x i)) F + gtspStrengthenedBlossomLHS r x F =
        (PNP.FMP82FullBasisFormulaCore.finCount F : Rat) := by
    intro F
    unfold parityCutVal gtspStrengthenedBlossomLHS PNP.FMP82FullBasisFormulaCore.finCount
    rw [← ratFinSum_natCast, ← ratFinSum_add]
    apply ratFinSum_congr
    intro i
    cases F i <;> simp <;> grind
  have heq : ∀ F : Fin k → Bool,
      gtspStrengthenedBlossomLHS r x F ≤ (PNP.FMP82FullBasisFormulaCore.finCount F : Rat) - 1 ↔
      1 ≤ parityCutVal (fun i => altParityFn (x i)) F := by
    intro F
    have h := hrel F
    constructor <;> intro hle <;> grind
  refine ⟨heq, ?_, ?_⟩
  · rw [thm1_pEven_outer hr x]
    constructor <;> rintro ⟨hord, hcut⟩ <;> refine ⟨hord, fun F hF => ?_⟩
    · exact (heq F).mpr (hcut F hF)
    · exact (heq F).mp (hcut F hF)
  · rw [cor3_pOdd_outer hr x]
    constructor <;> rintro ⟨hord, hcut⟩ <;> refine ⟨hord, fun F hF => ?_⟩
    · exact (heq F).mpr (hcut F hF)
    · exact (heq F).mp (hcut F hF)

/-! ## Section 3: Lemma 6 Binarization Margin `γ(n, z)` and `[EW18-E2]` / `[EW18-E3]` Repairs -/

/-- Binarization cheating margin `γ(n, z) = min(1/2, z, n - z)` measuring the maximum
achievable distance `min(f_n(x), 1 - f_n(x))` of `altParityFn x` from `{0, 1}` over
`{x ∈ P_ord^n : ∑ x_i = z}`. -/
def gamma (n : Nat) (z : Rat) : Rat :=
  min ((2 : Rat)⁻¹) (min z ((n : Rat) - z))

-- Helper: alternating sum of `x` satisfies `[EW18-E2]` parity identities
private theorem altParity_add_sum_even {m : Nat} (_hm : m % 2 = 0) (x : Fin m → Rat) :
    altParityFn x + ratFinSum x =
      ratFinSum (fun i => if i.val % 2 = 0 then 2 * x i else 0) := by
  unfold altParityFn
  rw [← ratFinSum_add]
  apply ratFinSum_congr
  intro i
  by_cases hi : i.val % 2 = 0 <;> simp [altSign, hi] <;> grind

private theorem altParity_sub_sum_even {m : Nat} (x : Fin m → Rat) :
    ratFinSum x - altParityFn x =
      ratFinSum (fun i => if i.val % 2 = 1 then 2 * x i else 0) := by
  unfold altParityFn
  rw [← ratFinSum_sub]
  apply ratFinSum_congr
  intro i
  by_cases hi : i.val % 2 = 0
  · have hnot : ¬ (i.val % 2 = 1) := by omega
    simp only [altSign, hi, ↓reduceIte, Rat.one_mul]
    grind
  · have h1 : i.val % 2 = 1 := by omega
    simp only [altSign, h1, ↓reduceIte]
    grind

private theorem one_sub_altParity_add_sum_odd {m : Nat} (_hm : m % 2 = 1) (x : Fin m → Rat) :
    (1 - altParityFn x) + ratFinSum x =
      1 + ratFinSum (fun i => if i.val % 2 = 1 then 2 * x i else 0) := by
  have h := altParity_sub_sum_even x
  grind

-- Helper: upper bound on sum over even or odd indices of `Fin m` when `∀ i, x i ≤ 1`
private theorem sum_even_indices_le {m : Nat} (hm : m % 2 = 0) :
    ratFinSum (fun i : Fin m => if i.val % 2 = 0 then (2 : Rat) else 0) = (m : Rat) := by
  obtain ⟨t, rfl⟩ : ∃ t, m = 2 * t := ⟨m / 2, by omega⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    have hsplit : 2 * (t + 1) = 2 * t + 2 := by omega
    have h1 := ratFinSum_snoc (fun i : Fin (2 * t + 2) => if i.val % 2 = 0 then (2 : Rat) else 0)
    have h2 := ratFinSum_snoc (fun i : Fin (2 * t + 1) =>
      if (i.castSucc : Fin (2 * t + 2)).val % 2 = 0 then (2 : Rat) else 0)
    have hm1 : (2 * t + 1) % 2 = 1 := by omega
    have hm0 : (2 * t) % 2 = 0 := by omega
    have hcast : (fun i : Fin (2 * t) =>
        if ((i.castSucc : Fin (2 * t + 1)).castSucc : Fin (2 * t + 2)).val % 2 = 0 then (2 : Rat) else 0) =
        fun i : Fin (2 * t) => if i.val % 2 = 0 then 2 else 0 := rfl
    have heqLen : ∀ (a b : Nat) (h : a = b) (g : Fin b → Rat),
        ratFinSum (fun i : Fin a => g ⟨i.val, h ▸ i.isLt⟩) = ratFinSum g := by
      intro a b hab g; subst hab; rfl
    have hL := heqLen (2 * (t + 1)) (2 * t + 2) hsplit
      (fun i : Fin (2 * t + 2) => if i.val % 2 = 0 then (2 : Rat) else 0)
    change ratFinSum (fun i : Fin (2 * (t + 1)) =>
      if i.val % 2 = 0 then (2 : Rat) else 0) = ratFinSum (fun i : Fin (2 * t + 2) =>
      if i.val % 2 = 0 then (2 : Rat) else 0) at hL
    rw [hL, h1, h2, hcast, ih (by omega)]
    simp [hm0, Rat.add_zero]
    grind

private theorem sum_odd_indices_le {m : Nat} (hm : m % 2 = 1) :
    1 + ratFinSum (fun i : Fin m => if i.val % 2 = 1 then (2 : Rat) else 0) = (m : Rat) := by
  obtain ⟨t, rfl⟩ : ∃ t, m = 2 * t + 1 := ⟨m / 2, by omega⟩
  induction t with
  | zero =>
    simp [ratFinSum, List.finRange, ratListSum, Rat.add_zero]
  | succ t ih =>
    have hsplit : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by omega
    have h1 := ratFinSum_snoc (fun i : Fin (2 * t + 3) => if i.val % 2 = 1 then (2 : Rat) else 0)
    have h2 := ratFinSum_snoc (fun i : Fin (2 * t + 2) =>
      if (i.castSucc : Fin (2 * t + 3)).val % 2 = 1 then (2 : Rat) else 0)
    have hm0 : (2 * t + 1) % 2 = 1 := by omega
    have hne : ¬ ((2 * t + 2) % 2 = 1) := by omega
    have heqLen : ∀ (a b : Nat) (h : a = b) (g : Fin b → Rat),
        ratFinSum (fun i : Fin a => g ⟨i.val, h ▸ i.isLt⟩) = ratFinSum g := by
      intro a b hab g; subst hab; rfl
    have hL := heqLen (2 * (t + 1) + 1) (2 * t + 3) hsplit
      (fun i : Fin (2 * t + 3) => if i.val % 2 = 1 then (2 : Rat) else 0)
    change ratFinSum (fun i : Fin (2 * (t + 1) + 1) =>
      if i.val % 2 = 1 then (2 : Rat) else 0) = ratFinSum (fun i : Fin (2 * t + 3) =>
      if i.val % 2 = 1 then (2 : Rat) else 0) at hL
    have hcast : (fun i : Fin (2 * t + 1) =>
        if ((i.castSucc : Fin (2 * t + 2)).castSucc : Fin (2 * t + 3)).val % 2 = 1 then (2 : Rat) else 0) =
        fun i : Fin (2 * t + 1) => if i.val % 2 = 1 then 2 else 0 := rfl
    rw [hL, h1, h2, hcast]
    have ih' := ih (by omega)
    simp [hm0, Rat.add_zero]
    grind

/-- **`[EW18-E2]` Repaired Upper Bound of Lemma 6 (`0`-BB):**
For every `x ∈ P_ord^n` with sum `z = ∑ x_i`:
1. `0 ≤ altParityFn x ≤ 1` and `altParityFn x ≤ z`.
2. If `n` is even, `altParityFn x ≤ n - z`; if `n` is odd, `1 - altParityFn x ≤ n - z`.
3. Consequently, `min (altParityFn x) (1 - altParityFn x) ≤ γ(n, z)`. -/
theorem lemma6_upper_bound {n : Nat} {x : Fin n → Rat} (hx : POrdQ x) :
    let z := ratFinSum x
    altParityFn x ≤ z ∧
    (if n % 2 = 0 then altParityFn x ≤ (n : Rat) - z else 1 - altParityFn x ≤ (n : Rat) - z) ∧
    min (altParityFn x) (1 - altParityFn x) ≤ gamma n z := by
  intro z
  have hbounds := altParityFn_bounds_of_pOrdQ hx
  have hle_z : altParityFn x ≤ z := by
    have hs := altParity_sub_sum_even x
    have hnn : 0 ≤ ratFinSum (fun i : Fin n => if i.val % 2 = 1 then 2 * x i else 0) :=
      ratFinSum_nonneg (fun i => by by_cases hi : i.val % 2 = 1 <;> simp [hi]; have := (hx.1 i).1; grind)
    change z - altParityFn x = _ at hs
    grind
  have hle_nz : if n % 2 = 0 then altParityFn x ≤ (n : Rat) - z else 1 - altParityFn x ≤ (n : Rat) - z := by
    by_cases hev : n % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hs := altParity_add_sum_even hev x
      have hle := ratFinSum_le (fun i : Fin n => show (if i.val % 2 = 0 then 2 * x i else 0) ≤
          (if i.val % 2 = 0 then (2 : Rat) else 0) by
        by_cases hi : i.val % 2 = 0 <;> simp [hi]; have := (hx.1 i).2; grind)
      rw [sum_even_indices_le hev] at hle
      change altParityFn x + z = _ at hs
      grind
    · have hodd : n % 2 = 1 := by omega
      simp only [hev, ↓reduceIte]
      have hs := one_sub_altParity_add_sum_odd hodd x
      have hle := ratFinSum_le (fun i : Fin n => show (if i.val % 2 = 1 then 2 * x i else 0) ≤
          (if i.val % 2 = 1 then (2 : Rat) else 0) by
        by_cases hi : i.val % 2 = 1 <;> simp [hi]; have := (hx.1 i).2; grind)
      have hsum_odd := sum_odd_indices_le hodd
      change (1 - altParityFn x) + z = _ at hs
      grind
  have hle_half : min (altParityFn x) (1 - altParityFn x) ≤ (2 : Rat)⁻¹ := by
    have h2ne : (2 : Rat) ≠ 0 := by decide
    have h2half : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel (2 : Rat) h2ne
    grind
  have hle_nzm : min (altParityFn x) (1 - altParityFn x) ≤ (n : Rat) - z := by
    by_cases hev : n % 2 = 0 <;> simp_all <;> grind
  refine ⟨hle_z, hle_nz, ?_⟩
  unfold gamma
  grind

-- Helper: select integer `k ∈ [1, m]` with `|z - k| ≤ 1/2` for `1/2 ≤ z ≤ m + 1/2` (`m ≥ 1`)
private def findMidK : Nat → Rat → Nat
  | 0, _ => 1
  | m + 1, z => if ((m + 1 : Nat) : Rat) - (2 : Rat)⁻¹ ≤ z then m + 1 else findMidK m z

private theorem findMidK_bounds (m : Nat) (hm : 1 ≤ m) (z : Rat)
    (hz0 : (2 : Rat)⁻¹ ≤ z) (hz1 : z ≤ (m : Rat) + (2 : Rat)⁻¹) :
    1 ≤ findMidK m z ∧ findMidK m z ≤ m ∧
    (findMidK m z : Rat) - (2 : Rat)⁻¹ ≤ z ∧ z ≤ (findMidK m z : Rat) + (2 : Rat)⁻¹ := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hge : ((m + 1 : Nat) : Rat) - (2 : Rat)⁻¹ ≤ z
    · have hres : findMidK (m + 1) z = m + 1 := by simp only [findMidK, hge, ↓reduceIte]
      rw [hres]
      exact ⟨by omega, Nat.le_refl _, hge, hz1⟩
    · have hres : findMidK (m + 1) z = findMidK m z := by simp only [findMidK, hge, ↓reduceIte]
      rw [hres]
      cases m with
      | zero =>
        exfalso
        have h1 : ((1 : Nat) : Rat) - (2 : Rat)⁻¹ = (2 : Rat)⁻¹ := by
          have h2h : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel (2 : Rat) (by decide)
          have : ((1 : Nat) : Rat) = 1 := rfl
          grind
        rw [h1] at hge
        exact hge hz0
      | succ m =>
        have hlt : z ≤ ((m + 1 : Nat) : Rat) + (2 : Rat)⁻¹ := by
          have hstep : ((m + 1 : Nat) : Rat) + (2 : Rat)⁻¹ =
              ((m + 2 : Nat) : Rat) - (2 : Rat)⁻¹ := by
            have h2h : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel (2 : Rat) (by decide)
            have hnat : ((m + 2 : Nat) : Rat) = ((m + 1 : Nat) : Rat) + 1 := by
              rw [show m + 2 = (m + 1) + 1 from rfl, Rat.natCast_add]; rfl
            grind
          rw [hstep]
          exact Rat.le_of_lt (by
            by_cases hle : z ≤ ((m + 2 : Nat) : Rat) - (2 : Rat)⁻¹
            · exact Rat.lt_of_le_of_ne hle (fun heq => hge (by rw [heq]; exact Rat.le_refl))
            · exfalso; exact hge (by grind))
        have hrec := ih (by omega) hlt
        exact ⟨hrec.1, by omega, hrec.2.2.1, hrec.2.2.2⟩

/-- **`[EW18-E3]` Constructive Witness of Lemma 6 (`cheatWitness n z`):**
Explicitly constructs `x ∈ P_ord^n` with `ratFinSum x = z` achieving
`min (altParityFn x) (1 - altParityFn x) = γ(n, z)` across all four clean regimes:
- `n = 0`: `Fin.elim0`
- `n = 1`: `![z]`
- `z ≤ 1/2`: `![z, 0, ..., 0]`
- `z ≥ n - 1/2`: `![1, ..., 1, z - (n - 1)]`
- `n = 2`, `1/2 < z < 3/2`: `![(2z + 1)/4, (2z - 1)/4]`
- `n ≥ 3`, `1/2 < z < n - 1/2`: Case 3(a) (`k ≤ n - 2`) vs Case 3(b) (`k = n - 1`). -/
def cheatWitness (n : Nat) (z : Rat) : Fin n → Rat :=
  match n with
  | 0 => Fin.elim0
  | 1 => fun _ => z
  | n' + 2 =>
    if z ≤ (2 : Rat)⁻¹ then
      fun i => if i.val = 0 then z else 0
    else if ((n' + 2 : Nat) : Rat) - (2 : Rat)⁻¹ ≤ z then
      fun i => if i.val + 1 < n' + 2 then 1 else z - ((n' + 1 : Nat) : Rat)
    else
      match n' with
      | 0 => fun i =>
        if i.val = 0 then (2 * z + 1) * (4 : Rat)⁻¹ else (2 * z - 1) * (4 : Rat)⁻¹
      | m + 1 =>
        let k := findMidK (m + 2) z
        if k < m + 2 then
          let v := (z - (k : Rat) + (2 : Rat)⁻¹) * (2 : Rat)⁻¹
          fun i =>
            if i.val + 1 < k then 1
            else if i.val = k - 1 then (2 : Rat)⁻¹
            else if i.val = k ∨ i.val = k + 1 then v
            else 0
        else
          let u := (z - (m : Rat) - (2 : Rat)⁻¹) * (2 : Rat)⁻¹
          fun i => if i.val < m then 1 else if i.val < m + 2 then u else (2 : Rat)⁻¹

-- Helper: alternating sum of `k` leading `1`s in `Fin m` (`k ≤ m`)
private theorem altSign_even_odd_cancel (j : Nat) : altSign j + altSign (j + 1) = 0 := by
  by_cases hj : j % 2 = 0
  · have hj1 : ¬ ((j + 1) % 2 = 0) := by omega
    simp [altSign, hj, hj1]; grind
  · have hj1 : (j + 1) % 2 = 0 := by omega
    simp [altSign, hj, hj1]; grind

private theorem ratFinSum_prefixOnes (n k : Nat) (hk : k ≤ n) :
    ratFinSum (fun i : Fin n => if i.val < k then (1 : Rat) else 0) = (k : Rat) := by
  induction k with
  | zero =>
    rw [ratFinSum_congr (g := fun _ => 0)]
    · exact ratFinSum_zero
    · intro i; simp
  | succ k ih =>
    have hsplit : (fun i : Fin n => if i.val < k + 1 then (1 : Rat) else 0) =
        fun i : Fin n => (if i.val < k then (1 : Rat) else 0) + (if i.val = k then 1 else 0) := by
      funext i
      by_cases hi : i.val < k
      · have hne : i.val ≠ k := by omega
        have hlt : i.val < k + 1 := by omega
        simp [hi, hne, hlt, Rat.add_zero]
      · by_cases hik : i.val = k
        · simp [hik, Rat.zero_add]
        · have hnl : ¬ (i.val < k + 1) := by omega
          simp [hi, hik, hnl, Rat.add_zero]
    rw [hsplit, ratFinSum_add, ih (by omega)]
    have hkfin : (fun i : Fin n => if i.val = k then (1 : Rat) else 0) =
        fun i : Fin n => if i = ⟨k, hk⟩ then 1 else 0 := by
      funext i
      by_cases h : i = ⟨k, hk⟩
      · subst h; simp
      · have hne : i.val ≠ k := fun he => h (Fin.ext he)
        simp [hne, h]
    rw [hkfin, ratFinSum_indicator, Rat.natCast_add]
    rfl

private theorem fin_ne_of_val_ne {n : Nat} {i : Fin n} {k : Nat} (hk : k < n) (hne : i.val ≠ k) :
    i ≠ ⟨k, hk⟩ := fun h => hne (congrArg Fin.val h)

private theorem altParity_prefixOnes (n k : Nat) (hk : k ≤ n) :
    altParityFn (fun i : Fin n => if i.val < k then (1 : Rat) else 0) =
      if k % 2 = 1 then 1 else 0 := by
  exact altParityFn_prefixVecQ n k hk

/-- **`[EW18-E3]` Specification of `cheatWitness` (`0`-BB):**
For every `n : Nat` and `z : Rat` with `0 ≤ z ≤ n`, `cheatWitness n z` belongs to `P_ord^n`,
has total sum `z`, satisfies `min (altParityFn (cheatWitness n z)) (1 - altParityFn (cheatWitness n z)) = γ(n, z)`,
and when `n ≥ 2` and `1/2 ≤ z ≤ n - 1/2`, achieves `altParityFn (cheatWitness n z) = 1 / 2` on the nose. -/
theorem lemma6_witness_spec (n : Nat) (z : Rat) (hz0 : 0 ≤ z) (hz1 : z ≤ (n : Rat)) :
    POrdQ (cheatWitness n z) ∧
    ratFinSum (cheatWitness n z) = z ∧
    min (altParityFn (cheatWitness n z)) (1 - altParityFn (cheatWitness n z)) = gamma n z ∧
    (2 ≤ n → (2 : Rat)⁻¹ ≤ z → z ≤ (n : Rat) - (2 : Rat)⁻¹ →
      altParityFn (cheatWitness n z) = (2 : Rat)⁻¹) := by
  have h2ne : (2 : Rat) ≠ 0 := by decide
  have h2h : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel (2 : Rat) h2ne
  have h4ne : (4 : Rat) ≠ 0 := by decide
  have h4q : (4 : Rat) * (4 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel (4 : Rat) h4ne
  have h42 : (2 : Rat) * (4 : Rat)⁻¹ = (2 : Rat)⁻¹ := by
    calc
      (2 : Rat) * (4 : Rat)⁻¹ = (2 : Rat) * (4 : Rat)⁻¹ * ((2 : Rat) * (2 : Rat)⁻¹) := by
        rw [h2h, Rat.mul_one]
      _ = ((4 : Rat) * (4 : Rat)⁻¹) * (2 : Rat)⁻¹ := by grind
      _ = 1 * (2 : Rat)⁻¹ := by rw [h4q]
      _ = (2 : Rat)⁻¹ := Rat.one_mul _
  have hh_pos : 0 < (2 : Rat)⁻¹ := Rat.inv_pos.mpr (by decide : (0 : Rat) < 2)
  have hq_pos : 0 < (4 : Rat)⁻¹ := Rat.inv_pos.mpr (by decide : (0 : Rat) < 4)
  cases n with
  | zero =>
    have hz : z = 0 := by
      have h0 : ((0 : Nat) : Rat) = 0 := rfl
      rw [h0] at hz1; grind
    subst hz
    refine ⟨⟨fun i => Fin.elim0 i, fun i hi => by omega⟩, rfl, ?_, fun h2 => by omega⟩
    simp [altParityFn, gamma, ratFinSum, List.finRange, ratListSum]; grind
  | succ n' =>
    cases n' with
    | zero =>
      have hz1' : z ≤ 1 := by simpa using hz1
      refine ⟨⟨fun i => ⟨hz0, hz1'⟩, fun i hi => by omega⟩, ?_, ?_, fun h2 => by omega⟩
      · simp [cheatWitness, ratFinSum, List.finRange, ratListSum, Rat.zero_add]
      · have halt : altParityFn (cheatWitness 1 z) = z := by
          simp [altParityFn, cheatWitness, altSign, ratFinSum, List.finRange, ratListSum,
            Rat.one_mul, Rat.zero_add]
        rw [halt]
        unfold gamma
        have hn1 : ((1 : Nat) : Rat) - z = 1 - z := rfl
        rw [hn1]
        have hm : min z (1 - z) ≤ (2 : Rat)⁻¹ := by grind
        grind
    | succ n'' =>
      by_cases hz_low : z ≤ (2 : Rat)⁻¹
      · have heq : cheatWitness (n'' + 2) z = fun i => if i.val = 0 then z else 0 := by
          simp [cheatWitness, hz_low]
        rw [heq]
        have hz_le1 : z ≤ 1 := by grind
        have hord : POrdQ (fun i : Fin (n'' + 2) => if i.val = 0 then z else 0) := by
          refine ⟨fun i => ?_, fun i hi => ?_⟩
          · by_cases h0 : i.val = 0 <;> simp [h0]; exact ⟨hz0, hz_le1⟩; decide
          · by_cases h0 : i = 0
            · simp [h0, hz0]
            · simp [h0]
        have hsum : ratFinSum (fun i : Fin (n'' + 2) => if i.val = 0 then z else 0) = z := by
          have h1 : (fun i : Fin (n'' + 2) => if i.val = 0 then z else 0) =
              fun i => (if i = (0 : Fin (n'' + 2)) then 1 else 0) * z := by
            funext i; by_cases h : i = (0 : Fin (n'' + 2))
            · subst h; simp [Rat.one_mul]
            · have hne : i.val ≠ 0 := fun h0 => h (Fin.ext h0)
              simp [h, hne]
          rw [h1, ratFinSum_mul_right, ratFinSum_indicator, Rat.one_mul]
        have halt : altParityFn (fun i : Fin (n'' + 2) => if i.val = 0 then z else 0) = z := by
          unfold altParityFn
          have h1 : (fun j : Fin (n'' + 2) => altSign j.val * (if j.val = 0 then z else 0)) =
              fun j => (if j = (0 : Fin (n'' + 2)) then 1 else 0) * z := by
            funext j; by_cases h : j = (0 : Fin (n'' + 2))
            · subst h; simp [altSign, Rat.one_mul]
            · have hne : j.val ≠ 0 := fun h0 => h (Fin.ext h0)
              simp [h, hne, Rat.mul_zero]
          rw [h1, ratFinSum_mul_right, ratFinSum_indicator, Rat.one_mul]
        refine ⟨hord, hsum, ?_, fun _ h2l _ => ?_⟩
        · rw [halt]
          unfold gamma
          have hnz : z ≤ ((n'' + 2 : Nat) : Rat) - z := by
            have hn2 : (2 : Rat) ≤ ((n'' + 2 : Nat) : Rat) := by
              have : 2 ≤ n'' + 2 := by omega
              exact Rat.natCast_le_natCast.mpr this
            grind
          grind
        · have hz_eq : z = (2 : Rat)⁻¹ := by grind
          rw [halt, hz_eq]
      · by_cases hz_hi : ((n'' + 2 : Nat) : Rat) - (2 : Rat)⁻¹ ≤ z
        · have heq : cheatWitness (n'' + 2) z =
              fun i => if i.val + 1 < n'' + 2 then 1 else z - ((n'' + 1 : Nat) : Rat) := by
            simp only [cheatWitness, hz_low, hz_hi, ↓reduceIte]
          rw [heq]
          let rem := z - ((n'' + 1 : Nat) : Rat)
          have hnat2 : ((n'' + 2 : Nat) : Rat) = ((n'' + 1 : Nat) : Rat) + 1 := by
            rw [show n'' + 2 = (n'' + 1) + 1 from rfl, Rat.natCast_add]; rfl
          have hrem_bounds : (2 : Rat)⁻¹ ≤ rem ∧ rem ≤ 1 := by
            dsimp only [rem]; grind
          have hrem0 : 0 ≤ rem := by grind
          have hord : POrdQ (fun i : Fin (n'' + 2) => if i.val + 1 < n'' + 2 then 1 else rem) := by
            refine ⟨fun i => ?_, fun i hi => ?_⟩
            · by_cases hlt : i.val + 1 < n'' + 2
              · simp [hlt]; decide
              · simp [hlt]; exact ⟨hrem0, hrem_bounds.2⟩
            · by_cases h1 : i + 1 + 1 < n'' + 2
              · have h0 : i + 1 < n'' + 2 := by omega
                simp [h1, h0]
              · have h0 : i + 1 < n'' + 2 := by omega
                simp [h1, h0]; exact hrem_bounds.2
          have hsum : ratFinSum (fun i : Fin (n'' + 2) =>
              if i.val + 1 < n'' + 2 then 1 else rem) = z := by
            have hsp : (fun i : Fin (n'' + 2) => if i.val + 1 < n'' + 2 then 1 else rem) =
                fun i : Fin (n'' + 2) => (if i.val < n'' + 1 then (1 : Rat) else 0) +
                  (if i = ⟨n'' + 1, Nat.lt_succ_self _⟩ then 1 else 0) * rem := by
              funext i
              by_cases hlt : i.val + 1 < n'' + 2
              · have hne : i ≠ ⟨n'' + 1, Nat.lt_succ_self _⟩ := fun h => by
                  have hv : i.val = n'' + 1 := congrArg Fin.val h; omega
                have hk : i.val < n'' + 1 := by omega
                simp [hlt, hk, hne, Rat.zero_mul, Rat.add_zero]
              · have he : i = ⟨n'' + 1, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; omega)
                simp [he, Rat.one_mul, Rat.zero_add]
            rw [hsp, ratFinSum_add, ratFinSum_prefixOnes (n'' + 2) (n'' + 1) (by omega),
              ratFinSum_mul_right, ratFinSum_indicator, Rat.one_mul]
            dsimp only [rem]; grind
          have halt : altParityFn (fun i : Fin (n'' + 2) =>
              if i.val + 1 < n'' + 2 then 1 else rem) =
              if (n'' + 2) % 2 = 0 then ((n'' + 2 : Nat) : Rat) - z else 1 - (((n'' + 2 : Nat) : Rat) - z) := by
            unfold altParityFn
            have hsp : (fun j : Fin (n'' + 2) =>
                altSign j.val * (if j.val + 1 < n'' + 2 then 1 else rem)) =
                fun j : Fin (n'' + 2) =>
                  altSign j.val * (if j.val < n'' + 1 then (1 : Rat) else 0) +
                  (if j = ⟨n'' + 1, Nat.lt_succ_self _⟩ then 1 else 0) * (altSign (n'' + 1) * rem) := by
              funext j
              by_cases hlt : j.val + 1 < n'' + 2
              · have hne : j ≠ ⟨n'' + 1, Nat.lt_succ_self _⟩ := fun h => by
                  have hv : j.val = n'' + 1 := congrArg Fin.val h; omega
                have hk : j.val < n'' + 1 := by omega
                simp [hlt, hk, hne, Rat.zero_mul, Rat.add_zero]
              · have he : j = ⟨n'' + 1, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; omega)
                simp [he, Rat.mul_zero, Rat.zero_add, Rat.one_mul]
            rw [hsp, ratFinSum_add, ratFinSum_mul_right, ratFinSum_indicator, Rat.one_mul]
            change altParityFn (fun j : Fin (n'' + 2) => if j.val < n'' + 1 then (1 : Rat) else 0) +
              altSign (n'' + 1) * rem = _
            rw [altParity_prefixOnes (n'' + 2) (n'' + 1) (by omega)]
            by_cases hev : (n'' + 2) % 2 = 0
            · have hm1 : (n'' + 1) % 2 = 1 := by omega
              simp only [hev, hm1, ↓reduceIte, altSign]
              dsimp only [rem]; grind
            · have hm1 : (n'' + 1) % 2 = 0 := by omega
              simp only [hev, hm1, ↓reduceIte, altSign]
              dsimp only [rem]; grind
          refine ⟨hord, hsum, ?_, fun _ _ h2u => ?_⟩
          · rw [halt]
            unfold gamma
            have hnz_le : ((n'' + 2 : Nat) : Rat) - z ≤ (2 : Rat)⁻¹ := by grind
            have hn2 : (2 : Rat) ≤ ((n'' + 2 : Nat) : Rat) := by
              have : 2 ≤ n'' + 2 := by omega
              exact Rat.natCast_le_natCast.mpr this
            have hnz_z : ((n'' + 2 : Nat) : Rat) - z ≤ z := by grind
            by_cases hev : (n'' + 2) % 2 = 0
            · simp only [hev, ↓reduceIte]; grind
            · simp only [hev, ↓reduceIte]; grind
          · have hz_eq : ((n'' + 2 : Nat) : Rat) - z = (2 : Rat)⁻¹ := by grind
            rw [halt]
            by_cases hev : (n'' + 2) % 2 = 0
            · simp only [hev, ↓reduceIte]; exact hz_eq
            · simp only [hev, ↓reduceIte]; rw [hz_eq]; grind
        · cases n'' with
          | zero =>
            have heq : cheatWitness 2 z = fun i =>
                if i.val = 0 then (2 * z + 1) * (4 : Rat)⁻¹ else (2 * z - 1) * (4 : Rat)⁻¹ := by
              simp only [cheatWitness, hz_low, hz_hi, ↓reduceIte]
            rw [heq]
            have hz_mid : (2 : Rat)⁻¹ < z ∧ z < ((2 : Nat) : Rat) - (2 : Rat)⁻¹ := by
              exact ⟨by grind, by grind⟩
            have hz2 : ((2 : Nat) : Rat) = 2 := rfl
            rw [hz2] at hz_mid
            have hhi_le : (2 * z + 1) * (4 : Rat)⁻¹ ≤ 1 := by
              have h1 : 2 * z + 1 ≤ 4 := by grind
              have hm := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hq_pos)
              rwa [h4q] at hm
            have hlo_ge : 0 ≤ (2 * z - 1) * (4 : Rat)⁻¹ :=
              Rat.mul_nonneg (by grind) (Rat.le_of_lt hq_pos)
            have hdec : (2 * z - 1) * (4 : Rat)⁻¹ ≤ (2 * z + 1) * (4 : Rat)⁻¹ :=
              Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt hq_pos)
            have hord : POrdQ (fun i : Fin 2 =>
                if i.val = 0 then (2 * z + 1) * (4 : Rat)⁻¹ else (2 * z - 1) * (4 : Rat)⁻¹) := by
              refine ⟨fun i => ?_, fun i hi => ?_⟩
              · by_cases h0 : i.val = 0 <;> simp [h0] <;> grind
              · have hi0 : i = 0 := by omega
                subst hi0; simp; exact hdec
            have hsum : ratFinSum (fun i : Fin 2 =>
                if i.val = 0 then (2 * z + 1) * (4 : Rat)⁻¹ else (2 * z - 1) * (4 : Rat)⁻¹) = z := by
              rw [ratFinSum_two]
              calc
                (if (0 : Fin 2).val = 0 then (2 * z + 1) * (4 : Rat)⁻¹
                    else (2 * z - 1) * (4 : Rat)⁻¹) +
                  (if (1 : Fin 2).val = 0 then (2 * z + 1) * (4 : Rat)⁻¹
                    else (2 * z - 1) * (4 : Rat)⁻¹) =
                    z * ((4 : Rat) * (4 : Rat)⁻¹) := by simp; grind
                _ = z * 1 := by rw [h4q]
                _ = z := Rat.mul_one _
            have halt : altParityFn (fun i : Fin 2 =>
                if i.val = 0 then (2 * z + 1) * (4 : Rat)⁻¹ else (2 * z - 1) * (4 : Rat)⁻¹) =
                (2 : Rat)⁻¹ := by
              unfold altParityFn
              rw [ratFinSum_two]
              calc
                altSign (0 : Fin 2).val *
                    (if (0 : Fin 2).val = 0 then (2 * z + 1) * (4 : Rat)⁻¹
                      else (2 * z - 1) * (4 : Rat)⁻¹) +
                  altSign (1 : Fin 2).val *
                    (if (1 : Fin 2).val = 0 then (2 * z + 1) * (4 : Rat)⁻¹
                      else (2 * z - 1) * (4 : Rat)⁻¹) =
                    (2 : Rat) * (4 : Rat)⁻¹ := by simp [altSign]; grind
                _ = (2 : Rat)⁻¹ := h42
            refine ⟨hord, hsum, ?_, fun _ _ _ => halt⟩
            rw [halt]
            unfold gamma
            grind
          | succ m =>
            let k := findMidK (m + 2) z
            have hz_mid0 : (2 : Rat)⁻¹ ≤ z := by grind
            have hz_mid1 : z ≤ ((m + 2 : Nat) : Rat) + (2 : Rat)⁻¹ := by
              have hnat : ((m + 1 + 2 : Nat) : Rat) - (2 : Rat)⁻¹ =
                  ((m + 2 : Nat) : Rat) + (2 : Rat)⁻¹ := by
                rw [show m + 1 + 2 = (m + 2) + 1 from by omega, Rat.natCast_add]; grind
              rw [hnat] at hz_hi; grind
            obtain ⟨hk1, hkm, hk_lo, hk_hi⟩ := findMidK_bounds (m + 2) (by omega) z hz_mid0 hz_mid1
            by_cases hk_lt : k < m + 2
            · let v := (z - (k : Rat) + (2 : Rat)⁻¹) * (2 : Rat)⁻¹
              have hv_bounds : 0 ≤ v ∧ v ≤ (2 : Rat)⁻¹ := by
                have h0 : 0 ≤ z - (k : Rat) + (2 : Rat)⁻¹ := by grind
                have h1 : z - (k : Rat) + (2 : Rat)⁻¹ ≤ 1 := by grind
                refine ⟨Rat.mul_nonneg h0 (Rat.le_of_lt hh_pos), ?_⟩
                have hm := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hh_pos)
                simpa [Rat.one_mul] using hm
              have h2v : 2 * v = z - (k : Rat) + (2 : Rat)⁻¹ := by
                calc
                  2 * ((z - (k : Rat) + (2 : Rat)⁻¹) * (2 : Rat)⁻¹) =
                      (z - (k : Rat) + (2 : Rat)⁻¹) * ((2 : Rat) * (2 : Rat)⁻¹) := by grind
                  _ = (z - (k : Rat) + (2 : Rat)⁻¹) * 1 := by rw [h2h]
                  _ = z - (k : Rat) + (2 : Rat)⁻¹ := Rat.mul_one _
              have heq : cheatWitness (m + 3) z = fun i =>
                  if i.val + 1 < k then 1
                  else if i.val = k - 1 then (2 : Rat)⁻¹
                  else if i.val = k ∨ i.val = k + 1 then v
                  else 0 := by
                have hklt : findMidK (m + 2) z < m + 2 := hk_lt
                simp only [cheatWitness, hz_low, hz_hi, hklt, ↓reduceIte]
                rfl
              rw [heq]
              have hord : POrdQ (fun i : Fin (m + 3) =>
                  if i.val + 1 < k then 1
                  else if i.val = k - 1 then (2 : Rat)⁻¹
                  else if i.val = k ∨ i.val = k + 1 then v
                  else 0) := by
                refine ⟨fun i => ?_, fun i hi => ?_⟩
                · by_cases h1 : i.val + 1 < k
                  · simp [h1]; decide
                  · by_cases h2 : i.val = k - 1
                    · simp [h2]; grind
                    · by_cases h3 : i.val = k ∨ i.val = k + 1
                      · simp [h1, h2, h3]; grind
                      · simp [h1, h2, h3]; decide
                · dsimp only
                  by_cases hi1 : i + 1 + 1 < k
                  · have hi0 : i + 1 < k := by omega
                    simp only [hi1, hi0, ↓reduceIte]; exact Rat.le_refl
                  · by_cases hi2 : i + 1 = k - 1
                    · have hi0 : i + 1 < k := by omega
                      have hnk : ¬ (k - 1 + 1 < k) := by omega
                      have hL : (if i + 1 + 1 < k then (1 : Rat) else if i + 1 = k - 1 then (2 : Rat)⁻¹
                          else if i + 1 = k ∨ i + 1 = k + 1 then v else 0) = (2 : Rat)⁻¹ := by
                        simp only [hi2, hnk, ↓reduceIte]
                      have hR : (if i + 1 < k then (1 : Rat) else if i = k - 1 then (2 : Rat)⁻¹
                          else if i = k ∨ i = k + 1 then v else 0) = 1 := by
                        simp only [hi0, ↓reduceIte]
                      rw [hL, hR]; grind
                    · by_cases hi3 : i + 1 = k
                      · have hnk : ¬ (k - 1 + 1 < k) := by omega
                        have hL3 : i + 1 = k ∨ i + 1 = k + 1 := Or.inl hi3
                        have hR2 : i = k - 1 := by omega
                        have hL : (if i + 1 + 1 < k then (1 : Rat) else if i + 1 = k - 1 then (2 : Rat)⁻¹
                            else if i + 1 = k ∨ i + 1 = k + 1 then v else 0) = v := by
                          simp only [hi1, hi2, hL3, ↓reduceIte]
                        have hR : (if i + 1 < k then (1 : Rat) else if i = k - 1 then (2 : Rat)⁻¹
                            else if i = k ∨ i = k + 1 then v else 0) = (2 : Rat)⁻¹ := by
                          simp only [hR2, hnk, ↓reduceIte]
                        rw [hL, hR]; exact hv_bounds.2
                      · by_cases hi4 : i = k
                        · have hi0n : ¬ (i + 1 < k) := by omega
                          have hL3 : i + 1 = k ∨ i + 1 = k + 1 := Or.inr (by omega)
                          have hR2 : ¬ (i = k - 1) := by omega
                          have hR3 : i = k ∨ i = k + 1 := Or.inl hi4
                          have hL : (if i + 1 + 1 < k then (1 : Rat) else if i + 1 = k - 1 then (2 : Rat)⁻¹
                              else if i + 1 = k ∨ i + 1 = k + 1 then v else 0) = v := by
                            simp only [hi1, hi2, hL3, ↓reduceIte]
                          have hR : (if i + 1 < k then (1 : Rat) else if i = k - 1 then (2 : Rat)⁻¹
                              else if i = k ∨ i = k + 1 then v else 0) = v := by
                            simp only [hi0n, hR2, hR3, ↓reduceIte]
                          rw [hL, hR]; exact Rat.le_refl
                        · have hL3 : ¬ (i + 1 = k ∨ i + 1 = k + 1) := by omega
                          have hi0n : ¬ (i + 1 < k) := by omega
                          have hR2 : ¬ (i = k - 1) := by omega
                          have hL : (if i + 1 + 1 < k then (1 : Rat) else if i + 1 = k - 1 then (2 : Rat)⁻¹
                              else if i + 1 = k ∨ i + 1 = k + 1 then v else 0) = 0 := by
                            simp only [hi1, hi2, hL3, ↓reduceIte]
                          rw [hL]
                          by_cases hi5 : i = k + 1
                          · have hR3 : i = k ∨ i = k + 1 := Or.inr hi5
                            simp only [hi0n, hR2, hR3, ↓reduceIte]; exact hv_bounds.1
                          · have hR3 : ¬ (i = k ∨ i = k + 1) := by omega
                            simp only [hi0n, hR2, hR3, ↓reduceIte]; exact Rat.le_refl
              have hsum : ratFinSum (fun i : Fin (m + 3) =>
                  if i.val + 1 < k then 1
                  else if i.val = k - 1 then (2 : Rat)⁻¹
                  else if i.val = k ∨ i.val = k + 1 then v
                  else 0) = z := by
                have hk1_fin : k - 1 < m + 3 := by omega
                have hk_fin : k < m + 3 := by omega
                have hkp1_fin : k + 1 < m + 3 := by omega
                have hsp : (fun i : Fin (m + 3) =>
                    if i.val + 1 < k then 1
                    else if i.val = k - 1 then (2 : Rat)⁻¹
                    else if i.val = k ∨ i.val = k + 1 then v
                    else 0) =
                    fun i : Fin (m + 3) =>
                      ((if i.val < k - 1 then (1 : Rat) else 0) +
                        (if i = ⟨k - 1, hk1_fin⟩ then 1 else 0) * (2 : Rat)⁻¹) +
                      ((if i = ⟨k, hk_fin⟩ then 1 else 0) * v +
                        (if i = ⟨k + 1, hkp1_fin⟩ then 1 else 0) * v) := by
                  funext i
                  by_cases h1 : i.val + 1 < k
                  · have hlt : i.val < k - 1 := by omega
                    have hn1 := fin_ne_of_val_ne hk1_fin (by omega) (i := i)
                    have hn2 := fin_ne_of_val_ne hk_fin (by omega) (i := i)
                    have hn3 := fin_ne_of_val_ne hkp1_fin (by omega) (i := i)
                    simp only [h1, hlt, hn1, hn2, hn3, ↓reduceIte, Rat.zero_mul, Rat.add_zero]
                  · by_cases h2 : i.val = k - 1
                    · have he1 : i = ⟨k - 1, hk1_fin⟩ := Fin.ext h2
                      have hnlt : ¬ (i.val < k - 1) := by omega
                      have hn2 := fin_ne_of_val_ne hk_fin (by omega) (i := i)
                      have hn3 := fin_ne_of_val_ne hkp1_fin (by omega) (i := i)
                      have hnk : ¬ (k - 1 + 1 < k) := by omega
                      have hL : (if i.val + 1 < k then (1 : Rat) else if i.val = k - 1 then (2 : Rat)⁻¹
                          else if i.val = k ∨ i.val = k + 1 then v else 0) = (2 : Rat)⁻¹ := by
                        simp only [h2, hnk, ↓reduceIte]
                      have ht0 : (if i.val < k - 1 then (1 : Rat) else 0) = 0 := by
                        simp only [hnlt, ↓reduceIte]
                      have ht1 : (if i = ⟨k - 1, hk1_fin⟩ then (1 : Rat) else 0) = 1 := by
                        simp only [he1, ↓reduceIte]
                      have ht2 : (if i = ⟨k, hk_fin⟩ then (1 : Rat) else 0) = 0 := by
                        simp only [hn2, ↓reduceIte]
                      have ht3 : (if i = ⟨k + 1, hkp1_fin⟩ then (1 : Rat) else 0) = 0 := by
                        simp only [hn3, ↓reduceIte]
                      rw [hL, ht0, ht1, ht2, ht3]; grind
                    · by_cases h3 : i.val = k
                      · have he2 : i = ⟨k, hk_fin⟩ := Fin.ext h3
                        have hnlt : ¬ (i.val < k - 1) := by omega
                        have hn1 := fin_ne_of_val_ne hk1_fin (by omega) (i := i)
                        have hn3 := fin_ne_of_val_ne hkp1_fin (by omega) (i := i)
                        have h3' : i.val = k ∨ i.val = k + 1 := Or.inl h3
                        have hL : (if i.val + 1 < k then (1 : Rat) else if i.val = k - 1 then (2 : Rat)⁻¹
                            else if i.val = k ∨ i.val = k + 1 then v else 0) = v := by
                          simp only [h1, h2, h3', ↓reduceIte]
                        have ht0 : (if i.val < k - 1 then (1 : Rat) else 0) = 0 := by
                          simp only [hnlt, ↓reduceIte]
                        have ht1 : (if i = ⟨k - 1, hk1_fin⟩ then (1 : Rat) else 0) = 0 := by
                          simp only [hn1, ↓reduceIte]
                        have ht2 : (if i = ⟨k, hk_fin⟩ then (1 : Rat) else 0) = 1 := by
                          simp only [he2, ↓reduceIte]
                        have ht3 : (if i = ⟨k + 1, hkp1_fin⟩ then (1 : Rat) else 0) = 0 := by
                          simp only [hn3, ↓reduceIte]
                        rw [hL, ht0, ht1, ht2, ht3]; grind
                      · by_cases h4 : i.val = k + 1
                        · have he3 : i = ⟨k + 1, hkp1_fin⟩ := Fin.ext h4
                          have hnlt : ¬ (i.val < k - 1) := by omega
                          have hn1 := fin_ne_of_val_ne hk1_fin (by omega) (i := i)
                          have hn2 := fin_ne_of_val_ne hk_fin (by omega) (i := i)
                          have h4' : i.val = k ∨ i.val = k + 1 := Or.inr h4
                          have hL : (if i.val + 1 < k then (1 : Rat) else if i.val = k - 1 then (2 : Rat)⁻¹
                              else if i.val = k ∨ i.val = k + 1 then v else 0) = v := by
                            simp only [h1, h2, h4', ↓reduceIte]
                          have ht0 : (if i.val < k - 1 then (1 : Rat) else 0) = 0 := by
                            simp only [hnlt, ↓reduceIte]
                          have ht1 : (if i = ⟨k - 1, hk1_fin⟩ then (1 : Rat) else 0) = 0 := by
                            simp only [hn1, ↓reduceIte]
                          have ht2 : (if i = ⟨k, hk_fin⟩ then (1 : Rat) else 0) = 0 := by
                            simp only [hn2, ↓reduceIte]
                          have ht3 : (if i = ⟨k + 1, hkp1_fin⟩ then (1 : Rat) else 0) = 1 := by
                            simp only [he3, ↓reduceIte]
                          rw [hL, ht0, ht1, ht2, ht3]; grind
                        · have hnlt : ¬ (i.val < k - 1) := by omega
                          have hn1 := fin_ne_of_val_ne hk1_fin (by omega) (i := i)
                          have hn2 := fin_ne_of_val_ne hk_fin (by omega) (i := i)
                          have hn3 := fin_ne_of_val_ne hkp1_fin (by omega) (i := i)
                          have h34 : ¬ (i.val = k ∨ i.val = k + 1) := by omega
                          simp only [h1, h2, h34, hnlt, hn1, hn2, hn3, ↓reduceIte, Rat.zero_mul, Rat.add_zero]
                rw [hsp, ratFinSum_add, ratFinSum_add, ratFinSum_add,
                  ratFinSum_prefixOnes (m + 3) (k - 1) (by omega),
                  ratFinSum_mul_right, ratFinSum_indicator, Rat.one_mul,
                  ratFinSum_mul_right, ratFinSum_indicator, Rat.one_mul,
                  ratFinSum_mul_right, ratFinSum_indicator, Rat.one_mul]
                have hknat : ((k - 1 : Nat) : Rat) + 1 = (k : Rat) := by
                  have hk_sum : (k - 1) + 1 = k := by omega
                  rw [show (1 : Rat) = ((1 : Nat) : Rat) from rfl, ← Rat.natCast_add, hk_sum]
                grind
              have halt : altParityFn (fun i : Fin (m + 3) =>
                  if i.val + 1 < k then 1
                  else if i.val = k - 1 then (2 : Rat)⁻¹
                  else if i.val = k ∨ i.val = k + 1 then v
                  else 0) = (2 : Rat)⁻¹ := by
                have hk1_fin : k - 1 < m + 3 := by omega
                have hk_fin : k < m + 3 := by omega
                have hkp1_fin : k + 1 < m + 3 := by omega
                unfold altParityFn
                have hsp : (fun i : Fin (m + 3) => altSign i.val * (
                    if i.val + 1 < k then 1
                    else if i.val = k - 1 then (2 : Rat)⁻¹
                    else if i.val = k ∨ i.val = k + 1 then v
                    else 0)) =
                    fun i : Fin (m + 3) =>
                      (altSign i.val * (if i.val < k - 1 then (1 : Rat) else 0) +
                        (if i = ⟨k - 1, hk1_fin⟩ then 1 else 0) * (altSign (k - 1) * (2 : Rat)⁻¹)) +
                      ((if i = ⟨k, hk_fin⟩ then 1 else 0) * (altSign k * v) +
                        (if i = ⟨k + 1, hkp1_fin⟩ then 1 else 0) * (altSign (k + 1) * v)) := by
                  funext i
                  by_cases h1 : i.val + 1 < k
                  · have hlt : i.val < k - 1 := by omega
                    have hn1 := fin_ne_of_val_ne hk1_fin (by omega) (i := i)
                    have hn2 := fin_ne_of_val_ne hk_fin (by omega) (i := i)
                    have hn3 := fin_ne_of_val_ne hkp1_fin (by omega) (i := i)
                    simp only [h1, hlt, hn1, hn2, hn3, ↓reduceIte, Rat.zero_mul, Rat.add_zero]
                  · by_cases h2 : i.val = k - 1
                    · have he1 : i = ⟨k - 1, hk1_fin⟩ := Fin.ext h2
                      have hnlt : ¬ (i.val < k - 1) := by omega
                      have hn2 := fin_ne_of_val_ne hk_fin (by omega) (i := i)
                      have hn3 := fin_ne_of_val_ne hkp1_fin (by omega) (i := i)
                      have hnk : ¬ (k - 1 + 1 < k) := by omega
                      have hL : altSign i.val * (if i.val + 1 < k then (1 : Rat)
                          else if i.val = k - 1 then (2 : Rat)⁻¹
                          else if i.val = k ∨ i.val = k + 1 then v else 0) =
                          altSign (k - 1) * (2 : Rat)⁻¹ := by
                        simp only [h2, hnk, ↓reduceIte]
                      have ht0 : (if i.val < k - 1 then (1 : Rat) else 0) = 0 := by
                        simp only [hnlt, ↓reduceIte]
                      have ht1 : (if i = ⟨k - 1, hk1_fin⟩ then (1 : Rat) else 0) = 1 := by
                        simp only [he1, ↓reduceIte]
                      have ht2 : (if i = ⟨k, hk_fin⟩ then (1 : Rat) else 0) = 0 := by
                        simp only [hn2, ↓reduceIte]
                      have ht3 : (if i = ⟨k + 1, hkp1_fin⟩ then (1 : Rat) else 0) = 0 := by
                        simp only [hn3, ↓reduceIte]
                      rw [hL, ht0, ht1, ht2, ht3]; grind
                    · by_cases h3 : i.val = k
                      · have he2 : i = ⟨k, hk_fin⟩ := Fin.ext h3
                        have hnlt : ¬ (i.val < k - 1) := by omega
                        have hn1 := fin_ne_of_val_ne hk1_fin (by omega) (i := i)
                        have hn3 := fin_ne_of_val_ne hkp1_fin (by omega) (i := i)
                        have hnk : ¬ (k + 1 < k) := by omega
                        have hnk1 : ¬ (k = k - 1) := by omega
                        have hL : altSign i.val * (if i.val + 1 < k then (1 : Rat)
                            else if i.val = k - 1 then (2 : Rat)⁻¹
                            else if i.val = k ∨ i.val = k + 1 then v else 0) =
                            altSign k * v := by
                          simp only [h3, hnk, hnk1, true_or, ↓reduceIte]
                        have ht0 : (if i.val < k - 1 then (1 : Rat) else 0) = 0 := by
                          simp only [hnlt, ↓reduceIte]
                        have ht1 : (if i = ⟨k - 1, hk1_fin⟩ then (1 : Rat) else 0) = 0 := by
                          simp only [hn1, ↓reduceIte]
                        have ht2 : (if i = ⟨k, hk_fin⟩ then (1 : Rat) else 0) = 1 := by
                          simp only [he2, ↓reduceIte]
                        have ht3 : (if i = ⟨k + 1, hkp1_fin⟩ then (1 : Rat) else 0) = 0 := by
                          simp only [hn3, ↓reduceIte]
                        rw [hL, ht0, ht1, ht2, ht3]; grind
                      · by_cases h4 : i.val = k + 1
                        · have he3 : i = ⟨k + 1, hkp1_fin⟩ := Fin.ext h4
                          have hnlt : ¬ (i.val < k - 1) := by omega
                          have hn1 := fin_ne_of_val_ne hk1_fin (by omega) (i := i)
                          have hn2 := fin_ne_of_val_ne hk_fin (by omega) (i := i)
                          have hnk : ¬ (k + 1 + 1 < k) := by omega
                          have hnk1 : ¬ (k + 1 = k - 1) := by omega
                          have hL : altSign i.val * (if i.val + 1 < k then (1 : Rat)
                              else if i.val = k - 1 then (2 : Rat)⁻¹
                              else if i.val = k ∨ i.val = k + 1 then v else 0) =
                              altSign (k + 1) * v := by
                            simp only [h4, hnk, hnk1, or_true, ↓reduceIte]
                          have ht0 : (if i.val < k - 1 then (1 : Rat) else 0) = 0 := by
                            simp only [hnlt, ↓reduceIte]
                          have ht1 : (if i = ⟨k - 1, hk1_fin⟩ then (1 : Rat) else 0) = 0 := by
                            simp only [hn1, ↓reduceIte]
                          have ht2 : (if i = ⟨k, hk_fin⟩ then (1 : Rat) else 0) = 0 := by
                            simp only [hn2, ↓reduceIte]
                          have ht3 : (if i = ⟨k + 1, hkp1_fin⟩ then (1 : Rat) else 0) = 1 := by
                            simp only [he3, ↓reduceIte]
                          rw [hL, ht0, ht1, ht2, ht3]; grind
                        · have hnlt : ¬ (i.val < k - 1) := by omega
                          have hn1 := fin_ne_of_val_ne hk1_fin (by omega) (i := i)
                          have hn2 := fin_ne_of_val_ne hk_fin (by omega) (i := i)
                          have hn3 := fin_ne_of_val_ne hkp1_fin (by omega) (i := i)
                          have h34 : ¬ (i.val = k ∨ i.val = k + 1) := by omega
                          simp only [h1, h2, h34, hnlt, hn1, hn2, hn3, ↓reduceIte, Rat.mul_zero,
                            Rat.zero_mul, Rat.add_zero]
                rw [hsp, ratFinSum_add, ratFinSum_add, ratFinSum_add,
                  ratFinSum_mul_right, ratFinSum_indicator, Rat.one_mul,
                  ratFinSum_mul_right, ratFinSum_indicator, Rat.one_mul,
                  ratFinSum_mul_right, ratFinSum_indicator, Rat.one_mul]
                change altParityFn (fun i : Fin (m + 3) => if i.val < k - 1 then (1 : Rat) else 0) +
                  altSign (k - 1) * (2 : Rat)⁻¹ + (altSign k * v + altSign (k + 1) * v) = (2 : Rat)⁻¹
                have hcancel : altSign k * v + altSign (k + 1) * v = 0 := by
                  calc
                    altSign k * v + altSign (k + 1) * v = (altSign k + altSign (k + 1)) * v := by grind
                    _ = 0 * v := by rw [altSign_even_odd_cancel k]
                    _ = 0 := Rat.zero_mul v
                rw [hcancel, Rat.add_zero, altParity_prefixOnes (m + 3) (k - 1) (by omega)]
                by_cases hkm1 : (k - 1) % 2 = 0
                · simp [hkm1, altSign, Rat.zero_add, Rat.one_mul]
                · have he1 : (k - 1) % 2 = 1 := by omega
                  simp [he1, altSign]; grind
              refine ⟨hord, hsum, ?_, fun _ _ _ => halt⟩
              rw [halt]; unfold gamma; grind
            · have hk_eq : findMidK (m + 2) z = m + 2 := by change k = m + 2 at *; omega
              let u := (z - (m : Rat) - (2 : Rat)⁻¹) * (2 : Rat)⁻¹
              have hu_bounds : (2 : Rat)⁻¹ ≤ u ∧ u ≤ 1 := by
                have hm2 : ((m + 2 : Nat) : Rat) = (m : Rat) + 2 := by rw [Rat.natCast_add]; rfl
                rw [hk_eq, hm2] at hk_lo hk_hi
                have hlo : 1 ≤ z - (m : Rat) - (2 : Rat)⁻¹ := by grind
                have hhi : z - (m : Rat) - (2 : Rat)⁻¹ ≤ 2 := by grind
                refine ⟨?_, ?_⟩
                · have := Rat.mul_le_mul_of_nonneg_right hlo (Rat.le_of_lt hh_pos)
                  simpa [Rat.one_mul] using this
                · have hm := Rat.mul_le_mul_of_nonneg_right hhi (Rat.le_of_lt hh_pos)
                  rwa [h2h] at hm
              have h2u : 2 * u = z - (m : Rat) - (2 : Rat)⁻¹ := by
                calc
                  2 * ((z - (m : Rat) - (2 : Rat)⁻¹) * (2 : Rat)⁻¹) =
                      (z - (m : Rat) - (2 : Rat)⁻¹) * ((2 : Rat) * (2 : Rat)⁻¹) := by grind
                  _ = (z - (m : Rat) - (2 : Rat)⁻¹) * 1 := by rw [h2h]
                  _ = z - (m : Rat) - (2 : Rat)⁻¹ := Rat.mul_one _
              have heq : cheatWitness (m + 3) z = fun i =>
                  if i.val < m then 1 else if i.val < m + 2 then u else (2 : Rat)⁻¹ := by
                have hkn : ¬ (findMidK (m + 2) z < m + 2) := hk_lt
                simp only [cheatWitness, hz_low, hz_hi, hkn, ↓reduceIte]
                rfl
              rw [heq]
              have hord : POrdQ (fun i : Fin (m + 3) =>
                  if i.val < m then 1 else if i.val < m + 2 then u else (2 : Rat)⁻¹) := by
                refine ⟨fun i => ?_, fun i hi => ?_⟩
                · by_cases h1 : i.val < m
                  · simp [h1]; decide
                  · by_cases h2 : i.val < m + 2
                    · simp [h1, h2]; grind
                    · simp [h1, h2]; grind
                · by_cases h1 : i + 1 < m
                  · have h0 : i < m := by omega
                    simp [h1, h0]
                  · by_cases h2 : i + 1 < m + 2
                    · by_cases h0 : i < m
                      · simp [h1, h0, h2]; exact hu_bounds.2
                      · have h02 : i < m + 2 := by omega
                        simp [h1, h0, h2, h02]
                    · have hn0 : ¬ (i < m) := by omega
                      have h02 : i < m + 2 := by omega
                      simp [h1, h2, hn0, h02]; exact hu_bounds.1
              have hsum : ratFinSum (fun i : Fin (m + 3) =>
                  if i.val < m then 1 else if i.val < m + 2 then u else (2 : Rat)⁻¹) = z := by
                have hm_fin : m < m + 3 := by omega
                have hm1_fin : m + 1 < m + 3 := by omega
                have hm2_fin : m + 2 < m + 3 := by omega
                have hsp : (fun i : Fin (m + 3) =>
                    if i.val < m then 1 else if i.val < m + 2 then u else (2 : Rat)⁻¹) =
                    fun i : Fin (m + 3) =>
                      ((if i.val < m then (1 : Rat) else 0) +
                        (if i = ⟨m, hm_fin⟩ then 1 else 0) * u) +
                      ((if i = ⟨m + 1, hm1_fin⟩ then 1 else 0) * u +
                        (if i = ⟨m + 2, hm2_fin⟩ then 1 else 0) * (2 : Rat)⁻¹) := by
                  funext i
                  by_cases h1 : i.val < m
                  · have hn1 := fin_ne_of_val_ne hm_fin (by omega) (i := i)
                    have hn2 := fin_ne_of_val_ne hm1_fin (by omega) (i := i)
                    have hn3 := fin_ne_of_val_ne hm2_fin (by omega) (i := i)
                    simp only [h1, hn1, hn2, hn3, ↓reduceIte, Rat.zero_mul, Rat.add_zero]
                  · by_cases h2 : i.val = m
                    · have he1 : i = ⟨m, hm_fin⟩ := Fin.ext h2
                      have hlt2 : i.val < m + 2 := by omega
                      have hn2 := fin_ne_of_val_ne hm1_fin (by omega) (i := i)
                      have hn3 := fin_ne_of_val_ne hm2_fin (by omega) (i := i)
                      have hL : (if i.val < m then (1 : Rat) else if i.val < m + 2 then u else (2 : Rat)⁻¹) = u := by
                        simp only [h1, hlt2, ↓reduceIte]
                      have ht0 : (if i.val < m then (1 : Rat) else 0) = 0 := by
                        simp only [h1, ↓reduceIte]
                      have ht1 : (if i = ⟨m, hm_fin⟩ then (1 : Rat) else 0) = 1 := by
                        simp only [he1, ↓reduceIte]
                      have ht2 : (if i = ⟨m + 1, hm1_fin⟩ then (1 : Rat) else 0) = 0 := by
                        simp only [hn2, ↓reduceIte]
                      have ht3 : (if i = ⟨m + 2, hm2_fin⟩ then (1 : Rat) else 0) = 0 := by
                        simp only [hn3, ↓reduceIte]
                      rw [hL, ht0, ht1, ht2, ht3]; grind
                    · by_cases h3 : i.val = m + 1
                      · have he2 : i = ⟨m + 1, hm1_fin⟩ := Fin.ext h3
                        have hlt2 : i.val < m + 2 := by omega
                        have hn1 := fin_ne_of_val_ne hm_fin (by omega) (i := i)
                        have hn3 := fin_ne_of_val_ne hm2_fin (by omega) (i := i)
                        have hL : (if i.val < m then (1 : Rat) else if i.val < m + 2 then u else (2 : Rat)⁻¹) = u := by
                          simp only [h1, hlt2, ↓reduceIte]
                        have ht0 : (if i.val < m then (1 : Rat) else 0) = 0 := by
                          simp only [h1, ↓reduceIte]
                        have ht1 : (if i = ⟨m, hm_fin⟩ then (1 : Rat) else 0) = 0 := by
                          simp only [hn1, ↓reduceIte]
                        have ht2 : (if i = ⟨m + 1, hm1_fin⟩ then (1 : Rat) else 0) = 1 := by
                          simp only [he2, ↓reduceIte]
                        have ht3 : (if i = ⟨m + 2, hm2_fin⟩ then (1 : Rat) else 0) = 0 := by
                          simp only [hn3, ↓reduceIte]
                        rw [hL, ht0, ht1, ht2, ht3]; grind
                      · have h4 : i.val = m + 2 := by have := i.isLt; omega
                        have he3 : i = ⟨m + 2, hm2_fin⟩ := Fin.ext h4
                        have hn2 : ¬ (i.val < m + 2) := by omega
                        have hn1 := fin_ne_of_val_ne hm_fin (by omega) (i := i)
                        have hne2 := fin_ne_of_val_ne hm1_fin (by omega) (i := i)
                        have hL : (if i.val < m then (1 : Rat) else if i.val < m + 2 then u else (2 : Rat)⁻¹) =
                            (2 : Rat)⁻¹ := by
                          simp only [h1, hn2, ↓reduceIte]
                        have ht0 : (if i.val < m then (1 : Rat) else 0) = 0 := by
                          simp only [h1, ↓reduceIte]
                        have ht1 : (if i = ⟨m, hm_fin⟩ then (1 : Rat) else 0) = 0 := by
                          simp only [hn1, ↓reduceIte]
                        have ht2 : (if i = ⟨m + 1, hm1_fin⟩ then (1 : Rat) else 0) = 0 := by
                          simp only [hne2, ↓reduceIte]
                        have ht3 : (if i = ⟨m + 2, hm2_fin⟩ then (1 : Rat) else 0) = 1 := by
                          simp only [he3, ↓reduceIte]
                        rw [hL, ht0, ht1, ht2, ht3]; grind
                rw [hsp, ratFinSum_add, ratFinSum_add, ratFinSum_add,
                  ratFinSum_prefixOnes (m + 3) m (by omega),
                  ratFinSum_mul_right, ratFinSum_indicator, Rat.one_mul,
                  ratFinSum_mul_right, ratFinSum_indicator, Rat.one_mul,
                  ratFinSum_mul_right, ratFinSum_indicator, Rat.one_mul]
                grind
              have halt : altParityFn (fun i : Fin (m + 3) =>
                  if i.val < m then 1 else if i.val < m + 2 then u else (2 : Rat)⁻¹) =
                  (2 : Rat)⁻¹ := by
                have hm_fin : m < m + 3 := by omega
                have hm1_fin : m + 1 < m + 3 := by omega
                have hm2_fin : m + 2 < m + 3 := by omega
                unfold altParityFn
                have hsp : (fun i : Fin (m + 3) => altSign i.val *
                    (if i.val < m then 1 else if i.val < m + 2 then u else (2 : Rat)⁻¹)) =
                    fun i : Fin (m + 3) =>
                      (altSign i.val * (if i.val < m then (1 : Rat) else 0) +
                        ((if i = ⟨m, hm_fin⟩ then 1 else 0) * (altSign m * u) +
                          (if i = ⟨m + 1, hm1_fin⟩ then 1 else 0) * (altSign (m + 1) * u))) +
                      (if i = ⟨m + 2, hm2_fin⟩ then 1 else 0) * (altSign (m + 2) * (2 : Rat)⁻¹) := by
                  funext i
                  by_cases h1 : i.val < m
                  · have hn1 := fin_ne_of_val_ne hm_fin (by omega) (i := i)
                    have hn2 := fin_ne_of_val_ne hm1_fin (by omega) (i := i)
                    have hn3 := fin_ne_of_val_ne hm2_fin (by omega) (i := i)
                    simp only [h1, hn1, hn2, hn3, ↓reduceIte, Rat.zero_mul, Rat.add_zero]
                  · by_cases h2 : i.val = m
                    · have he1 : i = ⟨m, hm_fin⟩ := Fin.ext h2
                      have hlt2 : i.val < m + 2 := by omega
                      have hn2 := fin_ne_of_val_ne hm1_fin (by omega) (i := i)
                      have hn3 := fin_ne_of_val_ne hm2_fin (by omega) (i := i)
                      have hL : altSign i.val *
                          (if i.val < m then (1 : Rat) else if i.val < m + 2 then u else (2 : Rat)⁻¹) =
                          altSign m * u := by
                        rw [h2]; simp only [Nat.lt_irrefl, show m < m + 2 by omega, ↓reduceIte]
                      have ht0 : (if i.val < m then (1 : Rat) else 0) = 0 := by
                        simp only [h1, ↓reduceIte]
                      have ht1 : (if i = ⟨m, hm_fin⟩ then (1 : Rat) else 0) = 1 := by
                        simp only [he1, ↓reduceIte]
                      have ht2 : (if i = ⟨m + 1, hm1_fin⟩ then (1 : Rat) else 0) = 0 := by
                        simp only [hn2, ↓reduceIte]
                      have ht3 : (if i = ⟨m + 2, hm2_fin⟩ then (1 : Rat) else 0) = 0 := by
                        simp only [hn3, ↓reduceIte]
                      rw [hL, ht0, ht1, ht2, ht3]; grind
                    · by_cases h3 : i.val = m + 1
                      · have he2 : i = ⟨m + 1, hm1_fin⟩ := Fin.ext h3
                        have hlt2 : i.val < m + 2 := by omega
                        have hn1 := fin_ne_of_val_ne hm_fin (by omega) (i := i)
                        have hn3 := fin_ne_of_val_ne hm2_fin (by omega) (i := i)
                        have hnk : ¬ (m + 1 < m) := by omega
                        have hL : altSign i.val *
                            (if i.val < m then (1 : Rat) else if i.val < m + 2 then u else (2 : Rat)⁻¹) =
                            altSign (m + 1) * u := by
                          rw [h3]; simp only [hnk, show m + 1 < m + 2 by omega, ↓reduceIte]
                        have ht0 : (if i.val < m then (1 : Rat) else 0) = 0 := by
                          simp only [h1, ↓reduceIte]
                        have ht1 : (if i = ⟨m, hm_fin⟩ then (1 : Rat) else 0) = 0 := by
                          simp only [hn1, ↓reduceIte]
                        have ht2 : (if i = ⟨m + 1, hm1_fin⟩ then (1 : Rat) else 0) = 1 := by
                          simp only [he2, ↓reduceIte]
                        have ht3 : (if i = ⟨m + 2, hm2_fin⟩ then (1 : Rat) else 0) = 0 := by
                          simp only [hn3, ↓reduceIte]
                        rw [hL, ht0, ht1, ht2, ht3]; grind
                      · have h4 : i.val = m + 2 := by have := i.isLt; omega
                        have he3 : i = ⟨m + 2, hm2_fin⟩ := Fin.ext h4
                        have hn2 : ¬ (i.val < m + 2) := by omega
                        have hn1 := fin_ne_of_val_ne hm_fin (by omega) (i := i)
                        have hne2 := fin_ne_of_val_ne hm1_fin (by omega) (i := i)
                        have hnk : ¬ (m + 2 < m) := by omega
                        have hL : altSign i.val *
                            (if i.val < m then (1 : Rat) else if i.val < m + 2 then u else (2 : Rat)⁻¹) =
                            altSign (m + 2) * (2 : Rat)⁻¹ := by
                          rw [h4]; simp only [hnk, Nat.lt_irrefl, ↓reduceIte]
                        have ht0 : (if i.val < m then (1 : Rat) else 0) = 0 := by
                          simp only [h1, ↓reduceIte]
                        have ht1 : (if i = ⟨m, hm_fin⟩ then (1 : Rat) else 0) = 0 := by
                          simp only [hn1, ↓reduceIte]
                        have ht2 : (if i = ⟨m + 1, hm1_fin⟩ then (1 : Rat) else 0) = 0 := by
                          simp only [hne2, ↓reduceIte]
                        have ht3 : (if i = ⟨m + 2, hm2_fin⟩ then (1 : Rat) else 0) = 1 := by
                          simp only [he3, ↓reduceIte]
                        rw [hL, ht0, ht1, ht2, ht3]; grind
                rw [hsp, ratFinSum_add, ratFinSum_add, ratFinSum_add,
                  ratFinSum_mul_right, ratFinSum_indicator, Rat.one_mul,
                  ratFinSum_mul_right, ratFinSum_indicator, Rat.one_mul,
                  ratFinSum_mul_right, ratFinSum_indicator, Rat.one_mul]
                change (altParityFn (fun i : Fin (m + 3) => if i.val < m then (1 : Rat) else 0) +
                  (altSign m * u + altSign (m + 1) * u)) + altSign (m + 2) * (2 : Rat)⁻¹ = (2 : Rat)⁻¹
                have hcancel : altSign m * u + altSign (m + 1) * u = 0 := by
                  calc
                    altSign m * u + altSign (m + 1) * u = (altSign m + altSign (m + 1)) * u := by grind
                    _ = 0 * u := by rw [altSign_even_odd_cancel m]
                    _ = 0 := Rat.zero_mul u
                rw [hcancel, Rat.add_zero, altParity_prefixOnes (m + 3) m (by omega)]
                by_cases hm0 : m % 2 = 0
                · have hm1 : ¬ (m % 2 = 1) := by omega
                  have hm2 : (m + 2) % 2 = 0 := by omega
                  simp only [hm1, hm2, ↓reduceIte, altSign, Rat.zero_add, Rat.one_mul]
                · have hm1 : m % 2 = 1 := by omega
                  have hm2 : ¬ ((m + 2) % 2 = 0) := by omega
                  simp only [hm1, hm2, ↓reduceIte, altSign]; grind
              refine ⟨hord, hsum, ?_, fun _ _ _ => halt⟩
              rw [halt]; unfold gamma; grind

/-- **Lemma 6 of `ErmelWalter18` (`0`-BB Minimax Margin):**
For every `n : Nat` and `z ∈ [0, n]`, the maximum achievable margin `min(f_n(x), 1 - f_n(x))`
over `{x ∈ P_ord^n : ∑ x_i = z}` equals `γ(n, z) = min(1/2, z, n - z)`. -/
theorem lemma6_alternating_margin (n : Nat) (z : Rat) (hz0 : 0 ≤ z) (hz1 : z ≤ (n : Rat)) :
    (∃ x : Fin n → Rat, POrdQ x ∧ ratFinSum x = z ∧
      min (altParityFn x) (1 - altParityFn x) = gamma n z) ∧
    (∀ x : Fin n → Rat, POrdQ x → ratFinSum x = z →
      min (altParityFn x) (1 - altParityFn x) ≤ gamma n z) := by
  refine ⟨⟨cheatWitness n z, ?_⟩, fun x hx hsum => ?_⟩
  · have h := lemma6_witness_spec n z hz0 hz1
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · have h := (lemma6_upper_bound hx).2.2
    simpa [hsum] using h

/-- Construct a length-`1` finite vector `![a]`. -/
def vec1 {α : Type} (a : α) : Fin 1 → α := fun _ => a

/-- Construct a length-`3` finite vector `![a, b, c]`. -/
def vec3 {α : Type} (a b c : α) : Fin 3 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

/-- **`[EW18-E2]` & `[EW18-E3]` Concrete Negative Control Witnesses:**
1. `[EW18-E2]`: At `n = 3, x = ![1, 1, 9/10]` (`z = 29/10`), the literal un-repaired expression
   `1 - (x 0 - (2 - x 1))` evaluates to `1 > 1/10 = 3 - z`, whereas the repaired bound
   `1 - altParityFn x` evaluates to `1/10 ≤ 3 - z`.
2. `[EW18-E3]`: At `n = 1, z = 1/2`, no `k` satisfies `k ≠ 0 ∧ k ≠ 1 ∧ |z - k| ≤ 1/2`, while
   `cheatWitness 1 (1/2) = ![1/2]` hits `gamma 1 (1/2) = 1/2`; and at `n = 2, z = 1`,
   `cheatWitness 2 1` is a valid length-`2` vector hitting `altParityFn = 1/2 = gamma 2 1`. -/
theorem ew18_e2_e3_neg_controls :
    let xE2 : Fin 3 → Rat := vec3 1 1 ((9 : Rat) * (10 : Rat)⁻¹)
    (POrdQ xE2 ∧ 1 - (xE2 0 - (2 - xE2 1)) = 1 ∧ 1 - altParityFn xE2 = (3 : Nat) - ratFinSum xE2 ∧
      (3 : Rat) - ratFinSum xE2 < 1) ∧
    (∀ k : Nat, ¬ (k ≠ 0 ∧ k ≠ 1 ∧
      -((2 : Rat)⁻¹) ≤ (2 : Rat)⁻¹ - (k : Rat) ∧ (2 : Rat)⁻¹ - (k : Rat) ≤ (2 : Rat)⁻¹)) ∧
    min (altParityFn (cheatWitness 1 ((2 : Rat)⁻¹)))
      (1 - altParityFn (cheatWitness 1 ((2 : Rat)⁻¹))) = gamma 1 ((2 : Rat)⁻¹) ∧
    altParityFn (cheatWitness 2 1) = (2 : Rat)⁻¹ := by
  intro xE2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hx0 : xE2 0 = 1 := rfl
    have hx1 : xE2 1 = 1 := rfl
    have hx2 : xE2 2 = (9 : Rat) * (10 : Rat)⁻¹ := rfl
    have h10ne : (10 : Rat) ≠ 0 := by decide
    have h10c : (10 : Rat) * (10 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel (10 : Rat) h10ne
    have h10pos : 0 < (10 : Rat)⁻¹ := Rat.inv_pos.mpr (by decide : (0 : Rat) < 10)
    have h910_nn : 0 ≤ (9 : Rat) * (10 : Rat)⁻¹ := Rat.mul_nonneg (by decide) (Rat.le_of_lt h10pos)
    have h910_le : (9 : Rat) * (10 : Rat)⁻¹ ≤ 1 := by
      have hm := Rat.mul_le_mul_of_nonneg_right (by decide : (9 : Rat) ≤ 10) (Rat.le_of_lt h10pos)
      rwa [h10c] at hm
    have hord : POrdQ xE2 := by
      refine ⟨fun i => ?_, fun i hi => ?_⟩
      · match i with
        | ⟨0, _⟩ => dsimp only [xE2, vec3]; exact ⟨by decide, Rat.le_refl⟩
        | ⟨1, _⟩ => dsimp only [xE2, vec3]; exact ⟨by decide, Rat.le_refl⟩
        | ⟨2, _⟩ => dsimp only [xE2, vec3]; exact ⟨h910_nn, h910_le⟩
      · match i with
        | 0 => dsimp only [xE2, vec3]; exact Rat.le_refl
        | 1 => dsimp only [xE2, vec3]; exact h910_le
        | _ + 2 => exfalso; omega
    have hsum : ratFinSum xE2 = 2 + (9 : Rat) * (10 : Rat)⁻¹ := by
      rw [ratFinSum_three]; dsimp only [xE2, vec3]; grind
    have halt : altParityFn xE2 = (9 : Rat) * (10 : Rat)⁻¹ := by
      unfold altParityFn; rw [ratFinSum_three]; dsimp only [xE2, vec3]
      rw [show altSign (0 : Fin 3).val = 1 from rfl,
          show altSign (1 : Fin 3).val = -1 from rfl,
          show altSign (2 : Fin 3).val = 1 from rfl]
      grind
    have hlt1 : ((3 : Rat) - (2 + (9 : Rat) * (10 : Rat)⁻¹)) < 1 := by
      have hsub : (3 : Rat) - (2 + (9 : Rat) * (10 : Rat)⁻¹) = (10 : Rat)⁻¹ := by
        calc
          (3 : Rat) - (2 + (9 : Rat) * (10 : Rat)⁻¹) =
              1 - (9 : Rat) * (10 : Rat)⁻¹ := by grind
          _ = (10 : Rat) * (10 : Rat)⁻¹ - (9 : Rat) * (10 : Rat)⁻¹ := by rw [h10c]
          _ = (10 : Rat)⁻¹ := by grind
      rw [hsub]
      have h10lt : (1 : Rat) < 10 := by decide
      have hm := Rat.mul_lt_mul_of_pos_right h10lt h10pos
      rwa [Rat.one_mul, h10c] at hm
    refine ⟨hord, ?_, ?_, ?_⟩
    · rw [hx0, hx1]; grind
    · rw [halt, hsum]; grind
    · rw [hsum]; exact hlt1
  · intro k ⟨hk0, hk1, hle_lo, _⟩
    have hk2 : 2 ≤ k := by omega
    have hge2 : (2 : Rat) ≤ (k : Rat) := Rat.natCast_le_natCast.mpr hk2
    have h2ne : (2 : Rat) ≠ 0 := by decide
    have h2h : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel (2 : Rat) h2ne
    grind
  · have h := (lemma6_witness_spec 1 ((2 : Rat)⁻¹)
      (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0 : Rat) < 2)))
      (by
        have hh := Rat.inv_pos.mpr (by decide : (0 : Rat) < 2)
        have h12 : (1 : Rat) ≤ 2 := by decide
        have hm := Rat.mul_le_mul_of_nonneg_right h12 (Rat.le_of_lt hh)
        rwa [Rat.one_mul, Rat.mul_inv_cancel (2 : Rat) (by decide)] at hm)).2.2.1
    exact h
  · have hh := Rat.inv_pos.mpr (by decide : (0 : Rat) < 2)
    have hh_le : (2 : Rat)⁻¹ ≤ 1 := by
      have hm := Rat.mul_le_mul_of_nonneg_right (by decide : (1 : Rat) ≤ 2) (Rat.le_of_lt hh)
      rwa [Rat.one_mul, Rat.mul_inv_cancel (2 : Rat) (by decide)] at hm
    have h1u : (1 : Rat) ≤ ((2 : Nat) : Rat) - (2 : Rat)⁻¹ := by grind
    exact (lemma6_witness_spec 2 1 (by decide) (by decide)).2.2.2 (Nat.le_refl 2) hh_le h1u

/-! ## Section 4: Theorem 7 Binarization Obstruction & GTSP Middle-Edge Cheat -/

/-- **Theorem 7 of `ErmelWalter18` (`0`-BB Binarization Barrier):**
Given `k` blocks with positive widths `r : Fin k → ℕ` (`∀ i, 1 ≤ r i`) and target block sums
`z : Fin k → ℚ` (`0 ≤ z_i ≤ r_i`), there exists an ordered lift `x` (`∀ i, POrdQ (x i) ∧
ratFinSum (x i) = z_i`) lying in **both** `PEven r x` and `POdd r x` (i.e., cheating every
even and odd parity cut simultaneously) **if and only if**
`∑_{i=0}^{k-1} γ(r_i, z_i) ≥ 1`. -/
theorem thm7_binarization_obstruction {k : Nat} {r : Fin k → Nat} (hr : ∀ i, 1 ≤ r i)
    (z : Fin k → Rat) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ (r i : Rat)) :
    (∃ x : (i : Fin k) → Fin (r i) → Rat,
      (∀ i, POrdQ (x i) ∧ ratFinSum (x i) = z i) ∧ PEven r x ∧ POdd r x) ↔
    1 ≤ ratFinSum (fun i => gamma (r i) (z i)) := by
  constructor
  · rintro ⟨x, hxz, hev, hodd⟩
    let y : Fin k → Rat := fun i => altParityFn (x i)
    let Fstar := greedyParityCut y
    have hFstar_val : parityCutVal y Fstar =
        ratFinSum (fun i => min (y i) (1 - y i)) := by
      unfold parityCutVal
      apply ratFinSum_congr
      intro i
      unfold Fstar greedyParityCut
      by_cases h : 1 - y i < y i
      · simp only [h, decide_true, ↓reduceIte]; grind
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; grind
    have hcut_ge1 : 1 ≤ parityCutVal y Fstar := by
      by_cases hp : PNP.FMP82FullBasisFormulaCore.finCount Fstar % 2 = 1
      · exact ((thm1_pEven_outer hr x).mp hev).2 Fstar hp
      · have hp0 : PNP.FMP82FullBasisFormulaCore.finCount Fstar % 2 = 0 := by omega
        exact ((cor3_pOdd_outer hr x).mp hodd).2 Fstar hp0
    have hle_gam : ratFinSum (fun i => min (y i) (1 - y i)) ≤
        ratFinSum (fun i => gamma (r i) (z i)) := by
      apply ratFinSum_le
      intro i
      have hb := (lemma6_upper_bound (hxz i).1).2.2
      rwa [(hxz i).2] at hb
    rw [hFstar_val] at hcut_ge1
    exact Rat.le_trans hcut_ge1 hle_gam
  · intro hgam
    let x : (i : Fin k) → Fin (r i) → Rat := fun i => cheatWitness (r i) (z i)
    have hspec : ∀ i, POrdQ (x i) ∧ ratFinSum (x i) = z i ∧
        min (altParityFn (x i)) (1 - altParityFn (x i)) = gamma (r i) (z i) := fun i => by
      have hs := lemma6_witness_spec (r i) (z i) (hz i).1 (hz i).2
      exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
    have hall_cuts : ∀ F : Fin k → Bool, 1 ≤ parityCutVal (fun i => altParityFn (x i)) F := by
      intro F
      have hle : ratFinSum (fun i => gamma (r i) (z i)) ≤
          parityCutVal (fun i => altParityFn (x i)) F := by
        unfold parityCutVal
        apply ratFinSum_le
        intro i
        rw [← (hspec i).2.2]
        cases F i <;> grind
      exact Rat.le_trans hgam hle
    refine ⟨x, fun i => ⟨(hspec i).1, (hspec i).2.1⟩, ?_, ?_⟩
    · exact (thm1_pEven_outer hr x).mpr ⟨fun i => (hspec i).1, fun F _ => hall_cuts F⟩
    · exact (cor3_pOdd_outer hr x).mpr ⟨fun i => (hspec i).1, fun F _ => hall_cuts F⟩

/-- **Concrete `![1/2, 1/2, 0]` vs `![1/4, 1/2, 0]` Separation Witness & GTSP Two-Middle-Edges
Cheat (Section 5.2):**
1. For `zA = ![1/2, 1/2, 0]` (`∑ γ_i = 1`), `![1/2, 1/2, 0]` cheats **every** odd and even cut
   simultaneously (`PEven` and `POdd` over `r = ![1, 1, 1]`).
2. For `zB = ![1/4, 1/2, 0]` (`∑ γ_i = 3/4 < 1`), NO ordered lift over any positive `r : Fin 3 → ℕ`
   can belong to `PEven r x ∧ POdd r x`, and `separateParity 1 zB` finds the odd cut
   `![false, true, false]` (`3/4 < 1`).
3. In GTSP with `r = ![3, 3, 1]` and unit tooth sums `z = ![1, 1, 0]` (`k = 3`), replacing two
   middle edges in each size-`3` tooth with `![1/2, 1/4, 1/4]` (`altParityFn = 1/2`) produces an
   ordered vector satisfying `PEven r x ∧ POdd r x` despite `1 + 1 + 0` having even integer sum
   (while `![1/2, 1/2, 0]` inside a single size-`3` tooth collapses `altParityFn` to `0`). -/
theorem gtsp_two_middle_edges_cheat :
    let r1 : Fin 3 → Nat := fun _ => 1
    let zA : Fin 3 → Rat := vec3 (2 : Rat)⁻¹ (2 : Rat)⁻¹ 0
    let zB : Fin 3 → Rat := vec3 (4 : Rat)⁻¹ (2 : Rat)⁻¹ 0
    (∃ x : (i : Fin 3) → Fin (r1 i) → Rat,
      (∀ i, POrdQ (x i) ∧ ratFinSum (x i) = zA i) ∧ PEven r1 x ∧ POdd r1 x) ∧
    (∀ (r : Fin 3 → Nat), (∀ i, 1 ≤ r i) →
      ¬ ∃ x : (i : Fin 3) → Fin (r i) → Rat,
        (∀ i, POrdQ (x i) ∧ ratFinSum (x i) = zB i) ∧ PEven r x ∧ POdd r x) ∧
    (separateParity 1 zB = some (vec3 false true false)) ∧
    (let rG : Fin 3 → Nat := vec3 3 3 1
     let xG : (i : Fin 3) → Fin (rG i) → Rat :=
       fun i => match i with
       | ⟨0, _⟩ => vec3 (2 : Rat)⁻¹ (4 : Rat)⁻¹ (4 : Rat)⁻¹
       | ⟨1, _⟩ => vec3 (2 : Rat)⁻¹ (4 : Rat)⁻¹ (4 : Rat)⁻¹
       | ⟨2, _⟩ => vec1 0
     (∀ i, POrdQ (xG i)) ∧
     altParityFn (vec3 (2 : Rat)⁻¹ (2 : Rat)⁻¹ 0) = 0 ∧
     PEven rG xG ∧ POdd rG xG) := by
  have h2ne : (2 : Rat) ≠ 0 := by decide
  have h4ne : (4 : Rat) ≠ 0 := by decide
  have h2h : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel (2 : Rat) h2ne
  have h4q : (4 : Rat) * (4 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel (4 : Rat) h4ne
  have h42 : (2 : Rat) * (4 : Rat)⁻¹ = (2 : Rat)⁻¹ := by
    calc
      (2 : Rat) * (4 : Rat)⁻¹ = (2 : Rat) * (4 : Rat)⁻¹ * ((2 : Rat) * (2 : Rat)⁻¹) := by
        rw [h2h, Rat.mul_one]
      _ = ((4 : Rat) * (4 : Rat)⁻¹) * (2 : Rat)⁻¹ := by grind
      _ = 1 * (2 : Rat)⁻¹ := by rw [h4q]
      _ = (2 : Rat)⁻¹ := Rat.one_mul _
  have hh_pos : 0 < (2 : Rat)⁻¹ := Rat.inv_pos.mpr (by decide : (0 : Rat) < 2)
  have hq_pos : 0 < (4 : Rat)⁻¹ := Rat.inv_pos.mpr (by decide : (0 : Rat) < 4)
  have hh_le1 : (2 : Rat)⁻¹ ≤ 1 := by
    have hm := Rat.mul_le_mul_of_nonneg_right (by decide : (1 : Rat) ≤ 2) (Rat.le_of_lt hh_pos)
    rwa [Rat.one_mul, h2h] at hm
  have hq_le_h : (4 : Rat)⁻¹ ≤ (2 : Rat)⁻¹ := by rw [← h42]; grind
  have hq_le1 : (4 : Rat)⁻¹ ≤ 1 := Rat.le_trans hq_le_h hh_le1
  have h2_q : (2 : Rat)⁻¹ + (4 : Rat)⁻¹ = (3 : Rat) * (4 : Rat)⁻¹ := by rw [← h42]; grind
  have h3q_lt1 : (3 : Rat) * (4 : Rat)⁻¹ < 1 := by
    have hm := Rat.mul_lt_mul_of_pos_right (by decide : (3 : Rat) < 4) hq_pos
    rwa [h4q] at hm
  intro r1 zA zB
  have hr1 : ∀ i : Fin 3, 1 ≤ r1 i := fun _ => Nat.le_refl 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (thm7_binarization_obstruction hr1 zA (fun i => by
      match i with
      | ⟨0, _⟩ => dsimp only [zA, vec3]; exact ⟨Rat.le_of_lt hh_pos, hh_le1⟩
      | ⟨1, _⟩ => dsimp only [zA, vec3]; exact ⟨Rat.le_of_lt hh_pos, hh_le1⟩
      | ⟨2, _⟩ => dsimp only [zA, vec3]; exact ⟨Rat.le_refl, by decide⟩)).mpr
    have hsum : ratFinSum (fun i : Fin 3 => gamma (r1 i) (zA i)) = 1 := by
      have hg0 : gamma (r1 0) (zA 0) = (2 : Rat)⁻¹ := by
        unfold gamma; dsimp only [r1, zA, vec3]; grind
      have hg1 : gamma (r1 1) (zA 1) = (2 : Rat)⁻¹ := by
        unfold gamma; dsimp only [r1, zA, vec3]; grind
      have hg2 : gamma (r1 2) (zA 2) = 0 := by
        unfold gamma; dsimp only [r1, zA, vec3]; grind
      rw [ratFinSum_three, hg0, hg1, hg2]; grind
    rw [hsum]; exact Rat.le_refl
  · intro r hr hcheat
    have hgam := (thm7_binarization_obstruction hr zB (fun i => by
      have hri1 : (1 : Rat) ≤ (r i : Rat) := Rat.natCast_le_natCast.mpr (hr i)
      match i with
      | ⟨0, _⟩ => dsimp only [zB, vec3]; exact ⟨Rat.le_of_lt hq_pos, Rat.le_trans hq_le1 hri1⟩
      | ⟨1, _⟩ => dsimp only [zB, vec3]; exact ⟨Rat.le_of_lt hh_pos, Rat.le_trans hh_le1 hri1⟩
      | ⟨2, _⟩ => dsimp only [zB, vec3]; exact ⟨Rat.le_refl, Rat.le_trans (by decide) hri1⟩)).mp hcheat
    have hle : ratFinSum (fun i : Fin 3 => gamma (r i) (zB i)) ≤ (3 : Rat) * (4 : Rat)⁻¹ := by
      have hg0 : gamma (r 0) (zB 0) ≤ (4 : Rat)⁻¹ := by unfold gamma; dsimp only [zB, vec3]; grind
      have hg1 : gamma (r 1) (zB 1) ≤ (2 : Rat)⁻¹ := by unfold gamma; dsimp only [zB, vec3]; grind
      have hg2 : gamma (r 2) (zB 2) ≤ 0 := by unfold gamma; dsimp only [zB, vec3]; grind
      rw [ratFinSum_three]
      grind
    grind
  · have hsp := separateParity_spec 1 zB
    have hoddF : PNP.FMP82FullBasisFormulaCore.finCount (vec3 false true false) % 2 = 1 := by decide
    have hcutF : parityCutVal zB (vec3 false true false) = (3 : Rat) * (4 : Rat)⁻¹ := by
      unfold parityCutVal; rw [ratFinSum_three]; dsimp only [zB, vec3]; grind
    have hcutF_lt : parityCutVal zB (vec3 false true false) < 1 := by rw [hcutF]; exact h3q_lt1
    cases hsep : separateParity 1 zB with
    | none =>
      exfalso
      have hall := hsp.1.mp hsep (vec3 false true false) hoddF
      grind
    | some F =>
      obtain ⟨hFp, hFlt⟩ := hsp.2 F hsep
      have hFeq : F = vec3 false true false := by
        have hFcases : ∀ G : Fin 3 → Bool,
            PNP.FMP82FullBasisFormulaCore.finCount G % 2 = 1 →
            G = vec3 false true false ∨ 1 ≤ parityCutVal zB G := by
          intro G hG
          cases g0 : G 0 <;> cases g1 : G 1 <;> cases g2 : G 2
          · exfalso
            have hGeq : G = vec3 false false false := by
              funext i; match i with | ⟨0, _⟩ => exact g0 | ⟨1, _⟩ => exact g1 | ⟨2, _⟩ => exact g2
            rw [hGeq] at hG; exact absurd hG (by decide)
          · right; unfold parityCutVal; rw [ratFinSum_three]; simp only [g0, g1, g2]
            dsimp only [zB, vec3]; grind
          · left; funext i; match i with
            | ⟨0, _⟩ => exact g0 | ⟨1, _⟩ => exact g1 | ⟨2, _⟩ => exact g2
          · exfalso
            have hGeq : G = vec3 false true true := by
              funext i; match i with | ⟨0, _⟩ => exact g0 | ⟨1, _⟩ => exact g1 | ⟨2, _⟩ => exact g2
            rw [hGeq] at hG; exact absurd hG (by decide)
          · right; unfold parityCutVal; rw [ratFinSum_three]; simp only [g0, g1, g2]
            dsimp only [zB, vec3]; grind
          · exfalso
            have hGeq : G = vec3 true false true := by
              funext i; match i with | ⟨0, _⟩ => exact g0 | ⟨1, _⟩ => exact g1 | ⟨2, _⟩ => exact g2
            rw [hGeq] at hG; exact absurd hG (by decide)
          · exfalso
            have hGeq : G = vec3 true true false := by
              funext i; match i with | ⟨0, _⟩ => exact g0 | ⟨1, _⟩ => exact g1 | ⟨2, _⟩ => exact g2
            rw [hGeq] at hG; exact absurd hG (by decide)
          · right; unfold parityCutVal; rw [ratFinSum_three]; simp only [g0, g1, g2]
            dsimp only [zB, vec3]; grind
        rcases hFcases F hFp with h | h
        · exact h
        · exact absurd h (by grind)
      rw [hFeq]
  · intro rG xG
    have hrG : ∀ i : Fin 3, 1 ≤ rG i := fun i => by
      match i with
      | ⟨0, _⟩ => dsimp only [rG, vec3]; decide
      | ⟨1, _⟩ => dsimp only [rG, vec3]; decide
      | ⟨2, _⟩ => dsimp only [rG, vec3]; decide
    have hordG : ∀ i : Fin 3, POrdQ (xG i) := by
      intro i
      match i with
      | ⟨0, _⟩ =>
        refine ⟨fun j => ?_, fun j hj => ?_⟩
        · rcases j with ⟨j, hj0⟩; dsimp only [rG, vec3] at hj0
          match j with
          | 0 => dsimp only [xG, vec3]; exact ⟨Rat.le_of_lt hh_pos, hh_le1⟩
          | 1 => dsimp only [xG, vec3]; exact ⟨Rat.le_of_lt hq_pos, hq_le1⟩
          | 2 => dsimp only [xG, vec3]; exact ⟨Rat.le_of_lt hq_pos, hq_le1⟩
          | _ + 3 => exfalso; omega
        · dsimp only [rG, vec3] at hj
          match j with
          | 0 => dsimp only [xG, vec3]; exact hq_le_h
          | 1 => dsimp only [xG, vec3]; exact Rat.le_refl
          | _ + 2 => exfalso; omega
      | ⟨1, _⟩ =>
        refine ⟨fun j => ?_, fun j hj => ?_⟩
        · rcases j with ⟨j, hj0⟩; dsimp only [rG, vec3] at hj0
          match j with
          | 0 => dsimp only [xG, vec3]; exact ⟨Rat.le_of_lt hh_pos, hh_le1⟩
          | 1 => dsimp only [xG, vec3]; exact ⟨Rat.le_of_lt hq_pos, hq_le1⟩
          | 2 => dsimp only [xG, vec3]; exact ⟨Rat.le_of_lt hq_pos, hq_le1⟩
          | _ + 3 => exfalso; omega
        · dsimp only [rG, vec3] at hj
          match j with
          | 0 => dsimp only [xG, vec3]; exact hq_le_h
          | 1 => dsimp only [xG, vec3]; exact Rat.le_refl
          | _ + 2 => exfalso; omega
      | ⟨2, _⟩ =>
        refine ⟨fun j => ?_, fun j hj => by exfalso; dsimp only [rG, vec3] at hj; omega⟩
        rcases j with ⟨j, hj0⟩; dsimp only [rG, vec3] at hj0
        match j with
        | 0 => dsimp only [xG, vec1]; decide
        | _ + 1 => exfalso; omega
    have haltG : ∀ i : Fin 3, altParityFn (xG i) =
        if i.val = 2 then 0 else (2 : Rat)⁻¹ := by
      intro i
      match i with
      | ⟨0, _⟩ =>
        unfold altParityFn; dsimp only [xG, rG, vec3]; rw [ratFinSum_three]
        rw [show altSign (0 : Fin 3).val = 1 from rfl,
            show altSign (1 : Fin 3).val = -1 from rfl,
            show altSign (2 : Fin 3).val = 1 from rfl]
        grind
      | ⟨1, _⟩ =>
        unfold altParityFn; dsimp only [xG, rG, vec3]; rw [ratFinSum_three]
        rw [show altSign (0 : Fin 3).val = 1 from rfl,
            show altSign (1 : Fin 3).val = -1 from rfl,
            show altSign (2 : Fin 3).val = 1 from rfl]
        grind
      | ⟨2, _⟩ =>
        unfold altParityFn; dsimp only [xG, rG, vec3, vec1]; rw [ratFinSum_one]
        rw [show altSign (0 : Fin 1).val = 1 from rfl]
        grind
    have hall_cuts : ∀ F : Fin 3 → Bool,
        1 ≤ parityCutVal (fun i => altParityFn (xG i)) F := by
      intro F
      rw [show (fun i : Fin 3 => altParityFn (xG i)) = fun i =>
        if i.val = 2 then 0 else (2 : Rat)⁻¹ from funext haltG]
      cases f0 : F 0 <;> cases f1 : F 1 <;> cases f2 : F 2 <;>
        · unfold parityCutVal; rw [ratFinSum_three]; simp only [f0, f1, f2]; grind
    refine ⟨hordG, ?_, ?_, ?_⟩
    · unfold altParityFn; rw [ratFinSum_three]; dsimp only [vec3]
      rw [show altSign (0 : Fin 3).val = 1 from rfl,
          show altSign (1 : Fin 3).val = -1 from rfl,
          show altSign (2 : Fin 3).val = 1 from rfl]
      grind
    · exact (thm1_pEven_outer hrG xG).mpr ⟨hordG, fun F _ => hall_cuts F⟩
    · exact (cor3_pOdd_outer hrG xG).mpr ⟨hordG, fun F _ => hall_cuts F⟩

end PNP.ErmelWalter18SeparationAndBarrierTheorem
