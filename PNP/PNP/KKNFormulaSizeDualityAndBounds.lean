/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KKNDirectSumAndIntegralityGapCore
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# KKN Formula-Size Duality, the `2n` Barrier, Khrapchenko Separation, & Exact Lower Bounds

This module connects Karchmer–Kushilevitz–Nisan's fractional cover framework
(`PNP.KKNDirectSumAndIntegralityGapCore`) directly to Boolean formula size `L(f)` / `L_+(f)` and
classical communication lower-bound methods:

1. **Formula-Size Duality & the `2n` Non-Monotone Cover Barrier (`Section 1`):**
   - Synthesizes `kkn_formula_size_ge_fracCover` (`fracCover (kwCommRel f) ≤ coverNum ≤ L(f)`)
     and `kkn_mono_formula_size_ge_fracCover` (`fracCover (monoKWCommRel f hf) ≤ L_+(f)`).
   - Proves KKN's **exact `2n` non-monotone cover barrier** (`kkn_nonmonotone_fracCover_le_2n`):
     for EVERY Boolean function `f : Assignment n → Bool`, the `2n` literal rectangles cover
     `KW_f`, so `fracCover (kwCommRel f) ≤ coverNum (kwCommRel f) ≤ 2 * n` (and similarly
     `≤ n` for monotone `monoKWCommRel f hf`, `kkn_monotone_fracCover_le_n`), explaining why
     fractional covers of `KW_f` alone cannot exceed `2n` without partition/tree structure.
2. **Khrapchenko's Bound, Exact `C_frac(KW_{Parity_n}) = 2n`, & Quadratic Separation (`Section 2`):**
   - Proves **Khrapchenko's Theorem from disjoint monochromatic rectangle partitions** via
     Cauchy–Schwarz (`kkn_khrapchenko_partition_lb`), showing why disjoint partitions avoid the
     `2n`-cover overlap barrier.
   - Exhibits the exact uniform Hamming-distance-1 LP-dual distribution `parityDual n` to prove
     **`fracCover (kwCommRel (parityFn n)) = 2 * n`** and **`coverNum (kwCommRel (parityFn n)) = 2 * n`**
     for all `n ≥ 2` (and `= 1` for `n = 1`), while constructing the explicit `4^k`-leaf formula
     for `parityFn (2^k)` (`minDeMorganLeafSize (parityFn (2^k)) = (2^k)^2`), yielding an
     unconditional **quadratic separation** `L(Parity_n) ≥ n²` vs `C_frac(KW_{Parity_n}) = 2n`.
3. **Exact Covers & Tight Lovász Gap for `EQ_n`, `DISJ_n`, & `NEQ_n` (`Section 3`):**
   - Proves the general **Fooling-Set LP Dual Lemma (`kkn_fooling_set_fracCover_lb`)**.
   - Proves **exact `fracCover = coverNum = 2^n`** for `eqOneCoverRel n` (`EQ_n`) and
     `disjOneCoverRel n` (`DISJ_n`), plus `≥ 2^n` lower bounds for two-sided `funcRel`.
   - Proves **exact `fracCover (neqOneCoverRel n) = 4 * (1 - 2⁻¹ ^ n) < 4`** (via balanced
     `2^(n-1)`-subset partition primal weights and `|A||B| ≤ 4^(n-1)` dual bound) contrasted
     with **`n ≤ coverNum (neqOneCoverRel n) ≤ 2 * n`** (`n ≥ 1`), proving tightness of Lovász's
     `O(log |X||Y|)` integrality gap and separating `Θ(log n)` single-shot nondeterministic
     communication from `< 2` bits amortized communication!
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KKNFormulaSizeDualityAndBounds

open Classical
open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (MonoFormula parityFn parityFn_update_not)
open PNP.KRWBlockCompositionCore (DeMorganFormula minDeMorganLeafSize)
open PNP.KRWMonotoneVsNonMonotoneBarrier (IsMonotone)
open PNP.SemiMonotoneKRWComposition (monoLeafSize minMonoLeafSize)
open PNP.UniversalRelationKRWLowerBound (parity_leafSize_lb)
open PNP.FractionalRectangleCoverCore
open PNP.KKNDirectSumAndIntegralityGapCore

/-! ## Section 1: Formula-Size Duality & the `2n` Non-Monotone Cover Barrier -/

section FormulaDualityAndBarrier

/-- **KKN Formula-Size Lower Bound (`kkn_formula_size_ge_fracCover`):**
For every `n : Nat` and Boolean function `f : Assignment n → Bool`,
`fracCover (kwCommRel f) ≤ coverNum (kwCommRel f) ≤ minDeMorganLeafSize f`, and for every
`DeMorganFormula n` computing `f` (`0 < n`), `fracCover (kwCommRel f) ≤ φ.leafSize`. -/
theorem kkn_formula_size_ge_fracCover {n : Nat} (f : Assignment n → Bool) :
    fracCover (kwCommRel f) ≤ (coverNum (kwCommRel f) : ℝ) ∧
    coverNum (kwCommRel f) ≤ minDeMorganLeafSize f ∧
    (0 < n → ∀ φ : DeMorganFormula n, (∀ x, φ.eval x = f x) →
      fracCover (kwCommRel f) ≤ (φ.leafSize : ℝ)) := by
  refine ⟨fracCover_le_coverNum (kwCommRel f), kwCommRel_coverNum_le_minDeMorganLeafSize f, ?_⟩
  intro hn φ hev
  exact (fracCover_le_coverNum (kwCommRel f)).trans
    (Nat.cast_le.mpr (kwCommRel_coverNum_le_deMorgan_leafSize hn hev))

/-- **Monotone Formula-Size Lower Bound (`kkn_mono_formula_size_ge_fracCover`):**
For every monotone `f : Assignment n → Bool`,
`fracCover (monoKWCommRel f hf) ≤ coverNum (monoKWCommRel f hf) ≤ minMonoLeafSize f`. -/
theorem kkn_mono_formula_size_ge_fracCover {n : Nat} (f : Assignment n → Bool)
    (hf : IsMonotone f) :
    fracCover (monoKWCommRel f hf) ≤ (coverNum (monoKWCommRel f hf) : ℝ) ∧
    coverNum (monoKWCommRel f hf) ≤ minMonoLeafSize f ∧
    (0 < n → ∀ φ : MonoFormula n, (∀ x, φ.eval x = f x) →
      fracCover (monoKWCommRel f hf) ≤ (monoLeafSize φ : ℝ)) := by
  refine ⟨fracCover_le_coverNum (monoKWCommRel f hf),
    monoKWCommRel_coverNum_le_minMonoLeafSize f hf, ?_⟩
  intro hn φ hev
  exact (fracCover_le_coverNum (monoKWCommRel f hf)).trans
    (Nat.cast_le.mpr (monoKWCommRel_coverNum_le_monoLeafSize hn hf hev))

/-- Literal rectangle `Q_{i, b} = {x ∈ f⁻¹(1) | x_i = b} × {y ∈ f⁻¹(0) | y_i = !b}` for `KW_f`. -/
def kwLitRect {n : Nat} (f : Assignment n → Bool) (i : Fin n) (b : Bool) :
    Rect (KWAlice f) (KWBob f) where
  A := Finset.univ.filter fun x => x.1 i = b
  B := Finset.univ.filter fun y => y.1 i = !b

/-- Positive literal rectangle `Q_i^+ = {x ∈ f⁻¹(1) | x_i = 1} × {y ∈ f⁻¹(0) | y_i = 0}`
for `MonoKW_f`. -/
def monoKWLitRect {n : Nat} (f : Assignment n → Bool) (i : Fin n) :
    Rect (KWAlice f) (KWBob f) where
  A := Finset.univ.filter fun x => x.1 i = true
  B := Finset.univ.filter fun y => y.1 i = false

/-- **KKN's `2n` Non-Monotone Cover Barrier (`kkn_nonmonotone_fracCover_le_2n`):**
For EVERY `n : Nat` and EVERY Boolean function `f : Assignment n → Bool`, the `2n` literal
rectangles cover `KW_f`, forcing `fracCover (kwCommRel f) ≤ coverNum (kwCommRel f) ≤ 2 * n`. -/
theorem kkn_nonmonotone_fracCover_le_2n {n : Nat} (f : Assignment n → Bool) :
    coverNum (kwCommRel f) ≤ 2 * n ∧ fracCover (kwCommRel f) ≤ (2 * n : ℝ) := by
  let S : Finset (Rect (KWAlice f) (KWBob f)) :=
    (Finset.univ : Finset (Fin n × Bool)).image fun p => kwLitRect f p.1 p.2
  have hmono : ∀ q ∈ S, (kwCommRel f).IsMonoRect q := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨i, b⟩, _, rfl⟩
    refine ⟨i, fun x hx y hy => ?_⟩
    have hxb : x.1 i = b := (Finset.mem_filter.mp hx).2
    have hyb : y.1 i = !b := (Finset.mem_filter.mp hy).2
    dsimp only [kwCommRel, CommRel.ofTotal]
    rw [hxb, hyb]
    cases b <;> decide
  have hcov : ∀ x y, (kwCommRel f).dom x y → ∃ q ∈ S, x ∈ q.A ∧ y ∈ q.B := by
    intro x y _
    obtain ⟨i, hi⟩ := (kwCommRel f).total x y trivial
    dsimp only [kwCommRel, CommRel.ofTotal] at hi
    refine ⟨kwLitRect f i (x.1 i), Finset.mem_image_of_mem _ (Finset.mem_univ (i, x.1 i)), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      cases hx : x.1 i <;> cases hy : y.1 i <;> simp_all
  have hcard : S.card ≤ 2 * n := by
    calc
      S.card ≤ (Finset.univ : Finset (Fin n × Bool)).card := Finset.card_image_le
      _ = n * 2 := by simp [Fintype.card_prod]
      _ = 2 * n := Nat.mul_comm n 2
  have hcov_le : coverNum (kwCommRel f) ≤ 2 * n :=
    (coverNum_le_of_finset (kwCommRel f) S hmono hcov).trans hcard
  have hfrac_le : fracCover (kwCommRel f) ≤ (2 * n : ℝ) := by
    have h1 := fracCover_le_coverNum (kwCommRel f)
    have h2 : (coverNum (kwCommRel f) : ℝ) ≤ (2 * n : ℝ) := by exact_mod_cast hcov_le
    exact h1.trans h2
  exact ⟨hcov_le, hfrac_le⟩

/-- **Tensor Power of the `2n` Barrier:** `fracCover (relPow (kwCommRel f) k) ≤ (2 * n) ^ k`. -/
theorem kkn_nonmonotone_kwPow_le {n : Nat} (f : Assignment n → Bool) (k : Nat) :
    fracCover (relPow (kwCommRel f) k) ≤ ((2 * n : ℝ)) ^ k := by
  have hpow := kkn_fracCover_pow (kwCommRel f) k
  have hbase : (fracCover (kwCommRel f)) ^ k ≤ ((2 * n : ℝ)) ^ k :=
    pow_le_pow_left₀ (fracCover_nonneg (kwCommRel f)) (kkn_nonmonotone_fracCover_le_2n f).2 k
  calc
    fracCover (relPow (kwCommRel f) k)
        = (fracCover (kwCommRel f)) ^ k := by convert hpow
    _ ≤ ((2 * n : ℝ)) ^ k := hbase

/-- **Monotone `n` Cover Ceiling (`kkn_monotone_fracCover_le_n`):**
For every monotone `f : Assignment n → Bool`, the `n` positive literal rectangles cover
`MonoKW_f`, so `fracCover (monoKWCommRel f hf) ≤ coverNum (monoKWCommRel f hf) ≤ n`. -/
theorem kkn_monotone_fracCover_le_n {n : Nat} (f : Assignment n → Bool) (hf : IsMonotone f) :
    coverNum (monoKWCommRel f hf) ≤ n ∧ fracCover (monoKWCommRel f hf) ≤ (n : ℝ) := by
  let S : Finset (Rect (KWAlice f) (KWBob f)) :=
    (Finset.univ : Finset (Fin n)).image (monoKWLitRect f)
  have hmono : ∀ q ∈ S, (monoKWCommRel f hf).IsMonoRect q := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
    refine ⟨i, fun x hx y hy => ?_⟩
    exact ⟨(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2⟩
  have hcov : ∀ x y, (monoKWCommRel f hf).dom x y → ∃ q ∈ S, x ∈ q.A ∧ y ∈ q.B := by
    intro x y _
    obtain ⟨i, hx, hy⟩ := (monoKWCommRel f hf).total x y trivial
    exact ⟨monoKWLitRect f i, Finset.mem_image_of_mem _ (Finset.mem_univ i),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
  have hcard : S.card ≤ n := by
    calc
      S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := Fintype.card_fin n
  have hcov_le : coverNum (monoKWCommRel f hf) ≤ n :=
    (coverNum_le_of_finset (monoKWCommRel f hf) S hmono hcov).trans hcard
  have hfrac_le : fracCover (monoKWCommRel f hf) ≤ (n : ℝ) := by
    have h1 := fracCover_le_coverNum (monoKWCommRel f hf)
    have h2 : (coverNum (monoKWCommRel f hf) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcov_le
    exact h1.trans h2
  exact ⟨hcov_le, hfrac_le⟩

end FormulaDualityAndBarrier

/-! ## Section 2: Khrapchenko Partition Bound & Quadratic `Parity_n` Separation -/

section ParityAndKhrapchenko

private theorem parityFn_cons {m : Nat} (b : Bool) (r : Assignment m) :
    parityFn (m + 1) (Fin.cons b r : Assignment (m + 1)) = xor b (parityFn m r) := by
  let f : Assignment (m + 1) := Fin.cons b r
  change (List.finRange (m + 1)).foldl (fun a i => xor a (f i)) false =
    xor b ((List.finRange m).foldl (fun a i => xor a (r i)) false)
  rw [List.finRange_succ, List.foldl_cons, List.foldl_map]
  have hfold : ∀ (l : List (Fin m)) (acc : Bool),
      l.foldl (fun a i => xor a (f i.succ)) acc =
      l.foldl (fun a i => xor a (r i)) acc := by
    intro l acc
    induction l generalizing acc with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.foldl_cons, f, Fin.cons_succ]
  have hfold_init : ∀ (l : List (Fin m)) (c : Bool),
      l.foldl (fun a i => xor a (r i)) c = xor c (l.foldl (fun a i => xor a (r i)) false) := by
    intro l c
    induction l generalizing c with
    | nil => cases c <;> rfl
    | cons x xs ih =>
        simp only [List.foldl_cons]
        rw [ih (xor c (r x)), ih (xor false (r x))]
        cases c <;> cases r x <;> cases xs.foldl (fun a i => xor a (r i)) false <;> rfl
  have hf0 : f 0 = b := rfl
  simp only [Bool.false_xor, hf0]
  rw [hfold (List.finRange m) b]
  exact hfold_init (List.finRange m) b

/-- Equivalence `KWAlice (parityFn (m + 1)) ≃ Assignment m` proving `|Parity⁻¹(1)| = 2^m`. -/
private def parityAliceEquiv (m : Nat) : KWAlice (parityFn (m + 1)) ≃ Assignment m where
  toFun x := fun i => x.1 i.succ
  invFun r := ⟨(Fin.cons (!(parityFn m r)) r : Assignment (m + 1)), by
    rw [parityFn_cons]
    cases parityFn m r <;> rfl⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => rfl) i
    dsimp only
    have hx := x.2
    have hsplit : x.1 = (Fin.cons (x.1 0) (fun j => x.1 j.succ) : Assignment (m + 1)) := by
      funext k
      exact Fin.cases rfl (fun _ => rfl) k
    conv_lhs at hx => rw [hsplit]
    rw [parityFn_cons] at hx
    cases h0 : x.1 0 <;> cases hp : parityFn m (fun j => x.1 j.succ) <;>
      rw [h0, hp] at hx <;> cases hx <;> rfl
  right_inv r := by
    funext i
    simp

/-- Cardinality of `KWAlice (parityFn n)` for `1 ≤ n`: `Fintype.card (KWAlice (parityFn n)) = 2^(n-1)`. -/
theorem card_parity_alice {n : Nat} (hn : 1 ≤ n) :
    Fintype.card (KWAlice (parityFn n)) = 2 ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ m =>
      rw [Fintype.card_congr (parityAliceEquiv m), Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      simp

/-- For `n ≥ 2`, `i : Fin n`, and `b : Bool`, the number of `1`-parity strings with bit `i = b`
equals `2 ^ (n - 2)`. -/
theorem card_parity_alice_coord_eq {n : Nat} (hn : 2 ≤ n) (i : Fin n) (b : Bool) :
    (Finset.univ.filter (fun x : KWAlice (parityFn n) => x.1 i = b)).card = 2 ^ (n - 2) := by
  have hex_j : ∃ j : Fin n, j ≠ i := by
    by_cases hi0 : i = ⟨0, by omega⟩
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro h
      rw [hi0] at h
      have h1 : (1 : Nat) = 0 := congrArg Fin.val h
      omega
    · exact ⟨⟨0, by omega⟩, fun h => hi0 h.symm⟩
  obtain ⟨j, hji⟩ := hex_j
  let A_t := Finset.univ.filter (fun x : KWAlice (parityFn n) => x.1 i = true)
  let A_f := Finset.univ.filter (fun x : KWAlice (parityFn n) => x.1 i = false)
  let flipIJ : KWAlice (parityFn n) → KWAlice (parityFn n) := fun x =>
    ⟨Function.update (Function.update x.1 i (!x.1 i)) j
      (!(Function.update x.1 i (!x.1 i) j)), by
      rw [parityFn_update_not, parityFn_update_not, x.2]
      rfl⟩
  have hflip_inv : ∀ x, flipIJ (flipIJ x) = x := by
    intro x
    apply Subtype.ext
    funext k
    dsimp only [flipIJ]
    by_cases hkj : k = j
    · subst hkj
      simp [Function.update_of_ne hji]
    · by_cases hki : k = i
      · subst hki
        simp [Function.update_of_ne hji.symm]
      · simp [Function.update_of_ne hkj, Function.update_of_ne hki]
  have hcard_eq : A_t.card = A_f.card := by
    refine Finset.card_bij (fun x _ => flipIJ x) ?_ ?_ ?_
    · intro x hx
      have hxt : x.1 i = true := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [flipIJ]
      rw [Function.update_of_ne hji.symm, Function.update_self, hxt]
      rfl
    · intro x₁ _ x₂ _ h
      have h' := congrArg flipIJ h
      simpa [hflip_inv] using h'
    · intro y hy
      have hyf : y.1 i = false := (Finset.mem_filter.mp hy).2
      refine ⟨flipIJ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hflip_inv y⟩
      dsimp only [flipIJ]
      rw [Function.update_of_ne hji.symm, Function.update_self, hyf]
      rfl
  have hsum : A_t.card + A_f.card = Fintype.card (KWAlice (parityFn n)) := by
    have hdisj : Disjoint A_t A_f := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have hx1 := (Finset.mem_filter.mp h1).2
      have hx2 := (Finset.mem_filter.mp h2).2
      rw [hx1] at hx2
      cases hx2
    have hunion : A_t ∪ A_f = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A_t, A_f]
      cases x.1 i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  rw [card_parity_alice (by omega)] at hsum
  have hpow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    have hsub : n - 1 = (n - 2) + 1 := by omega
    rw [hsub, pow_succ']
  have hval : A_t.card = 2 ^ (n - 2) ∧ A_f.card = 2 ^ (n - 2) := by omega
  cases b
  · exact hval.2
  · exact hval.1

/-- Hamming-distance-1 uniform LP dual weights on `KWAlice (parityFn n) × KWBob (parityFn n)`. -/
noncomputable def parityDual (n : Nat) (x : KWAlice (parityFn n)) (y : KWBob (parityFn n)) : ℝ :=
  if ∃ i : Fin n, y.1 = Function.update x.1 i (!x.1 i) then
    (1 : ℝ) / ((2 : ℝ) ^ (n - 2))
  else 0

/-- **Exact Fractional Cover of `KW_{Parity_n}` (`kkn_parity_fracCover_eq`):**
For every `n ≥ 2`, `fracCover (kwCommRel (parityFn n)) = 2 * n` and
`coverNum (kwCommRel (parityFn n)) = 2 * n` (and `= 1` for `n = 1`, `= 0` for `n = 0`). -/
theorem kkn_parity_fracCover_eq {n : Nat} (hn : 2 ≤ n) :
    fracCover (kwCommRel (parityFn n)) = 2 * (n : ℝ) ∧
    coverNum (kwCommRel (parityFn n)) = 2 * n := by
  have hub := kkn_nonmonotone_fracCover_le_2n (parityFn n)
  have hdual0 : ∀ x y, 0 ≤ parityDual n x y := by
    intro x y
    dsimp only [parityDual]
    split_ifs <;> positivity
  have hdual_rect : ∀ q : Rect (KWAlice (parityFn n)) (KWBob (parityFn n)),
      (kwCommRel (parityFn n)).IsMonoRect q →
      ∑ x ∈ q.A, ∑ y ∈ q.B,
        (if (kwCommRel (parityFn n)).dom x y then parityDual n x y else 0) ≤ 1 := by
    intro q hq
    obtain ⟨i, hi⟩ := hq
    by_cases hBne : q.B.Nonempty
    · obtain ⟨y₀, hy₀⟩ := hBne
      have hA_sub : q.A ⊆ Finset.univ.filter (fun x : KWAlice (parityFn n) =>
          x.1 i = !(y₀.1 i)) := by
        intro x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hne := hi x hx y₀ hy₀
        dsimp only [kwCommRel, CommRel.ofTotal] at hne
        cases hxi : x.1 i <;> cases hyi : y₀.1 i <;> simp_all
      have hA_card : q.A.card ≤ 2 ^ (n - 2) :=
        (Finset.card_le_card hA_sub).trans (by rw [card_parity_alice_coord_eq hn i (!(y₀.1 i))])
      have hrow_le : ∀ x ∈ q.A,
          ∑ y ∈ q.B, (if (kwCommRel (parityFn n)).dom x y then parityDual n x y else 0) ≤
          (1 : ℝ) / ((2 : ℝ) ^ (n - 2)) := by
        intro x hx
        let yTarget : KWBob (parityFn n) :=
          ⟨Function.update x.1 i (!x.1 i), by rw [parityFn_update_not, x.2]; rfl⟩
        have hother : ∀ y ∈ q.B, y ≠ yTarget → parityDual n x y = 0 := by
          intro y hy hyne
          dsimp only [parityDual]
          split_ifs with hex
          · exfalso
            obtain ⟨j, hj⟩ := hex
            by_cases hji : j = i
            · subst hji
              exact hyne (Subtype.ext hj)
            · have hsame : y.1 i = x.1 i := by
                rw [hj, Function.update_of_ne (Ne.symm hji)]
              have hdiff := hi x hx y hy
              dsimp only [kwCommRel, CommRel.ofTotal] at hdiff
              exact hdiff hsame.symm
          · rfl
        have hle_single :
            ∑ y ∈ q.B, parityDual n x y ≤
            (if yTarget ∈ q.B then parityDual n x yTarget else 0) := by
          by_cases hyt : yTarget ∈ q.B
          · rw [Finset.sum_eq_single yTarget (fun y hy hne => hother y hy hne)
              (fun h => False.elim (h hyt))]
            simp [hyt]
          · have hz : ∑ y ∈ q.B, parityDual n x y = 0 :=
              Finset.sum_eq_zero fun y hy => hother y hy (fun h => hyt (h ▸ hy))
            simp [hyt, hz]
        have hdom_t : ∀ y, (if (kwCommRel (parityFn n)).dom x y then parityDual n x y else 0) =
            parityDual n x y := fun _ => by simp only [kwCommRel, CommRel.ofTotal, ↓reduceIte]
        simp_rw [hdom_t]
        refine hle_single.trans ?_
        by_cases hyt : yTarget ∈ q.B
        · simp only [hyt, ↓reduceIte, parityDual]
          split_ifs
          · exact le_rfl
          · positivity
        · simp only [hyt, ↓reduceIte]
          positivity
      calc
        ∑ x ∈ q.A, ∑ y ∈ q.B, (if (kwCommRel (parityFn n)).dom x y then parityDual n x y else 0)
            ≤ ∑ _x ∈ q.A, (1 : ℝ) / ((2 : ℝ) ^ (n - 2)) := Finset.sum_le_sum hrow_le
        _ = (q.A.card : ℝ) * ((1 : ℝ) / ((2 : ℝ) ^ (n - 2))) := by simp
        _ ≤ ((2 ^ (n - 2) : Nat) : ℝ) * ((1 : ℝ) / ((2 : ℝ) ^ (n - 2))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast hA_card
        _ = 1 := by
            push_cast
            have hpow_ne : ((2 : ℝ) ^ (n - 2)) ≠ 0 := by positivity
            field_simp [hpow_ne]
    · rw [Finset.not_nonempty_iff_eq_empty] at hBne
      rw [hBne]
      simp
  have hle_dual := le_fracCover_of_dual (kwCommRel (parityFn n)) (parityDual n) hdual0 hdual_rect
  have hsum_total :
      (∑ p : KWAlice (parityFn n) × KWBob (parityFn n),
        if (kwCommRel (parityFn n)).dom p.1 p.2 then parityDual n p.1 p.2 else 0) =
      2 * (n : ℝ) := by
    have hrow : ∀ x : KWAlice (parityFn n),
        ∑ y : KWBob (parityFn n), parityDual n x y = (n : ℝ) / ((2 : ℝ) ^ (n - 2)) := by
      intro x
      let neighbor : Fin n → KWBob (parityFn n) := fun i =>
        ⟨Function.update x.1 i (!x.1 i), by rw [parityFn_update_not, x.2]; rfl⟩
      have hinj : Function.Injective neighbor := by
        intro i₁ i₂ h
        by_contra hne
        have hval := congrFun (congrArg Subtype.val h) i₁
        dsimp only [neighbor] at hval
        rw [Function.update_self, Function.update_of_ne hne] at hval
        have hcontra : x.1 i₁ = !(x.1 i₁) := hval.symm
        cases hb : x.1 i₁ <;> rw [hb] at hcontra <;> cases hcontra
      let Sx : Finset (KWBob (parityFn n)) := Finset.univ.image neighbor
      have hsupp : ∀ y : KWBob (parityFn n), y ∉ Sx → parityDual n x y = 0 := by
        intro y hy
        dsimp only [parityDual]
        split_ifs with hex
        · exfalso
          obtain ⟨i, hi⟩ := hex
          exact hy (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Subtype.ext hi.symm⟩)
        · rfl
      have hsum_Sx : ∑ y : KWBob (parityFn n), parityDual n x y = ∑ y ∈ Sx, parityDual n x y := by
        rw [← Finset.sum_subset (Finset.subset_univ Sx) fun y _ hy => hsupp y hy]
      rw [hsum_Sx]
      have hval_Sx : ∀ y ∈ Sx, parityDual n x y = (1 : ℝ) / ((2 : ℝ) ^ (n - 2)) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
        dsimp only [parityDual]
        have hex : ∃ j : Fin n, (neighbor i).1 = Function.update x.1 j (!x.1 j) := ⟨i, rfl⟩
        simp [hex]
      rw [Finset.sum_congr rfl hval_Sx, Finset.sum_const, nsmul_eq_mul]
      have hcard_Sx : Sx.card = n := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      rw [hcard_Sx]
      ring
    have hdom_t :
        (∑ p : KWAlice (parityFn n) × KWBob (parityFn n),
          if (kwCommRel (parityFn n)).dom p.1 p.2 then parityDual n p.1 p.2 else 0) =
        ∑ x : KWAlice (parityFn n), ∑ y : KWBob (parityFn n), parityDual n x y := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [kwCommRel, CommRel.ofTotal, ↓reduceIte]
    rw [hdom_t]
    simp_rw [hrow]
    rw [Finset.sum_const, Finset.card_univ, card_parity_alice (by omega), nsmul_eq_mul]
    have hpow_eq : ((2 ^ (n - 1) : Nat) : ℝ) = 2 * ((2 : ℝ) ^ (n - 2)) := by
      have hsub : n - 1 = (n - 2) + 1 := by omega
      rw [hsub, pow_succ']
      push_cast
      ring
    rw [hpow_eq]
    have hpow_ne : ((2 : ℝ) ^ (n - 2)) ≠ 0 := by positivity
    field_simp [hpow_ne]
  rw [hsum_total] at hle_dual
  have hfrac_eq : fracCover (kwCommRel (parityFn n)) = 2 * (n : ℝ) :=
    le_antisymm hub.2 hle_dual
  have hcov_ge : 2 * n ≤ coverNum (kwCommRel (parityFn n)) := by
    have h1 : (2 * (n : ℝ)) ≤ (coverNum (kwCommRel (parityFn n)) : ℝ) :=
      hle_dual.trans (fracCover_le_coverNum (kwCommRel (parityFn n)))
    exact_mod_cast h1
  exact ⟨hfrac_eq, Nat.le_antisymm hub.1 hcov_ge⟩

/-- Exact `n = 1` value: `fracCover (kwCommRel (parityFn 1)) = 1` and `coverNum = 1`. -/
theorem kkn_parity_one_eq :
    fracCover (kwCommRel (parityFn 1)) = 1 ∧ coverNum (kwCommRel (parityFn 1)) = 1 := by
  let x1 : KWAlice (parityFn 1) := ⟨fun _ => true, by decide⟩
  let y0 : KWBob (parityFn 1) := ⟨fun _ => false, by decide⟩
  have hge1 : (1 : ℝ) ≤ fracCover (kwCommRel (parityFn 1)) :=
    one_le_fracCover_of_nonempty (kwCommRel (parityFn 1)) ⟨x1, y0, trivial⟩
  let q0 : Rect (KWAlice (parityFn 1)) (KWBob (parityFn 1)) := ⟨Finset.univ, Finset.univ⟩
  have hmono : (kwCommRel (parityFn 1)).IsMonoRect q0 := by
    refine ⟨0, fun x _ y _ => ?_⟩
    have hx : x.1 0 = true := by
      let xv : Assignment 1 := x.1
      have hx2 : parityFn 1 xv = true := x.2
      dsimp only [parityFn] at hx2
      rw [List.finRange_succ, List.finRange_zero] at hx2
      simpa using hx2
    have hy : y.1 0 = false := by
      let yv : Assignment 1 := y.1
      have hy2 : parityFn 1 yv = false := y.2
      dsimp only [parityFn] at hy2
      rw [List.finRange_succ, List.finRange_zero] at hy2
      simpa using hy2
    dsimp only [kwCommRel, CommRel.ofTotal]
    rw [hx, hy]
    decide
  have hcov_le1 : coverNum (kwCommRel (parityFn 1)) ≤ 1 := by
    have h := coverNum_le_of_finset (kwCommRel (parityFn 1)) {q0}
      (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hmono)
      (fun _ _ _ => ⟨q0, Finset.mem_singleton_self _, Finset.mem_univ _, Finset.mem_univ _⟩)
    simpa using h
  have hfrac_le1 : fracCover (kwCommRel (parityFn 1)) ≤ 1 := by
    have h := fracCover_le_coverNum (kwCommRel (parityFn 1))
    have h1 : (coverNum (kwCommRel (parityFn 1)) : ℝ) ≤ 1 := by exact_mod_cast hcov_le1
    exact h.trans h1
  have hcov_ge1 : 1 ≤ coverNum (kwCommRel (parityFn 1)) := by
    have h : (1 : ℝ) ≤ (coverNum (kwCommRel (parityFn 1)) : ℝ) :=
      hge1.trans (fracCover_le_coverNum (kwCommRel (parityFn 1)))
    exact_mod_cast h
  exact ⟨le_antisymm hfrac_le1 hge1, Nat.le_antisymm hcov_le1 hcov_ge1⟩

/-- **Khrapchenko Partition Bound via Cauchy–Schwarz (`kkn_khrapchenko_partition_lb`):**
For ANY Boolean function `f : Assignment n → Bool`, ANY pairwise-disjoint family `S` of
monochromatic rectangles covering `KWAlice f × KWBob f`, and ANY subset `E` of Hamming-1
edges `(x, i)` from `KWAlice f` to `KWBob f`,
`|E|^2 ≤ |S| · |KWAlice f| · |KWBob f|`.
Unlike rectangle covers (which can overlap up to `n/2`-fold and stall at `2n`), disjointness
bounds `∑ q.A.card * q.B.card ≤ |KWAlice f| * |KWBob f|`. -/
theorem kkn_khrapchenko_partition_lb {n : Nat} (f : Assignment n → Bool)
    (S : Finset (Rect (KWAlice f) (KWBob f)))
    (hmono : ∀ q ∈ S, (kwCommRel f).IsMonoRect q)
    (hdisj : ∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≠ q₂ →
      Disjoint (q₁.A ×ˢ q₁.B) (q₂.A ×ˢ q₂.B))
    (hcov : ∀ x : KWAlice f, ∀ y : KWBob f, ∃ q ∈ S, x ∈ q.A ∧ y ∈ q.B)
    (E : Finset (KWAlice f × Fin n))
    (hE : ∀ p ∈ E, f (Function.update p.1.1 p.2 (!p.1.1 p.2)) = false) :
    (E.card : ℝ) ^ 2 ≤
      (S.card : ℝ) * (Fintype.card (KWAlice f) : ℝ) * (Fintype.card (KWBob f) : ℝ) := by
  let edgesIn (q : Rect (KWAlice f) (KWBob f)) : Finset (KWAlice f × Fin n) :=
    E.filter fun p =>
      p.1 ∈ q.A ∧ ∃ h : f (Function.update p.1.1 p.2 (!p.1.1 p.2)) = false,
        (⟨Function.update p.1.1 p.2 (!p.1.1 p.2), h⟩ : KWBob f) ∈ q.B
  have hE_cover : E ⊆ S.biUnion edgesIn := by
    intro p hp
    have hfp := hE p hp
    let y : KWBob f := ⟨Function.update p.1.1 p.2 (!p.1.1 p.2), hfp⟩
    obtain ⟨q, hqS, hqx, hqy⟩ := hcov p.1 y
    exact Finset.mem_biUnion.mpr ⟨q, hqS, Finset.mem_filter.mpr ⟨hp, hqx, hfp, hqy⟩⟩
  have hE_le_sum : (E.card : ℝ) ≤ ∑ q ∈ S, (edgesIn q).card := by
    have hN : E.card ≤ ∑ q ∈ S, (edgesIn q).card :=
      (Finset.card_le_card hE_cover).trans Finset.card_biUnion_le
    exact_mod_cast hN
  have hrect_sq : ∀ q ∈ S, ((edgesIn q).card : ℝ) ^ 2 ≤ (q.A.card : ℝ) * (q.B.card : ℝ) := by
    intro q hq
    obtain ⟨i, hi⟩ := hmono q hq
    have hcoord : ∀ p ∈ edgesIn q, p.2 = i := by
      intro p hp
      obtain ⟨_, hpA, hfp, hpB⟩ := Finset.mem_filter.mp hp
      by_contra hne
      have hdiff := hi p.1 hpA ⟨Function.update p.1.1 p.2 (!p.1.1 p.2), hfp⟩ hpB
      dsimp only [kwCommRel, CommRel.ofTotal] at hdiff
      rw [Function.update_of_ne (Ne.symm hne)] at hdiff
      exact hdiff rfl
    have hleA : (edgesIn q).card ≤ q.A.card := by
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro p hp
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2.1
      · intro p₁ hp₁ p₂ hp₂ hfst
        have h1 := hcoord p₁ (Finset.mem_coe.mp hp₁)
        have h2 := hcoord p₂ (Finset.mem_coe.mp hp₂)
        exact Prod.ext hfst (h1.trans h2.symm)
    have hleB : (edgesIn q).card ≤ q.B.card := by
      let Bvals : Finset (Assignment n) := q.B.image Subtype.val
      have hBcard : Bvals.card = q.B.card :=
        Finset.card_image_of_injective q.B Subtype.val_injective
      rw [← hBcard]
      refine Finset.card_le_card_of_injOn
        (fun p => Function.update p.1.1 p.2 (!p.1.1 p.2)) ?_ ?_
      · intro p hp
        obtain ⟨_, _, hfp, hpB⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨⟨Function.update p.1.1 p.2 (!p.1.1 p.2), hfp⟩, hpB, rfl⟩)
      · intro p₁ hp₁ p₂ hp₂ hupd
        have h1 := hcoord p₁ (Finset.mem_coe.mp hp₁)
        have h2 := hcoord p₂ (Finset.mem_coe.mp hp₂)
        have hi : p₁.2 = p₂.2 := h1.trans h2.symm
        have hx : p₁.1.1 = p₂.1.1 := by
          funext j
          by_cases hj : j = i
          · have h1j : p₁.2 = j := h1.trans hj.symm
            have h2j : p₂.2 = j := h2.trans hj.symm
            have hv := congrFun hupd j
            dsimp only at hv
            rw [h1j, h2j, Function.update_self, Function.update_self] at hv
            cases hb1 : p₁.1.1 j <;> cases hb2 : p₂.1.1 j
            · rfl
            · rw [hb1, hb2] at hv; cases hv
            · rw [hb1, hb2] at hv; cases hv
            · rfl
          · have hv := congrFun hupd j
            dsimp only at hv
            have hne1 : j ≠ p₁.2 := h1 ▸ hj
            have hne2 : j ≠ p₂.2 := h2 ▸ hj
            rw [Function.update_of_ne hne1, Function.update_of_ne hne2] at hv
            exact hv
        exact Prod.ext (Subtype.ext hx) hi
    have hmulNat : (edgesIn q).card ^ 2 ≤ q.A.card * q.B.card := by
      rw [sq]
      exact Nat.mul_le_mul hleA hleB
    exact_mod_cast hmulNat
  have hsum_rects :
      ∑ q ∈ S, (q.A.card : ℝ) * (q.B.card : ℝ) ≤
        (Fintype.card (KWAlice f) : ℝ) * (Fintype.card (KWBob f) : ℝ) := by
    have hcard_union :
        (∑ q ∈ S, q.A.card * q.B.card) = (S.biUnion fun q => q.A ×ˢ q.B).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.card_product]
      · intro q₁ hq₁ q₂ hq₂ hne
        exact hdisj q₁ hq₁ q₂ hq₂ hne
    have hle_univ :
        (S.biUnion fun q => q.A ×ˢ q.B).card ≤
          Fintype.card (KWAlice f) * Fintype.card (KWBob f) := by
      calc
        (S.biUnion fun q => q.A ×ˢ q.B).card
            ≤ (Finset.univ : Finset (KWAlice f × KWBob f)).card :=
              Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card (KWAlice f) * Fintype.card (KWBob f) := by
              rw [Finset.card_univ, Fintype.card_prod]
    have hnat : ∑ q ∈ S, q.A.card * q.B.card ≤
        Fintype.card (KWAlice f) * Fintype.card (KWBob f) := hcard_union ▸ hle_univ
    exact_mod_cast hnat
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun q => ((edgesIn q).card : ℝ))
  have hE_le_sumR : (E.card : ℝ) ≤ ∑ q ∈ S, ((edgesIn q).card : ℝ) := by
    simpa only [Nat.cast_sum] using hE_le_sum
  have hE_sq : (E.card : ℝ) ^ 2 ≤ (∑ q ∈ S, ((edgesIn q).card : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hE_le_sumR 2
  calc
    (E.card : ℝ) ^ 2 ≤ (∑ q ∈ S, ((edgesIn q).card : ℝ)) ^ 2 := hE_sq
    _ ≤ (S.card : ℝ) * ∑ q ∈ S, ((edgesIn q).card : ℝ) ^ 2 := hcs
    _ ≤ (S.card : ℝ) * ∑ q ∈ S, (q.A.card : ℝ) * (q.B.card : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum hrect_sq) (by positivity)
    _ ≤ (S.card : ℝ) * ((Fintype.card (KWAlice f) : ℝ) * (Fintype.card (KWBob f) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left hsum_rects (by positivity)
    _ = (S.card : ℝ) * (Fintype.card (KWAlice f) : ℝ) * (Fintype.card (KWBob f) : ℝ) := by ring

private theorem parityFn_append_step (m r : Nat) (x : Assignment (m + r)) :
    parityFn (m + r) x =
      xor (parityFn m (fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m r)⟩))
        (parityFn r (fun j => x ⟨m + j.1, by omega⟩)) := by
  induction r with
  | zero =>
      simp only [Nat.add_zero]
      have h0 : parityFn 0 (fun j : Fin 0 => x ⟨m + j.1, by omega⟩) = false := rfl
      rw [h0, Bool.xor_false]
      rfl
  | succ r ih =>
      dsimp only [parityFn] at ih ⊢
      have hsplit : ∀ {k : Nat} (g : Fin (k + 1) → Bool),
          (List.finRange (k + 1)).foldl (fun a i => xor a (g i)) false =
          xor ((List.finRange k).foldl (fun a i => xor a (g ⟨i.1, by omega⟩)) false)
            (g ⟨k, Nat.lt_succ_self k⟩) := by
        intro k g
        rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_map]
        rfl
      have hlhs := hsplit (k := m + r) (fun i => x ⟨i.1, i.isLt⟩)
      have hrhs := hsplit (k := r) (fun j => x ⟨m + j.1, by omega⟩)
      have hlhs' : (List.finRange (m + (r + 1))).foldl (fun a i => xor a (x i)) false =
          (List.finRange (m + r + 1)).foldl
            (fun a i => xor a (x ⟨i.1, i.isLt⟩)) false := rfl
      rw [hlhs', hlhs, hrhs]
      have ih_eq : (List.finRange (m + r)).foldl (fun a i => xor a (x ⟨i.1, by omega⟩)) false =
          xor ((List.finRange m).foldl
            (fun a i => xor a (x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (by omega)⟩)) false)
            ((List.finRange r).foldl (fun a j => xor a (x ⟨m + j.1, by omega⟩)) false) :=
        ih (fun i => x ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)
      rw [ih_eq, Bool.xor_assoc]

private theorem parityFn_eq_add {n m r : Nat} (h : n = m + r) (x : Assignment n) :
    parityFn n x =
      xor (parityFn m (fun i => x ⟨i.1, h ▸ Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m r)⟩))
        (parityFn r (fun j => x ⟨m + j.1, by omega⟩)) := by
  subst h
  exact parityFn_append_step m r x

private def leftHalfIdx (k : Nat) (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨i.1, by rw [Nat.pow_succ, Nat.mul_two]; exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩

private def rightHalfIdx (k : Nat) (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨2 ^ k + i.1, by rw [Nat.pow_succ, Nat.mul_two]; omega⟩

/-- Explicit divide-and-conquer `DeMorganFormula (2 ^ k)` computing `parityFn (2 ^ k)` with
leaf size at most `(2 ^ k) ^ 2`. -/
def parityFormulaPow2 : (k : Nat) → DeMorganFormula (2 ^ k)
  | 0 => .atom ⟨0, by decide⟩ true
  | k + 1 =>
      let prev := parityFormulaPow2 k
      let leftF := prev.substVars fun i => .atom (leftHalfIdx k i) true
      let rightF := prev.substVars fun i => .atom (rightHalfIdx k i) true
      .or (.and leftF rightF.negate) (.and leftF.negate rightF)

/-- Correctness of `parityFormulaPow2 k`: `(parityFormulaPow2 k).eval x = parityFn (2 ^ k) x`. -/
theorem parityFormulaPow2_eval :
    ∀ (k : Nat) (x : Assignment (2 ^ k)), (parityFormulaPow2 k).eval x = parityFn (2 ^ k) x
  | 0, x => by
      dsimp only [parityFormulaPow2, DeMorganFormula.eval, parityFn]
      have hfin : List.finRange (2 ^ 0) = [⟨0, by decide⟩] := rfl
      rw [hfin, List.foldl_cons, List.foldl_nil]
      cases h : x ⟨0, by decide⟩ <;> simp [h]
  | k + 1, x => by
      dsimp only [parityFormulaPow2, DeMorganFormula.eval]
      rw [DeMorganFormula.eval_negate, DeMorganFormula.eval_negate,
        DeMorganFormula.eval_substVars, DeMorganFormula.eval_substVars]
      have hleft_vars :
          (fun i : Fin (2 ^ k) => (DeMorganFormula.atom (leftHalfIdx k i) true).eval x) =
          fun i : Fin (2 ^ k) => x (leftHalfIdx k i) := by
        funext i
        dsimp only [DeMorganFormula.eval]
        cases x (leftHalfIdx k i) <;> rfl
      have hright_vars :
          (fun i : Fin (2 ^ k) => (DeMorganFormula.atom (rightHalfIdx k i) true).eval x) =
          fun i : Fin (2 ^ k) => x (rightHalfIdx k i) := by
        funext i
        dsimp only [DeMorganFormula.eval]
        cases x (rightHalfIdx k i) <;> rfl
      rw [hleft_vars, hright_vars, parityFormulaPow2_eval k, parityFormulaPow2_eval k]
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
      rw [parityFn_eq_add hpow x]
      have hl_arg :
          (fun i : Fin (2 ^ k) =>
            x ⟨i.1, hpow ▸ Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩) =
          fun i : Fin (2 ^ k) => x (leftHalfIdx k i) := rfl
      have hr_arg :
          (fun j : Fin (2 ^ k) => x ⟨2 ^ k + j.1, by omega⟩) =
          fun j : Fin (2 ^ k) => x (rightHalfIdx k j) := rfl
      rw [hl_arg, hr_arg]
      cases parityFn (2 ^ k) (fun i => x (leftHalfIdx k i)) <;>
        cases parityFn (2 ^ k) (fun j => x (rightHalfIdx k j)) <;> rfl

/-- Leaf-size upper bound `(parityFormulaPow2 k).leafSize ≤ (2 ^ k) ^ 2`. -/
theorem parityFormulaPow2_leafSize_le :
    ∀ k : Nat, (parityFormulaPow2 k).leafSize ≤ (2 ^ k) ^ 2
  | 0 => le_rfl
  | k + 1 => by
      dsimp only [parityFormulaPow2, DeMorganFormula.leafSize]
      rw [DeMorganFormula.leafSize_negate, DeMorganFormula.leafSize_negate]
      have hl := DeMorganFormula.leafSize_substVars_le
        (fun i : Fin (2 ^ k) => DeMorganFormula.atom (leftHalfIdx k i) true)
        1 le_rfl (fun _ => le_rfl) (parityFormulaPow2 k)
      have hr := DeMorganFormula.leafSize_substVars_le
        (fun i : Fin (2 ^ k) => DeMorganFormula.atom (rightHalfIdx k i) true)
        1 le_rfl (fun _ => le_rfl) (parityFormulaPow2 k)
      rw [Nat.mul_one] at hl hr
      have ih := parityFormulaPow2_leafSize_le k
      have hpow : (2 ^ (k + 1)) ^ 2 = 4 * (2 ^ k) ^ 2 := by
        rw [Nat.pow_succ]
        ring
      rw [hpow]
      omega

/-- Exact formula leaf-size complexity `minDeMorganLeafSize (parityFn (2 ^ k)) = (2 ^ k) ^ 2`. -/
theorem kkn_parity_minDeMorganLeafSize_pow2 (k : Nat) :
    minDeMorganLeafSize (parityFn (2 ^ k)) = (2 ^ k) ^ 2 := by
  have hlb := parity_leafSize_lb (2 ^ k)
  have hub := (KRWBlockCompositionCore.minDeMorganLeafSize_le_leafSize (parityFn (2 ^ k))
    (parityFormulaPow2_eval k)).trans (parityFormulaPow2_leafSize_le k)
  exact Nat.le_antisymm hub hlb

/-- **Quadratic Separation Between `L(Parity_n)` and `C_frac(KW_{Parity_n})`:**
For all `n ≥ 2`, `fracCover (kwCommRel (parityFn n)) = 2 * n` and
`coverNum (kwCommRel (parityFn n)) = 2 * n`, whereas Khrapchenko's theorem gives
`minDeMorganLeafSize (parityFn n) ≥ n ^ 2` (tight `(2 ^ k) ^ 2` at powers of `2`),
so `(fracCover (kwCommRel (parityFn n))) ^ 2 ≤ 4 * minDeMorganLeafSize (parityFn n)`. -/
theorem kkn_parity_quadratic_separation :
    (∀ n : Nat, (n : ℝ) ^ 2 ≤ (minDeMorganLeafSize (parityFn n) : ℝ)) ∧
    (∀ n : Nat, 2 ≤ n →
      fracCover (kwCommRel (parityFn n)) = 2 * (n : ℝ) ∧
      coverNum (kwCommRel (parityFn n)) = 2 * n ∧
      (fracCover (kwCommRel (parityFn n))) ^ 2 ≤ 4 * (minDeMorganLeafSize (parityFn n) : ℝ)) ∧
    (∀ k : Nat, 1 ≤ k →
      fracCover (kwCommRel (parityFn (2 ^ k))) = 2 * ((2 ^ k : Nat) : ℝ) ∧
      minDeMorganLeafSize (parityFn (2 ^ k)) = (2 ^ k) ^ 2) := by
  refine ⟨fun n => by exact_mod_cast parity_leafSize_lb n, ?_, ?_⟩
  · intro n hn
    obtain ⟨hfrac, hcov⟩ := kkn_parity_fracCover_eq hn
    refine ⟨hfrac, hcov, ?_⟩
    have hlb : (n : ℝ) ^ 2 ≤ (minDeMorganLeafSize (parityFn n) : ℝ) := by
      exact_mod_cast parity_leafSize_lb n
    rw [hfrac]
    nlinarith [hlb]
  · intro k hk
    have h2 : 2 ≤ 2 ^ k := by
      calc
        2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    exact ⟨(kkn_parity_fracCover_eq h2).1, kkn_parity_minDeMorganLeafSize_pow2 k⟩

end ParityAndKhrapchenko

/-! ## Section 3: Fooling Sets, Exact `EQ_n` / `DISJ_n` / `NEQ_n` Covers, & Tight Integrality Gap -/

section ExactBoundsAndGap

/-- **Fooling-Set LP Dual Lemma (`kkn_fooling_set_fracCover_lb`):**
Any finite set `F ⊆ X × Y` of domain pairs such that no monochromatic rectangle of `R` contains
two distinct elements of `F` gives `(F.card : ℝ) ≤ fracCover R` and `F.card ≤ coverNum R`. -/
theorem kkn_fooling_set_fracCover_lb {X Y O : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (R : CommRel X Y O) (F : Finset (X × Y))
    (hdom : ∀ p ∈ F, R.dom p.1 p.2)
    (hfool : ∀ q : Rect X Y, R.IsMonoRect q →
      ∀ p₁ ∈ F, ∀ p₂ ∈ F, p₁.1 ∈ q.A → p₁.2 ∈ q.B → p₂.1 ∈ q.A → p₂.2 ∈ q.B → p₁ = p₂) :
    (F.card : ℝ) ≤ fracCover R ∧ F.card ≤ coverNum R := by
  let μ : X → Y → ℝ := fun x y => if (x, y) ∈ F then 1 else 0
  have hμ0 : ∀ x y, 0 ≤ μ x y := fun x y => by dsimp only [μ]; split_ifs <;> positivity
  have hμrect : ∀ q : Rect X Y, R.IsMonoRect q →
      ∑ x ∈ q.A, ∑ y ∈ q.B, (if R.dom x y then μ x y else 0) ≤ 1 := by
    intro q hq
    let Fq : Finset (X × Y) := F.filter fun p => p.1 ∈ q.A ∧ p.2 ∈ q.B
    have hFq_le : Fq.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ => ?_
      obtain ⟨h1F, h1A, h1B⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨h2F, h2A, h2B⟩ := Finset.mem_filter.mp hp₂
      exact hfool q hq p₁ h1F p₂ h2F h1A h1B h2A h2B
    have hsum_eq :
        ∑ x ∈ q.A, ∑ y ∈ q.B, (if R.dom x y then μ x y else 0) = (Fq.card : ℝ) := by
      rw [← Finset.sum_product']
      have hterm :
          ∑ p ∈ q.A ×ˢ q.B, (if R.dom p.1 p.2 then μ p.1 p.2 else 0) =
          ∑ p ∈ q.A ×ˢ q.B, if p ∈ Fq then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpProd := Finset.mem_product.mp hp
        by_cases hpF : p ∈ F
        · have hpDom := hdom p hpF
          have hpFq : p ∈ Fq := Finset.mem_filter.mpr ⟨hpF, hpProd⟩
          simp [μ, hpDom, hpF, hpFq]
        · have hpFq : p ∉ Fq := fun h => hpF (Finset.mem_filter.mp h).1
          simp [μ, hpF, hpFq]
      have hinter : (q.A ×ˢ q.B) ∩ Fq = Fq :=
        Finset.inter_eq_right.mpr fun p hp => Finset.mem_product.mpr (Finset.mem_filter.mp hp).2
      rw [hterm, Finset.sum_ite_mem, hinter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_eq]
    exact_mod_cast hFq_le
  have hle_dual := le_fracCover_of_dual R μ hμ0 hμrect
  have hsum_F : (∑ p : X × Y, if R.dom p.1 p.2 then μ p.1 p.2 else 0) = (F.card : ℝ) := by
    have hterm :
        ∑ p : X × Y, (if R.dom p.1 p.2 then μ p.1 p.2 else 0) =
        ∑ p : X × Y, if p ∈ F then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hpF : p ∈ F
      · simp [μ, hpF, hdom p hpF]
      · simp [μ, hpF]
    rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_F] at hle_dual
  have hcov : F.card ≤ coverNum R := by
    have h := hle_dual.trans (fracCover_le_coverNum R)
    exact_mod_cast h
  exact ⟨hle_dual, hcov⟩

/-- `n`-bit Equality predicate `EQ_n`. -/
def eqBoolFn (n : Nat) (x y : Assignment n) : Bool :=
  decide (x = y)

/-- One-sided `1`-cover relation for `EQ_n`. -/
def eqOneCoverRel (n : Nat) : CommRel (Assignment n) (Assignment n) Unit :=
  oneCoverRel (eqBoolFn n)

/-- **Exact Fractional & Combinatorial Cover of `EQ_n` (`kkn_eq_fracCover_exact`):**
`fracCover (eqOneCoverRel n) = 2 ^ n`, `coverNum (eqOneCoverRel n) = 2 ^ n`, and for two-sided
`funcRel (eqBoolFn n)`, `2 ^ n ≤ fracCover ≤ coverNum ≤ 2 ^ n + 2 * n`. -/
theorem kkn_eq_fracCover_exact (n : Nat) :
    fracCover (eqOneCoverRel n) = (2 : ℝ) ^ n ∧
    coverNum (eqOneCoverRel n) = 2 ^ n ∧
    (2 : ℝ) ^ n ≤ fracCover (funcRel (eqBoolFn n)) ∧
    coverNum (funcRel (eqBoolFn n)) ≤ 2 ^ n + 2 * n := by
  let F : Finset (Assignment n × Assignment n) :=
    (Finset.univ : Finset (Assignment n)).image fun x => (x, x)
  have hFcard : F.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ (fun x₁ x₂ h => (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hFdom1 : ∀ p ∈ F, (eqOneCoverRel n).dom p.1 p.2 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
    simp [eqOneCoverRel, oneCoverRel, eqBoolFn]
  have hFfool1 : ∀ q : Rect (Assignment n) (Assignment n), (eqOneCoverRel n).IsMonoRect q →
      ∀ p₁ ∈ F, ∀ p₂ ∈ F, p₁.1 ∈ q.A → p₁.2 ∈ q.B → p₂.1 ∈ q.A → p₂.2 ∈ q.B → p₁ = p₂ := by
    intro q hq p₁ hp₁ p₂ hp₂ hp1A _ _ hp2B
    rcases Finset.mem_image.mp hp₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨x₂, _, rfl⟩
    have h12 : eqBoolFn n x₁ x₂ = true :=
      (oneCoverRel_isMonoRect_iff (eqBoolFn n) q).mp hq x₁ hp1A x₂ hp2B
    have hx : x₁ = x₂ := decide_eq_true_eq.mp h12
    subst hx
    rfl
  have hlb1 := kkn_fooling_set_fracCover_lb (eqOneCoverRel n) F hFdom1 hFfool1
  rw [hFcard] at hlb1
  let S₁ : Finset (Rect (Assignment n) (Assignment n)) :=
    (Finset.univ : Finset (Assignment n)).image fun x => ⟨{x}, {x}⟩
  have hS₁mono : ∀ q ∈ S₁, (eqOneCoverRel n).IsMonoRect q := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨x, _, rfl⟩
    dsimp only [eqOneCoverRel]
    rw [oneCoverRel_isMonoRect_iff]
    intro a ha b hb
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
    exact decide_eq_true_eq.mpr rfl
  have hS₁cov : ∀ x y, (eqOneCoverRel n).dom x y → ∃ q ∈ S₁, x ∈ q.A ∧ y ∈ q.B := by
    intro x y hxy
    have hx : x = y := decide_eq_true_eq.mp hxy
    subst hx
    exact ⟨⟨{x}, {x}⟩, Finset.mem_image_of_mem _ (Finset.mem_univ x),
      Finset.mem_singleton_self x, Finset.mem_singleton_self x⟩
  have hS₁card : S₁.card ≤ 2 ^ n := by
    calc
      S₁.card ≤ (Finset.univ : Finset (Assignment n)).card := Finset.card_image_le
      _ = 2 ^ n := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hcov_ub1 : coverNum (eqOneCoverRel n) ≤ 2 ^ n :=
    (coverNum_le_of_finset (eqOneCoverRel n) S₁ hS₁mono hS₁cov).trans hS₁card
  have hfrac_ub1 : fracCover (eqOneCoverRel n) ≤ (2 : ℝ) ^ n := by
    have h1 := fracCover_le_coverNum (eqOneCoverRel n)
    have h2 : (coverNum (eqOneCoverRel n) : ℝ) ≤ ((2 ^ n : Nat) : ℝ) := by exact_mod_cast hcov_ub1
    simpa using h1.trans h2
  have hFdom2 : ∀ p ∈ F, (funcRel (eqBoolFn n)).dom p.1 p.2 := fun _ _ => trivial
  have hFfool2 : ∀ q : Rect (Assignment n) (Assignment n), (funcRel (eqBoolFn n)).IsMonoRect q →
      ∀ p₁ ∈ F, ∀ p₂ ∈ F, p₁.1 ∈ q.A → p₁.2 ∈ q.B → p₂.1 ∈ q.A → p₂.2 ∈ q.B → p₁ = p₂ := by
    rintro q ⟨o, ho⟩ p₁ hp₁ p₂ hp₂ hp1A hp1B _ hp2B
    rcases Finset.mem_image.mp hp₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨x₂, _, rfl⟩
    have ho1 : eqBoolFn n x₁ x₁ = o := ho x₁ hp1A x₁ hp1B
    have hoTrue : o = true := by
      have : eqBoolFn n x₁ x₁ = true := decide_eq_true_eq.mpr rfl
      exact ho1.symm.trans this
    have h12 : eqBoolFn n x₁ x₂ = true := (ho x₁ hp1A x₂ hp2B).trans hoTrue
    have hx : x₁ = x₂ := decide_eq_true_eq.mp h12
    subst hx
    rfl
  have hlb2 := kkn_fooling_set_fracCover_lb (funcRel (eqBoolFn n)) F hFdom2 hFfool2
  rw [hFcard] at hlb2
  let S₀ : Finset (Rect (Assignment n) (Assignment n)) :=
    (Finset.univ : Finset (Fin n × Bool)).image fun p =>
      ⟨Finset.univ.filter (fun x => x p.1 = p.2), Finset.univ.filter (fun y => y p.1 = !p.2)⟩
  let S₂ := S₁ ∪ S₀
  have hS₂mono : ∀ q ∈ S₂, (funcRel (eqBoolFn n)).IsMonoRect q := by
    intro q hq
    rcases Finset.mem_union.mp hq with h1 | h0
    · rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩
      refine ⟨true, fun a ha b hb => ?_⟩
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
      exact decide_eq_true_eq.mpr rfl
    · rcases Finset.mem_image.mp h0 with ⟨⟨i, b⟩, _, rfl⟩
      refine ⟨false, fun x hx y hy => ?_⟩
      have hxb : x i = b := (Finset.mem_filter.mp hx).2
      have hyb : y i = !b := (Finset.mem_filter.mp hy).2
      have hne : x ≠ y := by
        intro hxy
        rw [← hxy, hxb] at hyb
        cases b <;> cases hyb
      simp [funcRel, CommRel.ofTotal, eqBoolFn, hne]
  have hS₂cov : ∀ x y, (funcRel (eqBoolFn n)).dom x y → ∃ q ∈ S₂, x ∈ q.A ∧ y ∈ q.B := by
    intro x y _
    by_cases hxy : x = y
    · subst hxy
      exact ⟨⟨{x}, {x}⟩, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)),
        Finset.mem_singleton_self x, Finset.mem_singleton_self x⟩
    · have hex : ∃ i : Fin n, x i ≠ y i := by
        by_contra h
        push Not at h
        exact hxy (funext h)
      obtain ⟨i, hi⟩ := hex
      refine ⟨⟨Finset.univ.filter (fun u => u i = x i),
          Finset.univ.filter (fun v => v i = !(x i))⟩,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, x i))), ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        cases hx : x i <;> cases hy : y i
        · exfalso; exact hi (hx.trans hy.symm)
        · rfl
        · rfl
        · exfalso; exact hi (hx.trans hy.symm)
  have hS₀card : S₀.card ≤ 2 * n := by
    calc
      S₀.card ≤ (Finset.univ : Finset (Fin n × Bool)).card := Finset.card_image_le
      _ = 2 * n := by simp [Fintype.card_prod, Nat.mul_comm]
  have hcov_ub2 : coverNum (funcRel (eqBoolFn n)) ≤ 2 ^ n + 2 * n := by
    calc
      coverNum (funcRel (eqBoolFn n)) ≤ S₂.card :=
        coverNum_le_of_finset (funcRel (eqBoolFn n)) S₂ hS₂mono hS₂cov
      _ ≤ S₁.card + S₀.card := Finset.card_union_le _ _
      _ ≤ 2 ^ n + 2 * n := Nat.add_le_add hS₁card hS₀card
  refine ⟨le_antisymm hfrac_ub1 (by simpa using hlb1.1),
    Nat.le_antisymm hcov_ub1 hlb1.2, by simpa using hlb2.1, hcov_ub2⟩

/-- `n`-bit Set-Disjointness predicate `DISJ_n`: `true` iff `∀ i, (x_i && y_i) = false`. -/
def disjBoolFn (n : Nat) (x y : Assignment n) : Bool :=
  decide (∀ i : Fin n, (x i && y i) = false)

/-- One-sided `1`-cover relation for `DISJ_n`. -/
def disjOneCoverRel (n : Nat) : CommRel (Assignment n) (Assignment n) Unit :=
  oneCoverRel (disjBoolFn n)

/-- **Exact Fractional & Combinatorial Cover of `DISJ_n` (`kkn_disj_fracCover_exact`):**
`fracCover (disjOneCoverRel n) = 2 ^ n`, `coverNum (disjOneCoverRel n) = 2 ^ n`, and for two-sided
`funcRel (disjBoolFn n)`, `2 ^ n ≤ fracCover ≤ coverNum ≤ 2 ^ n + n`. -/
theorem kkn_disj_fracCover_exact (n : Nat) :
    fracCover (disjOneCoverRel n) = (2 : ℝ) ^ n ∧
    coverNum (disjOneCoverRel n) = 2 ^ n ∧
    (2 : ℝ) ^ n ≤ fracCover (funcRel (disjBoolFn n)) ∧
    coverNum (funcRel (disjBoolFn n)) ≤ 2 ^ n + n := by
  let F : Finset (Assignment n × Assignment n) :=
    (Finset.univ : Finset (Assignment n)).image fun x => (x, fun i => !x i)
  have hFcard : F.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ (fun x₁ x₂ h => (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hFdom1 : ∀ p ∈ F, (disjOneCoverRel n).dom p.1 p.2 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
    refine decide_eq_true_eq.mpr fun i => ?_
    dsimp only
    cases x i <;> rfl
  have hFfool_aux : ∀ {x₁ x₂ : Assignment n},
      disjBoolFn n x₁ (fun i => !x₂ i) = true →
      disjBoolFn n x₂ (fun i => !x₁ i) = true → x₁ = x₂ := by
    intro x₁ x₂ h12 h21
    funext i
    have hi12 := decide_eq_true_eq.mp h12 i
    have hi21 := decide_eq_true_eq.mp h21 i
    dsimp only at hi12 hi21
    cases h1 : x₁ i <;> cases h2 : x₂ i
    · rfl
    · rw [h1, h2] at hi21; cases hi21
    · rw [h1, h2] at hi12; cases hi12
    · rfl
  have hFfool1 : ∀ q : Rect (Assignment n) (Assignment n), (disjOneCoverRel n).IsMonoRect q →
      ∀ p₁ ∈ F, ∀ p₂ ∈ F, p₁.1 ∈ q.A → p₁.2 ∈ q.B → p₂.1 ∈ q.A → p₂.2 ∈ q.B → p₁ = p₂ := by
    intro q hq p₁ hp₁ p₂ hp₂ hp1A hp1B hp2A hp2B
    rcases Finset.mem_image.mp hp₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨x₂, _, rfl⟩
    have hm := (oneCoverRel_isMonoRect_iff (disjBoolFn n) q).mp hq
    have hx := hFfool_aux (hm x₁ hp1A _ hp2B) (hm x₂ hp2A _ hp1B)
    subst hx
    rfl
  have hlb1 := kkn_fooling_set_fracCover_lb (disjOneCoverRel n) F hFdom1 hFfool1
  rw [hFcard] at hlb1
  let rectOf : Assignment n → Rect (Assignment n) (Assignment n) := fun s =>
    ⟨Finset.univ.filter (fun u => ∀ i : Fin n, u i = true → s i = true),
     Finset.univ.filter (fun v => ∀ i : Fin n, v i = true → s i = false)⟩
  let S₁ : Finset (Rect (Assignment n) (Assignment n)) :=
    (Finset.univ : Finset (Assignment n)).image rectOf
  have hS₁mono : ∀ q ∈ S₁, (disjOneCoverRel n).IsMonoRect q := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨s, _, rfl⟩
    dsimp only [disjOneCoverRel]
    rw [oneCoverRel_isMonoRect_iff]
    intro u hu v hv
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    refine decide_eq_true_eq.mpr fun i => ?_
    cases hui : u i <;> cases hvi : v i
    · rfl
    · rfl
    · rfl
    · have hs1 := hu' i hui
      have hs0 := hv' i hvi
      rw [hs1] at hs0
      cases hs0
  have hS₁cov : ∀ u v, (disjOneCoverRel n).dom u v → ∃ q ∈ S₁, u ∈ q.A ∧ v ∈ q.B := by
    intro u v huv
    have huv' := decide_eq_true_eq.mp huv
    refine ⟨rectOf u, Finset.mem_image_of_mem _ (Finset.mem_univ u), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ h => h⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hvi => ?_⟩
      have hi := huv' i
      cases hui : u i
      · rfl
      · rw [hui, hvi] at hi; cases hi
  have hS₁card : S₁.card ≤ 2 ^ n := by
    calc
      S₁.card ≤ (Finset.univ : Finset (Assignment n)).card := Finset.card_image_le
      _ = 2 ^ n := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hcov_ub1 : coverNum (disjOneCoverRel n) ≤ 2 ^ n :=
    (coverNum_le_of_finset (disjOneCoverRel n) S₁ hS₁mono hS₁cov).trans hS₁card
  have hfrac_ub1 : fracCover (disjOneCoverRel n) ≤ (2 : ℝ) ^ n := by
    have h1 := fracCover_le_coverNum (disjOneCoverRel n)
    have h2 : (coverNum (disjOneCoverRel n) : ℝ) ≤ ((2 ^ n : Nat) : ℝ) := by exact_mod_cast hcov_ub1
    simpa using h1.trans h2
  have hFdom2 : ∀ p ∈ F, (funcRel (disjBoolFn n)).dom p.1 p.2 := fun _ _ => trivial
  have hFfool2 : ∀ q : Rect (Assignment n) (Assignment n), (funcRel (disjBoolFn n)).IsMonoRect q →
      ∀ p₁ ∈ F, ∀ p₂ ∈ F, p₁.1 ∈ q.A → p₁.2 ∈ q.B → p₂.1 ∈ q.A → p₂.2 ∈ q.B → p₁ = p₂ := by
    rintro q ⟨o, ho⟩ p₁ hp₁ p₂ hp₂ hp1A hp1B hp2A hp2B
    rcases Finset.mem_image.mp hp₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨x₂, _, rfl⟩
    have hoTrue : o = true := by
      have ho1 := ho x₁ hp1A (fun i => !x₁ i) hp1B
      have ht : disjBoolFn n x₁ (fun i => !x₁ i) = true := by
        refine decide_eq_true_eq.mpr fun i => ?_
        dsimp only
        cases x₁ i <;> rfl
      exact ho1.symm.trans ht
    have h12 : disjBoolFn n x₁ (fun i => !x₂ i) = true := (ho x₁ hp1A _ hp2B).trans hoTrue
    have h21 : disjBoolFn n x₂ (fun i => !x₁ i) = true := (ho x₂ hp2A _ hp1B).trans hoTrue
    have hx := hFfool_aux h12 h21
    subst hx
    rfl
  have hlb2 := kkn_fooling_set_fracCover_lb (funcRel (disjBoolFn n)) F hFdom2 hFfool2
  rw [hFcard] at hlb2
  let S₀ : Finset (Rect (Assignment n) (Assignment n)) :=
    (Finset.univ : Finset (Fin n)).image fun i =>
      ⟨Finset.univ.filter (fun u => u i = true), Finset.univ.filter (fun v => v i = true)⟩
  let S₂ := S₁ ∪ S₀
  have hS₂mono : ∀ q ∈ S₂, (funcRel (disjBoolFn n)).IsMonoRect q := by
    intro q hq
    rcases Finset.mem_union.mp hq with h1 | h0
    · obtain ⟨_, hmono1⟩ := hS₁mono q h1
      exact ⟨true, fun u hu v hv => hmono1 u hu v hv⟩
    · rcases Finset.mem_image.mp h0 with ⟨i, _, rfl⟩
      refine ⟨false, fun u hu v hv => ?_⟩
      have hui := (Finset.mem_filter.mp hu).2
      have hvi := (Finset.mem_filter.mp hv).2
      have hfalse : disjBoolFn n u v = false := by
        refine decide_eq_false_iff_not.mpr fun h => ?_
        have hi := h i
        rw [hui, hvi] at hi
        cases hi
      exact hfalse
  have hS₂cov : ∀ u v, (funcRel (disjBoolFn n)).dom u v → ∃ q ∈ S₂, u ∈ q.A ∧ v ∈ q.B := by
    intro u v _
    by_cases huv : disjBoolFn n u v = true
    · obtain ⟨q, hq, huq, hvq⟩ := hS₁cov u v huv
      exact ⟨q, Finset.mem_union_left _ hq, huq, hvq⟩
    · have hex : ∃ i : Fin n, u i = true ∧ v i = true := by
        have hnot : ¬ ∀ i : Fin n, (u i && v i) = false := by
          intro h
          exact huv (decide_eq_true_eq.mpr h)
        push Not at hnot
        obtain ⟨i, hi⟩ := hnot
        refine ⟨i, ?_⟩
        cases hui : u i <;> cases hvi : v i
        · exfalso; rw [hui, hvi] at hi; exact hi rfl
        · exfalso; rw [hui, hvi] at hi; exact hi rfl
        · exfalso; rw [hui, hvi] at hi; exact hi rfl
        · exact ⟨rfl, rfl⟩
      obtain ⟨i, hui, hvi⟩ := hex
      exact ⟨⟨Finset.univ.filter (fun x => x i = true),
          Finset.univ.filter (fun y => y i = true)⟩,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hui⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩⟩
  have hS₀card : S₀.card ≤ n :=
    (Finset.card_image_le).trans (by rw [Finset.card_univ, Fintype.card_fin])
  have hcov_ub2 : coverNum (funcRel (disjBoolFn n)) ≤ 2 ^ n + n := by
    calc
      coverNum (funcRel (disjBoolFn n)) ≤ S₂.card :=
        coverNum_le_of_finset (funcRel (disjBoolFn n)) S₂ hS₂mono hS₂cov
      _ ≤ S₁.card + S₀.card := Finset.card_union_le _ _
      _ ≤ 2 ^ n + n := Nat.add_le_add hS₁card hS₀card
  refine ⟨le_antisymm hfrac_ub1 (by simpa using hlb1.1),
    Nat.le_antisymm hcov_ub1 hlb1.2, by simpa using hlb2.1, hcov_ub2⟩

/-- `n`-bit Non-Equality predicate `NEQ_n`. -/
def neqBoolFn (n : Nat) (x y : Assignment n) : Bool :=
  decide (x ≠ y)

/-- One-sided `1`-cover relation for `NEQ_n`. -/
def neqOneCoverRel (n : Nat) : CommRel (Assignment n) (Assignment n) Unit :=
  oneCoverRel (neqBoolFn n)

/-- Combinatorial cover and single-shot nondeterministic communication bounds for `NEQ_n`:
`n ≤ coverNum (neqOneCoverRel n) ≤ 2 * n`, giving `Θ(log n)` bits. -/
theorem kkn_neq_coverNum_bounds (n : Nat) :
    n ≤ coverNum (neqOneCoverRel n) ∧
    coverNum (neqOneCoverRel n) ≤ 2 * n ∧
    Nat.clog 2 n ≤ nondetCommBits (neqOneCoverRel n) ∧
    nondetCommBits (neqOneCoverRel n) ≤ Nat.clog 2 (2 * n) := by
  let Slit : Finset (Rect (Assignment n) (Assignment n)) :=
    (Finset.univ : Finset (Fin n × Bool)).image fun p =>
      ⟨Finset.univ.filter (fun x => x p.1 = p.2), Finset.univ.filter (fun y => y p.1 = !p.2)⟩
  have hmono : ∀ q ∈ Slit, (neqOneCoverRel n).IsMonoRect q := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨i, b⟩, _, rfl⟩
    dsimp only [neqOneCoverRel]
    rw [oneCoverRel_isMonoRect_iff]
    intro x hx y hy
    have hxb : x i = b := (Finset.mem_filter.mp hx).2
    have hyb : y i = !b := (Finset.mem_filter.mp hy).2
    refine decide_eq_true_eq.mpr ?_
    intro hxy
    rw [← hxy, hxb] at hyb
    cases b <;> cases hyb
  have hcov : ∀ x y, (neqOneCoverRel n).dom x y → ∃ q ∈ Slit, x ∈ q.A ∧ y ∈ q.B := by
    intro x y hxy
    have hne : x ≠ y := decide_eq_true_eq.mp hxy
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hne (funext h)
    obtain ⟨i, hi⟩ := hex
    refine ⟨⟨Finset.univ.filter (fun u => u i = x i),
        Finset.univ.filter (fun v => v i = !(x i))⟩,
      Finset.mem_image_of_mem _ (Finset.mem_univ (i, x i)), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      cases hx : x i <;> cases hy : y i
      · exfalso; exact hi (hx.trans hy.symm)
      · rfl
      · rfl
      · exfalso; exact hi (hx.trans hy.symm)
  have hub : coverNum (neqOneCoverRel n) ≤ 2 * n := by
    calc
      coverNum (neqOneCoverRel n) ≤ Slit.card :=
        coverNum_le_of_finset (neqOneCoverRel n) Slit hmono hcov
      _ ≤ (Finset.univ : Finset (Fin n × Bool)).card := Finset.card_image_le
      _ = 2 * n := by simp [Fintype.card_prod, Nat.mul_comm]
  have hlb : n ≤ coverNum (neqOneCoverRel n) := by
    obtain ⟨S, hScov, hScard⟩ :=
      coverNumLP_achievable (commRel_domPair_covered (neqOneCoverRel n))
    let sig : Assignment n → ↥S → Bool := fun x q => decide (x ∈ q.1.1.A)
    have hinj : Function.Injective sig := by
      intro x y hxy
      by_contra hne
      have hdom : (neqOneCoverRel n).dom x y := decide_eq_true_eq.mpr hne
      obtain ⟨q, hqS, hqx, hqy⟩ := hScov ⟨(x, y), hdom⟩
      have hdisj := (oneCoverRel_isMonoRect_iff (neqBoolFn n) q.1).mp q.2
      have hy_not_A : y ∉ q.1.A := by
        intro hyA
        have heq := decide_eq_true_eq.mp (hdisj y hyA y hqy)
        exact heq rfl
      have hbit := congrFun hxy ⟨q, hqS⟩
      dsimp only [sig] at hbit
      rw [decide_eq_true hqx, decide_eq_false hy_not_A] at hbit
      cases hbit
    have hpow : 2 ^ n ≤ 2 ^ S.card := by
      calc
        2 ^ n = Fintype.card (Assignment n) := by
            rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        _ ≤ Fintype.card (↥S → Bool) := Fintype.card_le_of_injective sig hinj
        _ = 2 ^ S.card := by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    have hn_le_S : n ≤ S.card := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
    exact le_trans hn_le_S hScard.le
  refine ⟨hlb, hub, Nat.clog_mono_right 2 hlb, Nat.clog_mono_right 2 hub⟩

private def swapPairEquiv {α : Type*} [DecidableEq α] {x₀ y₀ x₁ y₁ : α}
    (_h0 : x₀ ≠ y₀) (_h1 : x₁ ≠ y₁) : α ≃ α :=
  (Equiv.swap x₀ x₁).trans (Equiv.swap (Equiv.swap x₀ x₁ y₀) y₁)

private theorem swapPairEquiv_fst {α : Type*} [DecidableEq α] {x₀ y₀ x₁ y₁ : α}
    (h0 : x₀ ≠ y₀) (h1 : x₁ ≠ y₁) : swapPairEquiv h0 h1 x₀ = x₁ := by
  dsimp only [swapPairEquiv, Equiv.trans_apply]
  rw [Equiv.swap_apply_left]
  have hne1 : x₁ ≠ Equiv.swap x₀ x₁ y₀ := by
    intro heq
    have heq' : Equiv.swap x₀ x₁ x₀ = Equiv.swap x₀ x₁ y₀ :=
      (Equiv.swap_apply_left x₀ x₁).trans heq
    exact h0 ((Equiv.swap x₀ x₁).injective heq')
  exact Equiv.swap_apply_of_ne_of_ne hne1 h1

private theorem swapPairEquiv_snd {α : Type*} [DecidableEq α] {x₀ y₀ x₁ y₁ : α}
    (h0 : x₀ ≠ y₀) (h1 : x₁ ≠ y₁) : swapPairEquiv h0 h1 y₀ = y₁ := by
  dsimp only [swapPairEquiv, Equiv.trans_apply]
  exact Equiv.swap_apply_left _ _

/-- **Exact Fractional Cover of `NEQ_n` (`kkn_neq_fracCover_exact`):**
For every `n ≥ 1`, `fracCover (neqOneCoverRel n) = 4 * (1 - (2 : ℝ)⁻¹ ^ n) < 4`, via the
uniform distinct-pair dual `4 / 2^(2n)` and uniform weights over all balanced `2^(n-1)`-cuts. -/
theorem kkn_neq_fracCover_exact {n : Nat} (hn : 1 ≤ n) :
    fracCover (neqOneCoverRel n) = 4 * (1 - (2 : ℝ)⁻¹ ^ n) ∧
    fracCover (neqOneCoverRel n) < 4 := by
  let N : Nat := 2 ^ n
  let M : Nat := 2 ^ (n - 1)
  have hN_eq : N = 2 * M := by
    have hsub : n = (n - 1) + 1 := by omega
    conv_lhs => dsimp only [N]; rw [hsub, pow_succ']
  have hM_pos : 0 < M := Nat.pow_pos (by decide)
  have hN_ge2 : 2 ≤ N := by omega
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNm1_pos : (0 : ℝ) < ((N - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hcard_ass : Fintype.card (Assignment n) = N := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  let distinctPairs : Finset (Assignment n × Assignment n) :=
    Finset.univ.filter fun p => p.1 ≠ p.2
  have hdistinct_card : distinctPairs.card = N * (N - 1) := by
    let diag : Finset (Assignment n × Assignment n) :=
      (Finset.univ : Finset (Assignment n)).image fun x => (x, x)
    have hdisj : Disjoint distinctPairs diag := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp2 with ⟨x, _, rfl⟩
      exact (Finset.mem_filter.mp hp1).2 rfl
    have hunion : distinctPairs ∪ diag = Finset.univ := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        iff_true, distinctPairs, diag]
      by_cases h : p.1 = p.2
      · right; exact ⟨p.1, Prod.ext rfl h⟩
      · left; exact h
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_prod, hcard_ass] at hsum
    have hdiag_card : diag.card = N := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_univ, hcard_ass]
    rw [hdiag_card] at hsum
    calc
      distinctPairs.card = N * N - N := by omega
      _ = N * (N - 1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  let μ : Assignment n → Assignment n → ℝ :=
    fun x y => if x ≠ y then (4 : ℝ) / ((N : ℝ) ^ 2) else 0
  have hμ0 : ∀ x y, 0 ≤ μ x y := fun x y => by dsimp only [μ]; split_ifs <;> positivity
  have hμrect : ∀ q : Rect (Assignment n) (Assignment n), (neqOneCoverRel n).IsMonoRect q →
      ∑ x ∈ q.A, ∑ y ∈ q.B,
        (if (neqOneCoverRel n).dom x y then μ x y else 0) ≤ 1 := by
    intro q hq
    have hdisj : Disjoint q.A q.B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      have hne := decide_eq_true_eq.mp ((oneCoverRel_isMonoRect_iff (neqBoolFn n) q).mp hq x hxA x hxB)
      exact hne rfl
    have hAB_le : q.A.card + q.B.card ≤ N := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hcard_ass, ← Finset.card_univ]
      exact Finset.card_le_card (Finset.subset_univ _)
    have h4AB : 4 * (q.A.card : ℝ) * (q.B.card : ℝ) ≤ (N : ℝ) ^ 2 := by
      have hsum : (q.A.card : ℝ) + (q.B.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hAB_le
      have hsq : ((q.A.card : ℝ) + (q.B.card : ℝ)) ^ 2 ≤ (N : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsum 2
      linarith [sq_nonneg ((q.A.card : ℝ) - (q.B.card : ℝ)), hsq]
    have hterm :
        ∑ x ∈ q.A, ∑ y ∈ q.B, (if (neqOneCoverRel n).dom x y then μ x y else 0) =
        (q.A.card : ℝ) * (q.B.card : ℝ) * ((4 : ℝ) / ((N : ℝ) ^ 2)) := by
      have hinner : ∀ x ∈ q.A,
          ∑ y ∈ q.B, (if (neqOneCoverRel n).dom x y then μ x y else 0) =
          (q.B.card : ℝ) * ((4 : ℝ) / ((N : ℝ) ^ 2)) := by
        intro x hx
        have h1 : ∑ y ∈ q.B, (if (neqOneCoverRel n).dom x y then μ x y else 0) =
            ∑ _y ∈ q.B, ((4 : ℝ) / ((N : ℝ) ^ 2)) := by
          refine Finset.sum_congr rfl fun y hy => ?_
          have hne : x ≠ y := fun h => (Finset.disjoint_left.mp hdisj hx) (h ▸ hy)
          have hdom : (neqOneCoverRel n).dom x y := decide_eq_true_eq.mpr hne
          simp [μ, hdom, hne]
        rw [h1, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hterm]
    have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    rw [mul_div_assoc', div_le_one hN2_pos]
    linarith [h4AB]
  have hlb := le_fracCover_of_dual (neqOneCoverRel n) μ hμ0 hμrect
  have hsum_dual :
      (∑ p : Assignment n × Assignment n,
        if (neqOneCoverRel n).dom p.1 p.2 then μ p.1 p.2 else 0) =
      4 * (1 - (2 : ℝ)⁻¹ ^ n) := by
    have h1 :
        (∑ p : Assignment n × Assignment n,
          if (neqOneCoverRel n).dom p.1 p.2 then μ p.1 p.2 else 0) =
        ∑ p ∈ distinctPairs, ((4 : ℝ) / ((N : ℝ) ^ 2)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun p hp => ?_
      · ext p
        simp [distinctPairs, neqOneCoverRel, oneCoverRel, neqBoolFn]
      · have hne := (Finset.mem_filter.mp hp).2
        have hdom : (neqOneCoverRel n).dom p.1 p.2 := decide_eq_true_eq.mpr hne
        simp [μ, hdom, hne]
    rw [h1, Finset.sum_const, nsmul_eq_mul, hdistinct_card]
    have hNm1 : ((N - 1 : Nat) : ℝ) = (N : ℝ) - 1 := by
      have hsub : (N - 1) + 1 = N := Nat.sub_add_cancel (by omega : 1 ≤ N)
      have hsubR : ((N - 1 : Nat) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hsub
      linarith
    have hNcast : (N : ℝ) = (2 : ℝ) ^ n := by dsimp only [N]; push_cast; rfl
    rw [Nat.cast_mul, hNm1, hNcast]
    have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [inv_pow]
    field_simp [h2ne]
  rw [hsum_dual] at hlb
  let cuts : Finset (Finset (Assignment n)) :=
    (Finset.univ : Finset (Assignment n)).powersetCard M
  have hcuts_card_pos : 0 < cuts.card := by
    rw [Finset.card_powersetCard, Finset.card_univ, hcard_ass]
    exact Nat.choose_pos (by omega : M ≤ N)
  have hcuts_card_real_pos : (0 : ℝ) < (cuts.card : ℝ) := by exact_mod_cast hcuts_card_pos
  let countPair : Assignment n → Assignment n → Nat := fun x y =>
    (cuts.filter fun A => x ∈ A ∧ y ∉ A).card
  have hcount_invar : ∀ {x₀ y₀ x₁ y₁ : Assignment n},
      x₀ ≠ y₀ → x₁ ≠ y₁ → countPair x₀ y₀ = countPair x₁ y₁ := by
    intro x₀ y₀ x₁ y₁ h0 h1
    let e := swapPairEquiv h0 h1
    refine Finset.card_bij (fun A _ => A.map e.toEmbedding) ?_ ?_ ?_
    · intro A hA
      obtain ⟨hAcuts, hx0, hy0⟩ := Finset.mem_filter.mp hA
      obtain ⟨_, hAcard⟩ := Finset.mem_powersetCard.mp hAcuts
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_, ?_⟩
      · rw [Finset.card_map, hAcard]
      · exact Finset.mem_map.mpr ⟨x₀, hx0, swapPairEquiv_fst h0 h1⟩
      · intro hy1
        rcases Finset.mem_map.mp hy1 with ⟨z, hzA, hzy1⟩
        have hzeq : z = y₀ := e.injective (hzy1.trans (swapPairEquiv_snd h0 h1).symm)
        exact hy0 (hzeq ▸ hzA)
    · intro A₁ _ A₂ _ heq
      ext z
      constructor
      · intro hz
        have hmem : e z ∈ A₂.map e.toEmbedding := by
          rw [← heq]
          exact Finset.mem_map_of_mem e.toEmbedding hz
        rcases Finset.mem_map.mp hmem with ⟨w, hw, hwz⟩
        exact (e.injective hwz) ▸ hw
      · intro hz
        have hmem : e z ∈ A₁.map e.toEmbedding := by
          rw [heq]
          exact Finset.mem_map_of_mem e.toEmbedding hz
        rcases Finset.mem_map.mp hmem with ⟨w, hw, hwz⟩
        exact (e.injective hwz) ▸ hw
    · intro B hB
      obtain ⟨hBcuts, hx1, hy1⟩ := Finset.mem_filter.mp hB
      obtain ⟨_, hBcard⟩ := Finset.mem_powersetCard.mp hBcuts
      let A := B.map e.symm.toEmbedding
      refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_, ?_⟩, ?_⟩
      · rw [Finset.card_map, hBcard]
      · exact Finset.mem_map.mpr ⟨x₁, hx1, e.symm_apply_eq.mpr (swapPairEquiv_fst h0 h1).symm⟩
      · intro hy0
        rcases Finset.mem_map.mp hy0 with ⟨z, hzB, hzy0⟩
        have hz1 : z = y₁ := by
          have hzeq : z = e y₀ := e.symm_apply_eq.mp hzy0
          exact hzeq.trans (swapPairEquiv_snd h0 h1)
        exact hy1 (hz1 ▸ hzB)
      · ext z
        simp [A]
  have hdouble : ∀ x y, x ≠ y → N * (N - 1) * countPair x y = cuts.card * (M * M) := by
    intro x₀ y₀ h0
    let ind : Assignment n × Assignment n → Finset (Assignment n) → Nat :=
      fun p A => if p.1 ∈ A ∧ p.2 ∉ A then 1 else 0
    have hlhs :
        (∑ p ∈ distinctPairs, ∑ A ∈ cuts, ind p A) = N * (N - 1) * countPair x₀ y₀ := by
      have hterm : ∀ p ∈ distinctPairs, ∑ A ∈ cuts, ind p A = countPair x₀ y₀ := by
        intro p hp
        have hpne := (Finset.mem_filter.mp hp).2
        have heq1 : (∑ A ∈ cuts, ind p A) = countPair p.1 p.2 := by
          dsimp only [countPair, ind]
          rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
        rw [heq1, hcount_invar hpne h0]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hdistinct_card]
    have hrhs :
        (∑ A ∈ cuts, ∑ p ∈ distinctPairs, ind p A) = cuts.card * (M * M) := by
      have hterm : ∀ A ∈ cuts, ∑ p ∈ distinctPairs, ind p A = M * M := by
        intro A hA
        have hAcard : A.card = M := (Finset.mem_powersetCard.mp hA).2
        let B := Finset.univ \ A
        have hBcard : B.card = M := by
          have hsub : A ⊆ Finset.univ := Finset.subset_univ A
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, hcard_ass, hAcard]
          omega
        have hset : distinctPairs.filter (fun p => p.1 ∈ A ∧ p.2 ∉ A) = A ×ˢ B := by
          ext ⟨u, v⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
            Finset.mem_sdiff, distinctPairs, B]
          constructor
          · rintro ⟨_, huA, hvA⟩
            exact ⟨huA, hvA⟩
          · rintro ⟨huA, hvA⟩
            exact ⟨fun h => hvA (h ▸ huA), huA, hvA⟩
        have hsum_A : ∑ p ∈ distinctPairs, ind p A =
            (distinctPairs.filter (fun p => p.1 ∈ A ∧ p.2 ∉ A)).card := by
          dsimp only [ind]
          rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
        rw [hsum_A, hset, Finset.card_product, hAcard, hBcard]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    rw [← hlhs, Finset.sum_comm, hrhs]
  let rectOf : Finset (Assignment n) → Rect (Assignment n) (Assignment n) :=
    fun A => ⟨A, Finset.univ \ A⟩
  have hrectOf_inj : Function.Injective rectOf := by
    intro A₁ A₂ h
    exact congrArg Rect.A h
  let S : Finset (Rect (Assignment n) (Assignment n)) := cuts.image rectOf
  let totalW : ℝ := 4 * (1 - (2 : ℝ)⁻¹ ^ n)
  let w : Rect (Assignment n) (Assignment n) → ℝ := fun _ => totalW / (cuts.card : ℝ)
  have htotalW_pos : 0 < totalW := by
    have hpow_lt : (2 : ℝ)⁻¹ ^ n < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    dsimp only [totalW]
    linarith
  have hw0 : ∀ q ∈ S, 0 ≤ w q := fun _ _ => div_nonneg htotalW_pos.le hcuts_card_real_pos.le
  have hSmono : ∀ q ∈ S, (neqOneCoverRel n).IsMonoRect q := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨A, _, rfl⟩
    dsimp only [neqOneCoverRel]
    rw [oneCoverRel_isMonoRect_iff]
    intro x hx y hy
    have hy_not : y ∉ A := (Finset.mem_sdiff.mp hy).2
    exact decide_eq_true_eq.mpr fun h => hy_not (h ▸ hx)
  have hScov : ∀ x y, (neqOneCoverRel n).dom x y →
      (1 : ℝ) ≤ ∑ q ∈ S.filter (fun q => x ∈ q.A ∧ y ∈ q.B), w q := by
    intro x y hxy
    have hne : x ≠ y := decide_eq_true_eq.mp hxy
    have hfilt :
        (S.filter fun q => x ∈ q.A ∧ y ∈ q.B).card = countPair x y := by
      refine Finset.card_bij (fun q hq => q.A) ?_ ?_ ?_
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqS, hxq, hyq⟩
        rcases Finset.mem_image.mp hqS with ⟨A, hAcuts, rfl⟩
        exact Finset.mem_filter.mpr ⟨hAcuts, hxq, (Finset.mem_sdiff.mp hyq).2⟩
      · intro q₁ hq₁ q₂ hq₂ heqA
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hq₁).1 with ⟨A₁, _, hA1⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hq₂).1 with ⟨A₂, _, hA2⟩
        subst hA1
        subst hA2
        exact congrArg rectOf heqA
      · intro A hA
        obtain ⟨hAcuts, hxA, hyA⟩ := Finset.mem_filter.mp hA
        refine ⟨rectOf A, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem rectOf hAcuts,
          hxA, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyA⟩⟩, rfl⟩
    have hsum_q :
        ∑ q ∈ S.filter (fun q => x ∈ q.A ∧ y ∈ q.B), w q =
        (countPair x y : ℝ) * (totalW / (cuts.card : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, hfilt]
    rw [hsum_q]
    have hdblR : (N : ℝ) * ((N - 1 : Nat) : ℝ) * (countPair x y : ℝ) =
        (cuts.card : ℝ) * ((M : ℝ) * (M : ℝ)) := by
      exact_mod_cast hdouble x y hne
    have hNR : (N : ℝ) = 2 * (M : ℝ) := by exact_mod_cast hN_eq
    have hNm1R : ((N - 1 : Nat) : ℝ) = (N : ℝ) - 1 := by
      have hsub : (N - 1) + 1 = N := Nat.sub_add_cancel (by omega : 1 ≤ N)
      have hsubR : ((N - 1 : Nat) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hsub
      linarith
    have hNm1_sub_ne : (N : ℝ) - 1 ≠ 0 := by
      rw [← hNm1R]
      exact hNm1_pos.ne'
    have h2n_eq : (2 : ℝ)⁻¹ ^ n = 1 / (N : ℝ) := by
      have hNcast : (N : ℝ) = (2 : ℝ) ^ n := by dsimp only [N]; push_cast; rfl
      rw [inv_pow, one_div, hNcast]
    have heq1 : (countPair x y : ℝ) * (totalW / (cuts.card : ℝ)) = 1 := by
      have hcount_val : (countPair x y : ℝ) =
          (cuts.card : ℝ) * ((M : ℝ) * (M : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1)) := by
        rw [eq_div_iff (mul_ne_zero hN_real_pos.ne' hNm1_sub_ne), ← hNm1R]
        linarith [hdblR]
      have htotalW_val : totalW = 4 * (((N : ℝ) - 1) / (N : ℝ)) := by
        dsimp only [totalW]
        rw [h2n_eq]
        field_simp [hN_real_pos.ne']
      rw [hcount_val, htotalW_val]
      have hstep1 :
          ((cuts.card : ℝ) * ((M : ℝ) * (M : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1))) *
            (4 * (((N : ℝ) - 1) / (N : ℝ)) / (cuts.card : ℝ)) =
          4 * ((M : ℝ) * (M : ℝ)) / ((N : ℝ) * (N : ℝ)) := by
        field_simp [hN_real_pos.ne', hNm1_sub_ne, hcuts_card_real_pos.ne']
      rw [hstep1, hNR]
      have hM_real_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      field_simp [hM_real_pos.ne']
      ring
    linarith [heq1]
  have hub := fracCover_le_of_finset_weights (neqOneCoverRel n) S w hw0 hSmono hScov
  have hsum_S : ∑ q ∈ S, w q = totalW := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_image_of_injective cuts hrectOf_inj]
    field_simp [hcuts_card_real_pos.ne']
  rw [hsum_S] at hub
  have hlt4 : totalW < 4 := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
    dsimp only [totalW]
    linarith
  exact ⟨le_antisymm hub hlb, (le_antisymm hub hlb) ▸ hlt4⟩

/-- **Tightness of Lovász's `O(log |X × Y|)` Integrality Gap (`kkn_neq_tight_integrality_gap`):**
For every `n ≥ 1`, `NEQ_n` exhibits an `Ω(n)` combinatorial-vs-fractional cover gap
`(n : ℝ) / 4 < (coverNum (neqOneCoverRel n) : ℝ) / fracCover (neqOneCoverRel n)` and an
exponential asymptotic separation between single-shot nondeterministic communication
(`≥ Nat.clog 2 n` bits) and amortized multi-copy nondeterministic communication (`< 2` bits
in the limit `k → ∞`). -/
theorem kkn_neq_tight_integrality_gap {n : Nat} (hn : 1 ≤ n) :
    (n : ℝ) / 4 <
      (coverNum (neqOneCoverRel n) : ℝ) / fracCover (neqOneCoverRel n) ∧
    Nat.clog 2 n ≤ nondetCommBits (neqOneCoverRel n) ∧
    Filter.Tendsto (fun k : Nat => (nondetCommBits (relPow (neqOneCoverRel n) k) : ℝ) / (k : ℝ))
      Filter.atTop (nhds (Real.logb 2 (fracCover (neqOneCoverRel n)))) ∧
    Real.logb 2 (fracCover (neqOneCoverRel n)) < 2 := by
  obtain ⟨hfrac_eq, hfrac_lt4⟩ := kkn_neq_fracCover_exact hn
  obtain ⟨hc_lb, _, hclog_lb, _⟩ := kkn_neq_coverNum_bounds n
  have hfrac_pos : 0 < fracCover (neqOneCoverRel n) := by
    have hpow_lt : (2 : ℝ)⁻¹ ^ n < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    rw [hfrac_eq]
    linarith
  have hgap : (n : ℝ) / 4 <
      (coverNum (neqOneCoverRel n) : ℝ) / fracCover (neqOneCoverRel n) := by
    have hn_le_cov : (n : ℝ) ≤ (coverNum (neqOneCoverRel n) : ℝ) := by exact_mod_cast hc_lb
    have h1 : (n : ℝ) / 4 < (n : ℝ) / fracCover (neqOneCoverRel n) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      exact div_lt_div_of_pos_left hn_pos hfrac_pos hfrac_lt4
    have h2 : (n : ℝ) / fracCover (neqOneCoverRel n) ≤
        (coverNum (neqOneCoverRel n) : ℝ) / fracCover (neqOneCoverRel n) :=
      div_le_div_of_nonneg_right hn_le_cov hfrac_pos.le
    exact lt_of_lt_of_le h1 h2
  have hne : ∃ x y, (neqOneCoverRel n).dom x y := by
    let x0 : Assignment n := fun _ => false
    let x1 : Assignment n := fun _ => true
    have h01 : x0 ≠ x1 := by
      intro h
      have hv := congrFun h ⟨0, hn⟩
      cases hv
    exact ⟨x0, x1, decide_eq_true_eq.mpr h01⟩
  have htend := (kkn_amortized_nondet_eq_log_fracCover (neqOneCoverRel n) hne).1
  have hlog_lt2 : Real.logb 2 (fracCover (neqOneCoverRel n)) < 2 := by
    have hlog_lt : Real.logb 2 (fracCover (neqOneCoverRel n)) < Real.logb 2 4 :=
      Real.logb_lt_logb (by norm_num) hfrac_pos hfrac_lt4
    have h4 : Real.logb 2 4 = 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : Nat) := by norm_num
      rw [this, Real.logb_pow]
      norm_num
    linarith [hlog_lt, h4]
  exact ⟨hgap, hclog_lb, htend, hlog_lt2⟩

end ExactBoundsAndGap

end PNP.KKNFormulaSizeDualityAndBounds
