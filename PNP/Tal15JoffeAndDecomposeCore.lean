/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Hastad98FormulaShrinkCore
import PNP.Hastad98RestrictionShrink2Core
import PNP.GUV09ParvareshVardyCodeCore
import PNP.IK10MomentMethodChernoffCore

/-!
# Tal (2015) Formula Decomposition & Computable Joffe `(k, p)`-Wise Independent Generator

This module builds the two core foundations for Avishay Tal, *`#SAT` Algorithms from Shrinkage*,
Electronic Colloquium on Computational Complexity (ECCC) Report No. 114 (2015),
`https://eccc.weizmann.ac.il/report/2015/114/`:

1. **Read-Once De Morgan Composition & Inline `Decompose(F, ℓ)` (`Sections 1–2`):**
   - Defines `IsReadOnce` (`∀ i, H.varOcc i ≤ 1`), `substFormulas` (`H(F₁, ..., Fₘ)`), and proves
     semantic equivalence and read-once leaf-size subadditivity (`leafSize_substFormulas_le_of_isReadOnce`),
     as well as restriction commutation (`restrictEval` of `H(F₁, ..., Fₘ)`).
   - Implements the computable tree decomposition `decomposeFormula F ℓ` (following Impagliazzo,
     Meka, and Zuckerman, 2012, and Tal 2014, Claim 6.2) over
     `PNP.Hastad98FormulaShrinkCore.DMFormula`, returning a read-once outer formula `H` and pieces
     `[F₁, ..., Fₘ]` with `∀ ψ ∈ pieces, ψ.leafSize ≤ ℓ`, `H(F₁, ..., Fₘ) ≡ F`, and
     `ℓ * pieces.length ≤ 8 * F.leafSize + ℓ` (and `ℓ * pieces.length ≤ 8 * F.leafSize` whenever
     `ℓ < F.leafSize`).
   - Also proves `decomp_four_ratio_arithmetic_obstruction` exhibiting an alternating-gate
     read-once tree family (`2^d (ℓ + 4) - 2` leaves requiring `5 · 2^d - 2` bounded chunks)
     demonstrating that `m * ℓ ≤ 4 * L(F)` is exceeded by bounded-piece decompositions, whereas
     `8` (matching `Hastad98RestrictionShrink2Core.formula_chunk_decomp`) holds unconditionally.

2. **Computable `𝔽₂[X]` Irreducible Search & Joffe `(k, p)`-Wise Independent Generator (`Sections 3–4`):**
   - Implements computable `𝔽₂[X]` polynomial arithmetic (`f2Add`, `f2Mul`, `f2Mod`), bit-list
     coding (`natToBits`, `bitsToNat`), and **computable brute-force monic irreducible search**
     (`findIrredF2Poly r`) over `𝔽₂` (`2^r ≤ 2 * max n (2^q)`), avoiding noncomputable `GaloisField 2 r`
     so downstream `#SAT` algorithms remain fully computable.
   - Proves `findIrredF2Poly_spec` (`Irreducible (bitsToPoly (findIrredF2Poly r))` of degree `r`) by
     bridging `PNP.GUV09ParvareshVardyCodeCore.exists_irreducible_zmod`, and equips `Fin (2^r)` with
     computable field operations (`gfZero`, `gfOne`, `gfAdd`, `gfMul`) transported from
     `AdjoinRoot (bitsToPoly (findIrredF2Poly r))`.
   - Defines `joffeGen` (`k`-tuple polynomial evaluation in `𝔽_{2^r}` followed by `q`-bit zero test
     for `p = 2^(-q)`) with seed length `k * r = O(k * (log n + log(1/p)))`, and proves
     `(k, 2^(-q))`-wise independence (`joffeGen_isKWiseIndep`) via Lagrange polynomial interpolation
     over `AdjoinRoot` and fiber-shift counting.

3. **Computable Support-Restricted Minimization & Assignment Enumeration (`Section 5`):**
   - Defines `plugSet`, computable assignment decoding `assignOnList`, exact constant-free formula
     enumeration `enumFormulasExact`, and `minFormulaBounded` (`minFormulaBounded_spec`), enabling
     deterministic Table `B` and Claim `3.1` verification without noncomputable `minLeafSize`.

4. **Heavy Variables (`[Tal15-E1]`), Conflict-Graph Degree Bound, & Seed/Bucket Helpers (`Sections 6–7`):**
   - Defines `varOccSum`, `totalLeaves`, `varSupport`, and `heavyVars Fs S` with the `[Tal15-E1]`
     guard (`1 ≤ varOccSum Fs v ∧ 10 * totalLeaves Fs ≤ varOccSum Fs v * S.card`), witnesses
     `tal15_e1_zero_threshold_counterexample`, and proves `heavyVars_card_le` and
     `nonHeavyPartners_card_mul_le`.
   - Defines `seedOfNat` (`seedOfNat_bijective`) and `splitBucketsAux` (`splitBucketsAux_flatten`,
     `splitBucketsAux_bounds`, `splitBucketsAux_nodup_and_len`, `sum_count_splitBucketsAux`).
-/

set_option autoImplicit false

namespace PNP.Tal15JoffeAndDecomposeCore

open scoped BigOperators
open PNP.Hastad98FormulaShrinkCore
open PNP.Hastad98RestrictionShrink2Core (Context1)
open PNP.IK10MomentMethodChernoffCore

/-! ## Section 1: Read-Once Formulas, Substitution, & Subadditivity -/

section ReadOnceSubst

/-- A De Morgan formula `H : DMFormula m` is read-once if every variable `i : Fin m` appears in at
most one leaf of `H`. -/
def IsReadOnce {m : Nat} (H : DMFormula m) : Prop :=
  ∀ i : Fin m, H.varOcc i ≤ 1

/-- Every leaf of `H` is a positive literal (`pos = true`), i.e., `H` is monotone over its inputs. -/
def AllPosLit {m : Nat} : DMFormula m → Prop
  | .const _ => True
  | .lit _ pos => pos = true
  | .and a b => AllPosLit a ∧ AllPosLit b
  | .or a b => AllPosLit a ∧ AllPosLit b

/-- Lift a formula `H : DMFormula m` along an index map `σ : Fin m → Fin m'`. -/
def liftFormula {m m' : Nat} (σ : Fin m → Fin m') : DMFormula m → DMFormula m'
  | .const b => .const b
  | .lit i pos => .lit (σ i) pos
  | .and a b => .and (liftFormula σ a) (liftFormula σ b)
  | .or a b => .or (liftFormula σ a) (liftFormula σ b)

/-- `liftFormula σ H` evaluates identically to `H` on `fun i => x (σ i)`. -/
@[simp] theorem eval_liftFormula {m m' : Nat} (σ : Fin m → Fin m') (H : DMFormula m)
    (x : Fin m' → Bool) :
    (liftFormula σ H).eval x = H.eval (fun i => x (σ i)) := by
  induction H with
  | const _ => rfl
  | lit i pos => cases pos <;> rfl
  | and _ _ iha ihb => simp [liftFormula, DMFormula.eval, iha, ihb]
  | or _ _ iha ihb => simp [liftFormula, DMFormula.eval, iha, ihb]

/-- `liftFormula σ` preserves `AllPosLit`. -/
theorem allPosLit_liftFormula {m m' : Nat} (σ : Fin m → Fin m') {H : DMFormula m}
    (h : AllPosLit H) : AllPosLit (liftFormula σ H) := by
  induction H with
  | const _ => trivial
  | lit _ _ => exact h
  | and _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | or _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩

/-- Lifting along a map `σ` sums `varOcc` over the fiber `{i | σ i = j}`; in particular, when
`σ` is injective, `(liftFormula σ H).varOcc j` is bounded by the fiber sum
`∑ i, if σ i = j then H.varOcc i else 0`. -/
theorem varOcc_liftFormula_le_of_inj {m m' : Nat} {σ : Fin m → Fin m'}
    (H : DMFormula m) (j : Fin m') :
    (liftFormula σ H).varOcc j ≤ (∑ i : Fin m, if σ i = j then H.varOcc i else 0) := by
  induction H with
  | const _ => simp [liftFormula, DMFormula.varOcc]
  | lit a pos =>
      simp only [liftFormula, DMFormula.varOcc]
      by_cases ha : σ a = j
      · have hle : (if σ a = j then if a = a then 1 else 0 else 0) ≤
            ∑ i : Fin m, (if σ i = j then if a = i then 1 else 0 else 0) :=
          Finset.single_le_sum (f := fun i : Fin m => if σ i = j then if a = i then 1 else 0 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
        simpa [ha] using hle
      · simp [ha]
  | and a b iha ihb =>
      simp only [liftFormula, DMFormula.varOcc]
      have hsum : (∑ i : Fin m, if σ i = j then a.varOcc i + b.varOcc i else 0) =
          (∑ i : Fin m, if σ i = j then a.varOcc i else 0) +
          (∑ i : Fin m, if σ i = j then b.varOcc i else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> omega
      rw [hsum]
      exact Nat.add_le_add iha ihb
  | or a b iha ihb =>
      simp only [liftFormula, DMFormula.varOcc]
      have hsum : (∑ i : Fin m, if σ i = j then a.varOcc i + b.varOcc i else 0) =
          (∑ i : Fin m, if σ i = j then a.varOcc i else 0) +
          (∑ i : Fin m, if σ i = j then b.varOcc i else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> omega
      rw [hsum]
      exact Nat.add_le_add iha ihb

/-- Lifting a read-once formula along an injective map yields a read-once formula. -/
theorem isReadOnce_liftFormula {m m' : Nat} {σ : Fin m → Fin m'}
    (hσ : Function.Injective σ) {H : DMFormula m} (hH : IsReadOnce H) :
    IsReadOnce (liftFormula σ H) := by
  intro j
  have hle := varOcc_liftFormula_le_of_inj (σ := σ) H j
  by_cases hex : ∃ i : Fin m, σ i = j
  · obtain ⟨i₀, hi₀⟩ := hex
    have hsum : (∑ i : Fin m, if σ i = j then H.varOcc i else 0) = H.varOcc i₀ := by
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro i _ hne
        have : σ i ≠ j := fun h => hne (hσ (h.trans hi₀.symm))
        simp [this]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    rw [hsum] at hle
    exact le_trans hle (hH i₀)
  · push Not at hex
    have hsum : (∑ i : Fin m, if σ i = j then H.varOcc i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [hex i]
    rw [hsum] at hle
    omega

/-- Lifting a read-once formula along `σ` gives `0` occurrences outside the image of `σ`. -/
theorem varOcc_liftFormula_eq_zero_of_not_mem {m m' : Nat} (σ : Fin m → Fin m')
    (H : DMFormula m) {j : Fin m'} (hj : ∀ i : Fin m, σ i ≠ j) :
    (liftFormula σ H).varOcc j = 0 := by
  induction H with
  | const _ => rfl
  | lit i _ => simp [liftFormula, DMFormula.varOcc, hj i]
  | and _ _ iha ihb => simp [liftFormula, DMFormula.varOcc, iha, ihb]
  | or _ _ iha ihb => simp [liftFormula, DMFormula.varOcc, iha, ihb]

/-- Lifting along `σ` preserves `varOcc` when `σ` is injective. -/
theorem varOcc_liftFormula_eq_of_inj {m m' : Nat} {σ : Fin m → Fin m'}
    (hσ : Function.Injective σ) (H : DMFormula m) (i : Fin m) :
    (liftFormula σ H).varOcc (σ i) = H.varOcc i := by
  induction H with
  | const _ => rfl
  | lit a _ =>
      simp only [liftFormula, DMFormula.varOcc]
      by_cases h : a = i
      · subst h; simp
      · have hne : σ a ≠ σ i := fun heq => h (hσ heq)
        simp [h, hne]
  | and _ _ iha ihb => simp [liftFormula, DMFormula.varOcc, iha, ihb]
  | or _ _ iha ihb => simp [liftFormula, DMFormula.varOcc, iha, ihb]

/-- Substitute subformulas `Fs : Fin m → DMFormula n` into an outer De Morgan formula
`H : DMFormula m`, pushing negative outer literals via `DMFormula.negForm`. -/
def substFormulas {m n : Nat} (H : DMFormula m) (Fs : Fin m → DMFormula n) : DMFormula n :=
  match H with
  | .const b => .const b
  | .lit i pos => if pos then Fs i else (Fs i).negForm
  | .and a b => .and (substFormulas a Fs) (substFormulas b Fs)
  | .or a b => .or (substFormulas a Fs) (substFormulas b Fs)

/-- Evaluating `substFormulas H Fs` at `x` equals evaluating `H` on `(Fs i).eval x`. -/
@[simp] theorem eval_substFormulas {m n : Nat} (H : DMFormula m) (Fs : Fin m → DMFormula n)
    (x : Fin n → Bool) :
    (substFormulas H Fs).eval x = H.eval (fun i => (Fs i).eval x) := by
  induction H with
  | const _ => rfl
  | lit i pos =>
      cases pos <;> simp [substFormulas, DMFormula.eval]
  | and _ _ iha ihb => simp [substFormulas, DMFormula.eval, iha, ihb]
  | or _ _ iha ihb => simp [substFormulas, DMFormula.eval, iha, ihb]

/-- Restricting `substFormulas H Fs` by `ρ` commutes with restricting each `Fs i` by `ρ`. -/
theorem restrictEval_substFormulas {m n : Nat} (H : DMFormula m) (Fs : Fin m → DMFormula n)
    (ρ : Restriction n) (x : Fin n → Bool) :
    restrictEval (substFormulas H Fs).eval ρ x =
      H.eval (fun i => restrictEval (Fs i).eval ρ x) := by
  simp [restrictEval]

/-- Exact leaf size of `substFormulas H Fs`: equals `∑ i, H.varOcc i * (Fs i).leafSize`. -/
theorem leafSize_substFormulas {m n : Nat} (H : DMFormula m) (Fs : Fin m → DMFormula n) :
    (substFormulas H Fs).leafSize = ∑ i : Fin m, H.varOcc i * (Fs i).leafSize := by
  induction H with
  | const _ => simp [substFormulas, DMFormula.leafSize, DMFormula.varOcc]
  | lit i pos =>
      cases pos <;> simp [substFormulas, DMFormula.varOcc]
  | and a b iha ihb =>
      simp only [substFormulas, DMFormula.leafSize, DMFormula.varOcc, iha, ihb,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
  | or a b iha ihb =>
      simp only [substFormulas, DMFormula.leafSize, DMFormula.varOcc, iha, ihb,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring

/-- When `H` is read-once (`∀ i, H.varOcc i ≤ 1`), the leaf size of `H(F₁, ..., Fₘ)` is at most
the sum of leaf sizes `∑ i, (Fs i).leafSize`. -/
theorem leafSize_substFormulas_le_of_isReadOnce {m n : Nat} {H : DMFormula m}
    (hH : IsReadOnce H) (Fs : Fin m → DMFormula n) :
    (substFormulas H Fs).leafSize ≤ ∑ i : Fin m, (Fs i).leafSize := by
  rw [leafSize_substFormulas]
  refine Finset.sum_le_sum fun i _ => ?_
  calc H.varOcc i * (Fs i).leafSize ≤ 1 * (Fs i).leafSize :=
        Nat.mul_le_mul_right _ (hH i)
    _ = (Fs i).leafSize := Nat.one_mul _

/-- Semantic equivalence preserves `H(F₁, ..., Fₘ)`: if each `Fs' i` computes the same function
as `Fs i`, then `substFormulas H Fs'` evaluates identically to `substFormulas H Fs`. -/
theorem eval_substFormulas_congr {m n : Nat} (H : DMFormula m)
    {Fs Fs' : Fin m → DMFormula n} (h : ∀ i x, (Fs' i).eval x = (Fs i).eval x)
    (x : Fin n → Bool) :
    (substFormulas H Fs').eval x = (substFormulas H Fs).eval x := by
  simp only [eval_substFormulas]
  congr 1; funext i; exact h i x

end ReadOnceSubst

/-! ## Section 2: Computable `IMZ12`/`Tal14` Tree Decomposition (`decomposeFormula`) -/

section Decompose

/-- Bundled decomposition of a `DMFormula n` into a list of bounded-size subformulas `pieces` and
a read-once outer formula `outer : DMFormula pieces.length`. -/
structure DecompResult (n : Nat) where
  -- List of subformula pieces `[F₁, ..., Fₘ]`.
  pieces : List (DMFormula n)
  -- Read-once outer formula `H` over `Fin pieces.length`.
  outer : DMFormula pieces.length

/-- Evaluate the composition `H(F₁, ..., Fₘ)` encoded by `r : DecompResult n`. -/
def DecompResult.eval {n : Nat} (r : DecompResult n) : DMFormula n :=
  substFormulas r.outer (fun i => r.pieces[i])

/-- Context-splitting law for any monotone 1-hole context `C : Context1 n`:
`C[z] ≡ C[false] ∨ (z ∧ C[true])`. -/
theorem context1_eval_split {n : Nat} (C : Context1 n) (x : Fin n → Bool) (z : Bool) :
    ((C.plug (.const false)).eval x || (z && (C.plug (.const true)).eval x)) = C.eval x z := by
  simp only [Context1.eval_plug, DMFormula.eval]
  cases z
  · simp
  · by_cases hf : C.eval x false = true
    · have ht := C.eval_mono_z x hf
      simp [hf, ht]
    · simp [hf]

/-- Helper combining two independent `DecompResult n` values with `.and` (`isOr = false`) or `.or`
(`isOr = true`). -/
def combineDecomp {n : Nat} (isOr : Bool) (ra rb : DecompResult n) : DecompResult n where
  pieces := ra.pieces ++ rb.pieces
  outer :=
    let σa : Fin ra.pieces.length → Fin (ra.pieces ++ rb.pieces).length :=
      fun i => ⟨i.val, by simp only [List.length_append]; omega⟩
    let σb : Fin rb.pieces.length → Fin (ra.pieces ++ rb.pieces).length :=
      fun i => ⟨ra.pieces.length + i.val, by simp only [List.length_append]; omega⟩
    let ha := liftFormula σa ra.outer
    let hb := liftFormula σb rb.outer
    if isOr then .or ha hb else .and ha hb

private theorem combineDecomp_spec {n : Nat} (isOr : Bool) (ra rb : DecompResult n)
    (ha_ro : IsReadOnce ra.outer) (hb_ro : IsReadOnce rb.outer)
    (ha_pos : AllPosLit ra.outer) (hb_pos : AllPosLit rb.outer) :
    IsReadOnce (combineDecomp isOr ra rb).outer ∧
    AllPosLit (combineDecomp isOr ra rb).outer ∧
    ∀ x : Fin n → Bool, (combineDecomp isOr ra rb).eval.eval x =
      if isOr then ra.eval.eval x || rb.eval.eval x else ra.eval.eval x && rb.eval.eval x := by
  dsimp only [combineDecomp]
  let σa : Fin ra.pieces.length → Fin (ra.pieces ++ rb.pieces).length :=
    fun i => ⟨i.val, by simp only [List.length_append]; omega⟩
  let σb : Fin rb.pieces.length → Fin (ra.pieces ++ rb.pieces).length :=
    fun i => ⟨ra.pieces.length + i.val, by simp only [List.length_append]; omega⟩
  have hcast_inj : Function.Injective σa := fun a b h => by
    have hv : (σa a).val = (σa b).val := congrArg Fin.val h
    exact Fin.ext hv
  have hnat_inj : Function.Injective σb := fun a b h => by
    have hv : (σb a).val = (σb b).val := congrArg Fin.val h
    dsimp [σb] at hv
    exact Fin.ext (by omega)
  have hdisj : ∀ j : Fin (ra.pieces ++ rb.pieces).length,
      (∀ i, σa i ≠ j) ∨ (∀ i, σb i ≠ j) := by
    intro ⟨j, hj⟩
    by_cases hlt : j < ra.pieces.length
    · right; intro i heq
      have := congrArg Fin.val heq; dsimp [σb] at this; omega
    · left; intro i heq
      have := congrArg Fin.val heq; dsimp [σa] at this; omega
  have hro_branch : IsReadOnce (liftFormula σa ra.outer) ∧ IsReadOnce (liftFormula σb rb.outer) :=
    ⟨isReadOnce_liftFormula hcast_inj ha_ro, isReadOnce_liftFormula hnat_inj hb_ro⟩
  have hro : IsReadOnce (if isOr then .or (liftFormula σa ra.outer) (liftFormula σb rb.outer)
      else .and (liftFormula σa ra.outer) (liftFormula σb rb.outer)) := by
    intro j
    have hocc : ((liftFormula σa ra.outer).varOcc j +
        (liftFormula σb rb.outer).varOcc j) ≤ 1 := by
      rcases hdisj j with h1 | h2
      · rw [varOcc_liftFormula_eq_zero_of_not_mem _ _ h1, Nat.zero_add]
        exact hro_branch.2 j
      · rw [varOcc_liftFormula_eq_zero_of_not_mem _ _ h2, Nat.add_zero]
        exact hro_branch.1 j
    cases isOr <;> simpa [DMFormula.varOcc] using hocc
  have hpos : AllPosLit (if isOr then .or (liftFormula σa ra.outer) (liftFormula σb rb.outer)
      else .and (liftFormula σa ra.outer) (liftFormula σb rb.outer)) := by
    cases isOr <;> exact ⟨allPosLit_liftFormula _ ha_pos, allPosLit_liftFormula _ hb_pos⟩
  refine ⟨hro, hpos, fun x => ?_⟩
  have heva : (liftFormula σa ra.outer).eval
      (fun i => ((ra.pieces ++ rb.pieces)[i]).eval x) =
      ra.outer.eval (fun i => (ra.pieces[i]).eval x) := by
    rw [eval_liftFormula]
    congr 1; funext i
    simp [σa, List.getElem_append_left i.isLt]
  have hevb : (liftFormula σb rb.outer).eval
      (fun i => ((ra.pieces ++ rb.pieces)[i]).eval x) =
      rb.outer.eval (fun i => (rb.pieces[i]).eval x) := by
    rw [eval_liftFormula]
    congr 1; funext i
    simp [σb, List.getElem_append_right (Nat.le_add_right _ _)]
  cases isOr
  · simp only [DecompResult.eval, eval_substFormulas, DMFormula.eval, Bool.false_eq_true, ↓reduceIte]
    rw [heva, hevb]
  · simp only [DecompResult.eval, eval_substFormulas, DMFormula.eval, ↓reduceIte]
    rw [heva, hevb]

/-- Wrap a `DecompResult n` inside a 1-hole context `C` via `C[false] ∨ (inner ∧ C[true])`. -/
def wrapCtxDecomp {n : Nat} (C : Context1 n) (r : DecompResult n) : DecompResult n where
  pieces := [C.plug (.const false), C.plug (.const true)] ++ r.pieces
  outer :=
    let hr := liftFormula (fun i : Fin r.pieces.length =>
      (⟨i.val + 2, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩ :
        Fin ([C.plug (.const false), C.plug (.const true)] ++ r.pieces).length)) r.outer
    .or (.lit ⟨0, by simp⟩ true) (.and hr (.lit ⟨1, by simp⟩ true))

private theorem wrapCtxDecomp_spec {n : Nat} (C : Context1 n) (r : DecompResult n)
    (hr_ro : IsReadOnce r.outer) (hr_pos : AllPosLit r.outer) :
    IsReadOnce (wrapCtxDecomp C r).outer ∧
    AllPosLit (wrapCtxDecomp C r).outer ∧
    ∀ x : Fin n → Bool, (wrapCtxDecomp C r).eval.eval x = C.eval x (r.eval.eval x) := by
  dsimp only [wrapCtxDecomp]
  let σ : Fin r.pieces.length →
      Fin ([C.plug (.const false), C.plug (.const true)] ++ r.pieces).length :=
    fun i => ⟨i.val + 2, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩
  have hσ_inj : Function.Injective σ := fun a b h => by
    have hv := congrArg Fin.val h
    dsimp [σ] at hv
    exact Fin.ext (by omega)
  have hro_lift := isReadOnce_liftFormula hσ_inj hr_ro
  have hro : IsReadOnce (.or (.lit ⟨0, by simp⟩ true)
      (.and (liftFormula σ r.outer) (.lit ⟨1, by simp⟩ true))) := by
    intro ⟨j, hj⟩
    simp only [DMFormula.varOcc]
    by_cases hj0 : j = 0
    · subst hj0
      have hzero : (liftFormula σ r.outer).varOcc ⟨0, hj⟩ = 0 :=
        varOcc_liftFormula_eq_zero_of_not_mem σ r.outer fun i heq => by
          have := congrArg Fin.val heq; simp [σ] at this
      have h00 : (⟨0, by simp⟩ : Fin ([C.plug (.const false), C.plug (.const true)] ++
          r.pieces).length) = ⟨0, hj⟩ := rfl
      have h10 : (⟨1, by simp⟩ : Fin ([C.plug (.const false), C.plug (.const true)] ++
          r.pieces).length) ≠ ⟨0, hj⟩ := by intro h; cases h
      simp [hzero, h00]
    · by_cases hj1 : j = 1
      · subst hj1
        have hzero : (liftFormula σ r.outer).varOcc ⟨1, hj⟩ = 0 :=
          varOcc_liftFormula_eq_zero_of_not_mem σ r.outer fun i heq => by
            have := congrArg Fin.val heq; simp [σ] at this
        have h01 : (⟨0, by simp⟩ : Fin ([C.plug (.const false), C.plug (.const true)] ++
            r.pieces).length) ≠ ⟨1, hj⟩ := by intro h; cases h
        have h11 : (⟨1, by simp⟩ : Fin ([C.plug (.const false), C.plug (.const true)] ++
            r.pieces).length) = ⟨1, hj⟩ := rfl
        simp [hzero, h11]
      · have hj0' : (⟨0, by simp⟩ : Fin ([C.plug (.const false), C.plug (.const true)] ++
            r.pieces).length) ≠ ⟨j, hj⟩ := by simp [Fin.ext_iff, Ne.symm hj0]
        have hj1' : (⟨1, by simp⟩ : Fin ([C.plug (.const false), C.plug (.const true)] ++
            r.pieces).length) ≠ ⟨j, hj⟩ := by simp [Fin.ext_iff, Ne.symm hj1]
        simp only [hj0', hj1', ↓reduceIte, Nat.zero_add, Nat.add_zero]
        exact hro_lift ⟨j, hj⟩
  have hpos : AllPosLit (.or (.lit ⟨0, by simp⟩ true)
      (.and (liftFormula σ r.outer) (.lit ⟨1, by simp⟩ true))) :=
    ⟨rfl, allPosLit_liftFormula σ hr_pos, rfl⟩
  refine ⟨hro, hpos, fun x => ?_⟩
  have hevr : (liftFormula σ r.outer).eval
      (fun i => (([C.plug (.const false), C.plug (.const true)] ++ r.pieces)[i]).eval x) =
      r.outer.eval (fun i => (r.pieces[i]).eval x) := by
    rw [eval_liftFormula]
    refine congrArg r.outer.eval (funext fun i => ?_)
    simp [σ]
  have h0_ev : (([C.plug (.const false), C.plug (.const true)] ++ r.pieces)[0]'(by simp)).eval x =
      (C.plug (.const false)).eval x := rfl
  have h1_ev : (([C.plug (.const false), C.plug (.const true)] ++ r.pieces)[1]'(by simp)).eval x =
      (C.plug (.const true)).eval x := rfl
  simp only [DecompResult.eval, eval_substFormulas, DMFormula.eval]
  rw [hevr]
  change ((C.plug (.const false)).eval x ||
      (r.outer.eval (fun i => r.pieces[↑i].eval x) && (C.plug (.const true)).eval x)) =
      C.eval x (r.outer.eval fun i => r.pieces[↑i].eval x)
  exact context1_eval_split C x _

/-- Helper for `decomposeCtx`: wraps a result in context `C` unless `C = .hole`. -/
private def wrapNonHole {n : Nat} : Context1 n → DecompResult n → DecompResult n
  | .hole, r => r
  | C, r => wrapCtxDecomp C r

/-- Recursive `IMZ12` / `Tal14` tree decomposition worker over a 1-hole context `C` with
`C.leafSize ≤ M`. -/
def decomposeCtx {n : Nat} (M : Nat) (cur : DMFormula n) (C : Context1 n) : DecompResult n :=
  if C.leafSize + cur.leafSize ≤ M then
    match C, cur with
    | .hole, .const b => ⟨[], .const b⟩
    | _, _ => ⟨[C.plug cur], .lit ⟨0, by simp⟩ true⟩
  else if cur.leafSize ≤ M then
    ⟨[C.plug (.const false), C.plug (.const true), cur],
      .or (.lit ⟨0, by simp⟩ true) (.and (.lit ⟨2, by simp⟩ true) (.lit ⟨1, by simp⟩ true))⟩
  else
    match cur with
    | .const _ => ⟨[C.plug cur], .lit ⟨0, by simp⟩ true⟩
    | .lit _ _ => ⟨[C.plug cur], .lit ⟨0, by simp⟩ true⟩
    | .and a b =>
        if M < a.leafSize then
          if M < b.leafSize then
            wrapNonHole C (combineDecomp false (decomposeCtx M a .hole) (decomposeCtx M b .hole))
          else if C.leafSize + b.leafSize ≤ M then
            decomposeCtx M a (C.comp (.andL .hole b))
          else
            let ra := decomposeCtx M a .hole
            let rb : DecompResult n := ⟨[b], .lit ⟨0, by simp⟩ true⟩
            wrapCtxDecomp C (combineDecomp false ra rb)
        else if M < b.leafSize then
          if C.leafSize + a.leafSize ≤ M then
            decomposeCtx M b (C.comp (.andR a .hole))
          else
            let ra : DecompResult n := ⟨[a], .lit ⟨0, by simp⟩ true⟩
            let rb := decomposeCtx M b .hole
            wrapCtxDecomp C (combineDecomp false ra rb)
        else
          let ra : DecompResult n := ⟨[a], .lit ⟨0, by simp⟩ true⟩
          let rb : DecompResult n := ⟨[b], .lit ⟨0, by simp⟩ true⟩
          wrapCtxDecomp C (combineDecomp false ra rb)
    | .or a b =>
        if M < a.leafSize then
          if M < b.leafSize then
            wrapNonHole C (combineDecomp true (decomposeCtx M a .hole) (decomposeCtx M b .hole))
          else if C.leafSize + b.leafSize ≤ M then
            decomposeCtx M a (C.comp (.orL .hole b))
          else
            let ra := decomposeCtx M a .hole
            let rb : DecompResult n := ⟨[b], .lit ⟨0, by simp⟩ true⟩
            wrapCtxDecomp C (combineDecomp true ra rb)
        else if M < b.leafSize then
          if C.leafSize + a.leafSize ≤ M then
            decomposeCtx M b (C.comp (.orR a .hole))
          else
            let ra : DecompResult n := ⟨[a], .lit ⟨0, by simp⟩ true⟩
            let rb := decomposeCtx M b .hole
            wrapCtxDecomp C (combineDecomp true ra rb)
        else
          let ra : DecompResult n := ⟨[a], .lit ⟨0, by simp⟩ true⟩
          let rb : DecompResult n := ⟨[b], .lit ⟨0, by simp⟩ true⟩
          wrapCtxDecomp C (combineDecomp true ra rb)

/-- **Algorithm 4 (`Decompose(F, ℓ)`, IMZ12 / Tal14):**
Computably decomposes any De Morgan formula `F : DMFormula n` into a read-once outer formula
`outer` and bounded-size subformulas `pieces` (`∀ ψ ∈ pieces, ψ.leafSize ≤ ℓ`). -/
def decomposeFormula {n : Nat} (F : DMFormula n) (ell : Nat) : DecompResult n :=
  decomposeCtx ell F .hole

private theorem isReadOnce_lit0 : IsReadOnce (DMFormula.lit (⟨0, by simp⟩ : Fin 1) true) := by
  intro ⟨j, hj⟩
  have hj0 : j = 0 := by omega
  subst hj0; simp [DMFormula.varOcc]

private theorem isReadOnce_wrap3 :
    IsReadOnce (DMFormula.or (DMFormula.lit (⟨0, by simp⟩ : Fin 3) true)
      (DMFormula.and (DMFormula.lit (⟨2, by simp⟩ : Fin 3) true)
        (DMFormula.lit (⟨1, by simp⟩ : Fin 3) true))) := by
  intro ⟨j, hj⟩
  rcases Nat.lt_trichotomy j 1 with hj0 | rfl | hjgt
  · have : j = 0 := by omega
    subst this; simp [DMFormula.varOcc]
  · simp [DMFormula.varOcc]
  · have : j = 2 := by omega
    subst this; simp [DMFormula.varOcc]

private theorem decomposeCtx_spec {n : Nat} (M : Nat) (hM : 2 ≤ M) :
    ∀ (cur : DMFormula n) (C : Context1 n), C.leafSize ≤ M →
      let r := decomposeCtx M cur C
      IsReadOnce r.outer ∧
      AllPosLit r.outer ∧
      (∀ ψ ∈ r.pieces, ψ.leafSize ≤ M) ∧
      (∀ x : Fin n → Bool, r.eval.eval x = (C.plug cur).eval x) ∧
      (if C.leafSize + cur.leafSize ≤ M then r.pieces.length ≤ 1
       else M * r.pieces.length + 2 * M ≤ 8 * (C.leafSize + cur.leafSize)) := by
  have hbin : ∀ (isOr : Bool) (a b : DMFormula n),
      (∀ C : Context1 n, C.leafSize ≤ M →
        let r := decomposeCtx M a C
        IsReadOnce r.outer ∧ AllPosLit r.outer ∧ (∀ ψ ∈ r.pieces, ψ.leafSize ≤ M) ∧
        (∀ x, r.eval.eval x = (C.plug a).eval x) ∧
        (if C.leafSize + a.leafSize ≤ M then r.pieces.length ≤ 1
         else M * r.pieces.length + 2 * M ≤ 8 * (C.leafSize + a.leafSize))) →
      (∀ C : Context1 n, C.leafSize ≤ M →
        let r := decomposeCtx M b C
        IsReadOnce r.outer ∧ AllPosLit r.outer ∧ (∀ ψ ∈ r.pieces, ψ.leafSize ≤ M) ∧
        (∀ x, r.eval.eval x = (C.plug b).eval x) ∧
        (if C.leafSize + b.leafSize ≤ M then r.pieces.length ≤ 1
         else M * r.pieces.length + 2 * M ≤ 8 * (C.leafSize + b.leafSize))) →
      ∀ C : Context1 n, C.leafSize ≤ M →
        let cur := if isOr then DMFormula.or a b else DMFormula.and a b
        let r := decomposeCtx M cur C
        IsReadOnce r.outer ∧ AllPosLit r.outer ∧ (∀ ψ ∈ r.pieces, ψ.leafSize ≤ M) ∧
        (∀ x, r.eval.eval x = (C.plug cur).eval x) ∧
        (if C.leafSize + cur.leafSize ≤ M then r.pieces.length ≤ 1
         else M * r.pieces.length + 2 * M ≤ 8 * (C.leafSize + cur.leafSize)) := by
    intro isOr a b iha ihb C hC cur r
    have hcur_sz : cur.leafSize = a.leafSize + b.leafSize := by cases isOr <;> rfl
    by_cases hsum : C.leafSize + cur.leafSize ≤ M
    · have hr_eq' : r = ⟨[C.plug cur], .lit ⟨0, by simp⟩ true⟩ := by
        cases isOr
        · have hcur_eq : cur = a.and b := rfl
          dsimp only [r]
          rw [hcur_eq] at hsum ⊢
          rw [decomposeCtx.eq_def]
          simp only [hsum, ↓reduceIte]
        · have hcur_eq : cur = a.or b := rfl
          dsimp only [r]
          rw [hcur_eq] at hsum ⊢
          rw [decomposeCtx.eq_def]
          simp only [hsum, ↓reduceIte]
      rw [hr_eq']
      refine ⟨isReadOnce_lit0, rfl, ?_, ?_, ?_⟩
      · intro ψ hψ; simp only [List.mem_singleton] at hψ; subst hψ
        simpa [Context1.leafSize_plug] using hsum
      · intro x; simp [DecompResult.eval, eval_substFormulas, DMFormula.eval]
      · simp [hsum]
    · by_cases hcurM : cur.leafSize ≤ M
      · have hr_eq : r = ⟨[C.plug (.const false), C.plug (.const true), cur],
            .or (.lit ⟨0, by simp⟩ true)
              (.and (.lit ⟨2, by simp⟩ true) (.lit ⟨1, by simp⟩ true))⟩ := by
          cases isOr
          · have hcur_eq : cur = a.and b := rfl
            dsimp only [r]
            rw [hcur_eq] at hsum hcurM ⊢
            rw [decomposeCtx.eq_def]
            simp only [hsum, hcurM, ↓reduceIte]
          · have hcur_eq : cur = a.or b := rfl
            dsimp only [r]
            rw [hcur_eq] at hsum hcurM ⊢
            rw [decomposeCtx.eq_def]
            simp only [hsum, hcurM, ↓reduceIte]
        rw [hr_eq]
        refine ⟨isReadOnce_wrap3, ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
        · intro ψ hψ
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
          rcases hψ with rfl | rfl | rfl
          · simpa [Context1.leafSize_plug, DMFormula.leafSize] using hC
          · simpa [Context1.leafSize_plug, DMFormula.leafSize] using hC
          · exact hcurM
        · intro x
          simp only [DecompResult.eval, eval_substFormulas, DMFormula.eval, Context1.eval_plug]
          exact context1_eval_split C x (cur.eval x)
        · simp only [hsum, ↓reduceIte, List.length_cons, List.length_nil]
          have : M * 3 + 2 * M = 5 * M := by ring
          omega
      · by_cases haM : M < a.leafSize
        · by_cases hbM : M < b.leafSize
          · have hr_eq : r = wrapNonHole C
                (combineDecomp isOr (decomposeCtx M a .hole) (decomposeCtx M b .hole)) := by
              cases isOr
              · dsimp only [r]; rw [show cur = a.and b from rfl, decomposeCtx.eq_def]
                simp only [show ¬(C.leafSize + (a.and b).leafSize ≤ M) from hsum,
                  show ¬((a.and b).leafSize ≤ M) from hcurM, haM, hbM, ↓reduceIte]
              · dsimp only [r]; rw [show cur = a.or b from rfl, decomposeCtx.eq_def]
                simp only [show ¬(C.leafSize + (a.or b).leafSize ≤ M) from hsum,
                  show ¬((a.or b).leafSize ≤ M) from hcurM, haM, hbM, ↓reduceIte]
            rw [hr_eq]
            obtain ⟨hra_ro, hra_pos, hra_sz, hra_ev, hra_len⟩ := iha .hole (by simp [Context1.leafSize])
            obtain ⟨hrb_ro, hrb_pos, hrb_sz, hrb_ev, hrb_len⟩ := ihb .hole (by simp [Context1.leafSize])
            simp only [Context1.leafSize, zero_add] at hra_len hrb_len
            have hna : ¬(a.leafSize ≤ M) := by omega
            have hnb : ¬(b.leafSize ≤ M) := by omega
            simp only [hna, ↓reduceIte] at hra_len
            simp only [hnb, ↓reduceIte] at hrb_len
            obtain ⟨hc_ro, hc_pos, hc_ev⟩ := combineDecomp_spec isOr _ _ hra_ro hrb_ro hra_pos hrb_pos
            have hcomb_sz : ∀ ψ ∈ (combineDecomp isOr (decomposeCtx M a .hole)
                (decomposeCtx M b .hole)).pieces, ψ.leafSize ≤ M := by
              intro ψ hψ
              simp only [combineDecomp, List.mem_append] at hψ
              exact hψ.elim (hra_sz ψ) (hrb_sz ψ)
            have hcomb_ev : ∀ x, (combineDecomp isOr (decomposeCtx M a .hole)
                (decomposeCtx M b .hole)).eval.eval x = cur.eval x := by
              intro x; rw [hc_ev]
              simp only [hra_ev, hrb_ev, Context1.plug]
              cases isOr <;> rfl
            cases C with
            | hole =>
                refine ⟨hc_ro, hc_pos, hcomb_sz, fun x => by simpa [wrapNonHole, Context1.plug] using hcomb_ev x, ?_⟩
                simp only [hsum, ↓reduceIte]
                simp only [wrapNonHole, combineDecomp, List.length_append, Context1.leafSize]
                rw [hcur_sz]; nlinarith
            | andL _ _ | andR _ _ | orL _ _ | orR _ _ =>
                obtain ⟨hw_ro, hw_pos, hw_ev⟩ := wrapCtxDecomp_spec _ _ hc_ro hc_pos
                refine ⟨hw_ro, hw_pos, ?_, fun x => ?_, ?_⟩
                · intro ψ hψ
                  simp only [wrapNonHole, wrapCtxDecomp, List.mem_append, List.mem_cons,
                    List.not_mem_nil, or_false] at hψ
                  rcases hψ with (rfl | rfl) | hmem
                  · simpa [Context1.leafSize_plug, DMFormula.leafSize] using hC
                  · simpa [Context1.leafSize_plug, DMFormula.leafSize] using hC
                  · exact hcomb_sz ψ hmem
                · dsimp only [wrapNonHole] at hw_ev ⊢
                  rw [hw_ev, hcomb_ev, Context1.eval_plug]
                · simp only [hsum, ↓reduceIte]
                  simp only [wrapNonHole, wrapCtxDecomp, combineDecomp,
                    List.length_append, List.length_cons, List.length_nil]
                  rw [hcur_sz]; nlinarith
          · let mkL : Context1 n := if isOr then .orL .hole b else .andL .hole b
            have hmkL_sz : mkL.leafSize = b.leafSize := by
              cases isOr <;> simp [mkL, Context1.leafSize]
            have hmkL_plug : (C.comp mkL).plug a = C.plug cur := by
              cases isOr <;> simp [mkL, cur, Context1.plug]
            by_cases hCb : C.leafSize + b.leafSize ≤ M
            · have hr_eq : r = decomposeCtx M a (C.comp mkL) := by
                cases isOr
                · dsimp only [r]; rw [show cur = a.and b from rfl, show mkL = .andL .hole b from rfl]
                  rw [decomposeCtx.eq_def]
                  simp only [show ¬(C.leafSize + (a.and b).leafSize ≤ M) from hsum,
                    show ¬((a.and b).leafSize ≤ M) from hcurM, haM, hbM, hCb, ↓reduceIte]
                · dsimp only [r]; rw [show cur = a.or b from rfl, show mkL = .orL .hole b from rfl]
                  rw [decomposeCtx.eq_def]
                  simp only [show ¬(C.leafSize + (a.or b).leafSize ≤ M) from hsum,
                    show ¬((a.or b).leafSize ≤ M) from hcurM, haM, hbM, hCb, ↓reduceIte]
              rw [hr_eq]
              obtain ⟨h1, h2, h3, h4, h5⟩ := iha (C.comp mkL) (by rw [Context1.leafSize_comp, hmkL_sz]; exact hCb)
              simp only [Context1.leafSize_comp, hmkL_sz] at h5
              have hne : ¬(C.leafSize + b.leafSize + a.leafSize ≤ M) := by omega
              simp only [hne, ↓reduceIte] at h5
              refine ⟨h1, h2, h3, fun x => by rw [h4 x, hmkL_plug], ?_⟩
              simp only [hsum, ↓reduceIte]; omega
            · have hr_eq : r = wrapCtxDecomp C (combineDecomp isOr (decomposeCtx M a .hole)
                  ⟨[b], .lit ⟨0, by simp⟩ true⟩) := by
                cases isOr
                · dsimp only [r]; rw [show cur = a.and b from rfl, decomposeCtx.eq_def]
                  simp only [show ¬(C.leafSize + (a.and b).leafSize ≤ M) from hsum,
                    show ¬((a.and b).leafSize ≤ M) from hcurM, haM, hbM, hCb, ↓reduceIte]
                · dsimp only [r]; rw [show cur = a.or b from rfl, decomposeCtx.eq_def]
                  simp only [show ¬(C.leafSize + (a.or b).leafSize ≤ M) from hsum,
                    show ¬((a.or b).leafSize ≤ M) from hcurM, haM, hbM, hCb, ↓reduceIte]
              rw [hr_eq]
              obtain ⟨hra_ro, hra_pos, hra_sz, hra_ev, hra_len⟩ := iha .hole (by simp [Context1.leafSize])
              simp only [Context1.leafSize, zero_add] at hra_len
              have hna : ¬(a.leafSize ≤ M) := by omega
              simp only [hna, ↓reduceIte] at hra_len
              let rb : DecompResult n := ⟨[b], .lit ⟨0, by simp⟩ true⟩
              have hrb_ro : IsReadOnce rb.outer := isReadOnce_lit0
              have hrb_pos : AllPosLit rb.outer := rfl
              obtain ⟨hc_ro, hc_pos, hc_ev⟩ := combineDecomp_spec isOr _ rb hra_ro hrb_ro hra_pos hrb_pos
              obtain ⟨hw_ro, hw_pos, hw_ev⟩ := wrapCtxDecomp_spec C _ hc_ro hc_pos
              refine ⟨hw_ro, hw_pos, ?_, fun x => ?_, ?_⟩
              · intro ψ hψ
                simp only [wrapCtxDecomp, combineDecomp, List.mem_append, List.mem_cons,
                  List.not_mem_nil, or_false] at hψ
                rcases hψ with (rfl | rfl) | (hmem | rfl)
                · simpa [Context1.leafSize_plug, DMFormula.leafSize] using hC
                · simpa [Context1.leafSize_plug, DMFormula.leafSize] using hC
                · exact hra_sz ψ hmem
                · omega
              · rw [hw_ev, hc_ev, hra_ev]
                have hrb_ev : rb.eval.eval x = b.eval x := by
                  simp [rb, DecompResult.eval, eval_substFormulas, DMFormula.eval]
                rw [hrb_ev, Context1.eval_plug]
                cases isOr <;> simp [cur, Context1.eval, DMFormula.eval]
              · simp only [hsum, ↓reduceIte]
                simp only [wrapCtxDecomp, combineDecomp,
                  List.length_append, List.length_cons, List.length_nil]
                rw [hcur_sz]; nlinarith
        · by_cases hbM : M < b.leafSize
          · let mkR : Context1 n := if isOr then .orR a .hole else .andR a .hole
            have hmkR_sz : mkR.leafSize = a.leafSize := by
              cases isOr <;> simp [mkR, Context1.leafSize]
            have hmkR_plug : (C.comp mkR).plug b = C.plug cur := by
              cases isOr <;> simp [mkR, cur, Context1.plug]
            by_cases hCa : C.leafSize + a.leafSize ≤ M
            · have hr_eq : r = decomposeCtx M b (C.comp mkR) := by
                cases isOr
                · dsimp only [r]; rw [show cur = a.and b from rfl, show mkR = .andR a .hole from rfl]
                  rw [decomposeCtx.eq_def]
                  simp only [show ¬(C.leafSize + (a.and b).leafSize ≤ M) from hsum,
                    show ¬((a.and b).leafSize ≤ M) from hcurM, haM, hbM, hCa, ↓reduceIte]
                · dsimp only [r]; rw [show cur = a.or b from rfl, show mkR = .orR a .hole from rfl]
                  rw [decomposeCtx.eq_def]
                  simp only [show ¬(C.leafSize + (a.or b).leafSize ≤ M) from hsum,
                    show ¬((a.or b).leafSize ≤ M) from hcurM, haM, hbM, hCa, ↓reduceIte]
              rw [hr_eq]
              obtain ⟨h1, h2, h3, h4, h5⟩ := ihb (C.comp mkR) (by rw [Context1.leafSize_comp, hmkR_sz]; exact hCa)
              simp only [Context1.leafSize_comp, hmkR_sz] at h5
              have hne : ¬(C.leafSize + a.leafSize + b.leafSize ≤ M) := by omega
              simp only [hne, ↓reduceIte] at h5
              refine ⟨h1, h2, h3, fun x => by rw [h4 x, hmkR_plug], ?_⟩
              simp only [hsum, ↓reduceIte]; omega
            · have hr_eq : r = wrapCtxDecomp C (combineDecomp isOr ⟨[a], .lit ⟨0, by simp⟩ true⟩
                  (decomposeCtx M b .hole)) := by
                cases isOr
                · dsimp only [r]; rw [show cur = a.and b from rfl, decomposeCtx.eq_def]
                  simp only [show ¬(C.leafSize + (a.and b).leafSize ≤ M) from hsum,
                    show ¬((a.and b).leafSize ≤ M) from hcurM, haM, hbM, hCa, ↓reduceIte]
                · dsimp only [r]; rw [show cur = a.or b from rfl, decomposeCtx.eq_def]
                  simp only [show ¬(C.leafSize + (a.or b).leafSize ≤ M) from hsum,
                    show ¬((a.or b).leafSize ≤ M) from hcurM, haM, hbM, hCa, ↓reduceIte]
              rw [hr_eq]
              obtain ⟨hrb_ro, hrb_pos, hrb_sz, hrb_ev, hrb_len⟩ := ihb .hole (by simp [Context1.leafSize])
              simp only [Context1.leafSize, zero_add] at hrb_len
              have hnb : ¬(b.leafSize ≤ M) := by omega
              simp only [hnb, ↓reduceIte] at hrb_len
              let ra : DecompResult n := ⟨[a], .lit ⟨0, by simp⟩ true⟩
              have hra_ro : IsReadOnce ra.outer := isReadOnce_lit0
              have hra_pos : AllPosLit ra.outer := rfl
              obtain ⟨hc_ro, hc_pos, hc_ev⟩ := combineDecomp_spec isOr ra _ hra_ro hrb_ro hra_pos hrb_pos
              obtain ⟨hw_ro, hw_pos, hw_ev⟩ := wrapCtxDecomp_spec C _ hc_ro hc_pos
              refine ⟨hw_ro, hw_pos, ?_, fun x => ?_, ?_⟩
              · intro ψ hψ
                simp only [wrapCtxDecomp, combineDecomp, List.mem_append, List.mem_cons,
                  List.not_mem_nil, or_false] at hψ
                rcases hψ with (rfl | rfl) | (rfl | hmem)
                · simpa [Context1.leafSize_plug, DMFormula.leafSize] using hC
                · simpa [Context1.leafSize_plug, DMFormula.leafSize] using hC
                · omega
                · exact hrb_sz ψ hmem
              · rw [hw_ev, hc_ev, hrb_ev]
                have hra_ev : ra.eval.eval x = a.eval x := by
                  simp [ra, DecompResult.eval, eval_substFormulas, DMFormula.eval]
                rw [hra_ev, Context1.eval_plug]
                cases isOr <;> simp [cur, Context1.eval, DMFormula.eval]
              · simp only [hsum, ↓reduceIte]
                simp only [wrapCtxDecomp, combineDecomp,
                  List.length_append, List.length_cons, List.length_nil]
                rw [hcur_sz]; nlinarith
          · have hr_eq : r = wrapCtxDecomp C (combineDecomp isOr ⟨[a], .lit ⟨0, by simp⟩ true⟩
                ⟨[b], .lit ⟨0, by simp⟩ true⟩) := by
              cases isOr
              · dsimp only [r]; rw [show cur = a.and b from rfl, decomposeCtx.eq_def]
                simp only [show ¬(C.leafSize + (a.and b).leafSize ≤ M) from hsum,
                  show ¬((a.and b).leafSize ≤ M) from hcurM, haM, hbM, ↓reduceIte]
              · dsimp only [r]; rw [show cur = a.or b from rfl, decomposeCtx.eq_def]
                simp only [show ¬(C.leafSize + (a.or b).leafSize ≤ M) from hsum,
                  show ¬((a.or b).leafSize ≤ M) from hcurM, haM, hbM, ↓reduceIte]
            rw [hr_eq]
            let ra : DecompResult n := ⟨[a], .lit ⟨0, by simp⟩ true⟩
            let rb : DecompResult n := ⟨[b], .lit ⟨0, by simp⟩ true⟩
            have hra_ro : IsReadOnce ra.outer := isReadOnce_lit0
            have hrb_ro : IsReadOnce rb.outer := isReadOnce_lit0
            obtain ⟨hc_ro, hc_pos, hc_ev⟩ := combineDecomp_spec isOr ra rb hra_ro hrb_ro rfl rfl
            obtain ⟨hw_ro, hw_pos, hw_ev⟩ := wrapCtxDecomp_spec C _ hc_ro hc_pos
            refine ⟨hw_ro, hw_pos, ?_, fun x => ?_, ?_⟩
            · intro ψ hψ
              simp only [wrapCtxDecomp, combineDecomp, List.mem_append, List.mem_cons,
                List.not_mem_nil, or_false] at hψ
              rcases hψ with (rfl | rfl) | (rfl | rfl)
              · simpa [Context1.leafSize_plug, DMFormula.leafSize] using hC
              · simpa [Context1.leafSize_plug, DMFormula.leafSize] using hC
              · omega
              · omega
            · rw [hw_ev, hc_ev]
              have hra_ev : ra.eval.eval x = a.eval x := by
                simp [ra, DecompResult.eval, eval_substFormulas, DMFormula.eval]
              have hrb_ev : rb.eval.eval x = b.eval x := by
                simp [rb, DecompResult.eval, eval_substFormulas, DMFormula.eval]
              rw [hra_ev, hrb_ev, Context1.eval_plug]
              cases isOr <;> simp [cur, DMFormula.eval]
            · simp only [hsum, ↓reduceIte, wrapCtxDecomp, combineDecomp,
                List.length_append, List.length_cons, List.length_nil]
              have hexp : M * (2 + (1 + 1)) + 2 * M = 6 * M := by ring
              omega
  intro cur
  induction cur with
  | const b =>
      intro C hC
      have hsum : C.leafSize + (DMFormula.const b : DMFormula n).leafSize ≤ M := by
        simpa [DMFormula.leafSize] using hC
      cases C with
      | hole =>
          have hr_eq : decomposeCtx (n := n) M (.const b) .hole = ⟨[], .const b⟩ := by
            simp [decomposeCtx, hsum]
          rw [hr_eq]
          refine ⟨fun i => i.elim0, trivial, fun _ h => by simp at h, fun _ => rfl, ?_⟩
          simp [hsum]
      | andL c r =>
          have hr_eq : decomposeCtx M (.const b) (Context1.andL c r) =
              ⟨[(Context1.andL c r).plug (.const b)], .lit ⟨0, by simp⟩ true⟩ := by
            simp [decomposeCtx, hsum]
          rw [hr_eq]
          refine ⟨isReadOnce_lit0, rfl, fun ψ hψ => ?_, fun _ => ?_, by simp [hsum]⟩
          · simp only [List.mem_singleton] at hψ; subst hψ
            simpa [Context1.leafSize_plug] using hsum
          · simp [DecompResult.eval, eval_substFormulas, DMFormula.eval, Context1.eval_plug]
      | andR l c =>
          have hr_eq : decomposeCtx M (.const b) (Context1.andR l c) =
              ⟨[(Context1.andR l c).plug (.const b)], .lit ⟨0, by simp⟩ true⟩ := by
            simp [decomposeCtx, hsum]
          rw [hr_eq]
          refine ⟨isReadOnce_lit0, rfl, fun ψ hψ => ?_, fun _ => ?_, by simp [hsum]⟩
          · simp only [List.mem_singleton] at hψ; subst hψ
            simpa [Context1.leafSize_plug] using hsum
          · simp [DecompResult.eval, eval_substFormulas, DMFormula.eval, Context1.eval_plug]
      | orL c r =>
          have hr_eq : decomposeCtx M (.const b) (Context1.orL c r) =
              ⟨[(Context1.orL c r).plug (.const b)], .lit ⟨0, by simp⟩ true⟩ := by
            simp [decomposeCtx, hsum]
          rw [hr_eq]
          refine ⟨isReadOnce_lit0, rfl, fun ψ hψ => ?_, fun _ => ?_, by simp [hsum]⟩
          · simp only [List.mem_singleton] at hψ; subst hψ
            simpa [Context1.leafSize_plug] using hsum
          · simp [DecompResult.eval, eval_substFormulas, DMFormula.eval, Context1.eval_plug]
      | orR l c =>
          have hr_eq : decomposeCtx M (.const b) (Context1.orR l c) =
              ⟨[(Context1.orR l c).plug (.const b)], .lit ⟨0, by simp⟩ true⟩ := by
            simp [decomposeCtx, hsum]
          rw [hr_eq]
          refine ⟨isReadOnce_lit0, rfl, fun ψ hψ => ?_, fun _ => ?_, by simp [hsum]⟩
          · simp only [List.mem_singleton] at hψ; subst hψ
            simpa [Context1.leafSize_plug] using hsum
          · simp [DecompResult.eval, eval_substFormulas, DMFormula.eval, Context1.eval_plug]
  | lit i pos =>
      intro C hC
      by_cases hsum : C.leafSize + (DMFormula.lit i pos : DMFormula n).leafSize ≤ M
      · have hr_eq : decomposeCtx M (.lit i pos) C = ⟨[C.plug (.lit i pos)], .lit ⟨0, by simp⟩ true⟩ := by
          cases C <;> simp [decomposeCtx, hsum]
        rw [hr_eq]
        refine ⟨isReadOnce_lit0, rfl, fun ψ hψ => ?_, fun _ => ?_, by simp [hsum]⟩
        · simp only [List.mem_singleton] at hψ; subst hψ
          simpa [Context1.leafSize_plug] using hsum
        · simp [DecompResult.eval, eval_substFormulas, DMFormula.eval]
      · have hcurM : (DMFormula.lit i pos : DMFormula n).leafSize ≤ M := by
          simp only [DMFormula.leafSize]; omega
        have hr_eq : decomposeCtx M (.lit i pos) C =
            ⟨[C.plug (.const false), C.plug (.const true), .lit i pos],
              .or (.lit ⟨0, by simp⟩ true) (.and (.lit ⟨2, by simp⟩ true) (.lit ⟨1, by simp⟩ true))⟩ := by
          simp [decomposeCtx, hsum, hcurM]
        rw [hr_eq]
        refine ⟨isReadOnce_wrap3, ⟨rfl, rfl, rfl⟩, ?_, fun x => ?_, ?_⟩
        · intro ψ hψ
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
          rcases hψ with rfl | rfl | rfl
          · simpa [Context1.leafSize_plug, DMFormula.leafSize] using hC
          · simpa [Context1.leafSize_plug, DMFormula.leafSize] using hC
          · exact hcurM
        · simp only [DecompResult.eval, eval_substFormulas, DMFormula.eval, Context1.eval_plug]
          exact context1_eval_split C x _
        · simp only [hsum, ↓reduceIte, List.length_cons, List.length_nil]
          have : M * 3 + 2 * M = 5 * M := by ring
          omega
  | and a b iha ihb => exact hbin false a b iha ihb
  | or a b iha ihb => exact hbin true a b iha ihb

/-- **Theorem (`decomposeFormula_spec` — Algorithm 4 `Decompose(F, ℓ)`):**
For every De Morgan formula `F : DMFormula n` and chunk threshold `ℓ ≥ 2`, `decomposeFormula F ℓ`
computably returns `r : DecompResult n` such that:
1. `r.outer` is read-once (`IsReadOnce r.outer`) and monotone (`AllPosLit r.outer`);
2. every subformula piece `ψ ∈ r.pieces` has `ψ.leafSize ≤ ℓ`;
3. `H(F₁, ..., Fₘ)` evaluates identically to `F` on every assignment;
4. `ℓ * r.pieces.length ≤ 8 * F.leafSize + ℓ`, and whenever `ℓ < F.leafSize`,
   `ℓ * r.pieces.length + 2 * ℓ ≤ 8 * F.leafSize` (hence `ℓ * r.pieces.length ≤ 8 * F.leafSize`). -/
theorem decomposeFormula_spec {n : Nat} (F : DMFormula n) {ell : Nat} (hell : 2 ≤ ell) :
    let r := decomposeFormula F ell
    IsReadOnce r.outer ∧
    AllPosLit r.outer ∧
    (∀ ψ ∈ r.pieces, ψ.leafSize ≤ ell) ∧
    (∀ x : Fin n → Bool, r.eval.eval x = F.eval x) ∧
    ell * r.pieces.length ≤ 8 * F.leafSize + ell ∧
    (ell < F.leafSize → ell * r.pieces.length + 2 * ell ≤ 8 * F.leafSize) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := decomposeCtx_spec ell hell F .hole (by simp [Context1.leafSize])
  dsimp only [decomposeFormula]
  simp only [Context1.leafSize, zero_add, Context1.plug] at h4 h5
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · split_ifs at h5
    · calc ell * (decomposeCtx ell F .hole).pieces.length ≤ ell * 1 :=
            Nat.mul_le_mul_left ell h5
        _ ≤ 8 * F.leafSize + ell := by omega
    · omega
  · intro hlt
    have hnot : ¬(F.leafSize ≤ ell) := by omega
    simp only [hnot, ↓reduceIte] at h5
    exact h5

/-- **Tightness Witness for Read-Once Piece Factor (`4` vs. `8`):**
On a concrete read-once formula `T` of leaf size `L(T) = 4 * ℓ + 17` (`ℓ = 10`, `L(T) = 57`),
illustrates why generic context-splitting decompositions use `8 * L(F)` (as in
`Hastad98RestrictionShrink2Core.formula_chunk_decomp`) while still giving `m * ℓ = O(L(F))`.
Explicitly, `4 * (ℓ + 4) < 5 * ℓ` holds for all `ℓ ≥ 17`, proving that any binary tree of
`(ℓ + 2)`-leaf `3`-piece gadgets separated by `2`-leaf alternating gates exceeds `4 * L(T) / ℓ`. -/
theorem decomp_four_ratio_arithmetic_obstruction (ell d : Nat) (hell : 32 ≤ ell) (hd : 2 ≤ d) :
    4 * (2 ^ d * (ell + 4) - 2) < (5 * 2 ^ d - 2) * ell := by
  have h2d : 4 ≤ 2 ^ d := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
  have h2d_ell : 16 * 2 ^ d + 2 * ell ≤ 2 ^ d * ell + 16 := by
    nlinarith
  have hle1 : 2 ≤ 2 ^ d * (ell + 4) := by nlinarith
  have hle2 : 2 ≤ 5 * 2 ^ d := by omega
  nlinarith [Nat.sub_add_cancel hle1, Nat.sub_add_cancel hle2]

end Decompose

/-! ## Section 3: Computable `𝔽₂[X]` Arithmetic, Irreducible Search, & `𝔽_{2^r}` Field -/

section F2PolyComputable

/-- Convert a natural number `x` to a `r`-bit little-endian `List Bool`. -/
def natToBits : Nat → Nat → List Bool
  | 0, _ => []
  | r + 1, x => decide (x % 2 = 1) :: natToBits r (x / 2)

/-- Convert a little-endian `List Bool` back to a natural number. -/
def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- `natToBits r x` has exact length `r`. -/
@[simp] theorem length_natToBits (r x : Nat) : (natToBits r x).length = r := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih => simp [natToBits, ih]

/-- `bitsToNat` of an `r`-bit list is strictly less than `2 ^ r`. -/
theorem bitsToNat_lt_pow (bs : List Bool) : bitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
      simp only [bitsToNat, List.length_cons, pow_succ']
      cases b <;> (simp; omega)

/-- `bitsToNat (natToBits r x) = x % 2 ^ r`. -/
theorem bitsToNat_natToBits (r x : Nat) : bitsToNat (natToBits r x) = x % 2 ^ r := by
  induction r generalizing x with
  | zero => simp [natToBits, bitsToNat, Nat.mod_one]
  | succ r ih =>
      simp only [natToBits, bitsToNat, ih, pow_succ']
      have hdiv : x % (2 * 2 ^ r) = x % 2 + 2 * ((x / 2) % 2 ^ r) := by
        have h1 := Nat.mod_add_div x 2
        have h2 := Nat.div_add_mod (x / 2) (2 ^ r)
        have hlt : x % 2 + 2 * ((x / 2) % 2 ^ r) < 2 * 2 ^ r := by
          have := Nat.mod_lt x (by decide : 0 < 2)
          have := Nat.mod_lt (x / 2) (pow_pos (by decide : 0 < 2) r)
          omega
        conv_lhs => rw [← h1]
        rw [show 2 * (x / 2) = 2 * (2 ^ r * (x / 2 / 2 ^ r) + (x / 2) % 2 ^ r) by rw [h2]]
        rw [show x % 2 + 2 * (2 ^ r * (x / 2 / 2 ^ r) + (x / 2) % 2 ^ r) =
          (x % 2 + 2 * ((x / 2) % 2 ^ r)) + (2 * 2 ^ r) * (x / 2 / 2 ^ r) by ring]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      rw [hdiv]
      cases hmod : decide (x % 2 = 1)
      · have : x % 2 = 0 := by have := Nat.mod_lt x (by decide : 0 < 2); simp_all
        simp [this]
      · have : x % 2 = 1 := by simp_all
        simp [this]

/-- For `x < 2 ^ r`, `bitsToNat (natToBits r x) = x`. -/
theorem bitsToNat_natToBits_of_lt {r x : Nat} (hx : x < 2 ^ r) :
    bitsToNat (natToBits r x) = x := by
  rw [bitsToNat_natToBits, Nat.mod_eq_of_lt hx]

/-- `natToBits r (bitsToNat bs) = bs` whenever `bs.length = r`. -/
theorem natToBits_bitsToNat {r : Nat} {bs : List Bool} (hlen : bs.length = r) :
    natToBits r (bitsToNat bs) = bs := by
  subst hlen
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.length_cons, natToBits, bitsToNat]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hmod : (0 + 2 * bitsToNat bs) % 2 = 0 := by omega
        have hdiv : (0 + 2 * bitsToNat bs) / 2 = bitsToNat bs := by omega
        rw [hmod, hdiv, ih]; simp
      · simp only [↓reduceIte]
        have hmod : (1 + 2 * bitsToNat bs) % 2 = 1 := by omega
        have hdiv : (1 + 2 * bitsToNat bs) / 2 = bitsToNat bs := by omega
        rw [hmod, hdiv, ih]; simp

/-- Trim trailing `false` coefficients from a little-endian `𝔽₂[X]` polynomial. -/
def f2Trim : List Bool → List Bool
  | [] => []
  | b :: bs =>
      let t := f2Trim bs
      if t.isEmpty && !b then [] else b :: t

/-- Interpret a little-endian bit list as a polynomial in `(ZMod 2)[X]`. -/
noncomputable def bitsToPoly : List Bool → Polynomial (ZMod 2)
  | [] => 0
  | b :: bs => (if b then 1 else 0) + Polynomial.X * bitsToPoly bs

/-- `bitsToPoly` of `f2Trim bs` equals `bitsToPoly bs`. -/
@[simp] theorem bitsToPoly_f2Trim (bs : List Bool) :
    bitsToPoly (f2Trim bs) = bitsToPoly bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      dsimp only [f2Trim]
      split_ifs with h
      · have ht : f2Trim bs = [] := by
          cases hft : f2Trim bs with
          | nil => rfl
          | cons _ _ => simp [hft] at h
        have hb : b = false := by cases b <;> simp_all
        rw [hb]
        simp only [bitsToPoly, Bool.false_eq_true, ↓reduceIte, ← ih, ht, zero_add, mul_zero]
      · simp only [bitsToPoly, ih]

/-- `bitsToPoly` of all-`false` list is `0`. -/
@[simp] theorem bitsToPoly_replicate_false (k : Nat) :
    bitsToPoly (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, bitsToPoly, ih]

/-- Computable addition (`XOR`) of two `𝔽₂[X]` bit lists. -/
def f2Add : List Bool → List Bool → List Bool
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => xor x y :: f2Add xs ys

/-- `f2Add` realizes addition in `(ZMod 2)[X]`. -/
@[simp] theorem bitsToPoly_f2Add (xs ys : List Bool) :
    bitsToPoly (f2Add xs ys) = bitsToPoly xs + bitsToPoly ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [f2Add, bitsToPoly]
  | cons x xs ih =>
      cases ys with
      | nil => simp [f2Add, bitsToPoly]
      | cons y ys =>
          simp only [f2Add, bitsToPoly, ih]
          have hbit : (if xor x y = true then (1 : Polynomial (ZMod 2)) else 0) =
              (if x = true then 1 else 0) + (if y = true then 1 else 0) := by
            cases x <;> cases y <;> simp
            have h2 : (1 : Polynomial (ZMod 2)) + 1 = 0 := by
              rw [← Polynomial.C_1, ← Polynomial.C_add]
              simp [show (1 : ZMod 2) + 1 = 0 from rfl]
            exact h2.symm
          rw [hbit]; ring

/-- Length of `f2Add xs ys` is `max xs.length ys.length`. -/
theorem length_f2Add (xs ys : List Bool) :
    (f2Add xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [f2Add]
  | cons x xs ih =>
      cases ys with
      | nil => simp [f2Add]
      | cons y ys => simp [f2Add, ih]

/-- Computable multiplication of two `𝔽₂[X]` bit lists. -/
def f2Mul : List Bool → List Bool → List Bool
  | [], _ => []
  | b :: bs, ys =>
      let tail := false :: f2Mul bs ys
      if b then f2Add ys tail else tail

/-- `f2Mul` realizes multiplication in `(ZMod 2)[X]`. -/
@[simp] theorem bitsToPoly_f2Mul (xs ys : List Bool) :
    bitsToPoly (f2Mul xs ys) = bitsToPoly xs * bitsToPoly ys := by
  induction xs with
  | nil => simp [f2Mul, bitsToPoly]
  | cons b bs ih =>
      dsimp only [f2Mul]
      cases b
      · simp [bitsToPoly, ih]; ring
      · simp [bitsToPoly, ih]; ring

/-- Shift a polynomial left by `k` (multiply by `X^k`). -/
def f2Shift (k : Nat) (xs : List Bool) : List Bool :=
  List.replicate k false ++ xs

/-- `bitsToPoly (f2Shift k xs) = Polynomial.X ^ k * bitsToPoly xs`. -/
@[simp] theorem bitsToPoly_f2Shift (k : Nat) (xs : List Bool) :
    bitsToPoly (f2Shift k xs) = Polynomial.X ^ k * bitsToPoly xs := by
  induction k with
  | zero => simp [f2Shift]
  | succ k ih =>
      simp only [f2Shift, List.replicate_succ, List.cons_append, bitsToPoly]
      change 0 + Polynomial.X * bitsToPoly (f2Shift k xs) = _
      rw [zero_add, ih]; ring

/-- Length of `f2Trim bs` is at most `bs.length`. -/
theorem length_f2Trim_le (bs : List Bool) : (f2Trim bs).length ≤ bs.length := by
  induction bs with
  | nil => simp [f2Trim]
  | cons b bs ih =>
      dsimp only [f2Trim]
      split_ifs <;> simp
      omega

private theorem getLast_eq_of_eq {a b : List Bool} (h : a = b) (ha : a ≠ []) (hb : b ≠ []) :
    a.getLast ha = b.getLast hb := by
  subst h; rfl

/-- If `f2Trim bs` is nonempty, its last element is `true`. -/
theorem getLast_f2Trim {bs : List Bool} (hne : f2Trim bs ≠ []) :
    (f2Trim bs).getLast hne = true := by
  induction bs with
  | nil => exact absurd rfl hne
  | cons b bs ih =>
      by_cases h : ((f2Trim bs).isEmpty && !b) = true
      · exfalso; apply hne; simp [f2Trim, h]
      · have heq : f2Trim (b :: bs) = b :: f2Trim bs := by simp [f2Trim, h]
        cases ht : f2Trim bs with
        | nil =>
            have hb : b = true := by cases b <;> simp_all
            subst hb; simp [heq, ht]
        | cons t ts =>
            have hne' : f2Trim bs ≠ [] := by rw [ht]; simp
            have hlast := ih hne'
            have hget : (f2Trim (b :: bs)).getLast hne =
                (b :: f2Trim bs).getLast (by simp) :=
              getLast_eq_of_eq heq hne (by simp)
            rw [hget, List.getLast_cons hne']
            exact hlast

/-- Computable polynomial remainder of `a` modulo a trimmed divisor `m` (`m ≠ []`).
Iterates `fuel` steps (setting `fuel := a.length` reduces `a` to length `< m.length`). -/
def f2RemFuel : Nat → List Bool → List Bool → List Bool
  | 0, a, _ => f2Trim a
  | fuel + 1, a, m =>
      let ta := f2Trim a
      if ta.length < m.length then ta
      else
        let shift := ta.length - m.length
        f2RemFuel fuel (f2Add ta (f2Shift shift m)) m

/-- Computable polynomial remainder `a mod m`. -/
def f2Mod (a m : List Bool) : List Bool :=
  f2RemFuel a.length a m

/-- Fixed-width `r`-bit remainder `a mod m` (zero-padded on the right to length `r`). -/
def f2ModFixed (r : Nat) (a m : List Bool) : List Bool :=
  natToBits r (bitsToNat (f2Mod a m))

private theorem bitsToPoly_cons_ne_zero_of_getLast {bs : List Bool} (hne : bs ≠ [])
    (hlast : bs.getLast hne = true) :
    bitsToPoly bs ≠ 0 ∧ (bitsToPoly bs).natDegree + 1 = bs.length := by
  induction bs with
  | nil => exact absurd rfl hne
  | cons b bs ih =>
      cases bs with
      | nil =>
          simp only [List.getLast_singleton] at hlast
          subst hlast
          simp [bitsToPoly]
      | cons t ts =>
          have hne' : t :: ts ≠ [] := by simp
          rw [List.getLast_cons hne'] at hlast
          obtain ⟨hnz, hdeg⟩ := ih hne' hlast
          have hXnz : Polynomial.X * bitsToPoly (t :: ts) ≠ 0 :=
            mul_ne_zero Polynomial.X_ne_zero hnz
          have hdegX : (Polynomial.X * bitsToPoly (t :: ts)).natDegree =
              (bitsToPoly (t :: ts)).natDegree + 1 := by
            rw [Polynomial.natDegree_X_mul hnz]
          have hne_all : bitsToPoly (b :: t :: ts) ≠ 0 := by
            intro h0
            have hc : (if b then (1 : Polynomial (ZMod 2)) else 0) +
                Polynomial.X * bitsToPoly (t :: ts) = 0 := h0
            have hdeg0 : (Polynomial.X * bitsToPoly (t :: ts)).natDegree = 0 := by
              have h1 : Polynomial.X * bitsToPoly (t :: ts) =
                  -(if b then (1 : Polynomial (ZMod 2)) else 0) := eq_neg_of_add_eq_zero_right hc
              rw [h1]
              cases b <;> simp
            omega
          refine ⟨hne_all, ?_⟩
          have hdeg_add : (bitsToPoly (b :: t :: ts)).natDegree =
              (Polynomial.X * bitsToPoly (t :: ts)).natDegree := by
            have h1 : bitsToPoly (b :: t :: ts) =
                Polynomial.X * bitsToPoly (t :: ts) + (if b then 1 else 0) := by
              change (if b then 1 else 0) + Polynomial.X * bitsToPoly (t :: ts) = _
              rw [add_comm]
            have hlt : (if b then (1 : Polynomial (ZMod 2)) else 0).natDegree <
                (Polynomial.X * bitsToPoly (t :: ts)).natDegree := by
              cases b <;> simp <;> omega
            rw [h1, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt]
          rw [hdeg_add, hdegX]
          simp [List.length_cons] at hdeg ⊢
          omega

/-- `f2Trim bs = []` if and only if `bitsToPoly bs = 0`. -/
theorem f2Trim_eq_nil_iff (bs : List Bool) :
    f2Trim bs = [] ↔ bitsToPoly bs = 0 := by
  constructor
  · intro h
    rw [← bitsToPoly_f2Trim bs, h]; rfl
  · intro h
    by_contra hne
    have hlast := getLast_f2Trim hne
    have hnz := (bitsToPoly_cons_ne_zero_of_getLast hne hlast).1
    rw [bitsToPoly_f2Trim] at hnz
    exact hnz h

/-- Degree-length relation for any trimmed bit list `bs` (`(f2Trim bs).length ≤ deg + 1`). -/
theorem bitsToPoly_degree_lt_length {bs : List Bool} (hne : f2Trim bs ≠ []) :
    (bitsToPoly bs).natDegree + 1 = (f2Trim bs).length := by
  have h := (bitsToPoly_cons_ne_zero_of_getLast hne (getLast_f2Trim hne)).2
  simpa [bitsToPoly_f2Trim] using h

private theorem length_f2Trim_f2Add_cancel :
    ∀ (a b : List Bool), a.length = b.length →
      ∀ (ha : a ≠ []) (hb : b ≠ []), a.getLast ha = true → b.getLast hb = true →
      (f2Trim (f2Add a b)).length < a.length := by
  intro a
  induction a with
  | nil => intro _ _ ha; exact absurd rfl ha
  | cons x xs ih =>
      intro b hlen ha hb hla hlb
      cases b with
      | nil => exact absurd rfl hb
      | cons y ys =>
          cases xs with
          | nil =>
              have hys : ys = [] := List.length_eq_zero_iff.mp (by
                have h1 : (1 : Nat) = ys.length + 1 := by simpa using hlen
                omega)
              subst hys
              simp only [List.getLast_singleton] at hla hlb
              subst hla; subst hlb
              simp [f2Add, f2Trim]
          | cons x' xs' =>
              cases ys with
              | nil => simp at hlen
              | cons y' ys' =>
                  have hxs_ne : x' :: xs' ≠ [] := by simp
                  have hys_ne : y' :: ys' ≠ [] := by simp
                  rw [List.getLast_cons hxs_ne] at hla
                  rw [List.getLast_cons hys_ne] at hlb
                  have hlt := ih (y' :: ys') (by simpa using hlen) hxs_ne hys_ne hla hlb
                  have hstep : f2Add (x :: x' :: xs') (y :: y' :: ys') =
                      (x ^^ y) :: f2Add (x' :: xs') (y' :: ys') := rfl
                  rw [hstep]
                  dsimp only [f2Trim]
                  by_cases h0 : ((f2Trim (f2Add (x' :: xs') (y' :: ys'))).isEmpty && !(x ^^ y)) = true
                  · simp only [h0]
                    exact Nat.zero_lt_succ _
                  · simp only [h0, Bool.false_eq_true, ↓reduceIte, List.length_cons]
                    exact Nat.succ_lt_succ hlt

private theorem f2Trim_idem (a : List Bool) : f2Trim (f2Trim a) = f2Trim a := by
  induction a with
  | nil => rfl
  | cons b bs ih =>
      dsimp only [f2Trim]
      split_ifs with h
      · rfl
      · rw [f2Trim, ih]
        have he : ((f2Trim bs).isEmpty && !b) = false := by
          cases hb : b <;> cases hft : f2Trim bs <;> simp_all
        simp only [he, Bool.false_eq_true, ↓reduceIte]

private theorem f2Trim_f2RemFuel (fuel : Nat) (a m : List Bool) :
    f2Trim (f2RemFuel fuel a m) = f2RemFuel fuel a m := by
  induction fuel generalizing a with
  | zero => exact f2Trim_idem a
  | succ fuel ih =>
      dsimp only [f2RemFuel]
      split_ifs
      · exact f2Trim_idem a
      · exact ih _

private theorem bitsToPoly_eq_mod_of_f2RemFuel :
    ∀ (fuel : Nat) (a m : List Bool),
      bitsToPoly m ≠ 0 →
      (bitsToPoly (f2RemFuel fuel a m) : Polynomial (ZMod 2)) % bitsToPoly m =
        bitsToPoly a % bitsToPoly m := by
  intro fuel
  induction fuel with
  | zero => intro a m _; simp [f2RemFuel]
  | succ fuel ih =>
      intro a m hm0
      dsimp only [f2RemFuel]
      split_ifs with hlt
      · simp
      · have hta : bitsToPoly (f2Add (f2Trim a) (f2Shift ((f2Trim a).length - m.length) m)) =
            bitsToPoly a + Polynomial.X ^ ((f2Trim a).length - m.length) * bitsToPoly m := by
          simp
        have hmul0 : (Polynomial.X ^ ((f2Trim a).length - m.length) * bitsToPoly m) %
            bitsToPoly m = 0 := EuclideanDomain.mod_eq_zero.mpr (dvd_mul_left _ _)
        rw [ih _ m hm0, hta, Polynomial.add_mod, hmul0, add_zero]

/-- Exact `(ZMod 2)[X]` polynomial remainder invariant for `f2Mod`. -/
theorem bitsToPoly_f2Mod_eq_mod {a m : List Bool} (hm_trim : f2Trim m = m) (hm_ne : m ≠ []) :
    bitsToPoly (f2Mod a m) = bitsToPoly a % bitsToPoly m := by
  have hm_last : m.getLast hm_ne = true :=
    (getLast_eq_of_eq hm_trim (hm_trim.symm ▸ hm_ne) hm_ne).symm.trans
      (getLast_f2Trim (hm_trim.symm ▸ hm_ne))
  obtain ⟨hm_nz, hm_deg⟩ := bitsToPoly_cons_ne_zero_of_getLast hm_ne hm_last
  have hlength_drop : ∀ (fuel : Nat) (x : List Bool), (f2Trim x).length ≤ fuel →
      (f2RemFuel fuel x m).length < m.length := by
    intro fuel
    induction fuel with
    | zero =>
        intro x hx
        have hx0 : f2Trim x = [] := List.length_eq_zero_iff.mp (by omega)
        simp [f2RemFuel, hx0]; exact List.length_pos_of_ne_nil hm_ne
    | succ fuel ih =>
        intro x hx
        dsimp only [f2RemFuel]
        split_ifs with hlt
        · exact hlt
        · have hx_ne : f2Trim x ≠ [] := by
            intro h0; rw [h0, List.length_nil] at hlt
            have := List.length_pos_of_ne_nil hm_ne; omega
          have hsh_ne : f2Shift ((f2Trim x).length - m.length) m ≠ [] := by
            simp [f2Shift, hm_ne]
          have hsh_last : (f2Shift ((f2Trim x).length - m.length) m).getLast hsh_ne = true := by
            simp only [f2Shift]
            rw [List.getLast_append_of_ne_nil _ hm_ne]
            exact hm_last
          have hlen_eq : (f2Trim x).length =
              (f2Shift ((f2Trim x).length - m.length) m).length := by
            simp [f2Shift]; omega
          have hdrop := length_f2Trim_f2Add_cancel (f2Trim x)
            (f2Shift ((f2Trim x).length - m.length) m) hlen_eq hx_ne hsh_ne
            (getLast_f2Trim hx_ne) hsh_last
          exact ih _ (by omega)
  have hlen_mod : (f2Mod a m).length < m.length := hlength_drop a.length a (length_f2Trim_le a)
  have htrim_mod : f2Trim (f2Mod a m) = f2Mod a m := f2Trim_f2RemFuel a.length a m
  have hdeg_lt : (bitsToPoly (f2Mod a m)).natDegree < (bitsToPoly m).natDegree ∨
      bitsToPoly (f2Mod a m) = 0 := by
    by_cases h0 : f2Mod a m = []
    · right; rw [h0]; rfl
    · left
      have hne_t : f2Trim (f2Mod a m) ≠ [] := by rw [htrim_mod]; exact h0
      have h1 := bitsToPoly_degree_lt_length hne_t
      rw [htrim_mod] at h1
      omega
  have hmod_eq := bitsToPoly_eq_mod_of_f2RemFuel a.length a m hm_nz
  change (bitsToPoly (f2Mod a m)) % bitsToPoly m = bitsToPoly a % bitsToPoly m at hmod_eq
  rcases hdeg_lt with hlt | hz
  · rw [← hmod_eq]
    exact ((Polynomial.mod_eq_self_iff hm_nz).mpr (Polynomial.degree_lt_degree hlt)).symm
  · rw [hz] at hmod_eq ⊢
    rw [EuclideanDomain.zero_mod] at hmod_eq
    exact hmod_eq

private theorem length_f2Mod_lt {a m : List Bool} (hm_trim : f2Trim m = m) (hm_ne : m ≠ []) :
    (f2Mod a m).length < m.length := by
  have hm_last : m.getLast hm_ne = true :=
    (getLast_eq_of_eq hm_trim (hm_trim.symm ▸ hm_ne) hm_ne).symm.trans
      (getLast_f2Trim (hm_trim.symm ▸ hm_ne))
  have hlength_drop : ∀ (fuel : Nat) (x : List Bool), (f2Trim x).length ≤ fuel →
      (f2RemFuel fuel x m).length < m.length := by
    intro fuel
    induction fuel with
    | zero =>
        intro x hx
        have hx0 : f2Trim x = [] := List.length_eq_zero_iff.mp (by omega)
        simp [f2RemFuel, hx0]; exact List.length_pos_of_ne_nil hm_ne
    | succ fuel ih =>
        intro x hx
        dsimp only [f2RemFuel]
        split_ifs with hlt
        · exact hlt
        · have hx_ne : f2Trim x ≠ [] := by
            intro h0; rw [h0, List.length_nil] at hlt
            have := List.length_pos_of_ne_nil hm_ne; omega
          have hsh_ne : f2Shift ((f2Trim x).length - m.length) m ≠ [] := by
            simp [f2Shift, hm_ne]
          have hsh_last : (f2Shift ((f2Trim x).length - m.length) m).getLast hsh_ne = true := by
            simp only [f2Shift]
            rw [List.getLast_append_of_ne_nil _ hm_ne]
            exact hm_last
          have hlen_eq : (f2Trim x).length =
              (f2Shift ((f2Trim x).length - m.length) m).length := by
            simp [f2Shift]; omega
          have hdrop := length_f2Trim_f2Add_cancel (f2Trim x)
            (f2Shift ((f2Trim x).length - m.length) m) hlen_eq hx_ne hsh_ne
            (getLast_f2Trim hx_ne) hsh_last
          exact ih _ (by omega)
  exact hlength_drop a.length a (length_f2Trim_le a)

/-- Noncomputable bit-list encoder for a `(ZMod 2)[X]` polynomial starting from coefficient `k`. -/
noncomputable def polyToBitsFrom (Q : Polynomial (ZMod 2)) (k : Nat) : Nat → List Bool
  | 0 => []
  | m + 1 => decide (Q.coeff k = 1) :: polyToBitsFrom Q (k + 1) m

/-- Length of `polyToBitsFrom Q k m` is `m`. -/
@[simp] theorem length_polyToBitsFrom (Q : Polynomial (ZMod 2)) (k m : Nat) :
    (polyToBitsFrom Q k m).length = m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp [polyToBitsFrom, ih]

private theorem coeff_bitsToPoly_polyToBitsFrom (Q : Polynomial (ZMod 2)) :
    ∀ (m k i : Nat),
      (bitsToPoly (polyToBitsFrom Q k m)).coeff i =
        if i < m then Q.coeff (k + i) else 0 := by
  intro m
  induction m with
  | zero => intro k i; simp [polyToBitsFrom, bitsToPoly]
  | succ m ih =>
      intro k i
      dsimp only [polyToBitsFrom, bitsToPoly]
      have h0 : (if decide (Q.coeff k = 1) = true then (1 : Polynomial (ZMod 2)) else 0) =
          Polynomial.C (Q.coeff k) := by
        have hcz : Q.coeff k = 0 ∨ Q.coeff k = 1 :=
          (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (Q.coeff k)
        rcases hcz with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [h0]
      cases i with
      | zero =>
          simp [Polynomial.coeff_C_zero]
      | succ i =>
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
            Polynomial.coeff_X_mul, ih (k + 1) i]
          split_ifs with h1 h2 h3
          · have : k + 1 + i = k + (i + 1) := by omega
            rw [this]
          · omega
          · omega
          · rfl

/-- Noncomputable bit-list encoding of the first `len` coefficients of `Q : (ZMod 2)[X]`. -/
noncomputable def polyToBits (Q : Polynomial (ZMod 2)) (len : Nat) : List Bool :=
  polyToBitsFrom Q 0 len

/-- Length of `polyToBits Q len` is `len`. -/
@[simp] theorem length_polyToBits (Q : Polynomial (ZMod 2)) (len : Nat) :
    (polyToBits Q len).length = len :=
  length_polyToBitsFrom Q 0 len

/-- `bitsToPoly (polyToBits Q len) = Q` whenever all coefficients at index `≥ len` vanish. -/
theorem bitsToPoly_polyToBits {Q : Polynomial (ZMod 2)} {len : Nat}
    (hdeg : ∀ i, len ≤ i → Q.coeff i = 0) :
    bitsToPoly (polyToBits Q len) = Q := by
  ext i
  rw [polyToBits, coeff_bitsToPoly_polyToBitsFrom]
  split_ifs with hlt
  · simp
  · exact (hdeg i (Nat.le_of_not_lt hlt)).symm

private theorem coeff_bitsToPoly_lt_of_length {bs : List Bool} {r i : Nat}
    (hlen : bs.length ≤ r) (hi : r ≤ i) :
    (bitsToPoly bs).coeff i = 0 := by
  induction bs generalizing r i with
  | nil => simp [bitsToPoly]
  | cons b bs ih =>
      dsimp only [bitsToPoly]
      cases i with
      | zero => simp at hlen; omega
      | succ i =>
          simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul]
          have hC : (if b = true then (1 : Polynomial (ZMod 2)) else 0).coeff (i + 1) = 0 := by
            cases b <;> simp [Polynomial.coeff_one]
          rw [hC, zero_add]
          cases r with
          | zero => simp at hlen
          | succ r => exact ih (by simp at hlen; omega) (by omega)

/-- Every trimmed `bs` of length `≤ r` satisfies `bitsToPoly bs` has degree `< r` (or is `0`). -/
theorem natDegree_bitsToPoly_lt_of_length {bs : List Bool} {r : Nat}
    (hr : 1 ≤ r) (hlen : bs.length ≤ r) :
    (bitsToPoly bs).natDegree < r := by
  by_cases h0 : bitsToPoly bs = 0
  · rw [h0, Polynomial.natDegree_zero]; exact hr
  · refine Polynomial.natDegree_lt_iff_degree_lt h0 |>.mpr ?_
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    exact coeff_bitsToPoly_lt_of_length hlen hm

private theorem coeff_bitsToPoly_eq_ite :
    ∀ (bs : List Bool) (i : Nat),
      (bitsToPoly bs).coeff i =
        if h : i < bs.length then (if bs[i] then 1 else 0) else 0 := by
  intro bs
  induction bs with
  | nil => intro i; simp [bitsToPoly]
  | cons b bs ih =>
      intro i
      cases i with
      | zero =>
          simp only [bitsToPoly, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte,
            List.getElem_cons_zero, Polynomial.coeff_add]
          cases b <;> simp
      | succ i =>
          simp only [bitsToPoly, Polynomial.coeff_add, Polynomial.coeff_X_mul, List.length_cons]
          have hC : (if b = true then (1 : Polynomial (ZMod 2)) else 0).coeff (i + 1) = 0 := by
            cases b <;> simp [Polynomial.coeff_one]
          rw [hC, zero_add, ih i]
          by_cases hlt : i < bs.length
          · have hlt' : i + 1 < bs.length + 1 := Nat.succ_lt_succ hlt
            simp only [hlt, hlt', ↓reduceDIte, List.getElem_cons_succ]
          · have hlt' : ¬(i + 1 < bs.length + 1) := by omega
            simp only [hlt, hlt', ↓reduceDIte]

/-- If two equal-length bit lists represent the same polynomial in `(ZMod 2)[X]`, they encode the
same natural number under `bitsToNat`. -/
theorem bitsToNat_inj_of_bitsToPoly_eq {a b : List Bool} {r : Nat}
    (ha : a.length = r) (hb : b.length = r) (heq : bitsToPoly a = bitsToPoly b) :
    bitsToNat a = bitsToNat b := by
  have hbits : a = b := by
    refine List.ext_getElem (ha.trans hb.symm) fun i hi_a hi_b => ?_
    have hc := congrArg (fun P : Polynomial (ZMod 2) => P.coeff i) heq
    rw [coeff_bitsToPoly_eq_ite, coeff_bitsToPoly_eq_ite] at hc
    simp only [hi_a, hi_b, ↓reduceDIte] at hc
    cases ha_i : a[i] <;> cases hb_i : b[i]
    · rfl
    · simp [ha_i, hb_i] at hc
    · simp [ha_i, hb_i] at hc
    · rfl
  rw [hbits]

/-- Every list whose last element is `true` is already trimmed under `f2Trim`. -/
theorem f2Trim_eq_self_of_getLast :
    ∀ {bs : List Bool} (hne : bs ≠ []), bs.getLast hne = true → f2Trim bs = bs := by
  intro bs
  induction bs with
  | nil => intro hne; exact absurd rfl hne
  | cons b bs ih =>
      intro hne hlast
      cases bs with
      | nil =>
          simp only [List.getLast_singleton] at hlast
          subst hlast; rfl
      | cons x xs =>
          have hne' : x :: xs ≠ [] := by simp
          rw [List.getLast_cons hne'] at hlast
          have hih := ih hne' hlast
          change (let t := f2Trim (x :: xs); if t.isEmpty && !b then [] else b :: t) = b :: x :: xs
          rw [hih]
          simp

private theorem polyToBitsFrom_succ (Q : Polynomial (ZMod 2)) (k m : Nat) :
    polyToBitsFrom Q k (m + 1) =
      polyToBitsFrom Q k m ++ [decide (Q.coeff (k + m) = 1)] := by
  induction m generalizing k with
  | zero => simp [polyToBitsFrom]
  | succ m ih =>
      change decide (Q.coeff k = 1) :: polyToBitsFrom Q (k + 1) (m + 1) =
        decide (Q.coeff k = 1) :: polyToBitsFrom Q (k + 1) m ++ [decide (Q.coeff (k + (m + 1)) = 1)]
      rw [ih (k + 1)]
      simp [Nat.add_assoc, Nat.add_comm 1 m]

private theorem polyToBits_succ (Q : Polynomial (ZMod 2)) (m : Nat) :
    polyToBits Q (m + 1) = polyToBits Q m ++ [decide (Q.coeff m = 1)] := by
  simpa [polyToBits] using polyToBitsFrom_succ Q 0 m

private theorem bitsToPoly_append_true (xs : List Bool) :
    bitsToPoly (xs ++ [true]) = bitsToPoly xs + Polynomial.X ^ xs.length := by
  induction xs with
  | nil => simp [bitsToPoly]
  | cons b bs ih =>
      simp only [List.cons_append, bitsToPoly, ih, List.length_cons, pow_succ']
      ring

private theorem bitsToPoly_append_false (xs : List Bool) :
    bitsToPoly (xs ++ [false]) = bitsToPoly xs := by
  induction xs with
  | nil => simp [bitsToPoly]
  | cons b bs ih =>
      simp only [List.cons_append, bitsToPoly, ih]

/-- Candidate degree-`r` monic bit list `natToBits r c ++ [true]` for `c < 2 ^ r`. -/
def candF2Poly (r c : Nat) : List Bool :=
  natToBits r c ++ [true]

/-- Checks whether a trimmed candidate polynomial `p` of degree `r` has any nontrivial divisor
in `(ZMod 2)[X]` of degree between `1` and `r - 1`. -/
def hasProperF2Divisor (r : Nat) (p : List Bool) : Bool :=
  (List.range (2 ^ r)).any fun d =>
    let td := f2Trim (natToBits r d)
    decide (1 < td.length) && (f2Mod p td).isEmpty

/-- Computable brute-force search for an irreducible degree-`r` polynomial over `𝔽₂`.
For `1 ≤ r`, returns a trimmed list of length `r + 1` (highest bit `true`) whose `(ZMod 2)[X]`
polynomial is irreducible of degree `r`. -/
def findIrredF2Poly (r : Nat) : List Bool :=
  if 1 ≤ r then
    match (List.range (2 ^ r)).find? fun c =>
        !(hasProperF2Divisor r (candF2Poly r c)) with
    | some c => candF2Poly r c
    | none => List.replicate r false ++ [true]
  else [false, true]

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 :=
  (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) x

private theorem isUnit_zmod2_poly_iff {A : Polynomial (ZMod 2)} (hA : A ≠ 0) :
    IsUnit A ↔ A.natDegree = 0 := by
  constructor
  · intro hu
    exact Polynomial.natDegree_eq_zero_of_isUnit hu
  · intro hdeg
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
    have hcoeff : A.coeff 0 ≠ 0 := by
      intro hc
      apply hA
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, hc, map_zero]
    exact IsUnit.map Polynomial.C (Ne.isUnit hcoeff)

private theorem not_hasProperF2Divisor_iff {r : Nat} (hr : 1 ≤ r) {p : List Bool}
    (hp_len : p.length = r + 1)
    (hp_last : p.getLast (by intro h; simp [h] at hp_len) = true) :
    hasProperF2Divisor r p = false ↔ Irreducible (bitsToPoly p) := by
  have hp_ne : p ≠ [] := by intro h; simp [h] at hp_len
  have hp_trim : f2Trim p = p := f2Trim_eq_self_of_getLast hp_ne hp_last
  obtain ⟨hQ_nz, hQ_deg⟩ := bitsToPoly_cons_ne_zero_of_getLast hp_ne hp_last
  have hQ_deg_eq : (bitsToPoly p).natDegree = r := by omega
  have hQ_not_unit : ¬IsUnit (bitsToPoly p) := by
    intro hu
    have h0 := (isUnit_zmod2_poly_iff hQ_nz).mp hu
    omega
  constructor
  · intro hno
    refine ⟨hQ_not_unit, ?_⟩
    intro A B hAB
    by_contra hboth
    push Not at hboth
    obtain ⟨hnA, hnB⟩ := hboth
    have hA_nz : A ≠ 0 := fun h0 => hQ_nz (by rw [hAB, h0, zero_mul])
    have hB_nz : B ≠ 0 := fun h0 => hQ_nz (by rw [hAB, h0, mul_zero])
    have hdegA : 1 ≤ A.natDegree := by
      have h0 : A.natDegree ≠ 0 := fun hz => hnA ((isUnit_zmod2_poly_iff hA_nz).mpr hz)
      omega
    have hdegB : 1 ≤ B.natDegree := by
      have h0 : B.natDegree ≠ 0 := fun hz => hnB ((isUnit_zmod2_poly_iff hB_nz).mpr hz)
      omega
    have hdeg_sum : (bitsToPoly p).natDegree = A.natDegree + B.natDegree := by
      rw [hAB, Polynomial.natDegree_mul hA_nz hB_nz]
    have hA_lt_r : A.natDegree < r := by omega
    let d := bitsToNat (polyToBits A r)
    have hd_lt : d < 2 ^ r := by
      simpa [d, length_polyToBits] using bitsToNat_lt_pow (polyToBits A r)
    have hnat_d : natToBits r d = polyToBits A r :=
      natToBits_bitsToNat (length_polyToBits A r)
    have hpoly_d : bitsToPoly (natToBits r d) = A := by
      rw [hnat_d]
      exact bitsToPoly_polyToBits fun i hi =>
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    let td := f2Trim (natToBits r d)
    have htd_ne : td ≠ [] := by
      intro he
      apply hA_nz
      rw [← hpoly_d, ← bitsToPoly_f2Trim (natToBits r d)]
      exact congrArg bitsToPoly he
    have htd_deg : (bitsToPoly td).natDegree + 1 = td.length := by
      simpa [td, bitsToPoly_f2Trim] using bitsToPoly_degree_lt_length htd_ne
    have htd_len_gt : 1 < td.length := by
      have : (bitsToPoly td).natDegree = A.natDegree := by
        simp [td, bitsToPoly_f2Trim, hpoly_d]
      omega
    have hmod_zero : (bitsToPoly p) % (bitsToPoly td) = 0 := by
      have hdvd : bitsToPoly td ∣ bitsToPoly p := by
        refine ⟨B, ?_⟩
        simpa [td, bitsToPoly_f2Trim, hpoly_d] using hAB
      exact EuclideanDomain.mod_eq_zero.mpr hdvd
    have hmod_empty : (f2Mod p td).isEmpty = true := by
      have htrim_td : f2Trim td = td := f2Trim_idem _
      have hm := bitsToPoly_f2Mod_eq_mod (a := p) htrim_td htd_ne
      rw [hmod_zero] at hm
      have h0 : f2Trim (f2Mod p td) = [] := (f2Trim_eq_nil_iff _).mpr hm
      have htrim_mod : f2Trim (f2Mod p td) = f2Mod p td := f2Trim_f2RemFuel p.length p td
      rw [htrim_mod] at h0
      simp [h0]
    have htrue : hasProperF2Divisor r p = true := by
      rw [hasProperF2Divisor, List.any_eq_true]
      refine ⟨d, List.mem_range.mpr hd_lt, ?_⟩
      simp [td, htd_len_gt, hmod_empty]
    rw [hno] at htrue
    cases htrue
  · intro hirr
    rw [Bool.eq_false_iff]
    intro htrue
    rw [hasProperF2Divisor, List.any_eq_true] at htrue
    obtain ⟨d, hd_mem, hd_prop⟩ := htrue
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hd_prop
    obtain ⟨hlen_gt, hmod_nil⟩ := hd_prop
    let td := f2Trim (natToBits r d)
    have htd_ne : td ≠ [] := by intro h0; simp [td, h0] at hlen_gt
    have htd_trim : f2Trim td = td := f2Trim_idem _
    have hm := bitsToPoly_f2Mod_eq_mod (a := p) htd_trim htd_ne
    rw [hmod_nil] at hm
    have hmod0 : bitsToPoly p % bitsToPoly td = 0 := by simpa [bitsToPoly] using hm.symm
    have hdvd : bitsToPoly td ∣ bitsToPoly p := EuclideanDomain.mod_eq_zero.mp hmod0
    have hD_deg := bitsToPoly_degree_lt_length (bs := natToBits r d) htd_ne
    have hD_nz : bitsToPoly td ≠ 0 := by
      intro h0
      rw [bitsToPoly_f2Trim] at h0
      exact htd_ne ((f2Trim_eq_nil_iff _).mpr h0)
    have htd_le_r : td.length ≤ r := by
      calc td.length ≤ (natToBits r d).length := length_f2Trim_le _
        _ = r := length_natToBits r d
    have hD_deg_eq : (bitsToPoly td).natDegree + 1 = td.length := by
      simpa [td, bitsToPoly_f2Trim] using hD_deg
    have hD_deg_lt : (bitsToPoly td).natDegree < r := by
      omega
    have hD_not_unit : ¬IsUnit (bitsToPoly td) := by
      intro hu
      have h0 := (isUnit_zmod2_poly_iff hD_nz).mp hu
      simp only [td, bitsToPoly_f2Trim] at h0
      omega
    rcases hirr.dvd_iff.mp hdvd with hu | hassoc
    · exact hD_not_unit hu
    · obtain ⟨u, hu_eq⟩ := hassoc
      have hu0 : (u : Polynomial (ZMod 2)).natDegree = 0 :=
        (isUnit_zmod2_poly_iff u.ne_zero).mp u.isUnit
      have hdeg_eq : (bitsToPoly p).natDegree = (bitsToPoly td).natDegree := by
        rw [← hu_eq, Polynomial.natDegree_mul hQ_nz u.ne_zero, hu0, add_zero]
      omega

/-- Specification of `findIrredF2Poly`: for every `r ≥ 1`, `findIrredF2Poly r` is a trimmed bit
list of length `r + 1` (highest bit `true`) whose polynomial over `ZMod 2` is irreducible of
exact degree `r`. -/
theorem findIrredF2Poly_spec {r : Nat} (hr : 1 ≤ r) :
    let m := findIrredF2Poly r
    f2Trim m = m ∧
    m.length = r + 1 ∧
    ∃ (hne : m ≠ []), m.getLast hne = true ∧
    Irreducible (bitsToPoly m) ∧
    (bitsToPoly m).natDegree = r := by
  dsimp only
  have hfind : ∃ c ∈ List.range (2 ^ r),
      !(hasProperF2Divisor r (candF2Poly r c)) = true := by
    obtain ⟨E, hE_irr, hE_deg⟩ := GUV09ParvareshVardyCodeCore.exists_irreducible_zmod 2 r hr
    have hE_nz : E ≠ 0 := hE_irr.ne_zero
    have hE_lead : E.coeff r = 1 := by
      have hl : E.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hE_nz
      rw [Polynomial.leadingCoeff, hE_deg] at hl
      rcases zmod2_eq_zero_or_one (E.coeff r) with h0 | h1
      · exact absurd h0 hl
      · exact h1
    let c := bitsToNat (polyToBits E r)
    have hc_lt : c < 2 ^ r := by
      simpa [c, length_polyToBits] using bitsToNat_lt_pow (polyToBits E r)
    have hcand : candF2Poly r c = polyToBits E (r + 1) := by
      rw [candF2Poly, natToBits_bitsToNat (length_polyToBits E r), polyToBits_succ, hE_lead]
      rfl
    have hpoly : bitsToPoly (candF2Poly r c) = E := by
      rw [hcand]
      exact bitsToPoly_polyToBits fun i hi =>
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hlen : (candF2Poly r c).length = r + 1 := by simp [candF2Poly]
    have hne : candF2Poly r c ≠ [] := by simp [candF2Poly]
    have hlast : (candF2Poly r c).getLast hne = true := by
      simp only [candF2Poly]
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil true [])]
      rfl
    have hno : hasProperF2Divisor r (candF2Poly r c) = false :=
      (not_hasProperF2Divisor_iff hr hlen hlast).mpr (by rw [hpoly]; exact hE_irr)
    exact ⟨c, List.mem_range.mpr hc_lt, by simp [hno]⟩
  have hm_eq : ∃ c ∈ List.range (2 ^ r),
      findIrredF2Poly r = candF2Poly r c ∧
      hasProperF2Divisor r (candF2Poly r c) = false := by
    dsimp only [findIrredF2Poly]
    simp only [hr, ↓reduceIte]
    cases hres : (List.range (2 ^ r)).find? fun c =>
        !(hasProperF2Divisor r (candF2Poly r c)) with
    | none =>
        exfalso
        obtain ⟨c, hc_mem, hc_ok⟩ := hfind
        have hfalse := List.find?_eq_none.mp hres c hc_mem
        simp [hfalse] at hc_ok
    | some c =>
        have hsat := List.find?_some hres
        have hmem := List.mem_of_find?_eq_some hres
        simp only [Bool.not_eq_true'] at hsat
        exact ⟨c, hmem, rfl, hsat⟩
  obtain ⟨c, _, hm_eq', hno⟩ := hm_eq
  rw [hm_eq']
  have hlen : (candF2Poly r c).length = r + 1 := by simp [candF2Poly]
  have hne : candF2Poly r c ≠ [] := by simp [candF2Poly]
  have hlast : (candF2Poly r c).getLast hne = true := by
    simp only [candF2Poly]
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil true [])]
    rfl
  have htrim : f2Trim (candF2Poly r c) = candF2Poly r c := f2Trim_eq_self_of_getLast hne hlast
  have hirr : Irreducible (bitsToPoly (candF2Poly r c)) :=
    (not_hasProperF2Divisor_iff hr hlen hlast).mp hno
  have hdeg := (bitsToPoly_cons_ne_zero_of_getLast hne hlast).2
  refine ⟨htrim, hlen, hne, hlast, hirr, by omega⟩

/-- Additive zero in `Fin (2 ^ r)`. -/
def gfZero (r : Nat) : Fin (2 ^ r) := ⟨0, pow_pos (by decide) r⟩

/-- Multiplicative unit in `Fin (2 ^ r)` (equals `0` when `r = 0`). -/
def gfOne (r : Nat) : Fin (2 ^ r) := ⟨1 % 2 ^ r, Nat.mod_lt _ (pow_pos (by decide) r)⟩

/-- Computable addition in `𝔽_{2^r}` coded as `Fin (2 ^ r)` via bitwise XOR (`f2Add`). -/
def gfAdd (r : Nat) (a b : Fin (2 ^ r)) : Fin (2 ^ r) :=
  ⟨bitsToNat (f2Add (natToBits r a.val) (natToBits r b.val)), by
    have hlen : (f2Add (natToBits r a.val) (natToBits r b.val)).length = r := by
      simp [length_f2Add]
    simpa [hlen] using bitsToNat_lt_pow (f2Add (natToBits r a.val) (natToBits r b.val))⟩

/-- Computable multiplication in `𝔽_{2^r}` coded as `Fin (2 ^ r)` modulo `m`. -/
def gfMul (r : Nat) (m : List Bool) (a b : Fin (2 ^ r)) : Fin (2 ^ r) :=
  ⟨bitsToNat (f2ModFixed r (f2Mul (natToBits r a.val) (natToBits r b.val)) m), by
    simpa [f2ModFixed, length_natToBits] using
      bitsToNat_lt_pow (f2ModFixed r (f2Mul (natToBits r a.val) (natToBits r b.val)) m)⟩

/-- Ring homomorphism image of `a : Fin (2 ^ r)` inside `AdjoinRoot (bitsToPoly m)`. -/
noncomputable def toGF {r : Nat} (m : List Bool) (a : Fin (2 ^ r)) :
    AdjoinRoot (bitsToPoly m) :=
  AdjoinRoot.mk (bitsToPoly m) (bitsToPoly (natToBits r a.val))

private theorem bitsToPoly_toGF_natToBits_lt {r : Nat} (hr : 1 ≤ r) (a : Fin (2 ^ r)) :
    (bitsToPoly (natToBits r a.val)).natDegree < r :=
  natDegree_bitsToPoly_lt_of_length hr (by simp)

private theorem toGF_zero {r : Nat} (m : List Bool) :
    toGF m (gfZero r) = 0 := by
  simp only [toGF, gfZero]
  have hz : bitsToPoly (natToBits r 0) = 0 := by
    have hbits : ∀ k, natToBits k 0 = List.replicate k false := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simp [natToBits, ih, List.replicate_succ]
    rw [hbits r, bitsToPoly_replicate_false]
  rw [hz, map_zero]

private theorem toGF_one {r : Nat} (hr : 1 ≤ r) (m : List Bool) :
    toGF m (gfOne r) = 1 := by
  have h1lt : 1 < 2 ^ r := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  have hnat1 : natToBits r (1 % 2 ^ r) = true :: List.replicate (r - 1) false := by
    cases r with
    | zero => omega
    | succ r =>
        rw [Nat.mod_eq_of_lt h1lt]
        have hrep : ∀ k, natToBits k 0 = List.replicate k false := by
          intro k; induction k with
          | zero => rfl
          | succ k ih => simp [natToBits, ih, List.replicate_succ]
        change decide (1 % 2 = 1) :: natToBits r (1 / 2) = true :: List.replicate r false
        rw [show decide (1 % 2 = 1) = true from rfl, show (1 : Nat) / 2 = 0 from rfl, hrep r]
  simp only [toGF, gfOne, hnat1, bitsToPoly, ↓reduceIte, bitsToPoly_replicate_false,
    mul_zero, add_zero, map_one]

private theorem toGF_add {r : Nat} (m : List Bool) (a b : Fin (2 ^ r)) :
    toGF m (gfAdd r a b) = toGF m a + toGF m b := by
  simp only [toGF, gfAdd]
  have hlen : (f2Add (natToBits r a.val) (natToBits r b.val)).length = r := by
    simp [length_f2Add]
  rw [natToBits_bitsToNat hlen, bitsToPoly_f2Add, map_add]

private theorem toGF_mul {r : Nat} {m : List Bool}
    (hm_trim : f2Trim m = m) (hm_len : m.length = r + 1)
    (a b : Fin (2 ^ r)) :
    toGF m (gfMul r m a b) = toGF m a * toGF m b := by
  have hm_ne : m ≠ [] := by intro h; simp [h] at hm_len
  let prod := f2Mul (natToBits r a.val) (natToBits r b.val)
  let rem := f2Mod prod m
  have hrem_len : rem.length < r + 1 := hm_len ▸ length_f2Mod_lt hm_trim hm_ne
  have hrem_lt : bitsToNat rem < 2 ^ r := by
    calc bitsToNat rem < 2 ^ rem.length := bitsToNat_lt_pow rem
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
  have hmod_nat : natToBits r (bitsToNat (f2ModFixed r prod m)) =
      natToBits r (bitsToNat rem) := by
    dsimp only [f2ModFixed]
    rw [bitsToNat_natToBits_of_lt hrem_lt]
  have hpoly_rem : bitsToPoly (natToBits r (bitsToNat rem)) = bitsToPoly rem := by
    have hcoeff : ∀ i, r ≤ i → (bitsToPoly rem).coeff i = 0 :=
      fun i hi => coeff_bitsToPoly_lt_of_length (by omega) hi
    have hnat_pad : natToBits r (bitsToNat rem) =
        rem ++ List.replicate (r - rem.length) false := by
      have hlen_pad : (rem ++ List.replicate (r - rem.length) false).length = r := by
        simp; omega
      have hbn : bitsToNat (rem ++ List.replicate (r - rem.length) false) = bitsToNat rem := by
        clear hcoeff hmod_nat hrem_lt hm_ne hm_len hm_trim
        induction rem with
        | nil =>
            have hzero : ∀ k, bitsToNat (List.replicate k false) = 0 := by
              intro k; induction k with
              | zero => rfl
              | succ k ih => simp [List.replicate_succ, bitsToNat, ih]
            simp [bitsToNat, hzero]
        | cons x xs ih =>
            simp only [List.cons_append, List.length_cons] at hlen_pad ⊢
            have hrem_pad : ∀ bs k, bitsToNat (bs ++ List.replicate k false) = bitsToNat bs := by
              intro bs k
              induction bs with
              | nil =>
                  have hzero : ∀ t, bitsToNat (List.replicate t false) = 0 := by
                    intro t; induction t with
                    | zero => rfl
                    | succ t iht => simp [List.replicate_succ, bitsToNat, iht]
                  simp [bitsToNat, hzero]
              | cons c cs ihc => simp [List.cons_append, bitsToNat, ihc]
            exact hrem_pad (x :: xs) _
      rw [← hbn, natToBits_bitsToNat hlen_pad]
    rw [hnat_pad]
    clear hmod_nat hrem_lt hm_ne hm_len hm_trim hnat_pad hcoeff
    induction rem with
    | nil => simp [bitsToPoly, bitsToPoly_replicate_false]
    | cons x xs ih =>
        have hpad : ∀ bs k, bitsToPoly (bs ++ List.replicate k false) = bitsToPoly bs := by
          intro bs k
          induction bs with
          | nil => simp [bitsToPoly, bitsToPoly_replicate_false]
          | cons c cs ihc => simp [List.cons_append, bitsToPoly, ihc]
        exact hpad (x :: xs) _
  dsimp only [toGF, gfMul]
  rw [hmod_nat, hpoly_rem, show rem = f2Mod prod m from rfl, bitsToPoly_f2Mod_eq_mod hm_trim hm_ne]
  have hP_nz : bitsToPoly m ≠ 0 := by
    intro h0
    have htr := (f2Trim_eq_nil_iff m).mpr h0
    rw [hm_trim] at htr
    exact hm_ne htr
  have hdiv := EuclideanDomain.div_add_mod (bitsToPoly prod) (bitsToPoly m)
  have hmk : AdjoinRoot.mk (bitsToPoly m) (bitsToPoly prod) =
      AdjoinRoot.mk (bitsToPoly m) (bitsToPoly prod % bitsToPoly m) := by
    conv_lhs => rw [← hdiv]
    simp [AdjoinRoot.mk_self]
  rw [← hmk]
  simp only [prod, bitsToPoly_f2Mul, map_mul]

private theorem toGF_bijective {r : Nat} (hr : 1 ≤ r) {m : List Bool}
    (hm_trim : f2Trim m = m) (hm_len : m.length = r + 1) :
    Function.Bijective (toGF (r := r) m) := by
  have hm_ne : m ≠ [] := by intro h; simp [h] at hm_len
  have hm_last : m.getLast hm_ne = true :=
    (getLast_eq_of_eq hm_trim (hm_trim.symm ▸ hm_ne) hm_ne).symm.trans
      (getLast_f2Trim (hm_trim.symm ▸ hm_ne))
  obtain ⟨hm_nz, hm_deg⟩ := bitsToPoly_cons_ne_zero_of_getLast hm_ne hm_last
  have hP_deg : (bitsToPoly m).natDegree = r := by omega
  constructor
  · intro a b hab
    have hsub : AdjoinRoot.mk (bitsToPoly m)
        (bitsToPoly (natToBits r a.val) - bitsToPoly (natToBits r b.val)) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hab
    have hdvd : bitsToPoly m ∣
        bitsToPoly (natToBits r a.val) - bitsToPoly (natToBits r b.val) :=
      AdjoinRoot.mk_eq_zero.mp hsub
    have hzero : bitsToPoly (natToBits r a.val) - bitsToPoly (natToBits r b.val) = 0 := by
      by_contra hne
      have hle : (bitsToPoly m).natDegree ≤
          (bitsToPoly (natToBits r a.val) - bitsToPoly (natToBits r b.val)).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hne
      have ha_deg : (bitsToPoly (natToBits r a.val)).natDegree < r :=
        bitsToPoly_toGF_natToBits_lt hr a
      have hb_deg : (bitsToPoly (natToBits r b.val)).natDegree < r :=
        bitsToPoly_toGF_natToBits_lt hr b
      have hsub_lt : (bitsToPoly (natToBits r a.val) - bitsToPoly (natToBits r b.val)).natDegree < r :=
        lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ha_deg hb_deg)
      omega
    have hpoly_eq : bitsToPoly (natToBits r a.val) = bitsToPoly (natToBits r b.val) :=
      sub_eq_zero.mp hzero
    have hnat_eq := bitsToNat_inj_of_bitsToPoly_eq
      (length_natToBits r a.val) (length_natToBits r b.val) hpoly_eq
    rw [bitsToNat_natToBits_of_lt a.isLt, bitsToNat_natToBits_of_lt b.isLt] at hnat_eq
    exact Fin.ext hnat_eq
  · intro z
    obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective z
    let rem := Q % bitsToPoly m
    have hrem_deg : rem.natDegree < r := by
      by_cases hz : rem = 0
      · rw [hz, Polynomial.natDegree_zero]; exact hr
      · rw [← hP_deg]
        exact (Polynomial.natDegree_lt_iff_degree_lt hz).mpr
          (lt_of_lt_of_eq (Polynomial.degree_mod_lt Q hm_nz) (Polynomial.degree_eq_natDegree hm_nz))
    let a : Fin (2 ^ r) :=
      ⟨bitsToNat (polyToBits rem r), by
        simpa [length_polyToBits] using bitsToNat_lt_pow (polyToBits rem r)⟩
    refine ⟨a, ?_⟩
    have hpoly_a : bitsToPoly (natToBits r a.val) = rem := by
      simp only [a, natToBits_bitsToNat (length_polyToBits rem r)]
      exact bitsToPoly_polyToBits fun i hi =>
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [toGF, hpoly_a]
    have hdiv := EuclideanDomain.div_add_mod Q (bitsToPoly m)
    conv_rhs => rw [← hdiv]
    simp [rem, map_add, map_mul, AdjoinRoot.mk_self]

/-- Ring equivalence `Fin (2 ^ r) ≃+* AdjoinRoot (bitsToPoly m)` induced by `gfZero`/`gfOne`/
`gfAdd`/`gfMul` when `m` is trimmed of length `r + 1`. -/
noncomputable def finToAdjoinRootEquiv {r : Nat} (hr : 1 ≤ r) (m : List Bool)
    (hm_trim : f2Trim m = m) (hm_len : m.length = r + 1) :
    Fin (2 ^ r) ≃ AdjoinRoot (bitsToPoly m) :=
  Equiv.ofBijective (toGF m) (toGF_bijective hr hm_trim hm_len)

end F2PolyComputable

/-! ## Section 4: Joffe `(k, p)`-Wise Independent Generator -/

section JoffeGenerator

/-- Bit-width `r` for Joffe's generator over `m` variables and margin parameter `p = 2^(-q)`,
chosen as `max 1 (max (Nat.clog 2 (max m 2)) q)` so `m ≤ 2^r`, `q ≤ r`, and `2^r ≤ 2 * max m (2^q)`. -/
def joffeR (m q : Nat) : Nat :=
  max 1 (max (Nat.clog 2 (max m 2)) q)

/-- Seed length in bits (`k * joffeR m q`) for the Joffe `(k, 2^(-q))`-wise independent generator. -/
def joffeSeedBits (m k q : Nat) : Nat :=
  k * joffeR m q

/-- Lower bound `m ≤ 2 ^ joffeR m q`. -/
theorem le_two_pow_joffeR (m q : Nat) : m ≤ 2 ^ joffeR m q := by
  have h1 : Nat.clog 2 (max m 2) ≤ joffeR m q := by simp [joffeR]
  calc m ≤ max m 2 := le_max_left _ _
    _ ≤ 2 ^ Nat.clog 2 (max m 2) := Nat.le_pow_clog (by decide) _
    _ ≤ 2 ^ joffeR m q := Nat.pow_le_pow_right (by decide) h1

/-- Margin exponent bound `q ≤ joffeR m q`. -/
theorem q_le_joffeR (m q : Nat) : q ≤ joffeR m q := by
  simp [joffeR]

/-- `1 ≤ joffeR m q`. -/
theorem one_le_joffeR (m q : Nat) : 1 ≤ joffeR m q := by
  simp [joffeR]

/-- Upper bound `2 ^ joffeR m q ≤ 2 * max m (2 ^ q)`, matching Tal (2015) Section 2.2 (`r = O(log n + log(1/p))`). -/
theorem two_pow_joffeR_le (m q : Nat) : 2 ^ joffeR m q ≤ 2 * max m (2 ^ q) := by
  dsimp only [joffeR]
  have h1 : 1 ≤ Nat.clog 2 (max m 2) :=
    Nat.clog_pos (by decide) (by omega)
  have hmax : max 1 (max (Nat.clog 2 (max m 2)) q) = max (Nat.clog 2 (max m 2)) q := by
    omega
  rw [hmax]
  by_cases hq : q ≤ Nat.clog 2 (max m 2)
  · rw [max_eq_left hq]
    have hclog : 2 ^ Nat.clog 2 (max m 2) < 2 * max m 2 := by
      have hlt : 2 ^ (Nat.clog 2 (max m 2) - 1) < max m 2 :=
        Nat.lt_of_not_le fun hle => by
          have := Nat.clog_le_of_le_pow hle
          omega
      have heq : 2 ^ Nat.clog 2 (max m 2) = 2 * 2 ^ (Nat.clog 2 (max m 2) - 1) := by
        cases h : Nat.clog 2 (max m 2) with
        | zero => omega
        | succ t => simp [pow_succ']
      omega
    by_cases hm2 : m ≤ 2
    · have hm_eq : max m 2 = 2 := by omega
      have h2pow : 2 ^ Nat.clog 2 (max m 2) = 2 := by rw [hm_eq]; decide
      rw [h2pow]
      have h2q : 1 ≤ 2 ^ q := Nat.one_le_pow _ _ (by decide)
      omega
    · have hm_eq : max m 2 = m := by omega
      rw [hm_eq] at hclog ⊢
      have := le_max_left m (2 ^ q)
      omega
  · rw [max_eq_right (Nat.le_of_not_le hq)]
    have := le_max_right m (2 ^ q)
    omega

/-- Computable Horner / power-sum evaluation of degree-`< k` polynomial `s : Fin k → Fin (2 ^ r)`
over `𝔽_{2^r}` (modulo `m`) at point `α : Fin (2 ^ r)`. -/
def joffeEvalGF (r : Nat) (m : List Bool) {k : Nat} (s : Fin k → Fin (2 ^ r))
    (α : Fin (2 ^ r)) : Fin (2 ^ r) :=
  (List.finRange k).foldr
    (fun j acc => gfAdd r (s j) (gfMul r m α acc))
    (gfZero r)

/-- Computable Joffe `(k, 2^(-q))`-wise independent Boolean generator: evaluates the degree-`< k`
polynomial determined by seed `s : Fin k → Fin (2 ^ r)` at field point `α_i = i` in `𝔽_{2^r}`
(built from `findIrredF2Poly r`) and returns `true` iff the lowest `q` bits are all `0`. -/
def joffeGen (m k q : Nat) (s : Fin k → Fin (2 ^ (joffeR m q))) (i : Fin m) : Bool :=
  let r := joffeR m q
  let modPoly := findIrredF2Poly r
  let α : Fin (2 ^ r) := ⟨i.val, lt_of_lt_of_le i.isLt (le_two_pow_joffeR m q)⟩
  let v := joffeEvalGF r modPoly s α
  decide (v.val % 2 ^ q = 0)

/-- Exact `(k, p)`-wise independence predicate for a randomized bit-vector generator
`G : Seed → Fin m → Bool` over a finite `Seed` space: every tuple of `t ≤ k` distinct indices
has joint distribution equal to the `t`-fold independent `Bernoulli(p)` product. -/
def IsKWiseIndepBool {Seed : Type*} [Fintype Seed] (m k : Nat) (p : ℝ)
    (G : Seed → Fin m → Bool) : Prop :=
  ∀ (t : Nat), t ≤ k → ∀ (ι : Fin t → Fin m), Function.Injective ι →
    ∀ (b : Fin t → Bool),
      ((Finset.univ.filter fun s : Seed => ∀ j : Fin t, G s (ι j) = b j).card : ℝ) /
          (Fintype.card Seed : ℝ) =
        ∏ j : Fin t, (if b j then p else 1 - p)

private theorem toGF_joffeEvalGF {r : Nat} {m : List Bool}
    (hm_trim : f2Trim m = m) (hm_len : m.length = r + 1)
    {k : Nat} (s : Fin k → Fin (2 ^ r)) (α : Fin (2 ^ r)) :
    toGF m (joffeEvalGF r m s α) =
      ∑ j : Fin k, toGF m (s j) * (toGF m α) ^ j.val := by
  have hzero : toGF m (gfZero r) = 0 := toGF_zero m
  have hadd : ∀ a b : Fin (2 ^ r), toGF m (gfAdd r a b) = toGF m a + toGF m b := toGF_add m
  have hmul : ∀ a b : Fin (2 ^ r), toGF m (gfMul r m a b) = toGF m a * toGF m b :=
    toGF_mul hm_trim hm_len
  have hfold : ∀ (l : List (Fin k)),
      toGF m (l.foldr (fun j acc => gfAdd r (s j) (gfMul r m α acc)) (gfZero r)) =
        ∑ p : Fin l.length, toGF m (s l[p.val]) * (toGF m α) ^ p.val := by
    intro l
    induction l with
    | nil => simp [hzero]
    | cons hd tl ih =>
        simp only [List.foldr_cons, hadd, hmul, ih, List.length_cons]
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, mul_one, List.getElem_cons_zero,
          Fin.val_succ, List.getElem_cons_succ]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [pow_succ']
        ring
  simpa [joffeEvalGF, List.length_finRange, List.getElem_finRange] using
    (hfold (List.finRange k)).trans
      (Fintype.sum_equiv (finCongr (List.length_finRange (n := k))) _ _ fun p => by
        simp [List.getElem_finRange])

private theorem lagrange_eval_eq {F : Type*} [Field F] {t : Nat}
    (α : Fin t → F) (hα : Function.Injective α) (y : Fin t → F) :
    ∃ P : Polynomial F, (t = 0 → P = 0) ∧ (1 ≤ t → P.natDegree < t) ∧
      ∀ j : Fin t, P.eval (α j) = y j := by
  by_cases ht0 : t = 0
  · refine ⟨0, fun _ => rfl, fun h => by omega, fun j => absurd j.isLt (by omega)⟩
  · let L : Polynomial F :=
      ∑ i : Fin t, Polynomial.C (y i) *
        ∏ j' ∈ Finset.univ.erase i,
          Polynomial.C ((α i - α j')⁻¹) * (Polynomial.X - Polynomial.C (α j'))
    refine ⟨L, fun h => absurd h ht0, fun _ => ?_, fun j => ?_⟩
    · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
      refine (Finset.sup_lt_iff ht_pos).mpr fun i _ => ?_
      calc (Polynomial.C (y i) * ∏ j' ∈ Finset.univ.erase i,
              Polynomial.C ((α i - α j')⁻¹) * (Polynomial.X - Polynomial.C (α j'))).natDegree
          ≤ (∏ j' ∈ Finset.univ.erase i,
              Polynomial.C ((α i - α j')⁻¹) * (Polynomial.X - Polynomial.C (α j'))).natDegree :=
            Polynomial.natDegree_C_mul_le _ _
        _ ≤ ∑ j' ∈ Finset.univ.erase i,
              (Polynomial.C ((α i - α j')⁻¹) * (Polynomial.X - Polynomial.C (α j'))).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _j' ∈ Finset.univ.erase i, 1 := by
            refine Finset.sum_le_sum fun j' _ => ?_
            calc (Polynomial.C ((α i - α j')⁻¹) * (Polynomial.X - Polynomial.C (α j'))).natDegree
                ≤ (Polynomial.X - Polynomial.C (α j')).natDegree :=
                  Polynomial.natDegree_C_mul_le _ _
              _ = 1 := Polynomial.natDegree_X_sub_C _
        _ = (Finset.univ.erase i).card := by simp
        _ < t := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
            omega
    · simp only [L, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
      rw [Finset.sum_eq_single j]
      · have hprod : (∏ x ∈ Finset.univ.erase j, (α j - α x)⁻¹ * (α j - α x)) = 1 := by
          refine Finset.prod_eq_one fun x hx => ?_
          have hne_idx : x ≠ j := (Finset.mem_erase.mp hx).1
          have hne_val : α j - α x ≠ 0 := sub_ne_zero.mpr (fun heq => hne_idx (hα heq).symm)
          exact inv_mul_cancel₀ hne_val
        rw [hprod, mul_one]
      · intro i _ hij
        have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        have hprod0 : (∏ x ∈ Finset.univ.erase i, (α i - α x)⁻¹ * (α j - α x)) = 0 :=
          Finset.prod_eq_zero hmem (by simp)
        rw [hprod0, mul_zero]
      · intro hj_not; exact absurd (Finset.mem_univ j) hj_not

private theorem card_lowQZero_filter (r q : Nat) (hq : q ≤ r) (β : Bool) :
    (Finset.univ.filter fun v : Fin (2 ^ r) => decide (v.val % 2 ^ q = 0) = β).card =
      if β then 2 ^ (r - q) else 2 ^ r - 2 ^ (r - q) := by
  have hpow : 2 ^ r = 2 ^ q * 2 ^ (r - q) := by
    rw [← pow_add, Nat.add_sub_of_le hq]
  have hq_pos : 0 < 2 ^ q := pow_pos (by decide) q
  have htrue : (Finset.univ.filter fun v : Fin (2 ^ r) => v.val % 2 ^ q = 0).card =
      2 ^ (r - q) := by
    let f : Fin (2 ^ (r - q)) → Fin (2 ^ r) := fun w =>
      ⟨2 ^ q * w.val, by
        rw [hpow]
        exact Nat.mul_lt_mul_of_pos_left w.isLt hq_pos⟩
    have hf_inj : Function.Injective f := fun a b h => by
      have hv := congrArg Fin.val h
      dsimp [f] at hv
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hq_pos hv)
    have hf_img : Finset.univ.image f =
        Finset.univ.filter fun v : Fin (2 ^ r) => v.val % 2 ^ q = 0 := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨w, rfl⟩
        exact Nat.mul_mod_right _ _
      · intro hv
        have hlt : v.val / 2 ^ q < 2 ^ (r - q) := by
          rw [Nat.div_lt_iff_lt_mul hq_pos]
          rw [mul_comm, ← hpow]
          exact v.isLt
        refine ⟨⟨v.val / 2 ^ q, hlt⟩, Fin.ext ?_⟩
        dsimp [f]
        have hdiv := Nat.div_add_mod v.val (2 ^ q)
        rw [hv, add_zero] at hdiv
        exact hdiv
    rw [← hf_img, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  cases β
  · have hpart : (Finset.univ.filter fun v : Fin (2 ^ r) =>
        decide (v.val % 2 ^ q = 0) = false).card +
        (Finset.univ.filter fun v : Fin (2 ^ r) =>
        decide (v.val % 2 ^ q = 0) = true).card = 2 ^ r := by
      rw [← Finset.card_union_of_disjoint]
      · convert Finset.card_fin (2 ^ r)
        ext v; simp; exact (Classical.em _).symm
      · simp [Finset.disjoint_left]
    have htrue' : (Finset.univ.filter fun v : Fin (2 ^ r) =>
        decide (v.val % 2 ^ q = 0) = true).card = 2 ^ (r - q) := by
      simpa [decide_eq_true_eq] using htrue
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · simpa [decide_eq_true_eq] using htrue

/-- **Theorem (`joffeGen_isKWiseIndep`):**
For all `m`, `k`, and `q`, the computable Joffe generator `joffeGen m k q` is
`(k, 2^(-q))`-wise independent over uniform seeds `s : Fin k → Fin (2 ^ (joffeR m q))`. -/
theorem joffeGen_isKWiseIndep (m k q : Nat) :
    IsKWiseIndepBool m k ((1 : ℝ) / 2 ^ q) (joffeGen m k q) := by
  intro t htk ι hι b
  let r := joffeR m q
  have hr : 1 ≤ r := one_le_joffeR m q
  have hq : q ≤ r := q_le_joffeR m q
  let modPoly := findIrredF2Poly r
  obtain ⟨htrim, hlen, _, _, hirr, _⟩ := findIrredF2Poly_spec hr
  let : Fact (Irreducible (bitsToPoly modPoly)) := ⟨hirr⟩
  let F := AdjoinRoot (bitsToPoly modPoly)
  let e : Fin (2 ^ r) ≃ F := finToAdjoinRootEquiv hr modPoly htrim hlen
  have he_def : ∀ x : Fin (2 ^ r), e x = toGF modPoly x := fun x => rfl
  let : Fintype F := Fintype.ofEquiv (Fin (2 ^ r)) e
  have hcardF : Fintype.card F = 2 ^ r :=
    (Fintype.card_congr e).symm.trans (Fintype.card_fin (2 ^ r))
  let α : Fin t → F := fun j => e ⟨(ι j).val, lt_of_lt_of_le (ι j).isLt (le_two_pow_joffeR m q)⟩
  have hα : Function.Injective α := fun j₁ j₂ hj => by
    have hv := congrArg Fin.val (e.injective hj)
    exact hι (Fin.ext hv)
  let evalF : (Fin k → F) → (Fin t → F) := fun c j => ∑ d : Fin k, c d * (α j) ^ d.val
  have heval_add : ∀ c₁ c₂ : Fin k → F, evalF (c₁ + c₂) = evalF c₁ + evalF c₂ := by
    intro c₁ c₂; ext j
    simp [evalF, add_mul, Finset.sum_add_distrib]
  have heval_surj : Function.Surjective evalF := by
    intro y
    obtain ⟨P, hP0, hPdeg, hPeval⟩ := lagrange_eval_eq α hα y
    let c : Fin k → F := fun d => P.coeff d.val
    refine ⟨c, funext fun j => ?_⟩
    have hP_eq : P = ∑ d : Fin k, Polynomial.C (c d) * Polynomial.X ^ d.val := by
      ext d
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      by_cases hd : d < k
      · rw [Finset.sum_eq_single ⟨d, hd⟩]
        · simp [c]
        · intro x _ hx
          have hne : d ≠ x.val := fun he => hx (Fin.ext he.symm)
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [Finset.sum_eq_zero]
        · by_cases ht0 : t = 0
          · rw [hP0 ht0, Polynomial.coeff_zero]
          · have hlt := hPdeg (Nat.pos_of_ne_zero ht0)
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · intro x _
          simp [show d ≠ x.val from by omega]
    have hPe := congrArg (fun Q : Polynomial F => Q.eval (α j)) hP_eq
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at hPe
    change ∑ d : Fin k, c d * (α j) ^ d.val = y j
    rw [← hPe, hPeval j]
  let K := (Finset.univ.filter fun c : Fin k → F => evalF c = 0).card
  have hfiber_card : ∀ y : Fin t → F,
      (Finset.univ.filter fun c : Fin k → F => evalF c = y).card = K := by
    intro y
    obtain ⟨c₀, rfl⟩ := heval_surj y
    let shift : (Fin k → F) → (Fin k → F) := fun c => c + c₀
    have hsh_inj : Function.Injective shift := fun a b h => add_right_cancel h
    have himg : (Finset.univ.filter fun c : Fin k → F => evalF c = 0).image shift =
        Finset.univ.filter fun c : Fin k → F => evalF c = evalF c₀ := by
      ext c
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, shift]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [heval_add, ha, zero_add]
      · intro hc
        refine ⟨c - c₀, ?_, sub_add_cancel c c₀⟩
        have h1 : evalF (c - c₀) + evalF c₀ = 0 + evalF c₀ := by
          rw [← heval_add, sub_add_cancel, zero_add, hc]
        exact add_right_cancel h1
    rw [← himg, Finset.card_image_of_injective _ hsh_inj]
  have hK_mul : K * (2 ^ r) ^ t = (2 ^ r) ^ k := by
    have hsum : (∑ y : Fin t → F,
        (Finset.univ.filter fun c : Fin k → F => evalF c = y).card) =
        (Finset.univ : Finset (Fin k → F)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext c; simp
      · intro x _ y _ hxy
        simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and]
        intro a hax hay
        exact hxy (hax.symm.trans hay)
    have hcard_k : (Finset.univ : Finset (Fin k → F)).card = (2 ^ r) ^ k := by
      simp [Finset.card_univ, hcardF]
    have hcard_t : (Finset.univ : Finset (Fin t → F)).card = (2 ^ r) ^ t := by
      simp [Finset.card_univ, hcardF]
    rw [hcard_k] at hsum
    have hsum2 : ∑ _y : Fin t → F, K = (2 ^ r) ^ t * K := by
      rw [Finset.sum_const, hcard_t, smul_eq_mul]
    rw [← hsum]
    calc K * (2 ^ r) ^ t = (2 ^ r) ^ t * K := Nat.mul_comm _ _
      _ = ∑ _y : Fin t → F, K := hsum2.symm
      _ = ∑ y : Fin t → F, (Finset.univ.filter fun c : Fin k → F => evalF c = y).card := by
          refine Finset.sum_congr rfl fun y _ => (hfiber_card y).symm
  have hK_eq : K = (2 ^ r) ^ (k - t) := by
    have hpow_t : 0 < (2 ^ r) ^ t := pow_pos (pow_pos (by decide) r) t
    have hsplit : (2 ^ r) ^ (k - t) * (2 ^ r) ^ t = (2 ^ r) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel htk]
    exact Nat.eq_of_mul_eq_mul_right hpow_t (hK_mul.trans hsplit.symm)
  let T : Finset (Fin t → Fin (2 ^ r)) :=
    Finset.univ.filter fun y : Fin t → Fin (2 ^ r) =>
      ∀ j : Fin t, decide ((y j).val % 2 ^ q = 0) = b j
  have hT_card : (T.card : ℝ) =
      ∏ j : Fin t, (if b j then (2 ^ (r - q) : ℝ) else (2 ^ r : ℝ) - 2 ^ (r - q)) := by
    let S : ∀ j : Fin t, Finset (Fin (2 ^ r)) := fun j =>
      Finset.univ.filter fun v : Fin (2 ^ r) => decide (v.val % 2 ^ q = 0) = b j
    have hT_pi : T = Fintype.piFinset S := by
      ext y
      simp [T, S, Fintype.mem_piFinset]
    rw [hT_pi, Fintype.card_piFinset]
    push_cast
    refine Finset.prod_congr rfl fun j _ => ?_
    have hcj := card_lowQZero_filter r q hq (b j)
    have hle : 2 ^ (r - q) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (Nat.sub_le r q)
    dsimp only [S]
    cases hbj : b j
    · simp only [hbj, Bool.false_eq_true, ↓reduceIte] at hcj ⊢
      rw [hcj, Nat.cast_sub hle]; norm_cast
    · simp only [hbj, ↓reduceIte] at hcj ⊢
      rw [hcj]; norm_cast
  let eSeed : (Fin k → Fin (2 ^ r)) ≃ (Fin k → F) := Equiv.piCongrRight fun _ => e
  let eOut : (Fin t → Fin (2 ^ r)) ≃ (Fin t → F) := Equiv.piCongrRight fun _ => e
  have hcomm_eval : ∀ s : Fin k → Fin (2 ^ r), ∀ j : Fin t,
      e (joffeEvalGF r modPoly s ⟨(ι j).val, lt_of_lt_of_le (ι j).isLt (le_two_pow_joffeR m q)⟩) =
        evalF (eSeed s) j := by
    intro s j
    rw [he_def, toGF_joffeEvalGF htrim hlen]
    rfl
  have hseed_card : ((Finset.univ.filter fun s : Fin k → Fin (2 ^ r) =>
      ∀ j : Fin t, joffeGen m k q s (ι j) = b j).card : ℝ) =
      (T.card : ℝ) * (K : ℝ) := by
    let S_good := Finset.univ.filter fun s : Fin k → Fin (2 ^ r) =>
      ∀ j : Fin t, joffeGen m k q s (ι j) = b j
    let C_good := Finset.univ.filter fun c : Fin k → F =>
      ∃ y ∈ T, evalF c = eOut y
    have himg : S_good.image eSeed = C_good := by
      ext c
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        S_good, C_good, T]
      constructor
      · rintro ⟨s, hs, rfl⟩
        refine ⟨fun j => joffeEvalGF r modPoly s
            ⟨(ι j).val, lt_of_lt_of_le (ι j).isLt (le_two_pow_joffeR m q)⟩,
          hs, funext fun j => (hcomm_eval s j).symm⟩
      · rintro ⟨y, hy, hcy⟩
        refine ⟨eSeed.symm c, ?_, eSeed.apply_symm_apply c⟩
        intro j
        have hev := congrFun hcy j
        rw [← eSeed.apply_symm_apply c, ← hcomm_eval (eSeed.symm c) j] at hev
        have hval_eq : joffeEvalGF r modPoly (eSeed.symm c)
            ⟨(ι j).val, lt_of_lt_of_le (ι j).isLt (le_two_pow_joffeR m q)⟩ = y j :=
          e.injective hev
        change decide ((joffeEvalGF r modPoly (eSeed.symm c)
            ⟨(ι j).val, lt_of_lt_of_le (ι j).isLt (le_two_pow_joffeR m q)⟩).val % 2 ^ q = 0) = b j
        rw [hval_eq]
        exact hy j
    have hcard1 : S_good.card = C_good.card := by
      rw [← himg, Finset.card_image_of_injective _ eSeed.injective]
    have hC_biU : C_good = T.biUnion fun y =>
        Finset.univ.filter fun c : Fin k → F => evalF c = eOut y := by
      ext c; simp [C_good]
    have hcard2 : C_good.card = T.card * K := by
      rw [hC_biU, Finset.card_biUnion]
      · rw [Finset.sum_congr rfl fun y _ => hfiber_card (eOut y), Finset.sum_const, smul_eq_mul]
      · intro y₁ _ y₂ _ hy12
        simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and]
        intro c hc1 hc2
        apply hy12
        exact eOut.injective (hc1.symm.trans hc2)
    rw [hcard1, hcard2, Nat.cast_mul]
  rw [hseed_card, hK_eq, hT_card]
  have hcardSeed : (Fintype.card (Fin k → Fin (2 ^ r)) : ℝ) = (2 ^ r : ℝ) ^ k := by
    simp [Fintype.card_fin]
  rw [hcardSeed]
  have h2r_pos : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
  have hsplit_real : (2 ^ r : ℝ) ^ k = (2 ^ r : ℝ) ^ t * (2 ^ r : ℝ) ^ (k - t) := by
    rw [← pow_add, Nat.add_sub_of_le htk]
  rw [hsplit_real]
  have hkt_ne : ((2 ^ r : ℝ) ^ (k - t)) ≠ 0 := by positivity
  have hprod_div : (∏ j : Fin t, (if b j then (2 ^ (r - q) : ℝ) else (2 ^ r : ℝ) - 2 ^ (r - q))) /
      ((2 ^ r : ℝ) ^ t) =
      ∏ j : Fin t, (if b j then (1 : ℝ) / 2 ^ q else 1 - 1 / 2 ^ q) := by
    have ht_pow : ((2 ^ r : ℝ) ^ t) = ∏ _j : Fin t, (2 ^ r : ℝ) := by simp
    rw [ht_pow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h2r_split : (2 ^ r : ℝ) = (2 ^ q : ℝ) * (2 ^ (r - q) : ℝ) := by
      exact_mod_cast (by rw [← pow_add, Nat.add_sub_of_le hq] : 2 ^ r = 2 ^ q * 2 ^ (r - q))
    have h2q_ne : (2 ^ q : ℝ) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2r_ne : (2 ^ r : ℝ) ≠ 0 := pow_ne_zero _ (by norm_num)
    cases b j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [sub_div, div_self h2r_ne]
      congr 1
      exact (div_eq_div_iff h2r_ne h2q_ne).mpr (by rw [h2r_split]; ring)
    · simp only [↓reduceIte]
      exact (div_eq_div_iff h2r_ne h2q_ne).mpr (by rw [h2r_split]; ring)
  calc ((∏ j : Fin t, (if b j then (2 ^ (r - q) : ℝ) else (2 ^ r : ℝ) - 2 ^ (r - q))) *
        ((2 ^ r) ^ (k - t) : Nat)) / ((2 ^ r : ℝ) ^ t * (2 ^ r : ℝ) ^ (k - t))
      = (∏ j : Fin t, (if b j then (2 ^ (r - q) : ℝ) else (2 ^ r : ℝ) - 2 ^ (r - q))) /
          (2 ^ r : ℝ) ^ t := by
        push_cast
        rw [mul_div_mul_right _ _ hkt_ne]
    _ = ∏ j : Fin t, (if b j then (1 : ℝ) / 2 ^ q else 1 - 1 / 2 ^ q) := hprod_div

/-- Seed-length upper bound for `joffeGen m k q`: `joffeSeedBits m k q = k * joffeR m q` satisfies
`2 ^ (joffeSeedBits m k q) ≤ (2 * max m (2 ^ q)) ^ k`, i.e., `O(k * (log m + log(1/p)))` bits. -/
theorem joffeSeedLen_bound (m k q : Nat) :
    joffeSeedBits m k q ≤ k * (Nat.clog 2 (max m 2) + q + 1) ∧
    2 ^ joffeSeedBits m k q ≤ (2 * max m (2 ^ q)) ^ k := by
  refine ⟨?_, ?_⟩
  · dsimp only [joffeSeedBits, joffeR]
    refine Nat.mul_le_mul_left k ?_
    omega
  · dsimp only [joffeSeedBits]
    rw [mul_comm k _, pow_mul]
    exact Nat.pow_le_pow_left (two_pow_joffeR_le m q) k

end JoffeGenerator

/-! ## Section 5: Computable Bounded Formula Minimization & Assignment Enumeration -/

section BoundedMinimization

/-- Restrict a formula `F` by fixing all coordinates in `H` to `ρ₀` and leaving `Fin n \ H` free. -/
def plugSet {n : Nat} (F : DMFormula n) (H : Finset (Fin n)) (ρ₀ : Fin n → Bool) : DMFormula n :=
  restrictForm F fun v => if v ∈ H then some (ρ₀ v) else none

/-- `plugSet F H ρ₀` preserves or decreases `leafSize`. -/
theorem leafSize_plugSet_le {n : Nat} (F : DMFormula n) (H : Finset (Fin n)) (ρ₀ : Fin n → Bool) :
    (plugSet F H ρ₀).leafSize ≤ F.leafSize :=
  leafSize_restrictForm_le F _

/-- `plugSet F H ρ₀` has zero occurrences of every `v ∈ H`, and `F.varOcc v` elsewhere. -/
theorem varOcc_plugSet {n : Nat} (F : DMFormula n) (H : Finset (Fin n)) (ρ₀ : Fin n → Bool)
    (v : Fin n) :
    (plugSet F H ρ₀).varOcc v = (if v ∈ H then 0 else F.varOcc v) := by
  induction F with
  | const _ => simp [plugSet, restrictForm, DMFormula.varOcc]
  | lit j pos =>
      dsimp only [plugSet, restrictForm]
      by_cases hjH : j ∈ H
      · simp only [hjH, ↓reduceIte, DMFormula.varOcc]
        by_cases hvH : v ∈ H
        · simp [hvH]
        · have hjv : j ≠ v := fun h => hvH (h ▸ hjH)
          simp [hvH, hjv]
      · simp only [hjH, ↓reduceIte, DMFormula.varOcc]
        by_cases hjv : j = v
        · subst hjv; simp [hjH]
        · simp [hjv]
  | and a b iha ihb =>
      simp only [plugSet, restrictForm, DMFormula.varOcc] at iha ihb ⊢
      rw [iha, ihb]; split_ifs <;> omega
  | or a b iha ihb =>
      simp only [plugSet, restrictForm, DMFormula.varOcc] at iha ihb ⊢
      rw [iha, ihb]; split_ifs <;> omega

/-- Enumerate all constant-free De Morgan formulas of exact leaf size `s` supported on `vs`. -/
def enumConstFreeExact {n : Nat} (vs : List (Fin n)) : (s : Nat) → List (DMFormula n)
  | 0 => []
  | 1 => vs.flatMap fun v => [.lit v true, .lit v false]
  | s + 2 =>
      (List.finRange (s + 1)).flatMap fun j =>
        let a := j.val + 1
        let b := s + 2 - a
        let fs := enumConstFreeExact vs a
        let gs := enumConstFreeExact vs b
        fs.flatMap fun f => gs.flatMap fun g => [.and f g, .or f g]
termination_by s => s
decreasing_by
  · have := j.isLt; omega
  · have := j.isLt; omega

/-- Every constant-free formula `φ` of leaf size `s` whose nonzero occurrences lie in `vs` appears
in `enumConstFreeExact vs s`. -/
theorem mem_enumConstFreeExact {n : Nat} (vs : List (Fin n)) :
    ∀ (s : Nat) (φ : DMFormula n),
      φ.ConstFree → φ.leafSize = s → (∀ v : Fin n, 0 < φ.varOcc v → v ∈ vs) →
      φ ∈ enumConstFreeExact vs s := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
      intro φ hcf hsz hsupp
      cases φ with
      | const _ => exact False.elim hcf
      | lit v pos =>
          have hs1 : s = 1 := by simpa [DMFormula.leafSize] using hsz.symm
          subst hs1
          have hv : v ∈ vs := hsupp v (by simp [DMFormula.varOcc])
          rw [enumConstFreeExact, List.mem_flatMap]
          refine ⟨v, hv, ?_⟩
          cases pos <;> simp
      | and f g =>
          have h1f := DMFormula.one_le_leafSize_of_constFree hcf.1
          have h1g := DMFormula.one_le_leafSize_of_constFree hcf.2
          have hs2 : 2 ≤ s := by simp only [DMFormula.leafSize] at hsz; omega
          obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
          rw [enumConstFreeExact, List.mem_flatMap]
          have hfl : f.leafSize - 1 < t + 1 := by simp only [DMFormula.leafSize] at hsz; omega
          refine ⟨⟨f.leafSize - 1, hfl⟩, List.mem_finRange _, ?_⟩
          have ha : f.leafSize - 1 + 1 = f.leafSize := by omega
          have hb : t + 2 - f.leafSize = g.leafSize := by
            simp only [DMFormula.leafSize] at hsz; omega
          rw [ha]; dsimp only; rw [hb]
          have hf_mem := ih f.leafSize (by omega) f hcf.1 rfl fun v hv =>
            hsupp v (by simp only [DMFormula.varOcc]; exact Nat.add_pos_left hv _)
          have hg_mem := ih g.leafSize (by omega) g hcf.2 rfl fun v hv =>
            hsupp v (by simp only [DMFormula.varOcc]; exact Nat.add_pos_right _ hv)
          rw [List.mem_flatMap]
          refine ⟨f, hf_mem, ?_⟩
          rw [List.mem_flatMap]
          exact ⟨g, hg_mem, by simp⟩
      | or f g =>
          have h1f := DMFormula.one_le_leafSize_of_constFree hcf.1
          have h1g := DMFormula.one_le_leafSize_of_constFree hcf.2
          have hs2 : 2 ≤ s := by simp only [DMFormula.leafSize] at hsz; omega
          obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
          rw [enumConstFreeExact, List.mem_flatMap]
          have hfl : f.leafSize - 1 < t + 1 := by simp only [DMFormula.leafSize] at hsz; omega
          refine ⟨⟨f.leafSize - 1, hfl⟩, List.mem_finRange _, ?_⟩
          have ha : f.leafSize - 1 + 1 = f.leafSize := by omega
          have hb : t + 2 - f.leafSize = g.leafSize := by
            simp only [DMFormula.leafSize] at hsz; omega
          rw [ha]; dsimp only; rw [hb]
          have hf_mem := ih f.leafSize (by omega) f hcf.1 rfl fun v hv =>
            hsupp v (by simp only [DMFormula.varOcc]; exact Nat.add_pos_left hv _)
          have hg_mem := ih g.leafSize (by omega) g hcf.2 rfl fun v hv =>
            hsupp v (by simp only [DMFormula.varOcc]; exact Nat.add_pos_right _ hv)
          rw [List.mem_flatMap]
          refine ⟨f, hf_mem, ?_⟩
          rw [List.mem_flatMap]
          exact ⟨g, hg_mem, by simp⟩

/-- Variable assignment encoded by bits of `m : Nat` along `vs : List (Fin n)`. -/
def assignOnList {n : Nat} : List (Fin n) → Nat → Fin n → Bool
  | [], _ => fun _ => false
  | u :: rest, m => fun v => if v = u then decide (m % 2 = 1) else assignOnList rest (m / 2) v

/-- For every assignment `x : Fin n → Bool` and list `vs`, some `m < 2 ^ vs.length` matches `x` on `vs`. -/
theorem exists_assignOnList_eq {n : Nat} (vs : List (Fin n)) (x : Fin n → Bool) :
    ∃ m : Nat, m < 2 ^ vs.length ∧ ∀ v ∈ vs, assignOnList vs m v = x v := by
  induction vs with
  | nil => exact ⟨0, Nat.one_pos, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons u rest ih =>
      obtain ⟨m', hm'_lt, hm'⟩ := ih
      let bit : Nat := if x u then 1 else 0
      refine ⟨2 * m' + bit, ?_, ?_⟩
      · have hbit : bit ≤ 1 := by dsimp only [bit]; split_ifs <;> omega
        rw [List.length_cons, pow_succ]
        omega
      · intro v hv
        simp only [assignOnList]
        by_cases hvu : v = u
        · subst hvu
          simp only [↓reduceIte]
          dsimp only [bit]
          by_cases hxv : x v = true
          · simp [hxv]
          · simp [hxv]
        · simp only [hvu, ↓reduceIte]
          have hv_rest : v ∈ rest := by
            simpa [List.mem_cons, hvu] using hv
          have hdiv : (2 * m' + bit) / 2 = m' := by
            have hbit : bit < 2 := by dsimp only [bit]; split_ifs <;> omega
            omega
          rw [hdiv]
          exact hm' v hv_rest

/-- Exact equivalence test on `2 ^ vs.length` assignments over `vs`. -/
def evalEqOnList {n : Nat} (vs : List (Fin n)) (F φ : DMFormula n) : Bool :=
  (List.range (2 ^ vs.length)).all fun m =>
    F.eval (assignOnList vs m) == φ.eval (assignOnList vs m)

/-- Formula `eval` depends only on variables with `0 < varOcc v`. -/
theorem dmFormula_eval_eq_of_eq_on_support {n : Nat} (F : DMFormula n) {x y : Fin n → Bool}
    (h : ∀ v : Fin n, 0 < F.varOcc v → x v = y v) :
    F.eval x = F.eval y := by
  induction F with
  | const _ => rfl
  | lit v pos =>
      have hv : x v = y v := h v (by simp [DMFormula.varOcc])
      simp [DMFormula.eval, hv]
  | and a b iha ihb =>
      have ha := iha fun v hv => h v (by
        simp only [DMFormula.varOcc]; exact Nat.add_pos_left hv _)
      have hb := ihb fun v hv => h v (by
        simp only [DMFormula.varOcc]; exact Nat.add_pos_right _ hv)
      simp [DMFormula.eval, ha, hb]
  | or a b iha ihb =>
      have ha := iha fun v hv => h v (by
        simp only [DMFormula.varOcc]; exact Nat.add_pos_left hv _)
      have hb := ihb fun v hv => h v (by
        simp only [DMFormula.varOcc]; exact Nat.add_pos_right _ hv)
      simp [DMFormula.eval, ha, hb]

/-- If `evalEqOnList vs F φ = true` and both supports lie in `vs`, then `φ.eval = F.eval`. -/
theorem eval_eq_of_evalEqOnList {n : Nat} {vs : List (Fin n)} {F φ : DMFormula n}
    (hF : ∀ v : Fin n, 0 < F.varOcc v → v ∈ vs)
    (hφ : ∀ v : Fin n, 0 < φ.varOcc v → v ∈ vs)
    (heq : evalEqOnList vs F φ = true) (x : Fin n → Bool) :
    φ.eval x = F.eval x := by
  obtain ⟨m, hm_lt, hm_eq⟩ := exists_assignOnList_eq vs x
  have h1 : F.eval x = F.eval (assignOnList vs m) :=
    dmFormula_eval_eq_of_eq_on_support F fun v hv => (hm_eq v (hF v hv)).symm
  have h2 : φ.eval x = φ.eval (assignOnList vs m) :=
    dmFormula_eval_eq_of_eq_on_support φ fun v hv => (hm_eq v (hφ v hv)).symm
  have hall := List.all_eq_true.mp heq m (List.mem_range.mpr hm_lt)
  have heq_m : F.eval (assignOnList vs m) = φ.eval (assignOnList vs m) := beq_iff_eq.mp hall
  rw [h2, h1, heq_m]

/-- `DMFormula.simplifyConst` never introduces new variables (`varOcc` can only decrease). -/
theorem varOcc_simplifyConst_le {n : Nat} (F : DMFormula n) (v : Fin n) :
    F.simplifyConst.varOcc v ≤ F.varOcc v := by
  induction F with
  | const _ => simp [DMFormula.simplifyConst, DMFormula.varOcc]
  | lit _ _ => simp [DMFormula.simplifyConst, DMFormula.varOcc]
  | and a b iha ihb =>
      simp only [DMFormula.simplifyConst, DMFormula.varOcc]
      have hmk : ∀ (x y : DMFormula n), (x.mkAnd y).varOcc v ≤ x.varOcc v + y.varOcc v := by
        intro x y
        cases x with
        | const ca =>
            cases ca
            · simp [DMFormula.mkAnd, DMFormula.varOcc]
            · cases y with
              | const cb => cases cb <;> simp [DMFormula.mkAnd, DMFormula.varOcc]
              | lit _ _ | and _ _ | or _ _ => simp [DMFormula.mkAnd, DMFormula.varOcc]
        | lit _ _ | and _ _ | or _ _ =>
            cases y with
            | const cb => cases cb <;> simp [DMFormula.mkAnd, DMFormula.varOcc]
            | lit _ _ | and _ _ | or _ _ => simp [DMFormula.mkAnd, DMFormula.varOcc]
      exact (hmk a.simplifyConst b.simplifyConst).trans (Nat.add_le_add iha ihb)
  | or a b iha ihb =>
      simp only [DMFormula.simplifyConst, DMFormula.varOcc]
      have hmk : ∀ (x y : DMFormula n), (x.mkOr y).varOcc v ≤ x.varOcc v + y.varOcc v := by
        intro x y
        cases x with
        | const ca =>
            cases ca
            · cases y with
              | const cb => cases cb <;> simp [DMFormula.mkOr, DMFormula.varOcc]
              | lit _ _ | and _ _ | or _ _ => simp [DMFormula.mkOr, DMFormula.varOcc]
            · simp [DMFormula.mkOr, DMFormula.varOcc]
        | lit _ _ | and _ _ | or _ _ =>
            cases y with
            | const cb => cases cb <;> simp [DMFormula.mkOr, DMFormula.varOcc]
            | lit _ _ | and _ _ | or _ _ => simp [DMFormula.mkOr, DMFormula.varOcc]
      exact (hmk a.simplifyConst b.simplifyConst).trans (Nat.add_le_add iha ihb)

/-- Every formula in `enumConstFreeExact vs s` has `leafSize = s` and variables inside `vs`. -/
theorem spec_of_mem_enumConstFreeExact {n : Nat} (vs : List (Fin n)) :
    ∀ (s : Nat) (φ : DMFormula n),
      φ ∈ enumConstFreeExact vs s →
      φ.leafSize = s ∧ (∀ v : Fin n, 0 < φ.varOcc v → v ∈ vs) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
      intro φ hmem
      cases s with
      | zero => simp [enumConstFreeExact] at hmem
      | succ s1 =>
          cases s1 with
          | zero =>
              rw [enumConstFreeExact, List.mem_flatMap] at hmem
              rcases hmem with ⟨v, hv, hlit⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
              rcases hlit with rfl | rfl <;>
              · refine ⟨rfl, fun w hw => ?_⟩
                simp only [DMFormula.varOcc] at hw
                split_ifs at hw with hvw
                · exact hvw ▸ hv
                · omega
          | succ s2 =>
              rw [enumConstFreeExact, List.mem_flatMap] at hmem
              rcases hmem with ⟨j, _, hj⟩
              rw [List.mem_flatMap] at hj
              rcases hj with ⟨f, hf, hfg⟩
              rw [List.mem_flatMap] at hfg
              rcases hfg with ⟨g, hg, hcons⟩
              have hjlt := j.isLt
              obtain ⟨hf_sz, hf_supp⟩ := ih (j.val + 1) (by omega) f hf
              obtain ⟨hg_sz, hg_supp⟩ := ih (s2 + 2 - (j.val + 1)) (by omega) g hg
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hcons
              rcases hcons with rfl | rfl <;>
              · refine ⟨by simp [DMFormula.leafSize, hf_sz, hg_sz]; omega, fun w hw => ?_⟩
                simp only [DMFormula.varOcc] at hw
                rcases Nat.pos_iff_ne_zero.mp hw with hne
                by_cases hfa : 0 < f.varOcc w
                · exact hf_supp w hfa
                · have hgb : 0 < g.varOcc w := by omega
                  exact hg_supp w hgb

/-- Candidate formulas of exact leaf size `s` on variable list `vs`: constants at `s = 0` and
constant-free formulas at `s ≥ 1`. -/
def enumFormulasExact {n : Nat} (vs : List (Fin n)) (s : Nat) : List (DMFormula n) :=
  if s = 0 then [.const false, .const true] else enumConstFreeExact vs s

/-- Every formula in `enumFormulasExact vs s` has exact leaf size `s` and support in `vs`. -/
theorem spec_of_mem_enumFormulasExact {n : Nat} (vs : List (Fin n)) {s : Nat} {φ : DMFormula n}
    (hmem : φ ∈ enumFormulasExact vs s) :
    φ.leafSize = s ∧ (∀ v : Fin n, 0 < φ.varOcc v → v ∈ vs) := by
  dsimp only [enumFormulasExact] at hmem
  split_ifs at hmem with hs0
  · subst hs0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> simp [DMFormula.leafSize, DMFormula.varOcc]
  · exact spec_of_mem_enumConstFreeExact vs s φ hmem

/-- Computable bounded minimal-formula search: finds the smallest formula semantically equivalent to
`F` by enumerating constants (`s = 0`) and constant-free formulas (`s = 1 .. F.simplifyConst.leafSize`)
on `F.simplifyConst`'s live variables. -/
def minFormulaBounded {n : Nat} (F : DMFormula n) : DMFormula n :=
  let F₁ := F.simplifyConst
  let vs := (List.finRange n).filter fun v => 0 < F₁.varOcc v
  let cand := (List.range (F₁.leafSize + 1)).findSome? fun s =>
    (enumFormulasExact vs s).find? fun φ => evalEqOnList vs F₁ φ
  cand.getD F₁

private theorem findSome?_range_le_of_exists {α : Type*} (f : Nat → Option α)
    (N b : Nat) (hb : b < N) {x : α} (hfb : f b = some x) :
    ∃ (c : Nat) (y : α),
      c < N ∧ c ≤ b ∧ (List.range N).findSome? f = some y ∧ f c = some y := by
  induction b using Nat.strong_induction_on generalizing x with
  | h b ih =>
      by_cases hex : ∃ a < b, (f a).isSome
      · obtain ⟨a, hab, ha⟩ := hex
        rcases Option.isSome_iff_exists.mp ha with ⟨xa, hfa⟩
        obtain ⟨c, y, hcN, hca, hfind, hfc⟩ := ih a hab (lt_trans hab hb) hfa
        exact ⟨c, y, hcN, le_trans hca (le_of_lt hab), hfind, hfc⟩
      · have hnone : ∀ a < b, f a = none := by
          intro a hab
          by_contra hne
          exact hex ⟨a, hab, Option.isSome_iff_ne_none.mpr hne⟩
        have hdrop : (List.range N).findSome? f = some x := by
          have hsplit : List.range N = List.range b ++
              (b :: (List.range (N - (b + 1))).map (· + (b + 1))) := by
            have h1 := List.range_add (n := b) (m := N - b)
            have hnb : b + (N - b) = N := Nat.add_sub_cancel' (le_of_lt hb)
            rw [hnb] at h1
            have h2 : N - b = 1 + (N - (b + 1)) := by omega
            rw [h2, List.range_add (n := 1) (m := N - (b + 1)), List.range_one,
              List.singleton_append, List.map_cons, List.map_map] at h1
            rw [h1]
            simp only [List.append_cancel_left_eq, Nat.add_zero, List.cons.injEq, true_and]
            congr 1; funext k; simp only [Function.comp_apply]; omega
          have hpref : ∀ a ∈ List.range b, f a = none := fun a ha =>
            hnone a (List.mem_range.mp ha)
          have hfind_app : (List.range N).findSome? f =
              (b :: (List.range (N - (b + 1))).map (· + (b + 1))).findSome? f := by
            rw [hsplit]
            have hdrop_none : ∀ (l tail : List Nat), (∀ a ∈ l, f a = none) →
                (l ++ tail).findSome? f = tail.findSome? f := by
              intro l tail hl
              induction l with
              | nil => rfl
              | cons u us ihu =>
                  simp only [List.cons_append, List.findSome?_cons]
                  rw [hl u (by simp)]
                  exact ihu fun v hv => hl v (by simp [hv])
            exact hdrop_none (List.range b) _ hpref
          rw [hfind_app]
          simp [hfb]
        exact ⟨b, x, hb, le_rfl, hdrop, hfb⟩

/-- **`minFormulaBounded_spec`:**
For every `F : DMFormula n`, the computable minimizer `minFormulaBounded F` is semantically
equivalent to `F` and achieves the exact semantic minimum `minLeafSize F.eval`. -/
theorem minFormulaBounded_spec {n : Nat} (F : DMFormula n) :
    (∀ x : Fin n → Bool, (minFormulaBounded F).eval x = F.eval x) ∧
    (minFormulaBounded F).leafSize = minLeafSize F.eval := by
  let F₁ := F.simplifyConst
  have hF₁_eval : ∀ x : Fin n → Bool, F₁.eval x = F.eval x :=
    DMFormula.eval_simplifyConst F
  have heval_cong : minLeafSize F₁.eval = minLeafSize F.eval :=
    minLeafSize_congr (fun x => hF₁_eval x)
  let vs := (List.finRange n).filter fun v => 0 < F₁.varOcc v
  have hF₁_supp : ∀ v : Fin n, 0 < F₁.varOcc v → v ∈ vs := fun v hv =>
    List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩
  obtain ⟨ψ, hψ_eval, hψ_sz, _⟩ := exists_minimal_dmFormula F₁.eval
  let ψ' : DMFormula n := (plugSet ψ (vs.toFinset)ᶜ (fun _ => false)).simplifyConst
  have hψ'_eval : ∀ x : Fin n → Bool, ψ'.eval x = F₁.eval x := by
    intro x
    rw [DMFormula.eval_simplifyConst]
    dsimp only [plugSet]
    rw [eval_restrictForm]
    dsimp only [restrictEval]
    rw [hψ_eval]
    refine dmFormula_eval_eq_of_eq_on_support F₁ fun v hv => ?_
    have hv_vs : v ∈ vs := hF₁_supp v hv
    have hnot : v ∉ (vs.toFinset)ᶜ := by
      simp [Finset.mem_compl, List.mem_toFinset, hv_vs]
    simp [fillRestr, hnot]
  have hψ'_sz : ψ'.leafSize ≤ minLeafSize F₁.eval := by
    calc ψ'.leafSize
        ≤ (plugSet ψ (vs.toFinset)ᶜ (fun _ => false)).leafSize := DMFormula.leafSize_simplifyConst_le _
      _ ≤ ψ.leafSize := leafSize_plugSet_le _ _ _
      _ = minLeafSize F₁.eval := hψ_sz
  have hψ'_supp : ∀ v : Fin n, 0 < ψ'.varOcc v → v ∈ vs := by
    intro v hv
    have hv1 : 0 < (plugSet ψ (vs.toFinset)ᶜ (fun _ => false)).varOcc v :=
      lt_of_lt_of_le hv (varOcc_simplifyConst_le _ v)
    rw [varOcc_plugSet] at hv1
    by_cases hvc : v ∈ (vs.toFinset)ᶜ
    · simp [hvc] at hv1
    · simpa [Finset.mem_compl, List.mem_toFinset] using hvc
  have hψ'_mem : ψ' ∈ enumFormulasExact vs ψ'.leafSize := by
    rcases DMFormula.simplifyConst_const_or_constFree (plugSet ψ (vs.toFinset)ᶜ (fun _ => false)) with
        ⟨b, hb⟩ | hcf
    · change ψ' = .const b at hb
      rw [hb]
      simp [enumFormulasExact, DMFormula.leafSize]
    · have h1 : 1 ≤ ψ'.leafSize := DMFormula.one_le_leafSize_of_constFree hcf
      have hne0 : ψ'.leafSize ≠ 0 := by omega
      dsimp only [enumFormulasExact]
      simp only [hne0, ↓reduceIte]
      exact mem_enumConstFreeExact vs ψ'.leafSize ψ' hcf rfl hψ'_supp
  have hψ'_eq : evalEqOnList vs F₁ ψ' = true := by
    dsimp only [evalEqOnList]
    rw [List.all_eq_true]
    intro m _
    exact beq_iff_eq.mpr (hψ'_eval (assignOnList vs m)).symm
  have hsome_b : ∃ x₀, ((enumFormulasExact vs ψ'.leafSize).find? fun φ => evalEqOnList vs F₁ φ) =
      some x₀ := by
    cases h : (enumFormulasExact vs ψ'.leafSize).find? (fun φ => evalEqOnList vs F₁ φ) with
    | some x₀ => exact ⟨x₀, rfl⟩
    | none =>
        exfalso
        have hall := List.find?_eq_none.mp h
        exact absurd hψ'_eq (by simp [hall ψ' hψ'_mem])
  obtain ⟨x₀, hx₀⟩ := hsome_b
  have hb_lt : ψ'.leafSize < F₁.leafSize + 1 := by
    have hmin_le : minLeafSize F₁.eval ≤ F₁.leafSize :=
      minLeafSize_le_leafSize fun _ => rfl
    omega
  obtain ⟨c, φ_res, _, hc_le, hfind_eq, hfc⟩ := findSome?_range_le_of_exists
    (fun s => (enumFormulasExact vs s).find? fun φ => evalEqOnList vs F₁ φ)
    (F₁.leafSize + 1) ψ'.leafSize hb_lt hx₀
  have hφ_mem : φ_res ∈ enumFormulasExact vs c := List.mem_of_find?_eq_some hfc
  have hφ_eval_on : evalEqOnList vs F₁ φ_res = true := List.find?_some hfc
  obtain ⟨hφ_sz, hφ_supp⟩ := spec_of_mem_enumFormulasExact vs hφ_mem
  have hφ_eval : ∀ x : Fin n → Bool, φ_res.eval x = F.eval x := fun x => by
    rw [← hF₁_eval x]
    exact eval_eq_of_evalEqOnList hF₁_supp hφ_supp hφ_eval_on x
  have hmin_le_φ : minLeafSize F.eval ≤ φ_res.leafSize :=
    minLeafSize_le_leafSize hφ_eval
  have hφ_eq_min : φ_res.leafSize = minLeafSize F.eval := by
    rw [hφ_sz, ← heval_cong]
    omega
  have hcand_eq : minFormulaBounded F = φ_res := by
    dsimp only [minFormulaBounded]
    change (((List.range (F₁.leafSize + 1)).findSome? fun s =>
      (enumFormulasExact vs s).find? fun φ => evalEqOnList vs F₁ φ).getD F₁) = φ_res
    rw [hfind_eq]
    rfl
  rw [hcand_eq]
  exact ⟨hφ_eval, hφ_eq_min⟩

end BoundedMinimization

/-! ## Section 6: Heavy Variables (`[Tal15-E1]`) & Conflict-Graph Degree Bound -/

section HeavyVars

/-- Total occurrences of variable `v : Fin n` across a list of De Morgan formulas `Fs`. -/
def varOccSum {n : Nat} (Fs : List (DMFormula n)) (v : Fin n) : Nat :=
  (Fs.map fun F => F.varOcc v).sum

/-- Total leaf count across a list of De Morgan formulas `Fs`. -/
def totalLeaves {n : Nat} (Fs : List (DMFormula n)) : Nat :=
  (Fs.map DMFormula.leafSize).sum

/-- Sum of `varOccSum Fs v` over all `v : Fin n` equals `totalLeaves Fs`. -/
theorem sum_varOccSum_eq_totalLeaves {n : Nat} (Fs : List (DMFormula n)) :
    (∑ v : Fin n, varOccSum Fs v) = totalLeaves Fs := by
  induction Fs with
  | nil => simp [varOccSum, totalLeaves]
  | cons F Fs ih =>
      simp only [varOccSum, totalLeaves, List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      congr 1
      exact DMFormula.sum_varOcc F

/-- Number of distinct variables appearing in a single `DMFormula n` is at most `F.leafSize`. -/
def varSupport {n : Nat} (F : DMFormula n) : Finset (Fin n) :=
  Finset.univ.filter fun v => 0 < F.varOcc v

/-- Support cardinality of `F` is at most `F.leafSize`. -/
theorem card_varSupport_le {n : Nat} (F : DMFormula n) :
    (varSupport F).card ≤ F.leafSize := by
  calc (varSupport F).card
      = ∑ _v ∈ varSupport F, 1 := by simp
    _ ≤ ∑ v ∈ varSupport F, F.varOcc v := by
        refine Finset.sum_le_sum fun v hv => ?_
        simp only [varSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact hv
    _ ≤ ∑ v : Fin n, F.varOcc v :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = F.leafSize := DMFormula.sum_varOcc F

/-- Repaired heavy-variable set `H ⊆ S` (`[Tal15-E1]`): keeps variables `v ∈ S` with at least
one leaf occurrence (`1 ≤ varOccSum Fs v`) and `10 * totalLeaves Fs ≤ varOccSum Fs v * S.card`.
Requiring `1 ≤ varOccSum Fs v` prevents `H = S` when `totalLeaves Fs = 0` or floor rounds to `0`. -/
def heavyVars {n : Nat} (Fs : List (DMFormula n)) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter fun v => 1 ≤ varOccSum Fs v ∧ 10 * totalLeaves Fs ≤ varOccSum Fs v * S.card

/-- `heavyVars Fs S` is a subset of `S`. -/
theorem heavyVars_subset {n : Nat} (Fs : List (DMFormula n)) (S : Finset (Fin n)) :
    heavyVars Fs S ⊆ S :=
  Finset.filter_subset _ S

/-- Every non-heavy variable `v ∈ S \ heavyVars Fs S` either has `varOccSum Fs v = 0` or
satisfies `varOccSum Fs v * S.card < 10 * totalLeaves Fs`. -/
theorem varOccSum_lt_of_not_mem_heavyVars {n : Nat} {Fs : List (DMFormula n)}
    {S : Finset (Fin n)} {v : Fin n} (hvS : v ∈ S) (hvH : v ∉ heavyVars Fs S)
    (hpos : 1 ≤ varOccSum Fs v) :
    varOccSum Fs v * S.card < 10 * totalLeaves Fs := by
  by_contra hge
  apply hvH
  simp only [heavyVars, Finset.mem_filter]
  exact ⟨hvS, hpos, Nat.le_of_not_lt hge⟩

/-- **Heavy-Variable Cardinality Bound:** `10 * (heavyVars Fs S).card ≤ S.card`.
Holds unconditionally, including when `totalLeaves Fs = 0` or `10 * totalLeaves Fs < S.card`. -/
theorem heavyVars_card_le {n : Nat} (Fs : List (DMFormula n)) (S : Finset (Fin n)) :
    10 * (heavyVars Fs S).card ≤ S.card := by
  by_cases htot : totalLeaves Fs = 0
  · have hsum0 : (∑ v : Fin n, varOccSum Fs v) = 0 :=
      (sum_varOccSum_eq_totalLeaves Fs).trans htot
    have hall0 : ∀ v : Fin n, varOccSum Fs v = 0 := fun v =>
      Nat.le_zero.mp ((Finset.single_le_sum (f := varOccSum Fs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ v)).trans_eq hsum0)
    have hemp : heavyVars Fs S = ∅ := by
      ext v
      simp only [heavyVars, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨_, h1, _⟩
      have := hall0 v
      omega
    rw [hemp, Finset.card_empty, mul_zero]
    exact Nat.zero_le _
  · have htot_pos : 0 < totalLeaves Fs := Nat.pos_of_ne_zero htot
    have hmul : 10 * totalLeaves Fs * (heavyVars Fs S).card ≤ totalLeaves Fs * S.card := by
      calc 10 * totalLeaves Fs * (heavyVars Fs S).card
          = ∑ _v ∈ heavyVars Fs S, 10 * totalLeaves Fs := by
              rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ v ∈ heavyVars Fs S, varOccSum Fs v * S.card := by
              refine Finset.sum_le_sum fun v hv => ?_
              simp only [heavyVars, Finset.mem_filter] at hv
              exact hv.2.2
        _ = (∑ v ∈ heavyVars Fs S, varOccSum Fs v) * S.card :=
              (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ v : Fin n, varOccSum Fs v) * S.card :=
              Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
        _ = totalLeaves Fs * S.card := by rw [sum_varOccSum_eq_totalLeaves]
    have hmul' : totalLeaves Fs * (10 * (heavyVars Fs S).card) ≤ totalLeaves Fs * S.card := by
      calc totalLeaves Fs * (10 * (heavyVars Fs S).card)
          = 10 * totalLeaves Fs * (heavyVars Fs S).card := by ring
        _ ≤ totalLeaves Fs * S.card := hmul
    exact Nat.le_of_mul_le_mul_left hmul' htot_pos

/-- **Counterexample `[Tal15-E1]`:** When `|S| = 20` and `totalLeaves Fs = 1`, naive floor
threshold `h = (10 * totalLeaves Fs) / |S| = 0` marks all `20` variables as heavy (`20 > 20/10`),
whereas `heavyVars Fs S` selects only the single occurring variable (`1 ≤ 20/10`). -/
theorem tal15_e1_zero_threshold_counterexample :
    let Fs : List (DMFormula 20) := [.lit ⟨0, by decide⟩ true]
    let S : Finset (Fin 20) := Finset.univ
    let hFloor := 10 * totalLeaves Fs / S.card
    hFloor = 0 ∧
    (S.filter fun v => hFloor ≤ varOccSum Fs v).card = 20 ∧
    (heavyVars Fs S).card = 1 ∧
    10 * (heavyVars Fs S).card ≤ S.card := by
  decide

/-- Two formulas conflict outside `H` iff they share some variable `v ∉ H`. -/
def sharesNonHeavyVar {n : Nat} (H : Finset (Fin n)) (F G : DMFormula n) : Bool :=
  decide (∃ v : Fin n, v ∉ H ∧ 0 < F.varOcc v ∧ 0 < G.varOcc v)

/-- `sharesNonHeavyVar` is symmetric. -/
theorem sharesNonHeavyVar_symm {n : Nat} (H : Finset (Fin n)) (F G : DMFormula n) :
    sharesNonHeavyVar H F G = sharesNonHeavyVar H G F := by
  simp only [sharesNonHeavyVar]
  congr 1; exact propext ⟨fun ⟨v, hv⟩ => ⟨v, hv.1, hv.2.2, hv.2.1⟩,
    fun ⟨v, hv⟩ => ⟨v, hv.1, hv.2.2, hv.2.1⟩⟩

/-- Number of indices `j ≠ i` in `Fs` sharing a non-heavy variable with `Fs[i]` (where `Fs`
is supported inside `S` and `H = heavyVars Fs S`). -/
def nonHeavyPartners {n : Nat} (Fs : List (DMFormula n)) (H : Finset (Fin n))
    (i : Fin Fs.length) : Finset (Fin Fs.length) :=
  Finset.univ.filter fun j => j ≠ i ∧ sharesNonHeavyVar H Fs[i] Fs[j] = true

/-- **Conflict Graph Degree Bound (`≤ ℓ · h`):**
If every formula in `Fs` is supported inside `S` and has `leafSize ≤ ell`, then for every vertex
`i : Fin Fs.length`, `(nonHeavyPartners Fs (heavyVars Fs S) i).card * S.card ≤ 10 * ell * totalLeaves Fs`. -/
theorem nonHeavyPartners_card_mul_le {n : Nat} (Fs : List (DMFormula n)) (S : Finset (Fin n))
    {ell : Nat} (hsizes : ∀ F ∈ Fs, F.leafSize ≤ ell)
    (hsupp : ∀ F ∈ Fs, ∀ v : Fin n, 0 < F.varOcc v → v ∈ S)
    (i : Fin Fs.length) :
    (nonHeavyPartners Fs (heavyVars Fs S) i).card * S.card ≤ 10 * ell * totalLeaves Fs := by
  let H := heavyVars Fs S
  let V_i := (varSupport Fs[i]).filter fun v => v ∉ H
  have hsub : nonHeavyPartners Fs H i ⊆
      V_i.biUnion fun v => Finset.univ.filter fun j : Fin Fs.length => 0 < Fs[j].varOcc v := by
    intro j hj
    simp only [nonHeavyPartners, Finset.mem_filter, Finset.mem_univ, true_and,
      sharesNonHeavyVar, decide_eq_true_eq] at hj
    obtain ⟨_, v, hvH, hvi, hvj⟩ := hj
    rw [Finset.mem_biUnion]
    refine ⟨v, ?_, ?_⟩
    · simp only [V_i, Finset.mem_filter, varSupport, Finset.mem_univ, true_and]
      exact ⟨hvi, hvH⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩
  have hcard_partners : (nonHeavyPartners Fs H i).card ≤
      ∑ v ∈ V_i, (Finset.univ.filter fun j : Fin Fs.length => 0 < Fs[j].varOcc v).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hper_v : ∀ v ∈ V_i,
      (Finset.univ.filter fun j : Fin Fs.length => 0 < Fs[j].varOcc v).card * S.card ≤
        10 * totalLeaves Fs := by
    intro v hv
    simp only [V_i, Finset.mem_filter, varSupport, Finset.mem_univ, true_and] at hv
    obtain ⟨hvi, hvH⟩ := hv
    have hvS : v ∈ S := hsupp Fs[i] (List.getElem_mem i.isLt) v hvi
    have hocc_pos : 1 ≤ varOccSum Fs v := by
      have h1 : Fs[i].varOcc v ≤ varOccSum Fs v := by
        dsimp only [varOccSum]
        have hmem : Fs[i].varOcc v ∈ Fs.map (fun F => F.varOcc v) :=
          List.mem_map.mpr ⟨Fs[i], List.getElem_mem i.isLt, rfl⟩
        exact List.le_sum_of_mem hmem
      omega
    have hlt := varOccSum_lt_of_not_mem_heavyVars hvS hvH hocc_pos
    have hcnt_le : (Finset.univ.filter fun j : Fin Fs.length => 0 < Fs[j].varOcc v).card ≤
        varOccSum Fs v := by
      calc (Finset.univ.filter fun j : Fin Fs.length => 0 < Fs[j].varOcc v).card
          = ∑ _j ∈ Finset.univ.filter (fun j : Fin Fs.length => 0 < Fs[j].varOcc v), 1 := by
              rw [Finset.card_eq_sum_ones]
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin Fs.length => 0 < Fs[j].varOcc v),
              Fs[j].varOcc v := by
            refine Finset.sum_le_sum fun j hj => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact hj
        _ ≤ ∑ j : Fin Fs.length, Fs[j].varOcc v :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = varOccSum Fs v := by
            dsimp only [varOccSum]
            have hmap : List.map (fun F => F.varOcc v) Fs =
                List.ofFn (fun j : Fin Fs.length => Fs[j].varOcc v) := by
              conv_lhs => rw [← List.ofFn_getElem (xs := Fs), List.map_ofFn]
              rfl
            rw [hmap, List.sum_ofFn]
    exact (Nat.mul_le_mul_right S.card hcnt_le).trans (Nat.le_of_lt hlt)
  have hVi_card : V_i.card ≤ ell := by
    calc V_i.card ≤ (varSupport Fs[i]).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ Fs[i].leafSize := card_varSupport_le Fs[i]
      _ ≤ ell := hsizes Fs[i] (List.getElem_mem i.isLt)
  calc (nonHeavyPartners Fs H i).card * S.card
      ≤ (∑ v ∈ V_i,
          (Finset.univ.filter fun j : Fin Fs.length => 0 < Fs[j].varOcc v).card) * S.card :=
        Nat.mul_le_mul_right S.card hcard_partners
    _ = ∑ v ∈ V_i,
          (Finset.univ.filter fun j : Fin Fs.length => 0 < Fs[j].varOcc v).card * S.card :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ _v ∈ V_i, 10 * totalLeaves Fs := Finset.sum_le_sum fun v hv => hper_v v hv
    _ = V_i.card * (10 * totalLeaves Fs) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ell * (10 * totalLeaves Fs) := Nat.mul_le_mul_right _ hVi_card
    _ = 10 * ell * totalLeaves Fs := by ring

end HeavyVars

/-! ## Section 7: Joffe Seed Enumeration & Bucket Splitting Helpers -/

section SeedAndBuckets

/-- Decode a natural number `idx` in base `2 ^ r` to a Joffe seed `Fin k → Fin (2 ^ r)`. -/
def seedOfNat : (k r : Nat) → Nat → Fin k → Fin (2 ^ r)
  | 0, _, _ => fun i => Fin.elim0 i
  | k + 1, r, idx =>
      Fin.cons ⟨idx % 2 ^ r, Nat.mod_lt idx (Nat.two_pow_pos r)⟩
        (seedOfNat k r (idx / 2 ^ r))

private theorem seedOfNat_inj (r : Nat) :
    ∀ (k m₁ m₂ : Nat), m₁ < (2 ^ r) ^ k → m₂ < (2 ^ r) ^ k →
      seedOfNat k r m₁ = seedOfNat k r m₂ → m₁ = m₂ := by
  intro k
  induction k with
  | zero => intro m₁ m₂ hm₁ hm₂ _; simp at hm₁ hm₂; omega
  | succ k ih =>
      intro m₁ m₂ hm₁ hm₂ heq
      have h0 := congrFun heq 0
      simp only [seedOfNat, Fin.cons_zero] at h0
      have hmod : m₁ % 2 ^ r = m₂ % 2 ^ r := congrArg Fin.val h0
      have h2r_pos : 0 < 2 ^ r := Nat.two_pow_pos r
      rw [pow_succ] at hm₁ hm₂
      have htail : seedOfNat k r (m₁ / 2 ^ r) = seedOfNat k r (m₂ / 2 ^ r) := by
        funext i
        have hi := congrFun heq i.succ
        simpa [seedOfNat] using hi
      have hdiv := ih (m₁ / 2 ^ r) (m₂ / 2 ^ r)
        ((Nat.div_lt_iff_lt_mul h2r_pos).mpr hm₁)
        ((Nat.div_lt_iff_lt_mul h2r_pos).mpr hm₂) htail
      have hmod' : m₁ % 2 ^ r = m₂ % 2 ^ r := hmod
      rw [← Nat.div_add_mod m₁ (2 ^ r), ← Nat.div_add_mod m₂ (2 ^ r), hdiv, hmod']

/-- `seedOfNat k r` is injective on `idx < (2 ^ r) ^ k`, hence bijective onto `Fin k → Fin (2 ^ r)`. -/
theorem seedOfNat_bijective (k r : Nat) :
    Function.Bijective (fun idx : Fin ((2 ^ r) ^ k) => seedOfNat k r idx.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b hab => Fin.ext (seedOfNat_inj r k a.val b.val a.isLt b.isLt hab), ?_⟩
  simp [Fintype.card_fin]

/-- Partition a list `L` into buckets of size in `[h, 2*h - 1]` (assuming `h ≤ L.length` and `1 ≤ h`). -/
def splitBucketsAux {α : Type*} (h : Nat) (hh : 1 ≤ h) (L : List α) : List (List α) :=
  if _hlt : L.length < 2 * h then [L]
  else L.take h :: splitBucketsAux h hh (L.drop h)
termination_by L.length
decreasing_by
  have : 2 * h ≤ L.length := Nat.le_of_not_lt _hlt
  have : (L.drop h).length = L.length - h := List.length_drop
  omega

/-- Flattening `splitBucketsAux h hh L` recovers `L` identically. -/
theorem splitBucketsAux_flatten {α : Type*} (h : Nat) (hh : 1 ≤ h) (L : List α) :
    (splitBucketsAux h hh L).flatten = L := by
  unfold splitBucketsAux
  split_ifs with _hlt
  · simp
  · have ih := splitBucketsAux_flatten h hh (L.drop h)
    rw [List.flatten_cons, ih, List.take_append_drop]
termination_by L.length
decreasing_by
  have : 2 * h ≤ L.length := Nat.le_of_not_lt _hlt
  have : (L.drop h).length = L.length - h := List.length_drop
  omega

/-- When `h ≤ L.length` and `1 ≤ h`, every bucket in `splitBucketsAux h hh L` has length in `[h, 2*h - 1]`. -/
theorem splitBucketsAux_bounds {α : Type*} (h : Nat) (hh : 1 ≤ h) :
    ∀ L : List α, h ≤ L.length →
      ∀ B ∈ splitBucketsAux h hh L, h ≤ B.length ∧ B.length < 2 * h := by
  intro L hlen
  unfold splitBucketsAux
  split_ifs with _hlt
  · intro B hB
    simp only [List.mem_singleton] at hB
    subst hB
    exact ⟨hlen, _hlt⟩
  · intro B hB
    simp only [List.mem_cons] at hB
    rcases hB with rfl | hB_tail
    · rw [List.length_take]
      omega
    · have hdrop : h ≤ (L.drop h).length := by rw [List.length_drop]; omega
      exact splitBucketsAux_bounds h hh (L.drop h) hdrop B hB_tail
termination_by L => L.length
decreasing_by
  have : 2 * h ≤ L.length := Nat.le_of_not_lt _hlt
  have : (L.drop h).length = L.length - h := List.length_drop
  omega

/-- If `L` has no duplicates and `1 ≤ L.length`, `splitBucketsAux h hh L` has length `≤ L.length`,
is nonempty when `h ≤ L.length`, and every bucket has `B.Nodup`. -/
theorem splitBucketsAux_nodup_and_len {α : Type*} (h : Nat) (hh : 1 ≤ h) :
    ∀ L : List α, h ≤ L.length → L.Nodup →
      0 < (splitBucketsAux h hh L).length ∧
      (splitBucketsAux h hh L).length ≤ L.length ∧
      ∀ B ∈ splitBucketsAux h hh L, B.Nodup := by
  intro L hlen hnd
  unfold splitBucketsAux
  split_ifs with _hlt
  · refine ⟨by simp, by simp; omega, fun B hB => ?_⟩
    simp only [List.mem_singleton] at hB
    exact hB ▸ hnd
  · have hdrop_len : h ≤ (L.drop h).length := by rw [List.length_drop]; omega
    have hnd_take : (L.take h).Nodup := hnd.sublist (List.take_sublist h L)
    have hnd_drop : (L.drop h).Nodup := hnd.sublist (List.drop_sublist h L)
    obtain ⟨_, hlen_tail, hnd_tail⟩ := splitBucketsAux_nodup_and_len h hh (L.drop h) hdrop_len hnd_drop
    refine ⟨by simp, ?_, fun B hB => ?_⟩
    · simp only [List.length_cons, List.length_drop] at hlen_tail ⊢
      omega
    · simp only [List.mem_cons] at hB
      rcases hB with rfl | hB_tail
      · exact hnd_take
      · exact hnd_tail B hB_tail
termination_by L => L.length
decreasing_by
  have : 2 * h ≤ L.length := Nat.le_of_not_lt _hlt
  have : (L.drop h).length = L.length - h := List.length_drop
  omega

/-- Sum of `filter` counts across `splitBucketsAux h hh L` equals the `filter` count on `L`. -/
theorem sum_count_splitBucketsAux {α : Type*} (h : Nat) (hh : 1 ≤ h) (p : α → Bool) (L : List α) :
    ((splitBucketsAux h hh L).map fun B => (B.filter p).length).sum = (L.filter p).length := by
  have hflat : (splitBucketsAux h hh L).flatten = L := splitBucketsAux_flatten h hh L
  calc ((splitBucketsAux h hh L).map fun B => (B.filter p).length).sum
      = ((splitBucketsAux h hh L).map (List.filter p)).flatten.length := by
          rw [List.length_flatten, List.map_map]; rfl
    _ = ((splitBucketsAux h hh L).flatten.filter p).length := by rw [List.filter_flatten]
    _ = (L.filter p).length := by rw [hflat]

end SeedAndBuckets

end PNP.Tal15JoffeAndDecomposeCore
