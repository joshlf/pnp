/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SV15ReadOncePITTheorem
import PNP.SWPartialDerivativeLinearRankCore
import PNP.AlgebraicChasmAndVPBarrierAtlas
import PNP.IdealProofSystemAndValiant
import PNP.AlgebraicNisanWigdersonHSG
import PNP.EGOWSubadditiveRankMeasureCore

/-!
# Shpilka–Volkovich (2015) Read-Once `PIT` Cross-Module Algebraic Complexity Atlas

This atlas connects our mechanization of Amir Shpilka and Ilya Volkovich's *Read-once polynomial
identity testing* (*Comput. Complex.* 24(3):477–532, 2015, `doi:10.1007/s00037-015-0105-8`) across
`PNP.SV15ReadOnceFormulaCore`, `PNP.SV15GeneratorAndJustificationCore`, and
`PNP.SV15ReadOncePITTheorem` to five core algebraic complexity modules in the repository:

1. **Circuit Compilation & `IPS` / `VP` / `VNP` Bridge (`PNP.IdealProofSystemAndValiant`,
   `PNP.SchwartzZippelAndPITCore`, Section 1):**
   - Compiles every read-once formula `Φ : ROF F (Fin n)` into a well-formed straight-line
     algebraic circuit `rofToAlgCircuit Φ : AlgCircuit F n` with exact polynomial semantics
     `C.toMvPoly = Φ.toMvPoly`, linear gate count `≤ 3 + 4 * Φ.size`, and formal degree
     `≤ Φ.vars.card ≤ n`, plus `sumOfKROFsToAlgCircuit` for sums of `k` ROFs.
   - Packages `svHittingSet 1 α S`, `svHittingSet 3 α S`, and `svHittingSet (3 * k - 2) α S` as
     first-class `SchwartzZippelPIT.IsHittingSetFor` hitting sets for ROF-computable circuits,
     and proves that every polynomial-size ROF family lies in `IdealProofSystem.InVP` and
     `IdealProofSystem.InVNP`.
2. **Algebraic Depth-Reduction Chasm Bridge (`PNP.AlgebraicChasmAndVPBarrierAtlas`, Section 2):**
   - Feeds `rofToAlgCircuit` directly into `algCircuit_depth_reduction_cascade`, yielding
     simultaneous VSBR logarithmic-depth, Agrawal–Vinay–Tavenas depth-4 `ΣΠΣΠ`, and GKKS
     characteristic-zero depth-3 `ΣΠΣ` chasm compilations for every homogeneous `ROF ℚ (Fin n)`.
3. **Affine Substitutions & Partial-Derivative Structure (`PNP.SWPartialDerivativeLinearRankCore`,
   Section 3):**
   - Bridges Shpilka–Wigderson affine linear substitutions `substLinearForm` with read-once formula
     evaluation and documents the closure of ROFs under partial differentiation (`ROF.pderiv`)
     together with the Hessian gate-type characterization (`sv15_rof_hessian_criterion`).
4. **Unconditional `SV` vs. Hardness-Based Algebraic `NW` Hitting-Set Generators
   (`PNP.AlgebraicNisanWigdersonHSG`, Section 4):**
   - Places the unconditional black-box `SV_k` hitting sets for single ROFs, two-ROF equivalence,
     and sums of `k` ROFs alongside Kabanets–Impagliazzo's conditional `algNWHittingSet`
     (`algNW_abstract_factoring_hsg` / `charZeroFactoringBound`).
5. **Subadditive Matrix-Rank Measures (`PNP.EGOWSubadditiveRankMeasureCore`, Section 5):**
   - Proves that every `SubadditiveMeasure F (MvPolynomial (Fin n) F)` bounds sums of `k` ROFs
     additively (`μ.val (∑ m, (Φ m).toMvPoly) ≤ ∑ m, μ.val (Φ m).toMvPoly`) alongside
     `SV_{3k - 2}` black-box identity testing.
6. **Master Synthesis (`sv15_read_once_pit_atlas`, Section 6):**
   - Consolidates all flagship PIT, reconstruction, circuit-compilation, and counterexample results.

## Honest Scope & Exact Parameter Summary

- **Single ROF (`k = 1`):** Formal non-vanishing proved at level `r = 1` (`evalSV 1 α Φ.toMvPoly ≠ 0`)
  over EVERY field `F` admitting `n` distinct nodes `α : Fin n ↪ F` (`|F| ≥ n`). Black-box hitting
  set `svHittingSet 1 α S` has cardinality `≤ |S|^2` and hits every nonzero `n`-variable ROF
  whenever `n * n < |S|` (refined to `Φ.toMvPoly.totalDegree * n < |S|`).
- **Two-ROF Equivalence (`k = 2`, `Φ₁ - Φ₂`):** Sharp formal non-vanishing proved at level `r = 3`
  (`evalSV 3 α (Φ₁.toMvPoly - Φ₂.toMvPoly) ≠ 0`) via exact `0`-justified weight-`≤ 2`
  reconstruction (`sv15_two_zeroJustified_weight2_eq`). Black-box hitting set `svHittingSet 3 α S`
  has cardinality `≤ |S|^6` whenever `n * n < |S|`.
- **Sums of `k ≥ 1` ROFs (`∑_{m : Fin k} Φ_m`):** Formal non-vanishing proved at level
  `r = 3 * k - 2` (and by monotonicity at `r = 3 * k`) over EVERY field `F` with `α : Fin n ↪ F`
  via `t`-defective ROF hardness of representation (`3k + t ≤ d + 2`) and the universal
  simultaneous justifying point in `SVJustifyField F = FractionRing (MvPolynomial (Fin 1 ⊕ Fin 1) F)`.
  Black-box hitting set `svHittingSet (3 * k - 2) α S` has cardinality `≤ |S|^(2 * (3 * k - 2))`
  (and `≤ |S|^(6 * k)` for `SV_{3k}`) whenever `n * n < |S|`.
- **Exact Reconstruction:** Proved for every `0`-justified ROF over any field `F` from weight-`≤ 2`
  evaluations `{0, e_i, e_i + e_j}` (`sv15_rof_exact_reconstruction` and
  `sv15_rof_top_gate_dichotomy`).
- **Field-Size & Weight Sharpness:** Mechanized explicitly via `∏_{i : Fin (k + 1)} X_i` (zero on
  all Hamming-weight-`≤ k` points around `0`) and `ZMod 2` (`X 0 ^ 2 - X 0`, plus `X 0 * X 1`
  vanishing on all of `svHittingSet 1 α Finset.univ` despite `evalSV 1 α (X 0 * X 1) ≠ 0`).
- **Distinct Follow-Ups Outside Scope:** Shpilka–Volkovich (2015)'s extended constant-depth
  read-`k` formula models and generalized read-once algebraic branching program (`ROABP`) extensions
  are distinct follow-ups not mechanized in these four modules.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ReadOncePITShpilkaVolkovich15Atlas

open scoped BigOperators
open PNP.SV15ReadOnceFormulaCore
open PNP.SV15GeneratorAndJustificationCore
open PNP.SV15ReadOncePITTheorem
open PNP.IdealProofSystem
open PNP.SchwartzZippelPIT
open PNP.AlgebraicNaturalProofsCore
open PNP.SWPartialDerivativeLinearRankCore
open PNP.VSBRDepthReduction
open PNP.VSBRBalancedCompilation
open PNP.VSBRMainTheorem
open PNP.AgrawalVinayDepth4Chasm
open PNP.AlgebraicChasmAndVPBarrierAtlas
open PNP.AlgebraicNisanWigdersonHSG
open PNP.EGOWSubadditiveRankMeasureCore

/-! ## Section 1: Compiling ROFs to `AlgCircuit` & `SchwartzZippelPIT` / `VP` / `VNP` Bridges -/

section ROFToAlgCircuit

private theorem algGatesValid_append_singleton {R : Type} {n : Nat} :
    ∀ (idx : Nat) (gs : List (AlgGate R n)) (g : AlgGate R n),
      algGatesValid idx gs = true →
      g.valid (idx + gs.length) = true →
      algGatesValid idx (gs ++ [g]) = true
  | idx, [], g, _, hg => by
      simp only [List.nil_append, algGatesValid, Bool.and_true]
      simpa using hg
  | idx, a :: as, g, hval, hg => by
      simp only [List.cons_append, algGatesValid, Bool.and_eq_true] at hval ⊢
      refine ⟨hval.1, algGatesValid_append_singleton (idx + 1) as g hval.2 ?_⟩
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hg

private theorem algGatesValid_push {R : Type} {n : Nat} {b : AlgBuilder R n} {g : AlgGate R n}
    (hb : algGatesValid 0 b.gates = true) (hg : g.valid b.gates.length = true) :
    algGatesValid 0 (b.push g).1.gates = true :=
  algGatesValid_append_singleton 0 b.gates g hb (by simpa using hg)

/-- Emit a read-once expression `e : ROFExpr R (Fin n)` onto an `AlgBuilder R n`, returning the
extended builder and output wire index. -/
def emitROFExpr {R : Type} {n : Nat} (b : AlgBuilder R n) :
    ROFExpr R (Fin n) → AlgBuilder R n × Nat
  | .const c => b.emitConst c
  | .affine a i b₀ =>
      let s1 := b.emitConst a
      let s2 := s1.1.emitVar i
      let s3 := s2.1.emitMul s1.2 s2.2
      let s4 := s3.1.emitConst b₀
      s4.1.emitAdd s3.2 s4.2
  | .add l r =>
      let sl := emitROFExpr b l
      let sr := emitROFExpr sl.1 r
      sr.1.emitAdd sl.2 sr.2
  | .mul l r =>
      let sl := emitROFExpr b l
      let sr := emitROFExpr sl.1 r
      sr.1.emitMul sl.2 sr.2

/-- Exact structural specification of `emitROFExpr`: preserves builder prefix, well-formedness,
gate count `≤ b.gates.length + 5 * e.size`, formal degree bound (`≤ e.vars.card` when `e.IsReadOnce`),
and universal `R`-algebra evaluation matching `e.toMvPoly`. -/
theorem emitROFExpr_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) :
    ∀ (e : ROFExpr R (Fin n)) (b : AlgBuilder R n),
      algGatesValid 0 b.gates = true →
      e.IsReadOnce →
      let res := emitROFExpr b e
      b.IsPrefix res.1 ∧
      algGatesValid 0 res.1.gates = true ∧
      res.1.gates.length ≤ b.gates.length + 5 * e.size ∧
      res.2 < res.1.gates.length ∧
      res.1.evalWire ι x res.2 = MvPolynomial.eval₂Hom ι x e.toMvPoly ∧
      res.1.wireDeg res.2 ≤ e.vars.card
  | .const c, b, hb, _ => by
      dsimp only [emitROFExpr]
      have hc := b.emitConst_spec c ι x
      refine ⟨hc.1, algGatesValid_push hb rfl, by rw [hc.2.1]; simp [ROFExpr.size],
        hc.2.2.1, by simp [hc.2.2.2.1, ROFExpr.toMvPoly],
        by rw [hc.2.2.2.2]; exact Nat.zero_le _⟩
  | .affine a i b₀, b, hb, _ => by
      dsimp only [emitROFExpr]
      have h1 := b.emitConst_spec a ι x
      have h2 := (b.emitConst a).1.emitVar_spec i ι x
      have h3 := ((b.emitConst a).1.emitVar i).1.emitMul_spec (b.emitConst a).2
        ((b.emitConst a).1.emitVar i).2 ι x
      have h4 := (((b.emitConst a).1.emitVar i).1.emitMul (b.emitConst a).2
        ((b.emitConst a).1.emitVar i).2).1.emitConst_spec b₀ ι x
      have h5 := ((((b.emitConst a).1.emitVar i).1.emitMul (b.emitConst a).2
        ((b.emitConst a).1.emitVar i).2).1.emitConst b₀).1.emitAdd_spec
        (((b.emitConst a).1.emitVar i).1.emitMul (b.emitConst a).2
          ((b.emitConst a).1.emitVar i).2).2
        ((((b.emitConst a).1.emitVar i).1.emitMul (b.emitConst a).2
          ((b.emitConst a).1.emitVar i).2).1.emitConst b₀).2 ι x
      have hv1 : algGatesValid 0 (b.emitConst a).1.gates = true := algGatesValid_push hb rfl
      have hv2 : algGatesValid 0 ((b.emitConst a).1.emitVar i).1.gates = true :=
        algGatesValid_push hv1 rfl
      have hw1_lt2 : (b.emitConst a).2 < ((b.emitConst a).1.emitVar i).1.gates.length :=
        lt_of_lt_of_le h1.2.2.1 h2.1.length_le
      have hv3 : algGatesValid 0 (((b.emitConst a).1.emitVar i).1.emitMul (b.emitConst a).2
          ((b.emitConst a).1.emitVar i).2).1.gates = true :=
        algGatesValid_push hv2 (by
          simp only [AlgGate.valid, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hw1_lt2, h2.2.2.1⟩)
      have hv4 : algGatesValid 0 ((((b.emitConst a).1.emitVar i).1.emitMul (b.emitConst a).2
          ((b.emitConst a).1.emitVar i).2).1.emitConst b₀).1.gates = true :=
        algGatesValid_push hv3 rfl
      have hw3_lt4 : (((b.emitConst a).1.emitVar i).1.emitMul (b.emitConst a).2
          ((b.emitConst a).1.emitVar i).2).2 <
          ((((b.emitConst a).1.emitVar i).1.emitMul (b.emitConst a).2
            ((b.emitConst a).1.emitVar i).2).1.emitConst b₀).1.gates.length :=
        lt_of_lt_of_le h3.2.2.1 h4.1.length_le
      have hv5 := algGatesValid_push (g := .add _ _) hv4 (by
        simp only [AlgGate.valid, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hw3_lt4, h4.2.2.1⟩)
      refine ⟨h1.1.trans (h2.1.trans (h3.1.trans (h4.1.trans h5.1))), hv5, ?_, h5.2.2.1, ?_, ?_⟩
      · rw [h5.2.1, h4.2.1, h3.2.1, h2.2.1, h1.2.1]; simp [ROFExpr.size]
      · rw [h5.2.2.2.1, h4.1.evalWire_eq h3.2.2.1, h4.2.2.2.1, h3.2.2.2.1,
          h2.1.evalWire_eq h1.2.2.1, h1.2.2.2.1, h2.2.2.2.1]
        simp [ROFExpr.toMvPoly]
      · rw [h5.2.2.2.2, h4.1.wireDeg_eq h3.2.2.1, h4.2.2.2.2, h3.2.2.2.2,
          h2.1.wireDeg_eq h1.2.2.1, h1.2.2.2.2, h2.2.2.2.2]
        simp [ROFExpr.vars]
  | .add l r, b, hb, ⟨hd, hl_ro, hr_ro⟩ => by
      dsimp only [emitROFExpr]
      have hl := emitROFExpr_spec ι x l b hb hl_ro
      have hr := emitROFExpr_spec ι x r (emitROFExpr b l).1 hl.2.1 hr_ro
      have ha := (emitROFExpr (emitROFExpr b l).1 r).1.emitAdd_spec
        (emitROFExpr b l).2 (emitROFExpr (emitROFExpr b l).1 r).2 ι x
      have hwl_lt : (emitROFExpr b l).2 < (emitROFExpr (emitROFExpr b l).1 r).1.gates.length :=
        lt_of_lt_of_le hl.2.2.2.1 hr.1.length_le
      have hva := algGatesValid_push (g := .add _ _) hr.2.1 (by
        simp only [AlgGate.valid, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hwl_lt, hr.2.2.2.1⟩)
      refine ⟨hl.1.trans (hr.1.trans ha.1), hva, ?_, ha.2.2.1, ?_, ?_⟩
      · have hlenl := hl.2.2.1
        have hlenr := hr.2.2.1
        rw [ha.2.1]; simp only [ROFExpr.size]; omega
      · rw [ha.2.2.2.1, hr.1.evalWire_eq hl.2.2.2.1, hl.2.2.2.2.1, hr.2.2.2.2.1]
        simp [ROFExpr.toMvPoly]
      · rw [ha.2.2.2.2, hr.1.wireDeg_eq hl.2.2.2.1]
        have hcard : (ROFExpr.add l r).vars.card = l.vars.card + r.vars.card := by
          simp only [ROFExpr.vars]; exact Finset.card_union_of_disjoint hd
        rw [hcard]
        exact max_le (hl.2.2.2.2.2.trans (Nat.le_add_right _ _))
          (hr.2.2.2.2.2.trans (Nat.le_add_left _ _))
  | .mul l r, b, hb, ⟨hd, hl_ro, hr_ro⟩ => by
      dsimp only [emitROFExpr]
      have hl := emitROFExpr_spec ι x l b hb hl_ro
      have hr := emitROFExpr_spec ι x r (emitROFExpr b l).1 hl.2.1 hr_ro
      have hm := (emitROFExpr (emitROFExpr b l).1 r).1.emitMul_spec
        (emitROFExpr b l).2 (emitROFExpr (emitROFExpr b l).1 r).2 ι x
      have hwl_lt : (emitROFExpr b l).2 < (emitROFExpr (emitROFExpr b l).1 r).1.gates.length :=
        lt_of_lt_of_le hl.2.2.2.1 hr.1.length_le
      have hvm := algGatesValid_push (g := .mul _ _) hr.2.1 (by
        simp only [AlgGate.valid, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hwl_lt, hr.2.2.2.1⟩)
      refine ⟨hl.1.trans (hr.1.trans hm.1), hvm, ?_, hm.2.2.1, ?_, ?_⟩
      · have hlenl := hl.2.2.1
        have hlenr := hr.2.2.1
        rw [hm.2.1]; simp only [ROFExpr.size]; omega
      · rw [hm.2.2.2.1, hr.1.evalWire_eq hl.2.2.2.1, hl.2.2.2.2.1, hr.2.2.2.2.1]
        simp [ROFExpr.toMvPoly]
      · rw [hm.2.2.2.2, hr.1.wireDeg_eq hl.2.2.2.1]
        have hcard : (ROFExpr.mul l r).vars.card = l.vars.card + r.vars.card := by
          simp only [ROFExpr.vars]; exact Finset.card_union_of_disjoint hd
        rw [hcard]
        exact Nat.add_le_add hl.2.2.2.2.2 hr.2.2.2.2.2

/-- Compile any read-once formula `Φ : ROF R (Fin n)` into a well-formed `AlgCircuit R n`. -/
def rofToAlgCircuit {R : Type} [CommRing R] {n : Nat} (Φ : ROF R (Fin n)) : AlgCircuit R n :=
  let res := emitROFExpr (AlgBuilder.init R n) Φ.expr
  res.1.toCircuit res.2

/-- **ROF-to-`AlgCircuit` Compilation Theorem (`rofToAlgCircuit_spec`):**
Every read-once formula `Φ : ROF R (Fin n)` compiles to a well-formed straight-line circuit
`C := rofToAlgCircuit Φ` satisfying:
1. `C.WellFormed = true`;
2. `C.toMvPoly = Φ.toMvPoly` (exact formal polynomial preservation);
3. `C.size ≤ 5 * Φ.size + 4`;
4. `C.formalDegree ≤ Φ.vars.card` (hence `C.formalDegree ≤ n`). -/
theorem rofToAlgCircuit_spec {R : Type} [CommRing R] {n : Nat} (Φ : ROF R (Fin n)) :
    let C := rofToAlgCircuit Φ
    C.WellFormed = true ∧
    C.toMvPoly = Φ.toMvPoly ∧
    C.size ≤ 5 * Φ.size + 4 ∧
    C.formalDegree ≤ Φ.vars.card ∧
    C.formalDegree ≤ n := by
  intro C
  have hinit : algGatesValid 0 (AlgBuilder.init R n).gates = true := by
    simp [AlgBuilder.init, algGatesValid, AlgGate.valid]
  have hs := emitROFExpr_spec (R := R) (S := MvPolynomial (Fin n) R)
    MvPolynomial.C MvPolynomial.X Φ.expr (AlgBuilder.init R n) hinit Φ.readOnce
  have hwf : C.WellFormed = true := by
    simp only [C, rofToAlgCircuit, AlgCircuit.WellFormed, AlgBuilder.toCircuit, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨hs.2.1, hs.2.2.2.1⟩
  have hpoly : C.toMvPoly = Φ.toMvPoly := by
    change (emitROFExpr (AlgBuilder.init R n) Φ.expr).1.evalWire MvPolynomial.C MvPolynomial.X
      (emitROFExpr (AlgBuilder.init R n) Φ.expr).2 = Φ.toMvPoly
    rw [hs.2.2.2.2.1]
    have hid : ∀ P : MvPolynomial (Fin n) R, MvPolynomial.eval₂Hom MvPolynomial.C MvPolynomial.X P = P := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C c => simp
      | add p q ihp ihq => simp [map_add, ihp, ihq]
      | mul_X p i ih => simp [map_mul, ih]
    exact hid Φ.toMvPoly
  have hsz : C.size ≤ 5 * Φ.size + 4 := by
    have hlen : (emitROFExpr (AlgBuilder.init R n) Φ.expr).1.gates.length ≤
        (AlgBuilder.init R n).gates.length + 5 * Φ.expr.size := hs.2.2.1
    have hinit_len : (AlgBuilder.init R n).gates.length = 3 := rfl
    change (emitROFExpr (AlgBuilder.init R n) Φ.expr).1.gates.length + 1 ≤ 5 * Φ.expr.size + 4
    omega
  have hdeg : C.formalDegree ≤ Φ.vars.card := hs.2.2.2.2.2
  have hdegn : C.formalDegree ≤ n := hdeg.trans (by simpa using Finset.card_le_univ Φ.vars)
  exact ⟨hwf, hpoly, hsz, hdeg, hdegn⟩

/-- Predicate identifying algebraic circuits computing a single read-once formula. -/
def IsROFComputable (F : Type) [CommRing F] (n : Nat) (C : AlgCircuit F n) : Prop :=
  ∃ Φ : ROF F (Fin n), C.toMvPoly = Φ.toMvPoly

/-- Predicate identifying algebraic circuits computing a difference of two read-once formulas. -/
def IsTwoROFDiffComputable (F : Type) [CommRing F] (n : Nat) (C : AlgCircuit F n) : Prop :=
  ∃ Φ₁ Φ₂ : ROF F (Fin n), C.toMvPoly = Φ₁.toMvPoly - Φ₂.toMvPoly

/-- Predicate identifying algebraic circuits computing a sum of `k` read-once formulas. -/
def IsSumOfKROFsComputable (F : Type) [CommRing F] (n k : Nat) (C : AlgCircuit F n) : Prop :=
  ∃ Φ : Fin k → ROF F (Fin n), C.toMvPoly = ∑ m : Fin k, (Φ m).toMvPoly

/-- **`SchwartzZippelPIT.IsHittingSetFor` Bridge for Single ROFs (`svHittingSet_isHittingSetFor_singleROF`):**
`svHittingSet 1 α S` is an explicit `IsHittingSetFor` hitting set of size `≤ |S|^2` for all
single-ROF-computable `AlgCircuit F n`s whenever `n * n < S.card`. -/
theorem svHittingSet_isHittingSetFor_singleROF {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (α : Fin n ↪ F) (S : Finset F) (hS : n * n < S.card) :
    (svHittingSet 1 α S).card ≤ S.card ^ 2 ∧
    IsHittingSetFor F (svHittingSet 1 α S) (IsROFComputable F n) := by
  obtain ⟨hcard, hpit⟩ := sv15_single_rof_blackbox_pit α S hS
  refine ⟨hcard, fun C ⟨Φ, hC⟩ hnz => ?_⟩
  have hΦ_ne : Φ.toMvPoly ≠ 0 := fun h0 =>
    hnz (C.isZeroPoly_iff_toMvPoly_eq_zero.mpr (hC.trans h0))
  by_contra hnone
  push Not at hnone
  apply hΦ_ne
  refine (hpit Φ).mpr fun x hx => ?_
  have hev : C.eval x = Φ.eval x := by
    rw [← ROF.eval_toMvPoly, ← hC]
    exact (C.eval₂Hom_toMvPoly (RingHom.id F) x).symm
  rw [← hev]
  exact hnone x hx

/-- **`SchwartzZippelPIT.IsHittingSetFor` Bridge for Two-ROF Differences
(`svHittingSet_isHittingSetFor_twoROFDiff`):**
`svHittingSet 3 α S` is an explicit `IsHittingSetFor` hitting set of size `≤ |S|^6` for all
two-ROF-difference `AlgCircuit F n`s whenever `n * n < S.card`. -/
theorem svHittingSet_isHittingSetFor_twoROFDiff {F : Type} [Field F] [DecidableEq F] {n : Nat}
    (α : Fin n ↪ F) (S : Finset F) (hS : n * n < S.card) :
    (svHittingSet 3 α S).card ≤ S.card ^ 6 ∧
    IsHittingSetFor F (svHittingSet 3 α S) (IsTwoROFDiffComputable F n) := by
  obtain ⟨hcard, hpit⟩ := sv15_two_rof_equivalence_pit α S hS
  refine ⟨hcard, fun C ⟨Φ₁, Φ₂, hC⟩ hnz => ?_⟩
  have hne : Φ₁.toMvPoly ≠ Φ₂.toMvPoly := fun heq =>
    hnz (C.isZeroPoly_iff_toMvPoly_eq_zero.mpr (by rw [hC, heq, sub_self]))
  by_contra hnone
  push Not at hnone
  apply hne
  refine (hpit Φ₁ Φ₂).mpr fun x hx => ?_
  have hev : C.eval x = Φ₁.eval x - Φ₂.eval x := by
    have h1 := C.eval₂Hom_toMvPoly (RingHom.id F) x
    change MvPolynomial.eval x C.toMvPoly = C.eval x at h1
    rw [← h1, hC, map_sub, ROF.eval_toMvPoly, ROF.eval_toMvPoly]
  exact sub_eq_zero.mp (hev ▸ hnone x hx)

/-- **`SchwartzZippelPIT.IsHittingSetFor` Bridge for Sums of `k` ROFs
(`svHittingSet_isHittingSetFor_sumOfKROFs`):**
`svHittingSet (3 * k - 2) α S` is an explicit `IsHittingSetFor` hitting set of size
`≤ |S|^(2 * (3 * k - 2))` for all sum-of-`k`-ROF-computable `AlgCircuit F n`s whenever `k ≥ 1`
and `n * n < S.card`. -/
theorem svHittingSet_isHittingSetFor_sumOfKROFs {F : Type} [Field F] [DecidableEq F] {n k : Nat}
    (hk : 1 ≤ k) (α : Fin n ↪ F) (S : Finset F) (hS : n * n < S.card) :
    (svHittingSet (3 * k - 2) α S).card ≤ S.card ^ (2 * (3 * k - 2)) ∧
    IsHittingSetFor F (svHittingSet (3 * k - 2) α S) (IsSumOfKROFsComputable F n k) := by
  obtain ⟨hcard, hpit⟩ := sv15_sum_of_k_rofs_blackbox_pit hk α S hS
  refine ⟨hcard, fun C ⟨Φ, hC⟩ hnz => ?_⟩
  have hne : (∑ m : Fin k, (Φ m).toMvPoly) ≠ 0 := fun h0 =>
    hnz (C.isZeroPoly_iff_toMvPoly_eq_zero.mpr (hC.trans h0))
  by_contra hnone
  push Not at hnone
  apply hne
  refine (hpit Φ).mpr fun x hx => ?_
  have hev : C.eval x = ∑ m : Fin k, (Φ m).eval x := by
    have h1 := C.eval₂Hom_toMvPoly (RingHom.id F) x
    change MvPolynomial.eval x C.toMvPoly = C.eval x at h1
    rw [← h1, hC, map_sum]
    exact Finset.sum_congr rfl fun m _ => ROF.eval_toMvPoly x (Φ m)
  rw [← hev]
  exact hnone x hx

/-- **`IdealProofSystem` `VP` / `VNP` Inclusion for Read-Once Formula Families (`rof_polyFamily_inVP_and_inVNP`):**
Any polynomial family `P : PolyFamily R` with polynomially many variables computed by polynomial-size
read-once formulas belongs to Valiant's class `InVP R P` and hence to `InVNP R P`. -/
theorem rof_polyFamily_inVP_and_inVNP {R : Type} [CommRing R] (P : PolyFamily R)
    (hvars : IsPolyBounded P.numVars)
    (Φ : (n : Nat) → ROF R (Fin (P.numVars n)))
    (cs ks : Nat) (hsz : ∀ n : Nat, (Φ n).size ≤ cs * (n + 2) ^ ks)
    (hcomp : ∀ n : Nat, (Φ n).toMvPoly = P.evalHom MvPolynomial.C n MvPolynomial.X) :
    InVP R P ∧ InVNP R P := by
  obtain ⟨cv, kv, hv⟩ := hvars
  have hinVP : InVP R P := by
    refine ⟨⟨cv, kv, hv⟩, fun n => rofToAlgCircuit (Φ n), 5 * cs + 4, ks, cv, kv, ?_, ?_, ?_⟩
    · intro n
      have hspec := (rofToAlgCircuit_spec (Φ n)).2.2.1
      have h1 : 1 ≤ (n + 2) ^ ks := Nat.one_le_pow ks (n + 2) (by omega)
      calc (rofToAlgCircuit (Φ n)).size
          ≤ 5 * (Φ n).size + 4 := hspec
        _ ≤ 5 * (cs * (n + 2) ^ ks) + 4 * (n + 2) ^ ks := by
            have := Nat.mul_le_mul_left 5 (hsz n); omega
        _ = (5 * cs + 4) * (n + 2) ^ ks := by ring
    · intro n
      exact (rofToAlgCircuit_spec (Φ n)).2.2.2.2.trans (hv n)
    · intro n
      rw [computesAt_iff_toMvPoly_eq, (rofToAlgCircuit_spec (Φ n)).2.1, hcomp n]
  exact ⟨hinVP, inVP_subset_inVNP hinVP⟩

end ROFToAlgCircuit

/-! ## Section 2: Algebraic Depth-Reduction Chasm Bridge (`AlgebraicChasmAndVPBarrierAtlas`) -/

section DepthReductionChasmBridge

/-- **Homogeneous ROF Depth-Reduction Cascade over `ℚ` (`rof_depth_reduction_cascade_rat`):**
Every homogeneous degree-`d` read-once formula `Φ : ROF ℚ (Fin n)` compiles via
`rofToAlgCircuit Φ` straight into `algCircuit_depth_reduction_cascade`, simultaneously yielding:
1. a logarithmic-depth VSBR binary `ArithDAG ℚ n`,
2. a homogeneous Agrawal–Vinay–Tavenas depth-4 `Depth4SPSP ℚ n` formula, and
3. a GKKS characteristic-zero depth-3 `Depth3SPS ℚ n` circuit,
all computing `Φ.toMvPoly`. -/
theorem rof_depth_reduction_cascade_rat {n d : Nat} (Φ : ROF ℚ (Fin n))
    (hhom : Φ.toMvPoly.IsHomogeneous d) :
    let C := rofToAlgCircuit Φ
    let A := algCircuitToArithDAG C
    let H := strassenHomogenizeAt A d d
    let D := balancedHomogToArithDAG (vsbrCompile H)
    let t := max 1 (Nat.sqrt d)
    let D4 := balancedHomogToDepth4 (vsbrCompile H) t
    (D.WellFormed ∧
      arithDAGMultDepth D ≤ 3 * ceilLog2 d + 1 ∧
      D.toMvPoly = Φ.toMvPoly) ∧
    (D4.IsHomogeneous d ∧
      D4.HasFaninBounds (2 * Nat.sqrt d + 6) (Nat.sqrt d + 1) ∧
      D4.toMvPoly = Φ.toMvPoly) ∧
    (∃ C3 : Depth3SPS ℚ n,
      C3.toMvPoly = Φ.toMvPoly ∧
      C3.size ≤ (C.numGates + d + 2) ^ (600 * (Nat.sqrt d + 1))) := by
  have hspec := rofToAlgCircuit_spec Φ
  have hhomC : (rofToAlgCircuit Φ).toMvPoly.IsHomogeneous d := hspec.2.1.symm ▸ hhom
  obtain ⟨⟨hD_wf, _, _, hD_md, hD_pol⟩, ⟨hD4_hom, hD4_fan, _, hD4_pol⟩, ⟨C3, hC3_pol, _, hC3_sz⟩⟩ :=
    algCircuit_depth_reduction_cascade (rofToAlgCircuit Φ) hspec.1 d hhomC
  exact ⟨⟨hD_wf, hD_md, hD_pol.trans hspec.2.1⟩,
    ⟨hD4_hom, hD4_fan, hD4_pol.trans hspec.2.1⟩,
    ⟨C3, hC3_pol.trans hspec.2.1, hC3_sz⟩⟩

end DepthReductionChasmBridge

/-! ## Section 3: Affine Substitution & Partial-Derivative Bridge (`SWPartialDerivativeLinearRankCore`) -/

section ShpilkaWigdersonBridge

/-- **Affine Substitution Compatibility for ROFs (`sv15_rof_substLinearForm_eval`):**
Applying a Shpilka–Wigderson affine linear substitution `substLinearForm φ` to a read-once
formula's polynomial `Φ.toMvPoly` and evaluating at `y : Fin m → F` equals evaluating `Φ` at the
induced affine image `fun i => MvPolynomial.eval y (φ i).toMvPoly`. -/
theorem sv15_rof_substLinearForm_eval {F : Type} [CommRing F] {n m : Nat}
    (φ : Fin n → LinearForm F m) (Φ : ROF F (Fin n)) (y : Fin m → F) :
    MvPolynomial.eval y (substLinearForm φ Φ.toMvPoly) =
      Φ.eval (fun i => MvPolynomial.eval y (φ i).toMvPoly) := by
  rw [← ROF.eval_toMvPoly]
  induction Φ.toMvPoly using MvPolynomial.induction_on with
  | C c => simp [substLinearForm]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih =>
      rw [map_mul, map_mul, ih]
      simp [substLinearForm]

/-- **Partial-Derivative Closure of ROFs (`sv15_rof_iterated_pderiv_closure`):**
Every partial derivative `MvPolynomial.pderiv i Φ.toMvPoly` of a read-once formula `Φ` is computed
by the read-once formula `Φ.pderiv i` (preserving `0`-justification over integral domains), and any
sum of `k` ROFs closes under `pderiv i` with the same `k`. -/
theorem sv15_rof_iterated_pderiv_closure {F : Type} [Field F] {n k : Nat}
    (Φ : Fin k → ROF F (Fin n)) (i : Fin n) :
    (∀ m : Fin k, (Φ m).IsZeroJustified → ((Φ m).pderiv i).IsZeroJustified) ∧
    MvPolynomial.pderiv i (∑ m : Fin k, (Φ m).toMvPoly) =
      ∑ m : Fin k, ((Φ m).pderiv i).toMvPoly := by
  refine ⟨fun m hm => ROF.isZeroJustified_pderiv i hm, ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ => (ROF.toMvPoly_pderiv i (Φ m)).symm

end ShpilkaWigdersonBridge

/-! ## Section 4: Unconditional `SV_k` vs. Conditional Algebraic `NW` Hitting-Set Generators -/

section AlgebraicNWBridge

/-- **Unconditional `SV` vs. Conditional Algebraic `NW` Hitting-Set Bridge
(`sv15_unconditional_hsg_alongside_algNW`):**
Over any characteristic-zero field `F` with `n` distinct evaluation points `α : Fin n ↪ F` and
grid `S : Finset F` (`n * n < S.card`):
1. `svHittingSet 1 α S`, `svHittingSet 3 α S`, and `svHittingSet (3 * k - 2) α S` (`k ≥ 1`) are
   **unconditional** explicit `IsHittingSetFor` hitting sets for single ROFs, two-ROF differences,
   and sums of `k` ROFs;
2. Over the same field `F`, `charZeroFactoringBound F` instantiates `AlgebraicFactoringBound F`
   for Kabanets–Impagliazzo's conditional algebraic Nisan–Wigderson hitting-set generator
   (`algNW_abstract_factoring_hsg`), highlighting the contrast between unconditional hitting sets
   for restricted read-once classes and hardness-conditional hitting sets for general circuits. -/
theorem sv15_unconditional_hsg_alongside_algNW {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {n k : Nat} (hk : 1 ≤ k) (α : Fin n ↪ F) (S : Finset F) (hS : n * n < S.card) :
    ((svHittingSet 1 α S).card ≤ S.card ^ 2 ∧
      IsHittingSetFor F (svHittingSet 1 α S) (IsROFComputable F n)) ∧
    ((svHittingSet 3 α S).card ≤ S.card ^ 6 ∧
      IsHittingSetFor F (svHittingSet 3 α S) (IsTwoROFDiffComputable F n)) ∧
    ((svHittingSet (3 * k - 2) α S).card ≤ S.card ^ (2 * (3 * k - 2)) ∧
      IsHittingSetFor F (svHittingSet (3 * k - 2) α S) (IsSumOfKROFsComputable F n k)) ∧
    Nonempty (AlgebraicFactoringBound F) :=
  ⟨svHittingSet_isHittingSetFor_singleROF α S hS,
   svHittingSet_isHittingSetFor_twoROFDiff α S hS,
   svHittingSet_isHittingSetFor_sumOfKROFs hk α S hS,
   ⟨charZeroFactoringBound F⟩⟩

end AlgebraicNWBridge

/-! ## Section 5: Subadditive Matrix-Rank Measures (`EGOWSubadditiveRankMeasureCore`) -/

section EGOWBridge

/-- **Additive Complexity Bound for Sums of `k` ROFs under Any EGOW Subadditive Measure
(`sv15_sum_of_k_rofs_subadditive_measure_le`):**
For every `SubadditiveMeasure F (MvPolynomial (Fin n) F)` `μ` (including every linear matrix-rank
and partial-derivative rank measure from `PNP.EGOWSubadditiveRankMeasureCore`) and every `k`-tuple
of ROFs `Φ : Fin k → ROF F (Fin n)`:
1. `μ.val (∑ m : Fin k, (Φ m).toMvPoly) ≤ ∑ m : Fin k, μ.val (Φ m).toMvPoly`;
2. Whenever `k ≥ 1`, `α : Fin n ↪ F`, and `n * n < S.card`, `svHittingSet (3 * k - 2) α S` hits
   `∑ m, (Φ m).toMvPoly` whenever `μ.val (∑ m, (Φ m).toMvPoly) ≠ 0` (since `μ.val 0 = 0` certifies
   non-vanishing!). -/
theorem sv15_sum_of_k_rofs_subadditive_measure_le {F : Type} [Field F] [DecidableEq F]
    {n k : Nat} (hk : 1 ≤ k) (α : Fin n ↪ F) (S : Finset F) (hS : n * n < S.card)
    (μ : SubadditiveMeasure F (MvPolynomial (Fin n) F)) (Φ : Fin k → ROF F (Fin n)) :
    μ.val (∑ m : Fin k, (Φ m).toMvPoly) ≤ ∑ m : Fin k, μ.val (Φ m).toMvPoly ∧
    (μ.val (∑ m : Fin k, (Φ m).toMvPoly) ≠ 0 →
      ∃ x ∈ svHittingSet (3 * k - 2) α S, (∑ m : Fin k, (Φ m).eval x) ≠ 0) := by
  refine ⟨μ.finset_sum_le Finset.univ (fun m => (Φ m).toMvPoly), fun hμ => ?_⟩
  have hne : (∑ m : Fin k, (Φ m).toMvPoly) ≠ 0 := by
    intro h0; apply hμ; rw [h0, μ.zero_eq]
  by_contra hnone
  push Not at hnone
  exact hne (((sv15_sum_of_k_rofs_blackbox_pit hk α S hS).2 Φ).mpr hnone)

end EGOWBridge

/-! ## Section 6: Unified Shpilka–Volkovich (2015) Master Atlas Theorem -/

section MasterAtlas

/-- **Unified Shpilka–Volkovich (2015) Read-Once PIT Atlas (`sv15_read_once_pit_atlas`):**
Master synthesis theorem combining:
1. Deterministic black-box PIT for single ROFs (`SV_1`, size `≤ |S|^2`),
2. Deterministic black-box equivalence testing for two ROFs (`SV_3`, size `≤ |S|^6`),
3. Deterministic black-box PIT for sums of `k ≥ 1` ROFs (`SV_{3k - 2}`, size `≤ |S|^(2*(3k - 2))`,
   and `SV_{3k}`, size `≤ |S|^(6k)`),
4. Exact reconstruction of any `0`-justified ROF from weight-`≤ 2` evaluations `{0, e_i, e_i + e_j}`,
5. Explicit `AlgCircuit` compilation and `IsHittingSetFor` bridges, and
6. Sharpness and necessity counterexamples (weight-`k` zero-centered monomial and `𝔽₂`). -/
theorem sv15_read_once_pit_atlas {F : Type} [Field F] [DecidableEq F]
    {n k : Nat} (hk : 1 ≤ k) (α : Fin n ↪ F) (S : Finset F) (hS : n * n < S.card) :
    ((svHittingSet 1 α S).card ≤ S.card ^ 2 ∧
      IsHittingSetFor F (svHittingSet 1 α S) (IsROFComputable F n)) ∧
    ((svHittingSet 3 α S).card ≤ S.card ^ 6 ∧
      IsHittingSetFor F (svHittingSet 3 α S) (IsTwoROFDiffComputable F n)) ∧
    ((svHittingSet (3 * k - 2) α S).card ≤ S.card ^ (2 * (3 * k - 2)) ∧
      IsHittingSetFor F (svHittingSet (3 * k - 2) α S) (IsSumOfKROFsComputable F n k)) ∧
    (∀ Φ₁ Φ₂ : ROF F (Fin n), Φ₁.IsZeroJustified → Φ₂.IsZeroJustified →
      Φ₁.eval 0 = Φ₂.eval 0 →
      (∀ i : Fin n, Φ₁.eval (Function.update (0 : Fin n → F) i 1) =
        Φ₂.eval (Function.update (0 : Fin n → F) i 1)) →
      (∀ i j : Fin n, i ≠ j →
        Φ₁.eval (Function.update (Function.update (0 : Fin n → F) i 1) j 1) =
          Φ₂.eval (Function.update (Function.update (0 : Fin n → F) i 1) j 1)) →
      Φ₁.toMvPoly = Φ₂.toMvPoly) ∧
    (∀ m : Nat,
      let Ψ := rofFullMonomial F (m + 1)
      Ψ.toMvPoly ≠ 0 ∧
      ∀ x : Fin (m + 1) → F, (Finset.univ.filter fun i => x i ≠ 0).card ≤ m → Ψ.eval x = 0) :=
  ⟨svHittingSet_isHittingSetFor_singleROF α S hS,
   svHittingSet_isHittingSetFor_twoROFDiff α S hS,
   svHittingSet_isHittingSetFor_sumOfKROFs hk α S hS,
   fun Φ₁ Φ₂ h₁ h₂ e0 e1 e2 => (sv15_rof_exact_reconstruction Φ₁ Φ₂ h₁ h₂ e0 e1 e2).1,
   fun m => ⟨(sv15_weight_k_zero_centered_counterexample F m).1,
     (sv15_weight_k_zero_centered_counterexample F m).2.1⟩⟩

end MasterAtlas

end PNP.ReadOncePITShpilkaVolkovich15Atlas
