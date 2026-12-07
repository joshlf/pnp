/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
-/
import PNP.SiggersAndAbsorbingSubalgebrasCore
import PNP.KMOW17RandomCSPSoSDegreeCore

/-!
# Zhuk–Bulatov Algebraic CSP Dichotomy, `pp`-Interpretability, & Composite `LIN_6`

This module formalizes the algebraic CSP dichotomy proof-complexity interface (Bulatov 2017;
Zhuk 2020; Atserias–Ochremiak 2019), primitive-positive (`pp`) interpretability transfer of
all-field `Ω(n)` proof-complexity lower bounds, and the composite linear-modulus `LIN_6` (`ℤ/6ℤ`)
separation showing that CRT Gaussian elimination solves `CSP(LIN_6)` in polynomial time while
`PC_{𝔽_p}` fails for **every** prime `p` simultaneously:

1. **`pp`-Interpretability Siggers Transfer & All-Field `Ω(n)` Obstruction (`Section 1`):**
   - Establishes bidirectional `pp`-definability between `threeSatStruct` and `oneInThreeStruct`
     (`oneInThree_ppDef_threeSat`), proving that **none** of `threeSatStruct`, `oneInThreeStruct`,
     `nae3SatStruct`, or `kColorStruct k hk` (`3 ≤ k`) admits a `4`-ary Siggers polymorphism.
   - Proves `siggers4_blocks_ppInterp_oneInThree` and `siggers4_blocks_ppInterp_addConst_core`:
     any template `B` admitting a core-safe idempotent `4`-ary Siggers polymorphism cannot
     `pp`-interpret `oneInThreeStruct` or `threeSatStruct` (even after adding constants).
   - Proves `ppInterp_addConst_oneInThree_implies_allField_lb` and
     `ppInterp_addConst_threeColor_implies_allField_lb`: any core `B` whose constant expansion
     `pp`-interprets `oneInThreeStruct` or `addConstants threeColorStruct` inherits unconditional
     linear `Ω(n)` lower bounds (`AllFieldLinearLB B`) across Resolution, `SA`, `NS_F`, and `PC_F`
     over every field `F`.

2. **Composite `LIN_6` (`ℤ/6ℤ`) Maltsev Core & All-Prime-Field `PC_{𝔽_p}` Separation (`Section 2`):**
   - Defines `lin6_8Struct : RelStruct (relTemplateSig (linTemplate 6 8))`, proving `IsCore`,
     `HasMaltsevPoly`, `HasSiggers4Poly`, and `HasKEdgePoly 2` (`FewSubpowers` witness).
   - Constructs uniform CRT `pp`-interpretations `lin6_ppInterp_factor` yielding
     `lin6_ppInterp_lin2` (`0 ↦ 0, 1 ↦ 3`) and `lin6_ppInterp_lin3` (`0 ↦ 0, 1 ↦ 2, 2 ↦ 4`)
     inside `ℤ/6ℤ`.
   - Deduces `lin6_all_field_linear_lb : AllFieldLinearLB lin6_8Struct` and
     `lin6_defeats_every_prime_field_pc`: **every** prime field `𝔽_p = ZMod p` (`Nat.Prime p`)
     requires `Ω(n)` `PC_{𝔽_p}` degree on unsatisfiable `CSP(LIN_6)` instances (`(2 : 𝔽_p) ≠ 0`
     when `p ≠ 2`, `(3 : 𝔽_p) ≠ 0` when `p = 2`).

3. **Constructive `P`-Time CRT Gaussian Elimination for `CSP(LIN_6)` (`Section 3`):**
   - Builds a self-contained deterministic `ℤ/3ℤ` Gaussian elimination solver (`z3LinearSolve`,
     `z3LinearSolve_spec`) and pairs it with `KMOW17RandomCSPSoSDegreeCore.f2LinearSolve` via the
     Chinese Remainder Theorem (`lin6LinearSolve`) to decide arbitrary `CSPInstance (linTemplate 6 8) n`
     instances soundly and completely (`lin6LinearSolve_spec`), and packages the full structural
     separation (`lin6_crt_poly_vs_pc_separation`).

4. **Zhuk (2020) / Bulatov (2017) Core Dichotomy Interface (`Section 4`):**
   - Packages `ZhukBulatovDichotomyWitness B` partitioning finite cores into `.siggersTractable`
     (`HasSiggers4Poly B`) vs. `.noSiggersAllFieldHard` (`¬ HasSiggers4Poly B`, `pp`-interprets
     `3-SAT` with constants, `AllFieldLinearLB B`), and instantiates all canonical templates
     (`twoSatStruct`, `horn3Struct`, `lin2_8Struct`, `lin3_8Struct`, `lin6_8Struct`,
     `threeSatStruct`, `oneInThreeStruct`, `nae3SatStruct`, `kColorStruct k hk`).

## Prior Art & Attribution

Constructively complements `https://github.com/google-deepmind/formal-papers` (`PromiseCSP/*`,
`SchaeferPolymorphismHolant/*`, `MaltsevCompleteness.lean`) and
`https://github.com/cslib-community/cslib-frontier` (`Problems/CSP/FiniteDomain/InvPol.lean`,
`Problems/CSP/Schaefer.lean`, `Logics/Polymorphism.lean`), building directly on
`PNP.SiggersAndAbsorbingSubalgebrasCore`, `PNP.AtseriasOchremiakCSPLowerBounds`, and
`PNP.KMOW17RandomCSPSoSDegreeCore`.

## References

- Dmitriy Zhuk (2020), *A Proof of the CSP Dichotomy Conjecture*, J. ACM 67(5):30:1–30:78,
  `doi:10.1145/3402029`.
- Andrei A. Bulatov (2017), *A Dichotomy Theorem for Nonuniform CSPs*, FOCS 2017, 319–330,
  `doi:10.1109/focs.2017.37`.
- Albert Atserias and Joanna Ochremiak (2019), *Proof Complexity Meets Algebra*, ACM Trans. Comput.
  Logic 20(1):Article 1, `doi:10.1145/3265985`.
- Mark H. Siggers (2010), Algebra Universalis 64:15–20, `doi:10.1007/s00012-010-0082-3`.
- Paweł Idziak, Petar Marković, Ralph McKenzie, Matthew Valeriote, and Ross Willard (2010),
  SIAM J. Comput. 39(7):3023–3037, `doi:10.1137/090775646`.
-/

set_option autoImplicit false

namespace PNP.ZhukBulatovCSPDichotomyReduction

open PNP.AtseriasOchremiakCSPReductionCore
open PNP.AtseriasOchremiakProofSimulations
open PNP.AtseriasOchremiakCSPLowerBounds
open PNP.SiggersAndAbsorbingSubalgebrasCore
open PNP.CSPProofComplexityCore hiding CSPSat CSPUnsat
open PNP.DAGResolutionWidthSize
open PNP.AtseriasDalmauWidthDuality (narrowWidth_le_width)
open PNP.GalesiThapenPebbleGameCore
open PNP.BoundedDepthFregeAndInterpolation
open PNP.SheraliAdamsCore
open PNP.AlgebraicProofCore
open PNP.ResXorLinearAlgebraCore
open PNP.MaltsevLinearCSPSeparationsCore
open PNP.KMOW17RandomCSPSoSDegreeCore

/-! ## Section 1: `pp`-Interpretability Siggers Transfer & All-Field `Ω(n)` Lower-Bound Lifting -/

private theorem oneInThreeStruct_rel_iff
    (t : Fin ((relTemplateSig oneInThreeTemplate).arity ⟨0, by decide⟩) → Fin 2) :
    oneInThreeStruct.rel ⟨0, by decide⟩ t = true ↔
      (t ⟨0, by decide⟩).val + (t ⟨1, by decide⟩).val + (t ⟨2, by decide⟩).val = 1 :=
  Iff.of_eq decide_eq_true_eq

/-- **`1-in-3 SAT` is `pp`-Definable in `3-SAT` (`oneInThree_ppDef_threeSat`):**
the ternary `1-in-3` constraint is defined with zero existentials as the conjunction of the `5`
forbidden `3-SAT` tuples `(0,0,0)`, `(0,1,1)`, `(1,0,1)`, `(1,1,0)`, `(1,1,1)`. -/
def oneInThree_ppDef_threeSat : PPDefWitness threeSatStruct oneInThreeStruct where
  domEq := rfl
  defs := fun r =>
    have hr : r = ⟨0, by decide⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp r.isLt))
    let z : Fin 2 := ⟨0, by decide⟩
    let o : Fin 2 := ⟨1, by decide⟩
    let u0 : Fin 3 := ⟨0, by decide⟩
    let u1 : Fin 3 := ⟨1, by decide⟩
    let u2 : Fin 3 := ⟨2, by decide⟩
    PPFormula.reindex (Fin.cast (by subst hr; rfl))
      { numExist := 0
        atoms :=
          [ threeSatAtom z z z u0 u1 u2,
            threeSatAtom z o o u0 u1 u2,
            threeSatAtom o z o u0 u1 u2,
            threeSatAtom o o z u0 u1 u2,
            threeSatAtom o o o u0 u1 u2 ] }
  spec := fun r x => by
    have hr : r = ⟨0, by decide⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp r.isLt))
    subst hr
    simp only [Fin.cast_refl, id_eq, PPFormula.eval_reindex]
    rw [oneInThreeStruct_rel_iff]
    dsimp only [PPFormula.eval]
    let z : Fin 2 := ⟨0, by decide⟩
    let o : Fin 2 := ⟨1, by decide⟩
    let x' : Fin 3 → Fin 2 := fun i => Fin.cast rfl (x i)
    have hcongr : ∀ y : Fin 0 → Fin 2,
        ppJoin x' y ⟨0, by decide⟩ = x ⟨0, by decide⟩ ∧
        ppJoin x' y ⟨1, by decide⟩ = x ⟨1, by decide⟩ ∧
        ppJoin x' y ⟨2, by decide⟩ = x ⟨2, by decide⟩ := fun y =>
      ⟨ppJoin_left x' y ⟨0, by decide⟩, ppJoin_left x' y ⟨1, by decide⟩,
        ppJoin_left x' y ⟨2, by decide⟩⟩
    have hatoms : ∀ y : Fin 0 → Fin 2,
        (∀ a ∈ ([ threeSatAtom z z z ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩,
                  threeSatAtom z o o ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩,
                  threeSatAtom o z o ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩,
                  threeSatAtom o o z ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩,
                  threeSatAtom o o o ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ] :
                List (PPAtom (relTemplateSig threeSatTemplate) 3 0)),
          a.eval threeSatStruct (ppJoin x' y) = true) ↔
        ((x ⟨0, by decide⟩ ≠ z ∨ x ⟨1, by decide⟩ ≠ z ∨ x ⟨2, by decide⟩ ≠ z) ∧
         (x ⟨0, by decide⟩ ≠ z ∨ x ⟨1, by decide⟩ ≠ o ∨ x ⟨2, by decide⟩ ≠ o) ∧
         (x ⟨0, by decide⟩ ≠ o ∨ x ⟨1, by decide⟩ ≠ z ∨ x ⟨2, by decide⟩ ≠ o) ∧
         (x ⟨0, by decide⟩ ≠ o ∨ x ⟨1, by decide⟩ ≠ o ∨ x ⟨2, by decide⟩ ≠ z) ∧
         (x ⟨0, by decide⟩ ≠ o ∨ x ⟨1, by decide⟩ ≠ o ∨ x ⟨2, by decide⟩ ≠ o)) := by
      intro y
      obtain ⟨h0, h1, h2⟩ := hcongr y
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        threeSatAtom_eval, h0, h1, h2, decide_eq_true_eq]
    constructor
    · intro hsum
      refine ⟨Fin.elim0, (hatoms Fin.elim0).mpr ?_⟩
      have ha0 : (x ⟨0, by decide⟩).val < 2 := (x ⟨0, by decide⟩).isLt
      have ha1 : (x ⟨1, by decide⟩).val < 2 := (x ⟨1, by decide⟩).isLt
      have ha2 : (x ⟨2, by decide⟩).val < 2 := (x ⟨2, by decide⟩).isLt
      simp only [ne_eq, Fin.ext_iff, z, o]
      omega
    · rintro ⟨y, hy⟩
      have hconj := (hatoms y).mp hy
      have ha0 : (x ⟨0, by decide⟩).val < 2 := (x ⟨0, by decide⟩).isLt
      have ha1 : (x ⟨1, by decide⟩).val < 2 := (x ⟨1, by decide⟩).isLt
      have ha2 : (x ⟨2, by decide⟩).val < 2 := (x ⟨2, by decide⟩).isLt
      simp only [ne_eq, Fin.ext_iff, z, o] at hconj
      omega

/-- `threeSatStruct` admits no core-safe idempotent `4`-ary Siggers polymorphism. -/
theorem threeSatStruct_no_siggers4 : ¬ HasSiggers4Poly threeSatStruct := fun hsig =>
  oneInThreeStruct_no_siggers4.2
    (siggers4_preserves_ppInterp (ppDef_to_ppInterp oneInThree_ppDef_threeSat) hsig)

/-- `nae3SatStruct` admits no core-safe idempotent `4`-ary Siggers polymorphism. -/
theorem nae3SatStruct_no_siggers4 : ¬ HasSiggers4Poly nae3SatStruct := by
  intro ⟨s, ⟨hpoly, hidem⟩, hsig⟩
  have hconst : HasSiggers4Poly (addConstants nae3SatStruct) :=
    ⟨s, ⟨(isPolymorphism_addConstants_iff nae3SatStruct 4 (by decide) s).mpr ⟨hpoly, hidem⟩,
      hidem⟩, hsig⟩
  exact threeSatStruct_no_siggers4
    (siggers4_preserves_ppInterp (ppDef_to_ppInterp threeSat_ppDef_addConst_nae3Sat) hconst)

/-- `kColorStruct k hk` (`3 ≤ k`) admits no core-safe idempotent `4`-ary Siggers polymorphism. -/
theorem kColorStruct_no_siggers4 (k : Nat) (hk : 3 ≤ k) : ¬ HasSiggers4Poly (kColorStruct k hk) := by
  intro ⟨s, ⟨hpoly, hidem⟩, hsig⟩
  have hconst : HasSiggers4Poly (addConstants (kColorStruct k hk)) :=
    ⟨s, ⟨(isPolymorphism_addConstants_iff (kColorStruct k hk) 4 (by decide) s).mpr ⟨hpoly, hidem⟩,
      hidem⟩, hsig⟩
  exact threeSatStruct_no_siggers4
    (siggers4_preserves_ppInterp (threeSat_ppInterp_addConst_kColor k hk) hconst)

/-- If `B` admits a core-safe idempotent `4`-ary Siggers polymorphism, then `B` cannot
`pp`-interpret `oneInThreeStruct` or `threeSatStruct`. -/
theorem siggers4_blocks_ppInterp_oneInThree {σ : RelSig} {B : RelStruct σ}
    (hsig : HasSiggers4Poly B) :
    ¬ Nonempty (PPInterpWitness B oneInThreeStruct) ∧
    ¬ Nonempty (PPInterpWitness B threeSatStruct) :=
  ⟨fun ⟨I⟩ => oneInThreeStruct_no_siggers4.2 (siggers4_preserves_ppInterp I hsig),
   fun ⟨I⟩ => threeSatStruct_no_siggers4 (siggers4_preserves_ppInterp I hsig)⟩

/-- If `B` admits a core-safe idempotent `4`-ary Siggers polymorphism, then `addConstants B` also
admits one and therefore cannot `pp`-interpret `oneInThreeStruct`, `threeSatStruct`, or
`addConstants threeColorStruct`. -/
theorem siggers4_blocks_ppInterp_addConst_core {σ : RelSig} {B : RelStruct σ}
    (hsig : HasSiggers4Poly B) :
    HasSiggers4Poly (addConstants B) ∧
    ¬ Nonempty (PPInterpWitness (addConstants B) oneInThreeStruct) ∧
    ¬ Nonempty (PPInterpWitness (addConstants B) threeSatStruct) ∧
    ¬ Nonempty (PPInterpWitness (addConstants B) (addConstants threeColorStruct)) := by
  obtain ⟨s, ⟨hpoly, hidem⟩, hsig4⟩ := hsig
  have hconst : HasSiggers4Poly (addConstants B) :=
    ⟨s, ⟨(isPolymorphism_addConstants_iff B 4 (by decide) s).mpr ⟨hpoly, hidem⟩, hidem⟩, hsig4⟩
  have hblk := siggers4_blocks_ppInterp_oneInThree hconst
  refine ⟨hconst, hblk.1, hblk.2, fun ⟨I⟩ => ?_⟩
  exact hblk.2 ⟨ppInterp_trans I (threeSat_ppInterp_addConst_kColor 3 (le_refl 3))⟩

/-- Any core `B` whose constant expansion `pp`-interprets `oneInThreeStruct` inherits
all-field `Ω(n)` proof-complexity lower bounds (`AllFieldLinearLB B`). -/
theorem ppInterp_addConst_oneInThree_implies_allField_lb {σ : RelSig} {B : RelStruct σ}
    (hcore : IsCore B) (hI : Nonempty (PPInterpWitness (addConstants B) oneInThreeStruct)) :
    AllFieldLinearLB B := by
  rcases hI with ⟨I⟩
  exact allField_lb_of_ppInterp_addConst_core hcore
    (ppInterp_trans I (ppDef_to_ppInterp threeSat_ppDef_oneInThree))

/-- Any core `B` whose constant expansion `pp`-interprets `addConstants threeColorStruct`
inherits all-field `Ω(n)` proof-complexity lower bounds (`AllFieldLinearLB B`). -/
theorem ppInterp_addConst_threeColor_implies_allField_lb {σ : RelSig} {B : RelStruct σ}
    (hcore : IsCore B)
    (hI : Nonempty (PPInterpWitness (addConstants B) (addConstants threeColorStruct))) :
    AllFieldLinearLB B := by
  rcases hI with ⟨I⟩
  exact allField_lb_of_ppInterp_addConst_core hcore
    (ppInterp_trans I (threeSat_ppInterp_addConst_kColor 3 (le_refl 3)))

/-! ## Section 2: Composite `LIN_6` (`ℤ/6ℤ`) Maltsev Core & All-Prime-Field `PC_{𝔽_p}` Separation -/

/-- Bounded-arity `8-LIN(6)` constraint language over `ℤ/6ℤ`. -/
abbrev lin6_8Template : RelTemplate 6 := linTemplate 6 8

/-- Relational structure for `8-LIN(6)` over domain `Fin 6`. -/
abbrev lin6_8Struct : RelStruct (relTemplateSig lin6_8Template) :=
  relTemplateToStruct (by decide) lin6_8Template

private theorem linTemplate_len_eq (p m : Nat) :
    ((List.range m).flatMap fun a => (List.finRange p).map fun rhs => linRel p a rhs).length =
      m * p := by
  induction m with
  | zero => simp only [List.range_zero, List.flatMap_nil, List.length_nil, Nat.zero_mul]
  | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map,
        List.length_finRange, Nat.succ_mul]

private def linTemplateRhs {p k : Nat} (hp : 0 < p)
    (r : Fin (relTemplateSig (linTemplate p k)).numRel) : Fin p :=
  ⟨r.val % p, Nat.mod_lt _ hp⟩

private theorem linTemplate_get_eq {p k : Nat} (hp : 0 < p)
    (r : Fin (relTemplateSig (linTemplate p k)).numRel) :
    (linTemplate p k).rels.get r = linRel p (r.val / p) (linTemplateRhs hp r) := by
  have hgo : ∀ (m i : Nat) (hi : i < m * p),
      (((List.range m).flatMap fun a => (List.finRange p).map fun rhs => linRel p a rhs).get
        ⟨i, by rw [linTemplate_len_eq]; exact hi⟩) = linRel p (i / p) ⟨i % p, Nat.mod_lt _ hp⟩ := by
    intro m; induction m with
    | zero => intro i hi; rw [Nat.zero_mul] at hi; omega
    | succ m ih =>
        intro i hi
        rw [List.get_eq_getElem]
        simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        by_cases hlt : i < m * p
        · rw [List.getElem_append_left (by rw [linTemplate_len_eq]; exact hlt)]
          simpa [List.get_eq_getElem] using ih i hlt
        · rw [List.getElem_append_right (by rw [linTemplate_len_eq]; omega)]
          simp only [linTemplate_len_eq, List.getElem_map, List.getElem_finRange]
          have hdiv : i / p = m := by
            have h1 : m * p ≤ i := by omega
            have h2 : i < (m + 1) * p := by simpa [Nat.succ_mul] using hi
            have h3 : m ≤ i / p := (Nat.le_div_iff_mul_le hp).mpr h1
            have h4 : i / p < m + 1 := (Nat.div_lt_iff_lt_mul hp).mpr h2
            omega
          have hmod : i % p = i - m * p := by
            have h1 := Nat.div_add_mod i p; rw [hdiv, Nat.mul_comm] at h1; omega
          congr 1
          · exact hdiv.symm
          · exact Fin.ext hmod.symm
  have hrlt : r.val < (k + 1) * p := by
    have hlen : (linTemplate p k).rels.length = (k + 1) * p := linTemplate_len_eq p (k + 1)
    have hlt := r.isLt; dsimp only [relTemplateSig] at hlt; omega
  exact hgo (k + 1) r.val hrlt

private theorem linTemplateStruct_arity_eq {p k : Nat} (hp : 0 < p)
    (r : Fin (relTemplateSig (linTemplate p k)).numRel) :
    (relTemplateSig (linTemplate p k)).arity r = r.val / p := by
  dsimp only [relTemplateSig]
  rw [linTemplate_get_eq hp r]
  rfl

private theorem linTemplateStruct_rel_iff {p k : Nat} (hp : 0 < p)
    (r : Fin (relTemplateSig (linTemplate p k)).numRel)
    (x : Fin ((relTemplateSig (linTemplate p k)).arity r) → Fin p) :
    (relTemplateToStruct hp (linTemplate p k)).rel r x = true ↔
      finSumNat x % p = (linTemplateRhs hp r).val := by
  dsimp only [relTemplateToStruct]
  have hget := linTemplate_get_eq hp r
  revert x; dsimp only [relTemplateSig]; rw [hget]; intro x
  simp only [linRel, decide_eq_true_eq]

/-- `lin6_8Struct` is a finite core: unary equations `x = c` fix every endomorphism to `id`. -/
theorem lin6_8Struct_isCore : IsCore lin6_8Struct := by
  intro e
  have hlen54 : (relTemplateSig lin6_8Template).numRel = 54 := linTemplate_len_eq 6 9
  have hid : ∀ x : Fin 6, e.toFun x = x := fun x => by
    let rx : Fin (relTemplateSig lin6_8Template).numRel := ⟨6 + x.val, by
      have hx : x.val < 6 := x.isLt
      omega⟩
    have hrx : rx.val = 6 + x.val := rfl
    have har : (relTemplateSig lin6_8Template).arity rx = 1 := by
      rw [linTemplateStruct_arity_eq (by decide) rx, hrx]
      have hx : x.val < 6 := x.isLt
      omega
    have hrhs : (linTemplateRhs (by decide) rx).val = x.val := by
      dsimp only [linTemplateRhs]
      rw [hrx]
      have hx : x.val < 6 := x.isLt
      omega
    have hx_sat : lin6_8Struct.rel rx (fun _ => x) = true := by
      rw [linTemplateStruct_rel_iff (by decide) rx]
      have hsum : finSumNat (fun _ : Fin ((relTemplateSig lin6_8Template).arity rx) => x) =
          x.val := by
        have h1 : ∀ t : Fin 1 → Fin 6, finSumNat t = (t ⟨0, by decide⟩).val := fun t => by
          dsimp only [finSumNat]; have hfr : List.finRange 1 = [0] := by decide
          rw [hfr]; simp
        revert h1; rw [har]; intro h1; exact h1 _
      rw [hsum, hrhs, Nat.mod_eq_of_lt x.isLt]
    have he_sat := e.map_rel rx (fun _ => x) hx_sat
    rw [linTemplateStruct_rel_iff (by decide) rx] at he_sat
    have hsum' : finSumNat (fun _ : Fin ((relTemplateSig lin6_8Template).arity rx) =>
        e.toFun x) = (e.toFun x).val := by
      have h1 : ∀ t : Fin 1 → Fin 6, finSumNat t = (t ⟨0, by decide⟩).val := fun t => by
        dsimp only [finSumNat]; have hfr : List.finRange 1 = [0] := by decide
        rw [hfr]; simp
      revert h1; rw [har]; intro h1; exact h1 _
    rw [hsum', hrhs, Nat.mod_eq_of_lt (e.toFun x).isLt] at he_sat
    exact Fin.ext he_sat
  exact ⟨fun a b h => by rw [hid a, hid b] at h; exact h, fun b => ⟨b, hid b⟩⟩

/-- Algebraic classification of `lin6_8Struct`: Maltsev, idempotent `4`-ary Siggers, and `2`-edge
(`FewSubpowers`), while excluding majority and semilattice polymorphisms. -/
theorem lin6_8Struct_poly_class :
    HasMaltsevPoly lin6_8Struct ∧
    HasSiggers4Poly lin6_8Struct ∧
    HasKEdgePoly lin6_8Struct 2 ∧
    ¬ HasMajorityPoly lin6_8Struct ∧
    ¬ HasSemilatticePoly lin6_8Struct := by
  have hm : HasMaltsevPoly lin6_8Struct :=
    (hasMaltsevPoly_relTemplateToStruct_iff _ _).mpr (linTemplate_has_maltsev (by decide) 8)
  refine ⟨hm, hasMaltsevPoly_implies_siggers4 hm, hasMaltsevPoly_implies_kEdge2 hm,
    mt (hasMajorityPoly_relTemplateToStruct_iff _ _).mp
      (linTemplate_no_majority (by decide) (by decide)),
    mt (hasSemilatticePoly_relTemplateToStruct_iff _ _).mp
      (linTemplate_no_semilattice (by decide) (by decide))⟩

private theorem finSumNat_cast {a b p : Nat} (h : a = b) (f : Fin b → Fin p) :
    finSumNat (fun i : Fin a => f (Fin.cast h i)) = finSumNat f := by
  subst h; rfl

private theorem finSumNat_congr_val {r p₁ p₂ : Nat} (f : Fin r → Fin p₁) (g : Fin r → Fin p₂)
    (h : ∀ i, (f i).val = (g i).val) :
    finSumNat f = finSumNat g := by
  dsimp only [finSumNat]
  congr 1
  exact List.map_congr_left fun i _ => h i

private theorem finSumNat_const_mul {r p : Nat} (x : Fin p) :
    finSumNat (fun _ : Fin r => x) = r * x.val := by
  dsimp only [finSumNat]
  simp [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]

private theorem finSumNat_mul_const {r p₁ p₂ : Nat} (c : Nat) (f : Fin r → Fin p₁)
    (g : Fin r → Fin p₂) (h : ∀ i, (f i).val = c * (g i).val) :
    finSumNat f = c * finSumNat g := by
  dsimp only [finSumNat]
  have hmap : (List.finRange r).map (fun i => (f i).val) =
      (List.finRange r).map (fun i => c * (g i).val) :=
    List.map_congr_left fun i _ => h i
  rw [hmap]
  clear hmap h f
  induction (List.finRange r) with
  | nil => simp
  | cons i rest ih => simp [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private def lin6DomSym (p : Nat) (hp8 : p ≤ 8) :
    Fin (relTemplateSig lin6_8Template).numRel :=
  ⟨p * 6, by
    have hlen : (relTemplateSig lin6_8Template).numRel = 54 := linTemplate_len_eq 6 9
    omega⟩

private theorem lin6DomSym_spec (p q : Nat) (hp : 0 < p) (hp8 : p ≤ 8) (hpq : p * q = 6)
    (x : Fin 6) :
    lin6_8Struct.rel (lin6DomSym p hp8) (fun _ => x) = true ↔ x.val % q = 0 := by
  have har : (relTemplateSig lin6_8Template).arity (lin6DomSym p hp8) = p := by
    rw [linTemplateStruct_arity_eq (by decide) (lin6DomSym p hp8)]
    have hval : (lin6DomSym p hp8).val = p * 6 := rfl
    rw [hval]; omega
  have hrhs : (linTemplateRhs (by decide) (lin6DomSym p hp8)).val = 0 := by
    dsimp only [linTemplateRhs]
    have hval : (lin6DomSym p hp8).val = p * 6 := rfl
    rw [hval]; omega
  rw [linTemplateStruct_rel_iff (by decide) (lin6DomSym p hp8)]
  have hsum : finSumNat (fun _ : Fin ((relTemplateSig lin6_8Template).arity (lin6DomSym p hp8)) =>
      x) = p * x.val := by
    rw [finSumNat_const_mul, har]
  rw [hsum, hrhs, show (p * x.val) % 6 = (p * x.val) % (p * q) from by rw [hpq]]
  rw [Nat.mul_mod_mul_left]
  exact ⟨fun hm => (Nat.mul_eq_zero.mp hm).resolve_left (Nat.ne_of_gt hp),
    fun hm => by rw [hm, Nat.mul_zero]⟩

private def lin6FactorSym (p q : Nat) (hp : 0 < p) (hq : 0 < q) (hpq : p * q = 6)
    (r' : Fin (relTemplateSig (linTemplate p 8)).numRel) :
    Fin (relTemplateSig lin6_8Template).numRel :=
  ⟨(r'.val / p) * 6 + q * (r'.val % p), by
    have hlenp : (relTemplateSig (linTemplate p 8)).numRel = 9 * p := linTemplate_len_eq p 9
    have hrlt : r'.val < 9 * p := hlenp ▸ r'.isLt
    have ha8 : r'.val / p ≤ 8 := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp).mpr hrlt)
    have hqr : q * (r'.val % p) < 6 := by
      have h1 : q * (r'.val % p) < q * p := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hp) hq
      rw [Nat.mul_comm q p] at h1; omega
    have hlen6 : (relTemplateSig lin6_8Template).numRel = 54 := linTemplate_len_eq 6 9
    omega⟩

private theorem lin6FactorSym_arity (p q : Nat) (hp : 0 < p) (hq : 0 < q) (hpq : p * q = 6)
    (r' : Fin (relTemplateSig (linTemplate p 8)).numRel) :
    (relTemplateSig lin6_8Template).arity (lin6FactorSym p q hp hq hpq r') =
      (relTemplateSig (linTemplate p 8)).arity r' * 1 := by
  rw [linTemplateStruct_arity_eq (by decide) _, linTemplateStruct_arity_eq hp r']
  have hval : (lin6FactorSym p q hp hq hpq r').val = (r'.val / p) * 6 + q * (r'.val % p) := rfl
  have hqr : q * (r'.val % p) < 6 := by
    have h1 : q * (r'.val % p) < q * p := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hp) hq
    rw [Nat.mul_comm q p] at h1; omega
  have hdv : ((r'.val / p) * 6 + q * (r'.val % p)) / 6 = r'.val / p := by
    rw [Nat.mul_comm (r'.val / p) 6, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hqr, Nat.add_zero]
  rw [hval, hdv, Nat.mul_one]

private theorem lin6FactorSym_rhs (p q : Nat) (hp : 0 < p) (hq : 0 < q) (hpq : p * q = 6)
    (r' : Fin (relTemplateSig (linTemplate p 8)).numRel) :
    (linTemplateRhs (by decide) (lin6FactorSym p q hp hq hpq r')).val = q * (r'.val % p) := by
  dsimp only [linTemplateRhs]
  have hval : (lin6FactorSym p q hp hq hpq r').val = (r'.val / p) * 6 + q * (r'.val % p) := rfl
  have hqr : q * (r'.val % p) < 6 := by
    have h1 : q * (r'.val % p) < q * p := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hp) hq
    rw [Nat.mul_comm q p] at h1; omega
  rw [hval]; omega

private theorem ppJoin_zero_at {k : Nat} {α : Type} (x : Fin k → α) (y : Fin 0 → α)
    (j : Nat) (hj1 : j < k + 0) (hj2 : j < k) :
    ppJoin x y ⟨j, hj1⟩ = x ⟨j, hj2⟩ :=
  ppJoin_left x y ⟨j, hj2⟩

/-- Uniform CRT `pp`-interpretation embedding any factor modulus `p` (`p * q = 6`, `p ≤ 8`)
inside `lin6_8Struct` (`ℤ/6ℤ`) as the subgroup `{q * b | b : Fin p}` (`p * x ≡ 0 (mod 6)`). -/
def lin6_ppInterp_factor (p q : Nat) (hp : 0 < p) (hq : 0 < q) (hpq : p * q = 6)
    (hp8 : p ≤ 8) :
    PPInterpWitness lin6_8Struct (relTemplateToStruct hp (linTemplate p 8)) where
  dim := 1
  dim_pos := Nat.zero_lt_one
  proj := fun t =>
    if _ : (t ⟨0, by decide⟩).val % q = 0 then
      some ⟨(t ⟨0, by decide⟩).val / q, by
        change (t ⟨0, by decide⟩).val / q < p
        refine Nat.div_lt_of_lt_mul ?_
        have hlt : (t ⟨0, by decide⟩).val < 6 := (t ⟨0, by decide⟩).isLt
        rw [Nat.mul_comm p q] at hpq
        omega⟩
    else none
  sec := fun b _ => ⟨q * b.val, by
    change q * b.val < 6
    have hlt : b.val < p := b.isLt
    have hlt' : q * b.val < q * p := Nat.mul_lt_mul_of_pos_left hlt hq
    rw [Nat.mul_comm q p] at hlt'
    exact Nat.lt_of_lt_of_eq hlt' hpq⟩
  proj_sec := fun b => by
    have hmod : (q * b.val) % q = 0 := Nat.mul_mod_right q b.val
    simp only [hmod, ↓reduceDIte]
    exact congrArg some (Fin.ext (Nat.mul_div_right b.val hq))
  domFormula :=
    { numExist := 0
      atoms := [.rel (lin6DomSym p hp8) fun _ => ⟨0, by decide⟩] }
  dom_spec := fun t => by
    have hdom_iff := lin6DomSym_spec p q hp hp8 hpq
    dsimp only [PPFormula.eval]
    constructor
    · rintro ⟨w, hy⟩
      have ha := hy _ List.mem_cons_self
      dsimp only [PPAtom.eval] at ha
      have hflat : (fun _ : Fin ((relTemplateSig lin6_8Template).arity (lin6DomSym p hp8)) =>
          ppJoin t w ⟨0, by decide⟩) = fun _ => t ⟨0, by decide⟩ := rfl
      change lin6_8Struct.rel (lin6DomSym p hp8) _ = true at ha
      rw [hflat, hdom_iff] at ha
      simp only [ha, ↓reduceDIte]
      rfl
    · intro hs
      have hmod : (t ⟨0, by decide⟩).val % q = 0 := by
        by_contra hne
        simp only [hne, ↓reduceDIte] at hs
        cases hs
      refine ⟨Fin.elim0, fun a ha => ?_⟩
      rcases List.mem_singleton.mp ha with rfl
      dsimp only [PPAtom.eval]
      have hflat : (fun _ : Fin ((relTemplateSig lin6_8Template).arity (lin6DomSym p hp8)) =>
          ppJoin t (Fin.elim0 : Fin 0 → Fin 6) ⟨0, by decide⟩) =
          fun _ => t ⟨0, by decide⟩ := rfl
      rw [hflat, hdom_iff]
      exact hmod
  eqFormula :=
    { numExist := 0
      atoms :=
        [ .rel (lin6DomSym p hp8) fun _ => ⟨0, by decide⟩,
          .rel (lin6DomSym p hp8) fun _ => ⟨1, by decide⟩,
          .eq ⟨0, by decide⟩ ⟨1, by decide⟩ ] }
  eq_spec := fun t => by
    have hdom_iff := lin6DomSym_spec p q hp hp8 hpq
    dsimp only [PPFormula.eval]
    have hf0 : flattenBlock t ⟨0, by decide⟩ = t ⟨0, by decide⟩ ⟨0, by decide⟩ := rfl
    have hf1 : flattenBlock t ⟨1, by decide⟩ = t ⟨1, by decide⟩ ⟨0, by decide⟩ := rfl
    constructor
    · rintro ⟨y, hy⟩
      have ha0 := hy _ List.mem_cons_self
      have ha1 := hy _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have ha2 := hy _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      dsimp only [PPAtom.eval] at ha0 ha1 ha2
      have hv0 : ppJoin (flattenBlock t) y ⟨0, by decide⟩ = t ⟨0, by decide⟩ ⟨0, by decide⟩ := rfl
      have hv1 : ppJoin (flattenBlock t) y ⟨1, by decide⟩ = t ⟨1, by decide⟩ ⟨0, by decide⟩ := rfl
      have hmod0 : (t ⟨0, by decide⟩ ⟨0, by decide⟩).val % q = 0 := by
        have hfl : (fun _ : Fin ((relTemplateSig lin6_8Template).arity (lin6DomSym p hp8)) =>
            ppJoin (flattenBlock t) y ⟨0, by decide⟩) =
            fun _ => t ⟨0, by decide⟩ ⟨0, by decide⟩ := rfl
        change lin6_8Struct.rel (lin6DomSym p hp8) _ = true at ha0
        rwa [hfl, hdom_iff] at ha0
      have hmod1 : (t ⟨1, by decide⟩ ⟨0, by decide⟩).val % q = 0 := by
        have hfl : (fun _ : Fin ((relTemplateSig lin6_8Template).arity (lin6DomSym p hp8)) =>
            ppJoin (flattenBlock t) y ⟨1, by decide⟩) =
            fun _ => t ⟨1, by decide⟩ ⟨0, by decide⟩ := rfl
        change lin6_8Struct.rel (lin6DomSym p hp8) _ = true at ha1
        rwa [hfl, hdom_iff] at ha1
      have heqv : t ⟨0, by decide⟩ ⟨0, by decide⟩ = t ⟨1, by decide⟩ ⟨0, by decide⟩ :=
        hv0.symm.trans ((of_decide_eq_true ha2).trans hv1)
      refine ⟨⟨(t ⟨0, by decide⟩ ⟨0, by decide⟩).val / q, Nat.div_lt_of_lt_mul (by
        have hlt : (t ⟨0, by decide⟩ ⟨0, by decide⟩).val < 6 :=
          (t ⟨0, by decide⟩ ⟨0, by decide⟩).isLt
        rw [Nat.mul_comm p q] at hpq
        omega)⟩, ?_, ?_⟩
      · dsimp only
        simp only [hmod0, ↓reduceDIte]
      · dsimp only
        simp only [hmod1, ↓reduceDIte]
        exact congrArg some (Fin.ext (congrArg (fun x => x.val / q) heqv.symm))
    · rintro ⟨b', hb0, hb1⟩
      by_cases hm0 : (t ⟨0, by decide⟩ ⟨0, by decide⟩).val % q = 0 <;>
        by_cases hm1 : (t ⟨1, by decide⟩ ⟨0, by decide⟩).val % q = 0
      · simp only [hm0, hm1, ↓reduceDIte, Option.some.injEq] at hb0 hb1
        have heq0 : t ⟨0, by decide⟩ ⟨0, by decide⟩ = t ⟨1, by decide⟩ ⟨0, by decide⟩ := by
          have hd0 : (t ⟨0, by decide⟩ ⟨0, by decide⟩).val / q = b'.val := congrArg Fin.val hb0
          have hd1 : (t ⟨1, by decide⟩ ⟨0, by decide⟩).val / q = b'.val := congrArg Fin.val hb1
          have hm_0 := Nat.div_add_mod (t ⟨0, by decide⟩ ⟨0, by decide⟩).val q
          have hm_1 := Nat.div_add_mod (t ⟨1, by decide⟩ ⟨0, by decide⟩).val q
          rw [hd0, hm0, Nat.add_zero] at hm_0
          rw [hd1, hm1, Nat.add_zero] at hm_1
          exact Fin.ext (hm_0.symm.trans hm_1)
        refine ⟨Fin.elim0, fun a ha => ?_⟩
        rcases List.mem_cons.mp ha with rfl | ha'
        · dsimp only [PPAtom.eval]
          change lin6_8Struct.rel (lin6DomSym p hp8) _ = true
          rw [hdom_iff]; exact hm0
        · rcases List.mem_cons.mp ha' with rfl | ha''
          · dsimp only [PPAtom.eval]
            change lin6_8Struct.rel (lin6DomSym p hp8) _ = true
            rw [hdom_iff]; exact hm1
          · rcases List.mem_singleton.mp ha'' with rfl
            dsimp only [PPAtom.eval]
            change decide (ppJoin (flattenBlock t) Fin.elim0 ⟨0, by decide⟩ =
              ppJoin (flattenBlock t) Fin.elim0 ⟨1, by decide⟩) = true
            have hlhs : ppJoin (flattenBlock t) Fin.elim0 ⟨0, by decide⟩ =
                t ⟨0, by decide⟩ ⟨0, by decide⟩ := rfl
            have hrhs : ppJoin (flattenBlock t) Fin.elim0 ⟨1, by decide⟩ =
                t ⟨1, by decide⟩ ⟨0, by decide⟩ := rfl
            rw [hlhs, hrhs]
            exact decide_eq_true heq0
      · simp only [hm1, ↓reduceDIte] at hb1; cases hb1
      · simp only [hm0, ↓reduceDIte] at hb0; cases hb0
      · simp only [hm0, ↓reduceDIte] at hb0; cases hb0
  relFormula := fun r' =>
    let k := (relTemplateSig (linTemplate p 8)).arity r'
    let r6 := lin6FactorSym p q hp hq hpq r'
    have har_eq := lin6FactorSym_arity p q hp hq hpq r'
    let domAtoms : List (PPAtom (relTemplateSig lin6_8Template) (k * 1) 0) :=
      (List.finRange k).map fun i =>
        .rel (lin6DomSym p hp8) fun _ =>
          ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (by rw [Nat.mul_one, Nat.add_zero])⟩
    let eqAtom : PPAtom (relTemplateSig lin6_8Template) (k * 1) 0 :=
      .rel r6 fun j => ⟨j.val, Nat.lt_of_lt_of_eq (har_eq ▸ j.isLt) (Nat.add_zero _).symm⟩
    { numExist := 0
      atoms := eqAtom :: domAtoms }
  rel_spec := fun r' t => by
    have hdom_iff := lin6DomSym_spec p q hp hp8 hpq
    let k := (relTemplateSig (linTemplate p 8)).arity r'
    let r6 := lin6FactorSym p q hp hq hpq r'
    have har_eq : (relTemplateSig lin6_8Template).arity r6 = k * 1 :=
      lin6FactorSym_arity p q hp hq hpq r'
    have har_k : (relTemplateSig lin6_8Template).arity r6 = k := har_eq.trans (Nat.mul_one k)
    have hrhs6 := lin6FactorSym_rhs p q hp hq hpq r'
    have heval_eq : ∀ y : Fin 0 → Fin 6,
        finSumNat (fun j : Fin ((relTemplateSig lin6_8Template).arity r6) =>
          ppJoin (flattenBlock t) y
            ⟨j.val, Nat.lt_of_lt_of_eq (har_eq ▸ j.isLt) (Nat.add_zero _).symm⟩) =
        finSumNat (fun i : Fin k => t i ⟨0, by decide⟩) := fun y => by
      have h1 := finSumNat_cast har_k (fun i : Fin k => t i ⟨0, by decide⟩)
      rw [← h1]
      apply finSumNat_congr_val
      intro j
      have hj_lt : j.val < k * 1 := har_eq ▸ j.isLt
      have hpp := ppJoin_zero_at (flattenBlock t) y j.val
        (Nat.lt_of_lt_of_eq hj_lt (Nat.add_zero _).symm) hj_lt
      have hfb := flattenBlock_at (by decide : 0 < 1) t
        ⟨j.val, Nat.lt_of_lt_of_eq hj_lt (Nat.mul_one k)⟩ ⟨0, by decide⟩
      simp only [Nat.mul_one, Nat.add_zero] at hfb
      congr 1
      calc ppJoin (flattenBlock t) y
              ⟨j.val, Nat.lt_of_lt_of_eq (har_eq ▸ j.isLt) (Nat.add_zero _).symm⟩
          = flattenBlock t ⟨j.val, hj_lt⟩ := hpp
        _ = t ⟨j.val, Nat.lt_of_lt_of_eq hj_lt (Nat.mul_one k)⟩ ⟨0, by decide⟩ := hfb
        _ = t (Fin.cast har_k j) ⟨0, by decide⟩ := rfl
    dsimp only [PPFormula.eval]
    constructor
    · rintro ⟨y, hy⟩
      have hdom : ∀ i : Fin k, (t i ⟨0, by decide⟩).val % q = 0 := fun i => by
        have ha := hy _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
        dsimp only [PPAtom.eval] at ha
        have hflat : (fun _ : Fin ((relTemplateSig lin6_8Template).arity (lin6DomSym p hp8)) =>
            ppJoin (flattenBlock t) y
              ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (by rw [Nat.mul_one, Nat.add_zero])⟩) =
            fun _ => t i ⟨0, by decide⟩ := by
          funext _
          rw [ppJoin_zero_at (flattenBlock t) y i.val
            (Nat.lt_of_lt_of_eq i.isLt (by rw [Nat.mul_one, Nat.add_zero]))
            (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_one k).symm)]
          have hfb := flattenBlock_at (by decide : 0 < 1) t i ⟨0, by decide⟩
          simp only [Nat.mul_one, Nat.add_zero] at hfb
          exact hfb
        change lin6_8Struct.rel (lin6DomSym p hp8) _ = true at ha
        rwa [hflat, hdom_iff] at ha
      let b' : Fin k → Fin p := fun i =>
        ⟨(t i ⟨0, by decide⟩).val / q, Nat.div_lt_of_lt_mul (by
          have hlt : (t i ⟨0, by decide⟩).val < 6 := (t i ⟨0, by decide⟩).isLt
          rw [Nat.mul_comm p q] at hpq
          omega)⟩
      refine ⟨b', fun i => by
        simp only [hdom i, ↓reduceDIte]
        rfl, ?_⟩
      have heqAt := hy _ List.mem_cons_self
      dsimp only [PPAtom.eval] at heqAt
      change lin6_8Struct.rel r6 _ = true at heqAt
      rw [linTemplateStruct_rel_iff (by decide) r6, hrhs6, heval_eq y] at heqAt
      have hmul_sum : finSumNat (fun i : Fin k => t i ⟨0, by decide⟩) = q * finSumNat b' := by
        apply finSumNat_mul_const q (fun i => t i ⟨0, by decide⟩) b'
        intro i
        have hdm := Nat.div_add_mod (t i ⟨0, by decide⟩).val q
        rw [hdom i, Nat.add_zero] at hdm
        exact hdm.symm
      rw [hmul_sum, show (q * finSumNat b') % 6 = (q * finSumNat b') % (q * p) from by
        rw [Nat.mul_comm q p, hpq], Nat.mul_mod_mul_left] at heqAt
      have hdiv : finSumNat b' % p = r'.val % p := Nat.mul_left_cancel hq heqAt
      change (relTemplateToStruct hp (linTemplate p 8)).rel r' b' = true
      rw [linTemplateStruct_rel_iff hp r']
      exact hdiv
    · rintro ⟨b', hb_proj, hrel⟩
      have ht_val : ∀ i : Fin k, (t i ⟨0, by decide⟩).val = q * (b' i).val := fun i => by
        have hi := hb_proj i
        by_cases hmod : (t i ⟨0, by decide⟩).val % q = 0
        · simp only [hmod, ↓reduceDIte, Option.some.injEq] at hi
          have hdiv : (t i ⟨0, by decide⟩).val / q = (b' i).val := congrArg Fin.val hi
          have hdm := Nat.div_add_mod (t i ⟨0, by decide⟩).val q
          rw [hdiv, hmod, Nat.add_zero] at hdm
          exact hdm.symm
        · simp only [hmod, ↓reduceDIte] at hi; cases hi
      refine ⟨Fin.elim0, fun at0 ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | hrest
      · dsimp only [PPAtom.eval]
        change lin6_8Struct.rel r6 _ = true
        rw [linTemplateStruct_rel_iff (by decide) r6, hrhs6, heval_eq Fin.elim0]
        have hmul_sum : finSumNat (fun i : Fin k => t i ⟨0, by decide⟩) = q * finSumNat b' :=
          finSumNat_mul_const q (fun i => t i ⟨0, by decide⟩) b' ht_val
        change (relTemplateToStruct hp (linTemplate p 8)).rel r' b' = true at hrel
        rw [linTemplateStruct_rel_iff hp r'] at hrel
        have hrhs_v : (linTemplateRhs hp r').val = r'.val % p := rfl
        rw [hmul_sum, show (q * finSumNat b') % 6 = (q * finSumNat b') % (q * p) from by
          rw [Nat.mul_comm q p, hpq], Nat.mul_mod_mul_left, hrel, hrhs_v]
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrest
        dsimp only [PPAtom.eval]
        have hflat : (fun _ : Fin ((relTemplateSig lin6_8Template).arity (lin6DomSym p hp8)) =>
            ppJoin (flattenBlock t) (Fin.elim0 : Fin 0 → Fin 6)
              ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (by rw [Nat.mul_one, Nat.add_zero])⟩) =
            fun _ => t i ⟨0, by decide⟩ := by
          funext _
          rw [ppJoin_zero_at (flattenBlock t) Fin.elim0 i.val
            (Nat.lt_of_lt_of_eq i.isLt (by rw [Nat.mul_one, Nat.add_zero]))
            (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_one k).symm)]
          have hfb := flattenBlock_at (by decide : 0 < 1) t i ⟨0, by decide⟩
          simp only [Nat.mul_one, Nat.add_zero] at hfb
          exact hfb
        change lin6_8Struct.rel (lin6DomSym p hp8) _ = true
        rw [hflat, hdom_iff, ht_val i]
        exact Nat.mul_mod_right q _

/-- CRT `pp`-interpretation of `lin2_8Struct` (`𝔽₂`) inside `lin6_8Struct` (`ℤ/6ℤ`). -/
def lin6_ppInterp_lin2 : PPInterpWitness lin6_8Struct lin2_8Struct :=
  lin6_ppInterp_factor 2 3 (by decide) (by decide) (by decide) (by decide)

/-- CRT `pp`-interpretation of `lin3_8Struct` (`𝔽₃`) inside `lin6_8Struct` (`ℤ/6ℤ`). -/
def lin6_ppInterp_lin3 : PPInterpWitness lin6_8Struct lin3_8Struct :=
  lin6_ppInterp_factor 3 2 (by decide) (by decide) (by decide) (by decide)

private theorem ppInterp_single_transfer {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (F : Type) [Field F] (I : PPInterpWitness B B') (A₀ : RelStruct σ') {k₀ k : Nat}
    (hu : CSPUnsat A₀ B')
    (hnr : ¬ HasNarrowRes (cspCNF A₀ B') k₀)
    (hsa : ∀ π : SAProof (cspCNF A₀ B'), k₀ < π.degree)
    (hns : ∀ π : AlgNSRefutation F (cspPolySys F A₀ B'), k₀ < π.deg)
    (hpc : ∀ π : PCProof F (cspPolySys F A₀ B'), k₀ < π.deg)
    (hW : max 1 σ'.maxArity * k + (4 * max 1 σ'.maxArity + B'.dom) ≤ k₀)
    (hP : max 1 σ'.maxArity * k + ((σ.maxArity + 4) * max 1 σ'.maxArity + 2) ≤ k₀)
    (hS : let m := max 1 σ'.maxArity; let D := (σ.maxArity + 3) * m + 2 + max B'.dom 2
      m * k + (m + max (max D m) (max (m * σ.maxArity + D) D) + D + D) ≤ k₀) :
    let E := ppInterpExpand I A₀
    CSPUnsat E B ∧ ¬ HasNarrowRes (cspCNF E B) k ∧
    (∀ π : DAGResProof (cspCNF E B), k < π.width) ∧
    (∀ π : SAProof (cspCNF E B), k < π.degree) ∧
    (∀ π : AlgNSRefutation F (cspPolySys F E B), k < π.deg) ∧
    (∀ π : PCProof F (cspPolySys F E B), k < π.deg) := by
  intro E
  have hnrE : ¬ HasNarrowRes (cspCNF E B) k := fun h => by
    obtain ⟨⟨π, hnw⟩⟩ := (ppInterp_preserves_resWidth I A₀).liftRes h
    exact hnr ⟨⟨π, le_trans hnw hW⟩⟩
  refine ⟨fun hsat => hu ((ppInterpExpand_sat_iff I A₀).mp hsat), hnrE,
    fun π => by by_contra h; push Not at h; exact hnrE ⟨⟨π, le_trans (narrowWidth_le_width π) h⟩⟩,
    fun π => by
      by_contra h; push Not at h
      obtain ⟨π', hd'⟩ := (ppInterp_preserves_saRank I A₀).liftSA ⟨π, h⟩
      have hlb := hsa π'; dsimp only at hS; omega,
    fun π => by
      by_contra h; push Not at h
      obtain ⟨π', hd'⟩ := (ppInterp_preserves_polyRed F I A₀).liftNS ⟨π, h⟩
      have hlb := hns π'; omega,
    fun π => by
      by_contra h; push Not at h
      obtain ⟨π', hd'⟩ := (ppInterp_preserves_polyRed F I A₀).liftPC ⟨π, h⟩
      have hlb := hpc π'; omega⟩

private theorem lin6_linear_lb_scale {m c C₀ n : Nat} (hC₀ : 1 ≤ C₀)
    (hn : (m + c + 2) * C₀ ≤ n) :
    C₀ ≤ n ∧ m * (n / ((m + c + 2) * C₀)) + c < n / C₀ := by
  let C := (m + c + 2) * C₀
  have hC1 : 1 ≤ C := Nat.mul_pos (by omega) hC₀
  have hC₀_le : C₀ ≤ n := by
    have : C₀ ≤ C := Nat.le_mul_of_pos_left C₀ (by omega)
    omega
  have hq : 1 ≤ n / C := (Nat.le_div_iff_mul_le hC1).mpr (by simpa using hn)
  have h1 : m * (n / C) + c + 1 ≤ (m + c + 2) * (n / C) := by
    have hc : (c + 1) * 1 ≤ (c + 1) * (n / C) := Nat.mul_le_mul_left (c + 1) hq
    have hsum : m * (n / C) + (c + 1) * (n / C) ≤ (m + c + 2) * (n / C) := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hstep : (m * (n / C) + c + 1) * C₀ ≤ n := calc
    (m * (n / C) + c + 1) * C₀ ≤ (m + c + 2) * (n / C) * C₀ := Nat.mul_le_mul_right C₀ h1
    _ = C * (n / C) := by dsimp only [C]; ring
    _ ≤ n := Nat.mul_div_le n C
  have hdiv : m * (n / C) + c + 1 ≤ n / C₀ := (Nat.le_div_iff_mul_le hC₀).mpr hstep
  exact ⟨hC₀_le, by dsimp only [C] at hdiv; omega⟩

/-- **Composite `LIN_6` All-Field `Ω(n)` Lower Bound (`lin6_all_field_linear_lb`):**
even though `lin6_8Struct` is Maltsev (`HasSiggers4Poly lin6_8Struct`) and `P`-time solvable,
CRT `pp`-interpretations of `LIN_2` and `LIN_3` establish linear `Ω(n)` `Res` width, `SA` degree,
`NS_F` degree, and `PC_F` degree lower bounds over **every** field `F` (`(2 : F) ≠ 0` uses
`LIN_2`; `(2 : F) = 0` uses `LIN_3` where `(3 : F) = 1 ≠ 0`). -/
theorem lin6_all_field_linear_lb : AllFieldLinearLB lin6_8Struct := by
  obtain ⟨C₀, hC₀, hlin⟩ := lin2_lin3_struct_linear_lb
  let σ := relTemplateSig lin6_8Template
  let m₂ := max 1 (relTemplateSig (linTemplate 2 8)).maxArity
  let m₃ := max 1 (relTemplateSig (linTemplate 3 8)).maxArity
  let D₂ := (σ.maxArity + 3) * m₂ + 2 + max lin2_8Struct.dom 2
  let D₃ := (σ.maxArity + 3) * m₃ + 2 + max lin3_8Struct.dom 2
  let cW₂ := 4 * m₂ + lin2_8Struct.dom
  let cW₃ := 4 * m₃ + lin3_8Struct.dom
  let cP₂ := (σ.maxArity + 4) * m₂ + 2
  let cP₃ := (σ.maxArity + 4) * m₃ + 2
  let cS₂ := m₂ + max (max D₂ m₂) (max (m₂ * σ.maxArity + D₂) D₂) + D₂ + D₂
  let cS₃ := m₃ + max (max D₃ m₃) (max (m₃ * σ.maxArity + D₃) D₃) + D₃ + D₃
  let K := max (max (m₂ + cW₂) (max (m₂ + cP₂) (m₂ + cS₂)))
               (max (m₃ + cW₃) (max (m₃ + cP₃) (m₃ + cS₃)))
  let C := (K + 2) * C₀
  refine ⟨C, Nat.mul_pos (by omega) hC₀, fun F _ n hn => ?_⟩
  have hscale : ∀ m c, m + c ≤ K → C₀ ≤ n ∧ m * (n / C) + c ≤ n / C₀ := fun m c hle => by
    have hK_le : (m + c + 2) * C₀ ≤ C := Nat.mul_le_mul_right C₀ (by omega)
    have hsc := lin6_linear_lb_scale (m := m) (c := c) hC₀ (le_trans hK_le hn)
    have hdiv : n / C ≤ n / ((m + c + 2) * C₀) :=
      Nat.div_le_div_left hK_le (Nat.mul_pos (by omega) hC₀)
    exact ⟨hsc.1, le_of_lt (lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.mul_le_mul_left m hdiv) c) hsc.2)⟩
  have hnC₀ : C₀ ≤ n := (hscale m₂ cW₂ (le_trans (le_max_left _ _) (le_max_left _ _))).1
  have hn0 : 0 < n := by omega
  obtain ⟨hu2, hu3, hnr2, hsa2, halg2, hnr3, hsa3, halg3⟩ := hlin n hn0 hnC₀
  by_cases h2 : (2 : F) ≠ 0
  · exact ⟨_, ppInterp_single_transfer F lin6_ppInterp_lin2
      (cspInstToStruct hn0 (expanderMod2CSP n)) hu2 hnr2 hsa2
      (halg2 F h2).1 (halg2 F h2).2
      (hscale m₂ cW₂ (le_trans (le_max_left _ _) (le_max_left _ _))).2
      (hscale m₂ cP₂ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))).2
      (hscale m₂ cS₂ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))).2⟩
  · push Not at h2
    have h3 : (3 : F) ≠ 0 := by
      have h3eq : (3 : F) = (2 : F) + 1 := by norm_num
      rw [h3eq, h2, zero_add]; exact one_ne_zero
    exact ⟨_, ppInterp_single_transfer F lin6_ppInterp_lin3
      (cspInstToStruct hn0 (expanderMod3CSP n)) hu3 hnr3 hsa3
      (halg3 F h3).1 (halg3 F h3).2
      (hscale m₃ cW₃ (le_trans (le_max_left _ _) (le_max_right _ _))).2
      (hscale m₃ cP₃ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))).2
      (hscale m₃ cS₃ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))).2⟩

/-- **`LIN_6` Defeats `PC_{𝔽_p}` Over Every Prime Field `𝔽_p` Simultaneously
(`lin6_defeats_every_prime_field_pc`):**
specializing `lin6_all_field_linear_lb` to `𝔽_p = ZMod p` yields a uniform constant `C ≥ 1` such
that for **every** prime `p` (`Nat.Prime p`) and every `n ≥ C`, some unsatisfiable instance `A` of
`CSP(lin6_8Struct)` requires `> n / C` `PC_{𝔽_p}` refutation degree (`NS_{𝔽_p}` degree, `SA` degree,
and `Res` width). -/
theorem lin6_defeats_every_prime_field_pc :
    ∃ C : Nat, 1 ≤ C ∧ ∀ (p : Nat), Nat.Prime p → ∀ (n : Nat), C ≤ n →
      ∃ A : RelStruct (relTemplateSig lin6_8Template),
        CSPUnsat A lin6_8Struct ∧
        ¬ HasNarrowRes (cspCNF A lin6_8Struct) (n / C) ∧
        (∀ π : SAProof (cspCNF A lin6_8Struct), n / C < π.degree) ∧
        (∀ π : AlgNSRefutation (ZMod p) (cspPolySys (ZMod p) A lin6_8Struct), n / C < π.deg) ∧
        (∀ π : PCProof (ZMod p) (cspPolySys (ZMod p) A lin6_8Struct), n / C < π.deg) := by
  obtain ⟨C, hC, hlb⟩ := lin6_all_field_linear_lb
  refine ⟨C, hC, fun p hp n hn => ?_⟩
  have : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨A, hu, hnr, _, hsa, hns, hpc⟩ := hlb (ZMod p) n hn
  exact ⟨A, hu, hnr, hsa, hns, hpc⟩

/-! ## Section 3: Deterministic Polynomial-Time CRT Gaussian Elimination for `CSP(LIN_6)` -/

/-- A linear equation `∑_{i < n} coeffs i * x_i ≡ rhs (mod 3)` over `𝔽₃`. -/
structure LinEq3 (n : Nat) where
  -- Coefficient vector in `Fin 3`.
  coeffs : Fin n → Fin 3
  -- Target remainder in `Fin 3`.
  rhs : Fin 3

/-- Inner product `∑_{i < n} c_i * x_i (mod 3)` in `Nat` (`< 3`). -/
def z3Dot {n : Nat} (c x : Fin n → Fin 3) : Nat :=
  ((List.finRange n).map fun i => (c i).val * (x i).val).sum % 3

/-- Boolean evaluation of `LinEq3` under assignment `x : Fin n → Fin 3`. -/
def LinEq3.eval {n : Nat} (e : LinEq3 n) (x : Fin n → Fin 3) : Bool :=
  decide (z3Dot e.coeffs x = e.rhs.val)

private theorem z3Dot_lt {n : Nat} (c x : Fin n → Fin 3) : z3Dot c x < 3 :=
  Nat.mod_lt _ (by decide)

private def z3Zero (n : Nat) : Fin n → Fin 3 := fun _ => ⟨0, by decide⟩

private def z3Unit (n : Nat) (j : Fin n) : Fin n → Fin 3 :=
  fun i => if i = j then ⟨1, by decide⟩ else ⟨0, by decide⟩

private def z3AddVec {n : Nat} (u v : Fin n → Fin 3) : Fin n → Fin 3 :=
  fun i => ⟨((u i).val + (v i).val) % 3, Nat.mod_lt _ (by decide)⟩

private def z3ScaleVec {n : Nat} (s : Fin 3) (u : Fin n → Fin 3) : Fin n → Fin 3 :=
  fun i => ⟨(s.val * (u i).val) % 3, Nat.mod_lt _ (by decide)⟩

private theorem z3Dot_list_scale {α : Type} (l : List α) (s : Nat) (f : α → Nat) :
    (l.map fun i => (s * f i) % 3).sum % 3 = (s * (l.map f).sum) % 3 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      rw [Nat.add_mod, Nat.mod_mod, ih, ← Nat.add_mod]

private theorem z3Dot_list_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun i => (f i + g i) % 3).sum % 3 = ((l.map f).sum + (l.map g).sum) % 3 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.add_mod, Nat.mod_mod, ih, ← Nat.add_mod]
      congr 1
      omega

private def z3NegCoeff (k : Fin 3) : Fin 3 :=
  ⟨(3 - k.val) % 3, Nat.mod_lt _ (by decide)⟩

private def z3AddMulLinEq3 {n : Nat} (e : LinEq3 n) (k : Fin 3) (e₀ : LinEq3 n) : LinEq3 n where
  coeffs := z3AddVec e.coeffs (z3ScaleVec k e₀.coeffs)
  rhs := ⟨(e.rhs.val + k.val * e₀.rhs.val) % 3, Nat.mod_lt _ (by decide)⟩

private def z3ScaleLinEq3 {n : Nat} (s : Fin 3) (e : LinEq3 n) : LinEq3 n where
  coeffs := z3ScaleVec s e.coeffs
  rhs := ⟨(s.val * e.rhs.val) % 3, Nat.mod_lt _ (by decide)⟩

private theorem list_sum_mod {α : Type} (l : List α) (f : α → Nat) :
    (l.map fun i => f i % 3).sum % 3 = (l.map f).sum % 3 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.add_mod, ih, Nat.mod_mod, ← Nat.add_mod]

private theorem z3Dot_scale {n : Nat} (s : Fin 3) (c x : Fin n → Fin 3) :
    z3Dot (z3ScaleVec s c) x = (s.val * z3Dot c x) % 3 := by
  dsimp only [z3Dot, z3ScaleVec]
  rw [← list_sum_mod]
  have hmap : (List.finRange n).map (fun i => ((s.val * (c i).val) % 3 * (x i).val) % 3) =
      (List.finRange n).map (fun i => (s.val * ((c i).val * (x i).val)) % 3) := by
    refine List.map_congr_left fun i _ => ?_
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
  rw [hmap, z3Dot_list_scale]
  rw [Nat.mul_mod s.val, Nat.mod_eq_of_lt s.isLt]

private theorem z3Dot_add {n : Nat} (u v x : Fin n → Fin 3) :
    z3Dot (z3AddVec u v) x = (z3Dot u x + z3Dot v x) % 3 := by
  dsimp only [z3Dot, z3AddVec]
  rw [← list_sum_mod]
  have hmap : (List.finRange n).map (fun i => (((u i).val + (v i).val) % 3 * (x i).val) % 3) =
      (List.finRange n).map (fun i => ((u i).val * (x i).val + (v i).val * (x i).val) % 3) := by
    refine List.map_congr_left fun i _ => ?_
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul]
  rw [hmap, z3Dot_list_add, Nat.add_mod]

private def z3ZeroAt {n : Nat} (v : Fin n) (c : Fin n → Fin 3) : Fin n → Fin 3 :=
  fun i => if i = v then ⟨0, by decide⟩ else c i

private def z3Update {n : Nat} (x : Fin n → Fin 3) (v : Fin n) (val : Fin 3) : Fin n → Fin 3 :=
  fun i => if i = v then val else x i

private theorem list_sum_split {n : Nat} (l : List (Fin n)) (hl : l.Nodup)
    (v : Fin n) (hv : v ∈ l) (f : Fin n → Nat) :
    (l.map f).sum = f v + (l.map fun i => if i = v then 0 else f i).sum := by
  induction l with
  | nil => cases hv
  | cons a rest ih =>
      obtain ⟨ha_not, hrest_nd⟩ := List.nodup_cons.mp hl
      simp only [List.map_cons, List.sum_cons]
      by_cases hav : a = v
      · subst hav
        have hzero : (rest.map fun i => if i = a then 0 else f i) = rest.map f := by
          refine List.map_congr_left fun i hi => ?_
          have hine : i ≠ a := fun h => ha_not (h ▸ hi)
          simp [hine]
        simp [hzero]
      · have hmem : v ∈ rest := by
          rcases List.mem_cons.mp hv with rfl | hm
          · exact absurd rfl hav
          · exact hm
        rw [ih hrest_nd hmem]
        simp only [hav, ↓reduceIte]
        omega

private theorem z3Dot_update_zero {n : Nat} (c x : Fin n → Fin 3) (v : Fin n) (val : Fin 3)
    (hcv : (c v).val = 0) :
    z3Dot c (z3Update x v val) = z3Dot c x := by
  dsimp only [z3Dot, z3Update]
  congr 1
  congr 1
  refine List.map_congr_left fun i _ => ?_
  by_cases hiv : i = v
  · subst hiv; simp [hcv]
  · simp [hiv]

private theorem z3Dot_update_one {n : Nat} (c x : Fin n → Fin 3) (v : Fin n) (val : Fin 3)
    (hcv : (c v).val = 1) :
    z3Dot c (z3Update x v val) = (val.val + z3Dot (z3ZeroAt v c) x) % 3 := by
  dsimp only [z3Dot, z3ZeroAt, z3Update]
  rw [list_sum_split (List.finRange n) (List.nodup_finRange n) v (List.mem_finRange v)]
  simp only [↓reduceIte, hcv, Nat.one_mul]
  have hcongr : (List.finRange n).map (fun i => if i = v then 0 else (c i).val *
      (if i = v then val else x i).val) =
      (List.finRange n).map (fun i => (if i = v then ⟨0, by decide⟩ else c i).val * (x i).val) := by
    refine List.map_congr_left fun i _ => ?_
    by_cases hiv : i = v <;> simp [hiv]
  rw [hcongr, Nat.add_mod val.val, Nat.mod_eq_of_lt val.isLt]

/-- Recursive `𝔽₃` Gaussian elimination over an explicit pivot-variable list `vars`. -/
def z3Rec {n : Nat} : List (Fin n) → List (LinEq3 n) → Option (Fin n → Fin 3)
  | [], eqs =>
      if eqs.all (fun e => decide (e.rhs.val = 0)) then some (z3Zero n) else none
  | v :: rest, eqs =>
      match eqs.find? (fun e => decide ((e.coeffs v).val ≠ 0)) with
      | none => z3Rec rest eqs
      | some e₀ =>
          let eNorm := z3ScaleLinEq3 (e₀.coeffs v) e₀
          let eqs' := eqs.map (fun e => z3AddMulLinEq3 e (z3NegCoeff (e.coeffs v)) eNorm)
          match z3Rec rest eqs' with
          | none => none
          | some x' =>
              let vVal : Fin 3 := ⟨(eNorm.rhs.val + (3 - z3Dot (z3ZeroAt v eNorm.coeffs) x')) % 3,
                Nat.mod_lt _ (by decide)⟩
              some (z3Update x' v vVal)

private theorem z3Rec_spec {n : Nat} (vars : List (Fin n)) (eqs : List (LinEq3 n))
    (hinv : ∀ e ∈ eqs, ∀ i : Fin n, i ∉ vars → (e.coeffs i).val = 0) :
    match z3Rec vars eqs with
    | none => ∀ x : Fin n → Fin 3, ¬ (∀ e ∈ eqs, e.eval x = true)
    | some x => ∀ e ∈ eqs, e.eval x = true := by
  induction vars generalizing eqs with
  | nil =>
      dsimp only [z3Rec]
      by_cases hall : eqs.all (fun e => decide (e.rhs.val = 0))
      · simp only [hall, ↓reduceIte]
        have heqs : ∀ e ∈ eqs, e.rhs.val = 0 := fun e he =>
          of_decide_eq_true (List.all_eq_true.mp hall e he)
        intro e he
        dsimp only [LinEq3.eval]
        have hzero : z3Dot e.coeffs (z3Zero n) = 0 := by
          dsimp only [z3Dot, z3Zero]
          have hmap : (List.finRange n).map (fun i => (e.coeffs i).val * 0) =
              (List.finRange n).map (fun _ => 0) :=
            List.map_congr_left fun i _ => Nat.mul_zero _
          rw [hmap]
          simp
        rw [hzero, heqs e he]
        rfl
      · simp only [hall, Bool.false_eq_true, ↓reduceIte]
        intro x hsat
        apply hall
        rw [List.all_eq_true]
        intro e he
        have hev := of_decide_eq_true (hsat e he)
        have hz : z3Dot e.coeffs x = 0 := by
          dsimp only [z3Dot]
          have hmap : (List.finRange n).map (fun i => (e.coeffs i).val * (x i).val) =
              (List.finRange n).map (fun _ => 0) := by
            refine List.map_congr_left fun i _ => ?_
            have h0 := hinv e he i (by simp)
            rw [h0, Nat.zero_mul]
          rw [hmap]
          simp
        rw [hz] at hev
        exact decide_eq_true hev.symm
  | cons v rest ih =>
      dsimp only [z3Rec]
      cases hfind : eqs.find? (fun e => decide ((e.coeffs v).val ≠ 0)) with
      | none =>
          dsimp only
          have hno : ∀ e ∈ eqs, (e.coeffs v).val = 0 := fun e he => by
            by_contra hne
            have hmem := List.find?_eq_none.mp hfind e he
            simp [hne] at hmem
          have hinv' : ∀ e ∈ eqs, ∀ i : Fin n, i ∉ rest → (e.coeffs i).val = 0 := fun e he i hi => by
            by_cases hiv : i = v
            · subst hiv; exact hno e he
            · exact hinv e he i (fun hmem => hi (by simpa [hiv] using List.mem_cons.mp hmem))
          exact ih eqs hinv'
      | some e₀ =>
          dsimp only
          have he₀_mem : e₀ ∈ eqs := List.mem_of_find?_eq_some hfind
          have he₀_ne : (e₀.coeffs v).val ≠ 0 := by
            have := List.find?_some hfind
            exact of_decide_eq_true this
          let eNorm := z3ScaleLinEq3 (e₀.coeffs v) e₀
          have heNorm_v : (eNorm.coeffs v).val = 1 := by
            have hlt : (e₀.coeffs v).val < 3 := (e₀.coeffs v).isLt
            rcases (by omega : (e₀.coeffs v).val = 1 ∨ (e₀.coeffs v).val = 2) with h | h <;>
              simp [eNorm, z3ScaleLinEq3, z3ScaleVec, h]
          let eqs' := eqs.map (fun e => z3AddMulLinEq3 e (z3NegCoeff (e.coeffs v)) eNorm)
          have heqs'_v : ∀ e ∈ eqs', (e.coeffs v).val = 0 := by
            intro e' he'
            obtain ⟨e, _, rfl⟩ := List.mem_map.mp he'
            dsimp only [z3AddMulLinEq3, z3AddVec, z3ScaleVec, z3NegCoeff]
            rw [heNorm_v, Nat.mul_one]
            have hlt : (e.coeffs v).val < 3 := (e.coeffs v).isLt
            rcases (by omega :
                (e.coeffs v).val = 0 ∨ (e.coeffs v).val = 1 ∨ (e.coeffs v).val = 2) with
                h | h | h <;> simp [h]
          have hinv' : ∀ e' ∈ eqs', ∀ i : Fin n, i ∉ rest → (e'.coeffs i).val = 0 := by
            intro e' he' i hi
            by_cases hiv : i = v
            · subst hiv; exact heqs'_v e' he'
            · have hi' : i ∉ v :: rest := fun hm => hi (by simpa [hiv] using List.mem_cons.mp hm)
              obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
              dsimp only [z3AddMulLinEq3, z3AddVec, z3ScaleVec, eNorm, z3ScaleLinEq3]
              rw [hinv e he i hi', hinv e₀ he₀_mem i hi']
              simp
          have ih' := ih eqs' hinv'
          have hscale_ok : ∀ x : Fin n → Fin 3, e₀.eval x = true → eNorm.eval x = true := fun x hx => by
            dsimp only [LinEq3.eval, eNorm, z3ScaleLinEq3] at hx ⊢
            rw [z3Dot_scale, of_decide_eq_true hx]
            exact decide_eq_true rfl
          have heqs'_ok : ∀ x : Fin n → Fin 3, eNorm.eval x = true →
              (∀ e ∈ eqs, e.eval x = true) → (∀ e' ∈ eqs', e'.eval x = true) := by
            intro x hxnorm hsat e' he'
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
            dsimp only [LinEq3.eval, z3AddMulLinEq3]
            rw [z3Dot_add, z3Dot_scale, of_decide_eq_true (hsat e he), of_decide_eq_true hxnorm]
            exact decide_eq_true (by
              rw [Nat.add_mod e.rhs.val (_ % 3), Nat.mod_mod, ← Nat.add_mod])
          cases hrec : z3Rec rest eqs' with
          | none =>
              rw [hrec] at ih'
              dsimp only
              intro x hsat
              have hxnorm := hscale_ok x (hsat e₀ he₀_mem)
              exact ih' x (heqs'_ok x hxnorm hsat)
          | some x' =>
              rw [hrec] at ih'
              dsimp only
              let vVal : Fin 3 := ⟨(eNorm.rhs.val + (3 - z3Dot (z3ZeroAt v eNorm.coeffs) x')) % 3,
                Nat.mod_lt _ (by decide)⟩
              let x := z3Update x' v vVal
              change ∀ e ∈ eqs, e.eval x = true
              have hxnorm : eNorm.eval x = true := by
                dsimp only [LinEq3.eval, x]
                rw [z3Dot_update_one _ _ _ _ heNorm_v]
                have hrhs : eNorm.rhs.val < 3 := eNorm.rhs.isLt
                have hdot : z3Dot (z3ZeroAt v eNorm.coeffs) x' < 3 := z3Dot_lt _ _
                have hmod : (vVal.val + z3Dot (z3ZeroAt v eNorm.coeffs) x') % 3 = eNorm.rhs.val := by
                  dsimp only [vVal]
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                  omega
                exact decide_eq_true hmod
              have hsat' : ∀ e' ∈ eqs', e'.eval x = true := fun e' he' => by
                have hev' := of_decide_eq_true (ih' e' he')
                dsimp only [LinEq3.eval, x]
                rw [z3Dot_update_zero _ _ _ _ (heqs'_v e' he')]
                exact decide_eq_true hev'
              intro e he
              have he' := of_decide_eq_true
                (hsat' _ (List.mem_map.mpr ⟨e, he, rfl⟩))
              dsimp only [z3AddMulLinEq3] at he'
              rw [z3Dot_add, z3Dot_scale, of_decide_eq_true hxnorm] at he'
              set C := (z3NegCoeff (e.coeffs v)).val * eNorm.rhs.val
              have hC_mod : (z3Dot e.coeffs x + C % 3) % 3 = (e.rhs.val + C % 3) % 3 := by
                rw [he', Nat.add_mod e.rhs.val C, Nat.mod_eq_of_lt e.rhs.isLt]
              have hA : z3Dot e.coeffs x < 3 := z3Dot_lt _ _
              have hB : e.rhs.val < 3 := e.rhs.isLt
              have hCm : C % 3 < 3 := Nat.mod_lt _ (by decide)
              dsimp only [LinEq3.eval]
              exact decide_eq_true (by omega)

/-- Deterministic `𝔽₃` Gaussian-elimination solver returning `none` iff unsatisfiable and
`some x` with an explicit satisfying assignment otherwise. -/
def z3LinearSolve {n : Nat} (eqs : List (LinEq3 n)) : Option (Fin n → Fin 3) :=
  z3Rec (List.finRange n) eqs

/-- Full soundness and completeness of `z3LinearSolve`. -/
theorem z3LinearSolve_spec {n : Nat} (eqs : List (LinEq3 n)) :
    match z3LinearSolve eqs with
    | none => ∀ x : Fin n → Fin 3, ¬ (∀ e ∈ eqs, e.eval x = true)
    | some x => ∀ e ∈ eqs, e.eval x = true :=
  z3Rec_spec (List.finRange n) eqs fun _ _ i hi => absurd (List.mem_finRange i) hi

private def lin6RhsOpt (rel : RelSymbol 6) : Option (Fin 6) :=
  (List.finRange 6).find? fun r => rel.holds (fun i => if i.val = 0 then r else ⟨0, by decide⟩)

private theorem lin6RhsOpt_spec {a : Nat} (rhs : Fin 6) :
    match lin6RhsOpt (linRel 6 a rhs) with
    | none => a = 0 ∧ rhs.val ≠ 0
    | some r => r = rhs := by
  dsimp only [lin6RhsOpt, linRel]
  by_cases ha : 0 < a
  · have hsum : ∀ r : Fin 6, finSumNat (fun i : Fin a =>
        if i.val = 0 then r else ⟨0, by decide⟩) = r.val := fun r => by
      dsimp only [finSumNat]
      rw [list_sum_split (List.finRange a) (List.nodup_finRange a) ⟨0, ha⟩ (List.mem_finRange _)]
      have hz : ((List.finRange a).map fun i => if i = ⟨0, ha⟩ then 0 else
          (if i.val = 0 then r else ⟨0, by decide⟩).val) =
          (List.finRange a).map (fun _ => 0) := by
        refine List.map_congr_left fun i _ => ?_
        by_cases hi0 : i.val = 0
        · have : i = ⟨0, ha⟩ := Fin.ext hi0; simp [this]
        · have : i ≠ ⟨0, ha⟩ := fun h => hi0 (congrArg Fin.val h); simp [this, hi0]
      rw [hz]
      simp
    have hpred : (fun r : Fin 6 => decide (finSumNat (fun i : Fin a =>
        if i.val = 0 then r else ⟨0, by decide⟩) % 6 = rhs.val)) = (fun r => decide (r = rhs)) := by
      funext r
      rw [hsum r, Nat.mod_eq_of_lt r.isLt]
      by_cases h : r = rhs
      · simp [h]
      · simp [h, mt Fin.ext h]
    rw [hpred]
    have hfind : (List.finRange 6).find? (fun r : Fin 6 => decide (r = rhs)) = some rhs := by
      fin_cases rhs <;> decide
    rw [hfind]
  · have ha0 : a = 0 := Nat.eq_zero_of_not_pos ha
    subst ha0
    have hsum0 : ∀ r : Fin 6, finSumNat (fun i : Fin 0 =>
        if i.val = 0 then r else ⟨0, by decide⟩) = 0 := fun _ => rfl
    have hpred : (fun r : Fin 6 => decide (finSumNat (fun i : Fin 0 =>
        if i.val = 0 then r else ⟨0, by decide⟩) % 6 = rhs.val)) =
        (fun _ => decide ((0 : Nat) = rhs.val)) := by
      funext r; rw [hsum0 r]
    rw [hpred]
    by_cases hr0 : rhs.val = 0
    · have hr' : rhs = ⟨0, by decide⟩ := Fin.ext hr0
      subst hr'
      have hf : (List.finRange 6).find? (fun _ : Fin 6 => decide ((0 : Nat) = 0)) =
          some ⟨0, by decide⟩ := by decide
      rw [hf]
    · have hf : (List.finRange 6).find? (fun _ : Fin 6 => decide ((0 : Nat) = rhs.val)) = none := by
        refine List.find?_eq_none.mpr fun r _ => ?_
        simp [Ne.symm hr0]
      rw [hf]
      exact ⟨rfl, hr0⟩

private def f2ScopeVec {n ar : Nat} (scope : Fin ar → Fin n) : F2Vec n :=
  (List.finRange ar).foldr (fun i acc => f2Add (f2Unit n (scope i)) acc) (f2Zero n)

private theorem f2Dot_f2ScopeVec {n ar : Nat} (scope : Fin ar → Fin n) (a : F2Vec n) :
    f2Dot (f2ScopeVec scope) a =
      decide (((List.finRange ar).map fun i => if a (scope i) then 1 else 0).sum % 2 = 1) := by
  dsimp only [f2ScopeVec]
  induction (List.finRange ar) with
  | nil => simp [f2Dot_zero_left]
  | cons i rest ih =>
      simp only [List.foldr_cons, f2Dot_add_left, f2Dot_unit_left, ih, List.map_cons, List.sum_cons]
      cases a (scope i) <;>
        have hmod : ((rest.map fun j => if a (scope j) then 1 else 0).sum) % 2 = 0 ∨
            ((rest.map fun j => if a (scope j) then 1 else 0).sum) % 2 = 1 := by omega
      all_goals rcases hmod with h | h <;> simp [Nat.add_mod, h]

private def z3ScopeVec {n ar : Nat} (scope : Fin ar → Fin n) : Fin n → Fin 3 :=
  (List.finRange ar).foldr (fun i acc => z3AddVec (z3Unit n (scope i)) acc) (z3Zero n)

private theorem z3Dot_unit_left {n : Nat} (j : Fin n) (x : Fin n → Fin 3) :
    z3Dot (z3Unit n j) x = (x j).val := by
  dsimp only [z3Dot, z3Unit]
  rw [list_sum_split (List.finRange n) (List.nodup_finRange n) j (List.mem_finRange j)]
  simp only [↓reduceIte, Nat.one_mul]
  have hz : ((List.finRange n).map fun i =>
      if i = j then 0 else (if i = j then (⟨1, by decide⟩ : Fin 3) else ⟨0, by decide⟩).val *
        (x i).val) = (List.finRange n).map (fun _ => 0) := by
    refine List.map_congr_left fun i _ => ?_
    by_cases hij : i = j <;> simp [hij]
  rw [hz]
  simp [Nat.mod_eq_of_lt (x j).isLt]

private theorem z3Dot_z3ScopeVec {n ar : Nat} (scope : Fin ar → Fin n) (x : Fin n → Fin 3) :
    z3Dot (z3ScopeVec scope) x =
      ((List.finRange ar).map fun i => (x (scope i)).val).sum % 3 := by
  dsimp only [z3ScopeVec]
  induction (List.finRange ar) with
  | nil => simp [z3Dot, z3Zero]
  | cons i rest ih =>
      simp only [List.foldr_cons, z3Dot_add, z3Dot_unit_left, ih, List.map_cons, List.sum_cons]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- Convert a `CSPConstraint lin6_8Template n` into its `𝔽₂` linear equation. -/
def lin6ConstraintToLinLit {n : Nat} (c : CSPConstraint lin6_8Template n) : LinLit n :=
  match lin6RhsOpt c.rel with
  | none => ⟨f2Zero n, true⟩
  | some rhs => ⟨f2ScopeVec c.scope, decide (rhs.val % 2 = 1)⟩

/-- Convert a `CSPConstraint lin6_8Template n` into its `𝔽₃` linear equation. -/
def lin6ConstraintToLinEq3 {n : Nat} (c : CSPConstraint lin6_8Template n) : LinEq3 n :=
  match lin6RhsOpt c.rel with
  | none => ⟨z3Zero n, ⟨1, by decide⟩⟩
  | some rhs => ⟨z3ScopeVec c.scope, ⟨rhs.val % 3, Nat.mod_lt _ (by decide)⟩⟩

/-- Combine a mod-`2` bit and mod-`3` residue into `Fin 6` via CRT: `3 * a + 4 * b (mod 6)`. -/
def crt23 (a : Bool) (b : Fin 3) : Fin 6 :=
  ⟨(3 * (if a then 1 else 0) + 4 * b.val) % 6, Nat.mod_lt _ (by decide)⟩

private theorem crt23_mod2 (a : Bool) (b : Fin 3) :
    (crt23 a b).val % 2 = if a then 1 else 0 := by
  fin_cases b <;> cases a <;> decide

private theorem crt23_mod3 (a : Bool) (b : Fin 3) :
    (crt23 a b).val % 3 = b.val := by
  fin_cases b <;> cases a <;> decide

/-- **Deterministic `P`-Time CRT Solver for `CSP(LIN_6)` (`lin6LinearSolve`):**
decomposes `I : CSPInstance lin6_8Template n` into `𝔽₂` and `𝔽₃` linear systems, runs
`f2LinearSolve` and `z3LinearSolve`, and combines any surviving pair via `crt23`. -/
def lin6LinearSolve {n : Nat} (I : CSPInstance lin6_8Template n) : Option (Fin n → Fin 6) :=
  let eqs2 := I.constraints.map lin6ConstraintToLinLit
  let eqs3 := I.constraints.map lin6ConstraintToLinEq3
  match f2LinearSolve eqs2, z3LinearSolve eqs3 with
  | some a2, some a3 => some (fun i => crt23 (a2 i) (a3 i))
  | _, _ => none

private theorem list_mod2_sum {α : Type} (l : List α) (f : α → Fin 6) :
    (l.map fun i => if decide ((f i).val % 2 = 1) then 1 else 0).sum % 2 =
      (l.map fun i => (f i).val).sum % 2 := by
  induction l with
  | nil => simp
  | cons i rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.add_mod, ih]
      conv_rhs => rw [Nat.add_mod]
      congr 1; congr 1
      have hlt : (f i).val < 6 := (f i).isLt
      by_cases hm : (f i).val % 2 = 1 <;> simp [hm]
      omega

private theorem list_mod3_sum {α : Type} (l : List α) (f : α → Fin 6) :
    (l.map fun i => (⟨(f i).val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3).val).sum % 3 =
      (l.map fun i => (f i).val).sum % 3 := by
  induction l with
  | nil => simp
  | cons i rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.add_mod, Nat.mod_mod, ih, ← Nat.add_mod]

private theorem lin6_crt_sum_helper {n ar : Nat} (scope : Fin ar → Fin n) (φ : Fin n → Fin 6)
    (rhs : Fin 6) :
    decide (finSumNat (fun i => φ (scope i)) % 6 = rhs.val) = true ↔
      ((f2Dot (f2ScopeVec scope) fun i => decide ((φ i).val % 2 = 1)) ==
        decide (rhs.val % 2 = 1)) = true ∧
      decide (z3Dot (z3ScopeVec scope) (fun i => ⟨(φ i).val % 3, Nat.mod_lt _ (by decide)⟩) =
        rhs.val % 3) = true := by
  have h2sum : ((List.finRange ar).map fun i =>
      if decide ((φ (scope i)).val % 2 = 1) then 1 else 0).sum % 2 =
      finSumNat (fun i => φ (scope i)) % 2 :=
    list_mod2_sum (List.finRange ar) (fun i => φ (scope i))
  have h3sum : ((List.finRange ar).map fun i =>
      (⟨(φ (scope i)).val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3).val).sum % 3 =
      finSumNat (fun i => φ (scope i)) % 3 :=
    list_mod3_sum (List.finRange ar) (fun i => φ (scope i))
  rw [f2Dot_f2ScopeVec, z3Dot_z3ScopeVec, h2sum, h3sum]
  simp only [beq_iff_eq, decide_eq_true_eq]
  have hlt_rhs : rhs.val < 6 := rhs.isLt
  constructor
  · intro h6
    have h2 : finSumNat (fun i => φ (scope i)) % 2 = rhs.val % 2 := by omega
    have h3 : finSumNat (fun i => φ (scope i)) % 3 = rhs.val % 3 := by omega
    constructor
    · by_cases hr2 : rhs.val % 2 = 1
      · simp [hr2, h2]
      · simp [hr2]; omega
    · exact h3
  · rintro ⟨h2, h3⟩
    have h2' : finSumNat (fun i => φ (scope i)) % 2 = rhs.val % 2 := by
      by_cases hr2 : rhs.val % 2 = 1
      · simp [hr2] at h2; omega
      · simp [hr2] at h2; omega
    omega

private theorem lin6_crt_none_helper {n ar : Nat} (scope : Fin ar → Fin n) (φ : Fin n → Fin 6)
    (rhs : Fin 6) (ha0 : ar = 0) (hrhs0 : rhs.val ≠ 0) :
    decide (finSumNat (fun i => φ (scope i)) % 6 = rhs.val) = true ↔
      ((f2Dot (f2Zero n) fun i => decide ((φ i).val % 2 = 1)) == true) = true ∧
      decide (z3Dot (z3Zero n) (fun i => ⟨(φ i).val % 3, Nat.mod_lt _ (by decide)⟩) = 1) =
        true := by
  subst ha0
  dsimp only [finSumNat, z3Dot, z3Zero]
  rw [f2Dot_zero_left]
  simp only [List.finRange_zero, List.map_nil, List.sum_nil, Nat.zero_mod,
    decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h0; exact absurd h0.symm hrhs0
  · rintro ⟨hfalse, _⟩; exact absurd hfalse (by decide)

private theorem lin6_constraint_crt_iff {n : Nat} (c : CSPConstraint lin6_8Template n)
    (φ : Fin n → Fin 6) :
    c.satisfiedBy φ = true ↔
      (lin6ConstraintToLinLit c).eval (fun i => decide ((φ i).val % 2 = 1)) = true ∧
      (lin6ConstraintToLinEq3 c).eval (fun i => ⟨(φ i).val % 3, Nat.mod_lt _ (by decide)⟩) =
        true := by
  obtain ⟨r, hr⟩ := List.mem_iff_get.mp c.rel_mem
  have hget := linTemplate_get_eq (p := 6) (k := 8) (by decide) r
  let a := r.val / 6
  let rhs := linTemplateRhs (p := 6) (k := 8) (by decide) r
  have hrel_eq : c.rel = linRel 6 a rhs := hr.symm.trans hget
  rcases c with ⟨rel, rel_mem, scope⟩
  dsimp only at hrel_eq
  subst hrel_eq
  dsimp only [CSPConstraint.satisfiedBy, lin6ConstraintToLinLit, lin6ConstraintToLinEq3]
  have hopt := lin6RhsOpt_spec (a := a) rhs
  cases hfind : lin6RhsOpt (linRel 6 a rhs) with
  | none =>
      rw [hfind] at hopt
      rcases hopt with ⟨ha0, hrhs0⟩
      exact lin6_crt_none_helper scope φ rhs ha0 hrhs0
  | some r0 =>
      rw [hfind] at hopt
      subst hopt
      exact lin6_crt_sum_helper scope φ rhs

/-- **Full Soundness & Completeness of `lin6LinearSolve`:**
returns `none` iff `I` has no satisfying assignment (`CSPUnsat I`), and `some φ` satisfying all
constraints of `I` (`I.eval φ = true`) otherwise. -/
theorem lin6LinearSolve_spec {n : Nat} (I : CSPInstance lin6_8Template n) :
    match lin6LinearSolve I with
    | none => PNP.CSPProofComplexityCore.CSPUnsat I
    | some φ => I.eval φ = true := by
  let eqs2 := I.constraints.map lin6ConstraintToLinLit
  let eqs3 := I.constraints.map lin6ConstraintToLinEq3
  have h2 := f2LinearSolve_spec eqs2
  have h3 := z3LinearSolve_spec eqs3
  dsimp only [lin6LinearSolve]
  cases hf2 : f2LinearSolve eqs2 with
  | none =>
      rw [hf2] at h2
      dsimp only
      refine (cspUnsat_iff_not_cspSat I).mpr ?_
      rintro ⟨φ, hsat⟩
      have hall := (CSPInstance.eval_eq_true_iff I φ).mp hsat
      apply h2 (fun i => decide ((φ i).val % 2 = 1))
      intro e he
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
      exact ((lin6_constraint_crt_iff c φ).mp (hall c hc)).1
  | some a2 =>
      rw [hf2] at h2
      cases hz3 : z3LinearSolve eqs3 with
      | none =>
          rw [hz3] at h3
          dsimp only
          refine (cspUnsat_iff_not_cspSat I).mpr ?_
          rintro ⟨φ, hsat⟩
          have hall := (CSPInstance.eval_eq_true_iff I φ).mp hsat
          apply h3 (fun i => ⟨(φ i).val % 3, Nat.mod_lt _ (by decide)⟩)
          intro e he
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
          exact ((lin6_constraint_crt_iff c φ).mp (hall c hc)).2
      | some a3 =>
          rw [hz3] at h3
          dsimp only
          apply (CSPInstance.eval_eq_true_iff I _).mpr
          intro c hc
          apply (lin6_constraint_crt_iff c _).mpr
          have ha2_eq : (fun i : Fin n => decide ((crt23 (a2 i) (a3 i)).val % 2 = 1)) = a2 := by
            funext i; rw [crt23_mod2]; cases a2 i <;> rfl
          have ha3_eq : (fun i : Fin n =>
              (⟨(crt23 (a2 i) (a3 i)).val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) = a3 := by
            funext i; exact Fin.ext (crt23_mod3 (a2 i) (a3 i))
          rw [ha2_eq, ha3_eq]
          exact ⟨h2 _ (List.mem_map.mpr ⟨c, hc, rfl⟩), h3 _ (List.mem_map.mpr ⟨c, hc, rfl⟩)⟩

/-- **Complete `LIN_6` Tractability vs. All-Prime-Field `PC_{𝔽_p}` Separation
(`lin6_crt_poly_vs_pc_separation`):**
combines `lin6_8Struct_isCore`, `lin6_8Struct_poly_class` (Maltsev + `Siggers4` + `2`-edge),
`lin6LinearSolve_spec` (sound & complete deterministic CRT Gaussian elimination), and
`lin6_defeats_every_prime_field_pc` (`Ω(n)` `Res`, `SA`, `NS_{𝔽_p}`, and `PC_{𝔽_p}` lower bounds
for **every** prime `p` simultaneously). -/
theorem lin6_crt_poly_vs_pc_separation :
    IsCore lin6_8Struct ∧
    HasMaltsevPoly lin6_8Struct ∧
    HasSiggers4Poly lin6_8Struct ∧
    HasKEdgePoly lin6_8Struct 2 ∧
    (∀ {n : Nat} (I : CSPInstance lin6_8Template n),
      match lin6LinearSolve I with
      | none => PNP.CSPProofComplexityCore.CSPUnsat I
      | some φ => I.eval φ = true) ∧
    (∃ C : Nat, 1 ≤ C ∧ ∀ (p : Nat), Nat.Prime p → ∀ (n : Nat), C ≤ n →
      ∃ A : RelStruct (relTemplateSig lin6_8Template),
        CSPUnsat A lin6_8Struct ∧
        ¬ HasNarrowRes (cspCNF A lin6_8Struct) (n / C) ∧
        (∀ π : SAProof (cspCNF A lin6_8Struct), n / C < π.degree) ∧
        (∀ π : AlgNSRefutation (ZMod p) (cspPolySys (ZMod p) A lin6_8Struct), n / C < π.deg) ∧
        (∀ π : PCProof (ZMod p) (cspPolySys (ZMod p) A lin6_8Struct), n / C < π.deg)) :=
  ⟨lin6_8Struct_isCore, lin6_8Struct_poly_class.1, lin6_8Struct_poly_class.2.1,
   lin6_8Struct_poly_class.2.2.1, fun I => lin6LinearSolve_spec I,
   lin6_defeats_every_prime_field_pc⟩

/-! ## Section 4: Zhuk (2020) / Bulatov (2017) Core Algebraic CSP Dichotomy Interface -/

/-- Constructive Zhuk–Bulatov core dichotomy witness for a finite relational template `B`:
either `B` admits a core-safe idempotent `4`-ary Siggers polymorphism (`.siggersTractable`),
or `B` is a non-Siggers core whose constant expansion `pp`-interprets `3-SAT`, forcing
all-field `Ω(n)` lower bounds across Resolution, `SA`, `NS_F`, and `PC_F`
(`.noSiggersAllFieldHard`). -/
inductive ZhukBulatovDichotomyWitness {σ : RelSig} (B : RelStruct σ) : Prop where
  | siggersTractable (hsig : HasSiggers4Poly B) : ZhukBulatovDichotomyWitness B
  | noSiggersAllFieldHard
      (hcore : IsCore B)
      (hnosig : ¬ HasSiggers4Poly B)
      (hpp : Nonempty (PPInterpWitness (addConstants B) threeSatStruct))
      (hlb : AllFieldLinearLB B) : ZhukBulatovDichotomyWitness B

/-- Helper: any core `B` with `HasPPDef B C` or `HasPPInterp (addConstants B) threeSatStruct`
gives `.noSiggersAllFieldHard`. -/
theorem zhukBulatov_hard_of_ppInterp_addConst {σ : RelSig} {B : RelStruct σ}
    (hcore : IsCore B) (hI : PPInterpWitness (addConstants B) threeSatStruct) :
    ZhukBulatovDichotomyWitness B := by
  have hnosig : ¬ HasSiggers4Poly B := fun hsig =>
    (siggers4_blocks_ppInterp_addConst_core hsig).2.2.1 ⟨hI⟩
  exact .noSiggersAllFieldHard hcore hnosig ⟨hI⟩ (allField_lb_of_ppInterp_addConst_core hcore hI)

private def ppDef_addConstants_self {σ : RelSig} (B : RelStruct σ) :
    PPDefWitness (addConstants B) B where
  domEq := rfl
  defs := fun r =>
    { numExist := 0
      atoms := [.rel ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩ fun i =>
        ⟨i.val, by
          have har : (addConstantsSig σ B.dom).arity
              ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩ = σ.arity r := by
            simp [addConstantsSig, r.isLt]
          exact Nat.lt_of_lt_of_le (har ▸ i.isLt) (Nat.le_add_right _ _)⟩] }
  spec := fun r x => by
    dsimp only [PPFormula.eval]
    constructor
    · intro hr
      refine ⟨Fin.elim0, fun a ha => ?_⟩
      rcases List.mem_singleton.mp ha with rfl
      dsimp only [PPAtom.eval, addConstants]
      simp only [r.isLt, ↓reduceDIte]
      refine Eq.mp (congrArg (· = true) ?_) hr
      change B.rel r x = B.rel r _
      refine congrArg (B.rel r) (funext fun i => ?_)
      dsimp only [ppJoin]
      split_ifs with h
      · exact congrArg x (Fin.ext rfl)
      · exact absurd i.isLt h
    · rintro ⟨y, hy⟩
      have ha := hy _ List.mem_cons_self
      dsimp only [PPAtom.eval, addConstants] at ha
      simp only [r.isLt, ↓reduceDIte] at ha
      refine Eq.mp (congrArg (· = true) ?_) ha
      change B.rel r _ = B.rel r x
      refine congrArg (B.rel r) (funext fun i => ?_)
      dsimp only [ppJoin]
      split_ifs with h
      · simp only [h, ↓reduceDIte]; exact congrArg x (Fin.ext rfl)
      · exact absurd i.isLt h

/-- **Concrete Zhuk (2020) / Bulatov (2017) Core Classification
(`zhukBulatov_core_classification`):**
classifies every canonical template in our hierarchy under `ZhukBulatovDichotomyWitness`:
- Tractable (`HasSiggers4Poly`): `twoSatStruct` (Majority), `horn3Struct` (Semilattice),
  `lin2_8Struct`, `lin3_8Struct`, and `lin6_8Struct` (Maltsev + `2`-edge).
- Hard (`¬ HasSiggers4Poly` + `AllFieldLinearLB`): `threeSatStruct`, `oneInThreeStruct`,
  `nae3SatStruct`, and `kColorStruct k hk` (`3 ≤ k`, specializing to `threeColorStruct`). -/
theorem zhukBulatov_core_classification :
    ZhukBulatovDichotomyWitness twoSatStruct ∧
    ZhukBulatovDichotomyWitness horn3Struct ∧
    ZhukBulatovDichotomyWitness lin2_8Struct ∧
    ZhukBulatovDichotomyWitness lin3_8Struct ∧
    ZhukBulatovDichotomyWitness lin6_8Struct ∧
    ZhukBulatovDichotomyWitness threeSatStruct ∧
    ZhukBulatovDichotomyWitness oneInThreeStruct ∧
    ZhukBulatovDichotomyWitness nae3SatStruct ∧
    (∀ k : Nat, (hk : 3 ≤ k) → ZhukBulatovDichotomyWitness (kColorStruct k hk)) ∧
    ZhukBulatovDichotomyWitness threeColorStruct := by
  have h3sat_const : PPInterpWitness (addConstants threeSatStruct) threeSatStruct :=
    ppDef_to_ppInterp (ppDef_addConstants_self threeSatStruct)
  have h1in3_const : PPInterpWitness (addConstants oneInThreeStruct) threeSatStruct :=
    ppInterp_trans (ppDef_to_ppInterp (ppDef_addConstants_self oneInThreeStruct))
      (ppDef_to_ppInterp threeSat_ppDef_oneInThree)
  have hnae_const : PPInterpWitness (addConstants nae3SatStruct) threeSatStruct :=
    ppDef_to_ppInterp threeSat_ppDef_addConst_nae3Sat
  refine ⟨.siggersTractable twoSatStruct_hasSiggers4,
    .siggersTractable horn3Struct_hasSiggers4,
    .siggersTractable lin2_8Struct_hasSiggers4,
    .siggersTractable lin3_8Struct_hasSiggers4,
    .siggersTractable lin6_8Struct_poly_class.2.1,
    zhukBulatov_hard_of_ppInterp_addConst threeSatStruct_isCore h3sat_const,
    zhukBulatov_hard_of_ppInterp_addConst oneInThreeStruct_isCore h1in3_const,
    zhukBulatov_hard_of_ppInterp_addConst nae3SatStruct_isCore hnae_const,
    fun k hk => zhukBulatov_hard_of_ppInterp_addConst (kColorStruct_isCore k hk)
      (threeSat_ppInterp_addConst_kColor k hk),
    zhukBulatov_hard_of_ppInterp_addConst (kColorStruct_isCore 3 (le_refl 3))
      (threeSat_ppInterp_addConst_kColor 3 (le_refl 3))⟩

end PNP.ZhukBulatovCSPDichotomyReduction

