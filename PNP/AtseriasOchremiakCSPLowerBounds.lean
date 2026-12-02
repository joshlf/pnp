/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AtseriasOchremiakProofSimulations
import PNP.BoundedWidthCSPResolutionAndSA
import PNP.MaltsevLinearCSPSeparations

/-!
# Atserias–Ochremiak Algebraic CSP Lower Bounds & Polymorphism Trichotomy

This module applies the universal-algebraic proof-complexity reduction engine of
`PNP.AtseriasOchremiakCSPReductionCore` and `PNP.AtseriasOchremiakProofSimulations` (Albert
Atserias and Joanna Ochremiak, *ACM Trans. Comput. Logic* **20**(1), Article 1, pp. 1–46, 2019,
`doi:10.1145/3265985`) to derive unconditional linear width and degree lower bounds across
`Resolution`, `Sherali–Adams` (`SA`), `Nullstellensatz` (`NS_F`), and `Polynomial Calculus`
(`PC_F`) for classic `NP`-complete CSP templates purely via algebraic reductions:

1. **Constant-Addition Elimination on Cores (`Section 1`):**
   - Proves that every endomorphism of a finite core `B` is an automorphism (`core_endomorphism_inv`).
   - Constructs the constant-elimination expansion `elimConstantsExpand B A` adjoining a palette copy
     of `B` and quotienting constant-constrained vertices onto palette elements, proving exact
     equisatisfiability (`elimConstantsExpand_sat_iff`) and bounded-width / bounded-degree /
     bounded-rank simulations across all four proof systems (`elimConstants_preserves_resWidth`,
     `elimConstants_preserves_polyRed`, `elimConstants_preserves_saRank`).
2. **Canonical Relational CSP Templates, Cores, & Polymorphism Classifications (`Section 2`):**
   - Bridges `RelTemplate` / `CSPInstance` from `PNP.CSPProofComplexityCore` into `RelStruct` via
     `relTemplateToStruct` and `cspInstToStruct`.
   - Defines `twoSatStruct`, `horn3Struct`, `lin2Struct`, `lin3Struct`, `lin2_8Struct`,
     `lin3_8Struct`, `oneInThreeStruct`, `nae3SatStruct`, `threeSatStruct`, and `kColorStruct k hk`
     (`threeColorStruct`), establishing core status and majority / semilattice / Maltsev
     polymorphism classifications.
3. **Explicit `pp`-Definitions & `pp`-Interpretations (`Section 3`):**
   - Constructs explicit `PPDefWitness` / `PPInterpWitness` reductions:
     `lin2_8Struct ≤_pp threeSatStruct`, `lin3_8Struct ≤_ppInterp threeSatStruct` (dimension-`3`
     one-hot encoding), `threeSatStruct ≤_pp oneInThreeStruct` (without constants),
     `threeSatStruct ≤_pp addConstants nae3SatStruct`, and
     `threeSatStruct ≤_ppInterp addConstants (kColorStruct k hk)` for every `k ≥ 3`.
4. **Unconditional All-Field `Ω(n)` Lower Bounds (`Section 4`):**
   - Bridges `cspToCNF` and `cspCNF`/`cspPolySys` on `expanderMod2CSP n` and `expanderMod3CSP n`,
     transferring linear `Res` width, `SA` rank, `NS_F` degree, and `PC_F` degree lower bounds
     purely algebraically to `3-SAT`, `1-in-3-SAT`, `NAE-3-SAT`, and `k-Coloring` (`k ≥ 3`,
     specializing to `3-Coloring`) over **every** field `F` (splitting `(2 : F) ≠ 0` vs.
     `(2 : F) = 0 → (3 : F) ≠ 0`).
5. **Polymorphism-vs.-Proof-System Trichotomy (`Section 5`):**
   - Contrasts majority/semilattice templates (`2-SAT`, `Horn-3-SAT`: `O(1)` `Res` width & `SA` rank)
     vs. Maltsev linear templates (`LIN_2`, `LIN_3`: `Ω(n)` `Res`/`SA`/`PC_F` for `char F ≠ p`,
     `O(1)` `PC_{𝔽_p}`) vs. non-Taylor templates (`3-SAT`, `1-in-3-SAT`, `NAE-3-SAT`, `3-COL`:
     `Ω(n)` across `Res`, `SA`, `NS_F`, and `PC_F` over every field `F`).

## References

- Albert Atserias and Joanna Ochremiak (2019), *Proof complexity meets algebra*, ACM Trans.
  Comput. Logic 20(1), Article 1, pp. 1–46, `doi:10.1145/3265985` (*LICS 2017*).
- Dima Grigoriev (1998), *Tseitin's tautologies and lower bounds for Nullstellensatz proofs*,
  FOCS 1998, 648–652; Sam Buss, Dima Grigoriev, Russell Impagliazzo, and Toniann Pitassi (2001),
  *Linear gaps between degrees for the polynomial calculus modulo distinct primes*, JCSS 62(2).
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace PNP.AtseriasOchremiakCSPLowerBounds

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.ExistentialPebbleConsistencyCore
open PNP.BerkholzResolutionWidthHardness (homVar homCNF)
open PNP.GalesiThapenPebbleGameCore (HasNarrowRes)
open PNP.AtseriasDalmauWidthDuality
open PNP.SheraliAdamsCore hiding litPoly clausePoly
open PNP.AlgebraicProofCore
  (polyDeg polyDeg_X_le polyDeg_neg polyDeg_sum_le polyDeg_bind₁_le
   litPoly clausePoly boolAssign eval_litPoly eval_clausePoly polyDeg_litPoly_le
   polyDeg_clausePoly_le eval_boolAxiom AlgNSRefutation PCProof)
open PNP.CSPProofComplexityCore
  (RelSymbol RelTemplate CSPConstraint CSPInstance finTupleCons allFinTuples mem_allFinTuples
   cspToCNF encodeCSPAssign decodeCSPAssign cspToCNF_sat_iff_cspSat
   twoSatTemplate horn3Template linTemplate linRel linRel_mem_linTemplate finSumNat
   oneInThreeTemplate oneInThreeRel threeSatTemplate fin2Zero fin2One fin2Min fin2Maj
   twoSatTemplate_has_majority horn3Template_has_semilattice linTemplate_has_maltsev
   linTemplate_no_majority linTemplate_no_semilattice
   oneInThreeTemplate_no_semilattice oneInThreeTemplate_no_majority oneInThreeTemplate_no_maltsev
   threeSatTemplate_no_semilattice threeSatTemplate_no_majority threeSatTemplate_no_maltsev)
open PNP.BoundedWidthCSPResolutionAndSA
  (twoSat_csp_width3_poly_dagRes_and_sa horn3_csp_unit_prop_poly_dagRes)
open PNP.MaltsevLinearCSPSeparationsCore
  (expanderMod2CSP expanderMod3CSP expanderMod2CSP_unsat expanderMod3CSP_unsat)
open PNP.MaltsevLinearCSPLowerBounds
  (expanderMod2CSP_pc_pcr_deg_lb expanderMod3CSP_pc_pcr_deg_lb lin2_lin3_exp_dagRes_sa_sos_pc_lb)
open PNP.MaltsevLinearCSPSeparations (lin_p_poly_pc_over_fp)
open PNP.AtseriasOchremiakCSPReductionCore
open PNP.AtseriasOchremiakProofSimulations

/-! ## Section 1: Constant-Addition Elimination on Cores (`Res`, `NS`, `PC`, `SA`) -/

/-- `k`-fold composition of an endomorphism `e : Hom B B`. -/
def Hom.iterate {σ : RelSig} {B : RelStruct σ} (e : Hom B B) : Nat → Hom B B
  | 0 => Hom.id B
  | k + 1 => e.comp (Hom.iterate e k)

/-- Every endomorphism of a finite core `B` is an automorphism: it admits a two-sided inverse
homomorphism `g : Hom B B` (obtained as a positive power of `e` via finite permutation order). -/
theorem core_endomorphism_inv {σ : RelSig} {B : RelStruct σ} (hcore : IsCore B) (e : Hom B B) :
    ∃ g : Hom B B, (∀ b : Fin B.dom, g.toFun (e.toFun b) = b) ∧
      (∀ b : Fin B.dom, e.toFun (g.toFun b) = b) := by
  let π : Equiv.Perm (Fin B.dom) := Equiv.ofBijective e.toFun (hcore e)
  have hpow : ∀ k : Nat, ∀ b : Fin B.dom, (Hom.iterate e k).toFun b = (π ^ k) b := by
    intro k; induction k with
    | zero => intro b; rfl
    | succ k ih =>
        intro b
        change e.toFun ((Hom.iterate e k).toFun b) = (π ^ (k + 1)) b
        rw [ih, pow_succ', Equiv.Perm.mul_apply]; rfl
  let m := orderOf π
  have hm : 0 < m := orderOf_pos π
  refine ⟨Hom.iterate e (m - 1), fun b => ?_, fun b => ?_⟩
  · have h1 := hpow (m - 1) (e.toFun b)
    change (Hom.iterate e (m - 1)).toFun (π b) = b
    rw [hpow (m - 1) (π b), ← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hm]
    simp [m, pow_orderOf_eq_one]
  · change π ((Hom.iterate e (m - 1)).toFun b) = b
    rw [hpow (m - 1) b, ← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hm]
    simp [m, pow_orderOf_eq_one]

/-- Helper embedding of an original vertex `v : Fin A.dom` into `Fin (A.dom + B.dom)`. -/
def ecOrig {σ : RelSig} (B : RelStruct σ) (A : RelStruct (addConstantsSig σ B.dom))
    (v : Fin A.dom) : Fin (A.dom + B.dom) :=
  ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right _ _)⟩

/-- Helper embedding of a palette element `b : Fin B.dom` into `Fin (A.dom + B.dom)`. -/
def ecPal {σ : RelSig} (B : RelStruct σ) (A : RelStruct (addConstantsSig σ B.dom))
    (b : Fin B.dom) : Fin (A.dom + B.dom) :=
  ⟨A.dom + b.val, Nat.add_lt_add_left b.isLt A.dom⟩

/-- Constant relation symbol `c_a` in `addConstantsSig σ d` for `a : Fin d`. -/
def constRelSym (σ : RelSig) {d : Nat} (a : Fin d) : Fin (addConstantsSig σ d).numRel :=
  ⟨σ.numRel + a.val, Nat.add_lt_add_left a.isLt σ.numRel⟩

/-- Original relation symbol `r` lifted into `addConstantsSig σ d`. -/
def liftRelSym (σ : RelSig) (d : Nat) (r : Fin σ.numRel) : Fin (addConstantsSig σ d).numRel :=
  ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩

/-- Helper: `addConstants B` interprets `constRelSym σ a` as the singleton `{a}`. -/
theorem addConstants_rel_const {σ : RelSig} (B : RelStruct σ) (a b : Fin B.dom) :
    (addConstants B).rel (constRelSym σ a) (fun _ => b) = decide (b = a) := by
  dsimp only [addConstants, constRelSym]
  have hnot : ¬ (σ.numRel + a.val < σ.numRel) := by omega
  simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]

/-- Helper: `addConstants B` interprets `liftRelSym σ B.dom r` identically to `B.rel r`. -/
theorem addConstants_rel_lift {σ : RelSig} (B : RelStruct σ) (r : Fin σ.numRel)
    (t : Fin ((addConstantsSig σ B.dom).arity (liftRelSym σ B.dom r)) → Fin B.dom) :
    (addConstants B).rel (liftRelSym σ B.dom r) t =
      B.rel r (fun i => t (Fin.cast (by simp [addConstantsSig, liftRelSym, r.isLt]) i)) := by
  dsimp only [addConstants, liftRelSym]
  simp only [r.isLt, ↓reduceDIte, Fin.eta]

/-- Direct constant-identification edge between `ecOrig v` and `ecPal a` whenever `A` asserts
constant `c_a` on vertex `v`. -/
def ecEqEdge {σ : RelSig} (B : RelStruct σ) (A : RelStruct (addConstantsSig σ B.dom))
    (u w : Fin (A.dom + B.dom)) : Prop :=
  ∃ (v : Fin A.dom) (a : Fin B.dom),
    A.rel (constRelSym σ a) (fun _ => v) = true ∧ u = ecOrig B A v ∧ w = ecPal B A a

/-- Symmetric-transitive equivalence closure of `ecEqEdge B A`. -/
def ecEqv {σ : RelSig} (B : RelStruct σ) (A : RelStruct (addConstantsSig σ B.dom)) :
    Fin (A.dom + B.dom) → Fin (A.dom + B.dom) → Prop :=
  Relation.ReflTransGen fun u w => ecEqEdge B A u w ∨ ecEqEdge B A w u

/-- Canonical representative of each `ecEqv B A` equivalence class (minimum vertex index). -/
noncomputable def ecRep {σ : RelSig} (B : RelStruct σ) (A : RelStruct (addConstantsSig σ B.dom))
    (u : Fin (A.dom + B.dom)) : Fin (A.dom + B.dom) := by
  classical
  exact ((List.finRange (A.dom + B.dom)).filter fun w => decide (ecEqv B A u w)).headD u

/-- Symmetry of `ecEqv B A`. -/
theorem ecEqv_symm {σ : RelSig} (B : RelStruct σ) (A : RelStruct (addConstantsSig σ B.dom))
    {u w : Fin (A.dom + B.dom)} (h : ecEqv B A u w) : ecEqv B A w u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head hstep.symm ih

/-- Every vertex is `ecEqv`-equivalent to its canonical representative `ecRep B A u`. -/
theorem ecEqv_ecRep {σ : RelSig} (B : RelStruct σ) (A : RelStruct (addConstantsSig σ B.dom))
    (u : Fin (A.dom + B.dom)) : ecEqv B A u (ecRep B A u) := by
  classical
  dsimp only [ecRep]
  cases h : ((List.finRange (A.dom + B.dom)).filter fun w => decide (ecEqv B A u w)) with
  | nil => exact Relation.ReflTransGen.refl
  | cons w rest =>
      have hw : w ∈ (List.finRange (A.dom + B.dom)).filter fun w => decide (ecEqv B A u w) := by
        rw [h]; exact List.mem_cons_self
      exact of_decide_eq_true (List.mem_filter.mp hw).2

/-- `ecEqv`-equivalent vertices have identical canonical representatives. -/
theorem ecRep_eq_of_ecEqv {σ : RelSig} (B : RelStruct σ) (A : RelStruct (addConstantsSig σ B.dom))
    {u w : Fin (A.dom + B.dom)} (h : ecEqv B A u w) : ecRep B A u = ecRep B A w := by
  classical
  dsimp only [ecRep]
  have hfl : ((List.finRange (A.dom + B.dom)).filter fun z => decide (ecEqv B A u z)) =
      ((List.finRange (A.dom + B.dom)).filter fun z => decide (ecEqv B A w z)) := by
    refine List.filter_congr fun z _ => ?_
    simp only [decide_eq_decide]
    exact ⟨fun huz => (ecEqv_symm B A h).trans huz, fun hwz => h.trans hwz⟩
  have hne : ((List.finRange (A.dom + B.dom)).filter fun z => decide (ecEqv B A u z)) ≠ [] := by
    intro hemp
    have hu : u ∈ (List.finRange (A.dom + B.dom)).filter fun z => decide (ecEqv B A u z) :=
      List.mem_filter.mpr ⟨List.mem_finRange u, decide_eq_true Relation.ReflTransGen.refl⟩
    rw [hemp] at hu; cases hu
  rw [hfl] at hne ⊢
  cases hf : ((List.finRange (A.dom + B.dom)).filter fun z => decide (ecEqv B A w z)) with
  | nil => exact absurd hf hne
  | cons _ _ => rfl

/-- Idempotence of `ecRep`. -/
theorem ecRep_idemp {σ : RelSig} (B : RelStruct σ) (A : RelStruct (addConstantsSig σ B.dom))
    (u : Fin (A.dom + B.dom)) : ecRep B A (ecRep B A u) = ecRep B A u :=
  (ecRep_eq_of_ecEqv B A (ecEqv_ecRep B A u)).symm

/-- **Constant-Elimination Expansion (`elimConstantsExpand B A`):** given an instance `A` over
`addConstantsSig σ B.dom`, adjoins a palette copy of `B` on vertices `A.dom .. A.dom + B.dom - 1`
and quotients every constant-constrained vertex `ecOrig v` with `ecPal a` via `ecRep`. -/
noncomputable def elimConstantsExpand {σ : RelSig}
    (B : RelStruct σ) (A : RelStruct (addConstantsSig σ B.dom)) : RelStruct σ where
  dom := A.dom + B.dom
  dom_pos := Nat.lt_of_lt_of_le B.dom_pos (Nat.le_add_left _ _)
  rel := fun r t => by
    classical
    exact decide ((∃ b : Fin (σ.arity r) → Fin B.dom, B.rel r b = true ∧
        t = fun i => ecRep B A (ecPal B A (b i))) ∨
      (∃ tA : Fin ((addConstantsSig σ B.dom).arity (liftRelSym σ B.dom r)) → Fin A.dom,
        A.rel (liftRelSym σ B.dom r) tA = true ∧
        t = fun i => ecRep B A (ecOrig B A (tA (Fin.cast (by simp [addConstantsSig, liftRelSym, r.isLt]) i)))))

/-- Characterization of `(elimConstantsExpand B A).rel r t = true`. -/
theorem elimConstantsExpand_rel_iff {σ : RelSig}
    (B : RelStruct σ) (A : RelStruct (addConstantsSig σ B.dom))
    (r : Fin σ.numRel) (t : Fin (σ.arity r) → Fin (A.dom + B.dom)) :
    (elimConstantsExpand B A).rel r t = true ↔
      (∃ b : Fin (σ.arity r) → Fin B.dom, B.rel r b = true ∧
          t = fun i => ecRep B A (ecPal B A (b i))) ∨
        (∃ tA : Fin ((addConstantsSig σ B.dom).arity (liftRelSym σ B.dom r)) → Fin A.dom,
          A.rel (liftRelSym σ B.dom r) tA = true ∧
          t = fun i => ecRep B A (ecOrig B A
            (tA (Fin.cast (by simp [addConstantsSig, liftRelSym, r.isLt]) i)))) := by
  simp only [elimConstantsExpand, decide_eq_true_eq]

/-- **Exact Equisatisfiability of Constant Elimination on Cores (`elimConstantsExpand_sat_iff`):**
whenever `B` is a finite core (`IsCore B`), `elimConstantsExpand B A` maps homomorphically to `B`
if and only if `A` maps homomorphically to `addConstants B`. -/
theorem elimConstantsExpand_sat_iff {σ : RelSig}
    {B : RelStruct σ} (A : RelStruct (addConstantsSig σ B.dom)) (hcore : IsCore B) :
    CSPSat (elimConstantsExpand B A) B ↔ CSPSat A (addConstants B) := by
  constructor
  · rintro ⟨H⟩
    let e : Hom B B :=
      { toFun := fun b => H.toFun (ecRep B A (ecPal B A b))
        map_rel := fun r b hBr =>
          H.map_rel r (fun i => ecRep B A (ecPal B A (b i)))
            ((elimConstantsExpand_rel_iff B A r _).mpr (Or.inl ⟨b, hBr, rfl⟩)) }
    obtain ⟨g, hge, _⟩ := core_endomorphism_inv hcore e
    refine ⟨{ toFun := fun v => g.toFun (H.toFun (ecRep B A (ecOrig B A v))), map_rel := ?_ }⟩
    intro r t hAr
    by_cases hr : r.val < σ.numRel
    · let r₀ : Fin σ.numRel := ⟨r.val, hr⟩
      have hreq : r = liftRelSym σ B.dom r₀ := Fin.ext rfl
      revert t hAr; rw [hreq]; intro t hAr
      rw [addConstants_rel_lift]
      exact g.map_rel r₀ _ (H.map_rel r₀ _
        ((elimConstantsExpand_rel_iff B A r₀ _).mpr (Or.inr ⟨t, hAr, rfl⟩)))
    · let a : Fin B.dom := ⟨r.val - σ.numRel, by have := r.isLt; dsimp only [addConstantsSig] at this; omega⟩
      have hreq : r = constRelSym σ a := Fin.ext (by dsimp only [constRelSym, a]; omega)
      revert t hAr; rw [hreq]; intro t hAr
      have har1 : (addConstantsSig σ B.dom).arity (constRelSym σ a) = 1 := by
        dsimp only [addConstantsSig, constRelSym]
        have : ¬ (σ.numRel + a.val < σ.numRel) := by omega
        simp [this]
      let v : Fin A.dom := t (Fin.cast har1.symm ⟨0, Nat.zero_lt_one⟩)
      have hteq : t = fun _ => v := funext fun i => by
        congr 1; apply Fin.ext; have hi := i.isLt; omega
      rw [hteq] at hAr ⊢
      rw [addConstants_rel_const, decide_eq_true_eq]
      have hedge : ecEqv B A (ecOrig B A v) (ecPal B A a) :=
        Relation.ReflTransGen.single (Or.inl ⟨v, a, hAr, rfl, rfl⟩)
      dsimp only
      rw [ecRep_eq_of_ecEqv B A hedge]
      exact hge a
  · rintro ⟨h⟩
    let val : Fin (A.dom + B.dom) → Fin B.dom := fun w =>
      if hw : w.val < A.dom then h.toFun ⟨w.val, hw⟩ else ⟨w.val - A.dom, by omega⟩
    have hval_orig : ∀ v, val (ecOrig B A v) = h.toFun v := fun v => by
      dsimp only [val, ecOrig]; simp only [v.isLt, ↓reduceDIte, Fin.eta]; rfl
    have hval_pal : ∀ b, val (ecPal B A b) = b := fun b => by
      dsimp only [val, ecPal]
      have hnot : ¬ (A.dom + b.val < A.dom) := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
    have hval_eqv : ∀ {u w}, ecEqv B A u w → val u = val w := by
      intro u w heqv; induction heqv with
      | refl => rfl
      | tail _ hstep ih =>
          rw [ih]
          rcases hstep with ⟨v, a, hAv, rfl, rfl⟩ | ⟨v, a, hAv, rfl, rfl⟩
          · rw [hval_orig, hval_pal]
            have h1 := h.map_rel (constRelSym σ a) (fun _ => v) hAv
            dsimp only [addConstants, constRelSym] at h1
            have hnot : ¬ (σ.numRel + a.val < σ.numRel) := by omega
            simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, decide_eq_true_eq] at h1
            exact h1
          · rw [hval_orig, hval_pal]
            have h1 := h.map_rel (constRelSym σ a) (fun _ => v) hAv
            dsimp only [addConstants, constRelSym] at h1
            have hnot : ¬ (σ.numRel + a.val < σ.numRel) := by omega
            simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, decide_eq_true_eq] at h1
            exact h1.symm
    refine ⟨{ toFun := fun w => val (ecRep B A w), map_rel := ?_ }⟩
    intro r t hEt
    rcases (elimConstantsExpand_rel_iff B A r t).mp hEt with ⟨b, hBr, rfl⟩ | ⟨tA, hAt, rfl⟩
    · have heq : (fun i => val (ecRep B A (ecRep B A (ecPal B A (b i))))) = b := funext fun i => by
        rw [ecRep_idemp, ← hval_eqv (ecEqv_ecRep B A _), hval_pal]
      rw [heq]; exact hBr
    · have h1 : B.rel r (fun i : Fin (σ.arity r) =>
          h.toFun (tA (Fin.cast (by simp [addConstantsSig, liftRelSym, r.isLt]) i))) = true :=
        (addConstants_rel_lift B r (fun i => (h.toFun (tA i) : Fin B.dom))).symm.trans
          (h.map_rel (liftRelSym σ B.dom r) tA hAt)
      have heq : (fun i : Fin (σ.arity r) => val (ecRep B A (ecRep B A (ecOrig B A
          (tA (Fin.cast (by simp [addConstantsSig, liftRelSym, r.isLt]) i)))))) =
          fun i : Fin (σ.arity r) =>
            h.toFun (tA (Fin.cast (by simp [addConstantsSig, liftRelSym, r.isLt]) i)) := funext fun i => by
        rw [ecRep_idemp, ← hval_eqv (ecEqv_ecRep B A _), hval_orig]
      rw [heq]; exact h1

/-- Degree-`≤ 1` indicator substitution realizing `elimConstantsExpand B A` over
`cspPolySys R A (addConstants B)`. -/
noncomputable def ecTheta0 (R : Type) [CommRing R] {σ : RelSig}
    (B : RelStruct σ) (A : RelStruct (addConstantsSig σ B.dom))
    (w : Fin (A.dom + B.dom)) (b : Fin B.dom) :
    MvPolynomial (Fin (A.dom * (addConstants B).dom)) R :=
  if hw : w.val < A.dom then MvPolynomial.X (cspVar A (addConstants B) ⟨w.val, hw⟩ b)
  else if ⟨w.val - A.dom, by omega⟩ = b then 1 else 0

private theorem polyDeg_ecTheta0_le (R : Type) [CommRing R] {σ : RelSig}
    (B : RelStruct σ) (A : RelStruct (addConstantsSig σ B.dom))
    (w : Fin (A.dom + B.dom)) (b : Fin B.dom) : polyDeg (ecTheta0 R B A w b) ≤ 1 := by
  dsimp only [ecTheta0]
  split_ifs
  · exact polyDeg_X_le _
  · simp [polyDeg]
  · simp [polyDeg]

/-- Validity of the constant-elimination substitution `ecTheta0` at degree `max 2 (σ.maxArity + 2)`. -/
theorem ecTheta_ns_valid (R : Type) [CommRing R] {σ : RelSig}
    (B : RelStruct σ) (A : RelStruct (addConstantsSig σ B.dom)) :
    let E := elimConstantsExpand B A
    let D := max 2 (σ.maxArity + 2)
    let θ : Fin (E.dom * B.dom) → MvPolynomial (Fin (A.dom * (addConstants B).dom)) R := fun u =>
      ecTheta0 R B A (ecRep B A (cspVarVert E B u)) (cspVarVal E B u)
    (∀ u, polyDeg (θ u) ≤ 1) ∧
    (∀ p ∈ cspPolySys R E B, NSDerivesAtDeg R (cspPolySys R A (addConstants B)) D (MvPolynomial.bind₁ θ p)) ∧
    (∀ u, NSDerivesAtDeg R (cspPolySys R A (addConstants B)) D (θ u ^ 2 - θ u)) := by
  intro E D θ
  have heqv_ns : ∀ {u w : Fin (A.dom + B.dom)} (b : Fin B.dom),
      ecEqv B A u w → NSDerivesAtDeg R (cspPolySys R A (addConstants B)) 1
        (ecTheta0 R B A u b - ecTheta0 R B A w b) := by
    have hedge : ∀ {u w : Fin (A.dom + B.dom)} (b : Fin B.dom),
        ecEqEdge B A u w → NSDerivesAtDeg R (cspPolySys R A (addConstants B)) 1
          (ecTheta0 R B A u b - ecTheta0 R B A w b) := by
      rintro u w b ⟨v, a, hAv, rfl, rfl⟩
      have h1 : ecTheta0 R B A (ecOrig B A v) b = MvPolynomial.X (cspVar A (addConstants B) v b) := by
        dsimp only [ecTheta0, ecOrig]; simp only [v.isLt, ↓reduceDIte, Fin.eta]
      have h2 : ecTheta0 R B A (ecPal B A a) b = if a = b then 1 else 0 := by
        dsimp only [ecTheta0, ecPal]
        have hnot : ¬ (A.dom + a.val < A.dom) := by omega
        simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
      rw [h1, h2]
      have hforb : ∀ c : Fin B.dom, c ≠ a →
          NSDerivesAtDeg R (cspPolySys R A (addConstants B)) 1
            (MvPolynomial.X (cspVar A (addConstants B) v c)) := fun c hne => by
        have hrel_f : (addConstants B).rel (constRelSym σ a) (fun _ => c) = false := by
          rw [addConstants_rel_const]; exact decide_eq_false hne
        have hmem := relForbidPoly_mem_cspPolySys R A (addConstants B) (constRelSym σ a)
          (fun _ => v) (fun _ => c) hAv hrel_f
        have hpoly : relForbidPoly R A (addConstants B) (constRelSym σ a) (fun _ => v) (fun _ => c) =
            MvPolynomial.X (cspVar A (addConstants B) v c) := by
          dsimp only [relForbidPoly]
          have har1 : (addConstantsSig σ B.dom).arity (constRelSym σ a) = 1 := by
            dsimp only [addConstantsSig, constRelSym]
            have : ¬ (σ.numRel + a.val < σ.numRel) := by omega
            simp [this]
          rw [Fin.prod_univ_def]
          have hfin : (List.finRange ((addConstantsSig σ B.dom).arity (constRelSym σ a))).length = 1 := by
            rw [List.length_finRange, har1]
          cases hls : List.finRange ((addConstantsSig σ B.dom).arity (constRelSym σ a)) with
          | nil => rw [hls] at hfin; cases hfin
          | cons i rest =>
              rw [hls] at hfin; cases rest with
              | nil => simp
              | cons _ _ => simp at hfin
        rw [← hpoly]
        exact nsDerives_axiom_mem hmem (by rw [hpoly]; exact polyDeg_X_le _)
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]
        let a' : Fin (addConstants B).dom := a
        have hdom := nsDerives_axiom_mem (domainPoly_mem_cspPolySys R A (addConstants B) v)
          (polyDeg_domainPoly_le R A (addConstants B) v)
        have hrest : NSDerivesAtDeg R (cspPolySys R A (addConstants B)) 1
            (∑ c ∈ (Finset.univ : Finset (Fin (addConstants B).dom)).erase a',
              MvPolynomial.X (cspVar A (addConstants B) v c)) :=
          nsDerives_sum _ _ fun c hc => hforb c (Finset.mem_erase.mp hc).1
        have hcomb := nsDerives_sub hdom hrest
        have heq : MvPolynomial.X (cspVar A (addConstants B) v a') - 1 =
            domainPoly R A (addConstants B) v -
              ∑ c ∈ (Finset.univ : Finset (Fin (addConstants B).dom)).erase a',
                MvPolynomial.X (cspVar A (addConstants B) v c) := by
          dsimp only [domainPoly]
          rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin (addConstants B).dom))
            (fun c => MvPolynomial.X (cspVar A (addConstants B) v c)) (Finset.mem_univ a')]
          ring
        rw [heq]; exact hcomb
      · simp only [hab, ↓reduceIte, sub_zero]; exact hforb b (Ne.symm hab)
    intro u w b heqv; induction heqv with
    | refl => rw [sub_self]; exact nsDerives_zero _ _
    | @tail y z _ hstep ih =>
        have hs : NSDerivesAtDeg R (cspPolySys R A (addConstants B)) 1
            (ecTheta0 R B A y b - ecTheta0 R B A z b) :=
          hstep.elim (hedge b) fun h' => by
            have heq : ecTheta0 R B A y b - ecTheta0 R B A z b =
                -(ecTheta0 R B A z b - ecTheta0 R B A y b) := by ring
            rw [heq]; exact nsDerives_neg (hedge b h')
        have heq : ecTheta0 R B A u b - ecTheta0 R B A z b =
            (ecTheta0 R B A u b - ecTheta0 R B A y b) +
            (ecTheta0 R B A y b - ecTheta0 R B A z b) := by ring
        rw [heq]; exact nsDerives_add ih hs
  have hprod_sub : ∀ {k : Nat} (f g : Fin k → MvPolynomial (Fin (A.dom * (addConstants B).dom)) R),
      (∀ i, polyDeg (f i) ≤ 1) → (∀ i, polyDeg (g i) ≤ 1) →
      (∀ i, NSDerivesAtDeg R (cspPolySys R A (addConstants B)) 1 (f i - g i)) →
      NSDerivesAtDeg R (cspPolySys R A (addConstants B)) (k + 1)
        ((∏ i : Fin k, f i) - (∏ i : Fin k, g i)) := by
    intro k f g hf hg hfg
    suffices hgo : ∀ s : Finset (Fin k),
        NSDerivesAtDeg R (cspPolySys R A (addConstants B)) (s.card + 1)
          ((∏ i ∈ s, f i) - (∏ i ∈ s, g i)) by
      simpa using hgo Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simp; exact nsDerives_zero _ _
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        have hdeg_s : ∀ (u : Finset (Fin k))
            (h : Fin k → MvPolynomial (Fin (A.dom * (addConstants B).dom)) R),
            (∀ i, polyDeg (h i) ≤ 1) → polyDeg (∏ i ∈ u, h i) ≤ u.card := by
          intro u h hh; induction u using Finset.induction_on with
          | empty => simp [polyDeg]
          | insert x t hx iht =>
              rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
              have h1 : polyDeg (h x * ∏ i ∈ t, h i) ≤ polyDeg (h x) + polyDeg (∏ i ∈ t, h i) :=
                MvPolynomial.totalDegree_mul _ _
              have hx1 := hh x; omega
        have ht1 := nsDerives_mono
          (le_trans (Nat.add_le_add_right (hdeg_s s f hf) 1) (Nat.le_succ _))
          (nsDerives_mul_poly (∏ i ∈ s, f i) (hfg a))
        have ht2 := nsDerives_mono
          (show polyDeg (g a) + (s.card + 1) ≤ s.card + 1 + 1 by have := hg a; omega)
          (nsDerives_mul_poly (g a) ih)
        have heq : f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i) =
            (∏ i ∈ s, f i) * (f a - g a) + g a * ((∏ i ∈ s, f i) - (∏ i ∈ s, g i)) := by ring
        rw [heq]; exact nsDerives_add ht1 ht2
  refine ⟨fun u => polyDeg_ecTheta0_le R B A _ _, ?_, fun u => ?_⟩
  · intro p hp; dsimp only [cspPolySys] at hp
    rcases List.mem_append.mp hp with h12 | hrel_p
    · rcases List.mem_append.mp h12 with hdom_p | hexcl_p
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hdom_p
        dsimp only [domainPoly]; rw [map_sub, map_sum, map_one]
        simp only [MvPolynomial.bind₁_X_right, θ, cspVarVert_cspVar, cspVarVal_cspVar]
        dsimp only [ecTheta0]
        split_ifs with hu
        · exact nsDerives_axiom_mem (domainPoly_mem_cspPolySys R A (addConstants B) ⟨_, hu⟩)
            (le_trans (polyDeg_domainPoly_le _ _ _ _) (by dsimp only [D]; omega))
        · rw [Finset.sum_eq_single (⟨(ecRep B A u).val - A.dom, by omega⟩ : Fin B.dom)
            (fun _ _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h)]
          simp only [↓reduceIte, sub_self]; exact nsDerives_zero _ _
      · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hexcl_p
        obtain ⟨b₁, _, hb₁⟩ := List.mem_flatMap.mp hu
        obtain ⟨b₂, _, hb₂⟩ := List.mem_filterMap.mp hb₁
        split_ifs at hb₂ with hne; injection hb₂ with hpeq; subst hpeq
        dsimp only [exclPoly]; rw [map_mul, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right]
        simp only [θ, cspVarVert_cspVar, cspVarVal_cspVar]
        dsimp only [ecTheta0]
        by_cases hlt : (ecRep B A u).val < A.dom
        · simp only [hlt, ↓reduceDIte]
          exact nsDerives_axiom_mem (exclPoly_mem_cspPolySys R A (addConstants B) ⟨_, hlt⟩ hne)
            (le_trans (polyDeg_exclPoly_le _ _ _ _ _ _) (Nat.le_max_left _ _))
        · simp only [hlt, ↓reduceDIte]
          split_ifs with h1 h2
          · exact absurd (h1.symm.trans h2) hne
          · rw [mul_zero]; exact nsDerives_zero _ _
          · rw [zero_mul]; exact nsDerives_zero _ _
          · rw [zero_mul]; exact nsDerives_zero _ _
    · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hrel_p
      obtain ⟨tup, htup, hbtup⟩ := List.mem_flatMap.mp hr
      obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp hbtup
      have hEt : E.rel r tup = true := (List.mem_filter.mp htup).2
      have hBa : B.rel r a = false := by
        have h0 := (List.mem_filter.mp ha_m).2; cases h2 : B.rel r a <;> simp [h2] at h0 ⊢
      have har : σ.arity r ≤ σ.maxArity := σ.arity_le_maxArity r
      dsimp only [relForbidPoly]; rw [map_prod]
      simp only [MvPolynomial.bind₁_X_right, θ, cspVarVert_cspVar, cspVarVal_cspVar]
      rcases (elimConstantsExpand_rel_iff B A r tup).mp hEt with ⟨b, hBr, rfl⟩ | ⟨tA, hAt, rfl⟩
      · have htel := hprod_sub
          (fun i => ecTheta0 R B A (ecRep B A (ecRep B A (ecPal B A (b i)))) (a i))
          (fun i => ecTheta0 R B A (ecPal B A (b i)) (a i))
          (fun i => polyDeg_ecTheta0_le R B A _ _) (fun i => polyDeg_ecTheta0_le R B A _ _)
          (fun i => by rw [ecRep_idemp]; exact heqv_ns (a i) (ecEqv_symm B A (ecEqv_ecRep B A _)))
        have hzero : (∏ i : Fin (σ.arity r), ecTheta0 R B A (ecPal B A (b i)) (a i)) = 0 := by
          have hdiff : ∃ i, b i ≠ a i := by
            by_contra hall; push Not at hall
            rw [funext hall, hBa] at hBr; cases hBr
          obtain ⟨i, hi⟩ := hdiff
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          dsimp only [ecTheta0, ecPal]
          have hnot : ¬ (A.dom + (b i).val < A.dom) := by omega
          simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, hi, ↓reduceIte]
        rw [hzero, sub_zero] at htel
        exact nsDerives_mono (show σ.arity r + 1 ≤ D by dsimp only [D]; omega) htel
      · have htel := hprod_sub
          (fun i => ecTheta0 R B A (ecRep B A (ecRep B A (ecOrig B A
            (tA (Fin.cast (by simp [addConstantsSig, liftRelSym, r.isLt]) i))))) (a i))
          (fun i => ecTheta0 R B A (ecOrig B A
            (tA (Fin.cast (by simp [addConstantsSig, liftRelSym, r.isLt]) i))) (a i))
          (fun i => polyDeg_ecTheta0_le R B A _ _) (fun i => polyDeg_ecTheta0_le R B A _ _)
          (fun i => by rw [ecRep_idemp]; exact heqv_ns (a i) (ecEqv_symm B A (ecEqv_ecRep B A _)))
        let a' : Fin ((addConstantsSig σ B.dom).arity (liftRelSym σ B.dom r)) → Fin B.dom :=
          fun j => a (Fin.cast (by simp [addConstantsSig, liftRelSym, r.isLt]) j)
        have hBa' : (addConstants B).rel (liftRelSym σ B.dom r) a' = false := by
          rw [addConstants_rel_lift]; exact hBa
        have hax_rel := nsDerives_axiom_mem (d := D)
          (relForbidPoly_mem_cspPolySys R A (addConstants B) (liftRelSym σ B.dom r) tA a' hAt hBa')
          (le_trans (polyDeg_relForbidPoly_le _ _ _ _ _ _) (by
            have har_eq : (addConstantsSig σ B.dom).arity (liftRelSym σ B.dom r) = σ.arity r := by
              simp [addConstantsSig, liftRelSym, r.isLt]
            dsimp only [D]; omega))
        have hprod_eq : (∏ i : Fin (σ.arity r), ecTheta0 R B A (ecOrig B A
            (tA (Fin.cast (by simp [addConstantsSig, liftRelSym, r.isLt]) i))) (a i)) =
            relForbidPoly R A (addConstants B) (liftRelSym σ B.dom r) tA a' := by
          dsimp only [relForbidPoly, ecTheta0, ecOrig, a']
          refine (Fintype.prod_equiv
            (finCongr (show σ.arity r = (addConstantsSig σ B.dom).arity (liftRelSym σ B.dom r) by
              simp [addConstantsSig, liftRelSym, r.isLt])) _ _ fun i => ?_)
          simp only [Fin.isLt, ↓reduceDIte, Fin.eta, finCongr_apply]
          congr 3
        rw [hprod_eq] at htel
        have hcomb := nsDerives_add (nsDerives_mono (show σ.arity r + 1 ≤ D by dsimp only [D]; omega) htel) hax_rel
        convert hcomb using 1; ring
  · dsimp only [θ, ecTheta0]
    split_ifs
    · exact nsDerives_bool _ _ (Nat.le_max_left _ _)
    · simp only [one_pow, sub_self]; exact nsDerives_zero _ _
    · simp only [zero_pow (by decide : 2 ≠ 0), sub_self]; exact nsDerives_zero _ _

/-- **Constant-Elimination Preservation for `NS_R` & `PC_R` (`elimConstants_preserves_polyRed`):**
for every instance `A` over `addConstants B`, `cspPolySys R (elimConstantsExpand B A) B` reduces
in degree-`1` polynomial substitution with additive overhead `max 2 (σ.maxArity + 2) + 1` to
`cspPolySys R A (addConstants B)`. -/
theorem elimConstants_preserves_polyRed (R : Type) [CommRing R] {σ : RelSig}
    (B : RelStruct σ) (A : RelStruct (addConstantsSig σ B.dom)) :
    PolyRed R 1 (max 2 (σ.maxArity + 2) + 1)
      (cspPolySys R (elimConstantsExpand B A) B) (cspPolySys R A (addConstants B)) :=
  let ⟨hdeg, hax, hbool⟩ := ecTheta_ns_valid R B A
  by simpa only [max_self] using polyRed_of_subst R _ hdeg hax hbool

/-- **Constant-Elimination Preservation for `SA` Rank (`elimConstants_preserves_saRank`):**
lifts every `SAProof` of `cspCNF (elimConstantsExpand B A) B` into `cspCNF A (addConstants B)`
with multiplicative factor `1` and template-only additive overhead. -/
theorem elimConstants_preserves_saRank {σ : RelSig}
    (B : RelStruct σ) (A : RelStruct (addConstantsSig σ B.dom)) :
    let D' := max 2 (σ.maxArity + 2) + max B.dom 2
    SARankRed 1 (1 + max (max D' 1) (max (1 * σ.maxArity + D') D') + D' + D')
      (cspCNF (elimConstantsExpand B A) B) (cspCNF A (addConstants B)) := by
  intro D'
  obtain ⟨_, hax, hbool⟩ := ecTheta_ns_valid Int B A
  let posJ : Fin (elimConstantsExpand B A).dom → Fin B.dom →
      List (JuntaTerm (A.dom * (addConstants B).dom)) := fun u b =>
    let w := ecRep B A u
    if hw : w.val < A.dom then [JuntaTerm.ofLit ⟨cspVar A (addConstants B) ⟨w.val, hw⟩ b, true⟩]
    else if ⟨w.val - A.dom, by omega⟩ = b then [JuntaTerm.one _] else []
  refine csp_saRank_of_ns_juntas (m := 1) (elimConstantsExpand B A) B A (addConstants B) _ posJ
    (fun u b J hJ => ?_) (fun u b α => ?_) hax hbool
  · dsimp only [posJ] at hJ; split_ifs at hJ
    · obtain rfl := List.mem_singleton.mp hJ; simp [JuntaTerm.deg_ofLit]
    · obtain rfl := List.mem_singleton.mp hJ; simp [JuntaTerm.one, JuntaTerm.deg, dedupLits]
    · cases hJ
  · dsimp only [posJ, ecTheta0]; rw [cspVarVert_cspVar, cspVarVal_cspVar]
    split_ifs
    · simp [sumJuntas, MLPoly.eval_add, MLPoly.eval_zero, JuntaTerm.toMLPoly_eval, JuntaTerm.ofLit,
        JuntaTerm.evalBool, Lit.eval, boolAssign]
    · simp [sumJuntas, MLPoly.eval_add, MLPoly.eval_zero, JuntaTerm.toMLPoly_eval, JuntaTerm.one, JuntaTerm.evalBool]
    · simp [sumJuntas]

/-- **Constant-Elimination Preservation for `Res` Width (`elimConstants_preserves_resWidth`):**
lifts narrow Resolution refutations of `cspCNF (elimConstantsExpand B A) B` at width `k` to narrow
Resolution refutations of `cspCNF A (addConstants B)` at width `k + (σ.maxArity + B.dom + 3)`. -/
theorem elimConstants_preserves_resWidth {σ : RelSig}
    (B : RelStruct σ) (A : RelStruct (addConstantsSig σ B.dom)) :
    CNFWidthRed 1 (σ.maxArity + B.dom + 3)
      (cspCNF (elimConstantsExpand B A) B) (cspCNF A (addConstants B)) := by
  let E := elimConstantsExpand B A
  have hdomB : (addConstants B).dom = B.dom := rfl
  refine ⟨fun {k} href => ?_⟩
  rw [Nat.one_mul, HasNarrowRes,
    (atserias_dalmau_width_duality (cspCNF A (addConstants B)) (k + (σ.maxArity + B.dom + 3))).2.1]
  rw [HasNarrowRes, (atserias_dalmau_width_duality (cspCNF E B) k).2.1] at href
  refine ⟨fun H' => href.elim ?_⟩
  let evalW (ρ' : PartialAssign (A.dom * (addConstants B).dom))
      (w : Fin (A.dom + B.dom)) (b : Fin B.dom) : Prop :=
    if hw : w.val < A.dom then ρ' (cspVar A (addConstants B) ⟨w.val, hw⟩ b) = some true
    else ⟨w.val - A.dom, by omega⟩ = b
  have hevalW_uniq : ∀ {ρ' w b₁ b₂}, LocallyConsistent (cspCNF A (addConstants B)) ρ' →
      evalW ρ' w b₁ → evalW ρ' w b₂ → b₁ = b₂ := by
    intro ρ' w b₁ b₂ hloc h1 h2; dsimp only [evalW] at h1 h2
    split_ifs at h1 h2
    · exact locallyConsistent_cspCNF_unique hloc _ h1 h2
    · exact h1.symm.trans h2
  have hevalW_mono : ∀ {ρ₁' ρ₂' w b}, SubAssign ρ₁' ρ₂' → evalW ρ₁' w b → evalW ρ₂' w b := by
    intro ρ₁' ρ₂' w b hsub h; dsimp only [evalW] at h ⊢
    split_ifs at h ⊢; · exact hsub _ _ h
    · exact h
  have hassign_list : ∀ (vs : List (Fin A.dom)) {ρ' : PartialAssign (A.dom * (addConstants B).dom)},
      H'.mem ρ' → assignCard ρ' + vs.length + B.dom ≤ k + (σ.maxArity + B.dom + 3) + 1 →
      ∃ ρ₁' : PartialAssign (A.dom * (addConstants B).dom),
        H'.mem ρ₁' ∧ SubAssign ρ' ρ₁' ∧ assignCard ρ₁' ≤ assignCard ρ' + vs.length ∧
        ∀ v ∈ vs, ∃ b : Fin (addConstants B).dom, ρ₁' (cspVar A (addConstants B) v b) = some true := by
    intro vs; induction vs with
    | nil => intro ρ' hρ' _; exact ⟨ρ', hρ', SubAssign.refl _, by simp, fun _ h => nomatch h⟩
    | cons v rest ih =>
        intro ρ' hρ' hroom
        simp only [List.length_cons] at hroom
        obtain ⟨b, hb, hsub1⟩ := kConsistency_cspCNF_assign_vertex H' hρ' (by omega) v
        have hc1 : assignCard (assignSet ρ' (cspVar A (addConstants B) v b) true) ≤ assignCard ρ' + 1 :=
          assignCard_assignSet_le _ _ _
        obtain ⟨ρ₂', hρ₂', hsub2, hc2, hcov⟩ := ih hb (by omega)
        refine ⟨ρ₂', hρ₂', SubAssign.trans hsub1 hsub2, by simp only [List.length_cons]; omega, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hrest
        · exact ⟨b, hsub2 _ _ (by simp [assignSet])⟩
        · exact hcov u hrest
  have hstep_agree : ∀ {u w : Fin (A.dom + B.dom)}, ecEqv B A u w →
      ∀ {K : Nat} {ρ₀ ρ₁ : PartialAssign (A.dom * (addConstants B).dom)} {b : Fin B.dom},
        K ≤ k + σ.maxArity + 2 → H'.mem ρ₀ → H'.mem ρ₁ → SubAssign ρ₀ ρ₁ →
        assignCard ρ₀ ≤ K → assignCard ρ₁ ≤ K + 1 → evalW ρ₁ u b →
        ∃ ρ₂ : PartialAssign (A.dom * (addConstants B).dom),
          H'.mem ρ₂ ∧ SubAssign ρ₀ ρ₂ ∧ assignCard ρ₂ ≤ K + 1 ∧ evalW ρ₂ w b := by
    have hstep_edge : ∀ {x y : Fin (A.dom + B.dom)}, ecEqEdge B A x y →
        ∀ {K : Nat} {ρ₀ ρ₁ : PartialAssign (A.dom * (addConstants B).dom)} {b : Fin B.dom},
          K ≤ k + σ.maxArity + 2 → H'.mem ρ₀ → H'.mem ρ₁ → SubAssign ρ₀ ρ₁ →
          assignCard ρ₀ ≤ K → assignCard ρ₁ ≤ K + 1 →
          (evalW ρ₁ x b → ∃ ρ₂, H'.mem ρ₂ ∧ SubAssign ρ₀ ρ₂ ∧ assignCard ρ₂ ≤ K + 1 ∧ evalW ρ₂ y b) ∧
          (evalW ρ₁ y b → ∃ ρ₂, H'.mem ρ₂ ∧ SubAssign ρ₀ ρ₂ ∧ assignCard ρ₂ ≤ K + 1 ∧ evalW ρ₂ x b) := by
      rintro x y ⟨v, a, hAv, rfl, rfl⟩ K ρ₀ ρ₁ b hKbound hρ₀ hρ₁ hsub₀₁ hK hcard₁
      obtain ⟨a₀, ha₀, hsub_a⟩ := kConsistency_cspCNF_assign_vertex H' hρ₁ (by omega) v
      have hloc_a := H'.locally_consistent ha₀
      have ha₀_eq : a₀ = (a : Fin (addConstants B).dom) := by
        by_contra hne
        have hrf : (addConstants B).rel (constRelSym σ a) (fun _ => a₀) = false := by
          dsimp only [addConstants, constRelSym]
          have hnot : ¬ (σ.numRel + a.val < σ.numRel) := by omega
          simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, decide_eq_false_iff_not]
          intro heq; exact hne (Fin.ext (by simpa using congrArg Fin.val heq))
        have hlc := (locallyConsistent_iff _ _).mp hloc_a
          (relForbidClause A (addConstants B) (constRelSym σ a) (fun _ => v) (fun _ => a₀))
          (relForbidClause_mem_cspCNF A (addConstants B) (constRelSym σ a) (fun _ => v) (fun _ => a₀) hAv hrf)
        have hf : (relForbidClause A (addConstants B) (constRelSym σ a) (fun _ => v) (fun _ => a₀)).falsifiedBy
            (assignSet ρ₁ (cspVar A (addConstants B) v a₀) true) = true := by
          rw [Clause.falsifiedBy_iff]; intro l hl
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl; simp [assignSet]
        rw [hf] at hlc; cases hlc
      rw [ha₀_eq] at ha₀ hsub_a hloc_a
      have hsub_0a : SubAssign ρ₀ (assignSet ρ₁ (cspVar A (addConstants B) v a) true) :=
        SubAssign.trans hsub₀₁ hsub_a
      have hv_orig : evalW (assignSet ρ₁ (cspVar A (addConstants B) v a) true) (ecOrig B A v) a := by
        dsimp only [evalW, ecOrig]; simp only [v.isLt, ↓reduceDIte, Fin.eta, assignSet, ↓reduceIte]
      have hv_pal : evalW ρ₀ (ecPal B A a) a := by
        dsimp only [evalW, ecPal]
        have hnot : ¬ (A.dom + a.val < A.dom) := by omega
        simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
      constructor
      · intro hbx
        have hba : b = a := hevalW_uniq hloc_a (hevalW_mono hsub_a hbx) hv_orig
        subst b; exact ⟨ρ₀, hρ₀, SubAssign.refl _, by omega, hv_pal⟩
      · intro hby
        have hba : b = a := hevalW_uniq (H'.locally_consistent hρ₁) hby (hevalW_mono hsub₀₁ hv_pal)
        subst b
        let ρ₂ := assignSet ρ₀ (cspVar A (addConstants B) v a) true
        have hsub_2 : SubAssign ρ₂ (assignSet ρ₁ (cspVar A (addConstants B) v a) true) := fun u val hu => by
          dsimp only [ρ₂, assignSet] at hu ⊢
          split_ifs at hu ⊢ with h1
          · exact hu
          · have h2 := hsub_0a u val hu; simp [assignSet, h1] at h2; exact h2
        have hsub_02 : SubAssign ρ₀ ρ₂ := fun u val hu => by
          dsimp only [ρ₂, assignSet]; split_ifs with h1
          · subst h1; have h := hsub_0a _ val hu; simp [assignSet] at h; exact congrArg some h.symm
          · exact hu
        exact ⟨ρ₂, H'.downward_closed ha₀ hsub_2, hsub_02,
          le_trans (assignCard_assignSet_le _ _ _) (by omega),
          by dsimp only [evalW, ecOrig, ρ₂]; simp only [v.isLt, ↓reduceDIte, Fin.eta, assignSet, ↓reduceIte]⟩
    intro u w heqv; induction heqv with
    | refl => intro K ρ₀ ρ₁ b _ _ hρ₁ hsub₀₁ _ hcard₁ hbx; exact ⟨ρ₁, hρ₁, hsub₀₁, hcard₁, hbx⟩
    | tail _ hstep ih =>
        intro K ρ₀ ρ₁ b hKb hρ₀ hρ₁ hsub₀₁ hK hcard₁ hbx
        obtain ⟨ρm, hρm, hsubm, hcardm, hbm⟩ := ih hKb hρ₀ hρ₁ hsub₀₁ hK hcard₁ hbx
        exact hstep.elim (fun he => (hstep_edge he hKb hρ₀ hρm hsubm hK hcardm).1 hbm)
          (fun he => (hstep_edge he hKb hρ₀ hρm hsubm hK hcardm).2 hbm)
  refine
    { mem := fun ρ =>
        assignCard ρ ≤ k + 1 ∧ ∃ ρ' : PartialAssign (A.dom * (addConstants B).dom),
          H'.mem ρ' ∧ assignCard ρ' ≤ assignCard ρ ∧
          ∀ (u : Fin E.dom) (b : Fin B.dom) (val : Bool), ρ (cspVar E B u b) = some val →
            ∃ b₀ : Fin B.dom, evalW ρ' (ecRep B A u) b₀ ∧ val = decide (b₀ = b)
      witness := emptyAssign (E.dom * B.dom)
      witness_mem := ⟨by simp [assignCard_emptyAssign], emptyAssign _,
        H'.downward_closed H'.witness_mem (emptyAssign_subAssign _), by simp [assignCard_emptyAssign],
        fun _ _ _ h => by cases h⟩
      card_le := fun h => h.1
      locally_consistent := fun {ρ} ⟨hcard, ρ', hρ', hleρ', hcov⟩ => by
        rw [locallyConsistent_iff]; intro c hc
        by_contra hnotf
        have hf : c.falsifiedBy ρ = true := by cases h : c.falsifiedBy ρ <;> simp [h] at hnotf ⊢
        have hfals := (Clause.falsifiedBy_iff ρ c).mp hf
        dsimp only [cspCNF] at hc
        rcases List.mem_append.mp hc with h12 | hrel_c
        · rcases List.mem_append.mp h12 with hdom_c | huniq_c
          · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hdom_c
            have hall : ∀ b : Fin B.dom, ρ (cspVar E B u b) = some false := fun b =>
              hfals ⟨cspVar E B u b, true⟩ (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩)
            obtain ⟨b₀, hb₀, _⟩ := hcov u ⟨0, B.dom_pos⟩ false (hall ⟨0, B.dom_pos⟩)
            obtain ⟨b₁, hb₁, heq1⟩ := hcov u b₀ false (hall b₀)
            rw [hevalW_uniq (H'.locally_consistent hρ') hb₀ hb₁] at heq1; simp at heq1
          · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp huniq_c
            obtain ⟨b₁, _, hb₁⟩ := List.mem_flatMap.mp hu
            obtain ⟨b₂, _, hb₂⟩ := List.mem_filterMap.mp hb₁
            split_ifs at hb₂ with hlt; injection hb₂ with hceq; subst hceq
            obtain ⟨c₁, hc₁, heq1⟩ := hcov u b₁ true (hfals ⟨cspVar E B u b₁, false⟩ (by simp [uniqClause]))
            obtain ⟨c₂, hc₂, heq2⟩ := hcov u b₂ true (hfals ⟨cspVar E B u b₂, false⟩ (by simp [uniqClause]))
            have heqc := hevalW_uniq (H'.locally_consistent hρ') hc₁ hc₂
            exact Nat.ne_of_lt hlt (congrArg Fin.val
              ((of_decide_eq_true heq1.symm).symm.trans (heqc.trans (of_decide_eq_true heq2.symm))))
        · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hrel_c
          obtain ⟨tup, htup, hbtup⟩ := List.mem_flatMap.mp hr
          obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp hbtup
          have hEt : E.rel r tup = true := (List.mem_filter.mp htup).2
          have hBa : B.rel r a = false := by
            have h0 := (List.mem_filter.mp ha_m).2; cases h2 : B.rel r a <;> simp [h2] at h0 ⊢
          have hρ_a : ∀ i, evalW ρ' (ecRep B A (tup i)) (a i) := fun i => by
            obtain ⟨b₀, hb₀, heq⟩ := hcov (tup i) (a i) true
              (hfals ⟨cspVar E B (tup i) (a i), false⟩ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
            rw [← of_decide_eq_true heq.symm]; exact hb₀
          rcases (elimConstantsExpand_rel_iff B A r tup).mp hEt with ⟨b, hBr, rfl⟩ | ⟨tA, hAt, rfl⟩
          · have hba : b = a := funext fun i => by
              have hi := hρ_a i; rw [ecRep_idemp] at hi
              obtain ⟨ρ₂, hρ₂, _, _, hpal⟩ := hstep_agree (ecEqv_symm B A (ecEqv_ecRep B A _))
                (by omega) hρ' hρ' (SubAssign.refl _) (le_refl _) (by omega) hi
              dsimp only [evalW, ecPal] at hpal
              have hnot : ¬ (A.dom + (b i).val < A.dom) := by omega
              simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta] at hpal; exact hpal
            rw [hba, hBa] at hBr; cases hBr
          · let r' := liftRelSym σ B.dom r
            let a' : Fin ((addConstantsSig σ B.dom).arity r') → Fin (addConstants B).dom :=
              fun j => a (Fin.cast (by simp [addConstantsSig, r', liftRelSym, r.isLt]) j)
            have har_eq : (addConstantsSig σ B.dom).arity r' = σ.arity r := by
              simp [addConstantsSig, r', liftRelSym, r.isLt]
            have hBa' : (addConstants B).rel r' a' = false := by
              dsimp only [addConstants, r', liftRelSym, a']
              simp only [r.isLt, ↓reduceDIte, Fin.eta]
              convert hBa using 2; funext i; congr 1
            let vs := (List.finRange ((addConstantsSig σ B.dom).arity r')).map tA
            have hvslen : vs.length ≤ σ.maxArity := by
              dsimp only [vs]; rw [List.length_map, List.length_finRange, har_eq]; exact σ.arity_le_maxArity r
            obtain ⟨ρ_g, hρ_g, hsub_g, hcard_g, hcov_g⟩ := hassign_list vs hρ' (by omega)
            have hρg_a' : ∀ j, ρ_g (cspVar A (addConstants B) (tA j) (a' j)) = some true := fun j => by
              obtain ⟨b₀, hb₀⟩ := hcov_g (tA j) (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
              let i : Fin (σ.arity r) := Fin.cast har_eq j
              have hi := hρ_a i; rw [ecRep_idemp] at hi
              obtain ⟨ρ₂, hρ₂, hsub₂, _, horig⟩ := hstep_agree (ecEqv_symm B A (ecEqv_ecRep B A _))
                (K := k + σ.maxArity + 1) (by omega) hρ_g hρ_g (SubAssign.refl _) (by omega) (by omega)
                (hevalW_mono hsub_g hi)
              dsimp only [evalW, ecOrig] at horig
              simp only [Fin.isLt, ↓reduceDIte, Fin.eta] at horig
              have hj_eq : tA (Fin.cast (by simp [addConstantsSig, liftRelSym, r.isLt]) i) = tA j := by
                congr 1
              rw [hj_eq] at horig
              have heqb := locallyConsistent_cspCNF_unique (H'.locally_consistent hρ₂) (tA j)
                (hsub₂ _ _ hb₀) horig
              rw [heqb] at hb₀; exact hb₀
            have hlc := (locallyConsistent_iff _ _).mp (H'.locally_consistent hρ_g)
              (relForbidClause A (addConstants B) r' tA a')
              (relForbidClause_mem_cspCNF A (addConstants B) r' tA a' hAt hBa')
            have hf2 : (relForbidClause A (addConstants B) r' tA a').falsifiedBy ρ_g = true := by
              rw [Clause.falsifiedBy_iff]; intro l hl
              obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl; simp [hρg_a' j]
            rw [hf2] at hlc; cases hlc
      downward_closed := fun {ρ₁ ρ₂} ⟨hcard₂, ρ', hρ', _, hcov₂⟩ hsub => by
        have hcard₁ := le_trans (assignCard_mono_of_subAssign hsub) hcard₂
        let vs : List (Fin A.dom) := (assignDom ρ₁).filterMap fun u =>
          let w := ecRep B A (cspVarVert E B u)
          if hw : w.val < A.dom then some ⟨w.val, hw⟩ else none
        let ρ'_res : PartialAssign (A.dom * (addConstants B).dom) := fun z =>
          if cspVarVert A (addConstants B) z ∈ vs ∧ ρ' z = some true then some true else none
        have hsub_ρ' : SubAssign ρ'_res ρ' := fun z val hz => by
          dsimp only [ρ'_res] at hz; split_ifs at hz with hc; injection hz with h; subst h; exact hc.2
        have hvs_len : vs.length ≤ assignCard ρ₁ := by
          dsimp only [vs, assignCard]; exact List.length_filterMap_le _ _
        have hcard_res : assignCard ρ'_res ≤ assignCard ρ₁ := by
          have hinj : ∀ z₁ z₂, z₁ ∈ assignDom ρ'_res → z₂ ∈ assignDom ρ'_res →
              cspVarVert A (addConstants B) z₁ = cspVarVert A (addConstants B) z₂ → z₁ = z₂ := by
            intro z₁ z₂ hz₁ hz₂ hveq
            have h1 := (mem_assignDom_iff ρ'_res z₁).mp hz₁
            have h2 := (mem_assignDom_iff ρ'_res z₂).mp hz₂
            dsimp only [ρ'_res] at h1 h2
            split_ifs at h1 with hc1 <;> [split_ifs at h2 with hc2; simp at h1]
            · have hve := locallyConsistent_cspCNF_unique (H'.locally_consistent hρ')
                (cspVarVert A (addConstants B) z₁) (by rw [cspVar_vert_val]; exact hc1.2)
                (by rw [hveq, cspVar_vert_val]; exact hc2.2)
              rw [← cspVar_vert_val A (addConstants B) z₁, ← cspVar_vert_val A (addConstants B) z₂, hveq, hve]
            · simp at h2
          have hlen := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset
            ((assignDom ρ'_res).map (cspVarVert A (addConstants B))) vs
            ((List.nodup_map_iff_inj_on (assignDom_nodup ρ'_res)).mpr fun _ h1 _ h2 => hinj _ _ h1 h2)
            fun v hv => by
              obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
              have h1 := (mem_assignDom_iff ρ'_res z).mp hz; dsimp only [ρ'_res] at h1
              split_ifs at h1 with hc; · exact hc.1
              · simp at h1
          dsimp only [assignCard] at hlen ⊢; rw [List.length_map] at hlen; exact le_trans hlen hvs_len
        refine ⟨hcard₁, ρ'_res, H'.downward_closed hρ' hsub_ρ', hcard_res, fun u b val hval => ?_⟩
        obtain ⟨b₀, hb₀, heq⟩ := hcov₂ u b val (hsub _ _ hval)
        refine ⟨b₀, ?_, heq⟩
        dsimp only [evalW] at hb₀ ⊢
        by_cases hw : (ecRep B A u).val < A.dom
        · simp only [hw, ↓reduceDIte] at hb₀ ⊢
          have hv_mem : (⟨(ecRep B A u).val, hw⟩ : Fin A.dom) ∈ vs :=
            List.mem_filterMap.mpr ⟨cspVar E B u b, (mem_assignDom_iff ρ₁ _).mpr (by rw [hval]; simp),
              by simp only [cspVarVert_cspVar, hw, ↓reduceDIte]⟩
          dsimp only [ρ'_res]
          let b₀' : Fin (addConstants B).dom := b₀
          have hvc : cspVarVert A (addConstants B)
              (cspVar A (addConstants B) ⟨(ecRep B A u).val, hw⟩ b₀') ∈ vs := by
            rw [cspVarVert_cspVar]; exact hv_mem
          simp [hvc, hb₀, b₀']
        · simp only [hw, ↓reduceDIte] at hb₀ ⊢; exact hb₀
      forth := fun {ρ} var ⟨hcard, ρ', hρ', hleρ', hcov⟩ hcap => by
        let u := cspVarVert E B var; let b := cspVarVal E B var
        cases hnone : ρ var with
        | some val => exact ⟨val, by rw [assignSet_eq_self_of_some hnone]; exact ⟨hcard, ρ', hρ', hleρ', hcov⟩⟩
        | none =>
          by_cases hw : (ecRep B A u).val < A.dom
          · let v : Fin A.dom := ⟨(ecRep B A u).val, hw⟩
            obtain ⟨b₀_raw, hb₀, hsub_b⟩ := kConsistency_cspCNF_assign_vertex H' hρ' (by omega) v
            let b₀ : Fin B.dom := b₀_raw
            refine ⟨decide (b₀ = b), ?_, assignSet ρ' (cspVar A (addConstants B) v b₀_raw) true, hb₀, ?_, ?_⟩
            · have := assignCard_assignSet_le ρ var (decide (b₀ = b)); omega
            · have := assignCard_assignSet_le ρ' (cspVar A (addConstants B) v b₀_raw) true
              have := assignCard_assignSet_of_none hnone (decide (b₀ = b)); omega
            · intro u₀ b₁ val₁ hval₁
              by_cases heq_var : cspVar E B u₀ b₁ = var
              · rw [heq_var] at hval₁; simp only [assignSet, ↓reduceIte] at hval₁
                injection hval₁ with hveq; subst hveq
                have hu0 : u₀ = u := by simpa [u] using congrArg (cspVarVert E B) heq_var
                have hb1 : b₁ = b := by simpa [b] using congrArg (cspVarVal E B) heq_var
                subst hu0; subst hb1
                exact ⟨b₀, by
                  dsimp only [evalW]; simp only [hw, ↓reduceDIte]
                  change assignSet ρ' (cspVar A (addConstants B) v b₀_raw) true
                    (cspVar A (addConstants B) v b₀_raw) = some true
                  simp [assignSet], rfl⟩
              · simp only [assignSet, heq_var, ↓reduceIte] at hval₁
                obtain ⟨c₀, hc₀, hce⟩ := hcov u₀ b₁ val₁ hval₁
                exact ⟨c₀, hevalW_mono hsub_b hc₀, hce⟩
          · let b₀ : Fin B.dom := ⟨(ecRep B A u).val - A.dom, by omega⟩
            refine ⟨decide (b₀ = b), ?_, ρ', hρ', ?_, ?_⟩
            · have := assignCard_assignSet_le ρ var (decide (b₀ = b)); omega
            · have := assignCard_assignSet_of_none hnone (decide (b₀ = b)); omega
            · intro u₀ b₁ val₁ hval₁
              by_cases heq_var : cspVar E B u₀ b₁ = var
              · rw [heq_var] at hval₁; simp only [assignSet, ↓reduceIte] at hval₁
                injection hval₁ with hveq; subst hveq
                have hu0 : u₀ = u := by simpa [u] using congrArg (cspVarVert E B) heq_var
                have hb1 : b₁ = b := by simpa [b] using congrArg (cspVarVal E B) heq_var
                subst hu0; subst hb1
                exact ⟨b₀, by dsimp only [evalW]; simp only [hw, ↓reduceDIte, b₀], rfl⟩
              · simp only [assignSet, heq_var, ↓reduceIte] at hval₁
                exact hcov u₀ b₁ val₁ hval₁ }

/-- **Constant-Elimination Preservation for `NS_R` Degree (`elimConstants_preserves_nsDeg`):**
lifts degree-`d` `NS_R` refutations across `elimConstantsExpand B A`. -/
theorem elimConstants_preserves_nsDeg (R : Type) [CommRing R] {σ : RelSig}
    (B : RelStruct σ) (A : RelStruct (addConstantsSig σ B.dom)) {d : Nat}
    (h : ∃ π : AlgNSRefutation R (cspPolySys R (elimConstantsExpand B A) B), π.deg ≤ d) :
    ∃ π' : AlgNSRefutation R (cspPolySys R A (addConstants B)),
      π'.deg ≤ d + (max 2 (σ.maxArity + 2) + 1) := by
  simpa [Nat.one_mul] using (elimConstants_preserves_polyRed R B A).liftNS h

/-- **Constant-Elimination Preservation for `PC_R` Degree (`elimConstants_preserves_pcDeg`):**
lifts degree-`d` `PC_R` refutations across `elimConstantsExpand B A`. -/
theorem elimConstants_preserves_pcDeg (R : Type) [CommRing R] {σ : RelSig}
    (B : RelStruct σ) (A : RelStruct (addConstantsSig σ B.dom)) {d : Nat}
    (h : ∃ π : PCProof R (cspPolySys R (elimConstantsExpand B A) B), π.deg ≤ d) :
    ∃ π' : PCProof R (cspPolySys R A (addConstants B)),
      π'.deg ≤ d + (max 2 (σ.maxArity + 2) + 1) := by
  simpa [Nat.one_mul] using (elimConstants_preserves_polyRed R B A).liftPC h

/-! ## Section 2: Canonical Relational CSP Templates, Cores, & Polymorphisms -/

/-- Signature extracted from a finite `RelTemplate d`. -/
def relTemplateSig {d : Nat} (Γ : RelTemplate d) : RelSig where
  numRel := Γ.rels.length
  arity := fun r => (Γ.rels.get r).arity

/-- Maximum arity of `relTemplateSig Γ` is bounded by `Γ.maxArity`. -/
theorem relTemplateSig_maxArity_le {d : Nat} (Γ : RelTemplate d) :
    (relTemplateSig Γ).maxArity ≤ Γ.maxArity := by
  dsimp only [RelSig.maxArity]
  have hgo : ∀ (rs : List (Fin (relTemplateSig Γ).numRel)) (acc : Nat),
      acc ≤ Γ.maxArity → (rs.foldl (fun m r => max m ((relTemplateSig Γ).arity r)) acc) ≤ Γ.maxArity := by
    intro rs; induction rs with
    | nil => intro acc h; exact h
    | cons r rest ih =>
        intro acc h
        exact ih _ (Nat.max_le.mpr ⟨h, Γ.arity_le_maxArity (List.get_mem Γ.rels r)⟩)
  exact hgo _ 0 (Nat.zero_le _)

/-- Relational structure `relTemplateToStruct hd Γ` corresponding to `Γ : RelTemplate d`. -/
abbrev relTemplateToStruct {d : Nat} (hd : 0 < d) (Γ : RelTemplate d) :
    RelStruct (relTemplateSig Γ) where
  dom := d
  dom_pos := hd
  rel := fun r t => (Γ.rels.get r).holds t

/-- Relational instance structure `cspInstToStruct hn I` corresponding to `I : CSPInstance Γ n`. -/
noncomputable abbrev cspInstToStruct {d n : Nat} {Γ : RelTemplate d} (hn : 0 < n)
    (I : CSPInstance Γ n) : RelStruct (relTemplateSig Γ) where
  dom := n
  dom_pos := hn
  rel := fun r t => by
    classical
    exact decide (∃ c ∈ I.constraints, ∃ h : c.rel = Γ.rels.get r,
      t = fun i => c.scope (Fin.cast (congrArg RelSymbol.arity h.symm) i))

/-- Characterization of `(cspInstToStruct hn I).rel r t = true`. -/
theorem cspInstToStruct_rel_iff {d n : Nat} {Γ : RelTemplate d} (hn : 0 < n)
    (I : CSPInstance Γ n) (r : Fin (relTemplateSig Γ).numRel)
    (t : Fin ((relTemplateSig Γ).arity r) → Fin n) :
    (cspInstToStruct hn I).rel r t = true ↔
      ∃ c ∈ I.constraints, ∃ h : c.rel = Γ.rels.get r,
        t = fun i => c.scope (Fin.cast (congrArg RelSymbol.arity h.symm) i) := by
  simp only [decide_eq_true_eq]

/-- Exact equisatisfiability between `CSPSat (cspInstToStruct hn I) (relTemplateToStruct hd Γ)`
and `PNP.CSPProofComplexityCore.CSPSat I`. -/
theorem cspInstToStruct_sat_iff {d n : Nat} {Γ : RelTemplate d}
    (hd : 0 < d) (hn : 0 < n) (I : CSPInstance Γ n) :
    CSPSat (cspInstToStruct hn I) (relTemplateToStruct hd Γ) ↔
      PNP.CSPProofComplexityCore.CSPSat I := by
  constructor
  · rintro ⟨h⟩
    refine ⟨h.toFun, (CSPInstance.eval_eq_true_iff I h.toFun).mpr fun c hc => ?_⟩
    obtain ⟨r, hr⟩ := List.mem_iff_get.mp c.rel_mem
    have hrel := h.map_rel r (fun i => c.scope (Fin.cast (congrArg RelSymbol.arity hr) i))
      ((cspInstToStruct_rel_iff hn I r _).mpr ⟨c, hc, hr.symm, rfl⟩)
    rcases c with ⟨rel, rel_mem, scope⟩
    dsimp only [CSPConstraint.satisfiedBy, relTemplateToStruct] at hr hrel ⊢
    subst hr
    exact hrel
  · rintro ⟨φ, hφ⟩
    have hall := (CSPInstance.eval_eq_true_iff I φ).mp hφ
    refine ⟨{ toFun := φ, map_rel := fun r t ht => ?_ }⟩
    obtain ⟨c, hc, hr, rfl⟩ := (cspInstToStruct_rel_iff hn I r t).mp ht
    have hsat := hall c hc
    rcases c with ⟨rel, rel_mem, scope⟩
    dsimp only [CSPConstraint.satisfiedBy, relTemplateToStruct] at hr hsat ⊢
    subst hr
    exact hsat

/-- Equivalence between `IsPolymorphism` on `relTemplateToStruct hd Γ` and
`PNP.CSPProofComplexityCore.IsPolymorphism Γ`. -/
theorem isPolymorphism_relTemplateToStruct_iff {d k : Nat} (hd : 0 < d) (Γ : RelTemplate d)
    (f : (Fin k → Fin d) → Fin d) :
    IsPolymorphism (relTemplateToStruct hd Γ) k f ↔
      PNP.CSPProofComplexityCore.IsPolymorphism Γ f := by
  constructor
  · intro hf R hR M hM
    obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hR
    exact hf r M hM
  · intro hf r ts hts
    exact hf (Γ.rels.get r) (List.get_mem Γ.rels r) ts hts

/-- Bridge: `HasMajorityPoly (relTemplateToStruct hd Γ) ↔ HasMajority Γ`. -/
theorem hasMajorityPoly_relTemplateToStruct_iff {d : Nat} (hd : 0 < d) (Γ : RelTemplate d) :
    HasMajorityPoly (relTemplateToStruct hd Γ) ↔ PNP.CSPProofComplexityCore.HasMajority Γ := by
  constructor
  · rintro ⟨f, hf, hmaj⟩
    exact ⟨f, fun x y => ⟨(hmaj x y).2.2, (hmaj x y).2.1, (hmaj x y).1⟩,
      (isPolymorphism_relTemplateToStruct_iff hd Γ f).mp hf⟩
  · rintro ⟨f, hmaj, hf⟩
    exact ⟨f, (isPolymorphism_relTemplateToStruct_iff hd Γ f).mpr hf,
      fun x y => ⟨(hmaj x y).2.2, (hmaj x y).2.1, (hmaj x y).1⟩⟩

/-- Bridge: `HasSemilatticePoly (relTemplateToStruct hd Γ) ↔ HasSemilattice Γ`. -/
theorem hasSemilatticePoly_relTemplateToStruct_iff {d : Nat} (hd : 0 < d) (Γ : RelTemplate d) :
    HasSemilatticePoly (relTemplateToStruct hd Γ) ↔ PNP.CSPProofComplexityCore.HasSemilattice Γ := by
  constructor
  · rintro ⟨op, hf, hidem, hcomm, hassoc⟩
    exact ⟨op, ⟨hassoc, hcomm, hidem⟩,
      (isPolymorphism_relTemplateToStruct_iff hd Γ _).mp hf⟩
  · rintro ⟨op, ⟨hassoc, hcomm, hidem⟩, hf⟩
    exact ⟨op, (isPolymorphism_relTemplateToStruct_iff hd Γ _).mpr hf, hidem, hcomm, hassoc⟩

/-- Bridge: `HasMaltsevPoly (relTemplateToStruct hd Γ) ↔ HasMaltsev Γ`. -/
theorem hasMaltsevPoly_relTemplateToStruct_iff {d : Nat} (hd : 0 < d) (Γ : RelTemplate d) :
    HasMaltsevPoly (relTemplateToStruct hd Γ) ↔ PNP.CSPProofComplexityCore.HasMaltsev Γ := by
  constructor
  · rintro ⟨f, hf, hm⟩
    refine ⟨fun x y z => f (fun i => match i.val with | 0 => x | 1 => y | _ => z),
      fun x y => ⟨?_, ?_⟩, ?_⟩
    · have h0 : (fun i : Fin 3 => match i.val with | 0 => x | 1 => y | _ => y) =
          (fun i : Fin 3 => if i.val = 0 then x else y) := funext fun i => by fin_cases i <;> rfl
      exact (congrArg f h0).trans (hm x y).1
    · have h2 : (fun i : Fin 3 => match i.val with | 0 => x | 1 => x | _ => y) =
          (fun i : Fin 3 => if i.val = 2 then y else x) := funext fun i => by fin_cases i <;> rfl
      exact (congrArg f h2).trans (hm x y).2
    · have hfeq : (fun t : Fin 3 → Fin d =>
          f (fun i => match i.val with | 0 => t 0 | 1 => t 1 | _ => t 2)) = f :=
        funext fun t => congrArg f (funext fun i => by fin_cases i <;> rfl)
      rw [hfeq]; exact (isPolymorphism_relTemplateToStruct_iff hd Γ f).mp hf
  · rintro ⟨m, hm, hf⟩
    refine ⟨fun t => m (t 0) (t 1) (t 2),
      (isPolymorphism_relTemplateToStruct_iff hd Γ _).mpr hf, fun x y => ⟨?_, ?_⟩⟩
    · exact (hm x y).1
    · exact (hm x y).2

/-- Relational structure for `2-SAT` (`twoSatTemplate`). -/
abbrev twoSatStruct : RelStruct (relTemplateSig twoSatTemplate) :=
  relTemplateToStruct (by decide) twoSatTemplate

/-- Relational structure for `Horn-3-SAT` (`horn3Template`). -/
abbrev horn3Struct : RelStruct (relTemplateSig horn3Template) :=
  relTemplateToStruct (by decide) horn3Template

/-- Relational structure for `8-LIN_2` (`linTemplate 2 8`, matching `expanderMod2CSP`). -/
abbrev lin2_8Struct : RelStruct (relTemplateSig (linTemplate 2 8)) :=
  relTemplateToStruct (by decide) (linTemplate 2 8)

/-- Relational structure for `8-LIN_3` (`linTemplate 3 8`, matching `expanderMod3CSP`). -/
abbrev lin3_8Struct : RelStruct (relTemplateSig (linTemplate 3 8)) :=
  relTemplateToStruct (by decide) (linTemplate 3 8)

/-- Signature of `3-LIN(2)`: two ternary parity relations (`rhs = 0, 1`). -/
abbrev lin2Sig : RelSig := ⟨2, fun _ => 3⟩

/-- Relational structure for `3-LIN(2)`: `x + y + z ≡ rhs (mod 2)`. -/
abbrev lin2Struct : RelStruct lin2Sig where
  dom := 2
  dom_pos := by decide
  rel := fun r t => decide (((t 0).val + (t 1).val + (t 2).val) % 2 = r.val)

/-- Signature of `3-LIN(3)`: three ternary sum-mod-3 relations (`rhs = 0, 1, 2`). -/
abbrev lin3Sig : RelSig := ⟨3, fun _ => 3⟩

/-- Relational structure for `3-LIN(3)`: `x + y + z ≡ rhs (mod 3)`. -/
abbrev lin3Struct : RelStruct lin3Sig where
  dom := 3
  dom_pos := by decide
  rel := fun r t => decide (((t 0).val + (t 1).val + (t 2).val) % 3 = r.val)

/-- Relational structure for `1-in-3 SAT` (`oneInThreeTemplate`). -/
abbrev oneInThreeStruct : RelStruct (relTemplateSig oneInThreeTemplate) :=
  relTemplateToStruct (by decide) oneInThreeTemplate

/-- Relational structure for `3-SAT` (`threeSatTemplate`). -/
abbrev threeSatStruct : RelStruct (relTemplateSig threeSatTemplate) :=
  relTemplateToStruct (by decide) threeSatTemplate

/-- Signature of `NAE-3-SAT`: one ternary relation. -/
abbrev nae3SatSig : RelSig := ⟨1, fun _ => 3⟩

/-- Relational structure for `NAE-3-SAT`: `¬(x = y ∧ y = z)` over `{0, 1}`. -/
abbrev nae3SatStruct : RelStruct nae3SatSig where
  dom := 2
  dom_pos := by decide
  rel := fun _ t => decide (¬ (t 0 = t 1 ∧ t 1 = t 2))

/-- Signature of `k-Coloring`: one binary disequality relation `≠`. -/
abbrev kColorSig : RelSig := ⟨1, fun _ => 2⟩

/-- Relational structure `K_k` for `k`-Coloring (`k ≥ 3`). -/
abbrev kColorStruct (k : Nat) (hk : 3 ≤ k) : RelStruct kColorSig where
  dom := k
  dom_pos := by omega
  rel := fun _ t => decide (t 0 ≠ t 1)

/-- Relational structure `K_3` for `3-Coloring`. -/
abbrev threeColorStruct : RelStruct kColorSig := kColorStruct 3 (le_refl 3)

/-- `threeSatStruct` is a finite core (`IsCore threeSatStruct`). -/
theorem threeSatStruct_isCore : IsCore threeSatStruct := by
  intro e
  have hinj : Function.Injective e.toFun := by
    intro a b hab
    by_contra hne
    have h01 : e.toFun fin2Zero = e.toFun fin2One := by
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hne | exact hab | exact hab.symm
    have hconst : ∀ x : Fin 2, e.toFun x = e.toFun fin2Zero := fun x => by
      fin_cases x; · rfl
      · exact h01.symm
    generalize hc : e.toFun fin2Zero = c at hconst
    let r : Fin (relTemplateSig threeSatTemplate).numRel :=
      if c.val = 0 then ⟨0, by decide⟩ else ⟨7, by decide⟩
    have hforb : threeSatStruct.rel r (fun _ => c) = false := by
      dsimp only [r]; fin_cases c <;> decide
    have hsat : threeSatStruct.rel r (fun _ => if c.val = 0 then fin2One else fin2Zero) = true := by
      dsimp only [r]; fin_cases c <;> decide
    have hmap := e.map_rel r _ hsat
    have heq : (fun _ : Fin ((relTemplateSig threeSatTemplate).arity r) =>
        e.toFun (if c.val = 0 then fin2One else fin2Zero)) = fun _ => c :=
      funext fun _ => hconst _
    rw [heq, hforb] at hmap; cases hmap
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

/-- `oneInThreeStruct` is a finite core (`IsCore oneInThreeStruct`). -/
theorem oneInThreeStruct_isCore : IsCore oneInThreeStruct := by
  intro e
  have hinj : Function.Injective e.toFun := by
    intro a b hab
    by_contra hne
    have h01 : e.toFun fin2Zero = e.toFun fin2One := by
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hne | exact hab | exact hab.symm
    have hconst : ∀ x : Fin 2, e.toFun x = e.toFun fin2Zero := fun x => by
      fin_cases x; · rfl
      · exact h01.symm
    generalize hc : e.toFun fin2Zero = c at hconst
    let t : Fin ((relTemplateSig oneInThreeTemplate).arity ⟨0, by decide⟩) → Fin 2 :=
      fun i => if i.val = 0 then fin2One else fin2Zero
    have ht : oneInThreeStruct.rel ⟨0, by decide⟩ t = true := by decide
    have hmap := e.map_rel ⟨0, by decide⟩ t ht
    have heq : (fun i => e.toFun (t i)) = fun _ => c := funext fun i => hconst (t i)
    rw [heq] at hmap
    fin_cases c <;> exact absurd hmap (by decide)
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

/-- `nae3SatStruct` is a finite core (`IsCore nae3SatStruct`). -/
theorem nae3SatStruct_isCore : IsCore nae3SatStruct := by
  intro e
  have hinj : Function.Injective e.toFun := by
    intro a b hab
    by_contra hne
    have h01 : e.toFun (fin2Zero : Fin nae3SatStruct.dom) = e.toFun (fin2One : Fin nae3SatStruct.dom) := by
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hne | exact hab | exact hab.symm
    have hconst : ∀ x : Fin 2, e.toFun x = e.toFun fin2Zero := fun x => by
      fin_cases x; · rfl
      · exact h01.symm
    let t : Fin 3 → Fin nae3SatStruct.dom := fun i => if i.val = 0 then fin2One else fin2Zero
    have ht : nae3SatStruct.rel ⟨0, by decide⟩ t = true := by decide
    have hmap := e.map_rel ⟨0, by decide⟩ t ht
    have heq : (fun i => e.toFun (t i)) = fun _ => e.toFun fin2Zero := funext fun i => hconst (t i)
    rw [heq] at hmap
    simp at hmap
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

/-- `kColorStruct k hk` (`K_k`, `k ≥ 3`) is a finite core. -/
theorem kColorStruct_isCore (k : Nat) (hk : 3 ≤ k) : IsCore (kColorStruct k hk) := by
  intro e
  have hinj : Function.Injective e.toFun := by
    intro a b hab
    by_contra hne
    let t : Fin 2 → Fin k := fun i => if i.val = 0 then a else b
    have ht : (kColorStruct k hk).rel ⟨0, by decide⟩ t = true := by
      dsimp only [kColorStruct, t]; exact decide_eq_true hne
    have hmap := e.map_rel ⟨0, by decide⟩ t ht
    dsimp only [kColorStruct, t] at hmap
    exact of_decide_eq_true hmap hab
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

/-- `twoSatStruct` admits a majority polymorphism. -/
theorem twoSatStruct_hasMajority : HasMajorityPoly twoSatStruct :=
  (hasMajorityPoly_relTemplateToStruct_iff _ _).mpr twoSatTemplate_has_majority

/-- `horn3Struct` admits a semilattice polymorphism. -/
theorem horn3Struct_hasSemilattice : HasSemilatticePoly horn3Struct :=
  (hasSemilatticePoly_relTemplateToStruct_iff _ _).mpr horn3Template_has_semilattice

/-- `lin2_8Struct` admits a Maltsev polymorphism, but neither majority nor semilattice. -/
theorem lin2_8Struct_poly_class :
    HasMaltsevPoly lin2_8Struct ∧ ¬ HasMajorityPoly lin2_8Struct ∧ ¬ HasSemilatticePoly lin2_8Struct :=
  ⟨(hasMaltsevPoly_relTemplateToStruct_iff _ _).mpr (linTemplate_has_maltsev (by decide) 8),
   mt (hasMajorityPoly_relTemplateToStruct_iff _ _).mp (linTemplate_no_majority (by decide) (by decide)),
   mt (hasSemilatticePoly_relTemplateToStruct_iff _ _).mp (linTemplate_no_semilattice (by decide) (by decide))⟩

/-- `lin3_8Struct` admits a Maltsev polymorphism, but neither majority nor semilattice. -/
theorem lin3_8Struct_poly_class :
    HasMaltsevPoly lin3_8Struct ∧ ¬ HasMajorityPoly lin3_8Struct ∧ ¬ HasSemilatticePoly lin3_8Struct :=
  ⟨(hasMaltsevPoly_relTemplateToStruct_iff _ _).mpr (linTemplate_has_maltsev (by decide) 8),
   mt (hasMajorityPoly_relTemplateToStruct_iff _ _).mp (linTemplate_no_majority (by decide) (by decide)),
   mt (hasSemilatticePoly_relTemplateToStruct_iff _ _).mp (linTemplate_no_semilattice (by decide) (by decide))⟩

/-- `oneInThreeStruct` admits no semilattice, majority, or Maltsev polymorphism. -/
theorem oneInThreeStruct_no_poly :
    ¬ HasSemilatticePoly oneInThreeStruct ∧
    ¬ HasMajorityPoly oneInThreeStruct ∧
    ¬ HasMaltsevPoly oneInThreeStruct :=
  ⟨mt (hasSemilatticePoly_relTemplateToStruct_iff _ _).mp oneInThreeTemplate_no_semilattice,
   mt (hasMajorityPoly_relTemplateToStruct_iff _ _).mp oneInThreeTemplate_no_majority,
   mt (hasMaltsevPoly_relTemplateToStruct_iff _ _).mp oneInThreeTemplate_no_maltsev⟩

/-- `threeSatStruct` admits no semilattice, majority, or Maltsev polymorphism. -/
theorem threeSatStruct_no_poly :
    ¬ HasSemilatticePoly threeSatStruct ∧
    ¬ HasMajorityPoly threeSatStruct ∧
    ¬ HasMaltsevPoly threeSatStruct :=
  ⟨mt (hasSemilatticePoly_relTemplateToStruct_iff _ _).mp threeSatTemplate_no_semilattice,
   mt (hasMajorityPoly_relTemplateToStruct_iff _ _).mp threeSatTemplate_no_majority,
   mt (hasMaltsevPoly_relTemplateToStruct_iff _ _).mp threeSatTemplate_no_maltsev⟩

/-- `nae3SatStruct` admits no semilattice, majority, or Maltsev polymorphism. -/
theorem nae3SatStruct_no_poly :
    ¬ HasSemilatticePoly nae3SatStruct ∧
    ¬ HasMajorityPoly nae3SatStruct ∧
    ¬ HasMaltsevPoly nae3SatStruct := by
  let z0 : Fin nae3SatStruct.dom := ⟨0, by decide⟩
  let z1 : Fin nae3SatStruct.dom := ⟨1, by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨op, hf, hidem, hcomm, _⟩
    have hdom2 : nae3SatStruct.dom = 2 := rfl
    cases hc : op z0 z1 with
    | mk v hv =>
      have h01 : v = 0 ∨ v = 1 := by omega
      rcases h01 with rfl | rfl
      · let ts : Fin 2 → Fin 3 → Fin nae3SatStruct.dom := fun j i =>
          match j.val, i.val with
          | 0, 0 => z1 | 0, 1 => z0 | 0, _ => z0
          | _, 0 => z0 | _, 1 => z1 | _, _ => z0
        have hts : ∀ j, nae3SatStruct.rel ⟨0, by decide⟩ (ts j) = true := fun j => by fin_cases j <;> decide
        have hres := hf ⟨0, by decide⟩ ts hts
        simp only [decide_eq_true_eq] at hres
        have h0 : op (ts 0 0) (ts 1 0) = z0 := by dsimp only [ts]; rw [hcomm]; exact hc
        have h1 : op (ts 0 1) (ts 1 1) = z0 := hc
        have h2 : op (ts 0 2) (ts 1 2) = z0 := hidem z0
        exact hres ⟨h0.trans h1.symm, h1.trans h2.symm⟩
      · let ts : Fin 2 → Fin 3 → Fin nae3SatStruct.dom := fun j i =>
          match j.val, i.val with
          | 0, 0 => z0 | 0, 1 => z1 | 0, _ => z1
          | _, 0 => z1 | _, 1 => z0 | _, _ => z1
        have hts : ∀ j, nae3SatStruct.rel ⟨0, by decide⟩ (ts j) = true := fun j => by fin_cases j <;> decide
        have hres := hf ⟨0, by decide⟩ ts hts
        simp only [decide_eq_true_eq] at hres
        have h0 : op (ts 0 0) (ts 1 0) = z1 := hc
        have h1 : op (ts 0 1) (ts 1 1) = z1 := by dsimp only [ts]; rw [hcomm]; exact hc
        have h2 : op (ts 0 2) (ts 1 2) = z1 := hidem z1
        exact hres ⟨h0.trans h1.symm, h1.trans h2.symm⟩
  · rintro ⟨f, hf, hm⟩
    let ts : Fin 3 → Fin 3 → Fin nae3SatStruct.dom := fun j i =>
      match j.val, i.val with
      | 0, 0 => z1 | 0, 1 => z0 | 0, _ => z0
      | 1, 0 => z0 | 1, 1 => z1 | 1, _ => z0
      | _, 0 => z0 | _, 1 => z0 | _, _ => z1
    have hts : ∀ j, nae3SatStruct.rel ⟨0, by decide⟩ (ts j) = true := fun j => by fin_cases j <;> decide
    have hres := hf ⟨0, by decide⟩ ts hts
    simp only [decide_eq_true_eq] at hres
    have h0 : f (fun j => ts j 0) = z0 :=
      (congrArg f (funext fun j => by fin_cases j <;> rfl)).trans (hm z0 z1).2.2
    have h1 : f (fun j => ts j 1) = z0 :=
      (congrArg f (funext fun j => by fin_cases j <;> rfl)).trans (hm z0 z1).2.1
    have h2 : f (fun j => ts j 2) = z0 :=
      (congrArg f (funext fun j => by fin_cases j <;> rfl)).trans (hm z0 z1).1
    exact hres ⟨h0.trans h1.symm, h1.trans h2.symm⟩
  · rintro ⟨f, hf, hm⟩
    let ts : Fin 3 → Fin 3 → Fin nae3SatStruct.dom := fun j i =>
      match j.val, i.val with
      | 0, 0 => z1 | 0, 1 => z0 | 0, _ => z0
      | 1, 0 => z1 | 1, 1 => z1 | 1, _ => z0
      | _, 0 => z0 | _, 1 => z1 | _, _ => z0
    have hts : ∀ j, nae3SatStruct.rel ⟨0, by decide⟩ (ts j) = true := fun j => by fin_cases j <;> decide
    have hres := hf ⟨0, by decide⟩ ts hts
    simp only [decide_eq_true_eq] at hres
    have h0 : f (fun j => ts j 0) = z0 :=
      (congrArg f (funext fun j => by fin_cases j <;> rfl)).trans (hm z1 z0).2
    have h1 : f (fun j => ts j 1) = z0 :=
      (congrArg f (funext fun j => by fin_cases j <;> rfl)).trans (hm z0 z1).1
    have h2 : f (fun j => ts j 2) = z0 :=
      (congrArg f (funext fun j => by fin_cases j <;> rfl)).trans (hm z0 z0).1
    exact hres ⟨h0.trans h1.symm, h1.trans h2.symm⟩

/-- `kColorStruct k hk` (`k ≥ 3`) admits no semilattice, majority, or Maltsev polymorphism. -/
theorem kColorStruct_no_poly (k : Nat) (hk : 3 ≤ k) :
    ¬ HasSemilatticePoly (kColorStruct k hk) ∧
    ¬ HasMajorityPoly (kColorStruct k hk) ∧
    ¬ HasMaltsevPoly (kColorStruct k hk) := by
  have hdomk : (kColorStruct k hk).dom = k := rfl
  let c0 : Fin (kColorStruct k hk).dom := ⟨0, by omega⟩
  let c1 : Fin (kColorStruct k hk).dom := ⟨1, by omega⟩
  let c2 : Fin (kColorStruct k hk).dom := ⟨2, by omega⟩
  have h01 : c0 ≠ c1 := fun h => by have := congrArg Fin.val h; simp [c0, c1] at this
  have h02 : c0 ≠ c2 := fun h => by have := congrArg Fin.val h; simp [c0, c2] at this
  have h12 : c1 ≠ c2 := fun h => by have := congrArg Fin.val h; simp [c1, c2] at this
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨op, hf, _, hcomm, _⟩
    let ts : Fin 2 → Fin 2 → Fin (kColorStruct k hk).dom := fun j i => if j.val = i.val then c0 else c1
    have hts : ∀ j, (kColorStruct k hk).rel ⟨0, by decide⟩ (ts j) = true := fun j => by
      fin_cases j
      · exact decide_eq_true h01
      · exact decide_eq_true h01.symm
    have hres := hf ⟨0, by decide⟩ ts hts
    simp only [decide_eq_true_eq] at hres
    exact hres (hcomm c0 c1)
  · rintro ⟨f, hf, hm⟩
    let c := f (fun j => match j.val with | 0 => c0 | 1 => c1 | _ => c2)
    have hcontr : ∀ (b0 b1 b2 : Fin (kColorStruct k hk).dom), c0 ≠ b0 → c1 ≠ b1 → c2 ≠ b2 →
        f (fun j => match j.val with | 0 => b0 | 1 => b1 | _ => b2) = c → False := by
      intro b0 b1 b2 h0 h1 h2 hfc
      let ts : Fin 3 → Fin 2 → Fin (kColorStruct k hk).dom := fun j i =>
        match j.val, i.val with
        | 0, 0 => c0 | 0, _ => b0
        | 1, 0 => c1 | 1, _ => b1
        | _, 0 => c2 | _, _ => b2
      have hts : ∀ j, (kColorStruct k hk).rel ⟨0, by decide⟩ (ts j) = true := fun j => by
        fin_cases j
        · dsimp only [kColorStruct, ts]; exact decide_eq_true h0
        · dsimp only [kColorStruct, ts]; exact decide_eq_true h1
        · dsimp only [kColorStruct, ts]; exact decide_eq_true h2
      have hres := hf ⟨0, by decide⟩ ts hts
      simp only [decide_eq_true_eq] at hres
      have hl : f (fun j => ts j 0) = c := congrArg f (funext fun j => by fin_cases j <;> rfl)
      have hr : f (fun j => ts j 1) = c := (congrArg f (funext fun j => by fin_cases j <;> rfl)).trans hfc
      exact hres (hl.trans hr.symm)
    by_cases hc0 : c = c0
    · exact hcontr c1 c0 c0 h01 h01.symm h02.symm
        ((congrArg f (funext fun j => by fin_cases j <;> rfl)).trans ((hm c0 c1).2.2.trans hc0.symm))
    · by_cases hc1 : c = c1
      · exact hcontr c1 c2 c1 h01 h12 h12.symm
          ((congrArg f (funext fun j => by fin_cases j <;> rfl)).trans ((hm c1 c2).2.1.trans hc1.symm))
      · by_cases hc2 : c = c2
        · exact hcontr c2 c2 c0 h02 h12 h02.symm
            ((congrArg f (funext fun j => by fin_cases j <;> rfl)).trans ((hm c2 c0).1.trans hc2.symm))
        · exact hcontr c c c (Ne.symm hc0) (Ne.symm hc1) (Ne.symm hc2)
            ((congrArg f (funext fun j => by fin_cases j <;> rfl)).trans (hm c c).1)
  · rintro ⟨f, hf, hm⟩
    let ts : Fin 3 → Fin 2 → Fin (kColorStruct k hk).dom := fun j i =>
      match j.val, i.val with
      | 0, 0 => c0 | 0, _ => c1
      | 1, 0 => c0 | 1, _ => c2
      | _, 0 => c1 | _, _ => c2
    have hts : ∀ j, (kColorStruct k hk).rel ⟨0, by decide⟩ (ts j) = true := fun j => by
      fin_cases j
      · exact decide_eq_true h01
      · exact decide_eq_true h02
      · exact decide_eq_true h12
    have hres := hf ⟨0, by decide⟩ ts hts
    simp only [decide_eq_true_eq] at hres
    have h0 : f (fun j => ts j 0) = c1 :=
      (congrArg f (funext fun j => by fin_cases j <;> rfl)).trans (hm c0 c1).2
    have h1 : f (fun j => ts j 1) = c1 :=
      (congrArg f (funext fun j => by fin_cases j <;> rfl)).trans (hm c1 c2).1
    exact hres (h0.trans h1.symm)

/-! ## Section 3: Explicit `pp`-Definitions & `pp`-Interpretations -/

/-- Index in `threeSatStruct` for the ternary clause forbidding `(b0, b1, b2)`. -/
def threeSatSym (b0 b1 b2 : Fin 2) : Fin (relTemplateSig threeSatTemplate).numRel :=
  ⟨b0.val * 4 + b1.val * 2 + b2.val, by
    have hlen : (relTemplateSig threeSatTemplate).numRel = 8 := by decide
    omega⟩

/-- Every relation symbol of `threeSatStruct` has arity `3`. -/
theorem threeSat_arity_eq (r : Fin (relTemplateSig threeSatTemplate).numRel) :
    (relTemplateSig threeSatTemplate).arity r = 3 := by
  fin_cases r <;> decide

/-- Atomic `3-SAT` clause `PPAtom` forbidding `(v u0, v u1, v u2) = (b0, b1, b2)`. -/
def threeSatAtom (b0 b1 b2 : Fin 2) {k e : Nat} (u0 u1 u2 : Fin (k + e)) :
    PPAtom (relTemplateSig threeSatTemplate) k e :=
  .rel (threeSatSym b0 b1 b2) fun i =>
    match i.val with | 0 => u0 | 1 => u1 | _ => u2

/-- Exact semantics of `threeSatAtom b0 b1 b2 u0 u1 u2` over `threeSatStruct`. -/
theorem threeSatAtom_eval (b0 b1 b2 : Fin 2) {k e : Nat} (u0 u1 u2 : Fin (k + e))
    (v : Fin (k + e) → Fin 2) :
    (threeSatAtom b0 b1 b2 u0 u1 u2).eval threeSatStruct v =
      decide (v u0 ≠ b0 ∨ v u1 ≠ b1 ∨ v u2 ≠ b2) := by
  have h : ∀ (a0 a1 a2 x0 x1 x2 : Fin 2),
      threeSatStruct.rel (threeSatSym a0 a1 a2)
        (fun i => match i.val with | 0 => x0 | 1 => x1 | _ => x2) =
        decide (x0 ≠ a0 ∨ x1 ≠ a1 ∨ x2 ≠ a2) := by
    intro a0 a1 a2 x0 x1 x2
    fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;>
      fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide
  have heq : (fun i : Fin ((relTemplateSig threeSatTemplate).arity (threeSatSym b0 b1 b2)) =>
      v (match i.val with | 0 => u0 | 1 => u1 | _ => u2)) =
      fun i => match i.val with | 0 => v u0 | 1 => v u1 | _ => v u2 :=
    funext fun i => by cases i.val with | zero => rfl | succ n => cases n <;> rfl
  dsimp only [threeSatAtom, PPAtom.eval]
  rw [heq]
  exact h b0 b1 b2 (v u0) (v u1) (v u2)

/-- Helper: `finSumNat` of a tuple `t : Fin a → Fin p` equals the prefix sum at `a`. -/
private def prefixFinSum {a p : Nat} (t : Fin a → Fin p) : (j : Nat) → j ≤ a → Nat
  | 0, _ => 0
  | j + 1, hj => prefixFinSum t j (Nat.le_of_succ_le hj) + (t ⟨j, hj⟩).val

private theorem prefixFinSum_eq_finSumNat {a p : Nat} (t : Fin a → Fin p) :
    prefixFinSum t a (le_refl a) = finSumNat t := by
  have hgo : ∀ (j : Nat) (hj : j ≤ a),
      prefixFinSum t j hj =
        ((List.finRange j).map fun i : Fin j => (t ⟨i.val, Nat.lt_of_lt_of_le i.isLt hj⟩).val).sum := by
    intro j; induction j with
    | zero => intro _; rfl
    | succ j ih =>
        intro hj
        dsimp only [prefixFinSum]
        rw [List.finRange_succ_last, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        rw [ih (Nat.le_of_succ_le hj)]
        congr 1; rw [List.map_map]; rfl
  simpa [finSumNat] using hgo a (le_refl a)

/-- **`3-LIN(2)` is `pp`-Definable in `3-SAT` (`lin2_ppDef_threeSat`):**
each parity equation `x₀ + x₁ + x₂ ≡ rhs (mod 2)` is the conjunction of its `4` forbidden
`3-SAT` clauses (zero existential variables). -/
def lin2_ppDef_threeSat : PPDefWitness threeSatStruct lin2Struct where
  domEq := rfl
  defs := fun rhs =>
    { numExist := 0
      atoms := ((allFinTuples 3 2).filter fun b =>
          decide (((b 0).val + (b 1).val + (b 2).val) % 2 ≠ rhs.val)).map fun b =>
        threeSatAtom (k := 3) (e := 0) (b 0) (b 1) (b 2) ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ }
  spec := fun rhs x => by
    dsimp only [PPFormula.eval]
    simp only [Fin.cast_refl, id_eq]
    constructor
    · intro hsat
      refine ⟨Fin.elim0, fun atom ha => ?_⟩
      obtain ⟨b, hb_f, rfl⟩ := List.mem_map.mp ha
      have hne : ((b 0).val + (b 1).val + (b 2).val) % 2 ≠ rhs.val :=
        of_decide_eq_true (List.mem_filter.mp hb_f).2
      rw [threeSatAtom_eval, decide_eq_true_eq]
      by_contra hnot; push Not at hnot
      have h0 : (x 0).val = (b 0).val := congrArg Fin.val (by simpa [ppJoin] using hnot.1)
      have h1 : (x 1).val = (b 1).val := congrArg Fin.val (by simpa [ppJoin] using hnot.2.1)
      have h2 : (x 2).val = (b 2).val := congrArg Fin.val (by simpa [ppJoin] using hnot.2.2)
      rw [← h0, ← h1, ← h2] at hne
      exact hne (of_decide_eq_true hsat)
    · rintro ⟨y, hy⟩
      by_contra hnot
      have hne : ((x 0).val + (x 1).val + (x 2).val) % 2 ≠ rhs.val := by
        intro heq; exact hnot (decide_eq_true heq)
      let x' : Fin 3 → Fin 2 := fun i => x i
      have ha : threeSatAtom (k := 3) (e := 0) (x' 0) (x' 1) (x' 2) ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ∈
          ((allFinTuples 3 2).filter fun b =>
            decide (((b 0).val + (b 1).val + (b 2).val) % 2 ≠ rhs.val)).map fun b =>
            threeSatAtom (k := 3) (e := 0) (b 0) (b 1) (b 2) ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ :=
        List.mem_map.mpr ⟨x', List.mem_filter.mpr ⟨mem_allFinTuples x', decide_eq_true hne⟩, rfl⟩
      have htr := hy _ ha
      rw [threeSatAtom_eval, decide_eq_true_eq] at htr
      simp [ppJoin, x'] at htr

/-- Helper: extract the RHS of relation `r` in `linTemplate p k`. -/
private def linTemplateRhs {p k : Nat} (hp : 0 < p) (r : Fin (relTemplateSig (linTemplate p k)).numRel) :
    Fin p :=
  ⟨r.val % p, Nat.mod_lt _ hp⟩

private theorem linTemplate_get_eq {p k : Nat} (hp : 0 < p)
    (r : Fin (relTemplateSig (linTemplate p k)).numRel) :
    (linTemplate p k).rels.get r = linRel p (r.val / p) (linTemplateRhs hp r) := by
  have hlen_fn : ∀ m : Nat,
      ((List.range m).flatMap fun a => (List.finRange p).map fun rhs => linRel p a rhs).length = m * p := by
    intro m; induction m with
    | zero => simp only [List.range_zero, List.flatMap_nil, List.length_nil, Nat.zero_mul]
    | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.length_append, ih,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map,
          List.length_finRange, Nat.succ_mul]
  have hgo : ∀ (m : Nat) (i : Nat) (hi : i < m * p),
      (((List.range m).flatMap fun a => (List.finRange p).map fun rhs => linRel p a rhs).get
        ⟨i, by rw [hlen_fn]; exact hi⟩) = linRel p (i / p) ⟨i % p, Nat.mod_lt _ hp⟩ := by
    intro m; induction m with
    | zero => intro i hi; rw [Nat.zero_mul] at hi; omega
    | succ m ih =>
        intro i hi
        rw [List.get_eq_getElem]
        simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        by_cases hlt : i < m * p
        · rw [List.getElem_append_left (by rw [hlen_fn]; exact hlt)]
          simpa [List.get_eq_getElem] using ih i hlt
        · rw [List.getElem_append_right (by rw [hlen_fn]; omega)]
          simp only [hlen_fn, List.getElem_map, List.getElem_finRange]
          have hdiv : i / p = m := by
            have h1 : m * p ≤ i := by omega
            have h2 : i < (m + 1) * p := by simpa [Nat.succ_mul] using hi
            have h3 : m ≤ i / p := (Nat.le_div_iff_mul_le hp).mpr h1
            have h4 : i / p < m + 1 := (Nat.div_lt_iff_lt_mul hp).mpr h2
            omega
          have hmod : i % p = i - m * p := by
            have h1 := Nat.div_add_mod i p; rw [hdiv, Nat.mul_comm] at h1; omega
          congr 1; · exact hdiv.symm
          · exact Fin.ext hmod.symm
  have hrlt : r.val < (k + 1) * p := by
    have hlen_all : (linTemplate p k).rels.length = (k + 1) * p := hlen_fn (k + 1)
    have := r.isLt; dsimp only [relTemplateSig] at this; omega
  exact hgo (k + 1) r.val hrlt

private theorem linTemplateStruct_rel_iff {p k : Nat} (hp : 0 < p)
    (r : Fin (relTemplateSig (linTemplate p k)).numRel)
    (x : Fin ((relTemplateSig (linTemplate p k)).arity r) → Fin p) :
    (relTemplateToStruct hp (linTemplate p k)).rel r x = true ↔
      finSumNat x % p = (linTemplateRhs hp r).val := by
  dsimp only [relTemplateToStruct]
  have hget := linTemplate_get_eq hp r
  revert x; dsimp only [relTemplateSig]; rw [hget]; intro x
  simp only [linRel, decide_eq_true_eq]

/-- **`8-LIN_2` is `pp`-Definable in `3-SAT` (`lin2_8_ppDef_threeSat`):**
encodes every parity equation `∑_{i < a} x_i ≡ rhs (mod 2)` (`a ≤ 8`) using `a + 1` prefix-sum
existentials `s_0 = 0`, `s_{j+1} = (s_j + x_j) % 2`, `s_a = rhs` via `3-SAT` clauses. -/
def lin2_8_ppDef_threeSat : PPDefWitness threeSatStruct lin2_8Struct where
  domEq := rfl
  defs := fun r =>
    let a := (relTemplateSig (linTemplate 2 8)).arity r
    let rhs := linTemplateRhs (by decide) r
    let sIdx : Fin (a + 1) → Fin (a + (a + 1)) := fun j => ⟨a + j.val, by omega⟩
    let xIdx : Fin a → Fin (a + (a + 1)) := fun j => ⟨j.val, by omega⟩
    let initAtom : PPAtom (relTemplateSig threeSatTemplate) a (a + 1) :=
      threeSatAtom fin2One fin2One fin2One (sIdx ⟨0, by omega⟩) (sIdx ⟨0, by omega⟩) (sIdx ⟨0, by omega⟩)
    let stepAtoms : List (PPAtom (relTemplateSig threeSatTemplate) a (a + 1)) :=
      (List.finRange a).flatMap fun j =>
        ((allFinTuples 3 2).filter fun b =>
          decide (((b 0).val + (b 1).val) % 2 ≠ (b 2).val)).map fun b =>
          threeSatAtom (b 0) (b 1) (b 2)
            (sIdx ⟨j.val, by omega⟩) (xIdx j) (sIdx ⟨j.val + 1, by omega⟩)
    let endAtom : PPAtom (relTemplateSig threeSatTemplate) a (a + 1) :=
      let forb : Fin 2 := if rhs.val = 0 then fin2One else fin2Zero
      threeSatAtom forb forb forb (sIdx ⟨a, by omega⟩) (sIdx ⟨a, by omega⟩) (sIdx ⟨a, by omega⟩)
    { numExist := a + 1
      atoms := initAtom :: endAtom :: stepAtoms }
  spec := fun r x => by
    let a := (relTemplateSig (linTemplate 2 8)).arity r
    let rhs := linTemplateRhs (by decide) r
    rw [linTemplateStruct_rel_iff (p := 2) (k := 8) (by decide) r x]
    dsimp only [PPFormula.eval]
    simp only [Fin.cast_refl, id_eq]
    constructor
    · intro hsum
      let s : Fin (a + 1) → Fin 2 := fun j => ⟨prefixFinSum x j.val (by omega) % 2, Nat.mod_lt _ (by decide)⟩
      refine ⟨s, fun atom ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | hrest
      · rw [threeSatAtom_eval, decide_eq_true_eq]
        left; simp [ppJoin, s, prefixFinSum, fin2One]
      · rcases List.mem_cons.mp hrest with rfl | hstep
        · rw [threeSatAtom_eval, decide_eq_true_eq]
          left
          have hsa : ppJoin x s ⟨a + a, by omega⟩ = s ⟨a, by omega⟩ := by
            dsimp only [ppJoin, a]; have hnot : ¬ (a + a < a) := by omega
            simp only [a] at hnot; simp [hnot]
          rw [hsa]
          have hsval : (s ⟨a, by omega⟩).val = rhs.val := by
            dsimp only [s]; rw [prefixFinSum_eq_finSumNat]; exact hsum
          intro heq
          have hv := congrArg Fin.val heq; rw [hsval] at hv
          have hr2 := rhs.isLt; split_ifs at hv <;> simp [fin2One, fin2Zero] at hv <;> omega
        · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hstep
          obtain ⟨b, hb_f, rfl⟩ := List.mem_map.mp hj
          have hne : ((b 0).val + (b 1).val) % 2 ≠ (b 2).val :=
            of_decide_eq_true (List.mem_filter.mp hb_f).2
          rw [threeSatAtom_eval, decide_eq_true_eq]
          by_contra hnot; push Not at hnot
          have hp0 : ppJoin x s ⟨a + j.val, by omega⟩ = s ⟨j.val, by omega⟩ := by
            dsimp only [ppJoin, a]; have hnot' : ¬ (a + j.val < a) := by omega
            simp only [a] at hnot'; simp [hnot']
          have hp1 : ppJoin x s ⟨j.val, by omega⟩ = x j := by
            dsimp only [ppJoin, a]; simp [j.isLt]
          have hp2 : ppJoin x s ⟨a + (j.val + 1), by omega⟩ = s ⟨j.val + 1, by omega⟩ := by
            dsimp only [ppJoin, a]; have hnot' : ¬ (a + (j.val + 1) < a) := by omega
            simp only [a] at hnot'; simp [hnot']
          rw [hp0, hp1, hp2] at hnot
          have hv0 := congrArg Fin.val hnot.1
          have hv1 := congrArg Fin.val hnot.2.1
          have hv2 := congrArg Fin.val hnot.2.2
          dsimp only [s, prefixFinSum] at hv0 hv2
          rw [← hv0, ← hv1, ← hv2, Nat.mod_add_mod] at hne
          exact hne rfl
    · rintro ⟨s, hs⟩
      have h0 : (s ⟨0, by omega⟩).val = 0 := by
        have htr := hs _ List.mem_cons_self
        rw [threeSatAtom_eval, decide_eq_true_eq] at htr
        have hp : ppJoin x s ⟨a + 0, by omega⟩ = s ⟨0, by omega⟩ := by
          dsimp only [ppJoin, a]; simp
        rw [hp] at htr
        have hne : s ⟨0, by omega⟩ ≠ fin2One := by tauto
        have hlt : (s ⟨0, by omega⟩).val < 2 := (s ⟨0, by omega⟩).isLt
        by_contra hnz; exact hne (Fin.ext (by change (s ⟨0, by omega⟩).val = 1; omega))
      have hstep : ∀ j : Fin a,
          ((s ⟨j.val, by omega⟩).val + (x j).val) % 2 = (s ⟨j.val + 1, by omega⟩).val := by
        intro j; by_contra hne
        let b : Fin 3 → Fin 2 := fun i =>
          match i.val with
          | 0 => s ⟨j.val, by omega⟩
          | 1 => x j
          | _ => s ⟨j.val + 1, by omega⟩
        have htr := hs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
            List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨mem_allFinTuples b, decide_eq_true hne⟩, rfl⟩⟩)))
        rw [threeSatAtom_eval, decide_eq_true_eq] at htr
        have hp0 : ppJoin x s ⟨a + j.val, by omega⟩ = b 0 := by
          dsimp only [ppJoin, a, b]; have hnot' : ¬ (a + j.val < a) := by omega
          simp only [a] at hnot'; simp [hnot']
        have hp1 : ppJoin x s ⟨j.val, by omega⟩ = b 1 := by
          dsimp only [ppJoin, a, b]; simp
        have hp2 : ppJoin x s ⟨a + (j.val + 1), by omega⟩ = b 2 := by
          dsimp only [ppJoin, a, b]; have hnot' : ¬ (a + (j.val + 1) < a) := by omega
          simp only [a] at hnot'; simp [hnot']
        rw [hp0, hp1, hp2] at htr; simp at htr
      have hind : ∀ (j : Nat) (hj : j ≤ a), (s ⟨j, by omega⟩).val = prefixFinSum x j hj % 2 := by
        intro j; induction j with
        | zero => intro _; exact h0
        | succ j ih =>
            intro hj
            dsimp only [prefixFinSum]
            rw [← hstep ⟨j, hj⟩, ih (Nat.le_of_succ_le hj), Nat.mod_add_mod]
      have hend : (s ⟨a, by omega⟩).val = rhs.val := by
        have htr := hs _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [threeSatAtom_eval, decide_eq_true_eq] at htr
        have hp : ppJoin x s ⟨a + a, by omega⟩ = s ⟨a, by omega⟩ := by
          dsimp only [ppJoin, a]; have hnot' : ¬ (a + a < a) := by omega
          simp only [a] at hnot'; simp [hnot']
        rw [hp] at htr
        have hne : s ⟨a, by omega⟩ ≠ (if rhs.val = 0 then fin2One else fin2Zero) := by tauto
        have hs2 := (s ⟨a, by omega⟩).isLt; have hr2 := rhs.isLt
        by_cases hr0 : rhs.val = 0
        · simp only [hr0, ↓reduceIte] at hne
          by_contra hne0; exact hne (Fin.ext (by simp [fin2One]; omega))
        · simp only [hr0, ↓reduceIte] at hne
          by_contra hne1; exact hne (Fin.ext (by simp [fin2Zero]; omega))
      rw [← prefixFinSum_eq_finSumNat x]
      exact (hind a (le_refl a)).symm.trans hend

/-- One-hot decoding of `t : Fin 3 → Fin 2` into `Option (Fin 3)`. -/
def oneHot3Proj (t : Fin 3 → Fin 2) : Option (Fin 3) :=
  if (t 0).val = 1 ∧ (t 1).val = 0 ∧ (t 2).val = 0 then some ⟨0, by decide⟩
  else if (t 0).val = 0 ∧ (t 1).val = 1 ∧ (t 2).val = 0 then some ⟨1, by decide⟩
  else if (t 0).val = 0 ∧ (t 1).val = 0 ∧ (t 2).val = 1 then some ⟨2, by decide⟩
  else none

/-- One-hot encoding section `Fin 3 → (Fin 3 → Fin 2)`. -/
def oneHot3Sec (c : Fin 3) : Fin 3 → Fin 2 :=
  fun i => if i = c then fin2One else fin2Zero

/-- `oneHot3Proj (oneHot3Sec c) = some c`. -/
theorem oneHot3Proj_sec (c : Fin 3) : oneHot3Proj (oneHot3Sec c) = some c := by
  fin_cases c <;> decide

/-- Characterization of `oneHot3Proj t = some c`: `t = oneHot3Sec c`. -/
theorem oneHot3Proj_eq_some_iff (t : Fin 3 → Fin 2) (c : Fin 3) :
    oneHot3Proj t = some c ↔ t = oneHot3Sec c := by
  constructor
  · intro h
    have hfun : ∀ (a b d : Fin 2) (c : Fin 3),
        oneHot3Proj (fun i => match i.val with | 0 => a | 1 => b | _ => d) = some c →
        (fun i : Fin 3 => match i.val with | 0 => a | 1 => b | _ => d) = oneHot3Sec c := by
      intro a b d c'; fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases c' <;> decide
    have hteq : t = (fun i : Fin 3 => match i.val with | 0 => t 0 | 1 => t 1 | _ => t 2) :=
      funext fun i => by fin_cases i <;> rfl
    rw [hteq] at h ⊢; exact hfun (t 0) (t 1) (t 2) c h
  · rintro rfl; exact oneHot3Proj_sec c

/-- Quantifier-free `3-SAT` `PPFormula` defining the one-hot subset `D ⊆ {0, 1}^3`. -/
def oneHot3DomFormula : PPFormula (relTemplateSig threeSatTemplate) 3 where
  numExist := 0
  atoms := ((allFinTuples 3 2).filter fun b => !(oneHot3Proj b).isSome).map fun b =>
    threeSatAtom (k := 3) (e := 0) (b 0) (b 1) (b 2) ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩

/-- Exact semantics of `oneHot3DomFormula`. -/
theorem oneHot3DomFormula_eval (t : Fin 3 → Fin threeSatStruct.dom) :
    oneHot3DomFormula.eval threeSatStruct t ↔ (oneHot3Proj t).isSome = true := by
  dsimp only [oneHot3DomFormula, PPFormula.eval]
  constructor
  · rintro ⟨y, hy⟩
    by_contra hnot
    have hf : (!(oneHot3Proj t).isSome) = true := by
      cases h : (oneHot3Proj t).isSome <;> simp [h] at hnot ⊢
    let t' : Fin 3 → Fin 2 := t
    have hmem : threeSatAtom (k := 3) (e := 0) (t' 0) (t' 1) (t' 2) ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ∈
        ((allFinTuples 3 2).filter fun b => !(oneHot3Proj b).isSome).map fun b =>
          threeSatAtom (k := 3) (e := 0) (b 0) (b 1) (b 2) ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ :=
      List.mem_map.mpr ⟨t', List.mem_filter.mpr ⟨mem_allFinTuples t', hf⟩, rfl⟩
    have htr := hy _ hmem
    rw [threeSatAtom_eval, decide_eq_true_eq] at htr
    simp [ppJoin, t'] at htr
  · intro hsome
    refine ⟨Fin.elim0, fun atom ha => ?_⟩
    obtain ⟨b, hb_f, rfl⟩ := List.mem_map.mp ha
    have hb_none : (oneHot3Proj b).isSome = false := by
      have h0 := (List.mem_filter.mp hb_f).2; cases h : (oneHot3Proj b).isSome <;> simp [h] at h0 ⊢
    rw [threeSatAtom_eval, decide_eq_true_eq]
    by_contra hnot; push Not at hnot
    have hteq : t = b := funext fun i => by
      fin_cases i
      · exact hnot.1
      · exact hnot.2.1
      · exact hnot.2.2
    rw [hteq, hb_none] at hsome; cases hsome

/-- Quantifier-free `3-SAT` `PPFormula` defining kernel equality on one-hot `Fin 3 → Fin 2`. -/
def oneHot3EqFormula : PPFormula (relTemplateSig threeSatTemplate) (2 * 3) :=
  ((oneHot3DomFormula.reindex fun i => ⟨i.val, by omega⟩).conj
   (oneHot3DomFormula.reindex fun i => ⟨3 + i.val, by omega⟩)).conj
  ⟨0, [.eq ⟨0, by decide⟩ ⟨3, by decide⟩,
       .eq ⟨1, by decide⟩ ⟨4, by decide⟩,
       .eq ⟨2, by decide⟩ ⟨5, by decide⟩]⟩

/-- Exact semantics of `oneHot3EqFormula`. -/
theorem oneHot3EqFormula_eval (t : Fin 2 → Fin 3 → Fin 2) :
    oneHot3EqFormula.eval threeSatStruct (flattenBlock t) ↔
      ∃ c : Fin 3, oneHot3Proj (t ⟨0, by decide⟩) = some c ∧
        oneHot3Proj (t ⟨1, by decide⟩) = some c := by
  dsimp only [oneHot3EqFormula]
  have hf0 : (fun i : Fin 3 => flattenBlock t (⟨i.val, by omega⟩ : Fin (2 * 3))) = t ⟨0, by decide⟩ :=
    funext fun i => by simpa using flattenBlock_at (by decide : 0 < 3) t ⟨0, by decide⟩ i
  have hf1 : (fun i : Fin 3 => flattenBlock t (⟨3 + i.val, by omega⟩ : Fin (2 * 3))) = t ⟨1, by decide⟩ :=
    funext fun i => by simpa using flattenBlock_at (by decide : 0 < 3) t ⟨1, by decide⟩ i
  rw [PPFormula.eval_conj, PPFormula.eval_conj, PPFormula.eval_reindex, PPFormula.eval_reindex,
    hf0, hf1, oneHot3DomFormula_eval, oneHot3DomFormula_eval]
  have heq_iff : (PPFormula.mk 0 [.eq ⟨0, by decide⟩ ⟨3, by decide⟩,
      .eq ⟨1, by decide⟩ ⟨4, by decide⟩, .eq ⟨2, by decide⟩ ⟨5, by decide⟩]).eval
      threeSatStruct (flattenBlock t) ↔ t ⟨0, by decide⟩ = t ⟨1, by decide⟩ := by
    dsimp only [PPFormula.eval]
    have hfb : ∀ (b : Fin 2) (c : Fin 3),
        flattenBlock t ⟨b.val * 3 + c.val, by have := b.isLt; have := c.isLt; omega⟩ = t b c :=
      fun b c => flattenBlock_at (by decide : 0 < 3) t b c
    constructor
    · rintro ⟨_, hy⟩
      funext i; fin_cases i
      · have h := hy _ List.mem_cons_self
        dsimp only [PPAtom.eval, ppJoin] at h; simp only [show (0 : Nat) < 2 * 3 by decide,
          show (3 : Nat) < 2 * 3 by decide, ↓reduceDIte, decide_eq_true_eq] at h
        exact (hfb 0 0).symm.trans (h.trans (hfb 1 0))
      · have h := hy _ (List.mem_cons_of_mem _ List.mem_cons_self)
        dsimp only [PPAtom.eval, ppJoin] at h; simp only [show (1 : Nat) < 2 * 3 by decide,
          show (4 : Nat) < 2 * 3 by decide, ↓reduceDIte, decide_eq_true_eq] at h
        exact (hfb 0 1).symm.trans (h.trans (hfb 1 1))
      · have h := hy _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        dsimp only [PPAtom.eval, ppJoin] at h; simp only [show (2 : Nat) < 2 * 3 by decide,
          show (5 : Nat) < 2 * 3 by decide, ↓reduceDIte, decide_eq_true_eq] at h
        exact (hfb 0 2).symm.trans (h.trans (hfb 1 2))
    · intro hteq
      refine ⟨Fin.elim0, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | h1
      · dsimp only [PPAtom.eval, ppJoin]; simp only [show (0 : Nat) < 2 * 3 by decide,
          show (3 : Nat) < 2 * 3 by decide, ↓reduceDIte, decide_eq_true_eq]
        exact (hfb 0 0).trans ((congrFun hteq 0).trans (hfb 1 0).symm)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · dsimp only [PPAtom.eval, ppJoin]; simp only [show (1 : Nat) < 2 * 3 by decide,
            show (4 : Nat) < 2 * 3 by decide, ↓reduceDIte, decide_eq_true_eq]
          exact (hfb 0 1).trans ((congrFun hteq 1).trans (hfb 1 1).symm)
        · obtain rfl := List.mem_singleton.mp h2
          dsimp only [PPAtom.eval, ppJoin]; simp only [show (2 : Nat) < 2 * 3 by decide,
            show (5 : Nat) < 2 * 3 by decide, ↓reduceDIte, decide_eq_true_eq]
          exact (hfb 0 2).trans ((congrFun hteq 2).trans (hfb 1 2).symm)
  rw [heq_iff]
  constructor
  · rintro ⟨⟨h0, _⟩, hteq⟩
    cases hp0 : oneHot3Proj (t ⟨0, by decide⟩) with
    | none => rw [hp0] at h0; cases h0
    | some c => exact ⟨c, rfl, by rw [← hteq, hp0]⟩
  · rintro ⟨c, h0, h1⟩
    have h0' := (oneHot3Proj_eq_some_iff _ c).mp h0
    have h1' := (oneHot3Proj_eq_some_iff _ c).mp h1
    exact ⟨⟨by rw [h0]; rfl, by rw [h1]; rfl⟩, h0'.trans h1'.symm⟩

/-- **`3-LIN(3)` is `pp`-Interpretable in `3-SAT` (`lin3_ppInterp_threeSat`):**
dimension-`3` one-hot encoding with zero existential variables. -/
def lin3_ppInterp_threeSat : PPInterpWitness threeSatStruct lin3Struct where
  dim := 3
  dim_pos := by decide
  proj := oneHot3Proj
  sec := oneHot3Sec
  proj_sec := oneHot3Proj_sec
  domFormula := oneHot3DomFormula
  dom_spec := oneHot3DomFormula_eval
  eqFormula := oneHot3EqFormula
  eq_spec := oneHot3EqFormula_eval
  relFormula := fun rhs =>
    let doms : PPFormula (relTemplateSig threeSatTemplate) (3 * 3) :=
      PPFormula.conjList ((List.finRange 3).map fun j =>
        oneHot3DomFormula.reindex fun i =>
          (⟨j.val * 3 + i.val, by have := j.isLt; have := i.isLt; omega⟩ : Fin (3 * 3)))
    let forbs : PPFormula (relTemplateSig threeSatTemplate) (3 * 3) :=
      { numExist := 0
        atoms := ((allFinTuples 3 3).filter fun b =>
            decide (((b 0).val + (b 1).val + (b 2).val) % 3 ≠ rhs.val)).map fun b =>
          threeSatAtom (k := 3 * 3) (e := 0) fin2One fin2One fin2One
            ⟨(b 0).val, by omega⟩ ⟨3 + (b 1).val, by omega⟩ ⟨6 + (b 2).val, by omega⟩ }
    doms.conj forbs
  rel_spec := fun rhs (t : Fin 3 → Fin 3 → Fin 2) => by
    rw [PPFormula.eval_conj, PPFormula.eval_conjList]
    have hdoms : (∀ φ ∈ (List.finRange 3).map (fun j =>
          oneHot3DomFormula.reindex fun i =>
            (⟨j.val * 3 + i.val, by have := j.isLt; have := i.isLt; omega⟩ : Fin (3 * 3))),
          φ.eval threeSatStruct (flattenBlock t)) ↔
        ∀ j : Fin 3, (oneHot3Proj (t j)).isSome = true := by
      constructor
      · intro hall j
        have h := hall _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
        rw [PPFormula.eval_reindex, oneHot3DomFormula_eval] at h
        have heq : (fun i : Fin 3 => flattenBlock t
            (⟨j.val * 3 + i.val, by have := j.isLt; have := i.isLt; omega⟩ : Fin (3 * 3))) = t j :=
          funext fun i => flattenBlock_at (by decide : 0 < 3) t j i
        rwa [heq] at h
      · intro hall φ hφ
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hφ
        rw [PPFormula.eval_reindex, oneHot3DomFormula_eval]
        have heq : (fun i : Fin 3 => flattenBlock t
            (⟨j.val * 3 + i.val, by have := j.isLt; have := i.isLt; omega⟩ : Fin (3 * 3))) = t j :=
          funext fun i => flattenBlock_at (by decide : 0 < 3) t j i
        rw [heq]; exact hall j
    rw [hdoms]
    constructor
    · rintro ⟨hd, ⟨w, hy⟩⟩
      choose b' hb' using fun j => Option.isSome_iff_exists.mp (hd j)
      refine ⟨b', hb', ?_⟩
      dsimp only [lin3Struct]; rw [decide_eq_true_eq]
      by_contra hne
      let b'' : Fin 3 → Fin 3 := b'
      have hne'' : ((b'' 0).val + (b'' 1).val + (b'' 2).val) % 3 ≠ rhs.val := hne
      have hmem : threeSatAtom (k := 3 * 3) (e := 0) fin2One fin2One fin2One
          ⟨(b'' 0).val, by omega⟩ ⟨3 + (b'' 1).val, by omega⟩ ⟨6 + (b'' 2).val, by omega⟩ ∈
          ((allFinTuples 3 3).filter fun b =>
            decide (((b 0).val + (b 1).val + (b 2).val) % 3 ≠ rhs.val)).map fun b =>
          threeSatAtom (k := 3 * 3) (e := 0) fin2One fin2One fin2One
            ⟨(b 0).val, by omega⟩ ⟨3 + (b 1).val, by omega⟩ ⟨6 + (b 2).val, by omega⟩ :=
        List.mem_map.mpr ⟨b'', List.mem_filter.mpr ⟨mem_allFinTuples b'', decide_eq_true hne''⟩, rfl⟩
      have htr := hy _ hmem
      rw [threeSatAtom_eval, decide_eq_true_eq] at htr
      have ht_sec : ∀ j : Fin 3, t j = oneHot3Sec (b'' j) := fun j => (oneHot3Proj_eq_some_iff _ _).mp (hb' j)
      have h0 : ppJoin (flattenBlock t) w ⟨(b'' 0).val, by have := (b'' 0).isLt; omega⟩ = fin2One := by
        dsimp only [ppJoin]; simp only [show (b'' 0).val < 3 * 3 by have := (b'' 0).isLt; omega, ↓reduceDIte]
        have hf := flattenBlock_at (by decide : 0 < 3) t (0 : Fin 3) (b'' 0)
        simpa [ht_sec, oneHot3Sec] using hf
      have h1 : ppJoin (flattenBlock t) w ⟨3 + (b'' 1).val, by have := (b'' 1).isLt; omega⟩ = fin2One := by
        dsimp only [ppJoin]; simp only [show 3 + (b'' 1).val < 3 * 3 by have := (b'' 1).isLt; omega, ↓reduceDIte]
        have hf := flattenBlock_at (by decide : 0 < 3) t (1 : Fin 3) (b'' 1)
        simpa [ht_sec, oneHot3Sec] using hf
      have h2 : ppJoin (flattenBlock t) w ⟨6 + (b'' 2).val, by have := (b'' 2).isLt; omega⟩ = fin2One := by
        dsimp only [ppJoin]; simp only [show 6 + (b'' 2).val < 3 * 3 by have := (b'' 2).isLt; omega, ↓reduceDIte]
        have hf := flattenBlock_at (by decide : 0 < 3) t (2 : Fin 3) (b'' 2)
        simpa [ht_sec, oneHot3Sec] using hf
      rw [h0, h1, h2] at htr; simp at htr
    · rintro ⟨b', hb', hrel⟩
      have hsum : ((b' 0).val + (b' 1).val + (b' 2).val) % 3 = rhs.val := of_decide_eq_true hrel
      have ht_sec : ∀ j : Fin 3, t j = oneHot3Sec (b' j) := fun j => (oneHot3Proj_eq_some_iff _ _).mp (hb' j)
      refine ⟨fun j => by rw [hb' j]; rfl, ⟨Fin.elim0, fun atom ha => ?_⟩⟩
      obtain ⟨b, hb_f, rfl⟩ := List.mem_map.mp ha
      have hne : ((b 0).val + (b 1).val + (b 2).val) % 3 ≠ rhs.val :=
        of_decide_eq_true (List.mem_filter.mp hb_f).2
      rw [threeSatAtom_eval, decide_eq_true_eq]
      by_contra hnot; push Not at hnot
      have hc : ∀ (j : Fin 3) (off : Nat) (h : off = j.val * 3),
          ppJoin (flattenBlock t) Fin.elim0 ⟨off + (b j).val, by have := j.isLt; have := (b j).isLt; omega⟩ = fin2One →
            (b j).val = (b' j).val := by
        intro j off h hj
        dsimp only [ppJoin] at hj
        simp only [show off + (b j).val < 3 * 3 by have := j.isLt; have := (b j).isLt; omega, ↓reduceDIte] at hj
        subst h
        rw [flattenBlock_at (by decide : 0 < 3) t j (b j), ht_sec j] at hj
        dsimp only [oneHot3Sec] at hj
        by_contra hneq; have hne' : b j ≠ (b' j : Fin 3) := fun heq => hneq (congrArg Fin.val heq)
        simp [hne', fin2Zero, fin2One] at hj
      have e0 := hc 0 0 rfl (by simpa using hnot.1)
      have e1 := hc 1 3 rfl hnot.2.1
      have e2 := hc 2 6 rfl hnot.2.2
      rw [e0, e1, e2] at hne; exact hne hsum

/-- **`8-LIN_3` is `pp`-Interpretable in `3-SAT` (`lin3_8_ppInterp_threeSat`):**
dimension-`3` one-hot encoding with `a + 1` one-hot prefix-sum blocks realizing arbitrary-arity
(`a ≤ 8`) linear equations over `ℤ/3ℤ` (matching `expanderMod3CSP`). -/
def lin3_8_ppInterp_threeSat : PPInterpWitness threeSatStruct lin3_8Struct where
  dim := 3
  dim_pos := by decide
  proj := oneHot3Proj
  sec := oneHot3Sec
  proj_sec := oneHot3Proj_sec
  domFormula := oneHot3DomFormula
  dom_spec := oneHot3DomFormula_eval
  eqFormula := oneHot3EqFormula
  eq_spec := oneHot3EqFormula_eval
  relFormula := fun r =>
    let a := (relTemplateSig (linTemplate 3 8)).arity r
    let rhs := linTemplateRhs (by decide) r
    let xPos : Fin a → Fin 3 → Fin (a * 3 + (a + 1) * 3) := fun j c => ⟨j.val * 3 + c.val, by omega⟩
    let sPos : Fin (a + 1) → Fin 3 → Fin (a * 3 + (a + 1) * 3) := fun j c =>
      ⟨a * 3 + j.val * 3 + c.val, by omega⟩
    let domAtoms : List (PPAtom (relTemplateSig threeSatTemplate) (a * 3) ((a + 1) * 3)) :=
      ((List.finRange a).flatMap fun j =>
        ((allFinTuples 3 2).filter fun b => !(oneHot3Proj b).isSome).map fun b =>
          threeSatAtom (b 0) (b 1) (b 2)
            (xPos j ⟨0, by decide⟩) (xPos j ⟨1, by decide⟩) (xPos j ⟨2, by decide⟩)) ++
      ((List.finRange (a + 1)).flatMap fun j =>
        ((allFinTuples 3 2).filter fun b => !(oneHot3Proj b).isSome).map fun b =>
          threeSatAtom (b 0) (b 1) (b 2)
            (sPos j ⟨0, by decide⟩) (sPos j ⟨1, by decide⟩) (sPos j ⟨2, by decide⟩))
    let initAtom :=
      threeSatAtom fin2Zero fin2Zero fin2Zero
        (sPos ⟨0, by omega⟩ ⟨0, by decide⟩) (sPos ⟨0, by omega⟩ ⟨0, by decide⟩) (sPos ⟨0, by omega⟩ ⟨0, by decide⟩)
    let endAtom :=
      threeSatAtom fin2Zero fin2Zero fin2Zero
        (sPos ⟨a, by omega⟩ rhs) (sPos ⟨a, by omega⟩ rhs) (sPos ⟨a, by omega⟩ rhs)
    let stepAtoms : List (PPAtom (relTemplateSig threeSatTemplate) (a * 3) ((a + 1) * 3)) :=
      (List.finRange a).flatMap fun j =>
        ((allFinTuples 3 3).filter fun b =>
          decide (((b 0).val + (b 1).val) % 3 ≠ (b 2).val)).map fun b =>
          threeSatAtom fin2One fin2One fin2One
            (sPos ⟨j.val, by omega⟩ (b 0)) (xPos j (b 1)) (sPos ⟨j.val + 1, by omega⟩ (b 2))
    { numExist := (a + 1) * 3
      atoms := initAtom :: endAtom :: (domAtoms ++ stepAtoms) }
  rel_spec := fun r t => by
    let a := (relTemplateSig (linTemplate 3 8)).arity r
    let rhs := linTemplateRhs (by decide) r
    have hrel_iff : ∀ b' : Fin a → Fin 3, lin3_8Struct.rel r b' = true ↔ finSumNat b' % 3 = rhs.val :=
      fun b' => linTemplateStruct_rel_iff (p := 3) (k := 8) (by decide) r b'
    have hdom_check : ∀ (v : Fin 3 → Fin 2),
        (∀ b ∈ (allFinTuples 3 2).filter (fun b => !(oneHot3Proj b).isSome),
          decide (v 0 ≠ b 0 ∨ v 1 ≠ b 1 ∨ v 2 ≠ b 2) = true) ↔
        (oneHot3Proj v).isSome = true := by
      intro v; constructor
      · intro hall; by_contra hnot
        have hf : (!(oneHot3Proj v).isSome) = true := by
          cases h : (oneHot3Proj v).isSome <;> simp [h] at hnot ⊢
        have htr := hall v (List.mem_filter.mpr ⟨mem_allFinTuples v, hf⟩)
        rw [decide_eq_true_eq] at htr; simp at htr
      · intro hs b hb
        have hbf : (oneHot3Proj b).isSome = false := by
          have h0 := (List.mem_filter.mp hb).2; cases h : (oneHot3Proj b).isSome <;> simp [h] at h0 ⊢
        rw [decide_eq_true_eq]; by_contra hnot; push Not at hnot
        have heq : v = b := funext fun i => by fin_cases i <;> first | exact hnot.1 | exact hnot.2.1 | exact hnot.2.2
        rw [heq, hbf] at hs; cases hs
    dsimp only [PPFormula.eval]
    constructor
    · rintro ⟨y, hy⟩
      let sBlk : Fin (a + 1) → Fin 3 → Fin 2 := fun j c =>
        y ⟨j.val * 3 + c.val, by have := j.isLt; have := c.isLt; omega⟩
      have hx_dom : ∀ j : Fin a, (oneHot3Proj (t j)).isSome = true := fun j =>
        (hdom_check (t j)).mp fun b hb => by
          have htr := hy _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
              List.mem_map.mpr ⟨b, hb, rfl⟩⟩)))))
          rw [threeSatAtom_eval] at htr
          have hfp : ∀ c : Fin 3,
              ppJoin (flattenBlock t) y
                ⟨j.val * 3 + c.val, by have := j.isLt; have := c.isLt; omega⟩ = t j c := fun c => by
            dsimp only [ppJoin, a]
            have hlt : j.val * 3 + c.val < (relTemplateSig (linTemplate 3 8)).arity r * 3 := by
              have hj := j.isLt; dsimp only [a] at hj; have := c.isLt; omega
            simp only [hlt, ↓reduceDIte]
            exact flattenBlock_at (by decide : 0 < 3) t j c
          rw [hfp ⟨0, by decide⟩, hfp ⟨1, by decide⟩, hfp ⟨2, by decide⟩] at htr; exact htr
      have hs_dom : ∀ j : Fin (a + 1), (oneHot3Proj (sBlk j)).isSome = true := fun j =>
        (hdom_check (sBlk j)).mp fun b hb => by
          have htr := hy _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
              List.mem_map.mpr ⟨b, hb, rfl⟩⟩)))))
          rw [threeSatAtom_eval] at htr
          have hfp : ∀ c : Fin 3,
              ppJoin (flattenBlock t) y
                ⟨a * 3 + j.val * 3 + c.val, by have := j.isLt; have := c.isLt; omega⟩ =
                  sBlk j c := fun c => by
            dsimp only [ppJoin, sBlk, a]
            have hnot : ¬ ((relTemplateSig (linTemplate 3 8)).arity r * 3 + j.val * 3 + c.val <
                (relTemplateSig (linTemplate 3 8)).arity r * 3) := by omega
            simp only [hnot, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
          rw [hfp ⟨0, by decide⟩, hfp ⟨1, by decide⟩, hfp ⟨2, by decide⟩] at htr; exact htr
      choose b' hb' using fun j => Option.isSome_iff_exists.mp (hx_dom j)
      choose s' hs' using fun j => Option.isSome_iff_exists.mp (hs_dom j)
      have hs0 : (s' ⟨0, by omega⟩).val = 0 := by
        have htr := hy _ List.mem_cons_self
        rw [threeSatAtom_eval, decide_eq_true_eq] at htr
        have hfp : ppJoin (flattenBlock t) y ⟨a * 3 + 0 * 3 + 0, by omega⟩ = sBlk ⟨0, by omega⟩ ⟨0, by decide⟩ := by
          dsimp only [ppJoin, sBlk, a]
          have hnot : ¬ ((relTemplateSig (linTemplate 3 8)).arity r * 3 + 0 * 3 + 0 <
              (relTemplateSig (linTemplate 3 8)).arity r * 3) := by omega
          simp only [hnot, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
        rw [hfp, (oneHot3Proj_eq_some_iff _ _).mp (hs' ⟨0, by omega⟩)] at htr
        dsimp only [oneHot3Sec] at htr
        have hne : (if (⟨0, by decide⟩ : Fin 3) = s' ⟨0, by omega⟩ then fin2One else fin2Zero) ≠ fin2Zero := by tauto
        split_ifs at hne with h
        · exact congrArg Fin.val h.symm
        · exact absurd rfl hne
      have hstep : ∀ j : Fin a, ((s' ⟨j.val, by omega⟩).val + (b' j).val) % 3 = (s' ⟨j.val + 1, by omega⟩).val := by
        intro j; by_contra hne
        let b : Fin 3 → Fin 3 := fun i =>
          match i.val with | 0 => s' ⟨j.val, by omega⟩ | 1 => b' j | _ => s' ⟨j.val + 1, by omega⟩
        have htr := hy _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
            List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨mem_allFinTuples b, decide_eq_true hne⟩, rfl⟩⟩))))
        rw [threeSatAtom_eval, decide_eq_true_eq] at htr
        have hp0 : ppJoin (flattenBlock t) y ⟨a * 3 + j.val * 3 + (b 0).val, by omega⟩ = fin2One := by
          dsimp only [ppJoin, a]
          have hnot : ¬ ((relTemplateSig (linTemplate 3 8)).arity r * 3 + j.val * 3 + (b 0).val <
              (relTemplateSig (linTemplate 3 8)).arity r * 3) := by omega
          simp only [hnot, ↓reduceDIte]
          have hidx : (⟨(relTemplateSig (linTemplate 3 8)).arity r * 3 + j.val * 3 + (b 0).val -
              (relTemplateSig (linTemplate 3 8)).arity r * 3, by omega⟩ : Fin ((a + 1) * 3)) =
              ⟨j.val * 3 + (b 0).val, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx]
          change sBlk ⟨j.val, by omega⟩ (b 0) = fin2One
          rw [(oneHot3Proj_eq_some_iff _ _).mp (hs' ⟨j.val, by omega⟩)]; simp [oneHot3Sec, b]
        have hp1 : ppJoin (flattenBlock t) y ⟨j.val * 3 + (b 1).val, by omega⟩ = fin2One := by
          dsimp only [ppJoin, a]
          have hlt : j.val * 3 + (b 1).val < (relTemplateSig (linTemplate 3 8)).arity r * 3 := by
            have hj := j.isLt; dsimp only [a] at hj; have := (b 1).isLt; omega
          simp only [hlt, ↓reduceDIte]
          rw [flattenBlock_at (by decide : 0 < 3) t j (b 1), (oneHot3Proj_eq_some_iff _ _).mp (hb' j)]
          simp [oneHot3Sec, b]
        have hp2 : ppJoin (flattenBlock t) y ⟨a * 3 + (j.val + 1) * 3 + (b 2).val, by omega⟩ = fin2One := by
          dsimp only [ppJoin, a]
          have hnot : ¬ ((relTemplateSig (linTemplate 3 8)).arity r * 3 + (j.val + 1) * 3 + (b 2).val <
              (relTemplateSig (linTemplate 3 8)).arity r * 3) := by omega
          simp only [hnot, ↓reduceDIte]
          have hidx : (⟨(relTemplateSig (linTemplate 3 8)).arity r * 3 + (j.val + 1) * 3 + (b 2).val -
              (relTemplateSig (linTemplate 3 8)).arity r * 3, by omega⟩ : Fin ((a + 1) * 3)) =
              ⟨(j.val + 1) * 3 + (b 2).val, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx]
          change sBlk ⟨j.val + 1, by omega⟩ (b 2) = fin2One
          rw [(oneHot3Proj_eq_some_iff _ _).mp (hs' ⟨j.val + 1, by omega⟩)]; simp [oneHot3Sec, b]
        rw [hp0, hp1, hp2] at htr; simp at htr
      have hind : ∀ (j : Nat) (hj : j ≤ a), (s' ⟨j, by omega⟩).val = prefixFinSum b' j hj % 3 := by
        intro j; induction j with
        | zero => intro _; exact hs0
        | succ j ih =>
            intro hj; dsimp only [prefixFinSum]
            rw [← hstep ⟨j, hj⟩, ih (Nat.le_of_succ_le hj), Nat.mod_add_mod]
      have hend : (s' ⟨a, by omega⟩).val = rhs.val := by
        have htr := hy _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [threeSatAtom_eval, decide_eq_true_eq] at htr
        have hfp : ppJoin (flattenBlock t) y ⟨a * 3 + a * 3 + rhs.val, by omega⟩ = sBlk ⟨a, by omega⟩ rhs := by
          dsimp only [ppJoin, sBlk, a]
          have hnot : ¬ ((relTemplateSig (linTemplate 3 8)).arity r * 3 +
              (relTemplateSig (linTemplate 3 8)).arity r * 3 + rhs.val <
              (relTemplateSig (linTemplate 3 8)).arity r * 3) := by omega
          simp only [hnot, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
        rw [hfp, (oneHot3Proj_eq_some_iff _ _).mp (hs' ⟨a, by omega⟩)] at htr
        dsimp only [oneHot3Sec] at htr
        have hne : (if rhs = s' ⟨a, by omega⟩ then fin2One else fin2Zero) ≠ fin2Zero := by tauto
        split_ifs at hne with h
        · exact congrArg Fin.val h.symm
        · exact absurd rfl hne
      refine ⟨b', hb', (hrel_iff b').mpr ?_⟩
      rw [← prefixFinSum_eq_finSumNat, ← hind a (le_refl a), hend]
    · rintro ⟨b', hb', hrel⟩
      have hsum := (hrel_iff b').mp hrel
      let sVal : Fin (a + 1) → Fin 3 := fun j =>
        ⟨prefixFinSum b' j.val (by omega) % 3, Nat.mod_lt _ (by decide)⟩
      let y : Fin ((a + 1) * 3) → Fin 2 := flattenBlock (fun j => oneHot3Sec (sVal j))
      have hy_at : ∀ (j : Fin (a + 1)) (c : Fin 3),
          ppJoin (flattenBlock t) y ⟨a * 3 + j.val * 3 + c.val, by have := j.isLt; have := c.isLt; omega⟩ =
            oneHot3Sec (sVal j) c := by
        intro j c; dsimp only [ppJoin, y, a]
        have hnot : ¬ ((relTemplateSig (linTemplate 3 8)).arity r * 3 + j.val * 3 + c.val <
            (relTemplateSig (linTemplate 3 8)).arity r * 3) := by omega
        simp only [hnot, ↓reduceDIte]
        have hidx : (⟨(relTemplateSig (linTemplate 3 8)).arity r * 3 + j.val * 3 + c.val -
            (relTemplateSig (linTemplate 3 8)).arity r * 3,
              by have := j.isLt; have := c.isLt; omega⟩ : Fin ((a + 1) * 3)) =
            ⟨j.val * 3 + c.val, by have := j.isLt; have := c.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx]; exact flattenBlock_at (by decide : 0 < 3) (fun j => oneHot3Sec (sVal j)) j c
      have hx_at : ∀ (j : Fin a) (c : Fin 3),
          ppJoin (flattenBlock t) y ⟨j.val * 3 + c.val, by have := j.isLt; have := c.isLt; omega⟩ =
            oneHot3Sec (b' j) c := by
        intro j c; dsimp only [ppJoin, a]
        have hlt : j.val * 3 + c.val < (relTemplateSig (linTemplate 3 8)).arity r * 3 := by
          have hj := j.isLt; dsimp only [a] at hj; have := c.isLt; omega
        simp only [hlt, ↓reduceDIte]
        rw [flattenBlock_at (by decide : 0 < 3) t j c, (oneHot3Proj_eq_some_iff _ _).mp (hb' j)]
      refine ⟨y, fun atom ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | hrest
      · rw [threeSatAtom_eval, decide_eq_true_eq]; left
        rw [hy_at ⟨0, by omega⟩ ⟨0, by decide⟩]
        have hs0 : sVal ⟨0, by omega⟩ = ⟨0, by decide⟩ := Fin.ext rfl
        rw [hs0]; decide
      · rcases List.mem_cons.mp hrest with rfl | hrest2
        · rw [threeSatAtom_eval, decide_eq_true_eq]; left
          rw [hy_at ⟨a, by omega⟩ rhs]
          have hsa : sVal ⟨a, by omega⟩ = rhs :=
            Fin.ext (by dsimp only [sVal]; rw [prefixFinSum_eq_finSumNat]; exact hsum)
          rw [hsa]; simp [oneHot3Sec, fin2One, fin2Zero]
        · rcases List.mem_append.mp hrest2 with hdom | hstep
          · rcases List.mem_append.mp hdom with hdx | hds
            · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hdx
              obtain ⟨b, hb_f, rfl⟩ := List.mem_map.mp hj
              rw [threeSatAtom_eval]
              have h := (hdom_check (oneHot3Sec (b' j))).mpr (by rw [oneHot3Proj_sec]; rfl) b hb_f
              rw [hx_at j ⟨0, by decide⟩, hx_at j ⟨1, by decide⟩, hx_at j ⟨2, by decide⟩]; exact h
            · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hds
              obtain ⟨b, hb_f, rfl⟩ := List.mem_map.mp hj
              rw [threeSatAtom_eval]
              have h := (hdom_check (oneHot3Sec (sVal j))).mpr (by rw [oneHot3Proj_sec]; rfl) b hb_f
              rw [hy_at j ⟨0, by decide⟩, hy_at j ⟨1, by decide⟩, hy_at j ⟨2, by decide⟩]; exact h
          · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hstep
            obtain ⟨b, hb_f, rfl⟩ := List.mem_map.mp hj
            have hne : ((b 0).val + (b 1).val) % 3 ≠ (b 2).val :=
              of_decide_eq_true (List.mem_filter.mp hb_f).2
            rw [threeSatAtom_eval, decide_eq_true_eq]
            have hp0 := hy_at ⟨j.val, by omega⟩ (b 0)
            have hp1 := hx_at j (b 1)
            have hp2 := hy_at ⟨j.val + 1, by omega⟩ (b 2)
            rw [hp0, hp1, hp2]
            by_contra hnot; push Not at hnot
            have e0 : b 0 = sVal ⟨j.val, by omega⟩ := by
              have h := hnot.1; dsimp only [oneHot3Sec] at h; by_contra hne0; simp [hne0, fin2Zero, fin2One] at h
            have e1 : b 1 = b' j := by
              have h := hnot.2.1; dsimp only [oneHot3Sec] at h; by_contra hne1; simp [hne1, fin2Zero, fin2One] at h
            have e2 : b 2 = sVal ⟨j.val + 1, by omega⟩ := by
              have h := hnot.2.2; dsimp only [oneHot3Sec] at h; by_contra hne2; simp [hne2, fin2Zero, fin2One] at h
            rw [e0, e1, e2] at hne
            dsimp only [sVal, prefixFinSum] at hne
            rw [Nat.mod_add_mod] at hne; exact hne rfl

/-- Helper `PPAtom` for the sole relation of `oneInThreeStruct`. -/
def oneInThreeAtom {k e : Nat} (u0 u1 u2 : Fin (k + e)) :
    PPAtom (relTemplateSig oneInThreeTemplate) k e :=
  .rel ⟨0, by decide⟩ fun i => match i.val with | 0 => u0 | 1 => u1 | _ => u2

/-- Exact semantics of `oneInThreeAtom`. -/
theorem oneInThreeAtom_eval {k e : Nat} (u0 u1 u2 : Fin (k + e)) (v : Fin (k + e) → Fin 2) :
    (oneInThreeAtom u0 u1 u2).eval oneInThreeStruct v =
      decide ((v u0).val + (v u1).val + (v u2).val = 1) := rfl

/-- Forbidden truth-assignment triple associated with relation symbol `r` of `threeSatStruct`. -/
private def threeSatForb (r : Fin (relTemplateSig threeSatTemplate).numRel) : Fin 3 → Fin 2 :=
  (allFinTuples 3 2).get ⟨r.val, by
    have hlen : (allFinTuples 3 2).length = (relTemplateSig threeSatTemplate).numRel := by decide
    omega⟩

/-- Helper: exact semantics of `threeSatStruct.rel r x`. -/
private theorem threeSat_rel_iff (r : Fin (relTemplateSig threeSatTemplate).numRel)
    (x : Fin ((relTemplateSig threeSatTemplate).arity r) → Fin 2) :
    threeSatStruct.rel r x = true ↔
      x (Fin.cast (threeSat_arity_eq r).symm 0) ≠ threeSatForb r 0 ∨
      x (Fin.cast (threeSat_arity_eq r).symm 1) ≠ threeSatForb r 1 ∨
      x (Fin.cast (threeSat_arity_eq r).symm 2) ≠ threeSatForb r 2 := by
  have h : ∀ (r' : Fin (relTemplateSig threeSatTemplate).numRel) (x0 x1 x2 : Fin 2),
      threeSatStruct.rel r' (fun i => match i.val with | 0 => x0 | 1 => x1 | _ => x2) =
        decide (x0 ≠ threeSatForb r' 0 ∨ x1 ≠ threeSatForb r' 1 ∨ x2 ≠ threeSatForb r' 2) := by
    intro r' x0 x1 x2; fin_cases r' <;> fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide
  have hx : x = fun i => match i.val with
      | 0 => x (Fin.cast (threeSat_arity_eq r).symm 0)
      | 1 => x (Fin.cast (threeSat_arity_eq r).symm 1)
      | _ => x (Fin.cast (threeSat_arity_eq r).symm 2) := funext fun i => by
    have har := threeSat_arity_eq r; have hi := i.isLt
    have h012 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases h012 with h0 | h1 | h2 <;> [simp [h0]; simp [h1]; simp [h2]] <;> congr 1 <;> exact Fin.ext (by simp [*])
  have hrel : threeSatStruct.rel r x =
      decide (x (Fin.cast (threeSat_arity_eq r).symm 0) ≠ threeSatForb r 0 ∨
        x (Fin.cast (threeSat_arity_eq r).symm 1) ≠ threeSatForb r 1 ∨
        x (Fin.cast (threeSat_arity_eq r).symm 2) ≠ threeSatForb r 2) := by
    conv_lhs => rw [hx]
    exact h r _ _ _
  exact Iff.of_eq ((congrArg (· = true) hrel).trans decide_eq_true_eq)

/-- Arity-`3` `1-in-3 SAT` `PPFormula` defining the `3-SAT` clause forbidding `forb`. -/
private def oneInThreeClauseFormula (forb : Fin 3 → Fin 2) :
    PPFormula (relTemplateSig oneInThreeTemplate) 3 :=
  let nlit (i : Fin 3) : Fin (3 + 11) :=
    if (forb i).val = 0 then ⟨5 + i.val, by omega⟩ else ⟨i.val, by omega⟩
  { numExist := 11
    atoms :=
      [ oneInThreeAtom ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩,
        oneInThreeAtom ⟨0, by decide⟩ ⟨5, by decide⟩ ⟨3, by decide⟩,
        oneInThreeAtom ⟨1, by decide⟩ ⟨6, by decide⟩ ⟨3, by decide⟩,
        oneInThreeAtom ⟨2, by decide⟩ ⟨7, by decide⟩ ⟨3, by decide⟩,
        oneInThreeAtom ⟨8, by decide⟩ (nlit 0) ⟨11, by decide⟩,
        oneInThreeAtom ⟨9, by decide⟩ (nlit 1) ⟨12, by decide⟩,
        oneInThreeAtom ⟨10, by decide⟩ (nlit 2) ⟨13, by decide⟩,
        oneInThreeAtom ⟨8, by decide⟩ ⟨9, by decide⟩ ⟨10, by decide⟩ ] }

private theorem oneInThreeClauseFormula_spec (forb x : Fin 3 → Fin 2) :
    (oneInThreeClauseFormula forb).eval oneInThreeStruct x ↔
      (x 0 ≠ forb 0 ∨ x 1 ≠ forb 1 ∨ x 2 ≠ forb 2) := by
  dsimp only [oneInThreeClauseFormula, PPFormula.eval]
  let lv (i : Fin 3) : Nat := if x i ≠ forb i then 1 else 0
  constructor
  · rintro ⟨y, hy⟩
    have evalA : ∀ u0 u1 u2 : Fin (3 + 11),
        (oneInThreeAtom u0 u1 u2).eval oneInThreeStruct (ppJoin x y) = true →
        (ppJoin x y u0).val + (ppJoin x y u1).val + (ppJoin x y u2).val = 1 :=
      fun _ _ _ h => of_decide_eq_true (by rwa [oneInThreeAtom_eval] at h)
    have h0 := evalA ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ (hy _ (by simp))
    have h1 := evalA ⟨0, by decide⟩ ⟨5, by decide⟩ ⟨3, by decide⟩ (hy _ (by simp))
    have h2 := evalA ⟨1, by decide⟩ ⟨6, by decide⟩ ⟨3, by decide⟩ (hy _ (by simp))
    have h3 := evalA ⟨2, by decide⟩ ⟨7, by decide⟩ ⟨3, by decide⟩ (hy _ (by simp))
    have h4 := evalA ⟨8, by decide⟩ (if (forb 0).val = 0 then ⟨5, by decide⟩ else ⟨0, by decide⟩)
      ⟨11, by decide⟩ (hy _ (by simp))
    have h5 := evalA ⟨9, by decide⟩ (if (forb 1).val = 0 then ⟨6, by decide⟩ else ⟨1, by decide⟩)
      ⟨12, by decide⟩ (hy _ (by simp))
    have h6 := evalA ⟨10, by decide⟩ (if (forb 2).val = 0 then ⟨7, by decide⟩ else ⟨2, by decide⟩)
      ⟨13, by decide⟩ (hy _ (by simp))
    have h7 := evalA ⟨8, by decide⟩ ⟨9, by decide⟩ ⟨10, by decide⟩ (hy _ (by simp))
    have r0 : (y 0).val + (y 0).val + (y 1).val = 1 := by simpa [ppJoin] using h0
    have r1 : (x 0).val + (y 2).val + (y 0).val = 1 := by simpa [ppJoin] using h1
    have r2 : (x 1).val + (y 3).val + (y 0).val = 1 := by simpa [ppJoin] using h2
    have r3 : (x 2).val + (y 4).val + (y 0).val = 1 := by simpa [ppJoin] using h3
    have r7 : (y 5).val + (y 6).val + (y 7).val = 1 := by simpa [ppJoin] using h7
    by_contra hnot; push Not at hnot
    have e0 := congrArg Fin.val hnot.1; have e1 := congrArg Fin.val hnot.2.1; have e2 := congrArg Fin.val hnot.2.2
    have f0 := (forb 0).isLt; have f1 := (forb 1).isLt; have f2 := (forb 2).isLt
    have g4 : (y 5).val = 0 := by
      by_cases hf : (forb 0).val = 0 <;> simp only [hf, ↓reduceIte] at h4
      · have : (y 5).val + (y 2).val + (y 8).val = 1 := by simpa [ppJoin] using h4
        omega
      · have : (y 5).val + (x 0).val + (y 8).val = 1 := by simpa [ppJoin] using h4
        omega
    have g5 : (y 6).val = 0 := by
      by_cases hf : (forb 1).val = 0 <;> simp only [hf, ↓reduceIte] at h5
      · have : (y 6).val + (y 3).val + (y 9).val = 1 := by simpa [ppJoin] using h5
        omega
      · have : (y 6).val + (x 1).val + (y 9).val = 1 := by simpa [ppJoin] using h5
        omega
    have g6 : (y 7).val = 0 := by
      by_cases hf : (forb 2).val = 0 <;> simp only [hf, ↓reduceIte] at h6
      · have : (y 7).val + (y 4).val + (y 10).val = 1 := by simpa [ppJoin] using h6
        omega
      · have : (y 7).val + (x 2).val + (y 10).val = 1 := by simpa [ppJoin] using h6
        omega
    omega
  · intro hor
    let a0 : Nat := if x 0 ≠ forb 0 then 1 else 0
    let a1 : Nat := if ¬(x 0 ≠ forb 0) ∧ x 1 ≠ forb 1 then 1 else 0
    let a2 : Nat := if ¬(x 0 ≠ forb 0) ∧ ¬(x 1 ≠ forb 1) then 1 else 0
    let y : Fin 11 → Fin 2 := fun j =>
      match j.val with
      | 0 => fin2Zero | 1 => fin2One
      | 2 => ⟨1 - (x 0).val, by omega⟩ | 3 => ⟨1 - (x 1).val, by omega⟩ | 4 => ⟨1 - (x 2).val, by omega⟩
      | 5 => ⟨a0, by dsimp only [a0]; split_ifs <;> omega⟩
      | 6 => ⟨a1, by dsimp only [a1]; split_ifs <;> omega⟩
      | 7 => ⟨a2, by dsimp only [a2]; split_ifs <;> omega⟩
      | 8 => ⟨lv 0 - a0, by dsimp only [lv, a0]; split_ifs <;> omega⟩
      | 9 => ⟨lv 1 - a1, by dsimp only [lv, a1]; split_ifs <;> omega⟩
      | _ => ⟨lv 2 - a2, by dsimp only [lv, a2]; split_ifs <;> omega⟩
    refine ⟨y, fun atom ha => ?_⟩
    have hnl : ∀ i : Fin 3, (ppJoin x y (if (forb i).val = 0 then ⟨5 + i.val, by omega⟩ else ⟨i.val, by omega⟩)).val =
        1 - lv i := fun i => by
      have hx := (x i).isLt; have hf := (forb i).isLt
      by_cases h1 : (forb i).val = 0
      · simp only [h1, ↓reduceIte, lv]
        have hyi : (ppJoin x y ⟨5 + i.val, by omega⟩).val = 1 - (x i).val := by fin_cases i <;> rfl
        rw [hyi]
        by_cases h2 : x i = forb i
        · simp only [h2, ne_eq, not_true_eq_false, ↓reduceIte]; have hv := congrArg Fin.val h2; omega
        · simp only [h2, ne_eq, not_false_eq_true, ↓reduceIte]
          have hv : (x i).val ≠ (forb i).val := fun hv => h2 (Fin.ext hv); omega
      · simp only [h1, ↓reduceIte, lv]
        have hxi : (ppJoin x y ⟨i.val, by omega⟩).val = (x i).val := by fin_cases i <;> rfl
        rw [hxi]
        by_cases h2 : x i = forb i
        · simp only [h2, ne_eq, not_true_eq_false, ↓reduceIte]; have hv := congrArg Fin.val h2; omega
        · simp only [h2, ne_eq, not_false_eq_true, ↓reduceIte]
          have hv : (x i).val ≠ (forb i).val := fun hv => h2 (Fin.ext hv); omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [oneInThreeAtom_eval, ppJoin, y, fin2Zero, fin2One]
    · simp only [oneInThreeAtom_eval, decide_eq_true_eq, ppJoin, y, fin2Zero]; simp; have := (x 0).isLt; omega
    · simp only [oneInThreeAtom_eval, decide_eq_true_eq, ppJoin, y, fin2Zero]; simp; have := (x 1).isLt; omega
    · simp only [oneInThreeAtom_eval, decide_eq_true_eq, ppJoin, y, fin2Zero]; simp; have := (x 2).isLt; omega
    · simp only [oneInThreeAtom_eval, decide_eq_true_eq]; rw [hnl 0]
      dsimp only [ppJoin, y, lv, a0]; by_cases h0 : x 0 ≠ forb 0 <;> simp [h0]
    · simp only [oneInThreeAtom_eval, decide_eq_true_eq]; rw [hnl 1]
      dsimp only [ppJoin, y, lv, a1]
      by_cases h0 : x 0 ≠ forb 0 <;> by_cases h1 : x 1 ≠ forb 1 <;> simp [h0, h1]
    · simp only [oneInThreeAtom_eval, decide_eq_true_eq]; rw [hnl 2]
      dsimp only [ppJoin, y, lv, a2]
      by_cases h0 : x 0 ≠ forb 0 <;> by_cases h1 : x 1 ≠ forb 1 <;> by_cases h2 : x 2 ≠ forb 2 <;>
        simp [h0, h1, h2] at hor ⊢
    · simp only [oneInThreeAtom_eval, decide_eq_true_eq, ppJoin, y, a0, a1, a2]
      by_cases h0 : x 0 ≠ forb 0 <;> by_cases h1 : x 1 ≠ forb 1 <;> simp [h0, h1]

/-- **`3-SAT` is `pp`-Definable in `1-in-3 SAT` without Constants (`threeSat_ppDef_oneInThree`):**
constructs `0` via `∃ u, R(z0, z0, u)`, negation via `R(x, nx, z0)`, dominance `a_i ≤ l_i` via
`∃ t_i, R(a_i, ¬l_i, t_i)`, and `R(a_0, a_1, a_2)`. -/
def threeSat_ppDef_oneInThree : PPDefWitness oneInThreeStruct threeSatStruct where
  domEq := rfl
  defs := fun r => (oneInThreeClauseFormula (threeSatForb r)).reindex (Fin.cast (threeSat_arity_eq r).symm)
  spec := fun r x => by
    simp only [Fin.cast_refl, id_eq]
    rw [threeSat_rel_iff r x, PPFormula.eval_reindex]
    exact (oneInThreeClauseFormula_spec (threeSatForb r)
      (fun i => x (Fin.cast (threeSat_arity_eq r).symm i))).symm

/-- Helper `PPAtom` for `NAE` in `addConstants nae3SatStruct`. -/
def naeAtom {k e : Nat} (u0 u1 u2 : Fin (k + e)) :
    PPAtom (addConstantsSig nae3SatSig 2) k e :=
  .rel (liftRelSym nae3SatSig 2 ⟨0, by decide⟩) fun i =>
    match i.val with | 0 => u0 | 1 => u1 | _ => u2

/-- Helper `PPAtom` for constant `c_a` in `addConstants nae3SatStruct`. -/
def naeConstAtom (a : Fin 2) {k e : Nat} (u : Fin (k + e)) :
    PPAtom (addConstantsSig nae3SatSig 2) k e :=
  .rel (constRelSym nae3SatSig a) fun _ => u

/-- Arity-`3` `addConstants nae3SatStruct` `PPFormula` defining the `3-SAT` clause forbidding `forb`. -/
private def naeClauseFormula (forb : Fin 3 → Fin 2) :
    PPFormula (addConstantsSig nae3SatSig 2) 3 :=
  let litIdx (i : Fin 3) : Fin (3 + 7) :=
    if (forb i).val = 0 then ⟨i.val, by omega⟩ else ⟨5 + i.val, by omega⟩
  { numExist := 7
    atoms :=
      [ naeConstAtom fin2Zero ⟨3, by decide⟩, naeConstAtom fin2One ⟨4, by decide⟩,
        naeAtom ⟨0, by decide⟩ ⟨5, by decide⟩ ⟨3, by decide⟩,
        naeAtom ⟨0, by decide⟩ ⟨5, by decide⟩ ⟨4, by decide⟩,
        naeAtom ⟨1, by decide⟩ ⟨6, by decide⟩ ⟨3, by decide⟩,
        naeAtom ⟨1, by decide⟩ ⟨6, by decide⟩ ⟨4, by decide⟩,
        naeAtom ⟨2, by decide⟩ ⟨7, by decide⟩ ⟨3, by decide⟩,
        naeAtom ⟨2, by decide⟩ ⟨7, by decide⟩ ⟨4, by decide⟩,
        naeAtom ⟨8, by decide⟩ ⟨9, by decide⟩ ⟨3, by decide⟩,
        naeAtom ⟨8, by decide⟩ ⟨9, by decide⟩ ⟨4, by decide⟩,
        naeAtom (litIdx 0) (litIdx 1) ⟨8, by decide⟩,
        naeAtom ⟨9, by decide⟩ (litIdx 2) ⟨3, by decide⟩ ] }

private theorem naeClauseFormula_spec (forb : Fin 3 → Fin 2)
    (x : Fin 3 → Fin (addConstants nae3SatStruct).dom) :
    (naeClauseFormula forb).eval (addConstants nae3SatStruct) x ↔
      ((x 0).val ≠ (forb 0).val ∨ (x 1).val ≠ (forb 1).val ∨ (x 2).val ≠ (forb 2).val) := by
  have hcheck : ∀ (f0 f1 f2 x0 x1 x2 : Fin 2),
      (naeClauseFormula (fun i => match i.val with | 0 => f0 | 1 => f1 | _ => f2)).evalBool
        (addConstants nae3SatStruct) (fun i => match i.val with | 0 => x0 | 1 => x1 | _ => x2) =
        decide (x0.val ≠ f0.val ∨ x1.val ≠ f1.val ∨ x2.val ≠ f2.val) := by
    intro f0 f1 f2 x0 x1 x2
    fin_cases f0 <;> fin_cases f1 <;> fin_cases f2 <;>
      fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide
  rw [← PPFormula.evalBool_eq_true_iff]
  have hf : forb = fun i => match i.val with | 0 => forb 0 | 1 => forb 1 | _ => forb 2 :=
    funext fun i => by fin_cases i <;> rfl
  have hx : x = fun i => match i.val with | 0 => x 0 | 1 => x 1 | _ => x 2 :=
    funext fun i => by fin_cases i <;> rfl
  have hval : (naeClauseFormula forb).evalBool (addConstants nae3SatStruct) x =
      decide ((x 0).val ≠ (forb 0).val ∨ (x 1).val ≠ (forb 1).val ∨ (x 2).val ≠ (forb 2).val) := by
    conv_lhs => rw [hf, hx]
    exact hcheck (forb 0) (forb 1) (forb 2) (x 0) (x 1) (x 2)
  exact Iff.of_eq ((congrArg (· = true) hval).trans decide_eq_true_eq)

/-- **`3-SAT` is `pp`-Definable in `addConstants nae3SatStruct` (`threeSat_ppDef_addConst_nae3Sat`):**
uses constants `0, 1` to express negation `NAE(x, ¬x, 0) ∧ NAE(x, ¬x, 1)` and splits the
3-clause `l₀ ∨ l₁ ∨ l₂` into `∃ y, NAE(l₀, l₁, y) ∧ NAE(¬y, l₂, 0)`. -/
def threeSat_ppDef_addConst_nae3Sat : PPDefWitness (addConstants nae3SatStruct) threeSatStruct where
  domEq := rfl
  defs := fun r => (naeClauseFormula (threeSatForb r)).reindex (Fin.cast (threeSat_arity_eq r).symm)
  spec := fun r x => by
    rw [threeSat_rel_iff r x, PPFormula.eval_reindex, naeClauseFormula_spec (threeSatForb r)]
    have hcast : ∀ a : Fin 2, (Fin.cast (show threeSatStruct.dom = (addConstants nae3SatStruct).dom from rfl) a).val =
        a.val := fun _ => rfl
    simp only [ne_eq, Fin.ext_iff, hcast]

/-- Helper `PPAtom` for edge `≠` in `addConstants (kColorStruct k hk)`. -/
def kColorNeqAtom (k : Nat) {n e : Nat} (u v : Fin (n + e)) :
    PPAtom (addConstantsSig kColorSig k) n e :=
  .rel (liftRelSym kColorSig k ⟨0, by decide⟩) fun i => if i.val = 0 then u else v

/-- Helper `PPAtom` for constant `c_a` in `addConstants (kColorStruct k hk)`. -/
def kColorConstAtom (k : Nat) (a : Fin k) {n e : Nat} (u : Fin (n + e)) :
    PPAtom (addConstantsSig kColorSig k) n e :=
  .rel (constRelSym kColorSig a) fun _ => u

/-- Exact semantics of `kColorConstAtom`. -/
private theorem kColorConstAtom_eval {k n e : Nat} (hk : 3 ≤ k) (a : Fin k) (u : Fin (n + e))
    (v : Fin (n + e) → Fin (addConstants (kColorStruct k hk)).dom) :
    (kColorConstAtom k a u).eval (addConstants (kColorStruct k hk)) v = true ↔
      (v u).val = a.val := by
  dsimp only [kColorConstAtom, PPAtom.eval, addConstants, constRelSym]
  have hnot : ¬ (kColorSig.numRel + a.val < kColorSig.numRel) := by omega
  simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, decide_eq_true_eq]
  exact Fin.ext_iff

/-- Exact semantics of `kColorNeqAtom`. -/
private theorem kColorNeqAtom_eval {k n e : Nat} (hk : 3 ≤ k) (u w : Fin (n + e))
    (v : Fin (n + e) → Fin (addConstants (kColorStruct k hk)).dom) :
    (kColorNeqAtom k u w).eval (addConstants (kColorStruct k hk)) v = true ↔
      (v u).val ≠ (v w).val := by
  dsimp only [kColorNeqAtom, PPAtom.eval, addConstants, liftRelSym]
  simp only [show (0 : Nat) < 1 by decide, ↓reduceDIte, decide_eq_true_eq, ne_eq]
  simp only [Fin.val_cast, show (0 : Fin 2).val = 0 from rfl,
    show (1 : Fin 2).val ≠ 0 from by decide, ↓reduceIte]
  exact not_congr Fin.ext_iff

/-- Arity-`3` `addConstants (kColorStruct k hk)` `PPFormula` defining the `3-SAT` clause
forbidding `forb` on `{0, 1}^3 ⊆ (Fin k)^3`. -/
private def kColorClauseFormula (k : Nat) (hk : 3 ≤ k) (forb : Fin 3 → Fin 2) :
    PPFormula (addConstantsSig kColorSig k) 3 :=
  let cIdx (j : Fin k) : Fin (3 + (k + 8)) := ⟨3 + j.val, by omega⟩
  let nxIdx (i : Fin 3) : Fin (3 + (k + 8)) := ⟨3 + k + i.val, by omega⟩
  let litIdx (i : Fin 3) : Fin (3 + (k + 8)) := if (forb i).val = 0 then ⟨i.val, by omega⟩ else nxIdx i
  let u1 : Fin (3 + (k + 8)) := ⟨3 + k + 3, by omega⟩
  let v1 : Fin (3 + (k + 8)) := ⟨3 + k + 4, by omega⟩
  let w1 : Fin (3 + (k + 8)) := ⟨3 + k + 5, by omega⟩
  let u2 : Fin (3 + (k + 8)) := ⟨3 + k + 6, by omega⟩
  let v2 : Fin (3 + (k + 8)) := ⟨3 + k + 7, by omega⟩
  let constAtoms := (List.finRange k).map fun j => kColorConstAtom k j (cIdx j)
  let boolVerts : List (Fin (3 + (k + 8))) :=
    [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, nxIdx 0, nxIdx 1, nxIdx 2, w1]
  let boolAtoms := boolVerts.flatMap fun u =>
    ((List.finRange k).filter fun j => decide (2 ≤ j.val)).map fun j => kColorNeqAtom k u (cIdx j)
  let triVerts : List (Fin (3 + (k + 8))) := [u1, v1, u2, v2]
  let triAtoms := triVerts.flatMap fun u =>
    ((List.finRange k).filter fun j => decide (3 ≤ j.val)).map fun j => kColorNeqAtom k u (cIdx j)
  let negAtoms := (List.finRange 3).map fun i => kColorNeqAtom k ⟨i.val, by omega⟩ (nxIdx i)
  let gateAtoms : List (PPAtom (addConstantsSig kColorSig k) 3 (k + 8)) :=
    [ kColorNeqAtom k (litIdx 0) u1, kColorNeqAtom k (litIdx 1) v1,
      kColorNeqAtom k u1 v1, kColorNeqAtom k u1 w1, kColorNeqAtom k v1 w1,
      kColorNeqAtom k w1 u2, kColorNeqAtom k (litIdx 2) v2,
      kColorNeqAtom k u2 v2, kColorNeqAtom k u2 (cIdx ⟨1, by omega⟩),
      kColorNeqAtom k v2 (cIdx ⟨1, by omega⟩) ]
  { numExist := k + 8
    atoms := constAtoms ++ boolAtoms ++ triAtoms ++ negAtoms ++ gateAtoms }

private theorem kColorClauseFormula_spec (k : Nat) (hk : 3 ≤ k) (forb : Fin 3 → Fin 2)
    (x : Fin 3 → Fin (addConstants (kColorStruct k hk)).dom) :
    (kColorClauseFormula k hk forb).eval (addConstants (kColorStruct k hk)) x ↔
      ∃ b : Fin 3 → Fin 2, (∀ i, (x i).val = (b i).val) ∧
        (b 0 ≠ forb 0 ∨ b 1 ≠ forb 1 ∨ b 2 ≠ forb 2) := by
  have hdomk : (addConstants (kColorStruct k hk)).dom = k := rfl
  let c0 : Fin (addConstants (kColorStruct k hk)).dom := ⟨0, by omega⟩
  let c1 : Fin (addConstants (kColorStruct k hk)).dom := ⟨1, by omega⟩
  let c2 : Fin (addConstants (kColorStruct k hk)).dom := ⟨2, by omega⟩
  have hconst_eval := fun (j : Fin k) v =>
    kColorConstAtom_eval (n := 3) (e := k + 8) hk j ⟨3 + j.val, by omega⟩ v
  have hneq_eval := fun u w v => kColorNeqAtom_eval (n := 3) (e := k + 8) hk u w v
  dsimp only [kColorClauseFormula, PPFormula.eval]
  constructor
  · rintro ⟨y, hy⟩
    have hcy : ∀ j : Fin k, (y ⟨j.val, by omega⟩).val = j.val := fun j => by
      have h := (hconst_eval j _).mp (hy _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))))))
      dsimp only [ppJoin] at h; have hnot : ¬ (3 + j.val < 3) := by omega
      simp only [hnot, ↓reduceDIte] at h
      simpa using h
    have hpc : ∀ j : Fin k, (ppJoin x y ⟨3 + j.val, by omega⟩).val = j.val := fun j => by
      dsimp only [ppJoin]; have : ¬ (3 + j.val < 3) := by omega
      simp only [this, ↓reduceDIte]; simpa using hcy j
    have hbool_lt : ∀ u ∈ ([⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
        ⟨3 + k + 0, by omega⟩, ⟨3 + k + 1, by omega⟩, ⟨3 + k + 2, by omega⟩,
        ⟨3 + k + 5, by omega⟩] : List (Fin (3 + (k + 8)))), (ppJoin x y u).val < 2 := by
      intro u hu; by_contra hge; push Not at hge
      let vj : Fin k := ⟨(ppJoin x y u).val, by have := (ppJoin x y u).isLt; omega⟩
      have h := (hneq_eval _ _ _).mp (hy _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu,
          List.mem_map.mpr ⟨vj, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hge⟩, rfl⟩⟩))))))
      exact h (hpc vj).symm
    have htri_lt : ∀ u ∈ ([⟨3 + k + 3, by omega⟩, ⟨3 + k + 4, by omega⟩,
        ⟨3 + k + 6, by omega⟩, ⟨3 + k + 7, by omega⟩] : List (Fin (3 + (k + 8)))),
        (ppJoin x y u).val < 3 := by
      intro u hu; by_contra hge; push Not at hge
      let vj : Fin k := ⟨(ppJoin x y u).val, by have := (ppJoin x y u).isLt; omega⟩
      have h := (hneq_eval _ _ _).mp (hy _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu,
          List.mem_map.mpr ⟨vj, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hge⟩, rfl⟩⟩)))))
      exact h (hpc vj).symm
    have hx_lt : ∀ i : Fin 3, (x i).val < 2 := fun i => by
      have hm : (⟨i.val, by omega⟩ : Fin (3 + (k + 8))) ∈
          ([⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
            ⟨3 + k + 0, by omega⟩, ⟨3 + k + 1, by omega⟩, ⟨3 + k + 2, by omega⟩,
            ⟨3 + k + 5, by omega⟩] : List (Fin (3 + (k + 8)))) := by fin_cases i <;> simp
      simpa [ppJoin] using hbool_lt ⟨i.val, by omega⟩ hm
    let b : Fin 3 → Fin 2 := fun i => ⟨(x i).val, hx_lt i⟩
    refine ⟨b, fun _ => rfl, ?_⟩
    have hneg_i : ∀ i : Fin 3, (y ⟨k + i.val, by omega⟩).val = 1 - (x i).val := fun i => by
      have h := (hneq_eval _ _ _).mp (hy _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))))
      have hpx : (ppJoin x y ⟨i.val, by omega⟩).val = (x i).val := by simp [ppJoin]
      have hpy : (ppJoin x y ⟨3 + k + i.val, by omega⟩).val = (y ⟨k + i.val, by omega⟩).val := by
        dsimp only [ppJoin]; have : ¬ (3 + k + i.val < 3) := by omega
        simp only [this, ↓reduceDIte]; congr 2; apply Fin.ext; dsimp only; omega
      rw [hpx, hpy] at h
      have hlt : (y ⟨k + i.val, by omega⟩).val < 2 := by
        have hm : (⟨3 + k + i.val, by omega⟩ : Fin (3 + (k + 8))) ∈
            ([⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
              ⟨3 + k + 0, by omega⟩, ⟨3 + k + 1, by omega⟩, ⟨3 + k + 2, by omega⟩,
              ⟨3 + k + 5, by omega⟩] : List (Fin (3 + (k + 8)))) := by fin_cases i <;> simp
        have hb := hbool_lt _ hm; rwa [hpy] at hb
      have := hx_lt i; omega
    by_contra hnot; push Not at hnot
    have e0 : (x 0).val = (forb 0).val := congrArg Fin.val hnot.1
    have e1 : (x 1).val = (forb 1).val := congrArg Fin.val hnot.2.1
    have e2 : (x 2).val = (forb 2).val := congrArg Fin.val hnot.2.2
    have hlit0 : ∀ i : Fin 3, (x i).val = (forb i).val →
        (ppJoin x y (if (forb i).val = 0 then ⟨i.val, by omega⟩ else ⟨3 + k + i.val, by omega⟩)).val = 0 := by
      intro i hei; have hni := hneg_i i; have hfi := (forb i).isLt; have hi := i.isLt
      split_ifs with h
      · simp [ppJoin, hei, h]
      · dsimp only [ppJoin]; have : ¬ (3 + k + i.val < 3) := by omega
        simp only [this, ↓reduceDIte]
        have hidx : (⟨3 + k + i.val - 3, by have := i.isLt; omega⟩ : Fin (k + 8)) = ⟨k + i.val, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx]; omega
    let l0 : Fin (3 + (k + 8)) := if (forb 0).val = 0 then ⟨0, by omega⟩ else ⟨3 + k + 0, by omega⟩
    let l1 : Fin (3 + (k + 8)) := if (forb 1).val = 0 then ⟨1, by omega⟩ else ⟨3 + k + 1, by omega⟩
    let l2 : Fin (3 + (k + 8)) := if (forb 2).val = 0 then ⟨2, by omega⟩ else ⟨3 + k + 2, by omega⟩
    have hl0 : (ppJoin x y l0).val = 0 := hlit0 0 e0
    have hl1 : (ppJoin x y l1).val = 0 := hlit0 1 e1
    have hl2 : (ppJoin x y l2).val = 0 := hlit0 2 e2
    have hgm : ∀ u w : Fin (3 + (k + 8)),
        kColorNeqAtom k u w ∈
          [ kColorNeqAtom k l0 ⟨3 + k + 3, by omega⟩, kColorNeqAtom k l1 ⟨3 + k + 4, by omega⟩,
            kColorNeqAtom k ⟨3 + k + 3, by omega⟩ ⟨3 + k + 4, by omega⟩,
            kColorNeqAtom k ⟨3 + k + 3, by omega⟩ ⟨3 + k + 5, by omega⟩,
            kColorNeqAtom k ⟨3 + k + 4, by omega⟩ ⟨3 + k + 5, by omega⟩,
            kColorNeqAtom k ⟨3 + k + 5, by omega⟩ ⟨3 + k + 6, by omega⟩,
            kColorNeqAtom k l2 ⟨3 + k + 7, by omega⟩,
            kColorNeqAtom k ⟨3 + k + 6, by omega⟩ ⟨3 + k + 7, by omega⟩,
            kColorNeqAtom k ⟨3 + k + 6, by omega⟩ ⟨3 + 1, by omega⟩,
            kColorNeqAtom k ⟨3 + k + 7, by omega⟩ ⟨3 + 1, by omega⟩ ] →
        (ppJoin x y u).val ≠ (ppJoin x y w).val :=
      fun u w hm => (hneq_eval u w _).mp (hy _ (List.mem_append_right _ hm))
    have hg0 := hgm l0 ⟨3 + k + 3, by omega⟩ (by simp)
    have hg1 := hgm l1 ⟨3 + k + 4, by omega⟩ (by simp)
    have hg2 := hgm ⟨3 + k + 3, by omega⟩ ⟨3 + k + 4, by omega⟩ (by simp)
    have hg3 := hgm ⟨3 + k + 3, by omega⟩ ⟨3 + k + 5, by omega⟩ (by simp)
    have hg4 := hgm ⟨3 + k + 4, by omega⟩ ⟨3 + k + 5, by omega⟩ (by simp)
    have hg5 := hgm ⟨3 + k + 5, by omega⟩ ⟨3 + k + 6, by omega⟩ (by simp)
    have hg6 := hgm l2 ⟨3 + k + 7, by omega⟩ (by simp)
    have hg7 := hgm ⟨3 + k + 6, by omega⟩ ⟨3 + k + 7, by omega⟩ (by simp)
    have hg8 := hgm ⟨3 + k + 6, by omega⟩ ⟨3 + 1, by omega⟩ (by simp)
    have hg9 := hgm ⟨3 + k + 7, by omega⟩ ⟨3 + 1, by omega⟩ (by simp)
    have hc1v : (ppJoin x y ⟨3 + 1, by omega⟩).val = 1 := hpc ⟨1, by omega⟩
    rw [hc1v] at hg8 hg9
    have hu1 := htri_lt ⟨3 + k + 3, by omega⟩ (by simp); have hv1 := htri_lt ⟨3 + k + 4, by omega⟩ (by simp)
    have hw1 := hbool_lt ⟨3 + k + 5, by omega⟩ (by simp); have hu2 := htri_lt ⟨3 + k + 6, by omega⟩ (by simp)
    have hv2 := htri_lt ⟨3 + k + 7, by omega⟩ (by simp); omega
  · rintro ⟨b, hxb, hor⟩
    let gvals : Fin 5 → Fin (addConstants (kColorStruct k hk)).dom :=
      if b 0 ≠ forb 0 then fun i => match i.val with | 0 => c0 | 1 => c2 | 2 => c1 | 3 => c0 | _ => c2
      else if b 1 ≠ forb 1 then fun i => match i.val with | 0 => c2 | 1 => c0 | 2 => c1 | 3 => c0 | _ => c2
      else fun i => match i.val with | 0 => c1 | 1 => c2 | 2 => c0 | 3 => c2 | _ => c0
    let y : Fin (k + 8) → Fin (addConstants (kColorStruct k hk)).dom := fun j =>
      if hj : j.val < k then ⟨j.val, by omega⟩
      else if j.val = k then ⟨1 - (b 0).val, by omega⟩
      else if j.val = k + 1 then ⟨1 - (b 1).val, by omega⟩
      else if j.val = k + 2 then ⟨1 - (b 2).val, by omega⟩
      else gvals ⟨j.val - (k + 3), by omega⟩
    have hy_c : ∀ j : Fin k, (ppJoin x y ⟨3 + j.val, by omega⟩).val = j.val := fun j => by
      dsimp only [ppJoin]; have : ¬ (3 + j.val < 3) := by omega
      simp only [this, ↓reduceDIte, y]
      have hlt : 3 + j.val - 3 < k := by omega
      simp only [hlt, ↓reduceDIte]; omega
    have hy_nx : ∀ i : Fin 3, (ppJoin x y ⟨3 + k + i.val, by omega⟩).val = 1 - (b i).val := fun i => by
      dsimp only [ppJoin]; have : ¬ (3 + k + i.val < 3) := by omega
      simp only [this, ↓reduceDIte, y]
      have hge : ¬ (3 + k + i.val - 3 < k) := by omega
      simp only [hge, ↓reduceDIte]
      fin_cases i <;> (dsimp only; split_ifs <;> first | omega | rfl)
    have hy_g : ∀ m : Fin 5, ppJoin x y ⟨3 + k + 3 + m.val, by omega⟩ = gvals m := fun m => by
      dsimp only [ppJoin]; have : ¬ (3 + k + 3 + m.val < 3) := by omega
      simp only [this, ↓reduceDIte, y]
      have h1 : ¬ (3 + k + 3 + m.val - 3 < k) := by omega
      have h2 : 3 + k + 3 + m.val - 3 ≠ k := by omega
      have h3 : 3 + k + 3 + m.val - 3 ≠ k + 1 := by omega
      have h4 : 3 + k + 3 + m.val - 3 ≠ k + 2 := by omega
      simp only [h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte]
      congr 1; apply Fin.ext; dsimp only; omega
    have hg0 : (ppJoin x y ⟨3 + k + 3, by omega⟩).val = if b 0 ≠ forb 0 then 0 else if b 1 ≠ forb 1 then 2 else 1 := by
      refine (congrArg Fin.val (hy_g ⟨0, by decide⟩)).trans ?_; dsimp only [gvals]; split_ifs <;> rfl
    have hg1 : (ppJoin x y ⟨3 + k + 4, by omega⟩).val = if b 0 ≠ forb 0 then 2 else if b 1 ≠ forb 1 then 0 else 2 := by
      refine (congrArg Fin.val (hy_g ⟨1, by decide⟩)).trans ?_; dsimp only [gvals]; split_ifs <;> rfl
    have hg2 : (ppJoin x y ⟨3 + k + 5, by omega⟩).val = if b 0 ≠ forb 0 then 1 else if b 1 ≠ forb 1 then 1 else 0 := by
      refine (congrArg Fin.val (hy_g ⟨2, by decide⟩)).trans ?_; dsimp only [gvals]; split_ifs <;> rfl
    have hg3 : (ppJoin x y ⟨3 + k + 6, by omega⟩).val = if b 0 ≠ forb 0 then 0 else if b 1 ≠ forb 1 then 0 else 2 := by
      refine (congrArg Fin.val (hy_g ⟨3, by decide⟩)).trans ?_; dsimp only [gvals]; split_ifs <;> rfl
    have hg4 : (ppJoin x y ⟨3 + k + 7, by omega⟩).val = if b 0 ≠ forb 0 then 2 else if b 1 ≠ forb 1 then 2 else 0 := by
      refine (congrArg Fin.val (hy_g ⟨4, by decide⟩)).trans ?_; dsimp only [gvals]; split_ifs <;> rfl
    have hy_lit : ∀ i : Fin 3,
        (ppJoin x y (if (forb i).val = 0 then ⟨i.val, by omega⟩ else ⟨3 + k + i.val, by omega⟩)).val =
          if b i ≠ forb i then 1 else 0 := fun i => by
      have hnx := hy_nx i; have hbi := (b i).isLt; have hfi := (forb i).isLt; have hxi := hxb i
      split_ifs with h1 h2 h3
      · have : (b i).val ≠ (forb i).val := fun h => h2 (Fin.ext h)
        simp [ppJoin, hxi]; omega
      · push Not at h2; have := congrArg Fin.val h2; simp [ppJoin, hxi]; omega
      · have : (b i).val ≠ (forb i).val := fun h => h3 (Fin.ext h)
        rw [hnx]; omega
      · push Not at h3; have := congrArg Fin.val h3; rw [hnx]; omega
    refine ⟨y, fun atom ha => ?_⟩
    rcases List.mem_append.mp ha with h1234 | hgate
    · rcases List.mem_append.mp h1234 with h123 | hneg
      · rcases List.mem_append.mp h123 with h12 | htri
        · rcases List.mem_append.mp h12 with hcon | hbool
          · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hcon; exact (hconst_eval j _).mpr (hy_c j)
          · obtain ⟨u, hu, hu2⟩ := List.mem_flatMap.mp hbool
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu2
            have hj2 : 2 ≤ j.val := of_decide_eq_true (List.mem_filter.mp hj).2
            rw [hneq_eval, hy_c j]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · have := hxb 0; have := (b 0).isLt; simp [ppJoin]; omega
            · have := hxb 1; have := (b 1).isLt; simp [ppJoin]; omega
            · have := hxb 2; have := (b 2).isLt; simp [ppJoin]; omega
            · have := hy_nx 0; omega
            · have := hy_nx 1; omega
            · have := hy_nx 2; omega
            · rw [hg2]; split_ifs <;> omega
        · obtain ⟨u, hu, hu2⟩ := List.mem_flatMap.mp htri
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu2
          have hj3 : 3 ≤ j.val := of_decide_eq_true (List.mem_filter.mp hj).2
          rw [hneq_eval, hy_c j]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · rw [hg0]; split_ifs <;> omega
          · rw [hg1]; split_ifs <;> omega
          · rw [hg3]; split_ifs <;> omega
          · rw [hg4]; split_ifs <;> omega
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hneg
        rw [hneq_eval, hy_nx i]; have := hxb i; have := (b i).isLt; simp [ppJoin]; omega
    · have hl0 := hy_lit 0; have hl1 := hy_lit 1; have hl2 := hy_lit 2
      have hc1v : (ppJoin x y ⟨3 + 1, by omega⟩).val = 1 := hy_c ⟨1, by omega⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hgate
      rcases hgate with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [hneq_eval]; (try rw [hg0]); (try rw [hg1]); (try rw [hg2]); (try rw [hg3]); (try rw [hg4])
         (try rw [hc1v]); (try rw [hl0]); (try rw [hl1]); (try rw [hl2])
         split_ifs <;> omega)

/-- Unary `PPFormula` restricting a vertex of `addConstants (kColorStruct k hk)` to `{0, 1}`. -/
private def kColorDomFormula (k : Nat) : PPFormula (addConstantsSig kColorSig k) 1 where
  numExist := k
  atoms :=
    ((List.finRange k).map fun a => kColorConstAtom k a ⟨1 + a.val, by omega⟩) ++
    (((List.finRange k).filter fun a => decide (2 ≤ a.val)).map fun a =>
      kColorNeqAtom k ⟨0, by omega⟩ ⟨1 + a.val, by omega⟩)

private theorem kColorDomFormula_spec (k : Nat) (hk : 3 ≤ k)
    (t : Fin 1 → Fin (addConstants (kColorStruct k hk)).dom) :
    (kColorDomFormula k).eval (addConstants (kColorStruct k hk)) t ↔ (t 0).val < 2 := by
  have hdomk : (addConstants (kColorStruct k hk)).dom = k := rfl
  dsimp only [kColorDomFormula, PPFormula.eval]
  constructor
  · rintro ⟨y, hy⟩
    have hcy : ∀ a : Fin k, (y a).val = a.val := fun a => by
      have h := (kColorConstAtom_eval hk a _ _).mp (hy _ (List.mem_append_left _
        (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩)))
      dsimp only [ppJoin] at h; have hnot : ¬ (1 + a.val < 1) := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta] at h; exact h
    by_contra hge; push Not at hge
    let t0 : Fin k := ⟨(t 0).val, by have := (t 0).isLt; omega⟩
    have h := (kColorNeqAtom_eval hk _ _ _).mp (hy _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨t0, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hge⟩, rfl⟩)))
    have hp0 : (ppJoin t y ⟨0, by omega⟩).val = (t 0).val := by simp [ppJoin]
    have hp1 : (ppJoin t y ⟨1 + t0.val, by omega⟩).val = t0.val := by
      dsimp only [ppJoin]; have hnot : ¬ (1 + t0.val < 1) := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]; exact hcy t0
    exact h (hp0.trans hp1.symm)
  · intro hlt
    refine ⟨fun a => ⟨a.val, by omega⟩, fun atom ha => ?_⟩
    rcases List.mem_append.mp ha with hc | hne
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
      rw [kColorConstAtom_eval]; dsimp only [ppJoin]; have hnot : ¬ (1 + a.val < 1) := by omega
      simp [hnot]
    · obtain ⟨a, ha_f, rfl⟩ := List.mem_map.mp hne
      have ha2 : 2 ≤ a.val := of_decide_eq_true (List.mem_filter.mp ha_f).2
      rw [kColorNeqAtom_eval]; dsimp only [ppJoin]; have hnot : ¬ (1 + a.val < 1) := by omega
      simp only [show (0 : Nat) < 1 by decide, hnot, ↓reduceDIte]
      have : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 := rfl
      rw [this]; omega

/-- **`3-SAT` is `pp`-Interpretable in `addConstants (kColorStruct k hk)` (`threeSat_ppInterp_addConst_kColor`):**
dimension-`1` interpretation on domain `{0, 1} ⊆ Fin k` (`k ≥ 3`) using `k` constant vertices,
`3` negation vertices, and a `5`-vertex two-stage `3-Coloring` OR-gate gadget restricted to `{0, 1, 2}`. -/
def threeSat_ppInterp_addConst_kColor (k : Nat) (hk : 3 ≤ k) :
    PPInterpWitness (addConstants (kColorStruct k hk)) threeSatStruct where
  dim := 1
  dim_pos := Nat.zero_lt_one
  proj := fun t => if h : (t 0).val < 2 then some ⟨(t 0).val, h⟩ else none
  sec := fun b _ => ⟨b.val, by have hb := b.isLt; change b.val < 2 at hb; change b.val < k; omega⟩
  proj_sec := fun b => by have hb : b.val < 2 := b.isLt; simp only [hb, ↓reduceDIte, Fin.eta]
  domFormula := kColorDomFormula k
  dom_spec := fun t => by
    rw [kColorDomFormula_spec k hk t]
    by_cases h : (t 0).val < 2 <;> simp [h]
  eqFormula :=
    ((kColorDomFormula k).reindex fun _ => ⟨0, by decide⟩).conj
      { numExist := 0, atoms := [.eq ⟨0, by decide⟩ ⟨1, by decide⟩] }
  eq_spec := fun t => by
    have hf0 : flattenBlock t (⟨0, by decide⟩ : Fin (2 * 1)) = t ⟨0, by decide⟩ 0 := by
      simpa using flattenBlock_at Nat.zero_lt_one t ⟨0, by decide⟩ 0
    have hf1 : flattenBlock t (⟨1, by decide⟩ : Fin (2 * 1)) = t ⟨1, by decide⟩ 0 := by
      simpa using flattenBlock_at Nat.zero_lt_one t ⟨1, by decide⟩ 0
    rw [PPFormula.eval_conj, PPFormula.eval_reindex, kColorDomFormula_spec k hk]
    have heq_f : (PPFormula.mk 0 [.eq ⟨0, by decide⟩ ⟨1, by decide⟩]).eval
        (addConstants (kColorStruct k hk)) (flattenBlock t) ↔ t ⟨0, by decide⟩ 0 = t ⟨1, by decide⟩ 0 := by
      dsimp only [PPFormula.eval]
      constructor
      · rintro ⟨_, hy⟩; have h := hy _ List.mem_cons_self
        dsimp only [PPAtom.eval, ppJoin] at h
        simp only [show (0 : Nat) < 2 * 1 by decide, show (1 : Nat) < 2 * 1 by decide, ↓reduceDIte,
          decide_eq_true_eq] at h
        rwa [hf0, hf1] at h
      · intro heq; refine ⟨Fin.elim0, fun a ha => ?_⟩; obtain rfl := List.mem_singleton.mp ha
        dsimp only [PPAtom.eval, ppJoin]
        simp only [show (0 : Nat) < 2 * 1 by decide, show (1 : Nat) < 2 * 1 by decide, ↓reduceDIte,
          decide_eq_true_eq]
        exact hf0.trans (heq.trans hf1.symm)
    rw [hf0, heq_f]
    constructor
    · rintro ⟨hlt, heq⟩
      refine ⟨⟨(t ⟨0, by decide⟩ 0).val, hlt⟩, ?_, ?_⟩
      · simp only [hlt, ↓reduceDIte]
      · rw [← heq]; simp only [hlt, ↓reduceDIte]
    · rintro ⟨b', h0, h1⟩
      by_cases hlt0 : (t ⟨0, by decide⟩ 0).val < 2
      · simp only [hlt0, ↓reduceDIte] at h0; injection h0 with hb0
        by_cases hlt1 : (t ⟨1, by decide⟩ 0).val < 2
        · simp only [hlt1, ↓reduceDIte] at h1; injection h1 with hb1
          exact ⟨hlt0, Fin.ext ((congrArg Fin.val hb0).trans (congrArg Fin.val hb1).symm)⟩
        · simp only [hlt1, ↓reduceDIte] at h1; cases h1
      · simp only [hlt0, ↓reduceDIte] at h0; cases h0
  relFormula := fun r =>
    (kColorClauseFormula k hk (threeSatForb r)).reindex
      (Fin.cast (by rw [Nat.mul_one]; exact (threeSat_arity_eq r).symm))
  rel_spec := fun r t => by
    have har := threeSat_arity_eq r
    rw [PPFormula.eval_reindex, kColorClauseFormula_spec k hk (threeSatForb r)]
    have hflat : ∀ i : Fin 3,
        flattenBlock t (Fin.cast (by rw [Nat.mul_one]; exact har.symm) i) =
          t (Fin.cast har.symm i) 0 := fun i => by
      have hcast : (Fin.cast (by rw [Nat.mul_one]; exact har.symm) i :
          Fin ((relTemplateSig threeSatTemplate).arity r * 1)) =
          ⟨(Fin.cast har.symm i).val * 1 + (⟨0, Nat.zero_lt_one⟩ : Fin 1).val, by
            have := (Fin.cast har.symm i).isLt; omega⟩ := Fin.ext (by simp)
      rw [hcast]
      exact flattenBlock_at Nat.zero_lt_one t (Fin.cast har.symm i) ⟨0, Nat.zero_lt_one⟩
    constructor
    · rintro ⟨b, hxb, hor⟩
      let b' : Fin ((relTemplateSig threeSatTemplate).arity r) → Fin 2 :=
        fun j => b (Fin.cast har j)
      refine ⟨b', fun j => ?_, (threeSat_rel_iff r b').mpr ?_⟩
      · have hj := hxb (Fin.cast har j)
        rw [hflat (Fin.cast har j)] at hj
        have hcast : Fin.cast har.symm (Fin.cast har j) = j := Fin.ext rfl
        rw [hcast] at hj
        have hlt : (t j 0).val < 2 := by rw [hj]; exact (b (Fin.cast har j)).isLt
        simp only [hlt, ↓reduceDIte]; congr 1; exact Fin.ext hj
      · simpa [b'] using hor
    · rintro ⟨b', hb', hrel⟩
      have hor := (threeSat_rel_iff r b').mp hrel
      refine ⟨fun i => b' (Fin.cast har.symm i), fun i => ?_, hor⟩
      rw [hflat i]
      have hbi := hb' (Fin.cast har.symm i)
      by_cases hlt : (t (Fin.cast har.symm i) 0).val < 2
      · simp only [hlt, ↓reduceDIte] at hbi; injection hbi with heq; exact congrArg Fin.val heq
      · simp only [hlt, ↓reduceDIte] at hbi; cases hbi

/-- `8-LIN_2` is `pp`-definable in `3-SAT`. -/
theorem lin2_8_hasPPDef_threeSat : HasPPDef threeSatStruct lin2_8Struct := ⟨lin2_8_ppDef_threeSat⟩
/-- `8-LIN_3` is `pp`-interpretable in `3-SAT`. -/
theorem lin3_8_hasPPInterp_threeSat : HasPPInterp threeSatStruct lin3_8Struct := ⟨lin3_8_ppInterp_threeSat⟩
/-- `3-SAT` is `pp`-definable in `1-in-3 SAT` without constants. -/
theorem threeSat_hasPPDef_oneInThree : HasPPDef oneInThreeStruct threeSatStruct := ⟨threeSat_ppDef_oneInThree⟩
/-- `3-SAT` is `pp`-definable in `NAE-3-SAT` with constants. -/
theorem threeSat_hasPPDef_addConst_nae3Sat : HasPPDef (addConstants nae3SatStruct) threeSatStruct :=
  ⟨threeSat_ppDef_addConst_nae3Sat⟩
/-- `3-SAT` is `pp`-interpretable in `k-Coloring` with constants for every `k ≥ 3`. -/
theorem threeSat_hasPPInterp_addConst_kColor (k : Nat) (hk : 3 ≤ k) :
    HasPPInterp (addConstants (kColorStruct k hk)) threeSatStruct :=
  ⟨threeSat_ppInterp_addConst_kColor k hk⟩
/-- `3-SAT` is `pp`-interpretable in `3-Coloring` with constants. -/
theorem threeSat_hasPPInterp_addConst_threeColor :
    HasPPInterp (addConstants threeColorStruct) threeSatStruct :=
  threeSat_hasPPInterp_addConst_kColor 3 (le_refl 3)

/-! ## Section 4: `cspToCNF` ↔ `cspCNF`/`cspPolySys` Bridge & All-Field `Ω(n)` Lower Bounds -/

/-- Every `AlgNSRefutation R axioms` converts to a `PCProof R axioms` of degree `≤ π.deg`. -/
theorem algNS_to_pc_deg_le {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : AlgNSRefutation R axioms) :
    ∃ π' : PCProof R axioms, π'.deg ≤ π.deg := by
  have hns : NSDerivesAtDeg R axioms π.deg 1 :=
    algNSRefutation_iff_nsDerives_one.mp ⟨π, le_refl π.deg⟩
  obtain ⟨steps, hlast, hdeg⟩ := pcDerives_of_nsDerives hns
  refine ⟨⟨steps, hlast⟩, ?_⟩
  dsimp only [PCProof.deg]
  have hfold : ∀ (xs : List Nat) (init : Nat),
      init ≤ π.deg → (∀ x ∈ xs, x ≤ π.deg) → xs.foldl max init ≤ π.deg := by
    intro xs; induction xs with
    | nil => intro init hi _; exact hi
    | cons x rest ih =>
        intro init hi hx
        simp only [List.foldl_cons]
        exact ih (max init x) (max_le hi (hx x List.mem_cons_self))
          fun y hy => hx y (List.mem_cons_of_mem x hy)
  exact hfold _ 0 (Nat.zero_le _) fun d hd => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
    exact hdeg q hq

/-- Every clause of `cspCNF (cspInstToStruct hn I) (relTemplateToStruct hd Γ)` is literally
a member of `cspToCNF I`. -/
theorem cspCNF_subset_cspToCNF {d n : Nat} {Γ : RelTemplate d}
    (hd : 0 < d) (hn : 0 < n) (I : CSPInstance Γ n) :
    ∀ c ∈ cspCNF (cspInstToStruct hn I) (relTemplateToStruct hd Γ), c ∈ cspToCNF I := by
  intro c hc
  dsimp only [cspCNF] at hc
  rcases List.mem_append.mp hc with h12 | hrel
  · rcases List.mem_append.mp h12 with hdom | huniq
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hdom
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩))
    · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp huniq
      obtain ⟨a₁, _, ha₁⟩ := List.mem_flatMap.mp hv
      obtain ⟨a₂, _, ha₂⟩ := List.mem_filterMap.mp ha₁
      split_ifs at ha₂ with hlt
      · injection ha₂ with rfl
        have hne : a₁ ≠ a₂ := fun h => by subst h; omega
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        refine List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩
        refine List.mem_flatMap.mpr ⟨a₁, List.mem_finRange a₁, ?_⟩
        exact List.mem_map.mpr ⟨a₂,
          List.mem_filter.mpr ⟨List.mem_finRange a₂, decide_eq_true hne⟩, rfl⟩
  · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hrel
    obtain ⟨t, ht_f, ht⟩ := List.mem_flatMap.mp hr
    obtain ⟨b, hb_f, rfl⟩ := List.mem_map.mp ht
    have hA : (cspInstToStruct hn I).rel r t = true := (List.mem_filter.mp ht_f).2
    have hB : (!(relTemplateToStruct hd Γ).rel r b) = true := (List.mem_filter.mp hb_f).2
    obtain ⟨con, hcon, heq, rfl⟩ := (cspInstToStruct_rel_iff hn I r t).mp hA
    rcases con with ⟨rel, rel_mem, scope⟩
    dsimp only [relTemplateToStruct] at heq hB
    subst heq
    have hb_forb : b ∈ (allFinTuples (Γ.rels.get r).arity d).filter fun τ => !(Γ.rels.get r).holds τ :=
      List.mem_filter.mpr ⟨mem_allFinTuples b, hB⟩
    let tpl := (List.finRange (Γ.rels.get r).arity).map fun i => (scope i, b i)
    have htpl_in : tpl ∈ (PNP.CSPProofComplexityCore.cspToRelHom I).forbiddenHomTuples :=
      List.mem_flatMap.mpr ⟨⟨Γ.rels.get r, rel_mem, scope⟩, hcon, List.mem_map.mpr ⟨b, hb_forb, rfl⟩⟩
    have hcl_eq : relForbidClause (cspInstToStruct hn I) (relTemplateToStruct hd Γ) r
        (fun i => scope (Fin.cast rfl i)) b = tpl.map fun ab => ⟨homVar ab.1 ab.2, false⟩ := by
      dsimp only [relForbidClause, tpl]; rw [List.map_map]; rfl
    exact Eq.mpr (congrArg (· ∈ cspToCNF I) hcl_eq)
      (List.mem_append_right _ (List.mem_map.mpr ⟨tpl, htpl_in, rfl⟩))

/-- Every clause of `cspToCNF I` either lies in `cspCNF (cspInstToStruct hn I) (relTemplateToStruct hd Γ)`
or is the two-literal swap of a uniqueness clause in `cspCNF`. -/
theorem cspToCNF_mem_or_swap {d n : Nat} {Γ : RelTemplate d}
    (hd : 0 < d) (hn : 0 < n) (I : CSPInstance Γ n) :
    ∀ c ∈ cspToCNF I,
      c ∈ cspCNF (cspInstToStruct hn I) (relTemplateToStruct hd Γ) ∨
      ∃ (v : Fin n) (a₁ a₂ : Fin d), a₂.val < a₁.val ∧
        c = [⟨homVar v a₁, false⟩, ⟨homVar v a₂, false⟩] ∧
        [⟨homVar v a₂, false⟩, ⟨homVar v a₁, false⟩] ∈
          cspCNF (cspInstToStruct hn I) (relTemplateToStruct hd Γ) := by
  intro c hc
  let A := cspInstToStruct hn I
  let B := relTemplateToStruct hd Γ
  dsimp only [cspToCNF, homCNF, PNP.CSPProofComplexityCore.cspToRelHom] at hc
  rcases List.mem_append.mp hc with h12 | hforb
  · rcases List.mem_append.mp h12 with htot | hexcl
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp htot
      exact Or.inl (domainClause_mem_cspCNF A B v)
    · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hexcl
      obtain ⟨a₁, _, ha₁⟩ := List.mem_flatMap.mp hv
      obtain ⟨a₂, ha₂_f, rfl⟩ := List.mem_map.mp ha₁
      have hne : a₁ ≠ a₂ := of_decide_eq_true (List.mem_filter.mp ha₂_f).2
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact Or.inl (uniqClause_mem_cspCNF A B v hlt)
      · exact Or.inr ⟨v, a₁, a₂, hgt, rfl, uniqClause_mem_cspCNF A B v hgt⟩
  · obtain ⟨tpl, htpl, rfl⟩ := List.mem_map.mp hforb
    obtain ⟨con, hcon, hcon_tpl⟩ := List.mem_flatMap.mp htpl
    obtain ⟨τ, hτ_f, rfl⟩ := List.mem_map.mp hcon_tpl
    have hτ_false : con.rel.holds τ = false := by
      have h := (List.mem_filter.mp hτ_f).2
      cases hc : con.rel.holds τ with
      | false => rfl
      | true => rw [hc] at h; cases h
    obtain ⟨r, hr⟩ := List.mem_iff_get.mp con.rel_mem
    rcases con with ⟨rel, rel_mem, scope⟩
    dsimp only at hr hτ_false ⊢
    subst hr
    have hA : A.rel r scope = true :=
      (cspInstToStruct_rel_iff hn I r scope).mpr ⟨⟨Γ.rels.get r, rel_mem, scope⟩, hcon, rfl, rfl⟩
    have hB : B.rel r τ = false := hτ_false
    have hmem := relForbidClause_mem_cspCNF A B r scope τ hA hB
    have heq : relForbidClause A B r scope τ =
        ((List.finRange (Γ.rels.get r).arity).map fun i => (scope i, τ i)).map
          fun ab => ⟨homVar ab.1 ab.2, false⟩ := by
      dsimp only [relForbidClause]; rw [List.map_map]; rfl
    exact Or.inl (heq ▸ hmem)

/-- Exact narrow-Resolution equivalence between `cspCNF (cspInstToStruct hn I) (relTemplateToStruct hd Γ)`
and `cspToCNF I` via identical local-consistency families. -/
theorem cspCNF_narrowRes_iff_cspToCNF {d n k : Nat} {Γ : RelTemplate d}
    (hd : 0 < d) (hn : 0 < n) (I : CSPInstance Γ n) :
    HasNarrowRes (cspCNF (cspInstToStruct hn I) (relTemplateToStruct hd Γ)) k ↔
      HasNarrowRes (cspToCNF I) k := by
  let A := cspInstToStruct hn I
  let B := relTemplateToStruct hd Γ
  have hlc : ∀ ρ : PartialAssign (n * d),
      LocallyConsistent (cspCNF A B) ρ ↔ LocallyConsistent (cspToCNF I) ρ := fun ρ => by
    rw [locallyConsistent_iff, locallyConsistent_iff]
    constructor
    · intro h c hc
      rcases cspToCNF_mem_or_swap hd hn I c hc with hmem | ⟨v, a₁, a₂, _, rfl, hsw⟩
      · exact h c hmem
      · have hnf := h _ hsw
        cases hf : Clause.falsifiedBy ρ [⟨homVar v a₁, false⟩, ⟨homVar v a₂, false⟩] with
        | false => rfl
        | true =>
            have hf' : Clause.falsifiedBy ρ [⟨homVar v a₂, false⟩, ⟨homVar v a₁, false⟩] = true := by
              rw [Clause.falsifiedBy_iff] at hf ⊢
              intro lt hlt
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
              rcases hlt with rfl | rfl
              · exact hf _ (List.mem_cons_of_mem _ List.mem_cons_self)
              · exact hf _ List.mem_cons_self
            rw [hnf] at hf'; cases hf'
    · intro h c hc
      exact h c (cspCNF_subset_cspToCNF hd hn I c hc)
  have h1 := ((PNP.GalesiThapenPebbleGameCore.gt_pebble_game_iff_narrow_res (cspCNF A B) k).1.symm.trans
    (PNP.GalesiThapenPebbleGameCore.gt_pebble_game_iff_narrow_res (cspCNF A B) k).2.2.1)
  have h2 := ((PNP.GalesiThapenPebbleGameCore.gt_pebble_game_iff_narrow_res (cspToCNF I) k).1.symm.trans
    (PNP.GalesiThapenPebbleGameCore.gt_pebble_game_iff_narrow_res (cspToCNF I) k).2.2.1)
  rw [h1, h2]
  constructor
  · intro he; exact ⟨fun H => he.false
      { mem := H.mem, witness := H.witness, witness_mem := H.witness_mem, card_le := H.card_le,
        locally_consistent := fun hρ => (hlc _).mpr (H.locally_consistent hρ),
        downward_closed := H.downward_closed, forth := H.forth }⟩
  · intro he; exact ⟨fun H => he.false
      { mem := H.mem, witness := H.witness, witness_mem := H.witness_mem, card_le := H.card_le,
        locally_consistent := fun hρ => (hlc _).mp (H.locally_consistent hρ),
        downward_closed := H.downward_closed, forth := H.forth }⟩

/-- Zero-overhead `SAProof` inclusion from `cspCNF` into `cspToCNF` (exact same degree). -/
def cspCNF_saProof_to_cspToCNF {d n : Nat} {Γ : RelTemplate d}
    (hd : 0 < d) (hn : 0 < n) (I : CSPInstance Γ n)
    (π : SAProof (cspCNF (cspInstToStruct hn I) (relTemplateToStruct hd Γ))) :
    SAProof (cspToCNF I) where
  denom := π.denom
  denom_pos := π.denom_pos
  axiomTerms := π.axiomTerms
  juntaTerms := π.juntaTerms
  clauses_valid := List.all_eq_true.mpr fun t ht =>
    decide_eq_true (cspCNF_subset_cspToCNF hd hn I t.clause
      (of_decide_eq_true (List.all_eq_true.mp π.clauses_valid t ht)))
  refutes := π.refutes

/-- Helper: normalize a clause of `cspToCNF I` into `cspCNF` by swapping reversed uniqueness pairs. -/
private def normCSPClause {N : Nat} (F : CNF N) (c : Clause N) : Clause N :=
  if c ∈ F then c else match c with | [l₁, l₂] => [l₂, l₁] | _ => c

/-- Zero-overhead reverse `SAProof` transfer from `cspToCNF I` into `cspCNF`. -/
theorem cspToCNF_saProof_to_cspCNF {d n : Nat} {Γ : RelTemplate d}
    (hd : 0 < d) (hn : 0 < n) (I : CSPInstance Γ n) (π : SAProof (cspToCNF I)) :
    ∃ π' : SAProof (cspCNF (cspInstToStruct hn I) (relTemplateToStruct hd Γ)),
      π'.degree ≤ π.degree := by
  let F := cspCNF (cspInstToStruct hn I) (relTemplateToStruct hd Γ)
  have hswap_equiv : ∀ l₁ l₂ : Lit (n * d),
      (PNP.SheraliAdamsCore.clausePoly [l₂, l₁]).Equiv (PNP.SheraliAdamsCore.clausePoly [l₁, l₂]) := by
    intro l₁ l₂
    have hfold : ((PNP.SheraliAdamsCore.litPoly l₂).add
        ((PNP.SheraliAdamsCore.litPoly l₁).add (MLPoly.zero (n * d)))).Equiv
        ((PNP.SheraliAdamsCore.litPoly l₁).add
          ((PNP.SheraliAdamsCore.litPoly l₂).add (MLPoly.zero (n * d)))) := by
      intro m
      have hzero : (MLPoly.zero (n * d)).coeff m = 0 := rfl
      rw [MLPoly.coeff_add, MLPoly.coeff_add, MLPoly.coeff_add, MLPoly.coeff_add,
        hzero, Int.add_zero, Int.add_zero, Int.add_comm]
    dsimp only [PNP.SheraliAdamsCore.clausePoly, List.foldr]
    exact (MLPoly.compress_equiv _).trans
      ((MLPoly.equiv_add hfold (MLPoly.Equiv.refl _)).trans (MLPoly.compress_equiv _).symm)
  have hnorm_mem : ∀ c ∈ cspToCNF I, normCSPClause F c ∈ F := fun c hc => by
    dsimp only [normCSPClause]
    split_ifs with hmem
    · exact hmem
    · rcases cspToCNF_mem_or_swap hd hn I c hc with h1 | ⟨_, _, _, _, rfl, h2⟩
      · exact absurd h1 hmem
      · exact h2
  have hnorm_deg : ∀ c : Clause (n * d), clauseAxDeg (normCSPClause F c) = clauseAxDeg c := fun c => by
    dsimp only [normCSPClause]
    split_ifs
    · rfl
    · cases c with
      | nil => rfl
      | cons a rest => cases rest with | nil => rfl | cons b rest2 => cases rest2 <;> rfl
  have hnorm_eqv : ∀ c : Clause (n * d),
      (PNP.SheraliAdamsCore.clausePoly (normCSPClause F c)).Equiv
        (PNP.SheraliAdamsCore.clausePoly c) := fun c => by
    dsimp only [normCSPClause]
    split_ifs
    · exact MLPoly.Equiv.refl _
    · cases c with
      | nil => exact MLPoly.Equiv.refl _
      | cons a rest =>
          cases rest with
          | nil => exact MLPoly.Equiv.refl _
          | cons b rest2 =>
              cases rest2 with
              | nil => exact hswap_equiv a b
              | cons _ _ => exact MLPoly.Equiv.refl _
  let mapT : SAAxiomTerm (n * d) → SAAxiomTerm (n * d) := fun t =>
    ⟨t.coeff, t.junta, normCSPClause F t.clause⟩
  let ax' : List (SAAxiomTerm (n * d)) := π.axiomTerms.map mapT
  have hfold_eqv : ∀ ts : List (SAAxiomTerm (n * d)),
      ((ts.map mapT).foldr
        (fun t acc => ((t.junta.toMLPoly.mul (PNP.SheraliAdamsCore.clausePoly t.clause)).scale t.coeff).add acc)
        (MLPoly.zero (n * d))).Equiv
      (ts.foldr
        (fun t acc => ((t.junta.toMLPoly.mul (PNP.SheraliAdamsCore.clausePoly t.clause)).scale t.coeff).add acc)
        (MLPoly.zero (n * d))) := by
    intro ts; induction ts with
    | nil => exact MLPoly.Equiv.refl _
    | cons t rest ih =>
        simp only [List.map_cons, List.foldr_cons]
        exact MLPoly.equiv_add
          (MLPoly.equiv_scale _ (MLPoly.equiv_mul (MLPoly.Equiv.refl _) (hnorm_eqv t.clause))) ih
  have href : (saCombPoly ax' π.juntaTerms).equivBool (MLPoly.const (n * d) (-(π.denom : Int))) = true :=
    (MLPoly.equivBool_eq_true_iff _ _).mpr
      ((MLPoly.equiv_add (hfold_eqv π.axiomTerms) (MLPoly.Equiv.refl _)).trans
        ((MLPoly.equivBool_eq_true_iff _ _).mp π.refutes))
  have hval : ax'.all (fun t => decide (t.clause ∈ F)) = true :=
    List.all_eq_true.mpr fun t ht => by
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      exact decide_eq_true (hnorm_mem t₀.clause
        (of_decide_eq_true (List.all_eq_true.mp π.clauses_valid t₀ ht₀)))
  refine ⟨⟨π.denom, π.denom_pos, ax', π.juntaTerms, hval, href⟩, ?_⟩
  change saCombDegree ax' π.juntaTerms ≤ π.degree
  rw [saCombDegree_le_iff]
  refine ⟨fun t ht => ?_, fun h hh => π.juntaTerm_deg_le hh⟩
  obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
  dsimp only [mapT]
  rw [hnorm_deg t₀.clause]
  exact π.axiomTerm_deg_le ht₀

/-- Two-way constant-overhead `PolyRed` equivalence between `cspPolySys R (cspInstToStruct hn I)
(relTemplateToStruct hd Γ)` and `(cspToCNF I).map (clausePoly R)`. -/
theorem cspPolySys_polyRed_cspToCNF (R : Type) [CommRing R] {d n : Nat} {Γ : RelTemplate d}
    (hd : 0 < d) (hn : 0 < n) (I : CSPInstance Γ n) :
    let A := cspInstToStruct hn I
    let B := relTemplateToStruct hd Γ
    let D := max (max d 2) Γ.maxArity
    PolyRed R 1 (2 * D + 2) (cspPolySys R A B) ((cspToCNF I).map (clausePoly R)) ∧
    PolyRed R 1 (2 * D + 2) ((cspToCNF I).map (clausePoly R)) (cspPolySys R A B) := by
  intro A B D
  have hma : (relTemplateSig Γ).maxArity ≤ Γ.maxArity := relTemplateSig_maxArity_le Γ
  have hD0 : max (max B.dom 2) (relTemplateSig Γ).maxArity ≤ D := by
    dsimp only [B, D]; exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans hma (Nat.le_max_right _ _)⟩
  have h2D : 2 ≤ D := le_trans (le_max_right d 2) (le_max_left _ _)
  have hdeg_cl : ∀ c ∈ cspToCNF I, polyDeg (clausePoly R c) ≤ D := fun c hc => by
    have hlen := PNP.CSPProofComplexityCore.cspToCNF_clause_len_le I c hc
    have hmax : max d (max 2 Γ.maxArity) ≤ D := by dsimp only [D]; omega
    exact le_trans (polyDeg_clausePoly_le R c) (le_trans hlen hmax)
  have hX1 : ∀ u : Fin (n * d), polyDeg (MvPolynomial.X u : MvPolynomial (Fin (n * d)) R) ≤ 1 :=
    fun u => polyDeg_X_le u
  have hbindX : ∀ p : MvPolynomial (Fin (n * d)) R, MvPolynomial.bind₁ MvPolynomial.X p = p :=
    fun p => by rw [MvPolynomial.bind₁_X_left]; rfl
  have h1 : PolyRed R 1 (max D 2 + 1) (cspPolySys R A B) ((cspCNF A B).map (clausePoly R)) :=
    polyRed_of_subst R MvPolynomial.X hX1
      (fun f hf => by
        rw [hbindX]
        exact nsDerives_mono hD0 ((cspPolySys_iff_cspCNF_ns_pc R A B).2 f hf).1)
      (fun u => nsDerives_bool _ u (le_refl 2))
  have h2 : PolyRed R 1 (max D 2 + 1) ((cspCNF A B).map (clausePoly R))
      ((cspToCNF I).map (clausePoly R)) :=
    polyRed_of_subst R MvPolynomial.X hX1
      (fun f hf => by
        rw [hbindX]
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
        have hc' := cspCNF_subset_cspToCNF hd hn I c hc
        exact nsDerives_axiom_mem (List.mem_map.mpr ⟨c, hc', rfl⟩) (hdeg_cl c hc'))
      (fun u => nsDerives_bool _ u (le_refl 2))
  have h3 : PolyRed R 1 (max D 2 + 1) ((cspToCNF I).map (clausePoly R))
      ((cspCNF A B).map (clausePoly R)) :=
    polyRed_of_subst R MvPolynomial.X hX1
      (fun f hf => by
        rw [hbindX]
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
        rcases cspToCNF_mem_or_swap hd hn I c hc with hmem | ⟨v, a₁, a₂, _, rfl, hsw⟩
        · exact nsDerives_axiom_mem (List.mem_map.mpr ⟨c, hmem, rfl⟩) (hdeg_cl c hc)
        · have hsw_eq : clausePoly R [⟨homVar v a₁, false⟩, ⟨homVar v a₂, false⟩] =
              clausePoly R [⟨homVar v a₂, false⟩, ⟨homVar v a₁, false⟩] := by
            simp only [clausePoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
          rw [hsw_eq]
          exact nsDerives_axiom_mem (List.mem_map.mpr ⟨_, hsw, rfl⟩)
            (le_trans (polyDeg_clausePoly_le R _) (by simpa using h2D)))
      (fun u => nsDerives_bool _ u (le_refl 2))
  have h4 : PolyRed R 1 (max D 2 + 1) ((cspCNF A B).map (clausePoly R)) (cspPolySys R A B) :=
    polyRed_of_subst R MvPolynomial.X hX1
      (fun f hf => by
        rw [hbindX]
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
        exact nsDerives_mono hD0 ((cspPolySys_iff_cspCNF_ns_pc R A B).1 c hc).1)
      (fun u => nsDerives_bool _ u (le_refl 2))
  have hfwd := polyRed_trans R h1 h2
  have hbwd := polyRed_trans R h3 h4
  have hEq : 1 * (max D 2 + 1) + (max D 2 + 1) = 2 * D + 2 := by omega
  rw [Nat.one_mul, hEq] at hfwd hbwd
  exact ⟨hfwd, hbwd⟩

/-- Helper arithmetic scaling lemma for transferring `Ω(n)` proof-complexity lower bounds through
affine `(m, c)` reductions. -/
private theorem linear_lb_scale {C₀ m c n : Nat} (hC₀ : 1 ≤ C₀)
    (hn : (m + c + 2) * C₀ ≤ n) :
    C₀ ≤ n ∧ m * (n / ((m + c + 2) * C₀)) + c < n / C₀ := by
  let C := (m + c + 2) * C₀
  have hC_pos : 0 < C := by dsimp only [C]; exact Nat.mul_pos (by omega) hC₀
  have hC₀_le : C₀ ≤ n := by
    have : 1 * C₀ ≤ (m + c + 2) * C₀ := Nat.mul_le_mul_right C₀ (by omega)
    omega
  have hq : 1 ≤ n / C := (Nat.le_div_iff_mul_le hC_pos).mpr (by dsimp only [C]; omega)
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

/-- Simultaneous linear `Ω(n)` lower-bound package over **every** field `F` with a
field-independent constant `C ≥ 1` across `Res` narrow/standard width, `SA` degree,
`NS_F` degree, and `PC_F` degree for a relational template `B`. -/
abbrev AllFieldLinearLB {σ : RelSig} (B : RelStruct σ) : Prop :=
  ∃ C : Nat, 1 ≤ C ∧ ∀ (F : Type) [Field F], ∀ n : Nat, C ≤ n →
    ∃ A : RelStruct σ,
      CSPUnsat A B ∧
      ¬ HasNarrowRes (cspCNF A B) (n / C) ∧
      (∀ π : DAGResProof (cspCNF A B), n / C < π.width) ∧
      (∀ π : SAProof (cspCNF A B), n / C < π.degree) ∧
      (∀ π : AlgNSRefutation F (cspPolySys F A B), n / C < π.deg) ∧
      (∀ π : PCProof F (cspPolySys F A B), n / C < π.deg)

/-- **Base `LIN_2` & `LIN_3` Linear Lower Bounds in the `RelStruct` Encoding
(`lin2_lin3_struct_linear_lb`):** wraps `expanderMod2CSP n` and `expanderMod3CSP n` into
`RelStruct` instances over `lin2_8Struct` and `lin3_8Struct` with uniform linear `Ω(n)` lower
bounds for `Res` narrow width, `SA` rank, and characteristic-mismatched `NS_F` / `PC_F` degree. -/
theorem lin2_lin3_struct_linear_lb :
    ∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (hn0 : 0 < n), C ≤ n →
      let A₂ := cspInstToStruct hn0 (expanderMod2CSP n)
      let A₃ := cspInstToStruct hn0 (expanderMod3CSP n)
      CSPUnsat A₂ lin2_8Struct ∧
      CSPUnsat A₃ lin3_8Struct ∧
      ¬ HasNarrowRes (cspCNF A₂ lin2_8Struct) (n / C) ∧
      (∀ π : SAProof (cspCNF A₂ lin2_8Struct), n / C < π.degree) ∧
      (∀ (F : Type) [Field F], (2 : F) ≠ 0 →
        (∀ π : AlgNSRefutation F (cspPolySys F A₂ lin2_8Struct), n / C < π.deg) ∧
        (∀ π : PCProof F (cspPolySys F A₂ lin2_8Struct), n / C < π.deg)) ∧
      ¬ HasNarrowRes (cspCNF A₃ lin3_8Struct) (n / C) ∧
      (∀ π : SAProof (cspCNF A₃ lin3_8Struct), n / C < π.degree) ∧
      (∀ (F : Type) [Field F], (3 : F) ≠ 0 →
        (∀ π : AlgNSRefutation F (cspPolySys F A₃ lin3_8Struct), n / C < π.deg) ∧
        (∀ π : PCProof F (cspPolySys F A₃ lin3_8Struct), n / C < π.deg)) := by
  obtain ⟨⟨C₀, hC₀, hbase⟩, _, _⟩ := lin2_lin3_exp_dagRes_sa_sos_pc_lb
  let C := max (max (8 * C₀) 32616) 60400
  have hC1 : 1 ≤ C := by dsimp only [C]; omega
  refine ⟨C, hC1, fun n hn0 hn => ?_⟩
  have hn8C₀ : 8 * C₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnC₀ : C₀ ≤ n := by omega
  have hn32 : 32616 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn60 : 60400 ≤ n := le_trans (le_max_right _ _) hn
  have hdivC : n / C ≤ n / C₀ :=
    Nat.div_le_div_left (by dsimp only [C]; omega) hC₀
  have hq8 : 8 ≤ n / C₀ := (Nat.le_div_iff_mul_le hC₀).mpr (by omega)
  obtain ⟨hu2, hu3, hres2, hsa2, _, _, hres3, hsa3, _, _⟩ := hbase n hnC₀
  have hma2 : (linTemplate 2 8).maxArity ≤ 8 := by decide
  have hma3 : (linTemplate 3 8).maxArity ≤ 8 := by decide
  have hw2_le : cnfWidth (cspToCNF (expanderMod2CSP n)) ≤ 8 :=
    le_trans (PNP.CSPProofComplexityCore.cspToCNF_width_le _)
      (Nat.max_le.mpr ⟨by decide, Nat.max_le.mpr ⟨by decide, hma2⟩⟩)
  have hw3_le : cnfWidth (cspToCNF (expanderMod3CSP n)) ≤ 8 :=
    le_trans (PNP.CSPProofComplexityCore.cspToCNF_width_le _)
      (Nat.max_le.mpr ⟨by decide, Nat.max_le.mpr ⟨by decide, hma3⟩⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hsat
    exact (PNP.CSPProofComplexityCore.cspUnsat_iff_not_cspSat _).mp hu2
      ((cspInstToStruct_sat_iff (by decide) hn0 _).mp hsat)
  · intro hsat
    exact (PNP.CSPProofComplexityCore.cspUnsat_iff_not_cspSat _).mp hu3
      ((cspInstToStruct_sat_iff (by decide) hn0 _).mp hsat)
  · intro hnr
    obtain ⟨⟨π, hnw⟩⟩ := (cspCNF_narrowRes_iff_cspToCNF (by decide) hn0 _).mp hnr
    have hw := width_le_max_narrowWidth_cnfWidth π
    have hlb := (hres2 π).1
    omega
  · intro π
    exact lt_of_le_of_lt hdivC (hsa2 (cspCNF_saProof_to_cspToCNF (by decide) hn0 _ π)).1
  · intro F _ h2
    have hpc2 : ∀ π : PCProof F (cspPolySys F (cspInstToStruct hn0 (expanderMod2CSP n)) lin2_8Struct),
        n / C < π.deg := by
      intro π
      obtain ⟨π', hdeg'⟩ := (cspPolySys_polyRed_cspToCNF F (by decide) hn0
        (expanderMod2CSP n)).1.liftPC ⟨π, le_refl π.deg⟩
      have hlb := (expanderMod2CSP_pc_pcr_deg_lb h2 (by omega : 30804 ≤ n)).1 π'
      have hD8 : max (max 2 2) (linTemplate 2 8).maxArity ≤ 8 := by omega
      have hq : n / C + 20 < (n / 604) / 3 := by
        have hC60 : n / C ≤ n / 60400 := Nat.div_le_div_left (le_max_right _ _) (by decide)
        rw [Nat.div_div_eq_div_mul]; omega
      omega
    exact ⟨fun π => let ⟨π', hle⟩ := algNS_to_pc_deg_le π; lt_of_lt_of_le (hpc2 π') hle, hpc2⟩
  · intro hnr
    obtain ⟨⟨π, hnw⟩⟩ := (cspCNF_narrowRes_iff_cspToCNF (by decide) hn0 _).mp hnr
    have hw := width_le_max_narrowWidth_cnfWidth π
    have hlb := (hres3 π).1
    omega
  · intro π
    exact lt_of_le_of_lt hdivC (hsa3 (cspCNF_saProof_to_cspToCNF (by decide) hn0 _ π)).1
  · intro F _ h3
    have hpc3 : ∀ π : PCProof F (cspPolySys F (cspInstToStruct hn0 (expanderMod3CSP n)) lin3_8Struct),
        n / C < π.deg := by
      intro π
      obtain ⟨π', hdeg'⟩ := (cspPolySys_polyRed_cspToCNF F (by decide) hn0
        (expanderMod3CSP n)).1.liftPC ⟨π, le_refl π.deg⟩
      have hlb := (expanderMod3CSP_pc_pcr_deg_lb h3 hn32).1 π'
      have hD8 : max (max 3 2) (linTemplate 3 8).maxArity ≤ 8 := by omega
      have hq : n / C + 20 < (n / 604) / 3 := by
        have hC60 : n / C ≤ n / 60400 := Nat.div_le_div_left (le_max_right _ _) (by decide)
        rw [Nat.div_div_eq_div_mul]; omega
      omega
    exact ⟨fun π => let ⟨π', hle⟩ := algNS_to_pc_deg_le π; lt_of_lt_of_le (hpc3 π') hle, hpc3⟩

/-- Helper: transfer one `ppInterpExpand` instance lower bound across all 4 proof systems. -/
private theorem ppInterp_single_lb {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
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

/-- **Generic All-Field `Ω(n)` Lower-Bound Transfer via `pp`-Interpretation of `3-SAT`
(`allField_lb_of_ppInterp_threeSat`):**
if a template `B` `pp`-interprets `threeSatStruct`, then there exists a **field-independent**
constant `C ≥ 1` such that for every field `F` and every `n ≥ C`, there is an unsatisfiable
instance `A` of `CSP(B)` requiring `> n / C` `Res` narrow/standard width, `> n / C` `SA` degree,
`> n / C` `NS_F` degree, and `> n / C` `PC_F` degree (branching `(2 : F) ≠ 0` → `LIN_2`,
`(2 : F) = 0 → (3 : F) ≠ 0` → `LIN_3`). -/
theorem allField_lb_of_ppInterp_threeSat {σ : RelSig} {B : RelStruct σ}
    (I : PPInterpWitness B threeSatStruct) : AllFieldLinearLB B := by
  obtain ⟨C₀, hC₀, hlin⟩ := lin2_lin3_struct_linear_lb
  let I₂ := ppInterp_trans I (ppDef_to_ppInterp lin2_8_ppDef_threeSat)
  let I₃ := ppInterp_trans I lin3_8_ppInterp_threeSat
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
    have hsc := linear_lb_scale (m := m) (c := c) hC₀ (le_trans hK_le hn)
    have hdiv : n / C ≤ n / ((m + c + 2) * C₀) :=
      Nat.div_le_div_left hK_le (Nat.mul_pos (by omega) hC₀)
    exact ⟨hsc.1, le_of_lt (lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.mul_le_mul_left m hdiv) c) hsc.2)⟩
  have hnC₀ : C₀ ≤ n := (hscale m₂ cW₂ (le_trans (le_max_left _ _) (le_max_left _ _))).1
  have hn0 : 0 < n := by omega
  obtain ⟨hu2, hu3, hnr2, hsa2, halg2, hnr3, hsa3, halg3⟩ := hlin n hn0 hnC₀
  by_cases h2 : (2 : F) ≠ 0
  · exact ⟨_, ppInterp_single_lb F I₂ (cspInstToStruct hn0 (expanderMod2CSP n)) hu2 hnr2 hsa2
      (halg2 F h2).1 (halg2 F h2).2
      (hscale m₂ cW₂ (le_trans (le_max_left _ _) (le_max_left _ _))).2
      (hscale m₂ cP₂ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))).2
      (hscale m₂ cS₂ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))).2⟩
  · push Not at h2
    have h3 : (3 : F) ≠ 0 := by
      have h3eq : (3 : F) = (2 : F) + 1 := by norm_num
      rw [h3eq, h2, zero_add]; exact one_ne_zero
    exact ⟨_, ppInterp_single_lb F I₃ (cspInstToStruct hn0 (expanderMod3CSP n)) hu3 hnr3 hsa3
      (halg3 F h3).1 (halg3 F h3).2
      (hscale m₃ cW₃ (le_trans (le_max_left _ _) (le_max_right _ _))).2
      (hscale m₃ cP₃ (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))).2
      (hscale m₃ cS₃ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))).2⟩

/-- **Generic All-Field `Ω(n)` Lower-Bound Transfer for Cores with Constants
(`allField_lb_of_ppInterp_addConst_core`):**
if `B` is a finite core (`IsCore B`) and `addConstants B` `pp`-interprets `threeSatStruct`, then
eliminating constants via `elimConstantsExpand` yields a field-independent `C ≥ 1` and unconditional
`Ω(n)` `Res`, `SA`, `NS_F`, and `PC_F` lower bounds directly for `CSP(B)` over every field `F`. -/
theorem allField_lb_of_ppInterp_addConst_core {σ : RelSig} {B : RelStruct σ}
    (hcore : IsCore B) (I : PPInterpWitness (addConstants B) threeSatStruct) :
    AllFieldLinearLB B := by
  obtain ⟨C₀, hC₀, hconst⟩ := allField_lb_of_ppInterp_threeSat I
  let D := max 2 (σ.maxArity + 2) + max B.dom 2
  let cW := σ.maxArity + B.dom + 3
  let cP := max 2 (σ.maxArity + 2) + 1
  let cS := 1 + max (max D 1) (max (1 * σ.maxArity + D) D) + D + D
  let K := max cW (max cP cS) + 1
  let C := (K + 2) * C₀
  refine ⟨C, Nat.mul_pos (by omega) hC₀, fun F _ n hn => ?_⟩
  have hscale : ∀ c, 1 + c ≤ K → C₀ ≤ n ∧ 1 * (n / C) + c ≤ n / C₀ := fun c hle => by
    have hK_le : (1 + c + 2) * C₀ ≤ C := Nat.mul_le_mul_right C₀ (by omega)
    have hsc := linear_lb_scale (m := 1) (c := c) hC₀ (le_trans hK_le hn)
    have hdiv : n / C ≤ n / ((1 + c + 2) * C₀) :=
      Nat.div_le_div_left hK_le (Nat.mul_pos (by omega) hC₀)
    exact ⟨hsc.1, le_of_lt (lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.mul_le_mul_left 1 hdiv) c) hsc.2)⟩
  have hW := hscale cW (by dsimp only [K]; omega)
  have hP := (hscale cP (by dsimp only [K]; omega)).2
  have hS := (hscale cS (by dsimp only [K]; omega)).2
  obtain ⟨A₀, hu₀, hnr₀, _, hsa₀, hns₀, hpc₀⟩ := hconst F n hW.1
  let E := elimConstantsExpand B A₀
  have hnrE : ¬ HasNarrowRes (cspCNF E B) (n / C) := fun hnr => by
    obtain ⟨⟨π, hnw⟩⟩ := (elimConstants_preserves_resWidth B A₀).liftRes hnr
    have hW' := hW.2; dsimp only [cW] at hW'; exact hnr₀ ⟨⟨π, le_trans hnw hW'⟩⟩
  refine ⟨E, fun hsat => hu₀ ((elimConstantsExpand_sat_iff A₀ hcore).mp hsat), hnrE,
    fun π => by by_contra h; push Not at h; exact hnrE ⟨⟨π, le_trans (narrowWidth_le_width π) h⟩⟩,
    fun π => by
      by_contra h; push Not at h
      obtain ⟨π', hd'⟩ := (elimConstants_preserves_saRank B A₀).liftSA ⟨π, h⟩
      have hlb := hsa₀ π'; dsimp only [cS, D] at hS; omega,
    fun π => by
      by_contra h; push Not at h
      obtain ⟨π', hd'⟩ := (elimConstants_preserves_polyRed F B A₀).liftNS ⟨π, h⟩
      have hlb := hns₀ π'; dsimp only [cP] at hP; omega,
    fun π => by
      by_contra h; push Not at h
      obtain ⟨π', hd'⟩ := (elimConstants_preserves_polyRed F B A₀).liftPC ⟨π, h⟩
      have hlb := hpc₀ π'; dsimp only [cP] at hP; omega⟩

/-- **Unconditional All-Field `Ω(n)` Lower Bounds for `3-SAT` (`threeSat_all_field_linear_lb`):**
simultaneous linear lower bounds on `Res` width, `SA` degree, `NS_F` degree, and `PC_F` degree
over every field `F` with a field-independent constant `C ≥ 1`. -/
theorem threeSat_all_field_linear_lb : AllFieldLinearLB threeSatStruct :=
  allField_lb_of_ppInterp_threeSat (ppInterp_refl threeSatStruct)

/-- **Unconditional All-Field `Ω(n)` Lower Bounds for `1-in-3 SAT`
(`oneInThree_all_field_linear_lb`):** transferred purely via `threeSat_ppDef_oneInThree`. -/
theorem oneInThree_all_field_linear_lb : AllFieldLinearLB oneInThreeStruct :=
  allField_lb_of_ppInterp_threeSat (ppDef_to_ppInterp threeSat_ppDef_oneInThree)

/-- **Unconditional All-Field `Ω(n)` Lower Bounds for `NAE-3-SAT`
(`nae3Sat_all_field_linear_lb`):** transferred via `threeSat_ppDef_addConst_nae3Sat` and
constant-elimination on the core `nae3SatStruct`. -/
theorem nae3Sat_all_field_linear_lb : AllFieldLinearLB nae3SatStruct :=
  allField_lb_of_ppInterp_addConst_core nae3SatStruct_isCore
    (ppDef_to_ppInterp threeSat_ppDef_addConst_nae3Sat)

/-- **Unconditional All-Field `Ω(n)` Lower Bounds for `k-Coloring` (`k ≥ 3`)
(`kColor_all_field_linear_lb`):** transferred via `threeSat_ppInterp_addConst_kColor k hk` and
constant-elimination on the core `K_k`. -/
theorem kColor_all_field_linear_lb (k : Nat) (hk : 3 ≤ k) :
    AllFieldLinearLB (kColorStruct k hk) :=
  allField_lb_of_ppInterp_addConst_core (kColorStruct_isCore k hk)
    (threeSat_ppInterp_addConst_kColor k hk)

/-- **Unconditional All-Field `Ω(n)` Lower Bounds for `3-Coloring`
(`threeColor_all_field_linear_lb`):** specialization of `kColor_all_field_linear_lb` at `k = 3`. -/
theorem threeColor_all_field_linear_lb : AllFieldLinearLB threeColorStruct :=
  kColor_all_field_linear_lb 3 (le_refl 3)

/-! ## Section 5: Polymorphism-vs.-Proof-System Trichotomy -/

/-- **Tier-1 Majority Upper Bound on `twoSatStruct` (`twoSatStruct_bounded_width_and_sa`):**
every unsatisfiable `CSP(twoSatTemplate)` instance (`0 < n`) admits narrow width-`≤ 5` `Res`
and degree-`≤ 6` `SA` refutations in the `RelStruct` encoding `cspCNF`. -/
theorem twoSatStruct_bounded_width_and_sa {n : Nat} (hn : 0 < n)
    (I : CSPInstance twoSatTemplate n) (hunsat : PNP.CSPProofComplexityCore.CSPUnsat I) :
    CSPUnsat (cspInstToStruct hn I) twoSatStruct ∧
    HasNarrowRes (cspCNF (cspInstToStruct hn I) twoSatStruct) 5 ∧
    (∃ π : SAProof (cspCNF (cspInstToStruct hn I) twoSatStruct), π.degree ≤ 6) := by
  obtain ⟨_, href, _, ⟨σ, _, hdeg, _⟩⟩ := twoSat_csp_width3_poly_dagRes_and_sa I hunsat
  obtain ⟨σ', hdeg'⟩ := cspToCNF_saProof_to_cspCNF (by decide) hn I σ
  exact ⟨fun hsat => (PNP.CSPProofComplexityCore.cspUnsat_iff_not_cspSat _).mp hunsat
      ((cspInstToStruct_sat_iff (by decide) hn I).mp hsat),
    (cspCNF_narrowRes_iff_cspToCNF (by decide) hn I).mpr href,
    ⟨σ', le_trans hdeg' hdeg⟩⟩

/-- **Tier-1 Semilattice Upper Bound on `horn3Struct` (`horn3Struct_bounded_width_and_sa`):**
every unsatisfiable `CSP(horn3Template)` instance (`0 < n`) admits narrow width-`≤ 5` `Res`
and degree-`≤ 6` `SA` refutations in the `RelStruct` encoding `cspCNF`. -/
theorem horn3Struct_bounded_width_and_sa {n : Nat} (hn : 0 < n)
    (I : CSPInstance horn3Template n) (hunsat : PNP.CSPProofComplexityCore.CSPUnsat I) :
    CSPUnsat (cspInstToStruct hn I) horn3Struct ∧
    HasNarrowRes (cspCNF (cspInstToStruct hn I) horn3Struct) 5 ∧
    (∃ π : SAProof (cspCNF (cspInstToStruct hn I) horn3Struct), π.degree ≤ 6) := by
  obtain ⟨_, href, _, ⟨σ, _, hdeg, _⟩⟩ := horn3_csp_unit_prop_poly_dagRes I hunsat
  obtain ⟨σ', hdeg'⟩ := cspToCNF_saProof_to_cspCNF (by decide) hn I σ
  exact ⟨fun hsat => (PNP.CSPProofComplexityCore.cspUnsat_iff_not_cspSat _).mp hunsat
      ((cspInstToStruct_sat_iff (by decide) hn I).mp hsat),
    (cspCNF_narrowRes_iff_cspToCNF (by decide) hn I).mpr href,
    ⟨σ', le_trans hdeg' hdeg⟩⟩

/-- **Tier-2 Maltsev Constant-Degree `PC_{𝔽_p}` Upper Bound (`lin_p_const_deg_pc_over_fp`):**
for every prime `p`, arity bound `k`, and unsatisfiable `I : CSPInstance (linTemplate p k) n`
(`0 < n`), `cspPolySys (ZMod p) (cspInstToStruct hn I) (relTemplateToStruct hp.pos _)` admits a
constant-degree `PC_{𝔽_p}` refutation. -/
theorem lin_p_const_deg_pc_over_fp {p k n : Nat} (hp : Nat.Prime p) (hn : 0 < n)
    (I : CSPInstance (linTemplate p k) n) (hunsat : PNP.CSPProofComplexityCore.CSPUnsat I) :
    ∃ π : PCProof (ZMod p)
        (cspPolySys (ZMod p) (cspInstToStruct hn I) (relTemplateToStruct hp.pos (linTemplate p k))),
      π.deg ≤ max p (k + 2) + (2 * max (max p 2) (linTemplate p k).maxArity + 2) := by
  obtain ⟨π₀, hdeg₀, _⟩ := lin_p_poly_pc_over_fp hp I hunsat
  obtain ⟨π, hdeg⟩ := (cspPolySys_polyRed_cspToCNF (ZMod p) hp.pos hn I).2.liftPC ⟨π₀, hdeg₀⟩
  exact ⟨π, by simpa [Nat.one_mul] using hdeg⟩

/-- **Polymorphism-vs.-Proof-System Trichotomy (`polymorphism_proof_complexity_trichotomy`):**
synthesizes all three concrete tiers of the Atserias–Ochremiak (2019) polymorphism classification
in the `RelStruct` encoding:
1. **Tier 1 (Majority / Semilattice):** `twoSatStruct` (majority) and `horn3Struct` (semilattice)
   have `O(1)` (`≤ 5`) narrow `Res` width and `O(1)` (`≤ 6`) `SA` rank on every unsatisfiable
   instance.
2. **Tier 2 (Maltsev Linear):** `lin2_8Struct` and `lin3_8Struct` possess Maltsev polymorphisms
   (excluding majority and semilattice), have `O(1)`-degree `PC_{𝔽_p}` refutations for their
   matching prime `p ∈ {2, 3}`, yet require `Ω(n)` `Res` width, `SA` rank, and `NS_F` / `PC_F`
   degree over every field `F` with `(p : F) ≠ 0`.
3. **Tier 3 (Non-Taylor `NP`-Complete Cores):** `threeSatStruct`, `oneInThreeStruct`,
   `nae3SatStruct`, and `kColorStruct k hk` (`k ≥ 3`, specializing to `threeColorStruct`) exclude
   semilattice, majority, and Maltsev polymorphisms and require `Ω(n)` `Res` width, `SA` rank,
   `NS_F` degree, and `PC_F` degree over **every** field `F` via explicit `pp`-reductions and
   core constant elimination. -/
theorem polymorphism_proof_complexity_trichotomy :
    -- Tier 1: Majority (`2-SAT`) & Semilattice (`Horn-3-SAT`)
    (HasMajorityPoly twoSatStruct ∧
      (∀ {n : Nat} (hn : 0 < n) (I : CSPInstance twoSatTemplate n),
        PNP.CSPProofComplexityCore.CSPUnsat I →
          HasNarrowRes (cspCNF (cspInstToStruct hn I) twoSatStruct) 5 ∧
          ∃ π : SAProof (cspCNF (cspInstToStruct hn I) twoSatStruct), π.degree ≤ 6) ∧
      HasSemilatticePoly horn3Struct ∧
      (∀ {n : Nat} (hn : 0 < n) (I : CSPInstance horn3Template n),
        PNP.CSPProofComplexityCore.CSPUnsat I →
          HasNarrowRes (cspCNF (cspInstToStruct hn I) horn3Struct) 5 ∧
          ∃ π : SAProof (cspCNF (cspInstToStruct hn I) horn3Struct), π.degree ≤ 6)) ∧
    -- Tier 2: Maltsev (`LIN_2` / `LIN_3`): `O(1)` `PC_{𝔽_p}` vs. `Ω(n)` `Res`/`SA`/`char≠p` `NS`/`PC`
    ((HasMaltsevPoly lin2_8Struct ∧ ¬ HasMajorityPoly lin2_8Struct ∧ ¬ HasSemilatticePoly lin2_8Struct) ∧
      (HasMaltsevPoly lin3_8Struct ∧ ¬ HasMajorityPoly lin3_8Struct ∧ ¬ HasSemilatticePoly lin3_8Struct) ∧
      (∀ {p k n : Nat} (hp : Nat.Prime p) (hn : 0 < n) (I : CSPInstance (linTemplate p k) n),
        PNP.CSPProofComplexityCore.CSPUnsat I →
          ∃ π : PCProof (ZMod p)
            (cspPolySys (ZMod p) (cspInstToStruct hn I) (relTemplateToStruct hp.pos (linTemplate p k))),
            π.deg ≤ max p (k + 2) + (2 * max (max p 2) (linTemplate p k).maxArity + 2)) ∧
      (type_of% @lin2_lin3_struct_linear_lb)) ∧
    -- Tier 3: Non-Taylor `NP`-complete cores (`3-SAT`, `1-in-3`, `NAE-3`, `k-COL` / `3-COL`)
    ((IsCore threeSatStruct ∧ ¬ HasSemilatticePoly threeSatStruct ∧
        ¬ HasMajorityPoly threeSatStruct ∧ ¬ HasMaltsevPoly threeSatStruct) ∧
      (IsCore oneInThreeStruct ∧ ¬ HasSemilatticePoly oneInThreeStruct ∧
        ¬ HasMajorityPoly oneInThreeStruct ∧ ¬ HasMaltsevPoly oneInThreeStruct) ∧
      (IsCore nae3SatStruct ∧ ¬ HasSemilatticePoly nae3SatStruct ∧
        ¬ HasMajorityPoly nae3SatStruct ∧ ¬ HasMaltsevPoly nae3SatStruct) ∧
      (∀ k : Nat, (hk : 3 ≤ k) → IsCore (kColorStruct k hk) ∧
        ¬ HasSemilatticePoly (kColorStruct k hk) ∧
        ¬ HasMajorityPoly (kColorStruct k hk) ∧ ¬ HasMaltsevPoly (kColorStruct k hk)) ∧
      (type_of% @threeSat_all_field_linear_lb) ∧
      (type_of% @oneInThree_all_field_linear_lb) ∧
      (type_of% @nae3Sat_all_field_linear_lb) ∧
      (type_of% @kColor_all_field_linear_lb) ∧
      (type_of% @threeColor_all_field_linear_lb)) :=
  ⟨⟨twoSatStruct_hasMajority,
    fun hn I hu => ⟨(twoSatStruct_bounded_width_and_sa hn I hu).2.1,
      (twoSatStruct_bounded_width_and_sa hn I hu).2.2⟩,
    horn3Struct_hasSemilattice,
    fun hn I hu => ⟨(horn3Struct_bounded_width_and_sa hn I hu).2.1,
      (horn3Struct_bounded_width_and_sa hn I hu).2.2⟩⟩,
   ⟨lin2_8Struct_poly_class, lin3_8Struct_poly_class,
    fun hp hn I hu => lin_p_const_deg_pc_over_fp hp hn I hu,
    lin2_lin3_struct_linear_lb⟩,
   ⟨⟨threeSatStruct_isCore, threeSatStruct_no_poly⟩,
    ⟨oneInThreeStruct_isCore, oneInThreeStruct_no_poly⟩,
    ⟨nae3SatStruct_isCore, nae3SatStruct_no_poly⟩,
    fun k hk => ⟨kColorStruct_isCore k hk, kColorStruct_no_poly k hk⟩,
    threeSat_all_field_linear_lb, oneInThree_all_field_linear_lb,
    nae3Sat_all_field_linear_lb, kColor_all_field_linear_lb, threeColor_all_field_linear_lb⟩⟩

end PNP.AtseriasOchremiakCSPLowerBounds
