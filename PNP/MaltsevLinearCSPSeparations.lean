/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MaltsevLinearCSPLowerBounds

/-!
# Affine / Maltsev `CSP(LIN_2)` & `CSP(LIN_3)` Proof-System Separations

This module establishes the upper bounds and prime-field incomparability results for affine/Maltsev
constraint languages (`CSP(LIN_p)`) in the Atserias–Ochremiak (*LICS* 2018 / *ACM Trans. Comput.
Logic* 20(1), 2019) classification, building on `PNP.MaltsevLinearCSPLowerBounds`:
- Re-exports `PCDerivesAtDeg`, `pcDerives_of_eval_bool_zero`, `pc_subst_deg_le`,
  `expanderMod2CSP_pc_pcr_deg_lb`, `expanderMod3CSP_pc_pcr_deg_lb`, and
  `lin2_lin3_exp_dagRes_sa_sos_pc_lb`.
- Proves `field_inconsistent_has_dual`, `lin_p_poly_pc_over_fp`,
  `expanderMod2CNF_resXor_linear`, and `pcr_prime_field_incomparability`.

## Prior Art & Attribution

- Albert Atserias and Joanna Ochremiak (2019), *Proof complexity meets algebra*, ACM Trans. Comput.
  Logic 20(1):Article 1 (*LICS 2018*).
- Buss–Grigoriev–Impagliazzo–Pitassi (2001) and Alekhnovich–Razborov (2001), building directly on
  `PNP.MaltsevLinearCSPLowerBounds`, `PNP.MaltsevLinearCSPSeparationsCore`,
  `PNP.AlgebraicProofCore`, `PNP.AlgebraicProofSimulations`,
  `PNP.AlekhnovichRazborovExpanderPC`, and `PNP.AC02FregeWRPBarrierCore`.
-/



namespace PNP.MaltsevLinearCSPSeparations

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.BussFregePHP (PSimulates cnfSize cnfSize_le)
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2Dot f2MatVec)
open PNP.AC02FregeWRPBarrier (rowSupport f2LinearSystemCNF f2LinearSystemCNF_eval_iff
  f2LinearSystem_resXor_refutation)
open PNP.BerkholzResolutionWidthHardness
open PNP.ABSRWGenerator (explicitExpanderMat)
open PNP.SheraliAdamsCore hiding litPoly clausePoly
open PNP.SumOfSquaresCoreAndDuality
open PNP.AlgebraicProofCore (polySize polyDeg polySize_add_le polySize_mul_le polySize_smul_le
  polySize_neg polySize_C_le polySize_X_le polySize_sum_le polyDeg_X_le
  polyDeg_neg polyDeg_sum_le polyDeg_bind₁_le litPoly clausePoly boolAssign eval_litPoly
  eval_clausePoly polyDeg_litPoly_le polyDeg_clausePoly_le polySize_clausePoly_le
  eval_boolAxiom AlgNSRefutation PCStep pcEvalStep pcLinesAux pcLines PCProof PCRProof
  pcr_to_pc pcrCNFSystem pcCNFSystem algNSCNFSystem)
open PNP.AlgebraicProofSimulations (pcr_p_simulates_pc pcr_p_simulates_algNS)
open PNP.BoundaryExpanderKCNFCore
open PNP.PCRMultilinearizationCore (cnfMaxLen)
open PNP.AlekhnovichRazborovExpanderPC
open PNP.ExpanderCNFProofComplexityAtlas
open PNP.CSPProofComplexityCore
open PNP.BoundedWidthCSPResolutionAndSA
open PNP.MaltsevLinearCSPSeparationsCore
open PNP.MaltsevLinearCSPLowerBounds

private def shiftPCStep {R : Type} {n : Nat} (off : Nat) : PCStep R n → PCStep R n
  | .axiomStep j => .axiomStep j
  | .boolStep i => .boolStep i
  | .lincomb a i₁ b i₂ => .lincomb a (i₁ + off) b (i₂ + off)
  | .mulVar i v => .mulVar (i + off) v

private theorem pcLinesAux_append_local {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (acc : List (MvPolynomial (Fin n) R))
    (s₁ s₂ : List (PCStep R n)) :
    pcLinesAux axioms acc (s₁ ++ s₂) = pcLinesAux axioms (pcLinesAux axioms acc s₁) s₂ := by
  induction s₁ generalizing acc with
  | nil => rfl
  | cons s rest ih => exact ih _

private theorem pcLinesAux_shift_local {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (pref : List (MvPolynomial (Fin n) R)) :
    ∀ (steps : List (PCStep R n)) (acc : List (MvPolynomial (Fin n) R)),
      pcLinesAux axioms (pref ++ acc) (steps.map (shiftPCStep pref.length)) =
        pref ++ pcLinesAux axioms acc steps
  | [], _ => rfl
  | s :: rest, acc => by
      rw [List.map_cons, pcLinesAux, pcLinesAux]
      have hstep : pcEvalStep axioms (pref ++ acc) (shiftPCStep pref.length s) =
          pcEvalStep axioms acc s := by
        cases s with
        | axiomStep _ => rfl
        | boolStep _ => rfl
        | lincomb a i₁ b i₂ =>
            dsimp only [shiftPCStep, pcEvalStep]
            have hg : ∀ k, (pref ++ acc).getD (k + pref.length) 0 = acc.getD k 0 := fun k => by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
            rw [hg i₁, hg i₂]
        | mulVar i v =>
            dsimp only [shiftPCStep, pcEvalStep]
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
      rw [hstep, List.append_assoc]
      exact pcLinesAux_shift_local axioms pref rest (acc ++ [pcEvalStep axioms acc s])

private theorem getD_of_getLast?_some {α : Type} [Inhabited α] {l : List α} {x : α}
    (h : l.getLast? = some x) : 0 < l.length ∧ l.getD (l.length - 1) default = x := by
  cases l with
  | nil => simp at h
  | cons a rest =>
      refine ⟨Nat.succ_pos _, ?_⟩
      have hne : a :: rest ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne] at h
      injection h with hl
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
        ← List.getLast_eq_getElem hne]
      exact hl

/-! ## Re-exports from `PNP.MaltsevLinearCSPLowerBounds` -/

/-- Re-export of `PNP.MaltsevLinearCSPLowerBounds.PCDerivesAtDeg`. -/
abbrev PCDerivesAtDeg := PNP.MaltsevLinearCSPLowerBounds.PCDerivesAtDeg

/-- Re-export of `PNP.MaltsevLinearCSPLowerBounds.pcDerives_of_eval_bool_zero`. -/
theorem pcDerives_of_eval_bool_zero {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (q : MvPolynomial (Fin n) R)
    (hzero : ∀ α : Fin n → Bool, MvPolynomial.eval (boolAssign R α) q = 0) :
    PCDerivesAtDeg R axioms (max (polyDeg q) 2) q :=
  PNP.MaltsevLinearCSPLowerBounds.pcDerives_of_eval_bool_zero axioms q hzero

/-- Re-export of `PNP.MaltsevLinearCSPLowerBounds.pc_subst_deg_le`. -/
theorem pc_subst_deg_le {F : Type} [Field F] {N N' D_ax D_bool : Nat}
    {axioms : List (MvPolynomial (Fin N) F)} {axioms' : List (MvPolynomial (Fin N') F)}
    (P : Fin N → MvPolynomial (Fin N') F) {B : Nat}
    (hP : ∀ u, polyDeg (P u) ≤ B)
    (hax : ∀ f ∈ axioms, PCDerivesAtDeg F axioms' D_ax (MvPolynomial.bind₁ P f))
    (hbool : ∀ u, PCDerivesAtDeg F axioms' D_bool (P u ^ 2 - P u))
    (π : PCProof F axioms) :
    ∃ π' : PCProof F axioms', π'.deg ≤ max (max D_ax D_bool) (B * π.deg + B) :=
  PNP.MaltsevLinearCSPLowerBounds.pc_subst_deg_le P hP hax hbool π

/-- Re-export of `PNP.MaltsevLinearCSPLowerBounds.expanderMod2CSP_pc_pcr_deg_lb`. -/
theorem expanderMod2CSP_pc_pcr_deg_lb {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    {n : Nat} (hn : 30804 ≤ n) :
    (∀ π : PCProof F ((cspToCNF (expanderMod2CSP n)).map (clausePoly F)),
      (n / 604) / 3 - 2 ≤ π.deg) ∧
    (∀ π : PCRProof F (cspToCNF (expanderMod2CSP n)),
      (n / 604) / 3 - 2 ≤ π.deg) :=
  PNP.MaltsevLinearCSPLowerBounds.expanderMod2CSP_pc_pcr_deg_lb h2 hn

/-- Re-export of `PNP.MaltsevLinearCSPLowerBounds.expanderMod3CSP_pc_pcr_deg_lb`. -/
theorem expanderMod3CSP_pc_pcr_deg_lb {F : Type} [Field F] (h3 : (3 : F) ≠ 0)
    {n : Nat} (hn : 32616 ≤ n) :
    (∀ π : PCProof F ((cspToCNF (expanderMod3CSP n)).map (clausePoly F)),
      (n / 604) / 3 - 2 ≤ π.deg) ∧
    (∀ π : PCRProof F (cspToCNF (expanderMod3CSP n)),
      (n / 604) / 3 - 2 ≤ π.deg) :=
  PNP.MaltsevLinearCSPLowerBounds.expanderMod3CSP_pc_pcr_deg_lb h3 hn

/-- Re-export of `PNP.MaltsevLinearCSPLowerBounds.lin2_lin3_exp_dagRes_sa_sos_pc_lb`. -/
abbrev lin2_lin3_exp_dagRes_sa_sos_pc_lb :=
  @PNP.MaltsevLinearCSPLowerBounds.lin2_lin3_exp_dagRes_sa_sos_pc_lb

/-! ## Section 3: Polynomial-Size `PC_{𝔽_p}` & `Res(⊕)` Refutations + Characteristic Incomparability -/

private theorem field_pivot_combo {F : Type} [Field F] {m : Nat}
    (u' a0 col : Fin m → F) (a0p : F) (p : Fin m) :
    ∑ i : Fin m, (u' i - if i = p then (∑ r : Fin m, u' r * a0 r) / a0p else 0) * col i =
      ∑ i : Fin m, u' i * (col i - (a0 i / a0p) * col p) := by
  simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, mul_sub]
  congr 1
  have hdiv : ∀ i : Fin m, u' i * ((a0 i / a0p) * col p) = (u' i * a0 i) * (col p / a0p) :=
    fun i => by rw [← mul_assoc, mul_div_assoc', mul_div_assoc', div_mul_eq_mul_div]
  simp_rw [hdiv, ← Finset.sum_mul, div_mul_eq_mul_div, mul_div_assoc']

/-- **Gaussian-Elimination Farkas Dual Over Any Field (`field_inconsistent_has_dual`):**
If an `m × n` linear system `A x = b` over a field `F` has no solution `x : Fin n → F`, then
there exists `u : Fin m → F` such that `uᵀ A = 0` and `uᵀ b = 1`. -/
theorem field_inconsistent_has_dual {F : Type} [Field F] [DecidableEq F] :
    ∀ (m n : Nat) (A : Fin m → Fin n → F) (b : Fin m → F),
      (∀ x : Fin n → F, ∃ i : Fin m, (∑ j : Fin n, A i j * x j) ≠ b i) →
      ∃ u : Fin m → F,
        (∀ j : Fin n, ∑ i : Fin m, u i * A i j = 0) ∧
        (∑ i : Fin m, u i * b i = 1)
  | m, 0, A, b, hinc => by
      obtain ⟨p, hp⟩ := hinc Fin.elim0
      have hbp : b p ≠ 0 := by simpa using hp.symm
      refine ⟨fun i => if i = p then (b p)⁻¹ else 0, fun j => j.elim0, ?_⟩
      simp [inv_mul_cancel₀ hbp]
  | m, n + 1, A, b, hinc => by
      by_cases hex : ∃ p : Fin m, A p 0 ≠ 0
      · obtain ⟨p, hp0⟩ := hex
        let A' : Fin m → Fin n → F := fun i j => A i j.succ - (A i 0 / A p 0) * A p j.succ
        let b' : Fin m → F := fun i => b i - (A i 0 / A p 0) * b p
        have hinc' : ∀ x' : Fin n → F, ∃ i : Fin m, (∑ j : Fin n, A' i j * x' j) ≠ b' i := by
          intro x'
          let x0 : F := (b p - ∑ j : Fin n, A p j.succ * x' j) / A p 0
          obtain ⟨i, hi⟩ := hinc (Fin.cons x0 x')
          refine ⟨i, fun heq => hi ?_⟩
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          have hlin : (∑ j : Fin n, A i j.succ * x' j) =
              (∑ j : Fin n, A' i j * x' j) + (A i 0 / A p 0) * ∑ j : Fin n, A p j.succ * x' j := by
            dsimp only [A']
            simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, sub_add_cancel]
          rw [hlin, heq]
          dsimp only [x0, b']
          rw [mul_div_assoc', ← div_mul_eq_mul_div, mul_sub]
          abel
        obtain ⟨u', hu'A, hu'b⟩ := field_inconsistent_has_dual m n A' b' hinc'
        let c0 : F := (∑ r : Fin m, u' r * A r 0) / A p 0
        let u : Fin m → F := fun i => u' i - (if i = p then c0 else 0)
        refine ⟨u, ?_, ?_⟩
        · intro j
          cases j using Fin.cases with
          | zero =>
              dsimp only [u]
              simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
                Finset.mem_univ, ↓reduceIte]
              dsimp only [c0]
              rw [div_mul_cancel₀ _ hp0, sub_self]
          | succ j' =>
              have hcol := field_pivot_combo u' (fun i => A i 0) (fun i => A i j'.succ) (A p 0) p
              exact hcol.trans (hu'A j')
        · have hrhs := field_pivot_combo u' (fun i => A i 0) b (A p 0) p
          exact hrhs.trans hu'b
      · push Not at hex
        let A' : Fin m → Fin n → F := fun i j => A i j.succ
        have hinc' : ∀ x' : Fin n → F, ∃ i : Fin m, (∑ j : Fin n, A' i j * x' j) ≠ b i := by
          intro x'
          obtain ⟨i, hi⟩ := hinc (Fin.cons 0 x')
          refine ⟨i, fun heq => hi ?_⟩
          rw [Fin.sum_univ_succ]
          simp [hex i, A', heq]
        obtain ⟨u, huA, hub⟩ := field_inconsistent_has_dual m n A' b hinc'
        refine ⟨u, ?_, hub⟩
        intro j
        cases j using Fin.cases with
        | zero => simp [hex]
        | succ j' => exact huA j'

/-- Size- and degree-tracked Polynomial Calculus derivation `PCDeriv axioms q`. -/
private structure PCDeriv {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (q : MvPolynomial (Fin n) R) where
  steps : List (PCStep R n)
  last_eq : (pcLines axioms steps).getLast? = some q
  maxDeg : Nat
  deg_le : ∀ p ∈ pcLines axioms steps, polyDeg p ≤ maxDeg
  totalSize : Nat
  size_le : ((pcLines axioms steps).map polySize).sum ≤ totalSize

private def pcDeriv_weaken {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {q : MvPolynomial (Fin n) R}
    (d : PCDeriv axioms q) {D S : Nat} (hD : d.maxDeg ≤ D) (hS : d.totalSize ≤ S) :
    PCDeriv axioms q where
  steps := d.steps
  last_eq := d.last_eq
  maxDeg := D
  deg_le := fun p hp => le_trans (d.deg_le p hp) hD
  totalSize := S
  size_le := le_trans d.size_le hS

private def pcDeriv_zero {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) : PCDeriv axioms (0 : MvPolynomial (Fin n) R) where
  steps := [.lincomb 0 0 0 0]
  last_eq := by simp [pcLines, pcLinesAux, pcEvalStep]
  maxDeg := 0
  deg_le := fun p hp => by
    simp only [pcLines, pcLinesAux, pcEvalStep, zero_smul, add_zero, List.nil_append,
      List.mem_singleton] at hp
    subst hp; simp [polyDeg]
  totalSize := 0
  size_le := by
    simp [pcLines, pcLinesAux, pcEvalStep, polySize]

private noncomputable def pcDeriv_axiom_mem {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {f : MvPolynomial (Fin n) R} (hf : f ∈ axioms) :
    PCDeriv axioms f :=
  let hex : ∃ j : Nat, ∃ _ : j < axioms.length, axioms[j] = f := List.getElem_of_mem hf
  let j : Nat := hex.choose
  have hj : j < axioms.length := hex.choose_spec.choose
  have haxf : axioms[j] = f := hex.choose_spec.choose_spec
  { steps := [.axiomStep j]
    last_eq := by
      rw [← haxf]
      simp [pcLines, pcLinesAux, pcEvalStep, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj]
    maxDeg := polyDeg f
    deg_le := fun p hp => by
      simp only [pcLines, pcLinesAux, pcEvalStep, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj, Option.getD_some, List.nil_append,
        List.mem_singleton] at hp
      subst hp; rw [haxf]
    totalSize := polySize f
    size_le := by
      rw [← haxf]
      simp [pcLines, pcLinesAux, pcEvalStep, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj] }

private def pcDeriv_bool {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (i : Fin n) :
    PCDeriv axioms (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin n) R) where
  steps := [.boolStep i]
  last_eq := by simp [pcLines, pcLinesAux, pcEvalStep]
  maxDeg := 2
  deg_le := fun p hp => by
    simp only [pcLines, pcLinesAux, pcEvalStep, List.nil_append, List.mem_singleton] at hp
    subst hp
    dsimp only [polyDeg]; rw [sub_eq_add_neg]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · have h1 := MvPolynomial.totalDegree_pow (MvPolynomial.X i : MvPolynomial (Fin n) R) 2
      have h2 := polyDeg_X_le (R := R) i; dsimp only [polyDeg] at h2; omega
    · have h2 := polyDeg_X_le (R := R) i; rw [← polyDeg_neg] at h2; dsimp only [polyDeg] at h2
      omega
  totalSize := 2
  size_le := by
    simp only [pcLines, pcLinesAux, pcEvalStep, List.nil_append, List.map_singleton, List.sum_singleton]
    rw [sub_eq_add_neg]
    have hs := polySize_add_le (MvPolynomial.X i ^ 2 : MvPolynomial (Fin n) R) (-MvPolynomial.X i)
    have hp2 : polySize (MvPolynomial.X i ^ 2 : MvPolynomial (Fin n) R) ≤ 1 := by
      rw [sq]
      have hx := polySize_X_le (R := R) i
      exact le_trans (polySize_mul_le _ _) (by have := Nat.mul_le_mul hx hx; omega)
    have hn1 : polySize (-MvPolynomial.X i : MvPolynomial (Fin n) R) ≤ 1 := by
      rw [polySize_neg]; exact polySize_X_le i
    omega

private noncomputable def pcDeriv_lincomb {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {p q : MvPolynomial (Fin n) R}
    (a b : R) (dp : PCDeriv axioms p) (dq : PCDeriv axioms q) :
    PCDeriv axioms (a • p + b • q) :=
  let L₁ := pcLines axioms dp.steps
  let L₂ := pcLines axioms dq.steps
  have h1 := getD_of_getLast?_some (α := MvPolynomial (Fin n) R) dp.last_eq
  have h2 := getD_of_getLast?_some (α := MvPolynomial (Fin n) R) dq.last_eq
  let comb := dp.steps ++ dq.steps.map (shiftPCStep L₁.length) ++
    [.lincomb a (L₁.length - 1) b (L₁.length + (L₂.length - 1))]
  have hlines_pre : pcLines axioms (dp.steps ++ dq.steps.map (shiftPCStep L₁.length)) = L₁ ++ L₂ := by
    dsimp only [pcLines, L₁, L₂]
    rw [pcLinesAux_append_local]
    have h := pcLinesAux_shift_local axioms (pcLinesAux axioms [] dp.steps) dq.steps []
    rw [List.append_nil] at h; exact h
  have hget1 : (L₁ ++ L₂).getD (L₁.length - 1) 0 = p := by
    have hL1 : 0 < L₁.length := h1.1
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD]
    exact h1.2
  have hget2 : (L₁ ++ L₂).getD (L₁.length + (L₂.length - 1)) 0 = q := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    exact h2.2
  have hlines : pcLines axioms comb = (L₁ ++ L₂) ++ [a • p + b • q] := by
    dsimp only [pcLines, comb]
    rw [pcLinesAux_append_local]
    change pcLinesAux axioms (pcLines axioms (dp.steps ++ dq.steps.map (shiftPCStep L₁.length))) _ = _
    rw [hlines_pre]
    simp only [pcLinesAux, pcEvalStep, hget1, hget2]
  { steps := comb
    last_eq := by rw [hlines, List.getLast?_concat]
    maxDeg := max dp.maxDeg dq.maxDeg
    deg_le := fun r hr => by
      rw [hlines] at hr
      rcases List.mem_append.mp hr with h12 | hlast
      · rcases List.mem_append.mp h12 with hL1 | hL2
        · exact le_trans (dp.deg_le r hL1) (le_max_left _ _)
        · exact le_trans (dq.deg_le r hL2) (le_max_right _ _)
      · obtain rfl := List.mem_singleton.mp hlast
        have hp_d : polyDeg p ≤ dp.maxDeg := dp.deg_le p (List.mem_of_getLast? dp.last_eq)
        have hq_d : polyDeg q ≤ dq.maxDeg := dq.deg_le q (List.mem_of_getLast? dq.last_eq)
        dsimp only [polyDeg] at hp_d hq_d ⊢
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
        · exact le_trans (MvPolynomial.totalDegree_smul_le a p) (le_trans hp_d (le_max_left _ _))
        · exact le_trans (MvPolynomial.totalDegree_smul_le b q) (le_trans hq_d (le_max_right _ _))
    totalSize := dp.totalSize + dq.totalSize + (polySize p + polySize q)
    size_le := by
      rw [hlines, List.map_append, List.map_append, List.sum_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
      have hsz : polySize (a • p + b • q) ≤ polySize p + polySize q := by
        refine le_trans (polySize_add_le _ _) (Nat.add_le_add (polySize_smul_le a p) (polySize_smul_le b q))
      have hL1 := dp.size_le
      have hL2 := dq.size_le
      dsimp only [L₁, L₂] at hL1 hL2 ⊢
      omega }

private noncomputable def pcDeriv_add {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {p q : MvPolynomial (Fin n) R}
    (dp : PCDeriv axioms p) (dq : PCDeriv axioms q) : PCDeriv axioms (p + q) :=
  let d := pcDeriv_lincomb (1 : R) 1 dp dq
  { steps := d.steps
    last_eq := by simpa only [one_smul] using d.last_eq
    maxDeg := d.maxDeg
    deg_le := d.deg_le
    totalSize := d.totalSize
    size_le := d.size_le }

private noncomputable def pcDeriv_sub {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {p q : MvPolynomial (Fin n) R}
    (dp : PCDeriv axioms p) (dq : PCDeriv axioms q) : PCDeriv axioms (p - q) :=
  let d := pcDeriv_lincomb (1 : R) (-1 : R) dp dq
  { steps := d.steps
    last_eq := by simpa only [one_smul, neg_smul, sub_eq_add_neg] using d.last_eq
    maxDeg := d.maxDeg
    deg_le := d.deg_le
    totalSize := d.totalSize
    size_le := d.size_le }

private noncomputable def pcDeriv_smul {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (a : R) {p : MvPolynomial (Fin n) R}
    (dp : PCDeriv axioms p) : PCDeriv axioms (a • p) :=
  let L := pcLines axioms dp.steps
  have h1 := getD_of_getLast?_some (α := MvPolynomial (Fin n) R) dp.last_eq
  let steps := dp.steps ++ [.lincomb a (L.length - 1) 0 (L.length - 1)]
  have hlines : pcLines axioms steps = L ++ [a • p] := by
    dsimp only [pcLines, steps]
    rw [pcLinesAux_append_local]
    change pcLinesAux axioms L [.lincomb a (L.length - 1) 0 (L.length - 1)] = _
    simp only [pcLinesAux, pcEvalStep, zero_smul, add_zero]
    rw [show (0 : MvPolynomial (Fin n) R) = default from rfl, h1.2]
  { steps := steps
    last_eq := by rw [hlines, List.getLast?_concat]
    maxDeg := dp.maxDeg
    deg_le := fun r hr => by
      rw [hlines] at hr
      rcases List.mem_append.mp hr with hL | hlast
      · exact dp.deg_le r hL
      · obtain rfl := List.mem_singleton.mp hlast
        have hp_d : polyDeg p ≤ dp.maxDeg := dp.deg_le p (List.mem_of_getLast? dp.last_eq)
        exact le_trans (MvPolynomial.totalDegree_smul_le a p) hp_d
    totalSize := dp.totalSize + polySize p
    size_le := by
      rw [hlines, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hsz := polySize_smul_le a p
      have hL := dp.size_le
      dsimp only [L] at hL ⊢
      omega }

private noncomputable def pcDeriv_mulVar {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {p : MvPolynomial (Fin n) R}
    (v : Fin n) (dp : PCDeriv axioms p) :
    PCDeriv axioms (MvPolynomial.X v * p) :=
  let L := pcLines axioms dp.steps
  have h1 := getD_of_getLast?_some (α := MvPolynomial (Fin n) R) dp.last_eq
  let steps := dp.steps ++ [.mulVar (L.length - 1) v]
  have hlines : pcLines axioms steps = L ++ [MvPolynomial.X v * p] := by
    dsimp only [pcLines, steps]
    rw [pcLinesAux_append_local]
    change pcLinesAux axioms L [.mulVar (L.length - 1) v] = _
    simp only [pcLinesAux, pcEvalStep]
    rw [show (0 : MvPolynomial (Fin n) R) = default from rfl, h1.2]
  { steps := steps
    last_eq := by rw [hlines, List.getLast?_concat]
    maxDeg := max dp.maxDeg (polyDeg p + 1)
    deg_le := fun r hr => by
      rw [hlines] at hr
      rcases List.mem_append.mp hr with hL | hlast
      · exact le_trans (dp.deg_le r hL) (le_max_left _ _)
      · obtain rfl := List.mem_singleton.mp hlast
        have hm := MvPolynomial.totalDegree_mul (MvPolynomial.X v : MvPolynomial (Fin n) R) p
        have hx := polyDeg_X_le (R := R) v
        have hmp : polyDeg (MvPolynomial.X v * p) ≤ polyDeg p + 1 := by
          dsimp only [polyDeg] at hx ⊢; omega
        exact le_trans hmp (le_max_right _ _)
    totalSize := dp.totalSize + polySize p
    size_le := by
      rw [hlines, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hsz : polySize (MvPolynomial.X v * p) ≤ polySize p := by
        have h1 := polySize_mul_le (MvPolynomial.X v : MvPolynomial (Fin n) R) p
        have h2 := polySize_X_le (R := R) v
        exact le_trans h1 (by simpa using Nat.mul_le_mul_right (polySize p) h2)
      have hL := dp.size_le
      dsimp only [L] at hL ⊢
      omega }

private theorem polyDeg_monomial_mul_le {R : Type} [CommRing R] {n : Nat}
    (μ : Fin n →₀ Nat) (c : R) (p : MvPolynomial (Fin n) R) :
    polyDeg (MvPolynomial.monomial μ c * p) ≤ polyDeg p + μ.sum fun _ e => e := by
  have hm := MvPolynomial.totalDegree_mul (MvPolynomial.monomial μ c) p
  have hμ : polyDeg (MvPolynomial.monomial μ c) ≤ μ.sum fun _ e => e := by
    dsimp only [polyDeg]; exact MvPolynomial.totalDegree_monomial_le μ c
  dsimp only [polyDeg] at hμ ⊢; omega

private theorem polySize_monomial_mul_le {R : Type} [CommRing R] {n : Nat}
    (μ : Fin n →₀ Nat) (c : R) (p : MvPolynomial (Fin n) R) :
    polySize (MvPolynomial.monomial μ c * p) ≤ polySize p := by
  have h1 : polySize (MvPolynomial.monomial μ c) ≤ 1 := by
    dsimp only [polySize]
    exact le_trans (Finset.card_le_card (MvPolynomial.support_monomial_subset)) (by simp)
  simpa using le_trans (polySize_mul_le (MvPolynomial.monomial μ c) p)
    (Nat.mul_le_mul_right (polySize p) h1)

private theorem pcDeriv_mul_monomial {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)}
    (μ : Fin n →₀ Nat) (c : R) {p : MvPolynomial (Fin n) R}
    (dp : PCDeriv axioms p) :
    ∃ d' : PCDeriv axioms (MvPolynomial.monomial μ c * p),
      d'.maxDeg ≤ max dp.maxDeg (polyDeg p + μ.sum fun _ e => e) ∧
      d'.totalSize ≤ dp.totalSize + ((μ.sum fun _ e => e) + 1) * (polySize p + 1) := by
  classical
  suffices hgen : ∀ (k : Nat) (μ : Fin n →₀ Nat) (p : MvPolynomial (Fin n) R)
      (dp : PCDeriv axioms p), μ.sum (fun _ e => e) = k →
      ∃ d' : PCDeriv axioms (MvPolynomial.monomial μ c * p),
        d'.maxDeg ≤ max dp.maxDeg (polyDeg p + k) ∧
        d'.totalSize ≤ dp.totalSize + (k + 1) * (polySize p + 1) from
    hgen (μ.sum fun _ e => e) μ p dp rfl
  intro k
  induction k with
  | zero =>
      intro μ p dp hk
      have hμ0 : μ = 0 := by
        ext v; by_contra hne
        have hmem : v ∈ μ.support := Finsupp.mem_support_iff.mpr hne
        have hle : μ v ≤ μ.sum (fun _ e => e) :=
          Finset.single_le_sum (f := fun u => μ u) (fun _ _ => Nat.zero_le _) hmem
        have hk0 : μ.sum (fun _ e => e) = 0 := hk
        exact absurd (Nat.le_trans hle (Nat.le_of_eq hk0)) (Nat.not_le_of_gt (Nat.pos_of_ne_zero hne))
      subst hμ0
      have hm : MvPolynomial.monomial (0 : Fin n →₀ Nat) c * p = c • p := by
        rw [← MvPolynomial.C_apply, MvPolynomial.C_mul']
      let d0 := pcDeriv_smul c dp
      let dres : PCDeriv axioms (MvPolynomial.monomial (0 : Fin n →₀ Nat) c * p) :=
        { steps := d0.steps, last_eq := by rw [hm]; exact d0.last_eq,
          maxDeg := d0.maxDeg, deg_le := d0.deg_le, totalSize := d0.totalSize, size_le := d0.size_le }
      refine ⟨dres, ?_, ?_⟩
      · exact le_max_left _ _
      · have hsz : dres.totalSize = dp.totalSize + polySize p := rfl
        omega
  | succ k ih =>
      intro μ p dp hk
      have hex : ∃ v : Fin n, 0 < μ v := by
        by_contra hall; push Not at hall
        have hμ0 : μ = 0 := by ext v; exact Nat.eq_zero_of_le_zero (hall v)
        rw [hμ0] at hk; simp at hk
      obtain ⟨v, _⟩ := hex
      let μ' : Fin n →₀ Nat := μ - Finsupp.single v 1
      have hμ_eq : μ = Finsupp.single v 1 + μ' := by
        ext u; dsimp only [μ']; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases huv : v = u
        · subst huv; simp; omega
        · simp [huv]
      have hsum' : μ'.sum (fun _ e => e) = k := by
        have hadd := Finsupp.sum_add_index' (f := Finsupp.single v 1) (g := μ')
          (h := fun (_ : Fin n) (e : Nat) => e) (fun _ => rfl) (fun _ _ _ => rfl)
        rw [← hμ_eq, hk, Finsupp.sum_single_index rfl] at hadd; omega
      have hXdeg : polyDeg (MvPolynomial.X v * p) ≤ polyDeg p + 1 := by
        have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.X v : MvPolynomial (Fin n) R) p
        have h2 := polyDeg_X_le (R := R) v; dsimp only [polyDeg] at h2 ⊢; omega
      have hXsz : polySize (MvPolynomial.X v * p) ≤ polySize p := by
        have h1 := polySize_mul_le (MvPolynomial.X v : MvPolynomial (Fin n) R) p
        have h2 := polySize_X_le (R := R) v
        exact le_trans h1 (by simpa using Nat.mul_le_mul_right (polySize p) h2)
      let dXp := pcDeriv_mulVar v dp
      obtain ⟨drec, hrec_deg, hrec_sz⟩ := ih μ' (MvPolynomial.X v * p) dXp hsum'
      have hmeq : MvPolynomial.monomial μ c * p = MvPolynomial.monomial μ' c * (MvPolynomial.X v * p) := by
        have hm1 : MvPolynomial.monomial μ c = MvPolynomial.monomial μ' c * MvPolynomial.X v := by
          rw [hμ_eq, add_comm, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
        rw [hm1, mul_assoc]
      let dres : PCDeriv axioms (MvPolynomial.monomial μ c * p) :=
        { steps := drec.steps, last_eq := by rw [hmeq]; exact drec.last_eq,
          maxDeg := drec.maxDeg, deg_le := drec.deg_le, totalSize := drec.totalSize, size_le := drec.size_le }
      refine ⟨dres, ?_, ?_⟩
      · have hd1 : dres.maxDeg = drec.maxDeg := rfl
        have hd2 : dXp.maxDeg = max dp.maxDeg (polyDeg p + 1) := rfl
        have h1 : polyDeg (MvPolynomial.X v * p) + k ≤ polyDeg p + (k + 1) := by omega
        omega
      · have hd1 : dres.totalSize = drec.totalSize := rfl
        have hd2 : dXp.totalSize = dp.totalSize + polySize p := rfl
        have h1 : (k + 1) * (polySize (MvPolynomial.X v * p) + 1) ≤ (k + 1) * (polySize p + 1) :=
          Nat.mul_le_mul_left _ (Nat.succ_le_succ hXsz)
        rw [Nat.succ_mul (k + 1)]
        omega

private theorem pcDeriv_mul_poly {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)}
    (r : MvPolynomial (Fin n) R) {p : MvPolynomial (Fin n) R}
    (dp : PCDeriv axioms p) :
    ∃ d' : PCDeriv axioms (r * p),
      d'.maxDeg ≤ max dp.maxDeg (polyDeg p + polyDeg r) ∧
      d'.totalSize ≤ (polySize r + 1) * (dp.totalSize + (polyDeg r + 2) * (polySize p + 1)) +
        (polySize r + 1) * (polySize r + 1) * (polySize p + 1) := by
  classical
  have hsz_sum_gen : ∀ s : Finset (Fin n →₀ Nat),
      polySize (∑ ν ∈ s, MvPolynomial.monomial ν (r.coeff ν) * p) ≤ s.card * polySize p := by
    intro s
    induction s using Finset.induction with
    | empty => simp [polySize]
    | @insert ν u hν ihu =>
        rw [Finset.sum_insert hν, Finset.card_insert_of_notMem hν, Nat.succ_mul]
        have ha := polySize_add_le (MvPolynomial.monomial ν (r.coeff ν) * p)
          (∑ x ∈ u, MvPolynomial.monomial x (r.coeff x) * p)
        have hm := polySize_monomial_mul_le ν (r.coeff ν) p
        have ihu' : polySize (∑ x ∈ u, MvPolynomial.monomial x (r.coeff x) * p) ≤ u.card * polySize p := ihu
        exact le_trans ha (le_trans (Nat.add_le_add hm ihu') (by omega))
  have hfin : ∀ s : Finset (Fin n →₀ Nat),
      (∀ μ ∈ s, μ.sum (fun _ e => e) ≤ polyDeg r) →
      ∃ d' : PCDeriv axioms (∑ μ ∈ s, MvPolynomial.monomial μ (r.coeff μ) * p),
        d'.maxDeg ≤ max dp.maxDeg (polyDeg p + polyDeg r) ∧
        d'.totalSize ≤ (s.card + 1) * (dp.totalSize + (polyDeg r + 2) * (polySize p + 1)) +
          s.card * s.card * (polySize p + 1) := by
    intro s hs
    induction s using Finset.induction with
    | empty =>
        let dz : PCDeriv axioms (∑ μ ∈ (∅ : Finset (Fin n →₀ Nat)), MvPolynomial.monomial μ (r.coeff μ) * p) :=
          { steps := (pcDeriv_zero axioms).steps,
            last_eq := by simpa using (pcDeriv_zero axioms).last_eq,
            maxDeg := 0, deg_le := (pcDeriv_zero axioms).deg_le,
            totalSize := 0, size_le := (pcDeriv_zero axioms).size_le }
        exact ⟨dz, Nat.zero_le _, Nat.zero_le _⟩
    | @insert μ t hμ ih =>
        obtain ⟨dt, ht_deg, ht_sz⟩ := ih fun ν hν => hs ν (Finset.mem_insert_of_mem hν)
        obtain ⟨dμ, hμ_deg, hμ_sz⟩ := pcDeriv_mul_monomial μ (r.coeff μ) dp
        let dsum := pcDeriv_add dμ dt
        have hdeg_μ := hs μ (Finset.mem_insert_self μ t)
        have hsz_μ : polySize (MvPolynomial.monomial μ (r.coeff μ) * p) ≤ polySize p :=
          polySize_monomial_mul_le μ (r.coeff μ) p
        have hsz_sum' : polySize (∑ x ∈ t, MvPolynomial.monomial x (r.coeff x) * p) ≤ t.card * polySize p :=
          hsz_sum_gen t
        let d_ins : PCDeriv axioms (∑ ν ∈ insert μ t, MvPolynomial.monomial ν (r.coeff ν) * p) :=
          { steps := dsum.steps,
            last_eq := by rw [Finset.sum_insert hμ]; exact dsum.last_eq,
            maxDeg := dsum.maxDeg, deg_le := dsum.deg_le,
            totalSize := dsum.totalSize, size_le := dsum.size_le }
        refine ⟨d_ins, ?_, ?_⟩
        · have h1 : d_ins.maxDeg = max dμ.maxDeg dt.maxDeg := rfl
          omega
        · rw [Finset.card_insert_of_notMem hμ]
          have h1 : d_ins.totalSize = dμ.totalSize + dt.totalSize +
              (polySize (MvPolynomial.monomial μ (r.coeff μ) * p) +
                polySize (∑ x ∈ t, MvPolynomial.monomial x (r.coeff x) * p)) := rfl
          have h2 : dμ.totalSize ≤ dp.totalSize + (polyDeg r + 1) * (polySize p + 1) :=
            le_trans hμ_sz (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ hdeg_μ)) _)
          have hts : t.card * polySize p ≤ t.card * (polySize p + 1) :=
            Nat.mul_le_mul_left _ (Nat.le_succ _)
          have hpd : (polyDeg r + 2) * (polySize p + 1) =
              (polyDeg r + 1) * (polySize p + 1) + (polySize p + 1) := Nat.succ_mul _ _
          have htc1 : (t.card + 1 + 1) * (dp.totalSize + (polyDeg r + 2) * (polySize p + 1)) =
              (t.card + 1) * (dp.totalSize + (polyDeg r + 2) * (polySize p + 1)) +
              (dp.totalSize + (polyDeg r + 2) * (polySize p + 1)) := Nat.succ_mul _ _
          have htc2 : (t.card + 1) * (t.card + 1) = t.card * t.card + 2 * t.card + 1 := by
            rw [Nat.succ_mul, Nat.mul_succ]; omega
          have hstep1 : dμ.totalSize + polySize (MvPolynomial.monomial μ (r.coeff μ) * p) ≤
              dp.totalSize + (polyDeg r + 2) * (polySize p + 1) := by
            rw [hpd]; omega
          have hstep2 : dt.totalSize + polySize (∑ x ∈ t, MvPolynomial.monomial x (r.coeff x) * p) ≤
              (t.card + 1) * (dp.totalSize + (polyDeg r + 2) * (polySize p + 1)) +
              (t.card * t.card * (polySize p + 1) + t.card * (polySize p + 1)) := by
            omega
          have hstep3 : ((t.card + 1) * (dp.totalSize + (polyDeg r + 2) * (polySize p + 1)) +
              (t.card * t.card * (polySize p + 1) + t.card * (polySize p + 1))) +
              (dp.totalSize + (polyDeg r + 2) * (polySize p + 1)) ≤
              (t.card + 1 + 1) * (dp.totalSize + (polyDeg r + 2) * (polySize p + 1)) +
              (t.card + 1) * (t.card + 1) * (polySize p + 1) := by
            simp only [htc2, Nat.add_mul, Nat.one_mul, Nat.two_mul t.card]
            omega
          omega
  obtain ⟨d', hd_deg, hd_sz⟩ := hfin r.support fun μ hμ =>
    Finset.le_sup (f := fun ν : Fin n →₀ Nat => ν.sum fun _ e => e) hμ
  have heq_r : (∑ μ ∈ r.support, MvPolynomial.monomial μ (r.coeff μ) * p) = r * p := by
    rw [← Finset.sum_mul, ← MvPolynomial.as_sum r]
  let d_out : PCDeriv axioms (r * p) :=
    { steps := d'.steps, last_eq := by rw [← heq_r]; exact d'.last_eq,
      maxDeg := d'.maxDeg, deg_le := d'.deg_le, totalSize := d'.totalSize, size_le := d'.size_le }
  refine ⟨d_out, hd_deg, ?_⟩
  have hsc : r.support.card = polySize r := rfl
  have hd_sz' : d_out.totalSize = d'.totalSize := rfl
  rw [hsc] at hd_sz
  have hsq : polySize r * polySize r * (polySize p + 1) ≤
      (polySize r + 1) * (polySize r + 1) * (polySize p + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
  omega

private theorem polySize_of_polyDeg_le_one {R : Type} [CommRing R] {n : Nat}
    (q : MvPolynomial (Fin n) R) (hq : polyDeg q ≤ 1) :
    polySize q ≤ n + 1 := by
  classical
  let T : Finset (Fin n →₀ Nat) := insert 0 (Finset.univ.image fun v : Fin n => Finsupp.single v 1)
  have hsub : q.support ⊆ T := by
    intro μ hμ
    have hsum : μ.sum (fun _ e => e) ≤ 1 :=
      le_trans (Finset.le_sup (f := fun ν : Fin n →₀ Nat => ν.sum fun _ e => e) hμ) hq
    by_cases h0 : μ = 0
    · subst h0; exact Finset.mem_insert_self _ _
    · have hex : ∃ v : Fin n, 0 < μ v := by
        by_contra hall; push Not at hall
        exact h0 (by ext v; exact Nat.eq_zero_of_le_zero (hall v))
      obtain ⟨v, _⟩ := hex
      have hmem_v : v ∈ μ.support := Finsupp.mem_support_iff.mpr (by omega)
      have hle_v := Finset.single_le_sum (f := fun u => μ u) (fun _ _ => Nat.zero_le _) hmem_v
      have hv1 : μ v = 1 := by change μ v ≤ μ.sum (fun _ e => e) at hle_v; omega
      have heq : μ = Finsupp.single v 1 := by
        ext u; by_cases huv : u = v
        · subst huv; simp [hv1]
        · have hnot : u ∉ μ.support := fun hu => by
            have h2 := Finset.add_sum_erase (s := μ.support) (f := fun x => μ x) hmem_v
            have hge := Finset.single_le_sum (f := fun x => μ x) (fun _ _ => Nat.zero_le _)
              (Finset.mem_erase.mpr ⟨huv, hu⟩)
            have hu1 := Finsupp.mem_support_iff.mp hu
            change μ v + ∑ x ∈ μ.support.erase v, μ x = μ.sum (fun _ e => e) at h2
            omega
          simp [Finsupp.notMem_support_iff.mp hnot, huv]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, heq.symm⟩)
  have hcard : T.card ≤ 1 + n := by
    refine le_trans (Finset.card_insert_le _ _) ?_
    rw [Nat.add_comm 1 n]
    have hci : (Finset.univ.image fun v : Fin n => Finsupp.single v 1).card ≤ n := by
      simpa [Finset.card_univ, Fintype.card_fin] using
        (Finset.card_image_le (f := fun v : Fin n => Finsupp.single v 1)
          (s := (Finset.univ : Finset (Fin n))))
    exact Nat.add_le_add_right hci 1
  dsimp only [polySize]
  have := le_trans (Finset.card_le_card hsub) hcard
  omega

private noncomputable def linValPoly {p n : Nat} (v : Fin n) :
    MvPolynomial (Fin (n * p)) (ZMod p) :=
  ((List.finRange p).map fun a : Fin p =>
    (a.val : ZMod p) • MvPolynomial.X (cspVar v a)).sum

private noncomputable def linDomSumPrefix {p n : Nat} (v : Fin n) (xs : List (Fin p)) :
    MvPolynomial (Fin (n * p)) (ZMod p) :=
  (xs.map fun a : Fin p => MvPolynomial.X (cspVar v a)).sum

private noncomputable def linDomProdPrefix {p n : Nat} (v : Fin n) (xs : List (Fin p)) :
    MvPolynomial (Fin (n * p)) (ZMod p) :=
  (xs.map fun a : Fin p => (1 : MvPolynomial (Fin (n * p)) (ZMod p)) -
    MvPolynomial.X (cspVar v a)).prod

private noncomputable def linDomSum {p n : Nat} (v : Fin n) :
    MvPolynomial (Fin (n * p)) (ZMod p) :=
  linDomSumPrefix v (List.finRange p) - 1

private theorem polyDeg_linDomSumPrefix_le {p n : Nat} (hp : NeZero p) (v : Fin n) :
    ∀ xs : List (Fin p), polyDeg (linDomSumPrefix v xs) ≤ 1
  | [] => by simp [linDomSumPrefix, polyDeg]
  | a :: rest => by
      dsimp only [linDomSumPrefix, polyDeg]
      rw [List.map_cons, List.sum_cons]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · exact polyDeg_X_le _
      · exact polyDeg_linDomSumPrefix_le hp v rest

private theorem polyDeg_linDomProdPrefix_le {p n : Nat} (hp : NeZero p) (v : Fin n) :
    ∀ xs : List (Fin p), polyDeg (linDomProdPrefix (p := p) v xs) ≤ xs.length
  | [] => by simp [linDomProdPrefix, polyDeg]
  | a :: rest => by
      dsimp only [linDomProdPrefix, polyDeg]
      rw [List.map_cons, List.prod_cons, List.length_cons]
      have hm := MvPolynomial.totalDegree_mul
        ((1 : MvPolynomial (Fin (n * p)) (ZMod p)) - MvPolynomial.X (cspVar v a))
        (linDomProdPrefix (p := p) v rest)
      have h1 : polyDeg ((1 : MvPolynomial (Fin (n * p)) (ZMod p)) -
          MvPolynomial.X (cspVar v a)) ≤ 1 := by
        have hx := polyDeg_X_le (R := ZMod p) (cspVar v a)
        rw [← polyDeg_neg] at hx
        dsimp only [polyDeg] at hx ⊢; rw [sub_eq_add_neg]
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) hx)
      have ih := polyDeg_linDomProdPrefix_le hp v rest
      dsimp only [polyDeg] at h1 ih
      exact le_trans hm (le_trans (Nat.add_le_add h1 ih) (by rw [Nat.add_comm]))

private theorem polyDeg_linValPoly_le {p n : Nat} (_hp : NeZero p) (v : Fin n) :
    polyDeg (linValPoly (p := p) v) ≤ 1 := by
  have hgen : ∀ xs : List (Fin p),
      polyDeg ((xs.map fun a : Fin p => (a.val : ZMod p) •
        (MvPolynomial.X (cspVar v a) : MvPolynomial (Fin (n * p)) (ZMod p))).sum) ≤ 1 := by
    intro xs; induction xs with
    | nil => simp [polyDeg]
    | cons a rest ih =>
        rw [List.map_cons, List.sum_cons]
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ih)
        exact le_trans (MvPolynomial.totalDegree_smul_le _ _) (polyDeg_X_le _)
  exact hgen (List.finRange p)

private theorem polySize_linValPoly_le {p n : Nat} (v : Fin n) :
    polySize (linValPoly (p := p) v) ≤ p := by
  have hgen : ∀ ys : List (Fin p),
      polySize ((ys.map fun a : Fin p => (a.val : ZMod p) •
        (MvPolynomial.X (cspVar v a) : MvPolynomial (Fin (n * p)) (ZMod p))).sum) ≤
      ys.length := by
    intro ys; induction ys with
    | nil => simp [polySize]
    | cons a rest ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons]
        exact le_trans (polySize_add_le _ _)
          (le_trans (Nat.add_le_add (le_trans (polySize_smul_le _ _) (polySize_X_le (R := ZMod p) _)) ih)
            (by rw [Nat.add_comm]))
  have h1 := hgen (List.finRange p)
  rw [List.length_finRange] at h1; exact h1

private theorem polySize_linDomSumPrefix_le {p n : Nat} (v : Fin n) :
    ∀ ys : List (Fin p), polySize (linDomSumPrefix (p := p) v ys) ≤ ys.length
  | [] => by simp [linDomSumPrefix, polySize]
  | y :: ys' => by
      dsimp only [linDomSumPrefix]; rw [List.map_cons, List.sum_cons, List.length_cons]
      exact le_trans (polySize_add_le _ _)
        (le_trans (Nat.add_le_add (polySize_X_le (R := ZMod p) _)
          (polySize_linDomSumPrefix_le v ys')) (by rw [Nat.add_comm]))

private theorem polySize_linDomProdPrefix_le {p n : Nat} (v : Fin n) :
    ∀ ys : List (Fin p), polySize (linDomProdPrefix (p := p) v ys) ≤ 2 ^ ys.length
  | [] => by simpa [linDomProdPrefix] using polySize_C_le (1 : ZMod p) (n := n * p)
  | y :: ys' => by
      dsimp only [linDomProdPrefix]; rw [List.map_cons, List.prod_cons, List.length_cons]
      have hC1 : polySize (1 : MvPolynomial (Fin (n * p)) (ZMod p)) ≤ 1 := polySize_C_le (1 : ZMod p)
      have hX1 : polySize (-MvPolynomial.X (cspVar v y) : MvPolynomial (Fin (n * p)) (ZMod p)) ≤ 1 := by
        rw [polySize_neg]; exact polySize_X_le (R := ZMod p) _
      have h2 : polySize ((1 : MvPolynomial (Fin (n * p)) (ZMod p)) -
          MvPolynomial.X (cspVar v y)) ≤ 2 := by
        rw [sub_eq_add_neg]
        exact le_trans (polySize_add_le _ _) (Nat.add_le_add hC1 hX1)
      have hm := polySize_mul_le
        ((1 : MvPolynomial (Fin (n * p)) (ZMod p)) - MvPolynomial.X (cspVar v y))
        (linDomProdPrefix (p := p) v ys')
      have ih := polySize_linDomProdPrefix_le v ys'
      rw [Nat.pow_succ']; exact le_trans hm (by have := Nat.mul_le_mul h2 ih; omega)

private theorem polySize_X_mul_linDomSumPrefix_le {p n : Nat} (v : Fin n) (a : Fin p) :
    ∀ ys : List (Fin p),
      polySize (MvPolynomial.X (cspVar v a) * linDomSumPrefix (p := p) v ys :
        MvPolynomial (Fin (n * p)) (ZMod p)) ≤ ys.length
  | [] => by simp [linDomSumPrefix, polySize]
  | y :: ys' => by
      dsimp only [linDomSumPrefix]; rw [List.map_cons, List.sum_cons, mul_add, List.length_cons]
      have h1 := polySize_add_le
        (MvPolynomial.X (cspVar v a) * MvPolynomial.X (cspVar v y) : MvPolynomial (Fin (n * p)) (ZMod p))
        (MvPolynomial.X (cspVar v a) * (ys'.map fun a => MvPolynomial.X (cspVar v a)).sum)
      have hm := polySize_mul_le
        (MvPolynomial.X (cspVar v a) : MvPolynomial (Fin (n * p)) (ZMod p))
        (MvPolynomial.X (cspVar v y))
      have hXa := polySize_X_le (R := ZMod p) (cspVar v a)
      have hXy := polySize_X_le (R := ZMod p) (cspVar v y)
      have h2 : polySize (MvPolynomial.X (cspVar v a) * MvPolynomial.X (cspVar v y) :
          MvPolynomial (Fin (n * p)) (ZMod p)) ≤ 1 :=
        le_trans hm (by have := Nat.mul_le_mul hXa hXy; omega)
      have ih : polySize (MvPolynomial.X (cspVar v a) *
          (ys'.map fun a => MvPolynomial.X (cspVar v a)).sum :
          MvPolynomial (Fin (n * p)) (ZMod p)) ≤ ys'.length :=
        polySize_X_mul_linDomSumPrefix_le v a ys'
      omega

private theorem linUniq_mem_axioms {p k n : Nat} (I : CSPInstance (linTemplate p k) n)
    (v : Fin n) {a b : Fin p} (hab : a ≠ b) :
    (MvPolynomial.X (cspVar v a) * MvPolynomial.X (cspVar v b) :
      MvPolynomial (Fin (n * p)) (ZMod p)) ∈ (cspToCNF I).map (clausePoly (ZMod p)) := by
  have hcl : ([⟨homVar v a, false⟩, ⟨homVar v b, false⟩] : Clause (n * p)) ∈ cspToCNF I := by
    dsimp only [cspToCNF, homCNF]
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    refine List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩
    refine List.mem_flatMap.mpr ⟨a, List.mem_finRange a, ?_⟩
    exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_finRange b, decide_eq_true hab⟩, rfl⟩
  have hcp : clausePoly (ZMod p) ([⟨homVar v a, false⟩, ⟨homVar v b, false⟩] : Clause (n * p)) =
      MvPolynomial.X (cspVar v a) * MvPolynomial.X (cspVar v b) := by
    simp [clausePoly, litPoly, cspVar]
  rw [← hcp]
  exact List.mem_map.mpr ⟨_, hcl, rfl⟩

private theorem linDom_mem_axioms {p k n : Nat} (I : CSPInstance (linTemplate p k) n) (v : Fin n) :
    linDomProdPrefix v (List.finRange p) ∈ (cspToCNF I).map (clausePoly (ZMod p)) := by
  have hcl : ((List.finRange p).map fun a : Fin p => (⟨homVar v a, true⟩ : Lit (n * p))) ∈
      cspToCNF I := by
    dsimp only [cspToCNF, homCNF]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩))
  have hcp : clausePoly (ZMod p) ((List.finRange p).map fun a : Fin p =>
      (⟨homVar v a, true⟩ : Lit (n * p))) = linDomProdPrefix v (List.finRange p) := by
    dsimp only [clausePoly, linDomProdPrefix]
    rw [List.map_map]; congr 1
  rw [← hcp]
  exact List.mem_map.mpr ⟨_, hcl, rfl⟩

private theorem pcDeriv_linDomSum {p k n : Nat} (hp : Nat.Prime p)
    (I : CSPInstance (linTemplate p k) n) (v : Fin n) :
    ∃ d : PCDeriv ((cspToCNF I).map (clausePoly (ZMod p))) (linDomSum v),
      d.maxDeg ≤ max p 2 ∧
      d.totalSize ≤ (p + 20) * 8 ^ (p + 1) + 2 ^ p := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let axioms := (cspToCNF I).map (clausePoly (ZMod p))
  have hrec : ∀ xs : List (Fin p), xs.Nodup →
      ∃ d : PCDeriv axioms (linDomProdPrefix v xs - (1 - linDomSumPrefix v xs)),
        d.maxDeg ≤ max xs.length 2 ∧
        d.totalSize ≤ (xs.length + 16) * 8 ^ (xs.length + 1) := by
    intro xs hnd
    induction xs with
    | nil =>
        have h0 : linDomProdPrefix (p := p) v [] - (1 - linDomSumPrefix (p := p) v []) = 0 := by
          simp [linDomProdPrefix, linDomSumPrefix]
        let dz : PCDeriv axioms (linDomProdPrefix (p := p) v [] - (1 - linDomSumPrefix (p := p) v [])) :=
          { steps := (pcDeriv_zero axioms).steps,
            last_eq := by rw [h0]; exact (pcDeriv_zero axioms).last_eq,
            maxDeg := 0, deg_le := (pcDeriv_zero axioms).deg_le,
            totalSize := 0, size_le := (pcDeriv_zero axioms).size_le }
        exact ⟨dz, Nat.zero_le _, Nat.zero_le _⟩
    | cons a rest ih =>
        obtain ⟨ha_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
        obtain ⟨d_rest, hdeg_rest, hsz_rest⟩ := ih hrest_nd
        let Xa : MvPolynomial (Fin (n * p)) (ZMod p) := MvPolynomial.X (cspVar v a)
        have hprod_sum : ∀ ys : List (Fin p), (∀ b ∈ ys, a ≠ b) →
            ∃ dp : PCDeriv axioms (Xa * linDomSumPrefix v ys),
              dp.maxDeg ≤ 2 ∧ dp.totalSize ≤ 2 * ys.length + ys.length * ys.length := by
          intro ys hne
          induction ys with
          | nil =>
              have hz : Xa * linDomSumPrefix v [] = 0 := by simp [linDomSumPrefix]
              let dz : PCDeriv axioms (Xa * linDomSumPrefix v []) :=
                { steps := (pcDeriv_zero axioms).steps,
                  last_eq := by rw [hz]; exact (pcDeriv_zero axioms).last_eq,
                  maxDeg := 0, deg_le := (pcDeriv_zero axioms).deg_le,
                  totalSize := 0, size_le := (pcDeriv_zero axioms).size_le }
              exact ⟨dz, Nat.zero_le _, Nat.zero_le _⟩
          | cons b bs ihb =>
              obtain ⟨d_bs, hd_bs, hs_bs⟩ := ihb (fun u hu => hne u (List.mem_cons_of_mem b hu))
              have hab : a ≠ b := hne b List.mem_cons_self
              have hd_ab : polyDeg (Xa * MvPolynomial.X (cspVar v b)) ≤ 2 := by
                have hm := MvPolynomial.totalDegree_mul Xa (MvPolynomial.X (cspVar v b))
                have hXa := polyDeg_X_le (R := ZMod p) (cspVar v a)
                have hXb := polyDeg_X_le (R := ZMod p) (cspVar v b)
                dsimp only [polyDeg, Xa] at hm hXa hXb ⊢; omega
              let d_ab := pcDeriv_axiom_mem (linUniq_mem_axioms I v hab)
              let dsum := pcDeriv_add d_ab d_bs
              have hd_ab_deg : d_ab.maxDeg ≤ 2 := by
                have h1 : d_ab.maxDeg = polyDeg (Xa * MvPolynomial.X (cspVar v b)) := rfl
                omega
              have hEq : Xa * linDomSumPrefix v (b :: bs) =
                  Xa * MvPolynomial.X (cspVar v b) + Xa * linDomSumPrefix v bs := by
                dsimp only [linDomSumPrefix]; rw [List.map_cons, List.sum_cons, mul_add]
              have hsz1 : polySize (Xa * MvPolynomial.X (cspVar v b)) ≤ 1 := by
                have hm := polySize_mul_le Xa (MvPolynomial.X (cspVar v b))
                have hXa := polySize_X_le (R := ZMod p) (cspVar v a)
                have hXb := polySize_X_le (R := ZMod p) (cspVar v b)
                exact le_trans hm (by simpa using Nat.mul_le_mul hXa hXb)
              have hsz2 : polySize (Xa * linDomSumPrefix v bs) ≤ bs.length :=
                polySize_X_mul_linDomSumPrefix_le v a bs
              let d_res : PCDeriv axioms (Xa * linDomSumPrefix v (b :: bs)) :=
                { steps := dsum.steps,
                  last_eq := by rw [hEq]; exact dsum.last_eq,
                  maxDeg := dsum.maxDeg, deg_le := dsum.deg_le,
                  totalSize := dsum.totalSize, size_le := dsum.size_le }
              refine ⟨d_res, ?_, ?_⟩
              · have h1 : d_res.maxDeg = max d_ab.maxDeg d_bs.maxDeg := rfl
                have h2 : d_ab.maxDeg = polyDeg (Xa * MvPolynomial.X (cspVar v b)) := rfl
                omega
              · have h1 : d_res.totalSize = d_ab.totalSize + d_bs.totalSize +
                    (polySize (Xa * MvPolynomial.X (cspVar v b)) + polySize (Xa * linDomSumPrefix v bs)) := rfl
                have h2 : d_ab.totalSize = polySize (Xa * MvPolynomial.X (cspVar v b)) := rfl
                have hsq : (bs.length + 1) * (bs.length + 1) = bs.length * bs.length + 2 * bs.length + 1 := by
                  rw [Nat.succ_mul, Nat.mul_succ]; omega
                rw [List.length_cons, Nat.mul_succ 2, hsq]
                omega
        obtain ⟨d_tail, hdeg_tail, hsz_tail⟩ := hprod_sum rest fun b hb h => ha_nin (h ▸ hb)
        let Erest := linDomProdPrefix v rest - (1 - linDomSumPrefix v rest)
        have hEdeg : polyDeg Erest ≤ max rest.length 1 := by
          have hp1 := polyDeg_linDomProdPrefix_le ‹_› v rest
          have hs1 := polyDeg_linDomSumPrefix_le ‹_› v rest
          have hc1 : polyDeg (1 : MvPolynomial (Fin (n * p)) (ZMod p)) ≤ 0 := by simp [polyDeg]
          have hnegS : polyDeg (-linDomSumPrefix (p := p) v rest) ≤ 1 := by
            rw [polyDeg_neg]; exact hs1
          have h1mS : polyDeg (1 - linDomSumPrefix (p := p) v rest) ≤ 1 := by
            dsimp only [polyDeg] at hc1 hnegS ⊢; rw [sub_eq_add_neg]
            exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by omega) (by omega))
          have hneg1mS : polyDeg (-(1 - linDomSumPrefix (p := p) v rest)) ≤ 1 := by
            rw [polyDeg_neg]; exact h1mS
          dsimp only [Erest, polyDeg] at hp1 hneg1mS ⊢; rw [sub_eq_add_neg]
          exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by omega) (by omega))
        have hEsz : polySize Erest ≤ 2 ^ rest.length + rest.length + 1 := by
          have hP := polySize_linDomProdPrefix_le (p := p) v rest
          have hS : polySize (-linDomSumPrefix (p := p) v rest) ≤ rest.length := by
            rw [polySize_neg]; exact polySize_linDomSumPrefix_le v rest
          have hC : polySize (1 : MvPolynomial (Fin (n * p)) (ZMod p)) ≤ 1 := polySize_C_le _
          have h1mS : polySize (-(1 - linDomSumPrefix (p := p) v rest)) ≤ 1 + rest.length := by
            rw [polySize_neg, sub_eq_add_neg]
            exact le_trans (polySize_add_le _ _) (Nat.add_le_add hC hS)
          dsimp only [Erest]; rw [sub_eq_add_neg]
          exact le_trans (polySize_add_le _ _) (by have := Nat.add_le_add hP h1mS; omega)
        have h1mXa_deg : polyDeg ((1 : MvPolynomial (Fin (n * p)) (ZMod p)) - Xa) ≤ 1 := by
          have hX := polyDeg_X_le (R := ZMod p) (cspVar v a)
          rw [← polyDeg_neg] at hX
          dsimp only [polyDeg, Xa] at hX ⊢; rw [sub_eq_add_neg]
          exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) hX)
        have h1mXa_sz : polySize ((1 : MvPolynomial (Fin (n * p)) (ZMod p)) - Xa) ≤ 2 := by
          have hC : polySize (1 : MvPolynomial (Fin (n * p)) (ZMod p)) ≤ 1 := by
            simpa using polySize_C_le (1 : ZMod p) (n := n * p)
          have hX : polySize (-Xa) ≤ 1 := by rw [polySize_neg]; exact polySize_X_le (R := ZMod p) _
          rw [sub_eq_add_neg]
          exact le_trans (polySize_add_le _ _) (Nat.add_le_add hC hX)
        obtain ⟨d_mul, hd_mul, hs_mul⟩ := pcDeriv_mul_poly (1 - Xa) d_rest
        let dcomb := pcDeriv_add d_mul d_tail
        have hId : linDomProdPrefix v (a :: rest) - (1 - linDomSumPrefix v (a :: rest)) =
            (1 - Xa) * Erest + Xa * linDomSumPrefix v rest := by
          dsimp only [linDomProdPrefix, linDomSumPrefix, Erest, Xa]
          simp only [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons,
            sub_mul, mul_sub, one_mul, mul_one]
          abel
        let d_step : PCDeriv axioms (linDomProdPrefix v (a :: rest) - (1 - linDomSumPrefix v (a :: rest))) :=
          { steps := dcomb.steps,
            last_eq := by rw [hId]; exact dcomb.last_eq,
            maxDeg := dcomb.maxDeg, deg_le := dcomb.deg_le,
            totalSize := dcomb.totalSize, size_le := dcomb.size_le }
        refine ⟨d_step, ?_, ?_⟩
        · have h0 : d_step.maxDeg = dcomb.maxDeg := rfl
          have h1 : dcomb.maxDeg = max d_mul.maxDeg d_tail.maxDeg := rfl
          dsimp only [Erest] at hEdeg
          rw [List.length_cons]; omega
        · have h0 : d_step.totalSize = dcomb.totalSize := rfl
          have h1 : dcomb.totalSize = d_mul.totalSize + d_tail.totalSize +
              (polySize ((1 - Xa) * Erest) + polySize (Xa * linDomSumPrefix v rest)) := rfl
          have h2 : polySize ((1 - Xa) * Erest) ≤ 2 * (2 ^ rest.length + rest.length + 1) :=
            le_trans (polySize_mul_le _ _) (Nat.mul_le_mul h1mXa_sz hEsz)
          have h3 : polySize (Xa * linDomSumPrefix v rest) ≤ rest.length :=
            polySize_X_mul_linDomSumPrefix_le v a rest
          have h2p : 2 ^ rest.length ≤ 8 ^ (rest.length + 1) :=
            le_trans (Nat.pow_le_pow_left (by omega : 2 ≤ 8) rest.length)
              (Nat.pow_le_pow_right (by omega : 1 ≤ 8) (Nat.le_succ _))
          have hr_pow : rest.length * rest.length + rest.length + 1 ≤ 8 ^ (rest.length + 1) := by
            suffices hgen : ∀ m : Nat, m * m + m + 1 ≤ 8 ^ (m + 1) from hgen rest.length
            intro m; induction m with
            | zero => omega
            | succ m ihm =>
                have h8 : 1 ≤ 8 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
                have hsq : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
                  rw [Nat.succ_mul, Nat.mul_succ]; omega
                rw [Nat.pow_succ', hsq]
                omega
          have hpow1 : 8 ^ (rest.length + 1 + 1) = 8 * 8 ^ (rest.length + 1) := by rw [Nat.pow_succ']
          have hds : d_mul.totalSize ≤ 3 * (d_rest.totalSize + 3 * (polySize Erest + 1)) +
              9 * (polySize Erest + 1) := by
            have hsz_1m : polySize (1 - Xa) + 1 ≤ 3 := by omega
            have hdeg_1m : polyDeg (1 - Xa) + 2 ≤ 3 := by omega
            have hterm1 : (polySize (1 - Xa) + 1) * (d_rest.totalSize + (polyDeg (1 - Xa) + 2) * (polySize Erest + 1)) ≤
                3 * (d_rest.totalSize + 3 * (polySize Erest + 1)) :=
              Nat.mul_le_mul hsz_1m (Nat.add_le_add_left (Nat.mul_le_mul_right _ hdeg_1m) _)
            have hterm2 : (polySize (1 - Xa) + 1) * (polySize (1 - Xa) + 1) * (polySize Erest + 1) ≤
                9 * (polySize Erest + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul hsz_1m hsz_1m)
            exact le_trans hs_mul (Nat.add_le_add hterm1 hterm2)
          have h3_rest : 3 * d_rest.totalSize ≤ 3 * (rest.length + 16) * 8 ^ (rest.length + 1) := by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 hsz_rest
          have h_comb : 3 * (rest.length + 16) * 8 ^ (rest.length + 1) + 48 * 8 ^ (rest.length + 1) ≤
              (rest.length + 1 + 16) * (8 * 8 ^ (rest.length + 1)) := by
            rw [← Nat.add_mul, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
          rw [List.length_cons, hpow1]
          omega
  obtain ⟨dE, hdE_deg, hdE_sz⟩ := hrec (List.finRange p) (List.nodup_finRange p)
  have hd_dom : polyDeg (linDomProdPrefix v (List.finRange p)) ≤ p := by
    simpa [List.length_finRange] using polyDeg_linDomProdPrefix_le ‹_› v (List.finRange p)
  let d_ax := pcDeriv_axiom_mem (linDom_mem_axioms I v)
  let d_sub := pcDeriv_sub dE d_ax
  have hId_fin : (linDomProdPrefix v (List.finRange p) - (1 - linDomSumPrefix v (List.finRange p))) -
      linDomProdPrefix v (List.finRange p) = linDomSum v := by
    dsimp only [linDomSum]; abel
  have hsz_dom : polySize (linDomProdPrefix v (List.finRange p)) ≤ 2 ^ p := by
    simpa [List.length_finRange] using polySize_linDomProdPrefix_le (p := p) v (List.finRange p)
  have hsz_E : polySize (linDomProdPrefix v (List.finRange p) - (1 - linDomSumPrefix v (List.finRange p))) ≤
      2 ^ p + p + 1 := by
    have hC1 : polySize (1 : MvPolynomial (Fin (n * p)) (ZMod p)) ≤ 1 := by
      simpa using polySize_C_le (1 : ZMod p) (n := n * p)
    have hS1 : polySize (-linDomSumPrefix (p := p) v (List.finRange p)) ≤ p := by
      rw [polySize_neg]
      simpa [List.length_finRange] using polySize_linDomSumPrefix_le (p := p) v (List.finRange p)
    have h1mS : polySize (-(1 - linDomSumPrefix (p := p) v (List.finRange p))) ≤ 1 + p := by
      rw [polySize_neg, sub_eq_add_neg]
      exact le_trans (polySize_add_le _ _) (Nat.add_le_add hC1 hS1)
    rw [sub_eq_add_neg]
    exact le_trans (polySize_add_le _ _) (by omega)
  let d_out : PCDeriv ((cspToCNF I).map (clausePoly (ZMod p))) (linDomSum v) :=
    { steps := d_sub.steps,
      last_eq := by rw [← hId_fin]; exact d_sub.last_eq,
      maxDeg := d_sub.maxDeg, deg_le := d_sub.deg_le,
      totalSize := d_sub.totalSize, size_le := d_sub.size_le }
  refine ⟨d_out, ?_, ?_⟩
  · have h0 : d_out.maxDeg = d_sub.maxDeg := rfl
    have h1 : d_sub.maxDeg = max dE.maxDeg d_ax.maxDeg := rfl
    have h2 : d_ax.maxDeg = polyDeg (linDomProdPrefix v (List.finRange p)) := rfl
    rw [List.length_finRange] at hdE_deg
    omega
  · have h0 : d_out.totalSize = d_sub.totalSize := rfl
    have h1 : d_sub.totalSize = dE.totalSize + d_ax.totalSize +
        (polySize (linDomProdPrefix v (List.finRange p) - (1 - linDomSumPrefix v (List.finRange p))) +
          polySize (linDomProdPrefix v (List.finRange p))) := rfl
    have h2 : d_ax.totalSize = polySize (linDomProdPrefix v (List.finRange p)) := rfl
    rw [List.length_finRange] at hdE_sz
    have h2p_8 : 2 * 2 ^ p ≤ 8 ^ (p + 1) := by
      rw [Nat.pow_succ']
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega : 2 ≤ 8) p)
    have hp1_8 : p + 1 ≤ 8 ^ (p + 1) := by
      suffices hgen : ∀ m : Nat, m + 1 ≤ 8 ^ (m + 1) from hgen p
      intro m; induction m with
      | zero => omega
      | succ m ihm => rw [Nat.pow_succ']; omega
    have hexp : (p + 20) * 8 ^ (p + 1) = (p + 16) * 8 ^ (p + 1) + 4 * 8 ^ (p + 1) := by
      rw [← Nat.add_mul]
    omega


private noncomputable def linRowPoly {p k n : Nat} (con : CSPConstraint (linTemplate p k) n)
    (rhs : Fin p) : MvPolynomial (Fin (n * p)) (ZMod p) :=
  ((List.finRange con.rel.arity).map fun t => linValPoly (con.scope t)).sum -
    MvPolynomial.C (rhs.val : ZMod p)

private noncomputable def linTupleProd {p n : Nat} :
    List (Fin n) → List (Fin p) → MvPolynomial (Fin (n * p)) (ZMod p)
  | v :: vs, a :: as => MvPolynomial.X (cspVar v a) * linTupleProd vs as
  | _, _ => 1

private noncomputable def linSProd {p n : Nat} :
    List (Fin n) → MvPolynomial (Fin (n * p)) (ZMod p)
  | v :: vs => linDomSumPrefix v (List.finRange p) * linSProd vs
  | [] => 1

private def allListFinTuples (p : Nat) : Nat → List (List (Fin p))
  | 0 => [[]]
  | r + 1 => (List.finRange p).flatMap fun a => (allListFinTuples p r).map (a :: ·)

private theorem allListFinTuples_len {p : Nat} :
    ∀ (r : Nat) (L : List (Fin p)), L ∈ allListFinTuples p r → L.length = r
  | 0, L, hL => by
      simp only [allListFinTuples, List.mem_singleton] at hL; subst hL; rfl
  | r + 1, L, hL => by
      dsimp only [allListFinTuples] at hL
      obtain ⟨a, _, hLa⟩ := List.mem_flatMap.mp hL
      obtain ⟨rest, hrest, rfl⟩ := List.mem_map.mp hLa
      rw [List.length_cons, allListFinTuples_len r rest hrest]

private theorem allListFinTuples_length (p r : Nat) :
    (allListFinTuples p r).length = p ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      dsimp only [allListFinTuples]
      have hfm : ∀ xs : List (Fin p),
          (xs.flatMap fun a => (allListFinTuples p r).map (a :: ·)).length =
            xs.length * (allListFinTuples p r).length := by
        intro xs; induction xs with
        | nil => simp
        | cons x xs' ihx =>
            rw [List.flatMap_cons, List.length_append, List.length_map, ihx,
              List.length_cons, Nat.succ_mul, Nat.add_comm]
      rw [hfm, List.length_finRange, ih, Nat.pow_succ, Nat.mul_comm]

private theorem allListFinTuples_sum_eq {p n : Nat} :
    ∀ (vs : List (Fin n)),
      ((allListFinTuples p vs.length).map (linTupleProd vs)).sum = linSProd vs
  | [] => by simp [allListFinTuples, linTupleProd, linSProd]
  | v :: vs => by
      dsimp only [List.length_cons, allListFinTuples, linSProd]
      have ih := allListFinTuples_sum_eq (p := p) (n := n) vs
      have hfm : ∀ xs : List (Fin p),
          ((xs.flatMap fun a => (allListFinTuples p vs.length).map (a :: ·)).map
            (linTupleProd (v :: vs))).sum =
          (xs.map fun a => MvPolynomial.X (cspVar v a) *
            ((allListFinTuples p vs.length).map (linTupleProd vs)).sum).sum := by
        intro xs; induction xs with
        | nil => simp
        | cons a rest ihr =>
            rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
              List.sum_cons, ihr, List.map_map]
            have hmul : (((allListFinTuples p vs.length).map
                (linTupleProd (v :: vs) ∘ (a :: ·)))).sum =
                MvPolynomial.X (cspVar v a) *
                  ((allListFinTuples p vs.length).map (linTupleProd vs)).sum := by
              have hgen : ∀ ts : List (List (Fin p)),
                  (ts.map (linTupleProd (v :: vs) ∘ (a :: ·))).sum =
                  MvPolynomial.X (cspVar v a) * (ts.map (linTupleProd vs)).sum := by
                intro ts; induction ts with
                | nil => simp
                | cons t ts' iht =>
                    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
                      Function.comp_apply, linTupleProd, iht, mul_add]
              exact hgen _
            rw [hmul]
      have hmul_sum : ∀ xs : List (Fin p),
          (xs.map fun a => MvPolynomial.X (cspVar v a) * linSProd vs).sum =
          (xs.map fun a => MvPolynomial.X (cspVar v a)).sum * linSProd vs := by
        intro xs; induction xs with
        | nil => simp
        | cons a rest ihr =>
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ihr, add_mul]
      rw [hfm, ih, hmul_sum]
      rfl

private theorem polyDeg_linTupleProd_le {p n : Nat} :
    ∀ (vs : List (Fin n)) (τ : List (Fin p)),
      polyDeg (linTupleProd vs τ : MvPolynomial (Fin (n * p)) (ZMod p)) ≤ vs.length
  | [], _ => by simp [linTupleProd, polyDeg]
  | _ :: vs, [] => by simp [linTupleProd, polyDeg]
  | v :: vs, a :: as => by
      dsimp only [linTupleProd, polyDeg]
      rw [List.length_cons]
      have hm := MvPolynomial.totalDegree_mul
        (MvPolynomial.X (cspVar v a) : MvPolynomial (Fin (n * p)) (ZMod p))
        (linTupleProd vs as)
      have hx := polyDeg_X_le (R := ZMod p) (cspVar v a)
      have ih := polyDeg_linTupleProd_le vs as
      dsimp only [polyDeg] at hx ih; omega

private theorem polySize_linTupleProd_le {p n : Nat} :
    ∀ (vs : List (Fin n)) (τ : List (Fin p)),
      polySize (linTupleProd vs τ : MvPolynomial (Fin (n * p)) (ZMod p)) ≤ 1
  | [], _ => by simpa [linTupleProd] using polySize_C_le (1 : ZMod p) (n := n * p)
  | _ :: _, [] => by simpa [linTupleProd] using polySize_C_le (1 : ZMod p) (n := n * p)
  | v :: vs, a :: as => by
      dsimp only [linTupleProd]
      have hm := polySize_mul_le
        (MvPolynomial.X (cspVar v a) : MvPolynomial (Fin (n * p)) (ZMod p))
        (linTupleProd vs as)
      have hx := polySize_X_le (R := ZMod p) (cspVar v a)
      have ih := polySize_linTupleProd_le vs as
      exact le_trans hm (by simpa using Nat.mul_le_mul hx ih)

private theorem polyDeg_linSProd_le {p n : Nat} (hp : NeZero p) :
    ∀ vs : List (Fin n),
      polyDeg (linSProd vs : MvPolynomial (Fin (n * p)) (ZMod p)) ≤ vs.length
  | [] => by simp [linSProd, polyDeg]
  | v :: vs => by
      dsimp only [linSProd, polyDeg]; rw [List.length_cons]
      have hm := MvPolynomial.totalDegree_mul
        (linDomSumPrefix v (List.finRange p)) (linSProd vs)
      have hs := polyDeg_linDomSumPrefix_le hp v (List.finRange p)
      have ih := polyDeg_linSProd_le hp vs
      dsimp only [polyDeg] at hs ih; omega

private theorem polySize_linSProd_le {p n : Nat} :
    ∀ vs : List (Fin n),
      polySize (linSProd vs : MvPolynomial (Fin (n * p)) (ZMod p)) ≤ p ^ vs.length
  | [] => by simpa [linSProd] using polySize_C_le (1 : ZMod p) (n := n * p)
  | v :: vs => by
      dsimp only [linSProd]; rw [List.length_cons, Nat.pow_succ']
      have hSp : polySize (linDomSumPrefix v (List.finRange p)) ≤ p := by
        simpa [List.length_finRange] using polySize_linDomSumPrefix_le (p := p) v (List.finRange p)
      have hm := polySize_mul_le (linDomSumPrefix v (List.finRange p)) (linSProd vs)
      exact le_trans hm (Nat.mul_le_mul hSp (polySize_linSProd_le vs))

private theorem list_sum_split_at {α R : Type} [DecidableEq α] [AddCommMonoid R]
    (a : α) (f : α → R) :
    ∀ xs : List α, xs.Nodup → a ∈ xs →
      (xs.map f).sum = f a + (xs.map fun b => if b = a then 0 else f b).sum
  | [], _, ha => by cases ha
  | x :: xs, hnd, ha => by
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp ha with rfl | hmem
      · have h0 : (xs.map fun b => if b = a then 0 else f b).sum = (xs.map f).sum := by
          congr 1; apply List.map_congr_left
          intro b hb; have hba : b ≠ a := fun h => hx_nin (h ▸ hb); simp [hba]
        simp [h0]
      · have hax : x ≠ a := fun h => hx_nin (h ▸ hmem)
        rw [list_sum_split_at a f xs hxs_nd hmem]
        simp only [hax, ↓reduceIte]
        abel

private theorem polySize_finP_sum_le {p n : Nat} (v : Fin n) (a : Fin p) :
    ∀ ys : List (Fin p),
      polySize ((ys.map fun b => if b = a then 0 else
        (b.val : ZMod p) • (MvPolynomial.X (cspVar v b) *
          (MvPolynomial.X (cspVar v a) : MvPolynomial (Fin (n * p)) (ZMod p)))).sum) ≤ ys.length
  | [] => by simp [polySize]
  | z :: zs => by
      rw [List.map_cons, List.sum_cons, List.length_cons]
      refine le_trans (polySize_add_le _ _)
        (le_trans (Nat.add_le_add ?_ (polySize_finP_sum_le v a zs)) (by rw [Nat.add_comm]))
      by_cases hz : z = a
      · simp [hz, polySize]
      · simp only [hz, ↓reduceIte]
        refine le_trans (polySize_smul_le _ _) ?_
        have hm := polySize_mul_le (MvPolynomial.X (cspVar v z) : MvPolynomial (Fin (n * p)) (ZMod p))
          (MvPolynomial.X (cspVar v a))
        have hXz := polySize_X_le (R := ZMod p) (cspVar v z)
        have hXa := polySize_X_le (R := ZMod p) (cspVar v a)
        exact le_trans hm (by simpa using Nat.mul_le_mul hXz hXa)

private theorem pcDeriv_linVal_sub_mul_X {p k n : Nat} (hp : Nat.Prime p)
    (I : CSPInstance (linTemplate p k) n) (v : Fin n) (a : Fin p) :
    ∃ d : PCDeriv ((cspToCNF I).map (clausePoly (ZMod p)))
        ((linValPoly v - MvPolynomial.C (a.val : ZMod p)) * MvPolynomial.X (cspVar v a)),
      d.maxDeg ≤ 2 ∧ d.totalSize ≤ p * p + 4 * p + 6 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let axioms := (cspToCNF I).map (clausePoly (ZMod p))
  let Xa : MvPolynomial (Fin (n * p)) (ZMod p) := MvPolynomial.X (cspVar v a)
  have hsum : ∀ ys : List (Fin p),
      ∃ d : PCDeriv axioms
          ((ys.map fun b => if b = a then 0 else
            (b.val : ZMod p) • (MvPolynomial.X (cspVar v b) * Xa)).sum),
        d.maxDeg ≤ 2 ∧ d.totalSize ≤ 3 * ys.length + ys.length * ys.length := by
    intro ys
    induction ys with
    | nil =>
        let dz : PCDeriv axioms (([] : List (Fin p)).map fun b =>
            if b = a then 0 else (b.val : ZMod p) • (MvPolynomial.X (cspVar v b) * Xa)).sum :=
          { steps := (pcDeriv_zero axioms).steps,
            last_eq := by simp only [List.map_nil, List.sum_nil]; exact (pcDeriv_zero axioms).last_eq,
            maxDeg := 0, deg_le := (pcDeriv_zero axioms).deg_le,
            totalSize := 0, size_le := (pcDeriv_zero axioms).size_le }
        exact ⟨dz, Nat.zero_le _, Nat.zero_le _⟩
    | cons b bs ih =>
        obtain ⟨dbs, hd_bs, hs_bs⟩ := ih
        have hsq : (bs.length + 1) * (bs.length + 1) = bs.length * bs.length + 2 * bs.length + 1 := by
          rw [Nat.succ_mul, Nat.mul_succ]; omega
        by_cases hba : b = a
        · let dkeep : PCDeriv axioms (((b :: bs).map fun x =>
              if x = a then 0 else (x.val : ZMod p) • (MvPolynomial.X (cspVar v x) * Xa)).sum) :=
            { steps := dbs.steps,
              last_eq := by
                rw [List.map_cons, List.sum_cons]; simp only [hba, ↓reduceIte, zero_add]
                exact dbs.last_eq,
              maxDeg := dbs.maxDeg, deg_le := dbs.deg_le,
              totalSize := dbs.totalSize, size_le := dbs.size_le }
          have hdkeep_d : dkeep.maxDeg = dbs.maxDeg := rfl
          have hdkeep_s : dkeep.totalSize = dbs.totalSize := rfl
          refine ⟨dkeep, hdkeep_d ▸ hd_bs, ?_⟩
          rw [List.length_cons, Nat.mul_succ 3, hsq, hdkeep_s]
          omega
        · have hd_ba : polyDeg (MvPolynomial.X (cspVar v b) * Xa :
              MvPolynomial (Fin (n * p)) (ZMod p)) ≤ 2 := by
            have hm := MvPolynomial.totalDegree_mul
              (MvPolynomial.X (cspVar v b) : MvPolynomial (Fin (n * p)) (ZMod p)) Xa
            have hXb := polyDeg_X_le (R := ZMod p) (cspVar v b)
            have hXa := polyDeg_X_le (R := ZMod p) (cspVar v a)
            dsimp only [polyDeg, Xa] at hm hXb hXa ⊢; omega
          let d_ba := pcDeriv_axiom_mem (linUniq_mem_axioms I v hba)
          let d_sc := pcDeriv_smul (b.val : ZMod p) d_ba
          let d_add := pcDeriv_add d_sc dbs
          have hsz_ba : polySize (MvPolynomial.X (cspVar v b) * Xa :
              MvPolynomial (Fin (n * p)) (ZMod p)) ≤ 1 := by
            have hm := polySize_mul_le (MvPolynomial.X (cspVar v b) : MvPolynomial (Fin (n * p)) (ZMod p)) Xa
            have hXb := polySize_X_le (R := ZMod p) (cspVar v b)
            have hXa := polySize_X_le (R := ZMod p) (cspVar v a)
            exact le_trans hm (by have := Nat.mul_le_mul hXb hXa; omega)
          have hsz_sc : polySize ((b.val : ZMod p) • (MvPolynomial.X (cspVar v b) * Xa)) ≤ 1 :=
            le_trans (polySize_smul_le _ _) hsz_ba
          dsimp only [Xa] at hsz_sc hsz_ba
          have hsz_rest := polySize_finP_sum_le v a bs
          let d_res : PCDeriv axioms (((b :: bs).map fun x =>
              if x = a then 0 else (x.val : ZMod p) • (MvPolynomial.X (cspVar v x) * Xa)).sum) :=
            { steps := d_add.steps,
              last_eq := by
                rw [List.map_cons, List.sum_cons]; simp only [hba, ↓reduceIte]
                exact d_add.last_eq,
              maxDeg := d_add.maxDeg, deg_le := d_add.deg_le,
              totalSize := d_add.totalSize, size_le := d_add.size_le }
          refine ⟨d_res, ?_, ?_⟩
          · have h0 : d_res.maxDeg = d_add.maxDeg := rfl
            have h1 : d_add.maxDeg = max d_sc.maxDeg dbs.maxDeg := rfl
            have h2 : d_sc.maxDeg = d_ba.maxDeg := rfl
            have h3 : d_ba.maxDeg = polyDeg (MvPolynomial.X (cspVar v b) * Xa) := rfl
            omega
          · have h0 : d_res.totalSize = d_add.totalSize := rfl
            have h1 : d_add.totalSize = d_sc.totalSize + dbs.totalSize +
                (polySize ((b.val : ZMod p) • (MvPolynomial.X (cspVar v b) * Xa)) +
                  polySize ((bs.map fun b' => if b' = a then 0 else
                    (b'.val : ZMod p) • (MvPolynomial.X (cspVar v b') * Xa)).sum)) := rfl
            have h2 : d_sc.totalSize = d_ba.totalSize + polySize (MvPolynomial.X (cspVar v b) * Xa) := rfl
            have h3 : d_ba.totalSize = polySize (MvPolynomial.X (cspVar v b) * Xa) := rfl
            dsimp only [Xa] at h1 h2 h3
            rw [h0, h1, h2, h3, List.length_cons, Nat.mul_succ 3, hsq]
            omega
  obtain ⟨d_tail, hd_tail, hs_tail⟩ := hsum (List.finRange p)
  let d_b := pcDeriv_smul (a.val : ZMod p) (pcDeriv_bool axioms (cspVar v a))
  let d_tot := pcDeriv_add d_tail d_b
  have hId : (linValPoly v - MvPolynomial.C (a.val : ZMod p)) * Xa =
      ((List.finRange p).map fun b => if b = a then 0 else
        (b.val : ZMod p) • (MvPolynomial.X (cspVar v b) * Xa)).sum +
      (a.val : ZMod p) • (Xa ^ 2 - Xa) := by
    have hsp := list_sum_split_at a (fun b : Fin p => (b.val : ZMod p) •
        (MvPolynomial.X (cspVar v b) * Xa)) (List.finRange p)
      (List.nodup_finRange p) (List.mem_finRange a)
    have hmul : linValPoly v * Xa = ((List.finRange p).map fun b : Fin p =>
        (b.val : ZMod p) • (MvPolynomial.X (cspVar v b) * Xa)).sum := by
      dsimp only [linValPoly]
      have hgen : ∀ xs : List (Fin p),
          (xs.map fun b : Fin p => (b.val : ZMod p) • MvPolynomial.X (cspVar v b)).sum * Xa =
          (xs.map fun b : Fin p => (b.val : ZMod p) • (MvPolynomial.X (cspVar v b) * Xa)).sum := by
        intro xs; induction xs with
        | nil => simp
        | cons x xs ihx =>
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, add_mul, ihx, smul_mul_assoc]
      exact hgen (List.finRange p)
    have hc_eq : MvPolynomial.C (a.val : ZMod p) * Xa = (a.val : ZMod p) • Xa := by
      rw [Algebra.smul_def]; rfl
    rw [sub_mul, hmul, hsp, hc_eq, sq, smul_sub]
    abel
  have hsz_tail_poly : polySize (((List.finRange p).map fun b => if b = a then 0 else
      (b.val : ZMod p) • (MvPolynomial.X (cspVar v b) * Xa)).sum) ≤ p := by
    simpa [List.length_finRange] using polySize_finP_sum_le v a (List.finRange p)
  have hsz_b : polySize (Xa ^ 2 - Xa) ≤ 2 := by
    rw [sub_eq_add_neg]
    have hneg : polySize (-Xa : MvPolynomial (Fin (n * p)) (ZMod p)) ≤ 1 := by
      rw [polySize_neg]; exact polySize_X_le (R := ZMod p) (cspVar v a)
    refine le_trans (polySize_add_le _ _) (Nat.add_le_add ?_ hneg)
    rw [sq]
    have hm := polySize_mul_le Xa Xa
    have hXa := polySize_X_le (R := ZMod p) (cspVar v a)
    exact le_trans hm (by have := Nat.mul_le_mul hXa hXa; omega)
  let d_res : PCDeriv axioms ((linValPoly v - MvPolynomial.C (a.val : ZMod p)) * Xa) :=
    { steps := d_tot.steps,
      last_eq := by rw [hId]; exact d_tot.last_eq,
      maxDeg := d_tot.maxDeg, deg_le := d_tot.deg_le,
      totalSize := d_tot.totalSize, size_le := d_tot.size_le }
  refine ⟨d_res, ?_, ?_⟩
  · have h0 : d_res.maxDeg = d_tot.maxDeg := rfl
    have h1 : d_tot.maxDeg = max d_tail.maxDeg d_b.maxDeg := rfl
    have h2 : d_b.maxDeg = 2 := rfl
    omega
  · have h0 : d_res.totalSize = d_tot.totalSize := rfl
    have h1 : d_tot.totalSize = d_tail.totalSize + d_b.totalSize +
        (polySize (((List.finRange p).map fun b => if b = a then 0 else
          (b.val : ZMod p) • (MvPolynomial.X (cspVar v b) * Xa)).sum) +
          polySize ((a.val : ZMod p) • (Xa ^ 2 - Xa))) := rfl
    have h2 : d_b.totalSize = 2 + polySize (Xa ^ 2 - Xa) := rfl
    have h3 := polySize_smul_le (a.val : ZMod p) (Xa ^ 2 - Xa)
    rw [List.length_finRange] at hs_tail
    omega

private theorem linTupleProd_split_at {p n : Nat} :
    ∀ (vs : List (Fin n)) (as : List (Fin p)) (idx : Nat) (hidx : idx < vs.length)
      (hlen : as.length = vs.length),
      ∃ rem : MvPolynomial (Fin (n * p)) (ZMod p),
        polyDeg rem ≤ vs.length ∧ polySize rem ≤ 1 ∧
        linTupleProd vs as = MvPolynomial.X (cspVar vs[idx] as[idx]) * rem
  | [], _, idx, hidx, _ => by simp at hidx
  | v :: vs, [], idx, _, hlen => by simp at hlen
  | v :: vs, a :: as, 0, _, hlen =>
      ⟨linTupleProd vs as,
       le_trans (polyDeg_linTupleProd_le vs as) (by simp),
       polySize_linTupleProd_le vs as,
       rfl⟩
  | v :: vs, a :: as, idx + 1, hidx, hlen => by
      have hidx' : idx < vs.length := by simpa using hidx
      have hlen' : as.length = vs.length := by simpa using hlen
      obtain ⟨rem, hd_rem, hs_rem, hprod⟩ := linTupleProd_split_at vs as idx hidx' hlen'
      refine ⟨MvPolynomial.X (cspVar v a) * rem, ?_, ?_, ?_⟩
      · have hm := MvPolynomial.totalDegree_mul
          (MvPolynomial.X (cspVar v a) : MvPolynomial (Fin (n * p)) (ZMod p)) rem
        have hx := polyDeg_X_le (R := ZMod p) (cspVar v a)
        dsimp only [polyDeg] at hx hd_rem ⊢; rw [List.length_cons]; omega
      · have hm := polySize_mul_le
          (MvPolynomial.X (cspVar v a) : MvPolynomial (Fin (n * p)) (ZMod p)) rem
        have hx := polySize_X_le (R := ZMod p) (cspVar v a)
        exact le_trans hm (by simpa using Nat.mul_le_mul hx hs_rem)
      · dsimp only [linTupleProd]; rw [hprod]; simp only [List.getElem_cons_succ]; rw [mul_left_comm]

private noncomputable def linPerStep (p r : Nat) : Nat :=
  2 * p * p + 20 * p + 3 * r * p + 5 * r + 35

private noncomputable def linTupleBound (p r : Nat) : Nat :=
  r * linPerStep p r + (r * p + 2) * (2 * r * p + 12)

private theorem pcDeriv_linRowPoly_tuple {p k n : Nat} (hp : Nat.Prime p)
    (I : CSPInstance (linTemplate p k) n)
    (con : CSPConstraint (linTemplate p k) n) (hcon : con ∈ I.constraints)
    (r : Nat) (hr : r ≤ k) (rhs : Fin p) (hrel : con.rel = linRel p r rhs)
    (hrow_deg : polyDeg (linRowPoly con rhs) ≤ 1)
    (hrow_sz : polySize (linRowPoly con rhs) ≤ r * p + 1)
    (L : List (Fin p)) (hL : L.length = r) :
    ∃ d : PCDeriv ((cspToCNF I).map (clausePoly (ZMod p)))
        (linRowPoly con rhs * linTupleProd ((List.finRange con.rel.arity).map con.scope) L),
      d.maxDeg ≤ k + 2 ∧ d.totalSize ≤ linTupleBound p r := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let axioms := (cspToCNF I).map (clausePoly (ZMod p))
  have har : con.rel.arity = r := by rw [hrel]; rfl
  let vs : List (Fin n) := (List.finRange con.rel.arity).map con.scope
  have hvs_len : vs.length = r := by simp [vs, har]
  let τ : Fin con.rel.arity → Fin p := fun t => L[t.val]'(by omega)
  let τ0 : Fin r → Fin p := fun t => L[t.val]'(by omega)
  have hholds_eq : con.rel.holds τ = (linRel p r rhs).holds τ0 := by
    rcases con with ⟨rel, rel_mem, scope⟩
    dsimp only at hrel ⊢; subst hrel; rfl
  by_cases hsat : con.rel.holds τ = true
  · have htau_sum : ((List.finRange con.rel.arity).map fun t => ((τ t).val : ZMod p)).sum =
        (rhs.val : ZMod p) := by
      have hsat0 : (linRel p r rhs).holds τ0 = true := hholds_eq ▸ hsat
      have hmod : finSumNat τ0 % p = rhs.val := by
        dsimp only [linRel] at hsat0; exact of_decide_eq_true hsat0
      have hnat : (finSumNat τ0 : ZMod p) = (rhs.val : ZMod p) := by
        rw [← hmod, ZMod.natCast_mod]
      have hfin : ((List.finRange con.rel.arity).map fun t => ((τ t).val : ZMod p)).sum =
          (finSumNat τ0 : ZMod p) := by
        rcases con with ⟨rel, rel_mem, scope⟩
        dsimp only at hrel τ0 τ ⊢; subst hrel
        dsimp only [finSumNat]
        have hgen : ∀ ts : List (Fin r),
            (ts.map fun t => ((L[t.val]'(by omega) : Fin p).val : ZMod p)).sum =
            ((ts.map fun t => (L[t.val]'(by omega) : Fin p).val).sum : ZMod p) := by
          intro ts; induction ts with
          | nil => simp
          | cons x xs ihx => simp [ihx]
        exact hgen (List.finRange r)
      rw [hfin, hnat]
    have hrow_eq : linRowPoly con rhs = ((List.finRange con.rel.arity).map fun t =>
        linValPoly (con.scope t) - MvPolynomial.C ((τ t).val : ZMod p)).sum := by
      dsimp only [linRowPoly]
      have hsub : ∀ ts : List (Fin con.rel.arity),
          (ts.map fun t => linValPoly (con.scope t) - MvPolynomial.C ((τ t).val : ZMod p)).sum =
          (ts.map fun t => linValPoly (con.scope t)).sum -
            MvPolynomial.C ((ts.map fun t => ((τ t).val : ZMod p)).sum) := by
        intro ts; induction ts with
        | nil => simp
        | cons x xs ihx =>
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
              List.map_cons, List.sum_cons, map_add, ihx, sub_add_sub_comm]
      rw [hsub, htau_sum]
    have hterm : ∀ ts : List (Fin con.rel.arity), ts.length ≤ r →
        ∃ d : PCDeriv axioms (((ts.map fun t =>
            linValPoly (con.scope t) - MvPolynomial.C ((τ t).val : ZMod p)).sum) *
            linTupleProd vs L),
          d.maxDeg ≤ r + 2 ∧ d.totalSize ≤ ts.length * linPerStep p r := by
      intro ts hts; induction ts with
      | nil =>
          let dz : PCDeriv axioms (((([] : List (Fin con.rel.arity)).map fun t =>
              linValPoly (con.scope t) - MvPolynomial.C ((τ t).val : ZMod p)).sum) *
              linTupleProd vs L) :=
            { steps := (pcDeriv_zero axioms).steps,
              last_eq := by simp only [List.map_nil, List.sum_nil, zero_mul]; exact (pcDeriv_zero axioms).last_eq,
              maxDeg := 0, deg_le := (pcDeriv_zero axioms).deg_le,
              totalSize := 0, size_le := (pcDeriv_zero axioms).size_le }
          exact ⟨dz, Nat.zero_le _, Nat.zero_le _⟩
      | cons t rest ih =>
          obtain ⟨d_rest, hd_rest, hs_rest⟩ := ih (by rw [List.length_cons] at hts; omega)
          have ht_lt : t.val < vs.length := by rw [hvs_len, ← har]; exact t.isLt
          obtain ⟨rem, hd_rem, hs_rem, hsplit⟩ :=
            linTupleProd_split_at vs L t.val ht_lt (by omega)
          have hv_eq : vs[t.val]'ht_lt = con.scope t := by dsimp only [vs]; simp
          have ha_eq : L[t.val]'(by omega) = τ t := rfl
          rw [hv_eq, ha_eq] at hsplit
          obtain ⟨d_base, hd_base, hs_base⟩ := pcDeriv_linVal_sub_mul_X hp I (con.scope t) (τ t)
          obtain ⟨d_mul, hd_mul, hs_mul⟩ := pcDeriv_mul_poly rem d_base
          have hbase_deg : polyDeg ((linValPoly (con.scope t) - MvPolynomial.C ((τ t).val : ZMod p)) *
              MvPolynomial.X (cspVar (con.scope t) (τ t))) ≤ 2 :=
            le_trans (d_base.deg_le _ (List.mem_of_getLast? d_base.last_eq)) hd_base
          have hbase_sz : polySize ((linValPoly (con.scope t) - MvPolynomial.C ((τ t).val : ZMod p)) *
              MvPolynomial.X (cspVar (con.scope t) (τ t))) ≤ p + 1 := by
            have hval_sz : polySize (linValPoly (con.scope t)) ≤ p := polySize_linValPoly_le _
            have h1 := polySize_add_le (linValPoly (con.scope t)) (-MvPolynomial.C ((τ t).val : ZMod p))
            rw [← sub_eq_add_neg] at h1
            have h2 : polySize (-MvPolynomial.C ((τ t).val : ZMod p) :
                MvPolynomial (Fin (n * p)) (ZMod p)) ≤ 1 := by
              rw [polySize_neg]; exact polySize_C_le _
            have hm := polySize_mul_le
              (linValPoly (con.scope t) - MvPolynomial.C ((τ t).val : ZMod p))
              (MvPolynomial.X (cspVar (con.scope t) (τ t)))
            have hx := polySize_X_le (R := ZMod p) (cspVar (con.scope t) (τ t))
            exact le_trans hm (by simpa using Nat.mul_le_mul (le_trans h1 (Nat.add_le_add hval_sz h2)) hx)
          have hmul_assoc : rem * ((linValPoly (con.scope t) - MvPolynomial.C ((τ t).val : ZMod p)) *
                MvPolynomial.X (cspVar (con.scope t) (τ t))) =
              (linValPoly (con.scope t) - MvPolynomial.C ((τ t).val : ZMod p)) * linTupleProd vs L := by
            rw [hsplit, mul_left_comm, mul_comm rem]
          let d_add := pcDeriv_add d_mul d_rest
          have hadd_eq : ((t :: rest).map fun t' =>
                linValPoly (con.scope t') - MvPolynomial.C ((τ t').val : ZMod p)).sum *
                linTupleProd vs L =
              rem * ((linValPoly (con.scope t) - MvPolynomial.C ((τ t).val : ZMod p)) *
                MvPolynomial.X (cspVar (con.scope t) (τ t))) +
              ((rest.map fun t' =>
                linValPoly (con.scope t') - MvPolynomial.C ((τ t').val : ZMod p)).sum *
                linTupleProd vs L) := by
            rw [List.map_cons, List.sum_cons, add_mul, hmul_assoc]
          have hsz_t1 : polySize (rem * ((linValPoly (con.scope t) - MvPolynomial.C ((τ t).val : ZMod p)) *
              MvPolynomial.X (cspVar (con.scope t) (τ t)))) ≤ p + 1 :=
            le_trans (polySize_mul_le _ _) (by simpa using Nat.mul_le_mul hs_rem hbase_sz)
          have hsz_t2 : polySize ((rest.map fun t' =>
                linValPoly (con.scope t') - MvPolynomial.C ((τ t').val : ZMod p)).sum *
                linTupleProd vs L) ≤ rest.length * (p + 1) := by
            have hs1 : polySize (rest.map fun t' =>
                linValPoly (con.scope t') - MvPolynomial.C ((τ t').val : ZMod p)).sum ≤
                rest.length * (p + 1) := by
              have hgen_r : ∀ (rs : List (Fin con.rel.arity)),
                  polySize (rs.map fun t' =>
                    linValPoly (con.scope t') - MvPolynomial.C ((τ t').val : ZMod p)).sum ≤
                  rs.length * (p + 1) := by
                intro rs; induction rs with
                | nil => simp [polySize]
                | cons x xs ihx =>
                    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
                    refine le_trans (polySize_add_le _ _)
                      (le_trans (Nat.add_le_add ?_ ihx) (by rw [Nat.add_comm]))
                    rw [sub_eq_add_neg]
                    refine le_trans (polySize_add_le _ _) (Nat.add_le_add (polySize_linValPoly_le (p := p) _) ?_)
                    rw [polySize_neg]; exact polySize_C_le _
              exact hgen_r rest
            exact le_trans (polySize_mul_le _ _) (by simpa using Nat.mul_le_mul hs1 (polySize_linTupleProd_le vs L))
          have hrest_le : rest.length ≤ r := by rw [List.length_cons] at hts; omega
          let d_step : PCDeriv axioms (((t :: rest).map fun t' =>
              linValPoly (con.scope t') - MvPolynomial.C ((τ t').val : ZMod p)).sum *
              linTupleProd vs L) :=
            { steps := d_add.steps,
              last_eq := by rw [hadd_eq]; exact d_add.last_eq,
              maxDeg := d_add.maxDeg, deg_le := d_add.deg_le,
              totalSize := d_add.totalSize, size_le := d_add.size_le }
          refine ⟨d_step, ?_, ?_⟩
          · have h0 : d_step.maxDeg = d_add.maxDeg := rfl
            have h1 : d_add.maxDeg = max d_mul.maxDeg d_rest.maxDeg := rfl
            rw [hvs_len] at hd_rem
            omega
          · have h0 : d_step.totalSize = d_add.totalSize := rfl
            have h1 : d_add.totalSize = d_mul.totalSize + d_rest.totalSize +
                  (polySize (rem * ((linValPoly (con.scope t) - MvPolynomial.C ((τ t).val : ZMod p)) *
                    MvPolynomial.X (cspVar (con.scope t) (τ t)))) +
                    polySize ((rest.map fun t' =>
                      linValPoly (con.scope t') - MvPolynomial.C ((τ t').val : ZMod p)).sum *
                      linTupleProd vs L)) := rfl
            rw [hvs_len] at hd_rem
            have hdm : d_mul.totalSize ≤ 2 * (p * p + 4 * p + 6 + (r + 2) * (p + 2)) + 4 * (p + 2) := by
              have hm1 : polySize rem + 1 ≤ 2 := by omega
              have hd1 : polyDeg rem + 2 ≤ r + 2 := by omega
              have hs1 : polySize ((linValPoly (con.scope t) - MvPolynomial.C ((τ t).val : ZMod p)) *
                  MvPolynomial.X (cspVar (con.scope t) (τ t))) + 1 ≤ p + 2 := by omega
              have ht1 := Nat.mul_le_mul hm1 (Nat.add_le_add hs_base (Nat.mul_le_mul hd1 hs1))
              have ht2 := Nat.mul_le_mul (Nat.mul_le_mul hm1 hm1) hs1
              exact le_trans hs_mul (Nat.add_le_add ht1 ht2)
            have hinner : 2 * (p * p + 4 * p + 6 + (r + 2) * (p + 2)) + 4 * (p + 2) =
                2 * p * p + 16 * p + 2 * r * p + 4 * r + 28 := by
              have hr2 : (r + 2) * (p + 2) = r * p + 2 * r + 2 * p + 4 := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
              rw [hr2, Nat.mul_add 2, Nat.mul_add 2, Nat.mul_add 2, Nat.mul_add 2,
                Nat.mul_assoc 2 p p, Nat.mul_assoc 2 r p]
              omega
            have hmul_sum : rest.length * (p + 1) ≤ r * p + r := by
              have hrp := Nat.mul_le_mul_right (p + 1) hrest_le
              rw [Nat.mul_add r p 1, Nat.mul_one] at hrp
              exact hrp
            have h3rp : 3 * r * p = 2 * r * p + r * p := by
              rw [show 3 * r = 2 * r + r from by omega, Nat.add_mul]
            rw [hinner] at hdm
            rw [h0, h1, List.length_cons, Nat.succ_mul rest.length]
            dsimp only [linPerStep] at hs_rest ⊢
            rw [h3rp] at hs_rest ⊢
            omega
    obtain ⟨d_rowL, hd_rowL, hs_rowL⟩ := hterm (List.finRange con.rel.arity) (by simp [har])
    let d_full : PCDeriv axioms (linRowPoly con rhs * linTupleProd vs L) :=
      { steps := d_rowL.steps,
        last_eq := by rw [hrow_eq]; exact d_rowL.last_eq,
        maxDeg := d_rowL.maxDeg, deg_le := d_rowL.deg_le,
        totalSize := d_rowL.totalSize, size_le := d_rowL.size_le }
    have hfd : d_full.maxDeg = d_rowL.maxDeg := rfl
    have hfs : d_full.totalSize = d_rowL.totalSize := rfl
    have hlen_fr : (List.finRange con.rel.arity).length = r := by rw [List.length_finRange, har]
    rw [hlen_fr] at hs_rowL
    exact ⟨d_full, by omega, le_trans (hfs ▸ hs_rowL) (Nat.le_add_right _ _)⟩
  · have hforb_mem : linTupleProd vs L ∈ axioms := by
      have hcl : ((List.finRange con.rel.arity).map fun t =>
          (⟨homVar (con.scope t) (τ t), false⟩ : Lit (n * p))) ∈ cspToCNF I := by
        dsimp only [cspToCNF, homCNF, cspToRelHom]
        refine List.mem_append_right _ (List.mem_map.mpr
          ⟨(List.finRange con.rel.arity).map fun t => (con.scope t, τ t), ?_,
            by simp only [List.map_map]; rfl⟩)
        refine List.mem_flatMap.mpr ⟨con, hcon, ?_⟩
        refine List.mem_map.mpr ⟨τ, List.mem_filter.mpr ⟨mem_allFinTuples τ, ?_⟩, rfl⟩
        simp [hsat]
      have hcp : clausePoly (ZMod p) ((List.finRange con.rel.arity).map fun t =>
          (⟨homVar (con.scope t) (τ t), false⟩ : Lit (n * p))) = linTupleProd vs L := by
        have hgen : ∀ (xs : List (Fin con.rel.arity)) (ws : List (Fin n)) (as : List (Fin p)),
            ws = xs.map con.scope → as = xs.map τ →
            clausePoly (ZMod p) (xs.map fun t =>
              (⟨homVar (con.scope t) (τ t), false⟩ : Lit (n * p))) = linTupleProd ws as := by
          intro xs; induction xs with
          | nil => intro ws as hw ha; subst hw; subst ha; simp [clausePoly, linTupleProd]
          | cons x xs' ihx =>
              intro ws as hw ha; subst hw; subst ha
              simp only [List.map_cons, clausePoly, List.prod_cons, litPoly, Bool.false_eq_true,
                ↓reduceIte, linTupleProd, cspVar]
              congr 1
              exact ihx _ _ rfl rfl
        exact hgen (List.finRange con.rel.arity) vs L rfl
          (List.ext_getElem (by simp [har, hL]) fun i hi1 hi2 => by simp [τ])
      rw [← hcp]
      exact List.mem_map.mpr ⟨_, hcl, rfl⟩
    have hd_tp : polyDeg (linTupleProd vs L) ≤ r := by
      simpa [hvs_len] using polyDeg_linTupleProd_le (p := p) vs L
    let d_tp := pcDeriv_axiom_mem hforb_mem
    obtain ⟨d_mul, hd_mul, hs_mul⟩ := pcDeriv_mul_poly (linRowPoly con rhs) d_tp
    refine ⟨d_mul, ?_, ?_⟩
    · have h1 : d_tp.maxDeg = polyDeg (linTupleProd vs L) := rfl
      omega
    · have h1 : d_tp.totalSize = polySize (linTupleProd vs L) := rfl
      have h2 := polySize_linTupleProd_le vs L
      have hm1 : polySize (linRowPoly con rhs) + 1 ≤ r * p + 2 := by omega
      have hd1 : polyDeg (linRowPoly con rhs) + 2 ≤ 3 := by omega
      have hs1 : polySize (linTupleProd vs L) + 1 ≤ 2 := by omega
      have ht1 := Nat.mul_le_mul hm1 (Nat.add_le_add (by omega : d_tp.totalSize ≤ 1) (Nat.mul_le_mul hd1 hs1))
      have ht2 := Nat.mul_le_mul (Nat.mul_le_mul hm1 hm1) hs1
      have hsum : (r * p + 2) * (1 + 3 * 2) + (r * p + 2) * (r * p + 2) * 2 ≤
          (r * p + 2) * (2 * r * p + 12) := by
        rw [Nat.mul_assoc _ _ 2, ← Nat.mul_add]
        refine Nat.mul_le_mul_left _ ?_
        rw [Nat.add_mul, Nat.mul_assoc 2 r p]
        omega
      have hdm : d_mul.totalSize ≤ (r * p + 2) * (2 * r * p + 12) :=
        le_trans hs_mul (le_trans (Nat.add_le_add ht1 ht2) hsum)
      dsimp only [linTupleBound]
      omega

private theorem pcDeriv_linRowPoly_sum_tuples {p k n : Nat} (hp : Nat.Prime p)
    (I : CSPInstance (linTemplate p k) n)
    (con : CSPConstraint (linTemplate p k) n) (hcon : con ∈ I.constraints)
    (r : Nat) (hr : r ≤ k) (rhs : Fin p) (hrel : con.rel = linRel p r rhs)
    (hrow_deg : polyDeg (linRowPoly con rhs) ≤ 1)
    (hrow_sz : polySize (linRowPoly con rhs) ≤ r * p + 1) :
    ∀ ls : List (List (Fin p)), (∀ L ∈ ls, L.length = r) →
      ∃ d : PCDeriv ((cspToCNF I).map (clausePoly (ZMod p)))
          (linRowPoly con rhs * (ls.map (linTupleProd ((List.finRange con.rel.arity).map con.scope))).sum),
        d.maxDeg ≤ k + 2 ∧ d.totalSize ≤ ls.length * (linTupleBound p r + (ls.length + 1) * (r * p + 1)) := by
  let axioms := (cspToCNF I).map (clausePoly (ZMod p))
  let vs := (List.finRange con.rel.arity).map con.scope
  intro ls hls
  induction ls with
  | nil =>
      let dz : PCDeriv axioms (linRowPoly con rhs * (([] : List (List (Fin p))).map (linTupleProd vs)).sum) :=
        { steps := (pcDeriv_zero axioms).steps,
          last_eq := by simp only [List.map_nil, List.sum_nil, mul_zero]; exact (pcDeriv_zero axioms).last_eq,
          maxDeg := 0, deg_le := (pcDeriv_zero axioms).deg_le,
          totalSize := 0, size_le := (pcDeriv_zero axioms).size_le }
      exact ⟨dz, Nat.zero_le _, Nat.zero_le _⟩
  | cons L rest ih =>
      obtain ⟨d_hd, hd_hd, hs_hd⟩ :=
        pcDeriv_linRowPoly_tuple hp I con hcon r hr rhs hrel hrow_deg hrow_sz L (hls L List.mem_cons_self)
      obtain ⟨d_tl, hd_tl, hs_tl⟩ := ih (fun L' hL' => hls L' (List.mem_cons_of_mem L hL'))
      let d_add := pcDeriv_add d_hd d_tl
      have hEq : linRowPoly con rhs * ((L :: rest).map (linTupleProd vs)).sum =
          linRowPoly con rhs * linTupleProd vs L +
          linRowPoly con rhs * (rest.map (linTupleProd vs)).sum := by
        rw [List.map_cons, List.sum_cons, mul_add]
      have hsz1 : polySize (linRowPoly con rhs * linTupleProd vs L) ≤ r * p + 1 :=
        le_trans (polySize_mul_le _ _) (by simpa using Nat.mul_le_mul hrow_sz (polySize_linTupleProd_le vs L))
      have hsz2 : polySize (linRowPoly con rhs * (rest.map (linTupleProd vs)).sum) ≤
          rest.length * (r * p + 1) := by
        have hs_rest_poly : polySize (rest.map (linTupleProd vs)).sum ≤ rest.length := by
          have hgen_r : ∀ rs : List (List (Fin p)),
              polySize (rs.map (linTupleProd vs)).sum ≤ rs.length := by
            intro rs; induction rs with
            | nil => simp [polySize]
            | cons X Xs ihX =>
                rw [List.map_cons, List.sum_cons, List.length_cons]
                exact le_trans (polySize_add_le _ _)
                  (le_trans (Nat.add_le_add (polySize_linTupleProd_le vs X) ihX) (by rw [Nat.add_comm]))
          exact hgen_r rest
        exact le_trans (polySize_mul_le _ _) (by rw [Nat.mul_comm]; exact Nat.mul_le_mul hs_rest_poly hrow_sz)
      let d_res : PCDeriv axioms (linRowPoly con rhs * ((L :: rest).map (linTupleProd vs)).sum) :=
        { steps := d_add.steps,
          last_eq := by rw [hEq]; exact d_add.last_eq,
          maxDeg := d_add.maxDeg, deg_le := d_add.deg_le,
          totalSize := d_add.totalSize, size_le := d_add.size_le }
      refine ⟨d_res, ?_, ?_⟩
      · have h0 : d_res.maxDeg = d_add.maxDeg := rfl
        have h1 : d_add.maxDeg = max d_hd.maxDeg d_tl.maxDeg := rfl
        omega
      · have h0 : d_res.totalSize = d_add.totalSize := rfl
        have h1 : d_add.totalSize = d_hd.totalSize + d_tl.totalSize +
            (polySize (linRowPoly con rhs * linTupleProd vs L) +
              polySize (linRowPoly con rhs * (rest.map (linTupleProd vs)).sum)) := rfl
        have hm1 : (rest.length + 1) * (linTupleBound p r + (rest.length + 1 + 1) * (r * p + 1)) =
            linTupleBound p r + (rest.length + 1 + 1) * (r * p + 1) +
            rest.length * (linTupleBound p r + (rest.length + 1 + 1) * (r * p + 1)) := by
          rw [Nat.succ_mul, Nat.add_comm]
        have hm2 : rest.length * (linTupleBound p r + (rest.length + 1) * (r * p + 1)) +
            rest.length * (r * p + 1) =
            rest.length * (linTupleBound p r + (rest.length + 1 + 1) * (r * p + 1)) := by
          rw [← Nat.mul_add, Nat.add_assoc, ← Nat.succ_mul (rest.length + 1)]
        have hm3 : (rest.length + 1 + 1) * (r * p + 1) = (rest.length + 1) * (r * p + 1) + (r * p + 1) :=
          Nat.succ_mul _ _
        rw [List.length_cons, hm1, ← hm2, hm3]
        omega

private theorem linSProd_step_arith (p r pr : Nat) (hp : 1 ≤ p) (hpr1 : 1 ≤ pr) :
    (pr + 1) * ((p + 20) * 8 ^ (p + 1) + 2 ^ p + (r + 2) * (p + 2)) +
      (pr * (p + 1) + (pr + 1)) +
      (pr + 1) * (pr + 1) * (p + 2) ≤
      2 * (r + 2) * (p + 20) * 8 ^ (p + 2) * ((pr + 2) * (pr + 2)) := by
  have hpow28 : 2 ^ p ≤ 8 ^ (p + 2) :=
    le_trans (Nat.pow_le_pow_left (by omega : 2 ≤ 8) p)
      (Nat.pow_le_pow_right (by omega : 1 ≤ 8) (by omega))
  have h8p : 8 ^ (p + 1) ≤ 8 ^ (p + 2) := Nat.pow_le_pow_right (by omega : 1 ≤ 8) (by omega)
  have hp2_8 : p + 2 ≤ 8 ^ (p + 2) := by
    suffices h : ∀ m : Nat, m + 2 ≤ 8 ^ (m + 2) from h p
    intro m; induction m with
    | zero => omega
    | succ m ihm => rw [Nat.pow_succ']; omega
  have hsum : (p + 20) * 8 ^ (p + 1) + 2 ^ p + (r + 2) * (p + 2) ≤
      (p + 20 + 1 + (r + 2)) * 8 ^ (p + 2) := by
    have ha := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left (p + 20) h8p) hpow28)
      (Nat.mul_le_mul_left (r + 2) hp2_8)
    conv_rhs => rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    exact ha
  have hA : (pr + 1) * ((p + 20) * 8 ^ (p + 1) + 2 ^ p + (r + 2) * (p + 2)) ≤
      (pr + 2) * ((p + 20 + 1 + (r + 2)) * 8 ^ (p + 2)) :=
    Nat.mul_le_mul (by omega) hsum
  have hpr_bd : pr * (p + 1) + (pr + 1) ≤ (pr + 2) * (p + 2) := by
    rw [Nat.mul_add pr p 1, Nat.mul_one, Nat.add_mul, Nat.mul_add pr p 2]
    omega
  have h23 : p + 20 + 1 + (r + 2) + 1 ≤ 2 * (p + 20) * (r + 2) := by
    have h1 : (p + 20) * 2 ≤ (p + 20) * (r + 2) := Nat.mul_le_mul_left _ (by omega)
    have h2 : 21 * (r + 2) ≤ (p + 20) * (r + 2) := Nat.mul_le_mul_right _ (by omega)
    have h3 : p + 20 + 1 + (r + 2) + 1 ≤ (p + 20) * 2 + 21 * (r + 2) := by omega
    rw [Nat.mul_assoc 2, Nat.two_mul]
    exact le_trans h3 (Nat.add_le_add h1 h2)
  have hlin : (p + 20 + 1 + (r + 2)) * 8 ^ (p + 2) + (p + 2) ≤
      2 * (p + 20) * (r + 2) * 8 ^ (p + 2) := by
    have h1 := Nat.add_le_add (le_refl ((p + 20 + 1 + (r + 2)) * 8 ^ (p + 2))) hp2_8
    have h2 : (p + 20 + 1 + (r + 2)) * 8 ^ (p + 2) + 8 ^ (p + 2) =
        (p + 20 + 1 + (r + 2) + 1) * 8 ^ (p + 2) := (Nat.succ_mul _ _).symm
    exact le_trans h1 (h2 ▸ Nat.mul_le_mul_right _ h23)
  have hB : (pr + 2) * ((p + 20 + 1 + (r + 2)) * 8 ^ (p + 2)) + (pr * (p + 1) + (pr + 1)) ≤
      (pr + 2) * (2 * (p + 20) * (r + 2) * 8 ^ (p + 2)) := by
    have h1 := Nat.add_le_add (le_refl ((pr + 2) * ((p + 20 + 1 + (r + 2)) * 8 ^ (p + 2)))) hpr_bd
    rw [← Nat.mul_add] at h1
    exact le_trans h1 (Nat.mul_le_mul_left _ hlin)
  have hC : 2 * (p + 20) * (r + 2) ≤ (p + 20) * (r + 2) * (pr + 2) := by
    rw [Nat.mul_assoc 2, Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  have h_part1 : (pr + 1) * ((p + 20) * 8 ^ (p + 1) + 2 ^ p + (r + 2) * (p + 2)) +
      (pr * (p + 1) + (pr + 1)) ≤
      (p + 20) * (r + 2) * 8 ^ (p + 2) * ((pr + 2) * (pr + 2)) := by
    have h1 := le_trans (Nat.add_le_add_right hA _) hB
    have h2 : (pr + 2) * (2 * (p + 20) * (r + 2) * 8 ^ (p + 2)) ≤
        (pr + 2) * ((p + 20) * (r + 2) * (pr + 2) * 8 ^ (p + 2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hC)
    have h3 : (pr + 2) * ((p + 20) * (r + 2) * (pr + 2) * 8 ^ (p + 2)) =
        (p + 20) * (r + 2) * 8 ^ (p + 2) * ((pr + 2) * (pr + 2)) := by ac_rfl
    exact le_trans h1 (h3 ▸ h2)
  have h_part2 : (pr + 1) * (pr + 1) * (p + 2) ≤
      (p + 20) * (r + 2) * 8 ^ (p + 2) * ((pr + 2) * (pr + 2)) := by
    have h1 : (pr + 1) * (pr + 1) * (p + 2) ≤ (pr + 2) * (pr + 2) * 8 ^ (p + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hp2_8
    have h2 : (pr + 2) * (pr + 2) * 8 ^ (p + 2) ≤
        ((p + 20) * (r + 2)) * ((pr + 2) * (pr + 2) * 8 ^ (p + 2)) :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
    have h3 : ((p + 20) * (r + 2)) * ((pr + 2) * (pr + 2) * 8 ^ (p + 2)) =
        (p + 20) * (r + 2) * 8 ^ (p + 2) * ((pr + 2) * (pr + 2)) := by ac_rfl
    exact le_trans h1 (h3 ▸ h2)
  have h_dbl := Nat.add_le_add h_part1 h_part2
  rw [← Nat.two_mul] at h_dbl
  have h3 : 2 * ((p + 20) * (r + 2) * 8 ^ (p + 2) * ((pr + 2) * (pr + 2))) =
      2 * (r + 2) * (p + 20) * 8 ^ (p + 2) * ((pr + 2) * (pr + 2)) := by ac_rfl
  exact h3 ▸ h_dbl

private theorem pcDeriv_linSProd_sub_one {p k n : Nat} (hp : Nat.Prime p)
    (I : CSPInstance (linTemplate p k) n) (r : Nat) :
    ∀ ws : List (Fin n), ws.length ≤ r →
      ∃ d : PCDeriv ((cspToCNF I).map (clausePoly (ZMod p))) (linSProd ws - 1),
        d.maxDeg ≤ max p (r + 1) ∧
        d.totalSize ≤ ws.length * (2 * (r + 2) * (p + 20) * 8 ^ (p + 2) * ((p ^ r + 2) * (p ^ r + 2)))
  | [], _ => by
      let axioms := (cspToCNF I).map (clausePoly (ZMod p))
      have h0 : linSProd (p := p) ([] : List (Fin n)) - 1 = 0 := by simp [linSProd]
      let dz : PCDeriv axioms (linSProd (p := p) ([] : List (Fin n)) - 1) :=
        { steps := (pcDeriv_zero axioms).steps,
          last_eq := by rw [h0]; exact (pcDeriv_zero axioms).last_eq,
          maxDeg := 0, deg_le := (pcDeriv_zero axioms).deg_le,
          totalSize := 0, size_le := (pcDeriv_zero axioms).size_le }
      exact ⟨dz, Nat.zero_le _, Nat.zero_le _⟩
  | v :: ws', hws => by
      have : Fact p.Prime := ⟨hp⟩
      have : NeZero p := ⟨hp.ne_zero⟩
      let axioms := (cspToCNF I).map (clausePoly (ZMod p))
      obtain ⟨d_tl, hd_tl, hs_tl⟩ :=
        pcDeriv_linSProd_sub_one hp I r ws' (by rw [List.length_cons] at hws; omega)
      obtain ⟨d_dom, hd_dom, hs_dom⟩ := pcDeriv_linDomSum hp I v
      obtain ⟨d_mul, hd_mul, hs_mul⟩ := pcDeriv_mul_poly (linSProd ws') d_dom
      let d_add := pcDeriv_add d_mul d_tl
      have hEq : linSProd (p := p) (v :: ws') - 1 =
          linSProd (p := p) ws' * linDomSum (p := p) v + (linSProd (p := p) ws' - 1) := by
        dsimp only [linSProd, linDomSum]
        rw [mul_sub, mul_one, mul_comm (linSProd ws')]
        abel
      have hd_dom_p : polyDeg (linDomSum (p := p) v) ≤ 1 := by
        dsimp only [linDomSum, polyDeg]; rw [sub_eq_add_neg]
        refine le_trans (MvPolynomial.totalDegree_add _ _)
          (max_le (polyDeg_linDomSumPrefix_le ‹_› v _) ?_)
        rw [show -(1 : MvPolynomial (Fin (n * p)) (ZMod p)) = MvPolynomial.C (-1) from by
            rw [map_neg, map_one], MvPolynomial.totalDegree_C]
        exact Nat.zero_le 1
      have hsz_dom_p : polySize (linDomSum (p := p) v) ≤ p + 1 := by
        dsimp only [linDomSum]; rw [sub_eq_add_neg]
        refine le_trans (polySize_add_le _ _) (Nat.add_le_add ?_ ?_)
        · simpa [List.length_finRange] using polySize_linDomSumPrefix_le (p := p) v (List.finRange p)
        · rw [polySize_neg]; exact polySize_C_le _
      have hws_lt : ws'.length ≤ r := by rw [List.length_cons] at hws; omega
      have hdeg_S : polyDeg (linSProd ws' : MvPolynomial (Fin (n * p)) (ZMod p)) ≤ r :=
        le_trans (polyDeg_linSProd_le ‹_› ws') hws_lt
      have hsz_S : polySize (linSProd ws' : MvPolynomial (Fin (n * p)) (ZMod p)) ≤ p ^ r :=
        le_trans (polySize_linSProd_le ws') (Nat.pow_le_pow_right hp.pos hws_lt)
      have hsz_t1 : polySize (linSProd ws' * linDomSum v) ≤ p ^ r * (p + 1) :=
        le_trans (polySize_mul_le _ _) (Nat.mul_le_mul hsz_S hsz_dom_p)
      have hsz_t2 : polySize (linSProd ws' - 1 : MvPolynomial (Fin (n * p)) (ZMod p)) ≤ p ^ r + 1 := by
        rw [sub_eq_add_neg]
        exact le_trans (polySize_add_le _ _) (Nat.add_le_add hsz_S (by rw [polySize_neg]; exact polySize_C_le _))
      let d_res : PCDeriv axioms (linSProd (v :: ws') - 1) :=
        { steps := d_add.steps,
          last_eq := by rw [hEq]; exact d_add.last_eq,
          maxDeg := d_add.maxDeg, deg_le := d_add.deg_le,
          totalSize := d_add.totalSize, size_le := d_add.size_le }
      refine ⟨d_res, ?_, ?_⟩
      · have hp2 : 2 ≤ p := hp.two_le
        have h0 : d_res.maxDeg = d_add.maxDeg := rfl
        have h1 : d_add.maxDeg = max d_mul.maxDeg d_tl.maxDeg := rfl
        omega
      · have h0 : d_res.totalSize = d_add.totalSize := rfl
        have h1 : d_add.totalSize = d_mul.totalSize + d_tl.totalSize +
            (polySize (linSProd ws' * linDomSum v) + polySize (linSProd ws' - 1)) := rfl
        have hdm : d_mul.totalSize ≤ (p ^ r + 1) * ((p + 20) * 8 ^ (p + 1) + 2 ^ p +
            (r + 2) * (p + 2)) + (p ^ r + 1) * (p ^ r + 1) * (p + 2) := by
          have hm1 : polySize (linSProd (p := p) ws' : MvPolynomial (Fin (n * p)) (ZMod p)) + 1 ≤
              p ^ r + 1 := by omega
          have hd1 : polyDeg (linSProd (p := p) ws' : MvPolynomial (Fin (n * p)) (ZMod p)) + 2 ≤
              r + 2 := by omega
          have hs1 : polySize (linDomSum (p := p) v) + 1 ≤ p + 2 := by omega
          have ht1 := Nat.mul_le_mul hm1 (Nat.add_le_add hs_dom (Nat.mul_le_mul hd1 hs1))
          have ht2 := Nat.mul_le_mul (Nat.mul_le_mul hm1 hm1) hs1
          exact le_trans hs_mul (Nat.add_le_add ht1 ht2)
        have hstep := linSProd_step_arith p r (p ^ r) hp.pos (Nat.one_le_pow r p hp.pos)
        have hsum_s := Nat.add_le_add (Nat.add_le_add hdm (Nat.add_le_add hsz_t1 hsz_t2)) (le_refl d_tl.totalSize)
        have hcomb : d_res.totalSize ≤
            2 * (r + 2) * (p + 20) * 8 ^ (p + 2) * ((p ^ r + 2) * (p ^ r + 2)) + d_tl.totalSize := by
          have ha : d_res.totalSize ≤
              ((p ^ r + 1) * ((p + 20) * 8 ^ (p + 1) + 2 ^ p + (r + 2) * (p + 2)) +
                (p ^ r * (p + 1) + (p ^ r + 1)) +
                (p ^ r + 1) * (p ^ r + 1) * (p + 2)) + d_tl.totalSize := by omega
          exact le_trans ha (Nat.add_le_add_right hstep d_tl.totalSize)
        rw [List.length_cons, Nat.succ_mul, Nat.add_comm (ws'.length * _)]
        exact le_trans hcomb (Nat.add_le_add_left hs_tl _)

private theorem linRowPoly_totalSize_arith {p k r dS dNegS prodSz : Nat}
    (hp2 : 2 ≤ p) (hr : r ≤ k)
    (hs_S : dS ≤ p ^ r * (linTupleBound p r + (p ^ r + 1) * (r * p + 1)))
    (hs_Ssub : dNegS ≤ (r * p + 2) * (r * (2 * (r + 2) * (p + 20) * 8 ^ (p + 2) *
      ((p ^ r + 2) * (p ^ r + 2))) + 3 * (p ^ r + 2)) + (r * p + 2) * (r * p + 2) * (p ^ r + 2))
    (hprod : prodSz ≤ (r * p + 1) * p ^ r + (r * p + 1) * (p ^ r + 1)) :
    dS + dNegS + prodSz ≤ (4 * p + 8) ^ (2 * k + 8) * 8 ^ (p + 2) := by
  let M := 4 * p + 8
  let E := 8 ^ (p + 2)
  have h16M : 16 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hbase : 16 ^ 6 ≤ M ^ 6 := Nat.pow_le_pow_left h16M 6
  have hpow_1 : 1 ≤ M ^ k := Nat.one_le_pow _ _ hM1
  have h8_pos : 1 ≤ E := Nat.one_le_pow _ _ (by omega)
  have hr_2k : r ≤ 2 ^ k := le_trans hr Nat.lt_two_pow_self.le
  have hpr_pk : p ^ r ≤ p ^ k := Nat.pow_le_pow_right (by omega : 0 < p) hr
  have h1_2k : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
  have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow _ _ (by omega)
  have h2k_2 : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [Nat.two_mul, Nat.pow_add]
  have hk_pow : 2 ^ k * p ^ k ≤ M ^ k := by
    simpa [Nat.mul_pow] using Nat.pow_le_pow_left (by omega : 2 * p ≤ M) k
  have h23k_p : 2 ^ (2 * k) * p ^ k ≤ M ^ k * M ^ k := by
    have h1 : 2 ^ (2 * k) ≤ 4 ^ k := by
      rw [Nat.pow_mul, show 2 ^ 2 = 4 from rfl]
    have h4 : 4 ^ k * p ^ k ≤ M ^ k := by
      simpa [Nat.mul_pow] using Nat.pow_le_pow_left (by omega : 4 * p ≤ M) k
    exact le_trans (Nat.mul_le_mul_right _ h1) (le_trans h4 (Nat.le_mul_of_pos_right _ hpow_1))
  have hsq_p : 2 ^ (2 * k) * (p ^ k * p ^ k) ≤ M ^ k * M ^ k := by
    have h1 : 2 ^ (2 * k) * (p ^ k * p ^ k) = (2 ^ k * p ^ k) * (2 ^ k * p ^ k) := by
      rw [h2k_2]; ac_rfl
    exact h1 ▸ Nat.mul_le_mul hk_pow hk_pow
  have hMsq : M ^ 2 = 16 * (p * p) + 64 * p + 64 := by
    dsimp only [M]
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add,
      show 4 * p * (4 * p) = 16 * (p * p) from by rw [show (16 : Nat) = 4 * 4 from rfl]; ac_rfl,
      show 4 * p * 8 = 32 * p from by rw [show (32 : Nat) = 4 * 8 from rfl]; ac_rfl,
      show 8 * (4 * p) = 32 * p from by rw [show (32 : Nat) = 8 * 4 from rfl]; ac_rfl]
    omega
  have hper_le : linPerStep p r ≤ 2 * 2 ^ k * M ^ 2 := by
    have ha : 2 * p * p + 20 * p + 35 ≤ M ^ 2 := by
      have : 2 * p * p ≤ 16 * (p * p) := by
        rw [Nat.mul_assoc 2]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    have hb : 3 * p + 5 ≤ M ^ 2 := by omega
    have hca : 2 * p * p + 20 * p + 35 ≤ 2 ^ k * M ^ 2 :=
      le_trans ha (Nat.le_mul_of_pos_left _ h1_2k)
    have hcb : (3 * p + 5) * r ≤ 2 ^ k * M ^ 2 := by
      rw [Nat.mul_comm (2 ^ k)]; exact Nat.mul_le_mul hb hr_2k
    have hlin : linPerStep p r = (2 * p * p + 20 * p + 35) + (3 * p + 5) * r := by
      dsimp only [linPerStep]; rw [Nat.add_mul, Nat.mul_assoc 3 r p, Nat.mul_comm r p, ← Nat.mul_assoc 3]; omega
    rw [hlin, Nat.two_mul (2 ^ k), Nat.add_mul (2 ^ k) (2 ^ k) (M ^ 2)]
    exact Nat.add_le_add hca hcb
  have htup_le : linTupleBound p r ≤ 3 * 2 ^ (2 * k) * M ^ 2 := by
    have ha : r * linPerStep p r ≤ 2 * 2 ^ (2 * k) * M ^ 2 := by
      have h1 := Nat.mul_le_mul hr_2k hper_le
      have h2 : 2 ^ k * (2 * 2 ^ k * M ^ 2) = 2 * 2 ^ (2 * k) * M ^ 2 := by
        rw [h2k_2]; ac_rfl
      exact h2 ▸ h1
    have hb1 : r * p + 2 ≤ 2 ^ k * M := by
      have h1 : r * p + 2 ≤ 2 ^ k * p + 2 ^ k * 2 :=
        Nat.add_le_add (Nat.mul_le_mul_right p hr_2k) (by omega)
      rw [← Nat.mul_add] at h1
      exact le_trans h1 (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
    have hb2 : 2 * r * p + 12 ≤ 2 ^ k * M := by
      have h1 : 2 * r * p + 12 ≤ 2 ^ k * (2 * p) + 2 ^ k * 12 := by
        rw [Nat.mul_comm 2 r, Nat.mul_assoc r 2 p]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ hr_2k) (by omega)
      rw [← Nat.mul_add] at h1
      exact le_trans h1 (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
    have hb : (r * p + 2) * (2 * r * p + 12) ≤ 2 ^ (2 * k) * M ^ 2 := by
      have h1 := Nat.mul_le_mul hb1 hb2
      have h2 : 2 ^ k * M * (2 ^ k * M) = 2 ^ (2 * k) * M ^ 2 := by
        rw [h2k_2, Nat.pow_two]; ac_rfl
      exact h2 ▸ h1
    dsimp only [linTupleBound]
    have h3 : 2 * 2 ^ (2 * k) * M ^ 2 + 2 ^ (2 * k) * M ^ 2 = 3 * 2 ^ (2 * k) * M ^ 2 := by
      rw [← Nat.add_mul]; exact congrArg (· * M ^ 2) (by omega)
    exact le_trans (Nat.add_le_add ha hb) h3.le
  have hds_le : dS ≤ 5 * (M ^ 2 * (M ^ k * M ^ k)) := by
    have hA : p ^ r * linTupleBound p r ≤ 3 * (M ^ 2 * (M ^ k * M ^ k)) := by
      have h1 := Nat.mul_le_mul hpr_pk htup_le
      have h2 : p ^ k * (3 * 2 ^ (2 * k) * M ^ 2) = 3 * (M ^ 2 * (2 ^ (2 * k) * p ^ k)) := by ac_rfl
      exact le_trans h1 (h2 ▸ Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ h23k_p))
    have hrp1 : r * p + 1 ≤ 2 ^ k * M ^ 2 := by
      have h0 : r * p + 1 ≤ 2 ^ k * M := by
        have h1 := Nat.add_le_add (Nat.mul_le_mul_right p hr_2k) (by omega : 1 ≤ 2 ^ k * 8)
        rw [← Nat.mul_add] at h1
        exact le_trans h1 (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
      have h1 := Nat.le_mul_of_pos_right (2 ^ k * M) hM1
      rw [Nat.mul_assoc, ← Nat.pow_two] at h1
      exact le_trans h0 h1
    have hB : p ^ r * ((p ^ r + 1) * (r * p + 1)) ≤ 2 * (M ^ 2 * (M ^ k * M ^ k)) := by
      have h1 := Nat.mul_le_mul hpr_pk (Nat.mul_le_mul (by omega : p ^ r + 1 ≤ 2 * p ^ k) hrp1)
      have h2 : p ^ k * (2 * p ^ k * (2 ^ k * M ^ 2)) = 2 * (M ^ 2 * (2 ^ k * (p ^ k * p ^ k))) := by ac_rfl
      have h1k : 2 ^ k ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega)
      have h3 : 2 * (M ^ 2 * (2 ^ k * (p ^ k * p ^ k))) ≤ 2 * (M ^ 2 * (M ^ k * M ^ k)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _
          (le_trans (Nat.mul_le_mul_right _ h1k) hsq_p))
      exact le_trans h1 (h2 ▸ h3)
    rw [Nat.mul_add] at hs_S
    exact le_trans hs_S (by omega)
  have hdneg_le : dNegS ≤ 1200 * (M ^ 2 * (M ^ k * M ^ k) * E) := by
    have hpb : p + 20 ≤ 10 * M := by dsimp only [M]; omega
    have hrp_sz : r * p + 2 ≤ 2 * 2 ^ k * M := by
      have h1 := Nat.add_le_add (Nat.mul_le_mul_right p hr_2k) (by omega : 2 ≤ 2 ^ k * 2)
      rw [← Nat.mul_add] at h1
      have h2 := le_trans h1 (Nat.mul_le_mul_left _ (by dsimp only [M]; omega : p + 2 ≤ 2 * M))
      have h3 : 2 ^ k * (2 * M) = 2 * 2 ^ k * M := by ac_rfl
      exact h3 ▸ h2
    have hpr2 : p ^ r + 2 ≤ 3 * p ^ k := by omega
    have h_sub2 : r * (2 * (r + 2) * (p + 20) * E * ((p ^ r + 2) * (p ^ r + 2))) ≤
        540 * 2 ^ (2 * k) * M * (p ^ k * p ^ k) * E := by
      have h_sub1 : 2 * (r + 2) * (p + 20) ≤ 60 * 2 ^ k * M := by
        have h1 := Nat.mul_le_mul (by omega : r + 2 ≤ 3 * 2 ^ k) hpb
        have h2 := Nat.mul_le_mul_left 2 h1
        have h3 : 2 * (3 * 2 ^ k * (10 * M)) = 60 * 2 ^ k * M := by
          rw [show (60 : Nat) = 2 * 3 * 10 from rfl]; ac_rfl
        rw [Nat.mul_assoc 2]
        exact h3 ▸ h2
      have hpr2_sq : (p ^ r + 2) * (p ^ r + 2) ≤ 9 * (p ^ k * p ^ k) := by
        have h1 := Nat.mul_le_mul hpr2 hpr2
        have h2 : 3 * p ^ k * (3 * p ^ k) = 9 * (p ^ k * p ^ k) := by
          rw [show (9 : Nat) = 3 * 3 from rfl]; ac_rfl
        exact h2 ▸ h1
      have h1 := Nat.mul_le_mul hr_2k (Nat.mul_le_mul (Nat.mul_le_mul_right E h_sub1) hpr2_sq)
      have h2 : 2 ^ k * (60 * 2 ^ k * M * E * (9 * (p ^ k * p ^ k))) =
          540 * 2 ^ (2 * k) * M * (p ^ k * p ^ k) * E := by
        rw [h2k_2, show (540 : Nat) = 60 * 9 from rfl]; ac_rfl
      exact h2 ▸ h1
    have hterm1 : (r * p + 2) * (r * (2 * (r + 2) * (p + 20) * E * ((p ^ r + 2) * (p ^ r + 2)))) ≤
        1100 * (M ^ 2 * (M ^ k * M ^ k) * E) := by
      have h1 := Nat.mul_le_mul hrp_sz h_sub2
      have h2 : 2 * 2 ^ k * M * (540 * 2 ^ (2 * k) * M * (p ^ k * p ^ k) * E) =
          1080 * (M ^ 2 * (2 ^ (3 * k) * (p ^ k * p ^ k)) * E) := by
        have hkk : 2 ^ k * 2 ^ (2 * k) = 2 ^ (3 * k) := by
          rw [← Nat.pow_add, show k + 2 * k = 3 * k by omega]
        rw [← hkk, Nat.pow_two, show (1080 : Nat) = 2 * 540 from rfl]; ac_rfl
      have h3k2p : 2 ^ (3 * k) * (p ^ k * p ^ k) ≤ M ^ k * M ^ k := by
        have h4 : 4 ^ k * p ^ k ≤ M ^ k := by
          simpa [Nat.mul_pow] using Nat.pow_le_pow_left (by omega : 4 * p ≤ M) k
        have h34 : 2 ^ (3 * k) ≤ 4 ^ k * 4 ^ k := by
          have ha : 2 ^ (3 * k) ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega)
          have hb : 2 ^ (4 * k) = 4 ^ k * 4 ^ k := by
            rw [show 4 * k = 2 * (k + k) by omega, Nat.pow_mul, show 2 ^ 2 = 4 from rfl, Nat.pow_add]
          exact hb ▸ ha
        have hc := Nat.mul_le_mul_right (p ^ k * p ^ k) h34
        have hd : 4 ^ k * 4 ^ k * (p ^ k * p ^ k) = (4 ^ k * p ^ k) * (4 ^ k * p ^ k) := by ac_rfl
        exact le_trans hc (hd ▸ Nat.mul_le_mul h4 h4)
      have h3 := Nat.mul_le_mul_left 1080 (Nat.mul_le_mul_right E (Nat.mul_le_mul_left (M ^ 2) h3k2p))
      have h4 := le_trans h1 (h2 ▸ h3)
      omega
    have hterm2 : (r * p + 2) * (3 * (p ^ r + 2)) ≤ 10 * (M ^ 2 * (M ^ k * M ^ k) * E) := by
      have h1 := Nat.mul_le_mul hrp_sz (by omega : 3 * (p ^ r + 2) ≤ 9 * p ^ k)
      have h2k_pk : 2 ^ k * p ^ k ≤ M ^ k * M ^ k :=
        le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : k ≤ 2 * k))) h23k_p
      have h2 : 2 * 2 ^ k * M * (9 * p ^ k) ≤ 10 * M * M * (2 ^ k * p ^ k) := by
        have ha : 18 * (M * (2 ^ k * p ^ k)) ≤ 20 * (M * (2 ^ k * p ^ k)) :=
          Nat.mul_le_mul_right _ (by omega)
        have hb : 20 * (M * (2 ^ k * p ^ k)) ≤ 10 * M * M * (2 ^ k * p ^ k) := by
          have hc : 10 * 2 ≤ 10 * M := Nat.mul_le_mul_left 10 (by dsimp only [M]; omega)
          have hd := Nat.mul_le_mul_right (M * (2 ^ k * p ^ k)) hc
          have he : 10 * 2 * (M * (2 ^ k * p ^ k)) = 20 * (M * (2 ^ k * p ^ k)) := rfl
          have hf : 10 * M * (M * (2 ^ k * p ^ k)) = 10 * M * M * (2 ^ k * p ^ k) := by ac_rfl
          exact hf ▸ he ▸ hd
        have he : 2 * 2 ^ k * M * (9 * p ^ k) = 18 * (M * (2 ^ k * p ^ k)) := by
          rw [show (18 : Nat) = 2 * 9 from rfl]; ac_rfl
        exact he ▸ le_trans ha hb
      have h3 : 10 * M * M * (2 ^ k * p ^ k) ≤ 10 * (M ^ 2 * (M ^ k * M ^ k) * E) := by
        have ha : 10 * M * M * (2 ^ k * p ^ k) ≤ 10 * (M ^ 2 * (M ^ k * M ^ k)) := by
          have hb : 10 * M * M * (2 ^ k * p ^ k) = 10 * (M * M * (2 ^ k * p ^ k)) := by ac_rfl
          rw [Nat.pow_two, hb]
          exact Nat.mul_le_mul_left 10 (Nat.mul_le_mul_left (M * M) h2k_pk)
        exact le_trans ha (Nat.mul_le_mul_left 10 (Nat.le_mul_of_pos_right _ h8_pos))
      exact le_trans h1 (le_trans h2 h3)
    have hterm3 : (r * p + 2) * (r * p + 2) * (p ^ r + 2) ≤ 10 * (M ^ 2 * (M ^ k * M ^ k) * E) := by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul hrp_sz hrp_sz) hpr2
      have h2 : 2 * 2 ^ k * M * (2 * 2 ^ k * M) * (3 * p ^ k) =
          12 * (M ^ 2 * (2 ^ (2 * k) * p ^ k)) := by
        rw [h2k_2, Nat.pow_two, show (12 : Nat) = 2 * 2 * 3 from rfl]; ac_rfl
      have h12 : 12 ≤ 10 * E := by
        have : 8 ^ 2 ≤ E := Nat.pow_le_pow_right (by omega : 1 ≤ 8) (by omega)
        omega
      have h3 := Nat.mul_le_mul h12 (Nat.mul_le_mul_left (M ^ 2) h23k_p)
      have h4 : 10 * E * (M ^ 2 * (M ^ k * M ^ k)) = 10 * (M ^ 2 * (M ^ k * M ^ k) * E) := by ac_rfl
      exact le_trans (h2 ▸ h1) (h4 ▸ h3)
    have hSsub_le : (r * p + 2) * (r * (2 * (r + 2) * (p + 20) * E * ((p ^ r + 2) * (p ^ r + 2))) +
        3 * (p ^ r + 2)) + (r * p + 2) * (r * p + 2) * (p ^ r + 2) ≤
        1200 * (M ^ 2 * (M ^ k * M ^ k) * E) := by
      rw [Nat.mul_add]
      omega
    exact le_trans hs_Ssub hSsub_le
  have hprod_le : prodSz ≤ 4 * (M ^ 2 * (M ^ k * M ^ k)) := by
    have hrp1 : r * p + 1 ≤ 2 ^ k * M ^ 2 := by
      have h0 : r * p + 1 ≤ 2 ^ k * M := by
        have h1 := Nat.add_le_add (Nat.mul_le_mul_right p hr_2k) (by omega : 1 ≤ 2 ^ k * 8)
        rw [← Nat.mul_add] at h1
        exact le_trans h1 (Nat.mul_le_mul_left _ (by dsimp only [M]; omega))
      have h1 := Nat.le_mul_of_pos_right (2 ^ k * M) hM1
      rw [Nat.mul_assoc, ← Nat.pow_two] at h1
      exact le_trans h0 h1
    have h1 := Nat.mul_le_mul hrp1 hpr_pk
    have h2 := Nat.mul_le_mul hrp1 (by omega : p ^ r + 1 ≤ 2 * p ^ k)
    have h2k_pk : 2 ^ k * p ^ k ≤ M ^ k * M ^ k :=
      le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : k ≤ 2 * k))) h23k_p
    have h3 : (r * p + 1) * p ^ r + (r * p + 1) * (p ^ r + 1) ≤ 3 * (M ^ 2 * (2 ^ k * p ^ k)) := by
      have hb : 2 ^ k * M ^ 2 * p ^ k = M ^ 2 * (2 ^ k * p ^ k) := by ac_rfl
      have hc : 2 ^ k * M ^ 2 * (2 * p ^ k) = 2 * (M ^ 2 * (2 ^ k * p ^ k)) := by ac_rfl
      have ha := Nat.add_le_add h1 h2
      rw [hb, hc] at ha
      omega
    have h4 := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left (M ^ 2) h2k_pk)
    omega
  have hds_w : dS ≤ 5 * (M ^ 2 * (M ^ k * M ^ k) * E) :=
    le_trans hds_le (Nat.mul_le_mul_left 5 (Nat.le_mul_of_pos_right _ h8_pos))
  have hprod_w : prodSz ≤ 4 * (M ^ 2 * (M ^ k * M ^ k) * E) :=
    le_trans hprod_le (Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right _ h8_pos))
  have h16_6 : 16 * 16 * 16 ≤ 16 ^ 6 := by
    rw [show (6 : Nat) = 3 + 3 from rfl, Nat.pow_add, show 16 ^ 3 = 16 * 16 * 16 from rfl]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have h209_le : 1209 ≤ M ^ 6 := le_trans (by omega : 1209 ≤ 16 * 16 * 16) (le_trans h16_6 hbase)
  have h4p8 : M ^ (2 * k + 8) = M ^ 6 * M ^ 2 * (M ^ k * M ^ k) := by
    rw [Nat.add_comm (2 * k) 8, Nat.pow_add, Nat.two_mul, Nat.pow_add,
      show (8 : Nat) = 6 + 2 from rfl, Nat.pow_add]
  have hfin : 1209 * (M ^ 2 * (M ^ k * M ^ k) * E) ≤ M ^ (2 * k + 8) * E := by
    rw [h4p8]
    have h1 := Nat.mul_le_mul_right (M ^ 2 * (M ^ k * M ^ k) * E) h209_le
    have h2 : M ^ 6 * (M ^ 2 * (M ^ k * M ^ k) * E) = M ^ 6 * M ^ 2 * (M ^ k * M ^ k) * E := by ac_rfl
    exact h2 ▸ h1
  have htot : dS + dNegS + prodSz ≤ 1209 * (M ^ 2 * (M ^ k * M ^ k) * E) := by omega
  exact le_trans htot hfin

private theorem pcDeriv_linRowPoly {p k n : Nat} (hp : Nat.Prime p)
    (I : CSPInstance (linTemplate p k) n)
    (con : CSPConstraint (linTemplate p k) n) (hcon : con ∈ I.constraints)
    (r : Nat) (hr : r ≤ k) (rhs : Fin p) (hrel : con.rel = linRel p r rhs) :
    ∃ d : PCDeriv ((cspToCNF I).map (clausePoly (ZMod p))) (linRowPoly con rhs),
      d.maxDeg ≤ max p (k + 2) ∧
      d.totalSize ≤ (4 * p + 8) ^ (2 * k + 8) * 8 ^ (p + 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let axioms := (cspToCNF I).map (clausePoly (ZMod p))
  have har : con.rel.arity = r := by rw [hrel]; rfl
  let vs : List (Fin n) := (List.finRange con.rel.arity).map con.scope
  have hvs_len : vs.length = r := by simp [vs, har]
  have hrow_deg : polyDeg (linRowPoly con rhs) ≤ 1 := by
    dsimp only [linRowPoly, polyDeg]; rw [sub_eq_add_neg]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · have hgen : ∀ ts : List (Fin con.rel.arity),
          polyDeg (ts.map fun t => linValPoly (p := p) (con.scope t)).sum ≤ 1 := by
        intro ts; induction ts with
        | nil => simp [polyDeg]
        | cons t rest ih =>
            rw [List.map_cons, List.sum_cons]
            exact le_trans (MvPolynomial.totalDegree_add _ _)
              (max_le (polyDeg_linValPoly_le ‹_› _) ih)
      exact hgen _
    · rw [show -(MvPolynomial.C (rhs.val : ZMod p) : MvPolynomial (Fin (n * p)) (ZMod p)) =
          MvPolynomial.C (-(rhs.val : ZMod p)) from (map_neg _ _).symm, MvPolynomial.totalDegree_C]
      exact Nat.zero_le 1
  have hrow_sz : polySize (linRowPoly con rhs) ≤ r * p + 1 := by
    have hsum_sz : ∀ ts : List (Fin con.rel.arity),
        polySize (ts.map fun t => linValPoly (p := p) (con.scope t)).sum ≤ ts.length * p := by
      intro ts; induction ts with
      | nil => simp [polySize]
      | cons t rest ih =>
          rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          exact le_trans (polySize_add_le _ _)
            (le_trans (Nat.add_le_add (polySize_linValPoly_le _) ih) (by rw [Nat.add_comm]))
    dsimp only [linRowPoly]; rw [sub_eq_add_neg]
    refine le_trans (polySize_add_le _ _) (Nat.add_le_add ?_ ?_)
    · simpa [har] using hsum_sz (List.finRange con.rel.arity)
    · rw [polySize_neg]; exact polySize_C_le _
  obtain ⟨d_S0, hd_S0, hs_S0⟩ :=
    pcDeriv_linRowPoly_sum_tuples hp I con hcon r hr rhs hrel hrow_deg hrow_sz
      (allListFinTuples p vs.length)
      (fun L hL => by rw [← hvs_len]; exact allListFinTuples_len vs.length L hL)
  have hlen_tu : (allListFinTuples p vs.length).length = p ^ r := by
    rw [allListFinTuples_length, hvs_len]
  rw [hlen_tu] at hs_S0
  let d_S : PCDeriv axioms (linRowPoly con rhs * linSProd vs) :=
    { steps := d_S0.steps,
      last_eq := by rw [← allListFinTuples_sum_eq vs]; exact d_S0.last_eq,
      maxDeg := d_S0.maxDeg, deg_le := d_S0.deg_le,
      totalSize := d_S0.totalSize, size_le := d_S0.size_le }
  obtain ⟨d_Ssub, hd_Ssub, hs_Ssub⟩ := pcDeriv_linSProd_sub_one hp I r vs (by omega)
  obtain ⟨d_negS, hd_negS, hs_negS⟩ := pcDeriv_mul_poly (-linRowPoly con rhs) d_Ssub
  let d_fin := pcDeriv_add d_S d_negS
  have hId_fin : linRowPoly con rhs * linSProd vs + (-linRowPoly con rhs) * (linSProd vs - 1) =
      linRowPoly con rhs := by
    rw [neg_mul, mul_sub, mul_one, ← sub_eq_add_neg, sub_sub_cancel]
  have hdeg_negR : polyDeg (-linRowPoly con rhs) ≤ 1 := by rw [polyDeg_neg]; exact hrow_deg
  have hsz_negR : polySize (-linRowPoly con rhs) ≤ r * p + 1 := by rw [polySize_neg]; exact hrow_sz
  have hdeg_Ssub : polyDeg (linSProd (p := p) vs - 1) ≤ r := by
    have hs := polyDeg_linSProd_le ‹_› vs
    rw [hvs_len] at hs
    dsimp only [polyDeg] at hs ⊢; rw [sub_eq_add_neg]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le hs ?_)
    rw [show -(1 : MvPolynomial (Fin (n * p)) (ZMod p)) = MvPolynomial.C (-1) from by
        rw [map_neg, map_one], MvPolynomial.totalDegree_C]
    exact Nat.zero_le r
  have hsz_Ssub : polySize (linSProd vs - 1 : MvPolynomial (Fin (n * p)) (ZMod p)) ≤ p ^ r + 1 := by
    rw [sub_eq_add_neg]
    refine le_trans (polySize_add_le _ _) (Nat.add_le_add ?_ (by rw [polySize_neg]; exact polySize_C_le _))
    simpa [hvs_len] using polySize_linSProd_le (p := p) vs
  have hsz_prod1 : polySize (linRowPoly con rhs * linSProd vs) ≤ (r * p + 1) * p ^ r :=
    le_trans (polySize_mul_le _ _) (Nat.mul_le_mul hrow_sz (by
      simpa [hvs_len] using polySize_linSProd_le (p := p) vs))
  have hsz_prod2 : polySize ((-linRowPoly con rhs) * (linSProd vs - 1)) ≤ (r * p + 1) * (p ^ r + 1) :=
    le_trans (polySize_mul_le _ _) (Nat.mul_le_mul hsz_negR hsz_Ssub)
  let d_res : PCDeriv axioms (linRowPoly con rhs) :=
    { steps := d_fin.steps,
      last_eq := Eq.trans d_fin.last_eq (congrArg some hId_fin),
      maxDeg := d_fin.maxDeg, deg_le := d_fin.deg_le,
      totalSize := d_fin.totalSize, size_le := d_fin.size_le }
  refine ⟨d_res, ?_, ?_⟩
  · have h0 : d_res.maxDeg = max d_S0.maxDeg d_negS.maxDeg := rfl
    rw [h0]
    exact max_le (le_trans hd_S0 (le_max_right _ _)) (by omega)
  · have h0 : d_res.totalSize = d_S0.totalSize + d_negS.totalSize +
        (polySize (linRowPoly con rhs * linSProd vs) +
          polySize ((-linRowPoly con rhs) * (linSProd vs - 1))) := rfl
    have hds_neg_sub : d_negS.totalSize ≤ (r * p + 2) * (r * (2 * (r + 2) * (p + 20) * 8 ^ (p + 2) *
        ((p ^ r + 2) * (p ^ r + 2))) + 3 * (p ^ r + 2)) + (r * p + 2) * (r * p + 2) * (p ^ r + 2) := by
      have hm1 : polySize (-linRowPoly con rhs) + 1 ≤ r * p + 2 := by omega
      have hd1 : polyDeg (-linRowPoly con rhs) + 2 ≤ 3 := by omega
      have hs1 : polySize (linSProd vs - 1 : MvPolynomial (Fin (n * p)) (ZMod p)) + 1 ≤ p ^ r + 2 := by omega
      have hSsub' : d_Ssub.totalSize ≤ r * (2 * (r + 2) * (p + 20) * 8 ^ (p + 2) * ((p ^ r + 2) * (p ^ r + 2))) := by
        rw [hvs_len] at hs_Ssub; simpa [Nat.mul_assoc] using hs_Ssub
      have ht1 := Nat.mul_le_mul hm1 (Nat.add_le_add hSsub' (Nat.mul_le_mul hd1 hs1))
      have ht2 := Nat.mul_le_mul (Nat.mul_le_mul hm1 hm1) hs1
      exact le_trans hs_negS (Nat.add_le_add ht1 ht2)
    rw [h0]
    exact linRowPoly_totalSize_arith hp.two_le hr hs_S0 hds_neg_sub
      (Nat.add_le_add hsz_prod1 hsz_prod2)

private theorem linConstraint_exists_rel {p k n : Nat} {con : CSPConstraint (linTemplate p k) n} :
    ∃ r : Nat, r ≤ k ∧ ∃ rhs : Fin p, con.rel = linRel p r rhs := by
  have hr := con.rel_mem
  dsimp only [linTemplate] at hr
  obtain ⟨r, hr_mem, hrest⟩ := List.mem_flatMap.mp hr
  obtain ⟨rhs, _, heq⟩ := List.mem_map.mp hrest
  exact ⟨r, Nat.lt_succ_iff.mp (List.mem_range.mp hr_mem), rhs, heq.symm⟩

private theorem lin_p_sum_one {p k n : Nat} [Fact p.Prime] [NeZero p]
    (I : CSPInstance (linTemplate p k) n) (rhsOf : Fin I.constraints.length → Fin p)
    (u : Fin I.constraints.length → ZMod p)
    (huA : ∀ v : Fin n, ∑ i : Fin I.constraints.length, u i *
      ((List.finRange I.constraints[i].rel.arity).map fun t =>
        if I.constraints[i].scope t = v then (1 : ZMod p) else 0).sum = 0)
    (hub : ∑ i : Fin I.constraints.length, u i * ((rhsOf i).val : ZMod p) = 1) :
    ((List.finRange I.constraints.length).map fun i =>
      (-u i) • linRowPoly I.constraints[i] (rhsOf i)).sum = 1 := by
  let m := I.constraints.length
  let A : Fin m → Fin n → ZMod p := fun i v =>
    ((List.finRange I.constraints[i].rel.arity).map fun t =>
      if I.constraints[i].scope t = v then (1 : ZMod p) else 0).sum
  let b : Fin m → ZMod p := fun i => ((rhsOf i).val : ZMod p)
  have hsplit : ((List.finRange m).map fun i =>
      (-u i) • linRowPoly I.constraints[i] (rhsOf i)).sum =
      ∑ i : Fin m, (-u i) • ((List.finRange I.constraints[i].rel.arity).map fun t =>
        linValPoly (I.constraints[i].scope t)).sum +
      MvPolynomial.C (∑ i : Fin m, u i * b i) := by
    have hgen : ∀ is : List (Fin m),
        (is.map fun i => (-u i) • linRowPoly I.constraints[i] (rhsOf i)).sum =
        (is.map fun i => (-u i) • ((List.finRange I.constraints[i].rel.arity).map fun t =>
          linValPoly (I.constraints[i].scope t)).sum).sum +
        MvPolynomial.C (is.map fun i => u i * b i).sum := by
      intro is; induction is with
      | nil => simp
      | cons i rest ih =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
            List.map_cons, List.sum_cons, map_add, ih]
          dsimp only [linRowPoly, b]
          rw [smul_sub, Algebra.smul_def (R := ZMod p) (-u i)
              (MvPolynomial.C ((rhsOf i).val : ZMod p)),
            show algebraMap (ZMod p) (MvPolynomial (Fin (n * p)) (ZMod p)) (-u i) =
              MvPolynomial.C (-u i) from rfl,
            ← map_mul, neg_mul, map_neg, sub_neg_eq_add]
          abel
    have hsum_f : ∀ g : Fin m → MvPolynomial (Fin (n * p)) (ZMod p),
        ((List.finRange m).map g).sum = ∑ i : Fin m, g i := fun g => (Fin.sum_univ_def g).symm
    have hsum_z : ∀ g : Fin m → ZMod p,
        ((List.finRange m).map g).sum = ∑ i : Fin m, g i := fun g => (Fin.sum_univ_def g).symm
    have hgen' := hgen (List.finRange m)
    rw [hsum_f, hsum_z] at hgen'
    exact hgen'
  rw [hsplit, hub, map_one]
  have hzero_lin : ∑ i : Fin m, (-u i) • ((List.finRange I.constraints[i].rel.arity).map fun t =>
      linValPoly (p := p) (I.constraints[i].scope t)).sum = 0 := by
    have hre : ∀ i : Fin m,
        (-u i) • ((List.finRange I.constraints[i].rel.arity).map fun t =>
          linValPoly (p := p) (I.constraints[i].scope t)).sum =
        ∑ v : Fin n, (-u i * A i v) • linValPoly (p := p) v := fun i => by
      have hgen : ∀ ts : List (Fin I.constraints[i].rel.arity),
          (-u i) • (ts.map fun t => linValPoly (p := p) (I.constraints[i].scope t)).sum =
          ∑ v : Fin n, ((-u i) * (ts.map fun t =>
            if I.constraints[i].scope t = v then (1 : ZMod p) else 0).sum) • linValPoly (p := p) v := by
        intro ts; induction ts with
        | nil => simp
        | cons t rest ih =>
            rw [List.map_cons, List.sum_cons, smul_add, ih]
            have h1 : (-u i) • linValPoly (p := p) (I.constraints[i].scope t) =
                ∑ v : Fin n, ((-u i) * (if I.constraints[i].scope t = v then 1 else 0)) •
                  linValPoly (p := p) v := by
              rw [Finset.sum_eq_single (I.constraints[i].scope t)]
              · simp
              · intro v _ hv
                rw [ite_eq_right_iff.mpr (fun h => absurd h.symm hv), mul_zero, zero_smul]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            rw [h1, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [List.map_cons, List.sum_cons, mul_add, add_smul]
      exact hgen (List.finRange I.constraints[i].rel.arity)
    simp_rw [hre]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun v _ => ?_
    have hpull : (∑ i : Fin m, (-u i * A i v) • linValPoly (p := p) v) =
        (∑ i : Fin m, -(u i * A i v)) • linValPoly (p := p) v := by
      rw [← Finset.sum_smul]; congr 1; refine Finset.sum_congr rfl fun i _ => neg_mul _ _
    rw [hpull, Finset.sum_neg_distrib, huA v, neg_zero, zero_smul]
  rw [hzero_lin, zero_add]

/-- **Polynomial-Size, Constant-Degree `PC_{𝔽_p}` Refutations of Unsatisfiable `CSP(LIN_p)`
(`lin_p_poly_pc_over_fp`):**
For every prime `p` (`Fact (Nat.Prime p)`), arity bound `k : Nat`, variable count `n : Nat`, and
unsatisfiable `I : CSPInstance (linTemplate p k) n`, `cspToCNF I` admits a `PCProof (ZMod p)`
refutation of constant degree `≤ max p (k + 2)` and linear size in `(I.constraints.length + 1) *
(n + 1)` via a Gaussian-elimination Farkas dual `uᵀ A = 0, uᵀ b = 1` over `𝔽_p = ZMod p`. -/
theorem lin_p_poly_pc_over_fp {p k n : Nat} (hp : Nat.Prime p)
    (I : CSPInstance (linTemplate p k) n) (hunsat : CSPUnsat I) :
    ∃ π : PCProof (ZMod p) ((cspToCNF I).map (clausePoly (ZMod p))),
      π.deg ≤ max p (k + 2) ∧
      π.size ≤ I.constraints.length * ((4 * p + 8) ^ (2 * k + 8) * 8 ^ (p + 2) + 4 * (n * p + 1)) + 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let m := I.constraints.length
  let axioms := (cspToCNF I).map (clausePoly (ZMod p))
  let rOf (i : Fin m) : Nat := (linConstraint_exists_rel (con := I.constraints[i])).choose
  have hrOf_le (i : Fin m) : rOf i ≤ k :=
    (linConstraint_exists_rel (con := I.constraints[i])).choose_spec.1
  let rhsOf (i : Fin m) : Fin p :=
    (linConstraint_exists_rel (con := I.constraints[i])).choose_spec.2.choose
  have hrelOf (i : Fin m) : I.constraints[i].rel = linRel p (rOf i) (rhsOf i) :=
    (linConstraint_exists_rel (con := I.constraints[i])).choose_spec.2.choose_spec
  let A : Fin m → Fin n → ZMod p := fun i v =>
    ((List.finRange I.constraints[i].rel.arity).map fun t =>
      if I.constraints[i].scope t = v then (1 : ZMod p) else 0).sum
  let b : Fin m → ZMod p := fun i => ((rhsOf i).val : ZMod p)
  have hrow_eval : ∀ (i : Fin m) (x : Fin n → ZMod p),
      (∑ v : Fin n, A i v * x v) =
        ((List.finRange I.constraints[i].rel.arity).map fun t =>
          x (I.constraints[i].scope t)).sum := fun i x => by
    have hswap : ∀ ts : List (Fin I.constraints[i].rel.arity),
        (∑ v : Fin n, (ts.map fun t =>
          if I.constraints[i].scope t = v then (1 : ZMod p) else 0).sum * x v) =
        (ts.map fun t => x (I.constraints[i].scope t)).sum := by
      intro ts; induction ts with
      | nil => simp
      | cons t rest ih =>
          simp only [List.map_cons, List.sum_cons]
          simp_rw [add_mul, Finset.sum_add_distrib]
          rw [ih]
          congr 1
          rw [Finset.sum_eq_single (I.constraints[i].scope t)]
          · simp
          · intro v _ hv
            simp only [show ¬(I.constraints[i].scope t = v) from fun h => hv h.symm, ↓reduceIte, zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
    exact hswap (List.finRange I.constraints[i].rel.arity)
  have hinc : ∀ x : Fin n → ZMod p, ∃ i : Fin m, (∑ v : Fin n, A i v * x v) ≠ b i := by
    intro x
    let φ : Fin n → Fin p := fun v => ⟨(x v).val, ZMod.val_lt _⟩
    have hx_φ : ∀ v, ((φ v).val : ZMod p) = x v := fun v => ZMod.natCast_zmod_val (x v)
    have huns := hunsat φ
    have hnot : ¬ ∀ c ∈ I.constraints, c.satisfiedBy φ = true := fun hall => by
      have ht : I.eval φ = true := (CSPInstance.eval_eq_true_iff I φ).mpr hall
      rw [ht] at huns; cases huns
    push Not at hnot
    obtain ⟨c, hc_mem, hc_false⟩ := hnot
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc_mem
    let idx : Fin m := ⟨i, hi⟩
    refine ⟨idx, fun heq => ?_⟩
    rw [hrow_eval idx x] at heq
    have hc_true : I.constraints[idx].satisfiedBy φ = true := by
      have hrel' := hrelOf idx
      rcases hceq : I.constraints[idx] with ⟨rel, rel_mem, scope⟩
      rw [hceq] at hrel'
      dsimp only at hrel'
      subst hrel'
      dsimp only [CSPConstraint.satisfiedBy, linRel]
      have hcast : (finSumNat (fun t : Fin (linRel p (rOf idx) (rhsOf idx)).arity => φ (scope t)) : ZMod p) =
          ((rhsOf idx).val : ZMod p) := by
        have hnat_z : ∀ ts : List (Fin (linRel p (rOf idx) (rhsOf idx)).arity),
            ((ts.map fun t => (φ (scope t)).val).sum : ZMod p) =
            (ts.map fun t => x (scope t)).sum := by
          intro ts; induction ts with
          | nil => rw [List.map_nil, List.sum_nil, Nat.cast_zero, List.map_nil, List.sum_nil]
          | cons t rest ih =>
              rw [List.map_cons, List.sum_cons, Nat.cast_add, hx_φ, ih, List.map_cons, List.sum_cons]
        have h1 : (finSumNat (fun t : Fin (linRel p (rOf idx) (rhsOf idx)).arity => φ (scope t)) : ZMod p) =
            ((List.finRange (linRel p (rOf idx) (rhsOf idx)).arity).map fun t => x (scope t)).sum := by
          dsimp only [finSumNat]
          exact hnat_z (List.finRange (linRel p (rOf idx) (rhsOf idx)).arity)
        have h2 : ((List.finRange I.constraints[idx].rel.arity).map fun t =>
            x (I.constraints[idx].scope t)).sum =
            ((List.finRange (linRel p (rOf idx) (rhsOf idx)).arity).map fun t => x (scope t)).sum := by
          rw [hceq]
        rw [h1, ← h2, heq]
      have hmod := congrArg ZMod.val hcast
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (rhsOf idx).isLt] at hmod
      exact decide_eq_true hmod
    exact hc_false hc_true
  obtain ⟨u, huA, hub⟩ := field_inconsistent_has_dual m n A b hinc
  have hrow_deg : ∀ i : Fin m, polyDeg (linRowPoly I.constraints[i] (rhsOf i)) ≤ 1 := fun i => by
    dsimp only [linRowPoly, polyDeg]; rw [sub_eq_add_neg]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · have hgen : ∀ ts : List (Fin I.constraints[i].rel.arity),
          polyDeg (ts.map fun t => linValPoly (p := p) (I.constraints[i].scope t)).sum ≤ 1 := by
        intro ts; induction ts with
        | nil => simp [polyDeg]
        | cons t rest iht =>
            rw [List.map_cons, List.sum_cons]
            exact le_trans (MvPolynomial.totalDegree_add _ _)
              (max_le (polyDeg_linValPoly_le ‹_› _) iht)
      exact hgen _
    · rw [show -(MvPolynomial.C ((rhsOf i).val : ZMod p) : MvPolynomial (Fin (n * p)) (ZMod p)) =
          MvPolynomial.C (-((rhsOf i).val : ZMod p)) from (map_neg _ _).symm,
        MvPolynomial.totalDegree_C]
      exact Nat.zero_le 1
  have hl_deg : ∀ ls : List (Fin m),
      polyDeg (ls.map fun i => (-u i) • linRowPoly I.constraints[i] (rhsOf i)).sum ≤ 1 := by
    intro ls; induction ls with
    | nil => simp [polyDeg]
    | cons i is ih =>
        rw [List.map_cons, List.sum_cons]
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ih)
        exact le_trans (MvPolynomial.totalDegree_smul_le _ _) (hrow_deg i)
  have hcomb : ∀ ls : List (Fin m),
      ∃ d : PCDeriv axioms (ls.map fun i => (-u i) • linRowPoly I.constraints[i] (rhsOf i)).sum,
        d.maxDeg ≤ max p (k + 2) ∧
        d.totalSize ≤ ls.length * ((4 * p + 8) ^ (2 * k + 8) * 8 ^ (p + 2) + 4 * (n * p + 1)) := by
    intro ls; induction ls with
    | nil =>
        let dz : PCDeriv axioms (([] : List (Fin m)).map fun i =>
            (-u i) • linRowPoly I.constraints[i] (rhsOf i)).sum :=
          { steps := (pcDeriv_zero axioms).steps,
            last_eq := by simp only [List.map_nil, List.sum_nil]; exact (pcDeriv_zero axioms).last_eq,
            maxDeg := 0, deg_le := (pcDeriv_zero axioms).deg_le,
            totalSize := 0, size_le := (pcDeriv_zero axioms).size_le }
        exact ⟨dz, Nat.zero_le _, Nat.zero_le _⟩
    | cons i is ih =>
        obtain ⟨d_tl, hd_tl, hs_tl⟩ := ih
        obtain ⟨d_row, hd_row, hs_row⟩ := pcDeriv_linRowPoly hp I (I.constraints[i])
          (List.getElem_mem _) (rOf i) (hrOf_le i) (rhsOf i) (hrelOf i)
        let d_sc := pcDeriv_smul (-u i) d_row
        let d_add := pcDeriv_add d_sc d_tl
        have hsz_row : polySize (linRowPoly I.constraints[i] (rhsOf i)) ≤ n * p + 1 :=
          polySize_of_polyDeg_le_one _ (hrow_deg i)
        have hsz_sc : polySize ((-u i) • linRowPoly I.constraints[i] (rhsOf i)) ≤ n * p + 1 :=
          le_trans (polySize_smul_le _ _) hsz_row
        have hsz_tl : polySize (is.map fun j =>
            (-u j) • linRowPoly I.constraints[j] (rhsOf j)).sum ≤ n * p + 1 :=
          polySize_of_polyDeg_le_one _ (hl_deg is)
        let d_res : PCDeriv axioms ((i :: is).map fun j =>
            (-u j) • linRowPoly I.constraints[j] (rhsOf j)).sum :=
          { steps := d_add.steps,
            last_eq := by rw [List.map_cons, List.sum_cons]; exact d_add.last_eq,
            maxDeg := d_add.maxDeg, deg_le := d_add.deg_le,
            totalSize := d_add.totalSize, size_le := d_add.size_le }
        refine ⟨d_res, ?_, ?_⟩
        · have h0 : d_res.maxDeg = d_add.maxDeg := rfl
          have h1 : d_add.maxDeg = max d_sc.maxDeg d_tl.maxDeg := rfl
          have h2 : d_sc.maxDeg = d_row.maxDeg := rfl
          omega
        · have h0 : d_res.totalSize = d_add.totalSize := rfl
          have h1 : d_add.totalSize = d_sc.totalSize + d_tl.totalSize +
              (polySize ((-u i) • linRowPoly I.constraints[i] (rhsOf i)) +
                polySize (is.map fun j =>
                  (-u j) • linRowPoly I.constraints[j] (rhsOf j)).sum) := rfl
          have h2 : d_sc.totalSize = d_row.totalSize +
              polySize (linRowPoly I.constraints[i] (rhsOf i)) := rfl
          rw [List.length_cons, Nat.succ_mul]
          omega
  obtain ⟨d_all, hd_all, hs_all⟩ := hcomb (List.finRange m)
  have hsum_one := lin_p_sum_one I rhsOf u huA hub
  have hd_one : (pcLines axioms d_all.steps).getLast? = some 1 := by
    rw [← hsum_one]; exact d_all.last_eq
  let π : PCProof (ZMod p) axioms := ⟨d_all.steps, hd_one⟩
  have hdeg_le : π.deg ≤ max p (k + 2) := by
    dsimp only [PCProof.deg, π]
    have hfold : ∀ (l : List Nat) (init : Nat), init ≤ max p (k + 2) →
        (∀ x ∈ l, x ≤ max p (k + 2)) → l.foldl max init ≤ max p (k + 2) := by
      intro l; induction l with
      | nil => intro init hi _; exact hi
      | cons x xs ihx =>
          intro init hi hx
          exact ihx (max init x) (Nat.max_le.mpr ⟨hi, hx x List.mem_cons_self⟩)
            (fun y hy => hx y (List.mem_cons_of_mem x hy))
    exact hfold _ _ (Nat.zero_le _) fun d hd => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
      exact le_trans (d_all.deg_le q hq) hd_all
  have hsz_le : π.size ≤ m * ((4 * p + 8) ^ (2 * k + 8) * 8 ^ (p + 2) + 4 * (n * p + 1)) + 2 := by
    have h1 := d_all.size_le
    rw [List.length_finRange] at hs_all
    dsimp only [PCProof.size, π]
    omega
  exact ⟨π, hdeg_le, hsz_le⟩

private theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  rcases z with ⟨_ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd hk (Nat.not_lt_of_ge (Nat.le_add_left 2 k))

private theorem zmod2_xor_step (init a b : Bool) :
    (if init then (1 : ZMod 2) else 0) +
      (if a then (1 : ZMod 2) else 0) * (if b then (1 : ZMod 2) else 0) =
    if xor init (a && b) then 1 else 0 := by
  cases init <;> cases a <;> cases b <;> rfl

/-- **Linear-Size `Res(⊕)` Refutations of `expanderMod2CNF n` (`expanderMod2CNF_resXor_linear`):**
For every `1 ≤ n`, `expanderMod2CNF n` admits a `ParityExtendedResProof` (`Res(⊕)`) of linear size
`≤ 4 * n + 1`, giving an exponential separation against `DAGRes`, `SA`, `SoS`, and `PC_{𝔽_q}`
(`q ≠ 2`) on the exact same `CSP(LIN_2)` expander formula. -/
theorem expanderMod2CNF_resXor_linear (n : Nat) (hn : 1 ≤ n) :
    ∃ π : ParityExtendedResProof (expanderMod2CNF n), π.size ≤ 4 * n + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn0 : n ≠ 0 := by omega
  let A : Fin (2 * n) → Fin n → ZMod 2 := fun i v => if explicitExpanderMat n i v then 1 else 0
  let b : Fin (2 * n) → ZMod 2 := fun i => if expanderMod2RHS n i then 1 else 0
  have hinc : ∀ x : Fin n → ZMod 2, ∃ i : Fin (2 * n), (∑ v : Fin n, A i v * x v) ≠ b i := by
    intro x
    let φ : Assignment n := fun v => decide (x v = 1)
    have huns := expanderMod2CNF_unsat n φ
    simp only [expanderMod2CNF, hn0, ↓reduceIte] at huns
    have hc := (f2LinearSystemCNF_eval_iff (explicitExpanderMat n) (expanderMod2RHS n) φ)
    have hneq : f2MatVec (explicitExpanderMat n) φ ≠ expanderMod2RHS n := by
      intro heq; rw [heq] at hc; exact absurd (hc.mpr rfl) (by rw [huns]; decide)
    have hex : ∃ i : Fin (2 * n), f2MatVec (explicitExpanderMat n) φ i ≠ expanderMod2RHS n i := by
      by_contra hall; push Not at hall; exact hneq (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, fun heq => hi ?_⟩
    have hsum_eq : (∑ v : Fin n, A i v * x v) = if f2MatVec (explicitExpanderMat n) φ i then 1 else 0 := by
      have hx_bool : ∀ v, x v = if φ v then 1 else 0 := fun v => by
        dsimp only [φ]
        rcases zmod2_eq_zero_or_one (x v) with hv | hv <;> simp [hv]
      have hgen : ∀ l : List (Fin n),
          (l.map fun v => A i v * x v).sum =
            if l.foldl (fun acc v => xor acc (explicitExpanderMat n i v && φ v)) false then 1 else 0 := by
        intro l
        suffices ∀ init : Bool,
            (if init then (1 : ZMod 2) else 0) + (l.map fun v => A i v * x v).sum =
              if l.foldl (fun acc v => xor acc (explicitExpanderMat n i v && φ v)) init then 1 else 0 by
          simpa using this false
        induction l with
        | nil => intro init; cases init <;> rfl
        | cons v vs ih =>
            intro init
            rw [List.map_cons, List.sum_cons, List.foldl_cons, ← ih, ← add_assoc]
            congr 1
            dsimp only [A]
            rw [hx_bool v]
            exact zmod2_xor_step init (explicitExpanderMat n i v) (φ v)
      have hf : f2MatVec (explicitExpanderMat n) φ i =
          (List.finRange n).foldl (fun acc v => xor acc (explicitExpanderMat n i v && φ v)) false := rfl
      rw [hf, ← hgen (List.finRange n)]
      simp [Fin.sum_univ_def]
    rw [hsum_eq] at heq
    cases hb : expanderMod2RHS n i <;> cases hm : f2MatVec (explicitExpanderMat n) φ i <;>
      simp [b, hb, hm] at heq ⊢
  obtain ⟨u, huA, hub⟩ := field_inconsistent_has_dual (2 * n) n A b hinc
  let uB : Fin (2 * n) → Bool := fun i => decide (u i = 1)
  have hz2_u : ∀ i, u i = if uB i then 1 else 0 := fun i => by
    dsimp only [uB]
    rcases zmod2_eq_zero_or_one (u i) with h | h <;> simp [h]
  have hdot : ∀ c : Fin (2 * n) → Bool,
      (∑ i : Fin (2 * n), u i * (if c i then (1 : ZMod 2) else 0)) =
        if f2Dot uB c then 1 else 0 := fun c => by
    have hgen : ∀ (l : List (Fin (2 * n))) (init : Bool),
        (if init then (1 : ZMod 2) else 0) +
          (l.map fun i => u i * (if c i then (1 : ZMod 2) else 0)).sum =
        if l.foldl (fun acc i => xor acc (uB i && c i)) init then 1 else 0 := by
      intro l; induction l with
      | nil => intro init; cases init <;> rfl
      | cons i is ih =>
          intro init
          rw [List.map_cons, List.sum_cons, List.foldl_cons, ← ih, ← add_assoc]
          congr 1
          rw [hz2_u i]
          exact zmod2_xor_step init (uB i) (c i)
    have hf : f2Dot uB c =
        (List.finRange (2 * n)).foldl (fun acc i => xor acc (uB i && c i)) false := rfl
    rw [hf, ← hgen (List.finRange (2 * n)) false]
    simp [Fin.sum_univ_def]
  have hker : ∀ v : Fin n, f2Dot uB (fun i => explicitExpanderMat n i v) = false := fun v => by
    have h0 := huA v
    have hd := hdot (fun i => explicitExpanderMat n i v)
    change (∑ i : Fin (2 * n), u i * if explicitExpanderMat n i v then 1 else 0) = 0 at h0
    rw [hd] at h0
    cases hfv : f2Dot uB (fun i => explicitExpanderMat n i v)
    · rfl
    · rw [hfv] at h0; simp at h0
  have hrhs : f2Dot uB (expanderMod2RHS n) = true := by
    have hd := hdot (expanderMod2RHS n)
    have h1 : (∑ i : Fin (2 * n), u i * if expanderMod2RHS n i then 1 else 0) = 1 := hub
    rw [hd] at h1
    cases hfb : f2Dot uB (expanderMod2RHS n)
    · rw [hfb] at h1; simp at h1
    · rfl
  obtain ⟨π, hsz⟩ := f2LinearSystem_resXor_refutation (explicitExpanderMat n) (expanderMod2RHS n) uB hker hrhs
  have hcnf : expanderMod2CNF n = f2LinearSystemCNF (explicitExpanderMat n) (expanderMod2RHS n) := by
    simp only [expanderMod2CNF, hn0, ↓reduceIte]
  rw [hcnf]
  exact ⟨π, le_trans hsz (by omega)⟩

/-- **Prime-Field Algebraic Proof-System Incomparability (`pcr_prime_field_incomparability`):**
`PCR_{𝔽₂} ⋈_p PCR_{𝔽₃}`, `PC_{𝔽₂} ⋈_p PC_{𝔽₃}`, and `AlgNS_{𝔽₂} ⋈_p AlgNS_{𝔽₃}` — witnessed
directly by the `CSP(LIN_2)` vs. `CSP(LIN_3)` expander separations. -/
theorem pcr_prime_field_incomparability :
    PIncomparable (pcrCNFSystem (ZMod 2)) (pcrCNFSystem (ZMod 3)) ∧
    PIncomparable (pcCNFSystem (ZMod 2)) (pcCNFSystem (ZMod 3)) ∧
    PIncomparable (algNSCNFSystem (ZMod 2)) (algNSCNFSystem (ZMod 3)) :=
  AlekhnovichRazborovExpanderPC.pcr_prime_field_incomparability

end PNP.MaltsevLinearCSPSeparations
