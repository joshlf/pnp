/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MaltsevLinearCSPSeparationsCore
import PNP.AlgebraicProofSimulations

/-!
# Affine / Maltsev `CSP(LIN_2)` & `CSP(LIN_3)` Algebraic Lower Bounds

Algebraic proof-complexity separations for `CSP(LIN_p)` in the Atserias–Ochremiak (*LICS* 2018 /
*ACM Trans. Comput. Logic* 20(1), 2019) classification, building on
`PNP.MaltsevLinearCSPSeparationsCore` and `PNP.AlgebraicProofSimulations`:
- **Section 2 (`PCDerivesAtDeg`, `lin2_lin3_exp_dagRes_sa_sos_pc_lb`):** `PC_F` affine
  substitution engine and uniform `2^{Ω(n)}` lower bounds on `expanderMod2CSP n` &
  `expanderMod3CSP n` across `DAGRes`, `SA`, `SoS`, and mismatched-characteristic `PCR_F`/`PC_F`/`AlgNS_F`.
- **Section 3 (`lin_p_poly_pc_over_fp`, `expanderMod2CNF_resXor_linear`, `pcr_prime_field_incomparability`):**
  Gaussian-elimination Farkas dual (`field_inconsistent_has_dual`), constant-degree/linear-size
  `PC_{𝔽_p}` refutations of unsatisfiable `CSP(LIN_p)`, linear `Res(⊕)` refutations of
  `expanderMod2CNF n`, and prime-field incomparability.
-/

set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MaltsevLinearCSPLowerBounds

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

/-! ## Section 2: Degree-Bounded `PC_F` Substitution Engine & `LIN_2`/`LIN_3` Exponential LBs -/

/-- `PCDerivesAtDeg R axioms d q` holds iff polynomial `q` is derivable from `axioms` and Boolean
axioms `{X_i² - X_i}` in Polynomial Calculus (`PC`) with every intermediate line of degree `≤ d`. -/
def PCDerivesAtDeg (R : Type) [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (d : Nat) (q : MvPolynomial (Fin n) R) : Prop :=
  ∃ steps : List (PCStep R n),
    (pcLines axioms steps).getLast? = some q ∧
    ∀ p ∈ pcLines axioms steps, polyDeg p ≤ d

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

private theorem pcLinesAux_len {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (acc : List (MvPolynomial (Fin n) R))
    (steps : List (PCStep R n)) :
    (pcLinesAux axioms acc steps).length = acc.length + steps.length := by
  induction steps generalizing acc with
  | nil => rfl
  | cons s rest ih =>
      rw [pcLinesAux, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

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

private theorem pcDerives_mono {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d₁ d₂ : Nat} {q : MvPolynomial (Fin n) R}
    (hd : d₁ ≤ d₂) (h : PCDerivesAtDeg R axioms d₁ q) : PCDerivesAtDeg R axioms d₂ q := by
  obtain ⟨steps, hl, hdeg⟩ := h
  exact ⟨steps, hl, fun p hp => le_trans (hdeg p hp) hd⟩

private theorem pcDerives_zero {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (d : Nat) :
    PCDerivesAtDeg R axioms d 0 := by
  refine ⟨[.lincomb 0 0 0 0], ?_, ?_⟩
  · simp [pcLines, pcLinesAux, pcEvalStep]
  · intro p hp
    simp only [pcLines, pcLinesAux, pcEvalStep, zero_smul, add_zero, List.nil_append,
      List.mem_singleton] at hp
    subst hp; simp [polyDeg]

private theorem pcDerives_axiom_mem {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {f : MvPolynomial (Fin n) R} (hf : f ∈ axioms)
    {d : Nat} (hd : polyDeg f ≤ d) : PCDerivesAtDeg R axioms d f := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
  refine ⟨[.axiomStep j], ?_, ?_⟩
  · simp [pcLines, pcLinesAux, pcEvalStep, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  · intro p hp
    simp only [pcLines, pcLinesAux, pcEvalStep, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj, Option.getD_some, List.nil_append, List.mem_singleton] at hp
    subst hp; exact hd

private theorem pcDerives_bool {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (i : Fin n) {d : Nat} (hd : 2 ≤ d) :
    PCDerivesAtDeg R axioms d (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
  refine ⟨[.boolStep i], ?_, ?_⟩
  · simp [pcLines, pcLinesAux, pcEvalStep]
  · intro p hp
    simp only [pcLines, pcLinesAux, pcEvalStep, List.nil_append, List.mem_singleton] at hp
    subst hp
    have hdeg : polyDeg (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin n) R) ≤ 2 := by
      dsimp only [polyDeg]
      rw [sub_eq_add_neg]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · have h1 := MvPolynomial.totalDegree_pow (MvPolynomial.X i : MvPolynomial (Fin n) R) 2
        have h2 := polyDeg_X_le (R := R) i
        dsimp only [polyDeg] at h2; omega
      · have h2 := polyDeg_X_le (R := R) i
        rw [← polyDeg_neg] at h2; dsimp only [polyDeg] at h2; omega
    exact le_trans hdeg hd

private theorem pcDerives_lincomb {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat} {p q : MvPolynomial (Fin n) R}
    (a b : R) (hp : PCDerivesAtDeg R axioms d p) (hq : PCDerivesAtDeg R axioms d q) :
    PCDerivesAtDeg R axioms d (a • p + b • q) := by
  obtain ⟨s₁, hl₁, hd₁⟩ := hp
  obtain ⟨s₂, hl₂, hd₂⟩ := hq
  let L₁ := pcLines axioms s₁
  let L₂ := pcLines axioms s₂
  have h1 := getD_of_getLast?_some (α := MvPolynomial (Fin n) R) hl₁
  have h2 := getD_of_getLast?_some (α := MvPolynomial (Fin n) R) hl₂
  let comb := s₁ ++ s₂.map (shiftPCStep L₁.length) ++
    [.lincomb a (L₁.length - 1) b (L₁.length + (L₂.length - 1))]
  have hlines_pre : pcLines axioms (s₁ ++ s₂.map (shiftPCStep L₁.length)) = L₁ ++ L₂ := by
    dsimp only [pcLines, L₁, L₂]
    rw [pcLinesAux_append_local]
    have h := pcLinesAux_shift_local axioms (pcLinesAux axioms [] s₁) s₂ []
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
    change pcLinesAux axioms (pcLines axioms (s₁ ++ s₂.map (shiftPCStep L₁.length))) _ = _
    rw [hlines_pre]
    simp only [pcLinesAux, pcEvalStep, hget1, hget2]
  refine ⟨comb, by rw [hlines, List.getLast?_concat], fun r hr => ?_⟩
  rw [hlines] at hr
  rcases List.mem_append.mp hr with h12 | hlast
  · rcases List.mem_append.mp h12 with hL1 | hL2
    · exact hd₁ r hL1
    · exact hd₂ r hL2
  · obtain rfl := List.mem_singleton.mp hlast
    have hp_d : polyDeg p ≤ d := hd₁ p (List.mem_of_getLast? hl₁)
    have hq_d : polyDeg q ≤ d := hd₂ q (List.mem_of_getLast? hl₂)
    dsimp only [polyDeg] at hp_d hq_d ⊢
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_trans (MvPolynomial.totalDegree_smul_le a p) hp_d
    · exact le_trans (MvPolynomial.totalDegree_smul_le b q) hq_d

private theorem pcDerives_add {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat} {p q : MvPolynomial (Fin n) R}
    (hp : PCDerivesAtDeg R axioms d p) (hq : PCDerivesAtDeg R axioms d q) :
    PCDerivesAtDeg R axioms d (p + q) := by
  simpa only [one_smul] using pcDerives_lincomb (1 : R) 1 hp hq

private theorem pcDerives_sub {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat} {p q : MvPolynomial (Fin n) R}
    (hp : PCDerivesAtDeg R axioms d p) (hq : PCDerivesAtDeg R axioms d q) :
    PCDerivesAtDeg R axioms d (p - q) := by
  have heq : (1 : R) • p + (-1 : R) • q = p - q := by rw [one_smul, neg_smul, one_smul, sub_eq_add_neg]
  rw [← heq]; exact pcDerives_lincomb (1 : R) (-1 : R) hp hq

private theorem pcDerives_smul {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat} (a : R) {p : MvPolynomial (Fin n) R}
    (hp : PCDerivesAtDeg R axioms d p) : PCDerivesAtDeg R axioms d (a • p) := by
  simpa only [zero_smul, add_zero] using pcDerives_lincomb a (0 : R) hp hp

private theorem pcDerives_mulVar {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d d' : Nat} {p : MvPolynomial (Fin n) R}
    (v : Fin n) (hd : d ≤ d') (hdeg : polyDeg (MvPolynomial.X v * p) ≤ d')
    (hp : PCDerivesAtDeg R axioms d p) :
    PCDerivesAtDeg R axioms d' (MvPolynomial.X v * p) := by
  obtain ⟨s, hl, hds⟩ := hp
  let L := pcLines axioms s
  have h1 := getD_of_getLast?_some (α := MvPolynomial (Fin n) R) hl
  let steps := s ++ [.mulVar (L.length - 1) v]
  have hlines : pcLines axioms steps = L ++ [MvPolynomial.X v * p] := by
    dsimp only [pcLines, steps]
    rw [pcLinesAux_append_local]
    change pcLinesAux axioms L [.mulVar (L.length - 1) v] = _
    simp only [pcLinesAux, pcEvalStep]
    rw [show (0 : MvPolynomial (Fin n) R) = default from rfl, h1.2]
  refine ⟨steps, by rw [hlines, List.getLast?_concat], fun r hr => ?_⟩
  rw [hlines] at hr
  rcases List.mem_append.mp hr with hL | hlast
  · exact le_trans (hds r hL) hd
  · obtain rfl := List.mem_singleton.mp hlast; exact hdeg

private theorem pcDerives_mul_monomial {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d d' : Nat} {p : MvPolynomial (Fin n) R}
    (μ : Fin n →₀ Nat) (c : R) (hd : d ≤ d')
    (hdeg : μ.sum (fun _ e => e) + polyDeg p ≤ d')
    (hp : PCDerivesAtDeg R axioms d p) :
    PCDerivesAtDeg R axioms d' (MvPolynomial.monomial μ c * p) := by
  induction hk : μ.sum (fun _ e => e) generalizing μ p d with
  | zero =>
      have hμ0 : μ = 0 := by
        ext v; by_contra hne
        have hpos : 0 < μ v := Nat.pos_of_ne_zero hne
        have hmem : v ∈ μ.support := Finsupp.mem_support_iff.mpr hne
        have hle := Finset.single_le_sum (f := fun u => μ u) (fun _ _ => Nat.zero_le _) hmem
        change μ v ≤ μ.sum (fun _ e => e) at hle; omega
      subst hμ0
      have hm : MvPolynomial.monomial (0 : Fin n →₀ Nat) c * p = c • p := by
        have h0 : MvPolynomial.monomial (0 : Fin n →₀ Nat) c = MvPolynomial.C c := by
          ext μ; simp [MvPolynomial.coeff_monomial, MvPolynomial.coeff_C, eq_comm]
        rw [h0, MvPolynomial.C_mul']
      rw [hm]
      exact pcDerives_mono hd (pcDerives_smul c hp)
  | succ k ih =>
      have hex : ∃ v : Fin n, 0 < μ v := by
        by_contra hall; push Not at hall
        have hμ0 : μ = 0 := by ext v; exact Nat.eq_zero_of_le_zero (hall v)
        rw [hμ0] at hk; simp at hk
      obtain ⟨v, hv⟩ := hex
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
        have h2 := polyDeg_X_le (R := R) v
        dsimp only [polyDeg] at h2 ⊢; omega
      have hXp : PCDerivesAtDeg R axioms d' (MvPolynomial.X v * p) :=
        pcDerives_mulVar v hd (by omega) hp
      have hrec := ih μ' (le_refl d') (by omega) hXp hsum'
      have hmeq : MvPolynomial.monomial μ c * p = MvPolynomial.monomial μ' c * (MvPolynomial.X v * p) := by
        have hm1 : MvPolynomial.monomial μ c = MvPolynomial.monomial μ' c * MvPolynomial.X v := by
          rw [hμ_eq, add_comm, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
        rw [hm1, mul_assoc]
      rw [hmeq]; exact hrec

private theorem pcDerives_mul_poly {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d d' : Nat} {p : MvPolynomial (Fin n) R}
    (r : MvPolynomial (Fin n) R) (hd : d ≤ d')
    (hdeg : polyDeg r + polyDeg p ≤ d')
    (hp : PCDerivesAtDeg R axioms d p) :
    PCDerivesAtDeg R axioms d' (r * p) := by
  rw [MvPolynomial.as_sum r, Finset.sum_mul]
  suffices hfin : ∀ s : Finset (Fin n →₀ Nat),
      (∀ μ ∈ s, μ.sum (fun _ e => e) ≤ polyDeg r) →
      PCDerivesAtDeg R axioms d' (∑ μ ∈ s, MvPolynomial.monomial μ (r.coeff μ) * p) from
    hfin r.support fun μ hμ =>
      Finset.le_sup (f := fun ν : Fin n →₀ Nat => ν.sum fun _ e => e) hμ
  intro s hs
  induction s using Finset.induction with
  | empty => simpa using pcDerives_zero axioms d'
  | @insert μ t hμ ih =>
      rw [Finset.sum_insert hμ]
      refine pcDerives_add ?_ (ih fun ν hν => hs ν (Finset.mem_insert_of_mem hν))
      have hμ_le := hs μ (Finset.mem_insert_self μ t)
      exact pcDerives_mul_monomial μ (r.coeff μ) hd (by omega) hp

/-- **Boolean Vanishing Ideal Lemma (`pcDerives_of_eval_bool_zero`):**
Any polynomial `q : MvPolynomial (Fin n) R` vanishing on all `{0, 1}^n` Boolean assignments
`boolAssign R α` is derivable in `PC` from `{X_i² - X_i}` alone at degree `≤ max (polyDeg q) 2`. -/
theorem pcDerives_of_eval_bool_zero {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (q : MvPolynomial (Fin n) R)
    (hzero : ∀ α : Fin n → Bool, MvPolynomial.eval (boolAssign R α) q = 0) :
    PCDerivesAtDeg R axioms (max (polyDeg q) 2) q := by
  let excess (μ : Fin n →₀ Nat) : Nat := μ.sum fun _ e => e - 1
  -- Reduce any monomial `μ` to its clamped multilinear monomial `μ_cl` with `μ_cl v = min (μ v) 1`
  have hclamp_mono : ∀ (μ : Fin n →₀ Nat) (c : R),
      ∃ μ_ml : Fin n →₀ Nat,
        (∀ v, μ_ml v ≤ 1) ∧
        (∀ α : Fin n → Bool, MvPolynomial.eval (boolAssign R α) (MvPolynomial.monomial μ c) =
          MvPolynomial.eval (boolAssign R α) (MvPolynomial.monomial μ_ml c)) ∧
        PCDerivesAtDeg R axioms (max (μ.sum fun _ e => e) 2)
          (MvPolynomial.monomial μ c - MvPolynomial.monomial μ_ml c) := by
    intro μ c
    induction he : excess μ generalizing μ with
    | zero =>
        refine ⟨μ, fun v => ?_, fun _ => rfl, by rw [sub_self]; exact pcDerives_zero axioms _⟩
        by_contra hgt
        have hpos : 0 < μ v - 1 := by omega
        have hmem : v ∈ μ.support := Finsupp.mem_support_iff.mpr (by omega)
        have hle := Finset.single_le_sum (f := fun u => μ u - 1) (fun _ _ => Nat.zero_le _) hmem
        change μ v - 1 ≤ excess μ at hle; omega
    | succ k ih =>
        have hex : ∃ v : Fin n, 2 ≤ μ v := by
          by_contra hall; push Not at hall
          have h0 : excess μ = 0 := by
            dsimp only [excess]; rw [Finsupp.sum]
            exact Finset.sum_eq_zero fun v _ => by have := hall v; omega
          omega
        obtain ⟨v, hv⟩ := hex
        let μ' : Fin n →₀ Nat := μ - Finsupp.single v 1
        let μ₂ : Fin n →₀ Nat := μ - Finsupp.single v 2
        have he' : excess μ' = k := by
          dsimp only [excess] at he ⊢
          have hsub : μ'.support = μ.support := by
            ext u; simp only [Finsupp.mem_support_iff, μ', Finsupp.tsub_apply, Finsupp.single_apply]
            by_cases huv : v = u
            · subst huv; simp; omega
            · simp [huv]
          change (∑ u ∈ μ.support, (μ u - 1)) = k + 1 at he
          change (∑ u ∈ μ'.support, (μ' u - 1)) = k
          rw [hsub]
          have hv_mem : v ∈ μ.support := Finsupp.mem_support_iff.mpr (by omega)
          rw [← Finset.add_sum_erase _ _ hv_mem] at he ⊢
          have hrest : ∑ u ∈ μ.support.erase v, (μ' u - 1) = ∑ u ∈ μ.support.erase v, (μ u - 1) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            have hne : v ≠ u := (Finset.ne_of_mem_erase hu).symm
            simp [μ', hne]
          have hv' : μ' v = μ v - 1 := by simp [μ']
          rw [hrest, hv']
          omega
        have hsum_le : (μ'.sum fun _ e => e) ≤ (μ.sum fun _ e => e) := by
          change (∑ u ∈ μ'.support, μ' u) ≤ ∑ u ∈ μ.support, μ u
          have hsub : μ'.support ⊆ μ.support := fun u hu => by
            simp only [Finsupp.mem_support_iff, μ', Finsupp.tsub_apply] at hu ⊢; omega
          exact le_trans (Finset.sum_le_sum fun u _ => by simp [μ']) (Finset.sum_le_sum_of_subset hsub)
        obtain ⟨μ_ml, hml, hev_ml, hder_ml⟩ := ih μ' he'
        have hstep_eq : MvPolynomial.monomial μ c - MvPolynomial.monomial μ' c =
            MvPolynomial.monomial μ₂ c * (MvPolynomial.X v ^ 2 - MvPolynomial.X v) := by
          rw [mul_sub, MvPolynomial.X, MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial,
            MvPolynomial.monomial_mul_monomial, one_pow, mul_one]
          have hμ₁ : μ = μ₂ + 2 • Finsupp.single v 1 := by
            ext u; dsimp only [μ₂]
            by_cases huv : v = u
            · subst huv; simp [Finsupp.single_apply]; omega
            · simp [Finsupp.single_apply, huv]
          have hμ₂ : μ' = μ₂ + Finsupp.single v 1 := by
            ext u; dsimp only [μ', μ₂]
            by_cases huv : v = u
            · subst huv; simp [Finsupp.single_apply]; omega
            · simp [Finsupp.single_apply, huv]
          rw [← hμ₁, ← hμ₂]
        have hsum2 : (μ₂.sum fun _ e => e) + 2 ≤ μ.sum fun _ e => e := by
          have hv_mem : v ∈ μ.support := Finsupp.mem_support_iff.mpr (by omega)
          have hsub : μ₂.support ⊆ μ.support := fun u hu => by
            simp only [Finsupp.mem_support_iff, μ₂, Finsupp.tsub_apply] at hu ⊢; omega
          rw [Finsupp.sum, Finsupp.sum]
          calc (∑ u ∈ μ₂.support, μ₂ u) + 2
              ≤ (∑ u ∈ μ.support, μ₂ u) + 2 := Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsub) 2
            _ = (μ₂ v + ∑ u ∈ μ.support.erase v, μ₂ u) + 2 := by rw [Finset.add_sum_erase _ _ hv_mem]
            _ = (μ v - 2 + 2) + ∑ u ∈ μ.support.erase v, μ u := by
                have hrest : ∑ u ∈ μ.support.erase v, μ₂ u = ∑ u ∈ μ.support.erase v, μ u := by
                  refine Finset.sum_congr rfl fun u hu => ?_
                  have hne : v ≠ u := (Finset.ne_of_mem_erase hu).symm
                  simp [μ₂, hne]
                have hv2 : μ₂ v = μ v - 2 := by simp [μ₂]
                rw [hrest, hv2]; ring
            _ = μ v + ∑ u ∈ μ.support.erase v, μ u := by rw [Nat.sub_add_cancel hv]
            _ = ∑ u ∈ μ.support, μ u := Finset.add_sum_erase _ _ hv_mem
        have hstep_der : PCDerivesAtDeg R axioms (max (μ.sum fun _ e => e) 2)
            (MvPolynomial.monomial μ c - MvPolynomial.monomial μ' c) := by
          rw [hstep_eq]
          have hbool_deg : polyDeg (MvPolynomial.X v ^ 2 - MvPolynomial.X v : MvPolynomial (Fin n) R) ≤ 2 := by
            dsimp only [polyDeg]; rw [sub_eq_add_neg]
            refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
            · have h1 := MvPolynomial.totalDegree_pow (MvPolynomial.X v : MvPolynomial (Fin n) R) 2
              have h2 := polyDeg_X_le (R := R) v; dsimp only [polyDeg] at h2; omega
            · have h2 := polyDeg_X_le (R := R) v; rw [← polyDeg_neg] at h2; dsimp only [polyDeg] at h2; omega
          exact pcDerives_mul_monomial μ₂ c (le_max_right _ _)
            (le_trans (by omega) (le_max_left _ _)) (pcDerives_bool axioms v (le_refl 2))
        refine ⟨μ_ml, hml, fun α => ?_, ?_⟩
        · rw [← hev_ml α]
          have hsub0 := congrArg (MvPolynomial.eval (boolAssign R α)) hstep_eq
          rw [map_sub, map_mul, eval_boolAxiom α v, mul_zero] at hsub0
          exact sub_eq_zero.mp hsub0
        · have htel : MvPolynomial.monomial μ c - MvPolynomial.monomial μ_ml c =
              (MvPolynomial.monomial μ c - MvPolynomial.monomial μ' c) +
              (MvPolynomial.monomial μ' c - MvPolynomial.monomial μ_ml c) := by ring
          rw [htel]
          exact pcDerives_add hstep_der
            (pcDerives_mono (max_le_max_right 2 hsum_le) hder_ml)
  -- Sum over `q.support` to obtain multilinear `r` with `PCDerivesAtDeg (q - r)`
  have hsum_ml : ∀ s : Finset (Fin n →₀ Nat),
      (∀ μ ∈ s, (μ.sum fun _ e => e) ≤ polyDeg q) →
      ∃ r : MvPolynomial (Fin n) R,
        (∀ μ ∈ r.support, ∀ v, μ v ≤ 1) ∧
        (∀ α : Fin n → Bool, MvPolynomial.eval (boolAssign R α) r =
          MvPolynomial.eval (boolAssign R α) (∑ μ ∈ s, MvPolynomial.monomial μ (q.coeff μ))) ∧
        PCDerivesAtDeg R axioms (max (polyDeg q) 2)
          ((∑ μ ∈ s, MvPolynomial.monomial μ (q.coeff μ)) - r) := by
    intro s hs
    induction s using Finset.induction with
    | empty =>
        exact ⟨0, fun _ h => by simp at h, fun _ => by simp, by simpa using pcDerives_zero axioms _⟩
    | @insert μ t hμ ih =>
        obtain ⟨r_t, hml_t, hev_t, hder_t⟩ := ih fun ν hν => hs ν (Finset.mem_insert_of_mem hν)
        obtain ⟨μ_ml, hml_μ, hev_μ, hder_μ⟩ := hclamp_mono μ (q.coeff μ)
        refine ⟨MvPolynomial.monomial μ_ml (q.coeff μ) + r_t, ?_, ?_, ?_⟩
        · intro ν hν v
          rcases Finset.mem_union.mp (MvPolynomial.support_add hν) with h1 | h2
          · have heq : ν = μ_ml := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1)
            subst heq; exact hml_μ v
          · exact hml_t ν h2 v
        · intro α
          rw [Finset.sum_insert hμ, map_add, map_add, hev_μ α, hev_t α]
        · rw [Finset.sum_insert hμ]
          have htel : MvPolynomial.monomial μ (q.coeff μ) + (∑ x ∈ t, MvPolynomial.monomial x (q.coeff x)) -
              (MvPolynomial.monomial μ_ml (q.coeff μ) + r_t) =
              (MvPolynomial.monomial μ (q.coeff μ) - MvPolynomial.monomial μ_ml (q.coeff μ)) +
              ((∑ x ∈ t, MvPolynomial.monomial x (q.coeff x)) - r_t) := by ring
          rw [htel]
          exact pcDerives_add
            (pcDerives_mono (max_le_max_right 2 (hs μ (Finset.mem_insert_self μ t))) hder_μ) hder_t
  obtain ⟨r, hml, hev_r, hder_r⟩ := hsum_ml q.support fun μ hμ =>
    Finset.le_sup (f := fun ν : Fin n →₀ Nat => ν.sum fun _ e => e) hμ
  rw [← MvPolynomial.as_sum q] at hev_r hder_r
  -- Multilinear `r` vanishing on all `boolAssign R α` must be identically `0`!
  have hr0 : r = 0 := by
    by_contra hne
    have hne_supp : r.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
    obtain ⟨μ₀, hμ₀_in, hμ₀_min⟩ := Finset.exists_min_image r.support (fun μ => μ.support.card) hne_supp
    let α : Fin n → Bool := fun v => decide (μ₀ v = 1)
    have hev0 : MvPolynomial.eval (boolAssign R α) r = 0 := by rw [hev_r α, hzero α]
    have hcoeff_eq : MvPolynomial.eval (boolAssign R α) r = r.coeff μ₀ := by
      rw [MvPolynomial.eval_eq']
      rw [Finset.sum_eq_single μ₀]
      · have hprod1 : (∏ v : Fin n, boolAssign R α v ^ μ₀ v) = 1 := by
          refine Finset.prod_eq_one fun v _ => ?_
          by_cases hv : v ∈ μ₀.support
          · have hv1 : μ₀ v = 1 := by
              have hle := hml μ₀ hμ₀_in v
              have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
              omega
            simp [boolAssign, α, hv1]
          · simp [Finsupp.notMem_support_iff.mp hv]
        rw [hprod1, mul_one]
      · intro ν hν hne_ν
        have hnot_sub : ¬ (ν.support ⊆ μ₀.support) := by
          intro hsub
          have hcard_le := Finset.card_le_card hsub
          have hmin := hμ₀_min ν hν
          have hsupp_eq : ν.support = μ₀.support := Finset.eq_of_subset_of_card_le hsub (by omega)
          apply hne_ν; ext v
          by_cases hv : v ∈ μ₀.support
          · have hv_ν : v ∈ ν.support := hsupp_eq ▸ hv
            have h1 := hml μ₀ hμ₀_in v; have h2 := hml ν hν v
            have hp1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
            have hp2 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv_ν)
            omega
          · have hv_ν : v ∉ ν.support := hsupp_eq ▸ hv
            rw [Finsupp.notMem_support_iff.mp hv, Finsupp.notMem_support_iff.mp hv_ν]
        obtain ⟨v, hv_ν, hv_nμ⟩ := Finset.not_subset.mp hnot_sub
        have hv0 : μ₀ v = 0 := Finsupp.notMem_support_iff.mp hv_nμ
        have hv1 : ν v = 1 := by
          have hle := hml ν hν v
          have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv_ν)
          omega
        have hprod0 : (∏ u : Fin n, boolAssign R α u ^ ν u) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ v) (by simp [boolAssign, α, hv0, hv1])
        rw [hprod0, mul_zero]
      · intro h; exact absurd hμ₀_in h
    rw [hcoeff_eq] at hev0
    exact MvPolynomial.mem_support_iff.mp hμ₀_in hev0
  rw [hr0, sub_zero] at hder_r
  exact hder_r

/-- **Degree-Bounded `PC` Polynomial Substitution Theorem (`pc_subst_deg_le`):**
Given `P : Fin N_big → MvPolynomial (Fin N_0) R` with `∀ u, polyDeg (P u) ≤ B`, if every axiom
`f ∈ axioms_big` maps to a polynomial derivable from `axioms_0` at degree `≤ D_ax` and every
`P u ^ 2 - P u` is derivable from `axioms_0` at degree `≤ D_bool`, then any `π : PCProof R axioms_big`
translates into `π' : PCProof R axioms_0` of degree `≤ max (max D_ax D_bool) (B * π.deg + B)`. -/
theorem pc_subst_deg_le {R : Type} [CommRing R] {N_big N_0 B D_ax D_bool : Nat}
    {axioms_big : List (MvPolynomial (Fin N_big) R)}
    {axioms_0 : List (MvPolynomial (Fin N_0) R)}
    (P : Fin N_big → MvPolynomial (Fin N_0) R)
    (hB : ∀ u, polyDeg (P u) ≤ B)
    (hax : ∀ f ∈ axioms_big, PCDerivesAtDeg R axioms_0 D_ax (MvPolynomial.bind₁ P f))
    (hbool : ∀ u : Fin N_big, PCDerivesAtDeg R axioms_0 D_bool (P u ^ 2 - P u))
    (π : PCProof R axioms_big) :
    ∃ π' : PCProof R axioms_0,
      π'.deg ≤ max (max D_ax D_bool) (B * π.deg + B) := by
  let D := max (max D_ax D_bool) (B * π.deg + B)
  have hD_ax : D_ax ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
  have hD_bool : D_bool ≤ D := le_trans (le_max_right _ _) (le_max_left _ _)
  have hBsup : (Finset.univ.sup fun u : Fin N_big => polyDeg (P u)) ≤ B :=
    Finset.sup_le fun u _ => hB u
  have hfold_le : ∀ (xs : List Nat) (init : Nat),
      init ≤ xs.foldl max init ∧ ∀ x ∈ xs, x ≤ xs.foldl max init := by
    intro xs
    induction xs with
    | nil => intro init; exact ⟨le_refl _, fun _ h => nomatch h⟩
    | cons x rest ih =>
        intro init
        simp only [List.foldl_cons]
        obtain ⟨h1, h2⟩ := ih (max init x)
        refine ⟨le_trans (le_max_left _ _) h1, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact le_trans (le_max_right _ _) h1
        · exact h2 y hmem
  have hall_le : ∀ p ∈ pcLines axioms_big π.steps, polyDeg p ≤ π.deg := fun p hp =>
    (hfold_le ((pcLines axioms_big π.steps).map polyDeg) 0).2 (polyDeg p)
      (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hstep : ∀ (steps : List (PCStep R N_big)) (acc : List (MvPolynomial (Fin N_big) R)),
      (∀ p ∈ acc, PCDerivesAtDeg R axioms_0 D (MvPolynomial.bind₁ P p)) →
      (∀ p ∈ pcLinesAux axioms_big acc steps, polyDeg p ≤ π.deg) →
      ∀ p ∈ pcLinesAux axioms_big acc steps,
        PCDerivesAtDeg R axioms_0 D (MvPolynomial.bind₁ P p) := by
    intro steps
    induction steps with
    | nil => intro acc hacc _ p hp; exact hacc p hp
    | cons s rest ih =>
        intro acc hacc hdeg_all p hp
        refine ih (acc ++ [pcEvalStep axioms_big acc s]) ?_ hdeg_all p hp
        intro q hq
        rcases List.mem_append.mp hq with hq_acc | hq_last
        · exact hacc q hq_acc
        · obtain rfl := List.mem_singleton.mp hq_last
          cases s with
          | axiomStep j =>
              dsimp only [pcEvalStep]
              by_cases hj : j < axioms_big.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
                exact pcDerives_mono hD_ax (hax _ (List.getElem_mem hj))
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
                  Option.getD_none, map_zero]
                exact pcDerives_zero axioms_0 D
          | boolStep u =>
              dsimp only [pcEvalStep]
              rw [map_sub, map_pow, MvPolynomial.bind₁_X_right]
              exact pcDerives_mono hD_bool (hbool u)
          | lincomb a i₁ b i₂ =>
              dsimp only [pcEvalStep]
              rw [map_add, map_smul, map_smul]
              have hgetD : ∀ i, PCDerivesAtDeg R axioms_0 D (MvPolynomial.bind₁ P (acc.getD i 0)) := fun i => by
                by_cases hi : i < acc.length
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
                  exact hacc _ (List.getElem_mem hi)
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                    Option.getD_none, map_zero]
                  exact pcDerives_zero axioms_0 D
              exact pcDerives_lincomb a b (hgetD i₁) (hgetD i₂)
          | mulVar i u =>
              dsimp only [pcEvalStep]
              rw [map_mul, MvPolynomial.bind₁_X_right]
              by_cases hi : i < acc.length
              · have hmem_acc : acc[i] ∈ acc := List.getElem_mem hi
                have hmem_all : acc[i] ∈ pcLinesAux axioms_big acc (PCStep.mulVar i u :: rest) := by
                  have hpref : ∀ (ss : List (PCStep R N_big)) (xs : List (MvPolynomial (Fin N_big) R)),
                      ∀ x ∈ xs, x ∈ pcLinesAux axioms_big xs ss := by
                    intro ss; induction ss with
                    | nil => intro xs x hx; exact hx
                    | cons s' ss' ih' => intro xs x hx; exact ih' _ x (List.mem_append_left _ hx)
                  exact hpref (PCStep.mulVar i u :: rest) acc acc[i] hmem_acc
                have hget : acc.getD i 0 = acc[i] := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
                rw [hget]
                have hdeg_i : polyDeg acc[i] ≤ π.deg := hdeg_all acc[i] hmem_all
                have hbind_deg : polyDeg (MvPolynomial.bind₁ P acc[i]) ≤ B * π.deg :=
                  le_trans (polyDeg_bind₁_le P acc[i])
                    (by rw [Nat.mul_comm]; exact Nat.mul_le_mul hBsup hdeg_i)
                have hPu_deg := hB u
                refine pcDerives_mul_poly (P u) (le_refl D) ?_ (hacc acc[i] hmem_acc)
                have hD_rhs : B * π.deg + B ≤ D := le_max_right _ _
                omega
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                  Option.getD_none, map_zero, mul_zero]
                exact pcDerives_zero axioms_0 D
  have h1_in : (1 : MvPolynomial (Fin N_big) R) ∈ pcLines axioms_big π.steps :=
    List.mem_of_getLast? π.last_one
  have hder1 := hstep π.steps [] (fun _ h => nomatch h) hall_le 1 h1_in
  rw [map_one] at hder1
  obtain ⟨steps', hl', hd'⟩ := hder1
  refine ⟨⟨steps', hl'⟩, ?_⟩
  dsimp only [PCProof.deg]
  have hfold_bound : ∀ (xs : List Nat) (init : Nat),
      init ≤ D → (∀ x ∈ xs, x ≤ D) → xs.foldl max init ≤ D := by
    intro xs; induction xs with
    | nil => intro init hi _; exact hi
    | cons x rest ih =>
        intro init hi hx
        simp only [List.foldl_cons]
        exact ih (max init x) (max_le hi (hx x List.mem_cons_self))
          fun y hy => hx y (List.mem_cons_of_mem x hy)
  exact hfold_bound _ 0 (Nat.zero_le D) fun d hd => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
    exact hd' q hq

/-- `PC_F` & `PCR_F` linear degree lower bound on `cspToCNF (expanderMod2CSP n)` for any field `F`
with `(2 : F) ≠ 0` and `n ≥ 30804`. -/
theorem expanderMod2CSP_pc_pcr_deg_lb {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    {n : Nat} (hn : 30804 ≤ n) :
    (∀ π : PCProof F ((cspToCNF (expanderMod2CSP n)).map (clausePoly F)),
      (n / 604) / 3 - 2 ≤ π.deg) ∧
    (∀ π : PCRProof F (cspToCNF (expanderMod2CSP n)),
      (n / 604) / 3 - 2 ≤ π.deg) := by
  have hn0 : n ≠ 0 := by omega
  let P : Fin (n * 2) → MvPolynomial (Fin n) F := fun w =>
    let jv := decodeHomVar (by decide : 0 < 2) w
    if jv.2.val = 0 then 1 - MvPolynomial.X jv.1 else MvPolynomial.X jv.1
  have hP1 : ∀ w, polyDeg (P w) ≤ 1 := fun w => by
    dsimp only [P]
    split_ifs
    · simpa [litPoly] using polyDeg_litPoly_le F ⟨(decodeHomVar (by decide : 0 < 2) w).1, true⟩
    · exact polyDeg_X_le _
  have hP_eval : ∀ (w : Fin (n * 2)) (α : Fin n → Bool),
      MvPolynomial.eval (boolAssign F α) (P w) =
        if decide ((decodeHomVar (by decide : 0 < 2) w).2.val =
            if α (decodeHomVar (by decide : 0 < 2) w).1 then 1 else 0) then 1 else 0 := by
    intro w α
    dsimp only [P]
    set jv := decodeHomVar (by decide : 0 < 2) w
    have hlt : jv.2.val < 2 := jv.2.isLt
    cases hv : jv.2.val with
    | zero => cases hα : α jv.1 <;> simp [boolAssign, hα]
    | succ m =>
        have hm : m = 0 := by omega
        subst hm
        cases hα : α jv.1 <;> simp [boolAssign, hα]
  have hbool : ∀ w, PCDerivesAtDeg F ((expanderMod2CNF n).map (clausePoly F)) 2 (P w ^ 2 - P w) := fun w => by
    refine pcDerives_mono ?_ (pcDerives_of_eval_bool_zero _ (P w ^ 2 - P w) fun α => ?_)
    · have h1 : polyDeg (P w ^ 2 - P w) ≤ 2 := by
        dsimp only [polyDeg]; rw [sub_eq_add_neg]
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
        · have hp := MvPolynomial.totalDegree_pow (P w) 2; have hw := hP1 w; dsimp only [polyDeg] at hw; omega
        · have hw := hP1 w; rw [← polyDeg_neg] at hw; dsimp only [polyDeg] at hw; omega
      exact max_le h1 (le_refl 2)
    · rw [map_sub, map_pow, hP_eval]; split_ifs <;> ring
  have hax : ∀ f ∈ (cspToCNF (expanderMod2CSP n)).map (clausePoly F),
      PCDerivesAtDeg F ((expanderMod2CNF n).map (clausePoly F)) 8 (MvPolynomial.bind₁ P f) := by
    intro f hf
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
    have hbind_deg : polyDeg (MvPolynomial.bind₁ P (clausePoly F c)) ≤ c.length := by
      have h1 := polyDeg_bind₁_le P (clausePoly F c)
      have h2 := polyDeg_clausePoly_le F c
      have h3 : (Finset.univ.sup fun u : Fin (n * 2) => polyDeg (P u)) ≤ 1 := Finset.sup_le fun u _ => hP1 u
      calc polyDeg (MvPolynomial.bind₁ P (clausePoly F c))
          ≤ polyDeg (clausePoly F c) * 1 := Nat.le_trans h1 (Nat.mul_le_mul_left _ h3)
        _ = polyDeg (clausePoly F c) := Nat.mul_one _
        _ ≤ c.length := h2
    have hbind_eval_any : ∀ (cs : Clause (n * 2)) (α : Fin n → Bool),
        MvPolynomial.eval (boolAssign F α) (MvPolynomial.bind₁ P (clausePoly F cs)) =
          if cs.eval (encodeCSPAssign (fun j => if α j then ⟨1, by decide⟩ else ⟨0, by decide⟩))
          then 0 else 1 := fun cs α => by
      have hev_b : MvPolynomial.eval (boolAssign F α) (MvPolynomial.bind₁ P (clausePoly F cs)) =
          MvPolynomial.eval (fun w => MvPolynomial.eval (boolAssign F α) (P w)) (clausePoly F cs) := by
        induction clausePoly F cs using MvPolynomial.induction_on with
        | C r => simp
        | add p q ihp ihq => simp [map_add, ihp, ihq]
        | mul_X p i ih => simp [map_mul, MvPolynomial.bind₁_X_right, ih]
      rw [hev_b]
      have hfn : (fun w => MvPolynomial.eval (boolAssign F α) (P w)) =
          boolAssign F (encodeCSPAssign (fun j => if α j then ⟨1, by decide⟩ else ⟨0, by decide⟩)) := by
        funext w
        rw [hP_eval w α]
        dsimp only [boolAssign, encodeCSPAssign]
        let j₁ := (decodeHomVar (by decide : 0 < 2) w).1
        have hj₁_all : ∀ hpos : 0 < 2, (decodeHomVar hpos w).1 = j₁ := fun _ => rfl
        have h01 : (decodeHomVar (by decide : 0 < 2) w).2.val = 0 ∨
            (decodeHomVar (by decide : 0 < 2) w).2.val = 1 := by
          have hlt := (decodeHomVar (by decide : 0 < 2) w).2.isLt; omega
        rcases h01 with h0 | h1
        · have hj0 : ∀ hpos : 0 < 2, (decodeHomVar hpos w).2 = ⟨0, by decide⟩ := fun _ => Fin.ext h0
          simp only [hj0, hj₁_all]; cases α j₁ <;> simp
        · have hj1 : ∀ hpos : 0 < 2, (decodeHomVar hpos w).2 = ⟨1, by decide⟩ := fun _ => Fin.ext h1
          simp only [hj1, hj₁_all]; cases α j₁ <;> simp
      rw [hfn, eval_clausePoly]
    dsimp only [cspToCNF, homCNF] at hc
    rcases List.mem_append.mp hc with hdom_uniq | hforb
    · rcases List.mem_append.mp hdom_uniq with hdom | huniq
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hdom
        refine pcDerives_mono ?_ (pcDerives_of_eval_bool_zero _ _ fun α => ?_)
        · have hlen : ((List.finRange 2).map fun v => (⟨homVar j v, true⟩ : Lit (n * 2))).length = 2 := by simp
          exact max_le (by omega) (by decide)
        · rw [hbind_eval_any _ α]
          have hfr2 : List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := by decide
          rw [hfr2]; simp [Clause.eval, Lit.eval, encodeCSPAssign, decodeHomVar_cspVar]
      · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp huniq
        obtain ⟨a₀, _, ha₀⟩ := List.mem_flatMap.mp hj
        obtain ⟨b₀, hb₀_f, rfl⟩ := List.mem_map.mp ha₀
        have hne : a₀ ≠ b₀ := of_decide_eq_true (List.mem_filter.mp hb₀_f).2
        refine pcDerives_mono ?_ (pcDerives_of_eval_bool_zero _ _ fun α => ?_)
        · have hlen : ([⟨homVar j a₀, false⟩, ⟨homVar j b₀, false⟩] : Clause (n * 2)).length = 2 := rfl
          exact max_le (by omega) (by decide)
        · rw [hbind_eval_any _ α]
          simp [Clause.eval, Lit.eval, encodeCSPAssign, decodeHomVar_cspVar]
          fin_cases a₀ <;> fin_cases b₀
          · exact absurd rfl hne
          · cases α j <;> simp
          · cases α j <;> simp
          · exact absurd rfl hne
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hforb
      dsimp only [cspToRelHom] at ht
      obtain ⟨con, hcon, ht_con⟩ := List.mem_flatMap.mp ht
      simp only [expanderMod2CSP, hn0, ↓reduceDIte] at hcon
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hcon
      obtain ⟨τ, hτ_f, rfl⟩ := List.mem_map.mp ht_con
      let S := rowSupport (explicitExpanderMat n) i
      let c' : Clause n := (List.finRange S.length).map fun k =>
        ⟨S[k.val], decide ((τ k).val = 0)⟩
      have hS8 : S.length ≤ 8 := by
        by_cases hn8 : 8 ≤ n
        · exact ABSRWGenerator.explicitExpanderMat_rowWeight_le_8 n hn8 i
        · have hle := List.length_filter_le (fun j => explicitExpanderMat n i j) (List.finRange n)
          have h1 : S.length ≤ n := by simpa [S, rowSupport] using hle
          omega
      have hc'_in : c' ∈ expanderMod2CNF n := by
        simp only [expanderMod2CNF, hn0, ↓reduceIte, f2LinearSystemCNF, List.mem_flatMap]
        refine ⟨i, List.mem_finRange i, ?_⟩
        -- Same `parityClausesAux` membership helper
        have hmem_aux : ∀ (vs : List (Fin n)) (signs : List Bool) (tgt : Bool),
            vs.length = signs.length →
            (signs.count false % 2 == if tgt then 1 else 0) = false →
            List.zipWith Lit.mk vs signs ∈ parityClausesAux vs tgt := by
          intro vs; induction vs with
          | nil =>
              intro signs tgt hl hp
              cases signs with
              | nil => cases tgt <;> simp [parityClausesAux] at hp ⊢
              | cons _ _ => simp at hl
          | cons v rest ih =>
              intro signs tgt hl hp
              cases signs with
              | nil => simp at hl
              | cons s ss =>
                  dsimp only [List.zipWith, parityClausesAux]
                  rw [List.mem_append, List.mem_map, List.mem_map]
                  cases s with
                  | false =>
                      left; refine ⟨_, ih ss (!tgt) (by simpa using hl) ?_, rfl⟩
                      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hp
                      cases tgt <;> simp at hp ⊢ <;> omega
                  | true =>
                      right; refine ⟨_, ih ss tgt (by simpa using hl) ?_, rfl⟩
                      simp only [List.count_cons, show (true == false) = false by decide,
                        Bool.false_eq_true, ↓reduceIte] at hp
                      exact hp
        have hlen_finRange : ∀ {β : Type} (m : Nat) (f : Fin m → β),
            ((List.finRange m).map f).length = m := fun m f =>
          (List.length_map f).trans (by simp [List.length_finRange])
        let signs : List Bool := (List.finRange S.length).map fun k => decide ((τ k).val = 0)
        have hsigns_len : signs.length = S.length := hlen_finRange S.length _
        have hzip_gen : ∀ (xs : List (Fin n)) (g : Fin xs.length → Bool),
            ((List.finRange xs.length).map fun k => (⟨xs[k.val], g k⟩ : Lit n)) =
              List.zipWith Lit.mk xs ((List.finRange xs.length).map g) := by
          intro xs g
          refine List.ext_getElem ?_ ?_
          · rw [List.length_zipWith]; simp [List.length_map, List.length_finRange]
          · intro k hk1 hk2; simp
        have hc'_zip : c' = List.zipWith Lit.mk S signs :=
          hzip_gen S (fun k => decide ((τ k).val = 0))
        rw [hc'_zip]
        refine hmem_aux S signs (expanderMod2RHS n i) hsigns_len.symm ?_
        have hτ_false : (linRel 2 S.length
            (if expanderMod2RHS n i then ⟨1, by decide⟩ else ⟨0, by decide⟩)).holds τ = false := by
          have hb := (List.mem_filter.mp hτ_f).2
          cases hr' : (linRel 2 S.length _).holds τ with | false => rfl | true => rw [hr'] at hb; cases hb
        have hcnt : signs.count false = finSumNat τ := by
          dsimp only [signs, finSumNat]
          have hgen : ∀ l : List (Fin S.length),
              (l.map fun k => decide ((τ k).val = 0)).count false = (l.map fun k => (τ k).val).sum := by
            intro l; induction l with
            | nil => rfl
            | cons x ks ih =>
                dsimp only [List.map]
                simp only [List.count_cons, List.sum_cons, ih]
                have hlt : (τ x).val < 2 := (τ x).isLt
                have h01 : (τ x).val = 0 ∨ (τ x).val = 1 := by omega
                rcases h01 with h0 | h1
                · have h0' : (τ x : Nat) = 0 := h0
                  simp [h0']
                · have h1' : (τ x : Nat) = 1 := h1
                  simp [h1']; omega
          exact hgen (List.finRange S.length)
        rw [hcnt]; dsimp only [linRel] at hτ_false; rw [decide_eq_false_iff_not] at hτ_false
        by_cases hbi : expanderMod2RHS n i = true
        · simp only [hbi, ↓reduceIte] at hτ_false ⊢
          rw [beq_eq_false_iff_ne]; exact hτ_false
        · have hbf : expanderMod2RHS n i = false := Bool.eq_false_iff.mpr hbi
          simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hτ_false ⊢
          rw [beq_eq_false_iff_ne]; exact hτ_false
      have hdiff0 : ∀ α : Fin n → Bool,
          MvPolynomial.eval (boolAssign F α)
            (MvPolynomial.bind₁ P (clausePoly F (((List.finRange S.length).map fun k => (S[k.val], τ k)).map
              fun p => ⟨homVar p.1 p.2, false⟩)) - clausePoly F c') = 0 := fun α => by
        rw [map_sub, hbind_eval_any _ α, eval_clausePoly]
        have hev_eq : Clause.eval ((((List.finRange S.length).map fun k => (S[k.val], τ k)).map
            fun p => (⟨homVar p.1 p.2, false⟩ : Lit (n * 2))))
              (encodeCSPAssign (fun j => if α j then ⟨1, by decide⟩ else ⟨0, by decide⟩)) =
            Clause.eval c' α := by
          dsimp only [Clause.eval, c']
          have hany : ∀ l : List (Fin S.length),
              (l.map fun k => (⟨homVar S[k.val] (τ k), false⟩ : Lit (n * 2))).any
                (fun l' => Lit.eval l' (encodeCSPAssign (fun j => if α j then ⟨1, by decide⟩ else ⟨0, by decide⟩))) =
              (l.map fun k => (⟨S[k.val], decide ((τ k).val = 0)⟩ : Lit n)).any (fun l' => Lit.eval l' α) := by
            intro l; induction l with
            | nil => rfl
            | cons x ks ih =>
                dsimp only [List.map, List.any_cons]
                have hlit : (⟨homVar S[x.val] (τ x), false⟩ : Lit (n * 2)).eval
                    (encodeCSPAssign (fun j => if α j then ⟨1, by decide⟩ else ⟨0, by decide⟩)) =
                    (⟨S[x.val], decide ((τ x).val = 0)⟩ : Lit n).eval α := by
                  let a₂ : Fin 2 := τ x
                  change (⟨homVar S[x.val] a₂, false⟩ : Lit (n * 2)).eval
                      (encodeCSPAssign (fun j => if α j then ⟨1, by decide⟩ else ⟨0, by decide⟩)) =
                      (⟨S[x.val], decide (a₂.val = 0)⟩ : Lit n).eval α
                  have h02 : 0 < 2 := by decide
                  simp only [Lit.eval, encodeCSPAssign,
                    show homVar S[x.val] a₂ = cspVar S[x.val] a₂ from rfl,
                    h02, ↓reduceDIte, decodeHomVar_cspVar]
                  have hlt : a₂.val < 2 := a₂.isLt
                  have h01 : a₂.val = 0 ∨ a₂.val = 1 := by omega
                  rcases h01 with h0 | h1
                  · have hx0 : a₂ = ⟨0, by decide⟩ := Fin.ext h0
                    rw [hx0]; cases hα : α S[x.val] <;> simp [hα]
                  · have hx1 : a₂ = ⟨1, by decide⟩ := Fin.ext h1
                    rw [hx1]; cases hα : α S[x.val] <;> simp [hα]
                rw [hlit, ih]
          have hmap_eq : (((List.finRange S.length).map fun k => (S[k.val], τ k)).map
              fun p => (⟨homVar p.1 p.2, false⟩ : Lit (n * 2))) =
              (List.finRange S.length).map fun k => (⟨homVar S[k.val] (τ k), false⟩ : Lit (n * 2)) :=
            List.map_map.trans (List.map_congr_left fun _ _ => rfl)
          rw [hmap_eq]; exact hany (List.finRange S.length)
        rw [hev_eq, sub_self]
      have hlen_finRange2 : ∀ {β : Type} (m : Nat) (f : Fin m → β),
          ((List.finRange m).map f).length = m := fun m f =>
        (List.length_map f).trans (by simp [List.length_finRange])
      have hdeg_diff : polyDeg (MvPolynomial.bind₁ P (clausePoly F (((List.finRange S.length).map fun k =>
          (S[k.val], τ k)).map fun p => ⟨homVar p.1 p.2, false⟩)) - clausePoly F c') ≤ 8 := by
        dsimp only [polyDeg]; rw [sub_eq_add_neg]
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
        · have hl : ((((List.finRange S.length).map fun k => (S[k.val], τ k)).map
              fun p => (⟨homVar p.1 p.2, false⟩ : Lit (n * 2)))).length = S.length := by
            rw [List.length_map]; exact hlen_finRange2 S.length _
          have hb1 : polyDeg (MvPolynomial.bind₁ P (clausePoly F (((List.finRange S.length).map
              fun k => (S[k.val], τ k)).map fun p => ⟨homVar p.1 p.2, false⟩))) ≤ S.length := by
            have h1 := polyDeg_bind₁_le P (clausePoly F (((List.finRange S.length).map
              fun k => (S[k.val], τ k)).map fun p => ⟨homVar p.1 p.2, false⟩))
            have h2 := polyDeg_clausePoly_le F (((List.finRange S.length).map
              fun k => (S[k.val], τ k)).map fun p => ⟨homVar p.1 p.2, false⟩)
            have h3 : (Finset.univ.sup fun u : Fin (n * 2) => polyDeg (P u)) ≤ 1 :=
              Finset.sup_le fun u _ => hP1 u
            have h12 := Nat.le_trans h1 (Nat.mul_le_mul_left _ h3)
            rw [Nat.mul_one] at h12
            exact Nat.le_trans h12 (Nat.le_trans h2 (by omega))
          dsimp only [polyDeg] at hb1; omega
        · have hc'd : polyDeg (clausePoly F c') ≤ S.length := by
            have hlen : c'.length = S.length := hlen_finRange2 S.length _
            exact Nat.le_trans (polyDeg_clausePoly_le F c') (by omega)
          rw [← polyDeg_neg] at hc'd; dsimp only [polyDeg] at hc'd; omega
      have hder_diff := pcDerives_mono (max_le hdeg_diff (by decide))
        (pcDerives_of_eval_bool_zero ((expanderMod2CNF n).map (clausePoly F)) _ hdiff0)
      have hder_c' : PCDerivesAtDeg F ((expanderMod2CNF n).map (clausePoly F)) 8 (clausePoly F c') := by
        have hc'_len : c'.length = S.length := hlen_finRange2 S.length _
        exact pcDerives_axiom_mem (List.mem_map.mpr ⟨c', hc'_in, rfl⟩)
          (Nat.le_trans (polyDeg_clausePoly_le F c') (by omega))
      have hadd := pcDerives_add hder_diff hder_c'
      rwa [sub_add_cancel] at hadd
  have hpc : ∀ π : PCProof F ((cspToCNF (expanderMod2CSP n)).map (clausePoly F)),
      (n / 604) / 3 - 2 ≤ π.deg := by
    intro π
    obtain ⟨π', hdeg'⟩ := pc_subst_deg_le P hP1 hax hbool π
    have hlb := (expanderMod2CNF_pcr_lower_bound h2 hn).1 π'
    have hmax : max (max 8 2) (1 * π.deg + 1) = max 8 (π.deg + 1) := by omega
    rw [hmax] at hdeg'
    have h17 : 17 ≤ (n / 604) / 3 := by omega
    omega
  refine ⟨hpc, fun π => ?_⟩
  obtain ⟨π', hdeg_le, _⟩ := pcr_to_pc (fun _ : Fin (n * 2) => (0 : Fin 1)) π
  exact Nat.le_trans (hpc π') hdeg_le

/-- `PC_F` & `PCR_F` linear degree lower bound on `cspToCNF (expanderMod3CSP n)` for any field `F`
with `(3 : F) ≠ 0` and `n ≥ 32616`. -/
theorem expanderMod3CSP_pc_pcr_deg_lb {F : Type} [Field F] (h3 : (3 : F) ≠ 0)
    {n : Nat} (hn : 32616 ≤ n) :
    (∀ π : PCProof F ((cspToCNF (expanderMod3CSP n)).map (clausePoly F)),
      (n / 604) / 3 - 2 ≤ π.deg) ∧
    (∀ π : PCRProof F (cspToCNF (expanderMod3CSP n)),
      (n / 604) / 3 - 2 ≤ π.deg) := by
  have hn0 : n ≠ 0 := by omega
  let ax3 := (expanderMod3CNF n).map (clausePoly F)
  let P : Fin (n * 3) → MvPolynomial (Fin (2 * n)) F := fun w =>
    let jv := decodeHomVar (by decide : 0 < 3) w
    match jv.2.val with
    | 0 => 1 - MvPolynomial.X (mod3VarU jv.1) - MvPolynomial.X (mod3VarV jv.1)
    | 1 => MvPolynomial.X (mod3VarU jv.1)
    | _ => MvPolynomial.X (mod3VarV jv.1)
  have hP1 : ∀ w, polyDeg (P w) ≤ 1 := fun w => by
    dsimp only [P]
    set jv := decodeHomVar (by decide : 0 < 3) w
    cases jv.2.val with
    | zero =>
        dsimp only [polyDeg]
        rw [sub_eq_add_neg, sub_eq_add_neg]
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
        · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) ?_)
          have h := polyDeg_X_le (R := F) (mod3VarU jv.1)
          rw [← polyDeg_neg] at h; exact h
        · have h := polyDeg_X_le (R := F) (mod3VarV jv.1)
          rw [← polyDeg_neg] at h; exact h
    | succ k => cases k <;> exact polyDeg_X_le _
  have hexcl_in : ∀ j : Fin n,
      (MvPolynomial.X (mod3VarU j) * MvPolynomial.X (mod3VarV j) : MvPolynomial (Fin (2 * n)) F) ∈ ax3 := by
    intro j
    have hcl : mod3ExclClause j ∈ expanderMod3CNF n := by
      simp only [expanderMod3CNF, hn0, ↓reduceIte, mod3LinearSystemCNF]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
    have hcp : clausePoly F (mod3ExclClause j) =
        MvPolynomial.X (mod3VarU j) * MvPolynomial.X (mod3VarV j) := by
      simp [mod3ExclClause, clausePoly, litPoly]
    rw [← hcp]; exact List.mem_map.mpr ⟨_, hcl, rfl⟩
  have hbool : ∀ w, PCDerivesAtDeg F ax3 2 (P w ^ 2 - P w) := fun w => by
    dsimp only [P]
    set jv := decodeHomVar (by decide : 0 < 3) w
    cases hv2 : jv.2.val with
    | zero =>
        simp only [hv2]
        let u : MvPolynomial (Fin (2 * n)) F := MvPolynomial.X (mod3VarU jv.1)
        let v : MvPolynomial (Fin (2 * n)) F := MvPolynomial.X (mod3VarV jv.1)
        have hid : (1 - u - v) ^ 2 - (1 - u - v) = (u ^ 2 - u) + (v ^ 2 - v) + (2 : F) • (u * v) := by
          rw [Algebra.smul_def, map_ofNat]; ring
        rw [hid]
        have huv_deg : polyDeg (u * v) ≤ 2 := by
          have h1 := MvPolynomial.totalDegree_mul u v
          have hu : u.totalDegree ≤ 1 := polyDeg_X_le (R := F) (mod3VarU jv.1)
          have hv : v.totalDegree ≤ 1 := polyDeg_X_le (R := F) (mod3VarV jv.1)
          dsimp only [polyDeg]; omega
        exact pcDerives_add
          (pcDerives_add (pcDerives_bool ax3 (mod3VarU jv.1) (le_refl 2))
            (pcDerives_bool ax3 (mod3VarV jv.1) (le_refl 2)))
          (pcDerives_smul (2 : F) (pcDerives_axiom_mem (hexcl_in jv.1) huv_deg))
    | succ k =>
        cases k
        · exact pcDerives_bool ax3 (mod3VarU jv.1) (le_refl 2)
        · exact pcDerives_bool ax3 (mod3VarV jv.1) (le_refl 2)
  have hax : ∀ f ∈ (cspToCNF (expanderMod3CSP n)).map (clausePoly F),
      PCDerivesAtDeg F ax3 16 (MvPolynomial.bind₁ P f) := by
    intro f hf
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
    have hP_var : ∀ (j : Fin n) (a : Fin 3),
        P (cspVar j a) = match a.val with
          | 0 => 1 - MvPolynomial.X (mod3VarU j) - MvPolynomial.X (mod3VarV j)
          | 1 => MvPolynomial.X (mod3VarU j)
          | _ => MvPolynomial.X (mod3VarV j) := fun j a => by
      dsimp only [P]; rw [decodeHomVar_cspVar]
    dsimp only [cspToCNF, homCNF] at hc
    rcases List.mem_append.mp hc with hdom_uniq | hforb
    · rcases List.mem_append.mp hdom_uniq with hdom | huniq
      · -- Domain clause: `(u + v)(1 - u)(1 - v) = -(u² - u) - (v² - v) + (u + v - 2)(uv)` (deg ≤ 3 ≤ 16)
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hdom
        let u : MvPolynomial (Fin (2 * n)) F := MvPolynomial.X (mod3VarU j)
        let v : MvPolynomial (Fin (2 * n)) F := MvPolynomial.X (mod3VarV j)
        have hP0 : P (cspVar j ⟨0, by decide⟩) = 1 - u - v := by
          rw [hP_var j ⟨0, by decide⟩]; rfl
        have hP1v : P (cspVar j ⟨1, by decide⟩) = u := by
          rw [hP_var j ⟨1, by decide⟩]; rfl
        have hP2v : P (cspVar j ⟨2, by decide⟩) = v := by
          rw [hP_var j ⟨2, by decide⟩]; rfl
        have hfr3 : List.finRange 3 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by decide
        have heq : MvPolynomial.bind₁ P (clausePoly F ((List.finRange 3).map fun a =>
            (⟨homVar j a, true⟩ : Lit (n * 3)))) =
            ((-1 : F) • (u ^ 2 - u) + (-1 : F) • (v ^ 2 - v)) + (u + v - 2) * (u * v) := by
          have h1m : ∀ a : Fin 3, MvPolynomial.bind₁ P (litPoly F ⟨homVar j a, true⟩) =
              1 - P (cspVar j a) := fun a => by
            simp only [litPoly, ↓reduceIte, map_sub, map_one, MvPolynomial.bind₁_X_right]
          have hid_uv : (1 - (1 - u - v)) * ((1 - u) * (1 - v)) =
              ((-1 : F) • (u ^ 2 - u) + (-1 : F) • (v ^ 2 - v)) + (u + v - 2) * (u * v) := by
            simp only [neg_smul, one_smul]; ring
          rw [hfr3, List.map_cons, List.map_cons, List.map_cons, List.map_nil]
          dsimp only [clausePoly]
          rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil,
            List.prod_cons, List.prod_cons, List.prod_cons, List.prod_nil, mul_one,
            map_mul, map_mul, h1m, h1m, h1m, hP0, hP1v, hP2v]
          exact hid_uv
        rw [heq]
        have huv_deg : polyDeg (u * v) ≤ 2 := by
          have h1 := MvPolynomial.totalDegree_mul u v
          have hu : u.totalDegree ≤ 1 := polyDeg_X_le (R := F) (mod3VarU j)
          have hv : v.totalDegree ≤ 1 := polyDeg_X_le (R := F) (mod3VarV j)
          dsimp only [polyDeg]; omega
        have hlin_deg : polyDeg (u + v - 2) ≤ 1 := by
          dsimp only [polyDeg]; rw [sub_eq_add_neg]
          refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
          · exact le_trans (MvPolynomial.totalDegree_add _ _)
              (max_le (polyDeg_X_le _) (polyDeg_X_le _))
          · rw [show -(2 : MvPolynomial (Fin (2 * n)) F) = MvPolynomial.C (-2) from by
                rw [map_neg, map_ofNat],
              MvPolynomial.totalDegree_C]
            exact Nat.zero_le 1
        refine pcDerives_add
          (pcDerives_lincomb (-1 : F) (-1 : F)
            (pcDerives_bool ax3 (mod3VarU j) (by decide))
            (pcDerives_bool ax3 (mod3VarV j) (by decide)))
          (pcDerives_mul_poly (u + v - 2) (by decide : 2 ≤ 16) (by omega)
            (pcDerives_axiom_mem (hexcl_in j) huv_deg))
      · -- Uniqueness clause `[¬x_{j, a₀}, ¬x_{j, b₀}]` (`a₀ ≠ b₀` in `Fin 3`): `P_{a₀} * P_{b₀}`!
        obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp huniq
        obtain ⟨a₀, _, ha₀⟩ := List.mem_flatMap.mp hj
        obtain ⟨b₀, hb₀_f, rfl⟩ := List.mem_map.mp ha₀
        have hne : a₀ ≠ b₀ := of_decide_eq_true (List.mem_filter.mp hb₀_f).2
        let u : MvPolynomial (Fin (2 * n)) F := MvPolynomial.X (mod3VarU j)
        let v : MvPolynomial (Fin (2 * n)) F := MvPolynomial.X (mod3VarV j)
        have huv_deg : polyDeg (u * v) ≤ 2 := by
          have h1 := MvPolynomial.totalDegree_mul u v
          have hu : u.totalDegree ≤ 1 := polyDeg_X_le (R := F) (mod3VarU j)
          have hv : v.totalDegree ≤ 1 := polyDeg_X_le (R := F) (mod3VarV j)
          dsimp only [polyDeg]; omega
        have hP0 : P (cspVar j ⟨0, by decide⟩) = 1 - u - v := by
          rw [hP_var j ⟨0, by decide⟩]; rfl
        have hP1v : P (cspVar j ⟨1, by decide⟩) = u := by
          rw [hP_var j ⟨1, by decide⟩]; rfl
        have hP2v : P (cspVar j ⟨2, by decide⟩) = v := by
          rw [hP_var j ⟨2, by decide⟩]; rfl
        have hprod : MvPolynomial.bind₁ P (clausePoly F [⟨homVar j a₀, false⟩, ⟨homVar j b₀, false⟩]) =
            P (cspVar j a₀) * P (cspVar j b₀) := by
          simp [clausePoly, litPoly, cspVar]
        rw [hprod]
        have hid_u : (1 - u - v) * u = (-1 : F) • (u ^ 2 - u) + (-1 : F) • (u * v) := by
          simp only [neg_smul, one_smul]; ring
        have hid_v : (1 - u - v) * v = (-1 : F) • (v ^ 2 - v) + (-1 : F) • (u * v) := by
          simp only [neg_smul, one_smul]; ring
        have h01 : PCDerivesAtDeg F ax3 16 (P (cspVar j ⟨0, by decide⟩) * P (cspVar j ⟨1, by decide⟩)) := by
          rw [hP0, hP1v, hid_u]
          exact pcDerives_lincomb (-1 : F) (-1 : F)
            (pcDerives_bool ax3 (mod3VarU j) (by decide : 2 ≤ 16))
            (pcDerives_axiom_mem (hexcl_in j) (le_trans huv_deg (by decide : 2 ≤ 16)))
        have h02 : PCDerivesAtDeg F ax3 16 (P (cspVar j ⟨0, by decide⟩) * P (cspVar j ⟨2, by decide⟩)) := by
          rw [hP0, hP2v, hid_v]
          exact pcDerives_lincomb (-1 : F) (-1 : F)
            (pcDerives_bool ax3 (mod3VarV j) (by decide : 2 ≤ 16))
            (pcDerives_axiom_mem (hexcl_in j) (le_trans huv_deg (by decide : 2 ≤ 16)))
        have h12 : PCDerivesAtDeg F ax3 16 (P (cspVar j ⟨1, by decide⟩) * P (cspVar j ⟨2, by decide⟩)) := by
          rw [hP1v, hP2v]
          exact pcDerives_axiom_mem (hexcl_in j) (le_trans huv_deg (by decide : 2 ≤ 16))
        fin_cases a₀ <;> fin_cases b₀ <;> dsimp only
        · exact absurd rfl hne
        · exact h01
        · exact h02
        · rw [mul_comm (P _) (P _)]; exact h01
        · exact absurd rfl hne
        · exact h12
        · rw [mul_comm (P _) (P _)]; exact h02
        · rw [mul_comm (P _) (P _)]; exact h12
        · exact absurd rfl hne
    · -- Forbidden-tuple clause of row `i`: matches `forbidMod3TupleClause S τ_list` modulo `{u_j v_j}`!
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hforb
      dsimp only [cspToRelHom] at ht
      obtain ⟨con, hcon, ht_con⟩ := List.mem_flatMap.mp ht
      simp only [expanderMod3CSP, hn0, ↓reduceDIte] at hcon
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hcon
      obtain ⟨τ, hτ_f, rfl⟩ := List.mem_map.mp ht_con
      let S := rowSupport (explicitExpanderMat n) i
      have hS8 : S.length ≤ 8 := by
        by_cases hn8 : 8 ≤ n
        · exact ABSRWGenerator.explicitExpanderMat_rowWeight_le_8 n hn8 i
        · have hle := List.length_filter_le (fun j => explicitExpanderMat n i j) (List.finRange n)
          have h1 : S.length ≤ n := by simpa [S, rowSupport] using hle
          omega
      let τ' : Fin S.length → Fin 3 := τ
      let τL : List (ZMod 3) := (List.finRange S.length).map fun k => ((τ' k).val : ZMod 3)
      let c' : Clause (2 * n) := forbidMod3TupleClause S τL
      have hc'_in : c' ∈ expanderMod3CNF n := by
        simp only [expanderMod3CNF, hn0, ↓reduceIte, mod3LinearSystemCNF]
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩)
        refine List.mem_map.mpr ⟨τL, List.mem_filter.mpr ⟨(mem_allZMod3Tuples_iff τL).mpr (by
            dsimp only [τL]; rw [List.length_map, List.length_finRange]), ?_⟩, rfl⟩
        have hτ_false : (linRel 3 S.length ⟨(expanderMod3RHS n i).val, ZMod.val_lt _⟩).holds τ' = false := by
          have hb := (List.mem_filter.mp hτ_f).2
          exact Bool.eq_false_iff.mpr fun h => by
            have ht' : (linRel 3 S.length ⟨(expanderMod3RHS n i).val, ZMod.val_lt _⟩).holds τ = true := h
            rw [ht'] at hb; cases hb
        dsimp only [linRel] at hτ_false
        rw [decide_eq_false_iff_not] at hτ_false
        refine decide_eq_true fun heq => hτ_false ?_
        have hsum_eq : τL.sum = (finSumNat τ' : ZMod 3) := by
          dsimp only [τL, finSumNat]
          have hgen : ∀ l : List (Fin S.length),
              (l.map fun k => ((τ' k).val : ZMod 3)).sum = ((l.map fun k => (τ' k).val).sum : ZMod 3) := by
            intro l; induction l with
            | nil => simp
            | cons k ks ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add, ih]
          exact hgen (List.finRange S.length)
        rw [hsum_eq] at heq
        have hval := congrArg ZMod.val heq
        rwa [ZMod.val_natCast] at hval
      -- Telescope `bind₁ P (clausePoly F cl) - clausePoly F c'` directly by induction on `(S, τL)`!
      have htel_step : ∀ (js : List (Fin n)) (ts : List (Fin 3)),
          js.length = ts.length →
          let pA := (List.zipWith (fun j a => P (cspVar j a)) js ts).prod
          let pB := clausePoly F (forbidMod3TupleClause js (ts.map fun a => (a.val : ZMod 3)))
          polyDeg pA ≤ js.length ∧
          polyDeg pB ≤ 2 * js.length ∧
          PCDerivesAtDeg F ax3 (max 2 (2 * js.length)) (pA - pB) := by
        intro js
        induction js with
        | nil =>
            intro ts hlen
            cases ts with
            | nil =>
                refine ⟨by simp [polyDeg], by simp [forbidMod3TupleClause, clausePoly, polyDeg], ?_⟩
                simp [forbidMod3TupleClause, clausePoly, pcDerives_zero]
            | cons _ _ => simp at hlen
        | cons j rest ih =>
            intro ts hlen
            cases ts with
            | nil => simp at hlen
            | cons a as =>
                obtain ⟨hdA, hdB, hder_tl⟩ := ih as (by simpa using hlen)
                have hA1 : polyDeg (P (cspVar j a)) ≤ 1 := hP1 (cspVar j a)
                have hB_eq : clausePoly F (forbidMod3TupleClause (j :: rest)
                    ((a :: as).map fun x => (x.val : ZMod 3))) =
                    clausePoly F (forbidMod3StateLits j (a.val : ZMod 3)) *
                    clausePoly F (forbidMod3TupleClause rest (as.map fun x => (x.val : ZMod 3))) := by
                  simp [forbidMod3TupleClause, clausePoly, List.map_append, List.prod_append]
                have hB1 : polyDeg (clausePoly F (forbidMod3StateLits j (a.val : ZMod 3))) ≤ 2 := by
                  refine le_trans (polyDeg_clausePoly_le F _) ?_
                  dsimp only [forbidMod3StateLits]; split_ifs <;> simp
                have hA_deg : polyDeg ((List.zipWith (fun j a => P (cspVar j a)) (j :: rest) (a :: as)).prod) ≤
                    (j :: rest).length := by
                  simp only [List.zipWith_cons_cons, List.prod_cons, List.length_cons]
                  have hm := MvPolynomial.totalDegree_mul (P (cspVar j a))
                    (List.zipWith (fun j a => P (cspVar j a)) rest as).prod
                  dsimp only [polyDeg] at hA1 hdA ⊢; omega
                have hB_deg : polyDeg (clausePoly F (forbidMod3TupleClause (j :: rest)
                    ((a :: as).map fun x => (x.val : ZMod 3)))) ≤ 2 * (j :: rest).length := by
                  rw [hB_eq, List.length_cons]
                  have hm := MvPolynomial.totalDegree_mul
                    (clausePoly F (forbidMod3StateLits j (a.val : ZMod 3)))
                    (clausePoly F (forbidMod3TupleClause rest (as.map fun x => (x.val : ZMod 3))))
                  dsimp only [polyDeg] at hB1 hdB ⊢; omega
                refine ⟨hA_deg, hB_deg, ?_⟩
                let Dcur := max 2 (2 * (j :: rest).length)
                have hdiff_hd : PCDerivesAtDeg F ax3 2
                    (P (cspVar j a) - clausePoly F (forbidMod3StateLits j (a.val : ZMod 3))) ∧
                    polyDeg (P (cspVar j a) - clausePoly F (forbidMod3StateLits j (a.val : ZMod 3))) ≤ 2 := by
                  have hP0j : P (cspVar j ⟨0, by decide⟩) =
                      1 - MvPolynomial.X (mod3VarU j) - MvPolynomial.X (mod3VarV j) := by
                    rw [hP_var j ⟨0, by decide⟩]; rfl
                  have hP1j : P (cspVar j ⟨1, by decide⟩) = MvPolynomial.X (mod3VarU j) := by
                    rw [hP_var j ⟨1, by decide⟩]; rfl
                  have hP2j : P (cspVar j ⟨2, by decide⟩) = MvPolynomial.X (mod3VarV j) := by
                    rw [hP_var j ⟨2, by decide⟩]; rfl
                  fin_cases a
                  · have hst : clausePoly F (forbidMod3StateLits j ((0 : Nat) : ZMod 3)) =
                        (1 - MvPolynomial.X (mod3VarU j)) * (1 - MvPolynomial.X (mod3VarV j)) := by
                      simp [forbidMod3StateLits, clausePoly, litPoly]
                    rw [hP0j, hst]
                    have hid : ((1 - MvPolynomial.X (mod3VarU j) - MvPolynomial.X (mod3VarV j)) -
                        (1 - MvPolynomial.X (mod3VarU j)) * (1 - MvPolynomial.X (mod3VarV j)) :
                          MvPolynomial (Fin (2 * n)) F) =
                        (-1 : F) • (MvPolynomial.X (mod3VarU j) * MvPolynomial.X (mod3VarV j)) := by
                      simp only [neg_smul, one_smul]; ring
                    have huv_d : polyDeg (MvPolynomial.X (mod3VarU j) * MvPolynomial.X (mod3VarV j) :
                        MvPolynomial (Fin (2 * n)) F) ≤ 2 := by
                      have hm := MvPolynomial.totalDegree_mul
                        (MvPolynomial.X (mod3VarU j) : MvPolynomial (Fin (2 * n)) F)
                        (MvPolynomial.X (mod3VarV j))
                      have hu : (MvPolynomial.X (mod3VarU j) : MvPolynomial (Fin (2 * n)) F).totalDegree ≤ 1 :=
                        polyDeg_X_le (R := F) (mod3VarU j)
                      have hv : (MvPolynomial.X (mod3VarV j) : MvPolynomial (Fin (2 * n)) F).totalDegree ≤ 1 :=
                        polyDeg_X_le (R := F) (mod3VarV j)
                      dsimp only [polyDeg]; omega
                    rw [hid]
                    exact ⟨pcDerives_smul (-1 : F) (pcDerives_axiom_mem (hexcl_in j) huv_d),
                      le_trans (MvPolynomial.totalDegree_smul_le _ _) huv_d⟩
                  · have hst : clausePoly F (forbidMod3StateLits j ((1 : Nat) : ZMod 3)) =
                        MvPolynomial.X (mod3VarU j) := by
                      have h10 : (1 : ZMod 3) ≠ 0 := by decide
                      simp [forbidMod3StateLits, h10, clausePoly, litPoly]
                    rw [hP1j, hst, sub_self]
                    exact ⟨pcDerives_zero ax3 2, by simp [polyDeg]⟩
                  · have hst : clausePoly F (forbidMod3StateLits j ((2 : Nat) : ZMod 3)) =
                        MvPolynomial.X (mod3VarV j) := by
                      have h20 : (2 : ZMod 3) ≠ 0 := by decide
                      have h21 : (2 : ZMod 3) ≠ 1 := by decide
                      simp [forbidMod3StateLits, h20, h21, clausePoly, litPoly]
                    rw [hP2j, hst, sub_self]
                    exact ⟨pcDerives_zero ax3 2, by simp [polyDeg]⟩
                -- `pA_hd * pA_tl - pB_hd * pB_tl = pB_tl * (pA_hd - pB_hd) + pA_hd * (pA_tl - pB_tl)`!
                simp only [List.zipWith_cons_cons, List.prod_cons]
                rw [hB_eq]
                set pA_tl := (List.zipWith (fun j a => P (cspVar j a)) rest as).prod
                set pB_tl := clausePoly F (forbidMod3TupleClause rest (as.map fun x => (x.val : ZMod 3)))
                have hsplit : P (cspVar j a) * pA_tl -
                    clausePoly F (forbidMod3StateLits j (a.val : ZMod 3)) * pB_tl =
                    pB_tl * (P (cspVar j a) - clausePoly F (forbidMod3StateLits j (a.val : ZMod 3))) +
                    P (cspVar j a) * (pA_tl - pB_tl) := by ring
                rw [hsplit]
                have hD1 : max 2 (2 * rest.length) ≤ Dcur := by dsimp only [Dcur]; simp only [List.length_cons]; omega
                have htl_diff_deg : polyDeg (pA_tl - pB_tl) ≤ 2 * rest.length := by
                  dsimp only [polyDeg]; rw [sub_eq_add_neg]
                  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
                  · dsimp only [polyDeg] at hdA; omega
                  · rw [← polyDeg_neg] at hdB; dsimp only [polyDeg] at hdB; omega
                refine pcDerives_add ?_ ?_
                · refine pcDerives_mul_poly pB_tl (le_max_left 2 _) ?_ hdiff_hd.1
                  have h2 := hdiff_hd.2
                  rw [List.length_cons]; omega
                · refine pcDerives_mul_poly (P (cspVar j a)) hD1 ?_ hder_tl
                  rw [List.length_cons]; omega
      let ts : List (Fin 3) := (List.finRange S.length).map τ'
      have hts_len : S.length = ts.length := by
        dsimp only [ts]; rw [List.length_map, List.length_finRange]
      obtain ⟨_, hdB, hder_sub⟩ := htel_step S ts hts_len
      have hbind_eq : MvPolynomial.bind₁ P (clausePoly F (((List.finRange S.length).map fun k => (S[k.val], τ' k)).map
          fun p => (⟨homVar p.1 p.2, false⟩ : Lit (n * 3)))) =
          (List.zipWith (fun j a => P (cspVar j a)) S ts).prod := by
        have hlist : (((List.finRange S.length).map fun k => (S[k.val], τ' k)).map
            fun p => (⟨homVar p.1 p.2, false⟩ : Lit (n * 3))).map (fun l => MvPolynomial.bind₁ P (litPoly F l)) =
            List.zipWith (fun j a => P (cspVar j a)) S ts := by
          refine List.ext_getElem ?_ ?_
          · dsimp only [ts]; rw [List.length_map, List.length_map, List.length_map, List.length_finRange,
              List.length_zipWith, List.length_map, List.length_finRange, min_self]
          · intro k hk1 hk2
            simp [ts, litPoly, cspVar]
        dsimp only [clausePoly]
        rw [map_list_prod, List.map_map, ← hlist]; rfl
      have hts_map : ts.map (fun a => (a.val : ZMod 3)) = τL := by
        dsimp only [ts, τL]; rw [List.map_map]; rfl
      rw [hts_map] at hdB hder_sub
      have hder_c' : PCDerivesAtDeg F ax3 16 (clausePoly F c') :=
        pcDerives_axiom_mem (List.mem_map.mpr ⟨c', hc'_in, rfl⟩) (by dsimp only [c']; omega)
      have hder_sub16 : PCDerivesAtDeg F ax3 16
          ((List.zipWith (fun j a => P (cspVar j a)) S ts).prod - clausePoly F c') :=
        pcDerives_mono (by omega : max 2 (2 * S.length) ≤ 16) hder_sub
      have hadd := pcDerives_add hder_sub16 hder_c'
      rw [sub_add_cancel] at hadd
      exact (by
        have htarget : MvPolynomial.bind₁ P (clausePoly F (((List.finRange S.length).map
            fun k => (S[k.val], τ k)).map fun p => (⟨homVar p.1 p.2, false⟩ : Lit (n * 3)))) =
            (List.zipWith (fun j a => P (cspVar j a)) S ts).prod := hbind_eq
        rw [← htarget] at hadd
        exact hadd)
  have hpc : ∀ π : PCProof F ((cspToCNF (expanderMod3CSP n)).map (clausePoly F)),
      (n / 604) / 3 - 2 ≤ π.deg := by
    intro π
    obtain ⟨π', hdeg'⟩ := pc_subst_deg_le P hP1 hax hbool π
    have hlb := (expanderMod3CNF_pcr_lower_bound h3 (by omega : 30804 ≤ n)).1 π'
    have hmax : max (max 16 2) (1 * π.deg + 1) = max 16 (π.deg + 1) := by omega
    rw [hmax] at hdeg'
    have h18 : 18 ≤ (n / 604) / 3 := by omega
    have h19 : (n / 604) / 3 - 1 ≤ max 16 (π.deg + 1) := le_trans hlb hdeg'
    omega
  refine ⟨hpc, fun π => ?_⟩
  obtain ⟨π', hdeg_le, _⟩ := pcr_to_pc (fun _ : Fin (n * 3) => (0 : Fin 1)) π
  exact Nat.le_trans (hpc π') hdeg_le

private theorem cnfMaxLen_cspToCNF_le {d n : Nat} {Γ : RelTemplate d} (I : CSPInstance Γ n) :
    cnfMaxLen (cspToCNF I) ≤ max d (max 2 Γ.maxArity) := by
  have hcl := cspToCNF_clause_len_le I
  -- `cnfMaxLen` is `foldl (fun acc c => max acc c.length) 0`
  have hgen : ∀ (cs : CNF (n * d)) (init : Nat),
      init ≤ max d (max 2 Γ.maxArity) →
      (∀ c ∈ cs, c.length ≤ max d (max 2 Γ.maxArity)) →
      cs.foldl (fun acc c => max acc c.length) init ≤ max d (max 2 Γ.maxArity) := by
    intro cs; induction cs with
    | nil => intro init hi _; exact hi
    | cons c rest ih =>
        intro init hi hc
        exact ih (max init c.length) (max_le hi (hc c List.mem_cons_self))
          fun c' hc' => hc c' (List.mem_cons_of_mem c hc')
  dsimp only [cnfMaxLen]
  exact hgen (cspToCNF I) 0 (Nat.zero_le _) hcl

private theorem linTemplate_maxArity_le (p k : Nat) : (linTemplate p k).maxArity ≤ k := by
  have hgen : ∀ (l : List (RelSymbol p)), (∀ R ∈ l, R.arity ≤ k) →
      l.foldl (fun acc R => max acc R.arity) 0 ≤ k := by
    intro l; suffices ∀ acc, acc ≤ k → (∀ R ∈ l, R.arity ≤ k) →
        l.foldl (fun a R => max a R.arity) acc ≤ k from this 0 (Nat.zero_le _)
    induction l with
    | nil => intro acc ha _; exact ha
    | cons R rest ih =>
        intro acc ha hR
        exact ih (max acc R.arity) (Nat.max_le.mpr ⟨ha, hR R List.mem_cons_self⟩)
          (fun S hS => hR S (List.mem_cons_of_mem R hS))
  refine hgen _ fun R hR => ?_
  dsimp only [linTemplate] at hR
  obtain ⟨r, hr, hR'⟩ := List.mem_flatMap.mp hR
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hR'
  exact Nat.lt_succ_iff.mp (List.mem_range.mp hr)

private theorem cnfSize_cspToCNF_expanderMod2_le (n : Nat) :
    cnfSize (cspToCNF (expanderMod2CSP n)) ≤ 6000 * (n + 2) := by
  have hma : (linTemplate 2 8).maxArity ≤ 8 := linTemplate_maxArity_le 2 8
  have hlen := cspToCNF_length_le (by decide) (expanderMod2CSP n)
  have hcon_len : (expanderMod2CSP n).constraints.length ≤ 2 * n + 1 := by
    dsimp only [expanderMod2CSP]; split_ifs <;> simp
  have hcl_le : ∀ c ∈ cspToCNF (expanderMod2CSP n), c.length + 1 ≤ 9 := fun c hc => by
    have h1 := cspToCNF_clause_len_le (expanderMod2CSP n) c hc
    have h2 : max 2 (max 2 (linTemplate 2 8).maxArity) ≤ 8 :=
      Nat.max_le.mpr ⟨by decide, Nat.max_le.mpr ⟨by decide, hma⟩⟩
    omega
  have h28 : 2 ^ (linTemplate 2 8).maxArity ≤ 256 :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) hma) (by decide)
  have hcs := cnfSize_le 9 (cspToCNF (expanderMod2CSP n)) hcl_le
  have hcnt : (cspToCNF (expanderMod2CSP n)).length ≤ 517 * n + 256 := by
    have hmul : (expanderMod2CSP n).constraints.length * 2 ^ (linTemplate 2 8).maxArity ≤
        (2 * n + 1) * 256 := Nat.mul_le_mul hcon_len h28
    omega
  calc cnfSize (cspToCNF (expanderMod2CSP n))
      ≤ (cspToCNF (expanderMod2CSP n)).length * 9 := hcs
    _ ≤ (517 * n + 256) * 9 := Nat.mul_le_mul_right 9 hcnt
    _ ≤ 6000 * (n + 2) := by omega

private theorem cnfSize_cspToCNF_expanderMod3_le (n : Nat) :
    cnfSize (cspToCNF (expanderMod3CSP n)) ≤ 120000 * (n + 2) := by
  have hma : (linTemplate 3 8).maxArity ≤ 8 := linTemplate_maxArity_le 3 8
  have hlen := cspToCNF_length_le (by decide) (expanderMod3CSP n)
  have hcon_len : (expanderMod3CSP n).constraints.length ≤ 2 * n + 1 := by
    dsimp only [expanderMod3CSP]; split_ifs <;> simp
  have hcl_le : ∀ c ∈ cspToCNF (expanderMod3CSP n), c.length + 1 ≤ 9 := fun c hc => by
    have h1 := cspToCNF_clause_len_le (expanderMod3CSP n) c hc
    have h2 : max 3 (max 2 (linTemplate 3 8).maxArity) ≤ 8 :=
      Nat.max_le.mpr ⟨by decide, Nat.max_le.mpr ⟨by decide, hma⟩⟩
    omega
  have h38 : 3 ^ (linTemplate 3 8).maxArity ≤ 6561 :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) hma) (by decide)
  have hcs := cnfSize_le 9 (cspToCNF (expanderMod3CSP n)) hcl_le
  have hcnt : (cspToCNF (expanderMod3CSP n)).length ≤ 13132 * n + 6561 := by
    have hmul : (expanderMod3CSP n).constraints.length * 3 ^ (linTemplate 3 8).maxArity ≤
        (2 * n + 1) * 6561 := Nat.mul_le_mul hcon_len h38
    omega
  calc cnfSize (cspToCNF (expanderMod3CSP n))
      ≤ (cspToCNF (expanderMod3CSP n)).length * 9 := hcs
    _ ≤ (13132 * n + 6561) * 9 := Nat.mul_le_mul_right 9 hcnt
    _ ≤ 120000 * (n + 2) := by omega

/-- **Exponential `DAGRes`, `SA`, `SoS`, & Characteristic-Mismatched `PCR_F` / `PC_F` / `AlgNS_F`
Lower Bounds on `CSP(LIN_2)` & `CSP(LIN_3)` (`lin2_lin3_exp_dagRes_sa_sos_pc_lb`):**
There exists a single uniform constant `C ≥ 1` such that for all `n ≥ C`, both
`expanderMod2CSP n : CSPInstance (linTemplate 2 8) n` and
`expanderMod3CSP n : CSPInstance (linTemplate 3 8) n` are unsatisfiable and require:
1. `DAGRes` width `> n / C` and size `≥ 2 ^ (n / C)`,
2. `SA` degree `> n / C`, `termCount ≥ 2 ^ (n / C)`, and `size ≥ 2 ^ (n / C)`,
3. `SoS` degree `> n / C`, `monomialSize ≥ 2 ^ (n / C)`, and `size ≥ 2 ^ (n / C)`,
4. `PCR_F` degree `> n / C` and size `≥ 2 ^ (n / C)` over every field `F` with `(2 : F) ≠ 0`
   (for `LIN_2`) or `(3 : F) ≠ 0` (for `LIN_3`),
5. `2 ^ (n / C_F)` monomial size in `PC_F` and `AlgNS_F` over every field `F` with `(2 : F) ≠ 0`
   (for `LIN_2`) or `(3 : F) ≠ 0` (for `LIN_3`). -/
theorem lin2_lin3_exp_dagRes_sa_sos_pc_lb :
    (∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
      CSPUnsat (expanderMod2CSP n) ∧
      CSPUnsat (expanderMod3CSP n) ∧
      (∀ π : DAGResProof (cspToCNF (expanderMod2CSP n)), n / C < π.width ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ π : SAProof (cspToCNF (expanderMod2CSP n)),
        n / C < π.degree ∧ 2 ^ (n / C) ≤ π.termCount ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ π : SoSProof (cspToCNF (expanderMod2CSP n)),
        n / C < π.degree ∧ 2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ (F : Type) [Field F], (2 : F) ≠ 0 →
        ∀ π : PCRProof F (cspToCNF (expanderMod2CSP n)), n / C < π.deg ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ π : DAGResProof (cspToCNF (expanderMod3CSP n)), n / C < π.width ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ π : SAProof (cspToCNF (expanderMod3CSP n)),
        n / C < π.degree ∧ 2 ^ (n / C) ≤ π.termCount ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ π : SoSProof (cspToCNF (expanderMod3CSP n)),
        n / C < π.degree ∧ 2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
      (∀ (F : Type) [Field F], (3 : F) ≠ 0 →
        ∀ π : PCRProof F (cspToCNF (expanderMod3CSP n)), n / C < π.deg ∧ 2 ^ (n / C) ≤ π.size)) ∧
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∃ C_F : Nat, 1 ≤ C_F ∧ ∀ n : Nat, C_F ≤ n →
      (∀ π : PCProof F ((cspToCNF (expanderMod2CSP n)).map (clausePoly F)), 2 ^ (n / C_F) ≤ π.size) ∧
      (∀ π : AlgNSRefutation F ((cspToCNF (expanderMod2CSP n)).map (clausePoly F)),
        2 ^ (n / C_F) ≤ π.size)) ∧
    (∀ (F : Type) [Field F], (3 : F) ≠ 0 → ∃ C_F : Nat, 1 ≤ C_F ∧ ∀ n : Nat, C_F ≤ n →
      (∀ π : PCProof F ((cspToCNF (expanderMod3CSP n)).map (clausePoly F)), 2 ^ (n / C_F) ≤ π.size) ∧
      (∀ π : AlgNSRefutation F ((cspToCNF (expanderMod3CSP n)).map (clausePoly F)),
        2 ^ (n / C_F) ≤ π.size)) := by
  let C0 : Nat := 128 * 1208 * 1208 * 4
  have hC0_pos : 1 ≤ C0 := by decide
  have hma2 : (linTemplate 2 8).maxArity ≤ 8 := linTemplate_maxArity_le 2 8
  have hma3 : (linTemplate 3 8).maxArity ≤ 8 := linTemplate_maxArity_le 3 8
  have hpcr_div : ∀ n : Nat, C0 ≤ n →
      n / C0 ≤ ((n / 604) / 3 - 2 - 9) ^ 2 / (8 * (n * 3)) := fun n hn => by
    have hq : n / 3624 ≤ (n / 604) / 3 - 2 - 9 := by
      rw [Nat.div_div_eq_div_mul]; dsimp only [C0] at hn; omega
    have hdiv := div_sq_over_linear_ge_two (n := n) (A := 3624) (B := 24) (by decide) (by decide)
      (by dsimp only [C0] at hn; omega)
    have hC0_ge : 2 * 3624 * 3624 * 24 ≤ C0 := by decide
    have h1 := Nat.le_trans (Nat.div_le_div_left hC0_ge (by decide)) hdiv
    have h2 : (n / 3624) ^ 2 / (24 * n) ≤ ((n / 604) / 3 - 2 - 9) ^ 2 / (8 * (n * 3)) := by
      rw [show 8 * (n * 3) = 24 * n by ring]
      exact Nat.div_le_div_right (Nat.pow_le_pow_left hq 2)
    exact Nat.le_trans h1 h2
  have hpcr2 : ∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ n : Nat, C0 ≤ n →
      ∀ π : PCRProof F (cspToCNF (expanderMod2CSP n)), n / C0 < π.deg ∧ 2 ^ (n / C0) ≤ π.size := by
    intro F _ h2 n hn π
    have hmin := (expanderMod2CSP_pc_pcr_deg_lb h2 (n := n) (by dsimp only [C0] at hn; omega)).2
    have hips := pcr_degree_to_monomial_size_lb hmin π
    have hml : cnfMaxLen (cspToCNF (expanderMod2CSP n)) ≤ 8 :=
      le_trans (cnfMaxLen_cspToCNF_le _) (Nat.max_le.mpr ⟨by decide, Nat.max_le.mpr ⟨by decide, hma2⟩⟩)
    have hexp : n / C0 ≤ (((n / 604) / 3 - 2) - (cnfMaxLen (cspToCNF (expanderMod2CSP n)) + 1)) ^ 2 /
        (8 * (n * 2)) := by
      have h1 := hpcr_div n hn
      have hsub : (n / 604) / 3 - 2 - 9 ≤ ((n / 604) / 3 - 2) - (cnfMaxLen (cspToCNF (expanderMod2CSP n)) + 1) := by
        omega
      have hden : 8 * (n * 2) ≤ 8 * (n * 3) := by omega
      exact le_trans h1 (le_trans (Nat.div_le_div_left hden (by dsimp only [C0] at hn; omega))
        (Nat.div_le_div_right (Nat.pow_le_pow_left hsub 2)))
    have hdeg_lt : n / C0 < (n / 604) / 3 - 2 := by dsimp only [C0] at hn ⊢; omega
    exact ⟨Nat.lt_of_lt_of_le hdeg_lt (hmin π),
      Nat.le_trans (Nat.pow_le_pow_right (by decide) hexp) hips⟩
  have hpcr3 : ∀ (F : Type) [Field F], (3 : F) ≠ 0 → ∀ n : Nat, C0 ≤ n →
      ∀ π : PCRProof F (cspToCNF (expanderMod3CSP n)), n / C0 < π.deg ∧ 2 ^ (n / C0) ≤ π.size := by
    intro F _ h3 n hn π
    have hmin := (expanderMod3CSP_pc_pcr_deg_lb h3 (n := n) (by dsimp only [C0] at hn; omega)).2
    have hips := pcr_degree_to_monomial_size_lb hmin π
    have hml : cnfMaxLen (cspToCNF (expanderMod3CSP n)) ≤ 8 :=
      le_trans (cnfMaxLen_cspToCNF_le _) (Nat.max_le.mpr ⟨by decide, Nat.max_le.mpr ⟨by decide, hma3⟩⟩)
    have hexp : n / C0 ≤ (((n / 604) / 3 - 2) - (cnfMaxLen (cspToCNF (expanderMod3CSP n)) + 1)) ^ 2 /
        (8 * (n * 3)) := by
      have h1 := hpcr_div n hn
      have hsub : (n / 604) / 3 - 2 - 9 ≤ ((n / 604) / 3 - 2) - (cnfMaxLen (cspToCNF (expanderMod3CSP n)) + 1) := by
        omega
      exact le_trans h1 (Nat.div_le_div_right (Nat.pow_le_pow_left hsub 2))
    have hdeg_lt : n / C0 < (n / 604) / 3 - 2 := by dsimp only [C0] at hn ⊢; omega
    exact ⟨Nat.lt_of_lt_of_le hdeg_lt (hmin π),
      Nat.le_trans (Nat.pow_le_pow_right (by decide) hexp) hips⟩
  refine ⟨⟨C0, hC0_pos, fun n hn => ?_⟩, ?_, ?_⟩
  · have hcomb2 := sosPseudo_implies_unboundedWidth_dagRes_sa_sos_exp_lb (expanderMod2CSP n)
      (by decide) (A := 1208) (B := 3) (W := 8) (by decide) (by decide)
      (Nat.max_le.mpr ⟨by decide, Nat.max_le.mpr ⟨by decide, hma2⟩⟩)
      (by omega) (by dsimp only [C0] at hn; omega) (by omega)
      (by dsimp only [C0] at hn ⊢; exact hn)
      (expanderMod2CSP_sos_pseudoExpectation n (by dsimp only [C0] at hn; omega))
    have hcomb3 := sosPseudo_implies_unboundedWidth_dagRes_sa_sos_exp_lb (expanderMod3CSP n)
      (by decide) (A := 1208) (B := 3) (W := 8) (by decide) (by decide)
      (Nat.max_le.mpr ⟨by decide, Nat.max_le.mpr ⟨by decide, hma3⟩⟩)
      (by omega) (by dsimp only [C0] at hn; omega) (by omega)
      (by dsimp only [C0] at hn ⊢; exact hn)
      (expanderMod3CSP_sos_pseudoExpectation n (by dsimp only [C0] at hn; omega))
    exact ⟨expanderMod2CSP_unsat n, expanderMod3CSP_unsat n,
      hcomb2.2.1, hcomb2.2.2.1, hcomb2.2.2.2, fun F _ h2 => hpcr2 F h2 n hn,
      hcomb3.2.1, hcomb3.2.2.1, hcomb3.2.2.2, fun F _ h3 => hpcr3 F h3 n hn⟩
  · intro F _ h2
    obtain ⟨C_pc, hC_pc, hpc⟩ := exp_lb_of_pSimulates (pcr_p_simulates_pc F)
      (fun n => n * 2) (fun n => cspToCNF (expanderMod2CSP n)) (C_v := 2) (C_s := 6000) hC0_pos
      (fun n => by omega) cnfSize_cspToCNF_expanderMod2_le (fun n hn π => (hpcr2 F h2 n hn π).2)
    obtain ⟨C_ns, hC_ns, hns⟩ := exp_lb_of_pSimulates (pcr_p_simulates_algNS F)
      (fun n => n * 2) (fun n => cspToCNF (expanderMod2CSP n)) (C_v := 2) (C_s := 6000) hC0_pos
      (fun n => by omega) cnfSize_cspToCNF_expanderMod2_le (fun n hn π => (hpcr2 F h2 n hn π).2)
    refine ⟨max C_pc C_ns, le_trans hC_pc (le_max_left _ _), fun n hn =>
      ⟨fun π => le_trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left (le_max_left _ _) hC_pc))
          (hpc n (le_trans (le_max_left _ _) hn) π),
       fun π => le_trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left (le_max_right _ _) hC_ns))
          (hns n (le_trans (le_max_right _ _) hn) π)⟩⟩
  · intro F _ h3
    obtain ⟨C_pc, hC_pc, hpc⟩ := exp_lb_of_pSimulates (pcr_p_simulates_pc F)
      (fun n => n * 3) (fun n => cspToCNF (expanderMod3CSP n)) (C_v := 3) (C_s := 120000) hC0_pos
      (fun n => by omega) cnfSize_cspToCNF_expanderMod3_le (fun n hn π => (hpcr3 F h3 n hn π).2)
    obtain ⟨C_ns, hC_ns, hns⟩ := exp_lb_of_pSimulates (pcr_p_simulates_algNS F)
      (fun n => n * 3) (fun n => cspToCNF (expanderMod3CSP n)) (C_v := 3) (C_s := 120000) hC0_pos
      (fun n => by omega) cnfSize_cspToCNF_expanderMod3_le (fun n hn π => (hpcr3 F h3 n hn π).2)
    refine ⟨max C_pc C_ns, le_trans hC_pc (le_max_left _ _), fun n hn =>
      ⟨fun π => le_trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left (le_max_left _ _) hC_pc))
          (hpc n (le_trans (le_max_left _ _) hn) π),
       fun π => le_trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left (le_max_right _ _) hC_ns))
          (hns n (le_trans (le_max_right _ _) hn) π)⟩⟩


end PNP.MaltsevLinearCSPLowerBounds
