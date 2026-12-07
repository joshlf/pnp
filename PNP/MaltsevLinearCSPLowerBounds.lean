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
  pcLinesAux_append pcLinesAux_prefix_mem pcr_to_pc pcrCNFSystem pcCNFSystem algNSCNFSystem)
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

private theorem pcLinesAux_shift_local {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (pref : List (MvPolynomial (Fin n) R))
    (steps : List (PCStep R n)) (acc : List (MvPolynomial (Fin n) R)) :
    pcLinesAux axioms (pref ++ acc) (steps.map (shiftPCStep pref.length)) =
      pref ++ pcLinesAux axioms acc steps := by
  induction steps generalizing acc with
  | nil => rfl
  | cons s rest ih =>
      rw [List.map_cons, pcLinesAux, pcLinesAux]
      have hstep : pcEvalStep axioms (pref ++ acc) (shiftPCStep pref.length s) =
          pcEvalStep axioms acc s := by
        cases s with
        | axiomStep _ => rfl
        | boolStep _ => rfl
        | lincomb a i₁ b i₂ =>
            dsimp only [shiftPCStep, pcEvalStep]
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
        | mulVar i v =>
            dsimp only [shiftPCStep, pcEvalStep]
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
      rw [hstep, List.append_assoc]
      exact ih (acc ++ [pcEvalStep axioms acc s])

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

private theorem polyDeg_sub_le {R : Type} [CommRing R] {n : Nat}
    {p q : MvPolynomial (Fin n) R} {d : Nat} (hp : polyDeg p ≤ d) (hq : polyDeg q ≤ d) :
    polyDeg (p - q) ≤ d := by
  dsimp only [polyDeg] at hp ⊢
  rw [sub_eq_add_neg]
  exact le_trans (MvPolynomial.totalDegree_add _ _)
    (max_le hp (by rw [← polyDeg_neg] at hq; exact hq))

private theorem polyDeg_add_le {R : Type} [CommRing R] {n : Nat}
    {p q : MvPolynomial (Fin n) R} {d : Nat} (hp : polyDeg p ≤ d) (hq : polyDeg q ≤ d) :
    polyDeg (p + q) ≤ d :=
  le_trans (MvPolynomial.totalDegree_add _ _) (max_le hp hq)

private theorem polyDeg_X_sq_sub_X_le {R : Type} [CommRing R] {n : Nat} (i : Fin n) :
    polyDeg (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin n) R) ≤ 2 := by
  refine polyDeg_sub_le ?_ (le_trans (polyDeg_X_le i) (Nat.le_succ 1))
  have h1 := MvPolynomial.totalDegree_pow (MvPolynomial.X i : MvPolynomial (Fin n) R) 2
  have h2 := polyDeg_X_le (R := R) i
  dsimp only [polyDeg] at h2 ⊢
  exact le_trans h1 (by simpa using Nat.mul_le_mul_left 2 h2)

private theorem polyDeg_X_mul_X_le {R : Type} [CommRing R] {n : Nat} (u v : Fin n) :
    polyDeg (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial (Fin n) R) ≤ 2 := by
  have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.X u : MvPolynomial (Fin n) R)
    (MvPolynomial.X v)
  have hu := polyDeg_X_le (R := R) u
  have hv := polyDeg_X_le (R := R) v
  dsimp only [polyDeg] at hu hv ⊢
  exact le_trans h1 (Nat.add_le_add hu hv)

private theorem list_foldl_max_le {α : Type} (f : α → Nat) (xs : List α) (init b : Nat)
    (hi : init ≤ b) (hxs : ∀ x ∈ xs, f x ≤ b) :
    xs.foldl (fun acc x => max acc (f x)) init ≤ b := by
  induction xs generalizing init with
  | nil => exact hi
  | cons x rest ih =>
      exact ih (max init (f x)) (max_le hi (hxs x List.mem_cons_self))
        fun y hy => hxs y (List.mem_cons_of_mem x hy)

private theorem list_mem_le_foldl_max (xs : List Nat) (init : Nat) :
    ∀ x ∈ xs, x ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => intro _ h; exact nomatch h
  | cons x rest ih =>
      have hge : ∀ (ys : List Nat) (a : Nat), a ≤ ys.foldl max a := by
        intro ys; induction ys with
        | nil => intro a; exact le_refl a
        | cons y rs ihr => intro a; exact le_trans (le_max_left a y) (ihr _)
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact le_trans (le_max_right init y) (hge rest (max init y))
      · exact ih (max init x) y hmem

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
    subst hp; exact le_trans (polyDeg_X_sq_sub_X_le i) hd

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
    rw [pcLinesAux_append]
    have h := pcLinesAux_shift_local axioms (pcLinesAux axioms [] s₁) s₂ []
    rwa [List.append_nil] at h
  have hget1 : (L₁ ++ L₂).getD (L₁.length - 1) 0 = p := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (Nat.sub_lt h1.1 Nat.zero_lt_one),
      ← List.getD_eq_getElem?_getD]
    exact h1.2
  have hget2 : (L₁ ++ L₂).getD (L₁.length + (L₂.length - 1)) 0 = q := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    exact h2.2
  have hlines : pcLines axioms comb = (L₁ ++ L₂) ++ [a • p + b • q] := by
    dsimp only [pcLines, comb]
    rw [pcLinesAux_append]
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
    exact polyDeg_add_le
      (le_trans (MvPolynomial.totalDegree_smul_le a p) (hd₁ p (List.mem_of_getLast? hl₁)))
      (le_trans (MvPolynomial.totalDegree_smul_le b q) (hd₂ q (List.mem_of_getLast? hl₂)))

private theorem pcDerives_add {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {d : Nat} {p q : MvPolynomial (Fin n) R}
    (hp : PCDerivesAtDeg R axioms d p) (hq : PCDerivesAtDeg R axioms d q) :
    PCDerivesAtDeg R axioms d (p + q) := by
  simpa only [one_smul] using pcDerives_lincomb (1 : R) 1 hp hq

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
    rw [pcLinesAux_append]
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
        have hle := Finset.single_le_sum (f := fun u => μ u) (fun _ _ => Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hne)
        change μ v ≤ μ.sum (fun _ e => e) at hle
        rw [hk] at hle; exact hne (Nat.eq_zero_of_le_zero hle)
      subst hμ0
      rw [MvPolynomial.monomial_zero', MvPolynomial.C_mul']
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
        rw [← hμ_eq, hk, Finsupp.sum_single_index rfl] at hadd
        exact Nat.succ_injective (by simpa [Nat.add_comm] using hadd.symm)
      have hXdeg : polyDeg (MvPolynomial.X v * p) ≤ polyDeg p + 1 := by
        have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.X v : MvPolynomial (Fin n) R) p
        have h2 := polyDeg_X_le (R := R) v
        dsimp only [polyDeg] at h2 ⊢
        exact le_trans h1 (by rw [Nat.add_comm]; exact Nat.add_le_add_left h2 _)
      have hXp : PCDerivesAtDeg R axioms d' (MvPolynomial.X v * p) :=
        pcDerives_mulVar v hd (le_trans hXdeg (by omega)) hp
      have hrec := ih μ' (le_refl d') (by omega) hXp hsum'
      have hm1 : MvPolynomial.monomial μ c = MvPolynomial.monomial μ' c * MvPolynomial.X v := by
        rw [hμ_eq, add_comm, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      rwa [hm1, mul_assoc]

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
      exact pcDerives_mul_monomial μ (r.coeff μ) hd (le_trans (Nat.add_le_add_right hμ_le _) hdeg) hp

private theorem pcDerives_clamp_mono {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (μ : Fin n →₀ Nat) (c : R) :
    ∃ μ_ml : Fin n →₀ Nat,
      (∀ v, μ_ml v ≤ 1) ∧
      (∀ α : Fin n → Bool, MvPolynomial.eval (boolAssign R α) (MvPolynomial.monomial μ c) =
        MvPolynomial.eval (boolAssign R α) (MvPolynomial.monomial μ_ml c)) ∧
      PCDerivesAtDeg R axioms (max (μ.sum fun _ e => e) 2)
        (MvPolynomial.monomial μ c - MvPolynomial.monomial μ_ml c) := by
  let excess (ν : Fin n →₀ Nat) : Nat := ν.sum fun _ e => e - 1
  induction he : excess μ generalizing μ with
  | zero =>
      refine ⟨μ, fun v => ?_, fun _ => rfl, by rw [sub_self]; exact pcDerives_zero axioms _⟩
      by_contra hgt
      have hmem : v ∈ μ.support := Finsupp.mem_support_iff.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun u => μ u - 1) (fun _ _ => Nat.zero_le _) hmem
      change μ v - 1 ≤ excess μ at hle; omega
  | succ k ih =>
      have hex : ∃ v : Fin n, 2 ≤ μ v := by
        by_contra hall; push Not at hall
        have h0 : excess μ = 0 := by
          dsimp only [excess]; rw [Finsupp.sum]
          exact Finset.sum_eq_zero fun v _ => Nat.sub_eq_zero_of_le (Nat.lt_succ_iff.mp (hall v))
        omega
      obtain ⟨v, hv⟩ := hex
      let μ' : Fin n →₀ Nat := μ - Finsupp.single v 1
      let μ₂ : Fin n →₀ Nat := μ - Finsupp.single v 2
      have hv_mem : v ∈ μ.support := Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (by omega))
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
        rw [← Finset.add_sum_erase _ _ hv_mem] at he ⊢
        have hrest : ∑ u ∈ μ.support.erase v, (μ' u - 1) = ∑ u ∈ μ.support.erase v, (μ u - 1) :=
          Finset.sum_congr rfl fun u hu => by simp [μ', (Finset.ne_of_mem_erase hu).symm]
        have hv' : μ' v = μ v - 1 := by simp [μ']
        rw [hrest, hv'] at *; omega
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
          · subst huv; simp; omega
          · simp [huv]
        have hμ₂ : μ' = μ₂ + Finsupp.single v 1 := by
          ext u; dsimp only [μ', μ₂]
          by_cases huv : v = u
          · subst huv; simp; omega
          · simp [huv]
        rw [← hμ₁, ← hμ₂]
      have hsum2 : (μ₂.sum fun _ e => e) + 2 ≤ μ.sum fun _ e => e := by
        have hsub : μ₂.support ⊆ μ.support := fun u hu => by
          simp only [Finsupp.mem_support_iff, μ₂, Finsupp.tsub_apply] at hu ⊢; omega
        rw [Finsupp.sum, Finsupp.sum]
        calc (∑ u ∈ μ₂.support, μ₂ u) + 2
            ≤ (∑ u ∈ μ.support, μ₂ u) + 2 := Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsub) 2
          _ = (μ₂ v + ∑ u ∈ μ.support.erase v, μ₂ u) + 2 := by rw [Finset.add_sum_erase _ _ hv_mem]
          _ = (μ v - 2 + 2) + ∑ u ∈ μ.support.erase v, μ u := by
              have hrest : ∑ u ∈ μ.support.erase v, μ₂ u = ∑ u ∈ μ.support.erase v, μ u :=
                Finset.sum_congr rfl fun u hu => by simp [μ₂, (Finset.ne_of_mem_erase hu).symm]
              have hv2 : μ₂ v = μ v - 2 := by simp [μ₂]
              rw [hrest, hv2, Nat.add_right_comm]
          _ = μ v + ∑ u ∈ μ.support.erase v, μ u := by rw [Nat.sub_add_cancel hv]
          _ = ∑ u ∈ μ.support, μ u := Finset.add_sum_erase _ _ hv_mem
      have hstep_der : PCDerivesAtDeg R axioms (max (μ.sum fun _ e => e) 2)
          (MvPolynomial.monomial μ c - MvPolynomial.monomial μ' c) := by
        rw [hstep_eq]
        exact pcDerives_mul_monomial μ₂ c (le_max_right _ _)
          (le_trans (Nat.add_le_add_left (polyDeg_X_sq_sub_X_le v) _)
            (le_trans hsum2 (le_max_left _ _)))
          (pcDerives_bool axioms v (le_refl 2))
      refine ⟨μ_ml, hml, fun α => ?_, ?_⟩
      · rw [← hev_ml α]
        have hsub0 := congrArg (MvPolynomial.eval (boolAssign R α)) hstep_eq
        rw [map_sub, map_mul, eval_boolAxiom α v, mul_zero] at hsub0
        exact sub_eq_zero.mp hsub0
      · rw [show MvPolynomial.monomial μ c - MvPolynomial.monomial μ_ml c =
            (MvPolynomial.monomial μ c - MvPolynomial.monomial μ' c) +
            (MvPolynomial.monomial μ' c - MvPolynomial.monomial μ_ml c) from by ring]
        exact pcDerives_add hstep_der (pcDerives_mono (max_le_max_right 2 hsum_le) hder_ml)

private theorem pcDerives_sum_ml {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (q : MvPolynomial (Fin n) R)
    (s : Finset (Fin n →₀ Nat)) (hs : ∀ μ ∈ s, (μ.sum fun _ e => e) ≤ polyDeg q) :
    ∃ r : MvPolynomial (Fin n) R,
      (∀ μ ∈ r.support, ∀ v, μ v ≤ 1) ∧
      (∀ α : Fin n → Bool, MvPolynomial.eval (boolAssign R α) r =
        MvPolynomial.eval (boolAssign R α) (∑ μ ∈ s, MvPolynomial.monomial μ (q.coeff μ))) ∧
      PCDerivesAtDeg R axioms (max (polyDeg q) 2)
        ((∑ μ ∈ s, MvPolynomial.monomial μ (q.coeff μ)) - r) := by
  induction s using Finset.induction with
  | empty =>
      exact ⟨0, fun _ h => by simp at h, fun _ => by simp, by simpa using pcDerives_zero axioms _⟩
  | @insert μ t hμ ih =>
      obtain ⟨r_t, hml_t, hev_t, hder_t⟩ := ih fun ν hν => hs ν (Finset.mem_insert_of_mem hν)
      obtain ⟨μ_ml, hml_μ, hev_μ, hder_μ⟩ := pcDerives_clamp_mono axioms μ (q.coeff μ)
      refine ⟨MvPolynomial.monomial μ_ml (q.coeff μ) + r_t, ?_, ?_, ?_⟩
      · intro ν hν v
        rcases Finset.mem_union.mp (MvPolynomial.support_add hν) with h1 | h2
        · obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1)
          exact hml_μ v
        · exact hml_t ν h2 v
      · intro α; rw [Finset.sum_insert hμ, map_add, map_add, hev_μ α, hev_t α]
      · rw [Finset.sum_insert hμ]
        rw [show MvPolynomial.monomial μ (q.coeff μ) + (∑ x ∈ t, MvPolynomial.monomial x (q.coeff x)) -
            (MvPolynomial.monomial μ_ml (q.coeff μ) + r_t) =
            (MvPolynomial.monomial μ (q.coeff μ) - MvPolynomial.monomial μ_ml (q.coeff μ)) +
            ((∑ x ∈ t, MvPolynomial.monomial x (q.coeff x)) - r_t) from by ring]
        exact pcDerives_add
          (pcDerives_mono (max_le_max_right 2 (hs μ (Finset.mem_insert_self μ t))) hder_μ) hder_t

private theorem multilinear_eq_zero_of_eval_bool {R : Type} [CommRing R] {n : Nat}
    (r : MvPolynomial (Fin n) R) (hml : ∀ μ ∈ r.support, ∀ v, μ v ≤ 1)
    (hzero : ∀ α : Fin n → Bool, MvPolynomial.eval (boolAssign R α) r = 0) : r = 0 := by
  by_contra hne
  have hne_supp : r.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  obtain ⟨μ₀, hμ₀_in, hμ₀_min⟩ := Finset.exists_min_image r.support (fun μ => μ.support.card) hne_supp
  let α : Fin n → Bool := fun v => decide (μ₀ v = 1)
  have hml_eq_1 : ∀ {μ : Fin n →₀ Nat}, (∀ v, μ v ≤ 1) → ∀ (v : Fin n), v ∈ μ.support → μ v = 1 :=
    fun hm _ hv => Nat.le_antisymm (hm _) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv))
  have hcoeff_eq : MvPolynomial.eval (boolAssign R α) r = r.coeff μ₀ := by
    rw [MvPolynomial.eval_eq', Finset.sum_eq_single μ₀]
    · have hprod1 : (∏ v : Fin n, boolAssign R α v ^ μ₀ v) = 1 :=
        Finset.prod_eq_one fun v _ => by
          by_cases hv : v ∈ μ₀.support
          · simp [boolAssign, α, hml_eq_1 (hml μ₀ hμ₀_in) v hv]
          · simp [Finsupp.notMem_support_iff.mp hv]
      rw [hprod1, mul_one]
    · intro ν hν hne_ν
      have hnot_sub : ¬ (ν.support ⊆ μ₀.support) := by
        intro hsub
        have hsupp_eq : ν.support = μ₀.support :=
          Finset.eq_of_subset_of_card_le hsub (hμ₀_min ν hν)
        apply hne_ν; ext v
        by_cases hv : v ∈ μ₀.support
        · rw [hml_eq_1 (hml μ₀ hμ₀_in) v hv, hml_eq_1 (hml ν hν) v (hsupp_eq ▸ hv)]
        · rw [Finsupp.notMem_support_iff.mp hv, Finsupp.notMem_support_iff.mp (hsupp_eq ▸ hv)]
      obtain ⟨v, hv_ν, hv_nμ⟩ := Finset.not_subset.mp hnot_sub
      have hv0 : μ₀ v = 0 := Finsupp.notMem_support_iff.mp hv_nμ
      have hv1 : ν v = 1 := hml_eq_1 (hml ν hν) v hv_ν
      have hprod0 : (∏ u : Fin n, boolAssign R α u ^ ν u) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v) (by simp [boolAssign, α, hv0, hv1])
      rw [hprod0, mul_zero]
    · intro h; exact absurd hμ₀_in h
  have hev0 := hzero α
  rw [hcoeff_eq] at hev0
  exact MvPolynomial.mem_support_iff.mp hμ₀_in hev0

/-- **Boolean Vanishing Ideal Lemma (`pcDerives_of_eval_bool_zero`):**
Any polynomial `q : MvPolynomial (Fin n) R` vanishing on all `{0, 1}^n` Boolean assignments
`boolAssign R α` is derivable in `PC` from `{X_i² - X_i}` alone at degree `≤ max (polyDeg q) 2`. -/
theorem pcDerives_of_eval_bool_zero {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (q : MvPolynomial (Fin n) R)
    (hzero : ∀ α : Fin n → Bool, MvPolynomial.eval (boolAssign R α) q = 0) :
    PCDerivesAtDeg R axioms (max (polyDeg q) 2) q := by
  obtain ⟨r, hml, hev_r, hder_r⟩ := pcDerives_sum_ml axioms q q.support fun μ hμ =>
    Finset.le_sup (f := fun ν : Fin n →₀ Nat => ν.sum fun _ e => e) hμ
  rw [← MvPolynomial.as_sum q] at hev_r hder_r
  have hr0 : r = 0 := multilinear_eq_zero_of_eval_bool r hml fun α => by rw [hev_r α, hzero α]
  rwa [hr0, sub_zero] at hder_r

private theorem pc_subst_steps_deg_le {R : Type} [CommRing R] {N_big N_0 B D_ax D_bool D deg : Nat}
    {axioms_big : List (MvPolynomial (Fin N_big) R)}
    {axioms_0 : List (MvPolynomial (Fin N_0) R)}
    (P : Fin N_big → MvPolynomial (Fin N_0) R)
    (hB : ∀ u, polyDeg (P u) ≤ B)
    (hBsup : (Finset.univ.sup fun u : Fin N_big => polyDeg (P u)) ≤ B)
    (hD_ax : D_ax ≤ D) (hD_bool : D_bool ≤ D) (hD_rhs : B * deg + B ≤ D)
    (hax : ∀ f ∈ axioms_big, PCDerivesAtDeg R axioms_0 D_ax (MvPolynomial.bind₁ P f))
    (hbool : ∀ u : Fin N_big, PCDerivesAtDeg R axioms_0 D_bool (P u ^ 2 - P u))
    (steps' : List (PCStep R N_big)) (acc : List (MvPolynomial (Fin N_big) R))
    (hacc : ∀ p ∈ acc, PCDerivesAtDeg R axioms_0 D (MvPolynomial.bind₁ P p))
    (hdeg_all : ∀ p ∈ pcLinesAux axioms_big acc steps', polyDeg p ≤ deg)
    : ∀ p ∈ pcLinesAux axioms_big acc steps',
        PCDerivesAtDeg R axioms_0 D (MvPolynomial.bind₁ P p) := by
  induction steps' generalizing acc with
  | nil => exact hacc
  | cons s rest ih =>
      refine ih (acc ++ [pcEvalStep axioms_big acc s]) ?_ hdeg_all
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
              have hmem_all : acc[i] ∈ pcLinesAux axioms_big acc (PCStep.mulVar i u :: rest) :=
                pcLinesAux_prefix_mem _ _ _ _ hmem_acc
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
              have hbind_deg : polyDeg (MvPolynomial.bind₁ P acc[i]) ≤ B * deg :=
                le_trans (polyDeg_bind₁_le P acc[i])
                  (by rw [Nat.mul_comm]; exact Nat.mul_le_mul hBsup (hdeg_all acc[i] hmem_all))
              exact pcDerives_mul_poly (P u) (le_refl D)
                (le_trans (Nat.add_le_add (hB u) hbind_deg) (by rw [Nat.add_comm]; exact hD_rhs))
                (hacc acc[i] hmem_acc)
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                Option.getD_none, map_zero, mul_zero]
              exact pcDerives_zero axioms_0 D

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
  have hBsup : (Finset.univ.sup fun u : Fin N_big => polyDeg (P u)) ≤ B :=
    Finset.sup_le fun u _ => hB u
  have hall_le : ∀ p ∈ pcLines axioms_big π.steps, polyDeg p ≤ π.deg := fun p hp =>
    list_mem_le_foldl_max ((pcLines axioms_big π.steps).map polyDeg) 0 (polyDeg p)
      (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hder1 := pc_subst_steps_deg_le P hB hBsup
    (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_right _ _) hax hbool π.steps [] (fun _ h => nomatch h) hall_le 1
    (List.mem_of_getLast? π.last_one)
  rw [map_one] at hder1
  obtain ⟨steps', hl', hd'⟩ := hder1
  refine ⟨⟨steps', hl'⟩, ?_⟩
  dsimp only [PCProof.deg]
  rw [List.foldl_map]
  exact list_foldl_max_le polyDeg (pcLines axioms_0 steps') 0 D (Nat.zero_le D) hd'

private theorem rowSupport_expMat_le_8 (n : Nat) (i : Fin (2 * n)) :
    (rowSupport (explicitExpanderMat n) i).length ≤ 8 := by
  by_cases hn8 : 8 ≤ n
  · exact ABSRWGenerator.explicitExpanderMat_rowWeight_le_8 n hn8 i
  · have h1 : (rowSupport (explicitExpanderMat n) i).length ≤ n := by
      simpa [rowSupport] using List.length_filter_le (fun j => explicitExpanderMat n i j) (List.finRange n)
    omega

private noncomputable def mod2Subst (F : Type) [CommRing F] (n : Nat)
    (w : Fin (n * 2)) : MvPolynomial (Fin n) F :=
  let jv := decodeHomVar (by decide : 0 < 2) w
  if jv.2.val = 0 then 1 - MvPolynomial.X jv.1 else MvPolynomial.X jv.1

private theorem mod2Subst_deg_le (F : Type) [CommRing F] (n : Nat) (w : Fin (n * 2)) :
    polyDeg (mod2Subst F n w) ≤ 1 := by
  dsimp only [mod2Subst]
  split_ifs
  · simpa [litPoly] using polyDeg_litPoly_le F ⟨(decodeHomVar (by decide : 0 < 2) w).1, true⟩
  · exact polyDeg_X_le _

private theorem mod2Subst_eval (F : Type) [CommRing F] (n : Nat) (w : Fin (n * 2))
    (α : Fin n → Bool) :
    MvPolynomial.eval (boolAssign F α) (mod2Subst F n w) =
      if decide ((decodeHomVar (by decide : 0 < 2) w).2.val =
          if α (decodeHomVar (by decide : 0 < 2) w).1 then 1 else 0) then 1 else 0 := by
  dsimp only [mod2Subst]
  set jv := decodeHomVar (by decide : 0 < 2) w
  have hlt : jv.2.val < 2 := jv.2.isLt
  cases hv : jv.2.val with
  | zero => cases hα : α jv.1 <;> simp [boolAssign, hα]
  | succ m =>
      have hm : m = 0 := by omega
      subst hm; cases hα : α jv.1 <;> simp [boolAssign, hα]

private theorem mod2Subst_bind_clause_eval (F : Type) [CommRing F] (n : Nat)
    (cs : Clause (n * 2)) (α : Fin n → Bool) :
    MvPolynomial.eval (boolAssign F α) (MvPolynomial.bind₁ (mod2Subst F n) (clausePoly F cs)) =
      if cs.eval (encodeCSPAssign (fun j => if α j then ⟨1, by decide⟩ else ⟨0, by decide⟩))
      then 0 else 1 := by
  have hev_b : MvPolynomial.eval (boolAssign F α)
      (MvPolynomial.bind₁ (mod2Subst F n) (clausePoly F cs)) =
      MvPolynomial.eval (fun w => MvPolynomial.eval (boolAssign F α) (mod2Subst F n w))
        (clausePoly F cs) := by
    induction clausePoly F cs using MvPolynomial.induction_on with
    | C r => simp
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | mul_X p i ih => simp [map_mul, MvPolynomial.bind₁_X_right, ih]
  rw [hev_b]
  have hfn : (fun w => MvPolynomial.eval (boolAssign F α) (mod2Subst F n w)) =
      boolAssign F (encodeCSPAssign (fun j => if α j then ⟨1, by decide⟩ else ⟨0, by decide⟩)) := by
    funext w
    rw [mod2Subst_eval]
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

private theorem parityClausesAux_mem_zipWith {n : Nat} (vs : List (Fin n)) (signs : List Bool)
    (tgt : Bool) (hl : vs.length = signs.length)
    (hp : (signs.count false % 2 == if tgt then 1 else 0) = false) :
    List.zipWith Lit.mk vs signs ∈ parityClausesAux vs tgt := by
  induction vs generalizing signs tgt with
  | nil =>
      cases signs with
      | nil => cases tgt <;> simp [parityClausesAux] at hp ⊢
      | cons _ _ => simp at hl
  | cons v rest ih =>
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

private theorem mod2_forbClause_mem (n : Nat) (hn0 : n ≠ 0) (i : Fin (2 * n))
    (τ : Fin (rowSupport (explicitExpanderMat n) i).length → Fin 2)
    (hτ : (linRel 2 (rowSupport (explicitExpanderMat n) i).length
      (if expanderMod2RHS n i then ⟨1, by decide⟩ else ⟨0, by decide⟩)).holds τ = false) :
    ((List.finRange (rowSupport (explicitExpanderMat n) i).length).map fun k =>
      (⟨GetElem.getElem (rowSupport (explicitExpanderMat n) i) k.val k.isLt,
        decide ((τ k).val = 0)⟩ : Lit n)) ∈ expanderMod2CNF n := by
  let S := rowSupport (explicitExpanderMat n) i
  let signs : List Bool := (List.finRange S.length).map fun k => decide ((τ k).val = 0)
  have hsigns_len : signs.length = S.length := by simp [signs]
  have hc'_zip : ((List.finRange S.length).map fun k =>
      (⟨S[k.val], decide ((τ k).val = 0)⟩ : Lit n)) = List.zipWith Lit.mk S signs :=
    List.ext_getElem (by rw [List.length_zipWith]; simp [signs]) (fun k _ _ => by simp [signs])
  have hcnt : signs.count false = finSumNat τ := by
    dsimp only [signs, finSumNat]
    have hgen : ∀ l : List (Fin S.length),
        (l.map fun k => decide ((τ k).val = 0)).count false = (l.map fun k => (τ k).val).sum := by
      intro l; induction l with
      | nil => rfl
      | cons x ks ih =>
          simp only [List.map_cons, List.count_cons, List.sum_cons, ih]
          have hlt := (τ x).isLt
          rcases (by omega : (τ x).val = 0 ∨ (τ x).val = 1) with h0 | h1
          · simp [h0]
          · simp [h1]; omega
    exact hgen (List.finRange S.length)
  simp only [expanderMod2CNF, hn0, ↓reduceIte, f2LinearSystemCNF, List.mem_flatMap]
  refine ⟨i, List.mem_finRange i, ?_⟩
  rw [hc'_zip]
  refine parityClausesAux_mem_zipWith S signs (expanderMod2RHS n i) hsigns_len.symm ?_
  dsimp only [linRel] at hτ
  rw [decide_eq_false_iff_not] at hτ
  rw [hcnt]
  by_cases hbi : expanderMod2RHS n i = true
  · simp only [hbi, ↓reduceIte] at hτ ⊢; exact beq_eq_false_iff_ne.mpr hτ
  · have hbf : expanderMod2RHS n i = false := Bool.eq_false_iff.mpr hbi
    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hτ ⊢; exact beq_eq_false_iff_ne.mpr hτ

private theorem mod2_forbClause_eval_eq (n : Nat) (S : List (Fin n))
    (τ : Fin S.length → Fin 2) (α : Fin n → Bool) :
    Clause.eval (((List.finRange S.length).map fun k => (S[k.val], τ k)).map
        fun p => (⟨homVar p.1 p.2, false⟩ : Lit (n * 2)))
      (encodeCSPAssign (fun j => if α j then ⟨1, by decide⟩ else ⟨0, by decide⟩)) =
    Clause.eval ((List.finRange S.length).map fun k =>
      (⟨S[k.val], decide ((τ k).val = 0)⟩ : Lit n)) α := by
  have hmap_eq : (((List.finRange S.length).map fun k => (S[k.val], τ k)).map
      fun p => (⟨homVar p.1 p.2, false⟩ : Lit (n * 2))) =
      (List.finRange S.length).map fun k => (⟨homVar S[k.val] (τ k), false⟩ : Lit (n * 2)) :=
    List.map_map.trans (List.map_congr_left fun _ _ => rfl)
  dsimp only [Clause.eval]
  rw [hmap_eq]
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
          have hlt := a₂.isLt
          rcases (by omega : a₂.val = 0 ∨ a₂.val = 1) with h0 | h1
          · have hx0 : a₂ = ⟨0, by decide⟩ := Fin.ext h0
            rw [hx0]; cases α S[x.val] <;> simp
          · have hx1 : a₂ = ⟨1, by decide⟩ := Fin.ext h1
            rw [hx1]; cases α S[x.val] <;> simp
        rw [hlit, ih]
  exact hany (List.finRange S.length)

private theorem mod2_axiom_derives {F : Type} [Field F] {n : Nat} (hn0 : n ≠ 0) :
    ∀ f ∈ (cspToCNF (expanderMod2CSP n)).map (clausePoly F),
      PCDerivesAtDeg F ((expanderMod2CNF n).map (clausePoly F)) 8
        (MvPolynomial.bind₁ (mod2Subst F n) f) := by
  intro f hf
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
  have hbind_deg : ∀ cs : Clause (n * 2),
      polyDeg (MvPolynomial.bind₁ (mod2Subst F n) (clausePoly F cs)) ≤ cs.length := fun cs => by
    have h1 := polyDeg_bind₁_le (mod2Subst F n) (clausePoly F cs)
    have h3 : (Finset.univ.sup fun u : Fin (n * 2) => polyDeg (mod2Subst F n u)) ≤ 1 :=
      Finset.sup_le fun u _ => mod2Subst_deg_le F n u
    exact le_trans (le_trans h1 (by simpa using Nat.mul_le_mul_left _ h3)) (polyDeg_clausePoly_le F cs)
  dsimp only [cspToCNF, homCNF] at hc
  rcases List.mem_append.mp hc with hdom_uniq | hforb
  · rcases List.mem_append.mp hdom_uniq with hdom | huniq
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hdom
      refine pcDerives_mono ?_ (pcDerives_of_eval_bool_zero _ _ fun α => ?_)
      · exact max_le (le_trans (hbind_deg _) (by simp)) (by decide)
      · rw [mod2Subst_bind_clause_eval]
        have hfr2 : List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := by decide
        rw [hfr2]; simp [Clause.eval, Lit.eval, encodeCSPAssign, decodeHomVar_cspVar]
    · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp huniq
      obtain ⟨a₀, _, ha₀⟩ := List.mem_flatMap.mp hj
      obtain ⟨b₀, hb₀_f, rfl⟩ := List.mem_map.mp ha₀
      have hne : a₀ ≠ b₀ := of_decide_eq_true (List.mem_filter.mp hb₀_f).2
      refine pcDerives_mono ?_ (pcDerives_of_eval_bool_zero _ _ fun α => ?_)
      · exact max_le (le_trans (hbind_deg _) (by simp)) (by decide)
      · rw [mod2Subst_bind_clause_eval]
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
    let τ' : Fin S.length → Fin 2 := τ
    let c' : Clause n := (List.finRange S.length).map fun k => ⟨S[k.val], decide ((τ' k).val = 0)⟩
    let c₀ : Clause (n * 2) := ((List.finRange S.length).map fun k => (S[k.val], τ' k)).map
      fun p => ⟨homVar p.1 p.2, false⟩
    have hS8 : S.length ≤ 8 := rowSupport_expMat_le_8 n i
    have hc'_len : c'.length = S.length := by dsimp only [c']; rw [List.length_map, List.length_finRange]
    have hc₀_len : c₀.length = S.length := by
      dsimp only [c₀]; rw [List.length_map, List.length_map, List.length_finRange]
    have hc'_in : c' ∈ expanderMod2CNF n := mod2_forbClause_mem n hn0 i τ' (by
      have hb := (List.mem_filter.mp hτ_f).2
      cases hr' : (linRel 2 S.length _).holds τ with
      | false => rfl | true => rw [hr'] at hb; cases hb)
    have hdiff0 : ∀ α : Fin n → Bool,
        MvPolynomial.eval (boolAssign F α)
          (MvPolynomial.bind₁ (mod2Subst F n) (clausePoly F c₀) - clausePoly F c') = 0 := fun α => by
      rw [map_sub, mod2Subst_bind_clause_eval, eval_clausePoly]
      dsimp only [c₀, c']
      rw [mod2_forbClause_eval_eq, sub_self]
    have hdeg_diff : polyDeg (MvPolynomial.bind₁ (mod2Subst F n) (clausePoly F c₀) - clausePoly F c') ≤ 8 :=
      polyDeg_sub_le (le_trans (hbind_deg c₀) (hc₀_len ▸ hS8))
        (le_trans (polyDeg_clausePoly_le F c') (hc'_len ▸ hS8))
    have hder_diff := pcDerives_mono (max_le hdeg_diff (by decide))
      (pcDerives_of_eval_bool_zero ((expanderMod2CNF n).map (clausePoly F)) _ hdiff0)
    have hder_c' : PCDerivesAtDeg F ((expanderMod2CNF n).map (clausePoly F)) 8 (clausePoly F c') :=
      pcDerives_axiom_mem (List.mem_map.mpr ⟨c', hc'_in, rfl⟩)
        (le_trans (polyDeg_clausePoly_le F c') (hc'_len ▸ hS8))
    have hadd := pcDerives_add hder_diff hder_c'
    rwa [sub_add_cancel] at hadd

/-- `PC_F` & `PCR_F` linear degree lower bound on `cspToCNF (expanderMod2CSP n)` for any field `F`
with `(2 : F) ≠ 0` and `n ≥ 30804`. -/
theorem expanderMod2CSP_pc_pcr_deg_lb {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    {n : Nat} (hn : 30804 ≤ n) :
    (∀ π : PCProof F ((cspToCNF (expanderMod2CSP n)).map (clausePoly F)),
      (n / 604) / 3 - 2 ≤ π.deg) ∧
    (∀ π : PCRProof F (cspToCNF (expanderMod2CSP n)),
      (n / 604) / 3 - 2 ≤ π.deg) := by
  have hn0 : n ≠ 0 := by omega
  have hbool : ∀ w, PCDerivesAtDeg F ((expanderMod2CNF n).map (clausePoly F)) 2
      (mod2Subst F n w ^ 2 - mod2Subst F n w) := fun w => by
    refine pcDerives_mono ?_ (pcDerives_of_eval_bool_zero _ _ fun α => ?_)
    · have h1 : polyDeg (mod2Subst F n w ^ 2 - mod2Subst F n w) ≤ 2 := by
        refine polyDeg_sub_le ?_ (le_trans (mod2Subst_deg_le F n w) (Nat.le_succ 1))
        have hp := MvPolynomial.totalDegree_pow (mod2Subst F n w) 2
        have hw := mod2Subst_deg_le F n w
        dsimp only [polyDeg] at hw ⊢; exact le_trans hp (by simpa using Nat.mul_le_mul_left 2 hw)
      exact max_le h1 (le_refl 2)
    · rw [map_sub, map_pow, mod2Subst_eval]; split_ifs <;> ring
  have hpc : ∀ π : PCProof F ((cspToCNF (expanderMod2CSP n)).map (clausePoly F)),
      (n / 604) / 3 - 2 ≤ π.deg := by
    intro π
    obtain ⟨π', hdeg'⟩ := pc_subst_deg_le (mod2Subst F n) (mod2Subst_deg_le F n)
      (mod2_axiom_derives hn0) hbool π
    have hlb := (expanderMod2CNF_pcr_lower_bound h2 hn).1 π'
    rw [show max (max 8 2) (1 * π.deg + 1) = max 8 (π.deg + 1) by omega] at hdeg'
    omega
  refine ⟨hpc, fun π => ?_⟩
  obtain ⟨π', hdeg_le, _⟩ := pcr_to_pc (fun _ : Fin (n * 2) => (0 : Fin 1)) π
  exact Nat.le_trans (hpc π') hdeg_le

private noncomputable def mod3Subst (F : Type) [CommRing F] (n : Nat)
    (w : Fin (n * 3)) : MvPolynomial (Fin (2 * n)) F :=
  let jv := decodeHomVar (by decide : 0 < 3) w
  if jv.2.val = 0 then 1 - MvPolynomial.X (mod3VarU jv.1) - MvPolynomial.X (mod3VarV jv.1)
  else if jv.2.val = 1 then MvPolynomial.X (mod3VarU jv.1)
  else MvPolynomial.X (mod3VarV jv.1)

private theorem mod3Subst_cspVar {F : Type} [CommRing F] {n : Nat} (j : Fin n) (a : Fin 3) :
    mod3Subst F n (cspVar j a) =
      if a.val = 0 then 1 - MvPolynomial.X (mod3VarU j) - MvPolynomial.X (mod3VarV j)
      else if a.val = 1 then MvPolynomial.X (mod3VarU j)
      else MvPolynomial.X (mod3VarV j) := by
  dsimp only [mod3Subst]; rw [decodeHomVar_cspVar]

private theorem mod3Subst_deg_le (F : Type) [CommRing F] (n : Nat) (w : Fin (n * 3)) :
    polyDeg (mod3Subst F n w) ≤ 1 := by
  dsimp only [mod3Subst]
  split_ifs
  · exact polyDeg_sub_le (polyDeg_sub_le (by simp [polyDeg]) (polyDeg_X_le _)) (polyDeg_X_le _)
  · exact polyDeg_X_le _
  · exact polyDeg_X_le _

private theorem mod3_excl_mem {F : Type} [CommRing F] {n : Nat} (hn0 : n ≠ 0) (j : Fin n) :
    (MvPolynomial.X (mod3VarU j) * MvPolynomial.X (mod3VarV j) :
      MvPolynomial (Fin (2 * n)) F) ∈ (expanderMod3CNF n).map (clausePoly F) := by
  have hcl : mod3ExclClause j ∈ expanderMod3CNF n := by
    simp only [expanderMod3CNF, hn0, ↓reduceIte, mod3LinearSystemCNF]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
  have hcp : clausePoly F (mod3ExclClause j) =
      MvPolynomial.X (mod3VarU j) * MvPolynomial.X (mod3VarV j) := by
    simp [mod3ExclClause, clausePoly, litPoly]
  rw [← hcp]; exact List.mem_map.mpr ⟨_, hcl, rfl⟩

private theorem mod3Subst_bool {F : Type} [CommRing F] {n : Nat} (hn0 : n ≠ 0) (w : Fin (n * 3)) :
    PCDerivesAtDeg F ((expanderMod3CNF n).map (clausePoly F)) 2
      (mod3Subst F n w ^ 2 - mod3Subst F n w) := by
  let ax3 := (expanderMod3CNF n).map (clausePoly F)
  dsimp only [mod3Subst]
  set jv := decodeHomVar (by decide : 0 < 3) w
  cases hv2 : jv.2.val with
  | zero =>
      let u : MvPolynomial (Fin (2 * n)) F := MvPolynomial.X (mod3VarU jv.1)
      let v : MvPolynomial (Fin (2 * n)) F := MvPolynomial.X (mod3VarV jv.1)
      have hid : (1 - u - v) ^ 2 - (1 - u - v) = (u ^ 2 - u) + (v ^ 2 - v) + (2 : F) • (u * v) := by
        rw [Algebra.smul_def, map_ofNat]; ring
      change PCDerivesAtDeg F ax3 2 ((1 - u - v) ^ 2 - (1 - u - v))
      rw [hid]
      exact pcDerives_add
        (pcDerives_add (pcDerives_bool ax3 (mod3VarU jv.1) (le_refl 2))
          (pcDerives_bool ax3 (mod3VarV jv.1) (le_refl 2)))
        (pcDerives_smul (2 : F)
          (pcDerives_axiom_mem (mod3_excl_mem hn0 jv.1) (polyDeg_X_mul_X_le _ _)))
  | succ k =>
      cases k
      · exact pcDerives_bool ax3 (mod3VarU jv.1) (le_refl 2)
      · exact pcDerives_bool ax3 (mod3VarV jv.1) (le_refl 2)

private theorem mod3_domClause_derives {F : Type} [CommRing F] {n : Nat} (hn0 : n ≠ 0) (j : Fin n) :
    PCDerivesAtDeg F ((expanderMod3CNF n).map (clausePoly F)) 16
      (MvPolynomial.bind₁ (mod3Subst F n)
        (clausePoly F ((List.finRange 3).map fun a => (⟨homVar j a, true⟩ : Lit (n * 3))))) := by
  let ax3 := (expanderMod3CNF n).map (clausePoly F)
  let u : MvPolynomial (Fin (2 * n)) F := MvPolynomial.X (mod3VarU j)
  let v : MvPolynomial (Fin (2 * n)) F := MvPolynomial.X (mod3VarV j)
  have hP0 : mod3Subst F n (cspVar j ⟨0, by decide⟩) = 1 - u - v := mod3Subst_cspVar j ⟨0, by decide⟩
  have hP1v : mod3Subst F n (cspVar j ⟨1, by decide⟩) = u := mod3Subst_cspVar j ⟨1, by decide⟩
  have hP2v : mod3Subst F n (cspVar j ⟨2, by decide⟩) = v := mod3Subst_cspVar j ⟨2, by decide⟩
  have hfr3 : List.finRange 3 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by decide
  have h1m : ∀ a : Fin 3, MvPolynomial.bind₁ (mod3Subst F n) (litPoly F ⟨homVar j a, true⟩) =
      1 - mod3Subst F n (cspVar j a) := fun a => by
    simp only [litPoly, ↓reduceIte, map_sub, map_one, MvPolynomial.bind₁_X_right]
  have hid_uv : (1 - (1 - u - v)) * ((1 - u) * (1 - v)) =
      ((-1 : F) • (u ^ 2 - u) + (-1 : F) • (v ^ 2 - v)) + (u + v - 2) * (u * v) := by
    simp only [neg_smul, one_smul]; ring
  rw [hfr3, List.map_cons, List.map_cons, List.map_cons, List.map_nil]
  dsimp only [clausePoly]
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_cons, List.prod_cons, List.prod_nil, mul_one,
    map_mul, map_mul, h1m, h1m, h1m, hP0, hP1v, hP2v, hid_uv]
  have hlin_deg : polyDeg (u + v - 2) ≤ 1 := by
    refine polyDeg_sub_le (polyDeg_add_le (polyDeg_X_le _) (polyDeg_X_le _)) ?_
    dsimp only [polyDeg]
    rw [show (2 : MvPolynomial (Fin (2 * n)) F) = MvPolynomial.C 2 from (map_ofNat _ 2).symm,
      MvPolynomial.totalDegree_C]
    exact Nat.zero_le 1
  refine pcDerives_add
    (pcDerives_lincomb (-1 : F) (-1 : F)
      (pcDerives_bool ax3 (mod3VarU j) (by decide))
      (pcDerives_bool ax3 (mod3VarV j) (by decide)))
    (pcDerives_mul_poly (u + v - 2) (by decide : 2 ≤ 16)
      (le_trans (Nat.add_le_add hlin_deg (polyDeg_X_mul_X_le _ _)) (by decide))
      (pcDerives_axiom_mem (mod3_excl_mem hn0 j) (polyDeg_X_mul_X_le _ _)))

private theorem mod3_uniqClause_derives {F : Type} [CommRing F] {n : Nat} (hn0 : n ≠ 0)
    (j : Fin n) {a₀ b₀ : Fin 3} (hne : a₀ ≠ b₀) :
    PCDerivesAtDeg F ((expanderMod3CNF n).map (clausePoly F)) 16
      (MvPolynomial.bind₁ (mod3Subst F n)
        (clausePoly F [⟨homVar j a₀, false⟩, ⟨homVar j b₀, false⟩])) := by
  let ax3 := (expanderMod3CNF n).map (clausePoly F)
  let u : MvPolynomial (Fin (2 * n)) F := MvPolynomial.X (mod3VarU j)
  let v : MvPolynomial (Fin (2 * n)) F := MvPolynomial.X (mod3VarV j)
  have hP0 : mod3Subst F n (cspVar j ⟨0, by decide⟩) = 1 - u - v := mod3Subst_cspVar j ⟨0, by decide⟩
  have hP1v : mod3Subst F n (cspVar j ⟨1, by decide⟩) = u := mod3Subst_cspVar j ⟨1, by decide⟩
  have hP2v : mod3Subst F n (cspVar j ⟨2, by decide⟩) = v := mod3Subst_cspVar j ⟨2, by decide⟩
  rw [show MvPolynomial.bind₁ (mod3Subst F n)
      (clausePoly F [⟨homVar j a₀, false⟩, ⟨homVar j b₀, false⟩]) =
      mod3Subst F n (cspVar j a₀) * mod3Subst F n (cspVar j b₀) from by
    simp [clausePoly, litPoly, cspVar]]
  have hid_u : (1 - u - v) * u = (-1 : F) • (u ^ 2 - u) + (-1 : F) • (u * v) := by
    simp only [neg_smul, one_smul]; ring
  have hid_v : (1 - u - v) * v = (-1 : F) • (v ^ 2 - v) + (-1 : F) • (u * v) := by
    simp only [neg_smul, one_smul]; ring
  have h01 : PCDerivesAtDeg F ax3 16
      (mod3Subst F n (cspVar j ⟨0, by decide⟩) * mod3Subst F n (cspVar j ⟨1, by decide⟩)) := by
    rw [hP0, hP1v, hid_u]
    exact pcDerives_lincomb (-1 : F) (-1 : F)
      (pcDerives_bool ax3 (mod3VarU j) (by decide))
      (pcDerives_axiom_mem (mod3_excl_mem hn0 j) (le_trans (polyDeg_X_mul_X_le _ _) (by decide)))
  have h02 : PCDerivesAtDeg F ax3 16
      (mod3Subst F n (cspVar j ⟨0, by decide⟩) * mod3Subst F n (cspVar j ⟨2, by decide⟩)) := by
    rw [hP0, hP2v, hid_v]
    exact pcDerives_lincomb (-1 : F) (-1 : F)
      (pcDerives_bool ax3 (mod3VarV j) (by decide))
      (pcDerives_axiom_mem (mod3_excl_mem hn0 j) (le_trans (polyDeg_X_mul_X_le _ _) (by decide)))
  have h12 : PCDerivesAtDeg F ax3 16
      (mod3Subst F n (cspVar j ⟨1, by decide⟩) * mod3Subst F n (cspVar j ⟨2, by decide⟩)) := by
    rw [hP1v, hP2v]
    exact pcDerives_axiom_mem (mod3_excl_mem hn0 j) (le_trans (polyDeg_X_mul_X_le _ _) (by decide))
  fin_cases a₀ <;> fin_cases b₀ <;> dsimp only
  · exact absurd rfl hne
  · exact h01
  · exact h02
  · rw [mul_comm (mod3Subst F n _) (mod3Subst F n _)]; exact h01
  · exact absurd rfl hne
  · exact h12
  · rw [mul_comm (mod3Subst F n _) (mod3Subst F n _)]; exact h02
  · rw [mul_comm (mod3Subst F n _) (mod3Subst F n _)]; exact h12
  · exact absurd rfl hne

private theorem mod3_forbClause_mem (n : Nat) (hn0 : n ≠ 0) (i : Fin (2 * n))
    (τ : Fin (rowSupport (explicitExpanderMat n) i).length → Fin 3)
    (hτ : (linRel 3 (rowSupport (explicitExpanderMat n) i).length
      ⟨(expanderMod3RHS n i).val, ZMod.val_lt _⟩).holds τ = false) :
    forbidMod3TupleClause (rowSupport (explicitExpanderMat n) i)
      ((List.finRange (rowSupport (explicitExpanderMat n) i).length).map fun k =>
        ((τ k).val : ZMod 3)) ∈ expanderMod3CNF n := by
  let S := rowSupport (explicitExpanderMat n) i
  let τL : List (ZMod 3) := (List.finRange S.length).map fun k => ((τ k).val : ZMod 3)
  simp only [expanderMod3CNF, hn0, ↓reduceIte, mod3LinearSystemCNF]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩)
  refine List.mem_map.mpr ⟨τL, List.mem_filter.mpr ⟨(mem_allZMod3Tuples_iff τL).mpr (by
      dsimp only [τL]; rw [List.length_map, List.length_finRange]), ?_⟩, rfl⟩
  dsimp only [linRel] at hτ
  rw [decide_eq_false_iff_not] at hτ
  refine decide_eq_true fun heq => hτ ?_
  have hsum_eq : τL.sum = (finSumNat τ : ZMod 3) := by
    dsimp only [τL, finSumNat]
    have hgen : ∀ l : List (Fin S.length),
        (l.map fun k => ((τ k).val : ZMod 3)).sum = ((l.map fun k => (τ k).val).sum : ZMod 3) := by
      intro l; induction l with
      | nil => simp
      | cons k ks ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add, ih]
    exact hgen (List.finRange S.length)
  rw [hsum_eq] at heq
  have hval := congrArg ZMod.val heq
  rwa [ZMod.val_natCast] at hval

private theorem mod3_forbClause_tel {F : Type} [CommRing F] {n : Nat} (hn0 : n ≠ 0)
    (js : List (Fin n)) (ts : List (Fin 3)) (hlen : js.length = ts.length) :
    let ax3 := (expanderMod3CNF n).map (clausePoly F)
    let pA := (List.zipWith (fun j a => mod3Subst F n (cspVar j a)) js ts).prod
    let pB := clausePoly F (forbidMod3TupleClause js (ts.map fun a => (a.val : ZMod 3)))
    polyDeg pA ≤ js.length ∧ polyDeg pB ≤ 2 * js.length ∧
      PCDerivesAtDeg F ax3 (max 2 (2 * js.length)) (pA - pB) := by
  let ax3 := (expanderMod3CNF n).map (clausePoly F)
  induction js generalizing ts with
  | nil =>
      cases ts with
      | nil =>
          refine ⟨by simp [polyDeg], by simp [forbidMod3TupleClause, clausePoly, polyDeg], ?_⟩
          simp [forbidMod3TupleClause, clausePoly, pcDerives_zero]
      | cons _ _ => simp at hlen
  | cons j rest ih =>
      cases ts with
      | nil => simp at hlen
      | cons a as =>
          obtain ⟨hdA, hdB, hder_tl⟩ := ih as (by simpa using hlen)
          have hA1 : polyDeg (mod3Subst F n (cspVar j a)) ≤ 1 := mod3Subst_deg_le F n _
          have hB_eq : clausePoly F (forbidMod3TupleClause (j :: rest)
              ((a :: as).map fun x => (x.val : ZMod 3))) =
              clausePoly F (forbidMod3StateLits j (a.val : ZMod 3)) *
              clausePoly F (forbidMod3TupleClause rest (as.map fun x => (x.val : ZMod 3))) := by
            simp [forbidMod3TupleClause, clausePoly, List.map_append, List.prod_append]
          have hB1 : polyDeg (clausePoly F (forbidMod3StateLits j (a.val : ZMod 3))) ≤ 2 := by
            refine le_trans (polyDeg_clausePoly_le F _) ?_
            dsimp only [forbidMod3StateLits]; split_ifs <;> simp
          have hA_deg : polyDeg ((List.zipWith (fun j a => mod3Subst F n (cspVar j a))
              (j :: rest) (a :: as)).prod) ≤ (j :: rest).length := by
            simp only [List.zipWith_cons_cons, List.prod_cons, List.length_cons]
            have hm := MvPolynomial.totalDegree_mul (mod3Subst F n (cspVar j a))
              (List.zipWith (fun j a => mod3Subst F n (cspVar j a)) rest as).prod
            dsimp only [polyDeg] at hA1 hdA ⊢; omega
          have hB_deg : polyDeg (clausePoly F (forbidMod3TupleClause (j :: rest)
              ((a :: as).map fun x => (x.val : ZMod 3)))) ≤ 2 * (j :: rest).length := by
            rw [hB_eq, List.length_cons]
            have hm := MvPolynomial.totalDegree_mul
              (clausePoly F (forbidMod3StateLits j (a.val : ZMod 3)))
              (clausePoly F (forbidMod3TupleClause rest (as.map fun x => (x.val : ZMod 3))))
            dsimp only [polyDeg] at hB1 hdB ⊢; omega
          refine ⟨hA_deg, hB_deg, ?_⟩
          have hdiff_hd : PCDerivesAtDeg F ax3 2
              (mod3Subst F n (cspVar j a) - clausePoly F (forbidMod3StateLits j (a.val : ZMod 3))) ∧
              polyDeg (mod3Subst F n (cspVar j a) -
                clausePoly F (forbidMod3StateLits j (a.val : ZMod 3))) ≤ 2 := by
            fin_cases a
            · have hst : clausePoly F (forbidMod3StateLits j ((0 : Nat) : ZMod 3)) =
                  (1 - MvPolynomial.X (mod3VarU j)) * (1 - MvPolynomial.X (mod3VarV j)) := by
                simp [forbidMod3StateLits, clausePoly, litPoly]
              simp only [mod3Subst_cspVar, hst, ↓reduceIte]
              have hid : ((1 - MvPolynomial.X (mod3VarU j) - MvPolynomial.X (mod3VarV j)) -
                  (1 - MvPolynomial.X (mod3VarU j)) * (1 - MvPolynomial.X (mod3VarV j)) :
                    MvPolynomial (Fin (2 * n)) F) =
                  (-1 : F) • (MvPolynomial.X (mod3VarU j) * MvPolynomial.X (mod3VarV j)) := by
                simp only [neg_smul, one_smul]; ring
              rw [hid]
              exact ⟨pcDerives_smul (-1 : F) (pcDerives_axiom_mem (mod3_excl_mem hn0 j)
                (polyDeg_X_mul_X_le _ _)),
                le_trans (MvPolynomial.totalDegree_smul_le _ _) (polyDeg_X_mul_X_le _ _)⟩
            · have hst : clausePoly F (forbidMod3StateLits j ((1 : Nat) : ZMod 3)) =
                  MvPolynomial.X (mod3VarU j) := by
                have h10 : (1 : ZMod 3) ≠ 0 := by decide
                simp [forbidMod3StateLits, h10, clausePoly, litPoly]
              simp only [mod3Subst_cspVar, hst, Nat.one_ne_zero, ↓reduceIte, sub_self]
              exact ⟨pcDerives_zero ax3 2, by simp [polyDeg]⟩
            · have hst : clausePoly F (forbidMod3StateLits j ((2 : Nat) : ZMod 3)) =
                  MvPolynomial.X (mod3VarV j) := by
                have h20 : (2 : ZMod 3) ≠ 0 := by decide
                have h21 : (2 : ZMod 3) ≠ 1 := by decide
                simp [forbidMod3StateLits, h20, h21, clausePoly, litPoly]
              simp only [mod3Subst_cspVar, hst, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
                ↓reduceIte, sub_self]
              exact ⟨pcDerives_zero ax3 2, by simp [polyDeg]⟩
          simp only [List.zipWith_cons_cons, List.prod_cons]
          rw [hB_eq]
          set pA_tl := (List.zipWith (fun j a => mod3Subst F n (cspVar j a)) rest as).prod
          set pB_tl := clausePoly F (forbidMod3TupleClause rest (as.map fun x => (x.val : ZMod 3)))
          rw [show mod3Subst F n (cspVar j a) * pA_tl -
              clausePoly F (forbidMod3StateLits j (a.val : ZMod 3)) * pB_tl =
              pB_tl * (mod3Subst F n (cspVar j a) -
                clausePoly F (forbidMod3StateLits j (a.val : ZMod 3))) +
              mod3Subst F n (cspVar j a) * (pA_tl - pB_tl) from by ring]
          have htl_diff_deg : polyDeg (pA_tl - pB_tl) ≤ 2 * rest.length :=
            polyDeg_sub_le (by omega) hdB
          refine pcDerives_add
            (pcDerives_mul_poly pB_tl (le_max_left 2 _)
              (by rw [List.length_cons]; have := hdiff_hd.2; omega) hdiff_hd.1)
            (pcDerives_mul_poly (mod3Subst F n (cspVar j a))
              (by simp only [List.length_cons]; omega)
              (by rw [List.length_cons]; omega) hder_tl)

private theorem mod3_axiom_derives {F : Type} [Field F] {n : Nat} (hn0 : n ≠ 0) :
    ∀ f ∈ (cspToCNF (expanderMod3CSP n)).map (clausePoly F),
      PCDerivesAtDeg F ((expanderMod3CNF n).map (clausePoly F)) 16
        (MvPolynomial.bind₁ (mod3Subst F n) f) := by
  intro f hf
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
  dsimp only [cspToCNF, homCNF] at hc
  rcases List.mem_append.mp hc with hdom_uniq | hforb
  · rcases List.mem_append.mp hdom_uniq with hdom | huniq
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hdom
      exact mod3_domClause_derives hn0 j
    · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp huniq
      obtain ⟨a₀, _, ha₀⟩ := List.mem_flatMap.mp hj
      obtain ⟨b₀, hb₀_f, rfl⟩ := List.mem_map.mp ha₀
      exact mod3_uniqClause_derives hn0 j (of_decide_eq_true (List.mem_filter.mp hb₀_f).2)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hforb
    dsimp only [cspToRelHom] at ht
    obtain ⟨con, hcon, ht_con⟩ := List.mem_flatMap.mp ht
    simp only [expanderMod3CSP, hn0, ↓reduceDIte] at hcon
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hcon
    obtain ⟨τ, hτ_f, rfl⟩ := List.mem_map.mp ht_con
    let S := rowSupport (explicitExpanderMat n) i
    have hS8 : S.length ≤ 8 := rowSupport_expMat_le_8 n i
    let τ' : Fin S.length → Fin 3 := τ
    let τL : List (ZMod 3) := (List.finRange S.length).map fun k => ((τ' k).val : ZMod 3)
    let c' : Clause (2 * n) := forbidMod3TupleClause S τL
    have hc'_in : c' ∈ expanderMod3CNF n := mod3_forbClause_mem n hn0 i τ (by
      have hb := (List.mem_filter.mp hτ_f).2
      exact Bool.eq_false_iff.mpr fun h => by
        have ht' : (linRel 3 S.length ⟨(expanderMod3RHS n i).val, ZMod.val_lt _⟩).holds τ = true := h
        rw [ht'] at hb; cases hb)
    let ts : List (Fin 3) := (List.finRange S.length).map τ'
    have hts_len : S.length = ts.length := by rw [List.length_map, List.length_finRange]
    obtain ⟨_, hdB, hder_sub⟩ := mod3_forbClause_tel (F := F) hn0 S ts hts_len
    have hbind_eq : MvPolynomial.bind₁ (mod3Subst F n)
        (clausePoly F (((List.finRange S.length).map fun k => (S[k.val], τ' k)).map
          fun p => (⟨homVar p.1 p.2, false⟩ : Lit (n * 3)))) =
        (List.zipWith (fun j a => mod3Subst F n (cspVar j a)) S ts).prod := by
      have hlist : (((List.finRange S.length).map fun k => (S[k.val], τ' k)).map
          fun p => (⟨homVar p.1 p.2, false⟩ : Lit (n * 3))).map
            (fun l => MvPolynomial.bind₁ (mod3Subst F n) (litPoly F l)) =
          List.zipWith (fun j a => mod3Subst F n (cspVar j a)) S ts :=
        List.ext_getElem (by rw [List.length_zipWith]; simp [ts])
          (fun k _ _ => by simp [ts, litPoly, cspVar])
      dsimp only [clausePoly]; rw [map_list_prod, List.map_map, ← hlist]; rfl
    have hts_map : ts.map (fun a => (a.val : ZMod 3)) = τL := by
      dsimp only [ts, τL]; rw [List.map_map]; rfl
    rw [hts_map] at hdB hder_sub
    have hder_c' : PCDerivesAtDeg F ((expanderMod3CNF n).map (clausePoly F)) 16 (clausePoly F c') :=
      pcDerives_axiom_mem (List.mem_map.mpr ⟨c', hc'_in, rfl⟩) (by dsimp only [c']; omega)
    have hder_sub16 : PCDerivesAtDeg F ((expanderMod3CNF n).map (clausePoly F)) 16
        ((List.zipWith (fun j a => mod3Subst F n (cspVar j a)) S ts).prod - clausePoly F c') :=
      pcDerives_mono (by omega : max 2 (2 * S.length) ≤ 16) hder_sub
    have hadd := pcDerives_add hder_sub16 hder_c'
    rw [sub_add_cancel, ← hbind_eq] at hadd
    exact hadd

/-- `PC_F` & `PCR_F` linear degree lower bound on `cspToCNF (expanderMod3CSP n)` for any field `F`
with `(3 : F) ≠ 0` and `n ≥ 32616`. -/
theorem expanderMod3CSP_pc_pcr_deg_lb {F : Type} [Field F] (h3 : (3 : F) ≠ 0)
    {n : Nat} (hn : 32616 ≤ n) :
    (∀ π : PCProof F ((cspToCNF (expanderMod3CSP n)).map (clausePoly F)),
      (n / 604) / 3 - 2 ≤ π.deg) ∧
    (∀ π : PCRProof F (cspToCNF (expanderMod3CSP n)),
      (n / 604) / 3 - 2 ≤ π.deg) := by
  have hn0 : n ≠ 0 := by omega
  have hpc : ∀ π : PCProof F ((cspToCNF (expanderMod3CSP n)).map (clausePoly F)),
      (n / 604) / 3 - 2 ≤ π.deg := by
    intro π
    obtain ⟨π', hdeg'⟩ := pc_subst_deg_le (mod3Subst F n) (mod3Subst_deg_le F n)
      (mod3_axiom_derives hn0) (mod3Subst_bool hn0) π
    have hlb := (expanderMod3CNF_pcr_lower_bound h3 (by omega : 30804 ≤ n)).1 π'
    rw [show max (max 16 2) (1 * π.deg + 1) = max 16 (π.deg + 1) by omega] at hdeg'
    omega
  refine ⟨hpc, fun π => ?_⟩
  obtain ⟨π', hdeg_le, _⟩ := pcr_to_pc (fun _ : Fin (n * 3) => (0 : Fin 1)) π
  exact Nat.le_trans (hpc π') hdeg_le

private theorem cnfMaxLen_cspToCNF_le {d n : Nat} {Γ : RelTemplate d} (I : CSPInstance Γ n) :
    cnfMaxLen (cspToCNF I) ≤ max d (max 2 Γ.maxArity) :=
  list_foldl_max_le List.length (cspToCNF I) 0 _ (Nat.zero_le _) (cspToCNF_clause_len_le I)

private theorem linTemplate_maxArity_le (p k : Nat) : (linTemplate p k).maxArity ≤ k := by
  refine list_foldl_max_le RelSymbol.arity _ 0 k (Nat.zero_le _) fun R hR => ?_
  dsimp only [linTemplate] at hR
  obtain ⟨r, hr, hR'⟩ := List.mem_flatMap.mp hR
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hR'
  exact Nat.lt_succ_iff.mp (List.mem_range.mp hr)

private theorem cnfSize_cspToCNF_expanderMod_le (p C_s n : Nat) (hp : 1 ≤ p)
    (I : ∀ m, CSPInstance (linTemplate p 8) m)
    (hcon : (I n).constraints.length ≤ 2 * n + 1)
    (hCs : (2 * p ^ 8 + 1 + p * p) * 9 ≤ C_s) (hdp : p ≤ 8) :
    cnfSize (cspToCNF (I n)) ≤ C_s * (n + 2) := by
  have hma : (linTemplate p 8).maxArity ≤ 8 := linTemplate_maxArity_le p 8
  have hlen := cspToCNF_length_le hp (I n)
  have hcl_le : ∀ c ∈ cspToCNF (I n), c.length + 1 ≤ 9 := fun c hc => by
    have h1 := cspToCNF_clause_len_le (I n) c hc
    have h2 : max p (max 2 (linTemplate p 8).maxArity) ≤ 8 :=
      Nat.max_le.mpr ⟨hdp, Nat.max_le.mpr ⟨by decide, hma⟩⟩
    omega
  have hp_pow : p ^ (linTemplate p 8).maxArity ≤ p ^ 8 := Nat.pow_le_pow_right hp hma
  have hcnt : (cspToCNF (I n)).length ≤ (2 * n + 1) * p ^ 8 + n + n * p * p := by
    have hmul := Nat.mul_le_mul hcon hp_pow
    rw [← Nat.mul_assoc] at hlen
    omega
  have hlin : ((2 * n + 1) * p ^ 8 + n + n * p * p) * 9 =
      ((2 * p ^ 8 + 1 + p * p) * 9) * n + p ^ 8 * 9 := by ring
  have h1 : ((2 * p ^ 8 + 1 + p * p) * 9) * n ≤ C_s * n := Nat.mul_le_mul_right n hCs
  have h2 : p ^ 8 * 9 ≤ C_s * 2 := by omega
  calc cnfSize (cspToCNF (I n))
      ≤ (cspToCNF (I n)).length * 9 := cnfSize_le 9 (cspToCNF (I n)) hcl_le
    _ ≤ ((2 * n + 1) * p ^ 8 + n + n * p * p) * 9 := Nat.mul_le_mul_right 9 hcnt
    _ ≤ C_s * (n + 2) := by rw [hlin, Nat.mul_add]; exact Nat.add_le_add h1 h2

private theorem expanderMod_pcr_lb_of_deg {F : Type} [Field F] (d C0 n : Nat)
    (hd : d = 2 ∨ d = 3) (hC0 : 2 * 3624 * 3624 * 24 ≤ C0)
    (I : ∀ m, CSPInstance (linTemplate d 8) m)
    (hmin : C0 ≤ n → ∀ π : PCRProof F (cspToCNF (I n)), (n / 604) / 3 - 2 ≤ π.deg)
    (hml : cnfMaxLen (cspToCNF (I n)) ≤ 8) (hn : C0 ≤ n)
    (π : PCRProof F (cspToCNF (I n))) :
    n / C0 < π.deg ∧ 2 ^ (n / C0) ≤ π.size := by
  have hq : n / 3624 ≤ (n / 604) / 3 - 2 - 9 := by
    rw [Nat.div_div_eq_div_mul]; omega
  have hdiv := div_sq_over_linear_ge_two (n := n) (A := 3624) (B := 24) (by decide) (by decide)
    (by omega)
  have hpcr_div : n / C0 ≤ ((n / 604) / 3 - 2 - 9) ^ 2 / (8 * (n * 3)) := by
    refine le_trans (Nat.div_le_div_left hC0 (by decide)) (le_trans hdiv ?_)
    rw [show 8 * (n * 3) = 24 * n by ring]
    exact Nat.div_le_div_right (Nat.pow_le_pow_left hq 2)
  have hips := pcr_degree_to_monomial_size_lb (hmin hn) π
  have hdiv_C0 : n / C0 ≤ n / (2 * 3624 * 3624 * 24) := Nat.div_le_div_left hC0 (by decide)
  have hd_pos : 0 < d := by rcases hd with rfl | rfl <;> decide
  have hexp : n / C0 ≤ (((n / 604) / 3 - 2) - (cnfMaxLen (cspToCNF (I n)) + 1)) ^ 2 /
      (8 * (n * d)) := by
    have hsub : (n / 604) / 3 - 2 - 9 ≤
        ((n / 604) / 3 - 2) - (cnfMaxLen (cspToCNF (I n)) + 1) := by omega
    have hden : 8 * (n * d) ≤ 8 * (n * 3) := by rcases hd with rfl | rfl <;> omega
    have hnd_pos : 0 < 8 * (n * d) := Nat.mul_pos (by decide) (Nat.mul_pos (by omega) hd_pos)
    exact le_trans hpcr_div (le_trans (Nat.div_le_div_left hden hnd_pos)
      (Nat.div_le_div_right (Nat.pow_le_pow_left hsub 2)))
  exact ⟨Nat.lt_of_lt_of_le (by omega) (hmin hn π),
    Nat.le_trans (Nat.pow_le_pow_right (by decide) hexp) hips⟩

private theorem pc_algNS_exp_lb_of_pcr {F : Type} [Field F] {d C0 C_s : Nat}
    (hC0 : 1 ≤ C0) (I : ∀ n, CSPInstance (linTemplate d 8) n)
    (hsize : ∀ n, cnfSize (cspToCNF (I n)) ≤ C_s * (n + 2))
    (hpcr : ∀ n, C0 ≤ n → ∀ π : PCRProof F (cspToCNF (I n)), 2 ^ (n / C0) ≤ π.size) :
    ∃ C_F : Nat, 1 ≤ C_F ∧ ∀ n : Nat, C_F ≤ n →
      (∀ π : PCProof F ((cspToCNF (I n)).map (clausePoly F)), 2 ^ (n / C_F) ≤ π.size) ∧
      (∀ π : AlgNSRefutation F ((cspToCNF (I n)).map (clausePoly F)), 2 ^ (n / C_F) ≤ π.size) := by
  obtain ⟨C_pc, hC_pc, hpc⟩ := exp_lb_of_pSimulates (pcr_p_simulates_pc F)
    (fun n => n * d) (fun n => cspToCNF (I n)) (C_v := d) (C_s := C_s) hC0
    (fun n => by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left d (Nat.le_add_right n 2)) hsize hpcr
  obtain ⟨C_ns, hC_ns, hns⟩ := exp_lb_of_pSimulates (pcr_p_simulates_algNS F)
    (fun n => n * d) (fun n => cspToCNF (I n)) (C_v := d) (C_s := C_s) hC0
    (fun n => by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left d (Nat.le_add_right n 2)) hsize hpcr
  refine ⟨max C_pc C_ns, le_trans hC_pc (le_max_left _ _), fun n hn =>
    ⟨fun π => le_trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left (le_max_left _ _) hC_pc))
        (hpc n (le_trans (le_max_left _ _) hn) π),
     fun π => le_trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left (le_max_right _ _) hC_ns))
        (hns n (le_trans (le_max_right _ _) hn) π)⟩⟩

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
  have hC0_ge : 2 * 3624 * 3624 * 24 ≤ C0 := by decide
  have hma2 : (linTemplate 2 8).maxArity ≤ 8 := linTemplate_maxArity_le 2 8
  have hma3 : (linTemplate 3 8).maxArity ≤ 8 := linTemplate_maxArity_le 3 8
  have hpcr2 : ∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ n : Nat, C0 ≤ n →
      ∀ π : PCRProof F (cspToCNF (expanderMod2CSP n)), n / C0 < π.deg ∧ 2 ^ (n / C0) ≤ π.size :=
    fun F _ h2 n hn π => expanderMod_pcr_lb_of_deg 2 C0 n (Or.inl rfl) hC0_ge expanderMod2CSP
      (fun hn' => (expanderMod2CSP_pc_pcr_deg_lb h2 (by dsimp only [C0] at hn'; omega)).2)
      (le_trans (cnfMaxLen_cspToCNF_le _) (Nat.max_le.mpr ⟨by decide, Nat.max_le.mpr ⟨by decide, hma2⟩⟩))
      hn π
  have hpcr3 : ∀ (F : Type) [Field F], (3 : F) ≠ 0 → ∀ n : Nat, C0 ≤ n →
      ∀ π : PCRProof F (cspToCNF (expanderMod3CSP n)), n / C0 < π.deg ∧ 2 ^ (n / C0) ≤ π.size :=
    fun F _ h3 n hn π => expanderMod_pcr_lb_of_deg 3 C0 n (Or.inr rfl) hC0_ge expanderMod3CSP
      (fun hn' => (expanderMod3CSP_pc_pcr_deg_lb h3 (by dsimp only [C0] at hn'; omega)).2)
      (le_trans (cnfMaxLen_cspToCNF_le _) (Nat.max_le.mpr ⟨by decide, Nat.max_le.mpr ⟨by decide, hma3⟩⟩))
      hn π
  have hsize2 : ∀ n, cnfSize (cspToCNF (expanderMod2CSP n)) ≤ 6000 * (n + 2) := fun n =>
    cnfSize_cspToCNF_expanderMod_le 2 6000 n (by decide) expanderMod2CSP
      (by dsimp only [expanderMod2CSP]; split_ifs <;> simp) (by decide) (by decide)
  have hsize3 : ∀ n, cnfSize (cspToCNF (expanderMod3CSP n)) ≤ 120000 * (n + 2) := fun n =>
    cnfSize_cspToCNF_expanderMod_le 3 120000 n (by decide) expanderMod3CSP
      (by dsimp only [expanderMod3CSP]; split_ifs <;> simp) (by decide) (by decide)
  refine ⟨⟨C0, hC0_pos, fun n hn => ?_⟩,
    fun F _ h2 => pc_algNS_exp_lb_of_pcr hC0_pos expanderMod2CSP hsize2 (fun n hn π => (hpcr2 F h2 n hn π).2),
    fun F _ h3 => pc_algNS_exp_lb_of_pcr hC0_pos expanderMod3CSP hsize3 (fun n hn π => (hpcr3 F h3 n hn π).2)⟩
  have hcomb2 := sosPseudo_implies_unboundedWidth_dagRes_sa_sos_exp_lb (expanderMod2CSP n)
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

end PNP.MaltsevLinearCSPLowerBounds
