/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Raz10UniversalDepth4Parametrization
import PNP.Raz10BaurStrassenUArith
import PNP.IdealProofSystemAndValiant
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Raz (2010) Monomial-Coefficient Liftings, Explicit Elusive Map, & Unconditional Depth-`⌊d/3⌋` Bounds

This module completes the formalization of **Ran Raz's (2010)** arithmetic circuit lower-bound
program from *"Elusive Functions and Lower Bounds for Arithmetic Circuits"*, *Theory of Computing*
6(7):135–177 (2010), `doi:10.4086/toc.2010.v006a007`:

1. **Raz (2010) Lemma 4.1 Explicit Low-Degree Elusive Map (`Section RazLemma41`):**
   Defines the explicit degree-`5d` polynomial map `razModMap n d : PolyMap F (5 * d * n) (n * n)`,
   proves the line-retrievability Claim 4.3 (`raz_claim_4_3`), derives
   `(⌊n^{1+1/(2d)}⌋, d)`-elusiveness (`razModMap_elusive_of_params`, `raz_lemma_4_1`), and
   constructs an explicit multi-output circuit computing `razModMap n d` (`razModMapCircuit_spec`)
   that directly refutes `CutHypothesis` (`razModMap_refutes_cutHypothesis`).
2. **Monomial-Coefficient Liftings & Conditional `VP ≠ VNP` Reductions (`Section CoeffLiftAndCircuitLBs`):**
   Constructs `coeffLiftTuple`, `coeffLiftSelector` (`3n` variables), and `coeffLiftSingle` (`2n`
   variables), proves Raz Propositions 3.5, 3.7, 5.4, and 5.6 and Corollaries 3.8, 3.9, 5.7, and 5.8
   (`raz_prop_3_7_tuple`, `raz_prop_3_7`, `raz_cor_3_8`, `raz_prop_5_6`, `raz_cor_5_7`,
   `raz_cor_3_9_vpNeVNP_bridge`, `raz_cor_5_8_vpNeVNP_bridge`), and formally contrasts Raz's
   quadratic-to-linear variable compression against the linear selector polynomial
   (`coeffLift_contrasted_with_selectorPoly`).
3. **Division-Free Proposition 3.11 & Unconditional Explicit Depth-`⌊d/3⌋` Lower Bounds
   (`Section Prop311AndUnconditionalDepthLB`):**
   Proves `raz_prop_3_11` and `raz_prop_3_11_2n` over arbitrary fields `F` via field extensions
   `ι : F →+* G`, proves `infinite_algebraicClosure`, and establishes unconditional explicit
   superlinear bounded-depth arithmetic circuit lower bounds over **arbitrary** fields
   (`raz_cor_4_5_depth_d_tuple_lb`, `raz_cor_4_6_unconditional_depth_d_div_3_lb`).
-/

namespace PNP.Raz10ElusiveCoeffLiftAndDepthLB

open MvPolynomial
open scoped BigOperators
open PNP.BaurStrassenReverseGradientCore
open PNP.ElusivePolynomialMapsCore
open PNP.ElusivePolynomialMapsCore.PolyMap
open PNP.RazElusiveToCircuitLowerBounds
open PNP.RazElusiveExistenceAndDepthReduction
open PNP.IdealProofSystem
open PNP.Raz10CutObstructionAndNormalForms
open PNP.Raz10UniversalCircuitParametrization
open PNP.Raz10UniversalDepth4Parametrization
open PNP.Raz10BaurStrassenUArith
open PNP.VSBRDepthReduction

private theorem prod_monomial_one {σ K : Type} [CommSemiring K] {ι : Type} (s : Finset ι)
    (e : ι → σ →₀ ℕ) :
    (∏ i ∈ s, MvPolynomial.monomial (e i) (1 : K)) = MvPolynomial.monomial (∑ i ∈ s, e i) 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul_monomial,
        one_mul]

/-! ## Section 2: Raz (2010) Lemma 4.1 Explicit Low-Degree Elusive Map -/

section RazLemma41

/-- Modular column index `(a + (i + 1) * b) mod n` in `Fin n` for `p : Fin n × Fin n` and
layer `i : Fin d'`. -/
def razModCol {n d' : ℕ} (p : Fin n × Fin n) (i : Fin d') : Fin n :=
  ⟨(p.1.val + (i.val + 1) * p.2.val) % n,
    Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) p.1.isLt)⟩

/-- Raz's explicit degree-`5d` polynomial map `f : F^{5dn} → F^{n²}` (Section 4.1 of
`doi:10.4086/toc.2010.v006a007`): for `(a, b) ∈ Fin n × Fin n`, coordinate `(a, b)` is the
degree-`5d` monomial `∏_{i < 5d} x_{i, (a + (i + 1) b) mod n}`. -/
noncomputable def razModMap {F : Type} [Field F] (n d : ℕ) : PolyMap F (5 * d * n) (n * n) :=
  fun p => ∏ i : Fin (5 * d), MvPolynomial.X (finProdFinEquiv (i, razModCol (finProdFinEquiv.symm p) i))

/-- Every coordinate of `razModMap n d` has total degree at most `5 * d`. -/
theorem razModMap_degLE {F : Type} [Field F] (n d : ℕ) :
    (razModMap (F := F) n d).DegLE (5 * d) := by
  intro p
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ _i : Fin (5 * d), (MvPolynomial.X (R := F) _).totalDegree
      ≤ ∑ _i : Fin (5 * d), 1 := Finset.sum_le_sum fun _ _ => (MvPolynomial.totalDegree_X _).le
    _ = 5 * d := by simp

private def razModOutputWires {n d : ℕ} (p : Fin (n * n)) : List ℕ :=
  (List.finRange (5 * d)).map fun i => (finProdFinEquiv (i, razModCol (finProdFinEquiv.symm p) i)).val

private def foldProdGates {F : Type} {N : ℕ} (startIdx : ℕ) (acc : ℕ) :
    List ℕ → List (LinArithGate F N) × ℕ
  | [] => ([], acc)
  | u :: us =>
      let res := foldProdGates (startIdx + 1) startIdx us
      (.mul acc u :: res.1, res.2)

private theorem foldProdGates_length {F : Type} {N : ℕ} (startIdx acc : ℕ) (us : List ℕ) :
    (foldProdGates (F := F) (N := N) startIdx acc us).1.length = us.length := by
  induction us generalizing startIdx acc with
  | nil => rfl
  | cons u us ih => simp [foldProdGates, ih]

private theorem foldProdGates_valid {F : Type} {N : ℕ} (startIdx acc : ℕ) (us : List ℕ)
    (hacc : acc < startIdx) (hus : ∀ u ∈ us, u < startIdx) :
    linGatesValidFrom startIdx (foldProdGates (F := F) (N := N) startIdx acc us).1 = true ∧
      (foldProdGates (F := F) (N := N) startIdx acc us).2 < startIdx + us.length := by
  induction us generalizing startIdx acc with
  | nil => simp [foldProdGates, linGatesValidFrom, hacc]
  | cons u us ih =>
      have hu : u < startIdx := hus u List.mem_cons_self
      have hrest := ih (startIdx + 1) startIdx (Nat.lt_succ_self startIdx)
        (fun v hv => (hus v (List.mem_cons_of_mem u hv)).trans (Nat.lt_succ_self _))
      simp only [foldProdGates, linGatesValidFrom, Bool.and_eq_true, LinArithGate.valid,
        decide_eq_true_eq, List.length_cons]
      refine ⟨⟨⟨hacc, hu⟩, hrest.1⟩, ?_⟩
      omega

private def emitOutProd {F : Type} [One F] {N : ℕ} (startIdx : ℕ) :
    List ℕ → List (LinArithGate F N) × ℕ
  | [] => ([.const 1], startIdx)
  | w :: ws => foldProdGates startIdx w ws

private theorem emitOutProd_length_le {F : Type} [One F] {N : ℕ} (startIdx : ℕ) (ws : List ℕ)
    (hws : 1 ≤ ws.length) :
    (emitOutProd (F := F) (N := N) startIdx ws).1.length = ws.length - 1 := by
  cases ws with
  | nil => simp at hws
  | cons w ws => simp [emitOutProd, foldProdGates_length]

private theorem emitOutProd_valid {F : Type} [One F] {N : ℕ} (startIdx : ℕ) (ws : List ℕ)
    (hws : 1 ≤ ws.length) (hbnd : ∀ w ∈ ws, w < startIdx) :
    linGatesValidFrom startIdx (emitOutProd (F := F) (N := N) startIdx ws).1 = true ∧
      (emitOutProd (F := F) (N := N) startIdx ws).2 < startIdx + (ws.length - 1) := by
  cases ws with
  | nil => simp at hws
  | cons w ws =>
      simpa [emitOutProd] using foldProdGates_valid startIdx w ws
        (hbnd w List.mem_cons_self) (fun u hu => hbnd u (List.mem_cons_of_mem w hu))

private theorem evalLinWires_foldProdGates {F S : Type} [NonAssocSemiring F] [CommRing S] {N : ℕ}
    (φ : F →+* S) (x : Fin N → S) (base : List (LinArithGate F N)) (acc : ℕ) (us : List ℕ)
    (hacc : acc < base.length) (hus : ∀ u ∈ us, u < base.length) :
    let res := foldProdGates (F := F) (N := N) base.length acc us
    (evalLinWires φ x (base ++ res.1)).getD res.2 0 =
      (evalLinWires φ x base).getD acc 0 * (us.map fun u => (evalLinWires φ x base).getD u 0).prod := by
  induction us generalizing base acc with
  | nil =>
      simp only [foldProdGates, List.append_nil, List.map_nil, List.prod_nil, mul_one]
  | cons u us ih =>
      have hu : u < base.length := hus u List.mem_cons_self
      let g : LinArithGate F N := .mul acc u
      let base' := base ++ [g]
      have hlen' : base'.length = base.length + 1 := by simp [base']
      have hacc' : base.length < base'.length := by rw [hlen']; omega
      have hus' : ∀ v ∈ us, v < base'.length := fun v hv =>
        (hus v (List.mem_cons_of_mem u hv)).trans (by rw [hlen']; omega)
      have ih' := ih base' base.length hacc' hus'
      have hres : (foldProdGates (F := F) (N := N) base.length acc (u :: us)).1 =
          [g] ++ (foldProdGates (F := F) (N := N) (base.length + 1) base.length us).1 := rfl
      have hres2 : (foldProdGates (F := F) (N := N) base.length acc (u :: us)).2 =
          (foldProdGates (F := F) (N := N) (base.length + 1) base.length us).2 := rfl
      have htail_len : foldProdGates (F := F) (N := N) (base.length + 1) base.length us =
          foldProdGates (F := F) (N := N) base'.length base.length us := by
        rw [← hlen']
      dsimp only
      rw [hres2, htail_len, show base ++ (foldProdGates (F := F) (N := N) base.length acc (u :: us)).1 =
        base' ++ (foldProdGates (F := F) (N := N) base'.length base.length us).1 by
        simp [base', hres, hlen', List.append_assoc]]
      rw [ih']
      have hgate : (evalLinWires φ x base').getD base.length 0 =
          (evalLinWires φ x base).getD acc 0 * (evalLinWires φ x base).getD u 0 := by
        simp only [base', evalLinWires_getD_snoc_self, g, LinArithGate.evalStep]
      have hkeep : ∀ v < base.length,
          (evalLinWires φ x base').getD v 0 = (evalLinWires φ x base).getD v 0 := by
        intro v hv
        exact evalLinWires_getD_append_left φ x base [g] hv
      rw [hgate]
      simp only [List.map_cons, List.prod_cons]
      have hmap : (us.map fun v => (evalLinWires φ x base').getD v 0) =
          (us.map fun v => (evalLinWires φ x base).getD v 0) := by
        apply List.map_congr_left
        intro v hv
        exact hkeep v (hus v (List.mem_cons_of_mem u hv))
      rw [hmap, mul_assoc]

private def buildRazProdOutputs {F : Type} [One F] {n d : ℕ} :
    List (Fin (n * n)) → List (LinArithGate F (5 * d * n)) →
      List (LinArithGate F (5 * d * n)) × List ℕ
  | [], gs => (gs, [])
  | p :: ps, gs =>
      let res := emitOutProd gs.length (razModOutputWires (n := n) (d := d) p)
      let tail := buildRazProdOutputs ps (gs ++ res.1)
      (tail.1, res.2 :: tail.2)

private theorem buildRazProdOutputs_spec {F : Type} [Field F] {n d : ℕ} (hd : 1 ≤ d) :
    ∀ (ps : List (Fin (n * n))) (gs : List (LinArithGate F (5 * d * n))),
      5 * d * n ≤ gs.length →
      linGatesValidFrom 0 gs = true →
      (∀ (i : Fin (5 * d * n)),
        (evalLinWires (MvPolynomial.C : F →+* MvPolynomial (Fin (5 * d * n)) F)
          MvPolynomial.X gs).getD i.val 0 = MvPolynomial.X i) →
      let out := buildRazProdOutputs (F := F) ps gs
      linGatesValidFrom 0 out.1 = true ∧
      out.1.length = gs.length + ps.length * (5 * d - 1) ∧
      out.2.length = ps.length ∧
      (∀ w ∈ out.2, w < out.1.length) ∧
      ∀ (k : ℕ) (hk : k < ps.length),
        (evalLinWires MvPolynomial.C MvPolynomial.X out.1).getD (out.2.getD k 0) 0 =
          razModMap (F := F) n d (ps[k]'hk) := by
  intro ps
  induction ps with
  | nil =>
      intro gs _ hval _
      exact ⟨hval, by simp [buildRazProdOutputs], rfl, fun w hw => by simp [buildRazProdOutputs] at hw,
        fun _ hk => by simp at hk⟩
  | cons p ps ih =>
      intro gs hgsLen hval hvar
      let ws := razModOutputWires (n := n) (d := d) p
      have hws_len : ws.length = 5 * d := by simp [ws, razModOutputWires]
      have hws_pos : 1 ≤ ws.length := by rw [hws_len]; omega
      have hws_bnd : ∀ w ∈ ws, w < gs.length := by
        intro w hw
        simp only [ws, razModOutputWires, List.mem_map, List.mem_finRange, true_and] at hw
        rcases hw with ⟨i, rfl⟩
        exact lt_of_lt_of_le (Fin.isLt _) hgsLen
      have hres := emitOutProd_valid (F := F) (N := 5 * d * n) gs.length ws hws_pos hws_bnd
      have hres_len : (emitOutProd (F := F) (N := 5 * d * n) gs.length ws).1.length = 5 * d - 1 := by
        rw [emitOutProd_length_le _ _ hws_pos, hws_len]
      let res := emitOutProd (F := F) (N := 5 * d * n) gs.length ws
      let gs' := gs ++ res.1
      have hgs'_def : gs' = gs ++ res.1 := rfl
      have hres_def : res = emitOutProd (F := F) (N := 5 * d * n) gs.length ws := rfl
      have hgs'_len : gs'.length = gs.length + (5 * d - 1) := by
        simp [gs', res, hres_len]
      have hgs'_val : linGatesValidFrom 0 gs' = true := by
        rw [hgs'_def, linGatesValidFrom_append, hval, Bool.true_and]
        simpa [Nat.zero_add] using hres.1
      have hgs'_var : ∀ i : Fin (5 * d * n),
          (evalLinWires MvPolynomial.C MvPolynomial.X gs').getD i.val 0 = MvPolynomial.X i := by
        intro i
        rw [hgs'_def, evalLinWires_getD_append_left _ _ _ _ (lt_of_lt_of_le i.isLt hgsLen)]
        exact hvar i
      have ih' := ih gs' (by rw [hgs'_len]; omega) hgs'_val hgs'_var
      dsimp only [buildRazProdOutputs]
      have hlen_tot : (buildRazProdOutputs (F := F) ps gs').1.length =
          gs.length + (p :: ps).length * (5 * d - 1) := by
        have h1 : (buildRazProdOutputs (F := F) ps gs').1.length = gs'.length + ps.length * (5 * d - 1) :=
          ih'.2.1
        have h2 : (p :: ps).length * (5 * d - 1) = ps.length * (5 * d - 1) + (5 * d - 1) := by
          rw [List.length_cons, Nat.add_mul, one_mul]
        linarith [h1, hgs'_len, h2]
      have hres2_lt : res.2 < gs'.length := by
        have hlt : res.2 < gs.length + (5 * d - 1) := by
          rw [hres_def]
          simpa [hws_len] using hres.2
        linarith [hgs'_len]
      refine ⟨ih'.1, hlen_tot, by rw [List.length_cons, List.length_cons, ih'.2.2.1], ?_, ?_⟩
      · intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · have hge : gs'.length ≤ (buildRazProdOutputs (F := F) ps gs').1.length := by
            rw [ih'.2.1]
            exact Nat.le_add_right _ _
          exact lt_of_lt_of_le hres2_lt hge
        · exact ih'.2.2.2.1 w hw
      · intro k hk
        cases k with
        | zero =>
            simp only [List.getD_cons_zero, List.getElem_cons_zero]
            have hpref : ∃ ext, (buildRazProdOutputs (F := F) ps gs').1 = gs' ++ ext := by
              have hexGen : ∀ (ps0 : List (Fin (n * n))) (gs0 : List (LinArithGate F (5 * d * n))),
                  ∃ ext, (buildRazProdOutputs (F := F) ps0 gs0).1 = gs0 ++ ext := by
                intro ps0
                induction ps0 with
                | nil => intro gs0; exact ⟨[], by simp [buildRazProdOutputs]⟩
                | cons p0 ps0 ih0 =>
                    intro gs0
                    obtain ⟨e0, he0⟩ :=
                      ih0 (gs0 ++ (emitOutProd gs0.length (razModOutputWires (d := d) p0)).1)
                    exact ⟨(emitOutProd gs0.length (razModOutputWires (d := d) p0)).1 ++ e0,
                      by simp only [buildRazProdOutputs, he0, List.append_assoc]⟩
              exact hexGen ps gs'
            obtain ⟨ext, hext⟩ := hpref
            rw [hext, evalLinWires_getD_append_left _ _ _ _ hres2_lt]
            cases hws_eq : ws with
            | nil => simp [hws_eq] at hws_len; omega
            | cons w0 ws0 =>
                have hfp : res = foldProdGates gs.length w0 ws0 := by
                  simp [res, emitOutProd, hws_eq]
                have hev := evalLinWires_foldProdGates (F := F)
                  (MvPolynomial.C : F →+* MvPolynomial (Fin (5 * d * n)) F)
                  MvPolynomial.X gs w0 ws0
                  (hws_bnd w0 (by rw [hws_eq]; simp))
                  (fun u hu => hws_bnd u (by rw [hws_eq]; simp [hu]))
                dsimp only at hev
                rw [hgs'_def, hfp, hev]
                have hprod_eq : (evalLinWires MvPolynomial.C MvPolynomial.X gs).getD w0 0 *
                    (ws0.map fun u => (evalLinWires MvPolynomial.C MvPolynomial.X gs).getD u 0).prod =
                    (ws.map fun u => (evalLinWires MvPolynomial.C MvPolynomial.X gs).getD u 0).prod := by
                  rw [hws_eq]; simp
                rw [hprod_eq]
                have hmap_var : (ws.map fun u =>
                    (evalLinWires MvPolynomial.C MvPolynomial.X gs).getD u 0) =
                    (List.finRange (5 * d)).map fun i =>
                      MvPolynomial.X (finProdFinEquiv (i, razModCol (finProdFinEquiv.symm p) i)) := by
                  simp only [ws, razModOutputWires, List.map_map]
                  apply List.map_congr_left
                  intro i _
                  exact hvar _
                rw [hmap_var]
                simp only [razModMap]
                rw [← Fin.prod_univ_def]
        | succ k' =>
            simp only [List.getD_cons_succ, List.getElem_cons_succ]
            exact ih'.2.2.2.2 k' (Nat.lt_of_succ_lt_succ hk)

/-- Explicit straight-line multi-output circuit computing `razModMap n d` using `5 d n` input-wire
gates and `(5 d - 1) n²` multiplication gates. -/
def razModMapCircuit {F : Type} [One F] (n d : ℕ) : MultiOutLinArithDAG F (5 * d * n) (n * n) :=
  let init := (List.finRange (5 * d * n)).map LinArithGate.var
  let res := buildRazProdOutputs (F := F) (List.finRange (n * n)) init
  { gates := res.1
    outputs := fun p => res.2.getD p.val 0 }

/-- `razModMapCircuit n d` is well-formed, computes `razModMap n d`, and for `1 ≤ d` and
`5 * d ≤ n` has `size ≤ 5 * d * n ^ 2`. -/
theorem razModMapCircuit_spec {F : Type} [Field F] {n d : ℕ} (hd : 1 ≤ d) (hdn : 5 * d ≤ n) :
    (razModMapCircuit (F := F) n d).WellFormed = true ∧
    (razModMapCircuit (F := F) n d).size ≤ 5 * d * n ^ 2 ∧
    ∀ p, (razModMapCircuit (F := F) n d).toMvPolyVec p = razModMap (F := F) n d p := by
  let init : List (LinArithGate F (5 * d * n)) := (List.finRange (5 * d * n)).map LinArithGate.var
  have hinit_len : init.length = 5 * d * n := by simp [init]
  have hinit_val : linGatesValidFrom 0 init = true := by
    have hgen : ∀ (k : ℕ) (xs : List (Fin (5 * d * n))),
        linGatesValidFrom k (xs.map (LinArithGate.var (R := F))) = true := by
      intro k xs
      induction xs generalizing k with
      | nil => rfl
      | cons i xs ih => simp [linGatesValidFrom, LinArithGate.valid, ih]
    exact hgen 0 _
  have hinit_var : ∀ i : Fin (5 * d * n),
      (evalLinWires MvPolynomial.C MvPolynomial.X init).getD i.val 0 = MvPolynomial.X i := by
    intro i
    have hfold : ∀ (xs : List (Fin (5 * d * n))) (acc : List (MvPolynomial (Fin (5 * d * n)) F)),
        (xs.map (LinArithGate.var (R := F))).foldl
            (fun vals g => vals ++ [g.evalStep MvPolynomial.C MvPolynomial.X vals]) acc =
          acc ++ xs.map MvPolynomial.X := by
      intro xs
      induction xs with
      | nil => intro acc; simp
      | cons j xs ih =>
          intro acc
          simp only [List.map_cons, List.foldl_cons]
          have hstep : (LinArithGate.var (R := F) j).evalStep MvPolynomial.C MvPolynomial.X acc =
              MvPolynomial.X j := rfl
          rw [hstep, ih (acc ++ [MvPolynomial.X j]), List.append_assoc, List.singleton_append]
    have hlt : i.val < ((List.finRange (5 * d * n)).map
        (MvPolynomial.X : Fin (5 * d * n) → MvPolynomial (Fin (5 * d * n)) F)).length := by
      simp [i.isLt]
    simp only [init, evalLinWires]
    rw [hfold (List.finRange (5 * d * n)) [], List.nil_append, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_map, List.getElem_finRange]
    rfl
  have hsp := buildRazProdOutputs_spec (F := F) hd (List.finRange (n * n)) init
    (le_of_eq hinit_len.symm) hinit_val hinit_var
  refine ⟨?_, ?_, ?_⟩
  · have hout_lt : ∀ p : Fin (n * n),
        (razModMapCircuit (F := F) n d).outputs p <
          (razModMapCircuit (F := F) n d).gates.length := by
      intro p
      have hp_lt : p.val < (buildRazProdOutputs (F := F) (List.finRange (n * n)) init).2.length := by
        rw [hsp.2.2.1, List.length_finRange]; exact p.isLt
      dsimp only [razModMapCircuit]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_lt, Option.getD_some]
      exact hsp.2.2.2.1 _ (List.getElem_mem hp_lt)
    simp only [razModMapCircuit, MultiOutLinArithDAG.WellFormed, Bool.and_eq_true,
      List.all_eq_true, List.mem_finRange, true_implies]
    exact ⟨hsp.1, fun p => decide_eq_true (hout_lt p)⟩
  · change (buildRazProdOutputs (F := F) (List.finRange (n * n)) init).1.length ≤ 5 * d * n ^ 2
    rw [hsp.2.1, hinit_len, List.length_finRange]
    have hmul : 5 * d * n ≤ n * n := Nat.mul_le_mul_right n hdn
    have h1 : 1 ≤ 5 * d := by omega
    have hpow : n ^ 2 = n * n := by ring
    calc 5 * d * n + n * n * (5 * d - 1)
        ≤ n * n + n * n * (5 * d - 1) := Nat.add_le_add_right hmul _
      _ = n * n * (1 + (5 * d - 1)) := by ring
      _ = n * n * (5 * d) := by rw [Nat.add_sub_cancel' h1]
      _ = 5 * d * n ^ 2 := by rw [hpow]; ring
  · intro p
    let lfin := List.finRange (n * n)
    have hlt_p : p.val < lfin.length := by simp [lfin, p.isLt]
    simp only [razModMapCircuit, MultiOutLinArithDAG.toMvPolyVec, MultiOutLinArithDAG.evalRingVec]
    have hfin : lfin[p.val]'hlt_p = p := by simp [lfin]
    simpa [lfin, hfin] using hsp.2.2.2.2 p.val hlt_p

/-- Monomial `f_Q = ∏_{(a, b) ∈ Q} f_{(a, b)}` associated with a subset `Q ⊆ Fin n × Fin n`. -/
noncomputable def razModProd {F : Type} [Field F] (n d : ℕ)
    (Q : Finset (Fin n × Fin n)) : MvPolynomial (Fin (5 * d * n)) F :=
  ∏ p ∈ Q, razModMap (F := F) n d (finProdFinEquiv p)

/-- Line `ℓ_{p, i} = {q ∈ Fin n × Fin n | (q.1 + (i+1) q.2) ≡ (p.1 + (i+1) p.2) (mod n)}`
passing through `p` with slope index `i : Fin (5 * d)`. -/
def razLine {n : ℕ} (d : ℕ) (p : Fin n × Fin n) (i : Fin (5 * d)) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun q => razModCol q i = razModCol p i

/-- Punctured line `ℓ_{p, i} \ {p}`. -/
def razLineOff {n : ℕ} (d : ℕ) (p : Fin n × Fin n) (i : Fin (5 * d)) :
    Finset (Fin n × Fin n) :=
  (razLine d p i).erase p

private theorem razModCol_eq_iff_zmod {n d' : ℕ} [Fact (Nat.Prime n)]
    (p q : Fin n × Fin n) (i : Fin d') :
    razModCol q i = razModCol p i ↔
      (q.1.val : ZMod n) + ((i.val + 1 : ℕ) : ZMod n) * (q.2.val : ZMod n) =
        (p.1.val : ZMod n) + ((i.val + 1 : ℕ) : ZMod n) * (p.2.val : ZMod n) := by
  have hcast : ∀ a : ℕ, ((a % n : ℕ) : ZMod n) = (a : ZMod n) := fun a => by
    simp [ZMod.natCast_mod]
  constructor
  · intro h
    have hv := congrArg Fin.val h
    simp only [razModCol] at hv
    have hz := congrArg (Nat.cast : ℕ → ZMod n) hv
    rw [hcast, hcast] at hz
    simpa [Nat.cast_add, Nat.cast_mul] using hz
  · intro h
    apply Fin.ext
    simp only [razModCol]
    have hz : ((q.1.val + (i.val + 1) * q.2.val : ℕ) : ZMod n) =
        ((p.1.val + (i.val + 1) * p.2.val : ℕ) : ZMod n) := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using h
    have hval := congrArg ZMod.val hz
    rwa [ZMod.val_natCast, ZMod.val_natCast] at hval

private theorem card_razLineOff {n d : ℕ} [Fact (Nat.Prime n)]
    (p : Fin n × Fin n) (i : Fin (5 * d)) :
    (razLineOff d p i).card = n - 1 := by
  have hcardLine : (razLine d p i).card = n := by
    let e : Fin n ≃ razLine d p i :=
      { toFun := fun b =>
          let aVal : ℕ := ((p.1.val : ZMod n) + ((i.val + 1 : ℕ) : ZMod n) *
            ((p.2.val : ZMod n) - (b.val : ZMod n))).val
          let ha : aVal < n := ZMod.val_lt _
          ⟨(⟨aVal, ha⟩, b), by
            rw [razLine, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [razModCol_eq_iff_zmod]
            have haEq : (aVal : ZMod n) = (p.1.val : ZMod n) + ((i.val + 1 : ℕ) : ZMod n) *
                ((p.2.val : ZMod n) - (b.val : ZMod n)) := by
              simp [aVal]
            rw [haEq]
            ring⟩
        invFun := fun q => q.1.2
        left_inv := fun b => rfl
        right_inv := fun q => by
          apply Subtype.ext
          ext
          · have hq := (Finset.mem_filter.mp q.2).2
            rw [razModCol_eq_iff_zmod] at hq
            have haZ : ((p.1.val : ZMod n) + ((i.val + 1 : ℕ) : ZMod n) *
                ((p.2.val : ZMod n) - (q.1.2.val : ZMod n))) = (q.1.1.val : ZMod n) := by
              linear_combination -hq
            have hv := congrArg ZMod.val haZ
            rw [ZMod.val_natCast_of_lt q.1.1.isLt] at hv
            exact hv
          · rfl }
    have hfc := Fintype.card_congr e
    simpa using hfc.symm
  have hpMem : p ∈ razLine d p i := by simp [razLine]
  rw [razLineOff, Finset.card_erase_of_mem hpMem, hcardLine]

private theorem razLineOff_disjoint {n d : ℕ} [Fact (Nat.Prime n)] (hn5 : 5 * d ≤ n)
    (p : Fin n × Fin n) {i₁ i₂ : Fin (5 * d)} (hne : i₁ ≠ i₂) :
    Disjoint (razLineOff d p i₁) (razLineOff d p i₂) := by
  rw [Finset.disjoint_left]
  intro q hq1 hq2
  rw [razLineOff, Finset.mem_erase, razLine, Finset.mem_filter] at hq1 hq2
  have h1 := (razModCol_eq_iff_zmod p q i₁).mp hq1.2.2
  have h2 := (razModCol_eq_iff_zmod p q i₂).mp hq2.2.2
  have hdiff : (((i₁.val + 1 : ℕ) : ZMod n) - ((i₂.val + 1 : ℕ) : ZMod n)) *
      ((q.2.val : ZMod n) - (p.2.val : ZMod n)) = 0 := by
    linear_combination h1 - h2
  have hiz : ((i₁.val + 1 : ℕ) : ZMod n) - ((i₂.val + 1 : ℕ) : ZMod n) ≠ 0 := by
    intro h0
    have heq : (i₁.val : ZMod n) = (i₂.val : ZMod n) := by
      have h0' : (((i₁.val : ZMod n) + 1) - ((i₂.val : ZMod n) + 1)) = 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using h0
      exact sub_eq_zero.mp (by linear_combination h0')
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (i₁.isLt.trans_le hn5),
      ZMod.val_natCast_of_lt (i₂.isLt.trans_le hn5)] at hv
    exact hne (Fin.ext hv)
  have hb : (q.2.val : ZMod n) = (p.2.val : ZMod n) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hiz)
  have ha : (q.1.val : ZMod n) = (p.1.val : ZMod n) := by
    rw [hb] at h1
    linear_combination h1
  have hq2eq : q.2 = p.2 := Fin.ext (by
    have := congrArg ZMod.val hb
    rwa [ZMod.val_natCast_of_lt q.2.isLt, ZMod.val_natCast_of_lt p.2.isLt] at this)
  have hq1eq : q.1 = p.1 := Fin.ext (by
    have := congrArg ZMod.val ha
    rwa [ZMod.val_natCast_of_lt q.1.isLt, ZMod.val_natCast_of_lt p.1.isLt] at this)
  exact hq1.1 (Prod.ext hq1eq hq2eq)

private theorem razModProd_degree_eq {F : Type} [Field F] {n d : ℕ} (_hd : 1 ≤ d)
    (Q : Finset (Fin n × Fin n)) :
    ∃ (μ : Fin (5 * d * n) →₀ ℕ),
      razModProd (F := F) n d Q = MvPolynomial.monomial μ 1 ∧
      (∑ x ∈ μ.support, μ x) = 5 * d * Q.card ∧
      (∀ v, μ v ≤ Q.card) ∧
      ∀ (p : Fin n × Fin n) (i : Fin (5 * d)),
        Disjoint Q (razLine d p i) → μ (finProdFinEquiv (i, razModCol p i)) = 0 := by
  classical
  let e : Fin n × Fin n → (Fin (5 * d * n) →₀ ℕ) :=
    fun q => ∑ i : Fin (5 * d), Finsupp.single (finProdFinEquiv (i, razModCol q i)) 1
  have he_map : ∀ q : Fin n × Fin n,
      razModMap (F := F) n d (finProdFinEquiv q) = MvPolynomial.monomial (e q) 1 := by
    intro q
    simp only [razModMap, Equiv.symm_apply_apply]
    have hterm : ∀ i : Fin (5 * d),
        (MvPolynomial.X (finProdFinEquiv (i, razModCol q i)) : MvPolynomial (Fin (5 * d * n)) F) =
          MvPolynomial.monomial (Finsupp.single (finProdFinEquiv (i, razModCol q i)) 1) 1 := by
      intro i
      rw [← pow_one (MvPolynomial.X (finProdFinEquiv (i, razModCol q i)) :
        MvPolynomial (Fin (5 * d * n)) F), MvPolynomial.X_pow_eq_monomial]
    simp_rw [hterm, prod_monomial_one]
    rfl
  let μ : Fin (5 * d * n) →₀ ℕ := ∑ q ∈ Q, e q
  refine ⟨μ, ?_, ?_, ?_, ?_⟩
  · simp only [razModProd]
    simp_rw [he_map, prod_monomial_one]
    rfl
  · have hdeg_sum : ∀ s : Finset (Fin n × Fin n),
        (∑ x ∈ (∑ q ∈ s, e q).support, (∑ q ∈ s, e q) x) = 5 * d * s.card := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
          have hsum_univ : ∀ u : Fin (5 * d * n) →₀ ℕ,
              (∑ x ∈ u.support, u x) = ∑ x : Fin (5 * d * n), u x := fun u =>
            Finset.sum_subset (Finset.subset_univ _) fun x _ hx =>
              Finsupp.notMem_support_iff.mp hx
          have hadd : ∀ (u v : Fin (5 * d * n) →₀ ℕ),
              (∑ x ∈ (u + v).support, (u + v) x) =
                (∑ x ∈ u.support, u x) + (∑ x ∈ v.support, v x) := by
            intro u v
            rw [hsum_univ, hsum_univ, hsum_univ]
            simp [Finset.sum_add_distrib]
          rw [hadd]
          have ha_deg : (∑ x ∈ (e a).support, e a x) = 5 * d := by
            rw [hsum_univ]
            simp only [e, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
            rw [Finset.sum_comm]
            simp
          rw [ha_deg, ih]
          ring
    exact hdeg_sum Q
  · intro v
    simp only [μ, Finsupp.coe_finsetSum, Finset.sum_apply, e]
    calc ∑ q ∈ Q, ∑ i : Fin (5 * d), (Finsupp.single (finProdFinEquiv (i, razModCol q i)) 1) v
        ≤ ∑ _q ∈ Q, 1 := by
          refine Finset.sum_le_sum fun q _ => ?_
          rcases eq_or_ne (finProdFinEquiv.symm v).2 (razModCol q (finProdFinEquiv.symm v).1) with
            _heq | hne
          · rw [Finset.sum_eq_single (finProdFinEquiv.symm v).1]
            · simp only [Finsupp.single_apply]
              split_ifs <;> omega
            · intro i _ hi
              simp only [Finsupp.single_apply]
              split_ifs with hcon
              · have hpr := congrArg finProdFinEquiv.symm hcon
                rw [Equiv.symm_apply_apply] at hpr
                exact absurd (congrArg Prod.fst hpr) hi
              · rfl
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · refine Nat.le_trans (Finset.sum_eq_zero fun i _ => ?_).le (Nat.zero_le 1)
            simp only [Finsupp.single_apply]
            split_ifs with hcon
            · have hpr := congrArg finProdFinEquiv.symm hcon
              rw [Equiv.symm_apply_apply] at hpr
              have h1 : i = (finProdFinEquiv.symm v).1 := congrArg Prod.fst hpr
              have h2 : razModCol q i = (finProdFinEquiv.symm v).2 := congrArg Prod.snd hpr
              subst h1
              exact absurd h2.symm hne
            · rfl
      _ = Q.card := by simp
  · intro p i hdisj
    simp only [μ, Finsupp.coe_finsetSum, Finset.sum_apply, e]
    refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun j _ => ?_
    simp only [Finsupp.single_apply]
    split_ifs with heq
    · exfalso
      have hpr := finProdFinEquiv.injective heq
      have hj : j = i := (Prod.mk.injEq _ _ _ _).mp hpr |>.1
      have hcol : razModCol q j = razModCol p i := (Prod.mk.injEq _ _ _ _).mp hpr |>.2
      subst hj
      exact (Finset.disjoint_left.mp hdisj hq) (by simp [razLine, hcol])
    · rfl

/-- **Raz Claim 4.3 (`raz_claim_4_3`).** A subset `Q ⊆ Fin n × Fin n` is *retrievable*
(meaning `razModProd Q' = razModProd Q → Q' = Q` for every `Q'`) whenever every `(a, b) ∉ Q`
misses at least one line `razLine d (a, b) i` from `Q`. -/
def IsRetrievable {n : ℕ} (d : ℕ) (Q : Finset (Fin n × Fin n)) : Prop :=
  ∀ p : Fin n × Fin n, p ∈ Q ∨ ∃ i : Fin (5 * d), Disjoint Q (razLine d p i)

/-- **Raz Claim 4.3 (`raz_claim_4_3`):** If `Q ⊆ Fin n × Fin n` is retrievable (`IsRetrievable d Q`)
and `razModProd n d Q' = razModProd n d Q`, then `Q' = Q`. -/
theorem raz_claim_4_3 {F : Type} [Field F] {n d : ℕ} (hd : 1 ≤ d)
    {Q Q' : Finset (Fin n × Fin n)} (hRet : IsRetrievable d Q)
    (hEq : razModProd (F := F) n d Q' = razModProd (F := F) n d Q) : Q' = Q := by
  classical
  obtain ⟨μ, hμ, hμdeg, _, hμ0⟩ := razModProd_degree_eq (F := F) hd Q
  obtain ⟨μ', hμ', hμ'deg, _, _⟩ := razModProd_degree_eq (F := F) hd Q'
  have hμeq : μ' = μ := by
    by_contra hne
    have hc := congrArg (fun p : MvPolynomial (Fin (5 * d * n)) F => p.coeff μ') hEq
    rw [hμ', hμ, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at hc
    split_ifs at hc <;> simp_all
  have hsub : Q' ⊆ Q := by
    intro p hp'
    rcases hRet p with hp | ⟨i, hdisj⟩
    · exact hp
    · exfalso
      have h0 : μ (finProdFinEquiv (i, razModCol p i)) = 0 := hμ0 p i hdisj
      have hpos : 1 ≤ μ' (finProdFinEquiv (i, razModCol p i)) := by
        have hsplit : razModProd (F := F) n d Q' =
            razModMap (F := F) n d (finProdFinEquiv p) *
              razModProd (F := F) n d (Q'.erase p) := by
          rw [razModProd, razModProd, ← Finset.mul_prod_erase Q' _ hp']
        obtain ⟨μe, hμe, _, _, _⟩ := razModProd_degree_eq (F := F) hd (Q'.erase p)
        obtain ⟨μp, hμp, _, _, _⟩ := razModProd_degree_eq (F := F) hd {p}
        have h1p : razModProd (F := F) n d {p} = razModMap (F := F) n d (finProdFinEquiv p) := by
          simp [razModProd]
        rw [← h1p, hμp, hμe, MvPolynomial.monomial_mul_monomial, one_mul] at hsplit
        have heqm : μ' = μp + μe := by
          by_contra hne2
          have hcc := congrArg (fun g : MvPolynomial (Fin (5 * d * n)) F => g.coeff μ') hsplit
          rw [hμ', MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at hcc
          split_ifs at hcc <;> simp_all
        have hμp_val : μp (finProdFinEquiv (i, razModCol p i)) = 1 := by
          by_cases h11 : μp (finProdFinEquiv (i, razModCol p i)) = 1
          · exact h11
          · exfalso
            have hd_p : (razModMap (F := F) n d (finProdFinEquiv p)) =
                ∏ j : Fin (5 * d), MvPolynomial.X (finProdFinEquiv (j, razModCol p j)) := by
              simp [razModMap]
            have hX : (∏ j : Fin (5 * d), (MvPolynomial.X (finProdFinEquiv (j, razModCol p j)) :
                MvPolynomial (Fin (5 * d * n)) F)) =
                MvPolynomial.monomial
                  (∑ j : Fin (5 * d), Finsupp.single (finProdFinEquiv (j, razModCol p j)) 1) 1 := by
              have ht : ∀ j : Fin (5 * d),
                  (MvPolynomial.X (finProdFinEquiv (j, razModCol p j)) :
                    MvPolynomial (Fin (5 * d * n)) F) =
                    MvPolynomial.monomial
                      (Finsupp.single (finProdFinEquiv (j, razModCol p j)) 1) 1 := by
                intro j
                rw [← pow_one (MvPolynomial.X (finProdFinEquiv (j, razModCol p j)) :
                  MvPolynomial (Fin (5 * d * n)) F), MvPolynomial.X_pow_eq_monomial]
              simp_rw [ht, prod_monomial_one]
            rw [← h1p, hμp] at hd_p
            rw [← hd_p] at hX
            have hm_eq : μp =
                ∑ j : Fin (5 * d), Finsupp.single (finProdFinEquiv (j, razModCol p j)) 1 := by
              by_contra hne3
              have hcc := congrArg (fun g : MvPolynomial (Fin (5 * d * n)) F => g.coeff μp) hX
              rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at hcc
              split_ifs at hcc <;> simp_all
            apply h11
            rw [hm_eq]
            simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hj
              simp only [Finsupp.single_apply]
              split_ifs with hcon
              · have hpr := congrArg finProdFinEquiv.symm hcon
                rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hpr
                exact absurd (congrArg Prod.fst hpr) hj
              · rfl
            · intro hnot; exact absurd (Finset.mem_univ i) hnot
        rw [heqm, Finsupp.add_apply, hμp_val]
        omega
      rw [hμeq, h0] at hpos
      omega
  have hcard : Q'.card = Q.card := by
    rw [hμeq] at hμ'deg
    have hmul : 5 * d * Q'.card = 5 * d * Q.card := hμ'deg.symm.trans hμdeg
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)

private theorem two_pow_pred_le_factorial : ∀ j : ℕ, 1 ≤ j → 2 ^ (j - 1) ≤ Nat.factorial j
  | 0, hj => by omega
  | 1, _ => by simp
  | j + 2, _ => by
      have ih := two_pow_pred_le_factorial (j + 1) (by omega)
      rw [show j + 2 - 1 = (j + 1 - 1) + 1 by omega, pow_succ', Nat.factorial_succ]
      exact Nat.mul_le_mul (by omega) ih

private theorem sum_two_pow_Ico_eq :
    ∀ k : ℕ, ∑ j ∈ Finset.Ico 1 (k + 1), 2 ^ (k + 1 - j) + 2 = 2 ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
      have ih := sum_two_pow_Ico_eq k
      have hsplit : Finset.Ico 1 (k + 1 + 1) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Ico]),
        show k + 1 + 1 - (k + 1) = 1 by omega, pow_one]
      have hshift : ∑ j ∈ Finset.Ico 1 (k + 1), 2 ^ (k + 1 + 1 - j) =
          2 * ∑ j ∈ Finset.Ico 1 (k + 1), 2 ^ (k + 1 - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj1 := (Finset.mem_Ico.mp hj).2
        rw [show k + 1 + 1 - j = (k + 1 - j) + 1 by omega, pow_succ']
      rw [hshift, pow_succ']
      omega

private theorem sum_two_pow_Ico_le (k : ℕ) :
    ∑ j ∈ Finset.Ico 1 (k + 1), 2 ^ (k + 1 - j) ≤ 2 ^ (k + 1) := by
  linarith [sum_two_pow_Ico_eq k]

private theorem descFactorial_mul_factorial_eq {m t : ℕ} (ht : t ≤ m) :
    m.descFactorial t * Nat.factorial (m - t) = Nat.factorial m := by
  induction t with
  | zero => simp
  | succ t ih =>
      have ih' := ih (Nat.le_of_succ_le ht)
      rw [Nat.descFactorial_succ]
      have h1 : m - t = m - (t + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ] at ih'
      calc (m - t) * m.descFactorial t * Nat.factorial (m - (t + 1))
          = (m - (t + 1) + 1) * m.descFactorial t * Nat.factorial (m - (t + 1)) := by rw [← h1]
        _ = m.descFactorial t * ((m - (t + 1) + 1) * Nat.factorial (m - (t + 1))) := by ring
        _ = Nat.factorial m := ih'

private theorem choose_mul_fac_eq_desc {m k : ℕ} (hkm : k ≤ m) :
    m.choose k * Nat.factorial k = m.descFactorial k :=
  Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (m - k))
    (by rw [Nat.choose_mul_factorial_mul_factorial hkm, descFactorial_mul_factorial_eq hkm])

/-- Elementary inequality `k ^ k ≤ 3 ^ k * k !` (used to bound `Nat.choose` without `Real.exp`). -/
theorem pow_self_le_three_pow_mul_factorial : ∀ k : ℕ, k ^ k ≤ 3 ^ k * Nat.factorial k
  | 0 => by simp
  | k + 1 => by
      have ih := pow_self_le_three_pow_mul_factorial k
      have hstep : (k + 1) ^ k ≤ 3 * k ^ k := by
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have hmul2 : (k + 1) ^ k * 2 ^ k ≤ 3 * k ^ k * 2 ^ k := by
            rw [add_comm k 1, add_pow]
            simp only [one_pow, one_mul, Finset.sum_mul]
            have hbound : ∑ j ∈ Finset.range (k + 1), k ^ (k - j) * k.choose j * 2 ^ k ≤
                k ^ k * 2 ^ k + ∑ j ∈ Finset.Ico 1 (k + 1), k ^ k * 2 ^ (k + 1 - j) := by
              rw [Finset.sum_range_eq_add_Ico _ (by omega)]
              refine Nat.add_le_add (by simp) (Finset.sum_le_sum fun j hj => ?_)
              have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
              have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
              have hdesc : k.choose j * Nat.factorial j ≤ k ^ j := by
                rw [choose_mul_fac_eq_desc hjk]
                exact Nat.descFactorial_le_pow k j
              have h2f : k.choose j * 2 ^ (j - 1) ≤ k ^ j :=
                (Nat.mul_le_mul_left _ (two_pow_pred_le_factorial j hj1)).trans hdesc
              have hsplit2 : 2 ^ k = 2 ^ (j - 1) * 2 ^ (k + 1 - j) := by
                rw [← pow_add, show j - 1 + (k + 1 - j) = k by omega]
              have hsplitk : k ^ j * k ^ (k - j) = k ^ k := by
                rw [← pow_add, Nat.add_sub_cancel' hjk]
              calc k ^ (k - j) * k.choose j * 2 ^ k
                  = (k.choose j * 2 ^ (j - 1)) * (k ^ (k - j) * 2 ^ (k + 1 - j)) := by
                    rw [hsplit2]; ring
                _ ≤ k ^ j * (k ^ (k - j) * 2 ^ (k + 1 - j)) :=
                    Nat.mul_le_mul_right _ h2f
                _ = k ^ k * 2 ^ (k + 1 - j) := by rw [← mul_assoc, hsplitk]
            have hsum2 : ∑ j ∈ Finset.Ico 1 (k + 1), k ^ k * 2 ^ (k + 1 - j) ≤
                k ^ k * 2 ^ (k + 1) := by
              rw [← Finset.mul_sum]
              exact Nat.mul_le_mul_left _ (sum_two_pow_Ico_le k)
            calc ∑ x ∈ Finset.range (k + 1), k ^ (k - x) * k.choose x * 2 ^ k
                ≤ k ^ k * 2 ^ k + k ^ k * 2 ^ (k + 1) := hbound.trans (Nat.add_le_add_left hsum2 _)
              _ = 3 * k ^ k * 2 ^ k := by rw [pow_succ]; ring
          exact Nat.le_of_mul_le_mul_right hmul2 (by positivity)
      calc (k + 1) ^ (k + 1)
          = (k + 1) * (k + 1) ^ k := by ring
        _ ≤ (k + 1) * (3 * k ^ k) := Nat.mul_le_mul_left _ hstep
        _ ≤ (k + 1) * (3 * (3 ^ k * Nat.factorial k)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
        _ = 3 ^ (k + 1) * Nat.factorial (k + 1) := by
            rw [pow_succ', Nat.factorial_succ]; ring

private theorem descFactorial_mul_choose_eq {m r t : ℕ} (htr : t ≤ r) (hrm : r ≤ m) :
    m.descFactorial t * (m - t).choose (r - t) = r.descFactorial t * m.choose r := by
  have hpos : 0 < Nat.factorial (r - t) * Nat.factorial (m - r) :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  have hc1 := Nat.choose_mul_factorial_mul_factorial (by omega : r - t ≤ m - t)
  rw [show m - t - (r - t) = m - r by omega] at hc1
  have hc2 := Nat.choose_mul_factorial_mul_factorial hrm
  calc m.descFactorial t * (m - t).choose (r - t) * (Nat.factorial (r - t) * Nat.factorial (m - r))
      = m.descFactorial t * ((m - t).choose (r - t) * Nat.factorial (r - t) *
          Nat.factorial (m - r)) := by ring
    _ = m.descFactorial t * Nat.factorial (m - t) := by rw [hc1]
    _ = Nat.factorial m := descFactorial_mul_factorial_eq (htr.trans hrm)
    _ = m.choose r * Nat.factorial r * Nat.factorial (m - r) := hc2.symm
    _ = r.descFactorial t * m.choose r * (Nat.factorial (r - t) * Nat.factorial (m - r)) := by
        rw [← descFactorial_mul_factorial_eq htr]; ring

private theorem descFactorial_eq_prod_range (m k : ℕ) :
    m.descFactorial k = ∏ i ∈ Finset.range k, (m - i) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, Nat.mul_comm]

private theorem factorial_eq_prod_range (k : ℕ) :
    Nat.factorial k = ∏ i ∈ Finset.range k, (k - i) := by
  rw [← Nat.descFactorial_self k, descFactorial_eq_prod_range]

private theorem pow_le_choose_mul_pow {m r : ℕ} (hrm : r ≤ m) :
    m ^ r ≤ m.choose r * r ^ r := by
  have hpos : 0 < Nat.factorial r := Nat.factorial_pos r
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  rw [show m.choose r * r ^ r * Nat.factorial r = (m.choose r * Nat.factorial r) * r ^ r by ring,
    choose_mul_fac_eq_desc hrm, descFactorial_eq_prod_range, factorial_eq_prod_range]
  have hpow : ∀ a : ℕ, a ^ r = ∏ _i ∈ Finset.range r, a := by
    intro a; simp
  rw [hpow m, hpow r, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun i hi => ?_
  have hir : i < r := Finset.mem_range.mp hi
  have hmul : m * (r - i) ≤ (m - i) * r := by
    have h1 : m * (r - i) + m * i = m * r := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have h2 : (m - i) * r + i * r = m * r := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hi2 : i * r ≤ m * i := by rw [Nat.mul_comm i r]; exact Nat.mul_le_mul_right i hrm
    omega
  exact hmul

private theorem choose_add_mul_pow_le (a b : ℕ) :
    (a + b).choose b * b ^ b ≤ (3 * (a + b)) ^ b := by
  calc (a + b).choose b * b ^ b
      ≤ (a + b).choose b * (3 ^ b * Nat.factorial b) :=
          Nat.mul_le_mul_left _ (pow_self_le_three_pow_mul_factorial b)
    _ = 3 ^ b * ((a + b).choose b * Nat.factorial b) := by ring
    _ = 3 ^ b * (a + b).descFactorial b := by rw [choose_mul_fac_eq_desc (by omega)]
    _ ≤ 3 ^ b * (a + b) ^ b := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow (a + b) b)
    _ = (3 * (a + b)) ^ b := by rw [mul_pow]

/-- **Raz Claim 4.2 (`raz_claim_4_2_count`).** Over a prime `n` with `1 ≤ d`, `5 * d ≤ n`,
`5 * d ≤ r ≤ n^2`, and `2 * n^2 * r^(5d) ≤ n^(5d)`, at least half of all `r`-subsets of
`Fin n × Fin n` are retrievable. -/
theorem raz_claim_4_2_count {n d r : ℕ} [Fact (Nat.Prime n)] (_hd : 1 ≤ d) (hdn : 5 * d ≤ n)
    (hdr : 5 * d ≤ r) (hrn : r ≤ n * n) (hu : 2 * (n * n) * r ^ (5 * d) ≤ n ^ (5 * d)) :
    (n * n).choose r ≤
      2 * (((Finset.univ : Finset (Fin n × Fin n)).powersetCard r).filter
        fun Q => ∀ p : Fin n × Fin n, p ∈ Q ∨ ∃ i : Fin (5 * d), Disjoint Q (razLine d p i)).card := by
  classical
  let U : Finset (Fin n × Fin n) := Finset.univ
  let P : Finset (Finset (Fin n × Fin n)) := U.powersetCard r
  let Good : Finset (Finset (Fin n × Fin n)) :=
    P.filter fun Q => ∀ p : Fin n × Fin n, p ∈ Q ∨ ∃ i : Fin (5 * d), Disjoint Q (razLine d p i)
  let BadAt (p : Fin n × Fin n) : Finset (Finset (Fin n × Fin n)) :=
    P.filter fun Q => p ∉ Q ∧ ∀ i : Fin (5 * d), ¬ Disjoint Q (razLine d p i)
  have hbad_bound : ∀ p : Fin n × Fin n,
      (BadAt p).card ≤ (n - 1) ^ (5 * d) * (n * n - 5 * d).choose (r - 5 * d) := by
    intro p
    let Pi := Fintype.piFinset fun i : Fin (5 * d) => razLineOff d p i
    let Cover : Finset (Finset (Fin n × Fin n)) :=
      Pi.biUnion fun g =>
        ((U \ Finset.univ.image g).powersetCard (r - 5 * d)).image (fun R => Finset.univ.image g ∪ R)
    have hsub : BadAt p ⊆ Cover := by
      intro Q hQ
      rw [Finset.mem_filter] at hQ
      obtain ⟨hQP, hpQ, hall⟩ := hQ
      have hQcard : Q.card = r := (Finset.mem_powersetCard.mp hQP).2
      have hpick : ∀ i : Fin (5 * d), ∃ q, q ∈ Q ∧ q ∈ razLineOff d p i := by
        intro i
        obtain ⟨q, hqQ, hqL⟩ := Finset.not_disjoint_iff.mp (hall i)
        refine ⟨q, hqQ, ?_⟩
        rw [razLineOff, Finset.mem_erase]
        exact ⟨fun hqp => hpQ (hqp ▸ hqQ), hqL⟩
      choose g hgQ hgL using hpick
      have hginj : Function.Injective g := by
        intro i₁ i₂ h
        by_contra hne
        exact (Finset.disjoint_left.mp (razLineOff_disjoint hdn p hne) (hgL i₁)) (h ▸ hgL i₂)
      let S := Finset.univ.image g
      have hSsub : S ⊆ Q := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact hgQ i
      have hScard : S.card = 5 * d := by
        rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
      refine Finset.mem_biUnion.mpr ⟨g, Fintype.mem_piFinset.mpr hgL, Finset.mem_image.mpr ⟨Q \ S, ?_, ?_⟩⟩
      · refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) subset_rfl, ?_⟩
        rw [Finset.card_sdiff_of_subset hSsub, hQcard, hScard]
      · exact Finset.union_sdiff_of_subset hSsub
    calc (BadAt p).card
        ≤ Cover.card := Finset.card_le_card hsub
      _ ≤ ∑ g ∈ Pi, (((U \ Finset.univ.image g).powersetCard (r - 5 * d)).image
            (fun R => Finset.univ.image g ∪ R)).card := Finset.card_biUnion_le
      _ ≤ ∑ g ∈ Pi, (n * n - 5 * d).choose (r - 5 * d) := by
          refine Finset.sum_le_sum fun g hg => ?_
          refine Finset.card_image_le.trans ?_
          rw [Finset.card_powersetCard]
          have hginj : Function.Injective g := by
            intro i₁ i₂ h
            by_contra hne
            have hL1 := (Fintype.mem_piFinset.mp hg) i₁
            have hL2 := (Fintype.mem_piFinset.mp hg) i₂
            exact (Finset.disjoint_left.mp (razLineOff_disjoint hdn p hne) hL1) (h ▸ hL2)
          have hScard : (Finset.univ.image g).card = 5 * d := by
            rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
          have hUcard : (U \ Finset.univ.image g).card = n * n - 5 * d := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), show U.card = n * n by simp [U],
              hScard]
          rw [hUcard]
      _ = Pi.card * (n * n - 5 * d).choose (r - 5 * d) := by simp
      _ = (n - 1) ^ (5 * d) * (n * n - 5 * d).choose (r - 5 * d) := by
          have hPi : Pi.card = (n - 1) ^ (5 * d) := by
            rw [Fintype.card_piFinset]
            simp [card_razLineOff]
          rw [hPi]
  let BadAll := P \ Good
  have hBadSub : BadAll ⊆ U.biUnion BadAt := by
    intro Q hQ
    rw [Finset.mem_sdiff, Finset.mem_filter] at hQ
    have hQP := hQ.1
    have hnot : ¬ ∀ p, p ∈ Q ∨ ∃ i : Fin (5 * d), Disjoint Q (razLine d p i) := fun h =>
      hQ.2 ⟨hQP, h⟩
    push Not at hnot
    obtain ⟨p, hpQ, hpL⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hQP, hpQ, hpL⟩⟩
  have hBadAll_le : BadAll.card ≤ (n * n) * ((n - 1) ^ (5 * d) * (n * n - 5 * d).choose (r - 5 * d)) := by
    calc BadAll.card
        ≤ (U.biUnion BadAt).card := Finset.card_le_card hBadSub
      _ ≤ ∑ p ∈ U, (BadAt p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ U, ((n - 1) ^ (5 * d) * (n * n - 5 * d).choose (r - 5 * d)) :=
          Finset.sum_le_sum fun p _ => hbad_bound p
      _ = (n * n) * ((n - 1) ^ (5 * d) * (n * n - 5 * d).choose (r - 5 * d)) := by
          simp [U]
  have hdesc_lb : (n * (n - 1)) ^ (5 * d) ≤ (n * n).descFactorial (5 * d) := by
    rw [descFactorial_eq_prod_range]
    have hpow : (n * (n - 1)) ^ (5 * d) = ∏ _i ∈ Finset.range (5 * d), (n * (n - 1)) := by simp
    rw [hpow]
    refine Finset.prod_le_prod fun i hi => ?_
    have hi5 : i < 5 * d := Finset.mem_range.mp hi
    have hn_eq : n * (n - 1) = n * n - n := by
      have hn1 : 1 ≤ n := (Fact.out : Nat.Prime n).one_lt.le
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    rw [hn_eq]
    omega
  have hn_pos : 1 ≤ n - 1 := by have := (Fact.out : Nat.Prime n).two_le; omega
  have hpow_pos : 0 < (n - 1) ^ (5 * d) := Nat.pow_pos hn_pos
  have hBad_mul : n ^ (5 * d) * BadAll.card ≤ (n * n) * r ^ (5 * d) * (n * n).choose r := by
    refine Nat.le_of_mul_le_mul_right ?_ hpow_pos
    calc n ^ (5 * d) * BadAll.card * (n - 1) ^ (5 * d)
        = (n * (n - 1)) ^ (5 * d) * BadAll.card := by rw [mul_pow]; ring
      _ ≤ (n * n).descFactorial (5 * d) * BadAll.card := Nat.mul_le_mul_right _ hdesc_lb
      _ ≤ (n * n).descFactorial (5 * d) *
            ((n * n) * ((n - 1) ^ (5 * d) * (n * n - 5 * d).choose (r - 5 * d))) :=
          Nat.mul_le_mul_left _ hBadAll_le
      _ = (n * n) * (n - 1) ^ (5 * d) *
            ((n * n).descFactorial (5 * d) * (n * n - 5 * d).choose (r - 5 * d)) := by ring
      _ = (n * n) * (n - 1) ^ (5 * d) * (r.descFactorial (5 * d) * (n * n).choose r) := by
          rw [descFactorial_mul_choose_eq hdr hrn]
      _ ≤ (n * n) * (n - 1) ^ (5 * d) * (r ^ (5 * d) * (n * n).choose r) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow r (5 * d)))
      _ = (n * n) * r ^ (5 * d) * (n * n).choose r * (n - 1) ^ (5 * d) := by ring
  have hBad_half : 2 * BadAll.card ≤ (n * n).choose r := by
    have hn5_pos : 0 < n ^ (5 * d) := Nat.pow_pos (Fact.out : Nat.Prime n).pos
    refine Nat.le_of_mul_le_mul_left ?_ hn5_pos
    calc n ^ (5 * d) * (2 * BadAll.card)
        = 2 * (n ^ (5 * d) * BadAll.card) := by ring
      _ ≤ 2 * ((n * n) * r ^ (5 * d) * (n * n).choose r) := Nat.mul_le_mul_left 2 hBad_mul
      _ = (2 * (n * n) * r ^ (5 * d)) * (n * n).choose r := by ring
      _ ≤ n ^ (5 * d) * (n * n).choose r := Nat.mul_le_mul_right _ hu
  have hPcard : P.card = (n * n).choose r := by simp [P, U]
  have hsplit : Good.card + BadAll.card = P.card := by
    have hGsub : Good ⊆ P := Finset.filter_subset _ _
    rw [show BadAll = P \ Good from rfl, Finset.card_sdiff_of_subset hGsub]
    have hle := Finset.card_le_card hGsub
    omega
  change (n * n).choose r ≤ 2 * Good.card
  omega

private noncomputable def starsAndBarsBox : (a b : ℕ) → Finset (Fin a →₀ ℕ)
  | 0, _ => {0}
  | a + 1, b =>
      (Finset.range (b + 1)).biUnion fun c =>
        (starsAndBarsBox a (b - c)).image fun u =>
          Finsupp.equivFunOnFinite.symm (Fin.cons c (fun i => u i))

private theorem starsAndBarsBox_mem :
    ∀ (a b : ℕ) (u : Fin a →₀ ℕ), (∑ i ∈ u.support, u i) ≤ b → u ∈ starsAndBarsBox a b
  | 0, b, u, _ => by
      have hu0 : u = 0 := by ext i; exact i.elim0
      simp [starsAndBarsBox, hu0]
  | a + 1, b, u, hu => by
      let uTail : Fin a →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => u i.succ)
      have hsum_univ : ∀ {m : ℕ} (v : Fin m →₀ ℕ),
          (∑ i ∈ v.support, v i) = ∑ i : Fin m, v i := fun v =>
        Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
          Finsupp.notMem_support_iff.mp hi
      have hsum : u 0 + ∑ i ∈ uTail.support, uTail i = ∑ i ∈ u.support, u i := by
        rw [hsum_univ uTail, hsum_univ u, Fin.sum_univ_succ]
        simp [uTail]
      have hu0 : u 0 ≤ b := by linarith [Nat.zero_le (∑ i ∈ uTail.support, uTail i)]
      have htail : (∑ i ∈ uTail.support, uTail i) ≤ b - u 0 := by omega
      refine Finset.mem_biUnion.mpr ⟨u 0, Finset.mem_range.mpr (by omega),
        Finset.mem_image.mpr ⟨uTail, starsAndBarsBox_mem a (b - u 0) uTail htail, ?_⟩⟩
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp [uTail]

private theorem starsAndBarsBox_card :
    ∀ a b : ℕ, (starsAndBarsBox a b).card ≤ (a + b).choose b
  | 0, b => by simp [starsAndBarsBox]
  | a + 1, b => by
      dsimp only [starsAndBarsBox]
      calc ((Finset.range (b + 1)).biUnion fun c =>
            (starsAndBarsBox a (b - c)).image fun u =>
              Finsupp.equivFunOnFinite.symm (Fin.cons c (fun i => u i))).card
          ≤ ∑ c ∈ Finset.range (b + 1),
              ((starsAndBarsBox a (b - c)).image fun u =>
                Finsupp.equivFunOnFinite.symm (Fin.cons c (fun i => u i))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ c ∈ Finset.range (b + 1), (starsAndBarsBox a (b - c)).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ ≤ ∑ c ∈ Finset.range (b + 1), (a + (b - c)).choose (b - c) :=
            Finset.sum_le_sum fun c _ => starsAndBarsBox_card a (b - c)
        _ = ∑ d' ∈ Finset.range (b + 1), (a + d').choose d' := by
            rw [← Finset.sum_range_reflect (fun c => (a + c).choose c) (b + 1)]
            refine Finset.sum_congr rfl fun c hc => ?_
            have hcb := Finset.mem_range.mp hc
            rw [show b + 1 - 1 - c = b - c by omega]
        _ = (a + b + 1).choose b := by
            induction b with
            | zero => simp
            | succ b ihb =>
                rw [Finset.sum_range_succ, ihb, show a + (b + 1) = a + b + 1 by omega,
                  ← Nat.choose_succ_succ (a + b + 1) b]
        _ = (a + 1 + b).choose b := by ring_nf

/-- **Raz Lemma 4.1 (Pure-`ℕ` Parameterized Form, `razModMap_elusive_of_params`).**
Over any field `G` with either `Infinite G` or `n * n < Fintype.card G`, if the combinatorial
union bound and dimension-separation inequality `Nat.choose (s + r * d) (r * d) < dim(L)` hold,
then `razModMap n d : G^{5dn} → G^{n²}` is `(s, d)`-elusive. -/
theorem razModMap_elusive_of_params {G : Type} [Field G] {n d r s : ℕ} [Fact (Nat.Prime n)]
    (hd : 1 ≤ d) (hdn : 5 * d ≤ n) (hdr : 5 * d ≤ r) (hrn : r ≤ n * n)
    (hfield : Infinite G ∨ ∃ (_ : Fintype G), n * n < Fintype.card G)
    (hu : 2 * (n * n) * r ^ (5 * d) ≤ n ^ (5 * d))
    (hdim : 2 * (s + r * d).choose (r * d) < (n * n).choose r) :
    IsElusive (razModMap (F := G) n d) s d := by
  classical
  let Good : Finset (Finset (Fin n × Fin n)) :=
    ((Finset.univ : Finset (Fin n × Fin n)).powersetCard r).filter
      fun Q => ∀ p : Fin n × Fin n, p ∈ Q ∨ ∃ i : Fin (5 * d), Disjoint Q (razLine d p i)
  have hGood_gt : (s + r * d).choose (r * d) < Good.card := by
    have hcount := raz_claim_4_2_count hd hdn hdr hrn hu
    change (n * n).choose r ≤ 2 * Good.card at hcount
    omega
  intro Γ hΓ hsub
  let e : Good → Fin (n * n) → ℕ := fun Q p => if finProdFinEquiv.symm p ∈ Q.1 then 1 else 0
  have he : ∀ Q : Good, ∑ p : Fin (n * n), e Q p ≤ r := by
    intro Q
    have hQcard : Q.1.card = r :=
      (Finset.mem_powersetCard.mp (Finset.filter_subset _ _ Q.2)).2
    have hsum : ∑ p : Fin (n * n), (if finProdFinEquiv.symm p ∈ Q.1 then 1 else 0) = Q.1.card := by
      rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [Equiv.symm_apply_apply, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Nat.cast_id]
    rw [hsum, hQcard]
  have hstars : ∃ E : Finset (Fin s →₀ ℕ),
      (∀ u : Fin s →₀ ℕ, (∑ i ∈ u.support, u i) ≤ r * d → u ∈ E) ∧
      E.card ≤ (s + r * d).choose (r * d) :=
    ⟨starsAndBarsBox s (r * d), starsAndBarsBox_mem s (r * d), starsAndBarsBox_card s (r * d)⟩
  obtain ⟨Eset, hEset_mem, hEset_card⟩ := hstars
  have hcardE : Eset.card < Fintype.card Good := by
    rw [Fintype.card_coe]
    exact lt_of_le_of_lt hEset_card hGood_gt
  obtain ⟨c, hc0, hc⟩ := exists_annihilator (D := Good) (k := r) e he Γ hΓ Eset
    (fun u hu => hEset_mem u (by simpa [mul_comm] using hu)) hcardE
  let P : MvPolynomial (Fin (5 * d * n)) G :=
    ∑ Q : Good, MvPolynomial.C (c Q) * razModProd (F := G) n d Q.1
  have hPne : P ≠ 0 := by
    intro hP0
    apply hc0
    funext Q0
    have hQ0ret : IsRetrievable d Q0.1 := (Finset.mem_filter.mp Q0.2).2
    obtain ⟨μ0, hμ0, -, -, -⟩ := razModProd_degree_eq (F := G) hd Q0.1
    have hcoeff : P.coeff μ0 = c Q0 := by
      simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
      rw [Finset.sum_eq_single Q0]
      · simp [hμ0]
      · intro Q _ hne
        obtain ⟨μQ, hμQ, -, -, -⟩ := razModProd_degree_eq (F := G) hd Q.1
        rw [hμQ, MvPolynomial.coeff_monomial]
        split_ifs with heq
        · exfalso
          apply hne
          apply Subtype.ext
          refine raz_claim_4_3 (F := G) hd hQ0ret ?_
          rw [hμQ, hμ0, heq]
        · simp
      · intro hnot; exact absurd (Finset.mem_univ Q0) hnot
    rw [hP0, AddMonoidAlgebra.coeff_zero] at hcoeff
    exact hcoeff.symm
  have hPdeg : ∀ v : Fin (5 * d * n), P.degreeOf v ≤ r := by
    intro v
    rw [MvPolynomial.degreeOf_le_iff]
    intro μ hμ
    have hex : ∃ Q : Good, μ ∈ (MvPolynomial.C (c Q) * razModProd (F := G) n d Q.1).support := by
      by_contra hnone
      push Not at hnone
      have hc0' : P.coeff μ = 0 := by
        simp only [P, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun Q _ => ?_
        exact MvPolynomial.notMem_support_iff.mp (hnone Q)
      exact MvPolynomial.mem_support_iff.mp hμ hc0'
    obtain ⟨Q, hQ⟩ := hex
    obtain ⟨μQ, hμQ, _, hμQle, _⟩ := razModProd_degree_eq (F := G) hd Q.1
    have hQcard : Q.1.card = r :=
      (Finset.mem_powersetCard.mp (Finset.filter_subset _ _ Q.2)).2
    rw [hμQ, MvPolynomial.C_mul_monomial, mul_one] at hQ
    have hmem := MvPolynomial.support_monomial_subset hQ
    rw [Finset.mem_singleton] at hmem
    subst hmem
    exact (hμQle v).trans_eq hQcard
  have hex_pt : ∃ x : Fin (5 * d * n) → G, MvPolynomial.eval x P ≠ 0 := by
    rcases hfield with hinf | ⟨hfin, hcard⟩
    · exact mvPoly_exists_eval_ne_zero_of_infinite hPne
    · let : Fintype G := hfin
      refine (mvPoly_exists_eval_ne_zero_of_degreeOf_lt P (fun _ => Finset.univ) hPne
        fun v => ?_).imp fun x hx => hx.2
      simp only [Finset.card_univ]
      exact lt_of_le_of_lt (hPdeg v) (lt_of_le_of_lt hrn hcard)
  obtain ⟨x, hx⟩ := hex_pt
  obtain ⟨y, hy⟩ := hsub ⟨x, rfl⟩
  apply hx
  have hcy := hc y
  have hev : MvPolynomial.eval x P = ∑ Q : Good,
      c Q * ∏ p : Fin (n * n), Γ.evalAt y p ^ e Q p := by
    simp only [P, map_sum, map_mul, MvPolynomial.eval_C]
    refine Finset.sum_congr rfl fun Q _ => congrArg (c Q * ·) ?_
    rw [hy]
    simp only [PolyMap.evalAt, razModProd, map_prod]
    rw [← Equiv.prod_comp finProdFinEquiv]
    have hsplit : (∏ q : Fin n × Fin n,
        MvPolynomial.eval x (razModMap (F := G) n d (finProdFinEquiv q)) ^
          e Q (finProdFinEquiv q)) =
        ∏ q ∈ Q.1, MvPolynomial.eval x (razModMap (F := G) n d (finProdFinEquiv q)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ Q.1)]
      have h1 : (∏ q ∈ Finset.univ.filter (· ∈ Q.1),
          MvPolynomial.eval x (razModMap (F := G) n d (finProdFinEquiv q)) ^
            e Q (finProdFinEquiv q)) =
          ∏ q ∈ Q.1, MvPolynomial.eval x (razModMap (F := G) n d (finProdFinEquiv q)) := by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        refine Finset.prod_congr rfl fun q hq => ?_
        dsimp only [e]
        rw [Equiv.symm_apply_apply]
        simp [hq]
      have h2 : (∏ q ∈ Finset.univ.filter (fun q => ¬ q ∈ Q.1),
          MvPolynomial.eval x (razModMap (F := G) n d (finProdFinEquiv q)) ^
            e Q (finProdFinEquiv q)) = 1 := by
        refine Finset.prod_eq_one fun q hq => ?_
        have hnq : q ∉ Q.1 := (Finset.mem_filter.mp hq).2
        dsimp only [e]
        rw [Equiv.symm_apply_apply]
        simp [hnq]
      rw [h1, h2, mul_one]
    exact hsplit.symm
  exact hev.trans hcy

private theorem nat_eighty_one_bound (d : ℕ) (hd : 1 ≤ d) :
    (12 / (d : ℝ)) ^ d ≤ 81 := by
  by_cases h12 : 12 ≤ d
  · have hle : 12 / (d : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast h12
    have hnn : 0 ≤ 12 / (d : ℝ) := by positivity
    exact (pow_le_one₀ hnn hle).trans (by norm_num)
  · have hd11 : d ≤ 11 := by omega
    interval_cases d <;> norm_num

private theorem nat_cube_mul_bound (t : ℕ) (ht : 1 ≤ t) :
    (12 * t) ^ 3 < 2 ^ (50 * t) := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have h2 : 2 ^ (50 * (k + 1)) = 2 ^ 50 * 2 ^ (50 * k) := by rw [mul_add, pow_add]; ring
      have hcube : (12 * (k + 1)) ^ 3 ≤ 8 * (12 * k) ^ 3 := by
        have h1 : k + 1 ≤ 2 * k := by omega
        calc (12 * (k + 1)) ^ 3 ≤ (12 * (2 * k)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          _ = 8 * (12 * k) ^ 3 := by ring
      have h8 : 8 < 2 ^ 50 := by norm_num
      have hlt1 : 8 * (12 * k) ^ 3 < 8 * 2 ^ (50 * k) := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      have hle2 : 8 * 2 ^ (50 * k) ≤ 2 ^ 50 * 2 ^ (50 * k) := Nat.mul_le_mul_right _ h8.le
      exact hcube.trans_lt ((hlt1.trans_le hle2).trans_eq h2.symm)

private theorem five_mul_le_two_pow_50 (d : ℕ) : 5 * d + 1 ≤ 2 ^ (50 * (2 * d - 1)) := by
  cases d with
  | zero => simp
  | succ d =>
      have h1 : 2 * (d + 1) - 1 = 2 * d + 1 := by omega
      rw [h1]
      have hlin : ∀ m : ℕ, 5 * (m + 1) + 1 ≤ 2 ^ (50 * (2 * m + 1)) := by
        intro m
        induction m with
        | zero => norm_num
        | succ m ih =>
            have hpow : 2 ^ (50 * (2 * (m + 1) + 1)) = 2 ^ 100 * 2 ^ (50 * (2 * m + 1)) := by
              rw [show 50 * (2 * (m + 1) + 1) = 100 + 50 * (2 * m + 1) by ring, pow_add]
            rw [hpow]
            have : 5 * (m + 2) + 1 ≤ 2 * (5 * (m + 1) + 1) := by omega
            have h2 : 2 ≤ 2 ^ 100 := by norm_num
            exact this.trans (Nat.mul_le_mul h2 ih)
      exact hlin d

private theorem five_mul_le_two_pow_100_mul : ∀ m : ℕ, 5 * m ≤ 2 ^ (100 * m)
  | 0 => by simp
  | m + 1 => by
      have ih := five_mul_le_two_pow_100_mul m
      have hpow : 2 ^ (100 * (m + 1)) = 2 ^ (100 * m) * 2 ^ 100 := by
        rw [Nat.mul_add, Nat.mul_one, pow_add]
      have h1 : 1 ≤ 2 ^ (100 * m) := Nat.one_le_two_pow
      have h5 : 5 ≤ 2 ^ 100 := by norm_num
      rw [hpow]
      nlinarith

/-- **Raz (2010) Lemma 4.1 (`raz_lemma_4_1`).** Let `n` be a prime and `1 ≤ d ≤ (log₂ n) / 100`.
Over every field `G` of size larger than `n²` (in particular every infinite field), Raz's explicit
degree-`5d` monomial map `razModMap n d : G^{5dn} → G^{n²}` is `(⌊n^{1 + 1/(2d)}⌋, d)`-elusive. -/
theorem raz_lemma_4_1 {G : Type} [Field G] {n d : ℕ} [Fact (Nat.Prime n)]
    (hd : 1 ≤ d) (hlog : 100 * d ≤ Nat.log 2 n)
    (hfield : Infinite G ∨ ∃ (_ : Fintype G), n * n < Fintype.card G) :
    IsElusive (razModMap (F := G) n d)
      (Nat.floor ((n : ℝ) ^ (1 + 1 / (2 * (d : ℝ))))) d := by
  have hn_pos : 0 < n := (Fact.out : Nat.Prime n).pos
  have hn2_pow : 2 ^ (100 * d) ≤ n :=
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlog).trans (Nat.pow_log_le_self 2 hn_pos.ne')
  have hdn : 5 * d ≤ n := (five_mul_le_two_pow_100_mul d).trans hn2_pow
  let q : ℝ := (n : ℝ) ^ (1 / (2 * (d : ℝ)))
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hnR_pos _
  have hq_ge : (2 : ℝ) ^ 50 ≤ q := by
    have hpowR : ((2 : ℝ) ^ 50) = ((2 : ℝ) ^ (100 * d : ℕ)) ^ (1 / (2 * (d : ℝ))) := by
      rw [← Real.rpow_natCast (2 : ℝ) (100 * d), ← Real.rpow_mul (by positivity)]
      have h50 : ((100 * d : ℕ) : ℝ) * (1 / (2 * (d : ℝ))) = (50 : ℕ) := by
        have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
        push_cast; field_simp; ring
      rw [h50, Real.rpow_natCast]
    rw [hpowR]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    exact_mod_cast hn2_pow
  have hn_eq_q : (n : ℝ) = q ^ (2 * d) := by
    dsimp only [q]
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / (2 * (d : ℝ)))) (2 * d),
      ← Real.rpow_mul (le_of_lt hnR_pos)]
    have h1 : (1 / (2 * (d : ℝ))) * ((2 * d : ℕ) : ℝ) = 1 := by
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      push_cast; field_simp
    rw [h1, Real.rpow_one]
  have hs_real : (n : ℝ) ^ (1 + 1 / (2 * (d : ℝ))) = (n : ℝ) * q := by
    rw [Real.rpow_add hnR_pos, Real.rpow_one]
  let s : ℕ := Nat.floor ((n : ℝ) ^ (1 + 1 / (2 * (d : ℝ))))
  let r : ℕ := Nat.floor ((n : ℝ) / q)
  have hr_le : (r : ℝ) ≤ (n : ℝ) / q := Nat.floor_le (by positivity)
  have hr_gt : (n : ℝ) / q - 1 < (r : ℝ) := Nat.sub_one_lt_floor _
  have hs_le : (s : ℝ) ≤ (n : ℝ) * q := by
    rw [← hs_real]; exact Nat.floor_le (by positivity)
  have hs_gt : (n : ℝ) * q - 1 < (s : ℝ) := by
    rw [← hs_real]; exact Nat.sub_one_lt_floor _
  have hnq_eq : (n : ℝ) / q = q ^ (2 * d - 1) := by
    have h2d : 1 ≤ 2 * d := by omega
    have hsplit : q ^ (2 * d) = q ^ (2 * d - 1) * q := by
      rw [← pow_succ, Nat.sub_add_cancel h2d]
    rw [hn_eq_q, hsplit, mul_div_cancel_right₀ _ hq_pos.ne']
  have hnq_ge : (2 : ℝ) ^ 50 ≤ (n : ℝ) / q := by
    rw [hnq_eq]
    have h1 : (1 : ℕ) ≤ 2 * d - 1 := by omega
    exact le_trans (by simpa using hq_ge) (pow_le_pow_right₀ (by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ 50 := by norm_num
      exact this.trans hq_ge) h1)
  have hdr : 5 * d ≤ r := by
    have h5 : ((5 * d : ℕ) : ℝ) ≤ (n : ℝ) / q := by
      have h1 : (5 * d + 1 : ℕ) ≤ 2 ^ (50 * (2 * d - 1)) := five_mul_le_two_pow_50 d
      have h1R : ((5 * d + 1 : ℕ) : ℝ) ≤ ((2 : ℝ) ^ 50) ^ (2 * d - 1) := by
        have h1' : ((5 * d + 1 : ℕ) : ℝ) ≤ ((2 ^ (50 * (2 * d - 1)) : ℕ) : ℝ) := by
          exact_mod_cast h1
        refine h1'.trans_eq ?_
        push_cast
        rw [← pow_mul]
      have h2 : ((2 : ℝ) ^ 50) ^ (2 * d - 1) ≤ q ^ (2 * d - 1) :=
        pow_le_pow_left₀ (by positivity) hq_ge _
      have h4 : ((5 * d : ℕ) : ℝ) + 1 ≤ (n : ℝ) / q := by
        calc ((5 * d : ℕ) : ℝ) + 1 = ((5 * d + 1 : ℕ) : ℝ) := by push_cast; ring
          _ ≤ (n : ℝ) / q := by rw [hnq_eq]; exact h1R.trans h2
      linarith
    exact Nat.le_floor h5
  have hr_le_n : r ≤ n := by
    have hle : (r : ℝ) ≤ (n : ℝ) := by
      refine hr_le.trans ?_
      rw [div_le_iff₀ hq_pos]
      exact le_mul_of_one_le_right (le_of_lt hnR_pos) (by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ 50 := by norm_num
        exact this.trans hq_ge)
    exact_mod_cast hle
  have hrn : r ≤ n * n := hr_le_n.trans (Nat.le_mul_self n)
  have hu : 2 * (n * n) * r ^ (5 * d) ≤ n ^ (5 * d) := by
    have huR : (2 : ℝ) * ((n : ℝ) * (n : ℝ)) * (r : ℝ) ^ (5 * d) ≤ (n : ℝ) ^ (5 * d) := by
      have hrp : (r : ℝ) ^ (5 * d) ≤ (n : ℝ) ^ (5 * d) / q ^ (5 * d) := by
        calc (r : ℝ) ^ (5 * d) ≤ ((n : ℝ) / q) ^ (5 * d) := pow_le_pow_left₀ (by positivity) hr_le _
          _ = (n : ℝ) ^ (5 * d) / q ^ (5 * d) := by rw [div_pow]
      have hq5 : (2 : ℝ) * ((n : ℝ) * (n : ℝ)) ≤ q ^ (5 * d) := by
        have hq4d : (n : ℝ) * (n : ℝ) = q ^ (4 * d) := by
          rw [hn_eq_q, ← pow_add, show 2 * d + 2 * d = 4 * d by ring]
        rw [hq4d, show 5 * d = 4 * d + d by ring, pow_add, mul_comm (q ^ (4 * d))]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hqd : (2 : ℝ) ^ 50 ≤ q ^ d := by
          calc (2 : ℝ) ^ 50 ≤ q := hq_ge
            _ = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ d := pow_le_pow_right₀ (by
                have : (1 : ℝ) ≤ (2 : ℝ) ^ 50 := by norm_num
                exact this.trans hq_ge) hd
        linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ 50 by norm_num]
      calc (2 : ℝ) * ((n : ℝ) * (n : ℝ)) * (r : ℝ) ^ (5 * d)
          ≤ q ^ (5 * d) * ((n : ℝ) ^ (5 * d) / q ^ (5 * d)) :=
            mul_le_mul hq5 hrp (by positivity) (by positivity)
        _ = (n : ℝ) ^ (5 * d) := by field_simp
    exact_mod_cast huR
  have hr_ge_half : (n : ℝ) / (2 * q) ≤ (r : ℝ) := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) / q := (by norm_num : (2 : ℝ) ≤ 2 ^ 50).trans hnq_ge
    have heq : (n : ℝ) / (2 * q) = ((n : ℝ) / q) / 2 := by ring
    linarith
  have hs_ge_half : (n : ℝ) * q / 2 ≤ (s : ℝ) := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) * q := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime n).two_le
      have hq1 : (1 : ℝ) ≤ q := (by norm_num : (1 : ℝ) ≤ 2 ^ 50).trans hq_ge
      nlinarith
    linarith
  have hr_pos : 0 < r := lt_of_lt_of_le (by omega) hdr
  have hs_pos : 0 < s := by
    have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime n).two_le
    have hq1 : (1 : ℝ) ≤ q := (by norm_num : (1 : ℝ) ≤ 2 ^ 50).trans hq_ge
    have h2nq : (2 : ℝ) ≤ (n : ℝ) * q := by nlinarith
    have h1s : (1 : ℝ) ≤ (s : ℝ) := by linarith
    exact_mod_cast (by linarith : (0 : ℝ) < (s : ℝ))
  have hdim : 2 * (s + r * d).choose (r * d) < (n * n).choose r := by
    have hL : (n * n) ^ r ≤ (n * n).choose r * r ^ r := pow_le_choose_mul_pow hrn
    by_cases hrs : r * d ≤ s
    · have hK : (s + r * d).choose (r * d) * (r * d) ^ (r * d) ≤ (6 * s) ^ (r * d) := by
        have hc := choose_add_mul_pow_le s (r * d)
        have hle : 3 * (s + r * d) ≤ 6 * s := by omega
        exact hc.trans (Nat.pow_le_pow_left hle _)
      have hbase : 2 * (6 * s) ^ d * r < (n * n) * (r * d) ^ d := by
        have hbaseR : (2 : ℝ) * (6 * (s : ℝ)) ^ d * (r : ℝ) <
            ((n : ℝ) * (n : ℝ)) * ((r : ℝ) * (d : ℝ)) ^ d := by
          have hs_ratio : 6 * (s : ℝ) / ((r : ℝ) * (d : ℝ)) ≤ 12 * q ^ 2 / (d : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc 6 * (s : ℝ) * (d : ℝ) ≤ 6 * ((n : ℝ) * q) * (d : ℝ) := by nlinarith
              _ = 12 * q ^ 2 * ((n : ℝ) / (2 * q) * (d : ℝ)) := by field_simp; ring
              _ ≤ 12 * q ^ 2 * ((r : ℝ) * (d : ℝ)) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  exact mul_le_mul_of_nonneg_right hr_ge_half (by positivity)
          have hpow_ratio : (6 * (s : ℝ) / ((r : ℝ) * (d : ℝ))) ^ d ≤ 81 * (n : ℝ) := by
            calc (6 * (s : ℝ) / ((r : ℝ) * (d : ℝ))) ^ d
                ≤ (12 * q ^ 2 / (d : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) hs_ratio d
              _ = (12 / (d : ℝ)) ^ d * q ^ (2 * d) := by
                  rw [div_pow, mul_pow, ← pow_mul, mul_comm 2 d]; ring
              _ = (12 / (d : ℝ)) ^ d * (n : ℝ) := by rw [← hn_eq_q]
              _ ≤ 81 * (n : ℝ) :=
                  mul_le_mul_of_nonneg_right (nat_eighty_one_bound d hd) (by positivity)
          have hnr : (2 : ℝ) * (81 * (n : ℝ)) < (n : ℝ) * (n : ℝ) / (r : ℝ) := by
            have hdiv : (n : ℝ) * q ≤ (n : ℝ) * (n : ℝ) / (r : ℝ) := by
              rw [le_div_iff₀ (by exact_mod_cast hr_pos)]
              calc (n : ℝ) * q * (r : ℝ) ≤ (n : ℝ) * q * ((n : ℝ) / q) :=
                    mul_le_mul_of_nonneg_left hr_le (by positivity)
                _ = (n : ℝ) * (n : ℝ) := by field_simp
            have h162 : (2 : ℝ) * (81 * (n : ℝ)) < (n : ℝ) * q := by
              nlinarith [show (162 : ℝ) < (2 : ℝ) ^ 50 by norm_num]
            exact h162.trans_le hdiv
          have hmul1 : (2 : ℝ) * (6 * (s : ℝ) / ((r : ℝ) * (d : ℝ))) ^ d <
              (n : ℝ) * (n : ℝ) / (r : ℝ) := by
            calc (2 : ℝ) * (6 * (s : ℝ) / ((r : ℝ) * (d : ℝ))) ^ d
                ≤ (2 : ℝ) * (81 * (n : ℝ)) := by linarith
              _ < (n : ℝ) * (n : ℝ) / (r : ℝ) := hnr
          have hmul2 := mul_lt_mul_of_pos_right hmul1
            (by positivity : 0 < ((r : ℝ) * (d : ℝ)) ^ d * (r : ℝ))
          have hlhs : (2 : ℝ) * (6 * (s : ℝ) / ((r : ℝ) * (d : ℝ))) ^ d *
              (((r : ℝ) * (d : ℝ)) ^ d * (r : ℝ)) = (2 : ℝ) * (6 * (s : ℝ)) ^ d * (r : ℝ) := by
            rw [div_pow]
            field_simp
          have hrhs : (n : ℝ) * (n : ℝ) / (r : ℝ) * (((r : ℝ) * (d : ℝ)) ^ d * (r : ℝ)) =
              (n : ℝ) * (n : ℝ) * ((r : ℝ) * (d : ℝ)) ^ d := by
            field_simp
          rwa [hlhs, hrhs] at hmul2
        exact_mod_cast hbaseR
      have hpow_r : 2 * (6 * s) ^ (r * d) * r ^ r < (n * n) ^ r * (r * d) ^ (r * d) := by
        have h2r : 2 ≤ 2 ^ r := Nat.le_self_pow hr_pos.ne' 2
        have heq_l : (2 * (6 * s) ^ d * r) ^ r = 2 ^ r * (6 * s) ^ (r * d) * r ^ r := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm d r]
        have heq_r : (n * n * (r * d) ^ d) ^ r = (n * n) ^ r * (r * d) ^ (r * d) := by
          rw [mul_pow, ← pow_mul, mul_comm d r]
        calc 2 * (6 * s) ^ (r * d) * r ^ r
            ≤ 2 ^ r * (6 * s) ^ (r * d) * r ^ r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2r)
          _ = (2 * (6 * s) ^ d * r) ^ r := heq_l.symm
          _ < ((n * n) * (r * d) ^ d) ^ r := Nat.pow_lt_pow_left hbase hr_pos.ne'
          _ = (n * n) ^ r * (r * d) ^ (r * d) := heq_r
      refine Nat.lt_of_mul_lt_mul_right (a := r ^ r * (r * d) ^ (r * d)) ?_
      calc 2 * (s + r * d).choose (r * d) * (r ^ r * (r * d) ^ (r * d))
          = 2 * ((s + r * d).choose (r * d) * (r * d) ^ (r * d)) * r ^ r := by ring
        _ ≤ 2 * (6 * s) ^ (r * d) * r ^ r :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hK)
        _ < (n * n) ^ r * (r * d) ^ (r * d) := hpow_r
        _ ≤ ((n * n).choose r * r ^ r) * (r * d) ^ (r * d) := Nat.mul_le_mul_right _ hL
        _ = (n * n).choose r * (r ^ r * (r * d) ^ (r * d)) := by ring
    · have hrs_lt : s < r * d := Nat.lt_of_not_le hrs
      rw [add_comm s (r * d), Nat.choose_symm_add]
      have hK : (r * d + s).choose s * s ^ s ≤ (6 * (r * d)) ^ s := by
        have hc := choose_add_mul_pow_le (r * d) s
        have hle : 3 * (r * d + s) ≤ 6 * (r * d) := by omega
        exact hc.trans (Nat.pow_le_pow_left hle _)
      let K : ℕ := Nat.floor (q ^ 2)
      have hK_ge : 2 ^ 100 ≤ K := by
        refine Nat.le_floor ?_
        have h2q : ((2 ^ 100 : ℕ) : ℝ) ≤ q ^ 2 := by
          calc ((2 ^ 100 : ℕ) : ℝ) = ((2 : ℝ) ^ 50) ^ 2 := by norm_num
            _ ≤ q ^ 2 := pow_le_pow_left₀ (by positivity) hq_ge 2
        exact h2q
      have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) hK_ge
      have hq2_lt : q ^ 2 < (K : ℝ) + 1 := Nat.lt_floor_add_one _
      have hq2_ge : (K : ℝ) ≤ q ^ 2 := Nat.floor_le (by positivity)
      have hq2_lt_2d : q ^ 2 < 2 * (d : ℝ) := by
        have hs_ltR : (s : ℝ) < (r : ℝ) * (d : ℝ) := by exact_mod_cast hrs_lt
        have hlt1 : (n : ℝ) * q / 2 < (n : ℝ) / q * (d : ℝ) := by
          calc (n : ℝ) * q / 2 ≤ (s : ℝ) := hs_ge_half
            _ < (r : ℝ) * (d : ℝ) := hs_ltR
            _ ≤ (n : ℝ) / q * (d : ℝ) := mul_le_mul_of_nonneg_right hr_le (by positivity)
        have hmul := mul_lt_mul_of_pos_left hlt1 (by positivity : 0 < 2 * q / (n : ℝ))
        have hl : (2 * q / (n : ℝ)) * ((n : ℝ) * q / 2) = q ^ 2 := by field_simp
        have hr' : (2 * q / (n : ℝ)) * ((n : ℝ) / q * (d : ℝ)) = 2 * (d : ℝ) := by field_simp
        rwa [hl, hr'] at hmul
      have hK_le_2d : K ≤ 2 * d := by
        have hR : (K : ℝ) ≤ ((2 * d : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast hR
      let t : ℕ := (2 * d) / K
      have ht_pos : 1 ≤ t := Nat.div_pos hK_le_2d hK_pos
      have htK_le : t * K ≤ 2 * d := Nat.div_mul_le_self (2 * d) K
      have h2d_le : 2 * d ≤ 2 * (t * K) := by
        have hrem : 2 * d < t * K + K := by
          have := Nat.div_add_mod (2 * d) K
          have := Nat.mod_lt (2 * d) hK_pos
          rw [mul_comm K t] at *; omega
        have : K ≤ t * K := Nat.le_mul_of_pos_left K ht_pos
        omega
      have hd_le_tK : d ≤ t * K := by omega
      have hA_le : 6 * (r : ℝ) * (d : ℝ) / (s : ℝ) ≤ 12 * (t : ℝ) := by
        rw [div_le_iff₀ (by exact_mod_cast hs_pos)]
        calc 6 * (r : ℝ) * (d : ℝ) ≤ 6 * ((n : ℝ) / q) * ((t * K : ℕ) : ℝ) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hr_le (by positivity)) ?_
                (by positivity) (by positivity)
              exact_mod_cast hd_le_tK
          _ ≤ 6 * ((n : ℝ) / q) * ((t : ℝ) * q ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              push_cast
              exact mul_le_mul_of_nonneg_left hq2_ge (by positivity)
          _ = 12 * (t : ℝ) * ((n : ℝ) * q / 2) := by field_simp; ring
          _ ≤ 12 * (t : ℝ) * (s : ℝ) := mul_le_mul_of_nonneg_left hs_ge_half (by positivity)
      have hs_le_3Kr : s ≤ 3 * K * r := by
        have hsR : (s : ℝ) ≤ ((3 * K * r : ℕ) : ℝ) := by
          have h3 : (2 : ℝ) * q ^ 2 ≤ 3 * (K : ℝ) := by
            have hK2 : 2 ≤ K := le_trans (by norm_num) hK_ge
            have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
            linarith
          calc (s : ℝ) ≤ (n : ℝ) * q := hs_le
            _ = (2 * q ^ 2) * ((n : ℝ) / (2 * q)) := by field_simp
            _ ≤ (3 * (K : ℝ)) * (r : ℝ) := mul_le_mul h3 hr_ge_half (by positivity) (by positivity)
            _ = ((3 * K * r : ℕ) : ℝ) := by push_cast; ring
        exact_mod_cast hsR
      have hstrict2 : 2 * (6 * (r * d)) ^ s * r ^ r < (n * n) ^ r * s ^ s := by
        have hpowR2 : (2 : ℝ) * ((6 * (r * d) : ℕ) : ℝ) ^ s * (r : ℝ) ^ r <
            ((n * n : ℕ) : ℝ) ^ r * (s : ℝ) ^ s := by
          have h12 : (1 : ℝ) ≤ 12 * (t : ℝ) := by
            have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_pos
            linarith
          have hAs : (6 * (r : ℝ) * (d : ℝ) / (s : ℝ)) ^ s ≤ (12 * (t : ℝ)) ^ (3 * K * r) := by
            calc (6 * (r : ℝ) * (d : ℝ) / (s : ℝ)) ^ s
                ≤ (12 * (t : ℝ)) ^ s := pow_le_pow_left₀ (by positivity) hA_le s
              _ ≤ (12 * (t : ℝ)) ^ (3 * K * r) := pow_le_pow_right₀ h12 hs_le_3Kr
          have hnr_lb : ((n : ℝ) * q) ^ r ≤ ((n : ℝ) * (n : ℝ) / (r : ℝ)) ^ r := by
            refine pow_le_pow_left₀ (by positivity) ?_ r
            rw [le_div_iff₀ (by exact_mod_cast hr_pos)]
            calc (n : ℝ) * q * (r : ℝ) ≤ (n : ℝ) * q * ((n : ℝ) / q) :=
                  mul_le_mul_of_nonneg_left hr_le (by positivity)
              _ = (n : ℝ) * (n : ℝ) := by field_simp
          have hB1 : ((2 : ℝ) ^ (50 * (t * K))) ≤ (n : ℝ) := by
            rw [hn_eq_q]
            calc (2 : ℝ) ^ (50 * (t * K)) = ((2 : ℝ) ^ 50) ^ (t * K) := by rw [← pow_mul]
              _ ≤ q ^ (t * K) := pow_le_pow_left₀ (by positivity) hq_ge _
              _ ≤ q ^ (2 * d) := pow_le_pow_right₀ (by
                  have : (1 : ℝ) ≤ (2 : ℝ) ^ 50 := by norm_num
                  exact this.trans hq_ge) htK_le
          have hbase_lt : (2 : ℝ) * (12 * (t : ℝ)) ^ (3 * K) < (n : ℝ) * q := by
            have hcubeR : ((12 * t) ^ 3 : ℝ) < (2 : ℝ) ^ (50 * t) := by
              exact_mod_cast nat_cube_mul_bound t ht_pos
            have hkpow : ((12 * (t : ℝ)) ^ 3) ^ K < ((2 : ℝ) ^ (50 * t)) ^ K :=
              pow_lt_pow_left₀ hcubeR (by positivity) hK_pos.ne'
            have h2q : (2 : ℝ) < q := lt_of_lt_of_le (by norm_num) hq_ge
            calc (2 : ℝ) * (12 * (t : ℝ)) ^ (3 * K)
                = (2 : ℝ) * ((12 * (t : ℝ)) ^ 3) ^ K := by rw [← pow_mul]
              _ < (2 : ℝ) * ((2 : ℝ) ^ (50 * t)) ^ K := by linarith
              _ = (2 : ℝ) * (2 : ℝ) ^ (50 * (t * K)) := by rw [← pow_mul, mul_assoc]
              _ < q * (n : ℝ) := mul_lt_mul h2q hB1 (by positivity) (by positivity)
              _ = (n : ℝ) * q := mul_comm _ _
          have h2r : (2 : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast Nat.le_self_pow hr_pos.ne' 2
          have hstrict : (2 : ℝ) * (12 * (t : ℝ)) ^ (3 * K * r) < ((n : ℝ) * q) ^ r := by
            calc (2 : ℝ) * (12 * (t : ℝ)) ^ (3 * K * r)
                ≤ (2 : ℝ) ^ r * ((12 * (t : ℝ)) ^ (3 * K)) ^ r := by
                  rw [← pow_mul, mul_comm (3 * K) r]
                  exact mul_le_mul_of_nonneg_right h2r (by positivity)
              _ = ((2 : ℝ) * (12 * (t : ℝ)) ^ (3 * K)) ^ r := by rw [← mul_pow]
              _ < ((n : ℝ) * q) ^ r := pow_lt_pow_left₀ hbase_lt (by positivity) hr_pos.ne'
          have hdiv_lt : (2 : ℝ) * (6 * (r : ℝ) * (d : ℝ) / (s : ℝ)) ^ s <
              ((n : ℝ) * (n : ℝ) / (r : ℝ)) ^ r := by
            calc (2 : ℝ) * (6 * (r : ℝ) * (d : ℝ) / (s : ℝ)) ^ s
                ≤ (2 : ℝ) * (12 * (t : ℝ)) ^ (3 * K * r) := by linarith
              _ < ((n : ℝ) * q) ^ r := hstrict
              _ ≤ ((n : ℝ) * (n : ℝ) / (r : ℝ)) ^ r := hnr_lb
          rw [div_pow, div_pow, mul_div_assoc',
            div_lt_div_iff₀ (by positivity) (by positivity)] at hdiv_lt
          simpa [mul_assoc] using hdiv_lt
        exact_mod_cast hpowR2
      refine Nat.lt_of_mul_lt_mul_right (a := r ^ r * s ^ s) ?_
      calc 2 * (r * d + s).choose s * (r ^ r * s ^ s)
          = 2 * ((r * d + s).choose s * s ^ s) * r ^ r := by ring
        _ ≤ 2 * (6 * (r * d)) ^ s * r ^ r :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hK)
        _ < (n * n) ^ r * s ^ s := hstrict2
        _ ≤ ((n * n).choose r * r ^ r) * s ^ s := Nat.mul_le_mul_right _ hL
        _ = (n * n).choose r * (r ^ r * s ^ s) := by ring
  exact razModMap_elusive_of_params hd hdn hdr hrn hfield hu hdim

/-- **Raz Lemma 4.1 refutes `CutHypothesis` with `n ≪ s < L` (`razModMap_refutes_cutHypothesis`).**
For any prime `n` and `1 ≤ d ≤ (log₂ n) / 100`, `razModMap n d` has input arity `5 d n` and
straight-line circuit size `L = 5 d n²`, yet is `(⌊n^{1 + 1/(2d)}⌋, d)`-elusive over every field
`G` of size `> n²`, refuting `CutHypothesis` for every `L ≥ 5 d n²`. -/
theorem razModMap_refutes_cutHypothesis {G : Type} [Field G] {n d L : ℕ} [Fact (Nat.Prime n)]
    (hd : 1 ≤ d) (hlog : 100 * d ≤ Nat.log 2 n) (hL : 5 * d * n ^ 2 ≤ L)
    (hfield : Infinite G ∨ ∃ (_ : Fintype G), n * n < Fintype.card G) :
    ¬ CutHypothesis (razModMap (F := G) n d) L
      (Nat.floor ((n : ℝ) ^ (1 + 1 / (2 * (d : ℝ))))) d := by
  have hn_pos : 0 < n := (Fact.out : Nat.Prime n).pos
  have hn2_pow : 2 ^ (100 * d) ≤ n :=
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlog).trans (Nat.pow_log_le_self 2 hn_pos.ne')
  have hdn : 5 * d ≤ n := (five_mul_le_two_pow_100_mul d).trans hn2_pow
  obtain ⟨hWF, hsz, hf⟩ := razModMapCircuit_spec (F := G) hd hdn
  exact not_cutHypothesis_of_elusive_circuit (raz_lemma_4_1 hd hlog hfield)
    (razModMapCircuit n d) hWF (hsz.trans hL) hf

end RazLemma41

/-! ## Section 3: Zero-Overhead Circuit Specializations, Monomial-Coefficient Liftings `f̃`,
and Raz (2010) Propositions 3.5–3.7, 5.4–5.6, Corollaries 3.8–3.9, 5.7–5.8 -/

section CoeffLiftAndCircuitLBs

/-- Restrict a multi-output circuit's outputs via a reindexing map `σ : Fin m' → Fin m`. -/
def uCircRestrictOutputs {R : Type} {N m m' : ℕ} (C : UArithCircuit R N m)
    (σ : Fin m' → Fin m) : UArithCircuit R N m' where
  nodes := C.nodes
  outputs := fun j => C.outputs (σ j)

private theorem uCircRestrictOutputs_spec {R : Type} [CommRing R] {N m m' : ℕ}
    (C : UArithCircuit R N m) (σ : Fin m' → Fin m) (hwf : C.WellFormed = true) :
    (uCircRestrictOutputs C σ).WellFormed = true ∧
    (uCircRestrictOutputs C σ).size = C.size ∧
    (uCircRestrictOutputs C σ).depth = C.depth ∧
    (uCircRestrictOutputs C σ).maxProdFanin = C.maxProdFanin ∧
    ∀ j : Fin m', (uCircRestrictOutputs C σ).toMvPolyVec j = C.toMvPolyVec (σ j) := by
  simp only [UArithCircuit.WellFormed, UArithGraph.WellFormed, UArithCircuit.toGraph,
    Bool.and_eq_true, List.all_eq_true] at hwf ⊢
  refine ⟨⟨hwf.1, fun j _ => hwf.2 (σ j) (List.mem_finRange _)⟩, rfl, rfl, rfl, fun _ => rfl⟩

/-- Permute the input variables of a `UArithCircuit` by `π : Equiv.Perm (Fin N)`. -/
def uCircPermuteVars {R : Type} {N m : ℕ} (π : Equiv.Perm (Fin N))
    (C : UArithCircuit R N m) : UArithCircuit R N m where
  nodes := C.nodes.map fun nd =>
    match nd.kind with
    | .var i => ⟨.var (π i), nd.edges⟩
    | k => ⟨k, nd.edges⟩
  outputs := C.outputs

private theorem uCircPermuteVars_spec {R : Type} [CommRing R] {N m : ℕ}
    (π : Equiv.Perm (Fin N)) (C : UArithCircuit R N m) (hwf : C.WellFormed = true) :
    (uCircPermuteVars π C).WellFormed = true ∧
    (uCircPermuteVars π C).size = C.size ∧
    (uCircPermuteVars π C).depth = C.depth ∧
    (uCircPermuteVars π C).maxProdFanin = C.maxProdFanin ∧
    ∀ j : Fin m, (uCircPermuteVars π C).toMvPolyVec j = MvPolynomial.rename π (C.toMvPolyVec j) := by
  let fnd : UCircNode R N → UCircNode R N := fun nd =>
    match nd.kind with
    | .var i => ⟨.var (π i), nd.edges⟩
    | k => ⟨k, nd.edges⟩
  have hfnd_edges : ∀ nd, (fnd nd).edges = nd.edges := fun nd => by
    cases hkd : nd.kind <;> simp [fnd, hkd]
  have hval : ∀ k (ns : List (UCircNode R N)),
      uGraphNodesValidFrom k ((ns.map fnd).map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)) =
      uGraphNodesValidFrom k (ns.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)) := by
    intro k ns
    induction ns generalizing k with
    | nil => rfl
    | cons nd ns ih =>
        simp only [List.map_cons, uGraphNodesValidFrom]
        have hloc : (⟨(fnd nd).kind, (fnd nd).edges.map Prod.fst⟩ : UGraphNode N).valid k =
            (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N).valid k := by
          cases hkd : nd.kind <;> simp [fnd, hkd, UGraphNode.valid]
        rw [hloc, ih (k + 1)]
  have hdep_eq : ∀ (ns : List (UCircNode R N)) (acc : List ℕ),
      ((ns.map fnd).map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)).foldl
        (fun ds gnd => ds ++ [gnd.depthStep ds]) acc =
      (ns.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)).foldl
        (fun ds gnd => ds ++ [gnd.depthStep ds]) acc := by
    intro ns
    induction ns with
    | nil => intro acc; rfl
    | cons nd ns ih =>
        intro acc
        simp only [List.map_cons, List.foldl_cons]
        have hst : (⟨(fnd nd).kind, (fnd nd).edges.map Prod.fst⟩ : UGraphNode N).depthStep acc =
            (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N).depthStep acc := by
          cases hkd : nd.kind <;> simp [fnd, hkd, UGraphNode.depthStep]
        rw [hst, ih]
  have hmpf : ∀ (ns : List (UCircNode R N)) (a : ℕ),
      ((ns.map fnd).map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)).foldl
        (fun acc gnd => if gnd.kind = .prod then max acc gnd.children.length else acc) a =
      (ns.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode N)).foldl
        (fun acc gnd => if gnd.kind = .prod then max acc gnd.children.length else acc) a := by
    intro ns
    induction ns with
    | nil => intro a; rfl
    | cons nd ns ih =>
        intro a; simp only [List.map_cons, List.foldl_cons]
        cases hkd : nd.kind with
        | constOne => simp only [fnd, hkd, reduceCtorEq, ↓reduceIte, ih]
        | var _ => simp only [fnd, hkd, reduceCtorEq, ↓reduceIte, ih]
        | sum => simp only [fnd, hkd, reduceCtorEq, ↓reduceIte, ih]
        | prod => simp only [fnd, hkd, ↓reduceIte, ih]
  have heval : ∀ (ns : List (UCircNode R N)) (acc : List (MvPolynomial (Fin N) R)),
      (ns.map fnd).foldl (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals])
        (acc.map (MvPolynomial.rename π)) =
      (ns.foldl (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) acc).map
        (MvPolynomial.rename π) := by
    intro ns
    induction ns with
    | nil => intro acc; rfl
    | cons nd ns ih =>
        intro acc
        have hgd : ∀ u, (acc.map (MvPolynomial.rename π)).getD u 0 =
            MvPolynomial.rename π (acc.getD u 0) := by
          intro u; induction acc generalizing u with
          | nil => simp
          | cons x xs ihx => cases u with | zero => rfl | succ u => exact ihx u
        have hst : (fnd nd).evalStep MvPolynomial.C MvPolynomial.X (acc.map (MvPolynomial.rename π)) =
            MvPolynomial.rename π (nd.evalStep MvPolynomial.C MvPolynomial.X acc) := by
          cases hkd : nd.kind <;>
            simp only [fnd, hkd, UCircNode.evalStep, map_one, MvPolynomial.rename_X,
              map_list_sum, map_list_prod, List.map_map, Function.comp_def, map_mul,
              MvPolynomial.rename_C, hgd]
        rw [List.map_cons, List.foldl_cons, List.foldl_cons, hst, ← List.map_singleton,
          ← List.map_append]
        exact ih _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [UArithCircuit.WellFormed, UArithGraph.WellFormed, UArithCircuit.toGraph,
      uCircPermuteVars, Bool.and_eq_true, List.all_eq_true, List.length_map] at hwf ⊢
    exact ⟨by rw [hval]; exact hwf.1, hwf.2⟩
  · rw [uCirc_size_eq_uTotalEdges, uCirc_size_eq_uTotalEdges]
    simp only [uCircPermuteVars, uTotalEdges, List.map_map]
    congr 1; apply List.map_congr_left; intro nd _
    exact congrArg List.length (hfnd_edges nd)
  · unfold UArithCircuit.depth UArithGraph.depth UArithGraph.nodeDepths UArithCircuit.toGraph
    dsimp only [uCircPermuteVars]; rw [hdep_eq]
  · unfold UArithCircuit.maxProdFanin UArithGraph.maxProdFanin UArithCircuit.toGraph
    dsimp only [uCircPermuteVars]; rw [hmpf]
  · intro j
    unfold UArithCircuit.toMvPolyVec UArithCircuit.evalRingVec UArithCircuit.evalWires
    dsimp only [uCircPermuteVars]
    have h0 := heval C.nodes []
    rw [List.map_nil] at h0
    rw [h0]
    set vals := C.nodes.foldl (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) []
    have hgd : ∀ (l : List (MvPolynomial (Fin N) R)) u,
        (l.map (MvPolynomial.rename π)).getD u 0 = MvPolynomial.rename π (l.getD u 0) := by
      intro l; induction l with
      | nil => intro u; simp
      | cons x xs ih => intro u; cases u with | zero => rfl | succ u => exact ih u
    exact hgd vals (C.outputs j)

/-- Set the last `m'` variables of a `UArithCircuit R (K + m') m` to `0` by replacing every
`.var v` (`K ≤ v.val`) with a fanin-0 `.sum` gate (`0` edges, depth `0`). -/
def uCircDropRightZero {R : Type} {K m' m : ℕ} (C : UArithCircuit R (K + m') m) :
    UArithCircuit R K m where
  nodes := C.nodes.map fun nd =>
    match nd.kind with
    | .constOne => ⟨.constOne, nd.edges⟩
    | .var v => if h : v.val < K then ⟨.var ⟨v.val, h⟩, nd.edges⟩ else ⟨.sum, nd.edges⟩
    | .sum => ⟨.sum, nd.edges⟩
    | .prod => ⟨.prod, nd.edges⟩
  outputs := C.outputs

private theorem uCircDropRightZero_spec {R : Type} [CommRing R] {K m' m : ℕ}
    (C : UArithCircuit R (K + m') m) (hwf : C.WellFormed = true) :
    (uCircDropRightZero C).WellFormed = true ∧
    (uCircDropRightZero C).size = C.size ∧
    (uCircDropRightZero C).depth = C.depth ∧
    (uCircDropRightZero C).maxProdFanin = C.maxProdFanin ∧
    ∀ j : Fin m, (uCircDropRightZero C).toMvPolyVec j =
      MvPolynomial.eval₂ MvPolynomial.C
        (fun v : Fin (K + m') => if h : v.val < K then MvPolynomial.X ⟨v.val, h⟩ else 0)
        (C.toMvPolyVec j) := by
  let fnd : UCircNode R (K + m') → UCircNode R K := fun nd =>
    match nd.kind with
    | .constOne => ⟨.constOne, nd.edges⟩
    | .var v => if h : v.val < K then ⟨.var ⟨v.val, h⟩, nd.edges⟩ else ⟨.sum, nd.edges⟩
    | .sum => ⟨.sum, nd.edges⟩
    | .prod => ⟨.prod, nd.edges⟩
  have hfnd_edges : ∀ nd, (fnd nd).edges = nd.edges := fun nd => by
    cases hkd : nd.kind with
    | var v => by_cases h : v.val < K <;> simp [fnd, hkd, h]
    | _ => simp [fnd, hkd]
  have hwf' := hwf
  simp only [UArithCircuit.WellFormed, UArithGraph.WellFormed, UArithCircuit.toGraph,
    Bool.and_eq_true, List.all_eq_true, List.length_map] at hwf'
  have hval : ∀ k (ns : List (UCircNode R (K + m'))),
      uGraphNodesValidFrom k (ns.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode (K + m'))) = true →
      uGraphNodesValidFrom k ((ns.map fnd).map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode K)) = true := by
    intro k ns
    induction ns generalizing k with
    | nil => intro _; rfl
    | cons nd ns ih =>
        intro h
        simp only [List.map_cons, uGraphNodesValidFrom, Bool.and_eq_true] at h ⊢
        refine ⟨?_, ih (k + 1) h.2⟩
        cases hkd : nd.kind with
        | constOne => simpa [fnd, hkd, UGraphNode.valid] using h.1
        | sum => simpa [fnd, hkd, UGraphNode.valid] using h.1
        | prod => simpa [fnd, hkd, UGraphNode.valid] using h.1
        | var v =>
            by_cases hv : v.val < K
            · simpa [fnd, hkd, hv, UGraphNode.valid] using h.1
            · simp only [fnd, hkd, hv, ↓reduceDIte, UGraphNode.valid, Bool.true_and]
              have h1 := h.1
              simp only [hkd, UGraphNode.valid, Bool.and_eq_true] at h1
              exact h1.2
  have hdep_eq : ∀ k (ns : List (UCircNode R (K + m'))) (acc : List ℕ),
      uGraphNodesValidFrom k (ns.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode (K + m'))) = true →
      ((ns.map fnd).map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode K)).foldl
        (fun ds gnd => ds ++ [gnd.depthStep ds]) acc =
      (ns.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode (K + m'))).foldl
        (fun ds gnd => ds ++ [gnd.depthStep ds]) acc := by
    intro k ns
    induction ns generalizing k with
    | nil => intro _ _; rfl
    | cons nd ns ih =>
        intro acc h
        simp only [List.map_cons, uGraphNodesValidFrom, Bool.and_eq_true] at h
        simp only [List.map_cons, List.foldl_cons]
        have hst : (⟨(fnd nd).kind, (fnd nd).edges.map Prod.fst⟩ : UGraphNode K).depthStep acc =
            (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode (K + m')).depthStep acc := by
          cases hkd : nd.kind with
          | constOne => simp [fnd, hkd, UGraphNode.depthStep]
          | sum => simp [fnd, hkd, UGraphNode.depthStep]
          | prod => simp [fnd, hkd, UGraphNode.depthStep]
          | var v =>
              have h1 := h.1
              simp only [hkd, UGraphNode.valid, Bool.and_eq_true] at h1
              have hemp : (nd.edges.map Prod.fst).isEmpty = true := h1.1
              by_cases hv : v.val < K
              · simp [fnd, hkd, hv, UGraphNode.depthStep]
              · simp [fnd, hkd, hv, UGraphNode.depthStep, hemp]
        rw [hst]
        exact ih (k + 1) _ h.2
  have hmpf : ∀ (ns : List (UCircNode R (K + m'))) (a : ℕ),
      ((ns.map fnd).map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode K)).foldl
        (fun acc gnd => if gnd.kind = .prod then max acc gnd.children.length else acc) a =
      (ns.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode (K + m'))).foldl
        (fun acc gnd => if gnd.kind = .prod then max acc gnd.children.length else acc) a := by
    intro ns
    induction ns with
    | nil => intro a; rfl
    | cons nd ns ih =>
        intro a; simp only [List.map_cons, List.foldl_cons]
        cases hkd : nd.kind with
        | var v =>
            by_cases hv : v.val < K
            · simp only [fnd, hkd, hv, ↓reduceDIte, reduceCtorEq, ↓reduceIte, ih]
            · simp only [fnd, hkd, hv, ↓reduceDIte, reduceCtorEq, ↓reduceIte, ih]
        | constOne => simp only [fnd, hkd, reduceCtorEq, ↓reduceIte, ih]
        | sum => simp only [fnd, hkd, reduceCtorEq, ↓reduceIte, ih]
        | prod => simp only [fnd, hkd, ↓reduceIte, ih]
  let ψ : MvPolynomial (Fin (K + m')) R →+* MvPolynomial (Fin K) R :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun v : Fin (K + m') => if h : v.val < K then MvPolynomial.X ⟨v.val, h⟩ else 0)
  have heval : ∀ k (ns : List (UCircNode R (K + m'))) (acc : List (MvPolynomial (Fin (K + m')) R)),
      uGraphNodesValidFrom k (ns.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode (K + m'))) = true →
      (ns.map fnd).foldl (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals])
        (acc.map ψ) =
      (ns.foldl (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) acc).map ψ := by
    intro k ns
    induction ns generalizing k with
    | nil => intro _ _; rfl
    | cons nd ns ih =>
        intro acc h
        simp only [List.map_cons, uGraphNodesValidFrom, Bool.and_eq_true] at h
        have hgd : ∀ u, (acc.map ψ).getD u 0 = ψ (acc.getD u 0) := by
          intro u; induction acc generalizing u with
          | nil => simp
          | cons x xs ihx => cases u with | zero => rfl | succ u => exact ihx u
        have hst : (fnd nd).evalStep MvPolynomial.C MvPolynomial.X (acc.map ψ) =
            ψ (nd.evalStep MvPolynomial.C MvPolynomial.X acc) := by
          cases hkd : nd.kind with
          | constOne => simp [fnd, hkd, UCircNode.evalStep]
          | sum =>
              simp only [fnd, hkd, UCircNode.evalStep, map_list_sum, List.map_map,
                Function.comp_def, map_mul, hgd]
              congr 1; apply List.map_congr_left; intro e _; simp [ψ]
          | prod =>
              simp only [fnd, hkd, UCircNode.evalStep, map_list_prod, List.map_map,
                Function.comp_def, map_mul, hgd]
              congr 1; apply List.map_congr_left; intro e _; simp [ψ]
          | var v =>
              have hed0 : nd.edges = [] := by
                have h1 := h.1
                simp only [hkd, UGraphNode.valid, Bool.and_eq_true] at h1
                have hemp : (nd.edges.map Prod.fst).isEmpty = true := h1.1
                cases hed : nd.edges with
                | nil => rfl
                | cons _ _ => rw [hed] at hemp; simp at hemp
              by_cases hv : v.val < K
              · simp [fnd, hkd, hv, UCircNode.evalStep, ψ]
              · simp [fnd, hkd, hv, UCircNode.evalStep, ψ, hed0]
        rw [List.map_cons, List.foldl_cons, List.foldl_cons, hst, ← List.map_singleton,
          ← List.map_append]
        exact ih (k + 1) _ h.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [UArithCircuit.WellFormed, UArithGraph.WellFormed, UArithCircuit.toGraph,
      uCircDropRightZero, Bool.and_eq_true, List.all_eq_true, List.length_map]
    exact ⟨hval 0 C.nodes hwf'.1, hwf'.2⟩
  · rw [uCirc_size_eq_uTotalEdges, uCirc_size_eq_uTotalEdges]
    simp only [uCircDropRightZero, uTotalEdges, List.map_map]
    congr 1; apply List.map_congr_left; intro nd _
    exact congrArg List.length (hfnd_edges nd)
  · unfold UArithCircuit.depth UArithGraph.depth UArithGraph.nodeDepths UArithCircuit.toGraph
    dsimp only [uCircDropRightZero]; rw [hdep_eq 0 C.nodes [] hwf'.1]
  · unfold UArithCircuit.maxProdFanin UArithGraph.maxProdFanin UArithCircuit.toGraph
    dsimp only [uCircDropRightZero]; rw [hmpf]
  · intro j
    unfold UArithCircuit.toMvPolyVec UArithCircuit.evalRingVec UArithCircuit.evalWires
    dsimp only [uCircDropRightZero]
    have h0 := heval 0 C.nodes [] hwf'.1
    rw [List.map_nil] at h0
    rw [h0]
    set vals := C.nodes.foldl (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) []
    have hgd : ∀ (l : List (MvPolynomial (Fin (K + m')) R)) u,
        (l.map ψ).getD u 0 = ψ (l.getD u 0) := by
      intro l; induction l with
      | nil => intro u; simp
      | cons x xs ih => intro u; cases u with | zero => rfl | succ u => exact ih u
    exact hgd vals (C.outputs j)

/-- Zero-overhead left-variable specialization of a `UArithCircuit R (N + n) m` across a ring
homomorphism `φ : R →+* S` and values `a : Fin N → S`: replaces each `.var (castAdd n i)` leaf by
`.constOne` and folds the scalar `a i` into every parent's incoming edge weight. Preserves
`WellFormed`, `size`, `depth`, and `maxProdFanin` identically, and evaluates every non-left-variable
wire to `eval₂ (C ∘ φ) (Fin.append (C ∘ a) X)`. -/
def uCircSubstLeft {R S : Type} [CommRing R] [CommRing S] {N n m : ℕ}
    (φ : R →+* S) (a : Fin N → S) (C : UArithCircuit R (N + n) m) : UArithCircuit S n m :=
  let leftVal : ℕ → S := fun u =>
    match C.nodes[u]? with
    | some nd =>
        match nd.kind with
        | .var v => if h : v.val < N then a ⟨v.val, h⟩ else 1
        | _ => 1
    | none => 1
  { nodes := C.nodes.map fun nd =>
      let newKind : UNodeKind n :=
        match nd.kind with
        | .constOne => .constOne
        | .var v => if h : v.val < N then .constOne else .var ⟨v.val - N, by omega⟩
        | .sum => .sum
        | .prod => .prod
      ⟨newKind, nd.edges.map fun (u, w) => (u, φ w * leftVal u)⟩
    outputs := C.outputs }

private theorem uCircSubstLeft_spec {R S : Type} [CommRing R] [CommRing S] {N n m : ℕ}
    (φ : R →+* S) (a : Fin N → S) (C : UArithCircuit R (N + n) m)
    (hwf : C.WellFormed = true)
    (hout_not_left : ∀ j : Fin m, ∀ i : Fin N,
      (C.nodes[C.outputs j]?.map UCircNode.kind) ≠ some (.var (Fin.castAdd n i))) :
    (uCircSubstLeft φ a C).WellFormed = true ∧
    (uCircSubstLeft φ a C).size = C.size ∧
    (uCircSubstLeft φ a C).depth = C.depth ∧
    (uCircSubstLeft φ a C).maxProdFanin = C.maxProdFanin ∧
    ∀ j : Fin m, (uCircSubstLeft φ a C).toMvPolyVec j =
      MvPolynomial.eval₂ (MvPolynomial.C.comp φ)
        (fun v : Fin (N + n) => if h : v.val < N then MvPolynomial.C (a ⟨v.val, h⟩)
          else MvPolynomial.X ⟨v.val - N, by omega⟩)
        (C.toMvPolyVec j) := by
  let leftVal : ℕ → S := fun u =>
    match C.nodes[u]? with
    | some nd =>
        match nd.kind with
        | .var v => if h : v.val < N then a ⟨v.val, h⟩ else 1
        | _ => 1
    | none => 1
  let fnd : UCircNode R (N + n) → UCircNode S n := fun nd =>
    let newKind : UNodeKind n :=
      match nd.kind with
      | .constOne => .constOne
      | .var v => if h : v.val < N then .constOne else .var ⟨v.val - N, by omega⟩
      | .sum => .sum
      | .prod => .prod
    ⟨newKind, nd.edges.map fun (u, w) => (u, φ w * leftVal u)⟩
  have hfnd_ch : ∀ nd, (fnd nd).edges.map Prod.fst = nd.edges.map Prod.fst := fun nd => by
    simp [fnd, List.map_map, Function.comp_def]
  have hfnd_len : ∀ nd, (fnd nd).edges.length = nd.edges.length := fun nd => by
    simp [fnd]
  have hwf' := hwf
  simp only [UArithCircuit.WellFormed, UArithGraph.WellFormed, UArithCircuit.toGraph,
    Bool.and_eq_true, List.all_eq_true, List.length_map] at hwf'
  have hval : ∀ k (ns : List (UCircNode R (N + n))),
      uGraphNodesValidFrom k ((ns.map fnd).map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode n)) =
      uGraphNodesValidFrom k (ns.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode (N + n))) := by
    intro k ns
    induction ns generalizing k with
    | nil => rfl
    | cons nd ns ih =>
        simp only [List.map_cons, uGraphNodesValidFrom]
        have hloc : (⟨(fnd nd).kind, (fnd nd).edges.map Prod.fst⟩ : UGraphNode n).valid k =
            (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode (N + n)).valid k := by
          cases hkd : nd.kind with
          | var v => by_cases hv : v.val < N <;> simp [fnd, hkd, hv, UGraphNode.valid, List.map_map, Function.comp_def]
          | _ => simp [fnd, hkd, UGraphNode.valid, List.map_map, Function.comp_def]
        rw [hloc, ih (k + 1)]
  have hdep_eq : ∀ (ns : List (UCircNode R (N + n))) (acc : List ℕ),
      ((ns.map fnd).map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode n)).foldl
        (fun ds gnd => ds ++ [gnd.depthStep ds]) acc =
      (ns.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode (N + n))).foldl
        (fun ds gnd => ds ++ [gnd.depthStep ds]) acc := by
    intro ns
    induction ns with
    | nil => intro acc; rfl
    | cons nd ns ih =>
        intro acc
        simp only [List.map_cons, List.foldl_cons]
        have hst : (⟨(fnd nd).kind, (fnd nd).edges.map Prod.fst⟩ : UGraphNode n).depthStep acc =
            (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode (N + n)).depthStep acc := by
          cases hkd : nd.kind with
          | var v =>
              by_cases hv : v.val < N <;>
                simp [fnd, hkd, hv, UGraphNode.depthStep, List.map_map, Function.comp_def]
          | _ => simp [fnd, hkd, UGraphNode.depthStep, List.map_map, Function.comp_def]
        rw [hst, ih]
  have hmpf : ∀ (ns : List (UCircNode R (N + n))) (a0 : ℕ),
      ((ns.map fnd).map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode n)).foldl
        (fun acc gnd => if gnd.kind = .prod then max acc gnd.children.length else acc) a0 =
      (ns.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode (N + n))).foldl
        (fun acc gnd => if gnd.kind = .prod then max acc gnd.children.length else acc) a0 := by
    intro ns
    induction ns with
    | nil => intro a0; rfl
    | cons nd ns ih =>
        intro a0; simp only [List.map_cons, List.foldl_cons]
        cases hkd : nd.kind with
        | var v =>
            by_cases hv : v.val < N
            · simp only [fnd, hkd, hv, ↓reduceDIte, reduceCtorEq, ↓reduceIte, ih]
            · simp only [fnd, hkd, hv, ↓reduceDIte, reduceCtorEq, ↓reduceIte, ih]
        | constOne => simp only [fnd, hkd, reduceCtorEq, ↓reduceIte, ih]
        | sum => simp only [fnd, hkd, reduceCtorEq, ↓reduceIte, ih]
        | prod => simp only [fnd, hkd, ↓reduceIte, List.length_map, ih]
  let ψ : MvPolynomial (Fin (N + n)) R →+* MvPolynomial (Fin n) S :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp φ)
      (fun v : Fin (N + n) => if h : v.val < N then MvPolynomial.C (a ⟨v.val, h⟩)
        else MvPolynomial.X ⟨v.val - N, by omega⟩)
  have hwire_eval : ∀ (v : ℕ) (hv : v < C.nodes.length),
      MvPolynomial.C (leftVal v) * uWirePoly (C.nodes.map fnd) v = ψ (C.toMvPolyWire v) ∧
      ((∀ i : Fin N, (C.nodes[v]).kind ≠ .var (Fin.castAdd n i)) →
        uWirePoly (C.nodes.map fnd) v = ψ (C.toMvPolyWire v)) := by
    intro v
    induction v using Nat.strong_induction_on with
    | h v ih =>
        intro hv
        have hv_val := (uGraphNodesValidFrom_iff _ 0).mp hwf'.1 v (by simpa using hv)
        simp only [Nat.zero_add, List.getElem_map, UGraphNode.valid, Bool.and_eq_true,
          List.all_eq_true, List.mem_map, decide_eq_true_eq, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂] at hv_val
        have hstepC : C.toMvPolyWire v =
            (C.nodes[v]).evalStep MvPolynomial.C MvPolynomial.X
              ((C.nodes.take v).foldl
                (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) []) :=
          uWirePoly_getD_eq_step C.nodes hv
        have hstepS : uWirePoly (C.nodes.map fnd) v =
            (fnd (C.nodes[v])).evalStep MvPolynomial.C MvPolynomial.X
              (((C.nodes.map fnd).take v).foldl
                (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) []) := by
          have hv' : v < (C.nodes.map fnd).length := by simpa using hv
          simpa [List.getElem_map] using uWirePoly_getD_eq_step (C.nodes.map fnd) hv'
        have htakeC : ∀ u < v,
            ((C.nodes.take v).foldl
              (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) []).getD u 0 =
              C.toMvPolyWire u := by
          intro u hu
          have hsp : C.nodes = C.nodes.take v ++ C.nodes.drop v := (List.take_append_drop v C.nodes).symm
          have hlt : u < (C.nodes.take v).length := by rw [List.length_take_of_le (Nat.le_of_lt hv)]; exact hu
          change uWirePoly (C.nodes.take v) u = uWirePoly C.nodes u
          conv_rhs => rw [hsp]
          exact (uWirePoly_append_left (C.nodes.take v) (C.nodes.drop v) hlt).symm
        have htakeS : ∀ u < v,
            (((C.nodes.map fnd).take v).foldl
              (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) []).getD u 0 =
              uWirePoly (C.nodes.map fnd) u := by
          intro u hu
          have hv' : v < (C.nodes.map fnd).length := by simpa using hv
          have hsp : C.nodes.map fnd = (C.nodes.map fnd).take v ++ (C.nodes.map fnd).drop v :=
            (List.take_append_drop v _).symm
          have hlt : u < ((C.nodes.map fnd).take v).length := by
            rw [List.length_take_of_le (Nat.le_of_lt hv')]; exact hu
          change uWirePoly ((C.nodes.map fnd).take v) u = uWirePoly (C.nodes.map fnd) u
          conv_rhs => rw [hsp]
          exact (uWirePoly_append_left ((C.nodes.map fnd).take v) ((C.nodes.map fnd).drop v) hlt).symm
        have hgetv : C.nodes[v]? = some (C.nodes[v]) := List.getElem?_eq_getElem hv
        cases hkd : (C.nodes[v]).kind with
        | constOne =>
            have hlv : leftVal v = 1 := by simp [leftVal, hgetv, hkd]
            rw [hstepS, hstepC, hlv]
            simp [fnd, hkd, UCircNode.evalStep]
        | var x =>
            by_cases hx : x.val < N
            · have hlv : leftVal v = a ⟨x.val, hx⟩ := by simp [leftVal, hgetv, hkd, hx]
              refine ⟨?_, fun hne => ?_⟩
              · rw [hstepS, hstepC, hlv]
                simp [fnd, hkd, hx, UCircNode.evalStep, ψ]
              · exfalso
                apply hne ⟨x.val, hx⟩
                exact congrArg UNodeKind.var (Fin.ext rfl)
            · have hlv : leftVal v = 1 := by simp [leftVal, hgetv, hkd, hx]
              rw [hstepS, hstepC, hlv]
              simp [fnd, hkd, hx, UCircNode.evalStep, ψ]
        | sum =>
            have hlv : leftVal v = 1 := by simp [leftVal, hgetv, hkd]
            have heq : uWirePoly (C.nodes.map fnd) v = ψ (C.toMvPolyWire v) := by
              rw [hstepS, hstepC,
                Raz10BaurStrassenUArith.uCircEvalStep_sum _ _ _ (fnd (C.nodes[v])) (by simp [fnd, hkd]),
                Raz10BaurStrassenUArith.uCircEvalStep_sum _ _ _ (C.nodes[v]) hkd]
              simp only [fnd, map_list_sum, List.map_map]
              congr 1; apply List.map_congr_left
              intro e he; rcases e with ⟨u, w⟩; dsimp only [Function.comp_def]
              have hu : u < v := hv_val.2 (u, w) he
              rw [htakeS u hu, htakeC u hu, map_mul, map_mul, mul_assoc, (ih u hu (lt_trans hu hv)).1]
              simp [ψ]
            exact ⟨by rw [hlv, map_one, one_mul, heq], fun _ => heq⟩
        | prod =>
            have hlv : leftVal v = 1 := by simp [leftVal, hgetv, hkd]
            have heq : uWirePoly (C.nodes.map fnd) v = ψ (C.toMvPolyWire v) := by
              rw [hstepS, hstepC,
                Raz10BaurStrassenUArith.uCircEvalStep_prod _ _ _ (fnd (C.nodes[v])) (by simp [fnd, hkd]),
                Raz10BaurStrassenUArith.uCircEvalStep_prod _ _ _ (C.nodes[v]) hkd]
              simp only [fnd, map_list_prod, List.map_map]
              congr 1; apply List.map_congr_left
              intro e he; rcases e with ⟨u, w⟩; dsimp only [Function.comp_def]
              have hu : u < v := hv_val.2 (u, w) he
              rw [htakeS u hu, htakeC u hu, map_mul, map_mul, mul_assoc, (ih u hu (lt_trans hu hv)).1]
              simp [ψ]
            exact ⟨by rw [hlv, map_one, one_mul, heq], fun _ => heq⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [UArithCircuit.WellFormed, UArithGraph.WellFormed, UArithCircuit.toGraph,
      uCircSubstLeft, Bool.and_eq_true, List.all_eq_true, List.length_map]
    exact ⟨by rw [hval]; exact hwf'.1, hwf'.2⟩
  · rw [uCirc_size_eq_uTotalEdges, uCirc_size_eq_uTotalEdges]
    simp only [uCircSubstLeft, uTotalEdges, List.map_map]
    congr 1; apply List.map_congr_left; intro nd _; exact hfnd_len nd
  · unfold UArithCircuit.depth UArithGraph.depth UArithGraph.nodeDepths UArithCircuit.toGraph
    dsimp only [uCircSubstLeft]; rw [hdep_eq]
  · unfold UArithCircuit.maxProdFanin UArithGraph.maxProdFanin UArithCircuit.toGraph
    dsimp only [uCircSubstLeft]; rw [hmpf]
  · intro j
    have hj_lt : C.outputs j < C.nodes.length := by
      simpa [decide_eq_true_eq] using hwf'.2 j (List.mem_finRange j)
    have hne : ∀ i : Fin N, (C.nodes[C.outputs j]).kind ≠ .var (Fin.castAdd n i) := by
      intro i hi
      apply hout_not_left j i
      rw [List.getElem?_eq_getElem hj_lt]; simp [hi]
    exact (hwire_eval (C.outputs j) hj_lt).2 hne

/-! ### Monomial-Coefficient Liftings `f̃` (Raz 2010, §§3.3–3.4 and §§5.3–5.4) -/

/-- Monomial-coefficient lifting of a polynomial map `f : PolyMap F N (n * C(n + r - 1, r))` into
an `n`-tuple of polynomials in `N + n` variables (`x ∈ F^N`, `z ∈ F^n`), homogeneous of degree `r`
in `z`: `(coeffLiftTuple hn r f i)(x, z) = ∑_k f_{i, k}(x) * z^{homogMonomAt hn r k}`. -/
noncomputable def coeffLiftTuple {F : Type} [CommRing F] {N n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (f : PolyMap F N (n * Nat.choose (n + r - 1) r)) :
    Fin n → MvPolynomial (Fin (N + n)) F :=
  fun i => ∑ k : Fin (Nat.choose (n + r - 1) r),
    MvPolynomial.rename (Fin.castAdd n) (f (finProdFinEquiv (i, k))) *
    MvPolynomial.rename (Fin.natAdd N) (MvPolynomial.monomial (homogMonomAt hn r k) 1)

/-- Single-polynomial monomial-coefficient lifting with `n` linear selector variables `w ∈ F^n`
(`N + 2n` total variables, i.e. `3n` variables when `N = n`; Raz 2010 §3.3):
`(coeffLiftSelector hn r f)(x, z, w) = ∑_i w_i * (coeffLiftTuple hn r f i)(x, z)`. -/
noncomputable def coeffLiftSelector {F : Type} [CommRing F] {N n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (f : PolyMap F N (n * Nat.choose (n + r - 1) r)) :
    MvPolynomial (Fin (N + n + n)) F :=
  ∑ i : Fin n,
    MvPolynomial.X (Fin.natAdd (N + n) i) *
    MvPolynomial.rename (Fin.castAdd n) (coeffLiftTuple hn r f i)

/-- Single-polynomial monomial-coefficient lifting of `f : PolyMap F N (C(n + r - 1, r))` in
`N + n` variables (`2n` variables when `N = n`; Raz 2010 §5.3):
`(coeffLiftSingle hn r f)(x, z) = ∑_k f_k(x) * z^{homogMonomAt hn r k}`. -/
noncomputable def coeffLiftSingle {F : Type} [CommRing F] {N n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (f : PolyMap F N (Nat.choose (n + r - 1) r)) :
    MvPolynomial (Fin (N + n)) F :=
  ∑ k : Fin (Nat.choose (n + r - 1) r),
    MvPolynomial.rename (Fin.castAdd n) (f k) *
    MvPolynomial.rename (Fin.natAdd N) (MvPolynomial.monomial (homogMonomAt hn r k) 1)

/-- Partial derivative of `coeffLiftSelector hn r f` with respect to selector variable `w_i`
recovers `coeffLiftTuple hn r f i` (lifted into the first `N + n` variables). -/
theorem pderiv_coeffLiftSelector {F : Type} [CommRing F] {N n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (f : PolyMap F N (n * Nat.choose (n + r - 1) r)) (i : Fin n) :
    MvPolynomial.pderiv (Fin.natAdd (N + n) i) (coeffLiftSelector hn r f) =
      MvPolynomial.rename (Fin.castAdd n) (coeffLiftTuple hn r f i) := by
  unfold coeffLiftSelector
  rw [map_sum]
  rw [Finset.sum_eq_single i]
  · rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_eq_same, one_mul]
    have h0 : MvPolynomial.pderiv (Fin.natAdd (N + n) i)
        (MvPolynomial.rename (Fin.castAdd n) (coeffLiftTuple hn r f i)) = 0 := by
      have hgen : ∀ (p : MvPolynomial (Fin (N + n)) F),
          MvPolynomial.pderiv (Fin.natAdd (N + n) i) (MvPolynomial.rename (Fin.castAdd n) p) = 0 := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C a => simp
        | add p q ihp ihq => simp [map_add, ihp, ihq]
        | mul_X p v ihp =>
            rw [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, ihp, zero_mul, zero_add,
              MvPolynomial.pderiv_X]
            have hne : Fin.castAdd n v ≠ Fin.natAdd (N + n) i := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            simp [hne]
      exact hgen _
    rw [h0, mul_zero, add_zero]
  · intro j _ hji
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
    have hne : Fin.natAdd (N + n) j ≠ Fin.natAdd (N + n) i := by
      intro h; apply hji; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega
    have h0 : MvPolynomial.pderiv (Fin.natAdd (N + n) i)
        (MvPolynomial.rename (Fin.castAdd n) (coeffLiftTuple hn r f j)) = 0 := by
      have hgen : ∀ (p : MvPolynomial (Fin (N + n)) F),
          MvPolynomial.pderiv (Fin.natAdd (N + n) i) (MvPolynomial.rename (Fin.castAdd n) p) = 0 := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C a => simp
        | add p q ihp ihq => simp [map_add, ihp, ihq]
        | mul_X p v ihp =>
            rw [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, ihp, zero_mul, zero_add,
              MvPolynomial.pderiv_X]
            have hne' : Fin.castAdd n v ≠ Fin.natAdd (N + n) i := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            simp [hne']
      exact hgen _
    simp [hne, h0]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Raz (2010) Proposition 3.5 (Substitution of `x = a` into `coeffLiftTuple`):**
Specializing the `x`-variables of `coeffLiftTuple hn r f` to `a : Fin N → G` (across any ring
homomorphism `ι : F →+* G`) produces `vecFromCoeffs hn r ((PolyMap.map ι f).evalAt a)`, whose
coordinates are homogeneous of degree `r` in `z` and whose coefficient vector under
`coeffIsoVec hn r` equals `(PolyMap.map ι f).evalAt a`. -/
theorem substX_coeffLiftTuple {F G : Type} [CommRing F] [CommRing G] {N n : ℕ}
    (hn : 1 ≤ n) (r : ℕ) (ι : F →+* G)
    (f : PolyMap F N (n * Nat.choose (n + r - 1) r)) (a : Fin N → G) (i : Fin n) :
    MvPolynomial.eval₂ (MvPolynomial.C.comp ι)
      (fun v : Fin (N + n) => if h : v.val < N then MvPolynomial.C (a ⟨v.val, h⟩)
        else MvPolynomial.X ⟨v.val - N, by omega⟩)
      (coeffLiftTuple hn r f i) =
    vecFromCoeffs hn r (fun idx => MvPolynomial.eval₂ ι a (f idx)) i := by
  let ψ : MvPolynomial (Fin (N + n)) F →+* MvPolynomial (Fin n) G :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp ι)
      (fun v : Fin (N + n) => if h : v.val < N then MvPolynomial.C (a ⟨v.val, h⟩)
        else MvPolynomial.X ⟨v.val - N, by omega⟩)
  change ψ (coeffLiftTuple hn r f i) = _
  unfold coeffLiftTuple vecFromCoeffs polyFromCoeffs
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul]
  have hL : ψ (MvPolynomial.rename (Fin.castAdd n) (f (finProdFinEquiv (i, k)))) =
      MvPolynomial.C (MvPolynomial.eval₂ ι a (f (finProdFinEquiv (i, k)))) := by
    have hcomp : ψ.comp (MvPolynomial.rename (Fin.castAdd n)).toRingHom =
        MvPolynomial.C.comp (MvPolynomial.eval₂Hom ι a) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ψ]
      · intro v; simp [ψ, v.isLt]
    exact RingHom.congr_fun hcomp _
  have hR : ψ (MvPolynomial.rename (Fin.natAdd N) (MvPolynomial.monomial (homogMonomAt hn r k) 1)) =
      MvPolynomial.monomial (homogMonomAt hn r k) 1 := by
    have hcomp : ψ.comp (MvPolynomial.rename (Fin.natAdd N)).toRingHom = MvPolynomial.map ι := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ψ]
      · intro v
        have hnot : ¬ (N + v.val < N) := by omega
        simp [ψ, hnot]
    have h1 := RingHom.congr_fun hcomp (MvPolynomial.monomial (homogMonomAt hn r k) (1 : F))
    simpa [MvPolynomial.map_monomial] using h1
  rw [hL, hR]

/-- **Raz (2010) Proposition 5.4 (Substitution of `x = a` into `coeffLiftSingle`):**
Specializing the `x`-variables of `coeffLiftSingle hn r f` to `a : Fin N → G` produces
`polyFromCoeffs hn r (fun k => eval₂ ι a (f k))`, homogeneous of degree `r` in `z`. -/
theorem substX_coeffLiftSingle {F G : Type} [CommRing F] [CommRing G] {N n : ℕ}
    (hn : 1 ≤ n) (r : ℕ) (ι : F →+* G)
    (f : PolyMap F N (Nat.choose (n + r - 1) r)) (a : Fin N → G) :
    MvPolynomial.eval₂ (MvPolynomial.C.comp ι)
      (fun v : Fin (N + n) => if h : v.val < N then MvPolynomial.C (a ⟨v.val, h⟩)
        else MvPolynomial.X ⟨v.val - N, by omega⟩)
      (coeffLiftSingle hn r f) =
    polyFromCoeffs hn r (fun k => MvPolynomial.eval₂ ι a (f k)) := by
  let ψ : MvPolynomial (Fin (N + n)) F →+* MvPolynomial (Fin n) G :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp ι)
      (fun v : Fin (N + n) => if h : v.val < N then MvPolynomial.C (a ⟨v.val, h⟩)
        else MvPolynomial.X ⟨v.val - N, by omega⟩)
  change ψ (coeffLiftSingle hn r f) = _
  unfold coeffLiftSingle polyFromCoeffs
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul]
  have hL : ψ (MvPolynomial.rename (Fin.castAdd n) (f k)) =
      MvPolynomial.C (MvPolynomial.eval₂ ι a (f k)) := by
    have hcomp : ψ.comp (MvPolynomial.rename (Fin.castAdd n)).toRingHom =
        MvPolynomial.C.comp (MvPolynomial.eval₂Hom ι a) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ψ]
      · intro v; simp [ψ, v.isLt]
    exact RingHom.congr_fun hcomp _
  have hR : ψ (MvPolynomial.rename (Fin.natAdd N) (MvPolynomial.monomial (homogMonomAt hn r k) 1)) =
      MvPolynomial.monomial (homogMonomAt hn r k) 1 := by
    have hcomp : ψ.comp (MvPolynomial.rename (Fin.natAdd N)).toRingHom = MvPolynomial.map ι := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ψ]
      · intro v
        have hnot : ¬ (N + v.val < N) := by omega
        simp [ψ, hnot]
    have h1 := RingHom.congr_fun hcomp (MvPolynomial.monomial (homogMonomAt hn r k) (1 : F))
    simpa [MvPolynomial.map_monomial] using h1
  rw [hL, hR]

private theorem eval_z_zero_monomial_homog {F : Type} [CommRing F] {N n r : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (k : Fin (Nat.choose (n + r - 1) r)) :
    MvPolynomial.eval₂ MvPolynomial.C
      (fun v : Fin (N + n) => if h : v.val < N then MvPolynomial.X ⟨v.val, h⟩ else (0 : MvPolynomial (Fin N) F))
      (MvPolynomial.rename (Fin.natAdd N) (MvPolynomial.monomial (homogMonomAt hn r k) (1 : F))) = 0 := by
  have hsum : (∑ j : Fin n, homogMonomAt hn r k j) = r := homogMonomAt_sum hn r k
  have hex : ∃ j : Fin n, 0 < homogMonomAt hn r k j := by
    by_contra hall
    push Not at hall
    have h0 : (∑ j : Fin n, homogMonomAt hn r k j) = 0 :=
      Finset.sum_eq_zero fun j _ => Nat.le_zero.mp (hall j)
    omega
  obtain ⟨j₀, hj₀⟩ := hex
  rw [MvPolynomial.rename_monomial, MvPolynomial.eval₂_monomial, map_one, one_mul]
  rw [Finsupp.prod]
  have hmd : (Finsupp.mapDomain (Fin.natAdd N) (homogMonomAt hn r k)) (Fin.natAdd N j₀) =
      homogMonomAt hn r k j₀ :=
    Finsupp.mapDomain_apply_of_injective (Fin.natAdd_injective n N) (homogMonomAt hn r k) j₀
  apply Finset.prod_eq_zero (i := Fin.natAdd N j₀)
  · rw [Finsupp.mem_support_iff, hmd]
    omega
  · have hnot : ¬ (N + j₀.val < N) := by omega
    rw [hmd]
    simp only [Fin.val_natAdd, hnot, ↓reduceDIte]
    exact zero_pow (by omega)

private theorem coeffLiftTuple_ne_X_left {F : Type} [Field F] {N n r : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (f : PolyMap F N (n * Nat.choose (n + r - 1) r))
    (j : Fin n) (i : Fin N) :
    coeffLiftTuple hn r f j ≠ MvPolynomial.X (Fin.castAdd n i) := by
  intro heq
  let ψ : MvPolynomial (Fin (N + n)) F →+* MvPolynomial (Fin N) F :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun v : Fin (N + n) => if h : v.val < N then MvPolynomial.X ⟨v.val, h⟩ else 0)
  have h1 := congrArg ψ heq
  have hL : ψ (coeffLiftTuple hn r f j) = 0 := by
    unfold coeffLiftTuple
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [map_mul]
    have h0 : ψ (MvPolynomial.rename (Fin.natAdd N) (MvPolynomial.monomial (homogMonomAt hn r k) 1)) = 0 :=
      eval_z_zero_monomial_homog hn hr k
    rw [h0, mul_zero]
  have hR : ψ (MvPolynomial.X (Fin.castAdd n i)) = MvPolynomial.X i := by
    simp [ψ, i.isLt]
  rw [hL, hR] at h1
  exact MvPolynomial.X_ne_zero i h1.symm

private theorem coeffLiftSingle_ne_X_left {F : Type} [Field F] {N n r : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (f : PolyMap F N (Nat.choose (n + r - 1) r))
    (i : Fin N) :
    coeffLiftSingle hn r f ≠ MvPolynomial.X (Fin.castAdd n i) := by
  intro heq
  let ψ : MvPolynomial (Fin (N + n)) F →+* MvPolynomial (Fin N) F :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun v : Fin (N + n) => if h : v.val < N then MvPolynomial.X ⟨v.val, h⟩ else 0)
  have h1 := congrArg ψ heq
  have hL : ψ (coeffLiftSingle hn r f) = 0 := by
    unfold coeffLiftSingle
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [map_mul]
    have h0 : ψ (MvPolynomial.rename (Fin.natAdd N) (MvPolynomial.monomial (homogMonomAt hn r k) 1)) = 0 :=
      eval_z_zero_monomial_homog hn hr k
    rw [h0, mul_zero]
  have hR : ψ (MvPolynomial.X (Fin.castAdd n i)) = MvPolynomial.X i := by
    simp [ψ, i.isLt]
  rw [hL, hR] at h1
  exact MvPolynomial.X_ne_zero i h1.symm

/-- Lift a polynomial map `PolyMap F N m` across a field homomorphism `ι : F →+* G`. -/
noncomputable def mapPolyMap {F G : Type} [Field F] [Field G] {N m : ℕ}
    (ι : F →+* G) (f : PolyMap F N m) : PolyMap G N m :=
  fun k => MvPolynomial.map ι (f k)

/-- **Raz (2010) Proposition 3.7 (Tuple Form):**
If `mapPolyMap ι f`'s image over an extension field `G ⊇ F` is not contained in the image of
`gammaGraph hn r (univHomogGraph n s₀ r)`, then every well-formed `UArithCircuit F (N + n) n`
computing `coeffLiftTuple hn r f` has `s₀ < Φ.size`. -/
theorem raz_prop_3_7_tuple {F G : Type} [Field F] [Field G] {N n s₀ r : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (ι : F →+* G)
    (f : PolyMap F N (n * Nat.choose (n + r - 1) r))
    (hnot : ¬ Set.range (PolyMap.evalAt (mapPolyMap ι f)) ⊆
      Set.range (PolyMap.evalAt (gammaGraph (F := G) hn r (univHomogGraph n s₀ r))))
    (Φ : UArithCircuit F (N + n) n) (hwf : Φ.WellFormed = true)
    (hcomp : Φ.toMvPolyVec = coeffLiftTuple hn r f) :
    s₀ < Φ.size := by
  by_contra hle
  push Not at hle
  apply hnot
  rintro _ ⟨a, rfl⟩
  have hwf' := hwf
  simp only [UArithCircuit.WellFormed, UArithGraph.WellFormed, UArithCircuit.toGraph,
    Bool.and_eq_true, List.all_eq_true, List.length_map] at hwf'
  have hout_not_left : ∀ j : Fin n, ∀ i : Fin N,
      (Φ.nodes[Φ.outputs j]?.map UCircNode.kind) ≠ some (.var (Fin.castAdd n i)) := by
    intro j i hkind
    have hj_lt : Φ.outputs j < Φ.nodes.length := by
      simpa [decide_eq_true_eq] using hwf'.2 j (List.mem_finRange j)
    rw [List.getElem?_eq_getElem hj_lt] at hkind
    simp only [Option.map_some, Option.some.injEq] at hkind
    have hpoly : Φ.toMvPolyVec j = MvPolynomial.X (Fin.castAdd n i) := by
      have hs := uWirePoly_getD_eq_step Φ.nodes hj_lt
      change uWirePoly Φ.nodes (Φ.outputs j) = _
      rw [hs]; simp [UCircNode.evalStep, hkind]
    rw [hcomp] at hpoly
    exact coeffLiftTuple_ne_X_left hn hr f j i hpoly
  let Φa := uCircSubstLeft ι a Φ
  obtain ⟨hwf_a, hsz_a, _, _, hvec_a⟩ := uCircSubstLeft_spec ι a Φ hwf hout_not_left
  have hvec_eq : Φa.toMvPolyVec = vecFromCoeffs hn r (PolyMap.evalAt (mapPolyMap ι f) a) := by
    funext j
    rw [hvec_a j, hcomp, substX_coeffLiftTuple hn r ι f a j]
    congr 1; funext idx
    simp [PolyMap.evalAt, mapPolyMap, MvPolynomial.eval_map]
  have hhom_a : ∀ j : Fin n, (Φa.toMvPolyVec j).IsHomogeneous r := by
    intro j; rw [hvec_eq]; exact vecFromCoeffs_isHomogeneous hn r _ j
  have hsz_le : Φa.size ≤ s₀ := by change (uCircSubstLeft ι a Φ).size ≤ s₀; omega
  have hmem := (univHomogGraph_spec (F := G) (n := n) (s₀ := s₀) (r := r) hn hr).2.2.2.2.2.1
    Φa hwf_a hsz_le hhom_a
  rw [hvec_eq, coeffIsoVec_vecFromCoeffs] at hmem
  exact hmem

/-- **Raz (2010) Proposition 3.7 (Single-Polynomial `3n`-Variable Form):**
Under the same non-containment hypothesis over `G ⊇ F`, every well-formed binary-product
(`maxProdFanin ≤ 2`) single-output `UArithCircuit F (N + n + n) 1` computing
`coeffLiftSelector hn r f` satisfies `s₀ < 5 * C.size`. -/
theorem raz_prop_3_7 {F G : Type} [Field F] [Field G] {N n s₀ r : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (ι : F →+* G)
    (f : PolyMap F N (n * Nat.choose (n + r - 1) r))
    (hnot : ¬ Set.range (PolyMap.evalAt (mapPolyMap ι f)) ⊆
      Set.range (PolyMap.evalAt (gammaGraph (F := G) hn r (univHomogGraph n s₀ r))))
    (C : UArithCircuit F (N + n + n) 1) (hwf : C.WellFormed = true) (hbin : C.maxProdFanin ≤ 2)
    (hcomp : C.toMvPolyVec 0 = coeffLiftSelector hn r f) :
    s₀ < 5 * C.size := by
  obtain ⟨hwfG, hsizeG, _, _, hpdG⟩ := uCircGradBinary_spec C hwf hbin
  let C_res := uCircRestrictOutputs (uCircGradBinary C) (fun i : Fin n => (Fin.natAdd (N + n) i).succ)
  obtain ⟨hwfR, hsizeR, _, _, hvecR⟩ := uCircRestrictOutputs_spec (uCircGradBinary C)
    (fun i : Fin n => (Fin.natAdd (N + n) i).succ) hwfG
  let Φ := uCircDropRightZero C_res
  obtain ⟨hwfΦ, hsizeΦ, _, _, hvecΦ⟩ := uCircDropRightZero_spec C_res hwfR
  have hΦ_comp : Φ.toMvPolyVec = coeffLiftTuple hn r f := by
    funext i
    rw [hvecΦ i, hvecR i, hpdG (Fin.natAdd (N + n) i), hcomp, pderiv_coeffLiftSelector hn r f i]
    let ψ : MvPolynomial (Fin (N + n + n)) F →+* MvPolynomial (Fin (N + n)) F :=
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun v : Fin (N + n + n) => if h : v.val < N + n then MvPolynomial.X ⟨v.val, h⟩ else 0)
    have hcomp_id : ψ.comp (MvPolynomial.rename (Fin.castAdd n)).toRingHom = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ψ]
      · intro v; simp [ψ, v.isLt]
    exact RingHom.congr_fun hcomp_id _
  have hlt := raz_prop_3_7_tuple hn hr ι f hnot Φ hwfΦ hΦ_comp
  have hsz_Φ : Φ.size = (uCircGradBinary C).size := hsizeΦ.trans hsizeR
  omega

/-- Helper: pad an `s₁`-variable polynomial map to `s₂ ≥ s₁` variables with identical image and
degree bound. -/
private theorem isElusive_not_subset_of_le {G : Type} [Field G] {N m s₁ s₂ d : ℕ}
    {f : PolyMap G N m} (hel : IsElusive f s₂ d) (hs : s₁ ≤ s₂)
    (Γ : PolyMap G s₁ m) (hdeg : ∀ k, (Γ k).totalDegree ≤ d) :
    ¬ Set.range (PolyMap.evalAt f) ⊆ Set.range (PolyMap.evalAt Γ) := by
  intro hsub
  let Γ' : PolyMap G s₂ m := fun k => MvPolynomial.rename (Fin.castLE hs) (Γ k)
  have hdeg' : ∀ k, (Γ' k).totalDegree ≤ d := by
    intro k
    exact le_trans (MvPolynomial.totalDegree_rename_le (Fin.castLE hs) (Γ k)) (hdeg k)
  apply hel Γ' hdeg'
  intro y hy
  obtain ⟨x, rfl⟩ := hsub hy
  refine ⟨fun i : Fin s₂ => if h : i.val < s₁ then x ⟨i.val, h⟩ else 0, ?_⟩
  funext k
  simp only [PolyMap.evalAt, Γ', MvPolynomial.eval_rename]
  congr 1; congr 1; funext j; simp [j.isLt]

/-- **Raz (2010) Corollary 3.8:**
If `mapPolyMap ι f` is `(s, 2 * r - 1)`-elusive over an extension field `G ⊇ F` with
`192 * (s₀ + n + 1) ^ 2 * r ^ 7 ≤ s`, then every well-formed binary-product
`UArithCircuit F (N + n + n) 1` computing `coeffLiftSelector hn r f` satisfies `s₀ < 5 * C.size`,
and every `AlgCircuit F (N + n + n)` computing it satisfies `s₀ < 10 * C.size`. -/
theorem raz_cor_3_8 {F G : Type} [Field F] [Field G] {N n s₀ s r : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (ι : F →+* G)
    (f : PolyMap F N (n * Nat.choose (n + r - 1) r))
    (hel : IsElusive (mapPolyMap ι f) s (2 * r - 1))
    (hs : 192 * (s₀ + n + 1) ^ 2 * r ^ 7 ≤ s) :
    (∀ C : UArithCircuit F (N + n + n) 1, C.WellFormed = true → C.maxProdFanin ≤ 2 →
      C.toMvPolyVec 0 = coeffLiftSelector hn r f → s₀ < 5 * C.size) ∧
    (∀ A : AlgCircuit F (N + n + n), A.toMvPoly = coeffLiftSelector hn r f → s₀ < 10 * A.size) := by
  have hspec := univHomogGraph_spec (F := G) (n := n) (s₀ := s₀) (r := r) hn hr
  have hse : (univHomogGraph n s₀ r).sumEdges ≤ s := le_trans hspec.2.2.1 hs
  have hdeg : ∀ k, (gammaGraph (F := G) hn r (univHomogGraph n s₀ r) k).totalDegree ≤ 2 * r - 1 :=
    fun k => (hspec.2.2.2.2.1.1 k).totalDegree_le
  have hnot := isElusive_not_subset_of_le hel hse (gammaGraph (F := G) hn r (univHomogGraph n s₀ r)) hdeg
  refine ⟨fun C hwf hbin hcomp => raz_prop_3_7 hn hr ι f hnot C hwf hbin hcomp, fun A hcomp => ?_⟩
  obtain ⟨hwfA, hbinA, hsizeA, hpolyA⟩ := uCircOfAlgCircuit_spec A
  have hlt := raz_prop_3_7 hn hr ι f hnot (uCircOfAlgCircuit A) hwfA hbinA (by rw [hpolyA, hcomp])
  omega

/-- **Raz (2010) Proposition 5.6 (Depth-4 Universal-Graph Obstruction on `2n`-Variable Lift):**
For `3 ≤ r`, if `mapPolyMap ι f`'s image over `G ⊇ F` is not contained in the image of
`gammaDepth4 hn r (univDepth4Graph n s₀ r)`, then every well-formed `UArithCircuit F (N + n) 1`
(arbitrary product fanin, no Baur-Strassen needed) computing `coeffLiftSingle hn r f` has
`s₀ < C.size`. -/
theorem raz_prop_5_6 {F G : Type} [Field F] [Field G] {N n s₀ r : ℕ}
    (hn : 1 ≤ n) (hr : 3 ≤ r) (ι : F →+* G)
    (f : PolyMap F N (Nat.choose (n + r - 1) r))
    (hnot : ¬ Set.range (PolyMap.evalAt (mapPolyMap ι f)) ⊆
      Set.range (PolyMap.evalAt (gammaDepth4 (F := G) hn r (univDepth4Graph n s₀ r))))
    (C : UArithCircuit F (N + n) 1) (hwf : C.WellFormed = true)
    (hcomp : C.toMvPolyVec 0 = coeffLiftSingle hn r f) :
    s₀ < C.size := by
  by_contra hle
  push Not at hle
  apply hnot
  rintro _ ⟨a, rfl⟩
  have hwf' := hwf
  simp only [UArithCircuit.WellFormed, UArithGraph.WellFormed, UArithCircuit.toGraph,
    Bool.and_eq_true, List.all_eq_true, List.length_map] at hwf'
  have hout_not_left : ∀ j : Fin 1, ∀ i : Fin N,
      (C.nodes[C.outputs j]?.map UCircNode.kind) ≠ some (.var (Fin.castAdd n i)) := by
    intro j i hkind
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    have hj_lt : C.outputs 0 < C.nodes.length := by
      simpa [decide_eq_true_eq] using hwf'.2 0 (List.mem_finRange 0)
    rw [List.getElem?_eq_getElem hj_lt] at hkind
    simp only [Option.map_some, Option.some.injEq] at hkind
    have hpoly : C.toMvPolyVec 0 = MvPolynomial.X (Fin.castAdd n i) := by
      have hs := uWirePoly_getD_eq_step C.nodes hj_lt
      change uWirePoly C.nodes (C.outputs 0) = _
      rw [hs]; simp [UCircNode.evalStep, hkind]
    rw [hcomp] at hpoly
    exact coeffLiftSingle_ne_X_left hn (by omega) f i hpoly
  let Ca := uCircSubstLeft ι a C
  obtain ⟨hwf_a, hsz_a, _, _, hvec_a⟩ := uCircSubstLeft_spec ι a C hwf hout_not_left
  have hpoly_eq : Ca.toMvPolyVec 0 = polyFromCoeffs hn r (PolyMap.evalAt (mapPolyMap ι f) a) := by
    rw [hvec_a 0, hcomp, substX_coeffLiftSingle hn r ι f a]
    congr 1; funext k
    simp [PolyMap.evalAt, mapPolyMap, MvPolynomial.eval_map]
  have hhom_a : (Ca.toMvPolyVec 0).IsHomogeneous r := by
    rw [hpoly_eq]; exact polyFromCoeffs_isHomogeneous hn r _
  have hsz_le : Ca.size ≤ s₀ := by change (uCircSubstLeft ι a C).size ≤ s₀; omega
  have hmem := (univDepth4Graph_spec (F := G) (n := n) (s₀ := s₀) (r := r) hn hr).2.2.2.2.2.1
    Ca hwf_a hsz_le hhom_a
  rw [hpoly_eq, coeffIsoSingle_polyFromCoeffs] at hmem
  exact hmem

/-- **Raz (2010) Corollary 5.7 (Quadratic Elusiveness -> General Arithmetic Circuit Lower Bound):**
For `3 ≤ r`, if `mapPolyMap ι f` is `(s, 2)`-elusive over `G ⊇ F` with
`6 * (s₀ + 1) * r ^ 3 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) ≤ s`, then every well-formed
`UArithCircuit F (N + n) 1` computing `coeffLiftSingle hn r f` satisfies `s₀ < C.size`, and every
`AlgCircuit F (N + n)` computing it satisfies `s₀ < 2 * A.size`. -/
theorem raz_cor_5_7 {F G : Type} [Field F] [Field G] {N n s₀ s r : ℕ}
    (hn : 1 ≤ n) (hr : 3 ≤ r) (ι : F →+* G)
    (f : PolyMap F N (Nat.choose (n + r - 1) r))
    (hel : IsElusive (mapPolyMap ι f) s 2)
    (hs : 6 * (s₀ + 1) * r ^ 3 * Nat.choose (n + 2 * r / 3 - 1) (2 * r / 3) ≤ s) :
    (∀ C : UArithCircuit F (N + n) 1, C.WellFormed = true →
      C.toMvPolyVec 0 = coeffLiftSingle hn r f → s₀ < C.size) ∧
    (∀ A : AlgCircuit F (N + n), A.toMvPoly = coeffLiftSingle hn r f → s₀ < 2 * A.size) := by
  have hspec := univDepth4Graph_spec (F := G) (n := n) (s₀ := s₀) (r := r) hn hr
  have hse : depth2SumEdges (univDepth4Graph n s₀ r) ≤ s := le_trans hspec.2.1 hs
  have hdeg : ∀ k, (gammaDepth4 (F := G) hn r (univDepth4Graph n s₀ r) k).totalDegree ≤ 2 :=
    fun k => (hspec.2.2.2.2.1.1 k).totalDegree_le
  have hnot := isElusive_not_subset_of_le hel hse (gammaDepth4 (F := G) hn r (univDepth4Graph n s₀ r)) hdeg
  refine ⟨fun C hwf hcomp => raz_prop_5_6 hn hr ι f hnot C hwf hcomp, fun A hcomp => ?_⟩
  obtain ⟨hwfA, _, hsizeA, hpolyA⟩ := uCircOfAlgCircuit_spec A
  have hlt := raz_prop_5_6 hn hr ι f hnot (uCircOfAlgCircuit A) hwfA (by rw [hpolyA, hcomp])
  omega

/-- **Formal Contrast Against Linear `selectorPoly`:**
Whereas `selectorPoly` introduces one fresh variable per coordinate of `f` (`n + m` variables,
exponential in `r` when `m = n * C(n + r - 1, r)` or `m = C(n + r - 1, r)`), Raz's
monomial-coefficient liftings use only `3n` (`coeffLiftSelector` with `N = n`) or `2n`
(`coeffLiftSingle` with `N = n`) variables while packing all `m` outputs into degree-`r` monomials. -/
theorem coeffLift_contrasted_with_selectorPoly {n r : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r) :
    n + n + n < n + n * Nat.choose (n + r - 1) r ∧
    (3 ≤ n → 3 ≤ r → n + n < n + Nat.choose (n + r - 1) r) := by
  have hchoose_ge3 : 3 ≤ Nat.choose (n + r - 1) r := by
    have h2 : Nat.choose (n + r - 1) r ≥ Nat.choose (2 + r - 1) r :=
      Nat.choose_le_choose r (by omega)
    have h3 : Nat.choose (2 + r - 1) r = r + 1 := by
      have : 2 + r - 1 = r + 1 := by omega
      rw [this, Nat.choose_succ_self_right]
    omega
  refine ⟨by nlinarith, fun hn3 hr3 => ?_⟩
  have hge : Nat.choose (n + r - 1) r ≥ Nat.choose (n + 2) 3 := by
    have hsub : Nat.choose (n + r - 1) (n - 1) = Nat.choose (n + r - 1) r := by
      have : n + r - 1 - r = n - 1 := by omega
      rw [← Nat.choose_symm (by omega : r ≤ n + r - 1), this]
    rw [← hsub]
    have hmono := Nat.choose_le_choose (n - 1) (show n + 2 ≤ n + r - 1 by omega)
    have hsym : Nat.choose (n + 2) (n - 1) = Nat.choose (n + 2) 3 := by
      have : n + 2 - (n - 1) = 3 := by omega
      rw [← Nat.choose_symm (by omega : n - 1 ≤ n + 2), this]
    rw [hsym] at hmono
    exact hmono
  have hcube : n < Nat.choose (n + 2) 3 := by
    have hmul : Nat.choose (n + 2) 3 * 6 = (n + 2) * (n + 1) * n := by
      have h3 : (n + 2).descFactorial 3 = Nat.factorial 3 * Nat.choose (n + 2) 3 :=
        Nat.descFactorial_eq_factorial_mul_choose (n + 2) 3
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial, Nat.sub_zero] at h3
      rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega] at h3
      nlinarith
    have h6 : 6 * n < (n + 2) * (n + 1) * n := by
      have h12 : 12 ≤ (n + 2) * (n + 1) := by nlinarith
      nlinarith
    omega
  omega

private theorem uCirc_transport_vars {R : Type} [CommRing R] {N₁ N₂ m : ℕ} (h : N₁ = N₂)
    (C : UArithCircuit R N₁ m) :
    ∃ C' : UArithCircuit R N₂ m,
      C'.WellFormed = C.WellFormed ∧ C'.maxProdFanin = C.maxProdFanin ∧
      C'.size = C.size ∧ C'.depth = C.depth ∧
      ∀ j : Fin m, C'.toMvPolyVec j = MvPolynomial.rename (finCongr h) (C.toMvPolyVec j) := by
  subst h
  refine ⟨C, rfl, rfl, rfl, rfl, fun j => ?_⟩
  have h1 : finCongr rfl = Equiv.refl (Fin N₁) := rfl
  rw [h1]; simp

/-- **Raz (2010) Corollary 3.9 (`VP ≠ VNP` Conditional Bridge via `3n`-Variable Elusive Lift):**
Over any field `F`, `permanentFamily F` lies in `InVNP F`; and if any `InVNP F` polynomial family
`P` realizes `coeffLiftSelector` of polynomial-degree elusive maps whose elusiveness parameter `s`
grows superpolynomially relative to `192 * (s₀ + n + 1)^2 * r^7` over an extension field `G ⊇ F`,
then `¬ InAlgPolySize F P`, `¬ InVP F P`, `VNPNotInAlgPolySize F`, and `VPNeVNP F`. -/
theorem raz_cor_3_9_vpNeVNP_bridge {F G : Type} [Field F] [Field G] (ι : F →+* G)
    (P : PolyFamily F) (hVNP : InVNP F P)
    (n_of r_of s_of : ℕ → ℕ)
    (hn_pos : ∀ k, 1 ≤ n_of k) (hr_pos : ∀ k, 1 ≤ r_of k)
    (hvars : ∀ k, P.numVars k = n_of k + n_of k + n_of k)
    (f : ∀ k, PolyMap F (n_of k) (n_of k * Nat.choose (n_of k + r_of k - 1) (r_of k)))
    (hrealize : ∀ k,
      P.evalHom MvPolynomial.C k MvPolynomial.X =
        MvPolynomial.rename (finCongr (hvars k).symm)
          (coeffLiftSelector (hn_pos k) (r_of k) (f k)))
    (hel : ∀ k, IsElusive (mapPolyMap ι (f k)) (s_of k) (2 * r_of k - 1))
    (hsuperpoly : ∀ cs ks : ℕ, ∃ k : ℕ,
      192 * (10 * (cs * (k + 2) ^ ks) + n_of k + 1) ^ 2 * (r_of k) ^ 7 ≤ s_of k) :
    InVNP F (permanentFamily F) ∧ ¬ InAlgPolySize F P ∧ ¬ InVP F P ∧
      VNPNotInAlgPolySize F ∧ VPNeVNP F := by
  have hnotAlg : ¬ InAlgPolySize F P := by
    rintro ⟨_, C, cs, ks, hsize, hcomp⟩
    obtain ⟨k, hk⟩ := hsuperpoly cs ks
    have hpolyP : (C k).toMvPoly = P.evalHom MvPolynomial.C k MvPolynomial.X :=
      (computesAt_iff_toMvPoly_eq P k (C k)).mp (hcomp k)
    obtain ⟨hwf0, hbin0, hsz0, hpoly0⟩ := uCircOfAlgCircuit_spec (C k)
    obtain ⟨U1, hwf1, hbin1, hsz1, _, hpoly1⟩ :=
      uCirc_transport_vars (hvars k) (uCircOfAlgCircuit (C k))
    have hU1_poly : U1.toMvPolyVec 0 = coeffLiftSelector (hn_pos k) (r_of k) (f k) := by
      rw [hpoly1 0, hpoly0, hpolyP, hrealize k, MvPolynomial.rename_rename]
      have hid : ((finCongr (hvars k) : Fin (P.numVars k) → _) ∘ finCongr (hvars k).symm) = id := by
        funext x; simp
      rw [hid, MvPolynomial.rename_id]; rfl
    have hlt := (raz_cor_3_8 (hn_pos k) (hr_pos k) ι (f k) (hel k) hk).1
      U1 (by rw [hwf1, hwf0]) (by omega) hU1_poly
    have hszC := hsize k
    omega
  have hnotVP : ¬ InVP F P := fun hVP => hnotAlg (inVP_subset_inAlgPolySize hVP)
  exact ⟨permanent_in_vnp F, hnotAlg, hnotVP, ⟨P, hVNP, hnotAlg⟩, ⟨P, hVNP, hnotVP⟩⟩

/-- **Raz (2010) Corollary 5.8 (`VP ≠ VNP` Conditional Bridge via `2n`-Variable Quadratic-Elusive Lift):**
Over any field `F`, if an `InVNP F` family `P` realizes `coeffLiftSingle` of `(s(k), 2)`-elusive
maps (degree-2 elusiveness!) with `6 * (2 * cs * (k + 2)^ks + 1) * r^3 * C(n + ⌊2r/3⌋ - 1, ⌊2r/3⌋) ≤ s(k)`
for all `cs, ks`, then `¬ InAlgPolySize F P`, `¬ InVP F P`, `VNPNotInAlgPolySize F`, and `VPNeVNP F`. -/
theorem raz_cor_5_8_vpNeVNP_bridge {F G : Type} [Field F] [Field G] (ι : F →+* G)
    (P : PolyFamily F) (hVNP : InVNP F P)
    (n_of r_of s_of : ℕ → ℕ)
    (hn_pos : ∀ k, 1 ≤ n_of k) (hr_ge3 : ∀ k, 3 ≤ r_of k)
    (hvars : ∀ k, P.numVars k = n_of k + n_of k)
    (f : ∀ k, PolyMap F (n_of k) (Nat.choose (n_of k + r_of k - 1) (r_of k)))
    (hrealize : ∀ k,
      P.evalHom MvPolynomial.C k MvPolynomial.X =
        MvPolynomial.rename (finCongr (hvars k).symm)
          (coeffLiftSingle (hn_pos k) (r_of k) (f k)))
    (hel : ∀ k, IsElusive (mapPolyMap ι (f k)) (s_of k) 2)
    (hsuperpoly : ∀ cs ks : ℕ, ∃ k : ℕ,
      6 * (2 * (cs * (k + 2) ^ ks) + 1) * (r_of k) ^ 3 *
        Nat.choose (n_of k + 2 * r_of k / 3 - 1) (2 * r_of k / 3) ≤ s_of k) :
    InVNP F (permanentFamily F) ∧ ¬ InAlgPolySize F P ∧ ¬ InVP F P ∧
      VNPNotInAlgPolySize F ∧ VPNeVNP F := by
  have hnotAlg : ¬ InAlgPolySize F P := by
    rintro ⟨_, C, cs, ks, hsize, hcomp⟩
    obtain ⟨k, hk⟩ := hsuperpoly cs ks
    have hpolyP : (C k).toMvPoly = P.evalHom MvPolynomial.C k MvPolynomial.X :=
      (computesAt_iff_toMvPoly_eq P k (C k)).mp (hcomp k)
    obtain ⟨hwf0, _, hsz0, hpoly0⟩ := uCircOfAlgCircuit_spec (C k)
    obtain ⟨U1, hwf1, _, hsz1, _, hpoly1⟩ :=
      uCirc_transport_vars (hvars k) (uCircOfAlgCircuit (C k))
    have hU1_poly : U1.toMvPolyVec 0 = coeffLiftSingle (hn_pos k) (r_of k) (f k) := by
      rw [hpoly1 0, hpoly0, hpolyP, hrealize k, MvPolynomial.rename_rename]
      have hid : ((finCongr (hvars k) : Fin (P.numVars k) → _) ∘ finCongr (hvars k).symm) = id := by
        funext x; simp
      rw [hid, MvPolynomial.rename_id]; rfl
    have hlt := (raz_cor_5_7 (hn_pos k) (hr_ge3 k) ι (f k) (hel k) hk).1
      U1 (by rw [hwf1, hwf0]) hU1_poly
    have hszC := hsize k
    omega
  have hnotVP : ¬ InVP F P := fun hVP => hnotAlg (inVP_subset_inAlgPolySize hVP)
  exact ⟨permanent_in_vnp F, hnotAlg, hnotVP, ⟨P, hVNP, hnotAlg⟩, ⟨P, hVNP, hnotVP⟩⟩

end CoeffLiftAndCircuitLBs

/-! ## Section 4: Raz (2010) Proposition 3.11 and Unconditional Explicit Depth-`⌊d/3⌋`
Lower Bounds (Corollaries 4.5 & 4.6) Over Arbitrary Fields -/

section Prop311AndUnconditionalDepthLB

/-- Padding a polynomial map `f : PolyMap F n m` with `k` unused input variables preserves
`(s, d)`-elusiveness. -/
theorem isElusive_padZeros {F : Type} [Field F] {n k m s d : ℕ} {f : PolyMap F n m}
    (hel : IsElusive f s d) :
    IsElusive (fun j => MvPolynomial.rename (Fin.castAdd k) (f j) : PolyMap F (n + k) m) s d := by
  intro Γ hdeg hsub
  apply hel Γ hdeg
  intro y hy
  rcases hy with ⟨a, rfl⟩
  apply hsub
  refine ⟨fun v : Fin (n + k) => if h : v.val < n then a ⟨v.val, h⟩ else 0, ?_⟩
  funext j
  simp only [PolyMap.evalAt, MvPolynomial.eval_rename]
  congr 1; congr 1; funext i; simp [i.isLt]

private theorem sumEdgeOffset_eq_take_sum {n m : ℕ} (G : UArithGraph n m) (v : ℕ) :
    G.sumEdgeOffset v =
      ((G.nodes.take v).map fun nd => if nd.kind = .sum then nd.children.length else 0).sum := rfl

private theorem sumEdgeOffset_add_lt_sumEdges {n m : ℕ} (G : UArithGraph n m)
    {v j : ℕ} (hv : v < G.nodes.length) (hsum : (G.nodes[v]).kind = .sum)
    (hj : j < (G.nodes[v]).children.length) :
    G.sumEdgeOffset v + j < G.sumEdges := by
  have hsp : G.nodes = G.nodes.take v ++ [G.nodes[v]] ++ G.nodes.drop (v + 1) := by
    rw [List.append_assoc, List.singleton_append, List.getElem_cons_drop, List.take_append_drop]
  unfold UArithGraph.sumEdges UArithGraph.sumEdgeOffset
  conv_rhs => rw [hsp]
  simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, hsum, ↓reduceIte]
  omega

private theorem sumWeights_getD_eq {R : Type} [Zero R] {n m : ℕ} (Ψ : UArithCircuit R n m)
    {v j : ℕ} (hv : v < Ψ.nodes.length) (hsum : (Ψ.nodes[v]).kind = .sum)
    (hj : j < (Ψ.nodes[v]).edges.length) :
    let sw : List R := (Ψ.nodes.map fun nd => if nd.kind = .sum then nd.edges.map Prod.snd else []).flatten
    sw.getD (Ψ.toGraph.sumEdgeOffset v + j) 0 = ((Ψ.nodes[v]).edges[j]).2 := by
  have hsp : Ψ.nodes = Ψ.nodes.take v ++ [Ψ.nodes[v]] ++ Ψ.nodes.drop (v + 1) := by
    rw [List.append_assoc, List.singleton_append, List.getElem_cons_drop, List.take_append_drop]
  have hpref_len :
      (((Ψ.nodes.take v).map fun nd => if nd.kind = .sum then nd.edges.map Prod.snd else []).flatten).length =
      Ψ.toGraph.sumEdgeOffset v := by
    have hgen : ∀ (ns : List (UCircNode R n)),
        ((ns.map fun nd => if nd.kind = .sum then nd.edges.map Prod.snd else []).flatten).length =
        ((ns.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode n)).map
          fun gnd => if gnd.kind = .sum then gnd.children.length else 0).sum := by
      intro ns
      induction ns with
      | nil => rfl
      | cons nd ns ih =>
          simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons, ih]
          by_cases hk : nd.kind = .sum <;> simp [hk]
    have htake : Ψ.toGraph.nodes.take v =
        (Ψ.nodes.take v).map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode n) := by
      simp [UArithCircuit.toGraph, List.map_take]
    simpa [UArithGraph.sumEdgeOffset, htake] using hgen (Ψ.nodes.take v)
  dsimp only
  conv_lhs => rw [hsp]
  simp only [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
    hsum, ↓reduceIte]
  set p1 := ((Ψ.nodes.take v).map fun nd => if nd.kind = .sum then nd.edges.map Prod.snd else []).flatten
  set mid := (Ψ.nodes[v]).edges.map Prod.snd
  set p2 := ((Ψ.nodes.drop (v + 1)).map fun nd => if nd.kind = .sum then nd.edges.map Prod.snd else []).flatten
  rw [List.getD_eq_getElem?_getD, ← hpref_len]
  rw [List.getElem?_append_left (by simp [mid, hj])]
  rw [List.getElem?_append_right (Nat.le_add_right p1.length j)]
  simp [mid, hj]

private theorem inNormalLinearForm_eq_assignSumEdges {R : Type} [CommRing R] {n m : ℕ}
    (Ψ : UArithCircuit R n m) (hlin : InNormalLinearForm Ψ.toGraph) :
    ∃ y : Fin Ψ.toGraph.sumEdges → R,
      Ψ = Ψ.toGraph.assignSumEdges fun idx => if h : idx < Ψ.toGraph.sumEdges then y ⟨idx, h⟩ else 0 := by
  let sw : List R := (Ψ.nodes.map fun nd => if nd.kind = .sum then nd.edges.map Prod.snd else []).flatten
  refine ⟨fun idx => sw.getD idx.val 0, ?_⟩
  rcases Ψ with ⟨nodes, outputs⟩
  have hwf := hlin.1
  simp only [UArithGraph.WellFormed, UArithCircuit.toGraph, Bool.and_eq_true] at hwf
  simp only [UArithGraph.assignSumEdges, UArithCircuit.toGraph]
  congr 1
  apply List.ext_getElem
  · simp
  · intro v hv1 hv2
    simp only [List.getElem_mapIdx, List.getElem_map]
    have hv_loc := (uGraphNodesValidFrom_iff _ 0).mp hwf.1 v (by simpa using hv1)
    simp only [Nat.zero_add, List.getElem_map, UGraphNode.valid, Bool.and_eq_true] at hv_loc
    have hno := hlin.2 (⟨(nodes[v]).kind, (nodes[v]).edges.map Prod.fst⟩)
      (by simp only [UArithCircuit.toGraph]; exact List.mem_map_of_mem (List.getElem_mem hv1))
    cases hnd : nodes[v] with
    | mk kind edges =>
        cases kind with
        | constOne => exfalso; apply hno.2; simp [hnd]
        | prod => exfalso; apply hno.1; simp [hnd]
        | var i =>
            have hemp : edges = [] := by
              have h1 : (edges.map Prod.fst).isEmpty = true := by simpa [hnd] using hv_loc.1
              cases edges with | nil => rfl | cons _ _ => simp at h1
            simp [hemp]
        | sum =>
            simp only
            congr 1
            apply List.ext_getElem
            · simp
            · intro j hj1 hj2
              simp only [List.getElem_mapIdx, List.getElem_map]
              have hlt_se : (UArithCircuit.toGraph ⟨nodes, outputs⟩).sumEdgeOffset v + j <
                  (UArithCircuit.toGraph ⟨nodes, outputs⟩).sumEdges := by
                apply sumEdgeOffset_add_lt_sumEdges (UArithCircuit.toGraph ⟨nodes, outputs⟩)
                  (by simpa [UArithCircuit.toGraph] using hv1)
                · simp [UArithCircuit.toGraph, hnd]
                · simp [UArithCircuit.toGraph, hnd, hj1]
              have hsw := sumWeights_getD_eq (⟨nodes, outputs⟩ : UArithCircuit R n m) hv1
                (by simp [hnd]) (by simp only [hnd]; exact hj1)
              have hsw' : sw.getD ((UArithCircuit.toGraph ⟨nodes, outputs⟩).sumEdgeOffset v + j) 0 =
                  (edges[j]).2 := by simpa [sw, hnd] using hsw
              apply Prod.ext
              · rfl
              · change (edges[j]).2 =
                  if _ : (UArithCircuit.toGraph ⟨nodes, outputs⟩).sumEdgeOffset v + j <
                      (UArithCircuit.toGraph ⟨nodes, outputs⟩).sumEdges
                  then sw.getD ((UArithCircuit.toGraph ⟨nodes, outputs⟩).sumEdgeOffset v + j) 0
                  else 0
                rw [dite_eq_left_of_eq_true (eq_true hlt_se)]
                exact hsw'.symm

private theorem sumEdges_le_size {n m : ℕ} (G : UArithGraph n m) : G.sumEdges ≤ G.size := by
  unfold UArithGraph.sumEdges UArithGraph.size
  induction G.nodes with
  | nil => simp
  | cons nd ns ih =>
      simp only [List.map_cons, List.sum_cons]
      by_cases hk : nd.kind = .sum <;> simp [hk] <;> omega

/-- **Raz (2010) Proposition 3.11 (Division-Free Bounded-Depth Lower Bound from `(s, d)`-Elusiveness):**
Over any field `F` and any extension field `ι : F →+* G`, if `mapPolyMap ι f` is `(s, d)`-elusive
(`f : PolyMap F N (n * C(n + 1 - 1, 1))`), then every well-formed `UArithCircuit F (N + n) n` of
depth `≤ d` computing `coeffLiftTuple hn 1 f` has `s < Φ.size`.
(Setting `N = n` yields Raz's `2n`-variable Proposition 3.11; setting `N = 5 * d * n` directly
feeds Corollary 4.5.) -/
theorem raz_prop_3_11 {F G : Type} [Field F] [Field G] {N n s d : ℕ}
    (hn : 1 ≤ n) (ι : F →+* G)
    (f : PolyMap F N (n * Nat.choose (n + 1 - 1) 1))
    (hel : IsElusive (mapPolyMap ι f) s d)
    (Φ : UArithCircuit F (N + n) n) (hwf : Φ.WellFormed = true)
    (hdep : Φ.depth ≤ d) (hcomp : Φ.toMvPolyVec = coeffLiftTuple hn 1 f) :
    s < Φ.size := by
  by_contra hle
  push Not at hle
  have hwf' := hwf
  simp only [UArithCircuit.WellFormed, UArithGraph.WellFormed, UArithCircuit.toGraph,
    Bool.and_eq_true, List.all_eq_true, List.length_map] at hwf'
  have hout_not_left : ∀ j : Fin n, ∀ i : Fin N,
      (Φ.nodes[Φ.outputs j]?.map UCircNode.kind) ≠ some (.var (Fin.castAdd n i)) := by
    intro j i hkind
    have hj_lt : Φ.outputs j < Φ.nodes.length := by
      simpa [decide_eq_true_eq] using hwf'.2 j (List.mem_finRange j)
    rw [List.getElem?_eq_getElem hj_lt] at hkind
    simp only [Option.map_some, Option.some.injEq] at hkind
    have hpoly : Φ.toMvPolyVec j = MvPolynomial.X (Fin.castAdd n i) := by
      have hs := uWirePoly_getD_eq_step Φ.nodes hj_lt
      change uWirePoly Φ.nodes (Φ.outputs j) = _
      rw [hs]; simp [UCircNode.evalStep, hkind]
    rw [hcomp] at hpoly
    exact coeffLiftTuple_ne_X_left hn le_rfl f j i hpoly
  let Φx : UArithCircuit (MvPolynomial (Fin N) G) n n :=
    uCircSubstLeft (MvPolynomial.C.comp ι) MvPolynomial.X Φ
  obtain ⟨hwfx, hszx, hdepx, _, hvecx⟩ :=
    uCircSubstLeft_spec (MvPolynomial.C.comp ι) MvPolynomial.X Φ hwf hout_not_left
  have hvecx_eq : Φx.toMvPolyVec = vecFromCoeffs hn 1 (mapPolyMap ι f) := by
    funext j
    rw [hvecx j, hcomp, substX_coeffLiftTuple hn 1 (MvPolynomial.C.comp ι) f MvPolynomial.X j]
    congr 1; funext idx
    have hmap : (MvPolynomial.eval₂Hom (MvPolynomial.C.comp ι) MvPolynomial.X :
        MvPolynomial (Fin N) F →+* MvPolynomial (Fin N) G) = MvPolynomial.map ι := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro v; simp
    exact RingHom.congr_fun hmap (f idx)
  have hhomx : ∀ j : Fin n, (Φx.toMvPolyVec j).IsHomogeneous 1 := by
    intro j; rw [hvecx_eq]; exact vecFromCoeffs_isHomogeneous hn 1 _ j
  let Ψ := linearizeCircuit Φx
  obtain ⟨hlin, hszΨ, hdepΨ, _, hvecΨ⟩ := linearizeCircuit_spec Φx hwfx
  have hΨ_eq : Ψ.toMvPolyVec = vecFromCoeffs hn 1 (mapPolyMap ι f) := by
    funext j; rw [hvecΨ hhomx j, hvecx_eq]
  obtain ⟨yPoly, hΨ_assign⟩ := inNormalLinearForm_eq_assignSumEdges Ψ hlin
  let Glin := Ψ.toGraph
  have hse_le : Glin.sumEdges ≤ s := by
    calc Glin.sumEdges ≤ Glin.size := sumEdges_le_size Glin
      _ = Φ.size := by change Ψ.size = Φ.size; rw [hszΨ, hszx]
      _ ≤ s := hle
  have hdeg_gamma : ∀ k, (gammaGraph (F := G) hn 1 Glin k).totalDegree ≤ d := by
    intro k
    have h1 := gammaGraph_inNormalLinearForm_deg_le (F := G) hn Glin hlin k
    have h2 : Glin.depth ≤ d := by
      change Ψ.depth ≤ d
      exact le_trans hdepΨ (by rw [hdepx]; exact hdep)
    exact le_trans h1 h2
  apply isElusive_not_subset_of_le hel hse_le (gammaGraph (F := G) hn 1 Glin) hdeg_gamma
  rintro _ ⟨a, rfl⟩
  let ya : Fin Glin.sumEdges → G := fun idx => MvPolynomial.eval a (yPoly idx)
  refine ⟨ya, ?_⟩
  rw [gammaGraph_evalAt (F := G) hn 1 Glin ya]
  have heval_fn : (fun idx => if h : idx < Glin.sumEdges then ya ⟨idx, h⟩ else 0) =
      (fun idx => MvPolynomial.eval a (if h : idx < Glin.sumEdges then yPoly ⟨idx, h⟩ else 0)) := by
    funext idx; split_ifs <;> simp [ya]
  rw [heval_fn]
  have hvec_map : (Glin.assignSumEdges fun idx =>
      MvPolynomial.eval a (if h : idx < Glin.sumEdges then yPoly ⟨idx, h⟩ else 0)).toMvPolyVec =
      fun j => MvPolynomial.map (MvPolynomial.eval a) (Ψ.toMvPolyVec j) := by
    funext j
    rw [← map_toMvPolyVec_assignSumEdges Glin (MvPolynomial.eval a), ← hΨ_assign]
  rw [hvec_map]
  funext idx
  rw [coeffIsoTuple_map hn n 1 (MvPolynomial.eval a), ← coeffIsoVec_eq_coeffIsoTuple, hΨ_eq,
    coeffIsoVec_vecFromCoeffs]
  rfl

/-- Specialization of `raz_prop_3_11` to `N = n` (`2n` input variables; Raz 2010 Proposition 3.11
verbatim). -/
theorem raz_prop_3_11_2n {F G : Type} [Field F] [Field G] {n s d : ℕ}
    (hn : 1 ≤ n) (ι : F →+* G)
    (f : PolyMap F n (n * Nat.choose (n + 1 - 1) 1))
    (hel : IsElusive (mapPolyMap ι f) s d)
    (Φ : UArithCircuit F (n + n) n) (hwf : Φ.WellFormed = true)
    (hdep : Φ.depth ≤ d) (hcomp : Φ.toMvPolyVec = coeffLiftTuple hn 1 f) :
    s < Φ.size :=
  raz_prop_3_11 hn ι f hel Φ hwf hdep hcomp

/-! ### Arbitrary-Field Infinite Extension via `AlgebraicClosure F` -/

/-- Every algebraically closed field — in particular `AlgebraicClosure F` for any field `F` — is
infinite (Euclid polynomial argument via `IsAlgClosed.exists_root`). -/
theorem infinite_algebraicClosure (F : Type) [Field F] : Infinite (AlgebraicClosure F) := by
  refine ⟨fun hfin => ?_⟩
  let : Fintype (AlgebraicClosure F) := Fintype.ofFinite _
  let Q : Polynomial (AlgebraicClosure F) :=
    ∏ a : AlgebraicClosure F, (Polynomial.X - Polynomial.C a)
  let P : Polynomial (AlgebraicClosure F) := 1 + Q
  have hQ_mon : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a
  have hQ_deg : Q.natDegree = Fintype.card (AlgebraicClosure F) := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a]
    simp
  have hcard_pos : 1 ≤ Fintype.card (AlgebraicClosure F) :=
    Fintype.card_pos_iff.mpr ⟨0⟩
  have hP_deg_ne0 : P.degree ≠ 0 := by
    have h1_lt : (1 : Polynomial (AlgebraicClosure F)).degree < Q.degree := by
      rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hQ_mon.ne_zero, hQ_deg]
      exact WithBot.coe_lt_coe.mpr hcard_pos
    have hP_eq : P.degree = Q.degree := by
      rw [show P = Q + 1 from add_comm _ _, Polynomial.degree_add_eq_left_of_degree_lt h1_lt]
    rw [hP_eq, Polynomial.degree_eq_natDegree hQ_mon.ne_zero, hQ_deg]
    intro h0
    have h0' : Fintype.card (AlgebraicClosure F) = 0 := WithBot.coe_eq_coe.mp h0
    omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hP_deg_ne0
  have hQr : Q.eval r = 0 := by
    simp only [Q, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp)
  have hPr : P.eval r = 1 := by
    simp [P, hQr]
  rw [Polynomial.IsRoot.def.mp hr] at hPr
  exact zero_ne_one hPr

/-! ### Explicit Degree-`(5d + 2)` Polynomials & Unconditional Depth-`⌊d/3⌋` Lower Bounds -/

private theorem choose_n_one {n : ℕ} (hn : 1 ≤ n) : Nat.choose (n + 1 - 1) 1 = n := by
  have : n + 1 - 1 = n := by omega
  rw [this, Nat.choose_one_right]

/-- Transport `razModMap n d : PolyMap F (5 * d * n) (n * n)` across the definitional equivalence
`n * Nat.choose (n + 1 - 1) 1 = n * n`. -/
noncomputable def razModMapForLift {F : Type} [Field F] {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    PolyMap F (5 * d * n) (n * Nat.choose (n + 1 - 1) 1) :=
  fun idx => razModMap n d (finCongr (congrArg (n * ·) (choose_n_one hn)) idx)

private theorem mapPolyMap_razModMapForLift {F G : Type} [Field F] [Field G] {n : ℕ}
    (hn : 1 ≤ n) (d : ℕ) (ι : F →+* G) :
    mapPolyMap ι (razModMapForLift (F := F) hn d) = razModMapForLift (F := G) hn d := by
  funext idx
  simp [mapPolyMap, razModMapForLift, razModMap, map_prod]

private theorem isElusive_razModMapForLift {G : Type} [Field G] [Infinite G]
    {n d : ℕ} (hn_prime : Nat.Prime n) (hd1 : 1 ≤ d) (hd_upper : d ≤ Nat.log 2 n / 100) :
    IsElusive (razModMapForLift (F := G) hn_prime.one_le d)
      (Nat.floor ((n : ℝ) ^ ((1 : ℝ) + 1 / (2 * (d : ℝ))))) d := by
  let : Fact (Nat.Prime n) := ⟨hn_prime⟩
  have hlog : 100 * d ≤ Nat.log 2 n := by omega
  have hel := raz_lemma_4_1 (G := G) hd1 hlog (Or.inl inferInstance)
  set e : Fin (n * Nat.choose (n + 1 - 1) 1) ≃ Fin (n * n) :=
    finCongr (congrArg (n * ·) (choose_n_one hn_prime.one_le))
  intro Γ hdeg hsub
  let Γ' : PolyMap G (Nat.floor ((n : ℝ) ^ ((1 : ℝ) + 1 / (2 * (d : ℝ))))) (n * n) :=
    fun p => Γ (e.symm p)
  apply hel Γ' (fun p => hdeg (e.symm p))
  rintro _ ⟨a, rfl⟩
  obtain ⟨y, hy⟩ := hsub ⟨a, rfl⟩
  refine ⟨y, ?_⟩
  funext p
  have h1 := congrFun hy (e.symm p)
  simpa [Γ', PolyMap.evalAt, razModMapForLift, e] using h1

/-- Explicit `n`-tuple of degree-`(5d + 1)` polynomials in `5 * d * n + n` variables formed by
lifting `razModMap n d` via `coeffLiftTuple hn 1`. -/
noncomputable def razExplicitTuple {F : Type} [Field F] {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    Fin n → MvPolynomial (Fin (5 * d * n + n)) F :=
  coeffLiftTuple hn 1 (razModMapForLift hn d)

/-- Explicit single degree-`(5d + 2)` polynomial in `5 * d * n + n + n` variables formed by
lifting `razModMap n d` via `coeffLiftSelector hn 1` (Raz 2010 Corollary 4.6). -/
noncomputable def razExplicitPoly {F : Type} [Field F] {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    MvPolynomial (Fin (5 * d * n + n + n)) F :=
  coeffLiftSelector hn 1 (razModMapForLift hn d)

/-- Direct textbook form of Raz's explicit degree-`(5d + 2)` polynomial
`∑_{a, b ∈ Fin n} w_a * z_b * ∏_{i < 5d} x_{i, (a + (i + 1) b) mod n}` in `5 * d * n + n + n`
variables (`x` in `0 .. 5dn - 1`, `z` in `5dn .. 5dn + n - 1`, `w` in `5dn + n .. 5dn + 2n - 1`). -/
noncomputable def razExplicitPolyDirect {F : Type} [Field F] (n d : ℕ) :
    MvPolynomial (Fin (5 * d * n + n + n)) F :=
  ∑ a : Fin n, ∑ b : Fin n,
    MvPolynomial.X (Fin.natAdd (5 * d * n + n) a) *
      (MvPolynomial.X (Fin.castAdd n (Fin.natAdd (5 * d * n) b)) *
        MvPolynomial.rename (fun i => Fin.castAdd n (Fin.castAdd n i))
          (razModMap n d (finProdFinEquiv (a, b))))

/-- **Raz (2010) Corollary 4.5 (Unconditional Bounded-Depth Lower Bound for `n`-Tuple):**
Over **ANY** field `F` (finite or infinite!), for every prime `n` and `1 ≤ d ≤ ⌊(log₂ n) / 100⌋`,
every well-formed `UArithCircuit F (5 * d * n + n) n` of depth `≤ d` computing
`razExplicitTuple hn_prime.one_le d` has strictly more than `⌊n^{1 + 1/(2d)}⌋` edges. -/
theorem raz_cor_4_5_depth_d_tuple_lb {F : Type} [Field F] {n d : ℕ}
    (hn_prime : Nat.Prime n) (hd1 : 1 ≤ d) (hd_upper : d ≤ Nat.log 2 n / 100)
    (Φ : UArithCircuit F (5 * d * n + n) n) (hwf : Φ.WellFormed = true)
    (hdep : Φ.depth ≤ d) (hcomp : Φ.toMvPolyVec = razExplicitTuple hn_prime.one_le d) :
    Nat.floor ((n : ℝ) ^ ((1 : ℝ) + 1 / (2 * (d : ℝ)))) < Φ.size := by
  let : Infinite (AlgebraicClosure F) := infinite_algebraicClosure F
  let ι : F →+* AlgebraicClosure F := algebraMap F (AlgebraicClosure F)
  have hel : IsElusive (mapPolyMap ι (razModMapForLift (F := F) hn_prime.one_le d))
      (Nat.floor ((n : ℝ) ^ ((1 : ℝ) + 1 / (2 * (d : ℝ))))) d := by
    rw [mapPolyMap_razModMapForLift]
    exact isElusive_razModMapForLift (G := AlgebraicClosure F) hn_prime hd1 hd_upper
  exact raz_prop_3_11 hn_prime.one_le ι (razModMapForLift hn_prime.one_le d) hel Φ hwf hdep hcomp

/-- Degree-1 canonical monomials `homogMonomAt hn 1 k` correspond bijectively to single variables
`Finsupp.single j 1`, giving an explicit permutation `π_z` of `Fin n` relating `razExplicitPoly`
and `razExplicitPolyDirect`. -/
private theorem homogMonomAt_one_exists_single {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (Nat.choose (n + 1 - 1) 1)) :
    ∃ j : Fin n, homogMonomAt hn 1 k = Finsupp.single j 1 := by
  have hsum : (∑ i : Fin n, homogMonomAt hn 1 k i) = 1 := homogMonomAt_sum hn 1 k
  have hex : ∃ j : Fin n, homogMonomAt hn 1 k j ≠ 0 := by
    by_contra hall; push Not at hall
    have : (∑ i : Fin n, homogMonomAt hn 1 k i) = 0 := Finset.sum_eq_zero fun i _ => hall i
    omega
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, ?_⟩
  ext i
  by_cases hij : i = j
  · subst hij
    have hle : homogMonomAt hn 1 k i ≤ ∑ l : Fin n, homogMonomAt hn 1 k l :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [Finsupp.single_eq_same]; omega
  · have h2 : homogMonomAt hn 1 k j + homogMonomAt hn 1 k i ≤ ∑ l : Fin n, homogMonomAt hn 1 k l := by
      have hsub : ({j, i} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset (f := fun l => homogMonomAt hn 1 k l) hsub
      rwa [Finset.sum_pair (Ne.symm hij)] at this
    simp only [Finsupp.single_eq_of_ne hij]; omega

private theorem razExplicitPoly_eq_rename_direct {F : Type} [Field F] {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    ∃ π : Equiv.Perm (Fin (5 * d * n + n + n)),
      MvPolynomial.rename (π : Fin (5 * d * n + n + n) → Fin (5 * d * n + n + n))
        (razExplicitPolyDirect (F := F) n d) = razExplicitPoly (F := F) hn d := by
  classical
  have h1 : ∀ k : Fin (Nat.choose (n + 1 - 1) 1), ∃ j : Fin n, homogMonomAt hn 1 k = Finsupp.single j 1 :=
    homogMonomAt_one_exists_single hn
  let eChoose : Fin n ≃ Fin (Nat.choose (n + 1 - 1) 1) := finCongr (choose_n_one hn).symm
  let σ_fun : Fin n → Fin n := fun b => (h1 (eChoose b)).choose
  have hσ_spec : ∀ b : Fin n, homogMonomAt hn 1 (eChoose b) = Finsupp.single (σ_fun b) 1 :=
    fun b => (h1 (eChoose b)).choose_spec
  have hσ_inj : Function.Injective σ_fun := by
    intro b₁ b₂ heq
    apply eChoose.injective
    apply homogMonomAt_inj hn 1
    rw [hσ_spec b₁, hσ_spec b₂, heq]
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.mp hσ_inj)
  -- Lift `σ` to the `z`-block `[5dn, 5dn + n)` inside `Fin (5dn + n + n)`
  let eSplit : Fin (5 * d * n + n + n) ≃ Fin (5 * d * n) ⊕ Fin n ⊕ Fin n :=
    ((finSumFinEquiv.symm).trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))).trans
      (Equiv.sumAssoc _ _ _)
  let π : Equiv.Perm (Fin (5 * d * n + n + n)) :=
    (eSplit.trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr σ (Equiv.refl _)))).trans eSplit.symm
  have hπ_x : ∀ i : Fin (5 * d * n), π (Fin.castAdd n (Fin.castAdd n i)) = Fin.castAdd n (Fin.castAdd n i) := by
    intro i; simp [π, eSplit, finSumFinEquiv]
  have hπ_z : ∀ b : Fin n, π (Fin.castAdd n (Fin.natAdd (5 * d * n) b)) =
      Fin.castAdd n (Fin.natAdd (5 * d * n) (σ b)) := by
    intro b; simp [π, eSplit, finSumFinEquiv]
  have hπ_w : ∀ a : Fin n, π (Fin.natAdd (5 * d * n + n) a) = Fin.natAdd (5 * d * n + n) a := by
    intro a; simp [π, eSplit, finSumFinEquiv]
  refine ⟨π, ?_⟩
  unfold razExplicitPolyDirect razExplicitPoly coeffLiftSelector coeffLiftTuple
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_sum, map_sum, Finset.mul_sum]
  rw [← Equiv.sum_comp eChoose]
  apply Finset.sum_congr rfl
  intro b _
  simp only [map_mul, MvPolynomial.rename_X, hπ_w, hπ_z]
  have hX_mon : (MvPolynomial.X (Fin.castAdd n (Fin.natAdd (5 * d * n) (σ b))) :
      MvPolynomial (Fin (5 * d * n + n + n)) F) =
      MvPolynomial.rename (Fin.castAdd n)
        (MvPolynomial.rename (Fin.natAdd (5 * d * n))
          (MvPolynomial.monomial (homogMonomAt hn 1 (eChoose b)) 1)) := by
    have hσb : σ b = σ_fun b := rfl
    rw [hσ_spec b, ← hσb, MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
      Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    rfl
  have hren_x : MvPolynomial.rename π (MvPolynomial.rename (fun i => Fin.castAdd n (Fin.castAdd n i))
        (razModMap (F := F) n d (finProdFinEquiv (a, b)))) =
      MvPolynomial.rename (Fin.castAdd n) (MvPolynomial.rename (Fin.castAdd n)
        (razModMapForLift (F := F) hn d (finProdFinEquiv (a, eChoose b)))) := by
    have hidx : finCongr (congrArg (n * ·) (choose_n_one hn)) (finProdFinEquiv (a, eChoose b)) =
        finProdFinEquiv (a, b) := by
      apply Fin.ext
      simp [finProdFinEquiv, eChoose]
    rw [razModMapForLift, hidx, MvPolynomial.rename_rename, MvPolynomial.rename_rename]
    have hcomp : (⇑π ∘ fun i => Fin.castAdd n (Fin.castAdd n i)) =
        (Fin.castAdd n ∘ Fin.castAdd n) := funext hπ_x
    rw [hcomp]
  rw [hren_x, hX_mon]; ring

/-- Total degree of `razExplicitPoly hn d` is at most `5 * d + 2`. -/
theorem razExplicitPoly_totalDegree_le {F : Type} [Field F] {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    (razExplicitPoly (F := F) hn d).totalDegree ≤ 5 * d + 2 := by
  unfold razExplicitPoly coeffLiftSelector coeffLiftTuple
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  have hX : (MvPolynomial.X (Fin.natAdd (5 * d * n + n) i) :
      MvPolynomial (Fin (5 * d * n + n + n)) F).totalDegree ≤ 1 := by
    rw [MvPolynomial.totalDegree_X]
  have hren : (MvPolynomial.rename (Fin.castAdd n)
      (∑ k : Fin (Nat.choose (n + 1 - 1) 1),
        MvPolynomial.rename (Fin.castAdd n) (razModMapForLift (F := F) hn d (finProdFinEquiv (i, k))) *
        MvPolynomial.rename (Fin.natAdd (5 * d * n)) (MvPolynomial.monomial (homogMonomAt hn 1 k) 1))).totalDegree ≤
      5 * d + 1 := by
    refine le_trans (MvPolynomial.totalDegree_rename_le _ _) ?_
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun k _ => ?_)
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    have hL : (MvPolynomial.rename (Fin.castAdd n)
        (razModMapForLift (F := F) hn d (finProdFinEquiv (i, k)))).totalDegree ≤ 5 * d :=
      le_trans (MvPolynomial.totalDegree_rename_le _ _) (razModMap_degLE n d _)
    have hR : (MvPolynomial.rename (Fin.natAdd (5 * d * n))
        (MvPolynomial.monomial (homogMonomAt hn 1 k) (1 : F))).totalDegree ≤ 1 := by
      refine le_trans (MvPolynomial.totalDegree_rename_le _ _) ?_
      refine le_trans (MvPolynomial.totalDegree_monomial_le (homogMonomAt hn 1 k) (1 : F)) ?_
      have hs := homogMonomAt_sum hn 1 k
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      simp only [id_eq]
      omega
    omega
  omega

/-- Total degree of `razExplicitPolyDirect n d` is at most `5 * d + 2`. -/
theorem razExplicitPolyDirect_totalDegree_le {F : Type} [Field F] {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    (razExplicitPolyDirect (F := F) n d).totalDegree ≤ 5 * d + 2 := by
  obtain ⟨π, hπ⟩ := razExplicitPoly_eq_rename_direct (F := F) hn d
  have h1 : razExplicitPolyDirect (F := F) n d = MvPolynomial.rename π.symm (razExplicitPoly hn d) := by
    rw [← hπ, MvPolynomial.rename_rename]
    simp
  rw [h1]
  exact le_trans (MvPolynomial.totalDegree_rename_le _ _) (razExplicitPoly_totalDegree_le hn d)

/-- **Raz (2010) Corollary 4.6 (Unconditional Explicit Depth-`⌊d/3⌋` Lower Bound Over Arbitrary Fields):**
Over **ANY** field `F` (finite or infinite!), for every prime `n` and `1 ≤ d ≤ ⌊(log₂ n) / 100⌋`,
the explicit degree-`(5d + 2)` polynomial `razExplicitPoly hn_prime.one_le d` (and equivalently
`razExplicitPolyDirect n d`) in `n * (5d + 2)` variables satisfies:
1. **(Binary-Product Depth `≤ d / 3`):** Every well-formed `UArithCircuit F (5 * d * n + n + n) 1`
   with `C.maxProdFanin ≤ 2` and `C.depth ≤ d / 3` computing `razExplicitPoly` (or
   `razExplicitPolyDirect`) satisfies `⌊n^{1 + 1/(2d)}⌋ < 5 * C.size`.
2. **(Arbitrary-Product-Fanin Generalization):** Every well-formed
   `UArithCircuit F (5 * d * n + n + n) 1` with `3 * ceilLog2 (max 2 C.maxProdFanin) * C.depth ≤ d`
   computing `razExplicitPoly` (or `razExplicitPolyDirect`) satisfies
   `⌊n^{1 + 1/(2d)}⌋ < 10 * C.size`. -/
theorem raz_cor_4_6_unconditional_depth_d_div_3_lb {F : Type} [Field F] {n d : ℕ}
    (hn_prime : Nat.Prime n) (hd1 : 1 ≤ d) (hd_upper : d ≤ Nat.log 2 n / 100) :
    (∀ C : UArithCircuit F (5 * d * n + n + n) 1,
      C.WellFormed = true → C.maxProdFanin ≤ 2 → C.depth ≤ d / 3 →
      C.toMvPolyVec 0 = razExplicitPoly hn_prime.one_le d →
      Nat.floor ((n : ℝ) ^ ((1 : ℝ) + 1 / (2 * (d : ℝ)))) < 5 * C.size) ∧
    (∀ C : UArithCircuit F (5 * d * n + n + n) 1,
      C.WellFormed = true → 3 * Raz10BaurStrassenUArith.ceilLog2 (max 2 C.maxProdFanin) * C.depth ≤ d →
      C.toMvPolyVec 0 = razExplicitPoly hn_prime.one_le d →
      Nat.floor ((n : ℝ) ^ ((1 : ℝ) + 1 / (2 * (d : ℝ)))) < 10 * C.size) ∧
    (∀ C : UArithCircuit F (5 * d * n + n + n) 1,
      C.WellFormed = true → C.maxProdFanin ≤ 2 → C.depth ≤ d / 3 →
      C.toMvPolyVec 0 = razExplicitPolyDirect n d →
      Nat.floor ((n : ℝ) ^ ((1 : ℝ) + 1 / (2 * (d : ℝ)))) < 5 * C.size) ∧
    (∀ C : UArithCircuit F (5 * d * n + n + n) 1,
      C.WellFormed = true → 3 * Raz10BaurStrassenUArith.ceilLog2 (max 2 C.maxProdFanin) * C.depth ≤ d →
      C.toMvPolyVec 0 = razExplicitPolyDirect n d →
      Nat.floor ((n : ℝ) ^ ((1 : ℝ) + 1 / (2 * (d : ℝ)))) < 10 * C.size) := by
  have hbin : ∀ C : UArithCircuit F (5 * d * n + n + n) 1,
      C.WellFormed = true → C.maxProdFanin ≤ 2 → C.depth ≤ d / 3 →
      C.toMvPolyVec 0 = razExplicitPoly hn_prime.one_le d →
      Nat.floor ((n : ℝ) ^ ((1 : ℝ) + 1 / (2 * (d : ℝ)))) < 5 * C.size := by
    intro C hwf hfan hdep hcomp
    obtain ⟨hwfG, hsizeG, hdepG, _, hpdG⟩ := uCircGradBinary_spec C hwf hfan
    let C_res := uCircRestrictOutputs (uCircGradBinary C)
      (fun i : Fin n => (Fin.natAdd (5 * d * n + n) i).succ)
    obtain ⟨hwfR, hsizeR, hdepR, _, hvecR⟩ := uCircRestrictOutputs_spec (uCircGradBinary C)
      (fun i : Fin n => (Fin.natAdd (5 * d * n + n) i).succ) hwfG
    let Φ := uCircDropRightZero C_res
    obtain ⟨hwfΦ, hsizeΦ, hdepΦ, _, hvecΦ⟩ := uCircDropRightZero_spec C_res hwfR
    have hΦ_comp : Φ.toMvPolyVec = razExplicitTuple hn_prime.one_le d := by
      funext i
      rw [hvecΦ i, hvecR i, hpdG (Fin.natAdd (5 * d * n + n) i), hcomp,
        razExplicitPoly, pderiv_coeffLiftSelector hn_prime.one_le 1]
      let ψ : MvPolynomial (Fin (5 * d * n + n + n)) F →+* MvPolynomial (Fin (5 * d * n + n)) F :=
        MvPolynomial.eval₂Hom MvPolynomial.C
          (fun v : Fin (5 * d * n + n + n) =>
            if h : v.val < 5 * d * n + n then MvPolynomial.X ⟨v.val, h⟩ else 0)
      have hcomp_id : ψ.comp (MvPolynomial.rename (Fin.castAdd n)).toRingHom = RingHom.id _ := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [ψ]
        · intro v; simp [ψ, v.isLt]
      exact RingHom.congr_fun hcomp_id _
    have hΦ_dep_eq : Φ.depth = (uCircGradBinary C).depth := hdepΦ.trans hdepR
    have hΦ_sz_eq : Φ.size = (uCircGradBinary C).size := hsizeΦ.trans hsizeR
    have hΦ_dep : Φ.depth ≤ d := by omega
    have hlt := raz_cor_4_5_depth_d_tuple_lb hn_prime hd1 hd_upper Φ hwfΦ hΦ_dep hΦ_comp
    omega
  have hgen : ∀ C : UArithCircuit F (5 * d * n + n + n) 1,
      C.WellFormed = true → 3 * Raz10BaurStrassenUArith.ceilLog2 (max 2 C.maxProdFanin) * C.depth ≤ d →
      C.toMvPolyVec 0 = razExplicitPoly hn_prime.one_le d →
      Nat.floor ((n : ℝ) ^ ((1 : ℝ) + 1 / (2 * (d : ℝ)))) < 10 * C.size := by
    intro C hwf hdep hcomp
    obtain ⟨hwfG, hsizeG, hdepG, _, hpdG⟩ := uCircGradGeneral_spec C hwf
    let C_res := uCircRestrictOutputs (uCircGradGeneral C)
      (fun i : Fin n => (Fin.natAdd (5 * d * n + n) i).succ)
    obtain ⟨hwfR, hsizeR, hdepR, _, hvecR⟩ := uCircRestrictOutputs_spec (uCircGradGeneral C)
      (fun i : Fin n => (Fin.natAdd (5 * d * n + n) i).succ) hwfG
    let Φ := uCircDropRightZero C_res
    obtain ⟨hwfΦ, hsizeΦ, hdepΦ, _, hvecΦ⟩ := uCircDropRightZero_spec C_res hwfR
    have hΦ_comp : Φ.toMvPolyVec = razExplicitTuple hn_prime.one_le d := by
      funext i
      rw [hvecΦ i, hvecR i, hpdG (Fin.natAdd (5 * d * n + n) i), hcomp,
        razExplicitPoly, pderiv_coeffLiftSelector hn_prime.one_le 1]
      let ψ : MvPolynomial (Fin (5 * d * n + n + n)) F →+* MvPolynomial (Fin (5 * d * n + n)) F :=
        MvPolynomial.eval₂Hom MvPolynomial.C
          (fun v : Fin (5 * d * n + n + n) =>
            if h : v.val < 5 * d * n + n then MvPolynomial.X ⟨v.val, h⟩ else 0)
      have hcomp_id : ψ.comp (MvPolynomial.rename (Fin.castAdd n)).toRingHom = RingHom.id _ := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [ψ]
        · intro v; simp [ψ, v.isLt]
      exact RingHom.congr_fun hcomp_id _
    have hΦ_dep_eq : Φ.depth = (uCircGradGeneral C).depth := hdepΦ.trans hdepR
    have hΦ_sz_eq : Φ.size = (uCircGradGeneral C).size := hsizeΦ.trans hsizeR
    have hΦ_dep : Φ.depth ≤ d := by omega
    have hlt := raz_cor_4_5_depth_d_tuple_lb hn_prime hd1 hd_upper Φ hwfΦ hΦ_dep hΦ_comp
    omega
  obtain ⟨π, hπ⟩ := razExplicitPoly_eq_rename_direct (F := F) hn_prime.one_le d
  refine ⟨hbin, hgen, ?_, ?_⟩
  · intro C hwf hfan hdep hcomp
    obtain ⟨hwfP, hszP, hdepP, hfanP, hpolyP⟩ := uCircPermuteVars_spec π C hwf
    have hlt := hbin (uCircPermuteVars π C) hwfP (by omega) (by omega) (by rw [hpolyP 0, hcomp, hπ])
    omega
  · intro C hwf hdep hcomp
    obtain ⟨hwfP, hszP, hdepP, hfanP, hpolyP⟩ := uCircPermuteVars_spec π C hwf
    have hlt := hgen (uCircPermuteVars π C) hwfP (by rw [hfanP, hdepP]; exact hdep)
      (by rw [hpolyP 0, hcomp, hπ])
    omega

end Prop311AndUnconditionalDepthLB

end PNP.Raz10ElusiveCoeffLiftAndDepthLB
