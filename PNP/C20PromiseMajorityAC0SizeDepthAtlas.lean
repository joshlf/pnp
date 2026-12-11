/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.C20SmallClauseAndGreedyElimCore
import PNP.C20AdaptiveElimAndWitnessProjCore
import PNP.C20PromiseMajorityDepth3LBTheorem
import PNP.C20PromiseMajorityLowDepthUBCore
import PNP.C20PromiseMajorityDivideAndExpanderUBCore
import PNP.C20CubeExpanderPromiseMajTheorem
import PNP.RS17MonotoneApproxMajCircuitCore
import PNP.RS17ApproxMajFormulaLBTheorem
import PNP.Valiant84MajorityAmplifyCore
import PNP.ProbabilisticAC0AjtaiBenOr84Atlas
import PNP.UniformAC0DerandAjtaiWigderson85Atlas
import PNP.Wrathall76OracleVsQuantifierTheorem
import PNP.GrandBarrierSynthesis

/-!
# Low-Depth Circuit Size-Depth Tradeoffs for Promise Majority (`Cook '20`) — Master Atlas

This atlas integrates our complete formalization of Joshua Cook, *Size Bounds on Low Depth Circuits
for Promise Majority*, **FSTTCS 2020**, LIPIcs Vol. 182, pp. 19:1–19:14
(`https://doi.org/10.4230/LIPIcs.FSTTCS.2020.19`), together with finite kernel-verified sanity
witnesses and cross-model complexity bridges across `PNP`:

1. **Normalized Boolean Promise, `Lemma 13`–`Lemma 19`, & `[Cook20-E1]`–`[Cook20-E4]` Repairs:**
   - Normalized `Clause n := Fin n → Option Bool` and `NormDNF n := Finset (Clause n)` eliminate
     contradictory and duplicate literals (`[Cook20-E1]`), pairing with finite counterexamples for
     base-`ε` vs. `log_{1/ε}` (`[Cook20-E2]`), non-monotone restrictions (`[Cook20-E3]`), and
     witness projection on negative clauses (`[Cook20-E4]`).
   - Packages Chebyshev `Bin(n, q)` concentration (`dEps_maj0_chebyshev_half`), greedy small-clause
     elimination (`lemma13_greedy_elim`, `cor14_elim_small_clauses`), monotone and non-monotone DNF
     covering/width reduction (`lemma15_monotone_cover`, `cor16_monotone_cover_exp`,
     `cor17_nonmonotone_width_reduction`), and DNF lower bounds (`lemma18_monotone_dnf_lb`,
     `witness_projection_lemma`, `lemma19_general_dnf_lb`).
2. **Super-Quadratic Depth-3 Lower Bounds (`Theorem 3`, `Theorem 4`, `[Cook20-E5]`):**
   - Formalizes `exponent_strict_chain` (`2 < genDepth3Exp ε < monoDepth3Exp ε < 3`) and the
     `[Cook20-E5]` dynamic `S(σ)` counterexample (`e5_static_f2_refutation_witness`), establishing
     `Theorem 3` (monotone `Π₃` / `Σ₃`), `Theorem 4` (general `Π₃` / `Σ₃`), and strict
     super-quadratic separation `depth3_strict_superquadratic_vs_quadratic` against `Theorem 5`.
3. **Low-Depth Upper Bounds, Explicit `cubeExpander`, & `[Cook20-E6]`–`[Cook20-E7]` Repairs:**
   - Unifies Ajtai depth-3 `Theorem 20` / `Corollary 21`, expander-walk amplification (`Lemma 22`),
     monotone depth-4 `O(n²)` (`cook20_theorem_5`), iterative divide-and-conquer (`Lemma 23`,
     `theorem_6_nonuniform_subquadratic`), parametric `[Cook20-E7]` `Theorem 24` / `Theorem 7` /
     depth-6 `n^{9/5 + δ}` (`corollary_8_depth_6`), and unconditional zero-black-box `cubeExpander`
     realizations (`theorem_24_cubeExpander_unconditional`, `theorem_7_cubeExpander_unconditional`,
     depth-12 `n^{16807/9031 + δ}`, and `BMPolyTimeFn` walk-clause uniformity).
4. **Cross-Model Compilers, Finite `MAJ_3` Kernel Witnesses, & Barrier Synthesis:**
   - Compiles `LayeredMono` into pure `AC⁰` (`RS17`), probabilistic `AC⁰` (`ABO84`,
     `doi:10.1145/800057.808715`), and unate `U_2` `B2Circuit`s, checks concrete `MAJ_3`
     (`maj3Chain_cross_model_spec`) against `Valiant84` (`doi:10.1016/0196-6774(84)90016-6`),
     connects `RS17` / `Wrathall76` / `GrandBarrierSynthesis` constructively in `Type 0`, and isolates
     Peano consistency inside `c20_grand_barrier_companion`.
-/

set_option autoImplicit false

namespace PNP.C20PromiseMajorityAC0SizeDepthAtlas

open PNP.C20SmallClauseAndGreedyElimCore
open PNP.C20AdaptiveElimAndWitnessProjCore
open PNP.C20PromiseMajorityDepth3LBTheorem
open PNP.C20PromiseMajorityLowDepthUBCore
open PNP.C20PromiseMajorityDivideAndExpanderUBCore
open PNP.C20CubeExpanderPromiseMajTheorem

/-! ## Section 1: Concrete Finite `MAJ_3` Cross-Model Kernel Witnesses -/

/-- Build a 3-bit `BoolVec 3` from three explicit Booleans. -/
def vec3 (a b c : Bool) : BoolVec 3
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

private theorem vec3_eta (x : BoolVec 3) : x = vec3 (x 0) (x 1) (x 2) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

/-- Concrete 3-variable, depth-2, 4-gate monotone `AND-OR` circuit computing `MAJ_3`:
`(x₀ ∨ x₁) ∧ (x₀ ∨ x₂) ∧ (x₁ ∨ x₂)`. -/
def maj3Chain : LayeredMono 3 2 true :=
  let l1 : MonoLayer 3 :=
    [ [⟨0, by decide⟩, ⟨1, by decide⟩]
    , [⟨0, by decide⟩, ⟨2, by decide⟩]
    , [⟨1, by decide⟩, ⟨2, by decide⟩] ]
  let c1 : LayeredMonoChain 3 1 false l1.length :=
    .step (pol := false) (.base 3 true) l1
  let l2 : MonoLayer l1.length :=
    [[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]]
  { outWidth := l2.length
    chain := .step (pol := true) c1 l2
    outWire := ⟨0, by decide⟩ }

private theorem maj3Chain_eq_fiveLeaf (a b c : Bool) :
    maj3Chain.eval (vec3 a b c) =
      (PNP.Valiant84.maj3FiveLeaf (.var 0) (.var 1) (.var 2)).eval (vec3 a b c) := by
  cases a <;> cases b <;> cases c <;> decide

/-- `maj3Chain` computes exact `Valiant84.majorityFn 3` on every `BoolVec 3` using `4` gates,
strictly below the `5`-leaf fan-in-2 monotone formula lower bound `maj3_min_leafSize_ge_five`. -/
theorem maj3Chain_computes_maj3 :
    maj3Chain.gateCount = 4 ∧
    (∀ x : BoolVec 3, maj3Chain.eval x = PNP.Valiant84.majorityFn 3 x) ∧
    (∀ φ : PNP.Valiant84.MonoFormula 3,
      (∀ x : Fin 3 → Bool, φ.eval x = PNP.Valiant84.majorityFn 3 x) →
      maj3Chain.gateCount < φ.leafSize) := by
  refine ⟨rfl, fun x => ?_, fun φ hφ => ?_⟩
  · rw [vec3_eta x]
    exact (maj3Chain_eq_fiveLeaf (x 0) (x 1) (x 2)).trans
      (PNP.Valiant84.maj3FiveLeaf_spec.2 (vec3 (x 0) (x 1) (x 2)))
  · have hge : 5 ≤ φ.leafSize := PNP.Valiant84.maj3_min_leafSize_ge_five φ hφ
    change 4 < φ.leafSize
    omega

/-- End-to-end kernel-verified compilation of `maj3Chain` across `MonoAC0Circuit`, pure
`AC0ParityLowerBound.AC0Circuit`, `ABO84ProbAC0CircuitCore.AC0Circ`, and unate `IsU2`
`B2Circuit`, verifying exact preservation of `Valiant84.majorityFn 3` across all four models. -/
theorem maj3Chain_cross_model_spec :
    (layeredMonoToMonoAC0 maj3Chain).numGates = 4 ∧
    (layeredMonoToMonoAC0 maj3Chain).depth ≤ 2 ∧
    (∀ x : BoolVec 3,
      (layeredMonoToMonoAC0 maj3Chain).eval x = PNP.Valiant84.majorityFn 3 x) ∧
    (layeredMonoToMonoAC0 maj3Chain).toAC0Circuit.WellFormed ∧
    PNP.AC0DepthHierarchyHRST17Atlas.isPureAC0
      (layeredMonoToMonoAC0 maj3Chain).toAC0Circuit ∧
    (layeredMonoToMonoAC0 maj3Chain).toAC0Circuit.gates.length = 7 ∧
    (layeredMonoToMonoAC0 maj3Chain).toAC0Circuit.depth ≤ 2 ∧
    (∀ x : BoolVec 3,
      (layeredMonoToMonoAC0 maj3Chain).toAC0Circuit.eval
        (PNP.AC0DepthHierarchyHRST17Atlas.wordOfFun x) = PNP.Valiant84.majorityFn 3 x) ∧
    (layeredMonoToABO84 maj3Chain).WellFormed ∧
    (layeredMonoToABO84 maj3Chain).size = 4 ∧
    (layeredMonoToABO84 maj3Chain).depth ≤ 2 ∧
    (∀ x : BoolVec 3,
      (layeredMonoToABO84 maj3Chain).eval x = PNP.Valiant84.majorityFn 3 x) ∧
    (layeredMonoToB2Circuit maj3Chain).WellFormed ∧
    (layeredMonoToB2Circuit maj3Chain).IsU2 ∧
    (layeredMonoToB2Circuit maj3Chain).size ≤ 16 ∧
    (∀ z : PNP.OracleCircuit.Word,
      (layeredMonoToB2Circuit maj3Chain).eval z =
        PNP.Valiant84.majorityFn 3 (fun i => PNP.OracleCircuit.lookup z i.val)) := by
  let hbr := low_depth_promise_maj_cross_model_bridge maj3Chain
  let hmaj := maj3Chain_computes_maj3.2.1
  exact ⟨hbr.1.1, hbr.1.2.1, fun x => (hbr.1.2.2 x).trans (hmaj x),
    hbr.2.1.1, hbr.2.1.2.1, hbr.2.1.2.2.1, hbr.2.1.2.2.2.1,
    fun x => (hbr.2.1.2.2.2.2 x).trans (hmaj x),
    hbr.2.2.1.1, hbr.2.2.1.2.1, hbr.2.2.1.2.2.1,
    fun x => (hbr.2.2.1.2.2.2 x).trans (hmaj x),
    hbr.2.2.2.1, hbr.2.2.2.2.1, hbr.2.2.2.2.2.1,
    fun z => (hbr.2.2.2.2.2.2 z).trans (hmaj _)⟩

/-! ## Section 2: `Type 0` Master Synthesis (`C20PromiseMajorityAC0SizeDepthMasterAtlas`) -/

/-- Unified `Type 0` master atlas bundling all Cook '20 definitions, `[Cook20-E1]`–`[Cook20-E7]`
defect counterexamples and repairs, depth-3 lower bounds (`Theorems 3–4`), non-uniform and explicit
`cubeExpander` upper bounds (`Theorems 5–7`, `Corollary 8`, `Theorem 24`, depth-12 subquadratic),
`BMPolyTimeFn` uniformity, cross-model compilers (`RS17`, `ABO84`, `NearMax`), finite kernel
witnesses, and constructive complexity companions. -/
structure C20PromiseMajorityAC0SizeDepthMasterAtlas : Type where
  -- (1) De Morgan promise-majority duality (`computesPromiseMaj_dual`).
  dual_promise_maj :
    ∀ {n : ℕ} {eps : ℝ} {f : BoolVec n → Bool},
      ComputesPromiseMaj n eps f →
      ComputesPromiseMaj n eps (fun x => !(f (fun i => !(x i))))
  -- (2) Contradictory raw clause witness (`[Cook20-E1]`).
  e1_contradictory_witness :
    let R : RawDNF 2 := [[(0, true), (0, false)]]
    normalizeRawDNF R = ∅ ∧ dEpsProb 2 (1 / 4) (fun x => evalRawDNF R x) < (1 / 4 : ℝ) ^ 2
  -- (3) Duplicate literal witness (`[Cook20-E1]`).
  e1_duplicate_witness :
    let R : RawDNF 2 := [[(0, true), (0, true), (0, true)]]
    (normalizeRawDNF R).card = 1 ∧
      ((3 / 4 : ℝ) ^ 3 < dEpsProb 2 (1 / 4) (fun x => !(evalRawDNF R x)) ∧
        dEpsProb 2 (1 / 4) (fun x => !(evalRawDNF R x)) < Real.exp (-(1 / 4 : ℝ) ^ 3 * 1 / 9))
  -- (4) Base-epsilon sign inversion witness (`[Cook20-E2]`).
  e2_sign_inversion_witness :
    let n : ℕ := 10 ^ 9
    let eps : ℝ := 1 / 4
    let arg : ℝ := eps * (n : ℝ) * (Real.log eps) ^ 2 / (Real.log (n : ℝ)) ^ 5
    Real.logb eps arg < 0 ∧ 1 ≤ cor14Width n eps
  -- (5) Zero-only restriction failure on width-1 non-monotone DNF (`[Cook20-E3]`).
  e3_zero_only_witness :
    let c0 : Clause 2 := fun i => if i = 0 then some false else none
    let c1 : Clause 2 := fun i => if i = 1 then some true else none
    let F : NormDNF 2 := {c0, c1}
    dEpsProb 2 (1 / 4) (fun x => !(evalDNF F x)) = 3 / 16 ∧
      ∀ ρ : Restriction 2, IsZeroOnlyRestr ρ →
        dEpsProb 2 (1 / 4) (fun x => !(evalDNF (restrictDNF ρ F) x)) > 0 →
          restrictDNF ρ F ≠ ∅
  -- (6) 4-variable branch advantage witness (`[Cook20-E3]`).
  e3_four_var_witness :
    let c0 : Clause 4 := fun i => if i = 0 then some true else if i = 1 then some true else none
    let c1 : Clause 4 := fun i => if i = 0 then some false else if i = 2 then some true else none
    let c2 : Clause 4 := fun i => if i = 0 then some false else if i = 3 then some true else none
    let G : NormDNF 4 := {c0, c1, c2}
    dEpsProb 4 (1 / 4) (fun x => !(evalDNF (restrictDNF (setVar emptyRestr 0 true) G) x)) =
        3 / 4 ∧
      dEpsProb 4 (1 / 4) (fun x => !(evalDNF (restrictDNF (setVar emptyRestr 0 false) G) x)) =
        9 / 16
  -- (7) Negative clause zero-assignment witness (`[Cook20-E4]`).
  e4_neg_clause_witness :
    let C : Clause 2 := fun _ => some false
    evalDNF ({C} : NormDNF 2) (fun _ => false) = true
  -- (8) Elementary Chebyshev `Bin(n, q)` tail (`dEps_maj0_chebyshev_half`).
  chebyshev_maj0_half :
    ∀ {n : ℕ} {q eps' : ℝ},
      0 ≤ q → q ≤ 1 → q < eps' → 0 < n → 2 * q ≤ (eps' - q) ^ 2 * (n : ℝ) →
      (1 / 2 : ℝ) ≤ dEpsProb n q (fun x => decide ((hamWeight x : ℝ) ≤ eps' * (n : ℝ)))
  -- (9) Repaired `Lemma 13` (general and monotone zero-only).
  lemma13_general_and_mono :
    (∀ {n : ℕ} {eps : ℝ}, 0 < eps → eps ≤ 1 / 2 →
      ∀ (w : ℕ) (F G : NormDNF n) (M : ℝ), 0 ≤ M → HasWidthLe F w → F ⊆ G →
      Real.exp (-eps ^ w * M / (max (w : ℝ) 1) ^ 2) ≤
        dEpsProb n eps (fun x => !(evalDNF G x)) →
      ∃ ρ : Restriction n, (restrSize ρ : ℝ) ≤ M ∧ restrictDNF ρ F = ∅ ∧
        dEpsProb n eps (fun x => !(evalDNF G x)) ≤
          dEpsProb n eps (fun x => !(evalDNF (restrictDNF ρ G) x))) ∧
    (∀ {n : ℕ} {eps : ℝ}, 0 < eps → eps ≤ 1 / 2 →
      ∀ (w : ℕ) {F G : NormDNF n} {M : ℝ}, IsMonotoneDNF G → 0 ≤ M → HasWidthLe F w → F ⊆ G →
      Real.exp (-eps ^ w * M / (max (w : ℝ) 1) ^ 2) ≤
        dEpsProb n eps (fun x => !(evalDNF G x)) →
      ∃ ρ : Restriction n, IsZeroOnlyRestr ρ ∧ (restrSize ρ : ℝ) ≤ M ∧
        restrictDNF ρ F = ∅ ∧
        dEpsProb n eps (fun x => !(evalDNF G x)) ≤
          dEpsProb n eps (fun x => !(evalDNF (restrictDNF ρ G) x)))
  -- (10) Repaired `Corollary 14` (general and monotone zero-only).
  cor14_general_and_mono :
    (∀ {n : ℕ} {q : ℝ}, 0 < q → q ≤ 1 / 2 →
      ∀ (F : NormDNF n) {m : ℕ}, 2 ≤ Real.log (n : ℝ) → 1 ≤ cor14Width n q →
      q * (n : ℝ) / (2 * Real.log (n : ℝ)) ≤ (m : ℝ) →
      Real.exp (-((Real.log (n : ℝ)) ^ 2) / 2) ≤ dEpsProb n q (fun x => !(evalDNF F x)) →
      ∃ ρ : Restriction n, (restrSize ρ : ℝ) ≤ (m : ℝ) ∧
        (∀ C ∈ restrictDNF ρ F, cor14Width n q < C.width) ∧
        dEpsProb n q (fun x => !(evalDNF F x)) ≤
          dEpsProb n q (fun x => !(evalDNF (restrictDNF ρ F) x))) ∧
    (∀ {n : ℕ} {q : ℝ}, 0 < q → q ≤ 1 / 2 →
      ∀ {F : NormDNF n}, IsMonotoneDNF F → ∀ {m : ℕ}, 2 ≤ Real.log (n : ℝ) →
      1 ≤ cor14Width n q → q * (n : ℝ) / (2 * Real.log (n : ℝ)) ≤ (m : ℝ) →
      Real.exp (-((Real.log (n : ℝ)) ^ 2) / 2) ≤ dEpsProb n q (fun x => !(evalDNF F x)) →
      ∃ ρ : Restriction n, IsZeroOnlyRestr ρ ∧ (restrSize ρ : ℝ) ≤ (m : ℝ) ∧
        (∀ C ∈ restrictDNF ρ F, cor14Width n q < C.width) ∧
        dEpsProb n q (fun x => !(evalDNF F x)) ≤
          dEpsProb n q (fun x => !(evalDNF (restrictDNF ρ F) x)))
  -- (11) `Lemma 15`, `Corollary 16`, and repaired `Corollary 17`.
  covering_and_width_reduction :
    (∀ {n w b : ℕ} {F : NormDNF n}, IsMonotoneDNF F → (∀ C ∈ F, w ≤ C.width) → b ≤ n →
      ∃ ρ : Restriction n, IsZeroOnlyRestr ρ ∧ restrSize ρ ≤ b ∧
        ((restrictDNF ρ F).card : ℝ) ≤
          (F.card : ℝ) * Real.exp ((w : ℝ) * Real.log (1 - (b : ℝ) / ((n : ℝ) + 1)))) ∧
    (∀ {n w b : ℕ} {F : NormDNF n}, IsMonotoneDNF F → (∀ C ∈ F, w ≤ C.width) → 0 < n → b ≤ n →
      ∃ ρ : Restriction n, IsZeroOnlyRestr ρ ∧ restrSize ρ ≤ b ∧
        ((restrictDNF ρ F).card : ℝ) ≤
          (F.card : ℝ) * Real.exp (-(w : ℝ) * (b : ℝ) / (n : ℝ))) ∧
    (∀ {n : ℕ} {p : ℝ}, 0 < n → 1 ≤ p → p ≤ (n : ℝ) → ∀ F : NormDNF n,
      let b : ℕ := Nat.floor ((n : ℝ) / p)
      let w : ℕ := Nat.ceil (4 * p * Real.log (F.card : ℝ)) + 1
      ∃ ρ : Restriction n, restrSize ρ ≤ b ∧ (b : ℝ) ≤ (n : ℝ) / p ∧
        ∀ C ∈ restrictDNF ρ F, C.width ≤ w)
  -- (12) `Lemma 18`, witness projection `[Cook20-E4]`, and `Lemma 19`.
  dnf_lower_bounds :
    (∀ {n : ℕ} {q q_maj α : ℝ} {F : NormDNF n},
      0 < q → q ≤ q_maj → q_maj < 1 / 2 → IsMonotoneDNF F →
      (∀ x : BoolVec n, MajOne n q_maj x → evalDNF F x = true) →
      (1 : ℝ) / (n : ℝ) ^ α ≤ dEpsProb n q (fun x => !(evalDNF F x)) →
      6 ≤ Real.log (n : ℝ) → α * Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 / 2 →
      1 ≤ cor14Width n q → 2 ≤ q * (n : ℝ) / Real.log (n : ℝ) →
      q * (n : ℝ) ^ (1 + Real.log (1 - q) / Real.log q) /
        (Real.exp 16 * (Real.log (n : ℝ)) ^ 6) ≤ (F.card : ℝ)) ∧
    (∀ {n : ℕ} (F : NormDNF n) {y : BoolVec n}, evalDNF F y = false →
      ∃ z : BoolVec n, evalDNF F z = false ∧
        (Finset.univ.filter fun i : Fin n => z i = false).card ≤ F.card) ∧
    (∀ {n : ℕ} {q q_maj α : ℝ} {F : NormDNF n},
      0 < q → q ≤ q_maj → q_maj < 1 / 2 → 1 ≤ α →
      (∀ x : BoolVec n, MajOne n q_maj x → evalDNF F x = true) →
      (1 : ℝ) / (n : ℝ) ^ α ≤ dEpsProb n q (fun x => !(evalDNF F x)) →
      6 ≤ Real.log (n : ℝ) → 4 * α ≤ Real.log (n : ℝ) →
      1 ≤ cor14Width n q → 16 * (α + 1) * (Real.log (n : ℝ)) ^ 3 ≤ q ^ 2 * (n : ℝ) →
      q * (n : ℝ) ^ (1 + Real.log (1 - q ^ 2) / (2 * Real.log q)) /
        (Real.exp 9 * (Real.log (n : ℝ)) ^ 6) ≤ (F.card : ℝ))
  -- (13) Strict depth-3 exponent ordering and `[Cook20-E5]` refutation witness.
  depth3_exponents_and_e5 :
    (∀ {eps : ℝ}, 0 < eps → eps < 1 / 2 →
      2 < genDepth3Exp eps ∧ genDepth3Exp eps < monoDepth3Exp eps ∧
      monoDepth3Exp eps < 3 ∧ monoDepth3Exp eps < ajtaiDepth3Exp eps ∧
      (eps < (1 - eps) ^ 2 → ajtaiDepth3Exp eps < 3)) ∧
    (2 < genDepth3Exp (1 / 4) ∧ genDepth3Exp (1 / 4) < monoDepth3Exp (1 / 4) ∧
      monoDepth3Exp (1 / 4) < ajtaiDepth3Exp (1 / 4) ∧ ajtaiDepth3Exp (1 / 4) < 3) ∧
    (let c1 : Clause 4 := fun i => match i with | 0 => some true | 1 => some false | _ => none
     let c12 : Clause 4 := fun i => match i with | 1 => some true | 2 => some true | _ => none
     let c13 : Clause 4 := fun i => match i with | 1 => some true | 3 => some true | _ => none
     let c23 : Clause 4 := fun i => match i with | 2 => some true | 3 => some true | _ => none
     let D2 : NormDNF 4 := {c12, c13, c23}
     D2.card = 3 ∧ evalDNF D2 (fun _ => false) = false ∧
       (restrictDNF (clauseTrueRestr c1) D2).card = 1)
  -- (14) `Theorem 3` (`Π₃`/`Σ₃` monotone lower bound) and `Theorem 4` (general lower bound).
  theorems_3_and_4 :
    (∀ {n : ℕ} {eps : ℝ} (P : Pi3Circuit n), P.IsMonotone →
      0 < eps → eps < 1 / 2 → (2000000 : ℝ) / eps ^ 2 ≤ Real.log (n : ℝ) →
      ComputesPromiseMaj n eps P.eval →
      eps ^ 3 * (n : ℝ) ^ (monoDepth3Exp eps) / (Real.exp 60 * (Real.log (n : ℝ)) ^ 10) ≤
        (P.gateCount : ℝ)) ∧
    (∀ {n : ℕ} {eps : ℝ} (S : Sigma3Circuit n), S.IsMonotone →
      0 < eps → eps < 1 / 2 → (2000000 : ℝ) / eps ^ 2 ≤ Real.log (n : ℝ) →
      ComputesPromiseMaj n eps S.eval →
      eps ^ 3 * (n : ℝ) ^ (monoDepth3Exp eps) / (Real.exp 60 * (Real.log (n : ℝ)) ^ 10) ≤
        (S.gateCount : ℝ)) ∧
    (∀ {n : ℕ} {eps : ℝ} (P : Pi3Circuit n),
      0 < eps → eps < 1 / 2 → (2000000 : ℝ) / eps ^ 2 ≤ Real.log (n : ℝ) →
      ComputesPromiseMaj n eps P.eval →
      eps ^ 3 * (n : ℝ) ^ (genDepth3Exp eps) / (Real.exp 26 * (Real.log (n : ℝ)) ^ 10) ≤
        (P.gateCount : ℝ)) ∧
    (∀ {n : ℕ} {eps : ℝ} (S : Sigma3Circuit n),
      0 < eps → eps < 1 / 2 → (2000000 : ℝ) / eps ^ 2 ≤ Real.log (n : ℝ) →
      ComputesPromiseMaj n eps S.eval →
      eps ^ 3 * (n : ℝ) ^ (genDepth3Exp eps) / (Real.exp 26 * (Real.log (n : ℝ)) ^ 10) ≤
        (S.gateCount : ℝ))
  -- (15) Strict depth-3 vs depth-4 quadratic separation.
  depth3_vs_depth4_separation :
    ∀ {eps C : ℝ}, 0 < eps → eps < 1 / 2 → 0 < C →
      ∃ N₀ : ℕ, ∀ n ≥ N₀,
        (∀ P : Pi3Circuit n, ComputesPromiseMaj n eps P.eval →
          C * (n : ℝ) ^ 2 < (P.gateCount : ℝ)) ∧
        (∀ S : Sigma3Circuit n, ComputesPromiseMaj n eps S.eval →
          C * (n : ℝ) ^ 2 < (S.gateCount : ℝ))
  -- (16) `[Cook20-E6]` refutations and direct elementary repairs.
  e6_algebraic_repairs :
    ¬ ((1 : ℝ) - 1 / (2 : ℝ) ≥ Real.exp (-(4 : ℝ) / (3 * 2))) ∧
    (∀ {k : ℕ}, 2 ≤ k → (1 / 4 : ℝ) ≤ (1 - 1 / (k : ℝ)) ^ k) ∧
    (∀ {n : ℕ}, 12 ≤ n → 3 * (n : ℝ) * Real.exp (-(n : ℝ)) < (2 : ℝ) ^ (-(n : ℤ))) ∧
    ¬ (3 * (11 : ℝ) * Real.exp (-(11 : ℝ)) < (2 : ℝ) ^ (-(11 : ℤ)))
  -- (17) Ajtai `Theorem 20`, `Corollary 21`, expander-walk `Lemma 22`, and depth-4 `Theorem 5`.
  ajtai_and_theorem_5 :
    (∀ {eps : ℝ}, 0 < eps → eps < 1 / 2 →
      ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
        ∃ C : LayeredMono n 3 true,
          ComputesPromiseMaj n eps C.eval ∧
          (C.gateCount : ℝ) ≤ K * (Real.log (1 / eps)) ^ 2 * (n : ℝ) ^ ajtaiUBExp eps) ∧
    (∀ {c : ℝ}, 0 < c →
      ∃ (N₀ : ℕ) (K : ℝ), 3 ≤ N₀ ∧ 0 < K ∧
        ∀ (n : ℕ) (γ : ℝ), N₀ ≤ n → 0 < γ → γ < 1 / 2 →
          γ ≤ c * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) →
          ∃ C : LayeredMono n 3 true,
            ComputesPromiseMaj n γ C.eval ∧ (C.gateCount : ℝ) ≤ K * (n : ℝ) ^ 2) ∧
    (∀ {eps : ℝ}, 0 < eps → eps < 1 / 2 → ∀ (k : ℕ), 1 ≤ k →
      ∃ (N₀ : ℕ) (C_fac D_exp : ℝ), 16 ≤ N₀ ∧ 0 < C_fac ∧ 0 ≤ D_exp ∧
        ∀ n : ℕ, N₀ ≤ n →
          ∃ (M_w : ℕ) (C : LayeredMonoChain n 3 false M_w),
            0 < M_w ∧
            (C.gateCount : ℝ) ≤
              C_fac * (n : ℝ) * (Real.log (n : ℝ)) ^ (D_exp * Real.log (Real.log (n : ℝ))) ∧
            (∀ x : BoolVec n, MajZero n eps x →
              MajZero M_w (1 / (Real.log (n : ℝ)) ^ k) (C.eval x)) ∧
            (∀ x : BoolVec n, MajOne n eps x →
              MajOne M_w (1 / (Real.log (n : ℝ)) ^ k) (C.eval x))) ∧
    (∀ {eps : ℝ}, 0 < eps → eps < 1 / 2 →
      ∃ (N₀ : ℕ) (K : ℝ), 12 ≤ N₀ ∧ 0 < K ∧
        ∀ n : ℕ, N₀ ≤ n →
          ∃ C : LayeredMono n 4 true,
            ComputesPromiseMaj n eps C.eval ∧ (C.gateCount : ℝ) ≤ K * (n : ℝ) ^ 2)
  -- (18) `Lemma 23` divide-and-conquer and non-uniform subquadratic `Theorem 6`.
  lemma23_and_theorem_6 :
    (∀ {α C₀ : ℝ}, 1 < α → 1 ≤ C₀ → ∀ (N_base : ℕ),
      (∀ b : ℕ, N_base ≤ b →
        ∃ C : LayeredMono b 3 true,
          ComputesPromiseMaj b (1 / Real.log (b : ℝ)) C.eval ∧
          (C.gateCount : ℝ) ≤ C₀ * (b : ℝ) ^ α) →
      ∀ k : ℕ, 1 ≤ k →
        ∃ (N₀ : ℕ) (K : ℝ), 16 ≤ N₀ ∧ 0 < K ∧
          ∀ n : ℕ, N₀ ≤ n →
            ∃ C : LayeredMono n (1 + 2 * k) true,
              ComputesPromiseMaj n (1 / (Real.log (n : ℝ)) ^ k) C.eval ∧
              (C.gateCount : ℝ) ≤ K * (n : ℝ) ^ monoRecExp α k) ∧
    (∀ {eps : ℝ}, 0 < eps → eps < 1 / 2 → ∀ (k : ℕ), 1 ≤ k → ∀ (delta : ℝ), 0 < delta →
      ∃ (N₀ : ℕ) (K_q D_q : ℝ), 16 ≤ N₀ ∧ 0 < K_q ∧ 0 ≤ D_q ∧
        ∀ n : ℕ, N₀ ≤ n →
          ∃ C : LayeredMono n (2 + 2 * k) true,
            ComputesPromiseMaj n eps C.eval ∧
            (C.gateCount : ℝ) ≤
              K_q * (n : ℝ) ^ (1 / (1 - (1 / 2 : ℝ) ^ k)) *
                (Real.log (n : ℝ)) ^ (D_q * Real.log (Real.log (n : ℝ))) ∧
            (C.gateCount : ℝ) ≤ (n : ℝ) ^ (1 / (1 - (1 / 2 : ℝ) ^ k) + delta))
  -- (19) `[Cook20-E7]` `d = 5 ln n` refutation and `d = 16 ln n` validity for `n ≥ 150`.
  e7_degree_repairs :
    (let n : ℕ := 10 ^ 30
     (n : ℝ) < Real.exp 70 ∧ 0 < Real.log (n : ℝ) ∧ Real.log (n : ℝ) < 70 ∧
       ¬ (1 / Real.log (n : ℝ) + 2 / Real.sqrt (5 * Real.log (n : ℝ)) <
           1 / Real.sqrt (Real.log (n : ℝ)))) ∧
    (∀ {n : ℕ}, 150 ≤ n → ∀ {d lam : ℝ},
      16 * Real.log (n : ℝ) ≤ d → lam ≤ 2 / Real.sqrt d →
      Real.exp 5 < (n : ℝ) ∧ 4 < Real.log (n : ℝ) ∧
        1 / Real.log (n : ℝ) + lam < 1 / Real.sqrt (Real.log (n : ℝ)))
  -- (20) Parametric `Theorem 24`, parametric `Theorem 7`, and depth-6 `Corollary 8`.
  parametric_expander_bounds :
    (∀ {delta : ℝ}, 0 < delta →
      ∃ N₀ : ℕ, 150 ≤ N₀ ∧
        ∀ (n : ℕ) {V L : Type} [Fintype V] [Fintype L] [Nonempty V] [Nonempty L]
          [DecidableEq V] (G : PNP.AKS87ExpanderWalkHittingCore.LabelledGraph V L) (lam : ℝ),
          N₀ ≤ n → n ≤ Fintype.card V → Fintype.card V < 2 * n →
          16 * Real.log (n : ℝ) ≤ (Fintype.card L : ℝ) →
          (Fintype.card L : ℝ) ≤ 32 * Real.log (n : ℝ) →
          PNP.AKS87ExpanderWalkHittingCore.IsSpectral G lam →
          lam ≤ 2 / Real.sqrt (Fintype.card L : ℝ) →
          (∀ e : L, Function.Bijective (fun v : V => G.nbr v e)) →
          ∃ C : LayeredMono n 3 true,
            ComputesPromiseMaj n (1 / Real.log (n : ℝ)) C.eval ∧
            (C.gateCount : ℝ) ≤ (n : ℝ) ^ (3 + delta)) ∧
    (∀ {eps : ℝ}, 0 < eps → eps < 1 / 2 → ∀ (k : ℕ), 1 ≤ k → ∀ (delta : ℝ), 0 < delta →
      (∀ n : ℕ, 150 ≤ n → ExpanderFamilyGraph n) →
      ∃ N₀ : ℕ, 16 ≤ N₀ ∧
        ∀ n : ℕ, N₀ ≤ n →
          ∃ C : LayeredMono n (2 + 2 * k) true,
            ComputesPromiseMaj n eps C.eval ∧
            (C.gateCount : ℝ) ≤ (n : ℝ) ^ (1 / (1 - (2 / 3 : ℝ) ^ k) + delta)) ∧
    (∀ {eps : ℝ}, 0 < eps → eps < 1 / 2 → ∀ (delta : ℝ), 0 < delta →
      (∀ n : ℕ, 150 ≤ n → ExpanderFamilyGraph n) →
      ∃ N₀ : ℕ, 16 ≤ N₀ ∧
        ∀ n : ℕ, N₀ ≤ n →
          ∃ C : LayeredMono n 6 true,
            ComputesPromiseMaj n eps C.eval ∧
            (C.gateCount : ℝ) ≤ (n : ℝ) ^ ((9 / 5 : ℝ) + delta))
  -- (21) Zero-black-box `cubeExpander` `Theorem 24`, `Theorem 7`, depth-12 subquadratic, and
  -- `BMPolyTimeFn` walk-clause uniformity.
  unconditional_cube_expander_and_uniformity :
    (∀ {delta : ℝ}, 0 < delta →
      ∃ N₀ : ℕ, 150 ≤ N₀ ∧
        ∀ n : ℕ, N₀ ≤ n →
          ∃ C : LayeredMono n 3 true,
            ComputesPromiseMaj n (1 / Real.log (n : ℝ)) C.eval ∧
            (C.gateCount : ℝ) ≤ (n : ℝ) ^ (5 + delta) ∧
            (C.gateCount : ℝ) ≤ (n : ℝ) ^ (7 + delta)) ∧
    (∀ {eps : ℝ}, 0 < eps → eps < 1 / 2 → ∀ (k : ℕ), 1 ≤ k → ∀ (delta : ℝ), 0 < delta →
      ∃ (N₀ : ℕ) (K_q D_q : ℝ), 16 ≤ N₀ ∧ 0 < K_q ∧ 0 ≤ D_q ∧
        ∀ n : ℕ, N₀ ≤ n →
          ∃ C : LayeredMono n (2 + 2 * k) true,
            ComputesPromiseMaj n eps C.eval ∧
            (C.gateCount : ℝ) ≤
              K_q * (n : ℝ) ^ (1 / (1 - (6 / 7 : ℝ) ^ k)) *
                (Real.log (n : ℝ)) ^ (D_q * Real.log (Real.log (n : ℝ))) ∧
            (C.gateCount : ℝ) ≤ (n : ℝ) ^ (1 / (1 - (6 / 7 : ℝ) ^ k) + delta)) ∧
    (∀ {eps : ℝ}, 0 < eps → eps < 1 / 2 → ∀ (delta : ℝ), 0 < delta →
      ((16807 / 9031 : ℝ) < 2) ∧
      ∃ (N₀ : ℕ) (K_q D_q : ℝ), 16 ≤ N₀ ∧ 0 < K_q ∧ 0 ≤ D_q ∧
        ∀ n : ℕ, N₀ ≤ n →
          ∃ C : LayeredMono n 12 true,
            ComputesPromiseMaj n eps C.eval ∧
            (C.gateCount : ℝ) ≤ (n : ℝ) ^ ((16807 / 9031 : ℝ) + delta)) ∧
    (∀ {nbrFn : PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word},
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn nbrFn →
      (∀ z : PNP.HeytingRefutationLattice.Word,
        (nbrFn z).length ≤ (PNP.HeytingRefutationLattice.fstWord z).length) →
      let step : Bool → PNP.HeytingRefutationLattice.Word →
          PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word := fun _ acc _ =>
        let budget := PNP.HeytingRefutationLattice.fstWord acc
        let rest := PNP.HeytingRefutationLattice.sndWord acc
        let curV := PNP.HeytingRefutationLattice.fstWord rest
        let remEs := PNP.HeytingRefutationLattice.fstWord
          (PNP.HeytingRefutationLattice.sndWord rest)
        let clauseW := PNP.HeytingRefutationLattice.sndWord
          (PNP.HeytingRefutationLattice.sndWord rest)
        if budget.isEmpty then acc
        else if remEs.isEmpty then
          PNP.HeytingRefutationLattice.pairWord budget.tail
            (PNP.HeytingRefutationLattice.pairWord curV
              (PNP.HeytingRefutationLattice.pairWord remEs clauseW))
        else
          let lbl := PNP.HeytingRefutationLattice.fstWord remEs
          let rem' := PNP.HeytingRefutationLattice.sndWord remEs
          let nextV := nbrFn (PNP.HeytingRefutationLattice.pairWord curV lbl)
          PNP.HeytingRefutationLattice.pairWord budget.tail
            (PNP.HeytingRefutationLattice.pairWord nextV
              (PNP.HeytingRefutationLattice.pairWord rem'
                (PNP.HeytingRefutationLattice.pairWord curV clauseW)))
      let runWalk : PNP.HeytingRefutationLattice.Word →
          PNP.HeytingRefutationLattice.Word := fun u =>
        let v0 := PNP.HeytingRefutationLattice.fstWord (PNP.HeytingRefutationLattice.fstWord u)
        let esW := PNP.HeytingRefutationLattice.sndWord (PNP.HeytingRefutationLattice.fstWord u)
        let bud := PNP.HeytingRefutationLattice.sndWord u
        (bud.foldl (fun a b => step b a u)
          (PNP.HeytingRefutationLattice.pairWord bud
            (PNP.HeytingRefutationLattice.pairWord v0
              (PNP.HeytingRefutationLattice.pairWord esW []))))
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn runWalk ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun x : PNP.HeytingRefutationLattice.Word =>
        PNP.HeytingRefutationLattice.pairWord x (List.replicate (1 * (x.length + 1) ^ 7 + 1) true)))
  -- (22) Cross-model compiler bridge (`RS17`, `ABO84`, `NearMax B2Circuit`) and `maj3Chain` check.
  cross_model_bridge_and_witness :
    (∀ {n d : ℕ} {topIsAnd : Bool} (C : LayeredMono n d topIsAnd),
      ((layeredMonoToMonoAC0 C).numGates = C.gateCount ∧ (layeredMonoToMonoAC0 C).depth ≤ d ∧
        ∀ x : BoolVec n, (layeredMonoToMonoAC0 C).eval x = C.eval x) ∧
      ((layeredMonoToMonoAC0 C).toAC0Circuit.WellFormed ∧
        PNP.AC0DepthHierarchyHRST17Atlas.isPureAC0 (layeredMonoToMonoAC0 C).toAC0Circuit ∧
        (layeredMonoToMonoAC0 C).toAC0Circuit.gates.length = n + C.gateCount ∧
        (layeredMonoToMonoAC0 C).toAC0Circuit.depth ≤ d ∧
        ∀ x : BoolVec n,
          (layeredMonoToMonoAC0 C).toAC0Circuit.eval
            (PNP.AC0DepthHierarchyHRST17Atlas.wordOfFun x) = C.eval x) ∧
      ((layeredMonoToABO84 C).WellFormed ∧ (layeredMonoToABO84 C).size = C.gateCount ∧
        (layeredMonoToABO84 C).depth ≤ d ∧
        ∀ x : BoolVec n, (layeredMonoToABO84 C).eval x = C.eval x) ∧
      ((layeredMonoToB2Circuit C).WellFormed ∧ (layeredMonoToB2Circuit C).IsU2 ∧
        (layeredMonoToB2Circuit C).size ≤ C.gateCount * max n C.gateCount ∧
        ∀ z : PNP.OracleCircuit.Word,
          (layeredMonoToB2Circuit C).eval z =
            C.eval (fun i => PNP.OracleCircuit.lookup z i.val))) ∧
    (maj3Chain.gateCount = 4 ∧ 16807 < 2 * 9031 ∧
      ∀ x : BoolVec 3, maj3Chain.eval x = PNP.Valiant84.majorityFn 3 x)
  -- (23) Companion `PNP` complexity bridges (`RS17`, `Valiant84`, `ABO84`, `Wrathall76`,
  -- constructive `diagonalHardLang` and single-language `Kannan` separations).
  companion_complexity_bridges :
    (∃ (c_d c_sz : ℝ) (N₀ : Nat), 0 < c_d ∧ 0 < c_sz ∧
      ∀ (n d : Nat) (eps : ℚ), N₀ ≤ n → 2 ≤ d →
        (d : ℝ) ≤ c_d * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) →
        (0 : ℝ) < (eps : ℝ) → (eps : ℝ) ≤ 1 / 2 → (16 : ℝ) ≤ (eps : ℝ) ^ 2 * ((n : ℝ) + 1) →
        ∃ C : PNP.RS17MonotoneApproxMajCircuitCore.MonoAC0Circuit n, C.depth ≤ d ∧
          (C.numGates : ℝ) ≤ Real.exp (c_sz * (n : ℝ) ^ (1 / (2 * ((d - 1 : Nat) : ℝ))) *
            Real.log (1 / (eps : ℝ)) / (eps : ℝ)) ∧
          PNP.RS17ApproxMajFormulaLBTheorem.IsApproxMaj eps C.eval ∧
          PNP.RS17ApproxMajFormulaLBTheorem.IsApproxMajStrict eps C.eval) ∧
    (∀ {n d : Nat}, 2 ≤ d → (d : ℝ) ≤ ((1 : ℝ) / 26) * Real.logb 2 (n : ℝ) →
      ∀ (F : PNP.RS17ProbPolyFormulaCore.RS17Formula n 2), F.depth ≤ d →
      PNP.RS17ApproxMajFormulaLBTheorem.IsApproxMaj ((1 : ℚ) / 4) F.eval →
      Real.exp ((Real.log 2 / 10800) * (d : ℝ) * (n : ℝ) ^ (1 / (2 * ((d - 1 : Nat) : ℝ)))) ≤
        (F.leafSize : ℝ)) ∧
    (∀ {p A k : Nat} [Fact p.Prime], p ≠ 2 → 1 ≤ A →
      ∃ (c : ℝ) (N₀ : Nat), 0 < c ∧
        ∀ (n : Nat), N₀ ≤ n → ∀ (F : PNP.RS17ProbPolyFormulaCore.RS17Formula n p),
          (∀ x : PNP.Smol93HilbertDimensionCore.Cube n,
            F.eval x = PNP.Smol93ExactModAndMajDegreeCore.parityBool n x) →
          F.leafSize ≤ A * (n + 2) ^ k →
          c * Real.log (n : ℝ) ≤ (F.depth : ℝ)) ∧
    (∀ L : PNP.ABO84RandomizedAC0CollapseTheorem.Word → Bool,
      (PNP.ABO84RandomizedAC0CollapseTheorem.InBPPAC0 L ↔
        PNP.ABO84RandomizedAC0CollapseTheorem.InAC0 L) ∧
      (PNP.ABO84RandomizedAC0CollapseTheorem.InRPAC0 L ↔
        PNP.ABO84RandomizedAC0CollapseTheorem.InAC0 L) ∧
      (∀ {γ : ℚ}, 0 < γ → γ ≤ 1 →
        (PNP.ABO84RandomizedAC0CollapseTheorem.InRAC0Gap γ L ↔
          PNP.ABO84RandomizedAC0CollapseTheorem.InAC0 L)) ∧
      (PNP.ABO84RandomizedAC0CollapseTheorem.InMultGapRAC0 L ↔
        PNP.ABO84RandomizedAC0CollapseTheorem.InAC0 L) ∧
      (PNP.ABO84RandomizedAC0CollapseTheorem.InLogGapRAC0 L ↔
        PNP.ABO84RandomizedAC0CollapseTheorem.InAC0 L)) ∧
    ¬ PNP.ABO84RandomizedAC0CollapseTheorem.InAC0
      PNP.ABO84RandomizedAC0CollapseTheorem.majWord ∧
    (∀ {k : ℕ}, 1 ≤ k →
      PNP.Wrathall76AlternatingQuantifierCore.PolyTimeReducible
        (PNP.Wrathall76QBFkCompletenessCore.QBFkLang (k + 1))
        (PNP.Wrathall76QBFkCompletenessCore.QBFkLang k) →
      ∀ j : ℕ, k ≤ j →
        (∀ L : PNP.Wrathall76AlternatingQuantifierCore.Lang,
          PNP.Wrathall76AlternatingQuantifierCore.InQuantSigma j L ↔
          PNP.Wrathall76AlternatingQuantifierCore.InQuantSigma k L) ∧
        (∀ L : PNP.Wrathall76AlternatingQuantifierCore.Lang,
          PNP.Wrathall76AlternatingQuantifierCore.InQuantPi j L ↔
          PNP.Wrathall76AlternatingQuantifierCore.InQuantSigma k L)) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (∀ c k N₀ : Nat,
      let n := PNP.KannanTheorem.constructiveKannanIoWitness c k N₀
      N₀ ≤ n ∧ n ≤ PNP.KannanTheorem.kannanWindowTop c k N₀ ∧
      ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
        (PNP.KannanTheorem.singleKannanLang c k) n (c * (n + 1) ^ k))

/-- Canonical `Type 0` instance of `C20PromiseMajorityAC0SizeDepthMasterAtlas` assembling every
Cook '20 theorem, `[Cook20-E1]`–`[Cook20-E7]` witness/repair, compiler, and constructive bridge. -/
def c20_promise_majority_atlas : C20PromiseMajorityAC0SizeDepthMasterAtlas where
  dual_promise_maj := computesPromiseMaj_dual
  e1_contradictory_witness := e1_contradictory_raw_clause_witness
  e1_duplicate_witness := e1_duplicate_clause_witness
  e2_sign_inversion_witness := e2_published_log_eps_negative
  e3_zero_only_witness := e3_nonmonotone_zero_only_witness
  e3_four_var_witness := e3_nonmonotone_4var_witness
  e4_neg_clause_witness := e4_neg_clause_zero_fix_witness
  chebyshev_maj0_half := dEps_maj0_chebyshev_half
  lemma13_general_and_mono := ⟨lemma13_greedy_elim, lemma13_monotone_zero_only⟩
  cor14_general_and_mono := ⟨cor14_elim_small_clauses, cor14_monotone_elim_small_clauses⟩
  covering_and_width_reduction :=
    ⟨lemma15_monotone_cover, cor16_monotone_cover_exp, cor17_nonmonotone_width_reduction⟩
  dnf_lower_bounds :=
    ⟨lemma18_monotone_dnf_lb, witness_projection_lemma, lemma19_general_dnf_lb⟩
  depth3_exponents_and_e5 :=
    ⟨exponent_strict_chain, exponent_chain_quarter, e5_static_f2_refutation_witness⟩
  theorems_3_and_4 :=
    ⟨theorem_3_monotone_pi3_lb, theorem_3_monotone_sigma3_lb,
     theorem_4_general_pi3_lb, theorem_4_general_sigma3_lb⟩
  depth3_vs_depth4_separation := depth3_strict_superquadratic_vs_quadratic
  e6_algebraic_repairs :=
    ⟨e6_lemma25_exponential_refutation, e6_one_sub_inv_pow_ge_quarter,
     e6_three_mul_exp_neg_lt_two_neg, e6_three_mul_exp_neg_refutation_at_11⟩
  ajtai_and_theorem_5 :=
    ⟨ajtai_theorem_20, ajtai_corollary_21, lemma_22_expander_amplification, cook20_theorem_5⟩
  lemma23_and_theorem_6 := ⟨lemma_23_divide_and_conquer, theorem_6_nonuniform_subquadratic⟩
  e7_degree_repairs := ⟨e7_five_ln_refutation_at_10e30, e7_sixteen_ln_valid_ge_150⟩
  parametric_expander_bounds :=
    ⟨theorem_24_parametric, theorem_7_parametric, corollary_8_depth_6⟩
  unconditional_cube_expander_and_uniformity :=
    ⟨theorem_24_cubeExpander_unconditional, theorem_7_cubeExpander_unconditional,
     corollary_cubeExpander_depth_12_subquadratic, walkTraceClauseGen_in_bmPolyTimeFn⟩
  cross_model_bridge_and_witness :=
    ⟨low_depth_promise_maj_cross_model_bridge, ⟨rfl, by omega, maj3Chain_computes_maj3.2.1⟩⟩
  companion_complexity_bridges :=
    let habo := PNP.ProbabilisticAC0AjtaiBenOr84Atlas.probabilistic_ac0_ajtai_ben_or_84_atlas_synthesis
    let hgb := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
    ⟨PNP.RS17MonotoneApproxMajCircuitCore.rs17_monotone_ac0_approx_maj_ub,
     PNP.RS17ApproxMajFormulaLBTheorem.rs17_approx_maj_ac0xor_formula_exp_lb,
     PNP.RS17ApproxMajFormulaLBTheorem.rs17_parity_ac0modp_formula_depth_lb,
     habo.1.1,
     habo.2.2.1.1,
     PNP.Wrathall76OracleVsQuantifierTheorem.ph_collapse_from_qbfk_reduction,
     hgb.2.1,
     fun c k => (hgb.2.2.2 c k).2⟩

/-- `Prop`-level soundness witness for `C20PromiseMajorityAC0SizeDepthMasterAtlas` (zero Peano
consistency hypotheses). -/
theorem c20_promise_majority_atlas_nonempty :
    Nonempty C20PromiseMajorityAC0SizeDepthMasterAtlas :=
  ⟨c20_promise_majority_atlas⟩

/-! ## Section 3: Peano-Isolated Grand Barrier & Derandomization Companion -/

/-- **Peano-Isolated Grand Barrier & Derandomization Companion (`c20_grand_barrier_companion`):**
Connects the unconditional `Type 0` Cook '20 atlas (`c20_promise_majority_atlas_nonempty`) with:
1. `ProbabilisticAC0AjtaiBenOr84Atlas.abo84_grand_barrier_companion` (`RAC⁰ = AC⁰`,
   `majWord ∉ AC⁰`, relativization, and natural-proofs / Williams escape routes);
2. `UniformAC0DerandAjtaiWigderson85Atlas` uniform `n^{1/m}`-seed `AC⁰` PRG and `BPP-AC⁰`
   derandomization;
3. `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (non-extensional tableau
   compilation vs. relativization and `Peano ⊬ counterexampleWordwiseEqBstar`).

Note: `Entailment.Consistent Peano` is isolated strictly inside this companion theorem and never
enters `c20_promise_majority_atlas`. -/
theorem c20_grand_barrier_companion
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    Nonempty C20PromiseMajorityAC0SizeDepthMasterAtlas ∧
    ((∀ L : PNP.ABO84RandomizedAC0CollapseTheorem.Word → Bool,
        (PNP.ABO84RandomizedAC0CollapseTheorem.InBPPAC0 L ↔
          PNP.ABO84RandomizedAC0CollapseTheorem.InAC0 L) ∧
        (PNP.ABO84RandomizedAC0CollapseTheorem.InRPAC0 L ↔
          PNP.ABO84RandomizedAC0CollapseTheorem.InAC0 L) ∧
        (PNP.ABO84RandomizedAC0CollapseTheorem.InLogGapRAC0 L ↔
          PNP.ABO84RandomizedAC0CollapseTheorem.InAC0 L) ∧
        (PNP.ABO84RandomizedAC0CollapseTheorem.InAC0 L ↔
          PNP.ProbabilisticAC0AjtaiBenOr84Atlas.InPublishedPureAC0 L)) ∧
      ¬ PNP.ABO84RandomizedAC0CollapseTheorem.InAC0
        PNP.ABO84RandomizedAC0CollapseTheorem.majWord ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) ∧
    ((∀ (d c m : Nat), 1 ≤ d → 1 ≤ c → 1 ≤ m →
        ∃ N₀ : Nat, ∀ n ≥ N₀,
          (PNP.AW85IteratedSimplificationCore.aw85SeedLen d c m n) ^ m ≤ n ∧
          ∀ C : PNP.AW85IteratedSimplificationCore.AWAC0 n,
            C.WellFormed → C.depth ≤ d → C.size ≤ n ^ c →
            |PNP.NisanZuckermanExtractorCore.probEvent
                (PNP.AW85IteratedSimplificationCore.aw85PRGDist d c m n) C.eval -
              PNP.NisanZuckermanExtractorCore.probEvent
                (PNP.NisanZuckermanExtractorCore.unifDist (Fin n → Bool)) C.eval| ≤
              1 / (n : ℚ) ^ c) ∧
      (∀ (d c m : Nat), 1 ≤ d → 1 ≤ c → 1 ≤ m →
        ∀ (r : Nat → Nat) (C : ∀ n, PNP.AW85SubexpAC0DerandTheorem.ProbAWAC0 n (r n))
          (L : ∀ n, (Fin n → Bool) → Bool),
          PNP.AW85SubexpAC0DerandTheorem.IsBPPAC0Family d c r C L →
          ∃ N₀ : Nat, ∀ n ≥ N₀,
            let res := PNP.AW85SubexpAC0DerandTheorem.aw85DerandResources
              d c m n (r n) (C n).size
            (∀ x : Fin n → Bool,
              PNP.AW85SubexpAC0DerandTheorem.aw85DerandDecide d c m n (r n) (C n) x = L n x) ∧
            res.seedBits ^ m ≤ n ∧
            res.seedSamples = 2 ^ res.seedBits ∧
            res.totalGateSteps ≤ 2 ^ res.seedBits * n ^ c ∧
            res.registerBits = 2 * res.seedBits + 1)) ∧
    ((FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : PNP.BinaryMachine.Word) (m T : Nat) (w : PNP.BinaryMachine.Word),
          w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T =
            PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : PNP.BinaryMachine.Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T))) :=
  let habo := PNP.ProbabilisticAC0AjtaiBenOr84Atlas.abo84_grand_barrier_companion
  let haw := PNP.UniformAC0DerandAjtaiWigderson85Atlas.uniform_ac0_derand_ajtai_wigderson85_atlas
  let hgb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨c20_promise_majority_atlas_nonempty, habo, haw.1, ⟨hgb.1.1.2.2.2.2.2.2, hgb.1.2⟩⟩

end PNP.C20PromiseMajorityAC0SizeDepthAtlas
