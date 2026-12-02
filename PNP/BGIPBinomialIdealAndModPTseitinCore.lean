/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GrigorievLinearNSAndPCLowerBound
import PNP.ModularCountingPrinciplesCore
import PNP.BIKPPNullstellensatzDesignCore
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Generalized `MOD_m` Tseitin Systems, Binomial Ideals, and Characteristic-`p` Constant-Degree Collapse

This module builds the core algebraic and propositional formalizations for Buss–Grigoriev–
Impagliazzo–Pitassi (*JCSS* **62**(2):267–289, 2001, `doi:10.1006/jcss.2000.1726`), uniformly for
every modulus `m ≥ 2` (and in particular every prime `p ≥ 2`):

1. **Oriented `MOD_m` Tseitin flows (`Section 1`):** Every edge `e` of `G : TseitinGraph` carries
   its canonical orientation `(G.endpoints e).1 → (G.endpoints e).2`, contributing `+y(e)` at `.1`
   and `-y(e)` at `.2` (`edgeSign`, `vertexFlow`). Because every edge cancels across its two
   endpoints (`sum_vertexFlow_eq_zero`), a flow satisfying `vertexFlow m G y v = χ v` at all
   vertices exists on a connected graph (`0 < G.numV`) if and only if
   `totalChargeModM G χ = ∑_v χ v = 0` (`modMTseitin_flow_exists_iff`).
2. **Binomial / `m`-th root-of-unity ideal (`Section 2`):** Over any ring `K` carrying a primitive
   `m`-th root of unity `ω`, `binomTseitinSys K m G χ ω` consists of `Y_e^m - 1` together with
   `(∏_{e ∋ v} Y_e^{(edgeSign m G v e).val}) - ω^{χ(v)}`, accompanied by `ModMBinomialNSRefutation`
   and `ModMBinomialPCProof` with soundness (`modMBinomialNS_sound`, `modMBinomialPC_sound`) and
   exact unsatisfiability equivalence (`binomTseitinSys_unsat_iff`). At `m = 2`, `edgeSign 2`
   recovers the undirected `{±1}` Fourier Tseitin system.
3. **Boolean `k`-CNF encoding (`Section 3`):** `modMTseitinCNF m G χ` encodes `y_e ∈ ZMod m` via
   `m - 1` one-hot indicator bits per edge with pairwise exclusion clauses and vertex-level
   forbidding clauses of width `≤ max 2 (Δ * (m - 1))` and linear CNF size (`modMTseitinCNF_props`).
   It satisfies exact assignment-to-flow equivalence (`modMTseitinCNF_eval_iff`) and exact
   unsatisfiability on connected graphs (`modMTseitinCNF_unsat_iff`).
4. **Degree-preserving `AlgNS`-to-`PC` compilation and constant-degree `ZMod m` collapse
   (`Section 4`):** Proves `algNS_to_pc_deg_le` over arbitrary commutative rings, and constructs
   explicit zero-Boolean-axiom `AlgNSRefutation (ZMod m)` and `PCProof (ZMod m)` refutations of
   `modMTseitinCNF m G χ` of constant degree `≤ max 2 (Δ * (m - 1))` and polynomial size whenever
   `IsUnit (totalChargeModM G χ)` (`modMTseitin_zmodM_algNS_deg_and_size_ub`), specializing
   immediately to every prime `p ≥ 2` and every nonzero total charge (`modPTseitin_charP_collapse`).

## References

- Samuel R. Buss, Dima Grigoriev, Russell Impagliazzo, and Toniann Pitassi (2001), *Linear gaps
  between degrees for the polynomial calculus modulo distinct primes*, J. Comput. Syst. Sci.
  62(2):267–289 (`doi:10.1006/jcss.2000.1726`).
- Dima Grigoriev (1998), *Tseitin's tautologies and lower bounds for Nullstellensatz proofs*,
  FOCS 1998, 648–652.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BGIPBinomialIdealAndModPTseitinCore

open Classical in
attribute [local instance] Classical.propDecidable

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF Clause.eval CNF.eval)
open PNP.BussFregePHP (cnfSize)
open PNP.DAGResolutionWidthSize (TseitinGraph incEdges Walk IsConnected)
open PNP.AlgebraicProofCore (polyDeg polySize litPoly clausePoly PCStep pcEvalStep pcLinesAux
  pcLines PCProof AlgNSRefutation polyDeg_litPoly_le polyDeg_clausePoly_le polySize_litPoly_le
  polySize_clausePoly_le polySize_add_le polySize_mul_le polySize_C_le polySize_neg polyDeg_neg
  polyDeg_X_le algCore_monoVars algCore_monoVars_length algCore_mono_eq_vars_prod
  algCore_pcEmitMulVars algCore_pcEmitMulVars_spec)
open PNP.GrigorievTseitinFourierCosetCore (mem_incEdges_iff)
open PNP.GrigorievLinearNSAndPCLowerBound (gpcEvalStep gpcLinesAux pcLinesAux_eq_gpcLinesAux
  gpcLinesAux_sound)
open PNP.ModularCountingPrinciplesCore (one_sub_sum_eq_clausePoly_add_pairs)
open PNP.BIKPPNullstellensatzDesignCore (rootPow rootPow_zero rootPow_add)
open PNP.ExpanderCosetROperatorCore (zmodUnitVec)

/-! ## Section 1: Oriented `MOD_m` Tseitin Flows and Exact Unsatisfiability -/

section OrientedFlows

/-- Oriented incidence sign of edge `e` at vertex `v` in `ZMod m`: `+1` at `(G.endpoints e).1`,
`-1` at `(G.endpoints e).2`, and `0` otherwise. -/
def edgeSign (m : Nat) (G : TseitinGraph) (v : Fin G.numV) (e : Fin G.numE) : ZMod m :=
  if (G.endpoints e).1 = v then 1 else if (G.endpoints e).2 = v then -1 else 0

/-- Net oriented `ZMod m` flow at vertex `v` induced by an edge assignment `y : Fin G.numE → ZMod m`. -/
def vertexFlow (m : Nat) (G : TseitinGraph) (y : Fin G.numE → ZMod m) (v : Fin G.numV) : ZMod m :=
  ((incEdges G v).map fun e => edgeSign m G v e * y e).sum

/-- Total `ZMod m` charge `∑_v χ(v)` of a charge function `χ : Fin G.numV → ZMod m`. -/
def totalChargeModM {m : Nat} (G : TseitinGraph) (χ : Fin G.numV → ZMod m) : ZMod m :=
  ∑ v : Fin G.numV, χ v

/-- Canonical unit-defect charge in `ZMod m`: `1` at vertex `0` and `0` at all other vertices. -/
def unitChargeModM (m : Nat) (G : TseitinGraph) (hV : 0 < G.numV) : Fin G.numV → ZMod m :=
  fun v => if v = ⟨0, hV⟩ then 1 else 0

/-- `unitChargeModM m G hV` has total charge `1` in `ZMod m`. -/
@[simp] theorem totalChargeModM_unitCharge (m : Nat) (G : TseitinGraph) (hV : 0 < G.numV) :
    totalChargeModM G (unitChargeModM m G hV) = 1 := by
  simp [totalChargeModM, unitChargeModM]

/-- `incEdges G v` has no duplicate edges. -/
theorem incEdges_nodup (G : TseitinGraph) (v : Fin G.numV) : (incEdges G v).Nodup :=
  (List.nodup_finRange G.numE).filter _

/-- At modulus `2`, `edgeSign 2 G v e` is the undirected incidence indicator `[e ∈ incEdges G v]`. -/
theorem edgeSign_two_eq_indicator (G : TseitinGraph) (v : Fin G.numV) (e : Fin G.numE) :
    edgeSign 2 G v e = if e ∈ incEdges G v then 1 else 0 := by
  dsimp only [edgeSign]
  have hneg : (-1 : ZMod 2) = 1 := by decide
  by_cases h1 : (G.endpoints e).1 = v <;> by_cases h2 : (G.endpoints e).2 = v
  · have hm : e ∈ incEdges G v := (mem_incEdges_iff v e).mpr (Or.inl h1)
    simp [h1, hm]
  · have hm : e ∈ incEdges G v := (mem_incEdges_iff v e).mpr (Or.inl h1)
    simp [h1, hm]
  · have hm : e ∈ incEdges G v := (mem_incEdges_iff v e).mpr (Or.inr h2)
    simp [h1, h2, hm, hneg]
  · have hm : e ∉ incEdges G v := by rw [mem_incEdges_iff]; tauto
    simp [h1, h2, hm]

/-- `edgeSign m G v e` vanishes whenever `e ∉ incEdges G v`. -/
theorem edgeSign_eq_zero_of_not_mem (m : Nat) (G : TseitinGraph) {v : Fin G.numV} {e : Fin G.numE}
    (h : e ∉ incEdges G v) : edgeSign m G v e = 0 := by
  rw [mem_incEdges_iff, not_or] at h
  simp [edgeSign, h.1, h.2]

/-- `edgeSign m G v e` splits into `+1` at `.1` and `-1` at `.2`. -/
theorem edgeSign_eq_ite_add (m : Nat) (G : TseitinGraph) (v : Fin G.numV) (e : Fin G.numE) :
    edgeSign m G v e =
      (if v = (G.endpoints e).1 then (1 : ZMod m) else 0) +
        (if v = (G.endpoints e).2 then (-1 : ZMod m) else 0) := by
  have hns := G.no_self_loop e
  dsimp only [edgeSign]
  by_cases h1 : (G.endpoints e).1 = v <;> by_cases h2 : (G.endpoints e).2 = v
  · exact False.elim (hns (h1.trans h2.symm))
  · subst h1; simp [hns]
  · subst h2; simp [h1, Ne.symm hns]
  · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- For every edge `e`, the oriented incidence signs over all vertices sum to `0` in `ZMod m`. -/
theorem sum_edgeSign_eq_zero (m : Nat) (G : TseitinGraph) (e : Fin G.numE) :
    (∑ v : Fin G.numV, edgeSign m G v e) = 0 := by
  simp_rw [edgeSign_eq_ite_add, Finset.sum_add_distrib]
  simp

/-- `vertexFlow m G y v` equals the full edge sum `∑ e, edgeSign m G v e * y e`. -/
theorem vertexFlow_eq_sum (m : Nat) (G : TseitinGraph) (y : Fin G.numE → ZMod m) (v : Fin G.numV) :
    vertexFlow m G y v = ∑ e : Fin G.numE, edgeSign m G v e * y e := by
  dsimp only [vertexFlow]
  rw [← List.sum_toFinset _ (incEdges_nodup G v)]
  refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
  rw [List.mem_toFinset] at he
  rw [edgeSign_eq_zero_of_not_mem m G he, zero_mul]

/-- `vertexFlow m G · v` is additive in the edge flow `y`. -/
theorem vertexFlow_add (m : Nat) (G : TseitinGraph) (y₁ y₂ : Fin G.numE → ZMod m) (v : Fin G.numV) :
    vertexFlow m G (y₁ + y₂) v = vertexFlow m G y₁ v + vertexFlow m G y₂ v := by
  simp only [vertexFlow_eq_sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- `vertexFlow m G 0 v = 0`. -/
@[simp] theorem vertexFlow_zero (m : Nat) (G : TseitinGraph) (v : Fin G.numV) :
    vertexFlow m G 0 v = 0 := by
  simp [vertexFlow_eq_sum]

/-- `vertexFlow m G · v` distributes over finite sums of edge flows. -/
theorem vertexFlow_finset_sum {ι : Type} (m : Nat) (G : TseitinGraph) (s : Finset ι)
    (f : ι → Fin G.numE → ZMod m) (v : Fin G.numV) :
    vertexFlow m G (∑ i ∈ s, f i) v = ∑ i ∈ s, vertexFlow m G (f i) v := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, vertexFlow_add, ih]

/-- **Conservation of `MOD_m` flow:** the sum of `vertexFlow` over all vertices is identically `0`. -/
theorem sum_vertexFlow_eq_zero (m : Nat) (G : TseitinGraph) (y : Fin G.numE → ZMod m) :
    (∑ v : Fin G.numV, vertexFlow m G y v) = 0 := by
  simp_rw [vertexFlow_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [← Finset.sum_mul, sum_edgeSign_eq_zero, zero_mul]

/-- **Unsatisfiability of nonzero-charge `MOD_m` Tseitin:** if `∑_v χ(v) ≠ 0`, no `ZMod m` edge
flow satisfies all vertex equations. -/
theorem modMTseitin_no_flow_of_totalCharge_ne_zero {m : Nat} (G : TseitinGraph)
    (χ : Fin G.numV → ZMod m) (hne : totalChargeModM G χ ≠ 0) :
    ¬ ∃ y : Fin G.numE → ZMod m, ∀ v, vertexFlow m G y v = χ v := by
  rintro ⟨y, hy⟩
  apply hne
  dsimp only [totalChargeModM]
  calc ∑ v : Fin G.numV, χ v = ∑ v : Fin G.numV, vertexFlow m G y v :=
        Finset.sum_congr rfl fun v _ => (hy v).symm
    _ = 0 := sum_vertexFlow_eq_zero m G y

/-- Single-edge flow pushing `c` from `a` to `b` along an edge `e` connecting `a` and `b`. -/
def stepEdgeFlow (m : Nat) (G : TseitinGraph) (e : Fin G.numE) (a : Fin G.numV) (c : ZMod m) :
    Fin G.numE → ZMod m :=
  if (G.endpoints e).1 = a then zmodUnitVec e c else zmodUnitVec e (-c)

/-- Net flow of a single edge step from `a` to `b` is `+c` at `a`, `-c` at `b`, and `0` elsewhere. -/
theorem vertexFlow_stepEdgeFlow (m : Nat) (G : TseitinGraph) (e : Fin G.numE)
    {a b : Fin G.numV} (he : G.endpoints e = (a, b) ∨ G.endpoints e = (b, a)) (c : ZMod m)
    (u : Fin G.numV) :
    vertexFlow m G (stepEdgeFlow m G e a c) u =
      (if u = a then c else 0) - (if u = b then c else 0) := by
  rw [vertexFlow_eq_sum]
  have hns := G.no_self_loop e
  rcases he with he | he
  · have h1 : (G.endpoints e).1 = a := by rw [he]
    have h2 : (G.endpoints e).2 = b := by rw [he]
    have hab : a ≠ b := by rw [← h1, ← h2]; exact hns
    dsimp only [stepEdgeFlow]
    simp only [h1, ↓reduceIte]
    rw [Finset.sum_eq_single e]
    · simp only [zmodUnitVec, ↓reduceIte, edgeSign_eq_ite_add, h1, h2]
      by_cases hua : u = a <;> by_cases hub : u = b
      · exact False.elim (hab (hua.symm.trans hub))
      · subst hua; simp [hab]
      · subst hub; simp [Ne.symm hab]
      · simp [hua, hub]
    · intro e' _ hne; simp [zmodUnitVec, hne]
    · intro hnot; exact absurd (Finset.mem_univ e) hnot
  · have h1 : (G.endpoints e).1 = b := by rw [he]
    have h2 : (G.endpoints e).2 = a := by rw [he]
    have hba : b ≠ a := by rw [← h1, ← h2]; exact hns
    dsimp only [stepEdgeFlow]
    simp only [h1, hba, ↓reduceIte]
    rw [Finset.sum_eq_single e]
    · simp only [zmodUnitVec, ↓reduceIte, edgeSign_eq_ite_add, h1, h2]
      by_cases hua : u = a <;> by_cases hub : u = b
      · exact False.elim (hba (hub.symm.trans hua))
      · subst hua; simp [Ne.symm hba]
      · subst hub; simp [hba]
      · simp [hua, hub]
    · intro e' _ hne; simp [zmodUnitVec, hne]
    · intro hnot; exact absurd (Finset.mem_univ e) hnot

/-- Existence of a flow routing charge `c` from `a` to `b` along any walk in `G`. -/
theorem exists_walk_flow (m : Nat) (G : TseitinGraph) {a b : Fin G.numV} (w : Walk G a b)
    (c : ZMod m) :
    ∃ y : Fin G.numE → ZMod m,
      ∀ u, vertexFlow m G y u = (if u = a then c else 0) - (if u = b then c else 0) := by
  induction w with
  | nil v =>
      exact ⟨0, fun u => by simp⟩
  | @step x mid y e he _ ih =>
      obtain ⟨y', hy'⟩ := ih
      refine ⟨stepEdgeFlow m G e x c + y', fun u => ?_⟩
      rw [vertexFlow_add, vertexFlow_stepEdgeFlow m G e he c u, hy' u]
      ring

/-- **Satisfiability of zero-charge `MOD_m` Tseitin on connected graphs:** if `G` is connected,
`0 < G.numV`, and `∑_v χ(v) = 0`, then there exists a `ZMod m` edge flow realizing `χ`. -/
theorem modMTseitin_exists_flow_of_totalCharge_eq_zero {m : Nat} (G : TseitinGraph)
    (hconn : IsConnected G) (hV : 0 < G.numV) (χ : Fin G.numV → ZMod m)
    (hzero : totalChargeModM G χ = 0) :
    ∃ y : Fin G.numE → ZMod m, ∀ v, vertexFlow m G y v = χ v := by
  let v₀ : Fin G.numV := ⟨0, hV⟩
  have hflow : ∀ v : Fin G.numV, ∃ yv : Fin G.numE → ZMod m,
      ∀ u, vertexFlow m G yv u = (if u = v then χ v else 0) - (if u = v₀ then χ v else 0) :=
    fun v => exists_walk_flow m G (hconn v v₀) (χ v)
  choose yv hyv using hflow
  refine ⟨∑ v : Fin G.numV, yv v, fun u => ?_⟩
  rw [vertexFlow_finset_sum]
  simp_rw [hyv, Finset.sum_sub_distrib]
  have h1 : (∑ v : Fin G.numV, if u = v then χ v else 0) = χ u := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hvu; simp [Ne.symm hvu]
    · intro h; exact absurd (Finset.mem_univ u) h
  have h2 : (∑ v : Fin G.numV, if u = v₀ then χ v else 0) = 0 := by
    by_cases hu : u = v₀
    · simp only [hu, ↓reduceIte]; exact hzero
    · simp [hu]
  rw [h1, h2, sub_zero]

/-- **Exact satisfiability characterization for `MOD_m` Tseitin flows:** on any connected graph with
at least one vertex, a `ZMod m` edge flow matching `χ` exists iff `totalChargeModM G χ = 0`. -/
theorem modMTseitin_flow_exists_iff {m : Nat} (G : TseitinGraph) (hconn : IsConnected G)
    (hV : 0 < G.numV) (χ : Fin G.numV → ZMod m) :
    (∃ y : Fin G.numE → ZMod m, ∀ v, vertexFlow m G y v = χ v) ↔ totalChargeModM G χ = 0 := by
  constructor
  · intro h
    by_contra hne
    exact modMTseitin_no_flow_of_totalCharge_ne_zero G χ hne h
  · exact modMTseitin_exists_flow_of_totalCharge_eq_zero G hconn hV χ

end OrientedFlows

/-! ## Section 2: Binomial Ideal (`m`-th Root-of-Unity) Encoding & Proof Systems -/

section BinomialIdeal

variable (K : Type) [CommRing K]

/-- Edge binomial equation `Y_e^m - 1` enforcing `Y_e` to be an `m`-th root of unity. -/
noncomputable def binomEdgePoly (m : Nat) (G : TseitinGraph) (e : Fin G.numE) :
    MvPolynomial (Fin G.numE) K :=
  MvPolynomial.X e ^ m - 1

/-- Vertex binomial equation `(∏_{e ∋ v} Y_e^{(edgeSign m G v e).val}) - ω^{χ(v)}`. -/
noncomputable def binomVertexPoly (m : Nat) (G : TseitinGraph) (χ : Fin G.numV → ZMod m)
    (ω : K) (v : Fin G.numV) : MvPolynomial (Fin G.numE) K :=
  ((incEdges G v).map fun e => MvPolynomial.X e ^ (edgeSign m G v e).val).prod -
    MvPolynomial.C (rootPow ω (χ v))

/-- Full `MOD_m` binomial Tseitin system: edge equations `Y_e^m - 1` followed by vertex equations. -/
noncomputable def binomTseitinSys (m : Nat) (G : TseitinGraph) (χ : Fin G.numV → ZMod m)
    (ω : K) : List (MvPolynomial (Fin G.numE) K) :=
  (List.finRange G.numE).map (binomEdgePoly K m G) ++
    (List.finRange G.numV).map (binomVertexPoly K m G χ ω)

/-- General root-of-unity domain axioms `Y_i^m - 1` on `n` variables. -/
noncomputable def modMBools (m n : Nat) : Fin n → MvPolynomial (Fin n) K :=
  fun i => MvPolynomial.X i ^ m - 1

/-- A Polynomial Calculus refutation in the `m`-th root-of-unity binomial basis (`Y_i^m - 1`). -/
structure ModMBinomialPCProof {K : Type} [Field K] {n : Nat} (m : Nat)
    (axioms : List (MvPolynomial (Fin n) K)) where
  -- Sequence of `PC` derivation steps.
  steps : List (PCStep K n)
  -- The final derived line is the constant polynomial `1`.
  last_one : (gpcLinesAux (modMBools K m n) axioms [] steps).getLast? = some 1

/-- Degree of a `ModMBinomialPCProof`: maximum total degree across all derived lines. -/
noncomputable def ModMBinomialPCProof.deg {K : Type} [Field K] {n : Nat} {m : Nat}
    {axioms : List (MvPolynomial (Fin n) K)} (π : ModMBinomialPCProof m axioms) : Nat :=
  ((gpcLinesAux (modMBools K m n) axioms [] π.steps).map polyDeg).foldl max 0

/-- Monomial size of a `ModMBinomialPCProof`. -/
noncomputable def ModMBinomialPCProof.size {K : Type} [Field K] {n : Nat} {m : Nat}
    {axioms : List (MvPolynomial (Fin n) K)} (π : ModMBinomialPCProof m axioms) : Nat :=
  ((gpcLinesAux (modMBools K m n) axioms [] π.steps).map polySize).sum + 1

/-- A Nullstellensatz refutation in the `m`-th root-of-unity binomial basis:
`∑_j p_j f_j + ∑_i q_i (Y_i^m - 1) = 1`. -/
structure ModMBinomialNSRefutation {K : Type} [CommRing K] {n : Nat} (m : Nat)
    (axioms : List (MvPolynomial (Fin n) K)) where
  -- Multiplier polynomials for the input axioms.
  axPolys : List (MvPolynomial (Fin n) K)
  -- Length match between `axPolys` and `axioms`.
  axLen : axPolys.length = axioms.length
  -- Multiplier polynomials for the domain axioms `Y_i^m - 1`.
  boolPolys : Fin n → MvPolynomial (Fin n) K
  -- Polynomial identity witnessing `1` in the generated ideal.
  sum_eq_one :
    (∑ j : Fin axioms.length,
      (axPolys[j.val]'(by rw [axLen]; exact j.isLt)) * axioms[j.val]) +
    (∑ i : Fin n, boolPolys i * (MvPolynomial.X i ^ m - 1)) = 1

/-- Degree of a `ModMBinomialNSRefutation`, ignoring identically zero products. -/
noncomputable def ModMBinomialNSRefutation.deg {K : Type} [CommRing K] {n : Nat} {m : Nat}
    {axioms : List (MvPolynomial (Fin n) K)} (π : ModMBinomialNSRefutation m axioms) : Nat :=
  max
    ((Finset.univ : Finset (Fin axioms.length)).sup fun j =>
      let p := π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
      if p = 0 ∨ axioms[j.val] = 0 then 0 else polyDeg p + polyDeg axioms[j.val])
    ((Finset.univ : Finset (Fin n)).sup fun i =>
      if π.boolPolys i = 0 then 0 else polyDeg (π.boolPolys i) + m)

/-- Soundness of `ModMBinomialNSRefutation`: no refutation exists if a common root satisfies
`y_i^m = 1` and zeroes all axioms. -/
theorem modMBinomialNS_sound {K : Type} [CommRing K] [Nontrivial K] {n m : Nat}
    {axioms : List (MvPolynomial (Fin n) K)} (π : ModMBinomialNSRefutation m axioms)
    (y : Fin n → K) (hax : ∀ f ∈ axioms, MvPolynomial.eval y f = 0)
    (hdom : ∀ i, y i ^ m - 1 = 0) : False := by
  have h := congrArg (MvPolynomial.eval y) π.sum_eq_one
  simp only [map_add, map_sum, map_mul, map_sub, map_pow, MvPolynomial.eval_X, map_one] at h
  have h1 : (∑ j : Fin axioms.length,
      MvPolynomial.eval y (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) *
        MvPolynomial.eval y axioms[j.val]) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hax _ (List.getElem_mem j.isLt), mul_zero]
  have h2 : (∑ i : Fin n, MvPolynomial.eval y (π.boolPolys i) * (y i ^ m - 1)) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hdom i, mul_zero]
  rw [h1, h2, zero_add] at h
  exact zero_ne_one h

/-- Soundness of `ModMBinomialPCProof`. -/
theorem modMBinomialPC_sound {K : Type} [Field K] {n m : Nat}
    {axioms : List (MvPolynomial (Fin n) K)} (π : ModMBinomialPCProof m axioms)
    (y : Fin n → K) (hax : ∀ f ∈ axioms, MvPolynomial.eval y f = 0)
    (hdom : ∀ i, y i ^ m - 1 = 0) : False := by
  have hmem : (1 : MvPolynomial (Fin n) K) ∈ gpcLinesAux (modMBools K m n) axioms [] π.steps :=
    List.mem_of_getLast? π.last_one
  have h := gpcLinesAux_sound (modMBools K m n) axioms y hax
    (fun i => by simpa [modMBools] using hdom i) π.steps [] (fun _ h => nomatch h) 1 hmem
  rw [map_one] at h
  exact one_ne_zero h

/-- For a primitive `m`-th root of unity `ω` in an integral domain, `rootPow ω a = rootPow ω b`
holds iff `a = b` in `ZMod m`. -/
theorem rootPow_inj_of_isPrimitiveRoot {K : Type} [CommRing K] [IsDomain K] {m : Nat} [NeZero m]
    {ω : K} (hω : IsPrimitiveRoot ω m) {a b : ZMod m} :
    rootPow ω a = rootPow ω b ↔ a = b := by
  constructor
  · intro heq
    dsimp only [rootPow] at heq
    have ha : a.val < m := ZMod.val_lt a
    have hb : b.val < m := ZMod.val_lt b
    have hval : a.val = b.val := hω.pow_inj ha hb heq
    exact (ZMod.val_injective m) hval
  · rintro rfl; rfl

/-- Product of `rootPow ω` along a list equals `rootPow ω` of the list sum. -/
theorem list_prod_rootPow {K : Type} [CommRing K] {m : Nat} [NeZero m] {ω : K}
    (hω : ω ^ m = 1) (L : List (ZMod m)) :
    (L.map (rootPow ω)).prod = rootPow ω L.sum := by
  induction L with
  | nil => simp [rootPow_zero]
  | cons x xs ih =>
      rw [List.map_cons, List.prod_cons, ih, List.sum_cons, rootPow_add hω]

/-- `rootPow ω (a * b) = (rootPow ω b) ^ a.val` when `ω ^ m = 1`. -/
theorem rootPow_mul_eq_pow {K : Type} [CommRing K] {m : Nat} [NeZero m] {ω : K}
    (hω : ω ^ m = 1) (a b : ZMod m) :
    rootPow ω (a * b) = (rootPow ω b) ^ a.val := by
  have hnat : ∀ k : Nat, rootPow ω ((k : ZMod m) * b) = (rootPow ω b) ^ k := by
    intro k
    induction k with
    | zero => simp [rootPow_zero]
    | succ k ih =>
        rw [Nat.cast_succ, add_mul, one_mul, rootPow_add hω, ih, pow_succ]
  simpa [ZMod.natCast_zmod_val] using hnat a.val

/-- Every `m`-th root of unity in an integral domain with primitive root `ω` has the form
`rootPow ω t` for a unique `t : ZMod m`. -/
theorem exists_zmod_of_pow_eq_one {K : Type} [CommRing K] [IsDomain K] {m : Nat} [NeZero m]
    {ω : K} (hω : IsPrimitiveRoot ω m) {z : K} (hz : z ^ m = 1) :
    ∃ t : ZMod m, z = rootPow ω t := by
  obtain ⟨k, hkm, rfl⟩ := hω.eq_pow_of_pow_eq_one hz
  refine ⟨(k : ZMod m), ?_⟩
  dsimp only [rootPow]
  rw [ZMod.val_natCast_of_lt hkm]

/-- Evaluating `binomVertexPoly` at `e ↦ rootPow ω (y e)` yields
`rootPow ω (vertexFlow m G y v) - rootPow ω (χ v)`. -/
theorem eval_binomVertexPoly_rootPow {K : Type} [CommRing K] {m : Nat} [NeZero m]
    (G : TseitinGraph) (χ : Fin G.numV → ZMod m) {ω : K} (hω : ω ^ m = 1)
    (y : Fin G.numE → ZMod m) (v : Fin G.numV) :
    MvPolynomial.eval (fun e => rootPow ω (y e)) (binomVertexPoly K m G χ ω v) =
      rootPow ω (vertexFlow m G y v) - rootPow ω (χ v) := by
  simp only [binomVertexPoly, map_sub, map_list_prod, List.map_map, MvPolynomial.eval_C]
  congr 1
  dsimp only [vertexFlow]
  rw [← list_prod_rootPow hω, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply, map_pow, MvPolynomial.eval_X, rootPow_mul_eq_pow hω]

/-- **Exact root-to-flow equivalence for `binomTseitinSys`:** over any integral domain with a
primitive `m`-th root of unity `ω`, `binomTseitinSys K m G χ ω` has a common root in `K` iff
`G` admits a `ZMod m` edge flow realizing `χ`. -/
theorem binomTseitinSys_has_root_iff_flow {K : Type} [CommRing K] [IsDomain K] {m : Nat} [NeZero m]
    (G : TseitinGraph) (χ : Fin G.numV → ZMod m) {ω : K} (hω : IsPrimitiveRoot ω m) :
    (∃ z : Fin G.numE → K, ∀ f ∈ binomTseitinSys K m G χ ω, MvPolynomial.eval z f = 0) ↔
      ∃ y : Fin G.numE → ZMod m, ∀ v, vertexFlow m G y v = χ v := by
  constructor
  · rintro ⟨z, hz⟩
    have hpow : ∀ e : Fin G.numE, z e ^ m = 1 := fun e => by
      have hmem : binomEdgePoly K m G e ∈ binomTseitinSys K m G χ ω :=
        List.mem_append_left _ (List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩)
      have hev := hz _ hmem
      simp only [binomEdgePoly, map_sub, map_pow, MvPolynomial.eval_X, map_one] at hev
      exact sub_eq_zero.mp hev
    have hrep : ∀ e : Fin G.numE, ∃ t : ZMod m, z e = rootPow ω t :=
      fun e => exists_zmod_of_pow_eq_one hω (hpow e)
    choose y hy using hrep
    refine ⟨y, fun v => ?_⟩
    have hmem : binomVertexPoly K m G χ ω v ∈ binomTseitinSys K m G χ ω :=
      List.mem_append_right _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)
    have hev := hz _ hmem
    have hz_eq : z = fun e => rootPow ω (y e) := funext hy
    rw [hz_eq, eval_binomVertexPoly_rootPow G χ hω.pow_eq_one y v] at hev
    exact (rootPow_inj_of_isPrimitiveRoot hω).mp (sub_eq_zero.mp hev)
  · rintro ⟨y, hy⟩
    refine ⟨fun e => rootPow ω (y e), fun f hf => ?_⟩
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hf
      simp only [binomEdgePoly, map_sub, map_pow, MvPolynomial.eval_X, map_one, rootPow]
      rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow, sub_self]
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
      rw [eval_binomVertexPoly_rootPow G χ hω.pow_eq_one y v, hy v, sub_self]

/-- **Exact unsatisfiability of `binomTseitinSys`:** on any connected graph (`0 < G.numV`), the
`MOD_m` binomial Tseitin system has no common root in `K` iff `totalChargeModM G χ ≠ 0`. -/
theorem binomTseitinSys_unsat_iff {K : Type} [CommRing K] [IsDomain K] {m : Nat} [NeZero m]
    (G : TseitinGraph) (hconn : IsConnected G) (hV : 0 < G.numV)
    (χ : Fin G.numV → ZMod m) {ω : K} (hω : IsPrimitiveRoot ω m) :
    (∀ z : Fin G.numE → K, ¬ ∀ f ∈ binomTseitinSys K m G χ ω, MvPolynomial.eval z f = 0) ↔
      totalChargeModM G χ ≠ 0 := by
  have h1 := binomTseitinSys_has_root_iff_flow G χ hω
  have h2 := modMTseitin_flow_exists_iff G hconn hV χ
  constructor
  · intro hno hzero
    obtain ⟨z, hz⟩ := h1.mpr (h2.mpr hzero)
    exact hno z hz
  · intro hne z hz
    exact hne (h2.mp (h1.mp ⟨z, hz⟩))

/-- Direct unsatisfiability of `binomTseitinSys` whenever `totalChargeModM G χ ≠ 0` (even without
assuming connectivity). -/
theorem binomTseitinSys_unsat_of_totalCharge_ne_zero {K : Type} [CommRing K] [IsDomain K]
    {m : Nat} [NeZero m] (G : TseitinGraph) (χ : Fin G.numV → ZMod m) {ω : K}
    (hω : IsPrimitiveRoot ω m) (hne : totalChargeModM G χ ≠ 0) :
    ∀ z : Fin G.numE → K, ¬ ∀ f ∈ binomTseitinSys K m G χ ω, MvPolynomial.eval z f = 0 := by
  intro z hz
  exact modMTseitin_no_flow_of_totalCharge_ne_zero G χ hne
    ((binomTseitinSys_has_root_iff_flow G χ hω).mp ⟨z, hz⟩)

end BinomialIdeal

/-! ## Section 3: Boolean `k`-CNF Encoding of `MOD_m` Tseitin -/

section BooleanCNF

/-- Boolean variable index `(e, k) ↦ e * (m - 1) + k` in `Fin ((m - 1) * G.numE)` representing the
indicator `[y_e = k + 1]` in `ZMod m`. -/
def modMEdgeVar (m : Nat) (G : TseitinGraph) (e : Fin G.numE) (k : Fin (m - 1)) :
    Fin ((m - 1) * G.numE) :=
  ⟨e.val * (m - 1) + k.val, by
    have he : e.val + 1 ≤ G.numE := e.isLt
    have hmul : (e.val + 1) * (m - 1) ≤ G.numE * (m - 1) := Nat.mul_le_mul_right (m - 1) he
    have hcomm : G.numE * (m - 1) = (m - 1) * G.numE := Nat.mul_comm _ _
    have hadd : (e.val + 1) * (m - 1) = e.val * (m - 1) + (m - 1) := by ring
    have hk := k.isLt
    omega⟩

/-- Edge projection `w ↦ w / (m - 1)` inverse to `modMEdgeVar`. -/
def modMEdgeOf (m : Nat) (G : TseitinGraph) (hm : 2 ≤ m) (w : Fin ((m - 1) * G.numE)) :
    Fin G.numE :=
  ⟨w.val / (m - 1), by
    have h1 : 0 < m - 1 := by omega
    have hw : w.val < G.numE * (m - 1) := by nlinarith [w.isLt]
    exact (Nat.div_lt_iff_lt_mul h1).mpr hw⟩

/-- Residue projection `w ↦ (w % (m - 1) + 1 : ZMod m)` inverse to `modMEdgeVar`. -/
def modMValOf (m : Nat) (G : TseitinGraph) (w : Fin ((m - 1) * G.numE)) : ZMod m :=
  ((w.val % (m - 1) + 1 : Nat) : ZMod m)

/-- `modMEdgeOf` recovers the edge index `e` from `modMEdgeVar m G e k`. -/
theorem modMEdgeOf_modMEdgeVar (m : Nat) (G : TseitinGraph) (hm : 2 ≤ m)
    (e : Fin G.numE) (k : Fin (m - 1)) :
    modMEdgeOf m G hm (modMEdgeVar m G e k) = e := by
  apply Fin.ext
  dsimp only [modMEdgeOf, modMEdgeVar]
  have h1 : 0 < m - 1 := by omega
  rw [Nat.mul_comm e.val (m - 1), Nat.mul_add_div h1, Nat.div_eq_of_lt k.isLt, Nat.add_zero]

/-- `modMValOf` recovers the residue `k + 1` in `ZMod m` from `modMEdgeVar m G e k`. -/
theorem modMValOf_modMEdgeVar (m : Nat) (G : TseitinGraph) (e : Fin G.numE) (k : Fin (m - 1)) :
    modMValOf m G (modMEdgeVar m G e k) = ((k.val + 1 : Nat) : ZMod m) := by
  dsimp only [modMValOf, modMEdgeVar]
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k.isLt]

/-- Pairwise exclusion clauses for edge `e`: `[¬x_{e, k₁}, ¬x_{e, k₂}]` for `k₁ < k₂`. -/
def modMEdgeExclClauses (m : Nat) (G : TseitinGraph) (e : Fin G.numE) :
    CNF ((m - 1) * G.numE) :=
  (List.finRange (m - 1)).flatMap fun k₁ =>
    (List.finRange (m - 1)).filterMap fun k₂ =>
      if k₁.val < k₂.val then some [⟨modMEdgeVar m G e k₁, false⟩, ⟨modMEdgeVar m G e k₂, false⟩]
      else none

/-- Literal list forbidding `y_e = t` in `ZMod m` (`t = 0`: all positive `x_{e, k}`;
`t ≠ 0`: `[¬x_{e, t.val - 1}]`). -/
def forbidModMStateLits (m : Nat) [NeZero m] (G : TseitinGraph) (e : Fin G.numE) (t : ZMod m) :
    Clause ((m - 1) * G.numE) :=
  if ht : t = 0 then
    (List.finRange (m - 1)).map fun k => ⟨modMEdgeVar m G e k, true⟩
  else
    have ht_pos : 0 < t.val := Nat.pos_of_ne_zero (fun h0 => ht ((ZMod.val_eq_zero t).mp h0))
    have ht_lt : t.val < m := ZMod.val_lt t
    [⟨modMEdgeVar m G e ⟨t.val - 1, by omega⟩, false⟩]

/-- Clause forbidding local edge-value tuple `τ` along edge list `es`. -/
def forbidModMTupleClause (m : Nat) [NeZero m] (G : TseitinGraph) :
    List (Fin G.numE) → List (ZMod m) → Clause ((m - 1) * G.numE)
  | [], _ => []
  | _, [] => []
  | e :: es, t :: ts => forbidModMStateLits m G e t ++ forbidModMTupleClause m G es ts

/-- Computable list of all length-`k` tuples over `ZMod m`. -/
def allZModMTuples (m : Nat) : Nat → List (List (ZMod m))
  | 0 => [[]]
  | k + 1 =>
      (List.finRange m).flatMap fun a =>
        (allZModMTuples m k).map fun ts => ((a.val : ZMod m) :: ts)

/-- Oriented weighted sum `∑ edgeSign(v, e_i) * τ_i` along edge list `es` and tuple `τ`. -/
def orientedTupleSum (m : Nat) (G : TseitinGraph) (v : Fin G.numV) :
    List (Fin G.numE) → List (ZMod m) → ZMod m
  | [], _ => 0
  | _, [] => 0
  | e :: es, t :: ts => edgeSign m G v e * t + orientedTupleSum m G v es ts

/-- All forbidding clauses at vertex `v` enforcing `vertexFlow m G y v = χ v`. -/
def modMVertexClauses (m : Nat) [NeZero m] (G : TseitinGraph) (v : Fin G.numV) (rhs : ZMod m) :
    CNF ((m - 1) * G.numE) :=
  ((allZModMTuples m (incEdges G v).length).filter fun τ =>
      decide (orientedTupleSum m G v (incEdges G v) τ ≠ rhs)).map
    (forbidModMTupleClause m G (incEdges G v))

/-- Complete Boolean `k`-CNF encoding `modMTseitinCNF m G χ` of the `MOD_m` Tseitin system on
`G : TseitinGraph` with vertex charges `χ : Fin G.numV → ZMod m`. -/
def modMTseitinCNF (m : Nat) [NeZero m] (G : TseitinGraph) (χ : Fin G.numV → ZMod m) :
    CNF ((m - 1) * G.numE) :=
  ((List.finRange G.numE).flatMap (modMEdgeExclClauses m G)) ++
    ((List.finRange G.numV).flatMap fun v => modMVertexClauses m G v (χ v))

/-- Length of `allZModMTuples m k` is `m ^ k`. -/
theorem allZModMTuples_length (m : Nat) : ∀ k : Nat, (allZModMTuples m k).length = m ^ k
  | 0 => rfl
  | k + 1 => by
      dsimp only [allZModMTuples]
      rw [List.length_flatMap]
      have hmap : ((List.finRange m).map fun a =>
            ((allZModMTuples m k).map fun ts => ((a.val : ZMod m) :: ts)).length) =
          (List.finRange m).map (fun _ => m ^ k) :=
        List.map_congr_left fun _ _ => by rw [List.length_map, allZModMTuples_length m k]
      rw [hmap]
      have hsum : ∀ xs : List (Fin m), (xs.map fun _ => m ^ k).sum = xs.length * m ^ k := by
        intro xs; induction xs with
        | nil => simp
        | cons _ _ ih => simp [ih, Nat.succ_mul, Nat.add_comm]
      rw [hsum, List.length_finRange, Nat.pow_succ, Nat.mul_comm]

/-- Membership characterization for `allZModMTuples m k`: `τ ∈ allZModMTuples m k ↔ τ.length = k`. -/
theorem mem_allZModMTuples_iff (m : Nat) [NeZero m] :
    ∀ (k : Nat) (τ : List (ZMod m)), τ ∈ allZModMTuples m k ↔ τ.length = k
  | 0, τ => by
      cases τ <;> simp [allZModMTuples]
  | k + 1, τ => by
      cases τ with
      | nil => simp [allZModMTuples]
      | cons t ts =>
          simp only [allZModMTuples, List.mem_flatMap, List.mem_finRange, true_and,
            List.mem_map, List.cons.injEq, List.length_cons, Nat.add_right_cancel_iff]
          constructor
          · rintro ⟨_, ts', hts', _, rfl⟩
            exact (mem_allZModMTuples_iff m k ts').mp hts'
          · intro hlen
            refine ⟨⟨t.val, ZMod.val_lt t⟩, ts, (mem_allZModMTuples_iff m k ts).mpr hlen,
              ZMod.natCast_zmod_val t, rfl⟩

/-- Length of `forbidModMStateLits m G e t` is at most `m - 1` whenever `2 ≤ m`. -/
theorem forbidModMStateLits_length_le {m : Nat} [NeZero m] (hm : 2 ≤ m) (G : TseitinGraph)
    (e : Fin G.numE) (t : ZMod m) :
    (forbidModMStateLits m G e t).length ≤ m - 1 := by
  dsimp only [forbidModMStateLits]
  split_ifs
  · simp
  · simp; omega

/-- Length of `forbidModMTupleClause m G es τ` is at most `es.length * (m - 1)`. -/
theorem forbidModMTupleClause_length_le {m : Nat} [NeZero m] (hm : 2 ≤ m) (G : TseitinGraph) :
    ∀ (es : List (Fin G.numE)) (τ : List (ZMod m)),
      (forbidModMTupleClause m G es τ).length ≤ es.length * (m - 1)
  | [], _ => by simp [forbidModMTupleClause]
  | _ :: _, [] => by simp [forbidModMTupleClause]
  | e :: es, t :: ts => by
      dsimp only [forbidModMTupleClause]
      rw [List.length_append, List.length_cons, Nat.succ_mul]
      have h1 := forbidModMStateLits_length_le hm G e t
      have h2 := forbidModMTupleClause_length_le hm G es ts
      omega

/-- **Clause width and size bounds for `modMTseitinCNF` (`modMTseitinCNF_props`):** on a graph `G`
of maximum degree `≤ Δ`, every clause of `modMTseitinCNF m G χ` has width
`≤ max 2 (Δ * (m - 1))`, and its CNF size is linearly bounded in `G.numV + G.numE`. -/
theorem modMTseitinCNF_props {m : Nat} [NeZero m] (hm : 2 ≤ m) (G : TseitinGraph)
    (χ : Fin G.numV → ZMod m) (Δ : Nat) (hΔ : ∀ v, (incEdges G v).length ≤ Δ) :
    (∀ c ∈ modMTseitinCNF m G χ, c.length ≤ max 2 (Δ * (m - 1))) ∧
    cnfSize (modMTseitinCNF m G χ) ≤
      (G.numE * (m - 1) ^ 2 + G.numV * m ^ Δ) * (max 2 (Δ * (m - 1)) + 1) := by
  have hwidth : ∀ c ∈ modMTseitinCNF m G χ, c.length ≤ max 2 (Δ * (m - 1)) := by
    intro c hc
    dsimp only [modMTseitinCNF] at hc
    rcases List.mem_append.mp hc with hex | hvtx
    · obtain ⟨e, _, he⟩ := List.mem_flatMap.mp hex
      dsimp only [modMEdgeExclClauses] at he
      obtain ⟨k₁, _, hk1⟩ := List.mem_flatMap.mp he
      obtain ⟨k₂, _, hk2⟩ := List.mem_filterMap.mp hk1
      by_cases hlt : k₁.val < k₂.val
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hk2
        subst hk2; exact le_max_left _ _
      · simp [hlt] at hk2
    · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hvtx
      dsimp only [modMVertexClauses] at hv
      obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hv
      exact le_trans (forbidModMTupleClause_length_le hm G (incEdges G v) τ)
        (le_trans (Nat.mul_le_mul_right _ (hΔ v)) (le_max_right _ _))
  refine ⟨hwidth, ?_⟩
  have hlen : (modMTseitinCNF m G χ).length ≤ G.numE * (m - 1) ^ 2 + G.numV * m ^ Δ := by
    dsimp only [modMTseitinCNF]
    rw [List.length_append, List.length_flatMap, List.length_flatMap]
    have h1 : ((List.finRange G.numE).map fun e => (modMEdgeExclClauses m G e).length).sum ≤
        G.numE * (m - 1) ^ 2 := by
      have hper : ∀ e : Fin G.numE, (modMEdgeExclClauses m G e).length ≤ (m - 1) ^ 2 := fun e => by
        dsimp only [modMEdgeExclClauses]; rw [List.length_flatMap]
        have hm' : ∀ x ∈ (List.finRange (m - 1)).map (fun k₁ =>
            ((List.finRange (m - 1)).filterMap fun k₂ =>
              if k₁.val < k₂.val then
                some ([⟨modMEdgeVar m G e k₁, false⟩, ⟨modMEdgeVar m G e k₂, false⟩] : Clause _)
              else none).length), x ≤ m - 1 := by
          intro x hx; obtain ⟨k₁, _, rfl⟩ := List.mem_map.mp hx
          exact le_trans (List.length_filterMap_le _ _) (le_of_eq List.length_finRange)
        have hs := List.sum_le_length_nsmul _ (m - 1) hm'
        rw [List.length_map, List.length_finRange, smul_eq_mul, ← Nat.pow_two] at hs
        exact hs
      have hs := List.sum_le_length_nsmul
        ((List.finRange G.numE).map fun e => (modMEdgeExclClauses m G e).length) ((m - 1) ^ 2)
        (fun x hx => by obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx; exact hper e)
      rw [List.length_map, List.length_finRange, smul_eq_mul] at hs
      exact hs
    have h2 : ((List.finRange G.numV).map fun v => (modMVertexClauses m G v (χ v)).length).sum ≤
        G.numV * m ^ Δ := by
      have hper : ∀ v : Fin G.numV, (modMVertexClauses m G v (χ v)).length ≤ m ^ Δ := fun v => by
        dsimp only [modMVertexClauses]; rw [List.length_map]
        refine le_trans (List.length_filter_le _ _) ?_
        rw [allZModMTuples_length]
        exact Nat.pow_le_pow_right (by omega) (hΔ v)
      have hs := List.sum_le_length_nsmul
        ((List.finRange G.numV).map fun v => (modMVertexClauses m G v (χ v)).length) (m ^ Δ)
        (fun x hx => by obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx; exact hper v)
      rw [List.length_map, List.length_finRange, smul_eq_mul] at hs
      exact hs
    exact Nat.add_le_add h1 h2
  have haux : ∀ (cnf : CNF ((m - 1) * G.numE)) (W : Nat), (∀ c ∈ cnf, c.length ≤ W) →
      cnfSize cnf ≤ cnf.length * (W + 1) := by
    intro cnf W hW; induction cnf with
    | nil => simp [cnfSize]
    | cons c cs ih =>
        dsimp only [cnfSize] at ih ⊢
        rw [List.length_cons, Nat.succ_mul]
        have hc := hW c List.mem_cons_self
        have hcs := ih (fun c' hc' => hW c' (List.mem_cons_of_mem _ hc'))
        omega
  exact le_trans (haux _ _ hwidth) (Nat.mul_le_mul_right _ hlen)

/-- Decode a Boolean assignment `a` into a `ZMod m` edge flow by summing `(k + 1) * a(e, k)`. -/
def decodeEdgeFlow (m : Nat) (G : TseitinGraph) (a : Assignment ((m - 1) * G.numE))
    (e : Fin G.numE) : ZMod m :=
  ∑ k : Fin (m - 1), if a (modMEdgeVar m G e k) then ((k.val + 1 : Nat) : ZMod m) else 0

/-- Encode a `ZMod m` edge flow `y` as a one-hot Boolean assignment on `(m - 1) * G.numE` bits. -/
def encodeEdgeFlow (m : Nat) (G : TseitinGraph) (hm : 2 ≤ m) (y : Fin G.numE → ZMod m) :
    Assignment ((m - 1) * G.numE) :=
  fun w => decide (y (modMEdgeOf m G hm w) = modMValOf m G w)

private theorem clause_eval_append {n : Nat} (a : Assignment n) (c₁ c₂ : Clause n) :
    Clause.eval (c₁ ++ c₂) a = (Clause.eval c₁ a || Clause.eval c₂ a) := by
  simp [Clause.eval, List.any_append]

private theorem cnf_eval_append {n : Nat} (a : Assignment n) (f₁ f₂ : CNF n) :
    CNF.eval (f₁ ++ f₂) a = (CNF.eval f₁ a && CNF.eval f₂ a) := by
  simp [CNF.eval, List.all_append]

private theorem excl_clauses_eval_iff {m : Nat} (G : TseitinGraph)
    (a : Assignment ((m - 1) * G.numE)) (e : Fin G.numE) :
    CNF.eval (modMEdgeExclClauses m G e) a = true ↔
      ∀ k₁ k₂ : Fin (m - 1), a (modMEdgeVar m G e k₁) = true →
        a (modMEdgeVar m G e k₂) = true → k₁ = k₂ := by
  simp only [CNF.eval, List.all_eq_true, modMEdgeExclClauses, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_filterMap]
  constructor
  · intro h k₁ k₂ h1 h2
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt | hgt
    · have hc := h [⟨modMEdgeVar m G e k₁, false⟩, ⟨modMEdgeVar m G e k₂, false⟩]
        ⟨k₁, k₂, by simp [hlt]⟩
      simp [Clause.eval, Lit.eval, h1, h2] at hc
    · have hc := h [⟨modMEdgeVar m G e k₂, false⟩, ⟨modMEdgeVar m G e k₁, false⟩]
        ⟨k₂, k₁, by simp [hgt]⟩
      simp [Clause.eval, Lit.eval, h1, h2] at hc
  · intro h c ⟨k₁, k₂, hk⟩
    by_cases hlt : k₁.val < k₂.val
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hk
      subst hk
      simp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
        beq_iff_eq]
      by_cases h1 : a (modMEdgeVar m G e k₁) = true
      · right
        by_contra h2
        have h2t : a (modMEdgeVar m G e k₂) = true := by
          cases hval : a (modMEdgeVar m G e k₂)
          · exact False.elim (h2 (by simp [hval]))
          · rfl
        have heq := h k₁ k₂ h1 h2t
        exact absurd (congrArg Fin.val heq) (Nat.ne_of_lt hlt)
      · left; cases hval : a (modMEdgeVar m G e k₁) <;> simp_all
    · simp [hlt] at hk

private theorem forbidStateLits_eval_false_iff {m : Nat} [NeZero m] (G : TseitinGraph)
    (a : Assignment ((m - 1) * G.numE)) (e : Fin G.numE)
    (huniq : ∀ k₁ k₂ : Fin (m - 1), a (modMEdgeVar m G e k₁) = true →
      a (modMEdgeVar m G e k₂) = true → k₁ = k₂) (t : ZMod m) :
    Clause.eval (forbidModMStateLits m G e t) a = false ↔ decodeEdgeFlow m G a e = t := by
  dsimp only [forbidModMStateLits]
  split_ifs with ht
  · subst ht
    simp only [Clause.eval, Lit.eval, List.any_eq_false, List.mem_map, List.mem_finRange, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, beq_iff_eq, Bool.not_eq_true]
    constructor
    · intro hall
      dsimp only [decodeEdgeFlow]
      exact Finset.sum_eq_zero fun k _ => by simp [hall k]
    · intro hdec k
      by_contra hne
      have hkt : a (modMEdgeVar m G e k) = true := by
        cases hval : a (modMEdgeVar m G e k)
        · exact False.elim (hne hval)
        · rfl
      have hsum : decodeEdgeFlow m G a e = ((k.val + 1 : Nat) : ZMod m) := by
        dsimp only [decodeEdgeFlow]
        rw [Finset.sum_eq_single k]
        · simp [hkt]
        · intro k' _ hne'
          have hfk' : a (modMEdgeVar m G e k') = false := by
            cases hval : a (modMEdgeVar m G e k')
            · rfl
            · exact False.elim (hne' (huniq k' k hval hkt))
          simp [hfk']
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hsum] at hdec
      have hdvd := (ZMod.natCast_eq_zero_iff (k.val + 1) m).mp hdec
      have hle := Nat.le_of_dvd (Nat.succ_pos _) hdvd
      have hklt := k.isLt
      omega
  · have ht_pos : 0 < t.val := Nat.pos_of_ne_zero (fun h0 => ht ((ZMod.val_eq_zero t).mp h0))
    have ht_lt : t.val < m := ZMod.val_lt t
    let k₀ : Fin (m - 1) := ⟨t.val - 1, by omega⟩
    have hk₀_cast : ((k₀.val + 1 : Nat) : ZMod m) = t := by
      dsimp only [k₀]
      have : t.val - 1 + 1 = t.val := by omega
      rw [this, ZMod.natCast_zmod_val]
    have hk₀_eval : Clause.eval [⟨modMEdgeVar m G e k₀, false⟩] a = false ↔
        a (modMEdgeVar m G e k₀) = true := by
      cases hval : a (modMEdgeVar m G e k₀) <;> simp [Clause.eval, Lit.eval, hval]
    change Clause.eval [⟨modMEdgeVar m G e k₀, false⟩] a = false ↔ _
    rw [hk₀_eval]
    constructor
    · intro hk₀t
      dsimp only [decodeEdgeFlow]
      rw [Finset.sum_eq_single k₀]
      · simp [hk₀t, hk₀_cast]
      · intro k' _ hne'
        have hfk' : a (modMEdgeVar m G e k') = false := by
          cases hval : a (modMEdgeVar m G e k')
          · rfl
          · exact False.elim (hne' (huniq k' k₀ hval hk₀t))
        simp [hfk']
      · intro h; exact absurd (Finset.mem_univ k₀) h
    · intro hdec
      by_contra hnot
      have hk₀f : a (modMEdgeVar m G e k₀) = false := by
        cases hval : a (modMEdgeVar m G e k₀)
        · rfl
        · exact False.elim (hnot hval)
      by_cases hex : ∃ k : Fin (m - 1), a (modMEdgeVar m G e k) = true
      · obtain ⟨k, hkt⟩ := hex
        have hsum : decodeEdgeFlow m G a e = ((k.val + 1 : Nat) : ZMod m) := by
          dsimp only [decodeEdgeFlow]
          rw [Finset.sum_eq_single k]
          · simp [hkt]
          · intro k' _ hne'
            have hfk' : a (modMEdgeVar m G e k') = false := by
              cases hval : a (modMEdgeVar m G e k')
              · rfl
              · exact False.elim (hne' (huniq k' k hval hkt))
            simp [hfk']
          · intro h; exact absurd (Finset.mem_univ k) h
        rw [hsum] at hdec
        have hval_eq : k.val + 1 = t.val := by
          have := congrArg ZMod.val hdec
          rwa [ZMod.val_natCast_of_lt (by omega)] at this
        have hkk₀ : k = k₀ := Fin.ext (by dsimp only [k₀]; omega)
        rw [hkk₀, hk₀f] at hkt
        exact Bool.false_ne_true hkt
      · have hex' : ∀ k : Fin (m - 1), a (modMEdgeVar m G e k) ≠ true :=
          fun k hk => hex ⟨k, hk⟩
        have hsum : decodeEdgeFlow m G a e = 0 := by
          dsimp only [decodeEdgeFlow]
          refine Finset.sum_eq_zero fun k _ => ?_
          have hfk : a (modMEdgeVar m G e k) = false := by
            cases hval : a (modMEdgeVar m G e k)
            · rfl
            · exact False.elim (hex' k hval)
          simp [hfk]
        rw [hsum] at hdec
        exact ht hdec.symm

private theorem forbidTupleClause_eval_false_iff {m : Nat} [NeZero m] (G : TseitinGraph)
    (a : Assignment ((m - 1) * G.numE))
    (huniq : ∀ e k₁ k₂, a (modMEdgeVar m G e k₁) = true →
      a (modMEdgeVar m G e k₂) = true → k₁ = k₂) :
    ∀ (es : List (Fin G.numE)) (τ : List (ZMod m)), τ.length = es.length →
      (Clause.eval (forbidModMTupleClause m G es τ) a = false ↔
        τ = es.map (decodeEdgeFlow m G a))
  | [], [], _ => by simp [forbidModMTupleClause, Clause.eval]
  | e :: es, t :: ts, hlen => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      dsimp only [forbidModMTupleClause]
      rw [clause_eval_append, Bool.or_eq_false_iff, forbidStateLits_eval_false_iff G a e (huniq e) t,
        forbidTupleClause_eval_false_iff G a huniq es ts hlen]
      simp [eq_comm]

private theorem orientedTupleSum_map {m : Nat} (G : TseitinGraph) (v : Fin G.numV)
    (y : Fin G.numE → ZMod m) :
    ∀ es : List (Fin G.numE),
      orientedTupleSum m G v es (es.map y) = (es.map fun e => edgeSign m G v e * y e).sum
  | [] => rfl
  | e :: es => by
      simp only [List.map_cons, orientedTupleSum, List.sum_cons, orientedTupleSum_map G v y es]

/-- **Exact assignment-to-flow equivalence for `modMTseitinCNF` (`modMTseitinCNF_eval_iff`):**
a Boolean assignment `a` satisfies `modMTseitinCNF m G χ` iff each edge has at most one active
indicator bit and the decoded `ZMod m` flow satisfies `vertexFlow m G (decodeEdgeFlow m G a) v = χ v`
at every vertex `v`. -/
theorem modMTseitinCNF_eval_iff {m : Nat} [NeZero m] (G : TseitinGraph)
    (χ : Fin G.numV → ZMod m) (a : Assignment ((m - 1) * G.numE)) :
    (modMTseitinCNF m G χ).eval a = true ↔
      (∀ e k₁ k₂, a (modMEdgeVar m G e k₁) = true → a (modMEdgeVar m G e k₂) = true → k₁ = k₂) ∧
      ∀ v : Fin G.numV, vertexFlow m G (decodeEdgeFlow m G a) v = χ v := by
  dsimp only [modMTseitinCNF]
  rw [cnf_eval_append, Bool.and_eq_true]
  have hexcl : CNF.eval ((List.finRange G.numE).flatMap (modMEdgeExclClauses m G)) a = true ↔
      ∀ e k₁ k₂, a (modMEdgeVar m G e k₁) = true → a (modMEdgeVar m G e k₂) = true → k₁ = k₂ := by
    simp only [CNF.eval, List.all_eq_true, List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · intro h e
      exact (excl_clauses_eval_iff G a e).mp
        (List.all_eq_true.mpr fun c hc => h c ⟨e, hc⟩)
    · intro h c ⟨e, hc⟩
      exact List.all_eq_true.mp ((excl_clauses_eval_iff G a e).mpr (h e)) c hc
  rw [hexcl]
  constructor
  · rintro ⟨huniq, hvtx⟩
    refine ⟨huniq, fun v => ?_⟩
    by_contra hne
    let τ₀ := (incEdges G v).map (decodeEdgeFlow m G a)
    have hτ₀_mem : τ₀ ∈ allZModMTuples m (incEdges G v).length :=
      (mem_allZModMTuples_iff m _ τ₀).mpr (List.length_map ..)
    have hτ₀_sum : orientedTupleSum m G v (incEdges G v) τ₀ ≠ χ v := by
      rw [orientedTupleSum_map]; exact hne
    have hc_mem : forbidModMTupleClause m G (incEdges G v) τ₀ ∈
        (List.finRange G.numV).flatMap (fun u => modMVertexClauses m G u (χ u)) := by
      refine List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩
      refine List.mem_map.mpr ⟨τ₀, List.mem_filter.mpr ⟨hτ₀_mem, decide_eq_true hτ₀_sum⟩, rfl⟩
    have hev_true := List.all_eq_true.mp hvtx _ hc_mem
    have hev_false := (forbidTupleClause_eval_false_iff G a huniq (incEdges G v) τ₀
      (List.length_map ..)).mpr rfl
    rw [hev_false] at hev_true
    exact Bool.false_ne_true hev_true
  · rintro ⟨huniq, hflow⟩
    refine ⟨huniq, List.all_eq_true.mpr fun c hc => ?_⟩
    obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hc
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hv
    obtain ⟨hτ_mem, hτ_ne⟩ := List.mem_filter.mp hτ
    have hτ_len := (mem_allZModMTuples_iff m _ τ).mp hτ_mem
    have hτ_sum_ne : orientedTupleSum m G v (incEdges G v) τ ≠ χ v := of_decide_eq_true hτ_ne
    cases hval : Clause.eval (forbidModMTupleClause m G (incEdges G v) τ) a
    · have hτ_eq := (forbidTupleClause_eval_false_iff G a huniq (incEdges G v) τ hτ_len).mp hval
      rw [hτ_eq, orientedTupleSum_map] at hτ_sum_ne
      exact False.elim (hτ_sum_ne (hflow v))
    · rfl

/-- Decoding an encoded flow `encodeEdgeFlow m G hm y` recovers `y` exactly. -/
theorem decodeEdgeFlow_encodeEdgeFlow {m : Nat} [NeZero m] (hm : 2 ≤ m) (G : TseitinGraph)
    (y : Fin G.numE → ZMod m) (e : Fin G.numE) :
    decodeEdgeFlow m G (encodeEdgeFlow m G hm y) e = y e := by
  dsimp only [decodeEdgeFlow, encodeEdgeFlow]
  have henc : ∀ k : Fin (m - 1),
      decide (y (modMEdgeOf m G hm (modMEdgeVar m G e k)) =
        modMValOf m G (modMEdgeVar m G e k)) = decide (y e = ((k.val + 1 : Nat) : ZMod m)) := by
    intro k; rw [modMEdgeOf_modMEdgeVar, modMValOf_modMEdgeVar]
  simp_rw [henc]
  by_cases hy0 : y e = 0
  · rw [hy0]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : (0 : ZMod m) ≠ ((k.val + 1 : Nat) : ZMod m) := by
      intro h
      have hdvd := (ZMod.natCast_eq_zero_iff (k.val + 1) m).mp h.symm
      have := Nat.le_of_dvd (Nat.succ_pos _) hdvd
      have := k.isLt; omega
    have hdec : decide ((0 : ZMod m) = ((k.val + 1 : Nat) : ZMod m)) = false :=
      decide_eq_false hne
    simp only [hdec, Bool.false_eq_true, ↓reduceIte]
  · have hy_pos : 0 < (y e).val := Nat.pos_of_ne_zero (fun h => hy0 ((ZMod.val_eq_zero _).mp h))
    have hy_lt : (y e).val < m := ZMod.val_lt (y e)
    let k₀ : Fin (m - 1) := ⟨(y e).val - 1, by omega⟩
    have hk₀_eq : ((k₀.val + 1 : Nat) : ZMod m) = y e := by
      dsimp only [k₀]
      have : (y e).val - 1 + 1 = (y e).val := by omega
      rw [this, ZMod.natCast_zmod_val]
    rw [Finset.sum_eq_single k₀]
    · simp only [hk₀_eq, decide_true, ↓reduceIte]
    · intro k _ hne
      have hne_val : y e ≠ ((k.val + 1 : Nat) : ZMod m) := by
        intro heq
        have := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt (by omega)] at this
        exact hne (Fin.ext (by dsimp only [k₀]; omega))
      have hdec : decide (y e = ((k.val + 1 : Nat) : ZMod m)) = false :=
        decide_eq_false hne_val
      simp only [hdec, Bool.false_eq_true, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ k₀) h

/-- **Unsatisfiability of `modMTseitinCNF`:** if `totalChargeModM G χ ≠ 0`, `modMTseitinCNF m G χ`
is unsatisfiable (for any `G`, even disconnected). -/
theorem modMTseitinCNF_unsat_of_totalCharge_ne_zero {m : Nat} [NeZero m] (G : TseitinGraph)
    (χ : Fin G.numV → ZMod m) (hne : totalChargeModM G χ ≠ 0) :
    (modMTseitinCNF m G χ).Unsatisfiable := by
  intro a
  cases hev : (modMTseitinCNF m G χ).eval a
  · rfl
  · exact False.elim (modMTseitin_no_flow_of_totalCharge_ne_zero G χ hne
      ⟨decodeEdgeFlow m G a, ((modMTseitinCNF_eval_iff G χ a).mp hev).2⟩)

/-- **Exact unsatisfiability equivalence for `modMTseitinCNF`:** on any connected graph with
`0 < G.numV` and `2 ≤ m`, `modMTseitinCNF m G χ` is unsatisfiable iff `totalChargeModM G χ ≠ 0`. -/
theorem modMTseitinCNF_unsat_iff {m : Nat} [NeZero m] (hm : 2 ≤ m) (G : TseitinGraph)
    (hconn : IsConnected G) (hV : 0 < G.numV) (χ : Fin G.numV → ZMod m) :
    (modMTseitinCNF m G χ).Unsatisfiable ↔ totalChargeModM G χ ≠ 0 := by
  constructor
  · intro hunsat hzero
    obtain ⟨y, hy⟩ := modMTseitin_exists_flow_of_totalCharge_eq_zero G hconn hV χ hzero
    let a := encodeEdgeFlow m G hm y
    have hfalse : (modMTseitinCNF m G χ).eval a = false := hunsat a
    have htrue : (modMTseitinCNF m G χ).eval a = true := by
      rw [modMTseitinCNF_eval_iff]
      refine ⟨fun e k₁ k₂ h1 h2 => ?_, fun v => ?_⟩
      · dsimp only [a, encodeEdgeFlow] at h1 h2
        rw [modMEdgeOf_modMEdgeVar, modMValOf_modMEdgeVar, decide_eq_true_eq] at h1 h2
        have heq := h1.symm.trans h2
        have hval := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
        exact Fin.ext (by omega)
      · have hdec : decodeEdgeFlow m G a = y := funext (decodeEdgeFlow_encodeEdgeFlow hm G y)
        rw [hdec]; exact hy v
    rw [htrue] at hfalse
    exact Bool.false_ne_true hfalse.symm
  · exact modMTseitinCNF_unsat_of_totalCharge_ne_zero G χ

end BooleanCNF

/-! ## Section 4: Degree-Preserving `AlgNS`-to-`PC` Compilation & Constant-Degree `ZMod m` Collapse -/

section DegreePreservingAndCollapse

private theorem pcLinesAux_append {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (acc : List (MvPolynomial (Fin n) R))
    (s₁ s₂ : List (PCStep R n)) :
    pcLinesAux axioms acc (s₁ ++ s₂) = pcLinesAux axioms (pcLinesAux axioms acc s₁) s₂ := by
  induction s₁ generalizing acc with
  | nil => rfl
  | cons s ss ih => exact ih _

private theorem pcLinesAux_len {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (acc : List (MvPolynomial (Fin n) R))
    (ss : List (PCStep R n)) :
    (pcLinesAux axioms acc ss).length = acc.length + ss.length := by
  induction ss generalizing acc with
  | nil => simp [pcLinesAux]
  | cons s ss ih =>
      dsimp only [pcLinesAux]
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem pcLinesAux_getD_prefix {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (acc : List (MvPolynomial (Fin n) R))
    (ss : List (PCStep R n)) (idx : Nat) (hidx : idx < acc.length) :
    (pcLinesAux axioms acc ss).getD idx 0 = acc.getD idx 0 := by
  induction ss generalizing acc with
  | nil => rfl
  | cons s ss ih =>
      dsimp only [pcLinesAux]
      rw [ih (acc ++ [pcEvalStep axioms acc s]) (by simp; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx]

private theorem pcLinesAux_getD_last_cons {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (acc : List (MvPolynomial (Fin n) R))
    (s : PCStep R n) :
    (pcLinesAux axioms acc [s]).getD acc.length 0 = pcEvalStep axioms acc s := by
  simp [pcLinesAux, List.getD_eq_getElem?_getD]

private theorem polyDeg_add_le' {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) : polyDeg (p + q) ≤ max (polyDeg p) (polyDeg q) :=
  MvPolynomial.totalDegree_add p q

private theorem polyDeg_smul_le' {R : Type} [CommRing R] {n : Nat}
    (c : R) (p : MvPolynomial (Fin n) R) : polyDeg (c • p) ≤ polyDeg p := by
  dsimp only [polyDeg, MvPolynomial.totalDegree]
  exact Finset.sup_le fun m hm =>
    Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) (MvPolynomial.support_smul hm)

private theorem polyDeg_mul_le' {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) : polyDeg (p * q) ≤ polyDeg p + polyDeg q :=
  MvPolynomial.totalDegree_mul p q

private theorem polyDeg_C_eq_zero' {R : Type} [CommRing R] {n : Nat} (c : R) :
    polyDeg (MvPolynomial.C c : MvPolynomial (Fin n) R) = 0 :=
  MvPolynomial.totalDegree_C c

private theorem polyDeg_bool_le {R : Type} [CommRing R] {n : Nat} (i : Fin n) :
    polyDeg (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin n) R) ≤ 2 := by
  rw [sub_eq_add_neg]
  refine le_trans (polyDeg_add_le' _ _) (max_le ?_ ?_)
  · have hp := MvPolynomial.totalDegree_pow (MvPolynomial.X i : MvPolynomial (Fin n) R) 2
    have hx := polyDeg_X_le (R := R) i
    dsimp only [polyDeg] at hx ⊢; omega
  · rw [polyDeg_neg]; exact le_trans (polyDeg_X_le i) (by decide)

private theorem pcEmitMulVars_deg_bound {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (D : Nat) :
    ∀ (vs : List (Fin n)) (acc : List (MvPolynomial (Fin n) R)) (srcIdx : Nat),
      srcIdx < acc.length →
      (∀ q ∈ acc, polyDeg q ≤ D) →
      polyDeg (acc.getD srcIdx 0) + vs.length ≤ D →
      (∀ q ∈ pcLinesAux axioms acc (algCore_pcEmitMulVars srcIdx acc.length vs), polyDeg q ≤ D) ∧
      (pcLinesAux axioms acc (algCore_pcEmitMulVars srcIdx acc.length vs)).getD
        (if vs = [] then srcIdx else acc.length + vs.length - 1) 0 =
        (vs.map (MvPolynomial.X (R := R))).prod * acc.getD srcIdx 0
  | [], acc, srcIdx, _, hacc, _ => by
      refine ⟨hacc, ?_⟩
      simp [algCore_pcEmitMulVars, pcLinesAux]
  | v :: vs, acc, srcIdx, hsrc, hacc, hdeg => by
      dsimp only [algCore_pcEmitMulVars, pcLinesAux]
      let nextPoly : MvPolynomial (Fin n) R := MvPolynomial.X v * acc.getD srcIdx 0
      have hstep : pcEvalStep axioms acc (.mulVar srcIdx v) = nextPoly := rfl
      rw [hstep]
      have hnext_deg : polyDeg nextPoly ≤ polyDeg (acc.getD srcIdx 0) + 1 := by
        have h1 := polyDeg_mul_le' (MvPolynomial.X v : MvPolynomial (Fin n) R) (acc.getD srcIdx 0)
        have h2 := polyDeg_X_le (R := R) v
        change polyDeg (MvPolynomial.X v * acc.getD srcIdx 0) ≤ _
        omega
      have hacc1 : ∀ q ∈ acc ++ [nextPoly], polyDeg q ≤ D := by
        intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact hacc q hq
        · rw [List.mem_singleton.mp hq]
          simp only [List.length_cons] at hdeg
          omega
      have hget1 : (acc ++ [nextPoly]).getD acc.length 0 = nextPoly := by
        simp [List.getD_eq_getElem?_getD]
      have hlen1 : (acc ++ [nextPoly]).length = acc.length + 1 := by simp
      have hih := pcEmitMulVars_deg_bound axioms D vs (acc ++ [nextPoly]) acc.length
        (by rw [hlen1]; omega) hacc1 (by rw [hget1]; simp only [List.length_cons] at hdeg; omega)
      rw [← hlen1]
      refine ⟨hih.1, ?_⟩
      by_cases hvs : vs = []
      · subst hvs
        have hidx : acc.length + 1 - 1 = acc.length := by omega
        simp only [List.cons_ne_self, ↓reduceIte, List.length_singleton, hidx, List.map_cons,
          List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hih ⊢
        simpa [nextPoly] using hih.2
      · have hidx_eq : (acc ++ [nextPoly]).length + vs.length - 1 =
            acc.length + (v :: vs).length - 1 := by
          rw [hlen1, List.length_cons]; omega
        have hne_cons : (v :: vs = []) = False := eq_false (List.cons_ne_nil v vs)
        simp only [hne_cons, Bool.false_eq_true, ↓reduceIte, hvs, hidx_eq] at hih ⊢
        rw [hih.2, hget1, List.map_cons, List.prod_cons]
        dsimp only [nextPoly]; ring

private theorem pcEmitPolyMul_add_to_acc {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (D : Nat) (f : MvPolynomial (Fin n) R)
    (srcIdx : Nat) :
    ∀ (ms : List (Fin n →₀ Nat)) (c : (Fin n →₀ Nat) → R)
      (acc : List (MvPolynomial (Fin n) R)) (accIdx : Nat),
      srcIdx < acc.length →
      accIdx < acc.length →
      acc.getD srcIdx 0 = f →
      (∀ q ∈ acc, polyDeg q ≤ D) →
      (∀ μ ∈ ms, μ.sum (fun _ e => e) + polyDeg f ≤ D) →
      ∃ (steps : List (PCStep R n)) (outIdx : Nat),
        let out := pcLinesAux axioms acc steps
        outIdx < out.length ∧
        (∀ q ∈ out, polyDeg q ≤ D) ∧
        out.getD outIdx 0 =
          acc.getD accIdx 0 + (ms.map fun μ => MvPolynomial.monomial μ (c μ) * f).sum
  | [], _, acc, accIdx, _, haccIdx, _, hacc, _ =>
      ⟨[], accIdx, haccIdx, hacc, by simp [pcLinesAux]⟩
  | μ :: ms, c, acc, accIdx, hsrc, haccIdx, hsrc_val, hacc, hms_deg => by
      let vs := algCore_monoVars μ
      have hvs_len : vs.length = μ.sum (fun _ e => e) := algCore_monoVars_length μ
      have hμ_deg : polyDeg (acc.getD srcIdx 0) + vs.length ≤ D := by
        rw [hsrc_val, hvs_len, Nat.add_comm]
        exact hms_deg μ List.mem_cons_self
      let s₁ : List (PCStep R n) := algCore_pcEmitMulVars (R := R) srcIdx acc.length vs
      let acc₁ := pcLinesAux axioms acc s₁
      have h1 := pcEmitMulVars_deg_bound axioms D vs acc srcIdx hsrc hacc hμ_deg
      let prodIdx := if vs = [] then srcIdx else acc.length + vs.length - 1
      have hs₁_len : s₁.length = vs.length := by
        have hlen_fn : ∀ (ws : List (Fin n)) (sIdx nextIdx : Nat),
            (algCore_pcEmitMulVars (R := R) sIdx nextIdx ws).length = ws.length := by
          intro ws; induction ws with
          | nil => intro _ _; rfl
          | cons _ rest ihw => intro _ _; simp [algCore_pcEmitMulVars, ihw]
        exact hlen_fn vs srcIdx acc.length
      have hacc₁_len : acc₁.length = acc.length + vs.length := by
        dsimp only [acc₁]; rw [pcLinesAux_len, hs₁_len]
      have hprodIdx_lt : prodIdx < acc₁.length := by
        dsimp only [prodIdx]; rw [hacc₁_len]
        by_cases hvs : vs = []
        · simp [hvs]; omega
        · simp only [hvs, ↓reduceIte]
          have hpos : 0 < vs.length := List.length_pos_iff.mpr hvs
          omega
      have hprod_val : acc₁.getD prodIdx 0 = (vs.map (MvPolynomial.X (R := R))).prod * f := by
        simpa only [prodIdx, acc₁, s₁, hsrc_val] using h1.2
      have haccIdx_val : acc₁.getD accIdx 0 = acc.getD accIdx 0 :=
        pcLinesAux_getD_prefix axioms acc s₁ accIdx haccIdx
      have hsrc_val1 : acc₁.getD srcIdx 0 = f := by
        rw [pcLinesAux_getD_prefix axioms acc s₁ srcIdx hsrc, hsrc_val]
      let addStep : PCStep R n := .lincomb 1 accIdx (c μ) prodIdx
      let acc₂ := pcLinesAux axioms acc₁ [addStep]
      have hacc₂_val : acc₂.getD acc₁.length 0 =
          acc.getD accIdx 0 + MvPolynomial.monomial μ (c μ) * f := by
        dsimp only [acc₂]
        rw [pcLinesAux_getD_last_cons]
        change (1 : R) • acc₁.getD accIdx 0 + (c μ) • acc₁.getD prodIdx 0 = _
        rw [one_smul, haccIdx_val, hprod_val, ← algCore_mono_eq_vars_prod (R := R) μ,
          ← smul_mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      have hacc₂_deg : ∀ q ∈ acc₂, polyDeg q ≤ D := by
        intro q hq
        dsimp only [acc₂, pcLinesAux] at hq
        rcases List.mem_append.mp hq with hq | hq
        · exact h1.1 q hq
        · rw [List.mem_singleton.mp hq]
          change polyDeg ((1 : R) • acc₁.getD accIdx 0 + (c μ) • acc₁.getD prodIdx 0) ≤ D
          refine le_trans (polyDeg_add_le' _ _) (max_le ?_ ?_)
          · rw [one_smul, haccIdx_val]
            have hmem : acc.getD accIdx 0 ∈ acc := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem haccIdx, Option.getD_some]
              exact List.getElem_mem haccIdx
            exact hacc _ hmem
          · refine le_trans (polyDeg_smul_le' _ _) ?_
            have hmem : acc₁.getD prodIdx 0 ∈ acc₁ := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hprodIdx_lt,
                Option.getD_some]
              exact List.getElem_mem hprodIdx_lt
            exact h1.1 _ hmem
      have hacc₂_len : acc₂.length = acc₁.length + 1 := by
        dsimp only [acc₂]; rw [pcLinesAux_len]; simp
      have hsrc_val2 : acc₂.getD srcIdx 0 = f := by
        dsimp only [acc₂]
        rw [pcLinesAux_getD_prefix axioms acc₁ [addStep] srcIdx (by omega), hsrc_val1]
      obtain ⟨sRest, outIdx, hout_lt, hout_deg, hout_val⟩ :=
        pcEmitPolyMul_add_to_acc axioms D f srcIdx ms c acc₂ acc₁.length
          (by omega) (by rw [hacc₂_len]; omega) hsrc_val2 hacc₂_deg
          (fun ν hν => hms_deg ν (List.mem_cons_of_mem _ hν))
      refine ⟨s₁ ++ [addStep] ++ sRest, outIdx, ?_, ?_, ?_⟩
      · simpa only [pcLinesAux_append, acc₁, acc₂] using hout_lt
      · simpa only [pcLinesAux_append, acc₁, acc₂] using hout_deg
      · rw [pcLinesAux_append, pcLinesAux_append]
        change (pcLinesAux axioms acc₂ sRest).getD outIdx 0 = _
        rw [hout_val, hacc₂_val, List.map_cons, List.sum_cons, add_assoc]

private theorem poly_mul_eq_support_list_sum {R : Type} [CommRing R] {n : Nat}
    (p f : MvPolynomial (Fin n) R) :
    p * f = (p.support.toList.map fun μ => MvPolynomial.monomial μ (p.coeff μ) * f).sum := by
  have hp : p = ∑ μ ∈ p.support, MvPolynomial.monomial μ (p.coeff μ) := MvPolynomial.as_sum p
  conv_lhs => rw [hp]
  rw [Finset.sum_mul, ← List.sum_toFinset _ (Finset.nodup_toList p.support)]
  congr 1
  ext μ
  simp

private theorem pcEmitSingleProd_add {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (D : Nat)
    (srcStep : PCStep R n) (f p : MvPolynomial (Fin n) R)
    (hstep_val : ∀ acc, pcEvalStep axioms acc srcStep = f)
    (hdeg : p = 0 ∨ f = 0 ∨ polyDeg p + polyDeg f ≤ D)
    (acc : List (MvPolynomial (Fin n) R)) (accIdx : Nat)
    (haccIdx : accIdx < acc.length) (hacc : ∀ q ∈ acc, polyDeg q ≤ D) :
    ∃ (steps : List (PCStep R n)) (outIdx : Nat),
      let out := pcLinesAux axioms acc steps
      outIdx < out.length ∧
      (∀ q ∈ out, polyDeg q ≤ D) ∧
      out.getD outIdx 0 = acc.getD accIdx 0 + p * f := by
  rcases hdeg with rfl | rfl | hpf
  · exact ⟨[], accIdx, haccIdx, hacc, by simp [pcLinesAux]⟩
  · exact ⟨[], accIdx, haccIdx, hacc, by simp [pcLinesAux]⟩
  · let acc₁ := pcLinesAux axioms acc [srcStep]
    have hacc₁_len : acc₁.length = acc.length + 1 := by
      dsimp only [acc₁]; rw [pcLinesAux_len]; simp
    have hsrc_val : acc₁.getD acc.length 0 = f := by
      dsimp only [acc₁]; rw [pcLinesAux_getD_last_cons, hstep_val]
    have haccIdx_val : acc₁.getD accIdx 0 = acc.getD accIdx 0 :=
      pcLinesAux_getD_prefix axioms acc [srcStep] accIdx haccIdx
    have hacc₁_deg : ∀ q ∈ acc₁, polyDeg q ≤ D := by
      intro q hq
      dsimp only [acc₁, pcLinesAux] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hacc q hq
      · rw [List.mem_singleton.mp hq, hstep_val]; omega
    have hms_deg : ∀ μ ∈ p.support.toList, μ.sum (fun _ e => e) + polyDeg f ≤ D := by
      intro μ hμ
      have hμ_supp : μ ∈ p.support := Finset.mem_toList.mp hμ
      have hμ_le : μ.sum (fun _ e => e) ≤ polyDeg p :=
        Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hμ_supp
      omega
    obtain ⟨sRest, outIdx, hout_lt, hout_deg, hout_val⟩ :=
      pcEmitPolyMul_add_to_acc axioms D f acc.length p.support.toList (fun μ => p.coeff μ)
        acc₁ accIdx (by rw [hacc₁_len]; omega) (by rw [hacc₁_len]; omega) hsrc_val
        hacc₁_deg hms_deg
    refine ⟨srcStep :: sRest, outIdx, ?_, ?_, ?_⟩
    · rw [show srcStep :: sRest = [srcStep] ++ sRest from rfl, pcLinesAux_append]
      exact hout_lt
    · rw [show srcStep :: sRest = [srcStep] ++ sRest from rfl, pcLinesAux_append]
      exact hout_deg
    · rw [show srcStep :: sRest = [srcStep] ++ sRest from rfl, pcLinesAux_append]
      change (pcLinesAux axioms acc₁ sRest).getD outIdx 0 = _
      rw [hout_val, haccIdx_val, ← poly_mul_eq_support_list_sum]

private theorem pcEmitList_add {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (D : Nat) :
    ∀ (items : List (PCStep R n × MvPolynomial (Fin n) R × MvPolynomial (Fin n) R)),
      (∀ t ∈ items, (∀ acc, pcEvalStep axioms acc t.1 = t.2.2) ∧
        (t.2.1 = 0 ∨ t.2.2 = 0 ∨ polyDeg t.2.1 + polyDeg t.2.2 ≤ D)) →
      ∀ (acc : List (MvPolynomial (Fin n) R)) (accIdx : Nat),
        accIdx < acc.length →
        (∀ q ∈ acc, polyDeg q ≤ D) →
        ∃ (steps : List (PCStep R n)) (outIdx : Nat),
          let out := pcLinesAux axioms acc steps
          outIdx < out.length ∧
          (∀ q ∈ out, polyDeg q ≤ D) ∧
          out.getD outIdx 0 = acc.getD accIdx 0 + (items.map fun t => t.2.1 * t.2.2).sum
  | [], _, acc, accIdx, haccIdx, hacc =>
      ⟨[], accIdx, haccIdx, hacc, by simp [pcLinesAux]⟩
  | t :: ts, hitems, acc, accIdx, haccIdx, hacc => by
      have ht := hitems t List.mem_cons_self
      obtain ⟨s₁, idx₁, hidx₁_lt, hacc₁_deg, hidx₁_val⟩ :=
        pcEmitSingleProd_add axioms D t.1 t.2.2 t.2.1 ht.1 ht.2 acc accIdx haccIdx hacc
      obtain ⟨s₂, outIdx, hout_lt, hout_deg, hout_val⟩ :=
        pcEmitList_add axioms D ts (fun u hu => hitems u (List.mem_cons_of_mem _ hu))
          (pcLinesAux axioms acc s₁) idx₁ hidx₁_lt hacc₁_deg
      refine ⟨s₁ ++ s₂, outIdx, ?_, ?_, ?_⟩
      · simpa only [pcLinesAux_append] using hout_lt
      · simpa only [pcLinesAux_append] using hout_deg
      · rw [pcLinesAux_append, hout_val, hidx₁_val, List.map_cons, List.sum_cons, add_assoc]

/-- **Degree-preserving `AlgNS`-to-`PC` compilation (`algNS_to_pc_deg_le`):** over ANY commutative
ring `R`, every Nullstellensatz refutation `π : AlgNSRefutation R axioms` compiles into a
Polynomial Calculus refutation `π' : PCProof R axioms` with `π'.deg ≤ π.deg`. -/
theorem algNS_to_pc_deg_le {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : AlgNSRefutation R axioms) :
    ∃ π' : PCProof R axioms, π'.deg ≤ π.deg := by
  let D := π.deg
  let zeroStep : PCStep R n := .lincomb 0 0 0 0
  let acc0 : List (MvPolynomial (Fin n) R) := pcLinesAux axioms [] [zeroStep]
  have hacc0_eq : acc0 = [0] := by
    simp [acc0, pcLinesAux, pcEvalStep, zeroStep]
  let axItems : List (PCStep R n × MvPolynomial (Fin n) R × MvPolynomial (Fin n) R) :=
    (List.finRange axioms.length).map fun j =>
      (.axiomStep j.val, π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt), axioms[j.val])
  let boolItems : List (PCStep R n × MvPolynomial (Fin n) R × MvPolynomial (Fin n) R) :=
    (List.finRange n).map fun i =>
      (.boolStep i, π.boolPolys i, MvPolynomial.X i ^ 2 - MvPolynomial.X i)
  have hax_ok : ∀ t ∈ axItems, (∀ acc, pcEvalStep axioms acc t.1 = t.2.2) ∧
      (t.2.1 = 0 ∨ t.2.2 = 0 ∨ polyDeg t.2.1 + polyDeg t.2.2 ≤ D) := by
    intro t ht
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    refine ⟨fun acc => by
      simp [pcEvalStep, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt], ?_⟩
    by_cases h0 : (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) = 0 ∨ axioms[j.val] = 0
    · rcases h0 with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (Or.inl h0)
    · right; right
      have hle : (if (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) = 0 ∨ axioms[j.val] = 0
            then 0 else polyDeg (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) +
              polyDeg axioms[j.val]) ≤ D :=
        le_trans (Finset.le_sup (f := fun j' : Fin axioms.length =>
          let p := π.axPolys[j'.val]'(by rw [π.axLen]; exact j'.isLt)
          if p = 0 ∨ axioms[j'.val] = 0 then 0 else polyDeg p + polyDeg axioms[j'.val])
          (Finset.mem_univ j)) (le_max_left _ _)
      simpa [h0] using hle
  have hbool_ok : ∀ t ∈ boolItems, (∀ acc, pcEvalStep axioms acc t.1 = t.2.2) ∧
      (t.2.1 = 0 ∨ t.2.2 = 0 ∨ polyDeg t.2.1 + polyDeg t.2.2 ≤ D) := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
    refine ⟨fun _ => rfl, ?_⟩
    by_cases h0 : π.boolPolys i = 0
    · exact Or.inl h0
    · right; right
      have hle : (if π.boolPolys i = 0 then 0 else polyDeg (π.boolPolys i) + 2) ≤ D :=
        le_trans (Finset.le_sup (f := fun i' : Fin n =>
          if π.boolPolys i' = 0 then 0 else polyDeg (π.boolPolys i') + 2)
          (Finset.mem_univ i)) (le_max_right _ _)
      simp only [h0, ↓reduceIte] at hle
      have hb := polyDeg_bool_le (R := R) i
      change polyDeg (π.boolPolys i) + polyDeg (MvPolynomial.X i ^ 2 - MvPolynomial.X i) ≤ D
      omega
  obtain ⟨sAll, outIdx, hout_lt, hout_deg, hout_val⟩ :=
    pcEmitList_add axioms D (axItems ++ boolItems)
      (fun t ht => (List.mem_append.mp ht).elim (hax_ok t) (hbool_ok t))
      acc0 0 (by rw [hacc0_eq]; simp) (by rw [hacc0_eq]; simp [polyDeg])
  have hout_one : (pcLinesAux axioms acc0 sAll).getD outIdx 0 = 1 := by
    rw [hout_val, hacc0_eq]
    have h0 : ([0] : List (MvPolynomial (Fin n) R)).getD 0 0 = 0 := rfl
    rw [h0, zero_add, List.map_append, List.sum_append]
    have hax_sum : (axItems.map fun t => t.2.1 * t.2.2).sum =
        ∑ j : Fin axioms.length,
          (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axioms[j.val] := by
      dsimp only [axItems]
      rw [List.map_map, ← Fin.sum_univ_def]
      rfl
    have hbool_sum : (boolItems.map fun t => t.2.1 * t.2.2).sum =
        ∑ i : Fin n, π.boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
      dsimp only [boolItems]
      rw [List.map_map, ← Fin.sum_univ_def]
      rfl
    rw [hax_sum, hbool_sum]
    exact π.sum_eq_one
  let finalStep : PCStep R n := .lincomb 1 outIdx 0 outIdx
  let steps : List (PCStep R n) := [zeroStep] ++ sAll ++ [finalStep]
  have hlines_eq : pcLines axioms steps =
      pcLinesAux axioms acc0 sAll ++ [1] := by
    change pcLinesAux axioms [] ([zeroStep] ++ sAll ++ [finalStep]) = _
    rw [pcLinesAux_append, pcLinesAux_append]
    change pcLinesAux axioms (pcLinesAux axioms acc0 sAll) [finalStep] = _
    change (pcLinesAux axioms acc0 sAll) ++
      [(1 : R) • (pcLinesAux axioms acc0 sAll).getD outIdx 0 +
        (0 : R) • (pcLinesAux axioms acc0 sAll).getD outIdx 0] = _
    rw [hout_one, one_smul, zero_smul, add_zero]
  let π' : PCProof R axioms :=
    ⟨steps, by rw [hlines_eq, List.getLast?_append_of_ne_nil _ (by simp)]; rfl⟩
  refine ⟨π', ?_⟩
  dsimp only [PCProof.deg, π']
  rw [hlines_eq]
  have hfold_le : ∀ (xs : List (MvPolynomial (Fin n) R)) (init : Nat),
      init ≤ D → (∀ q ∈ xs, polyDeg q ≤ D) → (xs.map polyDeg).foldl max init ≤ D := by
    intro xs; induction xs with
    | nil => intro init hi _; exact hi
    | cons x xs ih =>
        intro init hi hall
        exact ih (max init (polyDeg x)) (max_le hi (hall x List.mem_cons_self))
          (fun q hq => hall q (List.mem_cons_of_mem _ hq))
  refine hfold_le _ 0 (Nat.zero_le D) fun q hq => ?_
  rcases List.mem_append.mp hq with hq | hq
  · exact hout_deg q hq
  · rw [List.mem_singleton.mp hq]; simp [polyDeg]

private noncomputable def bgipTupleProdLin {m : Nat} {G : TseitinGraph}
    (sLin : Fin G.numE → ZMod m → MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m)) :
    List (Fin G.numE) → List (ZMod m) → MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m)
  | [], _ => 1
  | _, [] => 1
  | e :: es, t :: ts => sLin e t * bgipTupleProdLin sLin es ts

private noncomputable def bgipTupleErrCoeff {m : Nat} {G : TseitinGraph}
    (sPoly sLin : Fin G.numE → ZMod m → MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m))
    (Qst : Fin G.numE → ZMod m → Fin (m - 1) → Fin (m - 1) →
      MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m)) :
    List (Fin G.numE) → List (ZMod m) → Fin G.numE → Fin (m - 1) → Fin (m - 1) →
      MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m)
  | [], _, _, _, _ => 0
  | _, [], _, _, _ => 0
  | e₀ :: es, t₀ :: ts, e, k₁, k₂ =>
      (if e = e₀ then Qst e₀ t₀ k₁ k₂ * bgipTupleProdLin sLin es ts else 0) +
        sPoly e₀ t₀ * bgipTupleErrCoeff sPoly sLin Qst es ts e k₁ k₂

private theorem bgip_ring_pull {R : Type} [CommRing R] (c s p t sum1 sum2 : R) :
    (c + t) * (s * p) + (c * s * sum1 + s * sum2) =
      c * s * (p + sum1) + s * (t * p + sum2) := by ring

private theorem bgip_ring_vtx {R : Type} [CommRing R] (u a b p s1 s2 : R) :
    u * (a - b) * p + u * (s1 - b * s2) = u * (a * p + s1 - b * (p + s2)) := by ring

/-- **Constant-degree and polynomial-size `ZMod m` `AlgNS` & `PC` refutation of `modMTseitinCNF`
(`modMTseitin_zmodM_algNS_deg_and_size_ub`):** for EVERY modulus `m ≥ 2`, EVERY graph
`G : TseitinGraph` with all vertex degrees `≤ Δ`, and EVERY charge `χ : Fin G.numV → ZMod m`
whose total charge `totalChargeModM G χ` is a unit in `ZMod m` (in particular, ANY nonzero total
charge when `m` is prime, or `unitChargeModM` for ANY `m ≥ 2`), `(modMTseitinCNF m G χ).map
(clausePoly (ZMod m))` admits:
1. a zero-Boolean-axiom `AlgNSRefutation (ZMod m)` of **constant degree `≤ max 2 (Δ * (m - 1))`**
   and polynomial monomial size; and
2. a `PCProof (ZMod m)` of **constant degree `≤ max 2 (Δ * (m - 1))`**. -/
theorem modMTseitin_zmodM_algNS_deg_and_size_ub {m : Nat} [NeZero m] (hm : 2 ≤ m)
    (G : TseitinGraph) (χ : Fin G.numV → ZMod m) (hunit : IsUnit (totalChargeModM G χ))
    (Δ : Nat) (hΔ : ∀ v, (incEdges G v).length ≤ Δ) :
    (∃ π : AlgNSRefutation (ZMod m) ((modMTseitinCNF m G χ).map (clausePoly (ZMod m))),
      π.deg ≤ max 2 (Δ * (m - 1)) ∧
      (∀ i, π.boolPolys i = 0) ∧
      π.size ≤
        (G.numE * (m - 1) ^ 2 * (G.numV * m ^ Δ * (Δ * (m * 2 ^ m) ^ Δ) * 4) +
          G.numV * m ^ Δ * 2 ^ (Δ * (m - 1)) + 1)) ∧
    (∃ π : PCProof (ZMod m) ((modMTseitinCNF m G χ).map (clausePoly (ZMod m))),
      π.deg ≤ max 2 (Δ * (m - 1))) := by
  obtain ⟨uTot, huTot⟩ := hunit
  let invTot : ZMod m := -(uTot⁻¹ : (ZMod m)ˣ).val
  have hinvTot : invTot * totalChargeModM G χ = -1 := by
    dsimp only [invTot]
    rw [neg_mul, ← huTot, Units.inv_mul]
  let statePoly (e : Fin G.numE) (t : ZMod m) :
      MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m) :=
    clausePoly (ZMod m) (forbidModMStateLits m G e t)
  let statePolyLin (e : Fin G.numE) (t : ZMod m) :
      MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m) :=
    if ht : t = 0 then
      1 - ((List.finRange (m - 1)).map fun k => MvPolynomial.X (modMEdgeVar m G e k)).sum
    else
      have ht_pos : 0 < t.val := Nat.pos_of_ne_zero (fun h0 => ht ((ZMod.val_eq_zero t).mp h0))
      have ht_lt : t.val < m := ZMod.val_lt t
      MvPolynomial.X (modMEdgeVar m G e ⟨t.val - 1, by omega⟩)
  let edgeLinPoly (e : Fin G.numE) : MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m) :=
    ((List.finRange (m - 1)).map fun k =>
      MvPolynomial.C ((k.val + 1 : Nat) : ZMod m) * MvPolynomial.X (modMEdgeVar m G e k)).sum
  -- State polynomial linearization with explicit degree and size bounds:
  have hstate_diff : ∀ (e : Fin G.numE) (t : ZMod m),
      ∃ Q : Fin (m - 1) → Fin (m - 1) → MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m),
        (∀ k₁ k₂, polyDeg (Q k₁ k₂) + 2 ≤ max 2 (m - 1) ∧ polySize (Q k₁ k₂) ≤ 2 ^ (m - 1)) ∧
        statePoly e t - statePolyLin e t =
          ∑ k₁ : Fin (m - 1), ∑ k₂ : Fin (m - 1),
            if k₁.val < k₂.val then
              Q k₁ k₂ *
                (MvPolynomial.X (modMEdgeVar m G e k₁) * MvPolynomial.X (modMEdgeVar m G e k₂))
            else 0 := by
    intro e t
    by_cases ht : t = 0
    · subst ht
      let es := (List.finRange (m - 1)).map (modMEdgeVar m G e)
      obtain ⟨Q₀, hQ₀_bd, hQ₀_eq⟩ := one_sub_sum_eq_clausePoly_add_pairs (R := ZMod m) es
      have hlen_es : es.length = m - 1 := by simp [es]
      let eF : Fin (m - 1) ≃ Fin es.length := (Fin.castOrderIso hlen_es.symm).toEquiv
      refine ⟨fun k₁ k₂ => -(Q₀ (eF k₁) (eF k₂)), fun k₁ k₂ => ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · rw [polyDeg_neg]; exact le_trans (hQ₀_bd (eF k₁) (eF k₂)).1 (by rw [hlen_es])
        · rw [polySize_neg]; exact le_trans (hQ₀_bd (eF k₁) (eF k₂)).2 (by rw [hlen_es])
      · have hcl : statePoly e 0 = clausePoly (ZMod m) (es.map fun v => (⟨v, true⟩ : Lit _)) := by
          simp [statePoly, forbidModMStateLits, es, List.map_map]; rfl
        have hlin : statePolyLin e 0 =
            1 - (es.map fun v => (MvPolynomial.X v : MvPolynomial _ (ZMod m))).sum := by
          simp [statePolyLin, es, List.map_map]; rfl
        rw [hcl, hlin]
        have hsub : clausePoly (ZMod m) (es.map fun v => (⟨v, true⟩ : Lit _)) -
            (1 - (es.map fun v => (MvPolynomial.X v : MvPolynomial _ (ZMod m))).sum) =
            -(∑ i : Fin es.length, ∑ j : Fin es.length,
              if i.val < j.val then Q₀ i j * (MvPolynomial.X (es.get i) * MvPolynomial.X (es.get j))
              else 0) := by linear_combination -hQ₀_eq
        rw [hsub, ← Finset.sum_neg_distrib]
        rw [← Fintype.sum_equiv eF (fun k₁ => ∑ k₂ : Fin (m - 1),
            if k₁.val < k₂.val then -(Q₀ (eF k₁) (eF k₂)) *
              (MvPolynomial.X (modMEdgeVar m G e k₁) * MvPolynomial.X (modMEdgeVar m G e k₂))
            else 0)]
        intro k₁
        rw [← Finset.sum_neg_distrib]
        rw [← Fintype.sum_equiv eF (fun k₂ =>
            if k₁.val < k₂.val then -(Q₀ (eF k₁) (eF k₂)) *
              (MvPolynomial.X (modMEdgeVar m G e k₁) * MvPolynomial.X (modMEdgeVar m G e k₂))
            else 0)]
        intro k₂
        have h1 : (eF k₁).val = k₁.val := rfl
        have h2 : (eF k₂).val = k₂.val := rfl
        have hg1 : es.get (eF k₁) = modMEdgeVar m G e k₁ := by simp [es, List.get_eq_getElem, h1]
        have hg2 : es.get (eF k₂) = modMEdgeVar m G e k₂ := by simp [es, List.get_eq_getElem, h2]
        rw [h1, h2, hg1, hg2]
        split_ifs <;> ring
    · refine ⟨fun _ _ => 0, fun _ _ => ⟨by simp [polyDeg], by simp [polySize]⟩, ?_⟩
      simp [statePoly, statePolyLin, forbidModMStateLits, clausePoly, litPoly, ht]
  choose Qst hQst_bd hQst_eq using hstate_diff
  -- State linear moments: `∑_t statePolyLin e t = 1` and `∑_t C t * statePolyLin e t = edgeLinPoly e`.
  have hfinSplit : List.finRange m = ⟨0, NeZero.pos m⟩ ::
      (List.finRange (m - 1)).map (fun k => ⟨k.val + 1, by omega⟩) := by
    apply List.ext_getElem
    · simp; omega
    · intro idx h1 h2
      cases idx with
      | zero => simp
      | succ i => simp
  have hsum_state_one : ∀ e : Fin G.numE,
      ((List.finRange m).map fun a => statePolyLin e (a.val : ZMod m)).sum = 1 := by
    intro e
    rw [hfinSplit, List.map_cons, List.sum_cons, List.map_map]
    have h0 : statePolyLin e ((0 : Nat) : ZMod m) =
        1 - ((List.finRange (m - 1)).map fun k => MvPolynomial.X (modMEdgeVar m G e k)).sum := by
      simp [statePolyLin]
    have hrest : ((List.finRange (m - 1)).map fun k =>
          statePolyLin e (((k.val + 1 : Nat) : ZMod m))) =
        (List.finRange (m - 1)).map fun k => MvPolynomial.X (modMEdgeVar m G e k) := by
      apply List.map_congr_left
      intro k _
      have hne : ((k.val + 1 : Nat) : ZMod m) ≠ 0 := by
        intro h0'; have hdvd := (ZMod.natCast_eq_zero_iff (k.val + 1) m).mp h0'
        have := Nat.le_of_dvd (Nat.succ_pos _) hdvd; omega
      have hval : ((k.val + 1 : Nat) : ZMod m).val = k.val + 1 := ZMod.val_natCast_of_lt (by omega)
      simp only [statePolyLin, hne, ↓reduceDIte]
      have hk_eq : (⟨((k.val + 1 : Nat) : ZMod m).val - 1, by omega⟩ : Fin (m - 1)) = k :=
        Fin.ext (by dsimp only; rw [hval]; omega)
      rw [hk_eq]
    change statePolyLin e ((0 : Nat) : ZMod m) +
        ((List.finRange (m - 1)).map fun k => statePolyLin e (((k.val + 1 : Nat) : ZMod m))).sum = 1
    rw [h0, hrest]; ring
  have hsum_state_lin : ∀ e : Fin G.numE,
      ((List.finRange m).map fun a =>
        MvPolynomial.C (a.val : ZMod m) * statePolyLin e (a.val : ZMod m)).sum = edgeLinPoly e := by
    intro e
    rw [hfinSplit, List.map_cons, List.sum_cons, List.map_map]
    have h0 : MvPolynomial.C ((0 : Nat) : ZMod m) * statePolyLin e ((0 : Nat) : ZMod m) = 0 := by
      simp
    have hrest : ((List.finRange (m - 1)).map fun k =>
          MvPolynomial.C ((k.val + 1 : Nat) : ZMod m) *
            statePolyLin e (((k.val + 1 : Nat) : ZMod m))) =
        (List.finRange (m - 1)).map fun k =>
          MvPolynomial.C ((k.val + 1 : Nat) : ZMod m) * MvPolynomial.X (modMEdgeVar m G e k) := by
      apply List.map_congr_left
      intro k _
      have hne : ((k.val + 1 : Nat) : ZMod m) ≠ 0 := by
        intro h0'; have hdvd := (ZMod.natCast_eq_zero_iff (k.val + 1) m).mp h0'
        have := Nat.le_of_dvd (Nat.succ_pos _) hdvd; omega
      have hval : ((k.val + 1 : Nat) : ZMod m).val = k.val + 1 := ZMod.val_natCast_of_lt (by omega)
      simp only [statePolyLin, hne, ↓reduceDIte]
      have hk_eq : (⟨((k.val + 1 : Nat) : ZMod m).val - 1, by omega⟩ : Fin (m - 1)) = k :=
        Fin.ext (by dsimp only; rw [hval]; omega)
      rw [hk_eq]
    change MvPolynomial.C ((0 : Nat) : ZMod m) * statePolyLin e ((0 : Nat) : ZMod m) +
        ((List.finRange (m - 1)).map fun k =>
          MvPolynomial.C ((k.val + 1 : Nat) : ZMod m) *
            statePolyLin e (((k.val + 1 : Nat) : ZMod m))).sum = edgeLinPoly e
    rw [h0, zero_add, hrest]
  -- Tuple-level identities for `bgipTupleProdLin`:
  have htuple_sum_one : ∀ (es : List (Fin G.numE)),
      ((allZModMTuples m es.length).map fun τ => bgipTupleProdLin statePolyLin es τ).sum = 1 := by
    intro es; induction es with
    | nil => simp [allZModMTuples, bgipTupleProdLin]
    | cons e rest ih =>
        dsimp only [List.length_cons, allZModMTuples]
        have hflat : ∀ (xs : List (Fin m)),
            ((xs.flatMap fun a => (allZModMTuples m rest.length).map fun ts =>
              ((a.val : ZMod m) :: ts)).map fun τ =>
                bgipTupleProdLin statePolyLin (e :: rest) τ).sum =
            (xs.map fun a => statePolyLin e (a.val : ZMod m) *
              ((allZModMTuples m rest.length).map fun ts =>
                bgipTupleProdLin statePolyLin rest ts).sum).sum := by
          intro xs; induction xs with
          | nil => simp
          | cons a as iha =>
              rw [List.flatMap_cons, List.map_append, List.sum_append, iha,
                List.map_cons, List.sum_cons, List.map_map]
              congr 1
              have hmul : ∀ tsL : List (List (ZMod m)),
                  (tsL.map fun ts => statePolyLin e (a.val : ZMod m) *
                    bgipTupleProdLin statePolyLin rest ts).sum =
                  statePolyLin e (a.val : ZMod m) *
                    (tsL.map fun ts => bgipTupleProdLin statePolyLin rest ts).sum := by
                intro tsL; induction tsL with
                | nil => simp
                | cons t ts' iht => simp only [List.map_cons, List.sum_cons, iht]; ring
              exact hmul _
        rw [hflat, ih]
        simp_rw [mul_one]
        exact hsum_state_one e
  have htuple_sum_lin : ∀ (v : Fin G.numV) (es : List (Fin G.numE)),
      ((allZModMTuples m es.length).map fun τ =>
        MvPolynomial.C (orientedTupleSum m G v es τ) * bgipTupleProdLin statePolyLin es τ).sum =
      (es.map fun e => MvPolynomial.C (edgeSign m G v e) * edgeLinPoly e).sum := by
    intro v es; induction es with
    | nil => simp [allZModMTuples, orientedTupleSum, bgipTupleProdLin]
    | cons e rest ih =>
        dsimp only [List.length_cons, allZModMTuples]
        have hflat : ∀ (xs : List (Fin m)),
            ((xs.flatMap fun a => (allZModMTuples m rest.length).map fun ts =>
              ((a.val : ZMod m) :: ts)).map fun τ =>
                MvPolynomial.C (orientedTupleSum m G v (e :: rest) τ) *
                  bgipTupleProdLin statePolyLin (e :: rest) τ).sum =
            (xs.map fun a =>
              MvPolynomial.C (edgeSign m G v e * (a.val : ZMod m)) *
                statePolyLin e (a.val : ZMod m) *
                ((allZModMTuples m rest.length).map fun ts =>
                  bgipTupleProdLin statePolyLin rest ts).sum +
              statePolyLin e (a.val : ZMod m) *
                ((allZModMTuples m rest.length).map fun ts =>
                  MvPolynomial.C (orientedTupleSum m G v rest ts) *
                    bgipTupleProdLin statePolyLin rest ts).sum).sum := by
          intro xs; induction xs with
          | nil => simp
          | cons a as iha =>
              rw [List.flatMap_cons, List.map_append, List.sum_append, iha,
                List.map_cons, List.sum_cons, List.map_map]
              congr 1
              have hinner : ∀ tsL : List (List (ZMod m)),
                  (tsL.map fun ts =>
                    MvPolynomial.C (edgeSign m G v e * (a.val : ZMod m) +
                      orientedTupleSum m G v rest ts) *
                    (statePolyLin e (a.val : ZMod m) *
                      bgipTupleProdLin statePolyLin rest ts)).sum =
                  MvPolynomial.C (edgeSign m G v e * (a.val : ZMod m)) *
                    statePolyLin e (a.val : ZMod m) *
                    (tsL.map fun ts => bgipTupleProdLin statePolyLin rest ts).sum +
                  statePolyLin e (a.val : ZMod m) *
                    (tsL.map fun ts => MvPolynomial.C (orientedTupleSum m G v rest ts) *
                      bgipTupleProdLin statePolyLin rest ts).sum := by
                intro tsL; induction tsL with
                | nil => simp
                | cons t ts' iht =>
                    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
                      List.map_cons, List.sum_cons, iht, map_add]
                    exact bgip_ring_pull _ _ _ _ _ _
              exact hinner _
        rw [hflat, htuple_sum_one rest, ih]
        simp_rw [mul_one]
        have hsplit_sum : ∀ (xs : List (Fin m))
            (f g : Fin m → MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m)),
            (xs.map fun a => f a + g a).sum = (xs.map f).sum + (xs.map g).sum := by
          intro xs f g; induction xs with
          | nil => simp
          | cons a as iha => simp only [List.map_cons, List.sum_cons, iha]; abel
        rw [hsplit_sum]
        have h1 : ((List.finRange m).map fun a =>
              MvPolynomial.C (edgeSign m G v e * (a.val : ZMod m)) *
                statePolyLin e (a.val : ZMod m)).sum =
            MvPolynomial.C (edgeSign m G v e) * edgeLinPoly e := by
          have hpull : ∀ (xs : List (Fin m)),
              (xs.map fun a => MvPolynomial.C (edgeSign m G v e * (a.val : ZMod m)) *
                statePolyLin e (a.val : ZMod m)).sum =
              MvPolynomial.C (edgeSign m G v e) *
                (xs.map fun a => MvPolynomial.C (a.val : ZMod m) *
                  statePolyLin e (a.val : ZMod m)).sum := by
            intro xs; induction xs with
            | nil => simp
            | cons a as iha =>
                rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, iha, map_mul]
                ring
          rw [hpull, hsum_state_lin e]
        have h2 : ((List.finRange m).map fun a =>
              statePolyLin e (a.val : ZMod m) *
                (rest.map fun e' => MvPolynomial.C (edgeSign m G v e') * edgeLinPoly e').sum).sum =
            (rest.map fun e' => MvPolynomial.C (edgeSign m G v e') * edgeLinPoly e').sum := by
          have hpull : ∀ (xs : List (Fin m)) (P : MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m)),
              (xs.map fun a => statePolyLin e (a.val : ZMod m) * P).sum =
                (xs.map fun a => statePolyLin e (a.val : ZMod m)).sum * P := by
            intro xs P; induction xs with
            | nil => simp
            | cons a as iha => simp only [List.map_cons, List.sum_cons, iha]; ring
          rw [hpull, hsum_state_one e, one_mul]
        rw [h1, h2, List.map_cons, List.sum_cons]
  -- Exact decomposition `clausePoly (forbidTuple es τ) = bgipTupleProdLin + ∑ excl * errCoeff`:
  have htuple_err : ∀ (es : List (Fin G.numE)) (τ : List (ZMod m)), τ.length = es.length →
      clausePoly (ZMod m) (forbidModMTupleClause m G es τ) -
        bgipTupleProdLin statePolyLin es τ =
      ∑ e : Fin G.numE, ∑ k₁ : Fin (m - 1), ∑ k₂ : Fin (m - 1),
        if k₁.val < k₂.val then
          bgipTupleErrCoeff statePoly statePolyLin Qst es τ e k₁ k₂ *
            (MvPolynomial.X (modMEdgeVar m G e k₁) * MvPolynomial.X (modMEdgeVar m G e k₂))
        else 0 := by
    intro es; induction es with
    | nil =>
        intro τ hlen; cases τ with
        | nil => simp [forbidModMTupleClause, clausePoly, bgipTupleProdLin, bgipTupleErrCoeff]
        | cons _ _ => simp at hlen
    | cons e₀ rest ih =>
        intro τ hlen; cases τ with
        | nil => simp at hlen
        | cons t₀ ts =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            have hcl : clausePoly (ZMod m) (forbidModMTupleClause m G (e₀ :: rest) (t₀ :: ts)) =
                statePoly e₀ t₀ * clausePoly (ZMod m) (forbidModMTupleClause m G rest ts) := by
              simp [forbidModMTupleClause, clausePoly, List.map_append, List.prod_append, statePoly]
            rw [hcl]
            dsimp only [bgipTupleProdLin, bgipTupleErrCoeff]
            have hdecomp : statePoly e₀ t₀ * clausePoly (ZMod m) (forbidModMTupleClause m G rest ts) -
                statePolyLin e₀ t₀ * bgipTupleProdLin statePolyLin rest ts =
                (statePoly e₀ t₀ - statePolyLin e₀ t₀) * bgipTupleProdLin statePolyLin rest ts +
                statePoly e₀ t₀ * (clausePoly (ZMod m) (forbidModMTupleClause m G rest ts) -
                  bgipTupleProdLin statePolyLin rest ts) := by ring
            rw [hdecomp, hQst_eq e₀ t₀, ih ts hlen, Finset.sum_mul, Finset.mul_sum]
            have h1 : (∑ k₁ : Fin (m - 1), (∑ k₂ : Fin (m - 1),
                if k₁.val < k₂.val then
                  Qst e₀ t₀ k₁ k₂ *
                    (MvPolynomial.X (modMEdgeVar m G e₀ k₁) *
                      MvPolynomial.X (modMEdgeVar m G e₀ k₂))
                else 0) * bgipTupleProdLin statePolyLin rest ts) =
                ∑ e : Fin G.numE, ∑ k₁ : Fin (m - 1), ∑ k₂ : Fin (m - 1),
                  if k₁.val < k₂.val then
                    (if e = e₀ then Qst e₀ t₀ k₁ k₂ * bgipTupleProdLin statePolyLin rest ts else 0) *
                      (MvPolynomial.X (modMEdgeVar m G e k₁) *
                        MvPolynomial.X (modMEdgeVar m G e k₂))
                  else 0 := by
              rw [Finset.sum_eq_single e₀]
              · refine Finset.sum_congr rfl fun k₁ _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun k₂ _ => ?_
                simp only [↓reduceIte]
                split_ifs <;> ring
              · intro e _ hne
                refine Finset.sum_eq_zero fun k₁ _ => Finset.sum_eq_zero fun k₂ _ => ?_
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ e₀) h
            rw [h1, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k₁ _ => ?_
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k₂ _ => ?_
            split_ifs <;> ring
  -- Degree & size bounds for `bgipTupleProdLin` and `bgipTupleErrCoeff`:
  have hdeg_sLin : ∀ e t, polyDeg (statePolyLin e t) ≤ 1 := by
    intro e t; dsimp only [statePolyLin]; split_ifs with ht
    · rw [sub_eq_add_neg]
      refine le_trans (polyDeg_add_le' _ _) (max_le (by simp [polyDeg]) ?_)
      rw [polyDeg_neg]
      have hsum_deg : ∀ (ks : List (Fin (m - 1))),
          polyDeg ((ks.map fun k =>
            (MvPolynomial.X (modMEdgeVar m G e k) : MvPolynomial _ (ZMod m))).sum) ≤ 1 := by
        intro ks; induction ks with
        | nil => simp [polyDeg]
        | cons k rest ihk =>
            rw [List.map_cons, List.sum_cons]
            exact le_trans (polyDeg_add_le' _ _) (max_le (polyDeg_X_le _) ihk)
      exact hsum_deg _
    · exact polyDeg_X_le _
  have hdeg_sPoly : ∀ e t, polyDeg (statePoly e t) ≤ m - 1 := fun e t =>
    le_trans (polyDeg_clausePoly_le (ZMod m) _) (forbidModMStateLits_length_le hm G e t)
  have hdeg_prodLin : ∀ es τ, polyDeg (bgipTupleProdLin statePolyLin es τ) ≤ es.length := by
    intro es; induction es with
    | nil => intro _; simp [bgipTupleProdLin, polyDeg]
    | cons e rest ihr =>
        intro τ; cases τ with
        | nil => simp [bgipTupleProdLin, polyDeg]
        | cons t ts =>
            dsimp only [bgipTupleProdLin]
            have h1 := polyDeg_mul_le' (statePolyLin e t) (bgipTupleProdLin statePolyLin rest ts)
            have h2 := hdeg_sLin e t
            have h3 := ihr ts
            simp only [List.length_cons]; omega
  have hdeg_err_lt : ∀ es τ e (k₁ k₂ : Fin (m - 1)), k₁.val < k₂.val →
      polyDeg (bgipTupleErrCoeff statePoly statePolyLin Qst es τ e k₁ k₂) + 2 ≤
        max 2 (es.length * (m - 1)) := by
    intro es τ e k₁ k₂ hlt
    have hm3 : 2 ≤ m - 1 := by have := k₂.isLt; omega
    induction es generalizing τ with
    | nil => simp [bgipTupleErrCoeff, polyDeg]
    | cons e₀ rest ihr =>
        cases τ with
        | nil => simp [bgipTupleErrCoeff, polyDeg]
        | cons t₀ ts =>
            dsimp only [bgipTupleErrCoeff]
            have hadd := polyDeg_add_le'
              (if e = e₀ then Qst e₀ t₀ k₁ k₂ * bgipTupleProdLin statePolyLin rest ts else 0)
              (statePoly e₀ t₀ * bgipTupleErrCoeff statePoly statePolyLin Qst rest ts e k₁ k₂)
            have hleft : polyDeg (if e = e₀ then
                Qst e₀ t₀ k₁ k₂ * bgipTupleProdLin statePolyLin rest ts else 0) + 2 ≤
                max 2 ((e₀ :: rest).length * (m - 1)) := by
              split_ifs
              · have hm1 := polyDeg_mul_le' (Qst e₀ t₀ k₁ k₂) (bgipTupleProdLin statePolyLin rest ts)
                have hq := (hQst_bd e₀ t₀ k₁ k₂).1
                have hp := hdeg_prodLin rest ts
                have hmaxq : max 2 (m - 1) = m - 1 := max_eq_right hm3
                rw [hmaxq] at hq
                have hrest_le : rest.length ≤ rest.length * (m - 1) :=
                  Nat.le_mul_of_pos_right _ (by omega)
                simp only [List.length_cons, Nat.succ_mul]
                omega
              · simp [polyDeg]
            have hright : polyDeg (statePoly e₀ t₀ *
                bgipTupleErrCoeff statePoly statePolyLin Qst rest ts e k₁ k₂) + 2 ≤
                max 2 ((e₀ :: rest).length * (m - 1)) := by
              by_cases herr0 : bgipTupleErrCoeff statePoly statePolyLin Qst rest ts e k₁ k₂ = 0
              · rw [herr0, mul_zero]; simp [polyDeg]
              · have hrpos : 1 ≤ rest.length := by
                  cases rest with
                  | nil => simp [bgipTupleErrCoeff] at herr0
                  | cons _ _ => simp
                have hge2 : 2 ≤ rest.length * (m - 1) := by nlinarith
                have hih := ihr ts
                rw [max_eq_right hge2] at hih
                have hm2 := polyDeg_mul_le' (statePoly e₀ t₀)
                  (bgipTupleErrCoeff statePoly statePolyLin Qst rest ts e k₁ k₂)
                have hs := hdeg_sPoly e₀ t₀
                simp only [List.length_cons, Nat.succ_mul]
                omega
            omega
  -- Size bounds for `bgipTupleProdLin` and `bgipTupleErrCoeff`:
  have hsz_sLin : ∀ e t, polySize (statePolyLin e t) ≤ m := by
    intro e t; dsimp only [statePolyLin]; split_ifs with ht
    · rw [sub_eq_add_neg]
      refine le_trans (polySize_add_le _ _) ?_
      rw [polySize_neg]
      have h1 : polySize (1 : MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m)) ≤ 1 := by
        simpa only [map_one] using
          polySize_C_le (R := ZMod m) (n := (m - 1) * G.numE) (1 : ZMod m)
      have hsum_sz : ∀ ks : List (Fin (m - 1)),
          polySize ((ks.map fun k =>
            (MvPolynomial.X (modMEdgeVar m G e k) : MvPolynomial _ (ZMod m))).sum) ≤ ks.length := by
        intro ks; induction ks with
        | nil => simp [polySize]
        | cons k rest ihk =>
            rw [List.map_cons, List.sum_cons, List.length_cons]
            refine le_trans (polySize_add_le _ _) ?_
            have hx : polySize (MvPolynomial.X (modMEdgeVar m G e k) :
                MvPolynomial _ (ZMod m)) ≤ 1 := by
              dsimp only [polySize]
              rw [MvPolynomial.X]
              exact le_trans (Finset.card_le_card MvPolynomial.support_monomial_subset)
                (by simp)
            omega
      have hs := hsum_sz (List.finRange (m - 1))
      rw [List.length_finRange] at hs
      omega
    · dsimp only [polySize]
      rw [MvPolynomial.X]
      exact le_trans (Finset.card_le_card MvPolynomial.support_monomial_subset) (by simp; omega)
  have hsz_sPoly : ∀ e t, polySize (statePoly e t) ≤ 2 ^ (m - 1) := fun e t =>
    le_trans (polySize_clausePoly_le (ZMod m) _)
      (Nat.pow_le_pow_right (by decide) (forbidModMStateLits_length_le hm G e t))
  have hsz_prodLin : ∀ es τ, polySize (bgipTupleProdLin statePolyLin es τ) ≤ m ^ es.length := by
    intro es; induction es with
    | nil =>
        intro _; dsimp only [bgipTupleProdLin, List.length_nil]
        rw [Nat.pow_zero]
        simpa only [map_one] using
          polySize_C_le (R := ZMod m) (n := (m - 1) * G.numE) (1 : ZMod m)
    | cons e rest ihr =>
        intro τ; cases τ with
        | nil =>
            dsimp only [bgipTupleProdLin]
            have h1 : polySize (1 : MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m)) ≤ 1 := by
              simpa only [map_one] using
                polySize_C_le (R := ZMod m) (n := (m - 1) * G.numE) (1 : ZMod m)
            exact le_trans h1 (Nat.one_le_pow _ _ (by omega))
        | cons t ts =>
            dsimp only [bgipTupleProdLin]
            have hpow : m ^ (e :: rest).length = m * m ^ rest.length := by
              rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]
            rw [hpow]
            exact le_trans (polySize_mul_le _ _) (Nat.mul_le_mul (hsz_sLin e t) (ihr ts))
  have hsz_err : ∀ es τ e k₁ k₂,
      polySize (bgipTupleErrCoeff statePoly statePolyLin Qst es τ e k₁ k₂) ≤
        es.length * (m * 2 ^ m) ^ es.length := by
    intro es; induction es with
    | nil => intro _ _ _ _; simp [bgipTupleErrCoeff, polySize]
    | cons e₀ rest ihr =>
        intro τ e k₁ k₂; cases τ with
        | nil => simp [bgipTupleErrCoeff, polySize]
        | cons t₀ ts =>
            dsimp only [bgipTupleErrCoeff]
            refine le_trans (polySize_add_le _ _) ?_
            have h1 : polySize (if e = e₀ then
                Qst e₀ t₀ k₁ k₂ * bgipTupleProdLin statePolyLin rest ts else 0) ≤
                2 ^ m * m ^ rest.length := by
              split_ifs
              · refine le_trans (polySize_mul_le _ _) ?_
                have hq := (hQst_bd e₀ t₀ k₁ k₂).2
                have h2pow : 2 ^ (m - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
                exact Nat.mul_le_mul (le_trans hq h2pow) (hsz_prodLin rest ts)
              · simp [polySize]
            have h2 : polySize (statePoly e₀ t₀ *
                bgipTupleErrCoeff statePoly statePolyLin Qst rest ts e k₁ k₂) ≤
                2 ^ m * (rest.length * (m * 2 ^ m) ^ rest.length) := by
              refine le_trans (polySize_mul_le _ _) ?_
              have h2pow : 2 ^ (m - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
              exact Nat.mul_le_mul (le_trans (hsz_sPoly e₀ t₀) h2pow) (ihr ts e k₁ k₂)
            have hm_le : m ^ rest.length ≤ (m * 2 ^ m) ^ rest.length :=
              Nat.pow_le_pow_left (Nat.le_mul_of_pos_right m (Nat.two_pow_pos m)) _
            have h1' : 2 ^ m * m ^ rest.length ≤ (m * 2 ^ m) ^ (rest.length + 1) := by
              rw [Nat.pow_succ, Nat.mul_comm ((m * 2 ^ m) ^ rest.length)]
              exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by omega)) hm_le
            have h2' : 2 ^ m * (rest.length * (m * 2 ^ m) ^ rest.length) ≤
                rest.length * (m * 2 ^ m) ^ (rest.length + 1) := by
              calc 2 ^ m * (rest.length * (m * 2 ^ m) ^ rest.length)
                  = rest.length * (2 ^ m * (m * 2 ^ m) ^ rest.length) := by ring
                _ ≤ rest.length * ((m * 2 ^ m) * (m * 2 ^ m) ^ rest.length) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
                      (Nat.le_mul_of_pos_left _ (by omega)))
                _ = rest.length * (m * 2 ^ m) ^ (rest.length + 1) := by
                    rw [Nat.pow_succ, Nat.mul_comm ((m * 2 ^ m) ^ rest.length)]
            have hrhs : (e₀ :: rest).length * (m * 2 ^ m) ^ (e₀ :: rest).length =
                (m * 2 ^ m) ^ (rest.length + 1) + rest.length * (m * 2 ^ m) ^ (rest.length + 1) := by
              rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
            rw [hrhs]
            exact Nat.add_le_add (le_trans h1 h1') (le_trans h2 h2')
  -- Assemble the explicit zero-Boolean-axiom `AlgNSRefutation (ZMod m)`:
  let filtTuples (v : Fin G.numV) : List (List (ZMod m)) :=
    (allZModMTuples m (incEdges G v).length).filter fun τ =>
      decide (orientedTupleSum m G v (incEdges G v) τ ≠ χ v)
  let vtxScalar (v : Fin G.numV) (τ : List (ZMod m)) : ZMod m :=
    invTot * (orientedTupleSum m G v (incEdges G v) τ - χ v)
  let exclMult (e : Fin G.numE) (k₁ k₂ : Fin (m - 1)) :
      MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m) :=
    ((List.finRange G.numV).map fun v =>
      ((filtTuples v).map fun τ =>
        -(MvPolynomial.C (vtxScalar v τ) *
          bgipTupleErrCoeff statePoly statePolyLin Qst (incEdges G v) τ e k₁ k₂)).sum).sum
  let exclBlock (e : Fin G.numE) : List (MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m)) :=
    (List.finRange (m - 1)).flatMap fun k₁ =>
      (List.finRange (m - 1)).filterMap fun k₂ =>
        if k₁.val < k₂.val then some (exclMult e k₁ k₂) else none
  let vtxBlock (v : Fin G.numV) : List (MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m)) :=
    (filtTuples v).map fun τ => MvPolynomial.C (vtxScalar v τ)
  let axPolys : List (MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m)) :=
    ((List.finRange G.numE).flatMap exclBlock) ++ ((List.finRange G.numV).flatMap vtxBlock)
  let cnfPolys := (modMTseitinCNF m G χ).map (clausePoly (ZMod m))
  have hexcl_blk_len : ∀ e, (exclBlock e).length = (modMEdgeExclClauses m G e).length := by
    intro e
    dsimp only [exclBlock, modMEdgeExclClauses]
    rw [List.length_flatMap, List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro k₁ _
    have hfm : ∀ (ks : List (Fin (m - 1))) {α β : Type} (f : Fin (m - 1) → α) (g : Fin (m - 1) → β),
        (ks.filterMap fun k₂ => if k₁.val < k₂.val then some (f k₂) else none).length =
        (ks.filterMap fun k₂ => if k₁.val < k₂.val then some (g k₂) else none).length := by
      intro ks _ _ f g; induction ks with
      | nil => rfl
      | cons k rest ih =>
          simp only [List.filterMap_cons]
          by_cases hlt : k₁.val < k.val
          · simp only [hlt, ↓reduceIte, List.length_cons, ih]
          · simp only [hlt, ↓reduceIte, ih]
    exact hfm _ _ _
  have hlen_excl : ((List.finRange G.numE).flatMap exclBlock).length =
      (((List.finRange G.numE).flatMap (modMEdgeExclClauses m G)).map (clausePoly (ZMod m))).length := by
    rw [List.length_map, List.length_flatMap, List.length_flatMap]
    congr 1; apply List.map_congr_left; intro e _; exact hexcl_blk_len e
  have hlen_vtx : ((List.finRange G.numV).flatMap vtxBlock).length =
      (((List.finRange G.numV).flatMap fun v =>
        modMVertexClauses m G v (χ v)).map (clausePoly (ZMod m))).length := by
    rw [List.length_map, List.length_flatMap, List.length_flatMap]
    congr 1; apply List.map_congr_left; intro v _
    simp [vtxBlock, modMVertexClauses, filtTuples]
  have haxLen : axPolys.length = cnfPolys.length := by
    dsimp only [axPolys, cnfPolys, modMTseitinCNF]
    rw [List.length_append, List.map_append, List.length_append, hlen_excl, hlen_vtx]
  -- Zip-sum helper:
  have hfin_zip : ∀ {α : Type} (F : MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m) →
      MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m) → α) [AddCommMonoid α]
      (xs ys : List (MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m))) (hl : xs.length = ys.length),
      (∑ j : Fin ys.length, F (xs[j.val]'(by rw [hl]; exact j.isLt)) ys[j.val]) =
        ((xs.zip ys).map fun p => F p.1 p.2).sum := by
    intro α F _ xs ys hl
    induction xs generalizing ys with
    | nil =>
        cases ys with
        | nil => simp
        | cons _ _ => simp at hl
    | cons x xs ih =>
        cases ys with
        | nil => simp at hl
        | cons y ys =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
            let xs' := x :: xs
            let ys' := y :: ys
            have hstep : (∑ j : Fin ys'.length,
                F (xs'[j.val]'(by simp only [xs', ys', List.length_cons, hl]; exact j.isLt))
                  ys'[j.val]) =
                F x y + ∑ j : Fin ys.length,
                  F (xs[j.val]'(by rw [hl]; exact j.isLt)) ys[j.val] := by
              change (∑ j : Fin (ys.length + 1),
                F (xs'[j.val]'(by simp only [xs', List.length_cons, hl]; exact j.isLt))
                  ys'[j.val]) = _
              rw [Fin.sum_univ_succ]
              rfl
            rw [hstep, List.zip_cons_cons, List.map_cons, List.sum_cons, ih ys hl]
  -- Evaluate the exclusion block dot-product:
  have hexcl_val :
      ((((List.finRange G.numE).flatMap exclBlock).zip
        (((List.finRange G.numE).flatMap (modMEdgeExclClauses m G)).map (clausePoly (ZMod m)))).map
          fun p => p.1 * p.2).sum =
      ∑ e : Fin G.numE, ∑ k₁ : Fin (m - 1), ∑ k₂ : Fin (m - 1),
        if k₁.val < k₂.val then
          exclMult e k₁ k₂ *
            (MvPolynomial.X (modMEdgeVar m G e k₁) * MvPolynomial.X (modMEdgeVar m G e k₂))
        else 0 := by
    have hzip_flat : ∀ {α : Type} (xs : List α)
        (f g : α → List (MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m))),
        (∀ a ∈ xs, (f a).length = (g a).length) →
        (((xs.flatMap f).zip (xs.flatMap g)).map fun p => p.1 * p.2).sum =
          (xs.map fun a => (((f a).zip (g a)).map fun p => p.1 * p.2).sum).sum := by
      intro α xs f g hlen; induction xs with
      | nil => simp
      | cons a as ih =>
          rw [List.flatMap_cons, List.flatMap_cons,
            List.zip_append (hlen a List.mem_cons_self), List.map_append, List.sum_append,
            ih (fun b hb => hlen b (List.mem_cons_of_mem _ hb)), List.map_cons, List.sum_cons]
    rw [List.map_flatMap, hzip_flat (List.finRange G.numE) exclBlock
        (fun e => (modMEdgeExclClauses m G e).map (clausePoly (ZMod m)))
        (fun e _ => by rw [List.length_map, hexcl_blk_len e]), ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [exclBlock, modMEdgeExclClauses]
    rw [List.map_flatMap, hzip_flat (List.finRange (m - 1)) _ _ (fun k₁ _ => by
        rw [List.length_map]
        have hfm : ∀ (ks : List (Fin (m - 1))) {α β : Type} (f : Fin (m - 1) → α)
            (g : Fin (m - 1) → β),
            (ks.filterMap fun k₂ => if k₁.val < k₂.val then some (f k₂) else none).length =
            (ks.filterMap fun k₂ => if k₁.val < k₂.val then some (g k₂) else none).length := by
          intro ks _ _ f g; induction ks with
          | nil => rfl
          | cons k rest ih =>
              simp only [List.filterMap_cons]
              by_cases hlt : k₁.val < k.val
              · simp only [hlt, ↓reduceIte, List.length_cons, ih]
              · simp only [hlt, ↓reduceIte, ih]
        exact hfm _ _ _), ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    have hfm_zip : ∀ (ks : List (Fin (m - 1))),
        (((ks.filterMap fun k₂ => if k₁.val < k₂.val then some (exclMult e k₁ k₂) else none).zip
          ((ks.filterMap fun k₂ => if k₁.val < k₂.val then
              some ([⟨modMEdgeVar m G e k₁, false⟩, ⟨modMEdgeVar m G e k₂, false⟩] : Clause _)
            else none).map (clausePoly (ZMod m)))).map fun p => p.1 * p.2).sum =
        (ks.map fun k₂ =>
          if k₁.val < k₂.val then
            exclMult e k₁ k₂ *
              (MvPolynomial.X (modMEdgeVar m G e k₁) * MvPolynomial.X (modMEdgeVar m G e k₂))
          else 0).sum := by
      intro ks; induction ks with
      | nil => simp
      | cons k₂ rest ih =>
          simp only [List.filterMap_cons]
          by_cases hlt : k₁.val < k₂.val
          · simp only [hlt, ↓reduceIte, List.map_cons, List.zip_cons_cons, List.sum_cons, ih]
            simp [clausePoly, litPoly]
          · simp only [hlt, ↓reduceIte, List.map_cons, List.sum_cons, zero_add, ih]
    rw [hfm_zip, ← Fin.sum_univ_def]
  -- Evaluate the vertex block dot-product:
  have hvtx_val :
      ((((List.finRange G.numV).flatMap vtxBlock).zip
        (((List.finRange G.numV).flatMap fun v =>
          modMVertexClauses m G v (χ v)).map (clausePoly (ZMod m)))).map
          fun p => p.1 * p.2).sum =
      1 - ∑ e : Fin G.numE, ∑ k₁ : Fin (m - 1), ∑ k₂ : Fin (m - 1),
        if k₁.val < k₂.val then
          exclMult e k₁ k₂ *
            (MvPolynomial.X (modMEdgeVar m G e k₁) * MvPolynomial.X (modMEdgeVar m G e k₂))
        else 0 := by
    have hzip_flat : ∀ {α : Type} (xs : List α)
        (f g : α → List (MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m))),
        (∀ a ∈ xs, (f a).length = (g a).length) →
        (((xs.flatMap f).zip (xs.flatMap g)).map fun p => p.1 * p.2).sum =
          (xs.map fun a => (((f a).zip (g a)).map fun p => p.1 * p.2).sum).sum := by
      intro α xs f g hlen; induction xs with
      | nil => simp
      | cons a as ih =>
          rw [List.flatMap_cons, List.flatMap_cons,
            List.zip_append (hlen a List.mem_cons_self), List.map_append, List.sum_append,
            ih (fun b hb => hlen b (List.mem_cons_of_mem _ hb)), List.map_cons, List.sum_cons]
    rw [List.map_flatMap, hzip_flat (List.finRange G.numV) vtxBlock
        (fun v => (modMVertexClauses m G v (χ v)).map (clausePoly (ZMod m)))
        (fun v _ => by simp [vtxBlock, modMVertexClauses, filtTuples])]
    have hzip_map : ∀ (v : Fin G.numV),
        (((vtxBlock v).zip ((modMVertexClauses m G v (χ v)).map (clausePoly (ZMod m)))).map
          fun p => p.1 * p.2).sum =
        ((filtTuples v).map fun τ =>
          MvPolynomial.C (vtxScalar v τ) *
            clausePoly (ZMod m) (forbidModMTupleClause m G (incEdges G v) τ)).sum := by
      intro v
      dsimp only [vtxBlock, modMVertexClauses]
      rw [List.map_map]
      have hzm : ∀ {α : Type} (xs : List α)
          (f g : α → MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m)),
          (((xs.map f).zip (xs.map g)).map fun p => p.1 * p.2).sum =
            (xs.map fun x => f x * g x).sum := by
        intro α xs f g; induction xs with
        | nil => simp
        | cons x xs ih => simp [ih]
      exact hzm (filtTuples v) _ _
    rw [List.map_congr_left fun v _ => hzip_map v]
    -- Per-vertex decomposition:
    have hvtx_i : ∀ v : Fin G.numV,
        ((filtTuples v).map fun τ =>
          MvPolynomial.C (vtxScalar v τ) *
            clausePoly (ZMod m) (forbidModMTupleClause m G (incEdges G v) τ)).sum =
        MvPolynomial.C invTot *
          (((incEdges G v).map fun e => MvPolynomial.C (edgeSign m G v e) * edgeLinPoly e).sum -
            MvPolynomial.C (χ v)) +
        ∑ e : Fin G.numE, ∑ k₁ : Fin (m - 1), ∑ k₂ : Fin (m - 1),
          if k₁.val < k₂.val then
            ((filtTuples v).map fun τ =>
              MvPolynomial.C (vtxScalar v τ) *
                bgipTupleErrCoeff statePoly statePolyLin Qst (incEdges G v) τ e k₁ k₂).sum *
              (MvPolynomial.X (modMEdgeVar m G e k₁) * MvPolynomial.X (modMEdgeVar m G e k₂))
          else 0 := by
      intro v
      have hterm : ∀ τ ∈ filtTuples v,
          MvPolynomial.C (vtxScalar v τ) *
            clausePoly (ZMod m) (forbidModMTupleClause m G (incEdges G v) τ) =
          MvPolynomial.C (vtxScalar v τ) * bgipTupleProdLin statePolyLin (incEdges G v) τ +
          ∑ e : Fin G.numE, ∑ k₁ : Fin (m - 1), ∑ k₂ : Fin (m - 1),
            if k₁.val < k₂.val then
              (MvPolynomial.C (vtxScalar v τ) *
                bgipTupleErrCoeff statePoly statePolyLin Qst (incEdges G v) τ e k₁ k₂) *
                (MvPolynomial.X (modMEdgeVar m G e k₁) * MvPolynomial.X (modMEdgeVar m G e k₂))
            else 0 := by
        intro τ hτ
        have hlen := (mem_allZModMTuples_iff m _ τ).mp (List.mem_filter.mp hτ).1
        have herr := htuple_err (incEdges G v) τ hlen
        have hcl_eq : clausePoly (ZMod m) (forbidModMTupleClause m G (incEdges G v) τ) =
            bgipTupleProdLin statePolyLin (incEdges G v) τ +
            ∑ e : Fin G.numE, ∑ k₁ : Fin (m - 1), ∑ k₂ : Fin (m - 1),
              if k₁.val < k₂.val then
                bgipTupleErrCoeff statePoly statePolyLin Qst (incEdges G v) τ e k₁ k₂ *
                  (MvPolynomial.X (modMEdgeVar m G e k₁) * MvPolynomial.X (modMEdgeVar m G e k₂))
              else 0 := eq_add_of_sub_eq' herr
        rw [hcl_eq, mul_add]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        split_ifs <;> ring
      rw [List.map_congr_left hterm]
      have hadd_l : ∀ (ts : List (List (ZMod m)))
          (f g : List (ZMod m) → MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m)),
          (ts.map fun τ => f τ + g τ).sum = (ts.map f).sum + (ts.map g).sum := by
        intro ts f g; induction ts with
        | nil => simp
        | cons t ts' ih => simp only [List.map_cons, List.sum_cons, ih]; abel
      rw [hadd_l]
      congr 1
      · -- Extend sum from `filtTuples v` to `allZModMTuples` (dropped terms have `vtxScalar = 0`):
        have hfilt_eq : ∀ ts : List (List (ZMod m)),
            ((ts.filter fun τ => decide (orientedTupleSum m G v (incEdges G v) τ ≠ χ v)).map
              fun τ => MvPolynomial.C (vtxScalar v τ) *
                bgipTupleProdLin statePolyLin (incEdges G v) τ).sum =
            (ts.map fun τ => MvPolynomial.C (vtxScalar v τ) *
              bgipTupleProdLin statePolyLin (incEdges G v) τ).sum := by
          intro ts; induction ts with
          | nil => simp
          | cons t ts' ih =>
              rw [List.filter_cons]
              by_cases hne : orientedTupleSum m G v (incEdges G v) t ≠ χ v
              · simp only [decide_eq_true hne, ↓reduceIte, List.map_cons, List.sum_cons, ih]
              · have heq : orientedTupleSum m G v (incEdges G v) t = χ v := not_ne_iff.mp hne
                have hdec : decide (orientedTupleSum m G v (incEdges G v) t ≠ χ v) = false :=
                  decide_eq_false (not_not.mpr heq)
                have hsc0 : vtxScalar v t = 0 := by simp [vtxScalar, heq]
                simp only [hdec, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
                  hsc0, map_zero, zero_mul, zero_add, ih]
        rw [hfilt_eq]
        have hlin_comb : ∀ ts : List (List (ZMod m)),
            (ts.map fun τ => MvPolynomial.C (vtxScalar v τ) *
              bgipTupleProdLin statePolyLin (incEdges G v) τ).sum =
            MvPolynomial.C invTot *
              ((ts.map fun τ => MvPolynomial.C (orientedTupleSum m G v (incEdges G v) τ) *
                bgipTupleProdLin statePolyLin (incEdges G v) τ).sum -
               MvPolynomial.C (χ v) *
                (ts.map fun τ => bgipTupleProdLin statePolyLin (incEdges G v) τ).sum) := by
          intro ts; induction ts with
          | nil => simp
          | cons t ts' ih =>
              rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
                List.map_cons, List.sum_cons, ih]
              dsimp only [vtxScalar]
              rw [map_mul, map_sub]
              exact bgip_ring_vtx _ _ _ _ _ _
        rw [hlin_comb, htuple_sum_lin v (incEdges G v), htuple_sum_one (incEdges G v), mul_one]
      · have hswap : ∀ ts : List (List (ZMod m)),
            (ts.map fun τ => ∑ e : Fin G.numE, ∑ k₁ : Fin (m - 1), ∑ k₂ : Fin (m - 1),
              if k₁.val < k₂.val then
                (MvPolynomial.C (vtxScalar v τ) *
                  bgipTupleErrCoeff statePoly statePolyLin Qst (incEdges G v) τ e k₁ k₂) *
                  (MvPolynomial.X (modMEdgeVar m G e k₁) * MvPolynomial.X (modMEdgeVar m G e k₂))
              else 0).sum =
            ∑ e : Fin G.numE, ∑ k₁ : Fin (m - 1), ∑ k₂ : Fin (m - 1),
              if k₁.val < k₂.val then
                (ts.map fun τ => MvPolynomial.C (vtxScalar v τ) *
                  bgipTupleErrCoeff statePoly statePolyLin Qst (incEdges G v) τ e k₁ k₂).sum *
                  (MvPolynomial.X (modMEdgeVar m G e k₁) * MvPolynomial.X (modMEdgeVar m G e k₂))
              else 0 := by
          intro ts; induction ts with
          | nil => simp
          | cons t ts' ih =>
              simp only [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k₁ _ =>
                Finset.sum_congr rfl fun k₂ _ => ?_
              split_ifs
              · rw [add_mul]
              · rw [add_zero]
        exact hswap (filtTuples v)
    rw [List.map_congr_left fun v _ => hvtx_i v]
    have hadd_v : ∀ (vs : List (Fin G.numV))
        (f g : Fin G.numV → MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m)),
        (vs.map fun v => f v + g v).sum = (vs.map f).sum + (vs.map g).sum := by
      intro vs f g; induction vs with
      | nil => simp
      | cons v vs' ih => simp only [List.map_cons, List.sum_cons, ih]; abel
    rw [hadd_v]
    -- Linear sum over all vertices equals `1`:
    have hlin_one : ((List.finRange G.numV).map fun v =>
        MvPolynomial.C invTot *
          (((incEdges G v).map fun e => MvPolynomial.C (edgeSign m G v e) * edgeLinPoly e).sum -
            MvPolynomial.C (χ v))).sum = 1 := by
      rw [← Fin.sum_univ_def, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have hedge_zero : (∑ v : Fin G.numV,
          ((incEdges G v).map fun e => MvPolynomial.C (edgeSign m G v e) * edgeLinPoly e).sum) = 0 := by
        have hrew : ∀ v : Fin G.numV,
            ((incEdges G v).map fun e => MvPolynomial.C (edgeSign m G v e) * edgeLinPoly e).sum =
            ∑ e : Fin G.numE, MvPolynomial.C (edgeSign m G v e) * edgeLinPoly e := by
          intro v
          rw [← List.sum_toFinset _ (incEdges_nodup G v)]
          refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
          rw [List.mem_toFinset] at he
          rw [edgeSign_eq_zero_of_not_mem m G he, map_zero, zero_mul]
        simp_rw [hrew]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun e _ => ?_
        rw [← Finset.sum_mul, ← map_sum, sum_edgeSign_eq_zero, map_zero, zero_mul]
      rw [hedge_zero, zero_sub, ← map_sum, mul_neg, ← map_mul]
      change -(MvPolynomial.C (invTot * totalChargeModM G χ)) = 1
      rw [hinvTot, map_neg, map_one, neg_neg]
    -- Error sum over all vertices equals `-exclPart`:
    have herr_neg :
        ((List.finRange G.numV).map fun v =>
          ∑ e : Fin G.numE, ∑ k₁ : Fin (m - 1), ∑ k₂ : Fin (m - 1),
            if k₁.val < k₂.val then
              ((filtTuples v).map fun τ => MvPolynomial.C (vtxScalar v τ) *
                bgipTupleErrCoeff statePoly statePolyLin Qst (incEdges G v) τ e k₁ k₂).sum *
                (MvPolynomial.X (modMEdgeVar m G e k₁) * MvPolynomial.X (modMEdgeVar m G e k₂))
            else 0).sum =
        -(∑ e : Fin G.numE, ∑ k₁ : Fin (m - 1), ∑ k₂ : Fin (m - 1),
          if k₁.val < k₂.val then
            exclMult e k₁ k₂ *
              (MvPolynomial.X (modMEdgeVar m G e k₁) * MvPolynomial.X (modMEdgeVar m G e k₂))
          else 0) := by
      have hswap : ∀ vs : List (Fin G.numV),
          (vs.map fun v => ∑ e : Fin G.numE, ∑ k₁ : Fin (m - 1), ∑ k₂ : Fin (m - 1),
            if k₁.val < k₂.val then
              ((filtTuples v).map fun τ => MvPolynomial.C (vtxScalar v τ) *
                bgipTupleErrCoeff statePoly statePolyLin Qst (incEdges G v) τ e k₁ k₂).sum *
                (MvPolynomial.X (modMEdgeVar m G e k₁) * MvPolynomial.X (modMEdgeVar m G e k₂))
            else 0).sum =
          -(∑ e : Fin G.numE, ∑ k₁ : Fin (m - 1), ∑ k₂ : Fin (m - 1),
            if k₁.val < k₂.val then
              (vs.map fun v => ((filtTuples v).map fun τ =>
                -(MvPolynomial.C (vtxScalar v τ) *
                  bgipTupleErrCoeff statePoly statePolyLin Qst (incEdges G v) τ e k₁ k₂)).sum).sum *
                (MvPolynomial.X (modMEdgeVar m G e k₁) * MvPolynomial.X (modMEdgeVar m G e k₂))
            else 0) := by
        intro vs; induction vs with
        | nil => simp
        | cons v rest ih =>
            have hneg_l : ∀ (ts : List (List (ZMod m)))
                (f : List (ZMod m) → MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m)),
                (ts.map fun τ => -(f τ)).sum = -(ts.map f).sum := by
              intro ts f; induction ts with
              | nil => simp
              | cons t ts' iht => simp only [List.map_cons, List.sum_cons, iht]; ring
            simp only [List.map_cons, List.sum_cons, ih]
            rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k₁ _ => ?_
            rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k₂ _ => ?_
            split_ifs
            · rw [hneg_l]; ring
            · simp
      exact hswap (List.finRange G.numV)
    rw [hlin_one, herr_neg, sub_eq_add_neg]
  have hsum_eq :
      (∑ j : Fin cnfPolys.length,
        (axPolys[j.val]'(by rw [haxLen]; exact j.isLt)) * cnfPolys[j.val]) +
      (∑ i : Fin ((m - 1) * G.numE),
        (0 : MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m)) *
          (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 1 := by
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    rw [hfin_zip (fun p f => p * f) axPolys cnfPolys haxLen]
    dsimp only [axPolys, cnfPolys, modMTseitinCNF]
    rw [List.map_append, List.zip_append hlen_excl, List.map_append, List.sum_append,
      hexcl_val, hvtx_val]
    ring
  let π : AlgNSRefutation (ZMod m) cnfPolys := ⟨axPolys, haxLen, fun _ => 0, hsum_eq⟩
  -- Degree bound `π.deg ≤ max 2 (Δ * (m - 1))`:
  have hpolyDeg_lsum : ∀ (ps : List (MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m))) (B : Nat),
      (∀ p ∈ ps, polyDeg p ≤ B) → polyDeg ps.sum ≤ B := by
    intro ps B hps; induction ps with
    | nil => simp [polyDeg]
    | cons p rest ih =>
        rw [List.sum_cons]
        exact le_trans (polyDeg_add_le' p rest.sum)
          (max_le (hps p List.mem_cons_self) (ih fun q hq => hps q (List.mem_cons_of_mem _ hq)))
  have hexcl_deg : ∀ e (k₁ k₂ : Fin (m - 1)), k₁.val < k₂.val →
      polyDeg (exclMult e k₁ k₂) + 2 ≤ max 2 (Δ * (m - 1)) := by
    intro e k₁ k₂ hlt
    have hdeg_le : polyDeg (exclMult e k₁ k₂) ≤ max 2 (Δ * (m - 1)) - 2 := by
      dsimp only [exclMult]
      refine hpolyDeg_lsum _ _ fun x hx => ?_
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
      refine hpolyDeg_lsum _ _ fun y hy => ?_
      obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hy
      rw [polyDeg_neg]
      have hm1 := polyDeg_mul_le' (MvPolynomial.C (vtxScalar v τ))
        (bgipTupleErrCoeff statePoly statePolyLin Qst (incEdges G v) τ e k₁ k₂)
      rw [polyDeg_C_eq_zero', zero_add] at hm1
      have h2 := hdeg_err_lt (incEdges G v) τ e k₁ k₂ hlt
      have h3 : max 2 ((incEdges G v).length * (m - 1)) ≤ max 2 (Δ * (m - 1)) :=
        max_le_max_left 2 (Nat.mul_le_mul_right _ (hΔ v))
      omega
    omega
  have hπ_deg : π.deg ≤ max 2 (Δ * (m - 1)) := by
    unfold AlgNSRefutation.deg
    refine max_le (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun _ _ => by simp [π])
    dsimp only [π]
    split_ifs with h0
    · exact Nat.zero_le _
    · have hidx_lt : j.val < cnfPolys.length := j.isLt
      let L_ex := ((List.finRange G.numE).flatMap (modMEdgeExclClauses m G)).map (clausePoly (ZMod m))
      let L_vx := ((List.finRange G.numV).flatMap fun v =>
        modMVertexClauses m G v (χ v)).map (clausePoly (ZMod m))
      let L_all := L_ex ++ L_vx
      have hcnf_eq : cnfPolys = L_all := by
        dsimp only [cnfPolys, modMTseitinCNF, L_all, L_ex, L_vx]
        exact List.map_append
      by_cases hleft : j.val < ((List.finRange G.numE).flatMap exclBlock).length
      · have hp_mem : axPolys[j.val]'(by rw [haxLen]; exact hidx_lt) ∈
            (List.finRange G.numE).flatMap exclBlock := by
          dsimp only [axPolys]
          rw [List.getElem_append_left hleft]
          exact List.getElem_mem hleft
        have hf_mem : cnfPolys[j.val] ∈ L_ex := by
          have h1 : j.val < L_ex.length := by rw [← hlen_excl]; exact hleft
          have hget : cnfPolys[j.val] = L_all[j.val]'(by rw [← hcnf_eq]; exact hidx_lt) := by
            congr 1
          rw [hget]
          dsimp only [L_all]
          rw [List.getElem_append_left h1]
          exact List.getElem_mem h1
        obtain ⟨e, _, he⟩ := List.mem_flatMap.mp hp_mem
        obtain ⟨k₁, _, hk1⟩ := List.mem_flatMap.mp he
        obtain ⟨k₂, _, hk2⟩ := List.mem_filterMap.mp hk1
        have hp_deg : polyDeg (axPolys[j.val]'(by rw [haxLen]; exact hidx_lt)) + 2 ≤
            max 2 (Δ * (m - 1)) := by
          by_cases hlt : k₁.val < k₂.val
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at hk2
            rw [← hk2]; exact hexcl_deg e k₁ k₂ hlt
          · simp [hlt] at hk2
        obtain ⟨c, hc, hce⟩ := List.mem_map.mp hf_mem
        obtain ⟨e', _, he'⟩ := List.mem_flatMap.mp hc
        obtain ⟨a₁, _, ha1⟩ := List.mem_flatMap.mp he'
        obtain ⟨a₂, _, ha2⟩ := List.mem_filterMap.mp ha1
        have hf_deg : polyDeg cnfPolys[j.val] ≤ 2 := by
          by_cases hlt : a₁.val < a₂.val
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at ha2
            rw [← hce, ← ha2]
            exact le_trans (polyDeg_clausePoly_le (ZMod m) _) (by simp)
          · simp [hlt] at ha2
        omega
      · have hp_mem : axPolys[j.val]'(by rw [haxLen]; exact hidx_lt) ∈
            (List.finRange G.numV).flatMap vtxBlock := by
          dsimp only [axPolys]
          rw [List.getElem_append_right (Nat.le_of_not_lt hleft)]
          exact List.getElem_mem (by
            have htot : axPolys.length = ((List.finRange G.numE).flatMap exclBlock).length +
                ((List.finRange G.numV).flatMap vtxBlock).length := List.length_append
            omega)
        have hf_mem : cnfPolys[j.val] ∈ L_vx := by
          have hge : L_ex.length ≤ j.val := by rw [← hlen_excl]; exact Nat.le_of_not_lt hleft
          have hget : cnfPolys[j.val] = L_all[j.val]'(by rw [← hcnf_eq]; exact hidx_lt) := by
            congr 1
          rw [hget]
          dsimp only [L_all]
          rw [List.getElem_append_right hge]
          exact List.getElem_mem (by
            have htot : cnfPolys.length = L_ex.length + L_vx.length := by
              rw [hcnf_eq]; exact List.length_append
            omega)
        obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hp_mem
        obtain ⟨τ, _, hτ⟩ := List.mem_map.mp hv
        have hp_deg : polyDeg (axPolys[j.val]'(by rw [haxLen]; exact hidx_lt)) = 0 := by
          rw [← hτ]; exact polyDeg_C_eq_zero' _
        obtain ⟨c, hc, hce⟩ := List.mem_map.mp hf_mem
        have hc_in : c ∈ modMTseitinCNF m G χ := List.mem_append_right _ hc
        have hf_deg : polyDeg cnfPolys[j.val] ≤ max 2 (Δ * (m - 1)) := by
          rw [← hce]
          exact le_trans (polyDeg_clausePoly_le (ZMod m) c)
            ((modMTseitinCNF_props hm G χ Δ hΔ).1 c hc_in)
        omega
  -- Size bound for `π`:
  have hpoly_lsum : ∀ ps : List (MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m)),
      polySize ps.sum ≤ (ps.map polySize).sum := by
    intro ps; induction ps with
    | nil => simp [polySize]
    | cons p rest ih =>
        rw [List.sum_cons, List.map_cons, List.sum_cons]
        exact le_trans (polySize_add_le p rest.sum) (Nat.add_le_add_left ih _)
  have hexcl_sz_bd : ∀ e k₁ k₂,
      polySize (exclMult e k₁ k₂) ≤ G.numV * m ^ Δ * (Δ * (m * 2 ^ m) ^ Δ) := by
    intro e k₁ k₂
    dsimp only [exclMult]
    refine le_trans (hpoly_lsum _) ?_
    have hper_v : ∀ x ∈ (List.finRange G.numV).map (fun v => polySize ((filtTuples v).map fun τ =>
        -(MvPolynomial.C (vtxScalar v τ) *
          bgipTupleErrCoeff statePoly statePolyLin Qst (incEdges G v) τ e k₁ k₂)).sum),
        x ≤ m ^ Δ * (Δ * (m * 2 ^ m) ^ Δ) := by
      intro x hx; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
      refine le_trans (hpoly_lsum _) ?_
      have hper_t : ∀ y ∈ ((filtTuples v).map fun τ =>
          polySize (-(MvPolynomial.C (vtxScalar v τ) *
            bgipTupleErrCoeff statePoly statePolyLin Qst (incEdges G v) τ e k₁ k₂))),
          y ≤ Δ * (m * 2 ^ m) ^ Δ := by
        intro y hy; obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hy
        rw [polySize_neg]
        refine le_trans (polySize_mul_le _ _) ?_
        have h1 := polySize_C_le (R := ZMod m) (n := (m - 1) * G.numE) (vtxScalar v τ)
        have h2 := hsz_err (incEdges G v) τ e k₁ k₂
        have h3 : (incEdges G v).length * (m * 2 ^ m) ^ (incEdges G v).length ≤
            Δ * (m * 2 ^ m) ^ Δ :=
          Nat.mul_le_mul (hΔ v) (Nat.pow_le_pow_right (by positivity) (hΔ v))
        calc polySize (MvPolynomial.C (vtxScalar v τ) : MvPolynomial _ (ZMod m)) * _
            ≤ 1 * (Δ * (m * 2 ^ m) ^ Δ) := Nat.mul_le_mul h1 (le_trans h2 h3)
          _ = Δ * (m * 2 ^ m) ^ Δ := Nat.one_mul _
      rw [List.map_map]; dsimp only [Function.comp_def]
      have hs := List.sum_le_length_nsmul _ (Δ * (m * 2 ^ m) ^ Δ) hper_t
      rw [List.length_map, smul_eq_mul] at hs
      have hflen : (filtTuples v).length ≤ m ^ Δ := by
        refine le_trans (List.length_filter_le _ _) ?_
        rw [allZModMTuples_length]
        exact Nat.pow_le_pow_right (by omega) (hΔ v)
      exact le_trans hs (Nat.mul_le_mul_right _ hflen)
    rw [List.map_map]; dsimp only [Function.comp_def]
    have hs := List.sum_le_length_nsmul _ (m ^ Δ * (Δ * (m * 2 ^ m) ^ Δ)) hper_v
    rw [List.length_map, List.length_finRange, smul_eq_mul] at hs
    exact le_trans hs (le_of_eq (by ring))
  have hπ_size : π.size ≤
      G.numE * (m - 1) ^ 2 * (G.numV * m ^ Δ * (Δ * (m * 2 ^ m) ^ Δ) * 4) +
        G.numV * m ^ Δ * 2 ^ (Δ * (m - 1)) + 1 := by
    dsimp only [AlgNSRefutation.size, π]
    have hbool0 : (∑ i : Fin ((m - 1) * G.numE),
        polySize (0 : MvPolynomial (Fin ((m - 1) * G.numE)) (ZMod m)) * 2) = 0 := by
      simp [polySize]
    rw [hbool0, add_zero, hfin_zip (fun p f => polySize p * polySize f) axPolys cnfPolys haxLen]
    dsimp only [axPolys, cnfPolys, modMTseitinCNF]
    rw [List.map_append, List.zip_append hlen_excl, List.map_append, List.sum_append]
    have hexcl_zip :
        ((((List.finRange G.numE).flatMap exclBlock).zip
          (((List.finRange G.numE).flatMap (modMEdgeExclClauses m G)).map (clausePoly (ZMod m)))).map
            fun p => polySize p.1 * polySize p.2).sum ≤
        G.numE * (m - 1) ^ 2 * (G.numV * m ^ Δ * (Δ * (m * 2 ^ m) ^ Δ) * 4) := by
      have hmem : ∀ x ∈ ((((List.finRange G.numE).flatMap exclBlock).zip
          (((List.finRange G.numE).flatMap (modMEdgeExclClauses m G)).map (clausePoly (ZMod m)))).map
            fun p => polySize p.1 * polySize p.2),
          x ≤ G.numV * m ^ Δ * (Δ * (m * 2 ^ m) ^ Δ) * 4 := by
        intro x hx; obtain ⟨⟨p₁, p₂⟩, hzip, rfl⟩ := List.mem_map.mp hx
        obtain ⟨e, _, he1⟩ := List.mem_flatMap.mp (List.of_mem_zip hzip).1
        obtain ⟨k₁, _, hk1⟩ := List.mem_flatMap.mp he1
        obtain ⟨k₂, _, hk2⟩ := List.mem_filterMap.mp hk1
        have h1 : polySize p₁ ≤ G.numV * m ^ Δ * (Δ * (m * 2 ^ m) ^ Δ) := by
          by_cases hlt : k₁.val < k₂.val
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at hk2; subst hk2
            exact hexcl_sz_bd e k₁ k₂
          · simp [hlt] at hk2
        obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp (List.of_mem_zip hzip).2
        obtain ⟨e', _, he2⟩ := List.mem_flatMap.mp hcl
        obtain ⟨a₁, _, ha1⟩ := List.mem_flatMap.mp he2
        obtain ⟨a₂, _, ha2⟩ := List.mem_filterMap.mp ha1
        have h2 : polySize (clausePoly (ZMod m) cl) ≤ 4 := by
          by_cases hlt : a₁.val < a₂.val
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at ha2; subst ha2
            exact le_trans (polySize_clausePoly_le (ZMod m) _) (by norm_num)
          · simp [hlt] at ha2
        exact Nat.mul_le_mul h1 h2
      have hs := List.sum_le_length_nsmul _ (G.numV * m ^ Δ * (Δ * (m * 2 ^ m) ^ Δ) * 4) hmem
      rw [List.length_map, List.length_zip, hlen_excl, min_self, ← hlen_excl, smul_eq_mul] at hs
      have hlen_le : ((List.finRange G.numE).flatMap exclBlock).length ≤ G.numE * (m - 1) ^ 2 := by
        rw [List.length_flatMap]
        have hper : ∀ y ∈ (List.finRange G.numE).map (fun e => (exclBlock e).length),
            y ≤ (m - 1) ^ 2 := by
          intro y hy; obtain ⟨e, _, rfl⟩ := List.mem_map.mp hy
          rw [hexcl_blk_len e]; dsimp only [modMEdgeExclClauses]; rw [List.length_flatMap]
          have h1 : ∀ z ∈ (List.finRange (m - 1)).map (fun k₁ =>
              ((List.finRange (m - 1)).filterMap fun k₂ =>
                if k₁.val < k₂.val then
                  some ([⟨modMEdgeVar m G e k₁, false⟩, ⟨modMEdgeVar m G e k₂, false⟩] : Clause _)
                else none).length), z ≤ m - 1 := by
            intro z hz; obtain ⟨k₁, _, rfl⟩ := List.mem_map.mp hz
            exact le_trans (List.length_filterMap_le _ _) (by simp)
          have hsum := List.sum_le_length_nsmul _ (m - 1) h1
          rw [List.length_map, List.length_finRange, smul_eq_mul, ← Nat.pow_two] at hsum
          exact hsum
        have hsum := List.sum_le_length_nsmul _ ((m - 1) ^ 2) hper
        rw [List.length_map, List.length_finRange, smul_eq_mul] at hsum
        exact hsum
      exact le_trans hs (Nat.mul_le_mul_right _ hlen_le)
    have hvtx_zip :
        ((((List.finRange G.numV).flatMap vtxBlock).zip
          (((List.finRange G.numV).flatMap fun v =>
            modMVertexClauses m G v (χ v)).map (clausePoly (ZMod m)))).map
            fun p => polySize p.1 * polySize p.2).sum ≤
        G.numV * m ^ Δ * 2 ^ (Δ * (m - 1)) := by
      have hmem : ∀ x ∈ ((((List.finRange G.numV).flatMap vtxBlock).zip
          (((List.finRange G.numV).flatMap fun v =>
            modMVertexClauses m G v (χ v)).map (clausePoly (ZMod m)))).map
            fun p => polySize p.1 * polySize p.2),
          x ≤ 2 ^ (Δ * (m - 1)) := by
        intro x hx; obtain ⟨⟨p₁, p₂⟩, hzip, rfl⟩ := List.mem_map.mp hx
        obtain ⟨v, _, hv1⟩ := List.mem_flatMap.mp (List.of_mem_zip hzip).1
        obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hv1
        obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp (List.of_mem_zip hzip).2
        obtain ⟨v', _, hv2⟩ := List.mem_flatMap.mp hcl
        obtain ⟨τ', _, rfl⟩ := List.mem_map.mp hv2
        have h1 := polySize_C_le (R := ZMod m) (n := (m - 1) * G.numE) (vtxScalar v τ)
        have h2 : polySize (clausePoly (ZMod m) (forbidModMTupleClause m G (incEdges G v') τ')) ≤
            2 ^ (Δ * (m - 1)) :=
          le_trans (polySize_clausePoly_le (ZMod m) _)
            (Nat.pow_le_pow_right (by decide)
              (le_trans (forbidModMTupleClause_length_le hm G (incEdges G v') τ')
                (Nat.mul_le_mul_right _ (hΔ v'))))
        calc _ ≤ 1 * 2 ^ (Δ * (m - 1)) := Nat.mul_le_mul h1 h2
          _ = 2 ^ (Δ * (m - 1)) := Nat.one_mul _
      have hs := List.sum_le_length_nsmul _ (2 ^ (Δ * (m - 1))) hmem
      rw [List.length_map, List.length_zip, hlen_vtx, min_self, ← hlen_vtx, smul_eq_mul] at hs
      have hlen_le : ((List.finRange G.numV).flatMap vtxBlock).length ≤ G.numV * m ^ Δ := by
        rw [List.length_flatMap]
        have hper : ∀ y ∈ (List.finRange G.numV).map (fun v => (vtxBlock v).length), y ≤ m ^ Δ := by
          intro y hy; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
          dsimp only [vtxBlock, filtTuples]; rw [List.length_map]
          refine le_trans (List.length_filter_le _ _) ?_
          rw [allZModMTuples_length]
          exact Nat.pow_le_pow_right (by omega) (hΔ v)
        have hsum := List.sum_le_length_nsmul _ (m ^ Δ) hper
        rw [List.length_map, List.length_finRange, smul_eq_mul] at hsum
        exact hsum
      exact le_trans hs (Nat.mul_le_mul_right _ hlen_le)
    exact Nat.add_le_add_right (Nat.add_le_add hexcl_zip hvtx_zip) 1
  obtain ⟨π_pc, hπ_pc_deg⟩ := algNS_to_pc_deg_le π
  exact ⟨⟨π, hπ_deg, fun _ => rfl, hπ_size⟩, ⟨π_pc, le_trans hπ_pc_deg hπ_deg⟩⟩

/-- **Characteristic-`p` constant-degree collapse (`modPTseitin_charP_collapse`):** for EVERY prime
`p ≥ 2`, EVERY graph `G : TseitinGraph` of max degree `≤ Δ`, and EVERY charge `χ` with
`totalChargeModM G χ ≠ 0`, `modMTseitinCNF p G χ` has both an `AlgNSRefutation (ZMod p)` and a
`PCProof (ZMod p)` of constant degree `≤ max 2 (Δ * (p - 1))` (and polynomial `AlgNS` size). -/
theorem modPTseitin_charP_collapse (p : Nat) [Fact p.Prime] (G : TseitinGraph)
    (χ : Fin G.numV → ZMod p) (hne : totalChargeModM G χ ≠ 0)
    (Δ : Nat) (hΔ : ∀ v, (incEdges G v).length ≤ Δ) :
    (∃ π : AlgNSRefutation (ZMod p) ((modMTseitinCNF p G χ).map (clausePoly (ZMod p))),
      π.deg ≤ max 2 (Δ * (p - 1)) ∧
      (∀ i, π.boolPolys i = 0) ∧
      π.size ≤
        (G.numE * (p - 1) ^ 2 * (G.numV * p ^ Δ * (Δ * (p * 2 ^ p) ^ Δ) * 4) +
          G.numV * p ^ Δ * 2 ^ (Δ * (p - 1)) + 1)) ∧
    (∃ π : PCProof (ZMod p) ((modMTseitinCNF p G χ).map (clausePoly (ZMod p))),
      π.deg ≤ max 2 (Δ * (p - 1))) :=
  modMTseitin_zmodM_algNS_deg_and_size_ub (Fact.out : p.Prime).two_le G χ (isUnit_iff_ne_zero.mpr hne)
    Δ hΔ

end DegreePreservingAndCollapse

end PNP.BGIPBinomialIdealAndModPTseitinCore
