/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GJ78NumberProblemAndPseudoPolyCore
import PNP.GJ78ThreePartitionReductionCore
import PNP.GJ78StrongNPAndFPTASBarrierTheorem
import PNP.GraphIndependentSetProofComplexityAtlas
import PNP.SelfReduciblePSPACE
import PNP.SATTimeSpaceTradeoff
import PNP.ConstructiveKarpLipton
import PNP.GrandBarrierSynthesis

/-!
# Strong `NP`-Completeness & `FPTAS` Barrier Atlas (Garey & Johnson 1978)

Grand unification module assembling the complete Lean 4 formalization of
M. R. Garey & D. S. Johnson, *"``Strong'' NP-Completeness Results: Motivation, Examples, and
Implications"*, *Journal of the ACM* **25**(3):499–508 (July 1978), `doi:10.1145/322077.322090`,
together with five live cross-module bridges into the surrounding complexity-theory repository:

1. **Core Number-Problem Theory & Weak `NP` Benchmark (`PNP.GJ78NumberProblemAndPseudoPolyCore`):**
   - `NumberProblem`, polynomial-magnitude restrictions `restrictPoly`, `unaryVersion`,
     bivariate-polynomial pseudo-polynomial time (`IsPseudoPoly`), pseudo-polynomial
     transformations (`PseudoPolyTrans`), and strong `NP`-hardness (`IsStronglyNPHard`);
   - Integer-valued optimization (`IntOptProblem`), `PolyBoundedOpt`, `HasFPTAS`, and
     Garey–Johnson Theorem 6 (`gj78_fptas_implies_pseudopoly`);
   - Constructive exact `O(n · B)` dynamic programming for `SUBSET-SUM` and `PARTITION`
     (`subsetSumDP`, `subsetSumDP_iff`, `subsetSumDP_steps_le`, `partitionDP`).

2. **Polynomial-Magnitude Reduction Chain (`PNP.GJ78ThreePartitionReductionCore`):**
   - Verified chain `3-SAT ≤_p 3DM ≤_p N3DM ≤_p 3-PARTITION` with carry-free base-`R` packing
     and 3-tier shifted weights `{11·S + x, 12·S + y, 17·S + z}` ensuring `B/4 < a_i < B/2`
     (hence every `B`-sum bin has cardinality **exact 3**, `threePart_subset_card_eq_three`);
   - Strictly polynomial numerical magnitudes in both input formula size and output length
     (`gj78_3sat_to_3partition_poly_val`, `reduce3SATTo3Part_maxVal_le_poly_outBitLen`).

3. **Flagship Barriers, Dichotomy, & Concrete Witnesses
   (`PNP.GJ78StrongNPAndFPTASBarrierTheorem`):**
   - **Garey–Johnson Theorem 1** (`gj78_strong_np_no_pseudopoly`): no pseudo-polynomial algorithm
     for `3-PARTITION`, `N3DM`, or `BIN-PACKING` unless `P = NP`;
   - **Garey–Johnson Theorem 6** (`gj78_no_fptas_unless_p_eq_np`, `binPack_no_fptas_unless_p_eq_np`):
     no `FPTAS` for polynomially bounded strongly `NP`-hard integer optimization problems,
     instantiated on `BIN-PACKING`, alongside `binPack_no_sub_three_halves_approx_unless_p_eq_np`
     ruling out any `(< 3/2)`-approximation via Sipser's `3-SAT ≤_p SUBSET-SUM ≤_p PARTITION ≤_p
     BIN-PACKING` (`2` vs. `3` bins);
   - **Weak vs. Strong `NP` Dichotomy** (`gj78_weak_vs_strong_np_dichotomy`) and kernel-checked
     witnesses (`witness_3part_m2_yes`, `witness_3part_m2_no`, `witness_dp_traces`,
     `witness_reduction_chain_trace`).

4. **Five Live Cross-Module Bridges (this file):**
   - **Bridge 1 (`PNP.GraphIndependentSetProofComplexityAtlas`):** Contrasts structural/combinatorial
     graph `NP`-completeness and exponential Resolution/`CDCL` hardness (`INDEPENDENT-SET`,
     `VERTEX-COVER`) with Garey–Johnson's numerical-magnitude strong `NP`-completeness;
   - **Bridge 2 (`PNP.SelfReduciblePSPACE` & `PNP.SATCertificate`):** Constructive polynomial-size
     translation `formula3SATToFormula` / `formula3SATToQBF` proving a live 7-way semantic
     equivalence linking `3-PARTITION`, `N3DM`, `3DM`, `3-SAT`, `FiniteSearch.Satisfiable`,
     `SATCertificate.satWord`, and `SelfReduciblePSPACE.qbfWord` (`NP ⊆ PSPACE`), alongside
     the relativized `TQBF^A` uniform-oracle barrier;
   - **Bridge 3 (`PNP.SATTimeSpaceTradeoff`):** Contrasts unary-magnitude strong `NP`-hardness
     of `3-PARTITION` against the quartic `Θ(T^4)` unary-tableau lower bound and the `c ≥ 2`
     indirect-diagonalization ceiling (`indirect_diag_ceiling_barrier`, `barrierModel`);
   - **Bridge 4 (`PNP.ConstructiveKarpLipton`):** Under an explicit `BinaryMachineBridge M`
     interface, any pseudo-polynomial `3-PARTITION` algorithm or `BIN-PACKING` `FPTAS` yields
     `SATCertificate.InP satWord`, hence `InPPoly satWord`, and triggers the constructive
     Karp–Lipton `Π₂ ↔ Σ₂` polynomial-hierarchy collapse (`inPPoly_satWord_imp_pi2_iff_sigma2`);
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Connects strong `NP`-completeness barriers
     directly to `seven_way_not_inP_satWord_equivalence`, `unconditional_constructive_separations_choice_free`,
     and `four_barrier_and_escape_route_synthesis`.

## Prior-Art Context

Related formalizations of classical `NP`-completeness, subset-sum/bin-packing algorithms, and
approximation schemes exist in the formal-methods literature, including:
- `cslib-frontier` (Lean 4): `Algorithms/Lean/Knapsack/FPTAS.lean`, `Algorithms/Lean/BinPacking/*`,
  and `Computability/Complexity/Problems/SubsetSum.lean`;
- Isabelle/HOL Archive of Formal Proofs `Karp21` (`3-SAT`, `3DM`, `SUBSET-SUM`, `PARTITION`, and
  polynomial-time reduction chains).

This four-module atlas complements those developments by mechanizing Garey & Johnson's (1978)
`(bitLen, maxVal)` number-problem framework, the full polynomial-magnitude `3-SAT → 3DM → N3DM →
3-PARTITION → BIN-PACKING` chain, Theorems 1 & 6 (`NO PSEUDO-POLY` and `NO FPTAS`), and direct
bridges into the repository's `SATCertificate`, `SelfReduciblePSPACE`, `SATTimeSpaceTradeoff`,
`ConstructiveKarpLipton`, and `GrandBarrierSynthesis` formalisms.

## Computational Model & Scope Disclosure

1. **Abstract Step-Bounded Model vs. Single-Tape `BinaryMachine`:**
   Modules 1–3 formalize `InP`, `IsPseudoPoly`, `PolyReduces`, `PseudoPolyTrans`, `IsStronglyNPHard`,
   and `HasFPTAS` over an abstract closure-based step-bounded functional model `CompModel`
   parameterized by concrete `(bitLen, maxVal)` measures (with concrete step-counting instance
   `stepCountModel`), rather than compiling every numerical reduction all the way to single-tape
   `BinaryMachine` programs. By contrast, `PNP.SATCertificate`, `PNP.SelfReduciblePSPACE`,
   `PNP.SATTimeSpaceTradeoff`, `PNP.ConstructiveKarpLipton`, and `PNP.GrandBarrierSynthesis`
   operate over concrete single-tape `BinaryMachine` programs on `List Bool` words.
2. **Explicit Bridge Isolation:**
   The semantic chain `3-PARTITION ↔ N3DM ↔ 3DM ↔ 3-SAT ↔ satWord ↔ qbfWord` in Section 1 is
   completely **unconditional and constructive** (zero model assumptions). Cross-model complexity
   implications (Sections 4–5) isolate the translation from `CompModel` polynomial-time `3-SAT`
   decidability (`PEqNP M`) to single-tape `SATCertificate.InP SATCertificate.satWord` inside an
   explicit predicate `BinaryMachineBridge M`. Unrelativized `P` vs. `NP` remains open.
-/

set_option autoImplicit false

namespace PNP.GJ78StrongNP

open PNP.FiniteSearch (Formula Assignment Satisfiable)
open PNP.SATCertificate (encodeBody encodeFormula satWord satWord_encodeFormula_iff)
open PNP.SelfReduciblePSPACE (evalQBF encodeQBF qbfWord qbfWord_encode_eq_evalQBF)

/-! ## Section 1: Constructive `3-SAT → FiniteSearch.Formula → satWord → qbfWord` Bridge -/

/-- Propositional truth constant `⊤ := ¬⊥` in `PNP.FiniteSearch.Formula n`. -/
def formulaVerum {n : Nat} : Formula n := .neg .falsum

/-- Propositional disjunction `f ∨ g := ¬(¬f ∧ ¬g)` in `PNP.FiniteSearch.Formula n`. -/
def formulaDisj {n : Nat} (f g : Formula n) : Formula n :=
  .neg (.conj (.neg f) (.neg g))

/-- Evaluating `formulaVerum` under any assignment returns `true`. -/
@[simp] theorem formulaVerum_eval {n : Nat} (a : Assignment n) :
    formulaVerum.eval a = true := rfl

/-- Evaluating `formulaDisj f g` agrees with Boolean `||`. -/
@[simp] theorem formulaDisj_eval {n : Nat} (f g : Formula n) (a : Assignment n) :
    (formulaDisj f g).eval a = (f.eval a || g.eval a) := by
  simp [formulaDisj, Formula.eval]

/-- Constructive translation of a `3-SAT` literal `Lit3 n` into `FiniteSearch.Formula n`. -/
def lit3ToFormula {n : Nat} (l : Lit3 n) : Formula n :=
  if l.pos then .var l.var else .neg (.var l.var)

/-- `lit3ToFormula l` evaluates identically to `evalLit3 a l`. -/
theorem lit3ToFormula_eval {n : Nat} (l : Lit3 n) (a : Assignment n) :
    (lit3ToFormula l).eval a = evalLit3 a l := by
  cases hpos : l.pos <;> simp [lit3ToFormula, evalLit3, Formula.eval, hpos]

/-- Constructive translation of a 3-literal clause `Clause3 n` into `FiniteSearch.Formula n`. -/
def clause3ToFormula {n : Nat} (c : Clause3 n) : Formula n :=
  formulaDisj (lit3ToFormula c.l1) (formulaDisj (lit3ToFormula c.l2) (lit3ToFormula c.l3))

/-- `clause3ToFormula c` evaluates identically to `evalClause3 a c`. -/
theorem clause3ToFormula_eval {n : Nat} (c : Clause3 n) (a : Assignment n) :
    (clause3ToFormula c).eval a = evalClause3 a c := by
  simp [clause3ToFormula, evalClause3, lit3ToFormula_eval, Bool.or_assoc]

/-- Constructive conjunction of a list of 3-clauses into `FiniteSearch.Formula n`. -/
def clausesToFormula {n : Nat} : List (Clause3 n) → Formula n
  | [] => formulaVerum
  | c :: cs => .conj (clause3ToFormula c) (clausesToFormula cs)

/-- `clausesToFormula cs` evaluates to `true` under `a` iff every clause in `cs` is satisfied. -/
theorem clausesToFormula_eval {n : Nat} (cs : List (Clause3 n)) (a : Assignment n) :
    (clausesToFormula cs).eval a = true ↔ ∀ c ∈ cs, evalClause3 a c = true := by
  induction cs with
  | nil =>
      simp [clausesToFormula]
  | cons c cs ih =>
      simp only [clausesToFormula, Formula.eval, Bool.and_eq_true, clause3ToFormula_eval, ih,
        List.mem_cons, forall_eq_or_imp]

/-- Constructive translation of a `Formula3SAT` into `PNP.FiniteSearch.Formula φ.numVars`. -/
def formula3SATToFormula (φ : Formula3SAT) : Formula φ.numVars :=
  clausesToFormula φ.clauses

/-- Exact semantic equivalence between `FiniteSearch.Satisfiable (formula3SATToFormula φ)`
and `Satisfiable3SAT φ`. -/
theorem formula3SATToFormula_satisfiable_iff (φ : Formula3SAT) :
    Satisfiable (formula3SATToFormula φ) ↔ Satisfiable3SAT φ := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, (clausesToFormula_eval φ.clauses a).mp ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, (clausesToFormula_eval φ.clauses a).mpr ha⟩

/-- Bit-length upper bound on `encodeBody (lit3ToFormula l)`: at most `6 + n` bits. -/
theorem encodeBody_lit3ToFormula_length_le {n : Nat} (l : Lit3 n) :
    (encodeBody (lit3ToFormula l)).length ≤ 6 + n := by
  have hlt : l.var.1 < n := l.var.2
  cases hpos : l.pos <;>
    simp [lit3ToFormula, hpos, encodeBody, SATCertificate.unary_length] <;> omega

/-- Bit-length upper bound on `encodeBody (formulaDisj f g)`. -/
theorem encodeBody_formulaDisj_length {n : Nat} (f g : Formula n) :
    (encodeBody (formulaDisj f g)).length = 8 + (encodeBody f).length + (encodeBody g).length := by
  simp only [formulaDisj, encodeBody, List.length_append, List.length_cons, List.length_nil]
  omega

/-- Bit-length upper bound on `encodeBody (clause3ToFormula c)`: at most `34 + 3 * n` bits. -/
theorem encodeBody_clause3ToFormula_length_le {n : Nat} (c : Clause3 n) :
    (encodeBody (clause3ToFormula c)).length ≤ 34 + 3 * n := by
  have h1 := encodeBody_lit3ToFormula_length_le c.l1
  have h2 := encodeBody_lit3ToFormula_length_le c.l2
  have h3 := encodeBody_lit3ToFormula_length_le c.l3
  simp only [clause3ToFormula, encodeBody_formulaDisj_length]
  omega

/-- Bit-length upper bound on `encodeBody (clausesToFormula cs)`. -/
theorem encodeBody_clausesToFormula_length_le {n : Nat} (cs : List (Clause3 n)) :
    (encodeBody (clausesToFormula cs)).length ≤ 4 + cs.length * (36 + 3 * n) := by
  induction cs with
  | nil =>
      simp [clausesToFormula, formulaVerum, encodeBody]
  | cons c cs ih =>
      have hc := encodeBody_clause3ToFormula_length_le c
      simp only [clausesToFormula, encodeBody, List.length_append, List.length_cons,
        List.length_nil]
      nlinarith

/-- Strictly quadratic bit-length upper bound on `SATCertificate.encodeFormula` applied to
`formula3SATToFormula φ`: `|encodeFormula (formula3SATToFormula φ)| ≤ 40 * φ.size ^ 2`. -/
theorem encodeFormula_formula3SATToFormula_length_le (φ : Formula3SAT) :
    (encodeFormula (formula3SATToFormula φ)).length ≤ 40 * φ.size ^ 2 := by
  have hb := encodeBody_clausesToFormula_length_le φ.clauses
  have hlen : (encodeFormula (formula3SATToFormula φ)).length =
      φ.numVars + 1 + (encodeBody (clausesToFormula φ.clauses)).length := by
    simp [encodeFormula, formula3SATToFormula, SATCertificate.unary_length]
  have hs : φ.size = φ.numVars + φ.clauses.length + 1 := rfl
  nlinarith

/-- Any all-existential quantifier prefix (`∀ b ∈ qs, b = true`) makes `SelfReduciblePSPACE.evalQBF`
agree identically with `FiniteSearch.sat` (choice-free structural induction). -/
theorem evalQBF_of_all_true :
    ∀ (qs : List Bool) (f : Formula qs.length),
      (∀ b ∈ qs, b = true) →
      evalQBF qs f = FiniteSearch.sat f
  | [], f, _ => rfl
  | q :: qs, f, hall => by
      have hq : q = true := hall q (List.mem_cons_self ..)
      subst hq
      have htail : ∀ b ∈ qs, b = true := fun b hb => hall b (List.mem_cons_of_mem _ hb)
      simp only [evalQBF, FiniteSearch.sat,
        evalQBF_of_all_true qs (f.restrict false) htail,
        evalQBF_of_all_true qs (f.restrict true) htail]

/-- Cast `formula3SATToFormula φ` along `(List.replicate φ.numVars true).length = φ.numVars`
for direct consumption by `SelfReduciblePSPACE.encodeQBF`. -/
def formula3SATToQBF (φ : Formula3SAT) : Formula (List.replicate φ.numVars true).length :=
  (List.length_replicate (n := φ.numVars) (a := true)).symm ▸ formula3SATToFormula φ

/-- Casting a `Formula` along an equality of arities preserves `FiniteSearch.sat`. -/
theorem sat_eq_rec {m n : Nat} (h : m = n) (f : Formula m) :
    FiniteSearch.sat (h ▸ f) = FiniteSearch.sat f := by
  subst h; rfl

/-- Casting a `Formula` along an equality of arities preserves `encodeBody` bit-length. -/
theorem encodeBody_eq_rec_length {m n : Nat} (h : m = n) (f : Formula m) :
    (encodeBody (h ▸ f)).length = (encodeBody f).length := by
  subst h; rfl

/-- Exact agreement between `SelfReduciblePSPACE.qbfWord` on the all-existential encoding of
`formula3SATToQBF φ` and `Satisfiable3SAT φ`. -/
theorem qbfWord_formula3SATToQBF_iff (φ : Formula3SAT) :
    qbfWord (encodeQBF (List.replicate φ.numVars true) (formula3SATToQBF φ)) = true ↔
      Satisfiable3SAT φ := by
  rw [qbfWord_encode_eq_evalQBF]
  have hall : ∀ b ∈ List.replicate φ.numVars true, b = true :=
    fun _ hb => List.eq_of_mem_replicate hb
  rw [evalQBF_of_all_true _ _ hall]
  dsimp only [formula3SATToQBF]
  rw [sat_eq_rec, FiniteSearch.sat_iff_satisfiable, formula3SATToFormula_satisfiable_iff]

/-- Strictly quadratic bit-length upper bound on `SelfReduciblePSPACE.encodeQBF` applied to
`formula3SATToQBF φ`: at most `41 * φ.size ^ 2` bits. -/
theorem encodeQBF_formula3SATToQBF_length_le (φ : Formula3SAT) :
    (encodeQBF (List.replicate φ.numVars true) (formula3SATToQBF φ)).length ≤ 41 * φ.size ^ 2 := by
  have hb := encodeBody_clausesToFormula_length_le φ.clauses
  have hcast : (encodeBody (formula3SATToQBF φ)).length =
      (encodeBody (clausesToFormula φ.clauses)).length :=
    encodeBody_eq_rec_length _ (formula3SATToFormula φ)
  have hlen : (encodeQBF (List.replicate φ.numVars true) (formula3SATToQBF φ)).length =
      (φ.numVars + 1) + φ.numVars + (encodeBody (clausesToFormula φ.clauses)).length := by
    simp only [encodeQBF, List.length_append, SATCertificate.unary_length, List.length_replicate,
      hcast]
  have hs : φ.size = φ.numVars + φ.clauses.length + 1 := rfl
  nlinarith

/-- **Live Bridge 2 (`gj78_3part_satWord_qbfWord_bridge` — `PNP.SelfReduciblePSPACE`):**
Unconditionally links Garey–Johnson's strong `NP`-complete numerical reduction chain
(`3-SAT → 3DM → N3DM → 3-PARTITION`) directly into `PNP.SATCertificate.satWord` and
`PNP.SelfReduciblePSPACE.qbfWord` (`NP ⊆ PSPACE`) with polynomial bit-length bounds,
paired with the unconditional relativized `TQBF^A` uniform-oracle barrier. -/
theorem gj78_3part_satWord_qbfWord_bridge :
    (∀ φ : Formula3SAT,
      (ThreePartYes (reduce3SATTo3Part φ) ↔ Satisfiable3SAT φ) ∧
      (N3DMYes (reduce3SATToN3DM φ) ↔ Satisfiable3SAT φ) ∧
      (ThreeDMYes (reduce3SATTo3DM φ) ↔ Satisfiable3SAT φ) ∧
      (Satisfiable (formula3SATToFormula φ) ↔ Satisfiable3SAT φ) ∧
      (satWord (encodeFormula (formula3SATToFormula φ)) = true ↔ Satisfiable3SAT φ) ∧
      (qbfWord (encodeQBF (List.replicate φ.numVars true) (formula3SATToQBF φ)) = true ↔
        Satisfiable3SAT φ) ∧
      (encodeFormula (formula3SATToFormula φ)).length ≤ 40 * φ.size ^ 2 ∧
      (encodeQBF (List.replicate φ.numVars true) (formula3SATToQBF φ)).length ≤ 41 * φ.size ^ 2) ∧
    (¬ ∃ e : Nat, ∀ A : SATCertificate.Word → Bool,
      SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : SATCertificate.Word, ∃ b : Bool,
        OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ SelfReduciblePSPACE.OracleQBF.Sat A x)) := by
  refine ⟨fun φ => ?_, SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩
  have h3p := (gj78_3sat_to_3partition_poly_val φ).1
  have h3dm := reduce3SATTo3DM_iff φ
  have hn3 := h3dm.trans (reduce3DMToN3DM_iff _)
  have hfs := formula3SATToFormula_satisfiable_iff φ
  have hsw : satWord (encodeFormula (formula3SATToFormula φ)) = true ↔ Satisfiable3SAT φ :=
    (satWord_encodeFormula_iff _).trans hfs
  exact ⟨h3p.symm, hn3.symm, h3dm.symm, hfs, hsw, qbfWord_formula3SATToQBF_iff φ,
    encodeFormula_formula3SATToFormula_length_le φ,
    encodeQBF_formula3SATToQBF_length_le φ⟩

/-! ## Section 2: Live Bridge 1 — `PNP.GraphIndependentSetProofComplexityAtlas` -/

/-- **Live Bridge 1 (`gj78_vs_graph_indSet_bridge` — Graph Proof Complexity vs. Strong `NP`):**
Contrasts combinatorial graph `NP`-completeness & unconditional `2^Ω(n)` Resolution/`CDCL`
lower bounds on unweighted sparse and random graphs (`graph_independent_set_proof_complexity_grand_atlas`)
against Garey–Johnson's orthogonal numerical-magnitude dichotomy separating weakly `NP`-complete
`SUBSET-SUM`/`PARTITION` (`O(n · B)` DP) from strongly `NP`-complete `3-PARTITION`
(`maxVal ≤ O(outBitLen⁴)`). -/
theorem gj78_vs_graph_indSet_bridge :
    GraphIndependentSetProofComplexityAtlas.GraphIndependentSetProofComplexityAtlasPackage ∧
    (∀ φ : Formula3SAT,
      (Satisfiable3SAT φ ↔ ThreePartYes (reduce3SATTo3Part φ)) ∧
      ThreePartWellFormed (reduce3SATTo3Part φ) ∧
      threePartProblem.maxVal (reduce3SATTo3Part φ) ≤
        (⟨161 * 20 ^ 4, 4⟩ : Poly).eval (threePartProblem.bitLen (reduce3SATTo3Part φ))) ∧
    ((∀ ws T, subsetSumDP ws T = true ↔ SubsetSumYes ws T) ∧
     (∀ ws T, subsetSumDPSteps ws T = (ws.length + 1) * (T + 1))) :=
  ⟨GraphIndependentSetProofComplexityAtlas.graph_independent_set_proof_complexity_grand_atlas,
   fun φ => ⟨(gj78_3sat_to_3partition_poly_val φ).1,
     (gj78_3sat_to_3partition_poly_val φ).2.1,
     reduce3SATTo3Part_maxVal_le_poly_outBitLen φ⟩,
   ⟨subsetSumDP_iff, fun ws T => (subsetSumDP_steps_le ws T).1⟩⟩

/-! ## Section 3: Live Bridge 3 — `PNP.SATTimeSpaceTradeoff` -/

/-- **Live Bridge 3 (`gj78_sat_time_space_bridge` — Unary Strong `NP` vs. Quartic Unary Tableaux):**
Unites two complementary manifestations of unary encoding:
1. In Garey–Johnson (1978), `IsPseudoPoly M P ↔ InP M (unaryVersion P)`
   (`isPseudoPoly_iff_inP_unary`), while `3-PARTITION` stays `NP`-hard even with
   `maxVal ≤ O(outBitLen⁴)` (`reduce3SATTo3Part_maxVal_le_poly_outBitLen`).
2. In `PNP.SATTimeSpaceTradeoff`, unary variable encoding in Cook–Levin Tseitin tableaux
   enforces the matching `Ω(T⁴)` length barrier (`compileTableauWord_quartic_lower_bound`),
   and the `TimeSpaceSystem` indirect-diagonalization axioms hit the `c ≥ 2` ceiling
   (`indirect_diag_ceiling_barrier`, `indirect_diag_barrier_model`), explaining why indirect
   diagonalization alone cannot establish the `P ≠ NP` hypothesis of Garey–Johnson Theorems 1 & 6. -/
theorem gj78_sat_time_space_bridge :
    (∀ (M : CompModel) {I : Type} (P : NumberProblem I),
      IsPseudoPoly M P ↔ InP M P.unaryVersion) ∧
    (∀ φ : Formula3SAT,
      threePartProblem.maxVal (reduce3SATTo3Part φ) ≤
        (⟨161 * 20 ^ 4, 4⟩ : Poly).eval (threePartProblem.bitLen (reduce3SATTo3Part φ))) ∧
    (∀ (p : BinaryMachine.Program) (x : SATCertificate.Word) (m T : Nat),
      20 * T ^ 2 ≤ (WhiteBoxTableauDiagonal.usedVars
        (SATCertificate.compileTableauFormula p x m T)).card ∧
      200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length) ∧
    (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
      (∀ r : Nat, a₀ ≤ SATTimeSpaceTradeoff.iterOneRoundExp D c ε a₀ r) ∧
      (∀ r : Nat, a₀ ≤ SATTimeSpaceTradeoff.iterTwoRoundExp D c ε a₀ r) ∧
      ¬ (D ^ 2 * c * (c + ε) < 2) ∧
      ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2) ∧
      ¬ (c ^ 2 < c + 1)) ∧
    SATTimeSpaceTradeoff.SATInDTIMESpace SATTimeSpaceTradeoff.barrierModel 2 0 :=
  ⟨fun M _ P => isPseudoPoly_iff_inP_unary M P,
   reduce3SATTo3Part_maxVal_le_poly_outBitLen,
   SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound,
   SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier,
   SATTimeSpaceTradeoff.indirect_diag_barrier_model⟩

/-! ## Section 4: Live Bridge 4 — `PNP.ConstructiveKarpLipton` (PH Collapse & Shannon Lower Bounds) -/

/-- Explicit model-bridge hypothesis translating polynomial-time `3-SAT` decidability inside an
abstract `CompModel M` (`PEqNP M`) into concrete single-tape `BinaryMachine` polynomial-time
decidability of `SATCertificate.satWord`. Isolates the model translation cleanly without hiding it. -/
def BinaryMachineBridge (M : CompModel) : Prop :=
  PEqNP M → SATCertificate.InP SATCertificate.satWord

/-- Constructive `Π₂ ↔ Σ₂` polynomial-hierarchy collapse conclusion from `ConstructiveKarpLipton`. -/
def ConstructivePi2ToSigma2Collapse : Prop :=
  ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : Formula (n₁ + n₂)),
    ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
      ∃ Cs : List OracleCircuit.Circuit,
        Cs.length = (encodeFormula φ).length + 1 ∧
        (∀ (m : Nat) (hm : m < Cs.length),
          (OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
        ∀ (u : ConstructiveKarpLipton.Word) (hu : u.length = n₁),
          (ConstructiveKarpLipton.restrictMany φ u hu).eval
            (fun i => OracleCircuit.lookup
              (ConstructiveKarpLipton.circuitSelfReduce Cs
                (ConstructiveKarpLipton.restrictMany φ u hu)) i) = true

/-- **Pseudo-Polynomial `3-PARTITION` Triggers Karp–Lipton `Π₂ ↔ Σ₂` Collapse:**
Under `BinaryMachineBridge M`, any pseudo-polynomial-time algorithm for `3-PARTITION` yields
`SATCertificate.InP satWord`, hence `InPPoly satWord`, and collapses `Π₂` to `Σ₂` via
`ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2`! -/
theorem pseudopoly_3part_implies_ph_collapse {M : CompModel} {pT : Poly}
    (hBridge : BinaryMachineBridge M)
    (hComp : M.Computes reduce3SATTo3Part (fun φ => pT.eval (threeSATProblem.bitLen φ)))
    (hPseudo : IsPseudoPoly M threePartProblem) :
    SATCertificate.InP SATCertificate.satWord ∧
    ConstructiveKarpLipton.InPPoly SATCertificate.satWord ∧
    ConstructivePi2ToSigma2Collapse := by
  have hP : SATCertificate.InP SATCertificate.satWord :=
    hBridge (gj78_strong_np_no_pseudopoly (threePart_isStronglyNPHard hComp) hPseudo)
  have hPPoly : ConstructiveKarpLipton.InPPoly SATCertificate.satWord :=
    ConstructiveKarpLipton.inP_implies_inPPoly hP
  exact ⟨hP, hPPoly, ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2 hPPoly⟩

/-- **Contrapositive Strong `NP` Barrier from Non-Collapse of `PH`:**
If `ConstructivePi2ToSigma2Collapse` fails (i.e., `Π₂` does not collapse to `Σ₂` via polynomial
self-reducing circuits), then under `BinaryMachineBridge M`, `3-PARTITION` admits **NO**
pseudo-polynomial-time algorithm! -/
theorem no_pseudopoly_3part_of_no_ph_collapse {M : CompModel} {pT : Poly}
    (hBridge : BinaryMachineBridge M)
    (hComp : M.Computes reduce3SATTo3Part (fun φ => pT.eval (threeSATProblem.bitLen φ)))
    (hNoCollapse : ¬ ConstructivePi2ToSigma2Collapse) :
    ¬ IsPseudoPoly M threePartProblem :=
  fun hPseudo => hNoCollapse (pseudopoly_3part_implies_ph_collapse hBridge hComp hPseudo).2.2

/-- **`BIN-PACKING` `FPTAS` Triggers Karp–Lipton `Π₂ ↔ Σ₂` Collapse:**
Under `BinaryMachineBridge M`, any `FPTAS` for `BIN-PACKING` yields `SATCertificate.InP satWord`,
`InPPoly satWord`, and the constructive Karp–Lipton `Π₂ ↔ Σ₂` collapse! -/
theorem binPack_fptas_implies_ph_collapse {M : CompModel} {pT : Poly} {qP : BivarPoly}
    (hBridge : BinaryMachineBridge M)
    (hComp : M.Computes reduce3SATToBinPack (fun φ => pT.eval (threeSATProblem.bitLen φ)))
    (hParam : M.Computes
      (fun x : BinPackInst => binPackOpt_polyBounded.bound.eval (binPackOpt.bitLen x)
        (binPackOpt.maxVal x) + 1)
      (fun x => qP.eval (binPackOpt.bitLen x) (binPackOpt.maxVal x)))
    (hFPTAS : HasFPTAS M binPackOpt) :
    SATCertificate.InP SATCertificate.satWord ∧
    ConstructiveKarpLipton.InPPoly SATCertificate.satWord ∧
    ConstructivePi2ToSigma2Collapse := by
  have hP : SATCertificate.InP SATCertificate.satWord :=
    hBridge (binPack_no_fptas_unless_p_eq_np hComp hParam hFPTAS)
  have hPPoly : ConstructiveKarpLipton.InPPoly SATCertificate.satWord :=
    ConstructiveKarpLipton.inP_implies_inPPoly hP
  exact ⟨hP, hPPoly, ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2 hPPoly⟩

/-- **Live Bridge 4 (`gj78_karp_lipton_bridge` — `PNP.ConstructiveKarpLipton`):**
Packages both conditional Karp–Lipton collapse theorems (`3-PARTITION` pseudo-poly and
`BIN-PACKING` `FPTAS`) together with the unconditional constructive Shannon separations
`diagonalHardLang ∉ InPPoly` and `diagonalHardLang ∉ InP`. -/
theorem gj78_karp_lipton_bridge :
    (∀ {M : CompModel} {pT : Poly},
      BinaryMachineBridge M →
      M.Computes reduce3SATTo3Part (fun φ => pT.eval (threeSATProblem.bitLen φ)) →
      IsPseudoPoly M threePartProblem →
      ConstructivePi2ToSigma2Collapse) ∧
    (∀ {M : CompModel} {pT : Poly} {qP : BivarPoly},
      BinaryMachineBridge M →
      M.Computes reduce3SATToBinPack (fun φ => pT.eval (threeSATProblem.bitLen φ)) →
      M.Computes
        (fun x : BinPackInst => binPackOpt_polyBounded.bound.eval (binPackOpt.bitLen x)
          (binPackOpt.maxVal x) + 1)
        (fun x => qP.eval (binPackOpt.bitLen x) (binPackOpt.maxVal x)) →
      HasFPTAS M binPackOpt →
      ConstructivePi2ToSigma2Collapse) ∧
    (¬ ConstructiveKarpLipton.InPPoly ConstructiveKarpLipton.diagonalHardLang ∧
     ¬ SATCertificate.InP ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨fun hB hC hPs => (pseudopoly_3part_implies_ph_collapse hB hC hPs).2.2,
   fun hB hC hP hF => (binPack_fptas_implies_ph_collapse hB hC hP hF).2.2,
   ⟨ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
    ConstructiveKarpLipton.diagonalHardLang_not_inP⟩⟩

/-! ## Section 5: Live Bridge 5 — `PNP.GrandBarrierSynthesis` & Master Grand Atlas -/

/-- **Live Bridge 5 (`gj78_grand_barrier_bridge` — `PNP.GrandBarrierSynthesis`):**
Connects Garey–Johnson's strong `NP`-completeness barriers directly to
`GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence` and
`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`:
1. Any of the 7 equivalent `¬ SATCertificate.InP satWord` characterizations (e.g., uniform SAT
   refutation or unbounded local defects) rules out — under `BinaryMachineBridge M` — BOTH
   any pseudo-polynomial `3-PARTITION` algorithm AND any `BIN-PACKING` `FPTAS`!
2. Pairs this conditional barrier with the full 7-way equivalence and the `Classical.choice`-free
   unconditional separation core (`diagonalHardLang ∉ P/poly`, `Σ₃^p` and single-language `Σ₂^p`
   Kannan circuit lower bounds). -/
theorem gj78_grand_barrier_bridge :
    (∀ {M : CompModel} {pT : Poly},
      BinaryMachineBridge M →
      M.Computes reduce3SATTo3Part (fun φ => pT.eval (threeSATProblem.bitLen φ)) →
      (∀ w N₀ : Nat, ∃ xs : GrandBarrierSynthesis.Word, N₀ ≤ xs.length ∧
        UniformSATRefuter.hasLocalDefect w xs = true) →
      ¬ IsPseudoPoly M threePartProblem) ∧
    (∀ {M : CompModel} {pT : Poly} {qP : BivarPoly},
      BinaryMachineBridge M →
      M.Computes reduce3SATToBinPack (fun φ => pT.eval (threeSATProblem.bitLen φ)) →
      M.Computes
        (fun x : BinPackInst => binPackOpt_polyBounded.bound.eval (binPackOpt.bitLen x)
          (binPackOpt.maxVal x) + 1)
        (fun x => qP.eval (binPackOpt.bitLen x) (binPackOpt.maxVal x)) →
      (∀ w N₀ : Nat, ∃ xs : GrandBarrierSynthesis.Word, N₀ ≤ xs.length ∧
        UniformSATRefuter.hasLocalDefect w xs = true) →
      HasFPTAS M binPackOpt → False) ∧
    (¬ SATCertificate.InP SATCertificate.satWord ↔
      ∀ w N₀ : Nat, ∃ xs : GrandBarrierSynthesis.Word, N₀ ≤ xs.length ∧
        UniformSATRefuter.hasLocalDefect w xs = true) ∧
    (¬ ConstructiveKarpLipton.InPPoly ConstructiveKarpLipton.diagonalHardLang ∧
     (∀ c k : Nat,
       KannanTheorem.InPolySigma3 (KannanTheorem.kannanHardLang c k) ∧
       ∀ n ≥ 2 ^ (c + k + 5),
         ¬ ConstructiveKarpLipton.HasCircuitOfBitSize
           (KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k))) := by
  have h7 := GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  have hIff : ¬ SATCertificate.InP SATCertificate.satWord ↔
      ∀ w N₀ : Nat, ∃ xs : GrandBarrierSynthesis.Word, N₀ ≤ xs.length ∧
        UniformSATRefuter.hasLocalDefect w xs = true :=
    h7.1.trans (h7.2.1.trans (h7.2.2.1.trans (h7.2.2.2.1.trans
      (h7.2.2.2.2.1.trans h7.2.2.2.2.2))))
  have hUnc := GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  refine ⟨?_, ?_, hIff, ⟨hUnc.2.1, hUnc.2.2.1⟩⟩
  · intro M pT hBridge hComp hDef hPseudo
    have hNotP : ¬ SATCertificate.InP SATCertificate.satWord := hIff.mpr hDef
    exact hNotP (hBridge (gj78_strong_np_no_pseudopoly (threePart_isStronglyNPHard hComp) hPseudo))
  · intro M pT qP hBridge hComp hParam hDef hFPTAS
    have hNotP : ¬ SATCertificate.InP SATCertificate.satWord := hIff.mpr hDef
    exact hNotP (hBridge (binPack_no_fptas_unless_p_eq_np hComp hParam hFPTAS))

/-- Bundled package covering the Garey–Johnson (1978) number-problem core, weak `NP` exact DP,
polynomial-magnitude `3-SAT → 3DM → N3DM → 3-PARTITION → BIN-PACKING` reduction chain, and
exact cardinality-3 forcing. -/
structure GJ78CoreAndReductionsPackage : Prop where
  -- Pseudo-polynomial time equals polynomial time on unary-encoded instances.
  pseudoPoly_iff_unary :
    ∀ (M : CompModel) {I : Type} (P : NumberProblem I),
      IsPseudoPoly M P ↔ InP M P.unaryVersion
  -- Exact constructive `O(n · B)` dynamic programming for `SUBSET-SUM` and `PARTITION`.
  weak_np_exact_dp :
    (∀ ws T, subsetSumDP ws T = true ↔ SubsetSumYes ws T) ∧
    (∀ ws T, subsetSumDPSteps ws T = (ws.length + 1) * (T + 1)) ∧
    (∀ ws, partitionDP ws = true ↔ PartitionYes ws) ∧
    (∀ ws, partitionDPSteps ws ≤ (⟨2, 2, 1⟩ : BivarPoly).eval ws.length (listMax ws))
  -- Exact 3-element forcing whenever `B/4 < a_i < B/2`.
  threePart_card_three :
    ∀ (inst : ThreePartInst),
      0 < inst.B →
      ThreePartWellFormed inst →
      ∀ S : Finset (Fin (3 * inst.m)),
        (∑ i ∈ S, inst.weights[i.1]'(inst.hlen.symm ▸ i.2)) = inst.B → S.card = 3
  -- End-to-end polynomial-magnitude `3-SAT → 3-PARTITION` reduction.
  sat_to_3part_poly_val :
    ∀ φ : Formula3SAT,
      (Satisfiable3SAT φ ↔ ThreePartYes (reduce3SATTo3Part φ)) ∧
      ThreePartWellFormed (reduce3SATTo3Part φ) ∧
      threePartProblem.bitLen (reduce3SATTo3Part φ) ≤ 72 * φ.size ^ 4 + 10 ∧
      threePartProblem.maxVal (reduce3SATTo3Part φ) ≤ 161 * (36 * φ.size ^ 4) ^ 4 + 161 ∧
      threePartProblem.maxVal (reduce3SATTo3Part φ) ≤
        (⟨161 * 20 ^ 4, 4⟩ : Poly).eval (threePartProblem.bitLen (reduce3SATTo3Part φ))
  -- End-to-end polynomial-magnitude `3-SAT → BIN-PACKING` threshold reduction.
  sat_to_binPack_poly_val :
    ∀ φ : Formula3SAT,
      (Satisfiable3SAT φ ↔ binPackOpt.thresholdProblem.Yes (reduce3SATToBinPack φ)) ∧
      binPackOpt.thresholdProblem.bitLen (reduce3SATToBinPack φ) ≤
        (⟨100, 4⟩ : Poly).eval (threeSATProblem.bitLen φ) ∧
      binPackOpt.thresholdProblem.maxVal (reduce3SATToBinPack φ) ≤
        (⟨161 * 20 ^ 4, 4⟩ : Poly).eval
          (binPackOpt.thresholdProblem.bitLen (reduce3SATToBinPack φ))

/-- Bundled package covering Garey–Johnson Flagship Theorems 1, 2, & 3 (no pseudo-poly, no FPTAS,
no `(< 3/2)`-approximation for `BIN-PACKING`, weak-vs-strong dichotomy) and all kernel-checked
concrete witnesses. -/
structure GJ78BarriersAndWitnessesPackage : Prop where
  -- Garey–Johnson Theorem 1: strongly `NP`-hard + pseudo-poly implies `P = NP`.
  thm1_strong_np_no_pseudopoly :
    ∀ {M : CompModel} {I : Type} {P : NumberProblem I},
      IsStronglyNPHard M threeSATProblem P → IsPseudoPoly M P → PEqNP M
  -- Garey–Johnson Theorem 6: polynomially bounded strongly `NP`-hard opt + `FPTAS` implies `P = NP`.
  thm6_no_fptas :
    ∀ {M : CompModel} {I : Type} (O : IntOptProblem I) (hB : PolyBoundedOpt O) (qP : BivarPoly),
      M.Computes
        (fun x : I => hB.bound.eval (O.bitLen x) (O.maxVal x) + 1)
        (fun x => qP.eval (O.bitLen x) (O.maxVal x)) →
      IsStronglyNPHard M threeSATProblem O.thresholdProblem →
      HasFPTAS M O → PEqNP M
  -- Concrete `BIN-PACKING` `(< 3/2)`-inapproximability via `2` vs. `3` bins.
  binPack_no_sub_three_halves :
    ∀ {M : CompModel} {pR : Poly},
      M.Computes
        (fun φ : Formula3SAT => reducePartitionToBinPack2
          (reduceSubsetSumToPartition (reduce3SATToSubsetSum φ)))
        (fun φ => pR.eval (threeSATProblem.bitLen φ)) →
      M.Computes (fun _ : Formula3SAT => (2 : Nat)) (fun _ => 1) →
      HasSubThreeHalvesBinPackApprox M → PEqNP M
  -- Kernel-checked concrete `3-PARTITION` YES/NO witnesses (`m = 2`, `B = 15`), DP traces, and chain.
  concrete_witnesses :
    (ThreePartWellFormed witnessThreePartYes ∧ ThreePartYes witnessThreePartYes) ∧
    (ThreePartWellFormed canonicalNoThreePart ∧ ¬ ThreePartYes canonicalNoThreePart) ∧
    (subsetSumDP [3, 5, 7, 11] 15 = true ∧ SubsetSumYes [3, 5, 7, 11] 15) ∧
    (subsetSumDP [4, 4, 6, 6] 15 = false ∧ ¬ SubsetSumYes [4, 4, 6, 6] 15) ∧
    (Satisfiable3SAT sampleFormulaYes ∧ ThreePartYes (reduce3SATTo3Part sampleFormulaYes)) ∧
    (¬ Satisfiable3SAT sampleFormulaNo ∧ ¬ ThreePartYes (reduce3SATTo3Part sampleFormulaNo))

/-- Bundled package uniting all five live cross-module bridges into the surrounding repository. -/
structure GJ78CrossModuleBridgesPackage : Prop where
  -- Bridge 1: `GraphIndependentSetProofComplexityAtlas`.
  graphIndSetAtlas :
    GraphIndependentSetProofComplexityAtlas.GraphIndependentSetProofComplexityAtlasPackage
  -- Bridge 2: `SelfReduciblePSPACE` & `SATCertificate` 7-way semantic equivalence + polynomial codec.
  satWord_qbfWord_chain :
    ∀ φ : Formula3SAT,
      (ThreePartYes (reduce3SATTo3Part φ) ↔
        satWord (encodeFormula (formula3SATToFormula φ)) = true) ∧
      (ThreePartYes (reduce3SATTo3Part φ) ↔
        qbfWord (encodeQBF (List.replicate φ.numVars true) (formula3SATToQBF φ)) = true) ∧
      (encodeFormula (formula3SATToFormula φ)).length ≤ 40 * φ.size ^ 2 ∧
      (encodeQBF (List.replicate φ.numVars true) (formula3SATToQBF φ)).length ≤ 41 * φ.size ^ 2
  -- Bridge 3: `SATTimeSpaceTradeoff` quartic unary tableau & `c ≥ 2` indirect-diag ceiling.
  satTimeSpaceCeiling :
    (∀ (p : BinaryMachine.Program) (x : SATCertificate.Word) (m T : Nat),
      200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length) ∧
    SATTimeSpaceTradeoff.SATInDTIMESpace SATTimeSpaceTradeoff.barrierModel 2 0
  -- Bridge 4: `ConstructiveKarpLipton` PH collapse from `3-PARTITION` pseudo-poly or `BIN-PACKING` FPTAS.
  karpLiptonCollapse :
    (∀ {M : CompModel} {pT : Poly},
      BinaryMachineBridge M →
      M.Computes reduce3SATTo3Part (fun φ => pT.eval (threeSATProblem.bitLen φ)) →
      IsPseudoPoly M threePartProblem →
      ConstructivePi2ToSigma2Collapse) ∧
    ¬ ConstructiveKarpLipton.InPPoly ConstructiveKarpLipton.diagonalHardLang
  -- Bridge 5: `GrandBarrierSynthesis` 7-way `¬InP satWord` equivalence & constructive separations.
  grandBarrierIntegration :
    (¬ SATCertificate.InP SATCertificate.satWord ↔
      ∀ w N₀ : Nat, ∃ xs : GrandBarrierSynthesis.Word, N₀ ≤ xs.length ∧
        UniformSATRefuter.hasLocalDefect w xs = true) ∧
    (∀ {M : CompModel} {pT : Poly},
      BinaryMachineBridge M →
      M.Computes reduce3SATTo3Part (fun φ => pT.eval (threeSATProblem.bitLen φ)) →
      (∀ w N₀ : Nat, ∃ xs : GrandBarrierSynthesis.Word, N₀ ≤ xs.length ∧
        UniformSATRefuter.hasLocalDefect w xs = true) →
      ¬ IsPseudoPoly M threePartProblem)

/-- **Master Strong `NP`-Completeness Atlas Package
(`StrongNPCompletenessGareyJohnson78AtlasPackage`):** unites the Garey–Johnson (1978) core,
polynomial-magnitude reduction chain, flagship `NO PSEUDO-POLY` / `NO FPTAS` / `(< 3/2)` barriers,
kernel-checked witnesses, and all five live cross-module repository bridges. -/
structure StrongNPCompletenessGareyJohnson78AtlasPackage : Prop where
  -- Core number-problem framework, weak `NP` exact DP, and polynomial-value reductions.
  coreAndReductions : GJ78CoreAndReductionsPackage
  -- Flagship Theorems 1, 2, & 3, `BIN-PACKING` barriers, and kernel-checked witnesses.
  barriersAndWitnesses : GJ78BarriersAndWitnessesPackage
  -- Five live cross-module repository bridges.
  crossModuleBridges : GJ78CrossModuleBridgesPackage

/-- Constructive instantiation of `GJ78CoreAndReductionsPackage`. -/
theorem gj78_core_and_reductions_package : GJ78CoreAndReductionsPackage where
  pseudoPoly_iff_unary := fun M _ P => isPseudoPoly_iff_inP_unary M P
  weak_np_exact_dp :=
    ⟨subsetSumDP_iff, fun ws T => (subsetSumDP_steps_le ws T).1,
     partitionDP_iff, partitionDP_steps_le⟩
  threePart_card_three := fun _ hBpos hwf S hS =>
    threePart_subset_card_eq_three hBpos hwf.1 S hS
  sat_to_3part_poly_val := fun φ =>
    let h := gj78_3sat_to_3partition_poly_val φ
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, reduce3SATTo3Part_maxVal_le_poly_outBitLen φ⟩
  sat_to_binPack_poly_val := reduce3SATToBinPack_spec

/-- Constructive instantiation of `GJ78BarriersAndWitnessesPackage`. -/
theorem gj78_barriers_and_witnesses_package : GJ78BarriersAndWitnessesPackage where
  thm1_strong_np_no_pseudopoly := fun hS hPs => gj78_strong_np_no_pseudopoly hS hPs
  thm6_no_fptas := fun O hB qP hP hS hF => gj78_no_fptas_unless_p_eq_np O hB qP hP hS hF
  binPack_no_sub_three_halves := fun hC h2 hA =>
    binPack_no_sub_three_halves_approx_unless_p_eq_np hC h2 hA
  concrete_witnesses :=
    ⟨witness_3part_m2_yes, witness_3part_m2_no,
     witness_dp_traces.1, witness_dp_traces.2.1,
     ⟨witness_reduction_chain_trace.1.1, witness_reduction_chain_trace.1.2.2.2.1⟩,
     ⟨witness_reduction_chain_trace.2.1, witness_reduction_chain_trace.2.2.2.2.1⟩⟩

/-- Constructive instantiation of `GJ78CrossModuleBridgesPackage`. -/
theorem gj78_cross_module_bridges_package : GJ78CrossModuleBridgesPackage where
  graphIndSetAtlas :=
    GraphIndependentSetProofComplexityAtlas.graph_independent_set_proof_complexity_grand_atlas
  satWord_qbfWord_chain := fun φ =>
    let h := gj78_3part_satWord_qbfWord_bridge.1 φ
    ⟨h.1.trans h.2.2.2.2.1.symm, h.1.trans h.2.2.2.2.2.1.symm,
     h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  satTimeSpaceCeiling :=
    ⟨fun p x m T => (SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound p x m T).2,
     SATTimeSpaceTradeoff.indirect_diag_barrier_model⟩
  karpLiptonCollapse :=
    ⟨gj78_karp_lipton_bridge.1, ConstructiveKarpLipton.diagonalHardLang_not_inPPoly⟩
  grandBarrierIntegration :=
    ⟨gj78_grand_barrier_bridge.2.2.1, gj78_grand_barrier_bridge.1⟩

/-- **Master Strong `NP`-Completeness & `FPTAS` Barrier Atlas
(`strong_np_completeness_garey_johnson_78_atlas`):**
Unconditional, zero-custom-axiom Lean 4 unification of Garey & Johnson (*J. ACM* 25(3):499–508,
1978, `doi:10.1145/322077.322090`) with all five live cross-module repository bridges
(`GraphIndependentSetProofComplexityAtlas`, `SelfReduciblePSPACE`, `SATTimeSpaceTradeoff`,
`ConstructiveKarpLipton`, and `GrandBarrierSynthesis`). -/
theorem strong_np_completeness_garey_johnson_78_atlas :
    StrongNPCompletenessGareyJohnson78AtlasPackage where
  coreAndReductions := gj78_core_and_reductions_package
  barriersAndWitnesses := gj78_barriers_and_witnesses_package
  crossModuleBridges := gj78_cross_module_bridges_package

/-- Companion synthesis pairing `strong_np_completeness_garey_johnson_78_atlas` with the full
`Peano`-consistent four-barrier synthesis (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`:
relativization, Razborov–Rudich natural proofs, indirect diagonalization, and Williams/meta-complexity). -/
theorem strong_np_completeness_gj78_with_four_barriers
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    StrongNPCompletenessGareyJohnson78AtlasPackage ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
       PNP.NaturalProofsBarrier.PRFSecure F invDenom →
       ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
         ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
     PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
     (∀ {B S D_bound T_fast : Nat → Nat},
       PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) := by
  have h4 := GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨strong_np_completeness_garey_johnson_78_atlas,
    ⟨h4.1.1.1, h4.2.1.1, h4.2.2.1.2.2, h4.2.2.2.1⟩⟩

end PNP.GJ78StrongNP
