/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under the MIT license.

Atlas of Bridges from Selman (1994) Function Complexity Taxonomy to Public `PNP` Modules.

Reference:
  Alan L. Selman, "A taxonomy of complexity classes of functions",
  Journal of Computer and System Sciences 48(2):357-381 (April 1994),
  doi:10.1016/s0022-0000(05)80009-1.

This module connects `PNP.Selman94QueryAsymmetryAndSharpnessTheorem` (and its core modules
`PNP.Selman94MultivaluedFnClassesCore` and `PNP.Selman94CollapseAndSeparabilityCore`) to five live
public `PNP` modules via concrete, non-vacuous constructions:
1. `PNP.FiniteAutomata`: compiles any finite-word language decided by
   `PNP.FiniteAutomata.decideWord words` into an explicit `PolyDetProg`, placing its language in
   `InP` and its characteristic function in `PF_t ⊆ NPSV_t ⊆ NPMV_t` and
   `PF_t ⊆ PF^{NP[O(log n)]} ⊆ PF_{||}^{NP} ⊆ PF_t^{NP}`, with a kernel-checked `decide` witness.
2. `PNP.ComputablePeanoProof`: defines the bounded Peano proof-search multivalued function
   `peanoProofSearchRel B` and its total variant `peanoProofSearchTotal B`, characterizes them
   exactly via `checkProofPeanoNat_iff` and `checkProofPeanoNat_thirteen_iff` (against
   `PNP.FiniteObstruction.badCode`), and exhibits an explicit single-valued refinement
   `peanoMinProofFn B` selecting the minimum valid proof code.
3. `PNP.CKSAPTimeEqPSPACETheorem`: compiles graph membership `f x y` for every `f ∈ InNPMV` into a
   concrete 1-block `Σ₁` alternating machine `CKSAPTimeEqPSPACETheorem.sigmaATM` and applies
   `CKSAPTimeEqPSPACETheorem.sigma_in_dspace`, yielding an explicit path-replay DFS evaluator with
   polynomial stack depth `≤ poly(|x|) + 1` and binary branching (`< 2`).
4. `PNP.SelfReduciblePSPACE`: pairs `passesQBFLocalTests_iff_correct` with single-valued QBF vector
   refinement, the `2^q` adaptive query output-cardinality bound, and
   `no_uniform_qbf_collapsing_solver`.
5. `PNP.GrandBarrierSynthesis`: proves the Grand Selman (1994) Function Taxonomy and Barrier Atlas
   uniting the unconditional inclusion/refinement lattice, all collapse equivalences, disjoint `co-NP`
   separability results, relativized function-vs-decision query asymmetry, sharpness theorems, and
   the choice-free constructive separations and four-barrier escape-route synthesis.

Scope Notes:
- All function and decision classes (`PF`, `PF_t`, `NPSV`, `NPSV_t`, `NPMV`, `NPMV_t`, `PF^{NP}`,
  `PF_t^{NP}`, `PF_{||}^{NP}`, `PF^{NP[O(log n)]}`, `InP`, `InNP`, `InCoNP`, and their relativized
  counterparts) are formalized over a concrete clocked partial/total transducer and oracle-transducer
  model (`DetFnProg`, `PolyDetProg`, `NondetFnTransducer`, `OracleFnProg`, `ParOracleFnProg`) with
  explicit polynomial step and output-length bounds `polyBound c d n = c * (n + 1)^d + c`.
- As in Selman (1994), `NPMV_t ⊆_c PF_t ↔ (NPMV_t ⊆_c NPSV_t ∧ P = NP ∩ co-NP)` is exact, whereas
  whether `NPMV_t ⊆_c PF_t` implies `P = NP` remains open; the deeper polynomial-hierarchy collapse
  `NPMV ⊆_c NPSV → PH = Σ₂^P` (Hemaspaandra–Naik–Ogiwara–Selman, JCSS 53(2):194–209, 1996) is a
  subsequent follow-up building on Selman (1994)'s taxonomy and is outside this paper's scope.
- For disjoint `co-NP` separation, exact equivalences are established for Boolean-valued and
  fixed-length `NPMV_t` refinements against global disjoint `co-NP` separation, and unbounded-length
  `NPMV_t` refinement is proved from `NP`-promise disjoint `co-NP` separation.
-/

import PNP.Selman94QueryAsymmetryAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis
import Mathlib.Tactic.Linarith

namespace PNP.FunctionTaxonomySelman94Atlas

open PNP.Selman94MultivaluedFnClassesCore
open PNP.Selman94CollapseAndSeparabilityCore
open PNP.Selman94QueryAsymmetryAndSharpnessTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ## Bridge 1: `PNP.FiniteAutomata` — Compiled DFAs in Selman's Function Lattice -/

/-- Explicit `PolyDetProg` deciding membership in any fixed finite list of binary words `words`. -/
def finiteWordListPolyProg : List Word → PolyDetProg
  | [] => PolyDetProg.const [false]
  | w :: rest =>
    PolyDetProg.orBool (PolyDetProg.eq .id (.const w)) (finiteWordListPolyProg rest)

/-- Exact evaluation equivalence between `finiteWordListPolyProg words` and
`PNP.FiniteAutomata.decideWord words`. -/
theorem finiteWordListPolyProg_eval (words : List Word) (x : Word) :
    (finiteWordListPolyProg words).eval x = some [PNP.FiniteAutomata.decideWord words x] := by
  induction words with
  | nil =>
    have hfalse : PNP.FiniteAutomata.decideWord [] x = false := by
      cases h : PNP.FiniteAutomata.decideWord [] x with
      | false => rfl
      | true =>
        have hmem := (PNP.FiniteAutomata.decideWord_iff [] x).mp h
        simp at hmem
    simp [finiteWordListPolyProg, hfalse]
  | cons w rest ih =>
    simp only [finiteWordListPolyProg, PolyDetProg.orBool_eval, PolyDetProg.eq_eval,
      PolyDetProg.id_eval, PolyDetProg.const_eval, ih]
    by_cases hxw : x = w
    · have htrue : PNP.FiniteAutomata.decideWord (w :: rest) x = true :=
        (PNP.FiniteAutomata.decideWord_iff (w :: rest) x).mpr (by simp [hxw])
      rw [htrue]; simp [hxw]
    · have heq : PNP.FiniteAutomata.decideWord (w :: rest) x =
          PNP.FiniteAutomata.decideWord rest x := by
        apply Bool.eq_iff_iff.mpr
        rw [PNP.FiniteAutomata.decideWord_iff, PNP.FiniteAutomata.decideWord_iff]
        simp [hxw]
      rw [heq]
      cases PNP.FiniteAutomata.decideWord rest x <;> simp [hxw]

/-- **Bridge 1 Theorem (`compiled_dfa_in_selman94_lattice`):**
every finite-word language recognized by `PNP.FiniteAutomata.decideWord words` lies in `InP`, and
its characteristic function `charFn` lies unconditionally throughout Selman's function lattice
(`PF_t`, `PF`, `NPSV_t`, `NPMV_t`, `PF^{NP[O(log n)]}`, `PF_{||}^{NP}`, and `PF_t^{NP}`). -/
theorem compiled_dfa_in_selman94_lattice (words : List Word) :
    let L : Lang := fun x => PNP.FiniteAutomata.decideWord words x = true
    InP L ∧ InPFt (charFn L) ∧ InNPSVt (charFn L) ∧ InNPMVt (charFn L) ∧
      InPFLogNP (charFn L) ∧ InPFParNP (charFn L) ∧ InPFtNP (charFn L) := by
  intro L
  have hP : InP L :=
    ⟨finiteWordListPolyProg words,
      fun x => ⟨PNP.FiniteAutomata.decideWord words x, finiteWordListPolyProg_eval words x⟩,
      fun x => by
        rw [finiteWordListPolyProg_eval words x]
        simp [L]⟩
  have hPFt : InPFt (charFn L) := (charFn_inPFt_iff L).mpr hP
  have hNPSVt : InNPSVt (charFn L) := inPFt_subset_inNPSVt hPFt
  have hNPMVt : InNPMVt (charFn L) := inNPSVt_subset_inNPMVt hNPSVt
  have hLog : InPFLogNP (charFn L) := inPFt_subset_inPFLogNP hPFt
  have hPar : InPFParNP (charFn L) := inPFLogNP_subset_inPFParNP hLog
  have hPFtNP : InPFtNP (charFn L) := selman94_npsvt_subset_pfnp hNPSVt
  exact ⟨hP, hPFt, hNPSVt, hNPMVt, hLog, hPar, hPFtNP⟩

/-- Concrete kernel-checked `decide` witness pairing `PNP.FiniteAutomata.decideWord` with
`allWordsOfLen 3` and `findMissingWord 3`. -/
theorem witness_finiteAutomata_selman94 :
    PNP.FiniteAutomata.decideWord [[false, true, false], [true, true, true]] [false, true, false] = true ∧
    PNP.FiniteAutomata.decideWord [[false, true, false], [true, true, true]]
      (findMissingWord 3 [some [false, true, false], some [true, true, true]]) = false := by
  decide

/-! ## Bridge 2: `PNP.ComputablePeanoProof` — Bounded Peano Proof-Search Multivalued Function -/

/-- Multivalued bounded Peano proof-search relation: maps unary sentence code `1^φ` to every unary
proof code `1^d` with `d ≤ B` accepted by `PNP.ComputablePeanoProof.checkProofPeanoNat d φ`. -/
def peanoProofSearchRel (B : ℕ) : MVFn :=
  fun x y => ∃ φ d : ℕ, x = unaryOfNat φ ∧ y = unaryOfNat d ∧
    d ≤ B ∧ PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true

/-- Total padded variant of `peanoProofSearchRel B`: outputs `pairWord [true] (unaryOfNat d)` for
every valid proof code `d ≤ B` of `x.length` (when `x = unaryOfNat x.length`), and outputs
`pairWord [false] []` when either `x` is not unary or no proof code `d ≤ B` exists. -/
def peanoProofSearchTotal (B : ℕ) : MVFn :=
  fun x y =>
    (x = unaryOfNat x.length ∧
      ∃ d : ℕ, d ≤ B ∧ PNP.ComputablePeanoProof.checkProofPeanoNat d x.length = true ∧
        y = pairWord [true] (unaryOfNat d)) ∨
    ((x ≠ unaryOfNat x.length ∨
      ∀ d : ℕ, d ≤ B → PNP.ComputablePeanoProof.checkProofPeanoNat d x.length = false) ∧
      y = pairWord [false] [])

/-- Computable single-valued refinement of `peanoProofSearchTotal B` selecting the least valid
Peano proof code `d ≤ B` (or `pairWord [false] []` when none exists). -/
def peanoMinProofFn (B : ℕ) (x : Word) : Word :=
  if x = unaryOfNat x.length then
    match (List.range (B + 1)).find?
        (fun d => PNP.ComputablePeanoProof.checkProofPeanoNat d x.length) with
    | some d => pairWord [true] (unaryOfNat d)
    | none => pairWord [false] []
  else pairWord [false] []

/-- **Bridge 2 Theorem (`peano_proof_search_refinement_and_falsum`):**
1. `peanoProofSearchRel B` matches `Proof Peano d φ` exactly via `checkProofPeanoNat_iff`.
2. On falsum code `13`, `peanoProofSearchRel B` matches `PNP.FiniteObstruction.badCode d` exactly
   via `checkProofPeanoNat_thirteen_iff`.
3. `peanoMinProofFn B` defines a total single-valued refinement of the multivalued total relation
   `peanoProofSearchTotal B`. -/
theorem peano_proof_search_refinement_and_falsum (B : ℕ) :
    (∀ φ d : ℕ, peanoProofSearchRel B (unaryOfNat φ) (unaryOfNat d) ↔
      d ≤ B ∧ Proof Peano d φ) ∧
    (∀ d : ℕ, peanoProofSearchRel B (unaryOfNat 13) (unaryOfNat d) ↔
      d ≤ B ∧ PNP.FiniteObstruction.badCode d) ∧
    IsTotal (peanoProofSearchTotal B) ∧
    IsSingleValued (fun x y => y = peanoMinProofFn B x) ∧
    Refines (fun x y => y = peanoMinProofFn B x) (peanoProofSearchTotal B) := by
  have h1 : ∀ φ d : ℕ, peanoProofSearchRel B (unaryOfNat φ) (unaryOfNat d) ↔
      d ≤ B ∧ Proof Peano d φ := by
    intro φ d
    constructor
    · rintro ⟨φ', d', hφ, hd, hle, hchk⟩
      have hφEq : φ = φ' := by simpa using congrArg List.length hφ
      have hdEq : d = d' := by simpa using congrArg List.length hd
      subst hφEq; subst hdEq
      exact ⟨hle, (PNP.ComputablePeanoProof.checkProofPeanoNat_iff d φ).mp hchk⟩
    · rintro ⟨hle, hpf⟩
      exact ⟨φ, d, rfl, rfl, hle, (PNP.ComputablePeanoProof.checkProofPeanoNat_iff d φ).mpr hpf⟩
  have h2 : ∀ d : ℕ, peanoProofSearchRel B (unaryOfNat 13) (unaryOfNat d) ↔
      d ≤ B ∧ PNP.FiniteObstruction.badCode d := by
    intro d
    constructor
    · rintro ⟨φ', d', hφ, hd, hle, hchk⟩
      have hφEq : 13 = φ' := by simpa using congrArg List.length hφ
      have hdEq : d = d' := by simpa using congrArg List.length hd
      subst hφEq; subst hdEq
      exact ⟨hle, (PNP.ComputablePeanoProof.checkProofPeanoNat_thirteen_iff d).mp hchk⟩
    · rintro ⟨hle, hbad⟩
      exact ⟨13, d, rfl, rfl, hle,
        (PNP.ComputablePeanoProof.checkProofPeanoNat_thirteen_iff d).mpr hbad⟩
  have hRef : ∀ x : Word, peanoProofSearchTotal B x (peanoMinProofFn B x) := by
    intro x
    unfold peanoMinProofFn peanoProofSearchTotal
    split_ifs with hx
    · cases hf : (List.range (B + 1)).find?
          (fun d => PNP.ComputablePeanoProof.checkProofPeanoNat d x.length) with
      | some d =>
        left
        have hmem : d ∈ List.range (B + 1) := List.mem_of_find?_eq_some hf
        have hchk : PNP.ComputablePeanoProof.checkProofPeanoNat d x.length = true :=
          List.find?_some (p := fun k => PNP.ComputablePeanoProof.checkProofPeanoNat k x.length) hf
        rw [List.mem_range] at hmem
        exact ⟨hx, d, by omega, hchk, rfl⟩
      | none =>
        right
        refine ⟨Or.inr fun d hd => ?_, rfl⟩
        have hnone := List.find?_eq_none.mp hf d (List.mem_range.mpr (by omega))
        cases hchk : PNP.ComputablePeanoProof.checkProofPeanoNat d x.length with
        | false => rfl
        | true => exact absurd hchk hnone
    · exact Or.inr ⟨Or.inl hx, rfl⟩
  refine ⟨h1, h2, fun x => ⟨peanoMinProofFn B x, hRef x⟩,
    fun _ _ _ h1 h2 => h1.trans h2.symm,
    ⟨fun x => ⟨fun _ => ⟨peanoMinProofFn B x, hRef x⟩, fun _ => ⟨peanoMinProofFn B x, rfl⟩⟩,
     fun x _ hy => hy ▸ hRef x⟩⟩

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` — `NPMV` Graph Inside `Σ₁ ⊆ APTIME ⊆ PSPACE` -/

/-- Fixed block length `2 * polyBound T.cw T.dw x.length + 2` sufficient to prefix-free encode
any valid nondeterministic guess path `w` of `T` on input `x` via `pairWord w pad`. -/
def npmvSigma1BlockLen (T : NondetFnTransducer) (x : Word) : ℕ :=
  2 * polyBound T.cw T.dw x.length + 2

/-- Polynomial upper bound on `npmvSigma1BlockLen T x`. -/
theorem npmvSigma1BlockLen_poly_bound (T : NondetFnTransducer) :
    ∃ c d : ℕ, ∀ x : Word, npmvSigma1BlockLen T x ≤ polyBound c d x.length := by
  refine ⟨2 * T.cw + 2, T.dw, fun x => ?_⟩
  have h1 : 1 ≤ (x.length + 1) ^ T.dw := Nat.one_le_pow _ _ (Nat.succ_pos _)
  unfold npmvSigma1BlockLen polyBound
  have hdist : (2 * T.cw + 2) * (x.length + 1) ^ T.dw =
      2 * (T.cw * (x.length + 1) ^ T.dw) + 2 * (x.length + 1) ^ T.dw := by ring
  omega

/-- Concrete 1-block `Σ₁` verifier for `T.rel x y`: extracts the prefix-free witness `w = fstWord y₁`
from block `y₁` and verifies `w.length ≤ polyBound T.cw T.dw x.length` and
`T.prog.eval (pairWord x w) = some y`. -/
def npmvSigma1Verifier (T : NondetFnTransducer) (x y : Word) (ys : List (List Bool)) : Bool :=
  match ys with
  | [y₁] =>
    let w := fstWord y₁
    decide (w.length ≤ polyBound T.cw T.dw x.length) &&
    decide (T.prog.eval (pairWord x w) = some y)
  | _ => false

/-- Exact equivalence between `T.rel x y` and the 1-block `Σ₁` quantified predicate
`CKSAPTimeEqPSPACETheorem.QPred (npmvSigma1BlockLen T x) (npmvSigma1Verifier T x y) 1 true []`. -/
theorem npmv_rel_iff_sigma1_qpred (T : NondetFnTransducer) (x y : Word) :
    T.rel x y ↔
      PNP.CKSAPTimeEqPSPACETheorem.QPred (npmvSigma1BlockLen T x)
        (npmvSigma1Verifier T x y) 1 true [] := by
  simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, List.nil_append, npmvSigma1Verifier,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨w, hwLen, hwEval⟩
    let B := npmvSigma1BlockLen T x
    let pad := List.replicate (B - (2 * w.length + 2)) false
    refine ⟨pairWord w pad, ?_, ?_⟩
    · simp only [pairWord_length, pad, List.length_replicate, B, npmvSigma1BlockLen]
      omega
    · simp only [fstWord_pairWord]
      exact ⟨hwLen, hwEval⟩
  · rintro ⟨y₁, _, hwLen, hwEval⟩
    exact ⟨fstWord y₁, hwLen, hwEval⟩

/-- **Bridge 3 Theorem (`npmv_in_sigma1_and_pspace_via_cks`):**
for every multivalued function `f ∈ InNPMV`, its graph membership `f x y` compiles into a
polynomial-block 1-block `Σ₁` alternating machine `CKSAPTimeEqPSPACETheorem.sigmaATM`, and the
path-replay DFS evaluator `CKSAlternatingTimeVsSpaceCore.dfsEval` decides `f x y` with stack depth
`≤ B + 1` and binary branching (`< 2`). -/
theorem npmv_in_sigma1_and_pspace_via_cks {f : MVFn} (hf : InNPMV f) :
    ∃ (T : NondetFnTransducer) (c d : ℕ),
      (∀ x : Word, npmvSigma1BlockLen T x ≤ polyBound c d x.length) ∧
      (∀ x y : Word,
        let B := npmvSigma1BlockLen T x
        let ver := npmvSigma1Verifier T x y
        (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM B ver) ⟨1, true, [], []⟩ (1 * (B + 1)) [] = true ↔
          f x y) ∧
        (∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM B ver) ⟨1, true, [], []⟩ (1 * (B + 1)) [] t' q →
          q.length ≤ 1 * (B + 1) ∧ ∀ i ∈ q, i < 2)) := by
  rcases hf with ⟨T, hT⟩
  obtain ⟨c, d, hPoly⟩ := npmvSigma1BlockLen_poly_bound T
  refine ⟨T, c, d, hPoly, fun x y => ?_⟩
  have hcks := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace
    (npmvSigma1BlockLen T x) (npmvSigma1Verifier T x y) 1 true
  refine ⟨?_, hcks.2⟩
  rw [hcks.1, ← npmv_rel_iff_sigma1_qpred T x y, ← hT x y]

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` — QBF Vector Refinement & Non-Uniformity -/

/-- Exact truth-value vector of a batch of quantified Boolean formulas `insts`. -/
def qbfTruthVec (insts : List ((qs : List Bool) × PNP.FiniteSearch.Formula qs.length)) : Word :=
  insts.map (fun inst => PNP.SelfReduciblePSPACE.evalQBF inst.1 inst.2)

/-- Candidate truth-value vector computed by a `BoundedQBFCandidate` solver `run`. -/
def qbfCandidateVec (run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate)
    (insts : List ((qs : List Bool) × PNP.FiniteSearch.Formula qs.length)) : Word :=
  insts.map (fun inst => (run inst.1 inst.2).getD false)

/-- **Bridge 4 Theorem (`selfReducibleQBF_refinement_and_nonuniformity`):**
1. Any QBF solver `run` passing `PNP.SelfReduciblePSPACE.qbfLocalTest` on all instances computes
   `qbfTruthVec insts` identically (via `passesQBFLocalTests_iff_correct`), while any `q`-query
   adaptive oracle machine on a fixed input produces at most `2 ^ q` distinct output vectors.
2. Alongside Selman's relativized function-class separation,
   `PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver` rules out any uniform
   oracle-collapsing polynomial-time solver for `TQBF^A`. -/
theorem selfReducibleQBF_refinement_and_nonuniformity
    (run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate)
    (hLocal : ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true)
    (insts : List ((qs : List Bool) × PNP.FiniteSearch.Formula qs.length))
    (M : OracleFnProg) (x : Word) (q : ℕ) :
    qbfCandidateVec run insts = qbfTruthVec insts ∧
    (possibleOutputs M x q).length ≤ 2 ^ q ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ z : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A z (c * (z.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A z)) := by
  have hCorr := (PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct run).mp hLocal
  refine ⟨?_, possibleOutputs_length_le M x q,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩
  unfold qbfCandidateVec qbfTruthVec
  apply List.map_congr_left
  intro inst _
  rw [hCorr inst.1 inst.2]
  rfl

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Grand Selman (1994) Function Taxonomy Atlas -/

/-- **Bridge 5 (Grand Atlas Synthesis, `selman94_grand_function_taxonomy_atlas`):**
unites all Selman (1994) flagship theorems — unconditional inclusion/refinement lattice, exact
collapse equivalences (`NPSV_t = PF_t ↔ P = NP ∩ co-NP`, `NPSV = PF ↔ NPMV ⊆_c PF ↔ P = NP`,
`NPMV_t ⊆_c PF_t ↔ NPMV_t ⊆_c NPSV_t ∧ P = NP ∩ co-NP`, `PF^{NP} = NPSV ↔ PF_t^{NP} = NPSV_t ↔
NP = co-NP`), disjoint `co-NP` separability equivalences, relativized `PF_{||}^{NP^A} ⊄
PF^{NP^A[O(log n)]}` vs `P_{||}^{NP^A} = P^{NP^A[O(log n)]}` query asymmetry, sharpness theorems,
`NPMV` compilation into `CKSAPTimeEqPSPACETheorem` — with the choice-free constructive separations
(`.1` and `.2.1`) and non-wrapper four-barrier escape-route synthesis from
`PNP.GrandBarrierSynthesis`. -/
theorem selman94_grand_function_taxonomy_atlas [Entailment.Consistent Peano] :
    -- (1) Unconditional Selman (1994) inclusion and refinement lattice:
    ((∀ f, InPFt f → InPF f) ∧
      (∀ f, InPF f → InNPSV f) ∧
      (∀ f, InNPSV f → InNPMV f) ∧
      (∀ f, InPFt f → InNPSVt f) ∧
      (∀ f, InNPSVt f → InNPMVt f) ∧
      (∀ f, InPFt f → InPFLogNP f) ∧
      (∀ f, InPFLogNP f → InPFParNP f) ∧
      (∀ f, InPFParNP f → InPFNP f) ∧
      RefinesClass InNPMV InPFNP ∧
      RefinesClass InNPMVt InPFtNP ∧
      (∀ f, InNPSVt f → InPFtNP f)) ∧
    -- (2) Flagship Theorems 1A, 1B, 1C (exact collapse equivalences):
    (((∀ f, InNPSVt f ↔ InPFt f) ↔ (∀ L : Lang, InNP L ∧ InCoNP L → InP L)) ∧
      ((∀ f, InNPSV f ↔ InPF f) ↔ (∀ L : Lang, InNP L → InP L)) ∧
      (RefinesClass InNPMV InPF ↔ (∀ L : Lang, InNP L → InP L)) ∧
      (RefinesClass InNPMVt InPFt ↔
        (RefinesClass InNPMVt InNPSVt ∧ (∀ L : Lang, InNP L ∧ InCoNP L → InP L))) ∧
      ((∀ f, InPFNP f ↔ InNPSV f) ↔ (∀ L : Lang, InNP L ↔ InCoNP L)) ∧
      ((∀ f, InPFtNP f ↔ InNPSVt f) ↔ (∀ L : Lang, InNP L ↔ InCoNP L))) ∧
    -- (3) Flagship Theorem 2 (disjoint `co-NP`-pair separability):
    ((RefinesClass InNPMVtBool InNPSVt ↔ DisjCoNP_NPInterCoNPSep) ∧
      (RefinesClass InNPMVtBool InPFt ↔ DisjCoNP_PSep) ∧
      (RefinesClass InNPMVt InNPSVt → DisjCoNP_NPInterCoNPSep) ∧
      (PromiseDisjCoNP_NPInterCoNPSep → RefinesClass InNPMVt InNPSVt)) ∧
    -- (4) Flagship Theorems 3A & 3B (relativized function-vs-decision query asymmetry):
    ((∃ A : Oracle, ¬ ∀ f : MVFn, InPFParOracle A f → InPFLogOracle A f) ∧
      (∃ A : Oracle, ¬ ∀ f : MVFn, InPFParNP_rel A f → InPFLogNP_rel A f) ∧
      (∀ A : Oracle, ∀ L : Lang, InPParNP_rel A L ↔ InPLogNP_rel A L)) ∧
    -- (5) Sharpness Theorems 1 & 2:
    ((InNPMVt constPairFn ∧ ¬InNPSVt constPairFn ∧
        ∃ g : MVFn, InPFt g ∧ Refines g constPairFn) ∧
      (∀ k : ℕ, 1 ≤ k →
        (∃ M : OracleFnProg, ∀ (A : Oracle) (x : Word), M.run A x k = some (kBitOracleVec A k)) ∧
        (∀ (M : OracleFnProg) (x : Word),
          ¬ ∀ A : Oracle, M.run A x (k - 1) = some (kBitOracleVec A k)))) ∧
    -- (6) `NPMV` graph membership inside `Σ₁ ⊆ APTIME ⊆ PSPACE` via `CKSAPTimeEqPSPACETheorem`:
    (∀ f : MVFn, InNPMV f →
      ∃ (T : NondetFnTransducer) (c d : ℕ),
        (∀ x : Word, npmvSigma1BlockLen T x ≤ polyBound c d x.length) ∧
        (∀ x y : Word,
          let B := npmvSigma1BlockLen T x
          let ver := npmvSigma1Verifier T x y
          (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM B ver) ⟨1, true, [], []⟩ (1 * (B + 1)) [] = true ↔
            f x y) ∧
          (∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM B ver) ⟨1, true, [], []⟩ (1 * (B + 1)) [] t' q →
            q.length ≤ 1 * (B + 1) ∧ ∀ i ∈ q, i < 2))) ∧
    -- (7) Clean constructive separations & four-barrier synthesis from `PNP.GrandBarrierSynthesis`:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h4b := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨selman94_unconditional_lattice,
    ⟨selman94_npsvt_eq_pft_iff_p_eq_np_inter_conp,
      selman94_npsv_eq_pf_iff_p_eq_np,
      selman94_npmv_refines_pf_iff_p_eq_np,
      selman94_npmvt_refines_pft_iff,
      selman94_pfnp_eq_npsv_iff_np_eq_conp,
      selman94_pftnp_eq_npsvt_iff_np_eq_conp⟩,
    ⟨selman94_npmvtBool_refines_npsvt_iff_conp_sep,
      selman94_npmvtBool_refines_pft_iff_conp_psep,
      selman94_npmvt_refines_npsvt_implies_conp_sep,
      selman94_npmvt_refines_npsvt_of_promise_conp_sep⟩,
    ⟨selman94_pfpar_not_subset_pflog_oracle,
      selman94_pfparnp_not_subset_pflognp_rel,
      rel_pparnp_eq_plognp⟩,
    ⟨npmvt_strictly_contains_npsvt, query_cardinality_threshold_sharpness⟩,
    fun _ hf => npmv_in_sigma1_and_pspace_via_cks hf,
    ⟨hcf.1, hcf.2.1⟩,
    ⟨h4b.1.1.1, h4b.1.1.2.1, h4b.1.1.2.2.1, h4b.1.1.2.2.2.1, h4b.1.1.2.2.2.2.1⟩⟩

end PNP.FunctionTaxonomySelman94Atlas
