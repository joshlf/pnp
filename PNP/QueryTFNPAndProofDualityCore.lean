/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.QueryTFNPAndReductionsCore
import PNP.QueryTFNPProofComplexityBridge
import PNP.QueryTFNPProofComplexityResBridge
import PNP.BCEIPBlackBoxTFNPSeparations
import PNP.MonotoneCircuitFromResolutionLB
import PNP.PigeonholeVariantsAndTFNPAtlas

/-!
# Query-`TFNP` (`TFNP^{dt}`) and Propositional Proof-Complexity Duality Core

This module establishes the Göös–Kamath–Robere–Sokolov (*ITCS* 2019) and
Beame–Cook–Edmonds–Impagliazzo–Pitassi (*JCSS* 1998) exact bridge between black-box
query `TFNP` subclasses (`TFNP^{dt}`: `FP^{dt}`, `PLS^{dt}`, `PPA^{dt}`, `PPAD^{dt}`,
`PPADS^{dt}`, `PPP^{dt}`, `PPA_p^{dt}`) and propositional proof systems (`TreeRes`,
`DAGRes`, `NS_{𝔽_p}`):

1. **Decision-Tree Reductions (`DTReduction`) and Containment Diagram:**
   - Exposes `QuerySearchProb` (`QueryTFNPProblem`), `DTReduction` (`QueryReduces`),
     and `InFP` (polylogarithmic decision-tree depth solvability `SolvesDT`).
   - Proves the exact containment diagram `FP^{dt} ⊆ PLS^{dt} ∩ PPAD^{dt}` and
     `PPAD^{dt} ⊆ PPA^{dt} ∩ PPP^{dt}`, together with `PPAD^{dt} ⊆ PPADS^{dt} ⊆ PPP^{dt}`,
     `PPA^{dt} = PPA_2^{dt}`, and `PWPP^{dt} ⊆ PPP^{dt}`.

2. **Exact Characterization `FP^{dt}` ↔ Small-Depth `TreeRes` (`fp_dt_iff_treeRes_depth`):**
   - Single-instance exact depth equivalence `SolvesDT d (Search(F)) ↔ ∃ π : TreeResProof F,
     treeResDepth π.tree ≤ d` (plus leaf bound `≤ 2 ^ d`) and asymptotic family equivalence
     `InFP (Search ∘ F) ↔ PolylogTreeResDepth F`.

3. **Exact Two-Way Characterization `PLS^{dt}` ↔ Narrow/Low-Width `DAGRes` (`pls_dt_iff_dagRes`):**
   - **Converse compiler (`dagRes_to_iter_reduction`):** compiles any `π : DAGResProof F` of
     size `S` and width `w` into an explicit decision-tree reduction
     `DTReduction (w + 1) (w + 1) (Search(F)) (iterProblem S)` by reversing the proof DAG
     and routing each falsified derived clause to a falsified premise.
   - Combines with `cnf_queryRed_to_pls_yields_dagRes` to obtain the bidirectional
     quantitative equivalence between `PLS^{dt}` reductions to `Iter` and `DAGResProof`
     refutations, and connects to monotone circuit search via `RectDAG`.

4. **Exact Two-Way Characterization `PPA_p^{dt}` ↔ Low-Degree `NS_{𝔽_p}` (`ppa_p_dt_iff_ns_degree`):**
   - Develops Boolean multilinear polynomial expansion (`mlEval`, `mlOfTerm`) with Möbius
     uniqueness over any commutative ring `R`, proving that every clause axiom
     `clauseToCircuit (ZMod p) c` (`2 ≤ p`) is nonzero of formal degree `≥ (clauseVarList c).length`.
   - **Converse compiler (`ns_to_modPCount_reduction`):** compiles any
     `π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F)` (`2 ≤ p`) into an explicit
     `DTReduction π.degree 0 (Search(F)) (modPCountProblem p M hp)` via static inactive
     monomial `p`-blocking and local active clause-term `p`-blocking.
   - Combines with `cnf_queryRed_to_modPCount_yields_ns_deg` for the exact two-way
     characterization `ppa_p_dt_iff_ns_degree` (and `ppa_dt_iff_ns_f2_degree` for `p = 2`).

5. **`PPP^{dt}` ↔ `Pigeon` (`WPHP`/`PHP`) and Unified Duality Packaging:**
   - Unifies `Pigeon`, `PigeonZero`, `WeakPigeon`, and `BijectivePigeon` under `PPP^{dt}`
     with the master duality summary `gkrs_query_tfnp_proof_duality_summary`.

## References

- Mika Göös, Pritish Kamath, Robert Robere, and Dmitry Sokolov (2019), *Adventures in
  Monotone Complexity and TFNP*, ITCS 2019, LIPIcs vol. 124, Article 38, pp. 38:1–38:19.
- Paul Beame, Stephen Cook, Jeff Edmonds, Russell Impagliazzo, and Toniann Pitassi (1998),
  *The Relative Complexity of NP Search Problems*, J. Comput. System Sci. 57(1):3–19.
-/

set_option maxHeartbeats 1600000

namespace PNP.GKRSQueryTFNPDuality

open Finset
open PNP.QueryTFNP
open PNP.QueryTFNPBridge
open PNP.BCEIPTFNP
open PNP.FiniteSearch
open PNP.SATCertificate
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation
open PNP.IdealProofSystem
open PNP.PolynomialCalculusPHP
open PNP.TreeCPDensityCore
open PNP.GGKSResolutionLifting
open PNP.MonotoneCircuitFromResolutionLB
open PNP.PigeonholeVariantsAndTFNPAtlas

/-! ## Section 1: Query Search Problems, `DTReduction`, `FP^{dt}`, and Containment Diagram -/

/-- Total black-box query search problem (`TFNP^{dt}`), matching `QueryTFNPProblem`. -/
abbrev QuerySearchProb : Type 1 := QueryTFNPProblem

/-- Deterministic decision-tree reduction (`DTReduction qd sd S T`) from query search problem
`S` to `T` with query-simulation depth `≤ qd` and solution-recovery depth `≤ sd`. -/
abbrev DTReduction (qd sd : Nat) (S T : QuerySearchProb) : Type :=
  QueryReduces qd sd S T

/-- Canonical CNF falsified-clause search problem `Search(F)` for an unsatisfiable CNF `F`. -/
abbrev cnfSearchProb {n : Nat} (F : CNF n) (hunsat : F.Unsatisfiable) : QuerySearchProb :=
  cnfSearchProblem F hunsat

/-- Query-`FP` (`FP^{dt}`): a family of total query search problems solvable by deterministic
decision trees of polylogarithmic depth `c · (⌊log₂ (n + 2)⌋ + 1)^k`. -/
def InFP (F : Nat → QuerySearchProb) : Prop :=
  ∃ c k : Nat, ∀ n : Nat, SolvesDT (c * (Nat.log 2 (n + 2) + 1) ^ k) (F n)

/-- Any problem solvable in decision-tree depth `≤ d` reduces in depth `(0, d)` to any target
query search problem `T` whose answer type is inhabited (`a₀ : T.Ans`). -/
theorem solvesDT_reduces_to_target {d : Nat} {S T : QuerySearchProb} (a₀ : T.Ans)
    (hsol : SolvesDT d S) : Nonempty (DTReduction 0 d S T) := by
  obtain ⟨t, ht, hverify⟩ := hsol
  exact ⟨{
    queryMap := fun _ => .leaf a₀
    solMap := fun _ => t
    queryDepth := fun _ => trivial
    solDepth := fun _ => ht
    sound := fun x _ _ => hverify x
  }⟩

/-- Any family in `FP^{dt}` reduces via `PolylogReduces` to any family `G` whose index-`0`
problem has an inhabited answer type. -/
theorem inFP_polylogReduces_of_ans {F G : Nat → QuerySearchProb} (a₀ : (G 0).Ans)
    (hfp : InFP F) : PolylogReduces F G := by
  obtain ⟨c, k, hsol⟩ := hfp
  refine ⟨c, k, fun n => ?_⟩
  let b := c * (Nat.log 2 (n + 2) + 1) ^ k
  obtain ⟨r⟩ := solvesDT_reduces_to_target (T := G 0) a₀ (hsol n)
  exact ⟨0, Nat.zero_le _, ⟨r.mono (Nat.zero_le b) (Nat.le_refl b)⟩⟩

/-- `FP^{dt} ⊆ PLS^{dt}`: every polylog-depth query-solvable family reduces to `Iter`. -/
theorem fp_dt_subset_pls {F : Nat → QuerySearchProb} (h : InFP F) : InPLS F :=
  inFP_polylogReduces_of_ans (G := iterProblem) (0 : Fin 1) h

/-- `FP^{dt} ⊆ PPAD^{dt}`: every polylog-depth query-solvable family reduces to `EndOfLine`. -/
theorem fp_dt_subset_ppad {F : Nat → QuerySearchProb} (h : InFP F) : InPPAD F :=
  inFP_polylogReduces_of_ans (G := endOfLineProblem) (none : Option (Fin 1)) h

/-- `FP^{dt} ⊆ PLS^{dt} ∩ PPAD^{dt}`: exact bottom-of-the-diamond containment. -/
theorem fp_dt_subset_pls_cap_ppad {F : Nat → QuerySearchProb} (h : InFP F) :
    InPLS F ∧ InPPAD F :=
  ⟨fp_dt_subset_pls h, fp_dt_subset_ppad h⟩

/-- `PPAD^{dt} ⊆ PPA^{dt} ∩ PPP^{dt}`: exact middle-of-the-diamond containment. -/
theorem ppad_dt_subset_ppa_cap_ppp {F : Nat → QuerySearchProb} (h : InPPAD F) :
    InPPA F ∧ InPPP F :=
  ⟨ppad_subset_ppa h, ppads_subset_ppp (ppad_subset_ppads h)⟩

/-- **GKRS Query-`TFNP` Containment Diagram (`gkrs_tfnp_dt_containment_diagram`):**
Packages the complete inclusion lattice among `FP^{dt}`, `PLS^{dt}`, `PPAD^{dt}`,
`PPADS^{dt}`, `PPA^{dt} = PPA_2^{dt}`, `PWPP^{dt}`, and `PPP^{dt}`. -/
theorem gkrs_tfnp_dt_containment_diagram :
    (∀ F, InFP F → InPLS F ∧ InPPAD F) ∧
    (∀ F, InPPAD F → InPPADS F) ∧
    (∀ F, InPPADS F → InPPP F) ∧
    (∀ F, InPPAD F → InPPA F ∧ InPPP F) ∧
    (∀ F, InPPA F ↔ InPPAP 2 (by decide) F) ∧
    (∀ F, InPWPP F → InPPP F) :=
  ⟨fun _ => fp_dt_subset_pls_cap_ppad,
   fun _ => ppad_subset_ppads,
   fun _ => ppads_subset_ppp,
   fun _ => ppad_dt_subset_ppa_cap_ppp,
   fun F => ppa_eq_ppa2 F,
   fun _ => pwpp_subset_ppp⟩

/-! ## Section 2: Exact Characterization `FP^{dt}` ↔ Small-Depth `TreeRes` -/

/-- Polylogarithmic `TreeRes` depth predicate for an unsatisfiable family of CNFs. -/
def PolylogTreeResDepth (V : Nat → Nat) (F : ∀ n, CNF (V n)) : Prop :=
  ∃ c k : Nat, ∀ n : Nat,
    ∃ p : TreeResProof (F n), treeResDepth p.tree ≤ c * (Nat.log 2 (n + 2) + 1) ^ k

/-- **Exact Single-Instance Characterization (`fp_dt_iff_treeRes_depth`):**
`Search(F)` is solvable in decision-tree depth `≤ d` if and only if `F` admits a
`TreeResProof` of depth `≤ d` (moreover, the resulting tree has at most `2 ^ d` leaves). -/
theorem fp_dt_iff_treeRes_depth {n d : Nat} {F : CNF n} (hunsat : F.Unsatisfiable) :
    SolvesDT d (cnfSearchProb F hunsat) ↔
      ∃ p : TreeResProof F, treeResDepth p.tree ≤ d :=
  (treeRes_depth_iff_solvesDT hunsat).symm

/-- Leaf-size strengthened forward direction: `SolvesDT d (Search(F))` yields a `TreeResProof`
of depth `≤ d` and at most `2 ^ d` leaves. -/
theorem fp_dt_to_treeRes_depth_and_leaves {n d : Nat} {F : CNF n} (hunsat : F.Unsatisfiable)
    (h : SolvesDT d (cnfSearchProb F hunsat)) :
    ∃ p : TreeResProof F, treeResDepth p.tree ≤ d ∧ p.tree.leaves ≤ 2 ^ d :=
  solvesDT_to_treeRes hunsat h

/-- **Asymptotic Class Characterization (`inFP_iff_polylogTreeResDepth`):**
An unsatisfiable CNF family `F` has `Search(F) ∈ FP^{dt}` if and only if `F` admits
polylogarithmic-depth Tree Resolution refutations. -/
theorem inFP_iff_polylogTreeResDepth (V : Nat → Nat) (F : ∀ n, CNF (V n))
    (hunsat : ∀ n, (F n).Unsatisfiable) :
    InFP (fun n => cnfSearchProb (F n) (hunsat n)) ↔ PolylogTreeResDepth V F := by
  constructor
  · rintro ⟨c, k, hsol⟩
    refine ⟨c, k, fun n => (fp_dt_iff_treeRes_depth (hunsat n)).mp (hsol n)⟩
  · rintro ⟨c, k, htr⟩
    refine ⟨c, k, fun n => (fp_dt_iff_treeRes_depth (hunsat n)).mpr (htr n)⟩

/-! ## Section 3: Exact Two-Way Characterization `PLS^{dt}` ↔ Narrow/Low-Width `DAGRes` -/

/-! ### Part 3A: Generic Finite-Variable Decision-Tree Evaluator (`evalListDT`) -/

/-- Evaluate a continuation `cont : Assignment n → α` after querying every variable in `vs`
and overriding `acc` at those coordinates. -/
def evalListDT {n : Nat} {α : Type*} :
    List (Fin n) → Assignment n → (Assignment n → α) → QueryDT (Fin n) Bool α
  | [], acc, cont => .leaf (cont acc)
  | v :: vs, acc, cont =>
      .branch v fun b => evalListDT vs (fun u => if u = v then b else acc u) cont

/-- Depth bound for `evalListDT`: querying `vs` takes depth at most `vs.length`. -/
theorem evalListDT_depthLe {n : Nat} {α : Type*} (vs : List (Fin n)) (acc : Assignment n)
    (cont : Assignment n → α) :
    (evalListDT vs acc cont).DepthLe vs.length := by
  induction vs generalizing acc with
  | nil => trivial
  | cons v vs ih =>
      intro b
      exact ih (fun u => if u = v then b else acc u)

/-- Exact evaluation semantics of `evalListDT`: after querying `vs` against `x`, `acc` is
updated to `x` on every variable in `vs` and left unchanged outside `vs`. -/
theorem evalListDT_eval {n : Nat} {α : Type*} (vs : List (Fin n)) (acc x : Assignment n)
    (cont : Assignment n → α) :
    (evalListDT vs acc cont).eval x =
      cont (fun u => if u ∈ vs then x u else acc u) := by
  induction vs generalizing acc with
  | nil =>
      simp [evalListDT, QueryDT.eval]
  | cons v vs ih =>
      simp only [evalListDT, QueryDT.eval]
      rw [ih]
      congr 1
      funext u
      by_cases huvs : u ∈ vs
      · simp [huvs]
      · by_cases huv : u = v
        · subst huv; simp [huvs]
        · simp [huvs, huv]

/-- If `cont` depends only on variables in `vs`, then `evalListDT vs (fun _ => false) cont`
evaluates to `cont x` on every assignment `x`. -/
theorem evalListDT_eval_of_local {n : Nat} {α : Type*} (vs : List (Fin n))
    (cont : Assignment n → α)
    (hloc : ∀ x₁ x₂ : Assignment n, (∀ u ∈ vs, x₁ u = x₂ u) → cont x₁ = cont x₂)
    (x : Assignment n) :
    (evalListDT vs (fun _ => false) cont).eval x = cont x := by
  rw [evalListDT_eval]
  apply hloc
  intro u hu
  simp [hu]

/-- Clause evaluation depends only on variables in `clauseVarList c`. -/
theorem clause_eval_eq_of_eq_on_clauseVarList {n : Nat} (c : Clause n)
    {x₁ x₂ : Assignment n} (h : ∀ v ∈ clauseVarList c, x₁ v = x₂ v) :
    c.eval x₁ = c.eval x₂ := by
  induction c with
  | nil => rfl
  | cons lt ls ih =>
      have hlt : x₁ lt.var = x₂ lt.var := h lt.var (mem_clauseVarList_of_mem List.mem_cons_self)
      have hls : Clause.eval ls x₁ = Clause.eval ls x₂ :=
        ih fun v hv => h v (by
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ((mem_dedupList _ _).mp hv)
          exact mem_clauseVarList_of_mem (List.mem_cons_of_mem lt hl))
      simp only [Clause.eval_cons, Lit.eval, hlt, hls]

/-! ### Part 3B: Per-Step Extraction from `dagStepsValid` -/

/-- Extract the local step-validity certificate at index `i` from `dagStepsValid`. -/
theorem dagStepsValid_get_valid {n : Nat} {cnf : CNF n} :
    ∀ (steps : List (DAGResStep n)) (prev : List (Clause n)) (i : Nat) (hi : i < steps.length),
      dagStepsValid cnf prev steps = true →
      (steps[i]'hi).isValid cnf (prev ++ (steps.take i).map DAGResStep.clause) = true
  | [], _, _, hi, _ => (Nat.not_lt_zero _ hi).elim
  | s :: ss, prev, 0, _, hval => by
      simp only [dagStepsValid, Bool.and_eq_true] at hval
      simpa using hval.1
  | s :: ss, prev, i + 1, hi, hval => by
      simp only [dagStepsValid, Bool.and_eq_true] at hval
      have ih := dagStepsValid_get_valid ss (prev ++ [s.clause]) i (Nat.lt_of_succ_lt_succ hi) hval.2
      simpa [List.take, List.map, List.append_assoc] using ih

/-- If `c₀.all (fun lt => decide (lt ∈ c)) = true` and `c.eval x = false`, then `c₀.eval x = false`. -/
theorem clause_eval_false_of_subset {n : Nat} {c₀ c : Clause n} {x : Assignment n}
    (hsub : c₀.all (fun lt => decide (lt ∈ c)) = true) (hc : c.eval x = false) :
    c₀.eval x = false := by
  induction c₀ with
  | nil => rfl
  | cons lt ls ih =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hsub
      have hlt_false : lt.eval x = false := by
        cases hlt : lt.eval x with
        | false => rfl
        | true =>
            have hctrue : c.eval x = true := by
              rw [Clause.eval]
              exact List.any_eq_true.mpr ⟨lt, hsub.1, hlt⟩
            rw [hctrue] at hc; cases hc
      simp only [Clause.eval_cons, hlt_false, Bool.false_or]
      exact ih hsub.2

/-- Resolution falsification step: if `c` is falsified by `x` and `lt_piv` is falsified by `x`,
and every literal of `cP` is either `lt_piv` or in `c`, then `cP` is falsified by `x`. -/
theorem clause_eval_false_of_resolve_side {n : Nat} {cP c : Clause n} {ltPiv : Lit n}
    {x : Assignment n}
    (hsub : cP.all (fun lt => decide (lt = ltPiv) || decide (lt ∈ c)) = true)
    (hpiv : ltPiv.eval x = false) (hc : c.eval x = false) :
    cP.eval x = false := by
  induction cP with
  | nil => rfl
  | cons lt ls ih =>
      simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hsub
      have hlt_false : lt.eval x = false := by
        rcases hsub.1 with rfl | hmem
        · exact hpiv
        · cases hlt : lt.eval x with
          | false => rfl
          | true =>
              have hctrue : c.eval x = true := by
                rw [Clause.eval]
                exact List.any_eq_true.mpr ⟨lt, hmem, hlt⟩
              rw [hctrue] at hc; cases hc
      simp only [Clause.eval_cons, hlt_false, Bool.false_or]
      exact ih hsub.2

/-- Locate the index of a member `c ∈ cnf` as a `Fin cnf.length` (choice-free). -/
def findClauseIdxAux {n : Nat} (target : Clause n) :
    Nat → (cs : CNF n) → target ∈ cs → { idx : Nat // idx < cs.length ∧ cs[idx]? = some target }
  | _, [], h => False.elim (List.not_mem_nil h)
  | _, c :: cs, h =>
      if heq : c = target then
        ⟨0, Nat.zero_lt_succ _, by simp [heq]⟩
      else
        have hmem : target ∈ cs := by
          rcases List.mem_cons.mp h with rfl | htail
          · exact False.elim (heq rfl)
          · exact htail
        let res := findClauseIdxAux target 0 cs hmem
        ⟨res.1 + 1, Nat.succ_lt_succ res.2.1, by simpa using res.2.2⟩

/-- Choice-free `Fin cnf.length` index lookup for any `c ∈ cnf`. -/
def findClauseFin {n : Nat} (cnf : CNF n) (c : Clause n) (hc : c ∈ cnf) : Fin cnf.length :=
  let res := findClauseIdxAux c 0 cnf hc
  ⟨res.1, res.2.1⟩

/-- Specification of `findClauseFin`: indexing `cnf` at `findClauseFin cnf c hc` returns `c`. -/
theorem findClauseFin_get {n : Nat} (cnf : CNF n) (c : Clause n) (hc : c ∈ cnf) :
    cnf[(findClauseFin cnf c hc).val]'(findClauseFin cnf c hc).isLt = c := by
  dsimp only [findClauseFin]
  have h := (findClauseIdxAux c 0 cnf hc).2.2
  rw [List.getElem?_eq_getElem (findClauseIdxAux c 0 cnf hc).2.1] at h
  exact Option.some.inj h

/-! ### Part 3C: Converse Compiler `DAGRes` → `Iter` (`PLS^{dt}`) -/

/-- Reversed-step pointer function for `dagRes_to_iter_reduction` on `Fin (π.size + 1)`:
vertex `k < π.size` represents proof step `i = π.size - 1 - k` (so vertex `0` is the final
empty-clause step). When `π.steps[i].clause` is falsified by `x`, an internal `weaken` or
`resolve` step points strictly forward (`k < next`) to a falsified premise; axiom steps,
satisfied steps, and the sentinel `k = π.size` self-loop. -/
def dagResIterNext {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) (x : Assignment n)
    (k : Fin (π.size + 1)) : Fin (π.size + 1) :=
  if hk : k.val < π.steps.length then
    let i : Nat := π.steps.length - 1 - k.val
    have hi : i < π.steps.length := by omega
    match π.steps[i]'hi with
    | .axiomClause _ => k
    | .weaken idx c =>
        if c.eval x = false ∧ idx < i then
          ⟨π.steps.length - 1 - idx, by change _ < π.steps.length + 1; omega⟩
        else k
    | .resolve v iL iR c =>
        if c.eval x = false ∧ iL < i ∧ iR < i then
          if x v = false then
            ⟨π.steps.length - 1 - iL, by change _ < π.steps.length + 1; omega⟩
          else
            ⟨π.steps.length - 1 - iR, by change _ < π.steps.length + 1; omega⟩
        else k
  else k

/-- Query list needed to compute `dagResIterNext π · k` locally (`≤ π.width + 1` variables). -/
def dagResIterQueryVars {n : Nat} {cnf : CNF n} (π : DAGResProof cnf)
    (k : Fin (π.size + 1)) : List (Fin n) :=
  if hk : k.val < π.steps.length then
    let i : Nat := π.steps.length - 1 - k.val
    have hi : i < π.steps.length := by omega
    match π.steps[i]'hi with
    | .axiomClause _ => []
    | .weaken _ c => clauseVarList c
    | .resolve v _ _ c => v :: clauseVarList c
  else []

/-- The query variable list at every vertex of `dagResIterNext` has length `≤ π.width + 1`. -/
theorem dagResIterQueryVars_length_le {n : Nat} {cnf : CNF n} (π : DAGResProof cnf)
    (k : Fin (π.size + 1)) :
    (dagResIterQueryVars π k).length ≤ π.width + 1 := by
  unfold dagResIterQueryVars
  split_ifs with hk
  · dsimp only
    set i : Nat := π.steps.length - 1 - k.val
    have hi : i < π.steps.length := by omega
    have hmem : (π.steps[i]'hi) ∈ π.steps := List.getElem_mem hi
    have hcw : clauseWidth (π.steps[i]'hi).clause ≤ π.width :=
      clauseWidth_le_dagStepsWidth hmem
    cases hs : π.steps[i]'hi with
    | axiomClause c =>
        simp
    | weaken idx c =>
        rw [hs] at hcw
        exact Nat.le_trans (clauseVarList_length_le_clauseWidth c) (Nat.le_succ_of_le hcw)
    | resolve v iL iR c =>
        rw [hs] at hcw
        exact Nat.succ_le_succ (Nat.le_trans (clauseVarList_length_le_clauseWidth c) hcw)
  · simp

/-- `dagResIterNext π · k` depends only on the variables in `dagResIterQueryVars π k`. -/
theorem dagResIterNext_local {n : Nat} {cnf : CNF n} (π : DAGResProof cnf)
    (k : Fin (π.size + 1)) {x₁ x₂ : Assignment n}
    (h : ∀ u ∈ dagResIterQueryVars π k, x₁ u = x₂ u) :
    dagResIterNext π x₁ k = dagResIterNext π x₂ k := by
  unfold dagResIterNext
  unfold dagResIterQueryVars at h
  split_ifs with hk
  · dsimp only
    simp only [hk, ↓reduceDIte] at h
    set i : Nat := π.steps.length - 1 - k.val
    have hi : i < π.steps.length := by omega
    cases hs : π.steps[i]'hi with
    | axiomClause c => rfl
    | weaken idx c =>
        rw [hs] at h
        have hce : c.eval x₁ = c.eval x₂ := clause_eval_eq_of_eq_on_clauseVarList c h
        simp [hce]
    | resolve v iL iR c =>
        rw [hs] at h
        have hv : x₁ v = x₂ v := h v List.mem_cons_self
        have hce : c.eval x₁ = c.eval x₂ :=
          clause_eval_eq_of_eq_on_clauseVarList c fun u hu => h u (List.mem_cons_of_mem v hu)
        simp [hv, hce]
  · rfl

/-- Decision tree computing `dagResIterNext π · k` in depth `≤ π.width + 1`. -/
def dagResIterQueryDT {n : Nat} {cnf : CNF n} (π : DAGResProof cnf)
    (k : Fin (π.size + 1)) : QueryDT (Fin n) Bool (Fin (π.size + 1)) :=
  evalListDT (dagResIterQueryVars π k) (fun _ => false) (fun x => dagResIterNext π x k)

/-- Exact evaluation of `dagResIterQueryDT`. -/
theorem dagResIterQueryDT_eval {n : Nat} {cnf : CNF n} (π : DAGResProof cnf)
    (k : Fin (π.size + 1)) (x : Assignment n) :
    (dagResIterQueryDT π k).eval x = dagResIterNext π x k :=
  evalListDT_eval_of_local _ _ (fun _ _ h => dagResIterNext_local π k h) x

/-- Depth bound `≤ π.width + 1` for `dagResIterQueryDT`. -/
theorem dagResIterQueryDT_depthLe {n : Nat} {cnf : CNF n} (π : DAGResProof cnf)
    (k : Fin (π.size + 1)) :
    (dagResIterQueryDT π k).DepthLe (π.width + 1) :=
  QueryDT.depthLe_mono (dagResIterQueryVars_length_le π k) (evalListDT_depthLe _ _ _)

/-- Helper: if `k < π.steps.length` and `π.steps[π.steps.length - 1 - k].clause` is falsified
by `x`, then either that step is an `axiomClause` (with `c ∈ cnf` and `c.eval x = false`), or
`k < dagResIterNext π x k` and the target vertex `u = dagResIterNext π x k` satisfies
`u < π.steps.length` and `π.steps[π.steps.length - 1 - u].clause.eval x = false`. -/
theorem dagResIterNext_step_spec {n : Nat} {cnf : CNF n} (π : DAGResProof cnf)
    (x : Assignment n) (k : Fin (π.size + 1)) (hk : k.val < π.steps.length)
    (hfalse : (π.steps[π.steps.length - 1 - k.val]'(by omega)).clause.eval x = false) :
    (∃ c, π.steps[π.steps.length - 1 - k.val]'(by omega) = .axiomClause c ∧
        c ∈ cnf ∧ c.eval x = false) ∨
    (k < dagResIterNext π x k ∧ (dagResIterNext π x k).val < π.steps.length ∧
      (π.steps[π.steps.length - 1 - (dagResIterNext π x k).val]'(by omega)).clause.eval x =
        false) := by
  set i : Nat := π.steps.length - 1 - k.val
  have hi : i < π.steps.length := by omega
  have hval := dagStepsValid_get_valid π.steps [] i hi π.valid
  simp only [List.nil_append] at hval
  let prev := (π.steps.take i).map DAGResStep.clause
  change (π.steps[i]'hi).isValid cnf prev = true at hval
  have hprev_len : prev.length = i := by
    simp [prev, List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  cases hs : π.steps[i]'hi with
  | axiomClause c =>
      rw [hs] at hval hfalse
      simp only [DAGResStep.isValid, decide_eq_true_eq] at hval
      exact Or.inl ⟨c, rfl, hval, hfalse⟩
  | weaken idx c =>
      rw [hs] at hval hfalse
      dsimp only [DAGResStep.clause] at hfalse
      simp only [DAGResStep.isValid] at hval
      cases hget : prev[idx]? with
      | none => rw [hget] at hval; cases hval
      | some c₀ =>
          rw [hget] at hval
          obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hget
          have hidx_lt : idx < i := by omega
          have hc₀_eq : (π.steps[idx]'(Nat.lt_trans hidx_lt hi)).clause = c₀ := by
            simpa [prev, List.getElem_map, List.getElem_take] using heq
          have hnext : dagResIterNext π x k = ⟨π.steps.length - 1 - idx, by
              change _ < π.steps.length + 1; omega⟩ := by
            unfold dagResIterNext
            simp only [hk, ↓reduceDIte]
            dsimp only [i] at hs hidx_lt
            simp only [hs, hfalse, hidx_lt, and_self, ↓reduceIte]
          right
          refine ⟨?_, ?_, ?_⟩
          · rw [hnext]; change k.val < π.steps.length - 1 - idx; omega
          · rw [hnext]; dsimp only; omega
          · have hsub : (π.steps[idx]'(Nat.lt_trans hidx_lt hi)).clause.eval x = false := by
              rw [hc₀_eq]
              exact clause_eval_false_of_subset hval hfalse
            have heqIdx : π.steps.length - 1 - (dagResIterNext π x k).val = idx := by
              rw [hnext]; dsimp only; omega
            simp only [heqIdx]
            exact hsub
  | resolve v iL iR c =>
      rw [hs] at hval hfalse
      dsimp only [DAGResStep.clause] at hfalse
      simp only [DAGResStep.isValid] at hval
      cases hL : prev[iL]? with
      | none => rw [hL] at hval; cases hval
      | some cL =>
          rw [hL] at hval
          cases hR : prev[iR]? with
          | none => rw [hR] at hval; cases hval
          | some cR =>
              rw [hR] at hval
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
              obtain ⟨hltL, heqL⟩ := List.getElem?_eq_some_iff.mp hL
              obtain ⟨hltR, heqR⟩ := List.getElem?_eq_some_iff.mp hR
              have hiL : iL < i := by omega
              have hiR : iR < i := by omega
              have hcL_eq : (π.steps[iL]'(Nat.lt_trans hiL hi)).clause = cL := by
                simpa [prev, List.getElem_map, List.getElem_take] using heqL
              have hcR_eq : (π.steps[iR]'(Nat.lt_trans hiR hi)).clause = cR := by
                simpa [prev, List.getElem_map, List.getElem_take] using heqR
              cases hxv : x v with
              | false =>
                  have hnext : dagResIterNext π x k = ⟨π.steps.length - 1 - iL, by
                      change _ < π.steps.length + 1; omega⟩ := by
                    unfold dagResIterNext
                    simp only [hk, ↓reduceDIte]
                    dsimp only [i] at hs hiL hiR
                    simp only [hs, hfalse, hiL, hiR, hxv, and_self, ↓reduceIte]
                  right
                  refine ⟨?_, ?_, ?_⟩
                  · rw [hnext]; change k.val < π.steps.length - 1 - iL; omega
                  · rw [hnext]; dsimp only; omega
                  · have hsub : (π.steps[iL]'(Nat.lt_trans hiL hi)).clause.eval x = false := by
                      rw [hcL_eq]
                      exact clause_eval_false_of_resolve_side hval.1.2 (by simp [Lit.eval, hxv])
                        hfalse
                    have heqIdx : π.steps.length - 1 - (dagResIterNext π x k).val = iL := by
                      rw [hnext]; dsimp only; omega
                    simp only [heqIdx]
                    exact hsub
              | true =>
                  have hnext : dagResIterNext π x k = ⟨π.steps.length - 1 - iR, by
                      change _ < π.steps.length + 1; omega⟩ := by
                    unfold dagResIterNext
                    simp only [hk, ↓reduceDIte]
                    dsimp only [i] at hs hiL hiR
                    simp only [hs, hfalse, hiL, hiR, hxv, and_self, ↓reduceIte,
                      Bool.true_eq_false]
                  right
                  refine ⟨?_, ?_, ?_⟩
                  · rw [hnext]; change k.val < π.steps.length - 1 - iR; omega
                  · rw [hnext]; dsimp only; omega
                  · have hsub : (π.steps[iR]'(Nat.lt_trans hiR hi)).clause.eval x = false := by
                      rw [hcR_eq]
                      exact clause_eval_false_of_resolve_side hval.2 (by simp [Lit.eval, hxv])
                        hfalse
                    have heqIdx : π.steps.length - 1 - (dagResIterNext π x k).val = iR := by
                      rw [hnext]; dsimp only; omega
                    simp only [heqIdx]
                    exact hsub

/-- Helper: whenever `k < dagResIterNext π x k`, we must have `k.val < π.steps.length` and
`π.steps[π.steps.length - 1 - k.val].clause.eval x = false`. -/
theorem dagResIterNext_lt_imp_false {n : Nat} {cnf : CNF n} (π : DAGResProof cnf)
    (x : Assignment n) (k : Fin (π.size + 1)) (hlt : k < dagResIterNext π x k) :
    ∃ (hk : k.val < π.steps.length),
      (π.steps[π.steps.length - 1 - k.val]'(by omega)).clause.eval x = false := by
  by_cases hk : k.val < π.steps.length
  · refine ⟨hk, ?_⟩
    unfold dagResIterNext at hlt
    simp only [hk, ↓reduceDIte] at hlt
    set i : Nat := π.steps.length - 1 - k.val
    have hi : i < π.steps.length := by omega
    cases hs : π.steps[i]'hi with
    | axiomClause c =>
        dsimp only [i] at hs
        rw [hs] at hlt; exact False.elim (lt_irrefl k hlt)
    | weaken idx c =>
        dsimp only [i] at hs
        rw [hs] at hlt
        dsimp only [DAGResStep.clause]
        by_cases hc : c.eval x = false
        · exact hc
        · simp only [hc] at hlt
          exact False.elim (lt_irrefl k hlt)
    | resolve v iL iR c =>
        dsimp only [i] at hs
        rw [hs] at hlt
        dsimp only [DAGResStep.clause]
        by_cases hc : c.eval x = false
        · exact hc
        · simp only [hc] at hlt
          exact False.elim (lt_irrefl k hlt)
  · unfold dagResIterNext at hlt
    simp only [hk, ↓reduceDIte] at hlt
    exact False.elim (lt_irrefl k hlt)

/-- Decode a vertex `u : Fin (π.size + 1)` into a `Fin cnf.length` when step
`π.steps.length - 1 - u` is an `axiomClause` in `cnf` (returning `⟨0, hpos⟩` otherwise). -/
def decodeAxiomVertex {n : Nat} {cnf : CNF n} (hpos : 0 < cnf.length)
    (π : DAGResProof cnf) (u : Fin (π.size + 1)) : Fin cnf.length :=
  if hu : u.val < π.steps.length then
    let i : Nat := π.steps.length - 1 - u.val
    have hi : i < π.steps.length := by omega
    match π.steps[i]'hi with
    | .axiomClause c =>
        if hc : c ∈ cnf then findClauseFin cnf c hc else ⟨0, hpos⟩
    | _ => ⟨0, hpos⟩
  else ⟨0, hpos⟩

/-- Specification of `decodeAxiomVertex`: if step `π.steps.length - 1 - u` is `.axiomClause c`
with `c ∈ cnf` and `c.eval x = false`, then `decodeAxiomVertex` returns a clause falsified by `x`. -/
theorem decodeAxiomVertex_spec {n : Nat} {cnf : CNF n} (hpos : 0 < cnf.length)
    (π : DAGResProof cnf) (x : Assignment n) (u : Fin (π.size + 1)) (hu : u.val < π.steps.length)
    (c : Clause n)
    (hs : π.steps[π.steps.length - 1 - u.val]'(by omega) = .axiomClause c)
    (hc : c ∈ cnf) (hfalse : c.eval x = false) :
    (cnf[(decodeAxiomVertex hpos π u).val]'(decodeAxiomVertex hpos π u).isLt).eval x = false := by
  unfold decodeAxiomVertex
  simp only [hu, ↓reduceDIte, hs, hc]
  rw [findClauseFin_get]
  exact hfalse

/-- **Converse `DAGRes` → `PLS^{dt}` (`Iter`) Compiler (`dagRes_to_iter_reduction`):**
Every general `DAGResProof F` of size `S = π.size` and width `w = π.width` compiles into an
explicit decision-tree reduction `DTReduction (w + 1) (w + 1) (Search(F)) (iterProblem S)`. -/
def dagRes_to_iter_reduction {n : Nat} {F : CNF n} (hunsat : F.Unsatisfiable)
    (π : DAGResProof F) :
    DTReduction (π.width + 1) (π.width + 1) (cnfSearchProb F hunsat) (iterProblem π.size) :=
  have hFpos : 0 < F.length := by
    cases hF : F with
    | nil =>
        have hu := hunsat (fun _ => false)
        rw [hF] at hu; cases hu
    | cons _ _ => exact Nat.zero_lt_succ _
  { queryMap := fun k => dagResIterQueryDT π k
    solMap := fun (v : Fin (π.size + 1)) =>
      (dagResIterQueryDT π v).map fun u =>
        if v = 0 ∧ u = 0 then decodeAxiomVertex hFpos π 0
        else decodeAxiomVertex hFpos π u
    queryDepth := fun k => dagResIterQueryDT_depthLe π k
    solDepth := fun v => QueryDT.map_depthLe _ (dagResIterQueryDT_depthLe π v)
    sound := fun (x : Assignment n) (v : Fin (π.size + 1)) hIter => by
      have hord : ∀ k, (dagResIterQueryDT π k).eval x = dagResIterNext π x k :=
        fun k => dagResIterQueryDT_eval π k x
      have hfn : (fun k => (dagResIterQueryDT π k).eval x) = dagResIterNext π x :=
        funext hord
      dsimp only [iterProblem] at hIter
      change iterVerify (fun k => (dagResIterQueryDT π k).eval x) v = true at hIter
      rw [hfn] at hIter
      dsimp only [iterVerify] at hIter
      rw [decide_eq_true_eq] at hIter
      dsimp only [cnfSearchProb, cnfSearchProblem]
      rw [QueryDT.map_eval, dagResIterQueryDT_eval]
      have hposSize : 0 < π.steps.length := List.length_pos_iff_ne_nil.mpr π.nonempty
      rcases hIter with ⟨hv0, hnext0⟩ | ⟨hlt, hle⟩
      · subst hv0
        simp only [hnext0, and_self, ↓reduceIte]
        have h0false : (π.steps[π.steps.length - 1 - 0]'(by omega)).clause.eval x = false := by
          have hlast := π.last_nil
          rw [List.getLast_eq_getElem] at hlast
          simpa using congrArg (fun c => Clause.eval c x) hlast
        rcases dagResIterNext_step_spec π x 0 hposSize h0false with
          ⟨c, hs, hc, hcf⟩ | ⟨hlt0, _, _⟩
        · exact decodeAxiomVertex_spec hFpos π x 0 hposSize c hs hc hcf
        · rw [hnext0] at hlt0; exact False.elim (lt_irrefl _ hlt0)
      · have hnot0 : ¬ (v = 0 ∧ dagResIterNext π x v = 0) := by
          rintro ⟨rfl, h0⟩; rw [h0] at hlt; exact lt_irrefl _ hlt
        simp only [hnot0, ↓reduceIte]
        obtain ⟨hv_lt, hv_false⟩ := dagResIterNext_lt_imp_false π x v hlt
        rcases dagResIterNext_step_spec π x v hv_lt hv_false with
          ⟨c, hs, _, _⟩ | ⟨_, hu_lt, hu_false⟩
        · unfold dagResIterNext at hlt
          simp only [hv_lt, ↓reduceDIte, hs] at hlt
          exact False.elim (lt_irrefl _ hlt)
        · set u := dagResIterNext π x v
          rcases dagResIterNext_step_spec π x u hu_lt hu_false with
            ⟨c, hs, hc, hcf⟩ | ⟨hult, _, _⟩
          · exact decodeAxiomVertex_spec hFpos π x u hu_lt c hs hc hcf
          · exact False.elim ((not_lt_of_ge hle) hult) }

/-- **Exact Quantitative Two-Way Characterization (`pls_dt_iff_dagRes`):**
- Forward (`DAGRes` → `PLS^{dt}`): any `DAGResProof F` of size `S` and width `w` compiles into
  a decision-tree reduction `DTReduction (w + 1) (w + 1) (Search(F)) (iterProblem S)`.
- Backward (`PLS^{dt}` → `DAGRes`): any decision-tree reduction
  `DTReduction qd sd (Search(F)) (iterProblem M)` compiles into a `DAGResProof F` of size
  at most `(M + 2) * 5 * 2 ^ (2 * qd + sd)`. -/
theorem pls_dt_iff_dagRes {n : Nat} {F : CNF n} (hunsat : F.Unsatisfiable) :
    (∀ π : DAGResProof F,
      Nonempty (DTReduction (π.width + 1) (π.width + 1) (cnfSearchProb F hunsat)
        (iterProblem π.size))) ∧
    (∀ {qd sd M : Nat},
      DTReduction qd sd (cnfSearchProb F hunsat) (iterProblem M) →
      ∃ π : DAGResProof F, π.size ≤ (M + 2) * 5 * 2 ^ (2 * qd + sd)) := by
  refine ⟨fun π => ⟨dagRes_to_iter_reduction hunsat π⟩, fun r => ?_⟩
  obtain ⟨π, hsz⟩ := cnf_queryRed_to_pls_yields_dagRes hunsat r
  exact ⟨π, hsz⟩

/-- **GKRS `PLS^{dt}` ↔ Monotone Circuit Search Bridge (`pls_dt_monotoneCircuit_kw_bridge`):**
Connects `PLS^{dt}` (`Iter` / `DAGRes`) to lifted Karchmer–Wigderson monotone circuit search:
1. Any `PLS^{dt}` reduction `Search(F) → iterProblem M` of depth `(qd, sd)` yields a
   `DAGResProof F` of size `≤ (M + 2) * 5 * 2 ^ (2 * qd + sd)`.
2. Any well-formed `MonotoneCircuit` computing `liftedMonotoneFn F m` (`1 ≤ m`) yields a
   `RectDAG` of size `≤ 3 * C.size + 1` solving `liftedSearchCNF F m`, and under the GGKS
   parameter regime (`1 ≤ N`, `d ≤ N`, `512 * N ≤ M`), a `DAGRes` width lower bound `> 3 * d`
   forces `M ^ d < 4 * (3 * C.size + 1)`. -/
theorem pls_dt_monotoneCircuit_kw_bridge {N : Nat} {F : CNF N} (hunsat : F.Unsatisfiable) :
    (∀ {qd sd M : Nat},
      DTReduction qd sd (cnfSearchProb F hunsat) (iterProblem M) →
      ∃ π : DAGResProof F, π.size ≤ (M + 2) * 5 * 2 ^ (2 * qd + sd)) ∧
    (∀ {m : Nat} (_hm : 1 ≤ m) (C : MonotoneCircuit (liftedInputLen F m)),
      C.WellFormed → (∀ u, C.eval u = liftedMonotoneFn F m u) →
      ∃ D : PNP.RectangleDAGCore.RectDAG (XDom N m) (YDom N m) (Clause N)
          (liftedSearchCNF F m),
        D.size ≤ 3 * C.size + 1) ∧
    (∀ {d M : Nat}, 1 ≤ N → 1 ≤ d → d ≤ N → 512 * N ≤ M →
      (∀ π : DAGResProof F, 3 * d < π.width) →
      ∀ (C : MonotoneCircuit (liftedInputLen F (M ^ 5))),
        C.WellFormed → (∀ u, C.eval u = liftedMonotoneFn F (M ^ 5) u) →
        M ^ d < 4 * (3 * C.size + 1)) := by
  refine ⟨fun r => (pls_dt_iff_dagRes hunsat).2 r, ?_, ?_⟩
  · intro m hm C hWF hcomp
    let res := monotoneCircuit_to_liftedSearch_rectDAG hunsat hm C hWF hcomp
    exact ⟨res.1, res.2⟩
  · intro d M hN hd1 hdN hM hw C hWF hcomp
    exact (monotoneCircuit_exp_lb_from_res_width hN hd1 hdN hM hunsat hw C hWF hcomp).1

/-! ## Section 4: Exact Two-Way Characterization `PPA_p^{dt}` ↔ Low-Degree `NS_{𝔽_p}` -/

/-! ### Part 4A: Boolean Multilinear Expansion and Möbius Uniqueness over Any `CommRing` -/

/-- Evaluate a multilinear coefficient table `f : Finset (Fin n) → R` on a Boolean assignment
`x : Assignment n`: `∑_{S : ∀ v ∈ S, x v = true} f S`. -/
def mlEval {R : Type} [CommRing R] {n : Nat} (f : Finset (Fin n) → R) (x : Assignment n) : R :=
  ∑ S : Finset (Fin n), if ∀ v ∈ S, x v = true then f S else 0

/-- Multilinear evaluation is additive in the coefficient table. -/
theorem mlEval_add {R : Type} [CommRing R] {n : Nat} (f g : Finset (Fin n) → R)
    (x : Assignment n) :
    mlEval (fun S => f S + g S) x = mlEval f x + mlEval g x := by
  unfold mlEval
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs <;> simp

/-- Multilinear evaluation commutes with finite sums of coefficient tables. -/
theorem mlEval_sum {R : Type} [CommRing R] {n : Nat} {ι : Type*} (I : Finset ι)
    (f : ι → Finset (Fin n) → R) (x : Assignment n) :
    mlEval (fun S => ∑ i ∈ I, f i S) x = ∑ i ∈ I, mlEval (f i) x := by
  unfold mlEval
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs
  · rfl
  · simp

/-- Characteristic Boolean assignment of a finite set `S : Finset (Fin n)`. -/
def indicatorAssign {n : Nat} (S : Finset (Fin n)) : Assignment n :=
  fun v => decide (v ∈ S)

/-- Evaluating `mlEval f` on `indicatorAssign S` sums `f T` over all `T ⊆ S`. -/
theorem mlEval_indicatorAssign {R : Type} [CommRing R] {n : Nat}
    (f : Finset (Fin n) → R) (S : Finset (Fin n)) :
    mlEval f (indicatorAssign S) = ∑ T ∈ S.powerset, f T := by
  unfold mlEval
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext T
  simp [indicatorAssign, Finset.subset_iff]

/-- **Boolean Möbius Uniqueness Theorem (`mlEval_eq_imp_eq`):**
Over any commutative ring `R`, two multilinear coefficient tables agreeing on all Boolean
assignments `x : Assignment n` are identically equal at every `S : Finset (Fin n)`. -/
theorem mlEval_eq_imp_eq {R : Type} [CommRing R] {n : Nat} {f g : Finset (Fin n) → R}
    (h : ∀ x : Assignment n, mlEval f x = mlEval g x) :
    ∀ S : Finset (Fin n), f S = g S := by
  intro S
  suffices hgen : ∀ k (T : Finset (Fin n)), T.card = k → f T = g T from hgen S.card S rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro T hcard
      have hev := h (indicatorAssign T)
      rw [mlEval_indicatorAssign, mlEval_indicatorAssign] at hev
      have hmem : T ∈ T.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl T)
      rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem] at hev
      have hrest : ∑ U ∈ T.powerset.erase T, f U = ∑ U ∈ T.powerset.erase T, g U := by
        refine Finset.sum_congr rfl fun U hU => ?_
        have hne : U ≠ T := (Finset.mem_erase.mp hU).1
        have hsub : U ⊆ T := Finset.mem_powerset.mp (Finset.mem_erase.mp hU).2
        have hssub : U ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
        have hlt : U.card < k := hcard ▸ Finset.card_lt_card hssub
        exact ih U.card hlt U rfl
      rw [hrest] at hev
      exact add_right_cancel hev

/-- Multiply a multilinear table `g` by the Boolean variable `x_v` (`x_v^2 = x_v`). -/
def mlStepVar {R : Type} [CommRing R] {n : Nat} (v : Fin n) (g : Finset (Fin n) → R) :
    Finset (Fin n) → R :=
  fun S => if v ∈ S then g S + g (S.erase v) else 0

/-- Multiply a multilinear table `g` by `(1 - x_v)`. -/
def mlStepOneSubVar {R : Type} [CommRing R] {n : Nat} (v : Fin n) (g : Finset (Fin n) → R) :
    Finset (Fin n) → R :=
  fun S => g S - mlStepVar v g S

/-- Exact evaluation of `mlStepVar`: `mlEval (mlStepVar v g) x = (if x v then 1 else 0) * mlEval g x`. -/
theorem mlEval_mlStepVar {R : Type} [CommRing R] {n : Nat} (v : Fin n)
    (g : Finset (Fin n) → R) (x : Assignment n) :
    mlEval (mlStepVar v g) x = boolAssignToRing R x v * mlEval g x := by
  cases hxv : x v with
  | false =>
      have hb : boolAssignToRing R x v = 0 := by simp [boolAssignToRing, hxv]
      rw [hb, zero_mul]
      unfold mlEval mlStepVar
      refine Finset.sum_eq_zero fun S _ => ?_
      split_ifs with hall hv
      · have := hall v hv; rw [hxv] at this; cases this
      · rfl
      · rfl
  | true =>
      have hb : boolAssignToRing R x v = 1 := by simp [boolAssignToRing, hxv]
      rw [hb, one_mul]
      let P : Finset (Finset (Fin n)) := Finset.univ.filter fun S => ∀ u ∈ S, x u = true
      have hLHS : mlEval (mlStepVar v g) x =
          ∑ S ∈ P.filter (fun S => v ∈ S), (g S + g (S.erase v)) := by
        unfold mlEval mlStepVar
        rw [← Finset.sum_filter]
        change ∑ S ∈ P, (if v ∈ S then g S + g (S.erase v) else 0) = _
        rw [← Finset.sum_filter]
      have hRHS : mlEval g x =
          (∑ S ∈ P.filter (fun S => v ∈ S), g S) +
          (∑ S ∈ P.filter (fun S => v ∉ S), g S) := by
        unfold mlEval
        rw [← Finset.sum_filter]
        exact (Finset.sum_filter_add_sum_filter_not P (fun S => v ∈ S) g).symm
      rw [hLHS, hRHS, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_bij (fun S _ => S.erase v) ?_ ?_ ?_ ?_
      · intro S hS
        have hSP : S ∈ P := (Finset.mem_filter.mp hS).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩,
          Finset.notMem_erase v S⟩
        exact (Finset.mem_filter.mp hSP).2 u (Finset.mem_of_mem_erase hu)
      · intro S₁ hS₁ S₂ hS₂ heq
        have hv1 : v ∈ S₁ := (Finset.mem_filter.mp hS₁).2
        have hv2 : v ∈ S₂ := (Finset.mem_filter.mp hS₂).2
        rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, heq]
      · intro T hT
        have hTP : T ∈ P := (Finset.mem_filter.mp hT).1
        have hvT : v ∉ T := (Finset.mem_filter.mp hT).2
        refine ⟨insert v T, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun u hu => ?_⟩, Finset.mem_insert_self v T⟩, Finset.erase_insert hvT⟩
        rcases Finset.mem_insert.mp hu with rfl | huT
        · exact hxv
        · exact (Finset.mem_filter.mp hTP).2 u huT
      · intro _ _; rfl

/-- Exact evaluation of `mlStepOneSubVar`:
`mlEval (mlStepOneSubVar v g) x = (1 - boolAssignToRing R x v) * mlEval g x`. -/
theorem mlEval_mlStepOneSubVar {R : Type} [CommRing R] {n : Nat} (v : Fin n)
    (g : Finset (Fin n) → R) (x : Assignment n) :
    mlEval (mlStepOneSubVar v g) x = (1 - boolAssignToRing R x v) * mlEval g x := by
  have hsub : mlEval (mlStepOneSubVar v g) x = mlEval g x - mlEval (mlStepVar v g) x := by
    unfold mlEval mlStepOneSubVar
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> simp
  rw [hsub, mlEval_mlStepVar]
  ring

/-- Support bound for `mlStepVar`: if `g` is supported on subsets of `U`, then `mlStepVar v g`
is supported on subsets of `insert v U`. -/
theorem mlStepVar_support {R : Type} [CommRing R] {n : Nat} (v : Fin n)
    {g : Finset (Fin n) → R} {U : Finset (Fin n)} (hg : ∀ S, g S ≠ 0 → S ⊆ U) :
    ∀ S, mlStepVar v g S ≠ 0 → S ⊆ insert v U := by
  intro S hne
  unfold mlStepVar at hne
  split_ifs at hne with hv
  · by_cases h1 : g S ≠ 0
    · exact Finset.Subset.trans (hg S h1) (Finset.subset_insert v U)
    · push Not at h1
      rw [h1, zero_add] at hne
      have hsub := hg (S.erase v) hne
      intro u hu
      by_cases huv : u = v
      · subst huv; exact Finset.mem_insert_self u U
      · exact Finset.mem_insert_of_mem (hsub (Finset.mem_erase.mpr ⟨huv, hu⟩))
  · exact False.elim (hne rfl)

/-- Support bound for `mlStepOneSubVar`. -/
theorem mlStepOneSubVar_support {R : Type} [CommRing R] {n : Nat} (v : Fin n)
    {g : Finset (Fin n) → R} {U : Finset (Fin n)} (hg : ∀ S, g S ≠ 0 → S ⊆ U) :
    ∀ S, mlStepOneSubVar v g S ≠ 0 → S ⊆ insert v U := by
  intro S hne
  unfold mlStepOneSubVar at hne
  by_cases h1 : g S ≠ 0
  · exact Finset.Subset.trans (hg S h1) (Finset.subset_insert v U)
  · push Not at h1
    rw [h1, zero_sub, neg_ne_zero] at hne
    exact mlStepVar_support v hg S hne

/-- Fold a clause `cl` onto a multilinear coefficient table `g`, multiplying by
`∏_{l ∈ cl} (if l.sign then 1 - x_{l.var} else x_{l.var})`. -/
def mlMulClause {R : Type} [CommRing R] {n : Nat} :
    Clause n → (Finset (Fin n) → R) → (Finset (Fin n) → R)
  | [], g => g
  | l :: ls, g =>
      mlMulClause ls (if l.sign then mlStepOneSubVar l.var g else mlStepVar l.var g)

/-- Exact evaluation of `mlMulClause` against `clauseToCircuit R cl`. -/
theorem mlEval_mlMulClause {R : Type} [CommRing R] {n : Nat} (cl : Clause n)
    (g : Finset (Fin n) → R) (x : Assignment n) :
    mlEval (mlMulClause cl g) x =
      (clauseToCircuit R cl).eval (boolAssignToRing R x) * mlEval g x := by
  unfold AlgCircuit.eval
  rw [evalHom_clauseToCircuit]
  induction cl generalizing g with
  | nil => simp [mlMulClause]
  | cons l ls ih =>
      simp only [mlMulClause, List.map_cons, List.prod_cons]
      rw [ih]
      cases hsgn : l.sign with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, mlEval_mlStepVar]
          ring
      | true =>
          simp only [↓reduceIte, mlEval_mlStepOneSubVar]
          ring

/-- Support bound for `mlMulClause`: every nonzero subset lies in `U ∪ (clauseVarList cl).toFinset`. -/
theorem mlMulClause_support {R : Type} [CommRing R] {n : Nat} :
    ∀ (cl : Clause n) {g : Finset (Fin n) → R} {U : Finset (Fin n)},
      (∀ S, g S ≠ 0 → S ⊆ U) →
      ∀ S, mlMulClause cl g S ≠ 0 → S ⊆ U ∪ (clauseVarList cl).toFinset
  | [], g, U, hg, S, hne => by
      exact Finset.Subset.trans (hg S hne) Finset.subset_union_left
  | l :: ls, g, U, hg, S, hne => by
      have hstep : ∀ T, (if l.sign then mlStepOneSubVar l.var g else mlStepVar l.var g) T ≠ 0 →
          T ⊆ insert l.var U := by
        cases l.sign
        · exact mlStepVar_support l.var hg
        · exact mlStepOneSubVar_support l.var hg
      have hrec := mlMulClause_support ls hstep S hne
      refine Finset.Subset.trans hrec ?_
      intro u hu
      rcases Finset.mem_union.mp hu with h1 | h2
      · rcases Finset.mem_insert.mp h1 with rfl | huU
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr
            (mem_clauseVarList_of_mem List.mem_cons_self))
        · exact Finset.mem_union_left _ huU
      · have hmemLs : u ∈ clauseVarList ls := List.mem_toFinset.mp h2
        obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp ((mem_dedupList _ _).mp hmemLs)
        exact Finset.mem_union_right _ (List.mem_toFinset.mpr
          (mem_clauseVarList_of_mem (List.mem_cons_of_mem l hlt)))

/-- Multilinear table for a single monomial-times-clause term `c · (∏_{v ∈ m} x_v) · C_cl(x)`. -/
def mlOfTerm {R : Type} [CommRing R] {n : Nat} (c : R) (m : Fin n →₀ Nat) (cl : Clause n) :
    Finset (Fin n) → R :=
  mlMulClause cl (fun S => if S = m.support then c else 0)

/-- Evaluation of a monomial on `{0, 1}^n` depends only on `m.support`. -/
theorem mvMonomial_eval_bool {R : Type} [CommRing R] {n : Nat} (c : R) (m : Fin n →₀ Nat)
    (x : Assignment n) :
    MvPolynomial.eval (boolAssignToRing R x) (MvPolynomial.monomial m c) =
      if ∀ v ∈ m.support, x v = true then c else 0 := by
  rw [MvPolynomial.eval_monomial]
  have hprod : (m.prod fun v e => (boolAssignToRing R x v) ^ e) =
      if ∀ v ∈ m.support, x v = true then 1 else 0 := by
    unfold Finsupp.prod
    split_ifs with hall
    · refine Finset.prod_eq_one fun v hv => ?_
      simp [boolAssignToRing, hall v hv]
    · push Not at hall
      obtain ⟨v, hv, hxv⟩ := hall
      have hxvF : x v = false := by cases h : x v <;> simp_all
      have hmv : m v ≠ 0 := Finsupp.mem_support_iff.mp hv
      have hterm : (boolAssignToRing R x v) ^ (m v) = 0 := by
        simp only [boolAssignToRing, hxvF, Bool.false_eq_true, ↓reduceIte]
        exact zero_pow hmv
      exact Finset.prod_eq_zero hv hterm
  rw [hprod]
  split_ifs <;> simp

/-- Exact evaluation of `mlOfTerm c m cl` on any Boolean assignment `x`. -/
theorem mlEval_mlOfTerm {R : Type} [CommRing R] {n : Nat} (c : R) (m : Fin n →₀ Nat)
    (cl : Clause n) (x : Assignment n) :
    mlEval (mlOfTerm c m cl) x =
      MvPolynomial.eval (boolAssignToRing R x) (MvPolynomial.monomial m c) *
        (clauseToCircuit R cl).eval (boolAssignToRing R x) := by
  unfold mlOfTerm
  rw [mlEval_mlMulClause, mvMonomial_eval_bool, mul_comm]
  congr 1
  unfold mlEval
  rw [Finset.sum_eq_single m.support]
  · simp
  · intro S _ hne
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Support bound for `mlOfTerm c m cl`: every nonzero `S` satisfies
`S ⊆ m.support ∪ (clauseVarList cl).toFinset`. -/
theorem mlOfTerm_support {R : Type} [CommRing R] {n : Nat} (c : R) (m : Fin n →₀ Nat)
    (cl : Clause n) :
    ∀ S, mlOfTerm c m cl S ≠ 0 → S ⊆ m.support ∪ (clauseVarList cl).toFinset := by
  apply mlMulClause_support
  intro S hne
  split_ifs at hne with hEq
  · subst hEq; exact Finset.Subset.refl _
  · exact False.elim (hne rfl)

/-! ### Part 4B: Formal Non-Vanishing and Degree Lower Bound of `clauseToCircuit` -/

/-- Exact multilinear top-monomial exponent vector `∑_{l ∈ c} e_{l.var}` of a clause `c`. -/
noncomputable def clauseTopMonomial {n : Nat} : Clause n → (Fin n →₀ Nat)
  | [] => 0
  | l :: ls => Finsupp.single l.var 1 + clauseTopMonomial ls

/-- Total degree of `clauseTopMonomial c` equals `c.length`. -/
theorem clauseTopMonomial_degree {n : Nat} :
    ∀ c : Clause n, (clauseTopMonomial c).sum (fun _ k => k) = c.length
  | [] => by simp [clauseTopMonomial]
  | l :: ls => by
      simp only [clauseTopMonomial, List.length_cons]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      rw [Finsupp.sum_single_index rfl, clauseTopMonomial_degree ls]
      omega

/-- Leading-sign product `∏_{l ∈ c} (if l.sign then -1 else 1)` in `R`. -/
def clauseLeadSign (R : Type) [CommRing R] {n : Nat} : Clause n → R
  | [] => 1
  | l :: ls => (if l.sign then -1 else 1) * clauseLeadSign R ls

/-- `clauseLeadSign R c` is always either `1` or `-1` (hence nonzero in any `Nontrivial R`). -/
theorem clauseLeadSign_eq_one_or_neg_one (R : Type) [CommRing R] {n : Nat} :
    ∀ c : Clause n, clauseLeadSign R c = 1 ∨ clauseLeadSign R c = -1
  | [] => Or.inl rfl
  | l :: ls => by
      rcases clauseLeadSign_eq_one_or_neg_one R ls with h | h <;>
        cases hs : l.sign
      · left; simp [clauseLeadSign, h, hs]
      · right; simp [clauseLeadSign, h, hs]
      · right; simp [clauseLeadSign, h, hs]
      · left; simp [clauseLeadSign, h, hs]

/-- Every monomial in `(clauseToCircuit R c).toMvPoly` has degree `≤ c.length`, and the unique
top monomial `clauseTopMonomial c` carries coefficient `clauseLeadSign R c`. -/
theorem clauseToCircuit_toMvPoly_top {R : Type} [CommRing R] {n : Nat} (c : Clause n) :
    (∀ d ∈ (clauseToCircuit R c).toMvPoly.support, d.sum (fun _ k => k) ≤ c.length) ∧
    (clauseToCircuit R c).toMvPoly.coeff (clauseTopMonomial c) = clauseLeadSign R c := by
  have hmv : (clauseToCircuit R c).toMvPoly =
      (c.map (fun l => if l.sign then (1 : MvPolynomial (Fin n) R) - MvPolynomial.X l.var
        else MvPolynomial.X l.var)).prod := by
    unfold AlgCircuit.toMvPoly
    exact evalHom_clauseToCircuit MvPolynomial.C c MvPolynomial.X
  rw [hmv]
  clear hmv
  induction c with
  | nil =>
      refine ⟨fun d hd => ?_, ?_⟩
      · simp only [List.map_nil, List.prod_nil, MvPolynomial.mem_support_iff,
          MvPolynomial.coeff_one] at hd
        have hd0 : d = 0 := by
          by_contra hne
          have h0 : ¬ (0 : Fin n →₀ Nat) = d := fun h => hne h.symm
          simp only [h0, ↓reduceIte] at hd
          exact hd rfl
        subst hd0; simp
      · simp [clauseTopMonomial, clauseLeadSign]
  | cons l ls ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, clauseTopMonomial,
        clauseLeadSign]
      set q := (ls.map fun l => if l.sign then (1 : MvPolynomial (Fin n) R) - MvPolynomial.X l.var
        else MvPolynomial.X l.var).prod
      have hdeg_q : ∀ d ∈ q.support, d.sum (fun _ k => k) ≤ ls.length := ih.1
      have hcoeff_q : q.coeff (clauseTopMonomial ls) = clauseLeadSign R ls := ih.2
      have hmulX : ∀ d, ((MvPolynomial.X l.var : MvPolynomial (Fin n) R) * q).coeff d =
          if Finsupp.single l.var 1 ≤ d then q.coeff (d - Finsupp.single l.var 1) else 0 := by
        intro d
        rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul', one_mul]
      cases hsgn : l.sign with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
          refine ⟨fun d hd => ?_, ?_⟩
          · rw [MvPolynomial.mem_support_iff, hmulX] at hd
            split_ifs at hd with hle
            · have hsub : (d - Finsupp.single l.var 1) ∈ q.support :=
                MvPolynomial.mem_support_iff.mpr hd
              have hd_eq : d = (d - Finsupp.single l.var 1) + Finsupp.single l.var 1 :=
                (tsub_add_cancel_of_le hle).symm
              rw [hd_eq, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
                Finsupp.sum_single_index rfl]
              exact Nat.add_le_add_right (hdeg_q _ hsub) 1
            · exact False.elim (hd rfl)
          · rw [hmulX]
            have hle : Finsupp.single l.var 1 ≤ Finsupp.single l.var 1 + clauseTopMonomial ls :=
              le_self_add
            simp only [hle, ↓reduceIte, add_tsub_cancel_left, hcoeff_q]
      | true =>
          simp only [↓reduceIte, sub_mul, one_mul, neg_one_mul]
          refine ⟨fun d hd => ?_, ?_⟩
          · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub] at hd
            by_cases hq0 : q.coeff d = 0
            · rw [hq0, zero_sub, neg_ne_zero, hmulX] at hd
              split_ifs at hd with hle
              · have hsub : (d - Finsupp.single l.var 1) ∈ q.support :=
                  MvPolynomial.mem_support_iff.mpr hd
                have hd_eq : d = (d - Finsupp.single l.var 1) + Finsupp.single l.var 1 :=
                  (tsub_add_cancel_of_le hle).symm
                rw [hd_eq, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
                  Finsupp.sum_single_index rfl]
                exact Nat.add_le_add_right (hdeg_q _ hsub) 1
              · exact False.elim (hd rfl)
            · exact Nat.le_succ_of_le (hdeg_q d (MvPolynomial.mem_support_iff.mpr hq0))
          · rw [MvPolynomial.coeff_sub, hmulX]
            have hle : Finsupp.single l.var 1 ≤ Finsupp.single l.var 1 + clauseTopMonomial ls :=
              le_self_add
            simp only [hle, ↓reduceIte, add_tsub_cancel_left]
            have hq0 : q.coeff (Finsupp.single l.var 1 + clauseTopMonomial ls) = 0 := by
              by_contra hne
              have hle' := hdeg_q _ (MvPolynomial.mem_support_iff.mpr hne)
              rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
                clauseTopMonomial_degree ls, Finsupp.sum_single_index rfl] at hle'
              omega
            rw [hq0, zero_sub, hcoeff_q]

/-- Over any nontrivial ring `R` (in particular `ZMod p` for `2 ≤ p`),
`(clauseToCircuit R c).toMvPoly ≠ 0` and `(clauseVarList c).length ≤ totalDegree`. -/
theorem clauseToCircuit_toMvPoly_ne_zero_and_deg {R : Type} [CommRing R] [Nontrivial R]
    {n : Nat} (c : Clause n) :
    (clauseToCircuit R c).toMvPoly ≠ 0 ∧
      (clauseVarList c).length ≤ (clauseToCircuit R c).toMvPoly.totalDegree := by
  have htop := clauseToCircuit_toMvPoly_top (R := R) c
  have hnz : clauseLeadSign R c ≠ 0 := by
    rcases clauseLeadSign_eq_one_or_neg_one R c with h | h
    · rw [h]; exact one_ne_zero
    · rw [h]; exact neg_ne_zero.mpr one_ne_zero
  have hmem : clauseTopMonomial c ∈ (clauseToCircuit R c).toMvPoly.support := by
    rw [MvPolynomial.mem_support_iff, htop.2]
    exact hnz
  refine ⟨(fun h0 => by rw [h0, MvPolynomial.support_zero] at hmem; cases hmem), ?_⟩
  have hdeg_le : c.length ≤ (clauseToCircuit R c).toMvPoly.totalDegree := by
    rw [← clauseTopMonomial_degree c]
    exact Finset.le_sup (f := fun m : Fin n →₀ Nat => m.sum fun _ k => k) hmem
  have hvar_le : (clauseVarList c).length ≤ c.length := by
    have hcw : clauseWidth c ≤ c.length :=
      nodup_length_le_of_subset _ _ (nodup_dedupLits c) (fun x hx => mem_dedupLits.mp hx)
    exact Nat.le_trans (clauseVarList_length_le_clauseWidth c) hcw
  exact Nat.le_trans hvar_le hdeg_le

/-! ### Part 4C: Deterministic `p`-Chunking of Strictly Increasing Lists -/

/-- Find the `0`-based index of `v` in a list `L` (returning `0` if absent). -/
def listPosOf {α : Type*} [DecidableEq α] (v : α) : List α → Nat
  | [] => 0
  | x :: xs => if x = v then 0 else listPosOf v xs + 1

/-- If `v ∈ L`, then `listPosOf v L < L.length` and `L[listPosOf v L] = v`. -/
theorem listPosOf_spec {α : Type*} [DecidableEq α] {v : α} :
    ∀ {L : List α}, v ∈ L →
      ∃ hlt : listPosOf v L < L.length, L[listPosOf v L]'hlt = v
  | [], h => False.elim (List.not_mem_nil h)
  | x :: xs, h => by
      by_cases hxv : x = v
      · subst hxv
        exact ⟨by simp [listPosOf], by simp [listPosOf]⟩
      · have hmem : v ∈ xs := by
          rcases List.mem_cons.mp h with rfl | htail
          · exact False.elim (hxv rfl)
          · exact htail
        obtain ⟨hlt, heq⟩ := listPosOf_spec hmem
        have hlt' : listPosOf v (x :: xs) < (x :: xs).length := by
          simp only [listPosOf, hxv, ↓reduceIte, List.length_cons]
          exact Nat.succ_lt_succ hlt
        refine ⟨hlt', ?_⟩
        simp only [listPosOf, hxv, ↓reduceIte, List.getElem_cons_succ]
        exact heq

/-- In a `Nodup` list `L`, `listPosOf (L[i]) L = i`. -/
theorem listPosOf_getElem {α : Type*} [DecidableEq α] :
    ∀ {L : List α} (_hnd : L.Nodup) (i : Nat) (hi : i < L.length),
      listPosOf (L[i]'hi) L = i
  | [], _, _, hi => (Nat.not_lt_zero _ hi).elim
  | x :: xs, hnd, 0, _ => by simp [listPosOf]
  | x :: xs, hnd, i + 1, hi => by
      have hnd' := List.nodup_cons.mp hnd
      have hne : x ≠ xs[i]'(Nat.lt_of_succ_lt_succ hi) :=
        fun h => hnd'.1 (h ▸ List.getElem_mem _)
      simp only [List.getElem_cons_succ, listPosOf, hne, ↓reduceIte]
      rw [listPosOf_getElem hnd'.2 i (Nat.lt_of_succ_lt_succ hi)]

/-- Extract the unique `p`-block containing `v` from a list `L : List (Fin N)` whose length is
divisible by `p` (returning `fun _ => v` if `v ∉ L` or `¬ p ∣ L.length`). -/
def pChunkAt {N : Nat} (p : Nat) (L : List (Fin N)) (v : Fin N) : Fin p → Fin N :=
  if _ : v ∈ L ∧ L.length % p = 0 ∧ 0 < p then
    let pos := listPosOf v L
    let base := (pos / p) * p
    fun j =>
      if hlt : base + j.val < L.length then L[base + j.val]'hlt else v
  else fun _ => v

/-- If `L` is strictly sorted (`Pairwise (· < ·)`), `p ∣ L.length`, `2 ≤ p`, and `v ∈ L`, then:
1. `pChunkAt p L v` is strictly increasing;
2. `v` appears in the range of `pChunkAt p L v`;
3. every `u` in the range of `pChunkAt p L v` belongs to `L` and satisfies
   `pChunkAt p L u = pChunkAt p L v`. -/
theorem pChunkAt_spec {N p : Nat} (hp : 2 ≤ p) {L : List (Fin N)}
    (hsort : L.Pairwise (· < ·)) (hdiv : L.length % p = 0) {v : Fin N} (hv : v ∈ L) :
    (∀ i j : Fin p, i < j → pChunkAt p L v i < pChunkAt p L v j) ∧
    (∃ j : Fin p, pChunkAt p L v j = v) ∧
    (∀ j : Fin p, pChunkAt p L v j ∈ L ∧ pChunkAt p L (pChunkAt p L v j) = pChunkAt p L v) := by
  have hp0 : 0 < p := by omega
  have hnd : L.Nodup := hsort.imp (fun h => ne_of_lt h)
  have hcond : v ∈ L ∧ L.length % p = 0 ∧ 0 < p := ⟨hv, hdiv, hp0⟩
  obtain ⟨hpos_lt, hpos_eq⟩ := listPosOf_spec hv
  have hbase_lt : ∀ j : Fin p, (listPosOf v L / p) * p + j.val < L.length := by
    intro j
    have hq : listPosOf v L / p < L.length / p :=
      Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_of_mod_eq_zero hdiv) hpos_lt
    have h1 : (listPosOf v L / p + 1) * p ≤ (L.length / p) * p :=
      Nat.mul_le_mul_right p hq
    have h2 : (L.length / p) * p = L.length := by
      have := Nat.div_add_mod L.length p; rw [hdiv, Nat.add_zero] at this
      rw [Nat.mul_comm]; exact this
    have h3 : (listPosOf v L / p) * p + j.val < (listPosOf v L / p + 1) * p := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
    omega
  have hget : ∀ j : Fin p,
      pChunkAt p L v j = L[(listPosOf v L / p) * p + j.val]'(hbase_lt j) := by
    intro j
    unfold pChunkAt
    rw [dite_eq_left_iff.mpr (fun hn => False.elim (hn hcond))]
    split_ifs with hlt
    · rfl
    · exact False.elim (hlt (hbase_lt j))
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rw [hget i, hget j]
    exact List.pairwise_iff_getElem.mp hsort _ _ (hbase_lt i) (hbase_lt j) (by omega)
  · refine ⟨⟨listPosOf v L % p, Nat.mod_lt _ hp0⟩, ?_⟩
    rw [hget]
    have heq : (listPosOf v L / p) * p + listPosOf v L % p = listPosOf v L := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    simpa [heq] using hpos_eq
  · intro j
    rw [hget j]
    have hmem : L[(listPosOf v L / p) * p + j.val]'(hbase_lt j) ∈ L :=
      List.getElem_mem (hbase_lt j)
    refine ⟨hmem, ?_⟩
    funext k
    have hpos_u : listPosOf (L[(listPosOf v L / p) * p + j.val]'(hbase_lt j)) L =
        (listPosOf v L / p) * p + j.val := listPosOf_getElem hnd _ (hbase_lt j)
    have hdiv_eq : ((listPosOf v L / p) * p + j.val) / p = listPosOf v L / p := by
      rw [Nat.mul_comm, Nat.mul_add_div hp0, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hcond_u : L[(listPosOf v L / p) * p + j.val]'(hbase_lt j) ∈ L ∧
        L.length % p = 0 ∧ 0 < p := ⟨hmem, hdiv, hp0⟩
    rw [hget k]
    unfold pChunkAt
    rw [dite_eq_left_iff.mpr (fun hn => False.elim (hn hcond_u))]
    rw [hpos_u, hdiv_eq]
    split_ifs with hlt
    · rfl
    · exact False.elim (hlt (hbase_lt k))

/-! ### Part 4D: Converse Compiler `NS_{𝔽_p}` → `ModPCount_p` (`PPA_p^{dt}`) -/

/-- A single expanded term `(j, m)` from `π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) cnf)`. -/
noncomputable def nsExpandedTerms {p n : Nat} {cnf : CNF n}
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) cnf)) :
    List (Fin cnf.length × (Fin n →₀ Nat)) :=
  (List.finRange cnf.length).flatMap fun j =>
    let pj := sparsePolyToMvPoly (π.axPolys[j.val]'(by
      rw [π.axLen, cnfToPolySystem, List.length_map]; exact j.isLt))
    pj.support.toList.map fun m => (j, m)

/-- Indexed lookup into `nsExpandedTerms π`. -/
noncomputable def nsTermAt {p n : Nat} {cnf : CNF n}
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) cnf))
    (ti : Fin (nsExpandedTerms π).length) : Fin cnf.length × (Fin n →₀ Nat) :=
  (nsExpandedTerms π).get ti

/-- Multilinear coefficient table for term `(j, m)` in `π`. -/
noncomputable def nsTermML {p n : Nat} {cnf : CNF n}
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) cnf))
    (tm : Fin cnf.length × (Fin n →₀ Nat)) : Finset (Fin n) → ZMod p :=
  let pj := sparsePolyToMvPoly (π.axPolys[tm.1.val]'(by
    rw [π.axLen, cnfToPolySystem, List.length_map]; exact tm.1.isLt))
  mlOfTerm (pj.coeff tm.2) tm.2 (cnf[tm.1.val]'tm.1.isLt)

/-- Variable set `m.support ∪ vars(cnf[j])` of term `(j, m)`. -/
def nsTermVarSet {n : Nat} (cnf : CNF n) (tm : Fin cnf.length × (Fin n →₀ Nat)) :
    Finset (Fin n) :=
  tm.2.support ∪ (clauseVarList (cnf[tm.1.val]'tm.1.isLt)).toFinset

/-- Every expanded term `(j, m) ∈ nsExpandedTerms π` satisfies `|nsTermVarSet cnf (j, m)| ≤ π.degree`
whenever `2 ≤ p`. -/
theorem nsTermVarSet_card_le_degree {p n : Nat} (hp : 2 ≤ p) {cnf : CNF n}
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) cnf))
    {tm : Fin cnf.length × (Fin n →₀ Nat)} (htm : tm ∈ nsExpandedTerms π) :
    (nsTermVarSet cnf tm).card ≤ π.degree := by
  have : NeZero p := ⟨by omega⟩
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
  unfold nsExpandedTerms at htm
  rw [List.mem_flatMap] at htm
  obtain ⟨j, _, hm⟩ := htm
  rw [List.mem_map] at hm
  obtain ⟨m, hmSup, rfl⟩ := hm
  rw [Finset.mem_toList] at hmSup
  set pj := sparsePolyToMvPoly (π.axPolys[j.val]'(by
    rw [π.axLen, cnfToPolySystem, List.length_map]; exact j.isLt))
  have hpj_ne : pj ≠ 0 := by
    intro h0; rw [h0, MvPolynomial.support_zero] at hmSup; cases hmSup
  let sys := cnfToPolySystem (ZMod p) cnf
  let j' : Fin sys.length := ⟨j.val, by simp [sys, cnfToPolySystem, j.isLt]⟩
  have hax_eq : sys[j'.val]'j'.isLt = clauseToCircuit (ZMod p) (cnf[j.val]'j.isLt) := by
    simp [sys, cnfToPolySystem, j']
  have hclause := clauseToCircuit_toMvPoly_ne_zero_and_deg (R := ZMod p) (cnf[j.val]'j.isLt)
  have hax_ne : (sys[j'.val]'j'.isLt).toMvPoly ≠ 0 := by
    rw [hax_eq]; exact hclause.1
  have hdeg := π.axDeg_le_degree j' hpj_ne hax_ne
  change pj.totalDegree + (sys[j'.val]'j'.isLt).toMvPoly.totalDegree ≤ π.degree at hdeg
  rw [hax_eq] at hdeg
  have hm_card_le : m.support.card ≤ pj.totalDegree := by
    have h1 : m.support.card ≤ m.sum (fun _ k => k) := by
      unfold Finsupp.sum
      have hge1 : ∀ v ∈ m.support, 1 ≤ m v := fun v hv =>
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      calc
        m.support.card = ∑ _v ∈ m.support, 1 := by simp
        _ ≤ ∑ v ∈ m.support, m v := Finset.sum_le_sum hge1
    exact Nat.le_trans h1 (Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ k => k) hmSup)
  have hcl_card_le : (clauseVarList (cnf[j.val]'j.isLt)).toFinset.card ≤
      (clauseToCircuit (ZMod p) (cnf[j.val]'j.isLt)).toMvPoly.totalDegree :=
    Nat.le_trans (List.toFinset_card_le _) hclause.2
  calc
    (nsTermVarSet cnf (j, m)).card
        ≤ m.support.card + (clauseVarList (cnf[j.val]'j.isLt)).toFinset.card :=
      Finset.card_union_le _ _
    _ ≤ pj.totalDegree + (clauseToCircuit (ZMod p) (cnf[j.val]'j.isLt)).toMvPoly.totalDegree :=
      Nat.add_le_add hm_card_le hcl_card_le
    _ ≤ π.degree := hdeg

/-- Helper: sum of a `flatMap` equals sum of mapped sums. -/
theorem list_sum_flatMap {α β : Type*} [AddCommMonoid β] (L : List α) (f : α → List β) :
    (L.flatMap f).sum = (L.map fun a => (f a).sum).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Helper: sum over `List.finRange m` equals `∑ i : Fin m, f i`. -/
theorem list_map_finRange_sum {β : Type*} [AddCommMonoid β] (m : Nat) (f : Fin m → β) :
    ((List.finRange m).map f).sum = ∑ i : Fin m, f i := by
  rw [← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp

/-- Helper: sum of `f` mapped over `s.toList` equals `∑ x ∈ s, f x`. -/
theorem list_map_toList_sum {α β : Type*} [AddCommMonoid β] (s : Finset α) (f : α → β) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- Exact sum of `nsTermML π tm` over all `tm ∈ nsExpandedTerms π` evaluates to `1` on every
Boolean assignment `x : Assignment n`. -/
theorem nsExpandedTerms_mlEval_sum {p n : Nat} {cnf : CNF n}
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) cnf)) (x : Assignment n) :
    ((nsExpandedTerms π).map fun tm => mlEval (nsTermML π tm) x).sum = 1 := by
  have hsum1 := π.sum_eq_one (RingHom.id (ZMod p)) (boolAssignToRing (ZMod p) x)
  have hbool0 : ((List.finRange n).map fun i =>
      (π.boolPolys i).evalHom (RingHom.id (ZMod p)) (boolAssignToRing (ZMod p) x) *
        (boolAssignToRing (ZMod p) x i ^ 2 - boolAssignToRing (ZMod p) x i)).sum = 0 := by
    refine List.sum_eq_zero ?_
    intro r hr
    rw [List.mem_map] at hr
    obtain ⟨i, _, rfl⟩ := hr
    have hsq : boolAssignToRing (ZMod p) x i ^ 2 - boolAssignToRing (ZMod p) x i = 0 := by
      unfold boolAssignToRing
      cases x i <;> simp
    rw [hsq, mul_zero]
  rw [hbool0, add_zero] at hsum1
  let sys := cnfToPolySystem (ZMod p) cnf
  have hlen : sys.length = cnf.length := by simp [sys, cnfToPolySystem]
  have hLHS : ((nsExpandedTerms π).map fun tm => mlEval (nsTermML π tm) x).sum =
      ((List.finRange cnf.length).map fun j =>
        (π.axPolys[j.val]'(by rw [π.axLen]; change j.val < sys.length; omega)).evalHom
            (RingHom.id (ZMod p)) (boolAssignToRing (ZMod p) x) *
          (clauseToCircuit (ZMod p) (cnf[j.val]'j.isLt)).eval (boolAssignToRing (ZMod p) x)).sum := by
    unfold nsExpandedTerms
    rw [List.map_flatMap, list_sum_flatMap]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    rw [List.map_map]
    set pj := sparsePolyToMvPoly (π.axPolys[j.val]'(by
      rw [π.axLen, cnfToPolySystem, List.length_map]; exact j.isLt))
    have hev_pj : (π.axPolys[j.val]'(by rw [π.axLen]; change j.val < sys.length; omega)).evalHom
        (RingHom.id (ZMod p)) (boolAssignToRing (ZMod p) x) =
        MvPolynomial.eval (boolAssignToRing (ZMod p) x) pj := by
      have h := eval₂Hom_sparsePolyToMvPoly (RingHom.id (ZMod p))
        (π.axPolys[j.val]'(by rw [π.axLen, cnfToPolySystem, List.length_map]; exact j.isLt))
        (boolAssignToRing (ZMod p) x)
      exact h.symm
    rw [hev_pj]
    have hmap : (pj.support.toList.map ((fun tm => mlEval (nsTermML π tm) x) ∘ fun m => (j, m))).sum =
        ∑ m ∈ pj.support,
          MvPolynomial.eval (boolAssignToRing (ZMod p) x) (MvPolynomial.monomial m (pj.coeff m)) *
            (clauseToCircuit (ZMod p) (cnf[j.val]'j.isLt)).eval (boolAssignToRing (ZMod p) x) := by
      have h1 : (pj.support.toList.map ((fun tm => mlEval (nsTermML π tm) x) ∘ fun m => (j, m))).sum =
          (pj.support.toList.map fun m =>
            MvPolynomial.eval (boolAssignToRing (ZMod p) x) (MvPolynomial.monomial m (pj.coeff m)) *
              (clauseToCircuit (ZMod p) (cnf[j.val]'j.isLt)).eval (boolAssignToRing (ZMod p) x)).sum := by
        congr 1
        refine List.map_congr_left fun m _ => ?_
        exact mlEval_mlOfTerm (pj.coeff m) m (cnf[j.val]'j.isLt) x
      rw [h1, list_map_toList_sum]
    rw [hmap, ← Finset.sum_mul]
    congr 1
    conv_rhs => rw [pj.as_sum]
    rw [map_sum]
  rw [hLHS]
  have hfin : (List.finRange sys.length).map
      (fun j =>
        (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)).evalHom (RingHom.id (ZMod p))
            (boolAssignToRing (ZMod p) x) *
          (sys[j.val]'j.isLt).evalHom (RingHom.id (ZMod p))
            (boolAssignToRing (ZMod p) x)) =
      (List.finRange cnf.length).map
      (fun j =>
        (π.axPolys[j.val]'(by rw [π.axLen]; change j.val < sys.length; omega)).evalHom
            (RingHom.id (ZMod p)) (boolAssignToRing (ZMod p) x) *
          (clauseToCircuit (ZMod p) (cnf[j.val]'j.isLt)).eval (boolAssignToRing (ZMod p) x)) := by
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
    simp [AlgCircuit.eval, sys, cnfToPolySystem]
  rw [← hfin]
  exact hsum1

/-- Coefficient-level Möbius identity for `nsExpandedTerms π`: the sum over all expanded terms
of `nsTermML π (nsTermAt π ti) S` is `1` for `S = ∅` and `0` for `S ≠ ∅`. -/
theorem nsExpandedTerms_coeff_sum {p n : Nat} {cnf : CNF n}
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) cnf)) (S : Finset (Fin n)) :
    (∑ ti : Fin (nsExpandedTerms π).length, nsTermML π (nsTermAt π ti) S) =
      if S = ∅ then 1 else 0 := by
  let f : Finset (Fin n) → ZMod p :=
    fun T => ∑ ti : Fin (nsExpandedTerms π).length, nsTermML π (nsTermAt π ti) T
  let g : Finset (Fin n) → ZMod p := fun T => if T = ∅ then 1 else 0
  suffices h : ∀ x : Assignment n, mlEval f x = mlEval g x from mlEval_eq_imp_eq h S
  intro x
  have hgx : mlEval g x = 1 := by
    unfold mlEval g
    rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
    · simp
    · intro T _ hne; simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hgx]
  have hfx : mlEval f x =
      ∑ ti : Fin (nsExpandedTerms π).length, mlEval (nsTermML π (nsTermAt π ti)) x :=
    mlEval_sum Finset.univ _ x
  rw [hfx, ← list_map_finRange_sum]
  have hlist : ((List.finRange (nsExpandedTerms π).length).map fun ti =>
      mlEval (nsTermML π (nsTermAt π ti)) x) =
      (nsExpandedTerms π).map fun tm => mlEval (nsTermML π tm) x := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp [nsTermAt]
  rw [hlist]
  exact nsExpandedTerms_mlEval_sum π x

/-- Concrete vertex descriptor `(ti, S, r)` for the `ModPCount_p` instance compiled from `π`:
`ti` indexes an expanded term `(j, m)`, `S ⊆ nsTermVarSet cnf (j, m)` is a multilinear subset,
and `r < (nsTermML π (j, m) S).val` is its multiplicity copy (`0 ≤ r < p`). -/
noncomputable def nsModPVertList {p n : Nat} (hp : 2 ≤ p) {cnf : CNF n}
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) cnf)) :
    List (Fin (nsExpandedTerms π).length × Finset (Fin n) × Nat) :=
  let _ : NeZero p := ⟨by omega⟩
  (List.finRange (nsExpandedTerms π).length).flatMap fun ti =>
    let tm := nsTermAt π ti
    ((nsTermVarSet cnf tm).powerset.toList).flatMap fun S =>
      (List.range (nsTermML π tm S).val).map fun r => (ti, S, r)

/-- Exact count of vertices in `nsModPVertList` with a fixed `(ti, S)` equals
`(nsTermML π (nsTermAt π ti) S).val`. -/
theorem nsModPVertList_count_ti_S {p n : Nat} (hp : 2 ≤ p) {cnf : CNF n}
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) cnf))
    (ti : Fin (nsExpandedTerms π).length) (S : Finset (Fin n)) :
    have : NeZero p := ⟨by omega⟩
    ((nsModPVertList hp π).filter fun w => decide (w.1 = ti ∧ w.2.1 = S)).length =
      (nsTermML π (nsTermAt π ti) S).val := by
  have : NeZero p := ⟨by omega⟩
  unfold nsModPVertList
  rw [List.filter_flatMap, List.length_flatMap]
  have hsingle : ∀ ti' ∈ List.finRange (nsExpandedTerms π).length,
      (((nsTermVarSet cnf (nsTermAt π ti')).powerset.toList.flatMap
        fun S' => (List.range (nsTermML π (nsTermAt π ti') S').val).map
          fun r => (ti', S', r)).filter fun w => decide (w.1 = ti ∧ w.2.1 = S)).length =
      if ti' = ti then (nsTermML π (nsTermAt π ti) S).val else 0 := by
    intro ti' _
    by_cases hti : ti' = ti
    · subst hti
      simp only [↓reduceIte, List.filter_flatMap, List.length_flatMap]
      set tm := nsTermAt π ti'
      by_cases hS : S ∈ (nsTermVarSet cnf tm).powerset
      · have hinner : ∀ S' ∈ (nsTermVarSet cnf tm).powerset.toList,
            (((List.range (nsTermML π tm S').val).map fun r => (ti', S', r)).filter
              fun w => decide (w.1 = ti' ∧ w.2.1 = S)).length =
            if S' = S then (nsTermML π tm S).val else 0 := by
          intro S' _
          by_cases hSS : S' = S
          · subst hSS
            simp only [↓reduceIte]
            have hft : ((List.range (nsTermML π tm S').val).map fun r => (ti', S', r)).filter
                (fun w => decide (w.1 = ti' ∧ w.2.1 = S')) =
                (List.range (nsTermML π tm S').val).map fun r => (ti', S', r) := by
              refine List.filter_eq_self.mpr fun w hw => ?_
              rw [List.mem_map] at hw; obtain ⟨r, _, rfl⟩ := hw; simp
            rw [hft, List.length_map, List.length_range]
          · simp only [hSS, ↓reduceIte]
            have hft : ((List.range (nsTermML π tm S').val).map fun r => (ti', S', r)).filter
                (fun w => decide (w.1 = ti' ∧ w.2.1 = S)) = [] := by
              refine List.filter_eq_nil_iff.mpr fun w hw => ?_
              rw [List.mem_map] at hw; obtain ⟨r, _, rfl⟩ := hw; simp [hSS]
            rw [hft]; rfl
        have hsum := congrArg List.sum (List.map_congr_left hinner)
        rw [hsum]
        have hfin : (((nsTermVarSet cnf tm).powerset.toList).map
            fun S' => if S' = S then (nsTermML π tm S).val else 0).sum =
            ∑ S' ∈ (nsTermVarSet cnf tm).powerset,
              if S' = S then (nsTermML π tm S).val else 0 :=
          list_map_toList_sum _ _
        rw [hfin, Finset.sum_ite_eq' _ S]
        simp [hS]
      · have hzero : nsTermML π tm S = 0 := by
          by_contra hne
          have hsub : S ⊆ nsTermVarSet cnf tm := mlOfTerm_support _ _ _ S hne
          exact hS (Finset.mem_powerset.mpr hsub)
        have hval0 : (nsTermML π tm S).val = 0 := by rw [hzero, ZMod.val_zero]
        rw [hval0]
        refine List.sum_eq_zero fun k hk => ?_
        rw [List.mem_map] at hk
        obtain ⟨S', hS'mem, rfl⟩ := hk
        have hne : S' ≠ S := fun heq => hS (heq ▸ Finset.mem_toList.mp hS'mem)
        have hft : ((List.range (nsTermML π tm S').val).map fun r => (ti', S', r)).filter
            (fun w => decide (w.1 = ti' ∧ w.2.1 = S)) = [] := by
          refine List.filter_eq_nil_iff.mpr fun w hw => ?_
          rw [List.mem_map] at hw; obtain ⟨r, _, rfl⟩ := hw; simp [hne]
        rw [hft]; rfl
    · simp only [hti, ↓reduceIte]
      have hft : (((nsTermVarSet cnf (nsTermAt π ti')).powerset.toList.flatMap
          fun S' => (List.range (nsTermML π (nsTermAt π ti') S').val).map
            fun r => (ti', S', r)).filter fun w => decide (w.1 = ti ∧ w.2.1 = S)) = [] := by
        refine List.filter_eq_nil_iff.mpr fun w hw => ?_
        rw [List.mem_flatMap] at hw
        obtain ⟨S', _, hw'⟩ := hw
        rw [List.mem_map] at hw'
        obtain ⟨r, _, rfl⟩ := hw'
        simp [hti]
      rw [hft]; rfl
  have hsum := congrArg List.sum (List.map_congr_left hsingle)
  rw [hsum, list_map_finRange_sum, Finset.sum_ite_eq' Finset.univ ti]
  simp

/-- Helper: partitioning a filtered list by a finite key `k : α → κ`. -/
theorem list_filter_length_sum_by_key {α κ : Type*} [Fintype κ] [DecidableEq κ]
    (L : List α) (k : α → κ) (P : α → Bool) :
    (L.filter P).length =
      ∑ c : κ, (L.filter fun a => decide (k a = c) && P a).length := by
  induction L with
  | nil => simp
  | cons a as ih =>
      cases hPa : P a with
      | false =>
          rw [List.filter_cons_of_neg (by simp [hPa]), ih]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [List.filter_cons_of_neg (by simp [hPa])]
      | true =>
          rw [List.filter_cons_of_pos (by simp [hPa]), List.length_cons, ih]
          have hstep : (∑ c : κ,
              ((a :: as).filter fun x => decide (k x = c) && P x).length) =
              ∑ c : κ, ((if k a = c then 1 else 0) +
                (as.filter fun x => decide (k x = c) && P x).length) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            by_cases h : k a = c
            · rw [List.filter_cons_of_pos (by simp [h, hPa]), List.length_cons]
              simp [h, Nat.add_comm]
            · rw [List.filter_cons_of_neg (by simp [h])]
              simp [h]
          rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ (k a)]
          simp [Nat.add_comm]

/-- Count of vertices in `nsModPVertList` with second component `S` is `≡ 1 (mod p)` if `S = ∅`
and `≡ 0 (mod p)` if `S ≠ ∅`. -/
theorem nsModPVertList_count_S_mod {p n : Nat} (hp : 2 ≤ p) {cnf : CNF n}
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) cnf)) (S : Finset (Fin n)) :
    (((nsModPVertList hp π).filter fun w => decide (w.2.1 = S)).length : ZMod p) =
      if S = ∅ then 1 else 0 := by
  have : NeZero p := ⟨by omega⟩
  have hpart := list_filter_length_sum_by_key (nsModPVertList hp π)
    (fun w => w.1) (fun w => decide (w.2.1 = S))
  have hpart' : ((nsModPVertList hp π).filter fun w => decide (w.2.1 = S)).length =
      ∑ ti : Fin (nsExpandedTerms π).length,
        ((nsModPVertList hp π).filter fun w => decide (w.1 = ti ∧ w.2.1 = S)).length := by
    rw [hpart]
    refine Finset.sum_congr rfl fun ti _ => ?_
    congr 1
    refine List.filter_congr fun w _ => ?_
    simp
  rw [hpart', Nat.cast_sum]
  have hcast : ∀ ti : Fin (nsExpandedTerms π).length,
      (((nsModPVertList hp π).filter fun w => decide (w.1 = ti ∧ w.2.1 = S)).length : ZMod p) =
        nsTermML π (nsTermAt π ti) S := by
    intro ti
    rw [nsModPVertList_count_ti_S hp π ti S]
    exact ZMod.natCast_zmod_val _
  simp_rw [hcast]
  exact nsExpandedTerms_coeff_sum π S

/-- Total vertex count of `nsModPVertList` satisfies `(nsModPVertList hp π).length % p = 1`. -/
theorem nsModPVertList_length_mod {p n : Nat} (hp : 2 ≤ p) {cnf : CNF n}
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) cnf)) :
    (nsModPVertList hp π).length % p = 1 := by
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨by omega⟩
  have hpart0 := list_filter_length_sum_by_key (nsModPVertList hp π)
    (fun w => w.2.1) (fun _ => true)
  simp only [List.filter_true, Bool.and_true] at hpart0
  have hcast : ((nsModPVertList hp π).length : ZMod p) = 1 := by
    rw [hpart0, Nat.cast_sum]
    simp_rw [nsModPVertList_count_S_mod hp π]
    rw [Finset.sum_ite_eq' Finset.univ (∅ : Finset (Fin n))]
    simp
  have hmod : ((nsModPVertList hp π).length : ZMod p).val = (1 : ZMod p).val :=
    congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_one] at hmod
  exact hmod

/-- Count of active vertices for term `ti` under assignment `x` casts to
`mlEval (nsTermML π (nsTermAt π ti)) x` in `ZMod p`. -/
theorem nsModPVertList_active_count_mod {p n : Nat} (hp : 2 ≤ p) {cnf : CNF n}
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) cnf))
    (ti : Fin (nsExpandedTerms π).length) (x : Assignment n) :
    (((nsModPVertList hp π).filter fun w =>
        decide (w.1 = ti ∧ ∀ u ∈ w.2.1, x u = true)).length : ZMod p) =
      mlEval (nsTermML π (nsTermAt π ti)) x := by
  have : NeZero p := ⟨by omega⟩
  have hpart0 := list_filter_length_sum_by_key (nsModPVertList hp π)
    (fun w => w.2.1) (fun w => decide (w.1 = ti ∧ ∀ u ∈ w.2.1, x u = true))
  have hpart : ((nsModPVertList hp π).filter fun w =>
        decide (w.1 = ti ∧ ∀ u ∈ w.2.1, x u = true)).length =
      ∑ S : Finset (Fin n),
        if ∀ u ∈ S, x u = true then
          ((nsModPVertList hp π).filter fun w => decide (w.1 = ti ∧ w.2.1 = S)).length
        else 0 := by
    rw [hpart0]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs with hax
    · congr 1
      refine List.filter_congr fun w _ => ?_
      by_cases hS : w.2.1 = S
      · rw [hS]
        simp only [decide_true, Bool.true_and, and_true, decide_eq_decide]
        exact ⟨fun h => h.1, fun h => ⟨h, hax⟩⟩
      · simp [hS]
    · have hnil : ((nsModPVertList hp π).filter fun w =>
          decide (w.2.1 = S) && decide (w.1 = ti ∧ ∀ u ∈ w.2.1, x u = true)) = [] := by
        refine List.filter_eq_nil_iff.mpr fun w _ => ?_
        by_cases hS : w.2.1 = S
        · rw [hS]
          simp only [decide_true, Bool.true_and, decide_eq_true_eq]
          exact fun h => hax h.2
        · simp [hS]
      rw [hnil]; rfl
  rw [hpart, Nat.cast_sum]
  unfold mlEval
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs with hax
  · rw [nsModPVertList_count_ti_S hp π ti S, ZMod.natCast_zmod_val]
  · simp only [Nat.cast_zero]

/-- Exact `ModPCount_p` size parameter `M = (nsModPVertList hp π).length / p`. -/
noncomputable def nsModPSize {p n : Nat} (hp : 2 ≤ p) {cnf : CNF n}
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) cnf)) : Nat :=
  (nsModPVertList hp π).length / p

/-- The vertex list length equals `p * nsModPSize hp π + 1`. -/
theorem nsModPVertList_length_eq {p n : Nat} (hp : 2 ≤ p) {cnf : CNF n}
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) cnf)) :
    (nsModPVertList hp π).length = p * nsModPSize hp π + 1 := by
  unfold nsModPSize
  have h := Nat.div_add_mod (nsModPVertList hp π).length p
  rw [nsModPVertList_length_mod hp π] at h
  exact h.symm

/-- Indexed lookup into `nsModPVertList hp π` by `v : Fin (p * nsModPSize hp π + 1)`. -/
noncomputable def nsVertAt {p n : Nat} (hp : 2 ≤ p) {cnf : CNF n}
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) cnf))
    (v : Fin (p * nsModPSize hp π + 1)) :
    Fin (nsExpandedTerms π).length × Finset (Fin n) × Nat :=
  (nsModPVertList hp π).get ⟨v.val, by rw [nsModPVertList_length_eq hp π]; exact v.isLt⟩

/-- Every vertex descriptor in `nsModPVertList` has `S ⊆ nsTermVarSet cnf (nsTermAt π ti)`. -/
theorem nsModPVertList_subset_varSet {p n : Nat} (hp : 2 ≤ p) {cnf : CNF n}
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) cnf))
    {w : Fin (nsExpandedTerms π).length × Finset (Fin n) × Nat}
    (hw : w ∈ nsModPVertList hp π) :
    w.2.1 ⊆ nsTermVarSet cnf (nsTermAt π w.1) := by
  unfold nsModPVertList at hw
  rw [List.mem_flatMap] at hw
  obtain ⟨ti, _, hw1⟩ := hw
  rw [List.mem_flatMap] at hw1
  obtain ⟨S, hS, hw2⟩ := hw1
  rw [List.mem_map] at hw2
  obtain ⟨r, _, rfl⟩ := hw2
  exact Finset.mem_powerset.mp (Finset.mem_toList.mp hS)

/-- Oracle function on `Fin (p * nsModPSize hp π + 1)` compiled from `π : NSProof (ZMod p)`:
- If `S` is inactive under `x`, output the static `p`-chunk of all vertices sharing `S`.
- If `S` is active and clause `cnf[j]` is satisfied by `x`, output the local `p`-chunk of all
  active vertices of term `ti`.
- Otherwise (`cnf[j]` is falsified by `x`), output the invalid constant block `fun _ => v`. -/
noncomputable def nsModPOracle {p n : Nat} (hp : 2 ≤ p) {cnf : CNF n}
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) cnf)) (x : Assignment n)
    (v : Fin (p * nsModPSize hp π + 1)) : Fin p → Fin (p * nsModPSize hp π + 1) :=
  let w := nsVertAt hp π v
  let ti := w.1
  let S := w.2.1
  let tm := nsTermAt π ti
  if ∀ u ∈ S, x u = true then
    if (cnf[tm.1.val]'tm.1.isLt).eval x = true then
      let L_act := (List.finRange (p * nsModPSize hp π + 1)).filter fun v' =>
        let w' := nsVertAt hp π v'
        decide (w'.1 = ti ∧ ∀ u ∈ w'.2.1, x u = true)
      pChunkAt p L_act v
    else fun _ => v
  else
    let L_S := (List.finRange (p * nsModPSize hp π + 1)).filter fun v' =>
      let w' := nsVertAt hp π v'
      decide (w'.2.1 = S)
    pChunkAt p L_S v

/-- Helper: filtering `List.finRange M` by `P (L.get ...)` has the same length as `L.filter P`. -/
theorem filter_finRange_length_eq {α : Type*} (L : List α) {M : Nat} (hM : L.length = M)
    (P : α → Bool) :
    ((List.finRange M).filter fun v : Fin M => P (L.get ⟨v.val, by omega⟩)).length =
      (L.filter P).length := by
  subst hM
  have hmap : ((List.finRange L.length).map fun v : Fin L.length => L.get v) = L := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
  conv_rhs => rw [← hmap, List.filter_map, List.length_map]
  rfl

/-- `List.finRange M` is strictly increasing (`Pairwise (· < ·)`). -/
theorem finRange_pairwise_lt (M : Nat) : (List.finRange M).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa [Fin.lt_def] using hij

/-- Locality of `nsModPOracle`: at vertex `v` with term `tm = nsTermAt π (nsVertAt hp π v).1`,
`nsModPOracle hp π · v` depends only on the variables in `(nsTermVarSet cnf tm).toList`. -/
theorem nsModPOracle_local {p n : Nat} (hp : 2 ≤ p) {cnf : CNF n}
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) cnf))
    (v : Fin (p * nsModPSize hp π + 1)) {x₁ x₂ : Assignment n}
    (h : ∀ u ∈ (nsTermVarSet cnf (nsTermAt π (nsVertAt hp π v).1)).toList, x₁ u = x₂ u) :
    nsModPOracle hp π x₁ v = nsModPOracle hp π x₂ v := by
  set w := nsVertAt hp π v
  set ti := w.1
  set S := w.2.1
  set tm := nsTermAt π ti
  have hloc : ∀ u ∈ nsTermVarSet cnf tm, x₁ u = x₂ u := fun u hu =>
    h u (Finset.mem_toList.mpr hu)
  have hSsub : S ⊆ nsTermVarSet cnf tm :=
    nsModPVertList_subset_varSet hp π (List.get_mem _ _)
  have hS_iff : (∀ u ∈ S, x₁ u = true) ↔ (∀ u ∈ S, x₂ u = true) :=
    ⟨fun h1 u hu => (hloc u (hSsub hu)) ▸ h1 u hu,
     fun h2 u hu => (hloc u (hSsub hu)).symm ▸ h2 u hu⟩
  have hcl_eq : (cnf[tm.1.val]'tm.1.isLt).eval x₁ = (cnf[tm.1.val]'tm.1.isLt).eval x₂ :=
    clause_eval_eq_of_eq_on_clauseVarList _ fun u hu =>
      hloc u (Finset.mem_union_right _ (List.mem_toFinset.mpr hu))
  unfold nsModPOracle
  dsimp only
  change (if ∀ u ∈ S, x₁ u = true then
      if (cnf[tm.1.val]'tm.1.isLt).eval x₁ = true then
        pChunkAt p ((List.finRange (p * nsModPSize hp π + 1)).filter fun v' =>
          decide ((nsVertAt hp π v').1 = ti ∧ ∀ u ∈ (nsVertAt hp π v').2.1, x₁ u = true)) v
      else fun _ => v
    else
      pChunkAt p ((List.finRange (p * nsModPSize hp π + 1)).filter fun v' =>
        decide ((nsVertAt hp π v').2.1 = S)) v) =
    (if ∀ u ∈ S, x₂ u = true then
      if (cnf[tm.1.val]'tm.1.isLt).eval x₂ = true then
        pChunkAt p ((List.finRange (p * nsModPSize hp π + 1)).filter fun v' =>
          decide ((nsVertAt hp π v').1 = ti ∧ ∀ u ∈ (nsVertAt hp π v').2.1, x₂ u = true)) v
      else fun _ => v
    else
      pChunkAt p ((List.finRange (p * nsModPSize hp π + 1)).filter fun v' =>
        decide ((nsVertAt hp π v').2.1 = S)) v)
  by_cases h1 : ∀ u ∈ S, x₁ u = true
  · have h2 : ∀ u ∈ S, x₂ u = true := hS_iff.mp h1
    rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn h1)),
        ite_eq_left_iff.mpr (fun hn => False.elim (hn h2)), hcl_eq]
    split_ifs with hcl
    · congr 1
      refine List.filter_congr fun v' _ => ?_
      set w' := nsVertAt hp π v'
      by_cases hti' : w'.1 = ti
      · have hS'sub : w'.2.1 ⊆ nsTermVarSet cnf tm := by
          have hmem' : w' ∈ nsModPVertList hp π := List.get_mem _ _
          have hsub' := nsModPVertList_subset_varSet hp π hmem'
          rw [hti'] at hsub'
          exact hsub'
        have hiff' : (∀ u ∈ w'.2.1, x₁ u = true) ↔ (∀ u ∈ w'.2.1, x₂ u = true) :=
          ⟨fun ha u hu => (hloc u (hS'sub hu)) ▸ ha u hu,
           fun ha u hu => (hloc u (hS'sub hu)).symm ▸ ha u hu⟩
        simp [hti', hiff']
      · simp [hti']
    · rfl
  · have h2 : ¬ ∀ u ∈ S, x₂ u = true := fun ha => h1 (hS_iff.mpr ha)
    rw [ite_eq_right_iff.mpr (fun hp' => False.elim (h1 hp')),
        ite_eq_right_iff.mpr (fun hp' => False.elim (h2 hp'))]

/-- Soundness of `nsModPOracle`: any vertex `v` NOT in a valid `p`-block (`inValidPBlock = false`)
must correspond to a term `(j, m)` whose clause `cnf[j]` is falsified by `x`. -/
theorem nsModPOracle_invalid_imp_clause_false {p n : Nat} (hp : 2 ≤ p) {cnf : CNF n}
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) cnf)) (x : Assignment n)
    (v : Fin (p * nsModPSize hp π + 1))
    (hinv : inValidPBlock (nsModPOracle hp π x) v = false) :
    let tm := nsTermAt π (nsVertAt hp π v).1
    (cnf[tm.1.val]'tm.1.isLt).eval x = false := by
  have : NeZero p := ⟨by omega⟩
  set w := nsVertAt hp π v
  set ti := w.1
  set S := w.2.1
  set tm := nsTermAt π ti
  dsimp only
  have hvalid_of : ∀ (y : Fin (p * nsModPSize hp π + 1) → (Fin p → Fin (p * nsModPSize hp π + 1))),
      (∀ i j : Fin p, i < j → y v i < y v j) →
      (∃ j : Fin p, y v j = v) →
      (∀ j : Fin p, y (y v j) = y v) →
      inValidPBlock y v = true := by
    intro y hinc hmem hcon
    unfold inValidPBlock validPBlock
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hinc, hcon⟩, hmem⟩
  by_cases hact : ∀ u ∈ S, x u = true
  · by_cases hcl : (cnf[tm.1.val]'tm.1.isLt).eval x = true
    · exfalso
      let L_act := (List.finRange (p * nsModPSize hp π + 1)).filter fun v' =>
        let w' := nsVertAt hp π v'
        decide (w'.1 = ti ∧ ∀ u ∈ w'.2.1, x u = true)
      have hsort : L_act.Pairwise (· < ·) := (finRange_pairwise_lt _).filter _
      have hv_mem : v ∈ L_act := by
        refine List.mem_filter.mpr ⟨List.mem_finRange v, ?_⟩
        exact decide_eq_true_eq.mpr ⟨rfl, hact⟩
      have hdiv : L_act.length % p = 0 := by
        have hlen_eq : L_act.length =
            ((nsModPVertList hp π).filter fun w' =>
              decide (w'.1 = ti ∧ ∀ u ∈ w'.2.1, x u = true)).length :=
          filter_finRange_length_eq (nsModPVertList hp π) (nsModPVertList_length_eq hp π)
            (fun w' => decide (w'.1 = ti ∧ ∀ u ∈ w'.2.1, x u = true))
        have hcast : (L_act.length : ZMod p) = 0 := by
          rw [hlen_eq, nsModPVertList_active_count_mod hp π ti x]
          dsimp only [nsTermML]
          rw [mlEval_mlOfTerm, clauseToCircuit_eval_bool]
          simp [tm, hcl]
        have hval := congrArg ZMod.val hcast
        rw [ZMod.val_natCast, ZMod.val_zero] at hval
        exact hval
      obtain ⟨hinc, hmem, hcon⟩ := pChunkAt_spec hp hsort hdiv hv_mem
      have hvy : nsModPOracle hp π x v = pChunkAt p L_act v := by
        unfold nsModPOracle
        dsimp only
        change (if ∀ u ∈ S, x u = true then
          if (cnf[tm.1.val]'tm.1.isLt).eval x = true then pChunkAt p L_act v else fun _ => v
        else _) = pChunkAt p L_act v
        rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hact)),
            ite_eq_left_iff.mpr (fun hn => False.elim (hn hcl))]
      have hvalid := hvalid_of (nsModPOracle hp π x)
        (by simpa [hvy] using hinc)
        (by simpa [hvy] using hmem)
        (fun j => by
          rw [hvy]
          set u := pChunkAt p L_act v j
          have hj_mem : u ∈ L_act := (hcon j).1
          have hcond_j := List.mem_filter.mp hj_mem
          simp only [decide_eq_true_eq] at hcond_j
          have hti_j : (nsVertAt hp π u).1 = ti := hcond_j.2.1
          have hact_j : ∀ z ∈ (nsVertAt hp π u).2.1, x z = true := hcond_j.2.2
          have hcl_j : (cnf[(nsTermAt π (nsVertAt hp π u).1).1.val]'
              (nsTermAt π (nsVertAt hp π u).1).1.isLt).eval x = true := by
            simpa [hti_j, tm] using hcl
          have hjy : nsModPOracle hp π x u = pChunkAt p L_act u := by
            unfold nsModPOracle
            dsimp only
            rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hact_j)),
                ite_eq_left_iff.mpr (fun hn => False.elim (hn hcl_j))]
            dsimp only [L_act]
            simp only [hti_j]
          rw [hjy, (hcon j).2])
      rw [hvalid] at hinv; cases hinv
    · cases h : (cnf[tm.1.val]'tm.1.isLt).eval x <;> simp_all
  · exfalso
    have hSne : S ≠ ∅ := by
      intro hEq; apply hact; intro u hu; rw [hEq] at hu; exact False.elim (Finset.notMem_empty u hu)
    let L_S := (List.finRange (p * nsModPSize hp π + 1)).filter fun v' =>
      let w' := nsVertAt hp π v'
      decide (w'.2.1 = S)
    have hsort : L_S.Pairwise (· < ·) := (finRange_pairwise_lt _).filter _
    have hv_mem : v ∈ L_S := by
      refine List.mem_filter.mpr ⟨List.mem_finRange v, ?_⟩
      exact decide_eq_true_eq.mpr rfl
    have hdiv : L_S.length % p = 0 := by
      have hlen_eq : L_S.length =
          ((nsModPVertList hp π).filter fun w' => decide (w'.2.1 = S)).length :=
        filter_finRange_length_eq (nsModPVertList hp π) (nsModPVertList_length_eq hp π)
          (fun w' => decide (w'.2.1 = S))
      have hcast : (L_S.length : ZMod p) = 0 := by
        rw [hlen_eq, nsModPVertList_count_S_mod hp π S]
        simp [hSne]
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast, ZMod.val_zero] at hval
      exact hval
    obtain ⟨hinc, hmem, hcon⟩ := pChunkAt_spec hp hsort hdiv hv_mem
    have hvy : nsModPOracle hp π x v = pChunkAt p L_S v := by
      unfold nsModPOracle
      dsimp only
      change (if ∀ u ∈ S, x u = true then _ else pChunkAt p L_S v) = pChunkAt p L_S v
      exact ite_eq_right_iff.mpr (fun hp' => False.elim (hact hp'))
    have hvalid := hvalid_of (nsModPOracle hp π x)
      (by simpa [hvy] using hinc)
      (by simpa [hvy] using hmem)
      (fun j => by
        rw [hvy]
        set u := pChunkAt p L_S v j
        have hj_mem : u ∈ L_S := (hcon j).1
        have hcond_j := List.mem_filter.mp hj_mem
        simp only [decide_eq_true_eq] at hcond_j
        have hSj : (nsVertAt hp π u).2.1 = S := hcond_j.2
        have hact_j : ¬ ∀ z ∈ (nsVertAt hp π u).2.1, x z = true := by
          rw [hSj]; exact hact
        have hjy : nsModPOracle hp π x u = pChunkAt p L_S u := by
          unfold nsModPOracle
          dsimp only
          rw [ite_eq_right_iff.mpr (fun hp' => False.elim (hact_j hp'))]
          dsimp only [L_S]
          simp only [hSj]
        rw [hjy, (hcon j).2])
    rw [hvalid] at hinv; cases hinv

/-- **Converse `NS_{𝔽_p}` → `PPA_p^{dt}` (`ModPCount_p`) Compiler (`ns_to_modPCount_reduction`):**
Every Nullstellensatz refutation `π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F)` (`2 ≤ p`)
compiles into an explicit decision-tree reduction
`DTReduction π.degree 0 (Search(F)) (modPCountProblem p (nsModPSize hp π) hp)` with zero
solution-recovery queries (`sd = 0`) and exact query depth `qd = π.degree`. -/
noncomputable def ns_to_modPCount_reduction {p n : Nat} (hp : 2 ≤ p) {F : CNF n}
    (hunsat : F.Unsatisfiable)
    (π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F)) :
    DTReduction π.degree 0 (cnfSearchProb F hunsat)
      (modPCountProblem p (nsModPSize hp π) hp) where
  queryMap v :=
    let tm := nsTermAt π (nsVertAt hp π v).1
    evalListDT (nsTermVarSet F tm).toList (fun _ => false) (fun x => nsModPOracle hp π x v)
  solMap v := .leaf (nsTermAt π (nsVertAt hp π v).1).1
  queryDepth v := by
    let w := nsVertAt hp π v
    let tm := nsTermAt π w.1
    have htm_mem : tm ∈ nsExpandedTerms π := List.get_mem _ _
    have hle : (nsTermVarSet F tm).toList.length ≤ π.degree := by
      rw [Finset.length_toList]
      exact nsTermVarSet_card_le_degree hp π htm_mem
    exact QueryDT.depthLe_mono hle (evalListDT_depthLe _ _ _)
  solDepth _ := trivial
  sound x v hv := by
    have horacle : (fun q =>
        (evalListDT (nsTermVarSet F (nsTermAt π (nsVertAt hp π q).1)).toList
          (fun _ => false) (fun x' => nsModPOracle hp π x' q)).eval x) =
        nsModPOracle hp π x := by
      funext q
      exact evalListDT_eval_of_local _ _ (fun _ _ h => nsModPOracle_local hp π q h) x
    dsimp only [modPCountProblem] at hv
    change inValidPBlock (fun q =>
        (evalListDT (nsTermVarSet F (nsTermAt π (nsVertAt hp π q).1)).toList
          (fun _ => false) (fun x' => nsModPOracle hp π x' q)).eval x) v = false at hv
    rw [horacle] at hv
    exact nsModPOracle_invalid_imp_clause_false hp π x v hv

/-- **Exact Two-Way Characterization `PPA_p^{dt}` ↔ Low-Degree `NS_{𝔽_p}` (`ppa_p_dt_iff_ns_degree`):**
For every modulus `p ≥ 2` and every unsatisfiable CNF `F`:
- Forward (`PPA_p^{dt}` → `NS_{𝔽_p}`): any `DTReduction qd sd (Search(F)) (modPCountProblem p M hp)`
  yields `π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F)` of degree
  `≤ (p + 1) * qd + sd + cnfMaxWidth F + 2`.
- Backward (`NS_{𝔽_p}` → `PPA_p^{dt}`): any `π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F)`
  compiles into an explicit `DTReduction π.degree 0 (Search(F)) (modPCountProblem p M hp)`. -/
theorem ppa_p_dt_iff_ns_degree {p n : Nat} (hp : 2 ≤ p) {F : CNF n} (hunsat : F.Unsatisfiable) :
    (∀ {qd sd M : Nat},
      DTReduction qd sd (cnfSearchProb F hunsat) (modPCountProblem p M hp) →
      ∃ π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F),
        π.degree ≤ (p + 1) * qd + sd + cnfMaxWidth F + 2) ∧
    (∀ π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F),
      ∃ M : Nat, Nonempty (DTReduction π.degree 0 (cnfSearchProb F hunsat)
        (modPCountProblem p M hp))) :=
  ⟨fun r => cnf_queryRed_to_modPCount_yields_ns_deg hp hunsat r,
   fun π => ⟨nsModPSize hp π, ⟨ns_to_modPCount_reduction hp hunsat π⟩⟩⟩

/-- **Exact Two-Way Characterization `PPA^{dt}` (`Lonely`) ↔ Low-Degree `NS_{𝔽₂}`
(`ppa_dt_iff_ns_f2_degree`):**
Specializes `ppa_p_dt_iff_ns_degree` to `p = 2` via the `O(1)` equivalence
`Lonely ↔ Mod2Count`. -/
theorem ppa_dt_iff_ns_f2_degree {n : Nat} {F : CNF n} (hunsat : F.Unsatisfiable) :
    (∀ {qd sd M : Nat},
      DTReduction qd sd (cnfSearchProb F hunsat) (lonelyProblem M) →
      ∃ π : NSProof (ZMod 2) (cnfToPolySystem (ZMod 2) F),
        π.degree ≤ 6 * qd + sd + cnfMaxWidth F + 2) ∧
    (∀ π : NSProof (ZMod 2) (cnfToPolySystem (ZMod 2) F),
      ∃ M : Nat, Nonempty (DTReduction π.degree 0 (cnfSearchProb F hunsat)
        (lonelyProblem M))) := by
  constructor
  · intro qd sd M r
    have r2 := r.transExact (lonely_reduces_to_mod2Count M)
    obtain ⟨π, hdeg⟩ := cnf_queryRed_to_modPCount_yields_ns_deg (by decide : 2 ≤ 2) hunsat r2
    refine ⟨π, le_trans hdeg ?_⟩
    omega
  · intro π
    let M := nsModPSize (by decide : 2 ≤ 2) π
    let r1 := ns_to_modPCount_reduction (by decide : 2 ≤ 2) hunsat π
    let r2 := mod2Count_reduces_to_lonely M
    let r : DTReduction π.degree 0 (cnfSearchProb F hunsat) (lonelyProblem M) :=
      (r1.transExact r2).mono (by omega) (by omega)
    exact ⟨M, ⟨r⟩⟩

/-! ## Section 5: `PPP^{dt}` ↔ `Pigeon` (`WPHP`/`PHP`) and Unified Duality Summary -/

/-- Exact `O(1)` equivalence between `Pigeon` (`PPP`) and `PigeonZero`, together with `WPHP ⊆ PPP`
and `BijectivePHP ∈ PPA ∩ PPP`. -/
theorem ppp_dt_pigeon_characterization :
    (∀ n, 1 ≤ n →
      Nonempty (DTReduction 1 0 (pigeonProblem n) (pigeonZeroProblem n)) ∧
      Nonempty (DTReduction 1 2 (pigeonZeroProblem n) (pigeonProblem n))) ∧
    InPPP pigeonProblem ∧
    InPPP weakPigeonProblem ∧
    (InPPA bijectivePigeonProblem ∧ InPPP bijectivePigeonProblem) ∧
    (∀ {n qd sd m : Nat}, 1 ≤ n →
      DTReduction qd sd (pigeonProblem n) (sinkOfLineProblem m) →
      n ≤ 4 * qd + sd + 2) :=
  ⟨fun n hn => ⟨⟨pigeon_reduces_to_pigeonZero n⟩, ⟨pigeonZero_reduces_to_pigeon n hn⟩⟩,
   pigeon_in_ppp,
   pwpp_subset_ppp (polylogReduces_refl weakPigeonProblem),
   ⟨bijectivePigeon_in_ppa, bijectivePigeon_in_ppp⟩,
   fun hn r => pigeon_queryRed_to_ppads_lower_bound hn r⟩

/-- **Master GKRS Query-`TFNP` ↔ Proof-Complexity Duality Theorem
(`gkrs_query_tfnp_proof_duality_summary`):**
Unifies all four exact proof-system ↔ `TFNP^{dt}` characterizations and the full containment
diagram:
1. `FP^{dt} ⊆ PLS^{dt} ∩ PPAD^{dt}` and `PPAD^{dt} ⊆ PPA^{dt} ∩ PPP^{dt}`,
2. `FP^{dt}` ↔ Small-Depth `TreeRes`,
3. `PLS^{dt}` ↔ Narrow/Low-Width `DAGRes` (`Iter` ↔ `DAGResProof`),
4. `PPA_p^{dt}` ↔ Low-Degree `NS_{𝔽_p}` (`ModPCount_p` ↔ `NSProof (ZMod p)`),
5. `PPP^{dt}` ↔ `Pigeon` (`PHP`/`WPHP`/`BijectivePHP`). -/
theorem gkrs_query_tfnp_proof_duality_summary :
    ((∀ F, InFP F → InPLS F ∧ InPPAD F) ∧
     (∀ F, InPPAD F → InPPA F ∧ InPPP F)) ∧
    (∀ {n d : Nat} {F : CNF n} (hunsat : F.Unsatisfiable),
      SolvesDT d (cnfSearchProb F hunsat) ↔
        ∃ p : TreeResProof F, treeResDepth p.tree ≤ d) ∧
    (∀ {n : Nat} {F : CNF n} (hunsat : F.Unsatisfiable),
      (∀ π : DAGResProof F,
        Nonempty (DTReduction (π.width + 1) (π.width + 1) (cnfSearchProb F hunsat)
          (iterProblem π.size))) ∧
      (∀ {qd sd M : Nat},
        DTReduction qd sd (cnfSearchProb F hunsat) (iterProblem M) →
        ∃ π : DAGResProof F, π.size ≤ (M + 2) * 5 * 2 ^ (2 * qd + sd))) ∧
    (∀ {p n : Nat} (hp : 2 ≤ p) {F : CNF n} (hunsat : F.Unsatisfiable),
      (∀ {qd sd M : Nat},
        DTReduction qd sd (cnfSearchProb F hunsat) (modPCountProblem p M hp) →
        ∃ π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F),
          π.degree ≤ (p + 1) * qd + sd + cnfMaxWidth F + 2) ∧
      (∀ π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) F),
        ∃ M : Nat, Nonempty (DTReduction π.degree 0 (cnfSearchProb F hunsat)
          (modPCountProblem p M hp)))) ∧
    (InPPP pigeonProblem ∧ InPPP weakPigeonProblem ∧
      InPPA bijectivePigeonProblem ∧ InPPP bijectivePigeonProblem) :=
  ⟨⟨fun _ => fp_dt_subset_pls_cap_ppad, fun _ => ppad_dt_subset_ppa_cap_ppp⟩,
   fun hunsat => fp_dt_iff_treeRes_depth hunsat,
   fun hunsat => pls_dt_iff_dagRes hunsat,
   fun hp _ hunsat => ppa_p_dt_iff_ns_degree hp hunsat,
   ⟨pigeon_in_ppp, pwpp_subset_ppp (polylogReduces_refl weakPigeonProblem),
    bijectivePigeon_in_ppa, bijectivePigeon_in_ppp⟩⟩

end PNP.GKRSQueryTFNPDuality
