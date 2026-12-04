/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Val79Monotone2SATAndMatchingsCore
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Valiant (1979b) Enumeration & Reliability Main Theorems and Concrete Witnesses

This module assembles the flagship `#P`-completeness reductions, decision-versus-counting
complexity separations, and kernel-checked combinatorial witnesses for Leslie G. Valiant's
(*SIAM J. Comput.* 8(3):410–421, 1979, `doi:10.1137/0208032`) enumeration and network reliability
theorems:

1. **Flagship `#P`-Hardness Web (`Section 1`):**
   - Explicit polynomial-query counting Turing reductions (`CountTuringRed`) and exact
     parsimonious equivalences (`ParsimoniousEquiv`) establishing:
     * `val79_3sat_to_indSet` & `val79_3sat_to_vertexCover` (`#3SAT ≤_T^p #INDEPENDENT-SET`,
       `#3SAT ≤_T^p #VERTEX-COVER`),
     * `val79_sat_to_monotone2sat`, `val79_sat_to_vertexCover`, `val79_sat_to_indSet`, and
       `val79_sat_to_stReliability` (extending from `#3SAT` to general Boolean `#SAT`),
     * `val79_monotone2sat_sharpP_hard`, `val79_indset_and_vc_sharpP_hard`,
       `val79_all_matchings_sharpP_hard`, `val79_st_reliability_sharpP_hard`, and their master
       unification `val79_sharpP_hardness_web`, plus explicit oracle-recovery corollaries.

2. **Decision-vs.-Counting Complexity Separation (`Section 2`):**
   - `val79_easy_decision_hard_counting_contrast` pairs computable `O(1)` / polynomial-time
     decision procedures (`decideMon2SAT`, `decideExistsMatching`, `decideExistsIndSet`,
     `decideExistsVertexCover`, `decideSTReachable`) directly with the constructive `#3SAT` and
     `#01-PERMANENT` counting reductions onto `#MONOTONE-2SAT`, `#INDEPENDENT-SET`,
     `#VERTEX-COVER`, `#ALL-MATCHINGS`, and `#ST-CONNECTEDNESS`.

3. **Kernel-Verified Concrete Witnesses (`Section 3`):**
   - `c4Graph`: `C_4` matching polynomial `m_0 = 1, m_1 = 4, m_2 = 2`, total matchings `7`,
     exact pendant-leaf counts `#Match(C_4^{(r)}) = (r + 1)^4 + 4(r + 1)^2 + 2` for all `r : ℕ`
     (giving `[7, 34, 119, 322, 727]` at `r = 0..4`), and exact Vandermonde recovery of
     `#PerfMatch(C_4) = 2`, alongside `#IS(C_4) = #VC(C_4) = 7`;
   - `p3Graph` & `p3Mon2SAT`: `#Mon2SAT(P_3) = #IS(P_3) = #VC(P_3) = 5`;
   - `k3Graph`: exact two-terminal connectivity `#STConn(K_3, 0, 2) = 5`, `#STDisconn = 3`, and
     exact `p = 1/2` reliability `stReliabilityHalf K_3 0 2 = 5 / 8`;
   - `tinyThreeCNF`: concrete 2-variable `3-CNF` witness with `#3SAT = 2` and verified oracle
     recovery through `#MONOTONE-2SAT` and `#ST-CONNECTEDNESS`.

## References

- Leslie G. Valiant (1979), *"The Complexity of Enumeration and Reliability Problems"*,
  *SIAM J. Comput.* 8(3):410–421 (`doi:10.1137/0208032`).
- J. Scott Provan and Michael O. Ball (1983), *"The Complexity of Counting Cuts and of Computing
  the Probability that a Graph is Connected"*, *SIAM J. Comput.* 12(4):777–788.
-/

set_option autoImplicit false

namespace PNP.Val79EnumerationReliabilityTheorem

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.IndependentSetAndVertexCoverCNFCore (IsIndSet IsVertexCover)
open PNP.ValiantPermanentSelfReduce (ThreeCNF satCount3)
open PNP.Val79CountingReductionCore
open PNP.Val79Monotone2SATAndMatchingsCore

/-! ## Section 1: Flagship Valiant (1979b) `#P`-Hardness Web -/

section SharpPHardnessWeb

/-- **Valiant (1979b) `#3SAT ≤_T^p #INDEPENDENT-SET` Reduction (`val79_3sat_to_indSet`):**
Composes `val79_3sat_to_monotone2sat` with `#MONOTONE-2SAT ≤_pars^p #INDEPENDENT-SET`. -/
def val79_3sat_to_indSet :
    CountTuringRed threeSATSize graphSize probThreeSAT probIndSet :=
  countTuringRed_trans val79_3sat_to_monotone2sat
    (parsimoniousRed_to_countTuringRed mon2SAT_to_indSet_pars)

/-- **Valiant (1979b) `#3SAT ≤_T^p #VERTEX-COVER` Reduction (`val79_3sat_to_vertexCover`):**
Composes `val79_3sat_to_monotone2sat` with `#MONOTONE-2SAT ≤_pars^p #VERTEX-COVER`. -/
def val79_3sat_to_vertexCover :
    CountTuringRed threeSATSize graphSize probThreeSAT probVertexCover :=
  countTuringRed_trans val79_3sat_to_monotone2sat
    (parsimoniousRed_to_countTuringRed mon2SAT_to_vertexCover_pars)

/-- **Valiant (1979b) `#SAT ≤_T^p #MONOTONE-2SAT` Reduction (`val79_sat_to_monotone2sat`):**
Composes `sat_to_threeSAT_pars` (`#SAT ≤_pars^p #3SAT`) with `val79_3sat_to_monotone2sat`. -/
def val79_sat_to_monotone2sat :
    CountTuringRed satSize mon2SATSize probSAT probMon2SAT :=
  countTuringRed_trans (parsimoniousRed_to_countTuringRed sat_to_threeSAT_pars)
    val79_3sat_to_monotone2sat

/-- **Valiant (1979b) `#SAT ≤_T^p #VERTEX-COVER` Reduction (`val79_sat_to_vertexCover`):**
Composes `val79_sat_to_monotone2sat` with `mon2SAT_to_vertexCover_pars`. -/
def val79_sat_to_vertexCover :
    CountTuringRed satSize graphSize probSAT probVertexCover :=
  countTuringRed_trans val79_sat_to_monotone2sat
    (parsimoniousRed_to_countTuringRed mon2SAT_to_vertexCover_pars)

/-- **Valiant (1979b) `#SAT ≤_T^p #INDEPENDENT-SET` Reduction (`val79_sat_to_indSet`):**
Composes `val79_sat_to_monotone2sat` with `mon2SAT_to_indSet_pars`. -/
def val79_sat_to_indSet :
    CountTuringRed satSize graphSize probSAT probIndSet :=
  countTuringRed_trans val79_sat_to_monotone2sat
    (parsimoniousRed_to_countTuringRed mon2SAT_to_indSet_pars)

/-- **Valiant (1979b) `#INDEPENDENT-SET ≤_T^p #ST-CONNECTEDNESS` (`val79_indSet_to_stReliability`):**
Composes `indSet_to_mon2SAT_pars` with `val79_mon2sat_to_stReliability`. -/
def val79_indSet_to_stReliability :
    CountTuringRed graphSize stGraphSize probIndSet probSTConn :=
  countTuringRed_trans (parsimoniousRed_to_countTuringRed indSet_to_mon2SAT_pars)
    val79_mon2sat_to_stReliability

/-- **Valiant (1979b) `#SAT ≤_T^p #ST-CONNECTEDNESS` Reduction (`val79_sat_to_stReliability`):**
Composes `sat_to_threeSAT_pars` with `val79_3sat_to_stReliability`. -/
def val79_sat_to_stReliability :
    CountTuringRed satSize stGraphSize probSAT probSTConn :=
  countTuringRed_trans (parsimoniousRed_to_countTuringRed sat_to_threeSAT_pars)
    val79_3sat_to_stReliability

/-- **`#MONOTONE-2SAT` `#P`-Hardness (`val79_monotone2sat_sharpP_hard`):**
`#3SAT ≤_T^p #MONOTONE-2SAT` and `#SAT ≤_T^p #MONOTONE-2SAT` hold constructively via polynomial-time
Vandermonde counting reductions, even though every monotone `2-CNF` formula is satisfied by the
constant all-`true` assignment. -/
theorem val79_monotone2sat_sharpP_hard :
    Nonempty (CountTuringRed threeSATSize mon2SATSize probThreeSAT probMon2SAT) ∧
    Nonempty (CountTuringRed satSize mon2SATSize probSAT probMon2SAT) ∧
    (∀ {n : ℕ} (F : Mon2SATFormula n), evalMon2SAT F (fun _ => true) = true ∧ 1 ≤ countMon2SAT F) :=
  ⟨⟨val79_3sat_to_monotone2sat⟩, ⟨val79_sat_to_monotone2sat⟩,
   fun F => ⟨mon2SAT_always_satisfiable F, one_le_countMon2SAT F⟩⟩

/-- **`#INDEPENDENT-SET` & `#VERTEX-COVER` `#P`-Hardness (`val79_indset_and_vc_sharpP_hard`):**
Both `#3SAT` and `#SAT` reduce via polynomial-time counting Turing reductions to both
`#INDEPENDENT-SET` and `#VERTEX-COVER`, and `#MONOTONE-2SAT ≡_pars^p #VERTEX-COVER ≡_pars^p
#INDEPENDENT-SET` hold parsimoniously. -/
theorem val79_indset_and_vc_sharpP_hard :
    Nonempty (CountTuringRed threeSATSize graphSize probThreeSAT probIndSet) ∧
    Nonempty (CountTuringRed threeSATSize graphSize probThreeSAT probVertexCover) ∧
    Nonempty (CountTuringRed satSize graphSize probSAT probIndSet) ∧
    Nonempty (CountTuringRed satSize graphSize probSAT probVertexCover) ∧
    Nonempty (ParsimoniousEquiv mon2SATSize graphSize probMon2SAT probVertexCover) ∧
    Nonempty (ParsimoniousEquiv graphSize graphSize probVertexCover probIndSet) :=
  ⟨⟨val79_3sat_to_indSet⟩, ⟨val79_3sat_to_vertexCover⟩,
   ⟨val79_sat_to_indSet⟩, ⟨val79_sat_to_vertexCover⟩,
   ⟨mon2SAT_equiv_vertexCover_pars⟩, ⟨vertexCover_equiv_indSet_pars⟩⟩

/-- **`#ALL-MATCHINGS` `#P`-Hardness (`val79_all_matchings_sharpP_hard`):**
Both `#01-PERMANENT` and `#PERFECT-MATCHINGS` reduce constructively in polynomial time to
`#ALL-MATCHINGS` via pendant-leaf polynomial interpolation, even though `∅` is trivially a matching
in every simple graph (`1 ≤ countMatchings G`). -/
theorem val79_all_matchings_sharpP_hard :
    Nonempty (CountTuringRed matrix01Size graphSize probPerm01 probAllMatchings) ∧
    Nonempty (CountTuringRed evenGraphSize graphSize probPerfMatch probAllMatchings) ∧
    Nonempty (ParsimoniousRed matrix01Size evenGraphSize probPerm01 probPerfMatch) ∧
    (∀ {n : ℕ} (G : SimpleGraphSpec n), isMatching G ∅ ∧ 1 ≤ countMatchings G) :=
  ⟨⟨val79_perm01_to_allMatchings⟩, ⟨val79_perfMatch_to_allMatchings⟩,
   ⟨perm01_to_perfMatch_pars⟩, fun G => ⟨isMatching_empty G, one_le_countMatchings G⟩⟩

/-- **`#ST-CONNECTEDNESS` / Two-Terminal Reliability `#P`-Hardness (`val79_st_reliability_sharpP_hard`):**
`#3SAT`, `#SAT`, `#MONOTONE-2SAT`, `#VERTEX-COVER`, `#INDEPENDENT-SET`, and
`#BIPARTITE-VERTEX-COVER` all reduce constructively in polynomial time to `#ST-CONNECTEDNESS`
(equivalently exact `p = 1/2` two-terminal reliability `stReliabilityHalf`), even though `s-t`
reachability in the host graph is decided in polynomial time by `decideSTReachable`. -/
theorem val79_st_reliability_sharpP_hard :
    Nonempty (CountTuringRed threeSATSize stGraphSize probThreeSAT probSTConn) ∧
    Nonempty (CountTuringRed satSize stGraphSize probSAT probSTConn) ∧
    Nonempty (CountTuringRed bipGraphSize stGraphSize probBipVC probSTConn) ∧
    Nonempty (CountTuringRed mon2SATSize stGraphSize probMon2SAT probSTConn) ∧
    Nonempty (CountTuringRed graphSize stGraphSize probVertexCover probSTConn) ∧
    Nonempty (CountTuringRed graphSize stGraphSize probIndSet probSTConn) ∧
    (∀ {n : ℕ} (G : SimpleGraphSpec n) (s t : Fin n),
      (2 : ℚ) ^ (activeEdges G).card * stReliabilityHalf G s t = (countSTConn G s t : ℚ) ∧
      (decideSTReachable G s t = true ↔
        Relation.ReflTransGen (fun u v : Fin n => G.adj u v = true) s t)) :=
  ⟨⟨val79_3sat_to_stReliability⟩, ⟨val79_sat_to_stReliability⟩,
   ⟨val79_bipVC_to_stReliability⟩, ⟨val79_mon2sat_to_stReliability⟩,
   ⟨val79_vertexCover_to_stReliability⟩, ⟨val79_indSet_to_stReliability⟩,
   fun G s t => ⟨stReliability_denom_cleared G s t, decideSTReachable_iff G s t⟩⟩

/-- **Unified Valiant (1979b) `#P`-Hardness Web (`val79_sharpP_hardness_web`):**
Bundles all four flagship `#P`-hardness blocks (`#MONOTONE-2SAT`, `#INDEPENDENT-SET`/`#VERTEX-COVER`,
`#ALL-MATCHINGS`, and `#ST-CONNECTEDNESS`) into a single master theorem. -/
theorem val79_sharpP_hardness_web :
    (Nonempty (CountTuringRed threeSATSize mon2SATSize probThreeSAT probMon2SAT) ∧
     Nonempty (CountTuringRed satSize mon2SATSize probSAT probMon2SAT) ∧
     (∀ {n : ℕ} (F : Mon2SATFormula n),
       evalMon2SAT F (fun _ => true) = true ∧ 1 ≤ countMon2SAT F)) ∧
    (Nonempty (CountTuringRed threeSATSize graphSize probThreeSAT probIndSet) ∧
     Nonempty (CountTuringRed threeSATSize graphSize probThreeSAT probVertexCover) ∧
     Nonempty (CountTuringRed satSize graphSize probSAT probIndSet) ∧
     Nonempty (CountTuringRed satSize graphSize probSAT probVertexCover) ∧
     Nonempty (ParsimoniousEquiv mon2SATSize graphSize probMon2SAT probVertexCover) ∧
     Nonempty (ParsimoniousEquiv graphSize graphSize probVertexCover probIndSet)) ∧
    (Nonempty (CountTuringRed matrix01Size graphSize probPerm01 probAllMatchings) ∧
     Nonempty (CountTuringRed evenGraphSize graphSize probPerfMatch probAllMatchings) ∧
     Nonempty (ParsimoniousRed matrix01Size evenGraphSize probPerm01 probPerfMatch) ∧
     (∀ {n : ℕ} (G : SimpleGraphSpec n), isMatching G ∅ ∧ 1 ≤ countMatchings G)) ∧
    (Nonempty (CountTuringRed threeSATSize stGraphSize probThreeSAT probSTConn) ∧
     Nonempty (CountTuringRed satSize stGraphSize probSAT probSTConn) ∧
     Nonempty (CountTuringRed bipGraphSize stGraphSize probBipVC probSTConn) ∧
     Nonempty (CountTuringRed mon2SATSize stGraphSize probMon2SAT probSTConn) ∧
     Nonempty (CountTuringRed graphSize stGraphSize probVertexCover probSTConn) ∧
     Nonempty (CountTuringRed graphSize stGraphSize probIndSet probSTConn) ∧
     (∀ {n : ℕ} (G : SimpleGraphSpec n) (s t : Fin n),
       (2 : ℚ) ^ (activeEdges G).card * stReliabilityHalf G s t = (countSTConn G s t : ℚ) ∧
       (decideSTReachable G s t = true ↔
         Relation.ReflTransGen (fun u v : Fin n => G.adj u v = true) s t))) :=
  ⟨val79_monotone2sat_sharpP_hard, val79_indset_and_vc_sharpP_hard,
   val79_all_matchings_sharpP_hard, val79_st_reliability_sharpP_hard⟩

/-- Any oracle answering `probMon2SAT` accurately on the polynomial query list of
`val79_sat_to_monotone2sat` recovers `#SAT(f)` (`probSAT x`). -/
theorem val79_mon2SAT_oracle_recovers_sat (x : SATInst) (o : Mon2SATInst → ℕ)
    (ho : ∀ q ∈ val79_sat_to_monotone2sat.queries x, o q = probMon2SAT q) :
    val79_sat_to_monotone2sat.eval x o = probSAT x :=
  val79_sat_to_monotone2sat.eval_eq_of_oracle o x ho

/-- Any oracle answering `probIndSet` accurately on the polynomial query list of
`val79_sat_to_indSet` recovers `#SAT(f)`. -/
theorem val79_indSet_oracle_recovers_sat (x : SATInst) (o : GraphInst → ℕ)
    (ho : ∀ q ∈ val79_sat_to_indSet.queries x, o q = probIndSet q) :
    val79_sat_to_indSet.eval x o = probSAT x :=
  val79_sat_to_indSet.eval_eq_of_oracle o x ho

/-- Any oracle answering `probAllMatchings` accurately on the `2n + 1` queries of
`val79_perm01_to_allMatchings` recovers `#01-PERMANENT(A)` (`perm01 x.2`). -/
theorem val79_allMatchings_oracle_recovers_perm01 (x : Matrix01Inst) (o : GraphInst → ℕ)
    (ho : ∀ q ∈ val79_perm01_to_allMatchings.queries x, o q = probAllMatchings q) :
    val79_perm01_to_allMatchings.eval x o = probPerm01 x :=
  val79_perm01_to_allMatchings.eval_eq_of_oracle o x ho

/-- Any oracle answering `probSTConn` accurately on the polynomial query list of
`val79_sat_to_stReliability` recovers `#SAT(f)`. -/
theorem val79_stReliability_oracle_recovers_sat (x : SATInst) (o : STGraphInst → ℕ)
    (ho : ∀ q ∈ val79_sat_to_stReliability.queries x, o q = probSTConn q) :
    val79_sat_to_stReliability.eval x o = probSAT x :=
  val79_sat_to_stReliability.eval_eq_of_oracle o x ho

end SharpPHardnessWeb

/-! ## Section 2: Easy Decision vs. `#P`-Hard Counting Separation -/

section EasyDecisionHardCountingContrast

/-- The empty vertex subset `∅` is an independent set of every simple graph. -/
theorem isIndSet_empty {n : ℕ} (G : SimpleGraphSpec n) : IsIndSet G ∅ := by
  intro u hu
  cases hu

/-- The full vertex set `Finset.univ` is a vertex cover of every simple graph. -/
theorem isVertexCover_univ {n : ℕ} (G : SimpleGraphSpec n) : IsVertexCover G Finset.univ := by
  intro u _ _
  exact Or.inl (Finset.mem_univ u)

/-- Every simple graph has at least `1` independent set and `1` vertex cover. -/
theorem one_le_countIndSet_and_vc {n : ℕ} (G : SimpleGraphSpec n) :
    1 ≤ countIndSet G ∧ 1 ≤ countVertexCover G := by
  have h1 : 1 ≤ countIndSet G := by
    unfold countIndSet PNP.IndependentSetAndVertexCoverCNFCore.allIndSets
    exact Finset.card_pos.mpr ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isIndSet_empty G⟩⟩
  refine ⟨h1, ?_⟩
  rw [countVertexCover_eq_countIndSet]
  exact h1

/-- Constant-time decision procedure for satisfiability of a monotone `2-CNF` formula. -/
def decideMon2SAT {n : ℕ} (_F : Mon2SATFormula n) : Bool := true

/-- Correctness of `decideMon2SAT`: always returns `true` and is witnessed by `fun _ => true`. -/
theorem decideMon2SAT_correct {n : ℕ} (F : Mon2SATFormula n) :
    decideMon2SAT F = true ↔ ∃ a : Assignment n, evalMon2SAT F a = true :=
  ⟨fun _ => ⟨fun _ => true, mon2SAT_always_satisfiable F⟩, fun _ => rfl⟩

/-- Constant-time decision procedure for existence of a matching in a simple graph. -/
def decideExistsMatching {n : ℕ} (_G : SimpleGraphSpec n) : Bool := true

/-- Correctness of `decideExistsMatching`: always returns `true` and is witnessed by `∅`. -/
theorem decideExistsMatching_correct {n : ℕ} (G : SimpleGraphSpec n) :
    decideExistsMatching G = true ↔ ∃ M : Finset (EdgePair n), isMatching G M :=
  ⟨fun _ => ⟨∅, isMatching_empty G⟩, fun _ => rfl⟩

/-- Constant-time decision procedure for existence of an independent set in a simple graph. -/
def decideExistsIndSet {n : ℕ} (_G : SimpleGraphSpec n) : Bool := true

/-- Correctness of `decideExistsIndSet`: always returns `true` and is witnessed by `∅`. -/
theorem decideExistsIndSet_correct {n : ℕ} (G : SimpleGraphSpec n) :
    decideExistsIndSet G = true ↔ ∃ S : Finset (Fin n), IsIndSet G S :=
  ⟨fun _ => ⟨∅, isIndSet_empty G⟩, fun _ => rfl⟩

/-- Constant-time decision procedure for existence of a vertex cover in a simple graph. -/
def decideExistsVertexCover {n : ℕ} (_G : SimpleGraphSpec n) : Bool := true

/-- Correctness of `decideExistsVertexCover`: always returns `true` and is witnessed by `univ`. -/
theorem decideExistsVertexCover_correct {n : ℕ} (G : SimpleGraphSpec n) :
    decideExistsVertexCover G = true ↔ ∃ C : Finset (Fin n), IsVertexCover G C :=
  ⟨fun _ => ⟨Finset.univ, isVertexCover_univ G⟩, fun _ => rfl⟩

/-- **Valiant (1979b) Easy-Decision vs. Hard-Counting Contrast
(`val79_easy_decision_hard_counting_contrast`):**
Packages the contrast between tractable/trivial decision problems (`MONOTONE-2SAT`, unconstrained
`MATCHING`, `INDEPENDENT-SET`, `VERTEX-COVER`, and polynomial-time BFS `ST-REACHABILITY`) and
exact `#P`-hardness of counting their witnesses (`#3SAT` and `#01-PERMANENT` reduce in polynomial
time to counting each witness class, and every nontrivial `#MONOTONE-2SAT` / `#IS` / `#VC` /
`#ALL-MATCHINGS` instance has positive count `≥ 1`). -/
theorem val79_easy_decision_hard_counting_contrast :
    -- (1) Monotone 2-SAT: O(1) decision vs. #3SAT <=_T^p #MONOTONE-2SAT
    ((∀ {n : ℕ} (F : Mon2SATFormula n),
        decideMon2SAT F = true ∧ (∃ a : Assignment n, evalMon2SAT F a = true) ∧
        1 ≤ countMon2SAT F) ∧
      Nonempty (CountTuringRed threeSATSize mon2SATSize probThreeSAT probMon2SAT)) ∧
    -- (2) Independent Set & Vertex Cover: O(1) unconstrained decision vs. #3SAT <=_T^p #IS / #VC
    ((∀ {n : ℕ} (G : SimpleGraphSpec n),
        decideExistsIndSet G = true ∧ decideExistsVertexCover G = true ∧
        1 ≤ countIndSet G ∧ 1 ≤ countVertexCover G ∧ countVertexCover G = countIndSet G) ∧
      Nonempty (CountTuringRed threeSATSize graphSize probThreeSAT probIndSet) ∧
      Nonempty (CountTuringRed threeSATSize graphSize probThreeSAT probVertexCover)) ∧
    -- (3) Matchings: O(1) decision vs. #01-PERMANENT <=_T^p #ALL-MATCHINGS
    ((∀ {n : ℕ} (G : SimpleGraphSpec n),
        decideExistsMatching G = true ∧ (∃ M : Finset (EdgePair n), isMatching G M) ∧
        1 ≤ countMatchings G) ∧
      Nonempty (CountTuringRed matrix01Size graphSize probPerm01 probAllMatchings)) ∧
    -- (4) s-t Reachability: O(n^3) BFS decision vs. #3SAT <=_T^p #ST-CONNECTEDNESS
    ((∀ {n : ℕ} (G : SimpleGraphSpec n) (s t : Fin n),
        (decideSTReachable G s t = true ↔
          Relation.ReflTransGen (fun u v : Fin n => G.adj u v = true) s t) ∧
        (2 : ℚ) ^ (activeEdges G).card * stReliabilityHalf G s t = (countSTConn G s t : ℚ)) ∧
      Nonempty (CountTuringRed threeSATSize stGraphSize probThreeSAT probSTConn)) :=
  ⟨⟨fun F => ⟨rfl, (decideMon2SAT_correct F).mp rfl, one_le_countMon2SAT F⟩,
     ⟨val79_3sat_to_monotone2sat⟩⟩,
   ⟨fun G => ⟨rfl, rfl, (one_le_countIndSet_and_vc G).1, (one_le_countIndSet_and_vc G).2,
       countVertexCover_eq_countIndSet G⟩,
     ⟨val79_3sat_to_indSet⟩, ⟨val79_3sat_to_vertexCover⟩⟩,
   ⟨fun G => ⟨rfl, (decideExistsMatching_correct G).mp rfl, one_le_countMatchings G⟩,
     ⟨val79_perm01_to_allMatchings⟩⟩,
   ⟨fun G s t => ⟨decideSTReachable_iff G s t, stReliability_denom_cleared G s t⟩,
     ⟨val79_3sat_to_stReliability⟩⟩⟩

end EasyDecisionHardCountingContrast

/-! ## Section 3: Kernel-Verified Concrete Witnesses (`C_4`, `P_3`, `K_3`, `3-CNF`) -/

section ConcreteWitnesses

/-- The 4-cycle graph `C_4` on vertices `{0, 1, 2, 3}` (`2 * 2` vertices) with edges `{01, 12, 23, 30}`. -/
def c4Graph : SimpleGraphSpec (2 * 2) where
  adj u v :=
    (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 0) ||
    (u.val == 1 && v.val == 2) || (u.val == 2 && v.val == 1) ||
    (u.val == 2 && v.val == 3) || (u.val == 3 && v.val == 2) ||
    (u.val == 3 && v.val == 0) || (u.val == 0 && v.val == 3)
  symm u v := by fin_cases u <;> fin_cases v <;> decide
  irrefl u := by fin_cases u <;> decide

/-- `C_4` has `countIndSet c4Graph = 7` and `countVertexCover c4Graph = 7`. -/
theorem c4Graph_indSet_and_vc_count :
    countIndSet c4Graph = 7 ∧ countVertexCover c4Graph = 7 := by
  have his : countIndSet c4Graph = 7 := by decide
  refine ⟨his, ?_⟩
  rw [countVertexCover_eq_countIndSet, his]

/-- `C_4` matching-size counts: `m_0 = 1`, `m_1 = 4`, `m_2 = 2` (`#PerfMatch(C_4) = 2`),
`m_k = 0` for `k ≥ 3`, and total `#AllMatchings(C_4) = 7`. -/
theorem c4Graph_matching_counts :
    countMatchingsK c4Graph 0 = 1 ∧
    countMatchingsK c4Graph 1 = 4 ∧
    countMatchingsK c4Graph 2 = 2 ∧
    countPerfMatch c4Graph = 2 ∧
    countMatchings c4Graph = 7 := by
  have hm0 : countMatchingsK c4Graph 0 = 1 := by decide
  have hm1 : countMatchingsK c4Graph 1 = 4 := by decide
  have hm2 : countMatchingsK c4Graph 2 = 2 := by decide
  have hall : countMatchings c4Graph = 7 := by decide
  exact ⟨hm0, hm1, hm2, hm2, hall⟩

/-- Closed-form pendant-leaf matching polynomial for `C_4`: for EVERY `r : ℕ`,
`countMatchings (attachLeaves c4Graph r) = (r + 1) ^ 4 + 4 * (r + 1) ^ 2 + 2`. -/
theorem c4Graph_attachLeaves_closed_form (r : ℕ) :
    countMatchings (attachLeaves c4Graph r) = (r + 1) ^ 4 + 4 * (r + 1) ^ 2 + 2 := by
  have hpoly := countMatchings_attachLeaves_eq c4Graph r
  have hm0 : countMatchingsK c4Graph 0 = 1 := c4Graph_matching_counts.1
  have hm1 : countMatchingsK c4Graph 1 = 4 := c4Graph_matching_counts.2.1
  have hm2 : countMatchingsK c4Graph 2 = 2 := c4Graph_matching_counts.2.2.1
  rw [Fin.sum_univ_five] at hpoly
  norm_num [hm0, hm1, hm2] at hpoly
  have hcast : ((countMatchings (attachLeaves c4Graph r) : ℕ) : ℚ) =
      (((r + 1) ^ 4 + 4 * (r + 1) ^ 2 + 2 : ℕ) : ℚ) := by
    rw [hpoly]
    push_cast
    ring
  exact Nat.cast_injective hcast

/-- Explicit 5-point Vandermonde table for `C_4^{(r)}` (`r = 0..4`):
`[7, 34, 119, 322, 727]`, and `val79_perfMatch_to_allMatchings` recovers `m_2 = 2` exactly
from any oracle returning these five values. -/
theorem c4Graph_interpolation_witness :
    countMatchings (attachLeaves c4Graph 0) = 7 ∧
    countMatchings (attachLeaves c4Graph 1) = 34 ∧
    countMatchings (attachLeaves c4Graph 2) = 119 ∧
    countMatchings (attachLeaves c4Graph 3) = 322 ∧
    countMatchings (attachLeaves c4Graph 4) = 727 ∧
    (∀ o : GraphInst → ℕ,
      (∀ q ∈ val79_perfMatch_to_allMatchings.queries ⟨2, c4Graph⟩, o q = probAllMatchings q) →
      val79_perfMatch_to_allMatchings.eval ⟨2, c4Graph⟩ o = 2) := by
  have h0 : countMatchings (attachLeaves c4Graph 0) = 7 := by
    rw [c4Graph_attachLeaves_closed_form]; norm_num
  have h1 : countMatchings (attachLeaves c4Graph 1) = 34 := by
    rw [c4Graph_attachLeaves_closed_form]; norm_num
  have h2 : countMatchings (attachLeaves c4Graph 2) = 119 := by
    rw [c4Graph_attachLeaves_closed_form]; norm_num
  have h3 : countMatchings (attachLeaves c4Graph 3) = 322 := by
    rw [c4Graph_attachLeaves_closed_form]; norm_num
  have h4 : countMatchings (attachLeaves c4Graph 4) = 727 := by
    rw [c4Graph_attachLeaves_closed_form]; norm_num
  refine ⟨h0, h1, h2, h3, h4, fun o ho => ?_⟩
  rw [val79_perfMatch_to_allMatchings.eval_eq_of_oracle o ⟨2, c4Graph⟩ ho]
  exact c4Graph_matching_counts.2.2.1

/-- The 3-vertex path graph `P_3` (`0 - 1 - 2`). -/
def p3Graph : SimpleGraphSpec 3 where
  adj u v :=
    (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 0) ||
    (u.val == 1 && v.val == 2) || (u.val == 2 && v.val == 1)
  symm u v := by fin_cases u <;> fin_cases v <;> decide
  irrefl u := by fin_cases u <;> decide

/-- Monotone `2-CNF` formula `(x₀ ∨ x₁) ∧ (x₁ ∨ x₂)` encoding vertex covers of `P_3`. -/
def p3Mon2SAT : Mon2SATFormula 3 :=
  [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩)]

/-- Exact `P_3` witness: `#Mon2SAT(p3Mon2SAT) = #IS(P_3) = #VC(P_3) = 5` and `decideMon2SAT = true`. -/
theorem p3Graph_mon2sat_indSet_witness :
    countMon2SAT p3Mon2SAT = 5 ∧
    countIndSet p3Graph = 5 ∧
    countVertexCover p3Graph = 5 ∧
    decideMon2SAT p3Mon2SAT = true := by
  have hmon : countMon2SAT p3Mon2SAT = 5 := by decide
  have his : countIndSet p3Graph = 5 := by decide
  have hvc : countVertexCover p3Graph = 5 := by
    rw [countVertexCover_eq_countIndSet, his]
  exact ⟨hmon, his, hvc, rfl⟩

/-- The triangle graph `K_3` on `{0, 1, 2}`. -/
def k3Graph : SimpleGraphSpec 3 where
  adj u v := decide (u ≠ v)
  symm u v := by simp [ne_comm]
  irrefl u := by simp

/-- Exact two-terminal reliability witness on `(K_3, s = 0, t = 2)`:
`3` edges, `5` spanning connected subgraphs, `3` disconnected subgraphs, `decideSTReachable = true`,
and exact `p = 1/2` reliability `stReliabilityHalf k3Graph 0 2 = 5 / 8`. -/
theorem k3Graph_st_reliability_witness :
    (activeEdges k3Graph).card = 3 ∧
    countSTConn k3Graph ⟨0, by decide⟩ ⟨2, by decide⟩ = 5 ∧
    countSTDisconn k3Graph ⟨0, by decide⟩ ⟨2, by decide⟩ = 3 ∧
    stReliabilityHalf k3Graph ⟨0, by decide⟩ ⟨2, by decide⟩ = 5 / 8 ∧
    decideSTReachable k3Graph ⟨0, by decide⟩ ⟨2, by decide⟩ = true := by
  have he : (activeEdges k3Graph).card = 3 := by decide
  have hc : countSTConn k3Graph ⟨0, by decide⟩ ⟨2, by decide⟩ = 5 := by decide
  have hd : countSTDisconn k3Graph ⟨0, by decide⟩ ⟨2, by decide⟩ = 3 := by
    have hsum := countSTConn_add_countSTDisconn k3Graph ⟨0, by decide⟩ ⟨2, by decide⟩
    rw [he, hc] at hsum
    omega
  have hr : stReliabilityHalf k3Graph ⟨0, by decide⟩ ⟨2, by decide⟩ = 5 / 8 := by
    unfold stReliabilityHalf
    rw [he, hc]
    norm_num
  have hdec : decideSTReachable k3Graph ⟨0, by decide⟩ ⟨2, by decide⟩ = true := by decide
  exact ⟨he, hc, hd, hr, hdec⟩

/-- Tiny 2-variable `3-CNF` formula `(x₀ ∨ x₁ ∨ x₁) ∧ (¬x₀ ∨ x₁ ∨ x₁)` with exactly `2`
satisfying assignments (`x₁ = true`, `x₀ ∈ {false, true}`). -/
def tinyThreeCNF : ThreeCNF 2 :=
  [((⟨0, by decide⟩, true), (⟨1, by decide⟩, true), (⟨1, by decide⟩, true)),
   ((⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨1, by decide⟩, true))]

/-- Kernel-verified `#3SAT` oracle witness on `tinyThreeCNF` (`satCount3 = 2`) recovered through
both `#MONOTONE-2SAT` and `#ST-CONNECTEDNESS`. -/
theorem tinyThreeCNF_counting_recovery_witness :
    satCount3 tinyThreeCNF = 2 ∧
    val79_3sat_to_monotone2sat.eval ⟨2, tinyThreeCNF⟩ probMon2SAT = 2 ∧
    val79_3sat_to_stReliability.eval ⟨2, tinyThreeCNF⟩ probSTConn = 2 := by
  have hsat : satCount3 tinyThreeCNF = 2 := by decide
  refine ⟨hsat, ?_, ?_⟩
  · rw [val79_3sat_to_monotone2sat.correct ⟨2, tinyThreeCNF⟩]; exact hsat
  · rw [val79_3sat_to_stReliability.correct ⟨2, tinyThreeCNF⟩]; exact hsat

end ConcreteWitnesses

end PNP.Val79EnumerationReliabilityTheorem
