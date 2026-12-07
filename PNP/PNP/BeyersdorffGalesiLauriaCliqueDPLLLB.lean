/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic
import PNP.DantchevMartinRhodesWeightedGameLB
import PNP.DAGResolutionWidthSize
import PNP.PudlakRealMonotoneCore

/-!
# Beyersdorff–Galesi–Lauria Parameterized Clique Lower Bounds (`FPTTreeRes ⊊_fpt FPTDAGRes`)

This module formalizes the Beyersdorff–Galesi–Lauria (*ICALP 2010*; *ACM Trans. Comput. Logic*
14(3):20, 2013) parameterized proof-complexity separation via the `k`-Clique formula over
`(k - 1)`-partite Turán graphs, together with an explicit `O(k^k · k n²)` DAG-Resolution upper
bound and an `O(k³ n²)` Cutting Planes upper bound:

1. **Section 1 (Graphs, Turán `(k - 1)`-Partite Graphs, and `paramCliqueCNF`):**
   - Formalizes finite undirected graphs `AdjGraph n`, the `k`-clique predicate `HasKClique`, and
     the complete `(k - 1)`-partite Turán graph `turanGraph n (k - 1)` (`u ~ v ↔ u % (k - 1) ≠
     v % (k - 1)`), proving `turanGraph_no_clique` (`¬ HasKClique (turanGraph n (k - 1)) k`) for
     `k ≥ 2` by Pigeonhole on color classes `Fin (k - 1)`.
   - Encodes the parameterized `k`-clique CNF `paramCliqueCNF G k` over `k * n` variables
     (`cliqueVars n k`), proving polynomial formula-size bounds and unsatisfiability for Turán
     `(k - 1)`-partite graphs and empty graphs.

2. **Section 2 (Unconditional `n ^ Ω(k)` Weighted `TreeRes` and `DPLL` Lower Bounds):**
   - Constructs a `DMRWeightedDelayer` for `paramCliqueCNF (turanGraph n (k - 1)) k` with weight
     bound `k` and scaling factor `m = n / (k - 1)`, proving that every `WeightedTreeResProof`
     and plain `TreeResProof` has size `≥ (n / (k - 1)) ^ (k - 1)` and `≥ (n / k) ^ (k / 2)`,
     and that every `WeightedDPLLRefutation` has at least `(n / (k - 1)) ^ (k - 1)` leaves.
   - At `k = 2` on `emptyGraph n`, specializes to an unconditional `n` tree-like lower bound.

3. **Section 3 (`FPTDAGRes` and `FPTCP` Upper Bounds and `FPTTreeRes ⊊_fpt FPTDAGRes`):**
   - Constructs a `DAGResProof` of `paramCliqueCNF (turanGraph n (k - 1)) k` of size
     `≤ k ^ k * (3 * k * n ^ 2 + 10)` via dynamic-programming reuse across slot-color prefixes,
     plus a `CPProof` of size `≤ 4 * k ^ 3 * n ^ 2 + 4 * k + 4` via `cpDeriveAtMostOne`.
   - Defines `turanCliqueFam : ParamCNFFamily`, proves `turanCliqueFam_inFPTDAGRes`,
     `turanCliqueFam_inFPTCP`, and `turanCliqueFam_not_inFPTTreeRes`, and concludes
     `fptDAGRes_strictlyDominates_fptTreeRes` (`FPTTreeRes ⊊_fpt FPTDAGRes`).

## Prior Art & Attribution

- Stefan Dantchev, Barnaby Martin, and Stefan Szeider (*FOCS 2007*, `doi:10.1109/FOCS.2007.53`;
  *Comput. Complex.* 20(1):51–85, 2011, `doi:10.1007/s00037-011-0005-5`) founded parameterized
  proof complexity (`FPTTreeRes`, `FPTDAGRes`, `FPT`-bounded refutations).
- Stefan Dantchev, Barnaby Martin, and Mark Rhodes (*Theoret. Comput. Sci.* 410(21–23):2054–2066,
  2009, `doi:10.1016/j.tcs.2009.01.002`), *Tight rank lower bounds for the Sherali–Adams proof
  system*.
- Olaf Beyersdorff, Nicola Galesi, and Massimo Lauria (*ICALP 2010*; *ACM Trans. Comput. Logic*
  14(3):20, 2013), *Parameterized Complexity of DPLL Search Procedures*, and
  Beyersdorff–Galesi–Lauria–Razborov (*ACM Trans. Comput. Logic* 13(4):30, 2012).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace PNP.BeyersdorffGalesiLauriaCliqueDPLLLB

open PNP.FiniteSearch
open PNP.SATCertificate
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation
open PNP.DAGResolutionWidthSize
open PNP.PudlakRealMonotoneCore
open PNP.BussFregePHP (cnfSize)
open PNP.ThresholdAndNaturalProofsFrontier
open PNP.ParameterizedProofSystemsCore
open PNP.DantchevMartinRhodesWeightedGameLB

/-! ## Section 1: Graphs, Turán `(k - 1)`-Partite Graphs, and `paramCliqueCNF` -/

/-- Simple undirected graph on `n` vertices represented by a symmetric irreflexive adjacency
predicate `adj`. -/
structure AdjGraph (n : Nat) where
  -- Adjacency relation on `Fin n`.
  adj : Fin n → Fin n → Bool
  -- Symmetry of adjacency.
  symm : ∀ u v : Fin n, adj u v = adj v u
  -- Irreflexivity (no self-loops).
  irrefl : ∀ u : Fin n, adj u u = false

/-- Extensionality for `AdjGraph`: equal adjacency predicates yield equal graphs. -/
theorem AdjGraph.ext {n : Nat} {G₁ G₂ : AdjGraph n} (h : G₁.adj = G₂.adj) : G₁ = G₂ := by
  cases G₁
  cases G₂
  cases h
  rfl

/-- The edgeless graph on `n` vertices. -/
def emptyGraph (n : Nat) : AdjGraph n where
  adj := fun _ _ => false
  symm := fun _ _ => rfl
  irrefl := fun _ => rfl

/-- The complete `m`-partite Turán graph on `n` vertices partitioned into residue classes mod `m`. -/
def turanGraph (n m : Nat) : AdjGraph n where
  adj := fun u v => decide (u.val % m ≠ v.val % m)
  symm := fun u v => by simp [ne_comm]
  irrefl := fun u => by simp

/-- Existence of an injective `k`-clique in graph `G`. -/
def HasKClique {n : Nat} (G : AdjGraph n) (k : Nat) : Prop :=
  ∃ f : Fin k → Fin n, Function.Injective f ∧ ∀ i j : Fin k, i ≠ j → G.adj (f i) (f j) = true

/-- By the Pigeonhole Principle, the `(k - 1)`-partite Turán graph contains no `k`-clique when `k ≥ 2`. -/
theorem turanGraph_no_clique {n k : Nat} (hk : 2 ≤ k) :
    ¬ HasKClique (turanGraph n (k - 1)) k := by
  rintro ⟨f, _, hadj⟩
  let col : Fin k → Fin (k - 1) := fun i => ⟨(f i).val % (k - 1), Nat.mod_lt _ (by omega)⟩
  have hnotinj : ¬ Function.Injective col := by
    intro hinj
    have hcard := Fintype.card_le_of_injective col hinj
    simp only [Fintype.card_fin] at hcard
    omega
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨i, j, heq, hne⟩
  have hval : (f i).val % (k - 1) = (f j).val % (k - 1) := congrArg Fin.val heq
  have htrue := hadj i j hne
  simp only [turanGraph, decide_eq_true_eq] at htrue
  exact htrue hval

/-- The edgeless graph has no `k`-clique whenever `2 ≤ k`. -/
theorem emptyGraph_no_clique {n k : Nat} (hk : 2 ≤ k) :
    ¬ HasKClique (emptyGraph n) k := by
  rintro ⟨_, _, hadj⟩
  have hne : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp
  have htrue := hadj ⟨0, by omega⟩ ⟨1, by omega⟩ hne
  simp [emptyGraph] at htrue

/-- Total number of Boolean variables `k * n` in the parameterized `k`-clique CNF. -/
def cliqueVars (n k : Nat) : Nat := k * n

/-- Bijective variable coordinate `cliqueVar n k p v = p * n + v` for slot `p` and vertex `v`. -/
def cliqueVar (n k : Nat) (p : Fin k) (v : Fin n) : Fin (cliqueVars n k) :=
  ⟨p.val * n + v.val, by
    have hp : p.val + 1 ≤ k := p.isLt
    have hmul : (p.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n hp
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hv : v.val < n := v.isLt
    dsimp [cliqueVars]
    omega⟩

/-- Injectivity of `cliqueVar n k` in `(p, v)`. -/
theorem cliqueVar_injective {n k : Nat} {p₁ p₂ : Fin k} {v₁ v₂ : Fin n}
    (h : cliqueVar n k p₁ v₁ = cliqueVar n k p₂ v₂) : p₁ = p₂ ∧ v₁ = v₂ := by
  have hv := congrArg Fin.val h
  dsimp [cliqueVar] at hv
  have hnpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) v₁.isLt
  have hp : p₁.val = p₂.val := by
    have hq₁ : (p₁.val * n + v₁.val) / n = p₁.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hnpos, Nat.div_eq_of_lt v₁.isLt,
        Nat.zero_add]
    have hq₂ : (p₂.val * n + v₂.val) / n = p₂.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hnpos, Nat.div_eq_of_lt v₂.isLt,
        Nat.zero_add]
    rw [← hq₁, ← hq₂, hv]
  have hvv : v₁.val = v₂.val := by
    rw [hp] at hv
    omega
  exact ⟨Fin.ext hp, Fin.ext hvv⟩

/-- Surjectivity of `cliqueVar n k`: every variable index arises from a unique `(p, v)`. -/
theorem cliqueVar_surjective {n k : Nat} (w : Fin (cliqueVars n k)) :
    ∃ p : Fin k, ∃ v : Fin n, cliqueVar n k p v = w := by
  have hkpos : 0 < k := by
    by_contra hk0
    have hkzero : k = 0 := by omega
    have hw := w.isLt
    simp [cliqueVars, hkzero] at hw
  have hnpos : 0 < n := by
    by_contra hn0
    have hnzero : n = 0 := by omega
    have hw := w.isLt
    simp [cliqueVars, hnzero] at hw
  refine ⟨⟨w.val / n, Nat.div_lt_of_lt_mul (by simpa [cliqueVars, Nat.mul_comm] using w.isLt)⟩,
    ⟨w.val % n, Nat.mod_lt _ hnpos⟩, ?_⟩
  apply Fin.ext
  dsimp [cliqueVar]
  have hdiv := Nat.div_add_mod w.val n
  rw [Nat.mul_comm] at hdiv
  omega

/-- Totality clause asserting that clique slot `p` selects at least one vertex `v : Fin n`. -/
def cliqueTotalityClause (n k : Nat) (p : Fin k) : Clause (cliqueVars n k) :=
  (List.finRange n).map fun v => Lit.mk (cliqueVar n k p v) true

/-- Intra-slot uniqueness clauses forbidding slot `p` from choosing two distinct vertices. -/
def cliqueIntraSlotClauses (n k : Nat) : CNF (cliqueVars n k) :=
  (List.finRange k).flatMap fun p =>
    (List.finRange n).flatMap fun v₁ =>
      (List.finRange n).filterMap fun v₂ =>
        if v₁ ≠ v₂ then
          some [Lit.mk (cliqueVar n k p v₁) false, Lit.mk (cliqueVar n k p v₂) false]
        else none

/-- Edge-conflict clauses forbidding distinct slots `p₁ ≠ p₂` from choosing non-adjacent vertices. -/
def cliqueEdgeClauses {n : Nat} (G : AdjGraph n) (k : Nat) : CNF (cliqueVars n k) :=
  (List.finRange k).flatMap fun p₁ =>
    (List.finRange k).flatMap fun p₂ =>
      (List.finRange n).flatMap fun v₁ =>
        (List.finRange n).filterMap fun v₂ =>
          if p₁ ≠ p₂ ∧ G.adj v₁ v₂ = false then
            some [Lit.mk (cliqueVar n k p₁ v₁) false, Lit.mk (cliqueVar n k p₂ v₂) false]
          else none

/-- The parameterized `k`-clique CNF formula over graph `G`. -/
def paramCliqueCNF {n : Nat} (G : AdjGraph n) (k : Nat) : CNF (cliqueVars n k) :=
  (List.finRange k).map (cliqueTotalityClause n k) ++
    cliqueIntraSlotClauses n k ++ cliqueEdgeClauses G k

/-- Every slot totality clause belongs to `paramCliqueCNF G k`. -/
theorem cliqueTotalityClause_mem {n : Nat} (G : AdjGraph n) (k : Nat) (p : Fin k) :
    cliqueTotalityClause n k p ∈ paramCliqueCNF G k :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩))

/-- Every intra-slot conflict pair `v₁ ≠ v₂` belongs to `paramCliqueCNF G k`. -/
theorem cliqueIntraPair_mem {n : Nat} (G : AdjGraph n) (k : Nat) (p : Fin k)
    {v₁ v₂ : Fin n} (hne : v₁ ≠ v₂) :
    [Lit.mk (cliqueVar n k p v₁) false, Lit.mk (cliqueVar n k p v₂) false] ∈ paramCliqueCNF G k := by
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  refine List.mem_flatMap.mpr ⟨p, List.mem_finRange p, ?_⟩
  refine List.mem_flatMap.mpr ⟨v₁, List.mem_finRange v₁, ?_⟩
  exact List.mem_filterMap.mpr ⟨v₂, List.mem_finRange v₂, by simp [hne]⟩

/-- Every inter-slot non-edge conflict pair `p₁ ≠ p₂ ∧ G.adj v₁ v₂ = false` belongs to `paramCliqueCNF G k`. -/
theorem cliqueEdgePair_mem {n : Nat} (G : AdjGraph n) (k : Nat)
    {p₁ p₂ : Fin k} {v₁ v₂ : Fin n} (hp : p₁ ≠ p₂) (hadj : G.adj v₁ v₂ = false) :
    [Lit.mk (cliqueVar n k p₁ v₁) false, Lit.mk (cliqueVar n k p₂ v₂) false] ∈ paramCliqueCNF G k := by
  refine List.mem_append_right _ ?_
  refine List.mem_flatMap.mpr ⟨p₁, List.mem_finRange p₁, ?_⟩
  refine List.mem_flatMap.mpr ⟨p₂, List.mem_finRange p₂, ?_⟩
  refine List.mem_flatMap.mpr ⟨v₁, List.mem_finRange v₁, ?_⟩
  exact List.mem_filterMap.mpr ⟨v₂, List.mem_finRange v₂, by simp [hp, hadj]⟩

/-- Polynomial size upper bound on `cnfSize (paramCliqueCNF G k)`. -/
theorem paramCliqueCNF_cnfSize_le {n : Nat} (G : AdjGraph n) (k : Nat) :
    cnfSize (paramCliqueCNF G k) ≤ k * (n + 1) + 3 * k * n * n + 3 * k * k * n * n := by
  have htot : cnfSize ((List.finRange k).map (cliqueTotalityClause n k)) ≤ k * (n + 1) := by
    refine Nat.le_trans (cnfSize_le_of_clause_len _ n fun c hc => ?_) ?_
    · rcases List.mem_map.mp hc with ⟨p, _, rfl⟩
      simp [cliqueTotalityClause]
    · simp [List.length_finRange]
  have hintra : cnfSize (cliqueIntraSlotClauses n k) ≤ 3 * k * n * n := by
    refine Nat.le_trans (cnfSize_le_of_clause_len _ 2 fun c hc => ?_) ?_
    · rcases List.mem_flatMap.mp hc with ⟨p, _, hc1⟩
      rcases List.mem_flatMap.mp hc1 with ⟨v₁, _, hc2⟩
      rcases List.mem_filterMap.mp hc2 with ⟨v₂, _, hc3⟩
      by_cases hne : v₁ ≠ v₂
      · simp [hne] at hc3; subst hc3; simp
      · simp [hne] at hc3
    · have hlen : (cliqueIntraSlotClauses n k).length ≤ k * n * n := by
        unfold cliqueIntraSlotClauses
        refine Nat.le_trans (list_flatMap_length_le _ _ (n * n) fun p _ => ?_) ?_
        · refine Nat.le_trans (list_flatMap_length_le _ _ n fun v₁ _ => ?_) ?_
          · exact Nat.le_trans (list_filterMap_length_le _ _) (by simp)
          · simp [List.length_finRange]
        · simp [List.length_finRange, Nat.mul_assoc]
      calc (cliqueIntraSlotClauses n k).length * (2 + 1) ≤ (k * n * n) * 3 :=
            Nat.mul_le_mul_right 3 hlen
        _ = 3 * k * n * n := by ring
  have hedge : cnfSize (cliqueEdgeClauses G k) ≤ 3 * k * k * n * n := by
    refine Nat.le_trans (cnfSize_le_of_clause_len _ 2 fun c hc => ?_) ?_
    · rcases List.mem_flatMap.mp hc with ⟨p₁, _, hc1⟩
      rcases List.mem_flatMap.mp hc1 with ⟨p₂, _, hc2⟩
      rcases List.mem_flatMap.mp hc2 with ⟨v₁, _, hc3⟩
      rcases List.mem_filterMap.mp hc3 with ⟨v₂, _, hc4⟩
      by_cases hcond : p₁ ≠ p₂ ∧ G.adj v₁ v₂ = false
      · simp [hcond] at hc4; subst hc4; simp
      · simp [hcond] at hc4
    · have hlen : (cliqueEdgeClauses G k).length ≤ k * k * n * n := by
        unfold cliqueEdgeClauses
        refine Nat.le_trans (list_flatMap_length_le _ _ (k * n * n) fun p₁ _ => ?_) ?_
        · refine Nat.le_trans (list_flatMap_length_le _ _ (n * n) fun p₂ _ => ?_) ?_
          · refine Nat.le_trans (list_flatMap_length_le _ _ n fun v₁ _ => ?_) ?_
            · exact Nat.le_trans (list_filterMap_length_le _ _) (by simp)
            · simp [List.length_finRange]
          · simp [List.length_finRange, Nat.mul_assoc]
        · simp [List.length_finRange, Nat.mul_assoc]
      calc (cliqueEdgeClauses G k).length * (2 + 1) ≤ (k * k * n * n) * 3 :=
            Nat.mul_le_mul_right 3 hlen
        _ = 3 * k * k * n * n := by ring
  have hcnfApp : ∀ F₁ F₂ : CNF (cliqueVars n k),
      cnfSize (F₁ ++ F₂) = cnfSize F₁ + cnfSize F₂ := by
    intro F₁ F₂
    induction F₁ with
    | nil => simp [cnfSize]
    | cons c cs ih =>
        simp only [List.cons_append, cnfSize, ih]
        omega
  unfold paramCliqueCNF
  rw [hcnfApp, hcnfApp]
  omega

/-- Whenever `G` has no `k`-clique, `paramCliqueCNF G k` is unsatisfiable. -/
theorem paramCliqueCNF_unsat_of_no_clique {n : Nat} (G : AdjGraph n) (k : Nat)
    (hno : ¬ HasKClique G k) : (paramCliqueCNF G k).Unsatisfiable := by
  intro α
  by_contra hnot
  have hev : (paramCliqueCNF G k).eval α = true := Bool.eq_true_of_not_eq_false hnot
  rw [CNF.eval_eq_true_iff] at hev
  have hwitness : ∀ p : Fin k, ∃ v : Fin n, α (cliqueVar n k p v) = true := by
    intro p
    have hcl := hev (cliqueTotalityClause n k p) (cliqueTotalityClause_mem G k p)
    rw [Clause.eval_eq_true_iff] at hcl
    rcases hcl with ⟨l, hmem, hlit⟩
    rcases List.mem_map.mp hmem with ⟨v, _, rfl⟩
    exact ⟨v, by simpa [Lit.eval] using hlit⟩
  let f : Fin k → Fin n := fun p => Classical.choose (hwitness p)
  have hf : ∀ p : Fin k, α (cliqueVar n k p (f p)) = true :=
    fun p => Classical.choose_spec (hwitness p)
  exfalso
  apply hno
  refine ⟨f, ?_, ?_⟩
  · intro p₁ p₂ hfeq
    by_contra hpne
    have hpair := hev [Lit.mk (cliqueVar n k p₁ (f p₁)) false, Lit.mk (cliqueVar n k p₂ (f p₂)) false]
      (cliqueEdgePair_mem G k hpne (by rw [hfeq, G.irrefl]))
    simp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false] at hpair
    rw [hf p₁, hf p₂] at hpair
    cases hpair
  · intro p₁ p₂ hpne
    by_contra hnot
    have hadjF : G.adj (f p₁) (f p₂) = false := Bool.eq_false_iff.mpr hnot
    have hpair := hev [Lit.mk (cliqueVar n k p₁ (f p₁)) false, Lit.mk (cliqueVar n k p₂ (f p₂)) false]
      (cliqueEdgePair_mem G k hpne hadjF)
    simp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false] at hpair
    rw [hf p₁, hf p₂] at hpair
    cases hpair

/-- Unsatisfiability of the Turán `(k - 1)`-partite `k`-clique CNF for `2 ≤ k`. -/
theorem turanClique_unsat (n k : Nat) (hk : 2 ≤ k) :
    (paramCliqueCNF (turanGraph n (k - 1)) k).Unsatisfiable :=
  paramCliqueCNF_unsat_of_no_clique (turanGraph n (k - 1)) k (turanGraph_no_clique hk)

/-! ## Section 2: Weighted Game Lower Bounds for `paramCliqueCNF (turanGraph n (k - 1)) k` -/

/-- Color class `v % (k - 1)` of a vertex `v : Fin n` in the Turán `(k - 1)`-partite graph. -/
def cliqueColor {n k : Nat} (hk : 2 ≤ k) (v : Fin n) : Fin (k - 1) :=
  ⟨v.val % (k - 1), Nat.mod_lt _ (by omega)⟩

/-- Canonical injective representative vertex `q * (k - 1) + c` inside color class `c`
for block row `q : Fin (n / (k - 1))`. -/
def turanGridVertex {n k : Nat} (hk : 2 ≤ k)
    (q : Fin (n / (k - 1))) (c : Fin (k - 1)) : Fin n :=
  ⟨q.val * (k - 1) + c.val, by
    have hk1 : 0 < k - 1 := by omega
    have hq : q.val + 1 ≤ n / (k - 1) := q.isLt
    have hmul : (q.val + 1) * (k - 1) ≤ (n / (k - 1)) * (k - 1) :=
      Nat.mul_le_mul_right (k - 1) hq
    have hdiv : (n / (k - 1)) * (k - 1) ≤ n := Nat.div_mul_le_self n (k - 1)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hc : c.val < k - 1 := c.isLt
    omega⟩

/-- Color of `turanGridVertex hk q c` is `c`. -/
theorem cliqueColor_turanGridVertex {n k : Nat} (hk : 2 ≤ k)
    (q : Fin (n / (k - 1))) (c : Fin (k - 1)) :
    cliqueColor hk (turanGridVertex hk q c) = c := by
  apply Fin.ext
  dsimp [cliqueColor, turanGridVertex]
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.isLt]

/-- Injectivity of `turanGridVertex hk` in `(q, c)`. -/
theorem turanGridVertex_injective {n k : Nat} (hk : 2 ≤ k)
    {q₁ q₂ : Fin (n / (k - 1))} {c₁ c₂ : Fin (k - 1)}
    (h : turanGridVertex hk q₁ c₁ = turanGridVertex hk q₂ c₂) : q₁ = q₂ ∧ c₁ = c₂ := by
  have hc : c₁ = c₂ := by
    have h1 := congrArg (cliqueColor hk) h
    simpa [cliqueColor_turanGridVertex] using h1
  subst hc
  have hv := congrArg Fin.val h
  dsimp [turanGridVertex] at hv
  have hk1 : 0 < k - 1 := by omega
  have hq : q₁.val = q₂.val := by
    have hp : q₁.val * (k - 1) = q₂.val * (k - 1) := by omega
    exact Nat.eq_of_mul_eq_mul_right hk1 hp
  exact ⟨Fin.ext hq, rfl⟩

/-- Whether slot `p` has already been matched (`some true`) under partial assignment `ρ`. -/
def cliqueSlotMatched (n k : Nat) (ρ : PartialAssign (cliqueVars n k)) (p : Fin k) : Bool :=
  (List.finRange n).any fun v => ρ (cliqueVar n k p v) == some true

/-- Whether Turán color class `c` is already occupied (`some true`) by some slot under `ρ`. -/
def cliqueColorTaken {n k : Nat} (hk : 2 ≤ k) (ρ : PartialAssign (cliqueVars n k))
    (c : Fin (k - 1)) : Bool :=
  (List.finRange k).any fun p =>
    (List.finRange n).any fun v =>
      decide (cliqueColor hk v = c) && (ρ (cliqueVar n k p v) == some true)

/-- Number of free rows `q : Fin (n / (k - 1))` in slot `p` that have not been falsified on any
currently untaken color class `c`. -/
def cliqueFreeRowCount {n k : Nat} (hk : 2 ≤ k) (ρ : PartialAssign (cliqueVars n k))
    (p : Fin k) : Nat :=
  (List.finRange (n / (k - 1))).countP fun q =>
    (List.finRange (k - 1)).all fun c =>
      cliqueColorTaken hk ρ c ||
        !(ρ (cliqueVar n k p (turanGridVertex hk q c)) == some false)

/-- Number of matched clique slots under `ρ`. -/
def cliqueMatchedCount (n k : Nat) (ρ : PartialAssign (cliqueVars n k)) : Nat :=
  (List.finRange k).countP (cliqueSlotMatched n k ρ)

/-- Delayer invariant for `paramCliqueCNF (turanGraph n (k - 1)) k`: every slot has at most one
`true` vertex, and every Turán color class is chosen by at most one slot-vertex pair. -/
def CliqueGood {n k : Nat} (hk : 2 ≤ k) (ρ : PartialAssign (cliqueVars n k)) : Prop :=
  (∀ p : Fin k, ∀ v₁ v₂ : Fin n,
    ρ (cliqueVar n k p v₁) = some true → ρ (cliqueVar n k p v₂) = some true → v₁ = v₂) ∧
  (∀ p₁ p₂ : Fin k, ∀ v₁ v₂ : Fin n,
    cliqueColor hk v₁ = cliqueColor hk v₂ →
    ρ (cliqueVar n k p₁ v₁) = some true → ρ (cliqueVar n k p₂ v₂) = some true →
    p₁ = p₂ ∧ v₁ = v₂)

/-- Delayer mass function: product of `cliqueFreeRowCount` across all unmatched slots. -/
def cliqueMass {n k : Nat} (hk : 2 ≤ k) (ρ : PartialAssign (cliqueVars n k)) : Nat :=
  listProdNat (((List.finRange k).filter fun p => !cliqueSlotMatched n k ρ p).map
    (cliqueFreeRowCount hk ρ))

/-- The number of occupied Turán color classes is bounded by `cliqueMatchedCount n k ρ`. -/
theorem cliqueColorTaken_count_le_matchedCount {n k : Nat} (hk : 2 ≤ k)
    {ρ : PartialAssign (cliqueVars n k)} (hgood : CliqueGood hk ρ) :
    (List.finRange (k - 1)).countP (cliqueColorTaken hk ρ) ≤ cliqueMatchedCount n k ρ := by
  let f : Fin (k - 1) → Fin k := fun c =>
    if hc : cliqueColorTaken hk ρ c = true then
      Classical.choose ((List.any_eq_true.mp hc))
    else ⟨0, by omega⟩
  have hf_eq : ∀ c (hct : cliqueColorTaken hk ρ c = true),
      f c = Classical.choose (List.any_eq_true.mp hct) := by
    intro c hct
    dsimp only [f]
    split_ifs
    rfl
  have hf_mem : ∀ c ∈ List.finRange (k - 1), cliqueColorTaken hk ρ c = true →
      f c ∈ List.finRange k ∧ cliqueSlotMatched n k ρ (f c) = true := by
    intro c _ hct
    have hspec := Classical.choose_spec (List.any_eq_true.mp hct)
    have hp_true : cliqueSlotMatched n k ρ (f c) = true := by
      rw [hf_eq c hct, cliqueSlotMatched, List.any_eq_true]
      rcases List.any_eq_true.mp hspec.2 with ⟨v, hv, hbv⟩
      exact ⟨v, hv, (Bool.and_eq_true _ _).mp hbv |>.2⟩
    exact ⟨List.mem_finRange _, hp_true⟩
  have hf_inj : ∀ c₁ ∈ List.finRange (k - 1), cliqueColorTaken hk ρ c₁ = true →
      ∀ c₂ ∈ List.finRange (k - 1), cliqueColorTaken hk ρ c₂ = true →
      f c₁ = f c₂ → c₁ = c₂ := by
    intro c₁ _ hc₁t c₂ _ hc₂t heq
    have hspec₁ := Classical.choose_spec (List.any_eq_true.mp hc₁t)
    have hspec₂ := Classical.choose_spec (List.any_eq_true.mp hc₂t)
    rcases List.any_eq_true.mp hspec₁.2 with ⟨v₁, _, hbv₁⟩
    rcases List.any_eq_true.mp hspec₂.2 with ⟨v₂, _, hbv₂⟩
    have hcol₁ : cliqueColor hk v₁ = c₁ := of_decide_eq_true ((Bool.and_eq_true _ _).mp hbv₁).1
    have hcol₂ : cliqueColor hk v₂ = c₂ := of_decide_eq_true ((Bool.and_eq_true _ _).mp hbv₂).1
    have ht₁ : ρ (cliqueVar n k (f c₁) v₁) = some true := by
      have htmp := ((Bool.and_eq_true _ _).mp hbv₁).2
      simpa [hf_eq c₁ hc₁t] using htmp
    have ht₂ : ρ (cliqueVar n k (f c₂) v₂) = some true := by
      have htmp := ((Bool.and_eq_true _ _).mp hbv₂).2
      simpa [hf_eq c₂ hc₂t] using htmp
    rw [← heq] at ht₂
    have hv := hgood.1 (f c₁) v₁ v₂ ht₁ ht₂
    rw [← hcol₁, ← hcol₂, hv]
  exact countP_le_of_inj_image (List.finRange (k - 1)) (List.finRange k)
    (cliqueColorTaken hk ρ) (cliqueSlotMatched n k ρ) f (List.nodup_finRange _) hf_mem hf_inj

/-- Every good partial assignment sets at most `k` variables to `some true`. -/
theorem clique_listWeight_le {n k : Nat} (hk : 2 ≤ k)
    {ρ : PartialAssign (cliqueVars n k)} (hgood : CliqueGood hk ρ) :
    listWeight (partialTrueAssign ρ) ≤ k := by
  rw [listWeight]
  let slotOf : Fin (cliqueVars n k) → Fin k := fun w =>
    Classical.choose (cliqueVar_surjective w)
  let pred : Fin (cliqueVars n k) → Bool := fun w => partialTrueAssign ρ w == true
  have hmem : ∀ w ∈ List.finRange (cliqueVars n k), pred w = true →
      slotOf w ∈ List.finRange k ∧ (fun _ : Fin k => true) (slotOf w) = true :=
    fun w _ _ => ⟨List.mem_finRange _, rfl⟩
  have hinj : ∀ w₁ ∈ List.finRange (cliqueVars n k), pred w₁ = true →
      ∀ w₂ ∈ List.finRange (cliqueVars n k), pred w₂ = true →
      slotOf w₁ = slotOf w₂ → w₁ = w₂ := by
    intro w₁ _ hw₁ w₂ _ hw₂ heq
    have hspec₁ := Classical.choose_spec (cliqueVar_surjective w₁)
    have hspec₂ := Classical.choose_spec (cliqueVar_surjective w₂)
    rcases hspec₁ with ⟨v₁, hv₁⟩
    rcases hspec₂ with ⟨v₂, hv₂⟩
    have hp₁ : ρ (cliqueVar n k (slotOf w₁) v₁) = some true := by
      dsimp [pred, partialTrueAssign] at hw₁
      cases hval : ρ w₁ with
      | none => simp [hval] at hw₁
      | some b => cases b <;> simp [hval] at hw₁; rw [hv₁, hval]
    have hp₂ : ρ (cliqueVar n k (slotOf w₂) v₂) = some true := by
      dsimp [pred, partialTrueAssign] at hw₂
      cases hval : ρ w₂ with
      | none => simp [hval] at hw₂
      | some b => cases b <;> simp [hval] at hw₂; rw [hv₂, hval]
    rw [← heq] at hp₂
    have hv12 := hgood.1 (slotOf w₁) v₁ v₂ hp₁ hp₂
    calc w₁ = cliqueVar n k (slotOf w₁) v₁ := hv₁.symm
      _ = cliqueVar n k (slotOf w₂) v₂ := by rw [heq, hv12]
      _ = w₂ := hv₂
  have hle := countP_le_of_inj_image (List.finRange (cliqueVars n k)) (List.finRange k)
    pred (fun _ => true) slotOf (List.nodup_finRange _) hmem hinj
  simpa [pred, List.length_finRange] using hle

/-- Every unmatched slot has `cliqueFreeRowCount ≤ n / (k - 1)`. -/
theorem cliqueFreeRowCount_le {n k : Nat} (hk : 2 ≤ k)
    (ρ : PartialAssign (cliqueVars n k)) (p : Fin k) :
    cliqueFreeRowCount hk ρ p ≤ n / (k - 1) := by
  unfold cliqueFreeRowCount
  exact Nat.le_trans List.countP_le_length (by simp)

/-- Upper bound `cliqueMass hk ρ ≤ (n / (k - 1)) ^ (k - cliqueMatchedCount n k ρ)`. -/
theorem cliqueMass_le_pow {n k : Nat} (hk : 2 ≤ k)
    (ρ : PartialAssign (cliqueVars n k)) :
    cliqueMass hk ρ ≤ (n / (k - 1)) ^ (k - cliqueMatchedCount n k ρ) := by
  unfold cliqueMass
  have hle : listProdNat (((List.finRange k).filter fun p => !cliqueSlotMatched n k ρ p).map
        (cliqueFreeRowCount hk ρ)) ≤
      listProdNat (((List.finRange k).filter fun p => !cliqueSlotMatched n k ρ p).map
        (fun _ => n / (k - 1))) :=
    listProdNat_map_le _ _ _ fun p _ => cliqueFreeRowCount_le hk ρ p
  rw [listProdNat_map_const, ← List.countP_eq_length_filter] at hle
  have hsum := list_countP_add_not (List.finRange k) (cliqueSlotMatched n k ρ)
  have hlen : (List.finRange k).length = k := List.length_finRange
  have hcnt : (List.finRange k).countP (fun p => !cliqueSlotMatched n k ρ p) =
      k - cliqueMatchedCount n k ρ := by
    unfold cliqueMatchedCount
    omega
  rwa [hcnt] at hle

/-- Weighted Prover–Delayer strategy for `paramCliqueCNF (turanGraph n (k - 1)) k` with
scaling factor `m = n / (k - 1)` whenever `2 ≤ k` and `1 ≤ n / (k - 1)`. -/
def turanClique_weighted_delayer (n k : Nat) (hk : 2 ≤ k) (hm : 1 ≤ n / (k - 1)) :
    DMRWeightedDelayer (paramCliqueCNF (turanGraph n (k - 1)) k) k (n / (k - 1)) where
  State := PartialAssign (cliqueVars n k)
  assignOf := id
  mass := cliqueMass hk
  Inv := CliqueGood hk
  scale_pos := by omega
  weight_ok := fun _ hgood _ => clique_listWeight_le hk hgood
  no_falsified := by
    intro ρ hgood hmass
    have hbound : n / (k - 1) < (n / (k - 1)) ^ (k - cliqueMatchedCount n k ρ) :=
      Nat.lt_of_lt_of_le hmass (cliqueMass_le_pow hk ρ)
    have hk_matched : cliqueMatchedCount n k ρ < k - 1 := by
      by_contra hge
      have hsub : k - cliqueMatchedCount n k ρ ≤ 1 := by omega
      have hpow : (n / (k - 1)) ^ (k - cliqueMatchedCount n k ρ) ≤ (n / (k - 1)) ^ 1 :=
        Nat.pow_le_pow_right hm hsub
      rw [Nat.pow_one] at hpow
      omega
    have htakenLt : (List.finRange (k - 1)).countP (cliqueColorTaken hk ρ) < k - 1 :=
      Nat.lt_of_le_of_lt (cliqueColorTaken_count_le_matchedCount hk hgood) hk_matched
    have hexC : ∃ c₀ : Fin (k - 1), cliqueColorTaken hk ρ c₀ = false := by
      by_contra hall
      push Not at hall
      have hfull : (List.finRange (k - 1)).countP (cliqueColorTaken hk ρ) = k - 1 := by
        rw [List.countP_eq_length.mpr fun c _ => Bool.eq_true_of_not_eq_false (hall c),
          List.length_finRange]
      omega
    rcases hexC with ⟨c₀, hc₀Free⟩
    by_contra hfal
    rw [Bool.not_eq_false, CNF.hasFalsifiedClause, List.any_eq_true] at hfal
    rcases hfal with ⟨c, hcMem, hcFal⟩
    rcases List.mem_append.mp hcMem with hleft | hedge
    · rcases List.mem_append.mp hleft with htot | hintra
      · rcases List.mem_map.mp htot with ⟨p, _, rfl⟩
        have hposFree : 0 < cliqueFreeRowCount hk ρ p := by
          by_cases hmatch : cliqueSlotMatched n k ρ p = true
          · rw [cliqueSlotMatched, List.any_eq_true] at hmatch
            rcases hmatch with ⟨v, hv, hbv⟩
            have hcFalse := hcFal
            rw [Clause.falsifiedBy, List.all_eq_true] at hcFalse
            have hlit := hcFalse (Lit.mk (cliqueVar n k p v) true)
              (List.mem_map.mpr ⟨v, hv, rfl⟩)
            simp only [Lit.falsifiedBy, Bool.not_true] at hlit
            dsimp only [id] at hlit
            have ht : ρ (cliqueVar n k p v) = some true := beq_iff_eq.mp hbv
            have hf : ρ (cliqueVar n k p v) = some false := beq_iff_eq.mp hlit
            rw [ht] at hf; cases hf
          · have hpmem : p ∈ (List.finRange k).filter (fun p => !cliqueSlotMatched n k ρ p) := by
              rw [List.mem_filter]
              exact ⟨List.mem_finRange _, by simp [hmatch]⟩
            have hposMass : 0 < cliqueMass hk ρ := by omega
            unfold cliqueMass at hposMass
            exact pos_of_listProdNat_map_pos _ (cliqueFreeRowCount hk ρ) hposMass hpmem
        have hexQ : ∃ q : Fin (n / (k - 1)),
            (List.finRange (k - 1)).all (fun col => cliqueColorTaken hk ρ col ||
              !(ρ (cliqueVar n k p (turanGridVertex hk q col)) == some false)) = true := by
          by_contra hnone
          push Not at hnone
          have hzero : cliqueFreeRowCount hk ρ p = 0 := by
            unfold cliqueFreeRowCount
            rw [List.countP_eq_zero]
            exact fun q _ => hnone q
          omega
        rcases hexQ with ⟨q, hq⟩
        rw [List.all_eq_true] at hq
        have hqc₀ := hq c₀ (List.mem_finRange c₀)
        rw [hc₀Free, Bool.false_or, Bool.not_eq_true'] at hqc₀
        rw [Clause.falsifiedBy, List.all_eq_true] at hcFal
        have hlit := hcFal (Lit.mk (cliqueVar n k p (turanGridVertex hk q c₀)) true)
          (List.mem_map.mpr ⟨turanGridVertex hk q c₀, List.mem_finRange _, rfl⟩)
        simp only [Lit.falsifiedBy, Bool.not_true] at hlit
        dsimp only [id] at hlit
        rw [hlit] at hqc₀
        cases hqc₀
      · rcases List.mem_flatMap.mp hintra with ⟨p, _, hc1⟩
        rcases List.mem_flatMap.mp hc1 with ⟨v₁, _, hc2⟩
        rcases List.mem_filterMap.mp hc2 with ⟨v₂, _, hc3⟩
        by_cases hne : v₁ ≠ v₂
        · simp [hne] at hc3; subst hc3
          rw [Clause.falsifiedBy, List.all_eq_true] at hcFal
          have h1 : ρ (cliqueVar n k p v₁) = some true := by
            have hc1 := hcFal (Lit.mk (cliqueVar n k p v₁) false) (by simp)
            simp only [Lit.falsifiedBy] at hc1
            exact beq_iff_eq.mp hc1
          have h2 : ρ (cliqueVar n k p v₂) = some true := by
            have hc2 := hcFal (Lit.mk (cliqueVar n k p v₂) false) (by simp)
            simp only [Lit.falsifiedBy] at hc2
            exact beq_iff_eq.mp hc2
          exact hne (hgood.1 p v₁ v₂ h1 h2)
        · simp [hne] at hc3
    · rcases List.mem_flatMap.mp hedge with ⟨p₁, _, hc1⟩
      rcases List.mem_flatMap.mp hc1 with ⟨p₂, _, hc2⟩
      rcases List.mem_flatMap.mp hc2 with ⟨v₁, _, hc3⟩
      rcases List.mem_filterMap.mp hc3 with ⟨v₂, _, hc4⟩
      by_cases hcond : p₁ ≠ p₂ ∧ (turanGraph n (k - 1)).adj v₁ v₂ = false
      · simp [hcond] at hc4; subst hc4
        rw [Clause.falsifiedBy, List.all_eq_true] at hcFal
        have h1 : ρ (cliqueVar n k p₁ v₁) = some true := by
          have hc1 := hcFal (Lit.mk (cliqueVar n k p₁ v₁) false) (by simp)
          simp only [Lit.falsifiedBy] at hc1
          exact beq_iff_eq.mp hc1
        have h2 : ρ (cliqueVar n k p₂ v₂) = some true := by
          have hc2 := hcFal (Lit.mk (cliqueVar n k p₂ v₂) false) (by simp)
          simp only [Lit.falsifiedBy] at hc2
          exact beq_iff_eq.mp hc2
        have hcol : cliqueColor hk v₁ = cliqueColor hk v₂ := by
          apply Fin.ext
          have hadj := hcond.2
          simp [turanGraph] at hadj
          exact hadj
        exact hcond.1 (hgood.2 p₁ p₂ v₁ v₂ hcol h1 h2).1
      · simp [hcond] at hc4
  move := by
    intro ρ hgood hmass w hwNone
    rcases cliqueVar_surjective w with ⟨p, v, hpw⟩
    have hwv : ρ (cliqueVar n k p v) = none := by rw [hpw]; exact hwNone
    let c := cliqueColor hk v
    by_cases hCantTrue : cliqueSlotMatched n k ρ p = true ∨ cliqueColorTaken hk ρ c = true
    · refine Or.inl ⟨assignSet ρ w false, ?_, rfl, ?_⟩
      · refine ⟨fun p' v₁ v₂ h1 h2 => ?_, fun p₁ p₂ v₁ v₂ hcol h1 h2 => ?_⟩
        · have h1' : ρ (cliqueVar n k p' v₁) = some true := by
            by_cases he : cliqueVar n k p' v₁ = w
            · rw [he] at h1; simp [assignSet] at h1
            · simpa [he] using h1
          have h2' : ρ (cliqueVar n k p' v₂) = some true := by
            by_cases he : cliqueVar n k p' v₂ = w
            · rw [he] at h2; simp [assignSet] at h2
            · simpa [he] using h2
          exact hgood.1 p' v₁ v₂ h1' h2'
        · have h1' : ρ (cliqueVar n k p₁ v₁) = some true := by
            by_cases he : cliqueVar n k p₁ v₁ = w
            · rw [he] at h1; simp [assignSet] at h1
            · simpa [he] using h1
          have h2' : ρ (cliqueVar n k p₂ v₂) = some true := by
            by_cases he : cliqueVar n k p₂ v₂ = w
            · rw [he] at h2; simp [assignSet] at h2
            · simpa [he] using h2
          exact hgood.2 p₁ p₂ v₁ v₂ hcol h1' h2'
      · let ρ₀ := assignSet ρ w false
        have hslotEq : ∀ p', cliqueSlotMatched n k ρ₀ p' = cliqueSlotMatched n k ρ p' := by
          intro p'
          unfold cliqueSlotMatched
          congr 1; funext u
          by_cases he : cliqueVar n k p' u = w
          · have hfalse : ρ₀ (cliqueVar n k p' u) = some false := by simp [ρ₀, he]
            have hnone : ρ (cliqueVar n k p' u) = none := by rw [he]; exact hwNone
            simp [hfalse, hnone]
          · simp [ρ₀, he]
        have hcolEq : ∀ c', cliqueColorTaken hk ρ₀ c' = cliqueColorTaken hk ρ c' := by
          intro c'
          unfold cliqueColorTaken
          congr 1; funext p'; congr 1; funext u
          by_cases he : cliqueVar n k p' u = w
          · have hfalse : ρ₀ (cliqueVar n k p' u) = some false := by simp [ρ₀, he]
            have hnone : ρ (cliqueVar n k p' u) = none := by rw [he]; exact hwNone
            simp [hfalse, hnone]
          · simp [ρ₀, he]
        have hlistEq :
            (List.finRange k).filter (fun p' => !cliqueSlotMatched n k ρ₀ p') =
            (List.finRange k).filter (fun p' => !cliqueSlotMatched n k ρ p') := by
          congr 1; funext p'; rw [hslotEq p']
        change cliqueMass hk ρ ≤ cliqueMass hk ρ₀
        unfold cliqueMass
        rw [hlistEq]
        refine listProdNat_map_le _ _ _ fun p' hp' => ?_
        have hp'Unm : cliqueSlotMatched n k ρ p' = false := by
          simpa using (List.mem_filter.mp hp').2
        unfold cliqueFreeRowCount
        refine Nat.le_of_eq ?_
        refine List.countP_congr fun q _ => ?_
        have hbool :
            ((List.finRange (k - 1)).all fun c =>
              cliqueColorTaken hk ρ c ||
                !(ρ (cliqueVar n k p' (turanGridVertex hk q c)) == some false)) =
            ((List.finRange (k - 1)).all fun c =>
              cliqueColorTaken hk ρ₀ c ||
                !(ρ₀ (cliqueVar n k p' (turanGridVertex hk q c)) == some false)) := by
          refine congrArg (List.finRange (k - 1)).all (funext fun col => ?_)
          rw [hcolEq col]
          by_cases he : cliqueVar n k p' (turanGridVertex hk q col) = w
          · rw [← hpw] at he
            rcases cliqueVar_injective he with ⟨rfl, hv⟩
            rcases hCantTrue with hmatch | htaken
            · rw [hmatch] at hp'Unm; cases hp'Unm
            · have hcolC : col = c := by
                have h1 := congrArg (cliqueColor hk) hv
                rwa [cliqueColor_turanGridVertex] at h1
              subst hcolC
              rw [htaken]; simp
          · simp [ρ₀, he]
        rw [hbool]
    · push Not at hCantTrue
      rcases hCantTrue with ⟨hpUnm, hcFree⟩
      have hpUnmF : cliqueSlotMatched n k ρ p = false := Bool.eq_false_iff.mpr hpUnm
      have hcFreeF : cliqueColorTaken hk ρ c = false := Bool.eq_false_iff.mpr hcFree
      by_cases hgrid : (n / (k - 1)) * (k - 1) ≤ v.val
      · refine Or.inl ⟨assignSet ρ w false, ?_, rfl, ?_⟩
        · refine ⟨fun p' v₁ v₂ h1 h2 => ?_, fun p₁ p₂ v₁ v₂ hcol h1 h2 => ?_⟩
          · have h1' : ρ (cliqueVar n k p' v₁) = some true := by
              by_cases he : cliqueVar n k p' v₁ = w
              · rw [he] at h1; simp [assignSet] at h1
              · simpa [he] using h1
            have h2' : ρ (cliqueVar n k p' v₂) = some true := by
              by_cases he : cliqueVar n k p' v₂ = w
              · rw [he] at h2; simp [assignSet] at h2
              · simpa [he] using h2
            exact hgood.1 p' v₁ v₂ h1' h2'
          · have h1' : ρ (cliqueVar n k p₁ v₁) = some true := by
              by_cases he : cliqueVar n k p₁ v₁ = w
              · rw [he] at h1; simp [assignSet] at h1
              · simpa [he] using h1
            have h2' : ρ (cliqueVar n k p₂ v₂) = some true := by
              by_cases he : cliqueVar n k p₂ v₂ = w
              · rw [he] at h2; simp [assignSet] at h2
              · simpa [he] using h2
            exact hgood.2 p₁ p₂ v₁ v₂ hcol h1' h2'
        · let ρ₀ := assignSet ρ w false
          have hslotEq : ∀ p', cliqueSlotMatched n k ρ₀ p' = cliqueSlotMatched n k ρ p' := by
            intro p'
            unfold cliqueSlotMatched
            congr 1; funext u
            by_cases he : cliqueVar n k p' u = w
            · have hfalse : ρ₀ (cliqueVar n k p' u) = some false := by simp [ρ₀, he]
              have hnone : ρ (cliqueVar n k p' u) = none := by rw [he]; exact hwNone
              simp [hfalse, hnone]
            · simp [ρ₀, he]
          have hcolEq : ∀ c', cliqueColorTaken hk ρ₀ c' = cliqueColorTaken hk ρ c' := by
            intro c'
            unfold cliqueColorTaken
            congr 1; funext p'; congr 1; funext u
            by_cases he : cliqueVar n k p' u = w
            · have hfalse : ρ₀ (cliqueVar n k p' u) = some false := by simp [ρ₀, he]
              have hnone : ρ (cliqueVar n k p' u) = none := by rw [he]; exact hwNone
              simp [hfalse, hnone]
            · simp [ρ₀, he]
          have hlistEq :
              (List.finRange k).filter (fun p' => !cliqueSlotMatched n k ρ₀ p') =
              (List.finRange k).filter (fun p' => !cliqueSlotMatched n k ρ p') := by
            congr 1; funext p'; rw [hslotEq p']
          change cliqueMass hk ρ ≤ cliqueMass hk ρ₀
          unfold cliqueMass
          rw [hlistEq]
          refine listProdNat_map_le _ _ _ fun p' _ => ?_
          unfold cliqueFreeRowCount
          refine Nat.le_of_eq (List.countP_congr fun q _ => ?_)
          have hbool :
              ((List.finRange (k - 1)).all fun col =>
                cliqueColorTaken hk ρ col ||
                  !(ρ (cliqueVar n k p' (turanGridVertex hk q col)) == some false)) =
              ((List.finRange (k - 1)).all fun col =>
                cliqueColorTaken hk ρ₀ col ||
                  !(ρ₀ (cliqueVar n k p' (turanGridVertex hk q col)) == some false)) := by
            refine congrArg (List.finRange (k - 1)).all (funext fun col => ?_)
            rw [hcolEq col]
            have hne : cliqueVar n k p' (turanGridVertex hk q col) ≠ w := by
              intro he
              rw [← hpw] at he
              rcases cliqueVar_injective he with ⟨_, hv⟩
              have hvlt : v.val < (n / (k - 1)) * (k - 1) := by
                rw [← hv]
                dsimp [turanGridVertex]
                have hq1 : q.val + 1 ≤ n / (k - 1) := q.isLt
                have hmul : (q.val + 1) * (k - 1) ≤ (n / (k - 1)) * (k - 1) :=
                  Nat.mul_le_mul_right (k - 1) hq1
                rw [Nat.add_mul, Nat.one_mul] at hmul
                have hc1 : col.val < k - 1 := col.isLt
                omega
              omega
            simp [ρ₀, hne]
          rw [hbool]
      · have hqLt : v.val / (k - 1) < n / (k - 1) := by
          have hvlt : v.val < (n / (k - 1)) * (k - 1) := by omega
          exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        let q₀ : Fin (n / (k - 1)) := ⟨v.val / (k - 1), hqLt⟩
        have hv_eq_grid : v = turanGridVertex hk q₀ c := by
          apply Fin.ext
          dsimp [turanGridVertex, q₀, c]
          calc v.val = (k - 1) * (v.val / (k - 1)) + v.val % (k - 1) :=
                (Nat.div_add_mod v.val (k - 1)).symm
            _ = (v.val / (k - 1)) * (k - 1) + v.val % (k - 1) := by rw [Nat.mul_comm]
        let ρ₀ := assignSet ρ w false
        let ρ₁ := assignSet ρ w true
        have hgood₀ : CliqueGood hk ρ₀ := by
          refine ⟨fun p' v₁ v₂ h1 h2 => ?_, fun p₁ p₂ v₁ v₂ hcol h1 h2 => ?_⟩
          · have h1' : ρ (cliqueVar n k p' v₁) = some true := by
              by_cases he : cliqueVar n k p' v₁ = w
              · rw [he] at h1; simp [ρ₀] at h1
              · simpa [ρ₀, he] using h1
            have h2' : ρ (cliqueVar n k p' v₂) = some true := by
              by_cases he : cliqueVar n k p' v₂ = w
              · rw [he] at h2; simp [ρ₀] at h2
              · simpa [ρ₀, he] using h2
            exact hgood.1 p' v₁ v₂ h1' h2'
          · have h1' : ρ (cliqueVar n k p₁ v₁) = some true := by
              by_cases he : cliqueVar n k p₁ v₁ = w
              · rw [he] at h1; simp [ρ₀] at h1
              · simpa [ρ₀, he] using h1
            have h2' : ρ (cliqueVar n k p₂ v₂) = some true := by
              by_cases he : cliqueVar n k p₂ v₂ = w
              · rw [he] at h2; simp [ρ₀] at h2
              · simpa [ρ₀, he] using h2
            exact hgood.2 p₁ p₂ v₁ v₂ hcol h1' h2'
        have hgood₁ : CliqueGood hk ρ₁ := by
          refine ⟨fun p' v₁ v₂ h1 h2 => ?_, fun p₁ p₂ v₁ v₂ hcol h1 h2 => ?_⟩
          · by_cases he1 : cliqueVar n k p' v₁ = w
            · rw [← hpw] at he1
              rcases cliqueVar_injective he1 with ⟨hpEq, hvEq⟩
              by_cases he2 : cliqueVar n k p' v₂ = w
              · rw [← hpw] at he2
                exact hvEq.trans (cliqueVar_injective he2).2.symm
              · have h2' : ρ (cliqueVar n k p' v₂) = some true := by simpa [ρ₁, he2] using h2
                exfalso
                have ht : cliqueSlotMatched n k ρ p = true :=
                  List.any_eq_true.mpr ⟨v₂, List.mem_finRange _, beq_iff_eq.mpr (hpEq ▸ h2')⟩
                rw [hpUnmF] at ht; cases ht
            · have h1' : ρ (cliqueVar n k p' v₁) = some true := by simpa [ρ₁, he1] using h1
              by_cases he2 : cliqueVar n k p' v₂ = w
              · rw [← hpw] at he2
                rcases cliqueVar_injective he2 with ⟨hpEq, _⟩
                exfalso
                have ht : cliqueSlotMatched n k ρ p = true :=
                  List.any_eq_true.mpr ⟨v₁, List.mem_finRange _, beq_iff_eq.mpr (hpEq ▸ h1')⟩
                rw [hpUnmF] at ht; cases ht
              · have h2' : ρ (cliqueVar n k p' v₂) = some true := by simpa [ρ₁, he2] using h2
                exact hgood.1 p' v₁ v₂ h1' h2'
          · by_cases he1 : cliqueVar n k p₁ v₁ = w
            · rw [← hpw] at he1
              rcases cliqueVar_injective he1 with ⟨hpEq1, hvEq1⟩
              by_cases he2 : cliqueVar n k p₂ v₂ = w
              · rw [← hpw] at he2
                rcases cliqueVar_injective he2 with ⟨hpEq2, hvEq2⟩
                exact ⟨hpEq1.trans hpEq2.symm, hvEq1.trans hvEq2.symm⟩
              · have h2' : ρ (cliqueVar n k p₂ v₂) = some true := by simpa [ρ₁, he2] using h2
                exfalso
                have hcolEqC : cliqueColor hk v₂ = c := by rw [← hcol, hvEq1]
                have hct : cliqueColorTaken hk ρ c = true := by
                  rw [cliqueColorTaken, List.any_eq_true]
                  exact ⟨p₂, List.mem_finRange _, List.any_eq_true.mpr
                    ⟨v₂, List.mem_finRange _, by simp [hcolEqC, h2']⟩⟩
                rw [hct] at hcFreeF
                cases hcFreeF
            · have h1' : ρ (cliqueVar n k p₁ v₁) = some true := by simpa [ρ₁, he1] using h1
              by_cases he2 : cliqueVar n k p₂ v₂ = w
              · rw [← hpw] at he2
                rcases cliqueVar_injective he2 with ⟨_, hvEq2⟩
                exfalso
                have hcolEqC : cliqueColor hk v₁ = c := by rw [hcol, hvEq2]
                have hct : cliqueColorTaken hk ρ c = true := by
                  rw [cliqueColorTaken, List.any_eq_true]
                  exact ⟨p₁, List.mem_finRange _, List.any_eq_true.mpr
                    ⟨v₁, List.mem_finRange _, by simp [hcolEqC, h1']⟩⟩
                rw [hct] at hcFreeF
                cases hcFreeF
              · have h2' : ρ (cliqueVar n k p₂ v₂) = some true := by simpa [ρ₁, he2] using h2
                exact hgood.2 p₁ p₂ v₁ v₂ hcol h1' h2'
        refine Or.inr (Or.inr ⟨ρ₀, ρ₁, hgood₀, hgood₁, rfl, rfl, ?_⟩)
        have hslotEq0 : ∀ p', cliqueSlotMatched n k ρ₀ p' = cliqueSlotMatched n k ρ p' := by
          intro p'
          unfold cliqueSlotMatched
          congr 1; funext u
          by_cases he : cliqueVar n k p' u = w
          · have hfalse : ρ₀ (cliqueVar n k p' u) = some false := by simp [ρ₀, he]
            have hnone : ρ (cliqueVar n k p' u) = none := by rw [he]; exact hwNone
            simp [hfalse, hnone]
          · simp [ρ₀, he]
        have hcolEq0 : ∀ c', cliqueColorTaken hk ρ₀ c' = cliqueColorTaken hk ρ c' := by
          intro c'
          unfold cliqueColorTaken
          congr 1; funext p'; congr 1; funext u
          by_cases he : cliqueVar n k p' u = w
          · have hfalse : ρ₀ (cliqueVar n k p' u) = some false := by simp [ρ₀, he]
            have hnone : ρ (cliqueVar n k p' u) = none := by rw [he]; exact hwNone
            simp [hfalse, hnone]
          · simp [ρ₀, he]
        have hlistEq0 :
            (List.finRange k).filter (fun p' => !cliqueSlotMatched n k ρ₀ p') =
            (List.finRange k).filter (fun p' => !cliqueSlotMatched n k ρ p') := by
          congr 1; funext p'; rw [hslotEq0 p']
        let unm := (List.finRange k).filter (fun p' => !cliqueSlotMatched n k ρ p')
        have hpInUnm : p ∈ unm := List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hpUnmF]⟩
        have hunmNd : unm.Nodup := (List.nodup_finRange k).filter _
        have hother0 : ∀ p' ∈ unm, p' ≠ p →
            cliqueFreeRowCount hk ρ p' ≤ cliqueFreeRowCount hk ρ₀ p' := by
          intro p' _ hne
          unfold cliqueFreeRowCount
          refine Nat.le_of_eq (List.countP_congr fun q _ => ?_)
          have hbool :
              ((List.finRange (k - 1)).all fun col =>
                cliqueColorTaken hk ρ col ||
                  !(ρ (cliqueVar n k p' (turanGridVertex hk q col)) == some false)) =
              ((List.finRange (k - 1)).all fun col =>
                cliqueColorTaken hk ρ₀ col ||
                  !(ρ₀ (cliqueVar n k p' (turanGridVertex hk q col)) == some false)) := by
            refine congrArg (List.finRange (k - 1)).all (funext fun col => ?_)
            rw [hcolEq0 col]
            have hvne : cliqueVar n k p' (turanGridVertex hk q col) ≠ w :=
              fun he => hne (by rw [← hpw] at he; exact (cliqueVar_injective he).1)
            simp [ρ₀, hvne]
          rw [hbool]
        have hself0 : cliqueFreeRowCount hk ρ p ≤ cliqueFreeRowCount hk ρ₀ p + 1 := by
          unfold cliqueFreeRowCount
          have hsub : ∀ q : Fin (n / (k - 1)), q ≠ q₀ →
              ((List.finRange (k - 1)).all fun col =>
                cliqueColorTaken hk ρ₀ col ||
                  !(ρ₀ (cliqueVar n k p (turanGridVertex hk q col)) == some false)) =
              ((List.finRange (k - 1)).all fun col =>
                cliqueColorTaken hk ρ col ||
                  !(ρ (cliqueVar n k p (turanGridVertex hk q col)) == some false)) := by
            intro q hqne
            refine congrArg (List.finRange (k - 1)).all (funext fun col => by
              rw [hcolEq0 col]
              have hvne : cliqueVar n k p (turanGridVertex hk q col) ≠ w := by
                intro he
                rw [← hpw, hv_eq_grid] at he
                exact hqne (turanGridVertex_injective hk (cliqueVar_injective he).2).1
              simp [ρ₀, hvne])
          have hnodup : (List.finRange (n / (k - 1))).Nodup := List.nodup_finRange _
          have hqMem : q₀ ∈ List.finRange (n / (k - 1)) := List.mem_finRange q₀
          suffices hL : ∀ L : List (Fin (n / (k - 1))), L.Nodup →
              (L.countP fun q => (List.finRange (k - 1)).all fun col =>
                cliqueColorTaken hk ρ col ||
                  !(ρ (cliqueVar n k p (turanGridVertex hk q col)) == some false)) ≤
              (L.countP fun q => (List.finRange (k - 1)).all fun col =>
                cliqueColorTaken hk ρ₀ col ||
                  !(ρ₀ (cliqueVar n k p (turanGridVertex hk q col)) == some false)) +
              (if q₀ ∈ L then 1 else 0) by
            simpa [hqMem] using hL (List.finRange (n / (k - 1))) hnodup
          intro L hLnd
          induction L with
          | nil => simp
          | cons q qs ihL =>
              have hndL := List.nodup_cons.mp hLnd
              simp only [List.countP_cons, List.mem_cons]
              by_cases hqq : q = q₀
              · subst hqq
                have hrest :
                    (qs.countP fun x => (List.finRange (k - 1)).all fun col =>
                      cliqueColorTaken hk ρ col ||
                        !(ρ (cliqueVar n k p (turanGridVertex hk x col)) == some false)) =
                    (qs.countP fun x => (List.finRange (k - 1)).all fun col =>
                      cliqueColorTaken hk ρ₀ col ||
                        !(ρ₀ (cliqueVar n k p (turanGridVertex hk x col)) == some false)) :=
                  List.countP_congr fun x hx => by
                    rw [hsub x (fun hxq => hndL.1 (hxq ▸ hx))]
                rw [hrest]
                simp only [true_or, ↓reduceIte]
                cases ((List.finRange (k - 1)).all fun col =>
                    cliqueColorTaken hk ρ col ||
                      !(ρ (cliqueVar n k p (turanGridVertex hk q₀ col)) == some false)) <;>
                  cases ((List.finRange (k - 1)).all fun col =>
                    cliqueColorTaken hk ρ₀ col ||
                      !(ρ₀ (cliqueVar n k p (turanGridVertex hk q₀ col)) == some false)) <;>
                  simp
                omega
              · rw [hsub q hqq]
                have := ihL hndL.2
                simp only [Ne.symm hqq, false_or]
                cases ((List.finRange (k - 1)).all fun col =>
                    cliqueColorTaken hk ρ₀ col ||
                      !(ρ₀ (cliqueVar n k p (turanGridVertex hk q col)) == some false)) <;>
                  simp <;> omega
        have hsplit := listProdNat_split_pointwise unm hunmNd p hpInUnm (cliqueFreeRowCount hk ρ)
          (cliqueFreeRowCount hk ρ₀) (fun p' => if p' = p then 1 else cliqueFreeRowCount hk ρ p')
          (by simpa using hself0) (fun p' hp' hne => ⟨hother0 p' hp' hne, by simp [hne]⟩)
        have hterm1 : listProdNat (unm.map fun p' =>
            if p' = p then 1 else cliqueFreeRowCount hk ρ p') ≤
            cliqueMass hk ρ₁ := by
          unfold cliqueMass
          let g₁ := fun p' => if p' = p then 1 else cliqueFreeRowCount hk ρ p'
          have hp_unm1 : cliqueSlotMatched n k ρ₁ p = true := by
            rw [cliqueSlotMatched, List.any_eq_true]
            exact ⟨v, List.mem_finRange _, by simp [ρ₁, hpw]⟩
          have hp_not_mem1 : p ∉ (List.finRange k).filter (fun p' => !cliqueSlotMatched n k ρ₁ p') := by
            simp [hp_unm1]
          have hslot1_of_ne : ∀ p', p' ≠ p →
              cliqueSlotMatched n k ρ₁ p' = cliqueSlotMatched n k ρ p' := by
            intro p' hne
            unfold cliqueSlotMatched
            congr 1; funext u
            have hvne : cliqueVar n k p' u ≠ w :=
              fun he => hne (by rw [← hpw] at he; exact (cliqueVar_injective he).1)
            simp [ρ₁, hvne]
          have hcol1_mono : ∀ col, cliqueColorTaken hk ρ col = true →
              cliqueColorTaken hk ρ₁ col = true := by
            intro col hct
            rw [cliqueColorTaken, List.any_eq_true] at hct ⊢
            rcases hct with ⟨p', hp', hbv⟩
            rcases List.any_eq_true.mp hbv with ⟨u, hu, hb⟩
            have hcolEq : cliqueColor hk u = col := of_decide_eq_true ((Bool.and_eq_true _ _).mp hb).1
            have huTrue : ρ (cliqueVar n k p' u) = some true :=
              beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hb).2
            have hvne : cliqueVar n k p' u ≠ w := by
              intro he
              dsimp only [id] at hwNone
              rw [he, hwNone] at huTrue
              cases huTrue
            refine ⟨p', hp', List.any_eq_true.mpr ⟨u, hu, ?_⟩⟩
            simp [hcolEq, ρ₁, hvne, huTrue]
          have hfree1_mono : ∀ p', p' ≠ p →
              cliqueFreeRowCount hk ρ p' ≤ cliqueFreeRowCount hk ρ₁ p' := by
            intro p' hne
            have hpt : ∀ q : Fin (n / (k - 1)),
                ((List.finRange (k - 1)).all fun col =>
                  cliqueColorTaken hk ρ col ||
                    !(ρ (cliqueVar n k p' (turanGridVertex hk q col)) == some false)) = true →
                ((List.finRange (k - 1)).all fun col =>
                  cliqueColorTaken hk ρ₁ col ||
                    !(ρ₁ (cliqueVar n k p' (turanGridVertex hk q col)) == some false)) = true := by
              intro q hq
              rw [List.all_eq_true] at hq ⊢
              intro col hcol
              have hcolq := hq col hcol
              rcases (Bool.or_eq_true _ _).mp hcolq with htaken | hnf
              · exact (Bool.or_eq_true _ _).mpr (Or.inl (hcol1_mono col htaken))
              · have hvne : cliqueVar n k p' (turanGridVertex hk q col) ≠ w :=
                  fun he => hne (by rw [← hpw] at he; exact (cliqueVar_injective he).1)
                exact (Bool.or_eq_true _ _).mpr (Or.inr (by simpa [ρ₁, hvne] using hnf))
            unfold cliqueFreeRowCount
            suffices hL : ∀ L : List (Fin (n / (k - 1))), (∀ q ∈ L,
                ((List.finRange (k - 1)).all fun col =>
                  cliqueColorTaken hk ρ col ||
                    !(ρ (cliqueVar n k p' (turanGridVertex hk q col)) == some false)) = true →
                ((List.finRange (k - 1)).all fun col =>
                  cliqueColorTaken hk ρ₁ col ||
                    !(ρ₁ (cliqueVar n k p' (turanGridVertex hk q col)) == some false)) = true) →
                (L.countP fun q => (List.finRange (k - 1)).all fun col =>
                  cliqueColorTaken hk ρ col ||
                    !(ρ (cliqueVar n k p' (turanGridVertex hk q col)) == some false)) ≤
                (L.countP fun q => (List.finRange (k - 1)).all fun col =>
                  cliqueColorTaken hk ρ₁ col ||
                    !(ρ₁ (cliqueVar n k p' (turanGridVertex hk q col)) == some false)) by
              exact hL (List.finRange (n / (k - 1))) (fun q _ => hpt q)
            intro L hLp
            induction L with
            | nil => simp
            | cons q qs ihL =>
                simp only [List.countP_cons]
                have hqs := ihL (fun x hx => hLp x (List.mem_cons_of_mem _ hx))
                by_cases hq : ((List.finRange (k - 1)).all fun col =>
                    cliqueColorTaken hk ρ col ||
                      !(ρ (cliqueVar n k p' (turanGridVertex hk q col)) == some false)) = true
                · have hq1 := hLp q List.mem_cons_self hq
                  simp [hq, hq1, hqs]
                · have hqf : ((List.finRange (k - 1)).all fun col =>
                      cliqueColorTaken hk ρ col ||
                        !(ρ (cliqueVar n k p' (turanGridVertex hk q col)) == some false)) = false :=
                    Bool.eq_false_iff.mpr hq
                  rw [hqf]
                  cases ((List.finRange (k - 1)).all fun col =>
                      cliqueColorTaken hk ρ₁ col ||
                        !(ρ₁ (cliqueVar n k p' (turanGridVertex hk q col)) == some false)) <;>
                    simp <;> omega
          let unm₁ := (List.finRange k).filter (fun p' => !cliqueSlotMatched n k ρ₁ p')
          have hunm₁_sub : ∀ p' ∈ unm₁, p' ∈ unm ∧ p' ≠ p := by
            intro p' hp'
            have hne : p' ≠ p := fun heq => hp_not_mem1 (heq ▸ hp')
            refine ⟨?_, hne⟩
            rw [List.mem_filter] at hp' ⊢
            refine ⟨hp'.1, ?_⟩
            rw [← hslot1_of_ne p' hne]
            exact hp'.2
          have hsub_back : ∀ p' ∈ unm, p' ≠ p → p' ∈ unm₁ := by
            intro p' hp' hne
            rw [List.mem_filter] at hp' ⊢
            refine ⟨hp'.1, ?_⟩
            rw [hslot1_of_ne p' hne]
            exact hp'.2
          have hprod_eq : ∀ L : List (Fin k),
              listProdNat (L.map g₁) =
              listProdNat ((L.filter fun p' => decide (p' ≠ p)).map (cliqueFreeRowCount hk ρ)) := by
            intro L
            induction L with
            | nil => simp
            | cons x xs ihL =>
                by_cases hxp : x = p
                · subst hxp
                  simp only [List.map_cons, listProdNat_cons, List.filter_cons, ne_eq,
                    not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
                  simp only [g₁, ↓reduceIte, Nat.one_mul]
                  exact ihL
                · have hdec : decide (x ≠ p) = true := decide_eq_true hxp
                  simp only [List.map_cons, listProdNat_cons, List.filter_cons, hdec, ↓reduceIte]
                  simp only [g₁, hxp, ↓reduceIte]
                  rw [ihL]
          have hstep1 : listProdNat (unm.map g₁) =
              listProdNat ((unm.filter fun p' => decide (p' ≠ p)).map (cliqueFreeRowCount hk ρ)) :=
            hprod_eq unm
          have hfilt_eq : unm.filter (fun p' => decide (p' ≠ p)) = unm₁ := by
            dsimp only [unm, unm₁]
            rw [List.filter_filter]
            refine List.filter_congr fun p' _ => ?_
            by_cases hne : p' = p
            · subst hne; simp [hpUnmF, hp_unm1]
            · simp [hne, hslot1_of_ne p' hne]
          have hstep2 :
              listProdNat ((unm.filter fun p' => decide (p' ≠ p)).map (cliqueFreeRowCount hk ρ)) =
              listProdNat (unm₁.map (cliqueFreeRowCount hk ρ)) := by
            rw [hfilt_eq]
          have hstep3 : listProdNat (unm₁.map (cliqueFreeRowCount hk ρ)) ≤
              listProdNat (unm₁.map (cliqueFreeRowCount hk ρ₁)) := by
            refine listProdNat_map_le _ _ _ fun p' hp' => ?_
            exact hfree1_mono p' (hunm₁_sub p' hp').2
          calc listProdNat (unm.map g₁) = listProdNat (unm₁.map (cliqueFreeRowCount hk ρ)) :=
                hstep1.trans hstep2
            _ ≤ listProdNat (unm₁.map (cliqueFreeRowCount hk ρ₁)) := hstep3
        have hm0 : cliqueMass hk ρ₀ = listProdNat (unm.map (cliqueFreeRowCount hk ρ₀)) := by
          unfold cliqueMass; dsimp only [unm]; rw [hlistEq0]
        have hmOrig : cliqueMass hk ρ = listProdNat (unm.map (cliqueFreeRowCount hk ρ)) := rfl
        rw [hmOrig, hm0]
        exact Nat.le_trans hsplit (Nat.add_le_add_left hterm1 _)

/-- Initial mass on the empty partial assignment equals `(n / (k - 1)) ^ k`. -/
theorem cliqueMass_empty (n k : Nat) (hk : 2 ≤ k) :
    cliqueMass hk (emptyAssign (cliqueVars n k)) = (n / (k - 1)) ^ k := by
  have hslot : ∀ p : Fin k, cliqueSlotMatched n k (emptyAssign (cliqueVars n k)) p = false := by
    intro p
    simp [cliqueSlotMatched, emptyAssign]
  have hcol : ∀ c : Fin (k - 1), cliqueColorTaken hk (emptyAssign (cliqueVars n k)) c = false := by
    intro c
    simp [cliqueColorTaken, emptyAssign]
  have hfree : ∀ p : Fin k, cliqueFreeRowCount hk (emptyAssign (cliqueVars n k)) p = n / (k - 1) := by
    intro p
    unfold cliqueFreeRowCount
    rw [List.countP_eq_length.mpr, List.length_finRange]
    intro q _
    rw [List.all_eq_true]
    intro c _
    simp [hcol c, emptyAssign]
  unfold cliqueMass
  have hfilter : (List.finRange k).filter (fun p => !cliqueSlotMatched n k (emptyAssign (cliqueVars n k)) p) =
      List.finRange k := by
    rw [List.filter_eq_self]
    intro p _
    simp [hslot p]
  rw [hfilter]
  have hmap : ((List.finRange k).map (cliqueFreeRowCount hk (emptyAssign (cliqueVars n k)))) =
      (List.finRange k).map (fun _ => n / (k - 1)) := by
    congr 1; funext p; exact hfree p
  rw [hmap, listProdNat_map_const, List.length_finRange]

/-- Every `CliqueGood hk` holds trivially on `emptyAssign (cliqueVars n k)`. -/
theorem cliqueGood_empty (n k : Nat) (hk : 2 ≤ k) :
    CliqueGood hk (emptyAssign (cliqueVars n k)) := by
  refine ⟨fun _ _ _ h1 => by simp [emptyAssign] at h1,
    fun _ _ _ _ _ h1 => by simp [emptyAssign] at h1⟩

/-- Strong `(n / (k - 1)) ^ (k - 1)` lower bound on `WeightedTreeResProof` for the Turán
`(k - 1)`-partite `k`-clique formula (`2 ≤ k`). -/
theorem turanClique_weightedTreeRes_strong_lb (n k : Nat) (hk : 2 ≤ k)
    (t : WeightedTreeResProof (paramCliqueCNF (turanGraph n (k - 1)) k) k) :
    (n / (k - 1)) ^ (k - 1) ≤ t.tree.size := by
  by_cases hm : 1 ≤ n / (k - 1)
  · have hmass : (n / (k - 1)) ^ (k - 1) * (n / (k - 1)) ≤
        cliqueMass hk (emptyAssign (cliqueVars n k)) := by
      rw [cliqueMass_empty n k hk]
      exact le_of_eq (by
        calc (n / (k - 1)) ^ (k - 1) * (n / (k - 1))
            = (n / (k - 1)) ^ ((k - 1) + 1) := (Nat.pow_succ _ _).symm
          _ = (n / (k - 1)) ^ k := congrArg ((n / (k - 1)) ^ ·) (Nat.sub_add_cancel (by omega)))
    exact ((turanClique_weighted_delayer n k hk hm).weightedTreeRes_lower_bound t
      (emptyAssign (cliqueVars n k)) ((n / (k - 1)) ^ (k - 1))
      (cliqueGood_empty n k hk) rfl hmass).2
  · have hzero : n / (k - 1) = 0 := Nat.eq_zero_of_not_pos (fun h => hm h)
    rw [hzero, Nat.zero_pow (by omega)]
    exact Nat.zero_le _

/-- Standard `(n / k) ^ (k / 2)` lower bound on `WeightedTreeResProof` for `paramCliqueCNF`. -/
theorem turanClique_weightedTreeRes_lower_bound (n k : Nat) (hk : 2 ≤ k)
    (t : WeightedTreeResProof (paramCliqueCNF (turanGraph n (k - 1)) k) k) :
    (n / k) ^ (k / 2) ≤ t.tree.size := by
  have hdiv : n / k ≤ n / (k - 1) := Nat.div_le_div_left (by omega) (by omega)
  have hpow1 : (n / k) ^ (k / 2) ≤ (n / (k - 1)) ^ (k / 2) := Nat.pow_le_pow_left hdiv _
  by_cases hm : 1 ≤ n / (k - 1)
  · have hpow2 : (n / (k - 1)) ^ (k / 2) ≤ (n / (k - 1)) ^ (k - 1) :=
      Nat.pow_le_pow_right hm (by omega)
    exact Nat.le_trans (Nat.le_trans hpow1 hpow2) (turanClique_weightedTreeRes_strong_lb n k hk t)
  · have hzero : n / (k - 1) = 0 := Nat.eq_zero_of_not_pos (fun h => hm h)
    have hzk : n / k = 0 := Nat.eq_zero_of_le_zero (hzero ▸ hdiv)
    rw [hzk, Nat.zero_pow (by omega)]
    exact Nat.zero_le _

/-- Unconditional `(n / (k - 1)) ^ (k - 1)` lower bound for plain `TreeResProof` on the
Turán `(k - 1)`-partite `k`-clique formula (`2 ≤ k`). -/
theorem turanClique_treeRes_lower_bound (n k : Nat) (hk : 2 ≤ k)
    (t : TreeResProof (paramCliqueCNF (turanGraph n (k - 1)) k)) :
    (n / (k - 1)) ^ (k - 1) ≤ t.tree.size := by
  by_cases hm : 1 ≤ n / (k - 1)
  · have hmass : (n / (k - 1)) ^ (k - 1) * (n / (k - 1)) ≤
        cliqueMass hk (emptyAssign (cliqueVars n k)) := by
      rw [cliqueMass_empty n k hk]
      exact le_of_eq (by
        calc (n / (k - 1)) ^ (k - 1) * (n / (k - 1))
            = (n / (k - 1)) ^ ((k - 1) + 1) := (Nat.pow_succ _ _).symm
          _ = (n / (k - 1)) ^ k := congrArg ((n / (k - 1)) ^ ·) (Nat.sub_add_cancel (by omega)))
    exact ((turanClique_weighted_delayer n k hk hm).treeRes_lower_bound t
      (emptyAssign (cliqueVars n k)) ((n / (k - 1)) ^ (k - 1))
      (cliqueGood_empty n k hk) rfl hmass).2
  · have hzero : n / (k - 1) = 0 := Nat.eq_zero_of_not_pos (fun h => hm h)
    rw [hzero, Nat.zero_pow (by omega)]
    exact Nat.zero_le _

/-- Unconditional `(n / (k - 1)) ^ (k - 1)` leaf lower bound for `WeightedDPLLRefutation`. -/
theorem turanClique_weightedDPLL_lower_bound (n k : Nat) (hk : 2 ≤ k)
    (d : WeightedDPLLRefutation (paramCliqueCNF (turanGraph n (k - 1)) k) k) :
    (n / (k - 1)) ^ (k - 1) ≤ d.leaves := by
  by_cases hm : 1 ≤ n / (k - 1)
  · have hlb := (turanClique_weighted_delayer n k hk hm).weightedDPLL_lower_bound d
      (emptyAssign (cliqueVars n k)) (cliqueGood_empty n k hk) rfl
    dsimp only [turanClique_weighted_delayer] at hlb
    rw [cliqueMass_empty n k hk] at hlb
    have hmul : (n / (k - 1)) ^ (k - 1) * (n / (k - 1)) ≤ d.leaves * (n / (k - 1)) := by
      calc (n / (k - 1)) ^ (k - 1) * (n / (k - 1))
          = (n / (k - 1)) ^ ((k - 1) + 1) := (Nat.pow_succ _ _).symm
        _ = (n / (k - 1)) ^ k := congrArg ((n / (k - 1)) ^ ·) (Nat.sub_add_cancel (by omega))
        _ ≤ d.tree.leaves * (n / (k - 1)) := hlb
    exact Nat.le_of_mul_le_mul_right hmul hm
  · have hzero : n / (k - 1) = 0 := Nat.eq_zero_of_not_pos (fun h => hm h)
    rw [hzero, Nat.zero_pow (by omega)]
    exact Nat.zero_le _

/-- Specialization to `emptyGraph n` (`k = 2`): any `TreeResProof` or `WeightedTreeResProof`
has size at least `n`. -/
theorem emptyGraph_twoClique_treeRes_lower_bound (n : Nat) :
    (∀ t : TreeResProof (paramCliqueCNF (emptyGraph n) 2), n ≤ t.tree.size) ∧
    (∀ t : WeightedTreeResProof (paramCliqueCNF (emptyGraph n) 2) 2, n ≤ t.tree.size) := by
  have heq : turanGraph n (2 - 1) = emptyGraph n := by
    apply AdjGraph.ext
    funext u v
    have h1 : (2 - 1 : Nat) = 1 := rfl
    simp [turanGraph, emptyGraph, h1, Nat.mod_one]
  rw [← heq]
  constructor
  · intro t
    have h := turanClique_treeRes_lower_bound n 2 (by omega) t
    simpa using h
  · intro t
    have h := turanClique_weightedTreeRes_strong_lb n 2 (by omega) t
    simpa using h

/-! ## Section 3: `FPTDAGRes` and `FPTCP` Upper Bounds and `FPTTreeRes ⊊_fpt FPTDAGRes` -/

/-- Slot projection `(cliqueVar n k p v).val / n = p.val` whenever `1 ≤ n`. -/
theorem cliqueVar_div_eq {n k : Nat} (_hn : 1 ≤ n) (p : Fin k) (v : Fin n) :
    (cliqueVar n k p v).val / n = p.val := by
  have hnpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
  dsimp [cliqueVar]
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hnpos, Nat.div_eq_of_lt v.isLt,
    Nat.zero_add]

/-- Vertex projection `(cliqueVar n k p v).val % n = v.val`. -/
theorem cliqueVar_mod_eq {n k : Nat} (p : Fin k) (v : Fin n) :
    (cliqueVar n k p v).val % n = v.val := by
  dsimp [cliqueVar]
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.isLt]

/-- Append equation for `dagStepsValid` on a single trailing `DAGResStep`. -/
theorem dagStepsValid_snoc {N : Nat} (cnf : CNF N) (prev : List (Clause N))
    (steps : List (DAGResStep N)) (s : DAGResStep N) :
    dagStepsValid cnf prev (steps ++ [s]) =
      (dagStepsValid cnf prev steps && s.isValid cnf (prev ++ steps.map DAGResStep.clause)) := by
  induction steps generalizing prev with
  | nil => simp [dagStepsValid]
  | cons x xs ih =>
      rw [List.cons_append, dagStepsValid, ih]
      simp only [dagStepsValid, List.map_cons, List.append_assoc, List.singleton_append,
        Bool.and_assoc]

/-- Incremental builder for valid `DAGResProof cnf` step sequences. -/
structure DAGDerivation {N : Nat} (cnf : CNF N) where
  -- Sequence of valid DAG resolution steps built so far.
  steps : List (DAGResStep N)
  -- Validity certificate starting from the empty clause context.
  valid : dagStepsValid cnf [] steps = true

/-- Clauses derived at each step of a `DAGDerivation`. -/
def DAGDerivation.clauses {N : Nat} {cnf : CNF N} (d : DAGDerivation cnf) : List (Clause N) :=
  d.steps.map DAGResStep.clause

/-- Length of `d.clauses` equals `d.steps.length`. -/
@[simp] theorem DAGDerivation.clauses_length {N : Nat} {cnf : CNF N} (d : DAGDerivation cnf) :
    d.clauses.length = d.steps.length :=
  List.length_map _

/-- Append one valid `DAGResStep` to a `DAGDerivation`. -/
def DAGDerivation.push {N : Nat} {cnf : CNF N} (d : DAGDerivation cnf) (s : DAGResStep N)
    (hs : s.isValid cnf d.clauses = true) : DAGDerivation cnf where
  steps := d.steps ++ [s]
  valid := by
    rw [dagStepsValid_snoc, d.valid]
    simpa [DAGDerivation.clauses] using hs

/-- Length after `DAGDerivation.push`. -/
@[simp] theorem DAGDerivation.push_length {N : Nat} {cnf : CNF N} (d : DAGDerivation cnf)
    (s : DAGResStep N) (hs : s.isValid cnf d.clauses = true) :
    (d.push s hs).steps.length = d.steps.length + 1 := by
  simp [DAGDerivation.push]

/-- The newly pushed clause appears at index `d.steps.length`. -/
theorem DAGDerivation.push_clauses_new {N : Nat} {cnf : CNF N} (d : DAGDerivation cnf)
    (s : DAGResStep N) (hs : s.isValid cnf d.clauses = true) :
    (d.push s hs).clauses[d.steps.length]? = some s.clause := by
  dsimp [DAGDerivation.push, DAGDerivation.clauses]
  rw [List.map_append, List.map_singleton, List.getElem?_append_right] <;> simp

/-- Earlier clause indices `< d.steps.length` are preserved by `DAGDerivation.push`. -/
theorem DAGDerivation.push_clauses_old {N : Nat} {cnf : CNF N} (d : DAGDerivation cnf)
    (s : DAGResStep N) (hs : s.isValid cnf d.clauses = true)
    {i : Nat} (hi : i < d.steps.length) :
    (d.push s hs).clauses[i]? = d.clauses[i]? := by
  dsimp [DAGDerivation.push, DAGDerivation.clauses]
  rw [List.map_append, List.getElem?_append_left (by simpa using hi)]

/-- Strip a bad prefix `bad` from `bad ++ out` by resolving each positive literal
`l ∈ bad` against binary axiom `[⟨l.var, false⟩, guard]`, keeping `guard ∈ out`,
in at most `2 * bad.length` DAG resolution steps. -/
def dagStripCore {N : Nat} {cnf : CNF N} (d : DAGDerivation cnf) (idxC : Nat)
    (hidxC : idxC < d.steps.length) (bad out : List (Lit N)) (guard : Lit N)
    (hC : d.clauses[idxC]? = some (bad ++ out)) (hguard : guard ∈ out)
    (hbad : ∀ l ∈ bad, l.sign = true ∧ [⟨l.var, false⟩, guard] ∈ cnf) :
    { p : DAGDerivation cnf × Nat //
      p.1.steps.length ≤ d.steps.length + 2 * bad.length ∧
      d.steps.length ≤ p.1.steps.length ∧
      p.2 < p.1.steps.length ∧
      p.1.clauses[p.2]? = some out ∧
      ∀ j < d.steps.length, p.1.clauses[j]? = d.clauses[j]? } := by
  induction bad generalizing d idxC with
  | nil =>
      refine ⟨(d, idxC), by simp, by simp, hidxC, by simpa using hC, fun _ _ => rfl⟩
  | cons l ls ih =>
      have hlSpec := hbad l (by simp)
      have hlEq : Lit.mk l.var true = l := by
        cases l with
        | mk v s =>
            dsimp at hlSpec
            have hs : s = true := hlSpec.1
            subst hs
            rfl
      have hvAx : (DAGResStep.axiomClause [⟨l.var, false⟩, guard]).isValid cnf d.clauses = true := by
        simp [DAGResStep.isValid, hlSpec.2]
      let d1 := d.push (.axiomClause [⟨l.var, false⟩, guard]) hvAx
      let idxAx := d.steps.length
      have hidxAx1 : idxAx < d1.steps.length := by simp [d1, idxAx]
      have hidxC1 : idxC < d1.steps.length := by simp [d1]; omega
      have hC1 : d1.clauses[idxC]? = some ((l :: ls) ++ out) := by
        rw [d.push_clauses_old _ _ hidxC, hC]
      have hAx1 : d1.clauses[idxAx]? = some [⟨l.var, false⟩, guard] :=
        d.push_clauses_new _ _
      have hvRes : (DAGResStep.resolve l.var idxC idxAx (ls ++ out)).isValid cnf d1.clauses = true := by
        simp only [DAGResStep.isValid, hC1, hAx1, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true, Bool.or_eq_true]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · simp [hlEq]
        · simp
        · intro lt hlt
          rcases List.mem_cons.mp hlt with rfl | hls
          · exact Or.inl hlEq.symm
          · exact Or.inr hls
        · intro lt hlt
          rcases List.mem_cons.mp hlt with rfl | hlt2
          · exact Or.inl rfl
          · rcases List.mem_singleton.mp hlt2 with rfl
            exact Or.inr (List.mem_append_right _ hguard)
      let d2 := d1.push (.resolve l.var idxC idxAx (ls ++ out)) hvRes
      let idxNext := d1.steps.length
      have hidxNext2 : idxNext < d2.steps.length := by simp [d2, idxNext]
      have hNext2 : d2.clauses[idxNext]? = some (ls ++ out) :=
        d1.push_clauses_new _ _
      rcases ih d2 idxNext hidxNext2 hNext2 (fun x hx => hbad x (by simp [hx])) with
        ⟨⟨d3, idx3⟩, hlen3, hge3, hidx3, hC3, hold3⟩
      dsimp only at hlen3 hge3 hidx3 hC3 hold3
      refine ⟨(d3, idx3), ?_, ?_, hidx3, hC3, ?_⟩
      · dsimp only
        have hd1 : d1.steps.length = d.steps.length + 1 := d.push_length _ _
        have hd2 : d2.steps.length = d1.steps.length + 1 := d1.push_length _ _
        simp only [List.length_cons]
        omega
      · dsimp only
        have hd1 : d1.steps.length = d.steps.length + 1 := d.push_length _ _
        have hd2 : d2.steps.length = d1.steps.length + 1 := d1.push_length _ _
        omega
      · intro j hj
        dsimp only
        have hj1 : j < d1.steps.length := by simp [d1]; omega
        have hj2 : j < d2.steps.length := by simp [d2]; omega
        rw [hold3 j hj2, d1.push_clauses_old _ _ hj1, d.push_clauses_old _ _ hj]

/-- Weaken clause `C` at `idxC` to `bad ++ guard :: good` and strip `bad` via `dagStripCore`
to derive `guard :: good` in at most `2 * bad.length + 1` steps. -/
def dagResolveKillGuard {N : Nat} {cnf : CNF N} (d : DAGDerivation cnf) (idxC : Nat)
    (_hidxC : idxC < d.steps.length) (C bad good : List (Lit N)) (guard : Lit N)
    (hC : d.clauses[idxC]? = some C) (hsplit : ∀ l ∈ C, l ∈ bad ∨ l ∈ good)
    (hbad : ∀ l ∈ bad, l.sign = true ∧ [⟨l.var, false⟩, guard] ∈ cnf) :
    { p : DAGDerivation cnf × Nat //
      p.1.steps.length ≤ d.steps.length + 2 * bad.length + 1 ∧
      d.steps.length ≤ p.1.steps.length ∧
      p.2 < p.1.steps.length ∧
      p.1.clauses[p.2]? = some (guard :: good) ∧
      ∀ j < d.steps.length, p.1.clauses[j]? = d.clauses[j]? } := by
  have hvW : (DAGResStep.weaken idxC (bad ++ guard :: good)).isValid cnf d.clauses = true := by
    simp only [DAGResStep.isValid, hC, List.all_eq_true, decide_eq_true_eq]
    intro lt hlt
    rcases hsplit lt hlt with hb | hg
    · exact List.mem_append_left _ hb
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hg)
  let d1 := d.push (.weaken idxC (bad ++ guard :: good)) hvW
  let idxW := d.steps.length
  have hidxW1 : idxW < d1.steps.length := by simp [d1, idxW]
  have hW1 : d1.clauses[idxW]? = some (bad ++ guard :: good) := d.push_clauses_new _ _
  rcases dagStripCore d1 idxW hidxW1 bad (guard :: good) guard hW1 List.mem_cons_self hbad with
    ⟨⟨d2, idx2⟩, hlen2, hge2, hidx2, hC2, hold2⟩
  dsimp only at hlen2 hge2 hidx2 hC2 hold2
  refine ⟨(d2, idx2), ?_, ?_, hidx2, hC2, ?_⟩
  · dsimp only
    have hd1 : d1.steps.length = d.steps.length + 1 := d.push_length _ _
    omega
  · dsimp only
    have hd1 : d1.steps.length = d.steps.length + 1 := d.push_length _ _
    omega
  · intro j hj
    dsimp only
    have hj1 : j < d1.steps.length := by simp [d1]; omega
    rw [hold2 j hj1, d.push_clauses_old _ _ hj]

/-- Pre-derived clause `⟨v, false⟩ :: tail` (`tail ⊆ out`) inside a `DAGDerivation`. -/
structure DAGTailWitness {N : Nat} {cnf : CNF N} (d : DAGDerivation cnf)
    (out : List (Lit N)) (v : Fin N) where
  -- Step index deriving the negative literal clause.
  idx : Nat
  -- Remaining tail literals appended after `⟨v, false⟩`.
  tail : List (Lit N)
  -- Index lies within `d.steps`.
  idx_lt : idx < d.steps.length
  -- Every literal in `tail` belongs to `out`.
  tail_sub : ∀ x ∈ tail, x ∈ out
  -- Clause at step `idx` equals `⟨v, false⟩ :: tail`.
  clause_eq : d.clauses[idx]? = some (⟨v, false⟩ :: tail)

/-- Resolve away a positive literal list `bad` from `bad ++ out` using pre-derived clauses
`⟨l.var, false⟩ :: tail` (with `tail ⊆ out`) in at most `bad.length` resolution steps. -/
def dagResolveWithTails {N : Nat} {cnf : CNF N} (d : DAGDerivation cnf) (idxC : Nat)
    (hidxC : idxC < d.steps.length) (bad out : List (Lit N))
    (hC : d.clauses[idxC]? = some (bad ++ out))
    (htailSign : ∀ l ∈ bad, l.sign = true)
    (htailWit : ∀ l ∈ bad, DAGTailWitness d out l.var) :
    { p : DAGDerivation cnf × Nat //
      p.1.steps.length ≤ d.steps.length + bad.length ∧
      d.steps.length ≤ p.1.steps.length ∧
      p.2 < p.1.steps.length ∧
      p.1.clauses[p.2]? = some out ∧
      ∀ j < d.steps.length, p.1.clauses[j]? = d.clauses[j]? } := by
  induction bad generalizing d idxC with
  | nil =>
      refine ⟨(d, idxC), by simp, by simp, hidxC, by simpa using hC, fun _ _ => rfl⟩
  | cons l ls ih =>
      have hlSign := htailSign l (by simp)
      let tw := htailWit l (by simp)
      have hlEq : Lit.mk l.var true = l := by
        cases l with
        | mk v s =>
            dsimp at hlSign
            have hs : s = true := hlSign
            subst hs
            rfl
      have hvRes : (DAGResStep.resolve l.var idxC tw.idx (ls ++ out)).isValid cnf d.clauses = true := by
        simp only [DAGResStep.isValid, hC, tw.clause_eq, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true, Bool.or_eq_true]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · simp [hlEq]
        · simp
        · intro lt hlt
          rcases List.mem_cons.mp hlt with rfl | hls
          · exact Or.inl hlEq.symm
          · exact Or.inr hls
        · intro lt hlt
          rcases List.mem_cons.mp hlt with rfl | htl
          · exact Or.inl rfl
          · exact Or.inr (List.mem_append_right _ (tw.tail_sub lt htl))
      let d1 := d.push (.resolve l.var idxC tw.idx (ls ++ out)) hvRes
      let idxNext := d.steps.length
      have hidxNext1 : idxNext < d1.steps.length := by simp [d1, idxNext]
      have hNext1 : d1.clauses[idxNext]? = some (ls ++ out) := d.push_clauses_new _ _
      have htailWit1 : ∀ l' ∈ ls, DAGTailWitness d1 out l'.var := fun l' hl' =>
        let tw' := htailWit l' (by simp [hl'])
        { idx := tw'.idx
          tail := tw'.tail
          idx_lt := by
            rw [d.push_length]
            exact Nat.lt_trans tw'.idx_lt (Nat.lt_succ_self _)
          tail_sub := tw'.tail_sub
          clause_eq := by rw [d.push_clauses_old _ _ tw'.idx_lt, tw'.clause_eq] }
      rcases ih d1 idxNext hidxNext1 hNext1 (fun l' hl' => htailSign l' (by simp [hl']))
          htailWit1 with
        ⟨⟨d2, idx2⟩, hlen2, hge2, hidx2, hC2, hold2⟩
      dsimp only at hlen2 hge2 hidx2 hC2 hold2
      refine ⟨(d2, idx2), ?_, ?_, hidx2, hC2, ?_⟩
      · dsimp only
        have hd1 : d1.steps.length = d.steps.length + 1 := d.push_length _ _
        simp only [List.length_cons]
        omega
      · dsimp only
        have hd1 : d1.steps.length = d.steps.length + 1 := d.push_length _ _
        omega
      · intro j hj
        dsimp only
        have hj1 : j < d1.steps.length := by simp [d1]; omega
        rw [hold2 j hj1, d.push_clauses_old _ _ hj]

/-- All Boolean lists of length `m`. -/
def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | m + 1 => (allBoolLists m).map (false :: ·) ++ (allBoolLists m).map (true :: ·)

/-- `allBoolLists m` has exact length `2 ^ m`. -/
theorem allBoolLists_length (m : Nat) : (allBoolLists m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [allBoolLists, List.length_append, List.length_map, ih, Nat.pow_succ]
      omega

/-- Membership in `allBoolLists m` holds if and only if the list has length `m`. -/
theorem mem_allBoolLists {m : Nat} {b : List Bool} :
    b ∈ allBoolLists m ↔ b.length = m := by
  constructor
  · intro hm
    induction m generalizing b with
    | zero =>
        simp only [allBoolLists, List.mem_singleton] at hm
        subst hm
        rfl
    | succ m ih =>
        simp only [allBoolLists, List.mem_append, List.mem_map] at hm
        rcases hm with ⟨xs, hxs, rfl⟩ | ⟨xs, hxs, rfl⟩ <;> simp [ih hxs]
  · intro hb
    induction b generalizing m with
    | nil =>
        subst hb
        simp [allBoolLists]
    | cons x xs ih =>
        cases m with
        | zero => simp at hb
        | succ m =>
            have hlen : xs.length = m := by simpa using hb
            have hmem := ih hlen
            cases x
            · exact List.mem_append_left _ (List.mem_map.mpr ⟨xs, hmem, rfl⟩)
            · exact List.mem_append_right _ (List.mem_map.mpr ⟨xs, hmem, rfl⟩)

/-- Setting a `false` entry of `b` at index `c < b.length` to `true` decreases `b.count false` by `1`. -/
theorem boolList_count_false_set_true {b : List Bool} {c : Nat} (hc : c < b.length)
    (hf : b.getD c false = false) :
    (b.set c true).count false + 1 = b.count false := by
  induction b generalizing c with
  | nil => simp at hc
  | cons x xs ih =>
      cases c with
      | zero =>
          have hx : x = false := by simpa using hf
          subst hx
          simp [List.set_cons_zero]
      | succ c =>
          have hc' : c < xs.length := by simpa using hc
          have hf' : xs.getD c false = false := by simpa using hf
          have hih := ih hc' hf'
          cases x <;> simp [List.set_cons_succ] <;> omega

/-- A `Bool` list of length `m` with zero `false` entries equals `List.replicate m true`. -/
theorem boolList_eq_replicate_true_of_count_zero {m : Nat} {b : List Bool}
    (hlen : b.length = m) (hcnt : b.count false = 0) : b = List.replicate m true := by
  induction b generalizing m with
  | nil =>
      subst hlen
      rfl
  | cons x xs ih =>
      cases m with
      | zero => simp at hlen
      | succ m =>
          cases x
          · simp at hcnt
          · simp only [List.count_cons] at hcnt
            rw [ih (by simpa using hlen) (by simpa using hcnt), List.replicate_succ]

/-- Canonical DP clause at level `t` and color-mask `b`: all positive literals `x_{p, v}`
with slot `p.val < t` whose Turán color `v % (k - 1)` is active (`true`) in `b`. -/
def turanDPClause (n k : Nat) (hk : 2 ≤ k) (b : List Bool) (t : Nat) : Clause (cliqueVars n k) :=
  ((List.finRange k).filter (fun p => decide (p.val < t))).flatMap fun p =>
    ((List.finRange n).filter (fun v => b.getD (cliqueColor hk v).val false)).map fun v =>
      Lit.mk (cliqueVar n k p v) true

/-- Membership characterization for `turanDPClause`. -/
theorem mem_turanDPClause {n k : Nat} (hk : 2 ≤ k) (b : List Bool) (t : Nat)
    {lt : Lit (cliqueVars n k)} :
    lt ∈ turanDPClause n k hk b t ↔
      ∃ p : Fin k, ∃ v : Fin n, p.val < t ∧
        b.getD (cliqueColor hk v).val false = true ∧ lt = Lit.mk (cliqueVar n k p v) true := by
  unfold turanDPClause
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, hmem⟩
    have hpLt : p.val < t := of_decide_eq_true (List.mem_filter.mp hp).2
    rw [List.mem_map] at hmem
    rcases hmem with ⟨v, hv, rfl⟩
    have hvCol : b.getD (cliqueColor hk v).val false = true := (List.mem_filter.mp hv).2
    exact ⟨p, v, hpLt, hvCol, rfl⟩
  · rintro ⟨p, v, hpLt, hvCol, rfl⟩
    refine ⟨p, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hpLt⟩, ?_⟩
    exact List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨List.mem_finRange _, hvCol⟩, rfl⟩

/-- Length of `turanDPClause n k hk b t` is bounded by `k * n`. -/
theorem turanDPClause_length_le (n k : Nat) (hk : 2 ≤ k) (b : List Bool) (t : Nat) :
    (turanDPClause n k hk b t).length ≤ k * n := by
  unfold turanDPClause
  refine Nat.le_trans (list_flatMap_length_le _ _ n fun p _ => ?_) ?_
  · rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  · refine Nat.mul_le_mul_right n ?_
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)

/-- At mask `List.replicate (k - 1) false`, `turanDPClause` is the empty clause `[]`. -/
theorem turanDPClause_replicate_false (n k : Nat) (hk : 2 ≤ k) (t : Nat) :
    turanDPClause n k hk (List.replicate (k - 1) false) t = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro lt hlt
  rw [mem_turanDPClause] at hlt
  rcases hlt with ⟨_, v, _, hget, _⟩
  have hcLt : (cliqueColor hk v).val < (List.replicate (k - 1) false).length := by
    rw [List.length_replicate]
    exact (cliqueColor hk v).isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate] at hget
  simp [(cliqueColor hk v).isLt] at hget

/-- State of the subset-DP DAG Resolution construction at slot level `t`: every mask
`b` of length `k - 1` with `< t` inactive (`false`) colors has an already derived step
producing `turanDPClause n k hk b t`. -/
structure TuranDPState (n k : Nat) (hk : 2 ≤ k) (t : Nat) where
  -- Current valid DAG derivation prefix.
  deriv : DAGDerivation (paramCliqueCNF (turanGraph n (k - 1)) k)
  -- Computable lookup returning the derived step index for each active color mask `b`.
  lookup : ∀ b : List Bool, b.length = k - 1 → b.count false < t →
    { idx : Nat // idx < deriv.steps.length ∧
      deriv.clauses[idx]? = some (turanDPClause n k hk b t) }

/-- Base level `t = 1` of the subset-DP construction (2 DAG steps). -/
def turanDPBase (n k : Nat) (hk : 2 ≤ k) : TuranDPState n k hk 1 :=
  let p0 : Fin k := ⟨0, by omega⟩
  let d0 : DAGDerivation (paramCliqueCNF (turanGraph n (k - 1)) k) := ⟨[], rfl⟩
  have hvAx : (DAGResStep.axiomClause (cliqueTotalityClause n k p0)).isValid
      (paramCliqueCNF (turanGraph n (k - 1)) k) d0.clauses = true := by
    simp [DAGResStep.isValid, cliqueTotalityClause_mem]
  let d1 := d0.push (.axiomClause (cliqueTotalityClause n k p0)) hvAx
  let bAll := List.replicate (k - 1) true
  have hW : (DAGResStep.weaken 0 (turanDPClause n k hk bAll 1)).isValid
      (paramCliqueCNF (turanGraph n (k - 1)) k) d1.clauses = true := by
    have hc0 : d1.clauses[0]? = some (cliqueTotalityClause n k p0) := d0.push_clauses_new _ _
    simp only [DAGResStep.isValid, hc0, List.all_eq_true, decide_eq_true_eq]
    intro lt hlt
    rcases List.mem_map.mp hlt with ⟨v, _, rfl⟩
    rw [mem_turanDPClause]
    refine ⟨p0, v, by simp [p0], ?_, rfl⟩
    have hcLt : (cliqueColor hk v).val < k - 1 := (cliqueColor hk v).isLt
    simp [bAll, List.getD_eq_getElem?_getD, hcLt]
  let d2 := d1.push (.weaken 0 (turanDPClause n k hk bAll 1)) hW
  { deriv := d2
    lookup := fun b hbLen hbCnt => by
      have hb0 : b.count false = 0 := by omega
      have hbeq : b = bAll := boolList_eq_replicate_true_of_count_zero hbLen hb0
      refine ⟨1, by simp [d2, d1, d0], ?_⟩
      rw [hbeq]
      exact d1.push_clauses_new _ _ }

/-- Output bundle of `turanDeriveBadVerts`: extended derivation plus per-vertex negative clauses. -/
structure TuranBadVertsOut {n k : Nat} (hk : 2 ≤ k) (t : Nat) (ht : t < k)
    (b : List Bool) (d0 : DAGDerivation (paramCliqueCNF (turanGraph n (k - 1)) k))
    (vs : List (Fin n)) where
  -- Extended DAG derivation.
  deriv : DAGDerivation (paramCliqueCNF (turanGraph n (k - 1)) k)
  -- Per-vertex index deriving `¬x_{p_t, v} ∨ D(t, b)`.
  witness : ∀ v ∈ vs, { idx : Nat //
    idx < deriv.steps.length ∧
    deriv.clauses[idx]? = some (Lit.mk (cliqueVar n k ⟨t, ht⟩ v) false ::
      turanDPClause n k hk b t) }
  -- Step-count upper bound.
  len_le : deriv.steps.length ≤ d0.steps.length + vs.length * (2 * (k * n) + 1)
  -- Monotonicity of derivation length.
  ge_len : d0.steps.length ≤ deriv.steps.length
  -- Preservation of all earlier derived clauses.
  pres : ∀ j < d0.steps.length, deriv.clauses[j]? = d0.clauses[j]?

/-- For a target mask `b` and slot `pₜ` (`pₜ.val = t`), resolve `turanDPClause ... b' t`
(where `b'` enables color `cliqueColor hk v` of each `v ∈ vs`) down to
`Lit.mk (cliqueVar n k pₜ v) false :: turanDPClause n k hk b t`. -/
def turanDeriveBadVerts {n k : Nat} (hk : 2 ≤ k) (_hn : 1 ≤ n)
    (t : Nat) (ht : t < k) (st : TuranDPState n k hk t)
    (b : List Bool) (hbLen : b.length = k - 1) (hbCnt : b.count false = t)
    (d : DAGDerivation (paramCliqueCNF (turanGraph n (k - 1)) k))
    (hge : st.deriv.steps.length ≤ d.steps.length)
    (hpres : ∀ j < st.deriv.steps.length, d.clauses[j]? = st.deriv.clauses[j]?)
    (vs : List (Fin n)) (hvs : ∀ v ∈ vs, b.getD (cliqueColor hk v).val false = false) :
    TuranBadVertsOut hk t ht b d vs := by
  let pT : Fin k := ⟨t, ht⟩
  induction vs generalizing d with
  | nil =>
      exact
        { deriv := d
          witness := fun _ hv => nomatch hv
          len_le := by simp
          ge_len := Nat.le_refl _
          pres := fun _ _ => rfl }
  | cons v vs ih =>
      have hvFalse : b.getD (cliqueColor hk v).val false = false := hvs v (by simp)
      let c := cliqueColor hk v
      let b' := b.set c.val true
      have hcLen : c.val < b.length := by rw [hbLen]; exact c.isLt
      have hb'Len : b'.length = k - 1 := by simp [b', hbLen]
      have hb'Cnt : b'.count false < t := by
        have hdrop := boolList_count_false_set_true hcLen hvFalse
        dsimp only [b']
        omega
      rcases st.lookup b' hb'Len hb'Cnt with ⟨idxB', hidxB'St, hB'St⟩
      have hidxB'D : idxB' < d.steps.length := Nat.lt_of_lt_of_le hidxB'St hge
      have hB'D : d.clauses[idxB']? = some (turanDPClause n k hk b' t) := by
        rw [hpres idxB' hidxB'St, hB'St]
      let C := turanDPClause n k hk b' t
      let guard := Lit.mk (cliqueVar n k pT v) false
      let killPred : Lit (cliqueVars n k) → Bool := fun lt =>
        decide ((lt.var.val % n) % (k - 1) = c.val)
      let bad := C.filter killPred
      let good := turanDPClause n k hk b t
      have hsplit : ∀ lt ∈ C, lt ∈ bad ∨ lt ∈ good := by
        intro lt hlt
        have hlt' := hlt
        rw [mem_turanDPClause] at hlt'
        rcases hlt' with ⟨p, u, hpLt, huCol, rfl⟩
        by_cases huc : cliqueColor hk u = c
        · refine Or.inl (List.mem_filter.mpr ⟨hlt, ?_⟩)
          simp only [killPred, cliqueVar_mod_eq, decide_eq_true_eq]
          exact congrArg Fin.val huc
        · refine Or.inr ((mem_turanDPClause hk b t).mpr ⟨p, u, hpLt, ?_, rfl⟩)
          have hne : (cliqueColor hk u).val ≠ c.val := fun he => huc (Fin.ext he)
          dsimp only [b'] at huCol
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne.symm,
            ← List.getD_eq_getElem?_getD] at huCol
          exact huCol
      have hbad : ∀ lt ∈ bad, lt.sign = true ∧
          [⟨lt.var, false⟩, guard] ∈ paramCliqueCNF (turanGraph n (k - 1)) k := by
        intro lt hlt
        rcases List.mem_filter.mp hlt with ⟨hltC, hkill⟩
        rw [mem_turanDPClause] at hltC
        rcases hltC with ⟨p, u, hpLt, _, rfl⟩
        have hkVal : (cliqueColor hk u).val = c.val := by
          dsimp only [cliqueColor]
          simp only [killPred, cliqueVar_mod_eq] at hkill
          exact of_decide_eq_true hkill
        have hpNe : p ≠ pT := fun he => by
          have hvEq := congrArg Fin.val he
          dsimp [pT] at hvEq
          omega
        have hadj : (turanGraph n (k - 1)).adj u v = false := by
          simp only [turanGraph, decide_eq_false_iff_not, not_not]
          exact hkVal
        exact ⟨rfl, cliqueEdgePair_mem (turanGraph n (k - 1)) k hpNe hadj⟩
      rcases dagResolveKillGuard d idxB' hidxB'D C bad good guard hB'D hsplit hbad with
        ⟨⟨d1, idxV⟩, hlen1, hge1, hidxV1, hV1, hold1⟩
      dsimp only at hlen1 hge1 hidxV1 hV1 hold1
      have hbadLen : bad.length ≤ k * n :=
        Nat.le_trans (List.length_filter_le _ _) (turanDPClause_length_le n k hk b' t)
      have hgeSt1 : st.deriv.steps.length ≤ d1.steps.length := Nat.le_trans hge hge1
      have hpres1 : ∀ j < st.deriv.steps.length, d1.clauses[j]? = st.deriv.clauses[j]? := by
        intro j hj
        rw [hold1 j (Nat.lt_of_lt_of_le hj hge), hpres j hj]
      let res := ih d1 hgeSt1 hpres1 (fun u hu => hvs u (by simp [hu]))
      refine
        { deriv := res.deriv
          witness := fun u hu => by
            by_cases huv : u = v
            · subst huv
              refine ⟨idxV, Nat.lt_of_lt_of_le hidxV1 res.ge_len, ?_⟩
              rw [res.pres idxV hidxV1, hV1]
            · have huVs : u ∈ vs := by
                rcases List.mem_cons.mp hu with rfl | h
                · exact absurd rfl huv
                · exact h
              exact res.witness u huVs
          len_le := by
            have hmul : 2 * bad.length + 1 ≤ 2 * (k * n) + 1 := by omega
            calc res.deriv.steps.length ≤ d1.steps.length + vs.length * (2 * (k * n) + 1) :=
                  res.len_le
              _ ≤ (d.steps.length + (2 * (k * n) + 1)) + vs.length * (2 * (k * n) + 1) := by
                  omega
              _ = d.steps.length + (v :: vs).length * (2 * (k * n) + 1) := by
                    simp only [List.length_cons]
                    ring
          ge_len := Nat.le_trans hge1 res.ge_len
          pres := fun j hj => by
            rw [res.pres j (Nat.lt_of_lt_of_le hj hge1), hold1 j hj] }

/-- Derive `turanDPClause n k hk b (t + 1)` from `TuranDPState n k hk t` for any target
mask `b` with `b.count false ≤ t`, preserving all steps in `st.deriv` and extending `d`. -/
def turanDPStepOne {n k : Nat} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (t : Nat) (ht : t < k) (st : TuranDPState n k hk t)
    (b : List Bool) (hbLen : b.length = k - 1) (hbCnt : b.count false ≤ t)
    (d : DAGDerivation (paramCliqueCNF (turanGraph n (k - 1)) k))
    (hge : st.deriv.steps.length ≤ d.steps.length)
    (hpres : ∀ j < st.deriv.steps.length, d.clauses[j]? = st.deriv.clauses[j]?) :
    { p : DAGDerivation (paramCliqueCNF (turanGraph n (k - 1)) k) × Nat //
      p.1.steps.length ≤ d.steps.length + (2 * k * n ^ 2 + 2 * n + 4) ∧
      d.steps.length ≤ p.1.steps.length ∧
      p.2 < p.1.steps.length ∧
      p.1.clauses[p.2]? = some (turanDPClause n k hk b (t + 1)) ∧
      ∀ j < d.steps.length, p.1.clauses[j]? = d.clauses[j]? } := by
  by_cases hbStrict : b.count false < t
  · rcases st.lookup b hbLen hbStrict with ⟨idxB, hidxBSt, hBSt⟩
    have hidxBD : idxB < d.steps.length := Nat.lt_of_lt_of_le hidxBSt hge
    have hBD : d.clauses[idxB]? = some (turanDPClause n k hk b t) := by
      rw [hpres idxB hidxBSt, hBSt]
    have hvW : (DAGResStep.weaken idxB (turanDPClause n k hk b (t + 1))).isValid
        (paramCliqueCNF (turanGraph n (k - 1)) k) d.clauses = true := by
      simp only [DAGResStep.isValid, hBD, List.all_eq_true, decide_eq_true_eq]
      intro lt hlt
      rw [mem_turanDPClause] at hlt ⊢
      rcases hlt with ⟨p, v, hpLt, hvCol, rfl⟩
      exact ⟨p, v, Nat.lt_succ_of_lt hpLt, hvCol, rfl⟩
    let d1 := d.push (.weaken idxB (turanDPClause n k hk b (t + 1))) hvW
    refine ⟨(d1, d.steps.length), ?_, ?_, ?_,
      d.push_clauses_new (.weaken idxB (turanDPClause n k hk b (t + 1))) hvW, ?_⟩
    · dsimp only [d1]
      rw [d.push_length (.weaken idxB (turanDPClause n k hk b (t + 1))) hvW]
      omega
    · dsimp only [d1]
      rw [d.push_length (.weaken idxB (turanDPClause n k hk b (t + 1))) hvW]
      omega
    · simp [d1]
    · intro j hj
      exact d.push_clauses_old (.weaken idxB (turanDPClause n k hk b (t + 1))) hvW hj
  · have hbEq : b.count false = t := by omega
    let pT : Fin k := ⟨t, ht⟩
    let badVerts : List (Fin n) :=
      (List.finRange n).filter fun v => !(b.getD (cliqueColor hk v).val false)
    let goodVerts : List (Fin n) :=
      (List.finRange n).filter fun v => b.getD (cliqueColor hk v).val false
    have hbadSpec : ∀ v ∈ badVerts, b.getD (cliqueColor hk v).val false = false := by
      intro v hv
      simpa [badVerts] using (List.mem_filter.mp hv).2
    let badRes := turanDeriveBadVerts hk hn t ht st b hbLen hbEq d hge hpres badVerts hbadSpec
    let d1 := badRes.deriv
    let fBad := badRes.witness
    have hlen1 : d1.steps.length ≤ d.steps.length + badVerts.length * (2 * (k * n) + 1) :=
      badRes.len_le
    have hge1 : d.steps.length ≤ d1.steps.length := badRes.ge_len
    have hold1 := badRes.pres
    have hvAx : (DAGResStep.axiomClause (cliqueTotalityClause n k pT)).isValid
        (paramCliqueCNF (turanGraph n (k - 1)) k) d1.clauses = true := by
      simp [DAGResStep.isValid, cliqueTotalityClause_mem]
    let d2 := d1.push (.axiomClause (cliqueTotalityClause n k pT)) hvAx
    let idxTot := d1.steps.length
    have hTot2 : d2.clauses[idxTot]? = some (cliqueTotalityClause n k pT) :=
      d1.push_clauses_new _ _
    let badLits : List (Lit (cliqueVars n k)) := badVerts.map fun v => Lit.mk (cliqueVar n k pT v) true
    let goodLits : List (Lit (cliqueVars n k)) :=
      goodVerts.map fun v => Lit.mk (cliqueVar n k pT v) true
    let outMid : List (Lit (cliqueVars n k)) := goodLits ++ turanDPClause n k hk b t
    have hvW2 : (DAGResStep.weaken idxTot (badLits ++ outMid)).isValid
        (paramCliqueCNF (turanGraph n (k - 1)) k) d2.clauses = true := by
      simp only [DAGResStep.isValid, hTot2, List.all_eq_true, decide_eq_true_eq]
      intro lt hlt
      rcases List.mem_map.mp hlt with ⟨v, hv, rfl⟩
      by_cases hbv : b.getD (cliqueColor hk v).val false = true
      · refine List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨v, ?_, rfl⟩))
        exact List.mem_filter.mpr ⟨hv, hbv⟩
      · have hbf : b.getD (cliqueColor hk v).val false = false := Bool.eq_false_iff.mpr hbv
        refine List.mem_append_left _ (List.mem_map.mpr ⟨v, ?_, rfl⟩)
        exact List.mem_filter.mpr ⟨hv, by rw [hbf]; rfl⟩
    let d3 := d2.push (.weaken idxTot (badLits ++ outMid)) hvW2
    let idxMid := d2.steps.length
    have hidxMid3 : idxMid < d3.steps.length := by simp [d3, idxMid]
    have hMid3 : d3.clauses[idxMid]? = some (badLits ++ outMid) := d2.push_clauses_new _ _
    let htailSign3 : ∀ l ∈ badLits, l.sign = true := by
      intro l hl
      rcases List.mem_map.mp hl with ⟨v, _, rfl⟩
      rfl
    let htailWit3 : ∀ l ∈ badLits, DAGTailWitness d3 outMid l.var := fun l hl => by
      let v : Fin n := ⟨l.var.val % n, Nat.mod_lt _ hn⟩
      have hvSpec : v ∈ badVerts ∧ Lit.mk (cliqueVar n k pT v) true = l := by
        rcases List.mem_map.mp hl with ⟨v₀, hv₀, rfl⟩
        have hvEq : v = v₀ := Fin.ext (by
          dsimp [v, cliqueVar]
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v₀.isLt])
        rw [hvEq]
        exact ⟨hv₀, rfl⟩
      let fPair := fBad v hvSpec.1
      have hidxV2 : fPair.1 < d2.steps.length := by
        have hd2 : d2.steps.length = d1.steps.length + 1 :=
          d1.push_length (.axiomClause (cliqueTotalityClause n k pT)) hvAx
        have h1 : fPair.1 < d1.steps.length := fPair.2.1
        omega
      have hidxV3 : fPair.1 < d3.steps.length := by
        have hd3 : d3.steps.length = d2.steps.length + 1 :=
          d2.push_length (.weaken idxTot (badLits ++ outMid)) hvW2
        omega
      exact
        { idx := fPair.1
          tail := turanDPClause n k hk b t
          idx_lt := hidxV3
          tail_sub := fun x hx => List.mem_append_right _ hx
          clause_eq := by
            have heqV : l.var = cliqueVar n k pT v := by rw [← hvSpec.2]
            rw [heqV, d2.push_clauses_old _ _ hidxV2, d1.push_clauses_old _ _ fPair.2.1, fPair.2.2] }
    rcases dagResolveWithTails d3 idxMid hidxMid3 badLits outMid hMid3 htailSign3 htailWit3 with
      ⟨⟨d4, idxOut⟩, hlen4, hge4, hidxOut4, hOut4, hold4⟩
    dsimp only at hlen4 hge4 hidxOut4 hOut4 hold4
    have hvW4 : (DAGResStep.weaken idxOut (turanDPClause n k hk b (t + 1))).isValid
        (paramCliqueCNF (turanGraph n (k - 1)) k) d4.clauses = true := by
      simp only [DAGResStep.isValid, hOut4, List.all_eq_true, decide_eq_true_eq]
      intro lt hlt
      rcases List.mem_append.mp hlt with hgl | hdp
      · rcases List.mem_map.mp hgl with ⟨v, hv, rfl⟩
        have hvCol : b.getD (cliqueColor hk v).val false = true := (List.mem_filter.mp hv).2
        exact (mem_turanDPClause hk b (t + 1)).mpr ⟨pT, v, by simp [pT], hvCol, rfl⟩
      · rw [mem_turanDPClause] at hdp ⊢
        rcases hdp with ⟨p, v, hpLt, hvCol, rfl⟩
        exact ⟨p, v, Nat.lt_succ_of_lt hpLt, hvCol, rfl⟩
    let d5 := d4.push (.weaken idxOut (turanDPClause n k hk b (t + 1))) hvW4
    let idxFin := d4.steps.length
    have hbadVLen : badVerts.length ≤ n := by
      unfold badVerts
      have hfl := List.length_filter_le (fun v : Fin n => !(b.getD (cliqueColor hk v).val false))
        (List.finRange n)
      rw [List.length_finRange] at hfl
      exact hfl
    have hbadLitsLen : badLits.length ≤ n := by simpa [badLits] using hbadVLen
    have hd2 : d2.steps.length = d1.steps.length + 1 := d1.push_length _ _
    have hd3 : d3.steps.length = d2.steps.length + 1 := d2.push_length _ _
    have hd5 : d5.steps.length = d4.steps.length + 1 := d4.push_length _ _
    refine ⟨(d5, idxFin), ?_, ?_, by dsimp only; simp [d5, idxFin],
      d4.push_clauses_new (.weaken idxOut (turanDPClause n k hk b (t + 1))) hvW4, ?_⟩
    · dsimp only
      calc d5.steps.length = d4.steps.length + 1 := hd5
        _ ≤ d3.steps.length + badLits.length + 1 := by omega
        _ = d1.steps.length + badLits.length + 3 := by omega
        _ ≤ d.steps.length + badVerts.length * (2 * (k * n) + 1) + badLits.length + 3 := by omega
        _ ≤ d.steps.length + n * (2 * (k * n) + 1) + n + 3 := by
              have hmul := Nat.mul_le_mul_right (2 * (k * n) + 1) hbadVLen
              omega
        _ = d.steps.length + (2 * k * n ^ 2 + 2 * n + 3) := by ring
        _ ≤ d.steps.length + (2 * k * n ^ 2 + 2 * n + 4) := by omega
    · dsimp only
      omega
    · intro j hj
      dsimp only
      have hj1 : j < d1.steps.length := Nat.lt_of_lt_of_le hj hge1
      have hj2 : j < d2.steps.length := by omega
      have hj3 : j < d3.steps.length := by omega
      have hj4 : j < d4.steps.length := Nat.lt_of_lt_of_le hj3 hge4
      rw [d4.push_clauses_old (.weaken idxOut (turanDPClause n k hk b (t + 1))) hvW4 hj4, hold4 j hj3,
        d2.push_clauses_old (.weaken idxTot (badLits ++ outMid)) hvW2 hj2,
        d1.push_clauses_old (.axiomClause (cliqueTotalityClause n k pT)) hvAx hj1, hold1 j hj]

/-- Output bundle of `turanDPFoldMasks`: extended derivation plus lookup on `todo`. -/
structure TuranMaskFoldOut (n k : Nat) (hk : 2 ≤ k) (t : Nat)
    (st : TuranDPState n k hk t) (todo : List (List Bool)) where
  -- Extended DAG derivation.
  deriv : DAGDerivation (paramCliqueCNF (turanGraph n (k - 1)) k)
  -- Derived step index for each color mask `b ∈ todo`.
  witness : ∀ b ∈ todo, { idx : Nat //
    idx < deriv.steps.length ∧
    deriv.clauses[idx]? = some (turanDPClause n k hk b (t + 1)) }
  -- Step-count upper bound.
  len_le : deriv.steps.length ≤ st.deriv.steps.length + todo.length * (2 * k * n ^ 2 + 2 * n + 4)
  -- Monotonicity relative to `st.deriv`.
  ge_len : st.deriv.steps.length ≤ deriv.steps.length
  -- Preservation of earlier clauses from `st.deriv`.
  pres : ∀ j < st.deriv.steps.length, deriv.clauses[j]? = st.deriv.clauses[j]?

/-- Fold `turanDPStepOne` over a list of color masks to advance from level `t` to `t + 1`. -/
def turanDPFoldMasks {n k : Nat} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (t : Nat) (ht : t < k) (st : TuranDPState n k hk t) :
    ∀ todo : List (List Bool),
      (∀ b ∈ todo, b.length = k - 1 ∧ b.count false ≤ t) →
      TuranMaskFoldOut n k hk t st todo
  | [], _ =>
      { deriv := st.deriv
        witness := fun _ h => nomatch h
        len_le := by simp
        ge_len := Nat.le_refl _
        pres := fun _ _ => rfl }
  | b0 :: bs, htodo => by
      let fold1 := turanDPFoldMasks hk hn t ht st bs (fun b hb => htodo b (by simp [hb]))
      have hb0 := htodo b0 (by simp)
      rcases turanDPStepOne hk hn t ht st b0 hb0.1 hb0.2 fold1.deriv fold1.ge_len fold1.pres with
        ⟨⟨d2, idx0⟩, hlen2, hge2, hidx0, hc0, hpres2⟩
      dsimp only at hlen2 hge2 hidx0 hc0 hpres2
      refine
        { deriv := d2
          witness := fun b hb => by
            by_cases heq : b = b0
            · subst heq
              exact ⟨idx0, hidx0, hc0⟩
            · have hbs : b ∈ bs := by
                rcases List.mem_cons.mp hb with rfl | h
                · exact absurd rfl heq
                · exact h
              rcases fold1.witness b hbs with ⟨idxB, hidxB1, hB1⟩
              refine ⟨idxB, Nat.lt_of_lt_of_le hidxB1 hge2, ?_⟩
              rw [hpres2 idxB hidxB1, hB1]
          len_le := by
            calc d2.steps.length ≤ fold1.deriv.steps.length + (2 * k * n ^ 2 + 2 * n + 4) := hlen2
              _ ≤ st.deriv.steps.length + bs.length * (2 * k * n ^ 2 + 2 * n + 4) +
                    (2 * k * n ^ 2 + 2 * n + 4) := by have := fold1.len_le; omega
              _ = st.deriv.steps.length + (b0 :: bs).length * (2 * k * n ^ 2 + 2 * n + 4) := by
                    simp only [List.length_cons]
                    ring
          ge_len := Nat.le_trans fold1.ge_len hge2
          pres := fun j hj => by
            rw [hpres2 j (Nat.lt_of_lt_of_le hj fold1.ge_len), fold1.pres j hj] }

/-- Advance one full level `t → t + 1` in the subset-DP table (`≤ 2 ^ (k - 1) * (2kn^2 + 2n + 4)` steps). -/
def turanDPStepLevel {n k : Nat} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (t : Nat) (ht : t < k) (st : TuranDPState n k hk t) :
    { st' : TuranDPState n k hk (t + 1) //
      st'.deriv.steps.length ≤
        st.deriv.steps.length + 2 ^ (k - 1) * (2 * k * n ^ 2 + 2 * n + 4) } := by
  let todo := (allBoolLists (k - 1)).filter fun b => decide (b.count false ≤ t)
  have htodo : ∀ b ∈ todo, b.length = k - 1 ∧ b.count false ≤ t := by
    intro b hb
    rcases List.mem_filter.mp hb with ⟨hmem, hcnt⟩
    exact ⟨mem_allBoolLists.mp hmem, of_decide_eq_true hcnt⟩
  let folded := turanDPFoldMasks hk hn t ht st todo htodo
  have htodoLen : todo.length ≤ 2 ^ (k - 1) := by
    have h1 := List.length_filter_le (p := fun b : List Bool => decide (b.count false ≤ t))
      (l := allBoolLists (k - 1))
    rw [allBoolLists_length] at h1
    exact h1
  refine ⟨{ deriv := folded.deriv, lookup := fun b hbLen hbCnt => ?_ }, ?_⟩
  · have hbMem : b ∈ todo := List.mem_filter.mpr
      ⟨mem_allBoolLists.mpr hbLen, decide_eq_true (Nat.lt_succ_iff.mp hbCnt)⟩
    exact folded.witness b hbMem
  · have hmul := Nat.mul_le_mul_right (2 * k * n ^ 2 + 2 * n + 4) htodoLen
    exact Nat.le_trans folded.len_le (Nat.add_le_add_left hmul _)

/-- Iterate `turanDPStepLevel` for `r` steps (`1 + r ≤ k`), reaching `TuranDPState n k hk (1 + r)`. -/
def turanDPBuild {n k : Nat} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ∀ r : Nat, 1 + r ≤ k →
      { st : TuranDPState n k hk (1 + r) //
        st.deriv.steps.length ≤ 2 + r * (2 ^ (k - 1) * (2 * k * n ^ 2 + 2 * n + 4)) }
  | 0, _ => ⟨turanDPBase n k hk, by simp [turanDPBase]⟩
  | r + 1, hr => by
      rcases turanDPBuild hk hn r (by omega) with ⟨st, hlen⟩
      rcases turanDPStepLevel hk hn (1 + r) (by omega) st with ⟨st', hlen'⟩
      refine ⟨st', ?_⟩
      calc st'.deriv.steps.length
          ≤ st.deriv.steps.length + 2 ^ (k - 1) * (2 * k * n ^ 2 + 2 * n + 4) := hlen'
        _ ≤ 2 + r * (2 ^ (k - 1) * (2 * k * n ^ 2 + 2 * n + 4)) +
              2 ^ (k - 1) * (2 * k * n ^ 2 + 2 * n + 4) := by omega
        _ = 2 + (r + 1) * (2 ^ (k - 1) * (2 * k * n ^ 2 + 2 * n + 4)) := by ring

/-- Explicit `O(2 ^ k · k · n ^ 2)` general `DAGResProof` refuting
`paramCliqueCNF (turanGraph n (k - 1)) k` whenever `2 ≤ k`. -/
def turanClique_dagResProof (n k : Nat) (hk : 2 ≤ k) :
    { π : DAGResProof (paramCliqueCNF (turanGraph n (k - 1)) k) //
      π.size ≤ 2 ^ k * (2 * k ^ 2 * n ^ 2 + 2 * k * n + 4 * k) + 3 } := by
  by_cases hn : 1 ≤ n
  · rcases turanDPBuild hk hn (k - 1) (by omega) with ⟨st, hlen⟩
    let bZero := List.replicate (k - 1) false
    have hbLen : bZero.length = k - 1 := List.length_replicate
    have hbCnt : bZero.count false < 1 + (k - 1) := by
      have : bZero.count false = k - 1 := by simp [bZero]
      omega
    rcases st.lookup bZero hbLen hbCnt with ⟨idx0, hidx0, hC0⟩
    rw [turanDPClause_replicate_false] at hC0
    have hvFin : (DAGResStep.weaken idx0 []).isValid
        (paramCliqueCNF (turanGraph n (k - 1)) k) st.deriv.clauses = true := by
      simp [DAGResStep.isValid, hC0]
    let dFin := st.deriv.push (.weaken idx0 []) hvFin
    have hdNe : dFin.steps ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hlast : (dFin.steps.getLast hdNe).clause = [] := by
      simp [dFin, DAGDerivation.push, List.getLast_append_of_ne_nil, DAGResStep.clause]
    refine ⟨⟨dFin.steps, dFin.valid, hdNe, hlast⟩, ?_⟩
    have hsz : dFin.steps.length = st.deriv.steps.length + 1 := st.deriv.push_length _ _
    have hpow : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hksub : k - 1 ≤ k := Nat.sub_le k 1
    have hmul1 : 2 ^ (k - 1) * (2 * k * n ^ 2 + 2 * n + 4) ≤
        2 ^ k * (2 * k * n ^ 2 + 2 * n + 4) := Nat.mul_le_mul_right _ hpow
    have hmul2 : (k - 1) * (2 ^ (k - 1) * (2 * k * n ^ 2 + 2 * n + 4)) ≤
        k * (2 ^ k * (2 * k * n ^ 2 + 2 * n + 4)) := Nat.mul_le_mul hksub hmul1
    have hring : k * (2 ^ k * (2 * k * n ^ 2 + 2 * n + 4)) =
        2 ^ k * (2 * k ^ 2 * n ^ 2 + 2 * k * n + 4 * k) := by ring
    dsimp [DAGResProof.size]
    omega
  · have hn0 : n = 0 := by omega
    subst hn0
    let p0 : Fin k := ⟨0, by omega⟩
    have hnilMem : ([] : Clause (cliqueVars 0 k)) ∈ paramCliqueCNF (turanGraph 0 (k - 1)) k := by
      simpa [cliqueTotalityClause] using cliqueTotalityClause_mem (turanGraph 0 (k - 1)) k p0
    have hvAx : dagStepsValid (paramCliqueCNF (turanGraph 0 (k - 1)) k) [] [.axiomClause []] =
        true := by
      simp [dagStepsValid, DAGResStep.isValid, hnilMem]
    refine ⟨⟨[.axiomClause []], hvAx, List.cons_ne_nil _ _, rfl⟩, ?_⟩
    dsimp [DAGResProof.size]
    omega

/-- Lift `turanClique_dagResProof` directly into `WeightedDAGResProof` of identical size. -/
def turanClique_weightedDAGResProof (n k : Nat) (hk : 2 ≤ k) :
    { π : WeightedDAGResProof (paramCliqueCNF (turanGraph n (k - 1)) k) k //
      π.size ≤ 2 ^ k * (2 * k ^ 2 * n ^ 2 + 2 * k * n + 4 * k) + 3 } := by
  rcases turanClique_dagResProof n k hk with ⟨π, hsz⟩
  refine ⟨WeightedDAGResProof.ofDAGResProof π, ?_⟩
  change π.size ≤ 2 ^ k * (2 * k ^ 2 * n ^ 2 + 2 * k * n + 4 * k) + 3
  exact hsz

/-- All variable coordinates belonging to Turán color class `c : Fin (k - 1)`. -/
def colorVarsList (n k : Nat) (hk : 2 ≤ k) (c : Fin (k - 1)) : List (Fin (cliqueVars n k)) :=
  (List.finRange k).flatMap fun p =>
    ((List.finRange n).filter (fun v => decide (cliqueColor hk v = c))).map (cliqueVar n k p)

/-- Membership characterization for `colorVarsList`. -/
theorem mem_colorVarsList {n k : Nat} (hk : 2 ≤ k) (c : Fin (k - 1))
    {w : Fin (cliqueVars n k)} :
    w ∈ colorVarsList n k hk c ↔
      ∃ p : Fin k, ∃ v : Fin n, cliqueColor hk v = c ∧ w = cliqueVar n k p v := by
  unfold colorVarsList
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨p, _, hw⟩
    rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩
    exact ⟨p, v, of_decide_eq_true (List.mem_filter.mp hv).2, rfl⟩
  · rintro ⟨p, v, hcol, rfl⟩
    exact ⟨p, List.mem_finRange _, List.mem_map.mpr
      ⟨v, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hcol⟩, rfl⟩⟩

/-- Every `colorVarsList` is duplicate-free (`Nodup`). -/
theorem colorVarsList_nodup (n k : Nat) (hk : 2 ≤ k) (c : Fin (k - 1)) :
    (colorVarsList n k hk c).Nodup := by
  let fiber := fun p : Fin k =>
    ((List.finRange n).filter (fun v => decide (cliqueColor hk v = c))).map (cliqueVar n k p)
  have hfibNd : ∀ p : Fin k, (fiber p).Nodup := by
    intro p
    exact ((List.nodup_finRange n).filter _).map fun _ _ h => (cliqueVar_injective h).2
  suffices hL : ∀ ps : List (Fin k), ps.Nodup → (ps.flatMap fiber).Nodup by
    exact hL (List.finRange k) (List.nodup_finRange k)
  intro ps hps
  induction ps with
  | nil => simp
  | cons p qs ih =>
      have hnd := List.nodup_cons.mp hps
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hfibNd p, ih hnd.2, fun a ha b hb heq => ?_⟩
      subst heq
      rcases List.mem_map.mp ha with ⟨v₁, _, h1⟩
      rcases List.mem_flatMap.mp hb with ⟨q, hq, hb2⟩
      rcases List.mem_map.mp hb2 with ⟨v₂, _, h2⟩
      rw [← h1] at h2
      exact hnd.1 ((cliqueVar_injective h2).1 ▸ hq)

/-- Length of `colorVarsList` is at most `k * n`. -/
theorem colorVarsList_length_le (n k : Nat) (hk : 2 ≤ k) (c : Fin (k - 1)) :
    (colorVarsList n k hk c).length ≤ k * n := by
  unfold colorVarsList
  refine Nat.le_trans (list_flatMap_length_le _ _ n fun p _ => ?_) ?_
  · rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  · simp [List.length_finRange]

/-- Whenever `c.val < n`, `colorVarsList n k hk c` is nonempty. -/
theorem colorVarsList_ne_nil_of_lt {n k : Nat} (hk : 2 ≤ k) {c : Fin (k - 1)} (hc : c.val < n) :
    colorVarsList n k hk c ≠ [] := by
  intro heq
  let p0 : Fin k := ⟨0, by omega⟩
  let v0 : Fin n := ⟨c.val, hc⟩
  have hcol : cliqueColor hk v0 = c := by
    apply Fin.ext
    dsimp [cliqueColor, v0]
    exact Nat.mod_eq_of_lt c.isLt
  have hmem : cliqueVar n k p0 v0 ∈ colorVarsList n k hk c :=
    (mem_colorVarsList hk c).mpr ⟨p0, v0, hcol, rfl⟩
  rw [heq] at hmem
  cases hmem

/-- Every pair of distinct variables inside `colorVarsList n k hk c` yields an axiom
`negPairClause u v ∈ paramCliqueCNF (turanGraph n (k - 1)) k`. -/
theorem colorVarsList_negPair_mem {n k : Nat} (hk : 2 ≤ k) (c : Fin (k - 1))
    {u v : Fin (cliqueVars n k)} (hu : u ∈ colorVarsList n k hk c)
    (hv : v ∈ colorVarsList n k hk c) (hne : u ≠ v) :
    negPairClause u v ∈ paramCliqueCNF (turanGraph n (k - 1)) k := by
  rcases (mem_colorVarsList hk c).mp hu with ⟨p₁, v₁, hc₁, rfl⟩
  rcases (mem_colorVarsList hk c).mp hv with ⟨p₂, v₂, hc₂, rfl⟩
  by_cases hp : p₁ = p₂
  · subst hp
    have hvne : v₁ ≠ v₂ := fun he => hne (by subst he; rfl)
    exact cliqueIntraPair_mem (turanGraph n (k - 1)) k p₁ hvne
  · have hadj : (turanGraph n (k - 1)).adj v₁ v₂ = false := by
      simp only [turanGraph, decide_eq_false_iff_not, not_not]
      have heq := congrArg Fin.val (hc₁.trans hc₂.symm)
      simpa [cliqueColor] using heq
    exact cliqueEdgePair_mem (turanGraph n (k - 1)) k hp hadj

/-- Derive `atMostOneLineq (colorVarsList n k hk c)` for every active color `c ∈ cs`
in at most `4 * cs.length * (k * n) ^ 2` Cutting Planes steps. -/
def turanCP_deriveColors {n k : Nat} (hk : 2 ≤ k)
    (d : CPDerivation (paramCliqueCNF (turanGraph n (k - 1)) k)) :
    ∀ cs : List (Fin (k - 1)), (∀ c ∈ cs, c.val < n) →
      { p : CPDerivation (paramCliqueCNF (turanGraph n (k - 1)) k) × (Fin (k - 1) → Nat) //
        p.1.steps.length ≤ d.steps.length + cs.length * (4 * (k * n) ^ 2) ∧
        d.steps.length ≤ p.1.steps.length ∧
        (∀ j < d.steps.length, p.1.out.getD j (CPLineq.zero (cliqueVars n k)) =
          d.out.getD j (CPLineq.zero (cliqueVars n k))) ∧
        ∀ c ∈ cs, p.2 c < p.1.steps.length ∧
          p.1.out.getD (p.2 c) (CPLineq.zero (cliqueVars n k)) =
            atMostOneLineq (colorVarsList n k hk c) }
  | [], _ => ⟨(d, fun _ => 0), by simp, Nat.le_refl _, fun _ _ => rfl, fun _ hc => by cases hc⟩
  | c :: cs, hcs => by
      have hcLt : c.val < n := hcs c (by simp)
      rcases cpDeriveAtMostOne d (colorVarsList n k hk c) (colorVarsList_nodup n k hk c)
          (colorVarsList_ne_nil_of_lt hk hcLt)
          (fun u hu v hv hne => colorVarsList_negPair_mem hk c hu hv hne) with
        ⟨d1, hd1Len, hd1Lt, hd1Last, hd1Old⟩
      let idxC := d1.steps.length - 1
      have hidxC1 : idxC < d1.steps.length := Nat.sub_lt (by omega) (by omega)
      rcases turanCP_deriveColors hk d1 cs (fun c' hc' => hcs c' (by simp [hc'])) with
        ⟨⟨d2, f2⟩, hd2Len, hd2Ge, hd2Old, hf2⟩
      dsimp only at hd2Len hd2Ge hd2Old hf2
      refine ⟨(d2, fun c' => if c' = c then idxC else f2 c'), ?_, ?_, ?_, ?_⟩
      · dsimp only
        have hcl : (colorVarsList n k hk c).length ^ 2 ≤ (k * n) ^ 2 :=
          Nat.pow_le_pow_left (colorVarsList_length_le n k hk c) 2
        have hmul : 4 * (colorVarsList n k hk c).length ^ 2 ≤ 4 * (k * n) ^ 2 := by omega
        calc d2.steps.length ≤ d1.steps.length + cs.length * (4 * (k * n) ^ 2) := hd2Len
          _ ≤ (d.steps.length + 4 * (k * n) ^ 2) + cs.length * (4 * (k * n) ^ 2) := by omega
          _ = d.steps.length + (c :: cs).length * (4 * (k * n) ^ 2) := by
                simp only [List.length_cons]
                ring
      · dsimp only
        exact Nat.le_trans (Nat.le_of_lt hd1Lt) hd2Ge
      · intro j hj
        dsimp only
        rw [hd2Old j (Nat.lt_trans hj hd1Lt), hd1Old j hj]
      · intro c' hc'
        dsimp only
        by_cases heq : c' = c
        · subst heq
          simp only [↓reduceIte]
          refine ⟨Nat.lt_of_lt_of_le hidxC1 hd2Ge, ?_⟩
          rw [hd2Old idxC hidxC1, hd1Last]
        · have hcsMem : c' ∈ cs := by
            rcases List.mem_cons.mp hc' with rfl | h
            · exact absurd rfl heq
            · exact h
          simpa [heq] using hf2 c' hcsMem

/-- Push all slot totality axioms `cliqueTotalityClause n k p` for `p ∈ ps`. -/
def turanCP_pushTotalities {n k : Nat} (_hk : 2 ≤ k)
    (d : CPDerivation (paramCliqueCNF (turanGraph n (k - 1)) k)) :
    ∀ ps : List (Fin k),
      { p : CPDerivation (paramCliqueCNF (turanGraph n (k - 1)) k) × (Fin k → Nat) //
        p.1.steps.length ≤ d.steps.length + ps.length ∧
        d.steps.length ≤ p.1.steps.length ∧
        (∀ j < d.steps.length, p.1.out.getD j (CPLineq.zero (cliqueVars n k)) =
          d.out.getD j (CPLineq.zero (cliqueVars n k))) ∧
        ∀ q ∈ ps, p.2 q < p.1.steps.length ∧
          p.1.out.getD (p.2 q) (CPLineq.zero (cliqueVars n k)) =
            clauseToCPLineq (cliqueTotalityClause n k q) }
  | [] => ⟨(d, fun _ => 0), by simp, Nat.le_refl _, fun _ _ => rfl, fun _ h => by cases h⟩
  | q :: qs => by
      have hvC : CPStep.isValid (paramCliqueCNF (turanGraph n (k - 1)) k) d.out
          (.axiomClause (cliqueTotalityClause n k q)) = true := by
        simp [CPStep.isValid, cliqueTotalityClause_mem]
      let d1 := d.push (.axiomClause (cliqueTotalityClause n k q)) hvC
      let idxQ := d.steps.length
      have hidxQ1 : idxQ < d1.steps.length := by simp [d1, idxQ, d.push_length]
      rcases turanCP_pushTotalities _hk d1 qs with ⟨⟨d2, f2⟩, hd2Len, hd2Ge, hd2Old, hf2⟩
      dsimp only at hd2Len hd2Ge hd2Old hf2
      refine ⟨(d2, fun q' => if q' = q then idxQ else f2 q'), ?_, ?_, ?_, ?_⟩
      · dsimp only
        have hd1Len : d1.steps.length = d.steps.length + 1 := d.push_length _ _
        simp only [List.length_cons]
        omega
      · dsimp only
        have hd1Len : d1.steps.length = d.steps.length + 1 := d.push_length _ _
        omega
      · intro j hj
        dsimp only
        have hd1Len : d1.steps.length = d.steps.length + 1 := d.push_length _ _
        have hj1 : j < d1.steps.length := by omega
        rw [hd2Old j hj1, d.push_getD_old _ _ hj]
      · intro q' hq'
        dsimp only
        by_cases heq : q' = q
        · subst heq
          simp only [↓reduceIte]
          refine ⟨Nat.lt_of_lt_of_le hidxQ1 hd2Ge, ?_⟩
          rw [hd2Old idxQ hidxQ1]
          exact d.push_getD_new _ hvC
        · have hqs : q' ∈ qs := by
            rcases List.mem_cons.mp hq' with rfl | h
            · exact absurd rfl heq
            · exact h
          simpa [heq] using hf2 q' hqs

/-- Linear translation of `cliqueTotalityClause n k p` whenever `1 ≤ n`. -/
theorem clauseToCPLineq_cliqueTotality {n k : Nat} (hn : 1 ≤ n) (p : Fin k) :
    clauseToCPLineq (cliqueTotalityClause n k p) =
      ⟨fun w => if w.val / n = p.val then 1 else 0, 1⟩ := by
  apply cpLineq_eq_of
  · intro w
    rcases cliqueVar_surjective w with ⟨p', v', hpw⟩
    have hpDiv : w.val / n = p'.val := by rw [← hpw, cliqueVar_div_eq hn p' v']
    simp only [clauseToCPLineq, cliqueTotalityClause, intSum_map]
    by_cases hdiv : w.val / n = p.val
    · have hpEq : p' = p := Fin.ext (by omega)
      subst hpEq
      simp only [hdiv, ↓reduceIte]
      apply intSum_nodup_indicator_one (List.finRange n) (List.nodup_finRange n)
        (fun v => cliqueVar n k p' v == w) v' (List.mem_finRange v')
      intro v _
      rw [beq_iff_eq, ← hpw]
      exact ⟨fun he => (cliqueVar_injective he).2, fun he => by subst he; rfl⟩
    · simp only [hdiv, ↓reduceIte]
      apply intSum_indicator_zero (List.finRange n) (fun v => cliqueVar n k p v == w)
      intro v _
      rw [beq_false_of_ne]
      intro he
      rw [← hpw] at he
      have := congrArg Fin.val (cliqueVar_injective he).1
      omega
  · simp only [clauseToCPLineq, cliqueTotalityClause, intSum_map]
    have hz := intSum_indicator_zero (List.finRange n) (fun _ => false) (fun _ _ => rfl)
    have h0 : (intSum (List.finRange n) fun _ : Fin n => (0 : Int)) = 0 := by simpa using hz
    simp [h0]

/-- Short `O(k ^ 3 · n ^ 2)` Cutting Planes refutation of
`paramCliqueCNF (turanGraph n (k - 1)) k` whenever `2 ≤ k`. -/
def turanClique_cpProof (n k : Nat) (hk : 2 ≤ k) :
    { π : CPProof (paramCliqueCNF (turanGraph n (k - 1)) k) //
      π.steps.length ≤ 4 * k ^ 3 * n ^ 2 + 4 * k + 4 } := by
  by_cases hn : 1 ≤ n
  · let d0 : CPDerivation (paramCliqueCNF (turanGraph n (k - 1)) k) := ⟨[], rfl⟩
    let activeColors := (List.finRange (k - 1)).filter fun c => decide (c.val < n)
    have hact : ∀ c ∈ activeColors, c.val < n := fun c hc =>
      of_decide_eq_true (List.mem_filter.mp hc).2
    rcases turanCP_deriveColors hk d0 activeColors hact with
      ⟨⟨d1, fCol⟩, hlen1, _, _, hfCol⟩
    dsimp only at hlen1 hfCol
    rcases turanCP_pushTotalities hk d1 (List.finRange k) with
      ⟨⟨d2, fTot⟩, hlen2, hge2, hold2, hfTot⟩
    dsimp only at hlen2 hge2 hold2 hfTot
    let idxsC := activeColors.map fCol
    let idxsT := (List.finRange k).map fTot
    let allIdxs := idxsC ++ idxsT
    have hne : allIdxs ≠ [] := by
      intro hz
      have := congrArg List.length hz
      simp only [allIdxs, idxsC, idxsT, List.length_append, List.length_map,
        List.length_finRange, List.length_nil] at this
      omega
    have hbound : ∀ i ∈ allIdxs, i < d2.steps.length := by
      intro i hi
      simp only [allIdxs, idxsC, idxsT, List.mem_append, List.mem_map, List.mem_finRange,
        true_and] at hi
      rcases hi with ⟨c, hc, rfl⟩ | ⟨p, rfl⟩
      · exact Nat.lt_of_lt_of_le (hfCol c hc).1 hge2
      · exact (hfTot p (List.mem_finRange p)).1
    rcases cpDeriveSumIndices d2 allIdxs hne hbound with
      ⟨d3, hlen3, _, hpos3, hcoeff3, hrhs3, _⟩
    have hcontra : (d3.out.getD (d3.steps.length - 1)
        (CPLineq.zero (cliqueVars n k))).isContradiction = true := by
      have hlineZero : ∀ w : Fin (cliqueVars n k),
          (d3.out.getD (d3.steps.length - 1) (CPLineq.zero (cliqueVars n k))).coeffs w = 0 := by
        intro w
        rw [hcoeff3 w]
        dsimp only [allIdxs, idxsC, idxsT]
        rw [intSum_append, intSum_map, intSum_map]
        rcases cliqueVar_surjective w with ⟨p0, v0, hw⟩
        let c0 := cliqueColor hk v0
        have hc0Act : c0 ∈ activeColors := by
          refine List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ?_⟩
          have hmod : v0.val % (k - 1) ≤ v0.val := Nat.mod_le v0.val (k - 1)
          have hvlt : v0.val < n := v0.isLt
          dsimp [c0, cliqueColor]
          omega
        have hsumC : intSum activeColors (fun c =>
            (d2.out.getD (fCol c) (CPLineq.zero (cliqueVars n k))).coeffs w) = -1 := by
          have hcongr : intSum activeColors (fun c =>
              (d2.out.getD (fCol c) (CPLineq.zero (cliqueVars n k))).coeffs w) =
              -intSum activeColors (fun c => if (c == c0) = true then (1 : Int) else 0) := by
            have hpt : ∀ c ∈ activeColors,
                (d2.out.getD (fCol c) (CPLineq.zero (cliqueVars n k))).coeffs w =
                  -(if (c == c0) = true then (1 : Int) else 0) := by
              intro c hc
              rcases hfCol c hc with ⟨hlt1, hline1⟩
              rw [hold2 _ hlt1, hline1]
              simp only [atMostOneLineq, mem_colorVarsList]
              by_cases heq : c = c0
              · subst heq
                have hex : ∃ p : Fin k, ∃ v : Fin n, cliqueColor hk v = c0 ∧
                    w = cliqueVar n k p v := ⟨p0, v0, rfl, hw.symm⟩
                simp [hex]
              · have hex : ¬ ∃ p : Fin k, ∃ v : Fin n, cliqueColor hk v = c ∧
                    w = cliqueVar n k p v := by
                  rintro ⟨p', v', hcol', heq'⟩
                  rw [← hw] at heq'
                  have hvEq := (cliqueVar_injective heq').2
                  exact heq (by rw [← hcol', ← hvEq])
                have hbeq : (c == c0) = false := beq_false_of_ne heq
                simp [hex, hbeq]
            rw [intSum_congr hpt]
            suffices hneg : ∀ L : List (Fin (k - 1)),
                intSum L (fun c => -(if (c == c0) = true then (1 : Int) else 0)) =
                  -intSum L (fun c => if (c == c0) = true then (1 : Int) else 0) from
              hneg activeColors
            intro L
            induction L with
            | nil => simp [intSum_nil]
            | cons x xs ihx =>
                rw [intSum_cons, ihx, intSum_cons]
                ring
          rw [hcongr]
          have hactNd : activeColors.Nodup := (List.nodup_finRange _).filter _
          have hone := intSum_nodup_indicator_one activeColors hactNd
            (fun c => c == c0) c0 hc0Act (fun _ _ => beq_iff_eq)
          rw [hone]
        have hsumT : intSum (List.finRange k) (fun p =>
            (d2.out.getD (fTot p) (CPLineq.zero (cliqueVars n k))).coeffs w) = 1 := by
          have hp0Div : w.val / n = p0.val := by rw [← hw, cliqueVar_div_eq hn p0 v0]
          have hpt : ∀ p ∈ List.finRange k,
              (d2.out.getD (fTot p) (CPLineq.zero (cliqueVars n k))).coeffs w =
                if (p == p0) = true then (1 : Int) else 0 := by
            intro p _
            rw [(hfTot p (List.mem_finRange p)).2, clauseToCPLineq_cliqueTotality hn p]
            dsimp only
            by_cases heq : p = p0
            · subst heq
              simp [hp0Div]
            · have hneDiv : w.val / n ≠ p.val := by
                intro hd
                exact heq (Fin.ext (by omega))
              have hbeq : (p == p0) = false := beq_false_of_ne heq
              simp [hneDiv, hbeq]
          rw [intSum_congr hpt]
          exact intSum_nodup_indicator_one (List.finRange k) (List.nodup_finRange _)
            (fun p => p == p0) p0 (List.mem_finRange p0) (fun _ _ => beq_iff_eq)
        rw [hsumC, hsumT]
        ring
      have hrhsPos : 1 ≤ (d3.out.getD (d3.steps.length - 1)
          (CPLineq.zero (cliqueVars n k))).rhs := by
        rw [hrhs3]
        dsimp only [allIdxs, idxsC, idxsT]
        rw [intSum_append, intSum_map, intSum_map]
        have hsumC : intSum activeColors (fun c =>
            (d2.out.getD (fCol c) (CPLineq.zero (cliqueVars n k))).rhs) =
            -(activeColors.length : Int) := by
          have hpt : ∀ c ∈ activeColors,
              (d2.out.getD (fCol c) (CPLineq.zero (cliqueVars n k))).rhs = (-1 : Int) := by
            intro c hc
            rcases hfCol c hc with ⟨hlt1, hline1⟩
            rw [hold2 _ hlt1, hline1]
            rfl
          rw [intSum_congr hpt, intSum_const]
          omega
        have hsumT : intSum (List.finRange k) (fun p =>
            (d2.out.getD (fTot p) (CPLineq.zero (cliqueVars n k))).rhs) = (k : Int) := by
          have hpt : ∀ p ∈ List.finRange k,
              (d2.out.getD (fTot p) (CPLineq.zero (cliqueVars n k))).rhs = (1 : Int) := by
            intro p _
            rw [(hfTot p (List.mem_finRange p)).2, clauseToCPLineq_cliqueTotality hn p]
          rw [intSum_congr hpt, intSum_const, List.length_finRange]
          ring
        have hactLe : activeColors.length ≤ k - 1 := by
          dsimp [activeColors]
          have hfl := List.length_filter_le (p := fun c : Fin (k - 1) => decide (c.val < n))
            (l := List.finRange (k - 1))
          simpa [List.length_finRange] using hfl
        rw [hsumC, hsumT]
        omega
      dsimp only [CPLineq.isContradiction]
      rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      exact ⟨fun w _ => beq_iff_eq.mpr (hlineZero w), hrhsPos⟩
    refine ⟨d3.toCPProof (List.ne_nil_of_length_pos hpos3) hcontra, ?_⟩
    have hactLe : activeColors.length ≤ k := by
      dsimp [activeColors]
      have hfl := List.length_filter_le (p := fun c : Fin (k - 1) => decide (c.val < n))
        (l := List.finRange (k - 1))
      rw [List.length_finRange] at hfl
      omega
    have hmul1 : activeColors.length * (4 * (k * n) ^ 2) ≤ k * (4 * (k * n) ^ 2) :=
      Nat.mul_le_mul_right _ hactLe
    have hallLen : allIdxs.length ≤ 2 * k := by
      dsimp [allIdxs, idxsC, idxsT]
      rw [List.length_append, List.length_map, List.length_map, List.length_finRange]
      omega
    have hcube : k * (4 * (k * n) ^ 2) = 4 * k ^ 3 * n ^ 2 := by ring
    have hmul2 : activeColors.length * (4 * (k * n) ^ 2) ≤ 4 * k ^ 3 * n ^ 2 := by
      rw [← hcube]
      exact hmul1
    have hd0 : d0.steps.length = 0 := rfl
    have hd1 : d1.steps.length ≤ activeColors.length * (4 * (k * n) ^ 2) := by
      simpa [hd0] using hlen1
    have hd2 : d2.steps.length ≤ d1.steps.length + k := by
      simpa [List.length_finRange] using hlen2
    have hd3 : d3.steps.length ≤ d2.steps.length + allIdxs.length := hlen3
    change d3.steps.length ≤ 4 * k ^ 3 * n ^ 2 + 4 * k + 4
    omega
  · have hn0 : n = 0 := by omega
    subst hn0
    let p0 : Fin k := ⟨0, by omega⟩
    let d0 : CPDerivation (paramCliqueCNF (turanGraph 0 (k - 1)) k) := ⟨[], rfl⟩
    have hnilMem : ([] : Clause (cliqueVars 0 k)) ∈ paramCliqueCNF (turanGraph 0 (k - 1)) k := by
      simpa [cliqueTotalityClause] using cliqueTotalityClause_mem (turanGraph 0 (k - 1)) k p0
    have hv : CPStep.isValid (paramCliqueCNF (turanGraph 0 (k - 1)) k) d0.out
        (.axiomClause []) = true := by
      simp [CPStep.isValid, hnilMem]
    let d1 := d0.push (.axiomClause []) hv
    have hcontra : (d1.out.getD (d1.steps.length - 1)
        (CPLineq.zero (cliqueVars 0 k))).isContradiction = true := by
      have hd1Len : d1.steps.length = 1 := d0.push_length _ hv
      rw [hd1Len]
      change ((d0.push (.axiomClause []) hv).out.getD d0.steps.length
          (CPLineq.zero (cliqueVars 0 k))).isContradiction = true
      rw [CPDerivation.push_getD_new d0 (.axiomClause []) hv]
      have hline : CPStep.ineq d0.out (.axiomClause []) = clauseToCPLineq [] := rfl
      rw [hline]
      simp [CPLineq.isContradiction, clauseToCPLineq, intSum_nil]
    let π := d1.toCPProof (by
      intro h
      have hlen : d1.steps.length = 1 := d0.push_length _ hv
      rw [h] at hlen; simp at hlen) hcontra
    refine ⟨π, ?_⟩
    have hlen : d1.steps.length = 1 := d0.push_length _ hv
    change d1.steps.length ≤ 4 * k ^ 3 * 0 ^ 2 + 4 * k + 4
    omega

/-- Lift `turanClique_cpProof` into `WeightCPProof` of identical `O(k ^ 3 · n ^ 2)` size. -/
def turanClique_weightCPProof (n k : Nat) (hk : 2 ≤ k) :
    { π : WeightCPProof (paramCliqueCNF (turanGraph n (k - 1)) k) k //
      π.size ≤ 4 * k ^ 3 * n ^ 2 + 4 * k + 4 } := by
  rcases turanClique_cpProof n k hk with ⟨π, hsz⟩
  refine ⟨WeightCPProof.ofCPProof π, ?_⟩
  simpa [WeightCPProof.size, WeightCPProof.ofCPProof] using hsz

/-- Parameterized Turán `(k - 1)`-partite `k`-clique family (`k ↦ k + 2`). -/
def turanCliqueFam : ParamCNFFamily where
  vars := fun n k => cliqueVars n (k + 2)
  cnf := fun n k => paramCliqueCNF (turanGraph n (k + 1)) (k + 2)
  param := fun _ k => k + 2

/-- `turanCliqueFam` belongs to `FPTDAGRes` (`InFPTDAGRes turanCliqueFam`) via the `O(2 ^ k · k² n²)`
subset-DP DAG Resolution refutation. -/
theorem turanCliqueFam_inFPTDAGRes : InFPTDAGRes turanCliqueFam := by
  refine ⟨fun p => 2 ^ p * (2 * p ^ 2 + 2 * p + 4 * p + 3), 2, fun n k => ?_⟩
  rcases turanClique_weightedDAGResProof n (k + 2) (by omega) with ⟨π, hsz⟩
  refine ⟨π, ?_⟩
  set B := n + turanCliqueFam.vars n k + 2
  have hbase : n ≤ B := by omega
  have hpow : n ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hbase 2
  have hpos : 1 ≤ B ^ 2 := Nat.pow_pos (by omega)
  have hnB : n ≤ B ^ 2 := le_trans hbase (Nat.le_self_pow (by omega) _)
  have htwo : 1 ≤ 2 ^ (k + 2) := Nat.one_le_two_pow
  have hinner : 2 * (k + 2) ^ 2 * n ^ 2 + 2 * (k + 2) * n + 4 * (k + 2) ≤
      (2 * (k + 2) ^ 2 + 2 * (k + 2) + 4 * (k + 2)) * B ^ 2 := by
    have h1 := Nat.mul_le_mul_left (2 * (k + 2) ^ 2) hpow
    have h2 := Nat.mul_le_mul_left (2 * (k + 2)) hnB
    have h3 := Nat.le_mul_of_pos_right (4 * (k + 2)) hpos
    calc 2 * (k + 2) ^ 2 * n ^ 2 + 2 * (k + 2) * n + 4 * (k + 2)
        ≤ 2 * (k + 2) ^ 2 * B ^ 2 + 2 * (k + 2) * B ^ 2 + 4 * (k + 2) * B ^ 2 := by omega
      _ = (2 * (k + 2) ^ 2 + 2 * (k + 2) + 4 * (k + 2)) * B ^ 2 := by ring
  have houter := Nat.mul_le_mul_left (2 ^ (k + 2)) hinner
  have hconst : 3 ≤ 2 ^ (k + 2) * 3 * B ^ 2 := by
    have := Nat.mul_le_mul_right 3 htwo
    have := Nat.mul_le_mul_left (2 ^ (k + 2) * 3) hpos
    omega
  have h1 : 2 ^ (k + 2) * (2 * (k + 2) ^ 2 * n ^ 2 + 2 * (k + 2) * n + 4 * (k + 2)) + 3 ≤
      2 ^ (k + 2) * (2 * (k + 2) ^ 2 + 2 * (k + 2) + 4 * (k + 2) + 3) * B ^ 2 := by
    calc 2 ^ (k + 2) * (2 * (k + 2) ^ 2 * n ^ 2 + 2 * (k + 2) * n + 4 * (k + 2)) + 3
        ≤ 2 ^ (k + 2) * ((2 * (k + 2) ^ 2 + 2 * (k + 2) + 4 * (k + 2)) * B ^ 2) +
            2 ^ (k + 2) * 3 * B ^ 2 := Nat.add_le_add houter hconst
      _ = 2 ^ (k + 2) * (2 * (k + 2) ^ 2 + 2 * (k + 2) + 4 * (k + 2) + 3) * B ^ 2 := by ring
  exact le_trans hsz (by simpa [turanCliqueFam, B, Nat.add_assoc] using h1)

/-- `turanCliqueFam` belongs to `FPTCP` (`InFPTCP turanCliqueFam`) with polynomial dependence on `k`
as well (`O(k ^ 3 · n ^ 2)`). -/
theorem turanCliqueFam_inFPTCP : InFPTCP turanCliqueFam := by
  refine ⟨fun p => 4 * p ^ 3 + 4 * p + 4, 2, fun n k => ?_⟩
  rcases turanClique_weightCPProof n (k + 2) (by omega) with ⟨π, hsz⟩
  refine ⟨π, ?_⟩
  set B := n + turanCliqueFam.vars n k + 2
  have hbase : n ≤ B := by omega
  have hpow : n ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hbase 2
  have hpos : 1 ≤ B ^ 2 := Nat.pow_pos (by omega)
  have h1 : 4 * (k + 2) ^ 3 * n ^ 2 + (4 * (k + 2) + 4) ≤
      (4 * (k + 2) ^ 3 + 4 * (k + 2) + 4) * B ^ 2 := by
    have hmul := Nat.mul_le_mul_left (4 * (k + 2) ^ 3) hpow
    have htail := Nat.le_mul_of_pos_right (4 * (k + 2) + 4) hpos
    calc 4 * (k + 2) ^ 3 * n ^ 2 + (4 * (k + 2) + 4)
        ≤ 4 * (k + 2) ^ 3 * B ^ 2 + (4 * (k + 2) + 4) * B ^ 2 := Nat.add_le_add hmul htail
      _ = (4 * (k + 2) ^ 3 + 4 * (k + 2) + 4) * B ^ 2 := by ring
  exact le_trans hsz (by simpa [turanCliqueFam, B, Nat.add_assoc] using (by omega :
    4 * (k + 2) ^ 3 * n ^ 2 + 4 * (k + 2) + 4 ≤
      (4 * (k + 2) ^ 3 + 4 * (k + 2) + 4) * B ^ 2))

/-- `turanCliqueFam` has no `FPT`-bounded refutations in `FPTTreeRes` (`¬ InFPTTreeRes turanCliqueFam`),
since every `WeightedTreeResProof` requires size at least `(n / k) ^ (k / 2)`. -/
theorem turanCliqueFam_not_inFPTTreeRes : ¬ InFPTTreeRes turanCliqueFam := by
  rintro ⟨f, c, hbound⟩
  let k := 2 * c
  let p := k + 2
  let C := p + p ^ 2 + 2
  let N := f p * C ^ c + 1
  rcases hbound (p * N) k with ⟨π, hsz⟩
  have hkDiv : p / 2 = c + 1 := by
    have : p = 2 * (c + 1) := by ring
    omega
  have hlb : N ^ (c + 1) ≤ π.size := by
    have hdiv : (p * N) / p = N := Nat.mul_div_right N (by omega)
    have htree := turanClique_weightedTreeRes_lower_bound (p * N) p (by omega) π
    change N ^ (c + 1) ≤ π.tree.size
    simpa [turanCliqueFam, p, hdiv, hkDiv] using htree
  have hvars : turanCliqueFam.vars (p * N) k ≤ p ^ 2 * N := by
    simp only [turanCliqueFam, cliqueVars, p]
    ring_nf
    exact le_refl _
  have hubBase : p * N + turanCliqueFam.vars (p * N) k + 2 ≤ C * N := by
    have hN1 : 1 ≤ N := by omega
    have h1 : p * N + turanCliqueFam.vars (p * N) k + 2 ≤ p * N + p ^ 2 * N + 2 * N := by nlinarith
    have h2 : p * N + p ^ 2 * N + 2 * N = C * N := by simp [C]; ring
    omega
  have hub : π.size ≤ (f p * C ^ c) * N ^ c := by
    calc π.size ≤ f p * (p * N + turanCliqueFam.vars (p * N) k + 2) ^ c := by
          simpa [turanCliqueFam, p] using hsz
      _ ≤ f p * (C * N) ^ c := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hubBase c)
      _ = (f p * C ^ c) * N ^ c := by rw [Nat.mul_pow]; ring
  have hchain : N * N ^ c ≤ (f p * C ^ c) * N ^ c := by
    calc N * N ^ c = N ^ (c + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ π.size := hlb
      _ ≤ (f p * C ^ c) * N ^ c := hub
  have hpos : 0 < N ^ c := Nat.pow_pos (by omega)
  have hcontr : N ≤ f p * C ^ c := Nat.le_of_mul_le_mul_right hchain hpos
  omega

private theorem turanCliqueFam_cnfSize_bound (n k : Nat) :
    cnfSize (turanCliqueFam.cnf n k) ≤
      8 * (turanCliqueFam.param n k) ^ 2 * (n + turanCliqueFam.vars n k + 2) ^ 2 := by
  have hsz := paramCliqueCNF_cnfSize_le (turanGraph n (k + 1)) (k + 2)
  set B := n + turanCliqueFam.vars n k + 2
  have hbase : n + 1 ≤ B := by omega
  have hnB : n + 1 ≤ B ^ 2 := le_trans hbase (Nat.le_self_pow (by omega) _)
  have hn : n ≤ B := by omega
  have hpow : n ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hn 2
  have hkLe : k + 2 ≤ (k + 2) ^ 2 := Nat.le_self_pow (by omega) _
  have h1 : (k + 2) * (n + 1) ≤ (k + 2) ^ 2 * B ^ 2 := Nat.mul_le_mul hkLe hnB
  have h2 : 3 * (k + 2) * n * n ≤ 3 * (k + 2) ^ 2 * B ^ 2 := by
    have hm1 := Nat.mul_le_mul_left 3 hkLe
    have hm2 := Nat.mul_le_mul hm1 hpow
    calc 3 * (k + 2) * n * n = 3 * (k + 2) * n ^ 2 := by ring
      _ ≤ 3 * (k + 2) ^ 2 * B ^ 2 := hm2
  have h3 : 3 * (k + 2) * (k + 2) * n * n ≤ 3 * (k + 2) ^ 2 * B ^ 2 := by
    calc 3 * (k + 2) * (k + 2) * n * n = 3 * (k + 2) ^ 2 * n ^ 2 := by ring
      _ ≤ 3 * (k + 2) ^ 2 * B ^ 2 := Nat.mul_le_mul_left _ hpow
  have htot : (k + 2) * (n + 1) + 3 * (k + 2) * n * n + 3 * (k + 2) * (k + 2) * n * n ≤
      8 * (k + 2) ^ 2 * B ^ 2 := by
    calc (k + 2) * (n + 1) + 3 * (k + 2) * n * n + 3 * (k + 2) * (k + 2) * n * n
        ≤ (k + 2) ^ 2 * B ^ 2 + 3 * (k + 2) ^ 2 * B ^ 2 + 3 * (k + 2) ^ 2 * B ^ 2 := by omega
      _ = 7 * ((k + 2) ^ 2 * B ^ 2) := by ring
      _ ≤ 8 * ((k + 2) ^ 2 * B ^ 2) := Nat.mul_le_mul_right ((k + 2) ^ 2 * B ^ 2) (by omega)
      _ = 8 * (k + 2) ^ 2 * B ^ 2 := by ring
  exact le_trans hsz htot

/-- Strict parameterized dominance **`FPTTreeRes ⊊_fpt FPTDAGRes`** (`Beyersdorff–Galesi–Lauria`),
witnessed unconditionally by `turanCliqueFam`. -/
theorem fptDAGRes_strictlyDominates_fptTreeRes :
    StrictlyFPTDominates fptDAGResSystem fptTreeResSystem := by
  refine ⟨fpt_simulation_chain.1, ?_⟩
  apply not_fptPSimulates_of_separation turanCliqueFam
  · exact turanCliqueFam_inFPTDAGRes
  · exact ⟨fun p => 8 * p ^ 2, 2, turanCliqueFam_cnfSize_bound⟩
  · intro f c
    by_contra h
    push Not at h
    exact turanCliqueFam_not_inFPTTreeRes ⟨f, c, fun n k => h n k⟩

/-- Third independent witness of `FPTTreeRes ⊊_fpt FPTCP` via `turanCliqueFam`. -/
theorem fptCP_strictlyDominates_fptTreeRes_via_turanClique :
    StrictlyFPTDominates fptCPSystem fptTreeResSystem := by
  refine ⟨fpt_simulation_chain.2.2.1, ?_⟩
  apply not_fptPSimulates_of_separation turanCliqueFam
  · exact turanCliqueFam_inFPTCP
  · exact ⟨fun p => 8 * p ^ 2, 2, turanCliqueFam_cnfSize_bound⟩
  · intro f c
    by_contra h
    push Not at h
    exact turanCliqueFam_not_inFPTTreeRes ⟨f, c, fun n k => h n k⟩

end PNP.BeyersdorffGalesiLauriaCliqueDPLLLB
