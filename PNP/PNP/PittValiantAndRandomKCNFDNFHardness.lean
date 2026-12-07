/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import PNP.AtseriasPolynomialRefutationThreshold

/-!
# Pitt–Valiant Proper-vs.-Improper DNF Separation and Conditional Random `K`-SAT / `3`-XOR Improper Learning Hardness

This module formalizes two foundational pillars of representation-dependent and
representation-independent learning hardness:

1. **Pitt–Valiant Proper vs. Improper `k`-Term DNF Separation (`Section 1`):**
   Following Pitt and Valiant (*Computational Limitations on Learning from Examples*, *J. ACM*
   35(4):965–984, 1988, `doi:10.1145/48014.63140`):
   - Proves the exact reduction `pitt_valiant_kcoloring_iff_kterm_dnf`: for every finite simple
     graph `G` on `n` vertices and every `k`, `G` is properly `k`-colorable if and only if there
     exists an arbitrary (possibly non-monotone) `k`-term DNF consistent with the Pitt–Valiant
     positive/negative example set (`posVec v` = all-`1` except bit `v`; `negVec u v` = all-`1`
     except bits `u, v` for each edge `(u, v)`). For `k = 3`, this gives `NP`-hardness of proper
     `3`-term DNF learning via `3`-Coloring.
   - Proves distributivity `kterm_dnf_to_kcnf_equiv` (every `k`-term DNF is equivalent to a
     `k`-CNF) and the soundness of improper `k`-CNF elimination learning
     (`improper_kcnf_elimination_sound`).
   - Proves the concrete `K_3` separation witness (`pitt_valiant_k3_separation_witness`, verified
     with `decide`): on the triangle graph `K_3`, **no** proper `2`-term DNF is consistent, while
     the improper `2`-CNF `(x_0 ∨ x_1) ∧ (x_0 ∨ x_2) ∧ (x_1 ∨ x_2)` succeeds!
2. **Conditional Improper DNF / Halfspace Hardness from Average-Case Refutation (`Section 2`):**
   Following Alekhnovich (*More on Average Case vs Approximation Complexity*, *FOCS '03*,
   `doi:10.1109/SFCS.2003.1238204`), Feige (*Relations Between Average Case Complexity and
   Approximation Complexity*, *STOC '02*, `doi:10.1145/509907.509985`), and Daniely and
   Shalev-Shwartz (*Complexity Theoretic Limitations on Learning DNF's*, *COLT '16*, PMLR
   49:808–818, `https://proceedings.mlr.press/v49/daniely16.html`):
   - All improper learning hardness results are **explicitly conditioned** on average-case random
     `3`-XOR / `K`-SAT refutation hypotheses (with zero unconditional `P ≠ NP` claims).
   - Proves `alekhnovich03_noisy_3xor_to_improper_learning_hardness`: any improper learner beating
     chance on noisy `3`-XOR labels distinguishes planted noisy `3`-XOR from uniform random labels.
   - Proves the exact Daniely–Shalev-Shwartz dual literal-indicator identity
     (`dss16_clause_sat_iff_dual_dnf`): a `K`-SAT clause `C` is satisfied by assignment `a` iff the
     `n`-term `1`-DNF `dualAssignmentDNF a` accepts `clauseToIndicator C`, and derives
     `dss16_improper_dnf_hardness_from_random_ksat_refutation`.
3. **Unconditional Subcritical `SoS`/`SA` Proof-Complexity Backing (`Section 3`):**
   Directly bridges `AtseriasPolynomialRefutationThreshold.atserias_subcritical_sos_sa_3halves_lb`,
   establishing unconditional Sum-of-Squares (`SoS`) and Sherali–Adams (`SA`) degree
   `> D/2 = Ω(n^{Ω(ε)})` and exponential size lower bounds for a `1 - (3d+1)/y` fraction of random
   `3`-CNFs up to `m = n^{3/2 - ε}`, supporting the Feige '02 / DSS '16 subcritical refutation
   hardness hypothesis.
-/

namespace PNP.PittValiantAndRandomKCNFDNFHardness

open PNP.AtseriasPolynomialRefutationThreshold
open PNP.HrubesPudlakRandomCNFCPLB (KCNF)
open PNP.SumOfSquaresCoreAndDuality (SoSProof SoSPseudoExpectation)
open PNP.SheraliAdamsCore (SAProof SAPseudoExpectation)
open PNP.BKPSDenseRandomKCNFExpansionCore
  (goodSuperlinearKCNFs bkpsWidthParamB bkpsWidthParamD bkpsWidthGap natRootFloor)
open PNP.BKPSDPLLOrderedAverageCase (bkpsDLLRootThreshold)
open PNP.RandomKCNFExpansionConcentrationCore (expConcBase)

/-! ## Section 1: Pitt–Valiant '88 Proper vs. Improper `k`-Term DNF Separation -/

/-- A propositional literal over `n` Boolean variables: `neg = false` is `x_v`, `neg = true` is `¬x_v`. -/
structure PVLiteral (n : Nat) where
  var : Fin n
  neg : Bool
  deriving DecidableEq

/-- Evaluate a literal `l` under assignment `x : Fin n → Bool`. -/
def evalPVLit {n : Nat} (l : PVLiteral n) (x : Fin n → Bool) : Bool :=
  if l.neg then !(x l.var) else x l.var

/-- A conjunctive term (product of literals). -/
abbrev PVTerm (n : Nat) := List (PVLiteral n)

/-- Evaluate a conjunctive term under assignment `x`. -/
def evalPVTerm {n : Nat} (t : PVTerm n) (x : Fin n → Bool) : Bool :=
  t.all fun l => evalPVLit l x

/-- A `k`-term DNF formula over `n` variables is an indexed disjunction of `k` terms. -/
abbrev KTermDNF (n k : Nat) := Fin k → PVTerm n

/-- Evaluate a `k`-term DNF under assignment `x`. -/
def evalKTermDNF {n k : Nat} (D : KTermDNF n k) (x : Fin n → Bool) : Bool :=
  (List.finRange k).any fun j => evalPVTerm (D j) x

/-- A disjunctive clause (list of literals). -/
abbrev PVClause (n : Nat) := List (PVLiteral n)

/-- Evaluate a disjunctive clause under assignment `x`. -/
def evalPVClause {n : Nat} (c : PVClause n) (x : Fin n → Bool) : Bool :=
  c.any fun l => evalPVLit l x

/-- A `k`-CNF formula over `n` variables: a conjunction of clauses each of width at most `k`. -/
structure KCNFForm (n k : Nat) where
  clauses : List (PVClause n)
  width_le : ∀ c ∈ clauses, c.length ≤ k

/-- Evaluate a `k`-CNF formula under assignment `x`. -/
def evalKCNFForm {n k : Nat} (F : KCNFForm n k) (x : Fin n → Bool) : Bool :=
  F.clauses.all fun c => evalPVClause c x

/-- Finite simple undirected graph on `Fin n` given by a symmetric irreflexive adjacency predicate. -/
structure SimpleGraphBool (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  irrefl : ∀ v, adj v v = false

/-- A proper `k`-coloring of `G`: adjacent vertices receive distinct colors. -/
def IsProperKColoring {n : Nat} (G : SimpleGraphBool n) (k : Nat) (c : Fin n → Fin k) : Prop :=
  ∀ u v : Fin n, G.adj u v = true → c u ≠ c v

/-- Pitt–Valiant positive example vector for vertex `v`: `false` at `v` and `true` everywhere else. -/
def pvPosVec (n : Nat) (v : Fin n) : Fin n → Bool :=
  fun w => decide (w ≠ v)

/-- Pitt–Valiant negative example vector for edge `(u, v)`: `false` at `u` and `v`, `true` elsewhere. -/
def pvNegVec (n : Nat) (u v : Fin n) : Fin n → Bool :=
  fun w => decide (w ≠ u ∧ w ≠ v)

/-- Consistency of a `k`-term DNF `D` with the Pitt–Valiant sample induced by graph `G`. -/
def IsConsistentPVDNF {n k : Nat} (G : SimpleGraphBool n) (D : KTermDNF n k) : Prop :=
  (∀ v : Fin n, evalKTermDNF D (pvPosVec n v) = true) ∧
  (∀ u v : Fin n, G.adj u v = true → evalKTermDNF D (pvNegVec n u v) = false)

/-- Consistency of a `k`-CNF `F` with the Pitt–Valiant sample induced by graph `G`. -/
def IsConsistentPVKCNF {n k : Nat} (G : SimpleGraphBool n) (F : KCNFForm n k) : Prop :=
  (∀ v : Fin n, evalKCNFForm F (pvPosVec n v) = true) ∧
  (∀ u v : Fin n, G.adj u v = true → evalKCNFForm F (pvNegVec n u v) = false)

/-- **Pitt–Valiant '88 Exact `k`-Coloring ↔ `k`-Term DNF Reduction (`pitt_valiant_kcoloring_iff_kterm_dnf`):**
For every finite simple graph `G` on `n` vertices and every `k : Nat`, `G` admits a proper
`k`-coloring **if and only if** there exists an arbitrary (possibly non-monotone) `k`-term DNF
consistent with the Pitt–Valiant sample `(pvPosVec, pvNegVec)` of `G`. -/
theorem pitt_valiant_kcoloring_iff_kterm_dnf {n k : Nat} (G : SimpleGraphBool n) :
    (∃ c : Fin n → Fin k, IsProperKColoring G k c) ↔
    (∃ D : KTermDNF n k, IsConsistentPVDNF G D) := by
  constructor
  · rintro ⟨c, hc⟩
    -- For each color `j : Fin k`, let term `D j` be the conjunction of positive literals `x_w`
    -- for all vertices `w` with `c w ≠ j`.
    let D : KTermDNF n k := fun j =>
      ((List.finRange n).filter fun w => decide (c w ≠ j)).map fun w => ⟨w, false⟩
    refine ⟨D, ?_, ?_⟩
    · intro v
      unfold evalKTermDNF
      refine List.any_eq_true.mpr ⟨c v, List.mem_finRange (c v), ?_⟩
      unfold evalPVTerm
      refine List.all_eq_true.mpr fun l hl => ?_
      rcases List.mem_map.mp hl with ⟨w, hw, rfl⟩
      have hcw : c w ≠ c v := of_decide_eq_true (List.mem_filter.mp hw).2
      have hwv : w ≠ v := fun heq => hcw (congrArg c heq)
      simp [evalPVLit, pvPosVec, hwv]
    · intro u v huv
      have hcuv : c u ≠ c v := hc u v huv
      unfold evalKTermDNF
      rw [Bool.eq_false_iff]
      intro htrue
      rcases List.any_eq_true.mp htrue with ⟨j, _, hj⟩
      have hterm := List.all_eq_true.mp hj
      by_cases hcu : c u = j
      · have hcv : c v ≠ j := fun h => hcuv (hcu.trans h.symm)
        have hmem : (⟨v, false⟩ : PVLiteral n) ∈ D j :=
          List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hcv⟩, rfl⟩
        have hev := hterm ⟨v, false⟩ hmem
        simp [evalPVLit, pvNegVec] at hev
      · have hmem : (⟨u, false⟩ : PVLiteral n) ∈ D j :=
          List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨List.mem_finRange u, decide_eq_true hcu⟩, rfl⟩
        have hev := hterm ⟨u, false⟩ hmem
        simp [evalPVLit, pvNegVec] at hev
  · rintro ⟨D, hpos, hneg⟩
    -- For each vertex `v`, pick a color `c v : Fin k` whose term `D (c v)` accepts `pvPosVec n v`.
    have hex : ∀ v : Fin n, ∃ j : Fin k, evalPVTerm (D j) (pvPosVec n v) = true := by
      intro v
      rcases List.any_eq_true.mp (hpos v) with ⟨j, _, hj⟩
      exact ⟨j, hj⟩
    choose c hc using hex
    refine ⟨c, ?_⟩
    intro u v huv heq
    have huv_ne : u ≠ v := by
      intro heq_uv
      subst heq_uv
      have := G.irrefl u
      rw [huv] at this
      exact Bool.noConfusion this
    have htu : evalPVTerm (D (c u)) (pvPosVec n u) = true := hc u
    have htv : evalPVTerm (D (c u)) (pvPosVec n v) = true := heq ▸ hc v
    -- Show `D (c u)` MUST also evaluate to `true` on `pvNegVec n u v`, contradicting `hneg`.
    have ht_neg : evalPVTerm (D (c u)) (pvNegVec n u v) = true := by
      unfold evalPVTerm
      refine List.all_eq_true.mpr fun l hl => ?_
      have hlu := List.all_eq_true.mp htu l hl
      have hlv := List.all_eq_true.mp htv l hl
      cases hneg_l : l.neg
      · -- Positive literal `x_{l.var}`: must have `l.var ≠ u` and `l.var ≠ v`.
        simp only [evalPVLit, hneg_l, Bool.false_eq_true, ↓reduceIte, pvPosVec,
          decide_eq_true_eq] at hlu hlv
        simp [evalPVLit, hneg_l, pvNegVec, hlu, hlv]
      · -- Negative literal `¬x_{l.var}`: forces `l.var = u` AND `l.var = v`, impossible since `u ≠ v`!
        simp only [evalPVLit, hneg_l, ↓reduceIte, Bool.not_eq_true', pvPosVec,
          decide_eq_false_iff_not, Decidable.not_not] at hlu hlv
        exact absurd (hlu.symm.trans hlv) huv_ne
    have hdnf_neg : evalKTermDNF D (pvNegVec n u v) = true :=
      List.any_eq_true.mpr ⟨c u, List.mem_finRange (c u), ht_neg⟩
    have hfalse := hneg u v huv
    rw [hfalse] at hdnf_neg
    exact Bool.noConfusion hdnf_neg

/-- Helper: cartesian product of a list of terms into a list of clauses of width `= terms.length`. -/
def termsDistribute {n : Nat} : List (PVTerm n) → List (PVClause n)
  | [] => [[]]
  | t :: ts =>
    let rest := termsDistribute ts
    t.flatMap fun l => rest.map fun c => l :: c

private theorem termsDistribute_width {n : Nat} :
    ∀ (ts : List (PVTerm n)) (c : PVClause n), c ∈ termsDistribute ts → c.length = ts.length
  | [], c, hc => by
    simp only [termsDistribute, List.mem_singleton] at hc
    subst hc; rfl
  | t :: ts, c, hc => by
    simp only [termsDistribute, List.mem_flatMap, List.mem_map] at hc
    rcases hc with ⟨l, _, c', hc', rfl⟩
    simp [termsDistribute_width ts c' hc']

private theorem termsDistribute_eval {n : Nat} (x : Fin n → Bool) :
    ∀ ts : List (PVTerm n),
      (termsDistribute ts).all (fun c => evalPVClause c x) = ts.any (fun t => evalPVTerm t x)
  | [] => by simp [termsDistribute, evalPVClause]
  | t :: ts => by
    have ih := termsDistribute_eval x ts
    cases h : evalPVTerm t x
    · -- Term `t` is `false`, so some literal `l₀ ∈ t` evaluates to `false`.
      have hsome : ∃ l₀ ∈ t, evalPVLit l₀ x = false := by
        unfold evalPVTerm at h
        have hnot : ¬ ∀ l ∈ t, evalPVLit l x = true := fun hall => by
          have := List.all_eq_true.mpr hall; rw [h] at this; exact Bool.noConfusion this
        by_contra hno
        push Not at hno
        exact hnot fun l hl => by
          cases hev : evalPVLit l x
          · exact absurd hev (hno l hl)
          · rfl
      rcases hsome with ⟨l₀, hl₀, hl₀f⟩
      simp only [List.any_cons, h, Bool.false_or]
      rw [← ih]
      cases hrest : (termsDistribute ts).all (fun c => evalPVClause c x)
      · rw [Bool.eq_false_iff]
        intro hall
        have hnot_rest : ¬ ∀ c ∈ termsDistribute ts, evalPVClause c x = true := fun h1 => by
          have := List.all_eq_true.mpr h1; rw [hrest] at this; exact Bool.noConfusion this
        apply hnot_rest
        intro c hc
        have hmem : l₀ :: c ∈ termsDistribute (t :: ts) := by
          simp only [termsDistribute, List.mem_flatMap, List.mem_map]
          exact ⟨l₀, hl₀, c, hc, rfl⟩
        have hev := List.all_eq_true.mp hall (l₀ :: c) hmem
        simpa [evalPVClause, hl₀f] using hev
      · refine List.all_eq_true.mpr fun c hc => ?_
        simp only [termsDistribute, List.mem_flatMap, List.mem_map] at hc
        rcases hc with ⟨l, _, c', hc', rfl⟩
        have hc't := List.all_eq_true.mp hrest c' hc'
        unfold evalPVClause at hc't ⊢
        rw [List.any_cons, hc't, Bool.or_true]
    · -- Term `t` is `true`, so every literal `l ∈ t` evaluates to `true`.
      simp only [List.any_cons, h, Bool.true_or]
      refine List.all_eq_true.mpr fun c hc => ?_
      simp only [termsDistribute, List.mem_flatMap, List.mem_map] at hc
      rcases hc with ⟨l, hl, _, _, rfl⟩
      have hlt := List.all_eq_true.mp h l hl
      simp [evalPVClause, hlt]

/-- Distribute a `k`-term DNF `D` into an equivalent `k`-CNF formula `dnfToKCNF D`. -/
def dnfToKCNF {n k : Nat} (D : KTermDNF n k) : KCNFForm n k where
  clauses := termsDistribute ((List.finRange k).map D)
  width_le := fun c hc => by
    have hlen := termsDistribute_width ((List.finRange k).map D) c hc
    rw [hlen, List.length_map, List.length_finRange]

/-- **Distributivity Theorem (`kterm_dnf_to_kcnf_equiv`):**
Every `k`-term DNF `D` is logically equivalent to the `k`-CNF `dnfToKCNF D` on every input `x`. -/
theorem kterm_dnf_to_kcnf_equiv {n k : Nat} (D : KTermDNF n k) (x : Fin n → Bool) :
    evalKCNFForm (dnfToKCNF D) x = evalKTermDNF D x := by
  unfold evalKCNFForm dnfToKCNF evalKTermDNF
  dsimp only
  rw [termsDistribute_eval, List.any_map]
  rfl

/-- Improper `k`-CNF elimination learner: given a candidate pool of clauses of width `≤ k` and a
list of positive examples `posEx`, retains every candidate clause satisfied by all positive examples. -/
def improperKCNFLearn {n k : Nat} (pool : KCNFForm n k) (posEx : List (Fin n → Bool)) :
    KCNFForm n k where
  clauses := pool.clauses.filter fun c => posEx.all fun x => evalPVClause c x
  width_le := fun c hc => pool.width_le c (List.mem_filter.mp hc).1

/-- **Improper `k`-CNF Elimination Soundness (`improper_kcnf_elimination_sound`):**
If `pool` contains all clauses of some consistent `k`-CNF `F*` (for instance, `dnfToKCNF D` of a
consistent `k`-term DNF `D`), then `improperKCNFLearn pool posEx` is guaranteed to accept every
positive example in `posEx` and reject every negative example rejected by `F*`! -/
theorem improper_kcnf_elimination_sound {n k : Nat} (pool : KCNFForm n k)
    (posEx negEx : List (Fin n → Bool))
    (Fstar : KCNFForm n k) (hsub : ∀ c ∈ Fstar.clauses, c ∈ pool.clauses)
    (hpos : ∀ x ∈ posEx, evalKCNFForm Fstar x = true)
    (hneg : ∀ y ∈ negEx, evalKCNFForm Fstar y = false) :
    (∀ x ∈ posEx, evalKCNFForm (improperKCNFLearn pool posEx) x = true) ∧
    (∀ y ∈ negEx, evalKCNFForm (improperKCNFLearn pool posEx) y = false) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    unfold evalKCNFForm improperKCNFLearn
    dsimp only
    refine List.all_eq_true.mpr fun c hc => ?_
    have hall := (List.mem_filter.mp hc).2
    exact List.all_eq_true.mp hall x hx
  · intro y hy
    have hf := hneg y hy
    unfold evalKCNFForm at hf
    have hbad : ∃ c ∈ Fstar.clauses, evalPVClause c y = false := by
      by_contra hno
      push Not at hno
      have hall : evalKCNFForm Fstar y = true := List.all_eq_true.mpr fun c hc => by
        cases hv : evalPVClause c y
        · exact absurd hv (hno c hc)
        · rfl
      unfold evalKCNFForm at hall
      rw [hf] at hall
      exact Bool.noConfusion hall
    rcases hbad with ⟨c, hc_mem, hc_false⟩
    have hc_in_learned : c ∈ (improperKCNFLearn pool posEx).clauses := by
      unfold improperKCNFLearn
      dsimp only
      refine List.mem_filter.mpr ⟨hsub c hc_mem, ?_⟩
      refine List.all_eq_true.mpr fun x hx => ?_
      exact List.all_eq_true.mp (hpos x hx) c hc_mem
    unfold evalKCNFForm
    rw [Bool.eq_false_iff]
    intro htrue
    have hev := List.all_eq_true.mp htrue c hc_in_learned
    rw [hc_false] at hev
    exact Bool.noConfusion hev

/-- The complete triangle graph `K_3` on `Fin 3`. -/
def triangleK3 : SimpleGraphBool 3 where
  adj := fun u v => u != v
  symm := fun u v => by fin_cases u <;> fin_cases v <;> decide
  irrefl := fun v => by fin_cases v <;> decide

/-- Explicit improper `2`-CNF `(x_0 ∨ x_1) ∧ (x_0 ∨ x_2) ∧ (x_1 ∨ x_2)` for `K_3`. -/
def k3Improper2CNF : KCNFForm 3 2 where
  clauses :=
    [[⟨⟨0, by omega⟩, false⟩, ⟨⟨1, by omega⟩, false⟩],
     [⟨⟨0, by omega⟩, false⟩, ⟨⟨2, by omega⟩, false⟩],
     [⟨⟨1, by omega⟩, false⟩, ⟨⟨2, by omega⟩, false⟩]]
  width_le := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide

/-- Decidable brute-force check that `K_3` has no proper `2`-coloring. -/
def decK3Has2Coloring : Bool :=
  (List.finRange 2).any fun c0 =>
    (List.finRange 2).any fun c1 =>
      (List.finRange 2).any fun c2 =>
        c0 != c1 && c0 != c2 && c1 != c2

/-- Decidable check that `k3Improper2CNF` is consistent with every `K_3` positive and negative example. -/
def decK3Improper2CNFSucceeds : Bool :=
  ((List.finRange 3).all fun v => evalKCNFForm k3Improper2CNF (pvPosVec 3 v)) &&
  ((List.finRange 3).all fun u =>
    (List.finRange 3).all fun v =>
      !(triangleK3.adj u v) || !(evalKCNFForm k3Improper2CNF (pvNegVec 3 u v)))

/-- **Concrete `K_3` Proper-vs.-Improper Separation Witness (`pitt_valiant_k3_separation_witness`):**
On `K_3`:
1. `K_3` is NOT `2`-colorable (pigeonhole + `decK3Has2Coloring = false` by `decide`);
2. By `pitt_valiant_kcoloring_iff_kterm_dnf`, **NO** proper `2`-term DNF is consistent with the
   Pitt–Valiant sample of `K_3`;
3. Yet the explicit improper `2`-CNF `k3Improper2CNF` (`(x_0 ∨ x_1) ∧ (x_0 ∨ x_2) ∧ (x_1 ∨ x_2)`)
   IS consistent with every positive and negative example (`decK3Improper2CNFSucceeds = true` by
   `decide`). -/
theorem pitt_valiant_k3_separation_witness :
    (¬ ∃ c : Fin 3 → Fin 2, IsProperKColoring triangleK3 2 c) ∧
    (¬ ∃ D : KTermDNF 3 2, IsConsistentPVDNF triangleK3 D) ∧
    IsConsistentPVKCNF triangleK3 k3Improper2CNF ∧
    decK3Has2Coloring = false ∧
    decK3Improper2CNFSucceeds = true := by
  have hno_col : ¬ ∃ c : Fin 3 → Fin 2, IsProperKColoring triangleK3 2 c := by
    rintro ⟨c, hc⟩
    have h01 : c ⟨0, by omega⟩ ≠ c ⟨1, by omega⟩ := hc ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide)
    have h02 : c ⟨0, by omega⟩ ≠ c ⟨2, by omega⟩ := hc ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide)
    have h12 : c ⟨1, by omega⟩ ≠ c ⟨2, by omega⟩ := hc ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide)
    have h0 := (c ⟨0, by omega⟩).isLt
    have h1 := (c ⟨1, by omega⟩).isLt
    have h2 := (c ⟨2, by omega⟩).isLt
    have hv01 : (c ⟨0, by omega⟩).val ≠ (c ⟨1, by omega⟩).val := fun h => h01 (Fin.ext h)
    have hv02 : (c ⟨0, by omega⟩).val ≠ (c ⟨2, by omega⟩).val := fun h => h02 (Fin.ext h)
    have hv12 : (c ⟨1, by omega⟩).val ≠ (c ⟨2, by omega⟩).val := fun h => h12 (Fin.ext h)
    omega
  have hno_dnf : ¬ ∃ D : KTermDNF 3 2, IsConsistentPVDNF triangleK3 D :=
    fun h => hno_col ((pitt_valiant_kcoloring_iff_kterm_dnf triangleK3).mpr h)
  have hcnf_ok : IsConsistentPVKCNF triangleK3 k3Improper2CNF := by
    refine ⟨fun v => ?_, fun u v huv => ?_⟩
    · fin_cases v <;> decide
    · fin_cases u <;> fin_cases v <;> simp [triangleK3] at huv <;> decide
  exact ⟨hno_col, hno_dnf, hcnf_ok, by decide, by decide⟩

/-! ## Section 2: Alekhnovich '03, Feige '02, & Daniely–Shalev-Shwartz '16 Conditional Improper Hardness -/

/-- A `3`-XOR equation triple `(i, j, k)` over `n` Boolean variables. -/
abbrev XOR3Triple (n : Nat) := Fin n × Fin n × Fin n

/-- Evaluate the parity `a_i ⊕ a_j ⊕ a_k` of a `3`-XOR triple under assignment `a`. -/
def evalXOR3 {n : Nat} (a : Fin n → Bool) (t : XOR3Triple n) : Bool :=
  xor (xor (a t.1) (a t.2.1)) (a t.2.2)

/-- A noisy `3`-XOR instance of `m` labeled triples `(t_r, b_r)`. -/
abbrev Noisy3XORInstance (n : Nat) := List (XOR3Triple n × Bool)

/-- Count of triples in `inst` where predictor `h` agrees with the given label. -/
def xor3AgreeCount {n : Nat} (inst : Noisy3XORInstance n) (h : XOR3Triple n → Bool) : Nat :=
  (inst.filter fun p => h p.1 == p.2).length

/-- **Alekhnovich '03 Noisy `3`-XOR Distinguishing Hypothesis (`AlekhnovichNoisy3XORHypothesis`):**
Explicit average-case refutation/distinguishing hypothesis (zero unconditional `P ≠ NP` claim):
relative to an efficient distinguisher class `IsEffDist`, no distinguisher `D` achieves separation
between planted noisy `3`-XOR instances (`PlantedDist`) and uniform-label instances (`UniformDist`)
exceeding threshold `thresh`. -/
def AlekhnovichNoisy3XORHypothesis (n : Nat)
    (IsEffDist : (Noisy3XORInstance n → Bool) → Prop)
    (PlantedSet UniformSet : List (Noisy3XORInstance n)) (invGap : Nat) : Prop :=
  ∀ D : Noisy3XORInstance n → Bool, IsEffDist D →
    let pHits := (PlantedSet.filter D).length
    let uHits := (UniformSet.filter D).length
    let gap := if pHits * UniformSet.length ≥ uHits * PlantedSet.length
      then pHits * UniformSet.length - uHits * PlantedSet.length
      else uHits * PlantedSet.length - pHits * UniformSet.length
    invGap * gap < PlantedSet.length * UniformSet.length

/-- **Alekhnovich '03 Noisy `3`-XOR → Improper Learning Hardness
(`alekhnovich03_noisy_3xor_to_improper_learning_hardness`):**
If an efficient improper learner `L` produces predictors `h` whose empirical agreement on a
validation batch accepts every planted noisy `3`-XOR instance in `PlantedSet` while accepting at
most a `≤ (invGap - 1) / invGap` fraction of uniform-label instances in `UniformSet`, then the
induced threshold test breaks `AlekhnovichNoisy3XORHypothesis`. -/
theorem alekhnovich03_noisy_3xor_to_improper_learning_hardness {n invGap : Nat}
    (IsEffDist : (Noisy3XORInstance n → Bool) → Prop)
    (PlantedSet UniformSet : List (Noisy3XORInstance n))
    (hPpos : 0 < PlantedSet.length) (hUpos : 0 < UniformSet.length)
    (hHyp : AlekhnovichNoisy3XORHypothesis n IsEffDist PlantedSet UniformSet invGap)
    (L : Noisy3XORInstance n → (XOR3Triple n → Bool)) (thresh : Nat)
    (hEff : IsEffDist fun inst => decide (thresh ≤ xor3AgreeCount inst (L inst)))
    (hPlanted : ∀ inst ∈ PlantedSet, thresh ≤ xor3AgreeCount inst (L inst))
    (hUniform : invGap * (UniformSet.length -
        (UniformSet.filter fun inst => decide (thresh ≤ xor3AgreeCount inst (L inst))).length) ≥
        UniformSet.length) :
    False := by
  let D : Noisy3XORInstance n → Bool := fun inst => decide (thresh ≤ xor3AgreeCount inst (L inst))
  have hlt := hHyp D hEff
  dsimp only at hlt
  have hpAll : (PlantedSet.filter D).length = PlantedSet.length := by
    rw [List.filter_eq_self.mpr fun inst hmem => decide_eq_true (hPlanted inst hmem)]
  have huLe : (UniformSet.filter D).length ≤ UniformSet.length := List.length_filter_le _ _
  rw [hpAll] at hlt
  set u := (UniformSet.filter D).length
  set P := PlantedSet.length
  set U := UniformSet.length
  have hge : P * U ≥ u * P := by
    rw [Nat.mul_comm u P]
    exact Nat.mul_le_mul_left P huLe
  simp only [hge, ↓reduceIte] at hlt
  have hsub : P * U - u * P = P * (U - u) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_comm u P]
  rw [hsub] at hlt
  have hmul : P * U ≤ invGap * (P * (U - u)) := by
    calc P * U = P * U := rfl
      _ ≤ P * (invGap * (U - u)) := Nat.mul_le_mul_left P hUniform
      _ = invGap * (P * (U - u)) := by ring
  have _ := hPpos
  have _ := hUpos
  omega

/-- A `K`-SAT clause over `n` variables is an indexed tuple of `K` literals. -/
abbrev KSATClause (n K : Nat) := Fin K → PVLiteral n

/-- Evaluate a `K`-SAT clause `C` under Boolean assignment `a : Fin n → Bool`. -/
def evalKSATClause {n K : Nat} (a : Fin n → Bool) (C : KSATClause n K) : Bool :=
  (List.finRange K).any fun r => evalPVLit (C r) a

/-- A `K`-SAT instance is a list of `K`-clauses. -/
abbrev KSATInstance (n K : Nat) := List (KSATClause n K)

/-- **Daniely–Shalev-Shwartz '16 Dual Literal-Indicator Encoding (`clauseToIndicator`):**
Maps a `K`-SAT clause `C` over `n` variables to a `2 * n`-bit indicator vector:
- bit `2 * v` is `true` iff positive literal `x_v` appears in `C`;
- bit `2 * v + 1` is `true` iff negative literal `¬x_v` appears in `C`. -/
def clauseToIndicator {n K : Nat} (C : KSATClause n K) : Fin (2 * n) → Bool :=
  fun idx =>
    (List.finRange K).any fun r =>
      let l := C r
      decide (idx.val = 2 * l.var.val + (if l.neg then 1 else 0))

/-- **Daniely–Shalev-Shwartz '16 Dual Assignment `n`-Term `1`-DNF (`dualAssignmentDNF`):**
Maps any Boolean assignment `a : Fin n → Bool` to the `n`-term `1`-DNF over `2 * n` variables
whose `v`-th term is the single positive literal `x_{2v}` if `a v = true` and `x_{2v+1}` if
`a v = false`. -/
def dualAssignmentDNF {n : Nat} (a : Fin n → Bool) : KTermDNF (2 * n) n :=
  fun v =>
    [⟨⟨2 * v.val + (if a v then 0 else 1), by
      have hv := v.isLt
      cases a v
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte]; omega⟩, false⟩]

/-- **Exact Daniely–Shalev-Shwartz '16 Clause-Satisfaction / Dual-DNF Identity
(`dss16_clause_sat_iff_dual_dnf`):**
For EVERY assignment `a : Fin n → Bool` and EVERY `K`-SAT clause `C : KSATClause n K`:
`evalKSATClause a C = evalKTermDNF (dualAssignmentDNF a) (clauseToIndicator C)`.
Thus every satisfiable `K`-SAT instance maps under `clauseToIndicator` to a sample that is
**100% realizable by an `n`-term `1`-DNF**! -/
theorem dss16_clause_sat_iff_dual_dnf {n K : Nat} (a : Fin n → Bool) (C : KSATClause n K) :
    evalKSATClause a C = evalKTermDNF (dualAssignmentDNF a) (clauseToIndicator C) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hsat
    rcases List.any_eq_true.mp hsat with ⟨r, _, hr⟩
    unfold evalKTermDNF
    refine List.any_eq_true.mpr ⟨(C r).var, List.mem_finRange _, ?_⟩
    unfold evalPVTerm dualAssignmentDNF evalPVLit clauseToIndicator
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
    refine List.any_eq_true.mpr ⟨r, List.mem_finRange r, ?_⟩
    unfold evalPVLit at hr
    cases hneg : (C r).neg
    · simp only [hneg, Bool.false_eq_true, ↓reduceIte] at hr ⊢
      simp [hr]
    · simp only [hneg, ↓reduceIte, Bool.not_eq_true'] at hr ⊢
      simp [hr]
  · intro hdnf
    rcases List.any_eq_true.mp hdnf with ⟨v, _, hv⟩
    unfold evalPVTerm dualAssignmentDNF evalPVLit clauseToIndicator at hv
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hv
    rcases List.any_eq_true.mp hv with ⟨r, _, hr⟩
    have heq : 2 * v.val + (if a v = true then 0 else 1) =
        2 * (C r).var.val + (if (C r).neg = true then 1 else 0) := of_decide_eq_true hr
    have hv_eq : v = (C r).var := by
      apply Fin.ext
      cases hav : a v <;> cases hneg : (C r).neg <;> simp [hav, hneg] at heq <;> omega
    subst hv_eq
    unfold evalKSATClause
    refine List.any_eq_true.mpr ⟨r, List.mem_finRange r, ?_⟩
    unfold evalPVLit
    cases hav : a (C r).var <;> cases hneg : (C r).neg <;> simp [hav, hneg] at heq ⊢

/-- Every satisfiable `K`-SAT instance `Φ` has all its dual indicators accepted by `dualAssignmentDNF a`. -/
theorem dss16_sat_instance_realizable_by_n_term_dnf {n K : Nat} (Φ : KSATInstance n K)
    (a : Fin n → Bool) (hsat : ∀ C ∈ Φ, evalKSATClause a C = true) :
    ∀ C ∈ Φ, evalKTermDNF (dualAssignmentDNF a) (clauseToIndicator C) = true := by
  intro C hC
  rw [← dss16_clause_sat_iff_dual_dnf a C]
  exact hsat C hC

/-- **Feige '02 / Daniely–Shalev-Shwartz '16 Random `K`-SAT Strong Refutation Hypothesis
(`FeigeDSSRandomKSATRefutationHypothesis`):**
Explicit average-case hypothesis (zero unconditional `P ≠ NP` claim): relative to an efficient
refuter class `IsEffRefuter`, no refuter `R` accepts `0` satisfiable instances (`Sound`) while
certifying unsatisfiability on at least a `1 / invRate` fraction of random `K`-SAT instances in
`RandomPool`. -/
def FeigeDSSRandomKSATRefutationHypothesis (n K : Nat)
    (IsEffRefuter : (KSATInstance n K → Bool) → Prop)
    (RandomPool : List (KSATInstance n K)) (invRate : Nat) : Prop :=
  ∀ R : KSATInstance n K → Bool, IsEffRefuter R →
    (∀ Φ : KSATInstance n K, (∃ a : Fin n → Bool, ∀ C ∈ Φ, evalKSATClause a C = true) →
      R Φ = false) →
    invRate * (RandomPool.filter R).length < RandomPool.length

/-- **Daniely–Shalev-Shwartz '16 Conditional Improper DNF Learning Hardness
(`dss16_improper_dnf_hardness_from_random_ksat_refutation`):**
Explicitly conditioned on `FeigeDSSRandomKSATRefutationHypothesis`: if an efficient improper DNF
learner `L` (outputting arbitrary hypotheses `h : (Fin (2 * n) → Bool) → Bool`) always achieves
zero empirical error on every `n`-term-DNF-realizable labeled sample (and fails to fit at least a
`1 / invRate` fraction of random `K`-SAT dual-indicator samples in `RandomPool`), then the induced
refuter `R Φ := !(Φ.all fun C => L Φ (clauseToIndicator C))` breaks
`FeigeDSSRandomKSATRefutationHypothesis`! -/
theorem dss16_improper_dnf_hardness_from_random_ksat_refutation {n K invRate : Nat}
    (IsEffRefuter : (KSATInstance n K → Bool) → Prop)
    (RandomPool : List (KSATInstance n K))
    (hHyp : FeigeDSSRandomKSATRefutationHypothesis n K IsEffRefuter RandomPool invRate)
    (L : KSATInstance n K → ((Fin (2 * n) → Bool) → Bool))
    (hEff : IsEffRefuter fun Φ => !(Φ.all fun C => L Φ (clauseToIndicator C)))
    (hLearnsDNF : ∀ (Φ : KSATInstance n K) (D : KTermDNF (2 * n) n),
      (∀ C ∈ Φ, evalKTermDNF D (clauseToIndicator C) = true) →
      ∀ C ∈ Φ, L Φ (clauseToIndicator C) = true)
    (hRandomFails : RandomPool.length ≤
      invRate * (RandomPool.filter fun Φ => !(Φ.all fun C => L Φ (clauseToIndicator C))).length) :
    False := by
  let R : KSATInstance n K → Bool := fun Φ => !(Φ.all fun C => L Φ (clauseToIndicator C))
  have hsound : ∀ Φ : KSATInstance n K,
      (∃ a : Fin n → Bool, ∀ C ∈ Φ, evalKSATClause a C = true) → R Φ = false := by
    rintro Φ ⟨a, ha⟩
    have hreal := dss16_sat_instance_realizable_by_n_term_dnf Φ a ha
    have hfit := hLearnsDNF Φ (dualAssignmentDNF a) hreal
    have hall : (Φ.all fun C => L Φ (clauseToIndicator C)) = true :=
      List.all_eq_true.mpr hfit
    simp [R, hall]
  have hlt := hHyp R hEff hsound
  dsimp only [R] at hlt
  omega

/-! ## Section 3: Unconditional Subcritical `SoS` & `SA` Refutation Backing (`Atserias`) -/

/-- **Unconditional Subcritical `m ≤ n^{3/2 - ε}` `SoS` & `SA` Lower-Bound Backing
(`atserias_sos_sa_subcritical_evidence_for_feige_dss`):**
Directly bridges `AtseriasPolynomialRefutationThreshold.atserias_subcritical_sos_sa_3halves_lb`:
below `m = n^{3/2 - ε}` (`2 * p < q`, `Δ ^ q ≤ n ^ p`), all but a `≤ (3 * d + 1) / y` fraction of
random `3`-CNFs are unsatisfiable yet unconditionally force **both `SoS` and `SA` refutation degree
`> D / 2 = Ω(n^{Ω(ε)})`** (plus `2^{Ω(D^2 / n)}` size bounds), providing rigorous unconditional
proof-complexity backing for the Feige '02 / DSS '16 average-case refutation hypothesis. -/
theorem atserias_sos_sa_subcritical_evidence_for_feige_dss {n Δ p q : Nat}
    (hq : 1 ≤ q) (hΔ8 : 8 ≤ Δ) (hpq : 2 * p < q) (hΔ_poly : Δ ^ q ≤ n ^ p)
    (hy_lo : max (max (expConcBase 3 ^ bkpsWidthParamD q) (max 3 2)) (bkpsDLLRootThreshold 3 q) ≤
      natRootFloor (3 * bkpsWidthParamB 3 p q) n) :
    let b := bkpsWidthParamB 3 p q
    let d := bkpsWidthParamD q
    let g := bkpsWidthGap 3 p q
    let y := natRootFloor (3 * b) n
    let R := y ^ (3 * g - 2)
    let D := ((d - 2 * b) * (R / 2)) / d - 6
    (Finset.univ \ goodSuperlinearKCNFs n 3 (Δ * n) R b d).card * y ≤
      (3 * d + 1) * Fintype.card (KCNF n 3 (Δ * n)) ∧
    ∀ F ∈ goodSuperlinearKCNFs n 3 (Δ * n) R b d,
      F.toCNF.Unsatisfiable ∧
      Nonempty (SoSPseudoExpectation D F.toCNF) ∧
      (∀ π : SoSProof F.toCNF, D < π.degree) ∧
      (4 ≤ D → ∀ π : SoSProof F.toCNF,
        2 ^ (((D - 2) / 4) ^ 2 / (2 * (n + D))) ≤ π.monomialSize) ∧
      (∀ d' : Nat, 2 * d' ≤ D →
        Nonempty (SAPseudoExpectation d' F.toCNF) ∧
        (∀ π : SAProof F.toCNF, d' < π.degree)) := by
  intro b d g y R D
  obtain ⟨hbad, hgood⟩ := atserias_subcritical_sos_sa_3halves_lb hq hΔ8 hpq hΔ_poly hy_lo
  refine ⟨hbad, fun F hF => ?_⟩
  obtain ⟨hunsat, hpe, hdeg, hsz, hsa⟩ := hgood F hF
  exact ⟨hunsat, hpe, hdeg, hsz, fun d' hd' => ⟨(hsa d' hd').1, (hsa d' hd').2.1⟩⟩

end PNP.PittValiantAndRandomKCNFDNFHardness
