/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast

/-!
# Graph Patterns, `G(n, p)`, and Non-Monotone `AC⁰` Graph Circuits

This module is the foundation for a Lean 4 development around Benjamin Rossman's paper
*"On the Constant-Depth Complexity of `k`-Clique"*, *Proceedings of the 40th Annual ACM
Symposium on Theory of Computing (STOC 2008)*, pp. 721–730, `doi:10.1145/1374376.1374480`.

Rossman studies the following experiment. Draw an Erdős–Rényi random graph `X ~ G(n, p)` near
the `k`-clique threshold `p = Θ(n^{-2/(k-1)})`, draw a uniformly random `k`-set `A` of vertices,
and compare `X` with the planted graph `X ∪ K_A`. Every graph of the second kind contains a
`k`-clique, while `X` itself contains one only with probability bounded away from `1`. A circuit
that decides `k`-clique on average must therefore tell the two graphs apart. Rossman's main
theorem says that constant-depth circuits of size `O(n^{k/4})` cannot. This module sets up every
object that experiment mentions, with self-contained proofs.

## Contents

1. **Graphs and cliques.** `Edge n` (pairs `u < v` in `Fin n`), `Graph n := Edge n → Bool`,
   `cliqueEdges S` with `card_cliqueEdges : |K_S| = C(|S|, 2)`, `HasKClique`, and the planted
   graph `plant X S = X ∪ K_S` (`plant_hasKClique`).
2. **The finite model `G(n, p)`.** Product Bernoulli weights `weight`, the factorization
   identity `sum_prod_bool`, probabilities `erProb` with the usual monotonicity, complement, and
   union-bound rules, and the exact formulas `erProb_contains_union`
   (`Pr[E ⊆ X ∪ K] = p^{|E \ K|}`) and `erProb_term` (`Pr[P ⊆ X, N ∩ X = ∅] = p^{|P|}(1-p)^{|N|}`).
3. **Planting a random `k`-clique.** `kSets n k`, `plantedProb`, and the disagreement
   probability `disagreeProb n k p f = Pr_{X, A}[f(X ∪ K_A) ≠ f(X)]`; the exact superset count
   `card_kSets_superset` and its ratio bound `superset_ratio_le` (`Pr_A[V ⊆ A] ≤ (k / n)^{|V|}`).
4. **Pattern potential.** `patternVerts`, the threshold potential
   `potential k v e = v - 2e / (k - 1)`, `potential_clique` (`Φ_k(K_k) = 0`),
   `potential_sub_clique_ge`, `potential_proper_ge` (every proper sub-pattern of `K_k` has
   `Φ_k ≥ 2 / (k - 1)` when `k ≥ 3`), the density `m(K_k) = (k - 1) / 2`, the one-vertex
   extension law, and the scaling identity `pattern_ratio_eq`
   (`(k / n)^v p^{-e} = k^v c^{-e} n^{-Φ_k(v, e)}` at `p = c n^{-2/(k-1)}`).
5. **Non-monotone `AC⁰` graph circuits.** Unbounded fan-in `AND`/`OR` gates over edge literals
   and earlier gate literals of either polarity (`Gate`, `Circuit`), with `size`, `wires`,
   `depth`, `readEdges`, and the locality lemma `Circuit.eval_congr`.
6. **The depth-2 upper bound.** `bruteForceCircuit n k` is an `OR` of `C(n, k)` clique `AND`s;
   it computes `k`-clique exactly (`bruteForceCircuit_eval`), has depth at most `2`
   (`bruteForceCircuit_depth_le`), and has `C(n, k) + 1 ≤ n^k + 1` gates.

## Modeling Notes

- Negations are pushed to the literals, which is the standard normal form for `AC⁰`: a `NOT` gate
  never changes depth or size by more than a constant factor after De Morgan rewriting. Both edge
  literals and gate literals carry a polarity bit, so circuits are fully non-monotone.
- A gate may only usefully reference earlier gates; references to missing gates read `false`.
  This keeps evaluation total without a well-formedness side condition, and every lower bound
  in this development holds for all such gate lists.
- Probabilities are finite sums over all `2^{C(n,2)}` graphs, so every statement is an exact
  finite identity or inequality with no measure-theoretic overhead.
-/

namespace PNP.RossmanAC0

open Finset

/-! ## Section 1: Graphs, Cliques, and Planting -/

/-- An undirected edge of the complete graph on `Fin n`, stored as an ordered pair `u < v`. -/
abbrev Edge (n : ℕ) := { e : Fin n × Fin n // e.1 < e.2 }

/-- A simple graph on vertex set `Fin n`, given by the indicator of its edge set. -/
abbrev Graph (n : ℕ) := Edge n → Bool

/-- The edge set `K_S` of the complete graph on the vertex set `S`. -/
def cliqueEdges {n : ℕ} (S : Finset (Fin n)) : Finset (Edge n) :=
  univ.filter fun e => e.val.1 ∈ S ∧ e.val.2 ∈ S

/-- An edge lies in `K_S` exactly when both of its endpoints lie in `S`. -/
@[simp] theorem mem_cliqueEdges {n : ℕ} (S : Finset (Fin n)) (e : Edge n) :
    e ∈ cliqueEdges S ↔ e.val.1 ∈ S ∧ e.val.2 ∈ S := by
  simp [cliqueEdges]

/-- The clique on `S` has exactly `C(|S|, 2)` edges. -/
theorem card_cliqueEdges {n : ℕ} (S : Finset (Fin n)) :
    (cliqueEdges S).card = S.card.choose 2 := by
  have hbij : (cliqueEdges S).card = (S.powersetCard 2).card := by
    refine Finset.card_bij (fun e _ => ({e.val.1, e.val.2} : Finset (Fin n))) ?_ ?_ ?_
    · intro e he
      rw [mem_cliqueEdges] at he
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair (ne_of_lt e.property)⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact he.1
      · rw [Finset.mem_singleton.mp hx2]; exact he.2
    · intro e₁ _ e₂ _ heq
      have h1 : e₁.val.1 ∈ ({e₂.val.1, e₂.val.2} : Finset (Fin n)) := by
        rw [← heq]; exact Finset.mem_insert_self _ _
      have h2 : e₁.val.2 ∈ ({e₂.val.1, e₂.val.2} : Finset (Fin n)) := by
        rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp h1 with h1a | h1b <;>
      rcases Finset.mem_insert.mp h2 with h2a | h2b
      · exfalso; exact ne_of_lt e₁.property (h1a.trans h2a.symm)
      · rw [Finset.mem_singleton] at h2b
        exact Subtype.ext (Prod.ext h1a h2b)
      · rw [Finset.mem_singleton] at h1b
        exfalso
        have : e₂.val.2 < e₂.val.1 := by rw [← h1b, ← h2a]; exact e₁.property
        exact lt_asymm e₂.property this
      · rw [Finset.mem_singleton] at h1b h2b
        exfalso; exact ne_of_lt e₁.property (h1b.trans h2b.symm)
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT.2
      have ha : a ∈ S := hT.1 (Finset.mem_insert_self _ _)
      have hb : b ∈ S := hT.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      by_cases hlt : a < b
      · exact ⟨⟨(a, b), hlt⟩, by simp [ha, hb], rfl⟩
      · have hba : b < a := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hab)
        exact ⟨⟨(b, a), hba⟩, by simp [ha, hb], Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard]

/-- The complete graph on `Fin n` has `C(n, 2)` edges, so `Graph n` has `C(n, 2)` coordinates. -/
theorem card_edge (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  have huniv : (Finset.univ : Finset (Edge n)) = cliqueEdges Finset.univ := by
    ext e; simp
  rw [Fintype.card, huniv, card_cliqueEdges, Finset.card_univ, Fintype.card_fin]

/-- `G` contains a `k`-clique: some `k`-set of vertices has all of its pairs present as edges. -/
def HasKClique {n : ℕ} (k : ℕ) (G : Graph n) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ ∀ e ∈ cliqueEdges S, G e = true

/-- The planted graph `X ∪ K_S`: every edge of `X` together with every pair inside `S`. -/
def plant {n : ℕ} (X : Graph n) (S : Finset (Fin n)) : Graph n :=
  fun e => X e || decide (e ∈ cliqueEdges S)

/-- Planting only adds edges. -/
theorem plant_of_true {n : ℕ} {X : Graph n} (S : Finset (Fin n)) {e : Edge n}
    (h : X e = true) : plant X S e = true := by
  simp [plant, h]

/-- Planting leaves every edge outside `K_S` unchanged. -/
theorem plant_of_not_mem {n : ℕ} (X : Graph n) {S : Finset (Fin n)} {e : Edge n}
    (h : e ∉ cliqueEdges S) : plant X S e = X e := by
  simp only [plant, decide_eq_false h, Bool.or_false]

/-- Planting a `k`-set always produces a graph that contains a `k`-clique. -/
theorem plant_hasKClique {n k : ℕ} (X : Graph n) {S : Finset (Fin n)} (hS : S.card = k) :
    HasKClique k (plant X S) :=
  ⟨S, hS, fun e he => by simp [plant, he]⟩

/-- `HasKClique` is monotone: adding edges preserves the existence of a `k`-clique. -/
theorem HasKClique.mono {n k : ℕ} {G G' : Graph n} (hle : ∀ e, G e = true → G' e = true)
    (h : HasKClique k G) : HasKClique k G' := by
  obtain ⟨S, hS, hcl⟩ := h
  exact ⟨S, hS, fun e he => hle e (hcl e he)⟩

/-! ## Section 2: The Finite Erdős–Rényi Model `G(n, p)` -/

/-- Product Bernoulli weight of the graph `G` in `G(n, p)`: `p^{|E(G)|} (1 - p)^{C(n,2) - |E(G)|}`.
-/
def weight {n : ℕ} (p : ℝ) (G : Graph n) : ℝ :=
  ∏ e, if G e then p else 1 - p

/-- Factorization over the Boolean cube: a sum of edgewise products is a product of edgewise
sums. Every exact probability formula in this development reduces to this identity. -/
theorem sum_prod_bool {n : ℕ} (h : Edge n → Bool → ℝ) :
    ∑ G : Graph n, ∏ e, h e (G e) = ∏ e, (h e true + h e false) := by
  rw [← Fintype.prod_sum h]
  exact Finset.prod_congr rfl fun e _ => Fintype.sum_bool (h e)

/-- Bernoulli weights are nonnegative for `0 ≤ p ≤ 1`. -/
theorem weight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (G : Graph n) :
    0 ≤ weight p G := by
  unfold weight
  refine Finset.prod_nonneg fun e _ => ?_
  cases G e <;> simp [hp0, hp1]

/-- Bernoulli weights sum to `1` over all graphs. -/
theorem sum_weight {n : ℕ} (p : ℝ) : ∑ G : Graph n, weight p G = 1 := by
  unfold weight
  rw [sum_prod_bool (fun _ b => if b then p else 1 - p)]
  simp

/-- The probability of the event `E` when `X ~ G(n, p)`. -/
noncomputable def erProb {n : ℕ} (p : ℝ) (E : Graph n → Prop) : ℝ := by
  classical
  exact ∑ G : Graph n, if E G then weight p G else 0

/-- Probabilities are nonnegative. -/
theorem erProb_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (E : Graph n → Prop) :
    0 ≤ erProb p E := by
  classical
  unfold erProb
  refine Finset.sum_nonneg fun G _ => ?_
  by_cases h : E G <;> simp [h, weight_nonneg hp0 hp1]

/-- Probability is monotone under pointwise implication of events. -/
theorem erProb_mono {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {E₁ E₂ : Graph n → Prop}
    (himp : ∀ G, E₁ G → E₂ G) : erProb p E₁ ≤ erProb p E₂ := by
  classical
  unfold erProb
  refine Finset.sum_le_sum fun G _ => ?_
  by_cases h1 : E₁ G
  · simp [h1, himp G h1]
  · by_cases h2 : E₂ G <;> simp [h1, h2, weight_nonneg hp0 hp1]

/-- Pointwise equivalent events have equal probability. -/
theorem erProb_congr {n : ℕ} (p : ℝ) {E₁ E₂ : Graph n → Prop} (h : ∀ G, E₁ G ↔ E₂ G) :
    erProb p E₁ = erProb p E₂ := by
  have : E₁ = E₂ := funext fun G => propext (h G)
  rw [this]

/-- The sure event has probability `1`. -/
theorem erProb_true {n : ℕ} (p : ℝ) : erProb p (fun _ : Graph n => True) = 1 := by
  classical
  simp [erProb, sum_weight]

/-- Probabilities are at most `1`. -/
theorem erProb_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (E : Graph n → Prop) :
    erProb p E ≤ 1 :=
  (erProb_mono hp0 hp1 (fun _ _ => trivial)).trans_eq (erProb_true p)

/-- Complement rule: `Pr[¬E] = 1 - Pr[E]`. -/
theorem erProb_not {n : ℕ} (p : ℝ) (E : Graph n → Prop) :
    erProb p (fun G => ¬ E G) = 1 - erProb p E := by
  classical
  have hsum : erProb p E + erProb p (fun G => ¬ E G) = 1 := by
    unfold erProb
    rw [← Finset.sum_add_distrib, ← sum_weight (n := n) p]
    refine Finset.sum_congr rfl fun G _ => ?_
    by_cases h : E G <;> simp [h]
  linarith

/-- Binary union bound. -/
theorem erProb_or_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (E₁ E₂ : Graph n → Prop) :
    erProb p (fun G => E₁ G ∨ E₂ G) ≤ erProb p E₁ + erProb p E₂ := by
  classical
  unfold erProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun G _ => ?_
  have hw := weight_nonneg hp0 hp1 G
  by_cases h1 : E₁ G <;> by_cases h2 : E₂ G <;> simp [h1, h2, hw]

/-- Finite union bound over a `Finset` of indices. -/
theorem erProb_exists_le {n : ℕ} {α : Type*} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (T : Finset α) (E : α → Graph n → Prop) :
    erProb p (fun G => ∃ a ∈ T, E a G) ≤ ∑ a ∈ T, erProb p (E a) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      unfold erProb
      simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      calc erProb p (fun G => ∃ b ∈ insert a s, E b G)
          = erProb p (fun G => E a G ∨ ∃ b ∈ s, E b G) :=
            erProb_congr p fun G => by simp [Finset.mem_insert, or_and_right, exists_or]
        _ ≤ erProb p (E a) + erProb p (fun G => ∃ b ∈ s, E b G) := erProb_or_le hp0 hp1 _ _
        _ ≤ erProb p (E a) + ∑ b ∈ s, erProb p (E b) := by linarith

/-- Probability of an edgewise-defined event: if `E G` holds exactly when every edge value
`G e` is allowed by the Boolean mask `a e`, then `Pr[E]` factors over the edges. -/
theorem erProb_forall_mask {n : ℕ} (p : ℝ) (a : Edge n → Bool → Bool) :
    erProb p (fun G => ∀ e, a e (G e) = true) =
      ∏ e, ((if a e true then p else 0) + (if a e false then 1 - p else 0)) := by
  classical
  unfold erProb
  have hterm : ∀ G : Graph n, (if ∀ e, a e (G e) = true then weight p G else 0) =
      ∏ e, ((if G e then p else 1 - p) * (if a e (G e) = true then 1 else 0)) := by
    intro G
    rw [Finset.prod_mul_distrib, Fintype.prod_boole]
    split_ifs <;> simp [weight]
  have hsum : ∑ G : Graph n, (if ∀ e, a e (G e) = true then weight p G else 0) =
      ∏ e, ((if a e true then p else 0) + (if a e false then 1 - p else 0)) := by
    simp_rw [hterm]
    rw [sum_prod_bool (fun e b => (if b then p else 1 - p) * (if a e b = true then 1 else 0))]
    refine Finset.prod_congr rfl fun e _ => ?_
    cases h1 : a e true <;> cases h2 : a e false <;> simp
  convert hsum

/-- Exact containment probability in a union: `Pr_X[E ⊆ X ∪ K] = p^{|E \ K|}`. -/
theorem erProb_contains_union {n : ℕ} (p : ℝ) (E K : Finset (Edge n)) :
    erProb p (fun G => ∀ e ∈ E, G e = true ∨ e ∈ K) = p ^ (E \ K).card := by
  classical
  have hev : ∀ G : Graph n, (∀ e ∈ E, G e = true ∨ e ∈ K) ↔
      ∀ e, (!(decide (e ∈ E)) || G e || decide (e ∈ K)) = true := by
    intro G
    constructor
    · intro h e
      by_cases hE : e ∈ E
      · rcases h e hE with h1 | h1 <;> simp [h1]
      · simp [hE]
    · intro h e hE
      have := h e
      by_cases hK : e ∈ K <;> simp_all
  have hm := erProb_forall_mask p (fun e b => !(decide (e ∈ E)) || b || decide (e ∈ K))
  rw [erProb_congr p hev, hm, ← Finset.prod_const, ← Fintype.prod_ite_mem (E \ K)]
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases hE : e ∈ E <;> by_cases hK : e ∈ K <;> simp [hE, hK]

/-- Exact containment probability: `Pr_X[E ⊆ X] = p^{|E|}`. -/
theorem erProb_contains {n : ℕ} (p : ℝ) (E : Finset (Edge n)) :
    erProb p (fun G => ∀ e ∈ E, G e = true) = p ^ E.card := by
  have h := erProb_contains_union p E ∅
  simp only [Finset.notMem_empty, or_false, Finset.sdiff_empty] at h
  exact h

/-- Exact probability of a non-monotone term: for disjoint `P` and `N`,
`Pr_X[P ⊆ X ∧ N ∩ X = ∅] = p^{|P|} (1 - p)^{|N|}`. -/
theorem erProb_term {n : ℕ} (p : ℝ) (P N : Finset (Edge n)) (hPN : Disjoint P N) :
    erProb p (fun G => (∀ e ∈ P, G e = true) ∧ ∀ e ∈ N, G e = false) =
      p ^ P.card * (1 - p) ^ N.card := by
  classical
  have hev : ∀ G : Graph n, ((∀ e ∈ P, G e = true) ∧ ∀ e ∈ N, G e = false) ↔
      ∀ e, ((!(decide (e ∈ P)) || G e) && (!(decide (e ∈ N)) || !G e)) = true := by
    intro G
    constructor
    · rintro ⟨hP, hN⟩ e
      by_cases h1 : e ∈ P
      · have h2 : e ∉ N := Finset.disjoint_left.mp hPN h1
        simp [h1, h2, hP e h1]
      · by_cases h2 : e ∈ N <;> simp [h1, h2, hN e]
    · intro h
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · have := h e; simp_all
      · have := h e; simp_all
  have hm := erProb_forall_mask p
    (fun e b => (!(decide (e ∈ P)) || b) && (!(decide (e ∈ N)) || !b))
  rw [erProb_congr p hev, hm, ← Finset.prod_const, ← Finset.prod_const,
    ← Fintype.prod_ite_mem P, ← Fintype.prod_ite_mem N, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases h1 : e ∈ P
  · have h2 : e ∉ N := Finset.disjoint_left.mp hPN h1
    simp [h1, h2]
  · by_cases h2 : e ∈ N <;> simp [h1, h2]


/-! ## Section 3: Planting a Uniformly Random `k`-Clique -/

/-- All `k`-element vertex sets: the sample space of the planted clique location `A`. -/
def kSets (n k : ℕ) : Finset (Finset (Fin n)) :=
  (univ : Finset (Fin n)).powersetCard k

/-- Membership in `kSets n k` is exactly having cardinality `k`. -/
@[simp] theorem mem_kSets {n k : ℕ} {S : Finset (Fin n)} : S ∈ kSets n k ↔ S.card = k := by
  simp [kSets]

/-- There are `C(n, k)` possible planted clique locations. -/
theorem card_kSets (n k : ℕ) : (kSets n k).card = n.choose k := by
  simp [kSets]

/-- The probability of `E` on the planted graph `X ∪ K_A`, where `X ~ G(n, p)` and `A` is a
uniformly random `k`-set drawn independently of `X`. -/
noncomputable def plantedProb {n : ℕ} (k : ℕ) (p : ℝ) (E : Graph n → Prop) : ℝ :=
  (∑ S ∈ kSets n k, erProb p (fun X => E (plant X S))) / (n.choose k : ℝ)

/-- The disagreement probability `Pr_{X, A}[f(X ∪ K_A) ≠ f(X)]` of a Boolean function on graphs.
Rossman's main theorem says that this is `o(1)` for every small constant-depth circuit. -/
noncomputable def disagreeProb {n : ℕ} (k : ℕ) (p : ℝ) (f : Graph n → Bool) : ℝ :=
  (∑ S ∈ kSets n k, erProb p (fun X => f (plant X S) ≠ f X)) / (n.choose k : ℝ)

/-- Averaging bound: if every planted location contributes at most `b`, so does the average. -/
theorem avg_le_of_forall_le {n k : ℕ} (hkn : k ≤ n) (g : Finset (Fin n) → ℝ) {b : ℝ}
    (hb : ∀ S ∈ kSets n k, g S ≤ b) : (∑ S ∈ kSets n k, g S) / (n.choose k : ℝ) ≤ b := by
  have hc : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  rw [div_le_iff₀ hc]
  calc ∑ S ∈ kSets n k, g S ≤ ∑ _S ∈ kSets n k, b := Finset.sum_le_sum hb
    _ = b * n.choose k := by rw [Finset.sum_const, card_kSets, nsmul_eq_mul, mul_comm]

/-- The average of a constant over the planted locations is that constant. -/
theorem avg_const {n k : ℕ} (hkn : k ≤ n) (b : ℝ) :
    (∑ _S ∈ kSets n k, b) / (n.choose k : ℝ) = b := by
  have hc : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
  rw [Finset.sum_const, card_kSets, nsmul_eq_mul]
  field_simp

/-- Planted probabilities are nonnegative. -/
theorem plantedProb_nonneg {n k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : Graph n → Prop) : 0 ≤ plantedProb k p E :=
  div_nonneg (Finset.sum_nonneg fun _ _ => erProb_nonneg hp0 hp1 _) (Nat.cast_nonneg _)

/-- Disagreement probabilities are nonnegative. -/
theorem disagreeProb_nonneg {n k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : Graph n → Bool) : 0 ≤ disagreeProb k p f :=
  div_nonneg (Finset.sum_nonneg fun _ _ => erProb_nonneg hp0 hp1 _) (Nat.cast_nonneg _)

/-- The planted graph contains a `k`-clique with probability `1`. -/
theorem plantedProb_hasKClique {n k : ℕ} (hkn : k ≤ n) (p : ℝ) :
    plantedProb k p (fun G : Graph n => HasKClique k G) = 1 := by
  unfold plantedProb
  have hterm : ∀ S ∈ kSets n k, erProb p (fun X : Graph n => HasKClique k (plant X S)) = 1 := by
    intro S hS
    rw [erProb_congr p (E₂ := fun _ => True) fun X =>
      iff_true_intro (plant_hasKClique X (mem_kSets.mp hS)), erProb_true]
  rw [Finset.sum_congr rfl hterm, avg_const hkn]

/-- The number of `k`-sets containing a fixed vertex set `V` (with `|V| ≤ k`) is
`C(n - |V|, k - |V|)`. -/
theorem card_kSets_superset {n k : ℕ} (V : Finset (Fin n)) (hV : V.card ≤ k) :
    ((kSets n k).filter (V ⊆ ·)).card = (n - V.card).choose (k - V.card) := by
  have h := Finset.card_filter_powersetCard_subset V (univ : Finset (Fin n)) k (subset_univ V) hV
  simpa [kSets] using h

/-- Falling factorial comparison: for `k ≤ n`, `k^{(v)} n^v ≤ n^{(v)} k^v`. -/
theorem descFactorial_mul_pow_le {n k : ℕ} (hkn : k ≤ n) (v : ℕ) :
    k.descFactorial v * n ^ v ≤ n.descFactorial v * k ^ v := by
  induction v with
  | zero => simp
  | succ v ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      have h1 : (k - v) * n ≤ (n - v) * k := by
        rcases le_or_gt v k with h | h
        · rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm k n]
          exact Nat.sub_le_sub_left (Nat.mul_le_mul_left v hkn) (n * k)
        · simp [Nat.sub_eq_zero_of_le h.le]
      calc (k - v) * k.descFactorial v * (n ^ v * n)
          = ((k - v) * n) * (k.descFactorial v * n ^ v) := by ring
        _ ≤ ((n - v) * k) * (n.descFactorial v * k ^ v) := Nat.mul_le_mul h1 ih
        _ = (n - v) * n.descFactorial v * (k ^ v * k) := by ring

/-- Superset-count bound in natural numbers: `C(n - v, k - v) n^v ≤ C(n, k) k^v`. -/
theorem superset_count_mul_le {n k v : ℕ} (hvk : v ≤ k) (hkn : k ≤ n) :
    (n - v).choose (k - v) * n ^ v ≤ n.choose k * k ^ v := by
  have hmul := Nat.choose_mul (n := n) (k := k) (s := v) hvk
  have hpos : 0 < n.choose v * v.factorial :=
    Nat.mul_pos (Nat.choose_pos (hvk.trans hkn)) (Nat.factorial_pos v)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  have e1 : (n - v).choose (k - v) * n ^ v * (n.choose v * v.factorial) =
      n.choose k * (k.descFactorial v * n ^ v) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    calc (n - v).choose (k - v) * n ^ v * (n.choose v * v.factorial)
        = n ^ v * v.factorial * (n.choose v * (n - v).choose (k - v)) := by ring
      _ = n ^ v * v.factorial * (n.choose k * k.choose v) := by rw [hmul]
      _ = n.choose k * (v.factorial * k.choose v * n ^ v) := by ring
  have e2 : n.choose k * (n.descFactorial v * k ^ v) =
      n.choose k * k ^ v * (n.choose v * v.factorial) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
  rw [e1, ← e2]
  exact Nat.mul_le_mul_left _ (descFactorial_mul_pow_le hkn v)

/-- Probability that a uniformly random `k`-set contains a fixed `v`-set is at most
`(k / n)^v`. -/
theorem superset_ratio_le {n k v : ℕ} (hvk : v ≤ k) (hkn : k ≤ n) (hn : 0 < n) :
    ((n - v).choose (k - v) : ℝ) / (n.choose k : ℝ) ≤ ((k : ℝ) / n) ^ v := by
  have hc : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have hnv : (0 : ℝ) < (n : ℝ) ^ v := by positivity
  rw [div_pow, div_le_div_iff₀ hc hnv]
  have h := superset_count_mul_le hvk hkn
  rw [mul_comm (n.choose k)] at h
  exact_mod_cast h

/-! ## Section 4: Patterns, Densities, and the Threshold Potential -/

/-- The vertex set `V*(H)` spanned by a pattern (edge set) `H`. -/
def patternVerts {n : ℕ} (H : Finset (Edge n)) : Finset (Fin n) :=
  H.biUnion fun e => {e.val.1, e.val.2}

/-- A vertex is spanned by `H` exactly when it is an endpoint of some edge of `H`. -/
theorem mem_patternVerts {n : ℕ} {H : Finset (Edge n)} {u : Fin n} :
    u ∈ patternVerts H ↔ ∃ e ∈ H, u = e.val.1 ∨ u = e.val.2 := by
  simp [patternVerts]

/-- A pattern lies inside the clique `K_S` exactly when its vertex set lies inside `S`. -/
theorem subset_cliqueEdges_iff {n : ℕ} (H : Finset (Edge n)) (S : Finset (Fin n)) :
    H ⊆ cliqueEdges S ↔ patternVerts H ⊆ S := by
  constructor
  · intro h u hu
    obtain ⟨e, he, rfl | rfl⟩ := mem_patternVerts.mp hu
    · exact ((mem_cliqueEdges S e).mp (h he)).1
    · exact ((mem_cliqueEdges S e).mp (h he)).2
  · intro h e he
    rw [mem_cliqueEdges]
    exact ⟨h (mem_patternVerts.mpr ⟨e, he, Or.inl rfl⟩),
      h (mem_patternVerts.mpr ⟨e, he, Or.inr rfl⟩)⟩

/-- A pattern has at most `C(|V*(H)|, 2)` edges. -/
theorem card_le_choose_patternVerts {n : ℕ} (H : Finset (Edge n)) :
    H.card ≤ (patternVerts H).card.choose 2 := by
  rw [← card_cliqueEdges]
  exact Finset.card_le_card ((subset_cliqueEdges_iff H _).mpr subset_rfl)

/-- Rossman's threshold potential `Φ_k(v, e) = v - 2e / (k - 1)` of a pattern with `v` vertices
and `e` edges. At `p = n^{-2/(k-1)}` a fixed copy of the pattern appears inside a random
`k`-set with weight `≈ n^{-Φ_k}` relative to its `G(n, p)` probability. -/
noncomputable def potential (k v e : ℕ) : ℝ :=
  (v : ℝ) - 2 * (e : ℝ) / ((k : ℝ) - 1)

/-- The `k`-clique has potential exactly zero: `Φ_k(K_k) = k - 2 C(k, 2) / (k - 1) = 0`. -/
theorem potential_clique {k : ℕ} (hk : 2 ≤ k) : potential k k (k.choose 2) = 0 := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  unfold potential
  rw [Nat.cast_choose_two, sub_eq_zero]
  field_simp

/-- Lower bound for any pattern with `e ≤ C(v, 2)`: `Φ_k(v, e) ≥ v (k - v) / (k - 1)`. -/
theorem potential_sub_clique_ge {k v e : ℕ} (hk : 2 ≤ k) (he : e ≤ v.choose 2) :
    (v : ℝ) * ((k : ℝ) - v) / ((k : ℝ) - 1) ≤ potential k v e := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have he' : (e : ℝ) ≤ (v : ℝ) * ((v : ℝ) - 1) / 2 := by
    rw [← Nat.cast_choose_two]; exact_mod_cast he
  unfold potential
  rw [div_le_iff₀ hk1]
  have hexp : ((v : ℝ) - 2 * e / ((k : ℝ) - 1)) * ((k : ℝ) - 1) = v * ((k : ℝ) - 1) - 2 * e := by
    field_simp
  rw [hexp]
  nlinarith

/-- **Positivity of proper sub-patterns of `K_k`.** For `k ≥ 3`, every nonempty sub-pattern of a
`k`-clique other than the full clique has potential at least `2 / (k - 1)`. This is the
arithmetic reason that `K_k` is the unique pattern visible at the threshold. -/
theorem potential_proper_ge {k v e : ℕ} (hk : 3 ≤ k) (hv1 : 1 ≤ v) (hvk : v ≤ k)
    (he : e ≤ v.choose 2) (hfull : v = k → e < k.choose 2) :
    2 / ((k : ℝ) - 1) ≤ potential k v e := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  rcases lt_or_eq_of_le hvk with hlt | hveq
  · have h1 := potential_sub_clique_ge (k := k) (by omega) he
    have hvk' : (v : ℝ) + 1 ≤ k := by exact_mod_cast hlt
    have hv1' : (1 : ℝ) ≤ v := by exact_mod_cast hv1
    have hprod : (k : ℝ) - 1 ≤ v * ((k : ℝ) - v) := by nlinarith
    calc 2 / ((k : ℝ) - 1) ≤ 1 := by rw [div_le_one hk1]; linarith
      _ = ((k : ℝ) - 1) / ((k : ℝ) - 1) := (div_self (ne_of_gt hk1)).symm
      _ ≤ v * ((k : ℝ) - v) / ((k : ℝ) - 1) := by gcongr
      _ ≤ potential k v e := h1
  · subst hveq
    have he2 : e + 1 ≤ v.choose 2 := hfull rfl
    have he' : (e : ℝ) + 1 ≤ (v : ℝ) * ((v : ℝ) - 1) / 2 := by
      rw [← Nat.cast_choose_two]; exact_mod_cast he2
    unfold potential
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hk1]
    nlinarith

/-- The maximum edge density of `K_k` is `m(K_k) = C(k, 2) / k = (k - 1) / 2`. -/
theorem clique_density {k : ℕ} (hk : 1 ≤ k) : (k.choose 2 : ℝ) / k = ((k : ℝ) - 1) / 2 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [Nat.cast_choose_two]
  field_simp

/-- One-vertex extension law: adding a vertex joined by `j` new edges changes the potential by
`1 - 2j / (k - 1)`, which is positive exactly when `j < (k - 1) / 2`. -/
theorem potential_extend (k v e j : ℕ) :
    potential k (v + 1) (e + j) = potential k v e + (1 - 2 * (j : ℝ) / ((k : ℝ) - 1)) := by
  unfold potential
  push_cast
  ring

/-- Scaling identity at `p = c n^{-2/(k-1)}`: `(k / n)^v p^{-e} = k^v c^{-e} n^{-Φ_k(v, e)}`. -/
theorem pattern_ratio_eq {n k v e : ℕ} {c p : ℝ} (hn : 0 < n)
    (hp : p = c * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1))) :
    ((k : ℝ) / n) ^ v * (p ^ e)⁻¹ = (k : ℝ) ^ v * (c ^ e)⁻¹ * (n : ℝ) ^ (-potential k v e) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  subst hp
  have hexp : -potential k v e = -(v : ℝ) - (-(2 : ℝ) / ((k : ℝ) - 1)) * e := by
    unfold potential; ring
  rw [hexp, Real.rpow_sub hn', Real.rpow_neg hn'.le, Real.rpow_natCast,
    Real.rpow_mul_natCast hn'.le, mul_pow, div_pow]
  ring

/-- Uniform bound on the scaled pattern weight when the potential is at least `2 / (k - 1)`. -/
theorem pattern_ratio_le {n k v e m : ℕ} {c p : ℝ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hc : 0 < c)
    (hp : p = c * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1))) (hvk : v ≤ k) (hem : e ≤ m)
    (hpot : 2 / ((k : ℝ) - 1) ≤ potential k v e) :
    ((k : ℝ) / n) ^ v * (p ^ e)⁻¹ ≤
      (k : ℝ) ^ k * (max 1 c⁻¹) ^ m * (n : ℝ) ^ (-(2 / ((k : ℝ) - 1))) := by
  rw [pattern_ratio_eq (by omega) hp]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (k : ℝ) ^ v ≤ (k : ℝ) ^ k := pow_le_pow_right₀ hk1 hvk
  have h2 : (c ^ e)⁻¹ ≤ (max 1 c⁻¹) ^ m := by
    rw [← inv_pow]
    calc c⁻¹ ^ e ≤ (max 1 c⁻¹) ^ e :=
          pow_le_pow_left₀ (inv_nonneg.mpr hc.le) (le_max_right _ _) e
      _ ≤ (max 1 c⁻¹) ^ m := pow_le_pow_right₀ (le_max_left _ _) hem
  have h3 : (n : ℝ) ^ (-potential k v e) ≤ (n : ℝ) ^ (-(2 / ((k : ℝ) - 1))) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hpot)
  have hA : (0 : ℝ) ≤ (k : ℝ) ^ v := by positivity
  have hB : (0 : ℝ) ≤ (c ^ e)⁻¹ := by positivity
  have hC : (0 : ℝ) ≤ (n : ℝ) ^ (-potential k v e) := by positivity
  have hD : (0 : ℝ) ≤ (k : ℝ) ^ k := by positivity
  calc (k : ℝ) ^ v * (c ^ e)⁻¹ * (n : ℝ) ^ (-potential k v e)
      ≤ (k : ℝ) ^ k * (max 1 c⁻¹) ^ m * (n : ℝ) ^ (-potential k v e) := by
        gcongr
    _ ≤ (k : ℝ) ^ k * (max 1 c⁻¹) ^ m * (n : ℝ) ^ (-(2 / ((k : ℝ) - 1))) := by
        gcongr

/-! ## Section 5: Non-Monotone Unbounded Fan-In `AC⁰` Graph Circuits -/

/-- An unbounded fan-in gate. It computes the `AND` (if `isAnd`) or the `OR` of its literals.
An edge literal `(e, b)` is true when `G e = b`, and a gate literal `(i, b)` is true when the
value of gate `i` equals `b`, so negations are available at every input of every gate. -/
structure Gate (n : ℕ) where
  -- `true` for an `AND` gate and `false` for an `OR` gate.
  isAnd : Bool
  -- Edge literals `(e, b)`, true when the edge indicator `G e` equals `b`.
  edgeLits : List (Edge n × Bool)
  -- Gate literals `(i, b)`, true when the value of the earlier gate `i` equals `b`.
  gateLits : List (ℕ × Bool)

/-- The value of a gate on graph `G`, given the list `vals` of values of the gates before it. -/
def Gate.eval {n : ℕ} (G : Graph n) (vals : List Bool) (g : Gate n) : Bool :=
  let ls := g.edgeLits.map (fun l => G l.1 == l.2) ++
    g.gateLits.map (fun l => vals.getD l.1 false == l.2)
  if g.isAnd then ls.all id else ls.any id

/-- A gate's value depends on the graph only through the edges it reads. -/
theorem Gate.eval_congr {n : ℕ} {G G' : Graph n} (vals : List Bool) (g : Gate n)
    (h : ∀ l ∈ g.edgeLits, G l.1 = G' l.1) : g.eval G vals = g.eval G' vals := by
  unfold Gate.eval
  have hmap : g.edgeLits.map (fun l => G l.1 == l.2) = g.edgeLits.map (fun l => G' l.1 == l.2) :=
    List.map_congr_left fun l hl => by rw [h l hl]
  rw [hmap]

/-- Evaluate a list of gates in order, appending each gate's value to the accumulator `acc`. -/
def evalGates {n : ℕ} (G : Graph n) : List (Gate n) → List Bool → List Bool
  | [], acc => acc
  | g :: gs, acc => evalGates G gs (acc ++ [g.eval G acc])

/-- Evaluating a concatenation of gate lists evaluates the second list after the first. -/
theorem evalGates_append {n : ℕ} (G : Graph n) (gs₁ gs₂ : List (Gate n)) (acc : List Bool) :
    evalGates G (gs₁ ++ gs₂) acc = evalGates G gs₂ (evalGates G gs₁ acc) := by
  induction gs₁ generalizing acc with
  | nil => rfl
  | cons g gs ih => exact ih _

/-- Gate-list evaluation depends on the graph only through the edges the gates read. -/
theorem evalGates_congr {n : ℕ} {G G' : Graph n} (gs : List (Gate n)) (acc : List Bool)
    (h : ∀ g ∈ gs, ∀ l ∈ g.edgeLits, G l.1 = G' l.1) : evalGates G gs acc = evalGates G' gs acc := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      simp only [evalGates]
      rw [Gate.eval_congr acc g (h g List.mem_cons_self)]
      exact ih _ fun g' hg' => h g' (List.mem_cons_of_mem _ hg')

/-- A non-monotone unbounded fan-in circuit over the `C(n, 2)` edge variables: a list of gates
evaluated in order, whose output is the value of the last gate. -/
structure Circuit (n : ℕ) where
  -- The gates, in evaluation order.
  gates : List (Gate n)

/-- The output of a circuit on graph `G` (the last gate's value, or `false` with no gates). -/
def Circuit.eval {n : ℕ} (C : Circuit n) (G : Graph n) : Bool :=
  (evalGates G C.gates []).getLastD false

/-- Circuit size: the number of gates. This is the size measure of Rossman's theorem. -/
def Circuit.size {n : ℕ} (C : Circuit n) : ℕ := C.gates.length

/-- The number of wires: the total fan-in over all gates. -/
def Circuit.wires {n : ℕ} (C : Circuit n) : ℕ :=
  (C.gates.map fun g => g.edgeLits.length + g.gateLits.length).sum

/-- Depth of a gate given the depths of earlier gates: one more than its deepest gate input. -/
def gateDepth {n : ℕ} (depths : List ℕ) (g : Gate n) : ℕ :=
  (g.gateLits.map fun l => depths.getD l.1 0).foldr max 0 + 1

/-- Compute the depths of a list of gates in order. -/
def evalDepths {n : ℕ} : List (Gate n) → List ℕ → List ℕ
  | [], acc => acc
  | g :: gs, acc => evalDepths gs (acc ++ [gateDepth acc g])

/-- Circuit depth: the maximum depth of any gate (gates reading only edges have depth `1`). -/
def Circuit.depth {n : ℕ} (C : Circuit n) : ℕ :=
  (evalDepths C.gates []).foldr max 0

/-- The set of edge variables that the circuit reads anywhere. -/
noncomputable def Circuit.readEdges {n : ℕ} (C : Circuit n) : Finset (Edge n) :=
  (C.gates.flatMap fun g => g.edgeLits.map Prod.fst).toFinset

/-- Auxiliary length bound: the edges read by a gate list are at most its wires. -/
theorem length_flatMap_edges_le {n : ℕ} (gs : List (Gate n)) :
    (gs.flatMap fun g => g.edgeLits.map Prod.fst).length ≤
      (gs.map fun g => g.edgeLits.length + g.gateLits.length).sum := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.map_cons,
        List.sum_cons]
      omega

/-- A circuit reads at most as many distinct edges as it has wires. -/
theorem Circuit.card_readEdges_le {n : ℕ} (C : Circuit n) : C.readEdges.card ≤ C.wires :=
  (List.toFinset_card_le _).trans (length_flatMap_edges_le C.gates)

/-- **Locality.** A circuit's output depends on the graph only through the edges it reads. -/
theorem Circuit.eval_congr {n : ℕ} (C : Circuit n) {G G' : Graph n}
    (h : ∀ e ∈ C.readEdges, G e = G' e) : C.eval G = C.eval G' := by
  unfold Circuit.eval
  rw [evalGates_congr C.gates [] fun g hg l hl => h l.1 ?_]
  simp only [Circuit.readEdges, List.mem_toFinset, List.mem_flatMap, List.mem_map]
  exact ⟨g, hg, l, hl, rfl⟩

/-- Auxiliary: `foldr max 0` is bounded by any common bound of the list entries. -/
theorem foldr_max_le {l : List ℕ} {b : ℕ} (h : ∀ x ∈ l, x ≤ b) : l.foldr max 0 ≤ b := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldr_cons]
      exact max_le (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-! ## Section 6: The Depth-2 `O(n^k)` Upper Bound for `k`-Clique -/

/-- The `AND` gate testing that all edges of `K_S` are present. -/
noncomputable def cliqueGate {n : ℕ} (S : Finset (Fin n)) : Gate n :=
  ⟨true, (cliqueEdges S).toList.map fun e => (e, true), []⟩

/-- The clique gate on `S` is true exactly when `K_S ⊆ G`. -/
theorem cliqueGate_eval {n : ℕ} (G : Graph n) (vals : List Bool) (S : Finset (Fin n)) :
    (cliqueGate S).eval G vals = decide (∀ e ∈ cliqueEdges S, G e = true) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp [cliqueGate, Gate.eval, List.all_eq_true]

/-- Evaluating a layer of clique gates appends their values to the accumulator. -/
theorem evalGates_cliqueGates {n : ℕ} (G : Graph n) (L : List (Finset (Fin n)))
    (acc : List Bool) :
    evalGates G (L.map cliqueGate) acc =
      acc ++ L.map fun S => decide (∀ e ∈ cliqueEdges S, G e = true) := by
  induction L generalizing acc with
  | nil => simp [evalGates]
  | cons S L ih =>
      simp only [List.map_cons, evalGates, ih, cliqueGate_eval, List.append_assoc,
        List.singleton_append]

/-- Depths of a layer of clique gates: each has depth `1`. -/
theorem evalDepths_cliqueGates {n : ℕ} (L : List (Finset (Fin n))) (acc : List ℕ) :
    evalDepths (L.map cliqueGate) acc = acc ++ L.map fun _ => 1 := by
  induction L generalizing acc with
  | nil => simp [evalDepths]
  | cons S L ih =>
      simp only [List.map_cons, evalDepths, ih, List.append_assoc, List.singleton_append]
      simp [gateDepth, cliqueGate]

/-- The final `OR` gate over the first `m` gate values. -/
def orOfFirst {n : ℕ} (m : ℕ) : Gate n :=
  ⟨false, [], (List.range m).map fun i => (i, true)⟩

/-- The brute-force depth-2 circuit for `k`-clique: an `OR` over all `C(n, k)` clique `AND`s. -/
noncomputable def bruteForceCircuit (n k : ℕ) : Circuit n :=
  ⟨(kSets n k).toList.map cliqueGate ++ [orOfFirst (kSets n k).card]⟩

/-- The final `OR` gate is true exactly when one of the first `m` gate values is true. -/
theorem orOfFirst_eval {n : ℕ} (G : Graph n) (vals : List Bool) :
    (orOfFirst (n := n) vals.length).eval G vals = true ↔ ∃ b ∈ vals, b = true := by
  simp only [orOfFirst, Gate.eval, List.map_nil, List.nil_append, List.map_map,
    Bool.false_eq_true, ↓reduceIte, List.any_map, List.any_eq_true, List.mem_range,
    Function.comp_apply, id_eq, beq_true]
  constructor
  · rintro ⟨i, hi, hv⟩
    rw [List.getD_eq_getElem _ _ hi] at hv
    exact ⟨_, List.getElem_mem hi, hv⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨i, hi, hv⟩ := List.getElem_of_mem hb
    exact ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi]; exact hv⟩

/-- **Correctness of the upper bound:** the brute-force circuit computes `k`-clique exactly. -/
theorem bruteForceCircuit_eval {n k : ℕ} (G : Graph n) :
    (bruteForceCircuit n k).eval G = true ↔ HasKClique k G := by
  unfold bruteForceCircuit Circuit.eval
  simp only
  rw [evalGates_append, evalGates_cliqueGates, List.nil_append]
  have hlen : (kSets n k).card =
      ((kSets n k).toList.map fun S => decide (∀ e ∈ cliqueEdges S, G e = true)).length := by
    simp
  rw [hlen]
  simp only [evalGates, List.getLastD_concat]
  rw [orOfFirst_eval]
  simp only [List.mem_map, Finset.mem_toList, mem_kSets]
  constructor
  · rintro ⟨_, ⟨S, hS, rfl⟩, h⟩
    exact ⟨S, hS, of_decide_eq_true h⟩
  · rintro ⟨S, hS, h⟩
    exact ⟨_, ⟨S, hS, rfl⟩, decide_eq_true h⟩

/-- The brute-force circuit has `C(n, k) + 1` gates. -/
theorem bruteForceCircuit_size (n k : ℕ) : (bruteForceCircuit n k).size = n.choose k + 1 := by
  simp [bruteForceCircuit, Circuit.size, card_kSets]

/-- The brute-force circuit has at most `n^k + 1` gates. -/
theorem bruteForceCircuit_size_le (n k : ℕ) : (bruteForceCircuit n k).size ≤ n ^ k + 1 := by
  rw [bruteForceCircuit_size]
  exact Nat.add_le_add_right (Nat.choose_le_pow n k) 1

/-- The brute-force circuit has depth at most `2`. -/
theorem bruteForceCircuit_depth_le (n k : ℕ) : (bruteForceCircuit n k).depth ≤ 2 := by
  unfold bruteForceCircuit Circuit.depth
  simp only
  have happ : ∀ (gs₁ gs₂ : List (Gate n)) (acc : List ℕ),
      evalDepths (gs₁ ++ gs₂) acc = evalDepths gs₂ (evalDepths gs₁ acc) := by
    intro gs₁ gs₂
    induction gs₁ with
    | nil => intro acc; rfl
    | cons g gs ih => intro acc; exact ih _
  rw [happ, evalDepths_cliqueGates, List.nil_append]
  simp only [evalDepths]
  apply foldr_max_le
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    omega
  · rw [List.mem_singleton] at hx
    subst hx
    unfold gateDepth
    have hle : ((orOfFirst (n := n) (kSets n k).card).gateLits.map fun l =>
        ((kSets n k).toList.map fun _ => 1).getD l.1 0).foldr max 0 ≤ 1 := by
      apply foldr_max_le
      intro y hy
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hy
      rw [List.getD_eq_getElem?_getD]
      cases h : ((kSets n k).toList.map fun _ => 1)[l.1]? with
      | none => simp
      | some z =>
          have hz : z ∈ ((kSets n k).toList.map fun _ => (1 : ℕ)) := List.mem_of_getElem? h
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz
          simp
    omega

end PNP.RossmanAC0
