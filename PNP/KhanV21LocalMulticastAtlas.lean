/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KhanV21SufficiencyAndAlgTheorem

/-!
# Khan–Vaidya (DISC 2021) Byzantine Consensus with Local Multicast Channels: Atlas

Top-level entry point for the formalization of Muhammad Samir Khan and Nitin H. Vaidya,
*"Byzantine Consensus with Local Multicast Channels"*, DISC 2021, LIPIcs **209**, Art. 26
(`doi:10.4230/LIPIcs.DISC.2021.26`); full version *"Byzantine Consensus in Directed Hypergraphs"*
(`arXiv:2109.01205v1`). A network is a directed hypergraph `DHyp V E`: channel `e` has one
sender `head e` and a set of receivers `tail e`, and a message on `e` reaches all receivers
identically.

1. **Graph theory (`KhanV21HypergraphModelCore`)**: Menger's theorem (vertex form) proved from
   scratch, condition LCR-hyper and condition AB-hyper and their equivalence (Theorem 7.3), and
   Lemmas 7.4–7.6 on the source component of `G - F`.
2. **Model and necessity (`KhanV21CoveringNecessityTheorem`)**: synchronous protocols with one
   message per channel per round, Byzantine consensus, and necessity of condition LCR-hyper via
   a 3-copy covering execution; the reductions to point-to-point channels (Theorems A.2, 4.1),
   local broadcast (Theorems B.2, 4.2) and undirected hypergraphs (Lemmas C.1–C.4, Theorem 4.3),
   and the counterexample to Lemma 3 of Ravikant et al. (Appendix F).
3. **Sufficiency (`KhanV21SufficiencyAndAlgTheorem`)**: Algorithm 1 as a protocol, Lemmas 7.7
   and 7.8, Theorem 7.9 and the main Theorem 3.1.

Each declaration below restates a result of the three modules under one namespace.
-/

set_option autoImplicit false

namespace PNP.KhanV21LocalMulticastAtlas

open PNP.KhanV21HypergraphModelCore PNP.KhanV21CoveringNecessityTheorem
  PNP.KhanV21SufficiencyAndAlgTheorem

section Main

variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- **Theorem 3.1 (main theorem).** Byzantine consensus tolerating at most `f` faulty nodes is
achievable on the directed hypergraph `G` if and only if `G` satisfies condition LCR-hyper. -/
theorem theorem3_1 (G : DHyp V E) (f : ℕ) : ConsensusSolvable G f ↔ G.LCRHyper f :=
  consensusSolvable_iff_lcrHyper G f

omit [DecidableEq E] in
/-- **Necessity (Section 6).** If some protocol solves consensus, condition LCR-hyper holds. -/
theorem necessity (G : DHyp V E) (f : ℕ) (h : ConsensusSolvable G f) : G.LCRHyper f :=
  lcrHyper_of_solvable G f h

/-- **Theorem 7.9 (sufficiency).** Under condition LCR-hyper, the explicit protocol `algo G f`
(Algorithm 1 with Step (d) restricted to `G'_v[S ∪ Φ']` and to nodes of `S`) solves consensus. -/
theorem theorem7_9 (G : DHyp V E) (f : ℕ) (h : G.LCRHyper f) : (algo G f).SolvesConsensus G f :=
  algo_solves G f h

omit [DecidableEq E] in
/-- **Theorem 7.3.** Condition LCR-hyper is equivalent to condition AB-hyper. -/
theorem theorem7_3 (G : DHyp V E) (f : ℕ) : G.LCRHyper f ↔ G.ABHyper f :=
  G.lcrHyper_iff_abHyper f

omit [DecidableEq E] in
/-- **Lemmas 7.4 and 7.6.** Under condition LCR-hyper with parameter `F`, `|F| ≤ f`, the source
component of `G - F` is strongly connected and propagates to the rest of `G - F`. -/
theorem lemma7_4_and_7_6 (G : DHyp V E) (f : ℕ) (F : Finset V) (hF : F.card ≤ f)
    (h : G.LCRWith f F) :
    (∀ u ∈ G.source F, ∀ w ∈ G.source F, G.Reach F u w) ∧
      Propagates G.Adj f (Finset.univ \ F) (G.source F)
        ((Finset.univ \ G.source F) \ F) :=
  ⟨fun _ hu _ hw => G.source_reach f F hF (G.dlcr_of_lcrWith f F h) hu hw,
    G.source_propagates f F hF (G.dlcr_of_lcrWith f F h)⟩

/-- **Phase count.** Algorithm 1 has one phase per set of at most `f` nodes. The paper says there
are `2^f` phases; already for `n = 4` and `f = 1` there are `5`. -/
theorem phase_count (f : ℕ) :
    (phases V f).length = ((Finset.univ : Finset (Finset V)).filter (fun F => F.card ≤ f)).card :=
  Finset.length_toList _

/-- **Phase count, concrete instance.** Four nodes and `f = 1` give `5 ≠ 2^1` phases. -/
theorem phase_count_four : (phases (Fin 4) 1).length = 5 := by
  rw [phase_count]
  decide

end Main

section Graph

/-- **Menger's theorem (vertex form, set-to-set).** Every finite digraph has an `A`–`B`
separator no larger than some family of node-disjoint `A`–`B` paths. -/
theorem menger_vertex {W : Type} [DecidableEq W] (D : Finset (W × W)) (A B : Finset W) :
    ∃ S P, Separates D A B S ∧ IsLinkage D A B P ∧ S.card ≤ P.card :=
  menger D A B

end Graph

section Reductions

variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

omit [DecidableEq E] in
/-- **Theorem A.2.** If every channel has exactly one receiver (directed point-to-point links),
condition LCR-hyper is the Tseng–Vaidya condition on the underlying digraph. -/
theorem theoremA_2 (G : DHyp V E) (f : ℕ) (h1 : ∀ e, (G.tail e).card = 1) :
    G.LCRHyper f ↔ P2PCond G.Adj f :=
  lcrHyper_iff_p2p G f h1

omit [DecidableEq E] in
/-- **Theorem B.2.** If every node sends on exactly one channel (directed local broadcast),
condition LCR-hyper is the local broadcast condition on the underlying digraph. -/
theorem theoremB_2 (G : DHyp V E) (f : ℕ) (h1 : ∀ u, ∃! e, G.head e = u) :
    G.LCRHyper f ↔ LocalCond G.Adj f :=
  lcrHyper_iff_localCond G f h1

/-- **Theorem 4.1 (undirected point-to-point).** On a bidirectional hypergraph with one receiver
per channel, consensus is achievable iff `n ≥ 3f + 1` and removing any `2f` nodes leaves the
rest connected. The guard `f < n ∨ 2 ≤ n` is needed: the published statement fails for
`n = 0`, and for `n = 1` with `f ≥ 1`. -/
theorem theorem4_1 (G : DHyp V E) (f : ℕ) (h1 : ∀ e, (G.tail e).card = 1)
    (hs : ∀ u v, G.Adj u v ↔ G.Adj v u) (hV : f < Fintype.card V ∨ 2 ≤ Fintype.card V) :
    ConsensusSolvable G f ↔ 3 * f + 1 ≤ Fintype.card V ∧ ConnAvoid G.Adj (2 * f) :=
  (theorem3_1 G f).trans (lcrHyper_iff_connAvoid_p2p G f h1 hs hV)

/-- **Theorem 4.2 (undirected local broadcast).** On a bidirectional hypergraph in which every
node sends on exactly one channel, consensus is achievable iff every node has degree at least
`2f` and removing any `⌊3f/2⌋` nodes leaves the rest connected. The guard `n = 1 → f = 0` is
needed: the published statement fails for `n = 1` with `f ≥ 1`. -/
theorem theorem4_2 (G : DHyp V E) (f : ℕ) (h1 : ∀ u, ∃! e, G.head e = u)
    (hs : ∀ u v, G.Adj u v ↔ G.Adj v u) (hV : Fintype.card V = 1 → f = 0) :
    ConsensusSolvable G f ↔
      (∀ v, 2 * f ≤ nbrDegree G.Adj v) ∧ ConnAvoid G.Adj (3 * f / 2) :=
  (theorem3_1 G f).trans (lcrHyper_iff_degree_connAvoid G f h1 hs hV)

/-- **Theorem 4.3 (undirected hypergraphs, fixed version of Ravikant et al.'s Theorem 1).** With
at least two nodes, consensus on the undirected hypergraph `H` is achievable iff `n ≥ 2f + 1`,
removing any `2f` nodes leaves the rest connected, and the 3-way hyperedge condition holds. -/
theorem theorem4_3 (H : Finset (Finset V)) (f : ℕ) (hn : 2 ≤ Fintype.card V) :
    ConsensusSolvable (undirHyp H) f ↔
      2 * f + 1 ≤ Fintype.card V ∧ ConnAvoidH H f ∧ ThreeWayH H f :=
  (theorem3_1 (undirHyp H) f).trans (uh_lcrHyper_iff H f hn)

/-- **Lemma C.1 needs the guard `2 ≤ n`.** With one node and `f = 1`, condition LCR-hyper holds
vacuously, but `n ≥ 2f + 1` fails. -/
theorem lemmaC_1_guard_needed :
    (undirHyp (∅ : Finset (Finset (Fin 1)))).LCRHyper 1 ∧ ¬ 2 * 1 + 1 ≤ Fintype.card (Fin 1) :=
  uh_card_guard_needed

/-- **Appendix F.** Lemma 3 of Ravikant et al. is false: the hypergraph on `Fin 8` with all pairs
and all triples inside `{0, …, 6}` is a `(2, 3)`-hypergraph with `2f < n ≤ 3f` for `f = 3` that
satisfies the 3-way condition but is not `(3, f)`-hyper-`(3f - n + 1)`-connected. -/
theorem appendixF : ¬ RavikantLemma3Claim (Fin 8) 3 :=
  rv_lemma3_false

end Reductions

end PNP.KhanV21LocalMulticastAtlas
