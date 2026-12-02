/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.HastadGridTseitinSwitchingCore

/-!
# Edge Restrictions of Tseitin Formulas and Expansion Under Restriction

Random-restriction lower bounds for Tseitin formulas (Håstad's grid argument, and the expander
switching lemma of Pitassi, Rossman, Servedio and Tan, *STOC 2016*,
`doi:10.1145/2897518.2897637`) restrict the *edge* variables of a Tseitin formula.  This module
records what such a restriction does to the formula, independently of how the restriction is
chosen.

Fixing an edge to a constant removes that edge from the graph and moves its value into the charges
of its two endpoints.  So the restricted formula is again a Tseitin formula: the formula of the
subgraph of free edges, with the updated charges.  Every fixed edge enters the charges of exactly
two vertices, so the total charge does not change.  The edge expansion of the free subgraph drops
by at most the number of fixed edges, because a cut loses only the fixed edges that cross it.

## Main definitions

- `EdgeRestriction n`: a partial assignment `Fin n → Option Bool` of the edge variables.
- `completeWith ρ β`: the total assignment that agrees with `ρ` on fixed edges and with `β`
  elsewhere.
- `restrictCharge G χ ρ`: the charge `χ(v) ⊕ (parity of the fixed edges at v set to true)`.
- `restrictGraph G ρ`: the subgraph of free edges, as a `TseitinGraph` on the same vertices.
- `CutExpansion G E`: every balanced vertex set (between one and two thirds of the vertices) has at
  least `E` boundary edges.

## Main results

- `tseitin_restrict_eq`: evaluating `tseitinCNF G χ` on `completeWith ρ β` is the same as
  evaluating the Tseitin formula of `restrictGraph G ρ` with charge `restrictCharge G χ ρ` on the
  free part of `β`; `exists_completion` shows every assignment of the free edges arises this way.
- `totalCharge_restrictCharge`: restrictions preserve the total charge, so a restriction of an
  unsatisfiable Tseitin formula is unsatisfiable (`restricted_tseitin_unsat`).
- `expansion_survives_restriction`: if `G` has cut expansion `E` and `ρ` fixes `t` edges, the free
  subgraph has cut expansion `E - t`.
- `shallow_tree_consistent_with_tseitin`: on a connected graph with odd charge, degree at most `D`
  and cut expansion `E`, every decision tree solving the Tseitin search problem has height at least
  `E - D`; `restricted_shallow_tree_lb` gives `E - t - D` after fixing `t` edges, provided the free
  subgraph stays connected.
-/

namespace PNP.ExpanderRestrictionAndTseitinCore

open PNP.FiniteSearch PNP.PigeonholeTreeResolution PNP.DAGResolutionWidthSize
open PNP.GridTseitinBlockAndKTreeCore PNP.HastadGridTseitinSwitchingCore

/-! ### Section 1: Edge restrictions and completions -/

/-- A restriction of `n` edge variables: `some b` fixes the edge to `b`, `none` leaves it free. -/
abbrev EdgeRestriction (n : Nat) : Type := Fin n → Option Bool

/-- The total assignment that follows `ρ` on fixed edges and `β` on free edges. -/
def completeWith {n : Nat} (ρ : EdgeRestriction n) (β : Assignment n) : Assignment n :=
  fun e => (ρ e).getD (β e)

/-- The value of a fixed edge, with free edges read as `false`. -/
def fixedValue {n : Nat} (ρ : EdgeRestriction n) : Assignment n :=
  fun e => (ρ e).getD false

/-- The values of `β` on free edges, with fixed edges read as `false`. -/
def freeMask {n : Nat} (ρ : EdgeRestriction n) (β : Assignment n) : Assignment n :=
  fun e => (ρ e).isNone && β e

/-- A completed assignment splits as the `xor` of its fixed part and its free part. -/
theorem completeWith_eq_xor {n : Nat} (ρ : EdgeRestriction n) (β : Assignment n) (e : Fin n) :
    completeWith ρ β e = xor (fixedValue ρ e) (freeMask ρ β e) := by
  unfold completeWith fixedValue freeMask
  cases ρ e <;> simp

/-- The free edges of a restriction, in increasing order. -/
def freeEdges {n : Nat} (ρ : EdgeRestriction n) : List (Fin n) :=
  (List.finRange n).filter fun e => (ρ e).isNone

/-- The fixed edges of a restriction, in increasing order. -/
def fixedEdges {n : Nat} (ρ : EdgeRestriction n) : List (Fin n) :=
  (List.finRange n).filter fun e => (ρ e).isSome

/-- The number of edges fixed by a restriction. -/
def numFixed {n : Nat} (ρ : EdgeRestriction n) : Nat := (fixedEdges ρ).length

/-- Free and fixed edges partition all `n` edges. -/
theorem freeEdges_length_add_numFixed {n : Nat} (ρ : EdgeRestriction n) :
    (freeEdges ρ).length + numFixed ρ = n := by
  have h := List.length_eq_length_filter_add (l := List.finRange n) (fun e => (ρ e).isNone)
  rw [List.length_finRange] at h
  have h2 : ((List.finRange n).filter fun e => !(ρ e).isNone) = fixedEdges ρ := by
    unfold fixedEdges
    congr 1
    funext e
    cases ρ e <;> rfl
  rw [h2] at h
  exact h.symm

/-- The free edges are listed without repetition. -/
theorem freeEdges_nodup {n : Nat} (ρ : EdgeRestriction n) : (freeEdges ρ).Nodup :=
  (List.nodup_finRange n).filter _

/-- The `i`-th free edge. -/
def liftFree {n : Nat} (ρ : EdgeRestriction n) (i : Fin (freeEdges ρ).length) : Fin n :=
  (freeEdges ρ).get i

/-- Different indices name different free edges. -/
theorem liftFree_injective {n : Nat} (ρ : EdgeRestriction n) : Function.Injective (liftFree ρ) :=
  List.nodup_iff_injective_get.mp (freeEdges_nodup ρ)

/-- Every free edge is named by some index. -/
theorem exists_liftFree {n : Nat} (ρ : EdgeRestriction n) (e : Fin n) (he : (ρ e).isNone = true) :
    ∃ i, liftFree ρ i = e := by
  have hmem : e ∈ freeEdges ρ := List.mem_filter.mpr ⟨List.mem_finRange e, he⟩
  obtain ⟨i, hi⟩ := List.get_of_mem hmem
  exact ⟨i, hi⟩

/-- The edges named by the indices are free. -/
theorem liftFree_isNone {n : Nat} (ρ : EdgeRestriction n) (i : Fin (freeEdges ρ).length) :
    (ρ (liftFree ρ i)).isNone = true :=
  (List.mem_filter.mp (List.get_mem (freeEdges ρ) i)).2

/-- Filtering the indices by a predicate of the edges they name, then naming them, is the same as
filtering the free edges. -/
theorem map_liftFree_filter {n : Nat} (ρ : EdgeRestriction n) (P : Fin n → Bool) :
    ((List.finRange (freeEdges ρ).length).filter (fun i => P (liftFree ρ i))).map (liftFree ρ) =
      (freeEdges ρ).filter P := by
  have h := List.map_get_finRange (freeEdges ρ)
  conv_rhs => rw [← h]
  rw [List.filter_map]
  rfl

/-- Filtering the free edges by `P` is filtering all edges by freeness and `P`. -/
theorem freeEdges_filter {n : Nat} (ρ : EdgeRestriction n) (P : Fin n → Bool) :
    (freeEdges ρ).filter P = (List.finRange n).filter (fun e => (ρ e).isNone && P e) := by
  unfold freeEdges
  rw [List.filter_filter]
  congr 1
  funext e
  exact Bool.and_comm _ _

/-! ### Section 2: Restricted charges and the restricted graph -/

/-- The charge left at `v` after fixing edges: `χ(v)` plus the parity of fixed `true` edges at
`v`. -/
def restrictCharge (G : TseitinGraph) (χ : Fin G.numV → Bool) (ρ : EdgeRestriction G.numE)
    (v : Fin G.numV) : Bool :=
  xor (χ v) (parityAt G v (fixedValue ρ))

/-- The parity at `v` of a completed assignment is the fixed parity plus the free parity. -/
theorem parityAt_completeWith (G : TseitinGraph) (ρ : EdgeRestriction G.numE)
    (β : Assignment G.numE) (v : Fin G.numV) :
    parityAt G v (completeWith ρ β) =
      xor (parityAt G v (fixedValue ρ)) (parityAt G v (freeMask ρ β)) := by
  unfold parityAt
  rw [← xorList_xor_eq]
  exact xorList_congr _ _ _ (fun e _ => completeWith_eq_xor ρ β e)

/-- **Tseitin constraints under a restriction.**  A completion of `ρ` satisfies the Tseitin formula
exactly when, at every vertex, the free edges have the restricted charge as their parity. -/
theorem tseitin_restrict_iff (G : TseitinGraph) (χ : Fin G.numV → Bool)
    (ρ : EdgeRestriction G.numE) (β : Assignment G.numE) :
    (tseitinCNF G χ).eval (completeWith ρ β) = true ↔
      ∀ v, parityAt G v (freeMask ρ β) = restrictCharge G χ ρ v := by
  rw [tseitinCNF_eval_iff]
  refine forall_congr' fun v => ?_
  rw [parityAt_completeWith, restrictCharge]
  cases parityAt G v (fixedValue ρ) <;> cases parityAt G v (freeMask ρ β) <;> cases χ v <;> simp

/-- **Restrictions preserve the total charge.**  Every fixed edge is counted at both of its
endpoints, so the fixed parities sum to `false`. -/
theorem totalCharge_restrictCharge (G : TseitinGraph) (χ : Fin G.numV → Bool)
    (ρ : EdgeRestriction G.numE) : totalCharge G (restrictCharge G χ ρ) = totalCharge G χ := by
  unfold totalCharge restrictCharge
  rw [xorList_xor_eq χ (fun v => parityAt G v (fixedValue ρ)), xor_parityAt_all_false,
    Bool.xor_false]

/-- The subgraph of free edges, on the same vertex set. -/
abbrev restrictGraph (G : TseitinGraph) (ρ : EdgeRestriction G.numE) : TseitinGraph where
  numV := G.numV
  numE := (freeEdges ρ).length
  endpoints i := G.endpoints (liftFree ρ i)
  no_self_loop i := G.no_self_loop (liftFree ρ i)

/-- The edges of the restricted graph at `v` are the free edges of `G` at `v`. -/
theorem map_liftFree_incEdges (G : TseitinGraph) (ρ : EdgeRestriction G.numE) (v : Fin G.numV) :
    (incEdges (restrictGraph G ρ) v).map (liftFree ρ) = (incEdges G v).filter fun e =>
      (ρ e).isNone := by
  have h := map_liftFree_filter ρ
    (fun e => decide ((G.endpoints e).1 = v || (G.endpoints e).2 = v))
  unfold incEdges
  rw [List.filter_filter]
  exact h.trans (freeEdges_filter ρ _)

/-- The restricted graph has degree at most that of `G`. -/
theorem restrictGraph_degree_le (G : TseitinGraph) (ρ : EdgeRestriction G.numE) (D : Nat)
    (hdeg : ∀ v, (incEdges G v).length ≤ D) (v : Fin G.numV) :
    (incEdges (restrictGraph G ρ) v).length ≤ D := by
  have h := congrArg List.length (map_liftFree_incEdges G ρ v)
  rw [List.length_map] at h
  rw [h]
  exact (List.length_filter_le _ _).trans (hdeg v)

/-- The parity at `v` in the restricted graph is the free parity at `v` in `G`. -/
theorem parityAt_restrictGraph (G : TseitinGraph) (ρ : EdgeRestriction G.numE)
    (β : Assignment G.numE) (v : Fin G.numV) :
    parityAt (restrictGraph G ρ) v (fun i => β (liftFree ρ i)) = parityAt G v (freeMask ρ β) := by
  unfold parityAt
  have h1 : xorList (fun i => β (liftFree ρ i)) (incEdges (restrictGraph G ρ) v) =
      xorList β ((incEdges (restrictGraph G ρ) v).map (liftFree ρ)) :=
    (xorList_map β (liftFree ρ) _).symm
  rw [h1, map_liftFree_incEdges, xorList_filter_eq]
  exact xorList_congr _ _ _ (fun e _ => by unfold freeMask; cases (ρ e).isNone <;> rfl)

/-- **Restriction of a Tseitin formula (`tseitin_restrict_eq`).**  On every completion of `ρ`, the
Tseitin formula of `G` with charge `χ` takes the value of the Tseitin formula of the free subgraph
with the restricted charge on the free values. -/
theorem tseitin_restrict_eq (G : TseitinGraph) (χ : Fin G.numV → Bool)
    (ρ : EdgeRestriction G.numE) (β : Assignment G.numE) :
    (tseitinCNF G χ).eval (completeWith ρ β) =
      (tseitinCNF (restrictGraph G ρ) (restrictCharge G χ ρ)).eval
        (fun i => β (liftFree ρ i)) := by
  apply Bool.eq_iff_iff.mpr
  rw [tseitin_restrict_iff, tseitinCNF_eval_iff]
  refine forall_congr' fun v => ?_
  rw [parityAt_restrictGraph]

/-- Every assignment of the free edges is the free part of some assignment of all edges. -/
theorem exists_completion {n : Nat} (ρ : EdgeRestriction n) (β' : Fin (freeEdges ρ).length → Bool) :
    ∃ β : Assignment n, (fun i => β (liftFree ρ i)) = β' := by
  refine ⟨Function.extend (liftFree ρ) β' (fun _ => false), ?_⟩
  funext i
  exact (liftFree_injective ρ).extend_apply β' _ i

/-- The restricted graph with the restricted charge has the total charge of `G`. -/
theorem totalCharge_restrictGraph (G : TseitinGraph) (χ : Fin G.numV → Bool)
    (ρ : EdgeRestriction G.numE) :
    totalCharge (restrictGraph G ρ) (restrictCharge G χ ρ) = totalCharge G χ :=
  totalCharge_restrictCharge G χ ρ

/-- **Restrictions keep odd Tseitin formulas unsatisfiable.**  If the total charge of `χ` is odd,
the restricted formula (on the free subgraph, with the restricted charge) is unsatisfiable. -/
theorem restricted_tseitin_unsat (G : TseitinGraph) (χ : Fin G.numV → Bool)
    (hodd : totalCharge G χ = true) (ρ : EdgeRestriction G.numE) :
    (tseitinCNF (restrictGraph G ρ) (restrictCharge G χ ρ)).Unsatisfiable :=
  tseitinCNF_unsat _ _ ((totalCharge_restrictGraph G χ ρ).trans hodd)

/-! ### Section 3: Cut expansion survives sparse restrictions -/

/-- **Cut expansion.**  Every duplicate-free vertex set with more than a third and at most two
thirds of the vertices has at least `E` boundary edges.  This is the expansion hypothesis used by
the width and tree-like resolution lower bounds for Tseitin formulas. -/
def CutExpansion (G : TseitinGraph) (E : Nat) : Prop :=
  ∀ S : List (Fin G.numV), S.Nodup → G.numV / 3 < S.length → S.length ≤ 2 * G.numV / 3 →
    E ≤ (cutEdges G S).length

/-- The boundary of `S` in the restricted graph consists of the free boundary edges of `S` in
`G`. -/
theorem cutEdges_restrictGraph_length (G : TseitinGraph) (ρ : EdgeRestriction G.numE)
    (S : List (Fin G.numV)) :
    (cutEdges (restrictGraph G ρ) S).length =
      ((cutEdges G S).filter fun e => (ρ e).isNone).length := by
  have h := map_liftFree_filter ρ
    (fun e => xor (memBool (G.endpoints e).1 S) (memBool (G.endpoints e).2 S))
  have h2 := congrArg List.length h
  rw [List.length_map] at h2
  unfold cutEdges
  refine h2.trans ?_
  rw [freeEdges_filter, List.filter_filter]

/-- A boundary loses at most the fixed edges. -/
theorem cutEdges_length_le_restrict (G : TseitinGraph) (ρ : EdgeRestriction G.numE)
    (S : List (Fin G.numV)) :
    (cutEdges G S).length ≤ (cutEdges (restrictGraph G ρ) S).length + numFixed ρ := by
  rw [cutEdges_restrictGraph_length]
  have hsplit := List.length_eq_length_filter_add (l := cutEdges G S) (fun e => (ρ e).isNone)
  have hsub : ((cutEdges G S).filter fun e => !(ρ e).isNone).Sublist (fixedEdges ρ) := by
    unfold cutEdges fixedEdges
    rw [List.filter_filter]
    have hfun : (fun e : Fin G.numE => (!(ρ e).isNone) &&
        xor (memBool (G.endpoints e).1 S) (memBool (G.endpoints e).2 S)) =
        (fun e => (ρ e).isSome && xor (memBool (G.endpoints e).1 S)
          (memBool (G.endpoints e).2 S)) := by
      funext e
      cases ρ e <;> rfl
    rw [hfun, ← List.filter_filter]
    exact (List.filter_sublist (l := List.finRange G.numE)).filter _
  have := hsub.length_le
  unfold numFixed
  omega

/-- **Expansion survives restriction (`expansion_survives_restriction`).**  If `G` has cut
expansion `E` and `ρ` fixes `numFixed ρ` edges, the free subgraph has cut expansion
`E - numFixed ρ`. -/
theorem expansion_survives_restriction (G : TseitinGraph) (E : Nat) (hexp : CutExpansion G E)
    (ρ : EdgeRestriction G.numE) : CutExpansion (restrictGraph G ρ) (E - numFixed ρ) := by
  intro S hnd hlo hhi
  have h1 := hexp S hnd hlo hhi
  have h2 := cutEdges_length_le_restrict G ρ S
  omega

/-- Adding edges can only increase cut expansion: if every boundary of `H` injects into the
boundary of `G` with the same vertex set, the expansion of `H` transfers to `G`. -/
theorem cutExpansion_mono (G H : TseitinGraph) (hV : H.numV = G.numV) (E : Nat)
    (hexp : CutExpansion H E)
    (hcut : ∀ S : List (Fin G.numV), (cutEdges H (S.map (Fin.cast hV.symm))).length ≤
      (cutEdges G S).length) :
    CutExpansion G E := by
  intro S hnd hlo hhi
  have hnd' : (S.map (Fin.cast hV.symm)).Nodup :=
    hnd.map (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))
  have h := hexp (S.map (Fin.cast hV.symm)) hnd' (by rw [List.length_map, hV]; exact hlo)
    (by rw [List.length_map, hV]; exact hhi)
  exact h.trans (hcut S)

/-! ### Section 4: Shallow decision trees cannot solve Tseitin search on expanders -/

/-- **Shallow decision trees on expanders (`shallow_tree_consistent_with_tseitin`).**  On a
connected graph with at least three vertices, odd total charge, degree at most `D` and cut
expansion `E`, every decision tree that solves the Tseitin search problem (on every assignment it
reaches a leaf naming a violated clause) has height at least `E - D`.  Equivalently, along every
branch of height below `E - D` the answers stay consistent with every constraint named so far. -/
theorem shallow_tree_consistent_with_tseitin (G : TseitinGraph) (χ : Fin G.numV → Bool)
    (hconn : IsConnected G) (hodd : totalCharge G χ = true) (hV : 3 ≤ G.numV) (D E : Nat)
    (hdeg : ∀ v, (incEdges G v).length ≤ D) (hexp : CutExpansion G E)
    (T : DPLLRefutation (tseitinCNF G χ)) : E - D ≤ dpllHeight T.tree := by
  have h1 := (tseitin_tree_resolution_exp_lower_bound G χ hconn hodd hV D E hdeg hexp
    T.toTreeRes).1
  have h2 : T.toTreeRes.tree.leaves ≤ T.tree.leaves := dpllToTreeRes_leaves_le _ _
  have h3 := dpll_leaves_le_pow_height T.tree
  exact (Nat.pow_le_pow_iff_right (by omega)).mp (h1.trans (h2.trans h3))

/-- **Shallow decision trees after a restriction.**  If `ρ` fixes `numFixed ρ` edges and the free
subgraph stays connected, every decision tree solving the restricted Tseitin search problem has
height at least `E - numFixed ρ - D`. -/
theorem restricted_shallow_tree_lb (G : TseitinGraph) (χ : Fin G.numV → Bool)
    (hodd : totalCharge G χ = true) (hV : 3 ≤ G.numV) (D E : Nat)
    (hdeg : ∀ v, (incEdges G v).length ≤ D) (hexp : CutExpansion G E)
    (ρ : EdgeRestriction G.numE) (hconn : IsConnected (restrictGraph G ρ))
    (T : DPLLRefutation (tseitinCNF (restrictGraph G ρ) (restrictCharge G χ ρ))) :
    E - numFixed ρ - D ≤ dpllHeight T.tree :=
  shallow_tree_consistent_with_tseitin (restrictGraph G ρ) (restrictCharge G χ ρ) hconn
    ((totalCharge_restrictGraph G χ ρ).trans hodd) hV D (E - numFixed ρ)
    (restrictGraph_degree_le G ρ D hdeg) (expansion_survives_restriction G E hexp ρ) T

end PNP.ExpanderRestrictionAndTseitinCore
