/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KS25CircuitDagBridgeCore
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup

/-!
# KS '25 Appendix A Empty-Edge Trimming, `Theorem 3.5`, and `Theorem 3.4(2)`

This module formalizes Appendix A (`Lemmas A.1–A.5`, `Theorem A.6`) and Section 3.4 (`Theorem 3.5`
and `Theorem 3.4(2)`) of Yael Tauman Kalai and Raghuvansh R. Saxena, *Polynomial Size, Short-Circuit
Resilient Circuits for `NC`* (*ITCS 2025*, LIPIcs Vol. 325, Art. 90,
`https://doi.org/10.4230/LIPIcs.ITCS.2025.90`; *ECCC* `TR25-013`,
`https://eccc.weizmann.ac.il/report/2025/013/`).

## Main Contents

1. **Self-Contained `Appendix A` Empty-Edge Trimming (`Lemmas A.1–A.5`, `Theorem A.6`):**
   - Formalizes DAG reachability `DagProtocol.Reaches`, strict-DAG path acyclicity (`isChain_nodup`),
     and path extension to `V_O` (`extend_chain_to_rootToOutPath`).
   - Proves `Lemma A.1` (`ks25_lemma_a_1_alice`, `ks25_lemma_a_1_bob`), `Definition A.2`
     (`DagProtocol.IsEmptyEdge`), `removeEmptyEdge` (`Π_{-e}`, `Equation (33)`), `curbA` and
     `curbB` (`Definition A.3`), `Lemma A.4` (`ks25_lemma_a_4_alice`, `ks25_lemma_a_4_bob`),
     `Lemma A.5` (`ks25_lemma_a_5`), **`Theorem A.6` (`ks25_theorem_a_6`)**, and finite induction
     on `|E|` eliminating all empty edges (`ks25_trim_all_empty_edges`).
2. **Pascal-Grid Constant-Function Gadget, `Theorem 3.5`, & `Theorem 3.4(2)` (`Section 3.4`):**
   - Constructs the constant-free fan-in-2 Pascal-grid De Morgan circuit `pascalConstantCircuit`
     of size `(Θ + 1)^2 + 2` and depth `≤ 2 * Θ + 2` computing constant `b ∈ {0, 1}` on `n ≥ 1`
     inputs despite `E_Θ`.
   - Proves **`Theorem 3.5`** (`ks25_theorem_3_5_nonconstant` and unconditional `ks25_theorem_3_5`)
     compiling any `Ξ_Θ(Π)`-resilient `DagProtocol` for `KWGame f` into an `E_Θ(C)`-resilient
     `KSCircuit`, and deduces **`Theorem 3.4(2)`** (`ks25_theorem_3_4_part2`) at `Θ = 0`.

## References

- Yael Tauman Kalai and Raghuvansh R. Saxena (2025), *Polynomial Size, Short-Circuit Resilient
  Circuits for `NC`*, *ITCS 2025*, LIPIcs Vol. 325, Art. 90, pp. 90:1–90:18
  (`https://doi.org/10.4230/LIPIcs.ITCS.2025.90`; *ECCC* `TR25-013`).
- Klim Efremenko, Bernhard Haeupler, Yael Tauman Kalai, Pritish Kamath, Gillat Kol, Nicolas Resch,
  and Raghuvansh R. Saxena (2022), *Circuits resilient to short-circuit errors*, *STOC 2022*,
  pp. 412–425.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.KS25DagTrimmingCore

open Classical
open PNP.NearMaxCircuitAndLinearBounds
open PNP.KS25CircuitDagBridgeCore

/-! ## Section 1: Appendix A — Empty-Edge Trimming under `Ξ_Θ(Π)` (`Lemmas A.1–A.5`, `Theorem A.6`) -/

/-- Concatenating two directed chains `p₁` and `v :: rest` along an edge `(p₁.getLast, v)` in a
`DagProtocol` yields a directed chain. -/
theorem _root_.PNP.KS25CircuitDagBridgeCore.DagProtocol.isChain_append_cons
    {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) :
    ∀ (p₁ : List V) (hne : p₁ ≠ []) (v : V) (rest : List V),
      P.IsChain p₁ → (p₁.getLast hne, v) ∈ P.edges → P.IsChain (v :: rest) →
      P.IsChain (p₁ ++ v :: rest)
  | [], hne, _, _, _, _, _ => absurd rfl hne
  | [_], _, _, _, _, huv, hv => ⟨huv, hv⟩
  | _ :: w :: tl, _, v, rest, ⟨huw, htl⟩, hlast, hv =>
      ⟨huw, P.isChain_append_cons (w :: tl) (List.cons_ne_nil _ _) v rest htl hlast hv⟩

/-- Directed reachability in `P`: there exists a directed chain starting at `u` and ending at `v`. -/
def _root_.PNP.KS25CircuitDagBridgeCore.DagProtocol.Reaches {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (u v : V) : Prop :=
  ∃ (p : List V) (hne : p ≠ []), P.IsChain p ∧ p.head hne = u ∧ p.getLast hne = v

/-- Reflexivity of `DagProtocol.Reaches`. -/
theorem _root_.PNP.KS25CircuitDagBridgeCore.DagProtocol.reaches_refl {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (v : V) : P.Reaches v v :=
  ⟨[v], List.cons_ne_nil _ _, trivial, rfl, rfl⟩

/-- Along any directed chain `p` in `P`, every vertex `z ∈ p` has `P.rank (p.head) ≤ P.rank z`
and every tail vertex `z ∈ p.tail` has `P.rank (p.head) < P.rank z`. -/
theorem _root_.PNP.KS25CircuitDagBridgeCore.DagProtocol.chain_head_rank_lt_tail
    {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) :
    ∀ (p : List V) (hne : p ≠ []), P.IsChain p →
      (∀ z ∈ p, P.rank (p.head hne) ≤ P.rank z) ∧
      (∀ z ∈ p.tail, P.rank (p.head hne) < P.rank z)
  | [], hne, _ => absurd rfl hne
  | [u], _, _ => by simp
  | u :: v :: rest, _, ⟨huv, hrest⟩ => by
      have ⟨ih_le, _⟩ := P.chain_head_rank_lt_tail (v :: rest) (List.cons_ne_nil _ _) hrest
      have hlt : P.rank u < P.rank v := P.strict_dag huv
      constructor
      · intro z hz
        simp only [List.head_cons]
        rcases List.mem_cons.mp hz with rfl | hzv
        · exact Nat.le_refl _
        · exact Nat.le_of_lt (Nat.lt_of_lt_of_le hlt (ih_le z hzv))
      · intro z hz
        simp only [List.head_cons, List.tail_cons] at hz ⊢
        exact Nat.lt_of_lt_of_le hlt (ih_le z hz)

/-- If `u` reaches `v` in `P`, then `P.rank u ≤ P.rank v`. -/
theorem _root_.PNP.KS25CircuitDagBridgeCore.DagProtocol.reaches_rank_le {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {u v : V} (h : P.Reaches u v) :
    P.rank u ≤ P.rank v := by
  rcases h with ⟨p, hne, hch, rfl, rfl⟩
  exact (P.chain_head_rank_lt_tail p hne hch).1 _ (List.getLast_mem hne)

/-- Every directed chain in a strict-DAG `DagProtocol` is duplicate-free (`List.Nodup`). -/
theorem _root_.PNP.KS25CircuitDagBridgeCore.DagProtocol.isChain_nodup {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) :
    ∀ (p : List V), P.IsChain p → p.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | u :: v :: rest, ⟨huv, hrest⟩ => by
      rw [List.nodup_cons]
      refine ⟨fun hmem => ?_, P.isChain_nodup (v :: rest) hrest⟩
      have ⟨ih_le, _⟩ := P.chain_head_rank_lt_tail (v :: rest) (List.cons_ne_nil _ _) hrest
      have h1 : P.rank v ≤ P.rank u := ih_le u hmem
      have h2 : P.rank u < P.rank v := P.strict_dag huv
      omega

/-- Every vertex `v` in `P` admits a directed chain starting at `v` and ending in `V_O`. -/
theorem _root_.PNP.KS25CircuitDagBridgeCore.DagProtocol.exists_chain_to_out
    {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (v : V) :
    ∃ (q : List V) (hne : q ≠ []),
      P.IsChain q ∧ q.head hne = v ∧ (P.kind (q.getLast hne)).isOut = true := by
  by_cases hout : (P.kind v).isOut = true
  · exact ⟨[v], List.cons_ne_nil _ _, trivial, rfl, hout⟩
  · have hno : (P.kind v).isOut = false := Bool.eq_false_iff.mpr hout
    obtain ⟨w, hvw⟩ := P.nonOut_has_out v hno
    have _ : P.maxRank - P.rank w < P.maxRank - P.rank v := P.maxRank_sub_lt hvw
    obtain ⟨q, hq_ne, hq_ch, hq_head, hq_out⟩ := P.exists_chain_to_out w
    refine ⟨v :: q, List.cons_ne_nil _ _, ?_, rfl, ?_⟩
    · cases q with
      | nil => exact absurd rfl hq_ne
      | cons z tl =>
          simp only [List.head_cons] at hq_head
          subst hq_head
          exact ⟨hvw, hq_ch⟩
    · rw [List.getLast_cons hq_ne]
      exact hq_out
termination_by P.maxRank - P.rank v

/-- Any directed chain `W` in `P` starting from `P.rt` can be extended to a full `IsRootToOutPath`
`W ++ tail` containing `W` as a prefix. -/
theorem _root_.PNP.KS25CircuitDagBridgeCore.DagProtocol.extend_chain_to_rootToOutPath
    {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {W : List V} (hne : W ≠ []) (hch : P.IsChain W)
    (hrt : W.head hne = P.rt) :
    ∃ tail : List V, P.IsRootToOutPath (W ++ tail) := by
  let w := W.getLast hne
  obtain ⟨q, hq_ne, hq_ch, hq_head, hq_out⟩ := P.exists_chain_to_out w
  cases q with
  | nil => exact absurd rfl hq_ne
  | cons z tl =>
      simp only [List.head_cons] at hq_head
      subst hq_head
      cases tl with
      | nil =>
          refine ⟨[], ?_⟩
          simp only [List.append_nil]
          exact ⟨hne, hch, hrt, hq_out⟩
      | cons next rest =>
          have ⟨hwn, hrest_ch⟩ := hq_ch
          have hne_app : W ++ next :: rest ≠ [] :=
            List.append_ne_nil_of_left_ne_nil hne _
          refine ⟨next :: rest, hne_app, ?_, ?_, ?_⟩
          · exact P.isChain_append_cons W hne next rest hch hwn hrest_ch
          · rw [List.head_append_of_ne_nil hne]
            exact hrt
          · have hlast_eq : (W ++ next :: rest).getLast hne_app =
                (W.getLast hne :: next :: rest).getLast (List.cons_ne_nil _ _) := by
              rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil next rest),
                List.getLast_cons (List.cons_ne_nil next rest)]
            rw [hlast_eq]
            exact hq_out

/-- Downward-closed rank-prefix invariance for `P.withError ΞA ΞB`: if `ξA` and `ξA'` agree on all
Alice vertices `z` with `P.rank z < P.rank u`, then `((x, ξA), (y, ξB)) ∈ R_{Ξ, u}` iff
`((x, ξA'), (y, ξB)) ∈ R_{Ξ, u}`. -/
theorem ks25_lemma_a_1_rank_alice {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V)
    {ΞA : Set (DagErrorA P)} {ΞB : Set (DagErrorB P)}
    (u : V) (x : X) (ξA ξA' : ΞA)
    (hagree : ∀ z : V, P.kind z = .alice → P.rank z < P.rank u → ξA.1.err z = ξA'.1.err z) :
    ∀ (y : Y) (ξB : ΞB),
      ((x, ξA), (y, ξB)) ∈ (P.withError ΞA ΞB).rect u ↔
        ((x, ξA'), (y, ξB)) ∈ (P.withError ΞA ΞB).rect u := by
  let PΞ := P.withError ΞA ΞB
  have haux : ∀ (ξ₁ ξ₂ : ΞA),
      (∀ z : V, P.kind z = .alice → P.rank z < P.rank u → ξ₁.1.err z = ξ₂.1.err z) →
      ∀ (y : Y) (ξB : ΞB),
        ((x, ξ₁), (y, ξB)) ∈ PΞ.rect u → ((x, ξ₂), (y, ξB)) ∈ PΞ.rect u := by
    intro ξ₁ ξ₂ hag y ξB hmem
    by_cases hrt : u = P.rt
    · subst hrt
      show ((x, ξ₂), (y, ξB)) ∈ PΞ.rect PΞ.rt
      simp
    · have hrt' : u ≠ PΞ.rt := hrt
      have hproj := (PΞ.mem_rect_iff_proj u (x, ξ₁) (y, ξB)).mp hmem
      obtain ⟨z, y₁, hzu, hmem_z, hmsg_z⟩ := PΞ.observation_3_2_alice hrt' hproj.1
      have hrz : P.rank z < P.rank u := P.strict_dag hzu
      have hag_z : ∀ z' : V, P.kind z' = .alice → P.rank z' < P.rank z →
          ξ₁.1.err z' = ξ₂.1.err z' :=
        fun z' hk hr' => hag z' hk (Nat.lt_trans hr' hrz)
      have hmem_z' : ((x, ξ₂), y₁) ∈ PΞ.rect z :=
        (ks25_lemma_a_1_rank_alice P z x ξ₁ ξ₂ hag_z y₁.1 y₁.2).mp hmem_z
      have hmsg_z' : PΞ.msg z (x, ξ₂) y₁ = u := by
        unfold DagProtocol.msg at hmsg_z ⊢
        change (match P.kind z with
          | .alice => (P.withError ΞA ΞB).msgA z (x, ξ₂)
          | .bob => (P.withError ΞA ΞB).msgB z y₁
          | .out _ => z) = u
        rcases hkz : P.kind z with _ | _ | o
        · have heq_err := hag z hkz hrz
          simpa [PΞ, DagProtocol.withError, hkz, heq_err] using hmsg_z
        · simpa [PΞ, DagProtocol.withError, hkz] using hmsg_z
        · exact absurd hzu (P.out_no_out hkz)
      have hstep := PΞ.step_mem_rect hzu hmem_z' hmsg_z'
      exact (PΞ.mem_rect_iff_proj u (x, ξ₂) (y, ξB)).mpr ⟨⟨y₁, hstep⟩, hproj.2⟩
  intro y ξB
  exact ⟨haux ξA ξA' hagree y ξB, haux ξA' ξA (fun z hk hr => (hagree z hk hr).symm) y ξB⟩
termination_by P.rank u

/-- Downward-closed rank-prefix invariance for `P.withError ΞA ΞB` on Bob's side. -/
theorem ks25_lemma_a_1_rank_bob {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V)
    {ΞA : Set (DagErrorA P)} {ΞB : Set (DagErrorB P)}
    (u : V) (y : Y) (ξB ξB' : ΞB)
    (hagree : ∀ z : V, P.kind z = .bob → P.rank z < P.rank u → ξB.1.err z = ξB'.1.err z) :
    ∀ (x : X) (ξA : ΞA),
      ((x, ξA), (y, ξB)) ∈ (P.withError ΞA ΞB).rect u ↔
        ((x, ξA), (y, ξB')) ∈ (P.withError ΞA ΞB).rect u := by
  let PΞ := P.withError ΞA ΞB
  have haux : ∀ (ξ₁ ξ₂ : ΞB),
      (∀ z : V, P.kind z = .bob → P.rank z < P.rank u → ξ₁.1.err z = ξ₂.1.err z) →
      ∀ (x : X) (ξA : ΞA),
        ((x, ξA), (y, ξ₁)) ∈ PΞ.rect u → ((x, ξA), (y, ξ₂)) ∈ PΞ.rect u := by
    intro ξ₁ ξ₂ hag x ξA hmem
    by_cases hrt : u = P.rt
    · subst hrt
      show ((x, ξA), (y, ξ₂)) ∈ PΞ.rect PΞ.rt
      simp
    · have hrt' : u ≠ PΞ.rt := hrt
      have hproj := (PΞ.mem_rect_iff_proj u (x, ξA) (y, ξ₁)).mp hmem
      obtain ⟨z, x₁, hzu, hmem_z, hmsg_z⟩ := PΞ.observation_3_2_bob hrt' hproj.2
      have hrz : P.rank z < P.rank u := P.strict_dag hzu
      have hag_z : ∀ z' : V, P.kind z' = .bob → P.rank z' < P.rank z →
          ξ₁.1.err z' = ξ₂.1.err z' :=
        fun z' hk hr' => hag z' hk (Nat.lt_trans hr' hrz)
      have hmem_z' : (x₁, (y, ξ₂)) ∈ PΞ.rect z :=
        (ks25_lemma_a_1_rank_bob P z y ξ₁ ξ₂ hag_z x₁.1 x₁.2).mp hmem_z
      have hmsg_z' : PΞ.msg z x₁ (y, ξ₂) = u := by
        unfold DagProtocol.msg at hmsg_z ⊢
        change (match P.kind z with
          | .alice => (P.withError ΞA ΞB).msgA z x₁
          | .bob => (P.withError ΞA ΞB).msgB z (y, ξ₂)
          | .out _ => z) = u
        rcases hkz : P.kind z with _ | _ | o
        · simpa [PΞ, DagProtocol.withError, hkz] using hmsg_z
        · have heq_err := hag z hkz hrz
          simpa [PΞ, DagProtocol.withError, hkz, heq_err] using hmsg_z
        · exact absurd hzu (P.out_no_out hkz)
      have hstep := PΞ.step_mem_rect hzu hmem_z' hmsg_z'
      exact (PΞ.mem_rect_iff_proj u (x, ξA) (y, ξ₂)).mpr ⟨hproj.1, ⟨x₁, hstep⟩⟩
  intro x ξA
  exact ⟨haux ξB ξB' hagree x ξA, haux ξB' ξB (fun z hk hr => (hagree z hk hr).symm) x ξA⟩
termination_by P.rank u

/-- **`Lemma A.1` (Alice, KS '25 Appendix A, Pages 49–50):**
If `ξA, ξA' ∈ Ξ_A` only differ on vertices `v ∈ V_A` reachable from `w`, then
`(x, ξA) ∈ (R_{Ξ, w})_A ↔ (x, ξA') ∈ (R_{Ξ, w})_A`. -/
theorem ks25_lemma_a_1_alice {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V)
    {ΞA : Set (DagErrorA P)} {ΞB : Set (DagErrorB P)}
    (w : V) (x : X) (ξA ξA' : ΞA)
    (hdiff : ∀ v : V, P.kind v = .alice → ¬P.Reaches w v → ξA.1.err v = ξA'.1.err v) :
    (x, ξA) ∈ rectA ((P.withError ΞA ΞB).rect w) ↔
      (x, ξA') ∈ rectA ((P.withError ΞA ΞB).rect w) := by
  have hag : ∀ z : V, P.kind z = .alice → P.rank z < P.rank w → ξA.1.err z = ξA'.1.err z := by
    intro z hkz hlt
    exact hdiff z hkz (fun hreach => Nat.not_le_of_lt hlt (P.reaches_rank_le hreach))
  constructor
  · rintro ⟨⟨y, ξB⟩, hmem⟩
    exact ⟨(y, ξB), (ks25_lemma_a_1_rank_alice P w x ξA ξA' hag y ξB).mp hmem⟩
  · rintro ⟨⟨y, ξB⟩, hmem⟩
    exact ⟨(y, ξB), (ks25_lemma_a_1_rank_alice P w x ξA ξA' hag y ξB).mpr hmem⟩

/-- **`Lemma A.1` (Bob, KS '25 Appendix A, Page 50):**
If `ξB, ξB' ∈ Ξ_B` only differ on vertices `v ∈ V_B` reachable from `w`, then
`(y, ξB) ∈ (R_{Ξ, w})_B ↔ (y, ξB') ∈ (R_{Ξ, w})_B`. -/
theorem ks25_lemma_a_1_bob {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V)
    {ΞA : Set (DagErrorA P)} {ΞB : Set (DagErrorB P)}
    (w : V) (y : Y) (ξB ξB' : ΞB)
    (hdiff : ∀ v : V, P.kind v = .bob → ¬P.Reaches w v → ξB.1.err v = ξB'.1.err v) :
    (y, ξB) ∈ rectB ((P.withError ΞA ΞB).rect w) ↔
      (y, ξB') ∈ rectB ((P.withError ΞA ΞB).rect w) := by
  have hag : ∀ z : V, P.kind z = .bob → P.rank z < P.rank w → ξB.1.err z = ξB'.1.err z := by
    intro z hkz hlt
    exact hdiff z hkz (fun hreach => Nat.not_le_of_lt hlt (P.reaches_rank_le hreach))
  constructor
  · rintro ⟨⟨x, ξA⟩, hmem⟩
    exact ⟨(x, ξA), (ks25_lemma_a_1_rank_bob P w y ξB ξB' hag x ξA).mp hmem⟩
  · rintro ⟨⟨x, ξA⟩, hmem⟩
    exact ⟨(x, ξA), (ks25_lemma_a_1_rank_bob P w y ξB ξB' hag x ξA).mpr hmem⟩

/-- **`Definition A.2` (Empty Edge under `Ξ_Θ(Π)`, Page 50):**
An edge `e = (u, v) ∈ P.edges` is empty at threshold `Θ` iff `R_{Θ, u} ≠ ∅` and for all
`((x, ξA), (y, ξB)) ∈ R_{Θ, u}`, `h_{Θ, u}((x, ξA), (y, ξB)) ≠ v`. -/
def _root_.PNP.KS25CircuitDagBridgeCore.DagProtocol.IsEmptyEdge {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (Θ : Nat) (e : V × V) : Prop :=
  e ∈ P.edges ∧
  ((P.withTheta Θ).rect e.1).Nonempty ∧
  ∀ p ∈ (P.withTheta Θ).rect e.1, (P.withTheta Θ).msg e.1 p.1 p.2 ≠ e.2

/-- Witness alternative out-neighbor `v' ≠ v` of `u` when `e = (u, v)` is an empty edge
(`Page 51`, before `Equation (33)`). -/
noncomputable def _root_.PNP.KS25CircuitDagBridgeCore.DagProtocol.emptyEdgeFallback
    {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {Θ : Nat} {e : V × V} (he : P.IsEmptyEdge Θ e) : V :=
  let p₀ := Classical.choose he.2.1
  (P.withTheta Θ).msg e.1 p₀.1 p₀.2

/-- The fallback out-neighbor `v'` of an empty edge `e = (u, v)` lies in `P.edges.erase e`. -/
theorem _root_.PNP.KS25CircuitDagBridgeCore.DagProtocol.emptyEdgeFallback_mem_erase
    {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {Θ : Nat} {e : V × V} (he : P.IsEmptyEdge Θ e) :
    (e.1, P.emptyEdgeFallback he) ∈ P.edges.erase e := by
  let p₀ := Classical.choose he.2.1
  have hp₀ : p₀ ∈ (P.withTheta Θ).rect e.1 := Classical.choose_spec he.2.1
  have hne_v : (P.withTheta Θ).msg e.1 p₀.1 p₀.2 ≠ e.2 := he.2.2 p₀ hp₀
  have hno : (P.kind e.1).isOut = false := by
    rcases hk : P.kind e.1 with _ | _ | o
    · rfl
    · rfl
    · exact absurd he.1 (P.out_no_out hk)
  have hmem : (e.1, (P.withTheta Θ).msg e.1 p₀.1 p₀.2) ∈ P.edges :=
    (P.withTheta Θ).msg_mem_edges hno p₀.1 p₀.2
  rw [Finset.mem_erase]
  refine ⟨?_, hmem⟩
  intro heq
  rcases e with ⟨u, v⟩
  injection heq with _ hv
  exact hne_v hv

/-- Trimmed DAG-protocol `Π_{-e}` removing a single empty edge `e = (u, v)` (`Equation (33)`). -/
noncomputable def _root_.PNP.KS25CircuitDagBridgeCore.DagProtocol.removeEmptyEdge
    {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {Θ : Nat} (e : V × V) (he : P.IsEmptyEdge Θ e) :
    DagProtocol X Y O V where
  edges := P.edges.erase e
  kind := P.kind
  rt := P.rt
  msgA := fun w x =>
    if w = e.1 ∧ P.msgA w x = e.2 then P.emptyEdgeFallback he else P.msgA w x
  msgB := fun w y =>
    if w = e.1 ∧ P.msgB w y = e.2 then P.emptyEdgeFallback he else P.msgB w y
  rank := P.rank
  strict_dag := fun huv => P.strict_dag (Finset.mem_of_mem_erase huv)
  out_no_out := fun hk huv => P.out_no_out hk (Finset.mem_of_mem_erase huv)
  nonOut_has_out := fun w hw => by
    by_cases hwe : w = e.1
    · subst hwe
      exact ⟨P.emptyEdgeFallback he, P.emptyEdgeFallback_mem_erase he⟩
    · obtain ⟨z, hwz⟩ := P.nonOut_has_out w hw
      refine ⟨z, Finset.mem_erase.mpr ⟨?_, hwz⟩⟩
      intro heq
      rcases e with ⟨u, v⟩
      injection heq with hwu _
      exact hwe hwu
  msgA_mem := fun {w} x hk => by
    split
    · next h =>
        rw [h.1]
        exact P.emptyEdgeFallback_mem_erase he
    · next h =>
        refine Finset.mem_erase.mpr ⟨?_, P.msgA_mem x hk⟩
        intro heq
        rcases e with ⟨u, v⟩
        injection heq with h1 h2
        exact h ⟨h1, h2⟩
  msgB_mem := fun {w} y hk => by
    split
    · next h =>
        rw [h.1]
        exact P.emptyEdgeFallback_mem_erase he
    · next h =>
        refine Finset.mem_erase.mpr ⟨?_, P.msgB_mem y hk⟩
        intro heq
        rcases e with ⟨u, v⟩
        injection heq with h1 h2
        exact h ⟨h1, h2⟩

/-- Removing an empty edge strictly decreases `edges.card` by `1`. -/
theorem _root_.PNP.KS25CircuitDagBridgeCore.DagProtocol.removeEmptyEdge_card_lt
    {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {Θ : Nat} {e : V × V} (he : P.IsEmptyEdge Θ e) :
    (P.removeEmptyEdge e he).edges.card < P.edges.card :=
  Finset.card_erase_lt_of_mem he.1

/-- Subgraph monotonicity of `heightFrom` when `P₁.edges ⊆ P₂.edges` and `P₁.rank = P₂.rank`. -/
theorem _root_.PNP.KS25CircuitDagBridgeCore.DagProtocol.heightFrom_mono_edges
    {X Y O X' Y' O' V : Type} [Fintype V] [DecidableEq V]
    (P₁ : DagProtocol X Y O V) (P₂ : DagProtocol X' Y' O' V)
    (hsub : P₁.edges ⊆ P₂.edges) (v : V) :
    P₁.heightFrom v ≤ P₂.heightFrom v := by
  have hch : ∀ w : V, (v, w) ∈ P₁.edges → P₁.heightFrom w ≤ P₂.heightFrom w := fun w hvw => by
    have _ : P₁.maxRank - P₁.rank w < P₁.maxRank - P₁.rank v := P₁.maxRank_sub_lt hvw
    exact P₁.heightFrom_mono_edges P₂ hsub w
  have hlhs : P₁.heightFrom v =
      (P₁.outNeighbors v).attach.sup (fun w => P₁.heightFrom w.1 + 1) := by
    rw [DagProtocol.heightFrom]
  rw [hlhs]
  apply Finset.sup_le
  rintro ⟨w, hw⟩ _
  have hvw₁ : (v, w) ∈ P₁.edges := (P₁.mem_outNeighbors).mp hw
  have hvw₂ : (v, w) ∈ P₂.edges := hsub hvw₁
  exact Nat.le_trans (Nat.add_le_add_right (hch w hvw₁) 1) (P₂.heightFrom_add_one_le hvw₂)
termination_by P₁.maxRank - P₁.rank v

/-- **`Definition A.3` (Alice Path-Curbed Error Pattern `curb_{A, ξ^-_A}(W)`, Page 51):**
Matches `ξ^-_A` on vertices in `W` and equals `*` (`none`) outside `W`. -/
def curbA {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {Θ : Nat} {e : V × V} (he : P.IsEmptyEdge Θ e)
    (ξA : DagErrorA (P.removeEmptyEdge e he)) (W : List V) : DagErrorA P where
  err := fun v => if v ∈ W then ξA.err v else none
  valid := fun v w h => by
    split at h
    · have ⟨hk, hmem⟩ := ξA.valid v w h
      exact ⟨hk, Finset.mem_of_mem_erase hmem⟩
    · exact nomatch h

/-- **`Definition A.3` (Bob Path-Curbed Error Pattern `curb_{B, ξ^-_B}(W)`, Page 51):**
Matches `ξ^-_B` on vertices in `W` and equals `*` (`none`) outside `W`. -/
def curbB {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {Θ : Nat} {e : V × V} (he : P.IsEmptyEdge Θ e)
    (ξB : DagErrorB (P.removeEmptyEdge e he)) (W : List V) : DagErrorB P where
  err := fun v => if v ∈ W then ξB.err v else none
  valid := fun v w h => by
    split at h
    · have ⟨hk, hmem⟩ := ξB.valid v w h
      exact ⟨hk, Finset.mem_of_mem_erase hmem⟩
    · exact nomatch h

/-- Removing one element `a ∈ W` satisfying `pred a = true` decreases `W.countP pred` by `1`. -/
theorem countP_erase_of_mem {V : Type} [DecidableEq V] {W : List V} {a : V} {pred : V → Bool}
    (ha : a ∈ W) (hpa : pred a = true) :
    W.countP pred = (W.erase a).countP pred + 1 := by
  induction W with
  | nil => simp at ha
  | cons c cs ih =>
      by_cases hca : c = a
      · subst hca
        simp [List.erase_cons_head, List.countP_cons, hpa]
      · have hmem : a ∈ cs := (List.mem_cons.mp ha).resolve_left (Ne.symm hca)
        have hne_beq : ¬(c == a) = true := by simp [beq_iff_eq, hca]
        rw [List.erase_cons_tail hne_beq, List.countP_cons, List.countP_cons, ih hmem]
        omega

/-- Helper inequality for `Lemma A.4`: on a duplicate-free list `p`, counting elements satisfying
`pred` that also lie in `W` is bounded by `W.countP pred`. -/
theorem nodup_countP_mem_le {V : Type} [DecidableEq V] {p W : List V} (hnodup : p.Nodup)
    (pred : V → Bool) (hsub : ∀ v, pred v = true → v ∈ W) :
    p.countP pred ≤ W.countP pred := by
  induction p generalizing W pred with
  | nil => simp
  | cons a tl ih =>
      rw [List.nodup_cons] at hnodup
      rw [List.countP_cons]
      by_cases hpa : pred a = true
      · simp only [hpa, ↓reduceIte]
        have haW : a ∈ W := hsub a hpa
        let W' := W.erase a
        have hsub' : ∀ v ∈ tl, pred v = true → v ∈ W' := by
          intro v hv hpv
          have hne : v ≠ a := fun h => hnodup.1 (h ▸ hv)
          exact (List.mem_erase_of_ne hne).mpr (hsub v hpv)
        have htl_eq : tl.countP pred = tl.countP (fun v => decide (v ∈ tl) && pred v) := by
          rw [List.countP_congr]
          intro v hv
          simp [hv]
        have hW'_le : W'.countP (fun v => decide (v ∈ tl) && pred v) ≤ W'.countP pred := by
          clear ih hsub'
          induction W' with
          | nil => simp
          | cons b bs ihw =>
              simp only [List.countP_cons]
              by_cases hpb : pred b = true <;> by_cases hbt : b ∈ tl <;>
                simp only [hpb, hbt, decide_true, decide_false, Bool.true_and, Bool.false_and,
                  Bool.false_eq_true, ↓reduceIte] <;> omega
        have hstep : tl.countP (fun v => decide (v ∈ tl) && pred v) ≤
            W'.countP (fun v => decide (v ∈ tl) && pred v) :=
          ih hnodup.2 (W := W') (fun v => decide (v ∈ tl) && pred v) (fun v hpv => by
            have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hpv
            exact hsub' v (of_decide_eq_true h1) h2)
        have herase_cnt : W.countP pred = W'.countP pred + 1 := countP_erase_of_mem haW hpa
        omega
      · simp only [hpa, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih hnodup.2 pred hsub

/-- **`Lemma A.4` (Alice, KS '25 Appendix A, Page 51):**
For any empty edge `e`, any `ξ^-_A ∈ (Ξ_Θ(Π_{-e}))_A`, and any directed chain `W` in `Π_{-e}`
starting from `rt`, `curb_{A, ξ^-_A}(W) ∈ (Ξ_Θ(Π))_A`. -/
theorem ks25_lemma_a_4_alice {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {Θ : Nat} {e : V × V} (he : P.IsEmptyEdge Θ e)
    {ξA : DagErrorA (P.removeEmptyEdge e he)}
    (hξ : ξA ∈ (P.removeEmptyEdge e he).XiThetaA Θ)
    {W : List V} (hne : W ≠ []) (hch : (P.removeEmptyEdge e he).IsChain W)
    (hrt : W.head hne = P.rt) :
    curbA P he ξA W ∈ P.XiThetaA Θ := by
  intro p hp
  rcases hp with ⟨hp_ne, hp_ch, _, _⟩
  have hnodup : p.Nodup := P.isChain_nodup p hp_ch
  obtain ⟨tail, hfull⟩ := (P.removeEmptyEdge e he).extend_chain_to_rootToOutPath hne hch hrt
  have hW_full_le : (P.removeEmptyEdge e he).countErrorsA ξA (W ++ tail) ≤ Θ := hξ (W ++ tail) hfull
  let pred : V → Bool := fun v => (P.kind v).isAlice && ((curbA P he ξA W).err v).isSome
  have hsub : ∀ v, pred v = true → v ∈ W := by
    intro v hv
    simp only [pred, curbA, Bool.and_eq_true] at hv
    by_contra hnot
    simp [hnot] at hv
  have hp_le_W : p.countP pred ≤ W.countP pred := nodup_countP_mem_le hnodup pred hsub
  have hW_eq : W.countP pred = (P.removeEmptyEdge e he).countErrorsA ξA W := by
    unfold DagProtocol.countErrorsA
    apply List.countP_congr
    intro v hv
    simp [pred, curbA, DagProtocol.removeEmptyEdge, hv]
  have hW_le_app : (P.removeEmptyEdge e he).countErrorsA ξA W ≤
      (P.removeEmptyEdge e he).countErrorsA ξA (W ++ tail) := by
    simp [DagProtocol.countErrorsA, List.countP_append]
  show p.countP pred ≤ Θ
  omega

/-- **`Lemma A.4` (Bob, KS '25 Appendix A, Page 51):**
For any empty edge `e`, any `ξ^-_B ∈ (Ξ_Θ(Π_{-e}))_B`, and any directed chain `W` in `Π_{-e}`
starting from `rt`, `curb_{B, ξ^-_B}(W) ∈ (Ξ_Θ(Π))_B`. -/
theorem ks25_lemma_a_4_bob {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {Θ : Nat} {e : V × V} (he : P.IsEmptyEdge Θ e)
    {ξB : DagErrorB (P.removeEmptyEdge e he)}
    (hξ : ξB ∈ (P.removeEmptyEdge e he).XiThetaB Θ)
    {W : List V} (hne : W ≠ []) (hch : (P.removeEmptyEdge e he).IsChain W)
    (hrt : W.head hne = P.rt) :
    curbB P he ξB W ∈ P.XiThetaB Θ := by
  intro p hp
  rcases hp with ⟨hp_ne, hp_ch, _, _⟩
  have hnodup : p.Nodup := P.isChain_nodup p hp_ch
  obtain ⟨tail, hfull⟩ := (P.removeEmptyEdge e he).extend_chain_to_rootToOutPath hne hch hrt
  have hW_full_le : (P.removeEmptyEdge e he).countErrorsB ξB (W ++ tail) ≤ Θ := hξ (W ++ tail) hfull
  let pred : V → Bool := fun v => (P.kind v).isBob && ((curbB P he ξB W).err v).isSome
  have hsub : ∀ v, pred v = true → v ∈ W := by
    intro v hv
    simp only [pred, curbB, Bool.and_eq_true] at hv
    by_contra hnot
    simp [hnot] at hv
  have hp_le_W : p.countP pred ≤ W.countP pred := nodup_countP_mem_le hnodup pred hsub
  have hW_eq : W.countP pred = (P.removeEmptyEdge e he).countErrorsB ξB W := by
    unfold DagProtocol.countErrorsB
    apply List.countP_congr
    intro v hv
    simp [pred, curbB, DagProtocol.removeEmptyEdge, hv]
  have hW_le_app : (P.removeEmptyEdge e he).countErrorsB ξB W ≤
      (P.removeEmptyEdge e he).countErrorsB ξB (W ++ tail) := by
    simp [DagProtocol.countErrorsB, List.countP_append]
  show p.countP pred ≤ Θ
  omega

/-- **`Lemma A.5` (Joint Alice & Bob Projection Invariance, KS '25 Appendix A, Pages 51–52):**
For every empty edge `e` and every vertex `w ∈ V`:
1. If `(x, ξ^-_A) ∈ (R^{-e}_{Θ, w})_A`, there exists a path `W` in `G_{-e}` from `rt` to `w` such
   that `(x, curb_{A, ξ^-_A}(W)) ∈ (R_{Θ, w})_A`.
2. If `(y, ξ^-_B) ∈ (R^{-e}_{Θ, w})_B`, there exists a path `W` in `G_{-e}` from `rt` to `w` such
   that `(y, curb_{B, ξ^-_B}(W)) ∈ (R_{Θ, w})_B`. -/
theorem ks25_lemma_a_5 {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {Θ : Nat} {e : V × V} (he : P.IsEmptyEdge Θ e) (w : V) :
    (∀ (x : X) (ξA : (P.removeEmptyEdge e he).XiThetaA Θ),
      (x, ξA) ∈ rectA (((P.removeEmptyEdge e he).withTheta Θ).rect w) →
      ∃ (W : List V) (hne : W ≠ [])
        (hch : (P.removeEmptyEdge e he).IsChain W) (hrt : W.head hne = P.rt),
        W.getLast hne = w ∧
        (x, ⟨curbA P he ξA.1 W, ks25_lemma_a_4_alice P he ξA.2 hne hch hrt⟩) ∈
          rectA ((P.withTheta Θ).rect w)) ∧
    (∀ (y : Y) (ξB : (P.removeEmptyEdge e he).XiThetaB Θ),
      (y, ξB) ∈ rectB (((P.removeEmptyEdge e he).withTheta Θ).rect w) →
      ∃ (W : List V) (hne : W ≠ [])
        (hch : (P.removeEmptyEdge e he).IsChain W) (hrt : W.head hne = P.rt),
        W.getLast hne = w ∧
        (y, ⟨curbB P he ξB.1 W, ks25_lemma_a_4_bob P he ξB.2 hne hch hrt⟩) ∈
          rectB ((P.withTheta Θ).rect w)) := by
  let Psub := P.removeEmptyEdge e he
  induction hr : P.rank w using Nat.strong_induction_on generalizing w with
  | h k ih =>
    by_cases hrt_w : w = P.rt
    · subst hrt_w
      have hne0 : ([P.rt] : List V) ≠ [] := List.cons_ne_nil _ _
      constructor
      · intro x ξA ⟨⟨y, _⟩, _⟩
        refine ⟨[P.rt], hne0, trivial, rfl, rfl, ?_⟩
        refine ⟨(y, ⟨DagErrorB.noError P, P.noError_mem_xiThetaB Θ⟩), ?_⟩
        show _ ∈ (P.withTheta Θ).rect (P.withTheta Θ).rt
        simp
      · intro y ξB ⟨⟨x, _⟩, _⟩
        refine ⟨[P.rt], hne0, trivial, rfl, rfl, ?_⟩
        refine ⟨(x, ⟨DagErrorA.noError P, P.noError_mem_xiThetaA Θ⟩), ?_⟩
        show _ ∈ (P.withTheta Θ).rect (P.withTheta Θ).rt
        simp
    · have hrt_sub : w ≠ (Psub.withTheta Θ).rt := hrt_w
      constructor
      · intro x ξA hx
        obtain ⟨w', ⟨y, ξB⟩, hw'w_sub, hmem_sub, hmsg_sub⟩ :=
          (Psub.withTheta Θ).observation_3_2_alice hrt_sub hx
        have hw'w : (w', w) ∈ P.edges := Finset.mem_of_mem_erase hw'w_sub
        have hrw' : P.rank w' < k := hr ▸ P.strict_dag hw'w
        have ⟨ihA, ihB⟩ := ih (P.rank w') hrw' w' rfl
        have hproj_sub := ((Psub.withTheta Θ).mem_rect_iff_proj w' (x, ξA) (y, ξB)).mp hmem_sub
        obtain ⟨W', hne', hch', hrt', hlast', hxW'⟩ := ihA x ξA hproj_sub.1
        have hw'_mem_W' : w' ∈ W' := hlast' ▸ List.getLast_mem hne'
        have hneW : W' ++ [w] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        have hchW : Psub.IsChain (W' ++ [w]) :=
          Psub.isChain_append_cons W' hne' w [] hch' (hlast' ▸ hw'w_sub) trivial
        have hrtW : (W' ++ [w]).head hneW = P.rt := by
          rw [List.head_append_of_ne_nil hne']; exact hrt'
        have hlastW : (W' ++ [w]).getLast hneW = w := by simp
        let cA' : P.XiThetaA Θ := ⟨curbA P he ξA.1 W', ks25_lemma_a_4_alice P he ξA.2 hne' hch' hrt'⟩
        let cA : P.XiThetaA Θ := ⟨curbA P he ξA.1 (W' ++ [w]),
          ks25_lemma_a_4_alice P he ξA.2 hneW hchW hrtW⟩
        have hdiff_cA : ∀ z : V, P.kind z = .alice → ¬P.Reaches w z →
            cA'.1.err z = cA.1.err z := by
          intro z _ hnr
          have hzw : z ≠ w := fun h => hnr (h ▸ P.reaches_refl w)
          simp [cA', cA, curbA, hzw]
        refine ⟨W' ++ [w], hneW, hchW, hrtW, hlastW, ?_⟩
        apply (ks25_lemma_a_1_alice P (ΞB := P.XiThetaB Θ) w x cA' cA hdiff_cA).mp
        rcases hkw' : P.kind w' with _ | _ | o
        · obtain ⟨y₀, hy₀⟩ := hxW'
          have hmsg_eq : (P.withTheta Θ).msg w' (x, cA') y₀ = w := by
            have h1 : (Psub.withTheta Θ).msg w' (x, ξA) (y, ξB) = w := hmsg_sub
            have hkw'_sub : Psub.kind w' = .alice := hkw'
            simp only [DagProtocol.withTheta, DagProtocol.withError, DagProtocol.msg, hkw',
              hkw'_sub] at h1 ⊢
            simp only [cA', curbA, hw'_mem_W', ↓reduceIte]
            cases herr : ξA.1.err w' with
            | some z =>
                simp only [herr] at h1 ⊢
                exact h1
            | none =>
                simp only [herr] at h1 ⊢
                dsimp [Psub, DagProtocol.removeEmptyEdge] at h1
                by_cases hcond : w' = e.1 ∧ P.msgA w' x = e.2
                · have hbad : (P.withTheta Θ).msg e.1 (x, cA') y₀ = e.2 := by
                    rw [← hcond.1]
                    unfold DagProtocol.withTheta DagProtocol.withError DagProtocol.msg
                    simp [hkw', cA', curbA, hw'_mem_W', herr, hcond.2]
                  have hy₀' : ((x, cA'), y₀) ∈ (P.withTheta Θ).rect e.1 := hcond.1 ▸ hy₀
                  exact absurd hbad (he.2.2 _ hy₀')
                · simp only [hcond, ↓reduceIte] at h1
                  exact h1
          exact ⟨y₀, (P.withTheta Θ).step_mem_rect hw'w hy₀ hmsg_eq⟩
        · obtain ⟨W'', hne'', hch'', hrt'', hlast'', hyW''⟩ := ihB y ξB hproj_sub.2
          have hw'_mem_W'' : w' ∈ W'' := hlast'' ▸ List.getLast_mem hne''
          let cB'' : P.XiThetaB Θ :=
            ⟨curbB P he ξB.1 W'', ks25_lemma_a_4_bob P he ξB.2 hne'' hch'' hrt''⟩
          have hpair : ((x, cA'), (y, cB'')) ∈ (P.withTheta Θ).rect w' :=
            ((P.withTheta Θ).mem_rect_iff_proj w' (x, cA') (y, cB'')).mpr ⟨hxW', hyW''⟩
          have hmsg_eq : (P.withTheta Θ).msg w' (x, cA') (y, cB'') = w := by
            have h1 : (Psub.withTheta Θ).msg w' (x, ξA) (y, ξB) = w := hmsg_sub
            have hkw'_sub : Psub.kind w' = .bob := hkw'
            simp only [DagProtocol.withTheta, DagProtocol.withError, DagProtocol.msg, hkw',
              hkw'_sub] at h1 ⊢
            simp only [cB'', curbB, hw'_mem_W'', ↓reduceIte]
            cases herr : ξB.1.err w' with
            | some z =>
                simp only [herr] at h1 ⊢
                exact h1
            | none =>
                simp only [herr] at h1 ⊢
                dsimp [Psub, DagProtocol.removeEmptyEdge] at h1
                by_cases hcond : w' = e.1 ∧ P.msgB w' y = e.2
                · have hbad : (P.withTheta Θ).msg e.1 (x, cA') (y, cB'') = e.2 := by
                    rw [← hcond.1]
                    unfold DagProtocol.withTheta DagProtocol.withError DagProtocol.msg
                    simp [hkw', cB'', curbB, hw'_mem_W'', herr, hcond.2]
                  have hpair' : ((x, cA'), (y, cB'')) ∈ (P.withTheta Θ).rect e.1 :=
                    hcond.1 ▸ hpair
                  exact absurd hbad (he.2.2 _ hpair')
                · simp only [hcond, ↓reduceIte] at h1
                  exact h1
          exact ⟨(y, cB''), (P.withTheta Θ).step_mem_rect hw'w hpair hmsg_eq⟩
        · exact absurd hw'w (P.out_no_out hkw')
      · intro y ξB hy
        obtain ⟨w', ⟨x, ξA⟩, hw'w_sub, hmem_sub, hmsg_sub⟩ :=
          (Psub.withTheta Θ).observation_3_2_bob hrt_sub hy
        have hw'w : (w', w) ∈ P.edges := Finset.mem_of_mem_erase hw'w_sub
        have hrw' : P.rank w' < k := hr ▸ P.strict_dag hw'w
        have ⟨ihA, ihB⟩ := ih (P.rank w') hrw' w' rfl
        have hproj_sub := ((Psub.withTheta Θ).mem_rect_iff_proj w' (x, ξA) (y, ξB)).mp hmem_sub
        obtain ⟨W'', hne'', hch'', hrt'', hlast'', hyW''⟩ := ihB y ξB hproj_sub.2
        have hw'_mem_W'' : w' ∈ W'' := hlast'' ▸ List.getLast_mem hne''
        have hneW : W'' ++ [w] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        have hchW : Psub.IsChain (W'' ++ [w]) :=
          Psub.isChain_append_cons W'' hne'' w [] hch'' (hlast'' ▸ hw'w_sub) trivial
        have hrtW : (W'' ++ [w]).head hneW = P.rt := by
          rw [List.head_append_of_ne_nil hne'']; exact hrt''
        have hlastW : (W'' ++ [w]).getLast hneW = w := by simp
        let cB'' : P.XiThetaB Θ :=
          ⟨curbB P he ξB.1 W'', ks25_lemma_a_4_bob P he ξB.2 hne'' hch'' hrt''⟩
        let cB : P.XiThetaB Θ :=
          ⟨curbB P he ξB.1 (W'' ++ [w]), ks25_lemma_a_4_bob P he ξB.2 hneW hchW hrtW⟩
        have hdiff_cB : ∀ z : V, P.kind z = .bob → ¬P.Reaches w z →
            cB''.1.err z = cB.1.err z := by
          intro z _ hnr
          have hzw : z ≠ w := fun h => hnr (h ▸ P.reaches_refl w)
          simp [cB'', cB, curbB, hzw]
        refine ⟨W'' ++ [w], hneW, hchW, hrtW, hlastW, ?_⟩
        apply (ks25_lemma_a_1_bob P (ΞA := P.XiThetaA Θ) w y cB'' cB hdiff_cB).mp
        rcases hkw' : P.kind w' with _ | _ | o
        · obtain ⟨W', hne', hch', hrt', hlast', hxW'⟩ := ihA x ξA hproj_sub.1
          have hw'_mem_W' : w' ∈ W' := hlast' ▸ List.getLast_mem hne'
          let cA' : P.XiThetaA Θ :=
            ⟨curbA P he ξA.1 W', ks25_lemma_a_4_alice P he ξA.2 hne' hch' hrt'⟩
          have hpair : ((x, cA'), (y, cB'')) ∈ (P.withTheta Θ).rect w' :=
            ((P.withTheta Θ).mem_rect_iff_proj w' (x, cA') (y, cB'')).mpr ⟨hxW', hyW''⟩
          have hmsg_eq : (P.withTheta Θ).msg w' (x, cA') (y, cB'') = w := by
            have h1 : (Psub.withTheta Θ).msg w' (x, ξA) (y, ξB) = w := hmsg_sub
            have hkw'_sub : Psub.kind w' = .alice := hkw'
            simp only [DagProtocol.withTheta, DagProtocol.withError, DagProtocol.msg, hkw',
              hkw'_sub] at h1 ⊢
            simp only [cA', curbA, hw'_mem_W', ↓reduceIte]
            cases herr : ξA.1.err w' with
            | some z =>
                simp only [herr] at h1 ⊢
                exact h1
            | none =>
                simp only [herr] at h1 ⊢
                dsimp [Psub, DagProtocol.removeEmptyEdge] at h1
                by_cases hcond : w' = e.1 ∧ P.msgA w' x = e.2
                · have hbad : (P.withTheta Θ).msg e.1 (x, cA') (y, cB'') = e.2 := by
                    rw [← hcond.1]
                    unfold DagProtocol.withTheta DagProtocol.withError DagProtocol.msg
                    simp [hkw', cA', curbA, hw'_mem_W', herr, hcond.2]
                  have hpair' : ((x, cA'), (y, cB'')) ∈ (P.withTheta Θ).rect e.1 :=
                    hcond.1 ▸ hpair
                  exact absurd hbad (he.2.2 _ hpair')
                · simp only [hcond, ↓reduceIte] at h1
                  exact h1
          exact ⟨(x, cA'), (P.withTheta Θ).step_mem_rect hw'w hpair hmsg_eq⟩
        · obtain ⟨x₀, hx₀⟩ := hyW''
          have hmsg_eq : (P.withTheta Θ).msg w' x₀ (y, cB'') = w := by
            have h1 : (Psub.withTheta Θ).msg w' (x, ξA) (y, ξB) = w := hmsg_sub
            have hkw'_sub : Psub.kind w' = .bob := hkw'
            simp only [DagProtocol.withTheta, DagProtocol.withError, DagProtocol.msg, hkw',
              hkw'_sub] at h1 ⊢
            simp only [cB'', curbB, hw'_mem_W'', ↓reduceIte]
            cases herr : ξB.1.err w' with
            | some z =>
                simp only [herr] at h1 ⊢
                exact h1
            | none =>
                simp only [herr] at h1 ⊢
                dsimp [Psub, DagProtocol.removeEmptyEdge] at h1
                by_cases hcond : w' = e.1 ∧ P.msgB w' y = e.2
                · have hbad : (P.withTheta Θ).msg e.1 x₀ (y, cB'') = e.2 := by
                    rw [← hcond.1]
                    unfold DagProtocol.withTheta DagProtocol.withError DagProtocol.msg
                    simp [hkw', cB'', curbB, hw'_mem_W'', herr, hcond.2]
                  have hx₀' : (x₀, (y, cB'')) ∈ (P.withTheta Θ).rect e.1 := hcond.1 ▸ hx₀
                  exact absurd hbad (he.2.2 _ hx₀')
                · simp only [hcond, ↓reduceIte] at h1
                  exact h1
          exact ⟨x₀, (P.withTheta Θ).step_mem_rect hw'w hx₀ hmsg_eq⟩
        · exact absurd hw'w (P.out_no_out hkw')

/-- **`Theorem A.6` (`ks25_theorem_a_6`, KS '25 Appendix A, Page 53):**
If `Π` solves `S` with rectangular correctness despite `Ξ_Θ(Π)` and `e` is an empty edge in `Π`,
then `Π_{-e}` solves `S` with rectangular correctness despite `Ξ_Θ(Π_{-e})`. -/
theorem ks25_theorem_a_6 {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {S : SearchProblem X Y O} {Θ : Nat}
    (hrc : P.RectangularCorrectDespiteTheta S Θ)
    (e : V × V) (he : P.IsEmptyEdge Θ e) :
    (P.removeEmptyEdge e he).RectangularCorrectDespiteTheta S Θ := by
  intro v o hv ⟨x, ξA⟩ ⟨y, ξB⟩ hmem
  have hproj := (((P.removeEmptyEdge e he).withTheta Θ).mem_rect_iff_proj v (x, ξA) (y, ξB)).mp hmem
  have ⟨hA, hB⟩ := ks25_lemma_a_5 P he v
  obtain ⟨WA, hneA, hchA, hrtA, _, hxWA⟩ := hA x ξA hproj.1
  obtain ⟨WB, hneB, hchB, hrtB, _, hyWB⟩ := hB y ξB hproj.2
  have hpair : ((x, ⟨curbA P he ξA.1 WA, ks25_lemma_a_4_alice P he ξA.2 hneA hchA hrtA⟩),
      (y, ⟨curbB P he ξB.1 WB, ks25_lemma_a_4_bob P he ξB.2 hneB hchB hrtB⟩)) ∈
        (P.withTheta Θ).rect v :=
    ((P.withTheta Θ).mem_rect_iff_proj v _ _).mpr ⟨hxWA, hyWB⟩
  have hkv : P.kind v = .out o := hv
  exact hrc v o hkv hpair

/-- Iterated empty-edge trimming on `P` by finite recursion on `P.edges.card`. -/
noncomputable def trimAllEmptyEdges {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (Θ : Nat) : DagProtocol X Y O V :=
  if hex : ∃ e : V × V, P.IsEmptyEdge Θ e then
    let e := Classical.choose hex
    let he := Classical.choose_spec hex
    have _ : (P.removeEmptyEdge e he).edges.card < P.edges.card := P.removeEmptyEdge_card_lt he
    trimAllEmptyEdges (P.removeEmptyEdge e he) Θ
  else
    P
termination_by P.edges.card

/-- **Iterated `Theorem A.6` (`ks25_trim_all_empty_edges`):**
`trimAllEmptyEdges P Θ` eliminates all empty edges under `Ξ_Θ`, preserves vertex set `V` and size,
only removes edges (`edges ⊆ P.edges`), never increases depth or maximum out-degree, and preserves
`RectangularCorrectDespiteTheta S Θ`. -/
theorem ks25_trim_all_empty_edges {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {S : SearchProblem X Y O} {Θ : Nat}
    (hrc : P.RectangularCorrectDespiteTheta S Θ) :
    let Pt := trimAllEmptyEdges P Θ
    Pt.edges ⊆ P.edges ∧
    Pt.kind = P.kind ∧
    Pt.rt = P.rt ∧
    Pt.size = P.size ∧
    Pt.depth ≤ P.depth ∧
    Pt.maxOutDeg ≤ P.maxOutDeg ∧
    (∀ e ∈ Pt.edges, ¬Pt.IsEmptyEdge Θ e) ∧
    Pt.RectangularCorrectDespiteTheta S Θ := by
  dsimp
  rw [trimAllEmptyEdges]
  by_cases hex : ∃ e : V × V, P.IsEmptyEdge Θ e
  · simp only [hex, ↓reduceDIte]
    let e := Classical.choose hex
    let he : P.IsEmptyEdge Θ e := Classical.choose_spec hex
    have _ : (P.removeEmptyEdge e he).edges.card < P.edges.card := P.removeEmptyEdge_card_lt he
    have hrc_sub : (P.removeEmptyEdge e he).RectangularCorrectDespiteTheta S Θ :=
      ks25_theorem_a_6 P hrc e he
    have ⟨hsub, hkind, hrt, hsize, _, _, hno_empty, hrc_t⟩ :=
      ks25_trim_all_empty_edges (P.removeEmptyEdge e he) hrc_sub
    have hsub_P : (trimAllEmptyEdges (P.removeEmptyEdge e he) Θ).edges ⊆ P.edges :=
      Finset.Subset.trans hsub (Finset.erase_subset e P.edges)
    have hrt_P : (trimAllEmptyEdges (P.removeEmptyEdge e he) Θ).rt = P.rt := hrt
    refine ⟨hsub_P, hkind, hrt_P, hsize, ?_, ?_, hno_empty, hrc_t⟩
    · unfold DagProtocol.depth
      rw [hrt_P]
      exact DagProtocol.heightFrom_mono_edges _ P hsub_P P.rt
    · unfold DagProtocol.maxOutDeg
      apply Finset.sup_le
      intro v _
      have hout_sub : (trimAllEmptyEdges (P.removeEmptyEdge e he) Θ).outNeighbors v ⊆
          P.outNeighbors v := by
        intro w hw
        rw [DagProtocol.mem_outNeighbors] at hw ⊢
        exact hsub_P hw
      exact Nat.le_trans (Finset.card_le_card hout_sub)
        (Finset.le_sup (f := fun u => (P.outNeighbors u).card) (Finset.mem_univ v))
  · simp only [hex, ↓reduceDIte]
    refine ⟨Finset.Subset.refl _, trivial, trivial, trivial, Nat.le_refl _, Nat.le_refl _, ?_, hrc⟩
    intro e _ hempty
    exact hex ⟨e, hempty⟩
termination_by P.edges.card

/-! ## Section 2: Pascal-Grid Constant Gadget, `Theorem 3.5`, and `Theorem 3.4(2)` (`Section 3.4`) -/

/-- Maximum number of short-circuited `∨`-gates along any directed chain ending at `v` in `C`. -/
def _root_.PNP.KS25CircuitDagBridgeCore.KSCircuit.maxOrErrorsTo
    {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (e : KSErrorPattern C) (v : V) : Nat :=
  (if (C.kind v).isOr && (e.err v).isSome then 1 else 0) +
  (C.inNeighbors v).attach.sup fun u =>
    have _ : C.rank u.1 < C.rank v := C.strict_dag ((C.mem_inNeighbors).mp u.2)
    C.maxOrErrorsTo e u.1
termination_by C.rank v

/-- Maximum number of short-circuited `∧`-gates along any directed chain ending at `v` in `C`. -/
def _root_.PNP.KS25CircuitDagBridgeCore.KSCircuit.maxAndErrorsTo
    {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (e : KSErrorPattern C) (v : V) : Nat :=
  (if (C.kind v).isAnd && (e.err v).isSome then 1 else 0) +
  (C.inNeighbors v).attach.sup fun u =>
    have _ : C.rank u.1 < C.rank v := C.strict_dag ((C.mem_inNeighbors).mp u.2)
    C.maxAndErrorsTo e u.1
termination_by C.rank v

/-- Monotonicity of `maxOrErrorsTo` along an edge `(u, v) ∈ C.edges`. -/
theorem _root_.PNP.KS25CircuitDagBridgeCore.KSCircuit.maxOrErrorsTo_mono
    {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (e : KSErrorPattern C) {u v : V} (huv : (u, v) ∈ C.edges) :
    C.maxOrErrorsTo e u ≤ C.maxOrErrorsTo e v ∧
    ((C.kind v).isOr = true → (e.err v).isSome = true →
      C.maxOrErrorsTo e u + 1 ≤ C.maxOrErrorsTo e v) := by
  have hdef : C.maxOrErrorsTo e v =
      (if (C.kind v).isOr && (e.err v).isSome then 1 else 0) +
      (C.inNeighbors v).attach.sup (fun w => C.maxOrErrorsTo e w.1) := by
    rw [KSCircuit.maxOrErrorsTo]
  have hu : u ∈ C.inNeighbors v := (C.mem_inNeighbors).mpr huv
  have hsup : C.maxOrErrorsTo e u ≤
      (C.inNeighbors v).attach.sup (fun w => C.maxOrErrorsTo e w.1) :=
    Finset.le_sup (f := fun w : {x // x ∈ C.inNeighbors v} => C.maxOrErrorsTo e w.1)
      (Finset.mem_attach _ ⟨u, hu⟩)
  rw [hdef]
  refine ⟨Nat.le_trans hsup (Nat.le_add_left _ _), fun hor hs => ?_⟩
  simp only [hor, hs, Bool.and_self, ↓reduceIte]
  omega

/-- Monotonicity of `maxAndErrorsTo` along an edge `(u, v) ∈ C.edges`. -/
theorem _root_.PNP.KS25CircuitDagBridgeCore.KSCircuit.maxAndErrorsTo_mono
    {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (e : KSErrorPattern C) {u v : V} (huv : (u, v) ∈ C.edges) :
    C.maxAndErrorsTo e u ≤ C.maxAndErrorsTo e v ∧
    ((C.kind v).isAnd = true → (e.err v).isSome = true →
      C.maxAndErrorsTo e u + 1 ≤ C.maxAndErrorsTo e v) := by
  have hdef : C.maxAndErrorsTo e v =
      (if (C.kind v).isAnd && (e.err v).isSome then 1 else 0) +
      (C.inNeighbors v).attach.sup (fun w => C.maxAndErrorsTo e w.1) := by
    rw [KSCircuit.maxAndErrorsTo]
  have hu : u ∈ C.inNeighbors v := (C.mem_inNeighbors).mpr huv
  have hsup : C.maxAndErrorsTo e u ≤
      (C.inNeighbors v).attach.sup (fun w => C.maxAndErrorsTo e w.1) :=
    Finset.le_sup (f := fun w : {x // x ∈ C.inNeighbors v} => C.maxAndErrorsTo e w.1)
      (Finset.mem_attach _ ⟨u, hu⟩)
  rw [hdef]
  refine ⟨Nat.le_trans hsup (Nat.le_add_left _ _), fun hand hs => ?_⟩
  simp only [hand, hs, Bool.and_self, ↓reduceIte]
  omega

/-- Every gate `v` admits a directed chain from a literal gate attaining `C.maxOrErrorsTo e v`
`∨`-errors and a directed chain from a literal gate attaining `C.maxAndErrorsTo e v` `∧`-errors. -/
theorem _root_.PNP.KS25CircuitDagBridgeCore.KSCircuit.exists_chain_attaining_maxErrorsTo
    {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) (e : KSErrorPattern C) (v : V) :
    (∃ (p : List V) (hne : p ≠ []),
      C.IsChain p ∧ (C.kind (p.head hne)).isLit = true ∧ p.getLast hne = v ∧
      C.countOrErrors e p = C.maxOrErrorsTo e v) ∧
    (∃ (q : List V) (hne : q ≠ []),
      C.IsChain q ∧ (C.kind (q.head hne)).isLit = true ∧ q.getLast hne = v ∧
      C.countAndErrors e q = C.maxAndErrorsTo e v) := by
  by_cases hlit : (C.kind v).isLit = true
  · have hno_or : (C.kind v).isOr = false := by
      cases hk : C.kind v <;> simp [hk, KSGateKind.isLit, KSGateKind.isOr] at hlit ⊢
    have hno_and : (C.kind v).isAnd = false := by
      cases hk : C.kind v <;> simp [hk, KSGateKind.isLit, KSGateKind.isAnd] at hlit ⊢
    have hempty := C.inNeighbors_eq_empty_of_isLit hlit
    constructor
    · refine ⟨[v], List.cons_ne_nil _ _, trivial, hlit, rfl, ?_⟩
      rw [KSCircuit.maxOrErrorsTo]
      simp [KSCircuit.countOrErrors, hno_or, hempty]
    · refine ⟨[v], List.cons_ne_nil _ _, trivial, hlit, rfl, ?_⟩
      rw [KSCircuit.maxAndErrorsTo]
      simp [KSCircuit.countAndErrors, hno_and, hempty]
  · have hnl : (C.kind v).isLit = false := Bool.eq_false_iff.mpr hlit
    have hne_att : (C.inNeighbors v).attach.Nonempty :=
      Finset.attach_nonempty_iff.mpr (C.inNeighbors_nonempty_of_not_lit hnl)
    constructor
    · obtain ⟨u, _, hu_sup⟩ := Finset.exists_mem_eq_sup (C.inNeighbors v).attach hne_att
        (fun w => C.maxOrErrorsTo e w.1)
      have huv : (u.1, v) ∈ C.edges := (C.mem_inNeighbors).mp u.2
      have _ : C.rank u.1 < C.rank v := C.strict_dag huv
      obtain ⟨p, hp_ne, hp_ch, hp_head, hp_last, hp_cnt⟩ :=
        (C.exists_chain_attaining_maxErrorsTo e u.1).1
      have hpv_ne : p ++ [v] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      refine ⟨p ++ [v], hpv_ne,
        C.isChain_append_cons p hp_ne v [] hp_ch (hp_last ▸ huv) trivial,
        by rw [List.head_append_of_ne_nil hp_ne]; exact hp_head,
        by simp, ?_⟩
      conv_rhs => rw [KSCircuit.maxOrErrorsTo]
      rw [hu_sup, ← hp_cnt]
      simp [KSCircuit.countOrErrors, List.countP_append]
      omega
    · obtain ⟨u, _, hu_sup⟩ := Finset.exists_mem_eq_sup (C.inNeighbors v).attach hne_att
        (fun w => C.maxAndErrorsTo e w.1)
      have huv : (u.1, v) ∈ C.edges := (C.mem_inNeighbors).mp u.2
      have _ : C.rank u.1 < C.rank v := C.strict_dag huv
      obtain ⟨q, hq_ne, hq_ch, hq_head, hq_last, hq_cnt⟩ :=
        (C.exists_chain_attaining_maxErrorsTo e u.1).2
      have hqv_ne : q ++ [v] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      refine ⟨q ++ [v], hqv_ne,
        C.isChain_append_cons q hq_ne v [] hq_ch (hq_last ▸ huv) trivial,
        by rw [List.head_append_of_ne_nil hq_ne]; exact hq_head,
        by simp, ?_⟩
      conv_rhs => rw [KSCircuit.maxAndErrorsTo]
      rw [hu_sup, ← hq_cnt]
      simp [KSCircuit.countAndErrors, List.countP_append]
      omega
termination_by C.rank v

/-- If `e ∈ E_Θ(C)`, then both `C.maxOrErrorsTo e C.out ≤ Θ` and `C.maxAndErrorsTo e C.out ≤ Θ`. -/
theorem _root_.PNP.KS25CircuitDagBridgeCore.KSCircuit.maxErrorsTo_out_le_of_inETheta
    {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    (C : KSCircuit n V) {Θ : Nat} {e : KSErrorPattern C} (he : C.InETheta Θ e) :
    C.maxOrErrorsTo e C.out ≤ Θ ∧ C.maxAndErrorsTo e C.out ≤ Θ := by
  have ⟨⟨p, hp_ne, hp_ch, hp_lit, hp_last, hp_cnt⟩,
        ⟨q, hq_ne, hq_ch, hq_lit, hq_last, hq_cnt⟩⟩ :=
    C.exists_chain_attaining_maxErrorsTo e C.out
  exact ⟨hp_cnt ▸ (he p ⟨hp_ne, hp_ch, hp_lit, hp_last⟩).1,
         hq_cnt ▸ (he q ⟨hq_ne, hq_ch, hq_lit, hq_last⟩).2⟩

/-- Vertex set of the `(Θ + 1) × (Θ + 1)` Pascal-grid constant-function gadget:
`inl false` (`x_0`), `inl true` (`¬x_0`), and `inr (a, b')` for grid cell `(a, b')`. -/
abbrev PascalV (Θ : Nat) : Type :=
  Bool ⊕ (Fin (Θ + 1) × Fin (Θ + 1))

/-- Left predecessor of Pascal-grid cell `(a, b')`: `x_0` when `a = 0`, else `(a - 1, b')`. -/
def pascalChildL (Θ : Nat) (a b' : Fin (Θ + 1)) : PascalV Θ :=
  if ha : a.val = 0 then
    Sum.inl false
  else
    Sum.inr (⟨a.val - 1, by omega⟩, b')

/-- Right predecessor of Pascal-grid cell `(a, b')`: `¬x_0` when `b' = 0`, else `(a, b' - 1)`. -/
def pascalChildR (Θ : Nat) (a b' : Fin (Θ + 1)) : PascalV Θ :=
  if hb : b'.val = 0 then
    Sum.inl true
  else
    Sum.inr (a, ⟨b'.val - 1, by omega⟩)

/-- Constant-free fan-in-2 Pascal-grid De Morgan circuit computing constant `b : Bool` on `n ≥ 1`
inputs despite `E_Θ`, with size `(Θ + 1)^2 + 2` and depth `2 * Θ + 1`. -/
def pascalConstantCircuit {n : Nat} (hn : 0 < n) (b : Bool) (Θ : Nat) :
    KSCircuit n (PascalV Θ) where
  edges :=
    (Finset.univ : Finset (Fin (Θ + 1) × Fin (Θ + 1))).biUnion fun p =>
      {(pascalChildL Θ p.1 p.2, Sum.inr p), (pascalChildR Θ p.1 p.2, Sum.inr p)}
  kind := fun
    | Sum.inl neg => .lit ⟨⟨0, hn⟩, neg⟩
    | Sum.inr _ => if b then .orGate else .andGate
  out := Sum.inr (⟨Θ, Nat.lt_succ_self Θ⟩, ⟨Θ, Nat.lt_succ_self Θ⟩)
  rank := fun
    | Sum.inl _ => 0
    | Sum.inr (a, b') => a.val + b'.val + 1
  strict_dag := fun {u v} huv => by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq] at huv
    rcases huv with ⟨⟨a, b'⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · by_cases ha : a.val = 0
      · simp only [pascalChildL, ha, ↓reduceDIte]; omega
      · simp only [pascalChildL, ha, ↓reduceDIte]; omega
    · by_cases hb : b'.val = 0
      · simp only [pascalChildR, hb, ↓reduceDIte]; omega
      · simp only [pascalChildR, hb, ↓reduceDIte]; omega
  lit_no_in := fun {u v} huv => by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq] at huv
    rcases huv with ⟨p, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;>
      · dsimp
        split <;> rfl
  gate_has_in := fun v hv => by
    cases v with
    | inl neg => simp [KSGateKind.isLit] at hv
    | inr p =>
        refine ⟨pascalChildL Θ p.1 p.2, ?_⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨p, Or.inl rfl⟩

/-- Size, depth, fan-in, and `E_Θ`-resilience of `pascalConstantCircuit`. -/
theorem pascalConstantCircuit_spec {n : Nat} (hn : 0 < n) (b : Bool) (Θ : Nat) :
    let C := pascalConstantCircuit hn b Θ
    C.size = (Θ + 1) ^ 2 + 2 ∧
    C.depth ≤ 2 * Θ + 2 ∧
    C.maxFanIn ≤ 2 ∧
    C.ComputesDespiteETheta (fun _ => b) Θ := by
  let C := pascalConstantCircuit hn b Θ
  have hmem_edges : ∀ (u : PascalV Θ) (p : Fin (Θ + 1) × Fin (Θ + 1)),
      (u, Sum.inr p) ∈ C.edges ↔ u = pascalChildL Θ p.1 p.2 ∨ u = pascalChildR Θ p.1 p.2 := by
    intro u p
    simp only [C, pascalConstantCircuit, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sum.inr.injEq]
    constructor
    · rintro ⟨p', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨p, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨p, Or.inr ⟨rfl, rfl⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [C, KSCircuit.size, pascalConstantCircuit, PascalV, Fintype.card_sum,
      Fintype.card_bool, Fintype.card_prod, Fintype.card_fin, Nat.pow_two]
    omega
  · have hht : ∀ v : PascalV Θ, C.heightTo v ≤ C.rank v := by
      intro v
      induction hr : C.rank v using Nat.strong_induction_on generalizing v with
      | h k ih =>
        rw [KSCircuit.heightTo]
        apply Finset.sup_le
        rintro ⟨u, hu⟩ _
        have huv : (u, v) ∈ C.edges := (C.mem_inNeighbors).mp hu
        have hlt : C.rank u < k := hr ▸ C.strict_dag huv
        have ihu := ih (C.rank u) hlt u rfl
        dsimp only
        omega
    have hout_le := hht C.out
    change C.depth ≤ 2 * Θ + 2
    unfold KSCircuit.depth
    have hrk_out : C.rank C.out = 2 * Θ + 1 := by
      dsimp [C, pascalConstantCircuit]
      omega
    omega
  · unfold KSCircuit.maxFanIn
    apply Finset.sup_le
    intro v _
    cases v with
    | inl neg =>
        have hlit : (C.kind (Sum.inl neg)).isLit = true := rfl
        rw [C.inNeighbors_eq_empty_of_isLit hlit]
        simp
    | inr p =>
        have hsub : C.inNeighbors (Sum.inr p) ⊆
            {pascalChildL Θ p.1 p.2, pascalChildR Θ p.1 p.2} := by
          intro u hu
          rw [C.mem_inNeighbors, hmem_edges] at hu
          rcases hu with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact Nat.le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  · intro e he x
    have ⟨hor_out, hand_out⟩ := C.maxErrorsTo_out_le_of_inETheta he
    have hlitF : C.evalErrGate e (Sum.inl false) x = x ⟨0, hn⟩ := by
      have hk : C.kind (Sum.inl false) = .lit ⟨⟨0, hn⟩, false⟩ := rfl
      rw [C.evalErrGate_lit e hk]
      simp [KSLit.eval]
    have hlitT : C.evalErrGate e (Sum.inl true) x = !(x ⟨0, hn⟩) := by
      have hk : C.kind (Sum.inl true) = .lit ⟨⟨0, hn⟩, true⟩ := rfl
      rw [C.evalErrGate_lit e hk]
      simp [KSLit.eval]
    cases b
    · -- Target constant `false`: all internal cells are `.andGate`.
      have hgrid : ∀ (k : Nat) (a b' : Fin (Θ + 1)), a.val + b'.val = k →
          C.evalErrGate e (Sum.inr (a, b')) x = true →
          (if x ⟨0, hn⟩ then a.val + 1 else b'.val + 1) ≤
            C.maxAndErrorsTo e (Sum.inr (a, b')) := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro a b' hk hval
          have hkind : C.kind (Sum.inr (a, b')) = .andGate := rfl
          have heL : (pascalChildL Θ a b', Sum.inr (a, b')) ∈ C.edges :=
            (hmem_edges _ (a, b')).mpr (Or.inl rfl)
          have heR : (pascalChildR Θ a b', Sum.inr (a, b')) ∈ C.edges :=
            (hmem_edges _ (a, b')).mpr (Or.inr rfl)
          cases herr : e.err (Sum.inr (a, b')) with
          | none =>
              have hall := (C.evalErrGate_and_of_none e hkind herr x).mp hval
              have hvL := hall _ heL
              have hvR := hall _ heR
              cases hx0 : x ⟨0, hn⟩
              · simp only [hx0, Bool.false_eq_true, ↓reduceIte]
                by_cases ha : a.val = 0
                · simp only [pascalChildL, ha, ↓reduceDIte] at hvL
                  rw [hlitF, hx0] at hvL; exact Bool.noConfusion hvL
                · simp only [pascalChildL, ha, ↓reduceDIte] at hvL heL
                  have h1 := ih (a.val - 1 + b'.val) (by omega) ⟨a.val - 1, by omega⟩ b' rfl hvL
                  simp only [hx0, Bool.false_eq_true, ↓reduceIte] at h1
                  exact Nat.le_trans h1 (C.maxAndErrorsTo_mono e heL).1
              · simp only [hx0, ↓reduceIte]
                by_cases hb : b'.val = 0
                · simp only [pascalChildR, hb, ↓reduceDIte] at hvR
                  rw [hlitT, hx0] at hvR; exact Bool.noConfusion hvR
                · simp only [pascalChildR, hb, ↓reduceDIte] at hvR heR
                  have h1 := ih (a.val + (b'.val - 1)) (by omega) a ⟨b'.val - 1, by omega⟩ rfl hvR
                  simp only [hx0, ↓reduceIte] at h1
                  exact Nat.le_trans h1 (C.maxAndErrorsTo_mono e heR).1
          | some u =>
              have huv : (u, Sum.inr (a, b')) ∈ C.edges := e.valid _ u herr
              have hval_u : C.evalErrGate e u x = true := by
                rw [← C.evalErrGate_of_some e herr]; exact hval
              have hstep : C.maxAndErrorsTo e u + 1 ≤ C.maxAndErrorsTo e (Sum.inr (a, b')) :=
                (C.maxAndErrorsTo_mono e huv).2 rfl (by simp [herr])
              rcases (hmem_edges u (a, b')).mp huv with rfl | rfl
              · by_cases ha : a.val = 0
                · simp only [pascalChildL, ha, ↓reduceDIte] at hval_u
                  rw [hlitF] at hval_u
                  simp only [hval_u, ↓reduceIte, ha]
                  omega
                · simp only [pascalChildL, ha, ↓reduceDIte] at hval_u hstep
                  have h1 := ih (a.val - 1 + b'.val) (by omega)
                    ⟨a.val - 1, by omega⟩ b' rfl hval_u
                  cases hx0 : x ⟨0, hn⟩ <;>
                    simp only [hx0, Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;> omega
              · by_cases hb : b'.val = 0
                · simp only [pascalChildR, hb, ↓reduceDIte] at hval_u
                  rw [hlitT] at hval_u
                  have hx0 : x ⟨0, hn⟩ = false := by
                    cases hx : x ⟨0, hn⟩ <;> simp [hx] at hval_u ⊢
                  simp only [hx0, Bool.false_eq_true, ↓reduceIte, hb]
                  omega
                · simp only [pascalChildR, hb, ↓reduceDIte] at hval_u hstep
                  have h1 := ih (a.val + (b'.val - 1)) (by omega)
                    a ⟨b'.val - 1, by omega⟩ rfl hval_u
                  cases hx0 : x ⟨0, hn⟩ <;>
                    simp only [hx0, Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;> omega
      by_contra hnot
      have htru : C.evalErrGate e C.out x = true :=
        Bool.not_eq_false _ |>.mp (fun hf => hnot hf)
      have hgt := hgrid (Θ + Θ) ⟨Θ, Nat.lt_succ_self Θ⟩ ⟨Θ, Nat.lt_succ_self Θ⟩ rfl htru
      change _ ≤ C.maxAndErrorsTo e C.out at hgt
      cases hx0 : x ⟨0, hn⟩ <;> simp only [hx0, Bool.false_eq_true, ↓reduceIte] at hgt <;> omega
    · -- Target constant `true`: all internal cells are `.orGate`.
      have hgrid : ∀ (k : Nat) (a b' : Fin (Θ + 1)), a.val + b'.val = k →
          C.evalErrGate e (Sum.inr (a, b')) x = false →
          (if x ⟨0, hn⟩ then b'.val + 1 else a.val + 1) ≤
            C.maxOrErrorsTo e (Sum.inr (a, b')) := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro a b' hk hval
          have hkind : C.kind (Sum.inr (a, b')) = .orGate := rfl
          have heL : (pascalChildL Θ a b', Sum.inr (a, b')) ∈ C.edges :=
            (hmem_edges _ (a, b')).mpr (Or.inl rfl)
          have heR : (pascalChildR Θ a b', Sum.inr (a, b')) ∈ C.edges :=
            (hmem_edges _ (a, b')).mpr (Or.inr rfl)
          cases herr : e.err (Sum.inr (a, b')) with
          | none =>
              have hnot_or : ¬(C.evalErrGate e (Sum.inr (a, b')) x = true) := by simp [hval]
              rw [C.evalErrGate_or_of_none e hkind herr x] at hnot_or
              have hvL : C.evalErrGate e (pascalChildL Θ a b') x = false := by
                by_contra hnt
                exact hnot_or ⟨_, heL, Bool.not_eq_false _ |>.mp (fun hf => hnt hf)⟩
              have hvR : C.evalErrGate e (pascalChildR Θ a b') x = false := by
                by_contra hnt
                exact hnot_or ⟨_, heR, Bool.not_eq_false _ |>.mp (fun hf => hnt hf)⟩
              cases hx0 : x ⟨0, hn⟩
              · simp only [hx0, Bool.false_eq_true, ↓reduceIte]
                by_cases hb : b'.val = 0
                · simp only [pascalChildR, hb, ↓reduceDIte] at hvR
                  rw [hlitT, hx0] at hvR; exact Bool.noConfusion hvR
                · simp only [pascalChildR, hb, ↓reduceDIte] at hvR heR
                  have h1 := ih (a.val + (b'.val - 1)) (by omega) a ⟨b'.val - 1, by omega⟩ rfl hvR
                  simp only [hx0, Bool.false_eq_true, ↓reduceIte] at h1
                  exact Nat.le_trans h1 (C.maxOrErrorsTo_mono e heR).1
              · simp only [hx0, ↓reduceIte]
                by_cases ha : a.val = 0
                · simp only [pascalChildL, ha, ↓reduceDIte] at hvL
                  rw [hlitF, hx0] at hvL; exact Bool.noConfusion hvL
                · simp only [pascalChildL, ha, ↓reduceDIte] at hvL heL
                  have h1 := ih (a.val - 1 + b'.val) (by omega) ⟨a.val - 1, by omega⟩ b' rfl hvL
                  simp only [hx0, ↓reduceIte] at h1
                  exact Nat.le_trans h1 (C.maxOrErrorsTo_mono e heL).1
          | some u =>
              have huv : (u, Sum.inr (a, b')) ∈ C.edges := e.valid _ u herr
              have hval_u : C.evalErrGate e u x = false := by
                rw [← C.evalErrGate_of_some e herr]; exact hval
              have hstep : C.maxOrErrorsTo e u + 1 ≤ C.maxOrErrorsTo e (Sum.inr (a, b')) :=
                (C.maxOrErrorsTo_mono e huv).2 rfl (by simp [herr])
              rcases (hmem_edges u (a, b')).mp huv with rfl | rfl
              · by_cases ha : a.val = 0
                · simp only [pascalChildL, ha, ↓reduceDIte] at hval_u
                  rw [hlitF] at hval_u
                  simp only [hval_u, Bool.false_eq_true, ↓reduceIte, ha]
                  omega
                · simp only [pascalChildL, ha, ↓reduceDIte] at hval_u hstep
                  have h1 := ih (a.val - 1 + b'.val) (by omega)
                    ⟨a.val - 1, by omega⟩ b' rfl hval_u
                  cases hx0 : x ⟨0, hn⟩ <;>
                    simp only [hx0, Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;> omega
              · by_cases hb : b'.val = 0
                · simp only [pascalChildR, hb, ↓reduceDIte] at hval_u
                  rw [hlitT] at hval_u
                  have hx0 : x ⟨0, hn⟩ = true := by
                    cases hx : x ⟨0, hn⟩ <;> simp [hx] at hval_u ⊢
                  simp only [hx0, ↓reduceIte, hb]
                  omega
                · simp only [pascalChildR, hb, ↓reduceDIte] at hval_u hstep
                  have h1 := ih (a.val + (b'.val - 1)) (by omega)
                    a ⟨b'.val - 1, by omega⟩ rfl hval_u
                  cases hx0 : x ⟨0, hn⟩ <;>
                    simp only [hx0, Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;> omega
      by_contra hnot
      have hfls : C.evalErrGate e C.out x = false := Bool.eq_false_iff.mpr hnot
      have hgt := hgrid (Θ + Θ) ⟨Θ, Nat.lt_succ_self Θ⟩ ⟨Θ, Nat.lt_succ_self Θ⟩ rfl hfls
      change _ ≤ C.maxOrErrorsTo e C.out at hgt
      cases hx0 : x ⟨0, hn⟩ <;> simp only [hx0, Bool.false_eq_true, ↓reduceIte] at hgt <;> omega

/-- Compile a trimmed `DagProtocol` `Pt` for `KWGame f` into a reversed De Morgan `KSCircuit`
(`Section 3.4`, Proof of `Theorem 3.5`, Page 18). -/
noncomputable def trimmedDagToCircuit {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    {f : KSInput n → Bool}
    (Pt : DagProtocol (KWInputOne f) (KWInputZero f) (Fin n) V) (Θ : Nat) :
    KSCircuit n V where
  edges := Pt.edges.map ⟨Prod.swap, Prod.swap_injective⟩
  kind := fun v =>
    match Pt.kind v with
    | .alice => .orGate
    | .bob => .andGate
    | .out i =>
        let neg :=
          if h : ((Pt.withTheta Θ).rect v).Nonempty then
            !((Classical.choose h).1.1.1 i)
          else
            false
        .lit ⟨i, neg⟩
  out := Pt.rt
  rank := fun v => Pt.maxRank - Pt.rank v
  strict_dag := fun {u v} huv => by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Prod.exists, Prod.swap_prod_mk,
      Prod.mk.injEq] at huv
    rcases huv with ⟨a, b, hab, rfl, rfl⟩
    have h1 : Pt.rank a < Pt.rank b := Pt.strict_dag hab
    have h2 : Pt.rank b ≤ Pt.maxRank := Pt.rank_le_maxRank b
    omega
  lit_no_in := fun {u v} huv => by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Prod.exists, Prod.swap_prod_mk,
      Prod.mk.injEq] at huv
    rcases huv with ⟨a, b, hab, rfl, rfl⟩
    cases hk : Pt.kind a with
    | alice => simp [hk, KSGateKind.isLit]
    | bob => simp [hk, KSGateKind.isLit]
    | out o => exact absurd hab (Pt.out_no_out hk)
  gate_has_in := fun v hv => by
    have hno : (Pt.kind v).isOut = false := by
      cases hk : Pt.kind v <;> simp [hk, DagNodeKind.isOut, KSGateKind.isLit] at hv ⊢
    obtain ⟨w, hvw⟩ := Pt.nonOut_has_out v hno
    refine ⟨w, ?_⟩
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Prod.exists, Prod.swap_prod_mk]
    exact ⟨v, w, hvw, rfl⟩

/-- Edge-membership equivalence between `trimmedDagToCircuit Pt Θ` and `Pt`. -/
@[simp] theorem trimmedDagToCircuit_mem_edges {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    {f : KSInput n → Bool}
    (Pt : DagProtocol (KWInputOne f) (KWInputZero f) (Fin n) V) (Θ : Nat) {u v : V} :
    (u, v) ∈ (trimmedDagToCircuit Pt Θ).edges ↔ (v, u) ∈ Pt.edges := by
  simp only [trimmedDagToCircuit, Finset.mem_map, Function.Embedding.coeFn_mk, Prod.exists,
    Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨fun ⟨a, b, hab, h1, h2⟩ => h1 ▸ h2 ▸ hab, fun h => ⟨v, u, h, rfl, rfl⟩⟩

/-- In-neighbors in `trimmedDagToCircuit Pt Θ` equal out-neighbors in `Pt`. -/
theorem trimmedDagToCircuit_inNeighbors {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    {f : KSInput n → Bool}
    (Pt : DagProtocol (KWInputOne f) (KWInputZero f) (Fin n) V) (Θ : Nat) (v : V) :
    (trimmedDagToCircuit Pt Θ).inNeighbors v = Pt.outNeighbors v := by
  ext u
  rw [KSCircuit.mem_inNeighbors, DagProtocol.mem_outNeighbors, trimmedDagToCircuit_mem_edges]

/-- `heightTo` in `trimmedDagToCircuit Pt Θ` equals `heightFrom` in `Pt` at every vertex `v`. -/
theorem trimmedDagToCircuit_heightTo_eq_heightFrom {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    {f : KSInput n → Bool}
    (Pt : DagProtocol (KWInputOne f) (KWInputZero f) (Fin n) V) (Θ : Nat) (v : V) :
    (trimmedDagToCircuit Pt Θ).heightTo v = Pt.heightFrom v := by
  let C := trimmedDagToCircuit Pt Θ
  have hch : ∀ u : V, (v, u) ∈ Pt.edges → C.heightTo u = Pt.heightFrom u := fun u hvu => by
    have _ : Pt.maxRank - Pt.rank u < Pt.maxRank - Pt.rank v := Pt.maxRank_sub_lt hvu
    exact trimmedDagToCircuit_heightTo_eq_heightFrom Pt Θ u
  have hlhs : C.heightTo v = (C.inNeighbors v).attach.sup (fun u => C.heightTo u.1 + 1) := by
    rw [KSCircuit.heightTo]
  have hrhs : Pt.heightFrom v =
      (Pt.outNeighbors v).attach.sup (fun u => Pt.heightFrom u.1 + 1) := by
    rw [DagProtocol.heightFrom]
  rw [hlhs, hrhs]
  have hin : C.inNeighbors v = Pt.outNeighbors v := trimmedDagToCircuit_inNeighbors Pt Θ v
  apply le_antisymm
  · apply Finset.sup_le
    rintro ⟨u, hu⟩ _
    have hu' : u ∈ Pt.outNeighbors v := hin ▸ hu
    rw [hch u ((Pt.mem_outNeighbors).mp hu')]
    exact Finset.le_sup (f := fun w : {x // x ∈ Pt.outNeighbors v} => Pt.heightFrom w.1 + 1)
      (Finset.mem_attach _ ⟨u, hu'⟩)
  · apply Finset.sup_le
    rintro ⟨u, hu⟩ _
    have hu' : u ∈ C.inNeighbors v := hin.symm ▸ hu
    rw [← hch u ((Pt.mem_outNeighbors).mp hu)]
    exact Finset.le_sup (f := fun w : {x // x ∈ C.inNeighbors v} => C.heightTo w.1 + 1)
      (Finset.mem_attach _ ⟨u, hu'⟩)
termination_by Pt.maxRank - Pt.rank v

/-- Reversing a directed chain in `Pt` yields a directed chain in `trimmedDagToCircuit Pt Θ`. -/
theorem pt_isChain_reverse {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    {f : KSInput n → Bool}
    (Pt : DagProtocol (KWInputOne f) (KWInputZero f) (Fin n) V) (Θ : Nat) :
    ∀ (q : List V), Pt.IsChain q → (trimmedDagToCircuit Pt Θ).IsChain q.reverse
  | [], h => h
  | [_], _ => trivial
  | u :: v :: rest, ⟨huv, hrest⟩ => by
      let C := trimmedDagToCircuit Pt Θ
      have ih := pt_isChain_reverse Pt Θ (v :: rest) hrest
      have hne : (v :: rest).reverse ≠ [] := by simp
      have hlast : ((v :: rest).reverse).getLast hne = v := by simp
      have hvu : (((v :: rest).reverse).getLast hne, u) ∈ C.edges := by
        rw [hlast, trimmedDagToCircuit_mem_edges]
        exact huv
      simpa only [List.reverse_cons] using C.isChain_append_cons _ hne u [] ih hvu trivial

/-- Reversing a `Pt.IsRootToOutPath` yields a `(trimmedDagToCircuit Pt Θ).IsInputToOutPath`. -/
theorem pt_rootToOutPath_reverse {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    {f : KSInput n → Bool}
    (Pt : DagProtocol (KWInputOne f) (KWInputZero f) (Fin n) V) (Θ : Nat)
    {q : List V} (hq : Pt.IsRootToOutPath q) :
    (trimmedDagToCircuit Pt Θ).IsInputToOutPath q.reverse := by
  rcases hq with ⟨hne, hch, hhead, hout⟩
  have hr_ne : q.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
  refine ⟨hr_ne, pt_isChain_reverse Pt Θ q hch, ?_, ?_⟩
  · have hhd : q.reverse.head hr_ne = q.getLast hne := List.head_reverse hr_ne
    rw [hhd]
    dsimp [trimmedDagToCircuit]
    cases hk : Pt.kind (q.getLast hne) <;> simp [hk, DagNodeKind.isOut, KSGateKind.isLit] at hout ⊢
  · have hlst : q.reverse.getLast hr_ne = q.head hne := List.getLast_reverse hr_ne
    rw [hlst]
    exact hhead

/-- Lift an Alice protocol error `ξA : DagErrorA Pt` to `(ξA, *_B)` on `trimmedDagToCircuit Pt Θ`. -/
def dagErrAToCircuit {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    {f : KSInput n → Bool}
    (Pt : DagProtocol (KWInputOne f) (KWInputZero f) (Fin n) V) (Θ : Nat)
    (ξA : DagErrorA Pt) : KSErrorPattern (trimmedDagToCircuit Pt Θ) where
  err := fun v => if (Pt.kind v).isAlice then ξA.err v else none
  valid := fun v u h => by
    split at h
    · rw [trimmedDagToCircuit_mem_edges]
      exact (ξA.valid v u h).2
    · exact nomatch h

/-- Lift a Bob protocol error `ξB : DagErrorB Pt` to `(*_A, ξB)` on `trimmedDagToCircuit Pt Θ`. -/
def dagErrBToCircuit {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    {f : KSInput n → Bool}
    (Pt : DagProtocol (KWInputOne f) (KWInputZero f) (Fin n) V) (Θ : Nat)
    (ξB : DagErrorB Pt) : KSErrorPattern (trimmedDagToCircuit Pt Θ) where
  err := fun v => if (Pt.kind v).isBob then ξB.err v else none
  valid := fun v u h => by
    split at h
    · rw [trimmedDagToCircuit_mem_edges]
      exact (ξB.valid v u h).2
    · exact nomatch h

/-- Underlying `DagErrorA Pt` extracted from the `∨`-part of a circuit error pattern `e`. -/
def rawCircuitErrToDagA {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    {f : KSInput n → Bool}
    (Pt : DagProtocol (KWInputOne f) (KWInputZero f) (Fin n) V) (Θ : Nat)
    (e : KSErrorPattern (trimmedDagToCircuit Pt Θ)) : DagErrorA Pt where
  err := fun v => if (Pt.kind v).isAlice then e.err v else none
  valid := fun v w h => by
    split at h
    · next hk =>
        have hk' : Pt.kind v = .alice := by
          cases hkv : Pt.kind v <;> simp [hkv, DagNodeKind.isAlice] at hk ⊢
        exact ⟨hk', (trimmedDagToCircuit_mem_edges Pt Θ).mp (e.valid v w h)⟩
    · exact nomatch h

/-- Map the `∨`-part of a circuit error `e ∈ E_Θ(C)` to `DagErrorA Pt` in `Pt.XiThetaA Θ`. -/
def circuitErrToDagA {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    {f : KSInput n → Bool}
    (Pt : DagProtocol (KWInputOne f) (KWInputZero f) (Fin n) V) (Θ : Nat)
    (e : KSErrorPattern (trimmedDagToCircuit Pt Θ))
    (he : (trimmedDagToCircuit Pt Θ).InETheta Θ e) : Pt.XiThetaA Θ :=
  ⟨rawCircuitErrToDagA Pt Θ e, fun q hq => by
    have hrev := (he q.reverse (pt_rootToOutPath_reverse Pt Θ hq)).1
    unfold KSCircuit.countOrErrors at hrev
    rw [List.countP_reverse] at hrev
    have heq : Pt.countErrorsA (rawCircuitErrToDagA Pt Θ e) q =
        q.countP (fun v => ((trimmedDagToCircuit Pt Θ).kind v).isOr && (e.err v).isSome) := by
      unfold DagProtocol.countErrorsA rawCircuitErrToDagA
      congr 1; funext v
      dsimp [trimmedDagToCircuit]
      cases hk : Pt.kind v <;> simp [hk, DagNodeKind.isAlice, KSGateKind.isOr]
    omega⟩

/-- Underlying `DagErrorB Pt` extracted from the `∧`-part of a circuit error pattern `e`. -/
def rawCircuitErrToDagB {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    {f : KSInput n → Bool}
    (Pt : DagProtocol (KWInputOne f) (KWInputZero f) (Fin n) V) (Θ : Nat)
    (e : KSErrorPattern (trimmedDagToCircuit Pt Θ)) : DagErrorB Pt where
  err := fun v => if (Pt.kind v).isBob then e.err v else none
  valid := fun v w h => by
    split at h
    · next hk =>
        have hk' : Pt.kind v = .bob := by
          cases hkv : Pt.kind v <;> simp [hkv, DagNodeKind.isBob] at hk ⊢
        exact ⟨hk', (trimmedDagToCircuit_mem_edges Pt Θ).mp (e.valid v w h)⟩
    · exact nomatch h

/-- Map the `∧`-part of a circuit error `e ∈ E_Θ(C)` to `DagErrorB Pt` in `Pt.XiThetaB Θ`. -/
def circuitErrToDagB {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    {f : KSInput n → Bool}
    (Pt : DagProtocol (KWInputOne f) (KWInputZero f) (Fin n) V) (Θ : Nat)
    (e : KSErrorPattern (trimmedDagToCircuit Pt Θ))
    (he : (trimmedDagToCircuit Pt Θ).InETheta Θ e) : Pt.XiThetaB Θ :=
  ⟨rawCircuitErrToDagB Pt Θ e, fun q hq => by
    have hrev := (he q.reverse (pt_rootToOutPath_reverse Pt Θ hq)).2
    unfold KSCircuit.countAndErrors at hrev
    rw [List.countP_reverse] at hrev
    have heq : Pt.countErrorsB (rawCircuitErrToDagB Pt Θ e) q =
        q.countP (fun v => ((trimmedDagToCircuit Pt Θ).kind v).isAnd && (e.err v).isSome) := by
      unfold DagProtocol.countErrorsB rawCircuitErrToDagB
      congr 1; funext v
      dsimp [trimmedDagToCircuit]
      cases hk : Pt.kind v <;> simp [hk, DagNodeKind.isBob, KSGateKind.isAnd]
    omega⟩

/-- Inductive invariant `Equation (6)` of `Theorem 3.5` (KS '25 Section 3.4, Pages 18–19):
if `Pt` has no empty edges and solves `KWGame f` with rectangular correctness despite `Ξ_Θ(Pt)`,
then for every vertex `u` and every `((x, ξA), (y, ξB)) ∈ R_{Θ, u}`,
`f_{C, (ξA, *_B), u}(x) = 1` and `f_{C, (*_A, ξB), u}(y) = 0`. -/
theorem trimmedDagToCircuit_eq6 {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    {f : KSInput n → Bool}
    (Pt : DagProtocol (KWInputOne f) (KWInputZero f) (Fin n) V) {Θ : Nat}
    (hno_empty : ∀ e ∈ Pt.edges, ¬Pt.IsEmptyEdge Θ e)
    (hrc : Pt.RectangularCorrectDespiteTheta (KWGame f) Θ) (u : V) :
    let C := trimmedDagToCircuit Pt Θ
    ∀ {x : KWInputOne f} {ξA : Pt.XiThetaA Θ} {y : KWInputZero f} {ξB : Pt.XiThetaB Θ},
      ((x, ξA), (y, ξB)) ∈ (Pt.withTheta Θ).rect u →
        C.evalErrGate (dagErrAToCircuit Pt Θ ξA.1) u x.1 = true ∧
        C.evalErrGate (dagErrBToCircuit Pt Θ ξB.1) u y.1 = false := by
  dsimp only
  let C := trimmedDagToCircuit Pt Θ
  induction hr : C.rank u using Nat.strong_induction_on generalizing u with
  | h k ih =>
    intro x ξA y ξB hmem
    have hne_u : ((Pt.withTheta Θ).rect u).Nonempty := ⟨((x, ξA), (y, ξB)), hmem⟩
    have heq4 : ∀ v : V, (u, v) ∈ Pt.edges →
        ∃ p ∈ (Pt.withTheta Θ).rect u, (Pt.withTheta Θ).msg u p.1 p.2 = v := by
      intro v huv
      by_contra hnot
      push Not at hnot
      exact hno_empty (u, v) huv ⟨huv, hne_u, hnot⟩
    rcases hku : Pt.kind u with _ | _ | i
    · -- `u ∈ V_A` (`C.kind u = .orGate`)
      have hcu : C.kind u = .orGate := by simp [C, trimmedDagToCircuit, hku]
      constructor
      · -- Show `f_{C, (ξA, *_B), u}(x) = 1`
        have herrA : (dagErrAToCircuit Pt Θ ξA.1).err u = ξA.1.err u := by
          simp [dagErrAToCircuit, hku, DagNodeKind.isAlice]
        cases hξu : ξA.1.err u with
        | some v =>
            have huv : (u, v) ∈ Pt.edges := (ξA.1.valid u v hξu).2
            have hvu : (v, u) ∈ C.edges := (trimmedDagToCircuit_mem_edges Pt Θ).mpr huv
            have hlt : C.rank v < k := hr ▸ C.strict_dag hvu
            have hmsg : (Pt.withTheta Θ).msg u (x, ξA) (y, ξB) = v := by
              unfold DagProtocol.withTheta DagProtocol.withError DagProtocol.msg
              simp [hku, hξu]
            have hmem_v := (Pt.withTheta Θ).step_mem_rect huv hmem hmsg
            rw [C.evalErrGate_of_some _ (herrA.trans hξu)]
            exact (ih (C.rank v) hlt v rfl hmem_v).1
        | none =>
            rw [C.evalErrGate_or_of_none _ hcu (herrA.trans hξu)]
            let v := (Pt.withTheta Θ).msg u (x, ξA) (y, ξB)
            have huv : (u, v) ∈ Pt.edges := by
              have hno : (Pt.kind u).isOut = false := by simp [hku, DagNodeKind.isOut]
              exact (Pt.withTheta Θ).msg_mem_edges hno (x, ξA) (y, ξB)
            have hvu : (v, u) ∈ C.edges := (trimmedDagToCircuit_mem_edges Pt Θ).mpr huv
            have hlt : C.rank v < k := hr ▸ C.strict_dag hvu
            have hmem_v := (Pt.withTheta Θ).step_mem_rect huv hmem rfl
            exact ⟨v, hvu, (ih (C.rank v) hlt v rfl hmem_v).1⟩
      · -- Show `f_{C, (*_A, ξB), u}(y) = 0` using `Equation (7)` (`(R_{Θ, u})_B ⊆ ⋂_v (R_{Θ, v})_B`)
        have herrB : (dagErrBToCircuit Pt Θ ξB.1).err u = none := by
          simp [dagErrBToCircuit, hku, DagNodeKind.isBob]
        by_contra hnot_f
        have htru : C.evalErrGate (dagErrBToCircuit Pt Θ ξB.1) u y.1 = true :=
          Bool.not_eq_false _ |>.mp (fun hf => hnot_f hf)
        rw [C.evalErrGate_or_of_none _ hcu herrB] at htru
        rcases htru with ⟨v, hvu, hv_true⟩
        have huv : (u, v) ∈ Pt.edges := (trimmedDagToCircuit_mem_edges Pt Θ).mp hvu
        have hlt : C.rank v < k := hr ▸ C.strict_dag hvu
        obtain ⟨⟨⟨x', ξA'⟩, ⟨y', ξB'⟩⟩, hp_mem, hp_msg⟩ := heq4 v huv
        have hproj_u := ((Pt.withTheta Θ).mem_rect_iff_proj u (x, ξA) (y, ξB)).mp hmem
        have hproj_p := ((Pt.withTheta Θ).mem_rect_iff_proj u (x', ξA') (y', ξB')).mp hp_mem
        have hcross : ((x', ξA'), (y, ξB)) ∈ (Pt.withTheta Θ).rect u :=
          ((Pt.withTheta Θ).mem_rect_iff_proj u (x', ξA') (y, ξB)).mpr ⟨hproj_p.1, hproj_u.2⟩
        have hmsg_cross : (Pt.withTheta Θ).msg u (x', ξA') (y, ξB) = v := by
          unfold DagProtocol.withTheta DagProtocol.withError DagProtocol.msg at hp_msg ⊢
          simpa [hku] using hp_msg
        have hmem_v := (Pt.withTheta Θ).step_mem_rect huv hcross hmsg_cross
        have hv_false := (ih (C.rank v) hlt v rfl hmem_v).2
        rw [hv_false] at hv_true
        exact Bool.noConfusion hv_true
    · -- `u ∈ V_B` (`C.kind u = .andGate`)
      have hcu : C.kind u = .andGate := by simp [C, trimmedDagToCircuit, hku]
      constructor
      · -- Show `f_{C, (ξA, *_B), u}(x) = 1` using `(R_{Θ, u})_A ⊆ ⋂_v (R_{Θ, v})_A`
        have herrA : (dagErrAToCircuit Pt Θ ξA.1).err u = none := by
          simp [dagErrAToCircuit, hku, DagNodeKind.isAlice]
        rw [C.evalErrGate_and_of_none _ hcu herrA]
        intro v hvu
        have huv : (u, v) ∈ Pt.edges := (trimmedDagToCircuit_mem_edges Pt Θ).mp hvu
        have hlt : C.rank v < k := hr ▸ C.strict_dag hvu
        obtain ⟨⟨⟨x', ξA'⟩, ⟨y', ξB'⟩⟩, hp_mem, hp_msg⟩ := heq4 v huv
        have hproj_u := ((Pt.withTheta Θ).mem_rect_iff_proj u (x, ξA) (y, ξB)).mp hmem
        have hproj_p := ((Pt.withTheta Θ).mem_rect_iff_proj u (x', ξA') (y', ξB')).mp hp_mem
        have hcross : ((x, ξA), (y', ξB')) ∈ (Pt.withTheta Θ).rect u :=
          ((Pt.withTheta Θ).mem_rect_iff_proj u (x, ξA) (y', ξB')).mpr ⟨hproj_u.1, hproj_p.2⟩
        have hmsg_cross : (Pt.withTheta Θ).msg u (x, ξA) (y', ξB') = v := by
          unfold DagProtocol.withTheta DagProtocol.withError DagProtocol.msg at hp_msg ⊢
          simpa [hku] using hp_msg
        have hmem_v := (Pt.withTheta Θ).step_mem_rect huv hcross hmsg_cross
        exact (ih (C.rank v) hlt v rfl hmem_v).1
      · -- Show `f_{C, (*_A, ξB), u}(y) = 0`
        have herrB : (dagErrBToCircuit Pt Θ ξB.1).err u = ξB.1.err u := by
          simp [dagErrBToCircuit, hku, DagNodeKind.isBob]
        cases hξu : ξB.1.err u with
        | some v =>
            have huv : (u, v) ∈ Pt.edges := (ξB.1.valid u v hξu).2
            have hvu : (v, u) ∈ C.edges := (trimmedDagToCircuit_mem_edges Pt Θ).mpr huv
            have hlt : C.rank v < k := hr ▸ C.strict_dag hvu
            have hmsg : (Pt.withTheta Θ).msg u (x, ξA) (y, ξB) = v := by
              unfold DagProtocol.withTheta DagProtocol.withError DagProtocol.msg
              simp [hku, hξu]
            have hmem_v := (Pt.withTheta Θ).step_mem_rect huv hmem hmsg
            rw [C.evalErrGate_of_some _ (herrB.trans hξu)]
            exact (ih (C.rank v) hlt v rfl hmem_v).2
        | none =>
            by_contra hnot_f
            have htru : C.evalErrGate (dagErrBToCircuit Pt Θ ξB.1) u y.1 = true :=
              Bool.not_eq_false _ |>.mp (fun hf => hnot_f hf)
            rw [C.evalErrGate_and_of_none _ hcu (herrB.trans hξu)] at htru
            let v := (Pt.withTheta Θ).msg u (x, ξA) (y, ξB)
            have huv : (u, v) ∈ Pt.edges := by
              have hno : (Pt.kind u).isOut = false := by simp [hku, DagNodeKind.isOut]
              exact (Pt.withTheta Θ).msg_mem_edges hno (x, ξA) (y, ξB)
            have hvu : (v, u) ∈ C.edges := (trimmedDagToCircuit_mem_edges Pt Θ).mpr huv
            have hlt : C.rank v < k := hr ▸ C.strict_dag hvu
            have hmem_v := (Pt.withTheta Θ).step_mem_rect huv hmem rfl
            have hv_false := (ih (C.rank v) hlt v rfl hmem_v).2
            have hv_true := htru v hvu
            rw [hv_false] at hv_true
            exact Bool.noConfusion hv_true
    · -- Base case: `u ∈ V_O` (`Pt.kind u = .out i`)
      let p₀ := Classical.choose hne_u
      have hp₀ : p₀ ∈ (Pt.withTheta Θ).rect u := Classical.choose_spec hne_u
      have hcu : C.kind u = .lit ⟨i, !(p₀.1.1.1 i)⟩ := by
        simp [C, trimmedDagToCircuit, hku, hne_u, p₀]
      rw [C.evalErrGate_lit _ hcu, C.evalErrGate_lit _ hcu]
      rcases p₀ with ⟨⟨x₀, ξA₀⟩, ⟨y₀, ξB₀⟩⟩
      have hproj_u := ((Pt.withTheta Θ).mem_rect_iff_proj u (x, ξA) (y, ξB)).mp hmem
      have hproj_0 := ((Pt.withTheta Θ).mem_rect_iff_proj u (x₀, ξA₀) (y₀, ξB₀)).mp hp₀
      have h1 : ((x, ξA), (y₀, ξB₀)) ∈ (Pt.withTheta Θ).rect u :=
        ((Pt.withTheta Θ).mem_rect_iff_proj u _ _).mpr ⟨hproj_u.1, hproj_0.2⟩
      have h2 : ((x₀, ξA₀), (y, ξB)) ∈ (Pt.withTheta Θ).rect u :=
        ((Pt.withTheta Θ).mem_rect_iff_proj u _ _).mpr ⟨hproj_0.1, hproj_u.2⟩
      have hkw0 : x₀.1 i ≠ y₀.1 i := hrc u i hku hp₀
      have hkw1 : x.1 i ≠ y₀.1 i := hrc u i hku h1
      have hkw2 : x₀.1 i ≠ y.1 i := hrc u i hku h2
      unfold KSLit.eval
      dsimp
      revert hkw0 hkw1 hkw2
      cases x₀.1 i <;> cases y₀.1 i <;> cases x.1 i <;> cases y.1 i <;> decide

/-- **`Theorem 3.5` for Non-Constant `f` (`ks25_theorem_3_5_nonconstant`, KS '25 Section 3.4):**
For any non-constant `f : KSInput n → Bool` and any `DagProtocol` `P` solving `KWGame f` with
rectangular correctness despite `Ξ_Θ(P)`, `C = trimmedDagToCircuit (trimAllEmptyEdges P Θ) Θ` on
the *same* vertex type `V` satisfies `C.size = P.size`, `C.depth ≤ P.depth`,
`C.maxFanIn ≤ P.maxOutDeg`, and `C.ComputesDespiteETheta f Θ`. -/
theorem ks25_theorem_3_5_nonconstant {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
    {f : KSInput n → Bool}
    (hx1 : ∃ x : KSInput n, f x = true) (hy0 : ∃ y : KSInput n, f y = false)
    (P : DagProtocol (KWInputOne f) (KWInputZero f) (Fin n) V) {Θ : Nat}
    (hrc : P.RectangularCorrectDespiteTheta (KWGame f) Θ) :
    let Pt := trimAllEmptyEdges P Θ
    let C := trimmedDagToCircuit Pt Θ
    C.size = P.size ∧
    C.depth ≤ P.depth ∧
    C.maxFanIn ≤ P.maxOutDeg ∧
    C.ComputesDespiteETheta f Θ := by
  dsimp only
  let Pt := trimAllEmptyEdges P Θ
  let C := trimmedDagToCircuit Pt Θ
  have ⟨_, _, _, hsize, hdepth, hdeg, hno_empty, hrc_t⟩ := ks25_trim_all_empty_edges P hrc
  change Pt.depth ≤ P.depth at hdepth
  change Pt.maxOutDeg ≤ P.maxOutDeg at hdeg
  refine ⟨hsize, ?_, ?_, ?_⟩
  · have hcd : C.depth = Pt.depth :=
      trimmedDagToCircuit_heightTo_eq_heightFrom Pt Θ Pt.rt
    exact hcd ▸ hdepth
  · have hcf : C.maxFanIn = Pt.maxOutDeg := by
      unfold KSCircuit.maxFanIn DagProtocol.maxOutDeg
      congr 1; funext v
      exact congrArg Finset.card (trimmedDagToCircuit_inNeighbors Pt Θ v)
    exact hcf ▸ hdeg
  · obtain ⟨x₀_val, hx₀⟩ := hx1
    obtain ⟨y₀_val, hy₀⟩ := hy0
    let x₀ : KWInputOne f := ⟨x₀_val, hx₀⟩
    let y₀ : KWInputZero f := ⟨y₀_val, hy₀⟩
    intro e he z
    let ξA := circuitErrToDagA Pt Θ e he
    let ξB := circuitErrToDagB Pt Θ e he
    have hor_eq : dagErrAToCircuit Pt Θ ξA.1 = e.orPart := by
      apply KSErrorPattern.ext
      intro v
      have hkind_or : ((trimmedDagToCircuit Pt Θ).kind v).isOr = (Pt.kind v).isAlice := by
        dsimp [trimmedDagToCircuit]
        rcases hk : Pt.kind v with _ | _ | i <;> simp [hk, DagNodeKind.isAlice, KSGateKind.isOr]
      change (if (Pt.kind v).isAlice then if (Pt.kind v).isAlice then e.err v else none else none) =
        (if ((trimmedDagToCircuit Pt Θ).kind v).isOr then e.err v else none)
      rw [hkind_or]
      cases (Pt.kind v).isAlice <;> rfl
    have hand_eq : dagErrBToCircuit Pt Θ ξB.1 = e.andPart := by
      apply KSErrorPattern.ext
      intro v
      have hkind_and : ((trimmedDagToCircuit Pt Θ).kind v).isAnd = (Pt.kind v).isBob := by
        dsimp [trimmedDagToCircuit]
        rcases hk : Pt.kind v with _ | _ | i <;> simp [hk, DagNodeKind.isBob, KSGateKind.isAnd]
      change (if (Pt.kind v).isBob then if (Pt.kind v).isBob then e.err v else none else none) =
        (if ((trimmedDagToCircuit Pt Θ).kind v).isAnd then e.err v else none)
      rw [hkind_and]
      cases (Pt.kind v).isBob <;> rfl
    cases hfz : f z
    · -- `f z = false`
      let y : KWInputZero f := ⟨z, hfz⟩
      have hrt_mem : ((x₀, ξA), (y, ξB)) ∈ (Pt.withTheta Θ).rect Pt.rt := by
        show ((x₀, ξA), (y, ξB)) ∈ (Pt.withTheta Θ).rect (Pt.withTheta Θ).rt
        simp
      have h0 := (trimmedDagToCircuit_eq6 Pt hno_empty hrc_t Pt.rt hrt_mem).2
      rw [hand_eq] at h0
      exact C.evalErrGate_andPart_ge e Pt.rt z h0
    · -- `f z = true`
      let x : KWInputOne f := ⟨z, hfz⟩
      have hrt_mem : ((x, ξA), (y₀, ξB)) ∈ (Pt.withTheta Θ).rect Pt.rt := by
        show ((x, ξA), (y₀, ξB)) ∈ (Pt.withTheta Θ).rect (Pt.withTheta Θ).rt
        simp
      have h1 := (trimmedDagToCircuit_eq6 Pt hno_empty hrc_t Pt.rt hrt_mem).1
      rw [hor_eq] at h1
      exact C.evalErrGate_orPart_le e Pt.rt z h1

/-- **`Theorem 3.5` for General `f` (`ks25_theorem_3_5`, KS '25 Section 3.4, Page 17):**
For any `n ≥ 1`, any `f : KSInput n → Bool` (non-constant or constant), and any `DagProtocol` `P`
solving `KWGame f` with rectangular correctness despite `Ξ_Θ(P)`, there exists a De Morgan circuit
`C` computing `f` despite `E_Θ(C)` with `C.size ≤ max P.size ((Θ + 1)^2 + 2)`,
`C.depth ≤ max P.depth (2 * Θ + 2)`, and `C.maxFanIn ≤ max P.maxOutDeg 2`. -/
theorem ks25_theorem_3_5 {n : Nat} (hn : 0 < n) {V : Type} [Fintype V] [DecidableEq V]
    {f : KSInput n → Bool}
    (P : DagProtocol (KWInputOne f) (KWInputZero f) (Fin n) V) {Θ : Nat}
    (hrc : P.RectangularCorrectDespiteTheta (KWGame f) Θ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (C : KSCircuit n W),
      C.size ≤ max P.size ((Θ + 1) ^ 2 + 2) ∧
      C.depth ≤ max P.depth (2 * Θ + 2) ∧
      C.maxFanIn ≤ max P.maxOutDeg 2 ∧
      C.ComputesDespiteETheta f Θ := by
  by_cases hx1 : ∃ x : KSInput n, f x = true
  · by_cases hy0 : ∃ y : KSInput n, f y = false
    · have ⟨hs, hd, hf, hc⟩ := ks25_theorem_3_5_nonconstant hx1 hy0 P hrc
      refine ⟨V, inferInstance, inferInstance,
        trimmedDagToCircuit (trimAllEmptyEdges P Θ) Θ, ?_, ?_, ?_, hc⟩ <;> omega
    · push Not at hy0
      have hall_true : ∀ z : KSInput n, f z = true := fun z =>
        Bool.not_eq_false _ |>.mp (hy0 z)
      have hfeq : f = (fun _ => true) := funext hall_true
      subst hfeq
      have ⟨hs, hd, hf, hc⟩ := pascalConstantCircuit_spec hn true Θ
      refine ⟨PascalV Θ, inferInstance, inferInstance, pascalConstantCircuit hn true Θ,
        ?_, ?_, ?_, hc⟩ <;> omega
  · push Not at hx1
    have hall_false : ∀ z : KSInput n, f z = false := fun z =>
      Bool.eq_false_iff.mpr (hx1 z)
    have hfeq : f = (fun _ => false) := funext hall_false
    subst hfeq
    have ⟨hs, hd, hf, hc⟩ := pascalConstantCircuit_spec hn false Θ
    refine ⟨PascalV Θ, inferInstance, inferInstance, pascalConstantCircuit hn false Θ,
      ?_, ?_, ?_, hc⟩ <;> omega

/-- At threshold `Θ = 0`, any vertex `u` reachable from `P.rt` receives zero corruptions from
`Ξ_0(P)`, so `(P.withTheta 0).msg u` agrees with `P.msg u`. -/
theorem withTheta_zero_msg_of_reaches {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) {u : V} (hreach : P.Reaches P.rt u)
    (x : X) (ξA : P.XiThetaA 0) (y : Y) (ξB : P.XiThetaB 0) :
    (P.withTheta 0).msg u (x, ξA) (y, ξB) = P.msg u x y := by
  obtain ⟨W, hne, hch, hrt, hlast⟩ := hreach
  obtain ⟨tail, hfull⟩ := P.extend_chain_to_rootToOutPath hne hch hrt
  have hu_mem : u ∈ W ++ tail := List.mem_append_left _ (hlast ▸ List.getLast_mem hne)
  unfold DagProtocol.withTheta DagProtocol.withError DagProtocol.msg
  rcases hku : P.kind u with _ | _ | o
  · have h0 : P.countErrorsA ξA.1 (W ++ tail) = 0 := Nat.eq_zero_of_le_zero (ξA.2 _ hfull)
    have hfalse := List.countP_eq_zero.mp h0 u hu_mem
    cases he : ξA.1.err u with
    | none => simp [hku, he]
    | some w => simp [hku, DagNodeKind.isAlice, he] at hfalse
  · have h0 : P.countErrorsB ξB.1 (W ++ tail) = 0 := Nat.eq_zero_of_le_zero (ξB.2 _ hfull)
    have hfalse := List.countP_eq_zero.mp h0 u hu_mem
    cases he : ξB.1.err u with
    | none => simp [hku, he]
    | some w => simp [hku, DagNodeKind.isBob, he] at hfalse
  · simp [hku]

/-- At threshold `Θ = 0`, `((x, ξA), (y, ξB)) ∈ (P.withTheta 0).rect v` implies `P.Reaches P.rt v`
and `(x, y) ∈ P.rect v`. -/
theorem rect_withTheta_zero_implies_rect {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (v : V) :
    ∀ {x : X} {ξA : P.XiThetaA 0} {y : Y} {ξB : P.XiThetaB 0},
      ((x, ξA), (y, ξB)) ∈ (P.withTheta 0).rect v →
        P.Reaches P.rt v ∧ (x, y) ∈ P.rect v := by
  induction hr : P.rank v using Nat.strong_induction_on generalizing v with
  | h k ih =>
    intro x ξA y ξB hmem
    by_cases hrt : v = P.rt
    · subst hrt
      exact ⟨P.reaches_refl P.rt, by simp⟩
    · have hrt' : v ≠ (P.withTheta 0).rt := hrt
      have hproj := ((P.withTheta 0).mem_rect_iff_proj v (x, ξA) (y, ξB)).mp hmem
      obtain ⟨u₁, ⟨y₁, ξB₁⟩, hu₁v, hmem₁, hmsg₁⟩ :=
        (P.withTheta 0).observation_3_2_alice hrt' hproj.1
      obtain ⟨u₂, ⟨x₂, ξA₂⟩, hu₂v, hmem₂, hmsg₂⟩ :=
        (P.withTheta 0).observation_3_2_bob hrt' hproj.2
      have hk₁ : P.rank u₁ < k := hr ▸ P.strict_dag hu₁v
      have hk₂ : P.rank u₂ < k := hr ▸ P.strict_dag hu₂v
      have ⟨hreach₁, hrect₁⟩ := ih (P.rank u₁) hk₁ u₁ rfl hmem₁
      have ⟨hreach₂, hrect₂⟩ := ih (P.rank u₂) hk₂ u₂ rfl hmem₂
      have hm₁ : P.msg u₁ x y₁ = v := by
        rw [← withTheta_zero_msg_of_reaches P hreach₁ x ξA y₁ ξB₁]; exact hmsg₁
      have hm₂ : P.msg u₂ x₂ y = v := by
        rw [← withTheta_zero_msg_of_reaches P hreach₂ x₂ ξA₂ y ξB]; exact hmsg₂
      have hs₁ := P.step_mem_rect hu₁v hrect₁ hm₁
      have hs₂ := P.step_mem_rect hu₂v hrect₂ hm₂
      obtain ⟨W₁, hne₁, hch₁, hrt₁, hlast₁⟩ := hreach₁
      have hreach_v : P.Reaches P.rt v :=
        ⟨W₁ ++ [v], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
         P.isChain_append_cons W₁ hne₁ v [] hch₁ (hlast₁ ▸ hu₁v) trivial,
         by rw [List.head_append_of_ne_nil hne₁]; exact hrt₁,
         by simp⟩
      exact ⟨hreach_v, (P.mem_rect_iff_proj v x y).mpr ⟨⟨y₁, hs₁⟩, ⟨x₂, hs₂⟩⟩⟩

/-- **`Theorem 3.4(2)` (`ks25_theorem_3_4_part2`, Razborov 1995 / Sokolov 2017 / KS '25 Sec. 3.2):**
Specializing `Theorem 3.5` to `Θ = 0`: any `DagProtocol` `P` solving `KWGame f` with rectangular
correctness compiles to a De Morgan circuit `C` computing `f` (with `C.size ≤ P.size` and
`C.depth ≤ P.depth` whenever `f` is non-constant, and `≤ max P.size 3` in general). -/
theorem ks25_theorem_3_4_part2 {n : Nat} (hn : 0 < n) {V : Type} [Fintype V] [DecidableEq V]
    {f : KSInput n → Bool}
    (P : DagProtocol (KWInputOne f) (KWInputZero f) (Fin n) V)
    (hrc : P.RectangularCorrect (KWGame f)) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (C : KSCircuit n W),
      C.size ≤ max P.size 3 ∧
      C.depth ≤ max P.depth 2 ∧
      C.maxFanIn ≤ max P.maxOutDeg 2 ∧
      C.Computes f := by
  have hrc0 : P.RectangularCorrectDespiteTheta (KWGame f) 0 := fun v i hv _ _ hmem =>
    hrc v i hv (rect_withTheta_zero_implies_rect P v hmem).2
  obtain ⟨W, hfin, hdec, C, hs, hd, hf, hc⟩ := ks25_theorem_3_5 hn (Θ := 0) P hrc0
  exact ⟨W, hfin, hdec, C, by simpa using hs, by simpa using hd, hf,
    C.computes_of_computesDespiteETheta hc⟩


end PNP.KS25DagTrimmingCore
