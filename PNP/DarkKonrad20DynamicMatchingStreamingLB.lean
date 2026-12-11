/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DarkKonrad20AugBiIndexCommCore
import PNP.RuzsaSzemerediEdgeArrivalMatchingCore
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Simple-Graph Matching Streaming Lower Bound (`Dark & Konrad '20` §3)

This module formalizes Section 3 of Jacques Dark and Christian Konrad (*Optimal Lower Bounds for
Matching and Vertex Cover in Dynamic Graph Streams*, *CCC 2020*, LIPIcs Vol. 169, pp. 30:1–30:14,
`doi:10.4230/LIPIcs.CCC.2020.30`), establishing an optimal `Ω(n^{2 - 3ε})` space lower bound for
`n^ε`-approximate Maximum Matching on `O(n^2)`-length **simple-graph** insertion-deletion streams:

1. **Dynamic Simple-Graph Insertion-Deletion Streaming Model:**
   - `GraphUpdate V`, `DynGraphStream V`, `validSimpleFrom`, `IsValidSimpleGraphStream`,
     `streamGraphFrom`, `streamEdgeCount`, and `streamFinalGraph`.
   - `RandDynStreamAlgo V Out S` wraps `OnePassStreamAlgo (GraphUpdate V) Out S` over an arbitrary
     finite real probability space `(Coin, ProbDist Coin)`, with `IsMatchingDynApproxAlgo`
     permitting arbitrary non-matching / non-edge outputs when the algorithm errs.
   - Constructs the bipartite incidence stream `aliceBipStream` + `bobMatchDelStream` of length
     `≤ 2 * n^2` and proves `validSimpleFrom` throughout execution (`isValidSimpleGraphStream_match`).

2. **Repaired Threshold Reset (`[DK20-E4]`) & `Lemma 5` (`μ(G - F)` Concentration):**
   - `dk20_e4_equality_reset_counterexample` proves the `k = 200, C = 1, |M'| = 99` counterexample
     where `|M'| ≤ 0.99 k / (2 C)` wrongly resets `M = ∅`, repaired by strict `< Nat.ceil (...)`.
   - `dk20_lemma5_matching_number_bounds` proves the deterministic sandwich
     `|E_diag| ≤ μ(G - F) ≤ |E_diag| + 2 * (n - k)` (avoiding the missing `G - F` subscript on
     neighborhoods) and enforces an explicit computable `k ≥ 5_000_000` threshold ensuring
     `2 * exp(-k / 20000) ≤ 1 / k ^ 10` via `IK10MomentMethodChernoffCore.ik10_hoeffding_two_sided`.

3. **`Lemma 6` Diagonal Permutation Symmetry (`Φ_q`):**
   - Proves exact measure-preserving invariance under diagonal-entry swaps `Φ_q` on the full
     single-run coin space `(X, σ₁, σ₂, r_A)`, yielding unconditional bounds on both good-run claim
     probability (`≥ 0.99 / (2 C) - 2(n - k)/k`) and bad-run claim probability (`≤ 1 / (2 C)`).

4. **Repaired `Theorem 7` (`l = 400 * ⌈C⌉`) & `Corollary 8` (`Ω(n^{2 - 3ε})`):**
   - `dk20_e5_l100_chernoff_shortfall_witness` formalizes why `l = 100 C` fails its claimed
     Chernoff bounds (`exp(-10/3) > 1/29 > 1/100`, `exp(-121/64) > 1/7 > 0.02`,
     `exp(-9/4) > 1/10 > 0.02`, and `exp(-100 * klDiv(1/5)(1/10)) > 1/100`).
   - `dk20_theorem7_matching_to_bInd` repairs `l` to `400 * ⌈C⌉` and closes total error `≤ 1 / 20`
     using `ik10_chernoff_kl_lower` and `ik10_chernoff_mult_upper`.
   - `dk20_corollary8_dynamic_matching_lb` derives `3 * n ^ (2 - 3 * ε) ≤ 81_920_000 * S` on
     `O(n^2)` simple-graph streams, bypassing `LNW '14`'s triple-exponential length requirement.
-/

set_option autoImplicit false

namespace PNP.DarkKonrad20DynamicMatchingStreamingLB

open scoped BigOperators
open PNP.BooleanHiddenHypermatchingAndMaxCutLBCore
open PNP.RuzsaSzemerediEdgeArrivalMatchingCore
open PNP.IK10MomentMethodChernoffCore
open PNP.DarkKonrad20AugBiIndexCommCore

/-! ## Section 1: Dynamic Simple-Graph Insertion-Deletion Streaming Model -/

section DynamicGraphStreamModel

/-- A single edge insertion (`isInsert = true`) or edge deletion (`isInsert = false`) in a
dynamic undirected graph stream over vertex type `V`. -/
structure GraphUpdate (V : Type) where
  -- Undirected vertex pair updated by this stream item.
  edge : Sym2 V
  -- `true` inserts `edge`; `false` deletes `edge`.
  isInsert : Bool
  deriving DecidableEq

/-- An insertion-deletion dynamic graph stream over vertex type `V`. -/
abbrev DynGraphStream (V : Type) : Type :=
  List (GraphUpdate V)

/-- Exact signed multiplicity of undirected pair `e` accumulated across stream `σ`. -/
def streamEdgeCount {V : Type} [DecidableEq V] (σ : DynGraphStream V) (e : Sym2 V) : Int :=
  σ.foldl (fun c u => if u.edge = e then (if u.isInsert then c + 1 else c - 1) else c) 0

/-- Boolean graph adjacency state induced after folding updates `σ` from initial state `cur`. -/
def streamGraphFrom {V : Type} [DecidableEq V] (cur : Sym2 V → Bool) :
    DynGraphStream V → (Sym2 V → Bool)
  | [] => cur
  | u :: rest => streamGraphFrom (fun e => if e = u.edge then u.isInsert else cur e) rest

/-- `streamGraphFrom` composes across stream concatenation. -/
theorem streamGraphFrom_append {V : Type} [DecidableEq V] (cur : Sym2 V → Bool)
    (σ₁ σ₂ : DynGraphStream V) :
    streamGraphFrom cur (σ₁ ++ σ₂) = streamGraphFrom (streamGraphFrom cur σ₁) σ₂ := by
  induction σ₁ generalizing cur with
  | nil => rfl
  | cons u rest ih => exact ih _

/-- Prefix-wise simple-graph invariant: every edge updated along `σ` is loopless, insertions
only add currently absent edges (`false → true`), and deletions only remove currently present edges
(`true → false`), keeping edge multiplicities strictly in `{0, 1}` at every prefix. -/
def validSimpleFrom {V : Type} [DecidableEq V] (cur : Sym2 V → Bool) : DynGraphStream V → Prop
  | [] => True
  | u :: rest =>
      ¬u.edge.IsDiag ∧
      (if u.isInsert then cur u.edge = false else cur u.edge = true) ∧
      validSimpleFrom (fun e => if e = u.edge then u.isInsert else cur e) rest

/-- A dynamic graph stream `σ` is a valid **simple-graph** stream if `validSimpleFrom` holds
starting from the empty graph. -/
def IsValidSimpleGraphStream {V : Type} [DecidableEq V] (σ : DynGraphStream V) : Prop :=
  validSimpleFrom (fun _ => false) σ

/-- Composing two valid simple-graph stream segments preserves `validSimpleFrom`. -/
theorem validSimpleFrom_append {V : Type} [DecidableEq V] (cur : Sym2 V → Bool)
    (σ₁ σ₂ : DynGraphStream V) (h₁ : validSimpleFrom cur σ₁)
    (h₂ : validSimpleFrom (streamGraphFrom cur σ₁) σ₂) :
    validSimpleFrom cur (σ₁ ++ σ₂) := by
  induction σ₁ generalizing cur with
  | nil => exact h₂
  | cons u rest ih =>
      rcases h₁ with ⟨hnd, hcur, hrest⟩
      exact ⟨hnd, hcur, ih _ hrest h₂⟩

/-- Every valid simple-graph stream starting from a loopless graph preserves looplessness. -/
theorem streamGraphFrom_loopless {V : Type} [DecidableEq V] (cur : Sym2 V → Bool)
    (σ : DynGraphStream V) (hcur : ∀ e, cur e = true → ¬e.IsDiag)
    (hval : validSimpleFrom cur σ) :
    ∀ e, streamGraphFrom cur σ e = true → ¬e.IsDiag := by
  induction σ generalizing cur with
  | nil => exact hcur
  | cons u rest ih =>
      rcases hval with ⟨hnd, _, hrest⟩
      refine ih _ (fun e he => ?_) hrest
      by_cases heu : e = u.edge
      · subst heu; exact hnd
      · simp only [heu, ↓reduceIte] at he
        exact hcur e he

/-- Final simple undirected graph represented by a valid simple-graph stream `σ`. -/
def streamFinalGraph {V : Type} [Fintype V] [DecidableEq V]
    (σ : DynGraphStream V) (hval : IsValidSimpleGraphStream σ) : UndirGraph V where
  edges := Finset.univ.filter fun e => streamGraphFrom (fun _ => false) σ e = true
  loopless e he := by
    rw [Finset.mem_filter] at he
    exact streamGraphFrom_loopless (fun _ => false) σ (fun _ h => by simp at h) hval e he.2

/-- Stream edge-count fold invariant starting from a `0/1` integer representation of `cur`. -/
private theorem foldl_streamEdgeCount_valid {V : Type} [DecidableEq V] (cur : Sym2 V → Bool)
    (σ : DynGraphStream V) (hval : validSimpleFrom cur σ) (e : Sym2 V) :
    σ.foldl (fun c u => if u.edge = e then (if u.isInsert then c + 1 else c - 1) else c)
        (if cur e then (1 : Int) else 0) =
      if streamGraphFrom cur σ e then 1 else 0 := by
  induction σ generalizing cur with
  | nil => rfl
  | cons u rest ih =>
      rcases hval with ⟨_, hstep, hrest⟩
      dsimp only [List.foldl_cons, streamGraphFrom]
      have heq :
          (if u.edge = e then (if u.isInsert then (if cur e then (1 : Int) else 0) + 1
              else (if cur e then (1 : Int) else 0) - 1)
            else if cur e then 1 else 0) =
          if (if e = u.edge then u.isInsert else cur e) then 1 else 0 := by
        by_cases heu : e = u.edge
        · subst heu
          cases hins : u.isInsert <;> simp only [hins, ↓reduceIte] at hstep ⊢ <;> rw [hstep] <;> rfl
        · have hne : u.edge ≠ e := Ne.symm heu
          simp [heu, hne]
      rw [heq]
      exact ih _ hrest

/-- On any valid simple-graph stream `σ`, `streamEdgeCount σ e` equals `1` iff `e` belongs to
`streamFinalGraph σ hval` and `0` otherwise. -/
theorem streamEdgeCount_eq_finalGraph {V : Type} [Fintype V] [DecidableEq V]
    (σ : DynGraphStream V) (hval : IsValidSimpleGraphStream σ) (e : Sym2 V) :
    streamEdgeCount σ e = if e ∈ (streamFinalGraph σ hval).edges then 1 else 0 := by
  have h := foldl_streamEdgeCount_valid (fun _ => false) σ hval e
  change streamEdgeCount σ e = if streamGraphFrom (fun _ => false) σ e then (1 : Int) else 0 at h
  rw [h]
  unfold streamFinalGraph
  simp

/-- Randomized single-pass `S`-bit dynamic graph streaming algorithm using finite coin space
`(Coin, coinDist : ProbDist Coin)`. -/
structure RandDynStreamAlgo (V Out : Type) (S : Nat) where
  -- Finite coin type.
  Coin : Type
  -- Finiteness of coin space.
  [coinFintype : Fintype Coin]
  -- Nonemptiness of coin space.
  [coinNonempty : Nonempty Coin]
  -- Real probability mass function on coins.
  coinDist : ProbDist Coin
  -- Deterministic `S`-bit streaming machine per coin outcome.
  algo : Coin → OnePassStreamAlgo (GraphUpdate V) Out S

attribute [instance] RandDynStreamAlgo.coinFintype RandDynStreamAlgo.coinNonempty

/-- `A` is a `C`-approximate randomized dynamic streaming algorithm for **Maximum Matching** on
valid simple-graph streams of length at most `maxLen`, with worst-case error probability at most
`errNum / errDen`. Notice that when `A` errs, it may output arbitrary edge sets (including
non-edges and non-matchings). -/
def IsMatchingDynApproxAlgo {V : Type} [Fintype V] [DecidableEq V] {S : Nat}
    (A : RandDynStreamAlgo V (Finset (Sym2 V)) S) (C : ℝ) (errNum errDen maxLen : Nat) : Prop :=
  ∀ (σ : DynGraphStream V) (hval : IsValidSimpleGraphStream σ), σ.length ≤ maxLen →
    open Classical in
    probEvent A.coinDist (fun r => ¬(
      let M' := (A.algo r).eval σ
      let G := streamFinalGraph σ hval
      M' ⊆ G.edges ∧ IsMatching M' ∧ (maxMatchingSize G : ℝ) ≤ C * (M'.card : ℝ))) ≤
      (errNum : ℝ) / (errDen : ℝ)

end DynamicGraphStreamModel

/-! ## Section 2: Bipartite Incidence Streams, `[DK20-E4]`, & `Lemma 5` -/

section BipartiteConstructionAndLemma5

/-- Bipartite vertex type `Fin n ⊕ Fin n` (`2 * n` vertices total). -/
abbrev BipVert (n : Nat) : Type :=
  Fin n ⊕ Fin n

/-- Canonical enumeration of all `n * n` pairs `(u, v) : Fin n × Fin n`. -/
def allBipPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u => (List.finRange n).map fun v => (u, v)

/-- `allBipPairs n` has length `n * n`. -/
theorem allBipPairs_length (n : Nat) : (allBipPairs n).length = n * n := by
  unfold allBipPairs
  rw [List.length_flatMap]
  have hmap :
      ((List.finRange n).map (fun u => ((List.finRange n).map fun v => (u, v)).length)) =
        List.replicate n n := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp
  rw [hmap, List.sum_replicate, smul_eq_mul]

/-- Every pair `(u, v) : Fin n × Fin n` appears in `allBipPairs n`. -/
theorem mem_allBipPairs {n : Nat} (u v : Fin n) : (u, v) ∈ allBipPairs n := by
  unfold allBipPairs
  rw [List.mem_flatMap]
  exact ⟨u, List.mem_finRange u, List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩⟩

/-- `allBipPairs n` has no duplicate pairs. -/
theorem allBipPairs_nodup (n : Nat) : (allBipPairs n).Nodup := by
  unfold allBipPairs
  refine List.nodup_flatMap.mpr ⟨fun u _ => ?_, ?_⟩
  · exact (List.nodup_finRange n).map fun v₁ v₂ h => (Prod.ext_iff.mp h).2
  · refine (List.nodup_finRange n).imp ?_
    intro u₁ u₂ hne p hp1 hp2
    rw [List.mem_map] at hp1 hp2
    rcases hp1 with ⟨v₁, _, rfl⟩
    rcases hp2 with ⟨v₂, _, h2⟩
    exact hne (Prod.ext_iff.mp h2).1.symm

/-- Undirected bipartite edge `s(Sum.inl u, Sum.inr v)` in `Sym2 (BipVert n)`. -/
def bipEdge {n : Nat} (u v : Fin n) : Sym2 (BipVert n) :=
  s(Sum.inl u, Sum.inr v)

/-- `bipEdge` is injective on `Fin n × Fin n`. -/
theorem bipEdge_injective {n : Nat} :
    Function.Injective (fun p : Fin n × Fin n => bipEdge p.1 p.2) := by
  intro p₁ p₂ h
  unfold bipEdge at h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
  · cases h1

/-- `bipEdge u v` is never a diagonal self-loop. -/
theorem bipEdge_not_diag {n : Nat} (u v : Fin n) : ¬(bipEdge u v).IsDiag := by
  simp [bipEdge]

private theorem streamGraphFrom_insert_filter {n : Nat} (cur : Sym2 (BipVert n) → Bool)
    (ps : List (Fin n × Fin n)) (hnd : ps.Nodup) (pred : Fin n × Fin n → Bool)
    (e : Sym2 (BipVert n)) :
    streamGraphFrom cur
      ((ps.filter pred).map fun p => { edge := bipEdge p.1 p.2, isInsert := true }) e =
    if ∃ p ∈ ps, pred p = true ∧ bipEdge p.1 p.2 = e then true else cur e := by
  induction ps generalizing cur with
  | nil => simp [streamGraphFrom]
  | cons p₀ rest ih =>
      have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hp₀_not : p₀ ∉ rest := (List.nodup_cons.mp hnd).1
      by_cases hpr : pred p₀ = true
      · simp only [List.filter_cons, hpr, ↓reduceIte, List.map_cons, streamGraphFrom]
        rw [ih _ hnd_rest]
        by_cases he : bipEdge p₀.1 p₀.2 = e
        · subst he
          have hex : ∃ p ∈ p₀ :: rest, pred p = true ∧ bipEdge p.1 p.2 = bipEdge p₀.1 p₀.2 :=
            ⟨p₀, List.mem_cons_self, hpr, rfl⟩
          simp only [hex, ↓reduceIte]
          split_ifs with h1 <;> simp
        · have hex_iff :
              (∃ p ∈ p₀ :: rest, pred p = true ∧ bipEdge p.1 p.2 = e) ↔
              (∃ p ∈ rest, pred p = true ∧ bipEdge p.1 p.2 = e) := by
            constructor
            · rintro ⟨p, hp, hpp, hpe⟩
              rcases List.mem_cons.mp hp with rfl | hpr'
              · exact absurd hpe he
              · exact ⟨p, hpr', hpp, hpe⟩
            · rintro ⟨p, hp, hpp, hpe⟩
              exact ⟨p, List.mem_cons_of_mem _ hp, hpp, hpe⟩
          simp only [hex_iff]
          by_cases hexr : ∃ p ∈ rest, pred p = true ∧ bipEdge p.1 p.2 = e
          · simp [hexr]
          · simp [hexr, Ne.symm he]
      · simp only [List.filter_cons, hpr, Bool.false_eq_true, ↓reduceIte]
        rw [ih _ hnd_rest]
        have hex_iff :
            (∃ p ∈ p₀ :: rest, pred p = true ∧ bipEdge p.1 p.2 = e) ↔
            (∃ p ∈ rest, pred p = true ∧ bipEdge p.1 p.2 = e) := by
          constructor
          · rintro ⟨p, hp, hpp, hpe⟩
            rcases List.mem_cons.mp hp with rfl | hpr'
            · exact absurd hpp hpr
            · exact ⟨p, hpr', hpp, hpe⟩
          · rintro ⟨p, hp, hpp, hpe⟩
            exact ⟨p, List.mem_cons_of_mem _ hp, hpp, hpe⟩
        simp only [hex_iff]

private theorem validSimpleFrom_insert_filter {n : Nat} (cur : Sym2 (BipVert n) → Bool)
    (ps : List (Fin n × Fin n)) (hnd : ps.Nodup) (pred : Fin n × Fin n → Bool)
    (habsent : ∀ p ∈ ps, pred p = true → cur (bipEdge p.1 p.2) = false) :
    validSimpleFrom cur
      ((ps.filter pred).map fun p => { edge := bipEdge p.1 p.2, isInsert := true }) := by
  induction ps generalizing cur with
  | nil => simp [validSimpleFrom]
  | cons p₀ rest ih =>
      have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hp₀_not : p₀ ∉ rest := (List.nodup_cons.mp hnd).1
      by_cases hpr : pred p₀ = true
      · simp only [List.filter_cons, hpr, ↓reduceIte, List.map_cons, validSimpleFrom]
        refine ⟨bipEdge_not_diag p₀.1 p₀.2, ?_, ih _ hnd_rest fun p hp hpp => ?_⟩
        · simpa using habsent p₀ List.mem_cons_self hpr
        · have hne : p ≠ p₀ := fun h => hp₀_not (h ▸ hp)
          have hene : bipEdge p.1 p.2 ≠ bipEdge p₀.1 p₀.2 :=
            fun h => hne (bipEdge_injective h)
          simp only [hene, ↓reduceIte]
          exact habsent p (List.mem_cons_of_mem _ hp) hpp
      · simp only [List.filter_cons, hpr, Bool.false_eq_true, ↓reduceIte]
        exact ih _ hnd_rest fun p hp hpp => habsent p (List.mem_cons_of_mem _ hp) hpp

private theorem validSimpleFrom_delete_filter {n : Nat} (cur : Sym2 (BipVert n) → Bool)
    (ps : List (Fin n × Fin n)) (hnd : ps.Nodup) (pred : Fin n × Fin n → Bool)
    (hpresent : ∀ p ∈ ps, pred p = true → cur (bipEdge p.1 p.2) = true) :
    validSimpleFrom cur
      ((ps.filter pred).map fun p => { edge := bipEdge p.1 p.2, isInsert := false }) := by
  induction ps generalizing cur with
  | nil => simp [validSimpleFrom]
  | cons p₀ rest ih =>
      have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hp₀_not : p₀ ∉ rest := (List.nodup_cons.mp hnd).1
      by_cases hpr : pred p₀ = true
      · simp only [List.filter_cons, hpr, ↓reduceIte, List.map_cons, validSimpleFrom]
        refine ⟨bipEdge_not_diag p₀.1 p₀.2, ?_, ih _ hnd_rest fun p hp hpp => ?_⟩
        · simpa using hpresent p₀ List.mem_cons_self hpr
        · have hne : p ≠ p₀ := fun h => hp₀_not (h ▸ hp)
          have hene : bipEdge p.1 p.2 ≠ bipEdge p₀.1 p₀.2 :=
            fun h => hne (bipEdge_injective h)
          simp only [hene, ↓reduceIte]
          exact hpresent p (List.mem_cons_of_mem _ hp) hpp
      · simp only [List.filter_cons, hpr, Bool.false_eq_true, ↓reduceIte]
        exact ih _ hnd_rest fun p hp hpp => hpresent p (List.mem_cons_of_mem _ hp) hpp

private theorem streamGraphFrom_delete_filter {n : Nat} (cur : Sym2 (BipVert n) → Bool)
    (ps : List (Fin n × Fin n)) (hnd : ps.Nodup) (pred : Fin n × Fin n → Bool)
    (e : Sym2 (BipVert n)) :
    streamGraphFrom cur
      ((ps.filter pred).map fun p => { edge := bipEdge p.1 p.2, isInsert := false }) e =
    if ∃ p ∈ ps, pred p = true ∧ bipEdge p.1 p.2 = e then false else cur e := by
  induction ps generalizing cur with
  | nil => simp [streamGraphFrom]
  | cons p₀ rest ih =>
      have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
      by_cases hpr : pred p₀ = true
      · simp only [List.filter_cons, hpr, ↓reduceIte, List.map_cons, streamGraphFrom]
        rw [ih _ hnd_rest]
        by_cases he : bipEdge p₀.1 p₀.2 = e
        · subst he
          have hex : ∃ p ∈ p₀ :: rest, pred p = true ∧ bipEdge p.1 p.2 = bipEdge p₀.1 p₀.2 :=
            ⟨p₀, List.mem_cons_self, hpr, rfl⟩
          simp only [hex, ↓reduceIte]
          split_ifs with h1 <;> simp
        · have hex_iff :
              (∃ p ∈ p₀ :: rest, pred p = true ∧ bipEdge p.1 p.2 = e) ↔
              (∃ p ∈ rest, pred p = true ∧ bipEdge p.1 p.2 = e) := by
            constructor
            · rintro ⟨p, hp, hpp, hpe⟩
              rcases List.mem_cons.mp hp with rfl | hpr'
              · exact absurd hpe he
              · exact ⟨p, hpr', hpp, hpe⟩
            · rintro ⟨p, hp, hpp, hpe⟩
              exact ⟨p, List.mem_cons_of_mem _ hp, hpp, hpe⟩
          simp only [hex_iff]
          by_cases hexr : ∃ p ∈ rest, pred p = true ∧ bipEdge p.1 p.2 = e
          · simp [hexr]
          · simp [hexr, Ne.symm he]
      · simp only [List.filter_cons, hpr, Bool.false_eq_true, ↓reduceIte]
        rw [ih _ hnd_rest]
        have hex_iff :
            (∃ p ∈ p₀ :: rest, pred p = true ∧ bipEdge p.1 p.2 = e) ↔
            (∃ p ∈ rest, pred p = true ∧ bipEdge p.1 p.2 = e) := by
          constructor
          · rintro ⟨p, hp, hpp, hpe⟩
            rcases List.mem_cons.mp hp with rfl | hpr'
            · exact absurd hpp hpr
            · exact ⟨p, hpr', hpp, hpe⟩
          · rintro ⟨p, hp, hpp, hpe⟩
            exact ⟨p, List.mem_cons_of_mem _ hp, hpp, hpe⟩
        simp only [hex_iff]

/-- Alice's insertion stream inserting all edges of the bipartite graph `G(A')` in canonical
row-major order. -/
def aliceBipStream (n : Nat) (A' : BIndMatrix n) : DynGraphStream (BipVert n) :=
  ((allBipPairs n).filter fun p => A' p.1 p.2).map
    fun p => { edge := bipEdge p.1 p.2, isInsert := true }

/-- `aliceBipStream n A'` has length at most `n * n`. -/
theorem aliceBipStream_length_le (n : Nat) (A' : BIndMatrix n) :
    (aliceBipStream n A').length ≤ n * n := by
  unfold aliceBipStream
  rw [List.length_map]
  exact le_trans (List.length_filter_le _ _) (le_of_eq (allBipPairs_length n))

/-- Permuted matrix `A' u v = (A ⊕ X)_{σ₁⁻¹ u, σ₂⁻¹ v}` constructed by Alice from `(A, X, σ₁, σ₂)`. -/
def permXorMatrix {n : Nat} (A X : BIndMatrix n) (σ₁ σ₂ : Equiv.Perm (Fin n)) : BIndMatrix n :=
  fun u v => xor (A (σ₁.symm u) (σ₂.symm v)) (X (σ₁.symm u) (σ₂.symm v))

/-- Bob's deletion predicate for Maximum Matching: deletes `(u, v)` iff `(i, j) = (σ₁⁻¹ u, σ₂⁻¹ v)`
lies in `S(q.x, q.y)` off the diagonal `(x + r, y + r)` and `q.sub i j ⊕ X i j = true`. -/
def matchDelPred {n k : Nat} (q : BIndQuery n k) (X : BIndMatrix n)
    (σ₁ σ₂ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) : Bool :=
  let i := σ₁.symm p.1
  let j := σ₂.symm p.2
  inS n k q.x q.y i j &&
    !(decide (i.1 + q.y.1 = j.1 + q.x.1)) &&
    xor (q.sub i j) (X i j)

/-- Bob's deletion stream `E_del = E_S \ E_diag` constructed strictly from `BIndQuery n k` and
public coins `(X, σ₁, σ₂)`. -/
def bobMatchDelStream {n k : Nat} (q : BIndQuery n k) (X : BIndMatrix n)
    (σ₁ σ₂ : Equiv.Perm (Fin n)) : DynGraphStream (BipVert n) :=
  ((allBipPairs n).filter (matchDelPred q X σ₁ σ₂)).map
    fun p => { edge := bipEdge p.1 p.2, isInsert := false }

/-- `bobMatchDelStream` has length at most `n * n`. -/
theorem bobMatchDelStream_length_le {n k : Nat} (q : BIndQuery n k) (X : BIndMatrix n)
    (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    (bobMatchDelStream q X σ₁ σ₂).length ≤ n * n := by
  unfold bobMatchDelStream
  rw [List.length_map]
  exact le_trans (List.length_filter_le _ _) (le_of_eq (allBipPairs_length n))

/-- Combined Alice + Bob stream `aliceBipStream A' ++ bobMatchDelStream q X σ₁ σ₂` for
Maximum Matching. -/
def matchFullStream {n k : Nat} (A X : BIndMatrix n) (σ₁ σ₂ : Equiv.Perm (Fin n))
    (q : BIndQuery n k) : DynGraphStream (BipVert n) :=
  aliceBipStream n (permXorMatrix A X σ₁ σ₂) ++ bobMatchDelStream q X σ₁ σ₂

/-- `matchFullStream` has total length at most `2 * (n * n)`. -/
theorem matchFullStream_length_le {n k : Nat} (A X : BIndMatrix n) (σ₁ σ₂ : Equiv.Perm (Fin n))
    (q : BIndQuery n k) :
    (matchFullStream A X σ₁ σ₂ q).length ≤ 2 * (n * n) := by
  unfold matchFullStream
  rw [List.length_append]
  have h1 := aliceBipStream_length_le n (permXorMatrix A X σ₁ σ₂)
  have h2 := bobMatchDelStream_length_le q X σ₁ σ₂
  omega

/-- On canonical query `trueBIndQuery n k A x y`, `matchDelPred` matches `permXorMatrix A X σ₁ σ₂`
at `(u, v)`. -/
theorem matchDelPred_trueBIndQuery_implies {n k : Nat} (A X : BIndMatrix n)
    (x y : Fin (n - k)) (σ₁ σ₂ : Equiv.Perm (Fin n)) (p : Fin n × Fin n)
    (h : matchDelPred (trueBIndQuery n k A x y) X σ₁ σ₂ p = true) :
    permXorMatrix A X σ₁ σ₂ p.1 p.2 = true := by
  unfold matchDelPred trueBIndQuery trueSubMatrix at h
  dsimp only at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  rcases h with ⟨⟨hs, _⟩, hxor⟩
  unfold permXorMatrix
  simpa [hs] using hxor

/-- **Simple-Graph Stream Invariant (`isValidSimpleGraphStream_match`):**
On any canonical `trueBIndQuery n k A x y`, `matchFullStream` is a valid simple-graph stream
preserving `{0, 1}` edge multiplicities at every step. -/
theorem isValidSimpleGraphStream_match {n k : Nat} (A X : BIndMatrix n)
    (x y : Fin (n - k)) (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    IsValidSimpleGraphStream (matchFullStream A X σ₁ σ₂ (trueBIndQuery n k A x y)) := by
  unfold IsValidSimpleGraphStream matchFullStream
  refine validSimpleFrom_append (fun _ => false) _ _ ?_ ?_
  · exact validSimpleFrom_insert_filter _ _ (allBipPairs_nodup n) _ (fun _ _ _ => rfl)
  · refine validSimpleFrom_delete_filter _ _ (allBipPairs_nodup n) _ fun p _ hdel => ?_
    unfold aliceBipStream
    rw [streamGraphFrom_insert_filter _ _ (allBipPairs_nodup n)]
    have hp := matchDelPred_trueBIndQuery_implies A X x y σ₁ σ₂ p hdel
    have hex : ∃ p' ∈ allBipPairs n,
        permXorMatrix A X σ₁ σ₂ p'.1 p'.2 = true ∧ bipEdge p'.1 p'.2 = bipEdge p.1 p.2 :=
      ⟨p, mem_allBipPairs p.1 p.2, hp, rfl⟩
    simp [hex]

/-- Unpermuted graph `G(A ⊕ X) - F` on `BipVert n` from Section 3.2 of Dark–Konrad, where edges
in `S(x, y)` off the diagonal `(x + q, y + q)` are deleted. -/
def unpermMatchGraph (n k : Nat) (A X : BIndMatrix n) (x y : Fin (n - k)) :
    UndirGraph (BipVert n) where
  edges := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p =>
    xor (A p.1 p.2) (X p.1 p.2) &&
      !(inS n k x y p.1 p.2 && !(decide (p.1.1 + y.1 = p.2.1 + x.1)))) |>.image
    fun p => bipEdge p.1 p.2
  loopless e he := by
    rcases Finset.mem_image.mp he with ⟨p, _, rfl⟩
    exact bipEdge_not_diag p.1 p.2

/-- Permuting `BipVert n` by `σ₁ ⊕ σ₂` is a graph isomorphism from `unpermMatchGraph` onto
`streamFinalGraph (matchFullStream ...)`. -/
def bipPermEquiv {n : Nat} (σ₁ σ₂ : Equiv.Perm (Fin n)) : BipVert n ≃ BipVert n where
  toFun
    | Sum.inl i => Sum.inl (σ₁ i)
    | Sum.inr j => Sum.inr (σ₂ j)
  invFun
    | Sum.inl u => Sum.inl (σ₁.symm u)
    | Sum.inr v => Sum.inr (σ₂.symm v)
  left_inv
    | Sum.inl _ => by simp
    | Sum.inr _ => by simp
  right_inv
    | Sum.inl _ => by simp
    | Sum.inr _ => by simp

/-- Edge-set image of `unpermMatchGraph` under `bipPermEquiv σ₁ σ₂` equals the final edge set of
`matchFullStream`. -/
theorem bipPermEquiv_matchGraph_edges {n k : Nat} (A X : BIndMatrix n)
    (x y : Fin (n - k)) (σ₁ σ₂ : Equiv.Perm (Fin n))
    (hval : IsValidSimpleGraphStream (matchFullStream A X σ₁ σ₂ (trueBIndQuery n k A x y))) :
    (unpermMatchGraph n k A X x y).edges.image (Sym2.map (bipPermEquiv σ₁ σ₂)) =
      (streamFinalGraph (matchFullStream A X σ₁ σ₂ (trueBIndQuery n k A x y)) hval).edges := by
  ext e
  simp only [Finset.mem_image, unpermMatchGraph, streamFinalGraph, Finset.mem_filter,
    Finset.mem_univ, true_and, matchFullStream, streamGraphFrom_append]
  unfold bobMatchDelStream aliceBipStream
  rw [streamGraphFrom_delete_filter _ _ (allBipPairs_nodup n),
    streamGraphFrom_insert_filter _ _ (allBipPairs_nodup n)]
  constructor
  · rintro ⟨e₀, ⟨p, hp_cond, rfl⟩, rfl⟩
    have hmap : Sym2.map (bipPermEquiv σ₁ σ₂) (bipEdge p.1 p.2) = bipEdge (σ₁ p.1) (σ₂ p.2) := rfl
    rw [hmap]
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false'] at hp_cond
    rcases hp_cond with ⟨hax, hnotdel⟩
    have hndel : ¬∃ p' ∈ allBipPairs n,
        matchDelPred (trueBIndQuery n k A x y) X σ₁ σ₂ p' = true ∧
          bipEdge p'.1 p'.2 = bipEdge (σ₁ p.1) (σ₂ p.2) := by
      rintro ⟨p', _, hp', he⟩
      have hpeq := @bipEdge_injective n p' (σ₁ p.1, σ₂ p.2) he
      have hp1 : p'.1 = σ₁ p.1 := (Prod.ext_iff.mp hpeq).1
      have hp2 : p'.2 = σ₂ p.2 := (Prod.ext_iff.mp hpeq).2
      unfold matchDelPred trueBIndQuery at hp'
      dsimp only at hp'
      simp only [hp1, hp2, Equiv.symm_apply_apply, Bool.and_eq_true, Bool.not_eq_true'] at hp'
      rcases hnotdel with hns | hdiag
      · exact absurd hp'.1.1 (by simp [hns])
      · simp only [decide_eq_true_eq] at hdiag
        simp [hdiag] at hp'
    simp only [hndel, ↓reduceIte]
    have hex : ∃ p' ∈ allBipPairs n,
        permXorMatrix A X σ₁ σ₂ p'.1 p'.2 = true ∧
          bipEdge p'.1 p'.2 = bipEdge (σ₁ p.1) (σ₂ p.2) :=
      ⟨(σ₁ p.1, σ₂ p.2), mem_allBipPairs _ _, by simp [permXorMatrix, hax], rfl⟩
    simp [hex]
  · intro h
    by_cases hdel : ∃ p' ∈ allBipPairs n,
        matchDelPred (trueBIndQuery n k A x y) X σ₁ σ₂ p' = true ∧ bipEdge p'.1 p'.2 = e
    · simp [hdel] at h
    · simp only [hdel, ↓reduceIte] at h
      by_cases hex : ∃ p' ∈ allBipPairs n,
          permXorMatrix A X σ₁ σ₂ p'.1 p'.2 = true ∧ bipEdge p'.1 p'.2 = e
      · rcases hex with ⟨p', _, hpx, rfl⟩
        refine ⟨bipEdge (σ₁.symm p'.1) (σ₂.symm p'.2), ⟨(σ₁.symm p'.1, σ₂.symm p'.2), ?_, rfl⟩,
          by simp [bipEdge, bipPermEquiv]⟩
        simp only [permXorMatrix] at hpx
        simp only [Bool.and_eq_true, hpx, true_and, Bool.not_eq_true']
        by_contra hbad
        replace hbad := Bool.eq_true_of_not_eq_false hbad
        rw [Bool.and_eq_true] at hbad
        apply hdel
        refine ⟨p', mem_allBipPairs p'.1 p'.2, ?_, rfl⟩
        unfold matchDelPred trueBIndQuery trueSubMatrix
        dsimp only
        simp [hbad.1, hbad.2, hpx]
      · simp [hex] at h

/-- Graph isomorphism `bipPermEquiv σ₁ σ₂` preserves `maxMatchingSize` exactly. -/
theorem maxMatchingSize_unperm_eq_final {n k : Nat} (A X : BIndMatrix n)
    (x y : Fin (n - k)) (σ₁ σ₂ : Equiv.Perm (Fin n))
    (hval : IsValidSimpleGraphStream (matchFullStream A X σ₁ σ₂ (trueBIndQuery n k A x y))) :
    maxMatchingSize (unpermMatchGraph n k A X x y) =
      maxMatchingSize (streamFinalGraph (matchFullStream A X σ₁ σ₂ (trueBIndQuery n k A x y)) hval) := by
  let f := bipPermEquiv σ₁ σ₂
  let g := (bipPermEquiv σ₁ σ₂).symm
  have hmap_edges :
      (unpermMatchGraph n k A X x y).edges.image (Sym2.map f) =
        (streamFinalGraph (matchFullStream A X σ₁ σ₂ (trueBIndQuery n k A x y)) hval).edges :=
    bipPermEquiv_matchGraph_edges A X x y σ₁ σ₂ hval
  have hmap_isMatching : ∀ {M : Finset (Sym2 (BipVert n))},
      IsMatching M → IsMatching (M.image (Sym2.map f)) := by
    intro M hM
    refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne v hv => ?_⟩
    · rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
      induction e₀ using Sym2.ind with
      | _ u v =>
          have huv : u ≠ v := by simpa [Sym2.IsDiag] using hM.1 _ he₀
          simp [Sym2.IsDiag, f.injective.ne huv]
    · rcases Finset.mem_image.mp he₁ with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨a₂, ha₂, rfl⟩
      have hane : a₁ ≠ a₂ := fun h => hne (by rw [h])
      have hv1 : g v ∈ a₁ := by
        rcases Sym2.mem_map.mp hv.1 with ⟨u, hu, hu_eq⟩
        have hgu : g v = u := by simpa [f, g] using congrArg g hu_eq.symm
        exact hgu ▸ hu
      have hv2 : g v ∈ a₂ := by
        rcases Sym2.mem_map.mp hv.2 with ⟨u, hu, hu_eq⟩
        have hgu : g v = u := by simpa [f, g] using congrArg g hu_eq.symm
        exact hgu ▸ hu
      exact hM.2 a₁ ha₁ a₂ ha₂ hane (g v) ⟨hv1, hv2⟩
  have hinv_isMatching : ∀ {M : Finset (Sym2 (BipVert n))},
      IsMatching M → IsMatching (M.image (Sym2.map g)) := by
    intro M hM
    refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne v hv => ?_⟩
    · rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
      induction e₀ using Sym2.ind with
      | _ u v =>
          have huv : u ≠ v := by simpa [Sym2.IsDiag] using hM.1 _ he₀
          simp [Sym2.IsDiag, g.injective.ne huv]
    · rcases Finset.mem_image.mp he₁ with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨a₂, ha₂, rfl⟩
      have hane : a₁ ≠ a₂ := fun h => hne (by rw [h])
      have hv1 : f v ∈ a₁ := by
        rcases Sym2.mem_map.mp hv.1 with ⟨u, hu, hu_eq⟩
        have hfu : f v = u := by simpa [f, g] using congrArg f hu_eq.symm
        exact hfu ▸ hu
      have hv2 : f v ∈ a₂ := by
        rcases Sym2.mem_map.mp hv.2 with ⟨u, hu, hu_eq⟩
        have hfu : f v = u := by simpa [f, g] using congrArg f hu_eq.symm
        exact hfu ▸ hu
      exact hM.2 a₁ ha₁ a₂ ha₂ hane (f v) ⟨hv1, hv2⟩
  apply le_antisymm
  · refine Finset.sup_le fun M hM => ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hM
    have hcard : (M.image (Sym2.map f)).card = M.card :=
      Finset.card_image_of_injective M (Sym2.map.injective f.injective)
    rw [← hcard]
    refine card_le_maxMatchingSize _ _ ?_ (hmap_isMatching hM.2)
    rw [← hmap_edges]
    exact Finset.image_subset_image hM.1
  · refine Finset.sup_le fun M hM => ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hM
    have hcard : (M.image (Sym2.map g)).card = M.card :=
      Finset.card_image_of_injective M (Sym2.map.injective g.injective)
    rw [← hcard]
    refine card_le_maxMatchingSize _ _ ?_ (hinv_isMatching hM.2)
    have hsub : M.image (Sym2.map g) ⊆
        (streamFinalGraph (matchFullStream A X σ₁ σ₂ (trueBIndQuery n k A x y)) hval).edges.image
          (Sym2.map g) := Finset.image_subset_image hM.1
    have hgf : Sym2.map g ∘ Sym2.map f = id := by
      funext e
      induction e using Sym2.ind
      simp [f, g]
    rw [← hmap_edges, Finset.image_image, hgf, Finset.image_id] at hsub
    exact hsub

/-- Repaired trimming threshold `mTarget k C = ⌈0.99 * k / (2 * C)⌉` (`[DK20-E4]`). -/
noncomputable def mTarget (k : Nat) (C : ℝ) : Nat :=
  Nat.ceil ((99 : ℝ) * (k : ℝ) / (200 * C))

/-- **`[DK20-E4]` Strict `<` vs `≤` Reset Counterexample (`k = 200, C = 1`):**
When `0.99 * k / (2 * C) = 99` is an exact integer (`k = 200, C = 1`) and algorithm `A` succeeds
with exact matching size `|M'| = 99`, the paper's `|M'| ≤ 0.99 * k / (2 * C)` check (`L481`)
wrongly resets `M = ∅`, whereas strict `< mTarget k C` preserves `|M'| = 99 ≥ ⌈99⌉`. -/
theorem dk20_e4_equality_reset_counterexample :
    let k : Nat := 200
    let C : ℝ := 1
    let cardM' : Nat := 99
    ((cardM' : ℝ) ≤ (99 : ℝ) * (k : ℝ) / (200 * C)) ∧
    ¬(cardM' < mTarget k C) ∧
    mTarget k C = 99 := by
  dsimp only [mTarget]
  have h99 : (99 : ℝ) * ((200 : ℕ) : ℝ) / (200 * 1) = ((99 : ℕ) : ℝ) := by norm_num
  rw [h99, Nat.ceil_natCast]
  norm_num

/-- Choose a canonical subset of cardinality `t` from `M'` if `t ≤ M'.card`, and `∅` otherwise
(implementing the repaired `< mTarget k C` reset guard). -/
noncomputable def trimMatching {V : Type*} (t : Nat) (M' : Finset (Sym2 V)) : Finset (Sym2 V) :=
  if h : t ≤ M'.card then (Finset.exists_subset_card_eq h).choose else ∅

/-- When `t ≤ M'.card`, `trimMatching t M'` is a subset of `M'` of exact cardinality `t`. -/
theorem trimMatching_spec {V : Type*} {t : Nat} {M' : Finset (Sym2 V)} (h : t ≤ M'.card) :
    trimMatching t M' ⊆ M' ∧ (trimMatching t M').card = t := by
  unfold trimMatching
  simp only [h, ↓reduceDIte]
  exact (Finset.exists_subset_card_eq h).choose_spec

/-- Explicit diagonal edge set `E_diag` in `unpermMatchGraph` consisting of edges
`bipEdge (x + q) (y + q)` with `(A ⊕ X)_{x+q, y+q} = true` for `q : Fin k`. -/
def unpermDiagEdges {n k : Nat} (hk : k ≤ n) (A X : BIndMatrix n) (x y : Fin (n - k)) :
    Finset (Sym2 (BipVert n)) :=
  ((Finset.univ : Finset (Fin k)).filter fun q =>
    xor (A ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
           ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩)
        (X ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
           ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩) = true).image
    fun q => bipEdge ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
                     ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩

/-- `unpermDiagEdges` has cardinality equal to `hitCount` of the `k` diagonal indicator bits. -/
theorem unpermDiagEdges_card {n k : Nat} (hk : k ≤ n) (A X : BIndMatrix n) (x y : Fin (n - k)) :
    (unpermDiagEdges hk A X x y).card =
      hitCount (fun (q : Fin k) (X' : BIndMatrix n) =>
        xor (A ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
               ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩)
            (X' ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
                ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩)) X := by
  unfold unpermDiagEdges hitCount hitSet
  rw [Finset.card_image_of_injective]
  intro q₁ q₂ h
  have hpeq := @bipEdge_injective n
    (⟨x.1 + q₁.1, by have hx := x.isLt; have hq := q₁.isLt; omega⟩,
     ⟨y.1 + q₁.1, by have hy := y.isLt; have hq := q₁.isLt; omega⟩)
    (⟨x.1 + q₂.1, by have hx := x.isLt; have hq := q₂.isLt; omega⟩,
     ⟨y.1 + q₂.1, by have hy := y.isLt; have hq := q₂.isLt; omega⟩) h
  have hx : x.1 + q₁.1 = x.1 + q₂.1 := congrArg (fun z => z.1.1) hpeq
  ext; omega

/-- Every edge of `unpermDiagEdges` belongs to `(unpermMatchGraph n k A X x y).edges` and they form
a valid matching, giving the deterministic lower bound `|E_diag| ≤ μ(G - F)`. -/
theorem unpermDiagEdges_le_maxMatchingSize {n k : Nat} (hk : k ≤ n) (A X : BIndMatrix n)
    (x y : Fin (n - k)) :
    (unpermDiagEdges hk A X x y).card ≤ maxMatchingSize (unpermMatchGraph n k A X x y) := by
  refine card_le_maxMatchingSize _ _ ?_ ?_
  · intro e he
    rcases Finset.mem_image.mp he with ⟨q, hq, rfl⟩
    rw [Finset.mem_filter] at hq
    refine Finset.mem_image.mpr ⟨(⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩,
      ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩), ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Bool.and_eq_true, hq.2, true_and, Bool.not_eq_true', Bool.and_eq_false_iff,
      Bool.not_eq_false']
    right
    simp only [decide_eq_true_eq]
    omega
  · refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne v hv => ?_⟩
    · rcases Finset.mem_image.mp he with ⟨q, _, rfl⟩
      exact bipEdge_not_diag _ _
    · rcases Finset.mem_image.mp he₁ with ⟨q₁, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨q₂, _, rfl⟩
      have hqne : q₁ ≠ q₂ := fun h => hne (by rw [h])
      rcases hv with ⟨hv1, hv2⟩
      unfold bipEdge at hv1 hv2
      rw [Sym2.mem_iff] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h2 | h2
      · exact absurd h2 (by simp [Fin.ext_iff]; omega)
      · cases h2
      · cases h2
      · exact absurd h2 (by simp [Fin.ext_iff]; omega)

/-- **Deterministic Sandwich for `Lemma 5` (`μ(G - F) ≤ |E_diag| + 2 * (n - k)`):**
Every edge in `unpermMatchGraph n k A X x y` either lies in `unpermDiagEdges` or touches one of
the `2 * (n - k)` boundary vertices outside `[x, x + k) × [y, y + k)`. -/
theorem maxMatchingSize_le_diag_add_boundary {n k : Nat} (hk : k ≤ n) (A X : BIndMatrix n)
    (x y : Fin (n - k)) :
    maxMatchingSize (unpermMatchGraph n k A X x y) ≤
      (unpermDiagEdges hk A X x y).card + 2 * (n - k) := by
  classical
  refine Finset.sup_le fun M hM => ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hM
  rcases hM with ⟨hsub, hmatch⟩
  let D := unpermDiagEdges hk A X x y
  let M_in := M.filter (fun e => e ∈ D)
  let M_out := M.filter (fun e => e ∉ D)
  have hpart : M.card = M_in.card + M_out.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext e
      simp only [M_in, M_out, Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro e he1 he2
      rw [Finset.mem_filter] at he1 he2
      exact he2.2 he1.2
  have hin_le : M_in.card ≤ D.card := by
    dsimp only [M_in]
    exact Finset.card_le_card fun e he => (Finset.mem_filter.mp he).2
  let outL : Finset (BipVert n) :=
    ((Finset.univ : Finset (Fin n)).filter fun i => ¬(x.1 ≤ i.1 ∧ i.1 < x.1 + k)).image Sum.inl
  let outR : Finset (BipVert n) :=
    ((Finset.univ : Finset (Fin n)).filter fun j => ¬(y.1 ≤ j.1 ∧ j.1 < y.1 + k)).image Sum.inr
  let boundary : Finset (BipVert n) := outL ∪ outR
  have houtL_card : outL.card = n - k := by
    let inL : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter fun i => x.1 ≤ i.1 ∧ i.1 < x.1 + k
    have hinL_card : inL.card = k := by
      have hbij : inL.card = (Finset.univ : Finset (Fin k)).card := by
        refine Finset.card_bij (fun i hi => ⟨i.1 - x.1, by
            rw [Finset.mem_filter] at hi; omega⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ hi₁ i₂ hi₂ h
          rw [Finset.mem_filter] at hi₁ hi₂
          have heq := congrArg Fin.val h
          dsimp at heq
          exact Fin.ext (by omega)
        · intro q _
          have hx := x.isLt
          have hq := q.isLt
          refine ⟨⟨x.1 + q.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Fin.ext (by dsimp; omega)⟩
          exact ⟨by dsimp; omega, by dsimp; omega⟩
      simpa using hbij
    have hpartL : outL.card = n - inL.card := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective]
      have hdisj : Disjoint
          ((Finset.univ : Finset (Fin n)).filter fun i => ¬(x.1 ≤ i.1 ∧ i.1 < x.1 + k)) inL := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact h1.2 h2.2
      have hunion :
          ((Finset.univ : Finset (Fin n)).filter fun i => ¬(x.1 ≤ i.1 ∧ i.1 < x.1 + k)) ∪ inL =
            Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, inL]
        tauto
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
      omega
    rw [hpartL, hinL_card]
  have houtR_card : outR.card = n - k := by
    let inR : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter fun j => y.1 ≤ j.1 ∧ j.1 < y.1 + k
    have hinR_card : inR.card = k := by
      have hbij : inR.card = (Finset.univ : Finset (Fin k)).card := by
        refine Finset.card_bij (fun j hj => ⟨j.1 - y.1, by
            rw [Finset.mem_filter] at hj; omega⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ hj₁ j₂ hj₂ h
          rw [Finset.mem_filter] at hj₁ hj₂
          have heq := congrArg Fin.val h
          dsimp at heq
          exact Fin.ext (by omega)
        · intro q _
          have hy := y.isLt
          have hq := q.isLt
          refine ⟨⟨y.1 + q.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Fin.ext (by dsimp; omega)⟩
          exact ⟨by dsimp; omega, by dsimp; omega⟩
      simpa using hbij
    have hpartR : outR.card = n - inR.card := by
      rw [Finset.card_image_of_injective _ Sum.inr_injective]
      have hdisj : Disjoint
          ((Finset.univ : Finset (Fin n)).filter fun j => ¬(y.1 ≤ j.1 ∧ j.1 < y.1 + k)) inR := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact h1.2 h2.2
      have hunion :
          ((Finset.univ : Finset (Fin n)).filter fun j => ¬(y.1 ≤ j.1 ∧ j.1 < y.1 + k)) ∪ inR =
            Finset.univ := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, inR]
        tauto
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
      omega
    rw [hpartR, hinR_card]
  have hbound_le : boundary.card ≤ 2 * (n - k) := by
    calc
      boundary.card ≤ outL.card + outR.card := Finset.card_union_le _ _
      _ = 2 * (n - k) := by rw [houtL_card, houtR_card]; ring
  have hout_cover : ∀ e ∈ M_out, ∃ v ∈ e, v ∈ boundary := by
    intro e he
    rw [Finset.mem_filter] at he
    have heG := hsub he.1
    unfold unpermMatchGraph at heG
    dsimp only at heG
    rcases Finset.mem_image.mp heG with ⟨p, hp, rfl⟩
    rw [Finset.mem_filter] at hp
    have hp_cond := hp.2
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false'] at hp_cond
    by_cases hi : x.1 ≤ p.1.1 ∧ p.1.1 < x.1 + k
    · by_cases hj : y.1 ≤ p.2.1 ∧ p.2.1 < y.1 + k
      · exfalso
        apply he.2
        have hq : p.1.1 + y.1 = p.2.1 + x.1 := by
          rcases hp_cond.2 with hns | hdiag
          · by_cases heq : p.1.1 = x.1 ∧ p.2.1 = y.1
            · omega
            · have hinS : inS n k x y p.1 p.2 = true := inS_eq_true_iff.mpr ⟨⟨hi.1, hi.2, hj.1, hj.2⟩, heq⟩
              simp [hinS] at hns
          · simp only [decide_eq_true_eq] at hdiag
            exact hdiag
        let q : Fin k := ⟨p.1.1 - x.1, by omega⟩
        refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have hp1 : (⟨x.1 + q.1, by have hx := x.isLt; have hq' := q.isLt; omega⟩ : Fin n) = p.1 :=
            Fin.ext (by dsimp [q]; omega)
          have hp2 : (⟨y.1 + q.1, by have hy := y.isLt; have hq' := q.isLt; omega⟩ : Fin n) = p.2 :=
            Fin.ext (by dsimp [q]; omega)
          rw [hp1, hp2]
          exact hp_cond.1
        · have hp1 : (⟨x.1 + q.1, by have hx := x.isLt; have hq' := q.isLt; omega⟩ : Fin n) = p.1 :=
            Fin.ext (by dsimp [q]; omega)
          have hp2 : (⟨y.1 + q.1, by have hy := y.isLt; have hq' := q.isLt; omega⟩ : Fin n) = p.2 :=
            Fin.ext (by dsimp [q]; omega)
          rw [hp1, hp2]
      · refine ⟨Sum.inr p.2, Sym2.mem_mk_right _ _, Finset.mem_union_right _ ?_⟩
        exact Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
    · refine ⟨Sum.inl p.1, Sym2.mem_mk_left _ _, Finset.mem_union_left _ ?_⟩
      exact Finset.mem_image.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
  have hout_le : M_out.card ≤ boundary.card :=
    card_le_card_of_isMatching_of_exists_mem M_out boundary
      (hmatch.subset M_out (Finset.filter_subset _ _)) hout_cover
  calc
    M.card = M_in.card + M_out.card := hpart
    _ ≤ D.card + boundary.card := Nat.add_le_add hin_le hout_le
    _ ≤ (unpermDiagEdges hk A X x y).card + 2 * (n - k) := Nat.add_le_add_left hbound_le _

/-- Explicit computable threshold `k₀ = 5_000_000` ensuring `2 * exp(-k / 20000) ≤ 1 / k^10`
for all `k ≥ k₀`. -/
theorem two_mul_exp_neg_div_le_inv_pow_ten {k : Nat} (hk : 5_000_000 ≤ k) :
    2 * Real.exp (-(k : ℝ) / 20000) ≤ 1 / (k : ℝ) ^ 10 := by
  let t : Nat := k / 20000
  have ht_ge : 250 ≤ t := by dsimp [t]; omega
  have hk_le : k ≤ 20000 * (t + 1) := by dsimp [t]; omega
  have ht_le_k : (t : ℝ) ≤ (k : ℝ) / 20000 := by
    have hmul : 20000 * t ≤ k := by dsimp [t]; exact Nat.mul_div_le k 20000
    have hmul_r : (20000 : ℝ) * (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmul
    linarith
  have hind : ∀ m : Nat, (2 : ℝ) * (20000 * ((250 + m : Nat) + 1 : ℝ)) ^ 10 ≤ (2 : ℝ) ^ (250 + m) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
        have hstep : ((250 + (m + 1) : Nat) + 1 : ℝ) ≤ ((252 : ℝ) / 251) * ((250 + m : Nat) + 1 : ℝ) := by
          push_cast
          have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          linarith
        have hpow_step : ((250 + (m + 1) : Nat) + 1 : ℝ) ^ 10 ≤
            ((252 : ℝ) / 251) ^ 10 * ((250 + m : Nat) + 1 : ℝ) ^ 10 := by
          have h1 := pow_le_pow_left₀ (by positivity) hstep 10
          rwa [mul_pow] at h1
        have hratio : ((252 : ℝ) / 251) ^ 10 ≤ 2 := by norm_num
        calc
          (2 : ℝ) * (20000 * ((250 + (m + 1) : Nat) + 1 : ℝ)) ^ 10
              = (2 : ℝ) * (20000 : ℝ) ^ 10 * ((250 + (m + 1) : Nat) + 1 : ℝ) ^ 10 := by ring
          _ ≤ (2 : ℝ) * (20000 : ℝ) ^ 10 * (2 * ((250 + m : Nat) + 1 : ℝ) ^ 10) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                calc
                  ((250 + (m + 1) : Nat) + 1 : ℝ) ^ 10
                      ≤ ((252 : ℝ) / 251) ^ 10 * ((250 + m : Nat) + 1 : ℝ) ^ 10 := hpow_step
                  _ ≤ 2 * ((250 + m : Nat) + 1 : ℝ) ^ 10 :=
                        mul_le_mul_of_nonneg_right hratio (by positivity)
          _ = 2 * ((2 : ℝ) * (20000 * ((250 + m : Nat) + 1 : ℝ)) ^ 10) := by ring
          _ ≤ 2 * (2 : ℝ) ^ (250 + m) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (2 : ℝ) ^ (250 + (m + 1)) := by rw [show 250 + (m + 1) = (250 + m) + 1 by omega, pow_succ']
  have hpoly : (2 : ℝ) * (k : ℝ) ^ 10 ≤ (2 : ℝ) ^ t := by
    let m := t - 250
    have hm : 250 + m = t := by omega
    have hk_r : (k : ℝ) ≤ 20000 * ((t : ℝ) + 1) := by exact_mod_cast hk_le
    have hk_pow : (k : ℝ) ^ 10 ≤ (20000 * ((t : ℝ) + 1)) ^ 10 :=
      pow_le_pow_left₀ (Nat.cast_nonneg k) hk_r 10
    have hind_t := hind m
    rw [hm] at hind_t
    exact le_trans (mul_le_mul_of_nonneg_left hk_pow (by norm_num)) (by simpa [hm] using hind_t)
  have hexp2 : (2 : ℝ) ^ t ≤ Real.exp ((k : ℝ) / 20000) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      (2 : ℝ) ^ t ≤ (Real.exp 1) ^ t := pow_le_pow_left₀ (by norm_num) h2e t
      _ = Real.exp (t : ℝ) := by rw [← Real.exp_nat_mul]; simp
      _ ≤ Real.exp ((k : ℝ) / 20000) := Real.exp_le_exp.mpr ht_le_k
  have hcomb : (2 : ℝ) * (k : ℝ) ^ 10 ≤ Real.exp ((k : ℝ) / 20000) := le_trans hpoly hexp2
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ 10 := pow_pos (by exact_mod_cast (by omega : 0 < k)) 10
  have hexp_pos : 0 < Real.exp ((k : ℝ) / 20000) := Real.exp_pos _
  rw [show (-(k : ℝ) / 20000) = -((k : ℝ) / 20000) by ring, Real.exp_neg]
  rw [div_eq_mul_inv, one_div]
  calc
    2 * (Real.exp ((k : ℝ) / 20000))⁻¹ ≤ 2 * ((2 : ℝ) * (k : ℝ) ^ 10)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact inv_anti₀ (by positivity) hcomb
    _ = ((k : ℝ) ^ 10)⁻¹ := by field_simp

/-- **`Lemma 5` (`Dark & Konrad '20`, Repaired with Explicit `k ≥ 5_000_000` Threshold &
`G - F` Endpoint Sandwich):**
With probability at least `1 - 1 / k^10` over uniform `X : BIndMatrix n`, the graph `G(A') - E_del`
(isomorphic to `unpermMatchGraph n k A X x y`) satisfies
`0.99 * k / 2 ≤ μ(G(A') - E_del) ≤ 1.01 * k / 2 + 2 * (n - k)`. -/
theorem dk20_lemma5_matching_number_bounds {n k : Nat} (hk_lo : 5_000_000 ≤ k) (hk_hi : k < n)
    (A : BIndMatrix n) (x y : Fin (n - k)) :
    open Classical in
    probEvent (unifProbDist (BIndMatrix n)) (fun X => ¬(
      (99 : ℝ) * (k : ℝ) / 200 ≤ (maxMatchingSize (unpermMatchGraph n k A X x y) : ℝ) ∧
      (maxMatchingSize (unpermMatchGraph n k A X x y) : ℝ) ≤
        (101 : ℝ) * (k : ℝ) / 200 + 2 * ((n - k : Nat) : ℝ))) ≤ 1 / (k : ℝ) ^ 10 := by
  classical
  have hk_le : k ≤ n := le_of_lt hk_hi
  let diagInd : Fin k → BIndMatrix n → Bool := fun q X =>
    xor (A ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
           ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩)
        (X ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
           ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩)
  have hmono :
      probEvent (unifProbDist (BIndMatrix n)) (fun X => ¬(
        (99 : ℝ) * (k : ℝ) / 200 ≤ (maxMatchingSize (unpermMatchGraph n k A X x y) : ℝ) ∧
        (maxMatchingSize (unpermMatchGraph n k A X x y) : ℝ) ≤
          (101 : ℝ) * (k : ℝ) / 200 + 2 * ((n - k : Nat) : ℝ))) ≤
      probEvent (unifProbDist (BIndMatrix n)) (fun X =>
        (1 / 200 : ℝ) * (k : ℝ) ≤ |(hitCount diagInd X : ℝ) - (1 / 2 : ℝ) * (k : ℝ)|) := by
    refine probEvent_mono _ fun X hbad => ?_
    by_contra hlt
    push Not at hlt
    have hdiag_lo : (99 : ℝ) * (k : ℝ) / 200 ≤ (hitCount diagInd X : ℝ) := by
      have habs := abs_lt.mp hlt
      linarith
    have hdiag_hi : (hitCount diagInd X : ℝ) ≤ (101 : ℝ) * (k : ℝ) / 200 := by
      have habs := abs_lt.mp hlt
      linarith
    have hcard_eq : (unpermDiagEdges hk_le A X x y).card = hitCount diagInd X :=
      unpermDiagEdges_card hk_le A X x y
    have h_lo_nat := unpermDiagEdges_le_maxMatchingSize hk_le A X x y
    have h_hi_nat := maxMatchingSize_le_diag_add_boundary hk_le A X x y
    rw [hcard_eq] at h_lo_nat h_hi_nat
    have h_lo_r : (hitCount diagInd X : ℝ) ≤ (maxMatchingSize (unpermMatchGraph n k A X x y) : ℝ) := by
      exact_mod_cast h_lo_nat
    have h_hi_r : (maxMatchingSize (unpermMatchGraph n k A X x y) : ℝ) ≤
        (hitCount diagInd X : ℝ) + 2 * ((n - k : Nat) : ℝ) := by
      exact_mod_cast h_hi_nat
    exact hbad ⟨le_trans hdiag_lo h_lo_r, le_trans h_hi_r (by linarith)⟩
  have hhoeff := ik10_hoeffding_two_sided (unifProbDist (BIndMatrix n)) diagInd
    (δ := 1 / 2) (η := 1 / 200) (by norm_num) (by norm_num) (by norm_num)
    (unifMatrix_diag_hasAllSubsetProdBound hk_le A x y)
    (unifMatrix_diag_not_hasAllSubsetProdBound hk_le A x y)
  have hexp_eq : -2 * ((1 : ℝ) / 200) ^ 2 * (k : ℝ) = -(k : ℝ) / 20000 := by ring
  rw [hexp_eq] at hhoeff
  exact le_trans (le_trans hmono hhoeff) (two_mul_exp_neg_div_le_inv_pow_ten hk_lo)

end BipartiteConstructionAndLemma5

/-! ## Section 3: `Lemma 6` Diagonal Permutation Symmetry & `[DK20-E5]` `Theorem 7` / `Corollary 8` -/

section Lemma6AndTheorem7

/-- Single-run coin space `(X, σ₁, σ₂, r_A)` for Alice and Bob's simulation of streaming algorithm `A`. -/
abbrev MatchRunCoin (n : Nat) (ACoin : Type) : Type :=
  BIndMatrix n × Equiv.Perm (Fin n) × Equiv.Perm (Fin n) × ACoin

/-- Uniform-matrix/permutation product distribution combined with `A.coinDist` on `MatchRunCoin`. -/
noncomputable def matchRunDist (n : Nat) {ACoin : Type} [Fintype ACoin]
    (D_A : ProbDist ACoin) : ProbDist (MatchRunCoin n ACoin) :=
  pairProbDist (unifProbDist (BIndMatrix n))
    (pairProbDist (unifProbDist (Equiv.Perm (Fin n)))
      (pairProbDist (unifProbDist (Equiv.Perm (Fin n))) D_A))

/-- Diagonal transposition swapping index `x + 0` with `x + q` inside `Fin n`. -/
def diagSwap {n k : Nat} (hk : k ≤ n) (x : Fin (n - k)) (q : Fin k) : Equiv.Perm (Fin n) :=
  let hx := x.isLt
  let hq := q.isLt
  Equiv.swap ⟨x.1, by omega⟩ ⟨x.1 + q.1, by omega⟩

/-- Measure-preserving involution `Φ_q` on `MatchRunCoin n ACoin` swapping diagonal position `0`
with position `q` in `(A ⊕ X)` while compensating in `(σ₁, σ₂)` so `A'` and `bobMatchDelStream`
remain bit-for-bit identical. -/
def phiSwap {n k : Nat} {ACoin : Type} (hk : k ≤ n) (A : BIndMatrix n)
    (x y : Fin (n - k)) (q : Fin k) (ω : MatchRunCoin n ACoin) : MatchRunCoin n ACoin :=
  let sx := diagSwap hk x q
  let sy := diagSwap hk y q
  let X' : BIndMatrix n := fun i j =>
    xor (A i j) (xor (A (sx i) (sy j)) (ω.1 (sx i) (sy j)))
  (X', ω.2.1 * sx, ω.2.2.1 * sy, ω.2.2.2)

/-- `phiSwap` is an involution (`phiSwap ∘ phiSwap = id`). -/
theorem phiSwap_involutive {n k : Nat} {ACoin : Type} (hk : k ≤ n) (A : BIndMatrix n)
    (x y : Fin (n - k)) (q : Fin k) (ω : MatchRunCoin n ACoin) :
    phiSwap hk A x y q (phiSwap hk A x y q ω) = ω := by
  rcases ω with ⟨X, σ₁, σ₂, rA⟩
  unfold phiSwap diagSwap
  dsimp only
  ext i j
  · simp only [Equiv.swap_apply_self]
    cases A i j <;> cases A _ _ <;> cases X i j <;> simp
  · simp [mul_assoc]
  · simp [mul_assoc]
  · rfl

/-- `phiSwap` preserves point probabilities under `matchRunDist`. -/
theorem matchRunDist_phiSwap_prob {n k : Nat} {ACoin : Type} [Fintype ACoin]
    (D_A : ProbDist ACoin) (hk : k ≤ n) (A : BIndMatrix n)
    (x y : Fin (n - k)) (q : Fin k) (ω : MatchRunCoin n ACoin) :
    (matchRunDist n D_A).p (phiSwap hk A x y q ω) = (matchRunDist n D_A).p ω := by
  rcases ω with ⟨X, σ₁, σ₂, rA⟩
  unfold matchRunDist pairProbDist unifProbDist phiSwap
  dsimp only

/-- `diagSwap` maps the `k`-window `[x, x + k)` onto itself. -/
theorem diagSwap_window_iff {n k : Nat} (hk : k ≤ n) (x : Fin (n - k)) (q : Fin k) (i : Fin n) :
    (x.1 ≤ (diagSwap hk x q i).1 ∧ (diagSwap hk x q i).1 < x.1 + k) ↔
      (x.1 ≤ i.1 ∧ i.1 < x.1 + k) := by
  unfold diagSwap
  have hx := x.isLt
  have hq := q.isLt
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · simp [h1]; omega
  · simp [h2]; omega
  · exact Iff.rfl

/-- Under `phiSwap`, Alice's permuted matrix `permXorMatrix` is bit-for-bit identical. -/
theorem permXorMatrix_phiSwap {n k : Nat} {ACoin : Type} (hk : k ≤ n) (A : BIndMatrix n)
    (x y : Fin (n - k)) (q : Fin k) (ω : MatchRunCoin n ACoin) :
    permXorMatrix A (phiSwap hk A x y q ω).1 (phiSwap hk A x y q ω).2.1
        (phiSwap hk A x y q ω).2.2.1 =
      permXorMatrix A ω.1 ω.2.1 ω.2.2.1 := by
  funext u v
  unfold permXorMatrix phiSwap
  dsimp only [Equiv.Perm.coe_mul, Function.comp_apply]
  have hsym1 : (ω.2.1 * diagSwap hk x q).symm u = diagSwap hk x q (ω.2.1.symm u) := by
    apply (ω.2.1 * diagSwap hk x q).injective
    rw [Equiv.apply_symm_apply, Equiv.Perm.mul_apply]
    have hself : diagSwap hk x q (diagSwap hk x q (ω.2.1.symm u)) = ω.2.1.symm u :=
      Equiv.swap_apply_self _ _ _
    rw [hself, Equiv.apply_symm_apply]
  have hsym2 : (ω.2.2.1 * diagSwap hk y q).symm v = diagSwap hk y q (ω.2.2.1.symm v) := by
    apply (ω.2.2.1 * diagSwap hk y q).injective
    rw [Equiv.apply_symm_apply, Equiv.Perm.mul_apply]
    have hself : diagSwap hk y q (diagSwap hk y q (ω.2.2.1.symm v)) = ω.2.2.1.symm v :=
      Equiv.swap_apply_self _ _ _
    rw [hself, Equiv.apply_symm_apply]
  rw [hsym1, hsym2]
  have hdd1 : diagSwap hk x q (diagSwap hk x q (ω.2.1.symm u)) = ω.2.1.symm u :=
    Equiv.swap_apply_self _ _ _
  have hdd2 : diagSwap hk y q (diagSwap hk y q (ω.2.2.1.symm v)) = ω.2.2.1.symm v :=
    Equiv.swap_apply_self _ _ _
  rw [hdd1, hdd2]
  cases A _ _ <;> cases ω.1 _ _ <;> simp

/-- Under `phiSwap`, Bob's deletion stream `bobMatchDelStream` on canonical `trueBIndQuery` is
bit-for-bit identical. -/
theorem bobMatchDelStream_phiSwap {n k : Nat} {ACoin : Type} (hk : k ≤ n) (A : BIndMatrix n)
    (x y : Fin (n - k)) (q : Fin k) (ω : MatchRunCoin n ACoin) :
    bobMatchDelStream (trueBIndQuery n k A x y) (phiSwap hk A x y q ω).1
        (phiSwap hk A x y q ω).2.1 (phiSwap hk A x y q ω).2.2.1 =
      bobMatchDelStream (trueBIndQuery n k A x y) ω.1 ω.2.1 ω.2.2.1 := by
  unfold bobMatchDelStream
  congr 1
  refine List.filter_congr fun p _ => ?_
  unfold matchDelPred trueBIndQuery trueSubMatrix
  dsimp only
  have hsym1 : (phiSwap hk A x y q ω).2.1.symm p.1 = diagSwap hk x q (ω.2.1.symm p.1) := by
    dsimp only [phiSwap]
    apply (ω.2.1 * diagSwap hk x q).injective
    rw [Equiv.apply_symm_apply, Equiv.Perm.mul_apply]
    have hself : diagSwap hk x q (diagSwap hk x q (ω.2.1.symm p.1)) = ω.2.1.symm p.1 :=
      Equiv.swap_apply_self _ _ _
    rw [hself, Equiv.apply_symm_apply]
  have hsym2 : (phiSwap hk A x y q ω).2.2.1.symm p.2 = diagSwap hk y q (ω.2.2.1.symm p.2) := by
    dsimp only [phiSwap]
    apply (ω.2.2.1 * diagSwap hk y q).injective
    rw [Equiv.apply_symm_apply, Equiv.Perm.mul_apply]
    have hself : diagSwap hk y q (diagSwap hk y q (ω.2.2.1.symm p.2)) = ω.2.2.1.symm p.2 :=
      Equiv.swap_apply_self _ _ _
    rw [hself, Equiv.apply_symm_apply]
  rw [hsym1, hsym2]
  let i := ω.2.1.symm p.1
  let j := ω.2.2.1.symm p.2
  change
    (inS n k x y (diagSwap hk x q i) (diagSwap hk y q j) &&
      !(decide ((diagSwap hk x q i).1 + y.1 = (diagSwap hk y q j).1 + x.1)) &&
      xor (if inS n k x y (diagSwap hk x q i) (diagSwap hk y q j) then
        A (diagSwap hk x q i) (diagSwap hk y q j) else false)
        ((phiSwap hk A x y q ω).1 (diagSwap hk x q i) (diagSwap hk y q j))) =
    (inS n k x y i j && !(decide (i.1 + y.1 = j.1 + x.1)) &&
      xor (if inS n k x y i j then A i j else false) (ω.1 i j))
  have hwin1 := diagSwap_window_iff hk x q i
  have hwin2 := diagSwap_window_iff hk y q j
  have hdiag_iff :
      ((diagSwap hk x q i).1 + y.1 = (diagSwap hk y q j).1 + x.1) ↔ (i.1 + y.1 = j.1 + x.1) := by
    unfold diagSwap
    have hx := x.isLt; have hy := y.isLt; have hq := q.isLt
    rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
    split_ifs with h1 h2 h3 h4 <;> simp_all [Fin.ext_iff] <;> omega
  have hregion :
      (inS n k x y (diagSwap hk x q i) (diagSwap hk y q j) &&
        !(decide ((diagSwap hk x q i).1 + y.1 = (diagSwap hk y q j).1 + x.1))) =
      (inS n k x y i j && !(decide (i.1 + y.1 = j.1 + x.1))) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, inS_eq_true_iff]
    constructor
    · rintro ⟨⟨⟨hi1, hi2, hj1, hj2⟩, _⟩, hnd⟩
      have hi' := hwin1.mp ⟨hi1, hi2⟩
      have hj' := hwin2.mp ⟨hj1, hj2⟩
      have hnd' : i.1 + y.1 ≠ j.1 + x.1 := fun h => hnd (hdiag_iff.mpr h)
      refine ⟨⟨⟨hi'.1, hi'.2, hj'.1, hj'.2⟩, fun ⟨hix, hjy⟩ => hnd' (by omega)⟩, hnd'⟩
    · rintro ⟨⟨⟨hi1, hi2, hj1, hj2⟩, _⟩, hnd⟩
      have hi' := hwin1.mpr ⟨hi1, hi2⟩
      have hj' := hwin2.mpr ⟨hj1, hj2⟩
      have hnd' : (diagSwap hk x q i).1 + y.1 ≠ (diagSwap hk y q j).1 + x.1 :=
        fun h => hnd (hdiag_iff.mp h)
      refine ⟨⟨⟨hi'.1, hi'.2, hj'.1, hj'.2⟩, fun ⟨hix, hjy⟩ => hnd' (by omega)⟩, hnd'⟩
  rw [hregion]
  by_cases hr : (inS n k x y i j && !(decide (i.1 + y.1 = j.1 + x.1))) = true
  · have hleft_in : inS n k x y (diagSwap hk x q i) (diagSwap hk y q j) = true := by
      have h1 := hregion ▸ hr
      exact (Bool.and_eq_true _ _ |>.mp h1).1
    have hright_in : inS n k x y i j = true := (Bool.and_eq_true _ _ |>.mp hr).1
    simp only [Bool.true_and, hleft_in, hright_in, ↓reduceIte]
    unfold phiSwap
    dsimp only
    have hid1 : diagSwap hk x q (diagSwap hk x q i) = i := Equiv.swap_apply_self _ _ _
    have hid2 : diagSwap hk y q (diagSwap hk y q j) = j := Equiv.swap_apply_self _ _ _
    rw [hid1, hid2]
    cases A _ _ <;> cases A i j <;> cases ω.1 i j <;> simp
  · simp [hr]

/-- Under `phiSwap`, `unpermMatchGraph` transforms isomorphically (`maxMatchingSize` invariant). -/
theorem maxMatchingSize_unperm_phiSwap {n k : Nat} {ACoin : Type} (hk : k ≤ n) (A : BIndMatrix n)
    (x y : Fin (n - k)) (q : Fin k) (ω : MatchRunCoin n ACoin) :
    maxMatchingSize (unpermMatchGraph n k A (phiSwap hk A x y q ω).1 x y) =
      maxMatchingSize (unpermMatchGraph n k A ω.1 x y) := by
  have h1 := maxMatchingSize_unperm_eq_final A (phiSwap hk A x y q ω).1 x y
    (phiSwap hk A x y q ω).2.1 (phiSwap hk A x y q ω).2.2.1
    (isValidSimpleGraphStream_match A _ x y _ _)
  have h2 := maxMatchingSize_unperm_eq_final A ω.1 x y ω.2.1 ω.2.2.1
    (isValidSimpleGraphStream_match A _ x y _ _)
  rw [h1, h2]
  have hstream :
      matchFullStream A (phiSwap hk A x y q ω).1 (phiSwap hk A x y q ω).2.1
          (phiSwap hk A x y q ω).2.2.1 (trueBIndQuery n k A x y) =
        matchFullStream A ω.1 ω.2.1 ω.2.2.1 (trueBIndQuery n k A x y) := by
    unfold matchFullStream
    rw [permXorMatrix_phiSwap, bobMatchDelStream_phiSwap]
  have hG_eq :
      (streamFinalGraph
          (matchFullStream A (phiSwap hk A x y q ω).1 (phiSwap hk A x y q ω).2.1
            (phiSwap hk A x y q ω).2.2.1 (trueBIndQuery n k A x y))
          (isValidSimpleGraphStream_match A _ x y _ _)).edges =
        (streamFinalGraph
          (matchFullStream A ω.1 ω.2.1 ω.2.2.1 (trueBIndQuery n k A x y))
          (isValidSimpleGraphStream_match A _ x y _ _)).edges := by
    simp [streamFinalGraph, hstream]
  simp only [maxMatchingSize, hG_eq]

/-- Single-run matching edge returned by Bob after applying the repaired `< mTarget k C` guard. -/
noncomputable def runTrimmedMatching {n k S : Nat}
    (A_alg : RandDynStreamAlgo (BipVert n) (Finset (Sym2 (BipVert n))) S)
    (C : ℝ) (A : BIndMatrix n) (x y : Fin (n - k)) (ω : MatchRunCoin n A_alg.Coin) :
    Finset (Sym2 (BipVert n)) :=
  let σ := matchFullStream A ω.1 ω.2.1 ω.2.2.1 (trueBIndQuery n k A x y)
  let M' := (A_alg.algo ω.2.2.2).eval σ
  trimMatching (mTarget k C) M'

/-- Indicator event `Q = true` in a single run: the edge `(σ₁ x, σ₂ y)` belongs to Bob's trimmed
matching `M`. -/
noncomputable def runReportedTarget {n k S : Nat}
    (A_alg : RandDynStreamAlgo (BipVert n) (Finset (Sym2 (BipVert n))) S)
    (C : ℝ) (A : BIndMatrix n) (x y : Fin (n - k)) (ω : MatchRunCoin n A_alg.Coin) : Bool :=
  open Classical in
  decide (bipEdge (ω.2.1 ⟨x.1, by have hx := x.isLt; omega⟩)
    (ω.2.2.1 ⟨y.1, by have hy := y.isLt; omega⟩) ∈ runTrimmedMatching A_alg C A x y ω)

/-- Single-run good-graph event: `0.99 * k / 2 ≤ μ(G(A') - E_del) ≤ 1.01 * k / 2 + 2(n - k)`. -/
def runGoodGraph {n k : Nat} {ACoin : Type} (A : BIndMatrix n) (x y : Fin (n - k))
    (ω : MatchRunCoin n ACoin) : Prop :=
  (99 : ℝ) * (k : ℝ) / 200 ≤ (maxMatchingSize (unpermMatchGraph n k A ω.1 x y) : ℝ) ∧
  (maxMatchingSize (unpermMatchGraph n k A ω.1 x y) : ℝ) ≤
    (101 : ℝ) * (k : ℝ) / 200 + 2 * ((n - k : Nat) : ℝ)

/-- Single-run streaming-algorithm success event: `M'` is a valid matching in `G(A') - E_del`
satisfying `μ(G(A') - E_del) ≤ C * |M'|`. -/
def runAlgoSucc {n k S : Nat}
    (A_alg : RandDynStreamAlgo (BipVert n) (Finset (Sym2 (BipVert n))) S)
    (C : ℝ) (A : BIndMatrix n) (x y : Fin (n - k)) (ω : MatchRunCoin n A_alg.Coin) : Prop :=
  let σ := matchFullStream A ω.1 ω.2.1 ω.2.2.1 (trueBIndQuery n k A x y)
  let hval := isValidSimpleGraphStream_match A ω.1 x y ω.2.1 ω.2.2.1
  let G := streamFinalGraph σ hval
  let M' := (A_alg.algo ω.2.2.2).eval σ
  M' ⊆ G.edges ∧ IsMatching M' ∧ (maxMatchingSize G : ℝ) ≤ C * (M'.card : ℝ)

/-- In any run where `runGoodGraph` and `runAlgoSucc` both hold (`1 ≤ C`), `mTarget k C ≤ |M'|`
so Bob NEVER resets `M = ∅`, and whenever `runReportedTarget = true`, `(A ⊕ X)_{x,y} = true`. -/
theorem run_good_succ_correct {n k S : Nat}
    (A_alg : RandDynStreamAlgo (BipVert n) (Finset (Sym2 (BipVert n))) S)
    {C : ℝ} (hC : 1 ≤ C) (A : BIndMatrix n) (x y : Fin (n - k))
    (ω : MatchRunCoin n A_alg.Coin)
    (hG : runGoodGraph A x y ω) (hS : runAlgoSucc A_alg C A x y ω) :
    mTarget k C ≤ ((A_alg.algo ω.2.2.2).eval
      (matchFullStream A ω.1 ω.2.1 ω.2.2.1 (trueBIndQuery n k A x y))).card ∧
    (runReportedTarget A_alg C A x y ω = true →
      xor (A ⟨x.1, by have hx := x.isLt; omega⟩ ⟨y.1, by have hy := y.isLt; omega⟩)
          (ω.1 ⟨x.1, by have hx := x.isLt; omega⟩ ⟨y.1, by have hy := y.isLt; omega⟩) = true) := by
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hmu_eq := maxMatchingSize_unperm_eq_final A ω.1 x y ω.2.1 ω.2.2.1
    (isValidSimpleGraphStream_match A ω.1 x y ω.2.1 ω.2.2.1)
  have hm_le : mTarget k C ≤ ((A_alg.algo ω.2.2.2).eval
      (matchFullStream A ω.1 ω.2.1 ω.2.2.1 (trueBIndQuery n k A x y))).card := by
    unfold mTarget
    rw [Nat.ceil_le]
    have h1 := hG.1
    have h2 := hS.2.2
    rw [← hmu_eq] at h2
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨hm_le, fun hrep => ?_⟩
  classical
  unfold runReportedTarget at hrep
  rw [decide_eq_true_eq] at hrep
  have htrim := trimMatching_spec hm_le
  have hedge : bipEdge (ω.2.1 ⟨x.1, by have hx := x.isLt; omega⟩)
      (ω.2.2.1 ⟨y.1, by have hy := y.isLt; omega⟩) ∈
      (streamFinalGraph _ (isValidSimpleGraphStream_match A ω.1 x y ω.2.1 ω.2.2.1)).edges :=
    hS.1 (htrim.1 hrep)
  rw [← bipPermEquiv_matchGraph_edges A ω.1 x y ω.2.1 ω.2.2.1] at hedge
  rcases Finset.mem_image.mp hedge with ⟨e₀, he₀, he_eq⟩
  have hpre : e₀ = bipEdge ⟨x.1, by have hx := x.isLt; omega⟩
      ⟨y.1, by have hy := y.isLt; omega⟩ := by
    apply Sym2.map.injective (bipPermEquiv ω.2.1 ω.2.2.1).injective
    exact he_eq
  subst hpre
  unfold unpermMatchGraph at he₀
  dsimp only at he₀
  rcases Finset.mem_image.mp he₀ with ⟨p, hp, hpeq⟩
  have hp_eq := @bipEdge_injective n p
    (⟨x.1, by have hx := x.isLt; omega⟩, ⟨y.1, by have hy := y.isLt; omega⟩) hpeq
  have hp1 : p.1 = ⟨x.1, by have hx := x.isLt; omega⟩ := (Prod.ext_iff.mp hp_eq).1
  have hp2 : p.2 = ⟨y.1, by have hy := y.isLt; omega⟩ := (Prod.ext_iff.mp hp_eq).2
  rw [Finset.mem_filter] at hp
  have hax := (Bool.and_eq_true _ _ |>.mp hp.2).1
  simpa [hp1, hp2] using hax

/-- **`Lemma 6` (`Dark & Konrad '20`, Diagonal Permutation Symmetry via `Φ_q`):**
On any predicate `Ev` that is invariant under `phiSwap` (such as `runGoodGraph ∧ runAlgoSucc` or its
negation), and for `Q = runReportedTarget`:
1. If `Ev` implies `runGoodGraph ∧ runAlgoSucc` (`1 ≤ C`), then
   `((mTarget k C - 2 * (n - k)) : ℝ) * Pr[Ev] ≤ (k : ℝ) * Pr[Ev ∧ Q = true]`.
2. For any `phiSwap`-invariant event `Ev`,
   `(k : ℝ) * Pr[Ev ∧ Q = true] ≤ (mTarget k C : ℝ) * Pr[Ev]`. -/
theorem dk20_lemma6_diagonal_symmetry {n k S : Nat} (hk : k ≤ n)
    (A_alg : RandDynStreamAlgo (BipVert n) (Finset (Sym2 (BipVert n))) S)
    {C : ℝ} (hC : 1 ≤ C) (A : BIndMatrix n) (x y : Fin (n - k))
    (Ev : MatchRunCoin n A_alg.Coin → Prop) [DecidablePred Ev]
    (hEv_inv : ∀ q : Fin k, ∀ ω, Ev (phiSwap hk A x y q ω) ↔ Ev ω) :
    ((k : ℝ) * probEvent (matchRunDist n A_alg.coinDist)
        (fun ω => Ev ω ∧ runReportedTarget A_alg C A x y ω = true) ≤
      (mTarget k C : ℝ) * probEvent (matchRunDist n A_alg.coinDist) Ev) ∧
    ((∀ ω, Ev ω → runGoodGraph A x y ω ∧ runAlgoSucc A_alg C A x y ω) →
      ((mTarget k C : ℝ) - 2 * ((n - k : Nat) : ℝ)) *
          probEvent (matchRunDist n A_alg.coinDist) Ev ≤
        (k : ℝ) * probEvent (matchRunDist n A_alg.coinDist)
          (fun ω => Ev ω ∧ runReportedTarget A_alg C A x y ω = true)) := by
  classical
  let D := matchRunDist n A_alg.coinDist
  let diagE : Fin k → MatchRunCoin n A_alg.Coin → Sym2 (BipVert n) := fun q ω =>
    bipEdge (ω.2.1 ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩)
            (ω.2.2.1 ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩)
  have hphi_target : ∀ q ω,
      bipEdge ((phiSwap hk A x y q ω).2.1 ⟨x.1, by have hx := x.isLt; omega⟩)
              ((phiSwap hk A x y q ω).2.2.1 ⟨y.1, by have hy := y.isLt; omega⟩) =
        diagE q ω := by
    intro q ω
    unfold diagE phiSwap diagSwap
    dsimp only [Equiv.Perm.coe_mul, Function.comp_apply]
    simp
  have hphi_trim : ∀ q ω,
      runTrimmedMatching A_alg C A x y (phiSwap hk A x y q ω) =
        runTrimmedMatching A_alg C A x y ω := by
    intro q ω
    unfold runTrimmedMatching matchFullStream
    rw [permXorMatrix_phiSwap, bobMatchDelStream_phiSwap]
    rfl
  have hsum_q : ∀ q : Fin k,
      probEvent D (fun ω => Ev ω ∧ runReportedTarget A_alg C A x y ω = true) =
        probEvent D (fun ω => Ev ω ∧ diagE q ω ∈ runTrimmedMatching A_alg C A x y ω) := by
    intro q
    unfold probEvent
    symm
    let φ : Equiv.Perm (MatchRunCoin n A_alg.Coin) :=
      { toFun := phiSwap hk A x y q
        invFun := phiSwap hk A x y q
        left_inv := phiSwap_involutive hk A x y q
        right_inv := phiSwap_involutive hk A x y q }
    refine Fintype.sum_equiv φ _ _ fun ω => ?_
    change (if Ev ω ∧ diagE q ω ∈ runTrimmedMatching A_alg C A x y ω then D.p ω else 0) =
      (if Ev (phiSwap hk A x y q ω) ∧
          runReportedTarget A_alg C A x y (phiSwap hk A x y q ω) = true then
        D.p (phiSwap hk A x y q ω) else 0)
    have hprob := matchRunDist_phiSwap_prob A_alg.coinDist hk A x y q ω
    have hrep :
        (runReportedTarget A_alg C A x y (phiSwap hk A x y q ω) = true) ↔
          (diagE q ω ∈ runTrimmedMatching A_alg C A x y ω) := by
      unfold runReportedTarget
      rw [decide_eq_true_eq, hphi_target, hphi_trim]
    have hev := hEv_inv q ω
    by_cases h1 : Ev (phiSwap hk A x y q ω) ∧ runReportedTarget A_alg C A x y (phiSwap hk A x y q ω) = true
    · have h2 : Ev ω ∧ diagE q ω ∈ runTrimmedMatching A_alg C A x y ω := ⟨hev.mp h1.1, hrep.mp h1.2⟩
      simp only [h1.1, h1.2, h2.1, h2.2, and_self, ↓reduceIte]
      exact hprob.symm
    · have h2 : ¬(Ev ω ∧ diagE q ω ∈ runTrimmedMatching A_alg C A x y ω) :=
        fun ⟨ha, hb⟩ => h1 ⟨hev.mpr ha, hrep.mpr hb⟩
      simp only [h1, h2, ↓reduceIte]
  have hdouble :
      (k : ℝ) * probEvent D (fun ω => Ev ω ∧ runReportedTarget A_alg C A x y ω = true) =
        ∑ ω : MatchRunCoin n A_alg.Coin,
          if Ev ω then D.p ω *
            (((Finset.univ : Finset (Fin k)).filter
              (fun q => diagE q ω ∈ runTrimmedMatching A_alg C A x y ω)).card : ℝ) else 0 := by
    calc
      (k : ℝ) * probEvent D (fun ω => Ev ω ∧ runReportedTarget A_alg C A x y ω = true)
          = ∑ _q : Fin k, probEvent D (fun ω => Ev ω ∧ runReportedTarget A_alg C A x y ω = true) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ q : Fin k, probEvent D (fun ω => Ev ω ∧ diagE q ω ∈ runTrimmedMatching A_alg C A x y ω) :=
            Finset.sum_congr rfl fun q _ => hsum_q q
      _ = ∑ ω : MatchRunCoin n A_alg.Coin,
            ∑ q : Fin k, if Ev ω ∧ diagE q ω ∈ runTrimmedMatching A_alg C A x y ω then D.p ω else 0 := by
              unfold probEvent; rw [Finset.sum_comm]
      _ = ∑ ω : MatchRunCoin n A_alg.Coin,
            if Ev ω then D.p ω *
              (((Finset.univ : Finset (Fin k)).filter
                (fun q => diagE q ω ∈ runTrimmedMatching A_alg C A x y ω)).card : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun ω _ => ?_
              by_cases hE : Ev ω
              · simp only [hE, true_and, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                ring
              · simp [hE]
  have hdiag_inj : ∀ ω, Function.Injective (fun q : Fin k => diagE q ω) := by
    intro ω q₁ q₂ h
    have hpeq := @bipEdge_injective n
      (ω.2.1 ⟨x.1 + q₁.1, by have hx := x.isLt; have hq := q₁.isLt; omega⟩,
       ω.2.2.1 ⟨y.1 + q₁.1, by have hy := y.isLt; have hq := q₁.isLt; omega⟩)
      (ω.2.1 ⟨x.1 + q₂.1, by have hx := x.isLt; have hq := q₂.isLt; omega⟩,
       ω.2.2.1 ⟨y.1 + q₂.1, by have hy := y.isLt; have hq := q₂.isLt; omega⟩) h
    have hx := congrArg (fun z => ω.2.1.symm z.1) hpeq
    simp only [Equiv.symm_apply_apply, Fin.ext_iff] at hx
    exact Fin.ext (by omega)
  constructor
  · rw [hdouble]
    calc
      ∑ ω : MatchRunCoin n A_alg.Coin,
          (if Ev ω then D.p ω * (((Finset.univ : Finset (Fin k)).filter
            (fun q => diagE q ω ∈ runTrimmedMatching A_alg C A x y ω)).card : ℝ) else 0)
          ≤ ∑ ω : MatchRunCoin n A_alg.Coin,
              (if Ev ω then D.p ω * (mTarget k C : ℝ) else 0) := by
                refine Finset.sum_le_sum fun ω _ => ?_
                by_cases hE : Ev ω
                · simp only [hE, ↓reduceIte]
                  refine mul_le_mul_of_nonneg_left ?_ (D.nonneg ω)
                  have hcard_le :
                      ((Finset.univ : Finset (Fin k)).filter
                        (fun q => diagE q ω ∈ runTrimmedMatching A_alg C A x y ω)).card ≤
                        mTarget k C := by
                    have himg :
                        ((Finset.univ : Finset (Fin k)).filter
                          (fun q => diagE q ω ∈ runTrimmedMatching A_alg C A x y ω)).card ≤
                          (runTrimmedMatching A_alg C A x y ω).card := by
                      rw [← Finset.card_image_of_injective _ (hdiag_inj ω)]
                      refine Finset.card_le_card fun e he => ?_
                      rcases Finset.mem_image.mp he with ⟨q, hq, rfl⟩
                      exact (Finset.mem_filter.mp hq).2
                    have htrim_le : (runTrimmedMatching A_alg C A x y ω).card ≤ mTarget k C := by
                      dsimp only [runTrimmedMatching, trimMatching]
                      split_ifs with h
                      · exact le_of_eq (Finset.exists_subset_card_eq h).choose_spec.2
                      · simp
                    exact le_trans himg htrim_le
                  exact_mod_cast hcard_le
                · simp [hE]
      _ = (mTarget k C : ℝ) * probEvent D Ev := by
            unfold probEvent
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ => ?_
            split_ifs <;> ring
  · intro himp
    rw [hdouble]
    have hlow : ∀ ω, Ev ω →
        ((mTarget k C : ℝ) - 2 * ((n - k : Nat) : ℝ)) ≤
          (((Finset.univ : Finset (Fin k)).filter
            (fun q => diagE q ω ∈ runTrimmedMatching A_alg C A x y ω)).card : ℝ) := by
      intro ω hE
      rcases himp ω hE with ⟨hG, hS⟩
      have hgs := run_good_succ_correct A_alg hC A x y ω hG hS
      have htrim := trimMatching_spec hgs.1
      let M := runTrimmedMatching A_alg C A x y ω
      have hM_card : M.card = mTarget k C := htrim.2
      have hM_sub : M ⊆ (streamFinalGraph _ (isValidSimpleGraphStream_match A ω.1 x y ω.2.1 ω.2.2.1)).edges :=
        Finset.Subset.trans htrim.1 hS.1
      have hM_match : IsMatching M := hS.2.1.subset M htrim.1
      let inU : Finset (BipVert n) :=
        ((Finset.univ : Finset (Fin k)).image fun q =>
          Sum.inl (ω.2.1 ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩)) ∪
        ((Finset.univ : Finset (Fin k)).image fun q =>
          Sum.inr (ω.2.2.1 ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩))
      let outU : Finset (BipVert n) := Finset.univ \ inU
      have hinU_card : inU.card = 2 * k := by
        have hdisj : Disjoint
            ((Finset.univ : Finset (Fin k)).image fun q =>
              Sum.inl (ω.2.1 ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩))
            ((Finset.univ : Finset (Fin k)).image fun q =>
              Sum.inr (ω.2.2.1 ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩)) := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          rcases Finset.mem_image.mp hv1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hv2 with ⟨_, _, h2⟩
          cases h2
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective,
          Finset.card_image_of_injective]
        · simp; ring
        · intro q₁ q₂ h; have h1 := Sum.inr.inj h; have h2 := ω.2.2.1.injective h1
          exact Fin.ext (by simp [Fin.ext_iff] at h2; omega)
        · intro q₁ q₂ h; have h1 := Sum.inl.inj h; have h2 := ω.2.1.injective h1
          exact Fin.ext (by simp [Fin.ext_iff] at h2; omega)
      have houtU_card : outU.card = 2 * (n - k) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_sum,
          Fintype.card_fin, hinU_card]
        omega
      let M_in := M.filter (fun e => e ∈ (Finset.univ : Finset (Fin k)).image (fun q => diagE q ω))
      let M_out := M.filter (fun e => e ∉ (Finset.univ : Finset (Fin k)).image (fun q => diagE q ω))
      have hM_part : M.card = M_in.card + M_out.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext e; simp only [M_in, M_out, Finset.mem_union, Finset.mem_filter]; tauto
        · rw [Finset.disjoint_left]; intro e he1 he2; rw [Finset.mem_filter] at he1 he2; exact he2.2 he1.2
      have hM_out_cover : ∀ e ∈ M_out, ∃ v ∈ e, v ∈ outU := by
        intro e he
        rw [Finset.mem_filter] at he
        have heG := hM_sub he.1
        rw [← bipPermEquiv_matchGraph_edges A ω.1 x y ω.2.1 ω.2.2.1] at heG
        rcases Finset.mem_image.mp heG with ⟨e₀, he₀, rfl⟩
        unfold unpermMatchGraph at he₀
        dsimp only at he₀
        rcases Finset.mem_image.mp he₀ with ⟨p, hp, rfl⟩
        rw [Finset.mem_filter] at hp
        have hp_cond := hp.2
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          Bool.not_eq_false'] at hp_cond
        have hmap : Sym2.map (bipPermEquiv ω.2.1 ω.2.2.1) (bipEdge p.1 p.2) =
            bipEdge (ω.2.1 p.1) (ω.2.2.1 p.2) := rfl
        rw [hmap] at he ⊢
        by_cases hi : x.1 ≤ p.1.1 ∧ p.1.1 < x.1 + k
        · by_cases hj : y.1 ≤ p.2.1 ∧ p.2.1 < y.1 + k
          · exfalso
            apply he.2
            have hdiag : p.1.1 + y.1 = p.2.1 + x.1 := by
              rcases hp_cond.2 with hns | hd
              · by_cases heq : p.1.1 = x.1 ∧ p.2.1 = y.1
                · omega
                · have hins := inS_eq_true_iff.mpr ⟨⟨hi.1, hi.2, hj.1, hj.2⟩, heq⟩
                  simp [hins] at hns
              · simpa using hd
            let q : Fin k := ⟨p.1.1 - x.1, by omega⟩
            refine Finset.mem_image.mpr ⟨q, Finset.mem_univ _, ?_⟩
            unfold diagE
            have h1 : (⟨x.1 + q.1, by have hx := x.isLt; have hq' := q.isLt; omega⟩ : Fin n) = p.1 :=
              Fin.ext (by dsimp [q]; omega)
            have h2 : (⟨y.1 + q.1, by have hy := y.isLt; have hq' := q.isLt; omega⟩ : Fin n) = p.2 :=
              Fin.ext (by dsimp [q]; omega)
            rw [h1, h2]
          · refine ⟨Sum.inr (ω.2.2.1 p.2), Sym2.mem_mk_right _ _,
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩⟩
            rcases Finset.mem_union.mp hmem with hL | hR
            · rcases Finset.mem_image.mp hL with ⟨_, _, hcon⟩; cases hcon
            · rcases Finset.mem_image.mp hR with ⟨q, _, hcon⟩
              have hinj := ω.2.2.1.injective (Sum.inr.inj hcon)
              have hq_lt := q.isLt
              exact hj ⟨by rw [← hinj]; dsimp; omega, by rw [← hinj]; dsimp; omega⟩
        · refine ⟨Sum.inl (ω.2.1 p.1), Sym2.mem_mk_left _ _,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩⟩
          rcases Finset.mem_union.mp hmem with hL | hR
          · rcases Finset.mem_image.mp hL with ⟨q, _, hcon⟩
            have hinj := ω.2.1.injective (Sum.inl.inj hcon)
            have hq_lt := q.isLt
            exact hi ⟨by rw [← hinj]; dsimp; omega, by rw [← hinj]; dsimp; omega⟩
          · rcases Finset.mem_image.mp hR with ⟨_, _, hcon⟩; cases hcon
      have hM_out_le : M_out.card ≤ 2 * (n - k) := by
        rw [← houtU_card]
        exact card_le_card_of_isMatching_of_exists_mem M_out outU
          (hM_match.subset M_out (Finset.filter_subset _ _)) hM_out_cover
      have hM_in_eq :
          M_in.card = ((Finset.univ : Finset (Fin k)).filter
            (fun q => diagE q ω ∈ M)).card := by
        symm
        rw [← Finset.card_image_of_injective _ (hdiag_inj ω)]
        congr 1
        ext e
        simp only [M_in, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨q, hq, rfl⟩; exact ⟨hq, q, rfl⟩
        · rintro ⟨heM, q, rfl⟩; exact ⟨q, heM, rfl⟩
      have hle_nat : mTarget k C ≤ ((Finset.univ : Finset (Fin k)).filter
          (fun q => diagE q ω ∈ M)).card + 2 * (n - k) := by
        rw [← hM_in_eq, ← hM_card, hM_part]
        exact Nat.add_le_add_left hM_out_le _
      have hle_r : (mTarget k C : ℝ) ≤ (((Finset.univ : Finset (Fin k)).filter
          (fun q => diagE q ω ∈ M)).card : ℝ) + 2 * ((n - k : Nat) : ℝ) := by
        exact_mod_cast hle_nat
      linarith
    calc
      ((mTarget k C : ℝ) - 2 * ((n - k : Nat) : ℝ)) * probEvent D Ev
          = ∑ ω : MatchRunCoin n A_alg.Coin,
              if Ev ω then D.p ω * ((mTarget k C : ℝ) - 2 * ((n - k : Nat) : ℝ)) else 0 := by
                unfold probEvent
                rw [mul_comm, Finset.sum_mul]
                refine Finset.sum_congr rfl fun ω _ => ?_
                split_ifs <;> ring
      _ ≤ ∑ ω : MatchRunCoin n A_alg.Coin,
            if Ev ω then D.p ω * (((Finset.univ : Finset (Fin k)).filter
              (fun q => diagE q ω ∈ runTrimmedMatching A_alg C A x y ω)).card : ℝ) else 0 := by
                refine Finset.sum_le_sum fun ω _ => ?_
                by_cases hE : Ev ω
                · simp only [hE, ↓reduceIte]
                  exact mul_le_mul_of_nonneg_left (hlow ω hE) (D.nonneg ω)
                · simp [hE]

/-- **`[DK20-E5]` `l = 100 C` Chernoff Shortfall Witness (`C = 1`):**
Formalizes why Dark & Konrad's published parameter `l = 100 C` (`L703, L717, L725`) cannot close
via standard Chernoff bounds (nor KL-Chernoff at `1/5` vs `1/10`):
- `exp(-10 / 3) > 1 / 29 > 1 / 100` (`Pr[l₀ ≥ 20]` at `μ = 10`),
- `exp(-121 / 64) > 1 / 7 > 1 / 50 = 0.02` (`Pr[correct < 21]` at `l₁ = 80, μ = 32`),
- `exp(-9 / 4) > 1 / 10 > 1 / 50 = 0.02` (even at threshold `20`),
- `exp(-100 * klDiv (1 / 5) (1 / 10)) = 9 ^ 80 / 2 ^ 260 > 1 / 100`. -/
theorem dk20_e5_l100_chernoff_shortfall_witness :
    ((1 : ℝ) / 29 < Real.exp (-10 / 3) ∧ (1 : ℝ) / 100 < 1 / 29) ∧
    ((1 : ℝ) / 7 < Real.exp (-121 / 64) ∧ (1 : ℝ) / 50 < 1 / 7) ∧
    ((1 : ℝ) / 10 < Real.exp (-9 / 4) ∧ (1 : ℝ) / 50 < 1 / 10) ∧
    (1 : ℝ) / 100 < Real.exp (-100 * klDiv (1 / 5) (1 / 10)) := by
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he_pos : ∀ z : ℝ, 0 < Real.exp z := Real.exp_pos
  have h10_3 : (1 : ℝ) / 29 < Real.exp (-10 / 3) := by
    have hpow : (Real.exp (10 / 3)) ^ 3 < (29 : ℝ) ^ 3 := by
      have hexp : (3 : ℕ) * ((10 : ℝ) / 3) = ((10 : ℕ) : ℝ) * 1 := by norm_num
      rw [← Real.exp_nat_mul, hexp, Real.exp_nat_mul]
      have h10 := pow_lt_pow_left₀ he1 (le_of_lt (he_pos 1)) (by decide : 10 ≠ 0)
      exact lt_trans h10 (by norm_num)
    have hlt29 : Real.exp (10 / 3) < 29 :=
      lt_of_pow_lt_pow_left₀ 3 (by norm_num) hpow
    rw [show (-10 / 3 : ℝ) = -(10 / 3) by ring, Real.exp_neg, one_div]
    exact inv_strictAnti₀ (he_pos _) hlt29
  have h121_64 : (1 : ℝ) / 7 < Real.exp (-121 / 64) := by
    have hle19 : Real.exp (121 / 64) ≤ Real.exp (19 / 10) := Real.exp_le_exp.mpr (by norm_num)
    have hpow : (Real.exp (19 / 10)) ^ 10 < (7 : ℝ) ^ 10 := by
      have hexp : (10 : ℕ) * ((19 : ℝ) / 10) = ((19 : ℕ) : ℝ) * 1 := by norm_num
      rw [← Real.exp_nat_mul, hexp, Real.exp_nat_mul]
      have h19 := pow_lt_pow_left₀ he1 (le_of_lt (he_pos 1)) (by decide : 19 ≠ 0)
      exact lt_trans h19 (by norm_num)
    have hlt7 : Real.exp (121 / 64) < 7 :=
      lt_of_le_of_lt hle19 (lt_of_pow_lt_pow_left₀ 10 (by norm_num) hpow)
    rw [show (-121 / 64 : ℝ) = -(121 / 64) by ring, Real.exp_neg, one_div]
    exact inv_strictAnti₀ (he_pos _) hlt7
  have h9_4 : (1 : ℝ) / 10 < Real.exp (-9 / 4) := by
    have hpow : (Real.exp (9 / 4)) ^ 4 < (10 : ℝ) ^ 4 := by
      have hexp : (4 : ℕ) * ((9 : ℝ) / 4) = ((9 : ℕ) : ℝ) * 1 := by norm_num
      rw [← Real.exp_nat_mul, hexp, Real.exp_nat_mul]
      have h9 := pow_lt_pow_left₀ he1 (le_of_lt (he_pos 1)) (by decide : 9 ≠ 0)
      exact lt_trans h9 (by norm_num)
    have hlt10 : Real.exp (9 / 4) < 10 :=
      lt_of_pow_lt_pow_left₀ 4 (by norm_num) hpow
    rw [show (-9 / 4 : ℝ) = -(9 / 4) by ring, Real.exp_neg, one_div]
    exact inv_strictAnti₀ (he_pos _) hlt10
  have hkl : (1 : ℝ) / 100 < Real.exp (-100 * klDiv (1 / 5) (1 / 10)) := by
    unfold klDiv
    have hsub1 : (1 - (1 : ℝ) / 5) / (1 - 1 / 10) = 8 / 9 := by norm_num
    have hsub2 : ((1 : ℝ) / 5) / (1 / 10) = 2 := by norm_num
    have hsub3 : 1 - (1 : ℝ) / 5 = 4 / 5 := by norm_num
    rw [hsub1, hsub2, hsub3]
    have h89 : Real.log ((8 : ℝ) / 9) = 3 * Real.log 2 - 2 * Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow,
        show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hl : Real.log ((9 : ℝ) ^ 80 / (2 : ℝ) ^ 260) = 160 * Real.log 3 - 260 * Real.log 2 := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow]
      norm_num
      ring
    have hexp_eq :
        -100 * ((1 / 5 : ℝ) * Real.log 2 + (4 / 5 : ℝ) * Real.log (8 / 9)) =
          Real.log ((9 : ℝ) ^ 80 / (2 : ℝ) ^ 260) := by
      rw [h89, hl]
      ring
    rw [hexp_eq, Real.exp_log (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
    have h13 : (2 : ℝ) ^ 13 ≤ (5 : ℝ) / 4 * (9 : ℝ) ^ 4 := by norm_num
    have hpow20 : ((2 : ℝ) ^ 13) ^ 20 ≤ ((5 : ℝ) / 4 * (9 : ℝ) ^ 4) ^ 20 :=
      pow_le_pow_left₀ (by positivity) h13 20
    rw [← pow_mul, mul_pow, ← pow_mul] at hpow20
    have h54 : ((5 : ℝ) / 4) ^ 20 < 100 := by
      rw [show (20 : ℕ) = 4 * 5 by rfl, pow_mul]
      norm_num
    have hmul := mul_lt_mul_of_pos_right h54 (by positivity : (0 : ℝ) < (9 : ℝ) ^ (4 * 20))
    have hpow : (2 : ℝ) ^ 260 < 100 * (9 : ℝ) ^ 80 := lt_of_le_of_lt hpow20 hmul
    rw [one_mul, mul_comm ((9 : ℝ) ^ 80) 100]
    exact hpow
  exact ⟨⟨h10_3, by norm_num⟩, ⟨h121_64, by norm_num⟩, ⟨h9_4, by norm_num⟩, hkl⟩

/-- Elementary KL-divergence lower bound used in repaired `Theorem 7`:
for `C ≥ 1`, `klDiv (1 / (5 * C)) (39 / (100 * C)) ≥ 1 / (25 * C)`. -/
private theorem klDiv_good_run_lower {C : ℝ} (hC : 1 ≤ C) :
    1 / (25 * C) ≤ klDiv (1 / (5 * C)) (39 / (100 * C)) := by
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  let γ : ℝ := 1 / (5 * C)
  let δ : ℝ := 39 / (100 * C)
  have hγ_pos : 0 < γ := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < 1 := by
    dsimp [δ]; rw [div_lt_one (by positivity)]; linarith
  have hγ_lt1 : γ < 1 := by
    dsimp [γ]; rw [div_lt_one (by positivity)]; linarith
  have h1γ_pos : 0 < 1 - γ := by linarith
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hlog_comp : δ - γ ≤ (1 - γ) * Real.log ((1 - γ) / (1 - δ)) := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos h1δ_pos h1γ_pos)
    have hneg : Real.log ((1 - γ) / (1 - δ)) = -Real.log ((1 - δ) / (1 - γ)) := by
      rw [Real.log_div h1γ_pos.ne' h1δ_pos.ne', Real.log_div h1δ_pos.ne' h1γ_pos.ne']
      ring
    rw [hneg]
    have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hlog) h1γ_pos.le
    have hid : (1 - γ) * -((1 - δ) / (1 - γ) - 1) = δ - γ := by
      field_simp [h1γ_pos.ne']
      ring
    linarith
  have hlog_ratio : Real.log (δ / γ) ≤ 3 / 4 := by
    have hratio : δ / γ = 39 / 20 := by
      dsimp [γ, δ]; field_simp [hC_pos.ne']; norm_num
    rw [hratio]
    have hexp_14 : (5 : ℝ) / 4 ≤ Real.exp (1 / 4) := by
      linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
    have hexp_34 : (39 : ℝ) / 20 ≤ Real.exp (3 / 4) := by
      have hpow : ((5 : ℝ) / 4) ^ 3 ≤ (Real.exp (1 / 4)) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) hexp_14 3
      rw [← Real.exp_nat_mul] at hpow
      have h34 : (3 : ℕ) * (1 / 4 : ℝ) = 3 / 4 := by norm_num
      rw [h34] at hpow
      exact le_trans (by norm_num) hpow
    calc
      Real.log (39 / 20) ≤ Real.log (Real.exp (3 / 4)) := Real.log_le_log (by norm_num) hexp_34
      _ = 3 / 4 := Real.log_exp _
  have hlog_inv : -((3 : ℝ) / 4) ≤ Real.log (γ / δ) := by
    have hneg : Real.log (γ / δ) = -Real.log (δ / γ) := by
      rw [Real.log_div hγ_pos.ne' hδ_pos.ne', Real.log_div hδ_pos.ne' hγ_pos.ne']
      ring
    linarith
  unfold klDiv
  change (1 : ℝ) / (25 * C) ≤ γ * Real.log (γ / δ) + (1 - γ) * Real.log ((1 - γ) / (1 - δ))
  have hterm1 : γ * (-((3 : ℝ) / 4)) ≤ γ * Real.log (γ / δ) :=
    mul_le_mul_of_nonneg_left hlog_inv hγ_pos.le
  have harith : (1 : ℝ) / (25 * C) = δ - γ + γ * (-(3 / 4)) := by
    dsimp [γ, δ]; field_simp [hC_pos.ne']; ring
  linarith

/-- **`Theorem 7` (`Dark & Konrad '20`, Repaired with `l = 400 * ⌈C⌉` Parallel Executions):**
Given any `C`-approximation randomized dynamic matching streaming algorithm `A_alg` (`C ≥ 1`, error
`≤ 1 / 10` on valid `2 * n^2`-length simple-graph streams) using `S` bits of space, and any `k`
satisfying `5_000_000 ≤ k`, `k < n`, `200 * C ≤ k`, and `40 * C * (n - k) ≤ n`, there is a
`ProbOneWayProtocol` solving `BInd_{n,k}` with worst-case error probability `≤ 1 / 20 < 1 / 16`
using `(400 * Nat.ceil C) * S` bits of communication (`O(C * S)`). -/
theorem dk20_theorem7_matching_to_bInd {n k S : Nat}
    (A_alg : RandDynStreamAlgo (BipVert n) (Finset (Sym2 (BipVert n))) S)
    {C : ℝ} (hC : 1 ≤ C) (hk_lo : 5_000_000 ≤ k) (hk_hi : k < n)
    (hk_C : 200 * C ≤ (k : ℝ)) (hnk_C : 40 * C * ((n - k : Nat) : ℝ) ≤ (n : ℝ))
    (hApprox : IsMatchingDynApproxAlgo A_alg C 1 10 (2 * (n * n))) :
    ∃ π : ProbOneWayProtocol (BIndMatrix n) (BIndQuery n k) Bool,
      π.msgBits = (400 * Nat.ceil C) * S ∧ SolvesBIndProbReal π (1 / 20) := by
  classical
  let l : Nat := 400 * Nat.ceil C
  let runD := matchRunDist n A_alg.coinDist
  let π : ProbOneWayProtocol (BIndMatrix n) (BIndQuery n k) Bool :=
    { Coin := Fin l → MatchRunCoin n A_alg.Coin
      coinDist := iidProbDist l runD
      msgBits := l * S
      alice := fun rs A =>
        packFinTwoPowEquiv l S fun t =>
          (A_alg.algo (rs t).2.2.2).runFrom (A_alg.algo (rs t).2.2.2).init
            (aliceBipStream n (permXorMatrix A (rs t).1 (rs t).2.1 (rs t).2.2.1))
      bob := fun rs m q =>
        let states := (packFinTwoPowEquiv l S).symm m
        let claimsTrue := (Finset.univ.filter fun t : Fin l =>
          let ω := rs t
          let M' := (A_alg.algo ω.2.2.2).decode
            ((A_alg.algo ω.2.2.2).runFrom (states t)
              (bobMatchDelStream q ω.1 ω.2.1 ω.2.2.1))
          let M := trimMatching (mTarget k C) M'
          decide (bipEdge (ω.2.1 ⟨q.x.1, by have hx := q.x.isLt; omega⟩)
            (ω.2.2.1 ⟨q.y.1, by have hy := q.y.isLt; omega⟩) ∈ M) &&
          !(ω.1 ⟨q.x.1, by have hx := q.x.isLt; omega⟩ ⟨q.y.1, by have hy := q.y.isLt; omega⟩)).card
        let claimsFalse := (Finset.univ.filter fun t : Fin l =>
          let ω := rs t
          let M' := (A_alg.algo ω.2.2.2).decode
            ((A_alg.algo ω.2.2.2).runFrom (states t)
              (bobMatchDelStream q ω.1 ω.2.1 ω.2.2.1))
          let M := trimMatching (mTarget k C) M'
          decide (bipEdge (ω.2.1 ⟨q.x.1, by have hx := q.x.isLt; omega⟩)
            (ω.2.2.1 ⟨q.y.1, by have hy := q.y.isLt; omega⟩) ∈ M) &&
          (ω.1 ⟨q.x.1, by have hx := q.x.isLt; have _ := q.y.isLt; omega⟩
            ⟨q.y.1, by have hy := q.y.isLt; omega⟩)).card
        decide (claimsFalse ≤ claimsTrue) }
  refine ⟨π, rfl, fun A x y => ?_⟩
  have hk_le : k ≤ n := le_of_lt hk_hi
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hC_ceil_ge : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
  have hl_ge : 400 * C ≤ (l : ℝ) := by
    have : (l : ℝ) = 400 * (Nat.ceil C : ℝ) := by dsimp [l]; push_cast; ring
    linarith
  have hl_pos : 0 < l := by
    have : 1 ≤ Nat.ceil C := Nat.ceil_pos.mpr hC_pos
    dsimp [l]; omega
  -- Per-run events and probability bounds:
  let GoodRun : MatchRunCoin n A_alg.Coin → Bool := fun ω =>
    decide (runGoodGraph A x y ω ∧ runAlgoSucc A_alg C A x y ω ∧
      runReportedTarget A_alg C A x y ω = true)
  let BadRun : MatchRunCoin n A_alg.Coin → Bool := fun ω =>
    decide (¬(runGoodGraph A x y ω ∧ runAlgoSucc A_alg C A x y ω) ∧
      runReportedTarget A_alg C A x y ω = true)
  have hGoodGraph_fail :
      probEvent runD (fun ω => ¬runGoodGraph A x y ω) ≤ 1 / (k : ℝ) ^ 10 := by
    change probEvent (matchRunDist n A_alg.coinDist) (fun ω => ¬runGoodGraph A x y ω) ≤ _
    have hm := probEvent_pairProbDist_fst (unifProbDist (BIndMatrix n))
      (pairProbDist (unifProbDist (Equiv.Perm (Fin n)))
        (pairProbDist (unifProbDist (Equiv.Perm (Fin n))) A_alg.coinDist))
      (fun X => ¬((99 : ℝ) * (k : ℝ) / 200 ≤ (maxMatchingSize (unpermMatchGraph n k A X x y) : ℝ) ∧
        (maxMatchingSize (unpermMatchGraph n k A X x y) : ℝ) ≤
          (101 : ℝ) * (k : ℝ) / 200 + 2 * ((n - k : Nat) : ℝ)))
    have heq : probEvent runD (fun ω => ¬runGoodGraph A x y ω) =
        probEvent (unifProbDist (BIndMatrix n)) (fun X => ¬(
          (99 : ℝ) * (k : ℝ) / 200 ≤ (maxMatchingSize (unpermMatchGraph n k A X x y) : ℝ) ∧
          (maxMatchingSize (unpermMatchGraph n k A X x y) : ℝ) ≤
            (101 : ℝ) * (k : ℝ) / 200 + 2 * ((n - k : Nat) : ℝ))) := by
      unfold runGoodGraph
      dsimp only [runD, matchRunDist]
      convert hm
    rw [heq]
    exact dk20_lemma5_matching_number_bounds hk_lo hk_hi A x y
  have hk10_le : 1 / (k : ℝ) ^ 10 ≤ 1 / 1000 := by
    have hk10 : (1000 : ℝ) ≤ (k : ℝ) ^ 10 := by
      have hk1 : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (by decide : 1000 ≤ 5_000_000) hk_lo
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
      calc
        (1000 : ℝ) ≤ (k : ℝ) := hk1
        _ = (k : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (k : ℝ) ^ 10 := pow_le_pow_right₀ hk_ge1 (by decide)
    exact one_div_le_one_div_of_le (by norm_num) hk10
  have hAlgo_fail :
      probEvent runD (fun ω => ¬runAlgoSucc A_alg C A x y ω) ≤ 1 / 10 := by
    let D_out := pairProbDist (unifProbDist (BIndMatrix n))
      (pairProbDist (unifProbDist (Equiv.Perm (Fin n))) (unifProbDist (Equiv.Perm (Fin n))))
    have hsplit : probEvent runD (fun ω => ¬runAlgoSucc A_alg C A x y ω) =
        ∑ X : BIndMatrix n, ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
          (unifProbDist (BIndMatrix n)).p X *
            ((unifProbDist (Equiv.Perm (Fin n))).p σ₁ *
              ((unifProbDist (Equiv.Perm (Fin n))).p σ₂ *
                probEvent A_alg.coinDist (fun rA => ¬runAlgoSucc A_alg C A x y (X, σ₁, σ₂, rA)))) := by
      unfold probEvent runD matchRunDist pairProbDist
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun σ₁ _ =>
        Finset.sum_congr rfl fun σ₂ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun rA _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    have hpt : ∀ X σ₁ σ₂,
        probEvent A_alg.coinDist (fun rA => ¬runAlgoSucc A_alg C A x y (X, σ₁, σ₂, rA)) ≤ 1 / 10 := by
      intro X σ₁ σ₂
      simpa [runAlgoSucc] using hApprox (matchFullStream A X σ₁ σ₂ (trueBIndQuery n k A x y))
        (isValidSimpleGraphStream_match A X x y σ₁ σ₂)
        (matchFullStream_length_le A X σ₁ σ₂ _)
    calc
      ∑ X : BIndMatrix n, ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
          (unifProbDist (BIndMatrix n)).p X *
            ((unifProbDist (Equiv.Perm (Fin n))).p σ₁ *
              ((unifProbDist (Equiv.Perm (Fin n))).p σ₂ *
                probEvent A_alg.coinDist (fun rA => ¬runAlgoSucc A_alg C A x y (X, σ₁, σ₂, rA))))
          ≤ ∑ X : BIndMatrix n, ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
              (unifProbDist (BIndMatrix n)).p X *
                ((unifProbDist (Equiv.Perm (Fin n))).p σ₁ *
                  ((unifProbDist (Equiv.Perm (Fin n))).p σ₂ * (1 / 10 : ℝ))) := by
                refine Finset.sum_le_sum fun X _ => Finset.sum_le_sum fun σ₁ _ =>
                  Finset.sum_le_sum fun σ₂ _ => ?_
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hpt X σ₁ σ₂) ((unifProbDist _).nonneg _))
                  ((unifProbDist _).nonneg _)) ((unifProbDist _).nonneg _)
      _ = 1 / 10 := by
            have h1 : ∀ c : ℝ,
                (∑ σ : Equiv.Perm (Fin n), (unifProbDist (Equiv.Perm (Fin n))).p σ * c) = c := fun c => by
              rw [← Finset.sum_mul, (unifProbDist _).sum_one, one_mul]
            have h2 : ∀ c : ℝ,
                (∑ X : BIndMatrix n, (unifProbDist (BIndMatrix n)).p X * c) = c := fun c => by
              rw [← Finset.sum_mul, (unifProbDist _).sum_one, one_mul]
            calc
              ∑ X : BIndMatrix n, ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
                  (unifProbDist (BIndMatrix n)).p X *
                    ((unifProbDist (Equiv.Perm (Fin n))).p σ₁ *
                      ((unifProbDist (Equiv.Perm (Fin n))).p σ₂ * (1 / 10 : ℝ)))
                  = ∑ X : BIndMatrix n, (unifProbDist (BIndMatrix n)).p X *
                      (∑ σ₁ : Equiv.Perm (Fin n), (unifProbDist (Equiv.Perm (Fin n))).p σ₁ *
                        (∑ σ₂ : Equiv.Perm (Fin n),
                          (unifProbDist (Equiv.Perm (Fin n))).p σ₂ * (1 / 10 : ℝ))) := by
                    simp only [← Finset.mul_sum]
              _ = 1 / 10 := by rw [h1, h1, h2]
  have hFail_ub :
      probEvent runD (fun ω => ¬(runGoodGraph A x y ω ∧ runAlgoSucc A_alg C A x y ω)) ≤ 101 / 1000 := by
    have hor := probEvent_or_le runD (fun ω => ¬runGoodGraph A x y ω)
      (fun ω => ¬runAlgoSucc A_alg C A x y ω)
    have hmono : probEvent runD (fun ω => ¬(runGoodGraph A x y ω ∧ runAlgoSucc A_alg C A x y ω)) ≤
        probEvent runD (fun ω => ¬runGoodGraph A x y ω ∨ ¬runAlgoSucc A_alg C A x y ω) :=
      probEvent_mono runD fun ω h => by tauto
    linarith
  have hSucc_lb :
      (899 / 1000 : ℝ) ≤ probEvent runD (fun ω => runGoodGraph A x y ω ∧ runAlgoSucc A_alg C A x y ω) := by
    have hnot := probEvent_not runD (fun ω => runGoodGraph A x y ω ∧ runAlgoSucc A_alg C A x y ω)
    linarith
  -- Apply Lemma 6 to both `GS` and `¬GS`:
  have hGS_inv : ∀ q : Fin k, ∀ ω : MatchRunCoin n A_alg.Coin,
      (runGoodGraph A x y (phiSwap hk_le A x y q ω) ∧
        runAlgoSucc A_alg C A x y (phiSwap hk_le A x y q ω)) ↔
      (runGoodGraph A x y ω ∧ runAlgoSucc A_alg C A x y ω) := by
    intro q ω
    have hmu := maxMatchingSize_unperm_phiSwap hk_le A x y q ω
    have hstream :
        matchFullStream A (phiSwap hk_le A x y q ω).1 (phiSwap hk_le A x y q ω).2.1
            (phiSwap hk_le A x y q ω).2.2.1 (trueBIndQuery n k A x y) =
          matchFullStream A ω.1 ω.2.1 ω.2.2.1 (trueBIndQuery n k A x y) := by
      unfold matchFullStream
      rw [permXorMatrix_phiSwap, bobMatchDelStream_phiSwap]
    have hG_iff : runGoodGraph A x y (phiSwap hk_le A x y q ω) ↔ runGoodGraph A x y ω := by
      unfold runGoodGraph; rw [hmu]
    have hS_iff : runAlgoSucc A_alg C A x y (phiSwap hk_le A x y q ω) ↔ runAlgoSucc A_alg C A x y ω := by
      unfold runAlgoSucc
      have hrA : (phiSwap hk_le A x y q ω).2.2.2 = ω.2.2.2 := rfl
      dsimp only
      simp_rw [hstream, hrA]
    exact and_congr hG_iff hS_iff
  have hlem6_good := (dk20_lemma6_diagonal_symmetry hk_le A_alg hC A x y
    (fun ω => runGoodGraph A x y ω ∧ runAlgoSucc A_alg C A x y ω) hGS_inv).2 (fun _ h => h)
  have hlem6_bad := (dk20_lemma6_diagonal_symmetry hk_le A_alg hC A x y
    (fun ω => ¬(runGoodGraph A x y ω ∧ runAlgoSucc A_alg C A x y ω))
    (fun q ω => not_congr (hGS_inv q ω))).1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 5_000_000) hk_lo
  -- Arithmetic inequalities for `mTarget` and `n - k`:
  have h39n : (39 : ℝ) * (n : ℝ) ≤ 40 * (k : ℝ) := by
    have hnk_40 : 40 * ((n - k : Nat) : ℝ) ≤ (n : ℝ) := by
      calc
        40 * ((n - k : Nat) : ℝ) = 40 * 1 * ((n - k : Nat) : ℝ) := by ring
        _ ≤ 40 * C * ((n - k : Nat) : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
              linarith
        _ ≤ (n : ℝ) := hnk_C
    have hdiff : ((n - k : Nat) : ℝ) = (n : ℝ) - (k : ℝ) := by
      rw [Nat.cast_sub hk_le]
    linarith
  have hmTarget_lb :
      (3461 : ℝ) / (7800 * C) * (k : ℝ) ≤ (mTarget k C : ℝ) - 2 * ((n - k : Nat) : ℝ) := by
    have hm1 : (99 : ℝ) * (k : ℝ) / (200 * C) ≤ (mTarget k C : ℝ) := Nat.le_ceil _
    have h2nk : 2 * ((n - k : Nat) : ℝ) ≤ 2 * (k : ℝ) / (39 * C) := by
      have h1 : 40 * C * ((n - k : Nat) : ℝ) ≤ 40 * (k : ℝ) / 39 := by linarith
      rw [le_div_iff₀ (by positivity)]
      linarith
    have harith : (3461 : ℝ) / (7800 * C) * (k : ℝ) =
        (99 : ℝ) * (k : ℝ) / (200 * C) - 2 * (k : ℝ) / (39 * C) := by
      field_simp [hC_pos.ne']; ring
    linarith
  have hmTarget_ub : (mTarget k C : ℝ) ≤ (k : ℝ) / (2 * C) := by
    have hm2 : (mTarget k C : ℝ) < (99 : ℝ) * (k : ℝ) / (200 * C) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1k : (1 : ℝ) ≤ (k : ℝ) / (200 * C) := by
      rw [one_le_div (by positivity)]; exact hk_C
    have harith : (k : ℝ) / (2 * C) = (99 : ℝ) * (k : ℝ) / (200 * C) + (k : ℝ) / (200 * C) := by
      field_simp [hC_pos.ne']; ring
    linarith
  have hGood_marg : 39 / (100 * C) ≤ probEvent runD (fun ω => GoodRun ω = true) := by
    have hev_eq : probEvent runD (fun ω => GoodRun ω = true) =
        probEvent runD (fun ω => (runGoodGraph A x y ω ∧ runAlgoSucc A_alg C A x y ω) ∧
          runReportedTarget A_alg C A x y ω = true) := by
      unfold probEvent
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [GoodRun, decide_eq_true_eq, and_assoc]
    rw [hev_eq]
    have hmul1 : (3461 : ℝ) / (7800 * C) * (k : ℝ) * (899 / 1000 : ℝ) ≤
        ((mTarget k C : ℝ) - 2 * ((n - k : Nat) : ℝ)) *
          probEvent runD (fun ω => runGoodGraph A x y ω ∧ runAlgoSucc A_alg C A x y ω) := by
      refine mul_le_mul hmTarget_lb hSucc_lb (by norm_num) ?_
      have : (0 : ℝ) ≤ 3461 / (7800 * C) * (k : ℝ) := by positivity
      linarith
    have hmul2 : (39 / (100 * C)) * (k : ℝ) ≤ (3461 : ℝ) / (7800 * C) * (k : ℝ) * (899 / 1000 : ℝ) := by
      have har : (3461 : ℝ) / (7800 * C) * (k : ℝ) * (899 / 1000 : ℝ) - (39 / (100 * C)) * (k : ℝ) =
          (3111439 - 3042000 : ℝ) / 7800000 * ((k : ℝ) / C) := by
        field_simp [hC_pos.ne']; ring
      have hpos : (0 : ℝ) ≤ (3111439 - 3042000 : ℝ) / 7800000 * ((k : ℝ) / C) := by positivity
      linarith
    have htot := le_trans hmul2 (le_trans hmul1 hlem6_good)
    rw [mul_comm (39 / (100 * C)) (k : ℝ)] at htot
    exact le_of_mul_le_mul_left htot hk_pos
  have hBad_marg : probEvent runD (fun ω => BadRun ω = true) ≤ 1 / (10 * C) := by
    have hev_eq : probEvent runD (fun ω => BadRun ω = true) =
        probEvent runD (fun ω => ¬(runGoodGraph A x y ω ∧ runAlgoSucc A_alg C A x y ω) ∧
          runReportedTarget A_alg C A x y ω = true) := by
      unfold probEvent
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hGS : runGoodGraph A x y ω ∧ runAlgoSucc A_alg C A x y ω <;>
        by_cases hQ : runReportedTarget A_alg C A x y ω = true <;>
        simp [BadRun, hGS, hQ]
    rw [hev_eq]
    have hmul1 : (mTarget k C : ℝ) *
          probEvent runD (fun ω => ¬(runGoodGraph A x y ω ∧ runAlgoSucc A_alg C A x y ω)) ≤
        ((k : ℝ) / (2 * C)) * (101 / 1000 : ℝ) :=
      mul_le_mul hmTarget_ub hFail_ub (probEvent_nonneg _ _) (by positivity)
    have hmul2 : ((k : ℝ) / (2 * C)) * (101 / 1000 : ℝ) ≤ (k : ℝ) * (1 / (10 * C)) := by
      have har : (k : ℝ) * (1 / (10 * C)) - ((k : ℝ) / (2 * C)) * (101 / 1000 : ℝ) =
          (99 : ℝ) / 2000 * ((k : ℝ) / C) := by
        field_simp [hC_pos.ne']; ring
      have hpos : (0 : ℝ) ≤ (99 : ℝ) / 2000 * ((k : ℝ) / C) := by positivity
      linarith
    exact le_of_mul_le_mul_left (le_trans hlem6_bad (le_trans hmul1 hmul2)) hk_pos
  -- Chernoff tails over the `l` independent runs:
  let goodX : Fin l → (Fin l → MatchRunCoin n A_alg.Coin) → Bool := fun t rs => GoodRun (rs t)
  let badX : Fin l → (Fin l → MatchRunCoin n A_alg.Coin) → Bool := fun t rs => BadRun (rs t)
  have hgood_tail :
      probEvent π.coinDist (fun rs => (hitCount goodX rs : ℝ) ≤ (1 / (5 * C)) * (l : ℝ)) ≤
        1 / 65536 := by
    have hkl := ik10_chernoff_kl_lower π.coinDist goodX
      (γ := 1 / (5 * C)) (δ := 39 / (100 * C))
      (by positivity) (by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith)
      (by rw [div_lt_one (by positivity)]; linarith)
      (iidProbDist_not_hasAllSubsetProdBound runD GoodRun hGood_marg)
    -- Bound exp(-l * klDiv) <= exp(-16) <= 1 / 65536
    have hexp_le : Real.exp (-(l : ℝ) * klDiv (1 / (5 * C)) (39 / (100 * C))) ≤ Real.exp (-16) := by
      refine Real.exp_le_exp.mpr ?_
      have hkl_lb := klDiv_good_run_lower hC
      have hprod : (l : ℝ) * klDiv (1 / (5 * C)) (39 / (100 * C)) ≥ (400 * C) * (1 / (25 * C)) :=
        mul_le_mul hl_ge hkl_lb (by positivity) (by positivity)
      have h16 : (400 * C) * (1 / (25 * C)) = 16 := by field_simp [hC_pos.ne']; norm_num
      linarith
    have h16_bound : Real.exp (-16) ≤ 1 / 65536 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2_16 : (65536 : ℝ) ≤ Real.exp 16 := by
        calc
          (65536 : ℝ) = (2 : ℝ) ^ 16 := by norm_num
          _ ≤ (Real.exp 1) ^ 16 := pow_le_pow_left₀ (by norm_num) h2e 16
          _ = Real.exp 16 := by rw [← Real.exp_nat_mul]; simp
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h2_16
    exact le_trans hkl (le_trans hexp_le h16_bound)
  have hbad_tail :
      probEvent π.coinDist (fun rs => (1 / (5 * C)) * (l : ℝ) ≤ (hitCount badX rs : ℝ)) ≤
        1 / 8192 := by
    have hmult := ik10_chernoff_mult_upper π.coinDist badX
      (δ := 1 / (10 * C)) (ε := 1) (by positivity) (by norm_num) (by norm_num)
      (iidProbDist_hasAllSubsetProdBound runD BadRun hBad_marg)
    have hthresh : (1 + (1 : ℝ)) * (1 / (10 * C)) * (l : ℝ) = (1 / (5 * C)) * (l : ℝ) := by ring
    rw [hthresh] at hmult
    have hexp_le : Real.exp (-((1 : ℝ) ^ 2 * (1 / (10 * C)) * (l : ℝ)) / 3) ≤ Real.exp (-13) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv : 13 ≤ (1 : ℝ) ^ 2 * (1 / (10 * C)) * (l : ℝ) / 3 := by
        have h1 : (400 * C) / (30 * C) ≤ (l : ℝ) / (30 * C) :=
          div_le_div_of_nonneg_right hl_ge (by positivity)
        have h40 : (400 * C) / (30 * C) = 40 / 3 := by field_simp [hC_pos.ne']; norm_num
        have heq : (1 : ℝ) ^ 2 * (1 / (10 * C)) * (l : ℝ) / 3 = (l : ℝ) / (30 * C) := by
          field_simp [hC_pos.ne']; ring
        linarith
      linarith
    have h13_bound : Real.exp (-13) ≤ 1 / 8192 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2_13 : (8192 : ℝ) ≤ Real.exp 13 := by
        calc
          (8192 : ℝ) = (2 : ℝ) ^ 13 := by norm_num
          _ ≤ (Real.exp 1) ^ 13 := pow_le_pow_left₀ (by norm_num) h2e 13
          _ = Real.exp 13 := by rw [← Real.exp_nat_mul]; simp
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) h2_13
    exact le_trans hmult (le_trans hexp_le h13_bound)
  -- Show Bob succeeds whenever `hitCount badX < hitCount goodX` (implied by both Chernoff bounds):
  have hmono_err :
      probEvent π.coinDist (fun rs =>
        (π.bob rs (π.alice rs A) (trueBIndQuery n k A x y) !=
          A ⟨x.1, by have hx := x.isLt; omega⟩ ⟨y.1, by have hy := y.isLt; omega⟩) = true) ≤
      probEvent π.coinDist (fun rs =>
        (hitCount goodX rs : ℝ) ≤ (1 / (5 * C)) * (l : ℝ) ∨
        (1 / (5 * C)) * (l : ℝ) ≤ (hitCount badX rs : ℝ)) := by
    refine probEvent_mono π.coinDist fun rs herr => ?_
    by_contra hboth
    push Not at hboth
    have hlt_count : hitCount badX rs < hitCount goodX rs := by
      have hlt_r : (hitCount badX rs : ℝ) < (hitCount goodX rs : ℝ) := lt_trans hboth.2 hboth.1
      exact_mod_cast hlt_r
    -- Relate `claimsTrue`/`claimsFalse` to `goodX` and `badX`:
    let ax : Bool := A ⟨x.1, by have hx := x.isLt; omega⟩ ⟨y.1, by have hy := y.isLt; omega⟩
    let Q_t : Fin l → Bool := fun t => runReportedTarget A_alg C A x y (rs t)
    have hQ_eq : ∀ t : Fin l,
        (decide (bipEdge ((rs t).2.1 ⟨(trueBIndQuery n k A x y).x.1, by
            have hx := (trueBIndQuery n k A x y).x.isLt; omega⟩)
          ((rs t).2.2.1 ⟨(trueBIndQuery n k A x y).y.1, by
            have hy := (trueBIndQuery n k A x y).y.isLt; omega⟩) ∈
          trimMatching (mTarget k C)
            ((A_alg.algo (rs t).2.2.2).decode
              ((A_alg.algo (rs t).2.2.2).runFrom
                (((packFinTwoPowEquiv l S).symm (π.alice rs A)) t)
                (bobMatchDelStream (trueBIndQuery n k A x y) (rs t).1 (rs t).2.1 (rs t).2.2.1))))) =
        Q_t t := by
      intro t
      dsimp only [Q_t, runReportedTarget, runTrimmedMatching, π]
      rw [Equiv.symm_apply_apply]
      have hrun : (A_alg.algo (rs t).2.2.2).runFrom
          ((A_alg.algo (rs t).2.2.2).runFrom (A_alg.algo (rs t).2.2.2).init
            (aliceBipStream n (permXorMatrix A (rs t).1 (rs t).2.1 (rs t).2.2.1)))
          (bobMatchDelStream (trueBIndQuery n k A x y) (rs t).1 (rs t).2.1 (rs t).2.2.1) =
          (A_alg.algo (rs t).2.2.2).runFrom (A_alg.algo (rs t).2.2.2).init
            (matchFullStream A (rs t).1 (rs t).2.1 (rs t).2.2.1 (trueBIndQuery n k A x y)) := by
        unfold matchFullStream OnePassStreamAlgo.runFrom
        rw [List.foldl_append]
      change decide (bipEdge ((rs t).2.1 ⟨x.1, _⟩) ((rs t).2.2.1 ⟨y.1, _⟩) ∈
        trimMatching (mTarget k C) ((A_alg.algo (rs t).2.2.2).decode _)) = _
      rw [hrun]
      rfl
    have hgood_sub : ∀ t : Fin l, goodX t rs = true →
        (Q_t t && (if ax then !((rs t).1 ⟨x.1, by have hx := x.isLt; omega⟩
            ⟨y.1, by have hy := y.isLt; omega⟩)
          else (rs t).1 ⟨x.1, by have hx := x.isLt; omega⟩
            ⟨y.1, by have hy := y.isLt; omega⟩)) = true := by
      intro t ht
      simp only [goodX, GoodRun, decide_eq_true_eq] at ht
      rcases ht with ⟨hG, hS, hQ⟩
      have hcorr := (run_good_succ_correct A_alg hC A x y (rs t) hG hS).2 hQ
      simp only [Q_t, hQ, Bool.true_and]
      by_cases hax_t : ax = true
      · have hX_f : (rs t).1 ⟨x.1, by have hx := x.isLt; omega⟩
            ⟨y.1, by have hy := y.isLt; omega⟩ = false := by
          have hax' : A ⟨x.1, by have hx := x.isLt; omega⟩
              ⟨y.1, by have hy := y.isLt; omega⟩ = true := hax_t
          cases hX : (rs t).1 ⟨x.1, by have hx := x.isLt; omega⟩
              ⟨y.1, by have hy := y.isLt; omega⟩
          · rfl
          · simp [hax', hX] at hcorr
        simp [hax_t, hX_f]
      · have hax_f : ax = false := Bool.eq_false_iff.mpr hax_t
        have hX_t : (rs t).1 ⟨x.1, by have hx := x.isLt; omega⟩
            ⟨y.1, by have hy := y.isLt; omega⟩ = true := by
          have hax' : A ⟨x.1, by have hx := x.isLt; omega⟩
              ⟨y.1, by have hy := y.isLt; omega⟩ = false := hax_f
          cases hX : (rs t).1 ⟨x.1, by have hx := x.isLt; omega⟩
              ⟨y.1, by have hy := y.isLt; omega⟩
          · simp [hax', hX] at hcorr
          · rfl
        simp [hax_f, hX_t]
    have hbad_sup : ∀ t : Fin l,
        (Q_t t && (if ax then (rs t).1 ⟨x.1, by have hx := x.isLt; omega⟩
            ⟨y.1, by have hy := y.isLt; omega⟩
          else !((rs t).1 ⟨x.1, by have hx := x.isLt; omega⟩
            ⟨y.1, by have hy := y.isLt; omega⟩))) = true →
        badX t rs = true := by
      intro t ht
      simp only [Bool.and_eq_true] at ht
      rcases ht with ⟨hQ, hwrong⟩
      simp only [badX, BadRun, decide_eq_true_eq]
      refine ⟨?_, hQ⟩
      rintro ⟨hG, hS⟩
      have hcorr := (run_good_succ_correct A_alg hC A x y (rs t) hG hS).2 hQ
      by_cases hax_t : ax = true
      · have hX_t : (rs t).1 ⟨x.1, by have hx := x.isLt; omega⟩
            ⟨y.1, by have hy := y.isLt; omega⟩ = true := by
          simpa [hax_t] using hwrong
        have hax' : A ⟨x.1, by have hx := x.isLt; omega⟩
            ⟨y.1, by have hy := y.isLt; omega⟩ = true := hax_t
        simp [hax', hX_t] at hcorr
      · have hax_f : ax = false := Bool.eq_false_iff.mpr hax_t
        have hX_f : (rs t).1 ⟨x.1, by have hx := x.isLt; omega⟩
            ⟨y.1, by have hy := y.isLt; omega⟩ = false := by
          simpa [hax_f] using hwrong
        have hax' : A ⟨x.1, by have hx := x.isLt; omega⟩
            ⟨y.1, by have hy := y.isLt; omega⟩ = false := hax_f
        simp [hax', hX_f] at hcorr
    -- Compare `claimsTrue` vs `claimsFalse`:
    by_cases hax_t : ax = true
    · have hle_t : hitCount goodX rs ≤
          (Finset.univ.filter fun t : Fin l =>
            Q_t t && !((rs t).1 ⟨x.1, by have hx := x.isLt; omega⟩
              ⟨y.1, by have hy := y.isLt; omega⟩)).card := by
        dsimp only [hitCount, hitSet]
        refine Finset.card_le_card fun t ht => ?_
        rw [Finset.mem_filter] at ht ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have h := hgood_sub t ht.2
        simpa [hax_t] using h
      have hle_f : (Finset.univ.filter fun t : Fin l =>
            Q_t t && (rs t).1 ⟨x.1, by have hx := x.isLt; omega⟩
              ⟨y.1, by have hy := y.isLt; omega⟩).card ≤
          hitCount badX rs := by
        dsimp only [hitCount, hitSet]
        refine Finset.card_le_card fun t ht => ?_
        rw [Finset.mem_filter] at ht ⊢
        exact ⟨Finset.mem_univ _, hbad_sup t (by simpa [hax_t] using ht.2)⟩
      have hbob_eq : π.bob rs (π.alice rs A) (trueBIndQuery n k A x y) = true := by
        dsimp only [π]
        rw [decide_eq_true_eq]
        refine le_trans (le_of_eq ?_)
          (le_trans (le_trans hle_f (le_trans (le_of_lt hlt_count) hle_t)) (le_of_eq ?_))
        · congr 1; ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact iff_of_eq (congrArg (fun b => (b && (rs t).1 ⟨x.1, by have hx := x.isLt; omega⟩
            ⟨y.1, by have hy := y.isLt; omega⟩) = true) (hQ_eq t))
        · congr 1; ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact iff_of_eq (congrArg (fun b => (b && !((rs t).1 ⟨x.1, by have hx := x.isLt; omega⟩
            ⟨y.1, by have hy := y.isLt; omega⟩)) = true) (hQ_eq t).symm)
      have hax' : A ⟨x.1, by have hx := x.isLt; omega⟩
          ⟨y.1, by have hy := y.isLt; omega⟩ = true := hax_t
      simp [hax', hbob_eq] at herr
    · have hax_f : ax = false := Bool.eq_false_iff.mpr hax_t
      have hle_f : hitCount goodX rs ≤
          (Finset.univ.filter fun t : Fin l =>
            Q_t t && (rs t).1 ⟨x.1, by have hx := x.isLt; omega⟩
              ⟨y.1, by have hy := y.isLt; omega⟩).card := by
        dsimp only [hitCount, hitSet]
        refine Finset.card_le_card fun t ht => ?_
        rw [Finset.mem_filter] at ht ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have h := hgood_sub t ht.2
        simpa [hax_f] using h
      have hle_t : (Finset.univ.filter fun t : Fin l =>
            Q_t t && !((rs t).1 ⟨x.1, by have hx := x.isLt; omega⟩
              ⟨y.1, by have hy := y.isLt; omega⟩)).card ≤
          hitCount badX rs := by
        dsimp only [hitCount, hitSet]
        refine Finset.card_le_card fun t ht => ?_
        rw [Finset.mem_filter] at ht ⊢
        exact ⟨Finset.mem_univ _, hbad_sup t (by simpa [hax_f] using ht.2)⟩
      have hbob_eq : π.bob rs (π.alice rs A) (trueBIndQuery n k A x y) = false := by
        dsimp only [π]
        rw [decide_eq_false_iff_not, not_le]
        have hcf :
            (Finset.univ.filter fun t : Fin l =>
              let ω := rs t
              let M' := (A_alg.algo ω.2.2.2).decode
                ((A_alg.algo ω.2.2.2).runFrom (((packFinTwoPowEquiv l S).symm (π.alice rs A)) t)
                  (bobMatchDelStream (trueBIndQuery n k A x y) ω.1 ω.2.1 ω.2.2.1))
              let M := trimMatching (mTarget k C) M'
              decide (bipEdge (ω.2.1 ⟨(trueBIndQuery n k A x y).x.1, by
                  have hx := (trueBIndQuery n k A x y).x.isLt; omega⟩)
                (ω.2.2.1 ⟨(trueBIndQuery n k A x y).y.1, by
                  have hy := (trueBIndQuery n k A x y).y.isLt; omega⟩) ∈ M) &&
              ω.1 ⟨(trueBIndQuery n k A x y).x.1, by
                  have hx := (trueBIndQuery n k A x y).x.isLt; omega⟩
                ⟨(trueBIndQuery n k A x y).y.1, by
                  have hy := (trueBIndQuery n k A x y).y.isLt; omega⟩).card =
            (Finset.univ.filter fun t : Fin l =>
              Q_t t && (rs t).1 ⟨x.1, by have hx := x.isLt; omega⟩
                ⟨y.1, by have hy := y.isLt; omega⟩).card := by
          congr 1; ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact iff_of_eq (congrArg (fun b => (b && (rs t).1 ⟨x.1, by have hx := x.isLt; omega⟩
            ⟨y.1, by have hy := y.isLt; omega⟩) = true) (hQ_eq t))
        have hct :
            (Finset.univ.filter fun t : Fin l =>
              let ω := rs t
              let M' := (A_alg.algo ω.2.2.2).decode
                ((A_alg.algo ω.2.2.2).runFrom (((packFinTwoPowEquiv l S).symm (π.alice rs A)) t)
                  (bobMatchDelStream (trueBIndQuery n k A x y) ω.1 ω.2.1 ω.2.2.1))
              let M := trimMatching (mTarget k C) M'
              decide (bipEdge (ω.2.1 ⟨(trueBIndQuery n k A x y).x.1, by
                  have hx := (trueBIndQuery n k A x y).x.isLt; omega⟩)
                (ω.2.2.1 ⟨(trueBIndQuery n k A x y).y.1, by
                  have hy := (trueBIndQuery n k A x y).y.isLt; omega⟩) ∈ M) &&
              !(ω.1 ⟨(trueBIndQuery n k A x y).x.1, by
                  have hx := (trueBIndQuery n k A x y).x.isLt; omega⟩
                ⟨(trueBIndQuery n k A x y).y.1, by
                  have hy := (trueBIndQuery n k A x y).y.isLt; omega⟩)).card =
            (Finset.univ.filter fun t : Fin l =>
              Q_t t && !((rs t).1 ⟨x.1, by have hx := x.isLt; omega⟩
                ⟨y.1, by have hy := y.isLt; omega⟩)).card := by
          congr 1; ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact iff_of_eq (congrArg (fun b => (b && !((rs t).1 ⟨x.1, by have hx := x.isLt; omega⟩
            ⟨y.1, by have hy := y.isLt; omega⟩)) = true) (hQ_eq t))
        calc
          _ = (Finset.univ.filter fun t : Fin l =>
                Q_t t && !((rs t).1 ⟨x.1, by have hx := x.isLt; omega⟩
                  ⟨y.1, by have hy := y.isLt; omega⟩)).card := hct
          _ ≤ hitCount badX rs := hle_t
          _ < hitCount goodX rs := hlt_count
          _ ≤ (Finset.univ.filter fun t : Fin l =>
                Q_t t && (rs t).1 ⟨x.1, by have hx := x.isLt; omega⟩
                  ⟨y.1, by have hy := y.isLt; omega⟩).card := hle_f
          _ = _ := hcf.symm
      have hax' : A ⟨x.1, by have hx := x.isLt; omega⟩
          ⟨y.1, by have hy := y.isLt; omega⟩ = false := hax_f
      simp [hax', hbob_eq] at herr
  have hunion := probEvent_or_le π.coinDist
    (fun rs => (hitCount goodX rs : ℝ) ≤ (1 / (5 * C)) * (l : ℝ))
    (fun rs => (1 / (5 * C)) * (l : ℝ) ≤ (hitCount badX rs : ℝ))
  have hsum_le : (1 : ℝ) / 65536 + 1 / 8192 ≤ 1 / 20 := by norm_num
  exact le_trans hmono_err (le_trans hunion (le_trans (add_le_add hgood_tail hbad_tail) hsum_le))

/-- **`Corollary 8` (`Dark & Konrad '20`, `Ω(n^{2 - 3ε})` Dynamic Matching Space Lower Bound):**
For every `ε ∈ (0, 1)` and sufficiently large `n` (explicitly: `5_000_000 ≤ k`, `200 * n^ε ≤ k`,
and `80 ≤ n^{1 - ε}` for `k = n - ⌊n^{1 - ε} / 40⌋`), any `n^ε`-approximation randomized dynamic
streaming algorithm for Maximum Matching on `2 * n`-vertex, `O(n^2)`-length **simple-graph**
streams with error probability at most `1 / 10` requires space `S = Ω(n^{2 - 3ε})`, specifically
`3 * n ^ (2 - 3 * ε) ≤ 81_920_000 * S` — bypassing `LNW '14`'s triple-exponential stream-length
requirement. -/
theorem dk20_corollary8_dynamic_matching_lb {n S : Nat} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hn_lo : (80 : ℝ) ≤ (n : ℝ) ^ (1 - ε))
    (hn_big : (5_000_000 : ℝ) ≤ (n : ℝ) * (39 / 40))
    (hn_C : (200 : ℝ) * (n : ℝ) ^ ε ≤ (n : ℝ) * (39 / 40))
    (A_alg : RandDynStreamAlgo (BipVert n) (Finset (Sym2 (BipVert n))) S)
    (hApprox : IsMatchingDynApproxAlgo A_alg ((n : ℝ) ^ ε) 1 10 (2 * (n * n))) :
    (3 : ℝ) * (n : ℝ) ^ (2 - 3 * ε) ≤ 81_920_000 * (S : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  let C : ℝ := (n : ℝ) ^ ε
  have hC : 1 ≤ C := Real.one_le_rpow hn_ge1 hε0.le
  let d : Nat := Nat.floor ((n : ℝ) ^ (1 - ε) / 40)
  have hd_ge2 : 2 ≤ d := by
    dsimp [d]
    rw [Nat.le_floor_iff (by positivity)]
    push_cast; linarith
  have hd_le_40 : 40 * C * (d : ℝ) ≤ (n : ℝ) := by
    have hfl : (d : ℝ) ≤ (n : ℝ) ^ (1 - ε) / 40 :=
      Nat.floor_le (by positivity)
    calc
      40 * C * (d : ℝ) ≤ 40 * C * ((n : ℝ) ^ (1 - ε) / 40) :=
        mul_le_mul_of_nonneg_left hfl (by positivity)
      _ = (n : ℝ) ^ ε * (n : ℝ) ^ (1 - ε) := by dsimp [C]; ring
      _ = (n : ℝ) ^ (ε + (1 - ε)) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) := by simp
  have hd_le_n40 : (d : ℝ) ≤ (n : ℝ) / 40 := by
    have : 40 * 1 * (d : ℝ) ≤ 40 * C * (d : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg d)
      linarith
    linarith
  let k : Nat := n - d
  have hk_gt : d < n := by
    have h : (d : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast h
  have hnk_eq : n - k = d := by dsimp [k]; omega
  have hk_r : (n : ℝ) * (39 / 40) ≤ (k : ℝ) := by
    have hkn : (k : ℝ) = (n : ℝ) - (d : ℝ) := by
      dsimp [k]; rw [Nat.cast_sub (le_of_lt hk_gt)]
    linarith
  have hk_lo : 5_000_000 ≤ k := by
    have hr : (5_000_000 : ℝ) ≤ (k : ℝ) := le_trans hn_big hk_r
    exact_mod_cast hr
  have hk_hi : k < n := by dsimp [k]; omega
  have hk_C : 200 * C ≤ (k : ℝ) := le_trans hn_C hk_r
  have hnk_C : 40 * C * ((n - k : Nat) : ℝ) ≤ (n : ℝ) := by
    rw [hnk_eq]; exact hd_le_40
  obtain ⟨π, hmsg, hsolve⟩ := dk20_theorem7_matching_to_bInd A_alg hC hk_lo hk_hi hk_C hnk_C hApprox
  have hlb_nat := dk20_theorem4_bInd_prob_lb_twentieth hk_hi π hsolve
  rw [hmsg, hnk_eq] at hlb_nat
  have hmsg_pos : 1 ≤ (400 * Nat.ceil C) * S := by
    have h12 : 12 ≤ 3 * d ^ 2 := by
      have : 4 ≤ d * d := Nat.mul_le_mul hd_ge2 hd_ge2
      nlinarith [sq d]
    omega
  have h16 : 3 * d ^ 2 ≤ 16 * ((400 * Nat.ceil C) * S) := by omega
  have hceil_ub : (Nat.ceil C : ℝ) ≤ 2 * C := by
    have hlt := Nat.ceil_lt_add_one (le_trans zero_le_one hC)
    linarith
  have hd_lb : (n : ℝ) ^ (1 - ε) / 80 ≤ (d : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ (1 - ε) / 40)
    have h1 : (n : ℝ) ^ (1 - ε) / 80 ≤ (n : ℝ) ^ (1 - ε) / 40 - 1 := by linarith
    have h2 : (n : ℝ) ^ (1 - ε) / 40 - 1 < (d : ℝ) := by dsimp [d]; linarith
    linarith
  have hd_sq_lb : ((n : ℝ) ^ (1 - ε)) ^ 2 / 6400 ≤ (d : ℝ) ^ 2 := by
    have hpow := pow_le_pow_left₀ (by positivity) hd_lb 2
    linarith [show ((n : ℝ) ^ (1 - ε) / 80) ^ 2 = ((n : ℝ) ^ (1 - ε)) ^ 2 / 6400 by ring]
  have h16_r : 3 * (d : ℝ) ^ 2 ≤ 16 * (400 * (Nat.ceil C : ℝ)) * (S : ℝ) := by
    have hr : ((3 * d ^ 2 : Nat) : ℝ) ≤ ((16 * ((400 * Nat.ceil C) * S) : Nat) : ℝ) := by
      exact_mod_cast h16
    push_cast at hr
    linarith
  have hS_ub : 16 * (400 * (Nat.ceil C : ℝ)) * (S : ℝ) ≤ 12800 * C * (S : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg S)
    linarith
  have hmain : 3 * (((n : ℝ) ^ (1 - ε)) ^ 2 / 6400) ≤ 12800 * C * (S : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hd_sq_lb (by norm_num)) (le_trans h16_r hS_ub)
  have hpow_2e : ((n : ℝ) ^ (1 - ε)) ^ 2 = (n : ℝ) ^ (2 - 2 * ε) := by
    rw [sq, ← Real.rpow_add hn_pos]
    congr 1; ring
  have hpow_3e : (n : ℝ) ^ (2 - 2 * ε) = (n : ℝ) ^ (2 - 3 * ε) * C := by
    dsimp [C]
    rw [← Real.rpow_add hn_pos]
    congr 1; ring
  rw [hpow_2e, hpow_3e] at hmain
  have hdivC : 3 * ((n : ℝ) ^ (2 - 3 * ε) / 6400) ≤ 12800 * (S : ℝ) := by
    have hrew1 : 3 * ((n : ℝ) ^ (2 - 3 * ε) * C / 6400) =
        (3 * ((n : ℝ) ^ (2 - 3 * ε) / 6400)) * C := by ring
    have hrew2 : 12800 * C * (S : ℝ) = (12800 * (S : ℝ)) * C := by ring
    rw [hrew1, hrew2] at hmain
    exact le_of_mul_le_mul_right hmain (by positivity)
  linarith

end Lemma6AndTheorem7

end PNP.DarkKonrad20DynamicMatchingStreamingLB
