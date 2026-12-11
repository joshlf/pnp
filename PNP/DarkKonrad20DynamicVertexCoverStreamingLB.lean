/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DarkKonrad20DynamicMatchingStreamingLB
import PNP.Solomon16LevelHierarchyMaximalMatchingCore
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Simple-Graph Vertex Cover Lower & Upper Bounds (`Dark & Konrad '20` §4)

This module formalizes Section 4 of Jacques Dark and Christian Konrad (*Optimal Lower Bounds for
Matching and Vertex Cover in Dynamic Graph Streams*, *CCC 2020*, LIPIcs Vol. 169, pp. 30:1–30:14,
`doi:10.4230/LIPIcs.CCC.2020.30`), proving matching tight lower and deterministic upper bounds for
`n^ε`-approximate Minimum Vertex Cover in dynamic simple-graph insertion-deletion streams:

1. **Dynamic Vertex Cover Streaming Model & `Lemma 9` (`τ(G(A') - E_S) ≤ 2(n - k) + 1`):**
   - `IsVCDynApproxAlgo` models randomized `C`-approximation dynamic vertex-cover algorithms on
     valid simple-graph streams of bounded length, permitting arbitrary invalid outputs on error.
   - `bobVCDelStream` deletes **all** edges in `S(x, y)` (including diagonal entries
     `(x + q, y + q)` for `q ≥ 1` while leaving `(x, y)` untouched), yielding valid `≤ 2 * n^2`
     simple-graph stream `vcFullStream`.
   - `dk20_lemma9_vc_upper_bound` proves `minVertexCoverSize (unpermVCGraph n k A X x y) ≤ 2(n - k) + 1`.

2. **`Lemma 10`, `Theorem 11`, & `Corollary 12` (`Ω(n^{2 - 2ε})` Dynamic Vertex Cover LB):**
   - `dk20_lemma10_zero_diag_cover_prob` proves via the `0`-preserving `phiSwap` involution that
     when `(A ⊕ X)_{x,y} = false`, the algorithm succeeds, and the diagonal contains at least
     `0.99 k / 2` zeros, the probability that `{σ₁ x, σ₂ y} ∩ I ≠ ∅` satisfies
     `(0.99 k / 2) * Pr[ZeroAt0 ∧ Succ ∧ GoodDiag ∧ Covered0] ≤ C * (2(n - k) + 1) * Pr[ZeroAt0]`.
   - `dk20_theorem11_vc_to_bInd` runs `40` parallel independent executions using
     `iidProbDist_first_hit_prob` and obtains a `ProbOneWayProtocol` solving `BInd_{n,k}` with
     message size `40 * S` (`O(S)`) and worst-case error probability `≤ 3 / 10 < 1 / 3`.
   - `dk20_corollary12_dynamic_vc_lb` derives the `3 * n ^ (2 - 2 * ε) ≤ 297_011_200 * S`
     space lower bound for `1 / 400`-error `n^ε`-approximate dynamic Minimum Vertex Cover.

3. **`[DK20-E6]` `Theorem 13` Deterministic `O(n^{2 - 2ε} log n)` Algorithm & Self-Loop Fix:**
   - `dk20_e6_four_vertex_intra_block_counterexample` proves by `decide` on a `4`-vertex
     partition `(V₀ = {0, 1}, V₁ = {2, 3})` with edge `{0, 1}` that omitting intra-block
     `(V_i, V_i)` self-loop counters produces the invalid empty cover `∅`, whereas maintaining all
     `m(m + 1) / 2` counters (`0 ≤ i ≤ j < m`) recovers valid cover `V₀ = {0, 1}`.
   - `dk20_theorem13_det_vc_upper_bound` constructs an executable deterministic `OnePassStreamAlgo`
     maintaining `m(m + 1) / 2` counters with block size `B = max 1 ⌊n^ε⌋`, proving
     `IsGraphVertexCover G I`, `|I| ≤ n^ε * minVertexCoverSize G`, and bit space
     `S ≤ 6 * n ^ (2 - 2 * ε) * Nat.clog 2 (n * n + 1)` (`O(n^{2 - 2ε} log n)`).
-/

set_option autoImplicit false

namespace PNP.DarkKonrad20DynamicVertexCoverStreamingLB

open scoped BigOperators
open PNP.BooleanHiddenHypermatchingAndMaxCutLBCore
open PNP.IK10MomentMethodChernoffCore
open PNP.Solomon16LevelHierarchyMaximalMatchingCore
open PNP.DarkKonrad20AugBiIndexCommCore
open PNP.DarkKonrad20DynamicMatchingStreamingLB

/-! ## Section 1: Vertex Cover Stream Reduction & `Lemma 9` -/

section VCStreamAndLemma9

private theorem vcStreamGraphFrom_insert_filter {n : Nat} (cur : Sym2 (BipVert n) → Bool)
    (ps : List (Fin n × Fin n)) (hnd : ps.Nodup) (pred : Fin n × Fin n → Bool)
    (e : Sym2 (BipVert n)) :
    streamGraphFrom cur
      ((ps.filter pred).map fun p => { edge := bipEdge p.1 p.2, isInsert := true }) e =
    if ∃ p ∈ ps, pred p = true ∧ bipEdge p.1 p.2 = e then true else cur e := by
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

private theorem vcValidSimpleFrom_insert_filter {n : Nat} (cur : Sym2 (BipVert n) → Bool)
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

private theorem vcValidSimpleFrom_delete_filter {n : Nat} (cur : Sym2 (BipVert n) → Bool)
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

private theorem vcStreamGraphFrom_delete_filter {n : Nat} (cur : Sym2 (BipVert n) → Bool)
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

/-- Randomized `C`-approximation dynamic Minimum Vertex Cover streaming algorithm specification:
for every valid simple-graph stream `σ` of length at most `maxLen`, with failure probability at most
`errNum / errDen`, `B_alg` outputs a valid vertex cover `I` of `G = streamFinalGraph σ` satisfying
`|I| ≤ C * τ(G)`. On error events, `I` may be an arbitrary invalid vertex subset. -/
def IsVCDynApproxAlgo {V : Type} [Fintype V] [DecidableEq V] {S : Nat}
    (B_alg : RandDynStreamAlgo V (Finset V) S) (C : ℝ) (errNum errDen maxLen : Nat) : Prop :=
  open Classical in
  ∀ (σ : DynGraphStream V) (hval : IsValidSimpleGraphStream σ),
    σ.length ≤ maxLen →
    let G := streamFinalGraph σ hval
    probEvent B_alg.coinDist (fun r =>
      let I := (B_alg.algo r).eval σ
      ¬(IsGraphVertexCover G I ∧ (I.card : ℝ) ≤ C * (minVertexCoverSize G : ℝ))) ≤
      (errNum : ℝ) / (errDen : ℝ)

/-- Bob's deletion predicate for Minimum Vertex Cover: deletes `(u, v)` iff `(i, j) = (σ₁⁻¹ u, σ₂⁻¹ v)`
belongs to `S(q.x, q.y)` (including diagonal entries `(x + r, y + r)` for `r ≥ 1`, while leaving `(x, y)`
undeleted) and `q.sub i j ⊕ X i j = true`. -/
def vcDelPred {n k : Nat} (q : BIndQuery n k) (X : BIndMatrix n)
    (σ₁ σ₂ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) : Bool :=
  let i := σ₁.symm p.1
  let j := σ₂.symm p.2
  inS n k q.x q.y i j && xor (q.sub i j) (X i j)

/-- Bob's deletion stream `E_S` for Minimum Vertex Cover constructed strictly from `BIndQuery n k`
and public coins `(X, σ₁, σ₂)`. -/
def bobVCDelStream {n k : Nat} (q : BIndQuery n k) (X : BIndMatrix n)
    (σ₁ σ₂ : Equiv.Perm (Fin n)) : DynGraphStream (BipVert n) :=
  ((allBipPairs n).filter (vcDelPred q X σ₁ σ₂)).map
    fun p => { edge := bipEdge p.1 p.2, isInsert := false }

/-- `bobVCDelStream` has length at most `n * n`. -/
theorem bobVCDelStream_length_le {n k : Nat} (q : BIndQuery n k) (X : BIndMatrix n)
    (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    (bobVCDelStream q X σ₁ σ₂).length ≤ n * n := by
  unfold bobVCDelStream
  rw [List.length_map]
  exact le_trans (List.length_filter_le _ _) (le_of_eq (allBipPairs_length n))

/-- Combined Alice + Bob stream `aliceBipStream A' ++ bobVCDelStream q X σ₁ σ₂` for Minimum Vertex
Cover. -/
def vcFullStream {n k : Nat} (A X : BIndMatrix n) (σ₁ σ₂ : Equiv.Perm (Fin n))
    (q : BIndQuery n k) : DynGraphStream (BipVert n) :=
  aliceBipStream n (permXorMatrix A X σ₁ σ₂) ++ bobVCDelStream q X σ₁ σ₂

/-- `vcFullStream` has total length at most `2 * (n * n)`. -/
theorem vcFullStream_length_le {n k : Nat} (A X : BIndMatrix n) (σ₁ σ₂ : Equiv.Perm (Fin n))
    (q : BIndQuery n k) :
    (vcFullStream A X σ₁ σ₂ q).length ≤ 2 * (n * n) := by
  unfold vcFullStream
  rw [List.length_append]
  have h1 := aliceBipStream_length_le n (permXorMatrix A X σ₁ σ₂)
  have h2 := bobVCDelStream_length_le q X σ₁ σ₂
  omega

/-- On canonical `trueBIndQuery`, `vcDelPred` implies the edge is present in `permXorMatrix A X σ₁ σ₂`. -/
theorem vcDelPred_trueBIndQuery_implies {n k : Nat} (A X : BIndMatrix n)
    (x y : Fin (n - k)) (σ₁ σ₂ : Equiv.Perm (Fin n)) (p : Fin n × Fin n)
    (h : vcDelPred (trueBIndQuery n k A x y) X σ₁ σ₂ p = true) :
    permXorMatrix A X σ₁ σ₂ p.1 p.2 = true := by
  unfold vcDelPred trueBIndQuery trueSubMatrix at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  unfold permXorMatrix
  simpa [h.1] using h.2

/-- **Simple-Graph Stream Invariant (`isValidSimpleGraphStream_vc`):**
On any canonical `trueBIndQuery n k A x y`, `vcFullStream` is a valid simple-graph stream
preserving `{0, 1}` edge multiplicities at every step. -/
theorem isValidSimpleGraphStream_vc {n k : Nat} (A X : BIndMatrix n)
    (x y : Fin (n - k)) (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    IsValidSimpleGraphStream (vcFullStream A X σ₁ σ₂ (trueBIndQuery n k A x y)) := by
  unfold IsValidSimpleGraphStream vcFullStream
  refine validSimpleFrom_append (fun _ => false) _ _ ?_ ?_
  · exact vcValidSimpleFrom_insert_filter _ _ (allBipPairs_nodup n) _ (fun _ _ _ => rfl)
  · refine vcValidSimpleFrom_delete_filter _ _ (allBipPairs_nodup n) _ fun p _ hdel => ?_
    unfold aliceBipStream
    rw [vcStreamGraphFrom_insert_filter _ _ (allBipPairs_nodup n)]
    have hp := vcDelPred_trueBIndQuery_implies A X x y σ₁ σ₂ p hdel
    have hex : ∃ p' ∈ allBipPairs n,
        permXorMatrix A X σ₁ σ₂ p'.1 p'.2 = true ∧ bipEdge p'.1 p'.2 = bipEdge p.1 p.2 :=
      ⟨p, mem_allBipPairs p.1 p.2, hp, rfl⟩
    simp [hex]

/-- Unpermuted graph `G(A ⊕ X) - E_S` on `BipVert n` from Section 4.1 of Dark–Konrad, where every
edge in `S(x, y)` is deleted. -/
def unpermVCGraph (n k : Nat) (A X : BIndMatrix n) (x y : Fin (n - k)) :
    UndirGraph (BipVert n) where
  edges := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p =>
    xor (A p.1 p.2) (X p.1 p.2) && !(inS n k x y p.1 p.2)) |>.image
    fun p => bipEdge p.1 p.2
  loopless e he := by
    rcases Finset.mem_image.mp he with ⟨p, _, rfl⟩
    exact bipEdge_not_diag p.1 p.2

/-- Edge-set image of `unpermVCGraph` under `bipPermEquiv σ₁ σ₂` equals the final edge set of
`vcFullStream`. -/
theorem bipPermEquiv_vcGraph_edges {n k : Nat} (A X : BIndMatrix n)
    (x y : Fin (n - k)) (σ₁ σ₂ : Equiv.Perm (Fin n))
    (hval : IsValidSimpleGraphStream (vcFullStream A X σ₁ σ₂ (trueBIndQuery n k A x y))) :
    (unpermVCGraph n k A X x y).edges.image (Sym2.map (bipPermEquiv σ₁ σ₂)) =
      (streamFinalGraph (vcFullStream A X σ₁ σ₂ (trueBIndQuery n k A x y)) hval).edges := by
  ext e
  simp only [Finset.mem_image, unpermVCGraph, streamFinalGraph, Finset.mem_filter,
    Finset.mem_univ, true_and, vcFullStream, streamGraphFrom_append]
  unfold bobVCDelStream aliceBipStream
  rw [vcStreamGraphFrom_delete_filter _ _ (allBipPairs_nodup n),
    vcStreamGraphFrom_insert_filter _ _ (allBipPairs_nodup n)]
  constructor
  · rintro ⟨e₀, ⟨p, hp_cond, rfl⟩, rfl⟩
    have hmap : Sym2.map (bipPermEquiv σ₁ σ₂) (bipEdge p.1 p.2) = bipEdge (σ₁ p.1) (σ₂ p.2) := rfl
    rw [hmap]
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp_cond
    rcases hp_cond with ⟨hax, hns⟩
    have hndel : ¬∃ p' ∈ allBipPairs n,
        vcDelPred (trueBIndQuery n k A x y) X σ₁ σ₂ p' = true ∧
          bipEdge p'.1 p'.2 = bipEdge (σ₁ p.1) (σ₂ p.2) := by
      rintro ⟨p', _, hp', he⟩
      have hpeq := @bipEdge_injective n p' (σ₁ p.1, σ₂ p.2) he
      have hp1 : p'.1 = σ₁ p.1 := (Prod.ext_iff.mp hpeq).1
      have hp2 : p'.2 = σ₂ p.2 := (Prod.ext_iff.mp hpeq).2
      unfold vcDelPred trueBIndQuery at hp'
      dsimp only at hp'
      simp only [hp1, hp2, Equiv.symm_apply_apply, Bool.and_eq_true] at hp'
      simp [hns] at hp'
    simp only [hndel, ↓reduceIte]
    have hex : ∃ p' ∈ allBipPairs n,
        permXorMatrix A X σ₁ σ₂ p'.1 p'.2 = true ∧
          bipEdge p'.1 p'.2 = bipEdge (σ₁ p.1) (σ₂ p.2) :=
      ⟨(σ₁ p.1, σ₂ p.2), mem_allBipPairs _ _, by simp [permXorMatrix, hax], rfl⟩
    simp [hex]
  · intro h
    by_cases hdel : ∃ p' ∈ allBipPairs n,
        vcDelPred (trueBIndQuery n k A x y) X σ₁ σ₂ p' = true ∧ bipEdge p'.1 p'.2 = e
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
        apply hdel
        refine ⟨p', mem_allBipPairs p'.1 p'.2, ?_, rfl⟩
        unfold vcDelPred trueBIndQuery trueSubMatrix
        dsimp only
        simp [hbad, hpx]
      · simp [hex] at h

/-- Graph isomorphism `bipPermEquiv σ₁ σ₂` preserves `minVertexCoverSize` exactly. -/
theorem minVertexCoverSize_unperm_eq_final {n k : Nat} (A X : BIndMatrix n)
    (x y : Fin (n - k)) (σ₁ σ₂ : Equiv.Perm (Fin n))
    (hval : IsValidSimpleGraphStream (vcFullStream A X σ₁ σ₂ (trueBIndQuery n k A x y))) :
    minVertexCoverSize (unpermVCGraph n k A X x y) =
      minVertexCoverSize (streamFinalGraph (vcFullStream A X σ₁ σ₂ (trueBIndQuery n k A x y)) hval) := by
  let f := bipPermEquiv σ₁ σ₂
  let g := (bipPermEquiv σ₁ σ₂).symm
  have hmap_edges :
      (unpermVCGraph n k A X x y).edges.image (Sym2.map f) =
        (streamFinalGraph (vcFullStream A X σ₁ σ₂ (trueBIndQuery n k A x y)) hval).edges :=
    bipPermEquiv_vcGraph_edges A X x y σ₁ σ₂ hval
  apply le_antisymm
  · obtain ⟨C, hC, hC_card⟩ :=
      exists_minVertexCover (streamFinalGraph (vcFullStream A X σ₁ σ₂ (trueBIndQuery n k A x y)) hval)
    have hcov : IsGraphVertexCover (unpermVCGraph n k A X x y) (C.image g) := by
      intro e he
      have he' : Sym2.map f e ∈
          (streamFinalGraph (vcFullStream A X σ₁ σ₂ (trueBIndQuery n k A x y)) hval).edges := by
        rw [← hmap_edges]
        exact Finset.mem_image_of_mem _ he
      rcases hC _ he' with ⟨v, hv_mem, hv_C⟩
      rcases Sym2.mem_map.mp hv_mem with ⟨u, hu, hu_eq⟩
      refine ⟨u, hu, Finset.mem_image.mpr ⟨v, hv_C, ?_⟩⟩
      simpa [f, g] using (congrArg g hu_eq).symm
    have hle := minVertexCoverSize_le (unpermVCGraph n k A X x y) hcov
    exact le_trans hle (le_trans Finset.card_image_le (le_of_eq hC_card))
  · obtain ⟨C, hC, hC_card⟩ := exists_minVertexCover (unpermVCGraph n k A X x y)
    have hcov : IsGraphVertexCover
        (streamFinalGraph (vcFullStream A X σ₁ σ₂ (trueBIndQuery n k A x y)) hval) (C.image f) := by
      intro e he
      rw [← hmap_edges] at he
      rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
      rcases hC e₀ he₀ with ⟨u, hu, hu_C⟩
      exact ⟨f u, Sym2.mem_map.mpr ⟨u, hu, rfl⟩, Finset.mem_image_of_mem f hu_C⟩
    have hle := minVertexCoverSize_le
      (streamFinalGraph (vcFullStream A X σ₁ σ₂ (trueBIndQuery n k A x y)) hval) hcov
    exact le_trans hle (le_trans Finset.card_image_le (le_of_eq hC_card))

/-- **`Lemma 9` (`Dark & Konrad '20`, `τ(G(A') - E_S) ≤ 2(n - k) + 1`):**
Outside `[x, x + k) × [y, y + k)` there are `2(n - k)` boundary vertices, and inside
`[x, x + k) × [y, y + k)` at most the single potential edge `(x, y)` can remain in `G(A') - E_S`,
giving a vertex cover of cardinality at most `2(n - k) + 1`. -/
theorem dk20_lemma9_vc_upper_bound {n k : Nat} (hk : k ≤ n) (A X : BIndMatrix n)
    (x y : Fin (n - k)) :
    minVertexCoverSize (unpermVCGraph n k A X x y) ≤ 2 * (n - k) + 1 := by
  let outL : Finset (BipVert n) :=
    ((Finset.univ : Finset (Fin n)).filter fun i => ¬(x.1 ≤ i.1 ∧ i.1 < x.1 + k)).image Sum.inl
  let outR : Finset (BipVert n) :=
    ((Finset.univ : Finset (Fin n)).filter fun j => ¬(y.1 ≤ j.1 ∧ j.1 < y.1 + k)).image Sum.inr
  let x₀ : BipVert n := Sum.inl ⟨x.1, by have hx := x.isLt; omega⟩
  let C₀ : Finset (BipVert n) := (outL ∪ outR) ∪ {x₀}
  have houtL_card : outL.card = n - k := by
    let inL : Finset (Fin n) :=
      (Finset.univ : Finset (Fin n)).filter fun i => x.1 ≤ i.1 ∧ i.1 < x.1 + k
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
    let inR : Finset (Fin n) :=
      (Finset.univ : Finset (Fin n)).filter fun j => y.1 ≤ j.1 ∧ j.1 < y.1 + k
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
  have hC_card : C₀.card ≤ 2 * (n - k) + 1 := by
    calc
      C₀.card ≤ (outL ∪ outR).card + ({x₀} : Finset (BipVert n)).card := Finset.card_union_le _ _
      _ ≤ (outL.card + outR.card) + 1 := by
            have h1 := Finset.card_union_le outL outR
            simp only [Finset.card_singleton]
            omega
      _ = 2 * (n - k) + 1 := by rw [houtL_card, houtR_card]; omega
  have hcov : IsGraphVertexCover (unpermVCGraph n k A X x y) C₀ := by
    intro e he
    unfold unpermVCGraph at he
    dsimp only at he
    rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
    rw [Finset.mem_filter] at hp
    have hns := (Bool.and_eq_true _ _ |>.mp hp.2).2
    rw [Bool.not_eq_true'] at hns
    by_cases hi : x.1 ≤ p.1.1 ∧ p.1.1 < x.1 + k
    · by_cases hj : y.1 ≤ p.2.1 ∧ p.2.1 < y.1 + k
      · have hx₀ : p.1 = ⟨x.1, by have hx := x.isLt; omega⟩ := by
          by_cases heq : p.1.1 = x.1 ∧ p.2.1 = y.1
          · exact Fin.ext heq.1
          · have hins := inS_eq_true_iff.mpr ⟨⟨hi.1, hi.2, hj.1, hj.2⟩, heq⟩
            simp [hins] at hns
        refine ⟨Sum.inl p.1, Sym2.mem_mk_left _ _, Finset.mem_union_right _ ?_⟩
        simp [x₀, hx₀]
      · refine ⟨Sum.inr p.2, Sym2.mem_mk_right _ _, Finset.mem_union_left _
          (Finset.mem_union_right _ ?_)⟩
        exact Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
    · refine ⟨Sum.inl p.1, Sym2.mem_mk_left _ _, Finset.mem_union_left _
        (Finset.mem_union_left _ ?_)⟩
      exact Finset.mem_image.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
  exact le_trans (minVertexCoverSize_le _ hcov) hC_card

end VCStreamAndLemma9

/-! ## Section 2: `Lemma 10`, `Theorem 11`, & `Corollary 12` (`Ω(n^{2 - 2ε})` Vertex Cover LB) -/

section Lemma10AndTheorem11

/-- Single-run coin space `(X, σ₁, σ₂, r_B)` for Alice and Bob's simulation of vertex cover
algorithm `B_alg`. -/
abbrev VCRunCoin (n : Nat) (BCoin : Type) : Type :=
  MatchRunCoin n BCoin

private theorem perm_mul_diagSwap_symm_vc {n k : Nat} (hk : k ≤ n) (σ : Equiv.Perm (Fin n))
    (x : Fin (n - k)) (q : Fin k) (u : Fin n) :
    (σ * diagSwap hk x q).symm u = diagSwap hk x q (σ.symm u) := by
  apply (σ * diagSwap hk x q).injective
  rw [Equiv.apply_symm_apply, Equiv.Perm.mul_apply]
  have hself : diagSwap hk x q (diagSwap hk x q (σ.symm u)) = σ.symm u :=
    Equiv.swap_apply_self _ _ _
  rw [hself, Equiv.apply_symm_apply]

/-- Single-run indicator `vcZeroAt0 = true` iff `(A ⊕ X)_{x,y} = false`, i.e.,
`A'_{σ₁(x), σ₂(y)} = 0`. -/
def vcZeroAt0 {n k : Nat} {BCoin : Type} (A : BIndMatrix n) (x y : Fin (n - k))
    (ω : VCRunCoin n BCoin) : Bool :=
  let hx := x.isLt
  let hy := y.isLt
  !(xor (A ⟨x.1, by omega⟩ ⟨y.1, by omega⟩) (ω.1 ⟨x.1, by omega⟩ ⟨y.1, by omega⟩))

/-- Indicator for whether diagonal entry `q : Fin k` has `(A ⊕ X)_{x+q, y+q} = false`. -/
def vcDiagZeroAt {n k : Nat} (hk : k ≤ n) (A : BIndMatrix n) (x y : Fin (n - k))
    (q : Fin k) (X : BIndMatrix n) : Bool :=
  !(xor (A ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
           ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩)
        (X ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
           ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩))

/-- Count of zero entries `(A ⊕ X)_{x+q, y+q} = false` along the diagonal `q : Fin k`. -/
def vcDiagZeroCount {n k : Nat} (hk : k ≤ n) (A : BIndMatrix n) (x y : Fin (n - k))
    (X : BIndMatrix n) : Nat :=
  hitCount (fun q X' => vcDiagZeroAt hk A x y q X') X

/-- Good-diagonal event: the diagonal `D` contains at least `0.99 k / 2` zeros. -/
def vcGoodDiag {n k : Nat} {BCoin : Type} (hk : k ≤ n) (A : BIndMatrix n) (x y : Fin (n - k))
    (ω : VCRunCoin n BCoin) : Prop :=
  (99 : ℝ) * (k : ℝ) / 200 ≤ (vcDiagZeroCount hk A x y ω.1 : ℝ)

/-- Output vertex cover `I` computed by `B_alg` in a single run. -/
def vcRunCover {n k S : Nat}
    (B_alg : RandDynStreamAlgo (BipVert n) (Finset (BipVert n)) S)
    (A : BIndMatrix n) (x y : Fin (n - k)) (ω : VCRunCoin n B_alg.Coin) :
    Finset (BipVert n) :=
  (B_alg.algo ω.2.2.2).eval (vcFullStream A ω.1 ω.2.1 ω.2.2.1 (trueBIndQuery n k A x y))

/-- Indicator `Q = true` in a single run: `{σ₁(x), σ₂(y)} ∩ I ≠ ∅`. -/
def vcCovered0 {n k S : Nat}
    (B_alg : RandDynStreamAlgo (BipVert n) (Finset (BipVert n)) S)
    (A : BIndMatrix n) (x y : Fin (n - k)) (ω : VCRunCoin n B_alg.Coin) : Bool :=
  let I := vcRunCover B_alg A x y ω
  let hx := x.isLt
  let hy := y.isLt
  decide (Sum.inl (ω.2.1 ⟨x.1, by omega⟩) ∈ I ∨ Sum.inr (ω.2.2.1 ⟨y.1, by omega⟩) ∈ I)

/-- Single-run success predicate for vertex cover algorithm `B_alg` (`IsGraphVertexCover G I` and
`|I| ≤ C * τ(G)`). -/
def vcAlgoSucc {n k S : Nat}
    (B_alg : RandDynStreamAlgo (BipVert n) (Finset (BipVert n)) S)
    (C : ℝ) (A : BIndMatrix n) (x y : Fin (n - k)) (ω : VCRunCoin n B_alg.Coin) : Prop :=
  let σ := vcFullStream A ω.1 ω.2.1 ω.2.2.1 (trueBIndQuery n k A x y)
  let hval := isValidSimpleGraphStream_vc A ω.1 x y ω.2.1 ω.2.2.1
  let G := streamFinalGraph σ hval
  let I := vcRunCover B_alg A x y ω
  IsGraphVertexCover G I ∧ (I.card : ℝ) ≤ C * (minVertexCoverSize G : ℝ)

/-- Under uniform `X`, `Pr[vcZeroAt0 = true] = 1 / 2`. -/
theorem probEvent_vcZeroAt0 {n k : Nat} {BCoin : Type} [Fintype BCoin]
    (D_B : ProbDist BCoin) (hk : k < n) (A : BIndMatrix n) (x y : Fin (n - k)) :
    probEvent (matchRunDist n D_B) (fun ω : VCRunCoin n BCoin => vcZeroAt0 A x y ω = true) = 1 / 2 := by
  have hm := probEvent_pairProbDist_fst (unifProbDist (BIndMatrix n))
    (pairProbDist (unifProbDist (Equiv.Perm (Fin n)))
      (pairProbDist (unifProbDist (Equiv.Perm (Fin n))) D_B))
    (fun X => (!(xor (A ⟨x.1, by omega⟩ ⟨y.1, by omega⟩)
      (X ⟨x.1, by omega⟩ ⟨y.1, by omega⟩))) = true)
  have heq : probEvent (matchRunDist n D_B) (fun ω : VCRunCoin n BCoin => vcZeroAt0 A x y ω = true) =
      probEvent (unifProbDist (BIndMatrix n)) (fun X =>
        (!(xor (A ⟨x.1, by omega⟩ ⟨y.1, by omega⟩)
          (X ⟨x.1, by omega⟩ ⟨y.1, by omega⟩))) = true) := by
    unfold matchRunDist vcZeroAt0
    exact hm
  rw [heq]
  let i₀ : Fin n := ⟨x.1, by omega⟩
  let j₀ : Fin n := ⟨y.1, by omega⟩
  let flip : BIndMatrix n ≃ BIndMatrix n :=
    { toFun := fun X i j => if i = i₀ ∧ j = j₀ then !(X i j) else X i j
      invFun := fun X i j => if i = i₀ ∧ j = j₀ then !(X i j) else X i j
      left_inv := fun X => by funext i j; dsimp only; split_ifs <;> simp
      right_inv := fun X => by funext i j; dsimp only; split_ifs <;> simp }
  have hflip :
      probEvent (unifProbDist (BIndMatrix n))
          (fun X => (!(xor (A i₀ j₀) (X i₀ j₀))) = true) =
        probEvent (unifProbDist (BIndMatrix n))
          (fun X => ¬((!(xor (A i₀ j₀) (X i₀ j₀))) = true)) := by
    unfold probEvent
    refine Fintype.sum_equiv flip _ _ fun X => ?_
    have hflip_val : flip X i₀ j₀ = !(X i₀ j₀) := by simp [flip]
    have hp : (unifProbDist (BIndMatrix n)).p (flip X) = (unifProbDist (BIndMatrix n)).p X := rfl
    have hiff : ((!(xor (A i₀ j₀) (X i₀ j₀))) = true ↔
        ¬((!(xor (A i₀ j₀) (flip X i₀ j₀))) = true)) := by
      rw [hflip_val]
      cases A i₀ j₀ <;> cases X i₀ j₀ <;> simp
    dsimp only
    simp only [hiff, hp]
  have hnot := probEvent_not (unifProbDist (BIndMatrix n))
    (fun X => (!(xor (A i₀ j₀) (X i₀ j₀))) = true)
  linarith

/-- Whenever `vcAlgoSucc` holds and `Q = false` (`vcCovered0 = false`), `(A ⊕ X)_{x,y} = false`,
so `X_{x,y} = A_{x,y}`. -/
theorem vcAlgoSucc_uncovered_implies_eq {n k S : Nat}
    (B_alg : RandDynStreamAlgo (BipVert n) (Finset (BipVert n)) S)
    {C : ℝ} (A : BIndMatrix n) (x y : Fin (n - k)) (ω : VCRunCoin n B_alg.Coin)
    (hS : vcAlgoSucc B_alg C A x y ω) (hQ : vcCovered0 B_alg A x y ω = false) :
    ω.1 ⟨x.1, by have hx := x.isLt; omega⟩ ⟨y.1, by have hy := y.isLt; omega⟩ =
      A ⟨x.1, by have hx := x.isLt; omega⟩ ⟨y.1, by have hy := y.isLt; omega⟩ := by
  by_contra hne
  have hxor : xor (A ⟨x.1, by have hx := x.isLt; omega⟩ ⟨y.1, by have hy := y.isLt; omega⟩)
      (ω.1 ⟨x.1, by have hx := x.isLt; omega⟩ ⟨y.1, by have hy := y.isLt; omega⟩) = true := by
    cases h1 : A ⟨x.1, _⟩ ⟨y.1, _⟩ <;> cases h2 : ω.1 ⟨x.1, _⟩ ⟨y.1, _⟩ <;> simp_all
  have hedge₀ : bipEdge ⟨x.1, by have hx := x.isLt; omega⟩ ⟨y.1, by have hy := y.isLt; omega⟩ ∈
      (unpermVCGraph n k A ω.1 x y).edges := by
    refine Finset.mem_image.mpr ⟨(⟨x.1, by have hx := x.isLt; omega⟩,
      ⟨y.1, by have hy := y.isLt; omega⟩), ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hnot : inS n k x y ⟨x.1, by have hx := x.isLt; omega⟩
        ⟨y.1, by have hy := y.isLt; omega⟩ = false := by
      apply Bool.eq_false_iff.mpr
      intro hmem
      have h' := (inS_eq_true_iff).mp hmem
      exact h'.2 ⟨rfl, rfl⟩
    simp [hxor, hnot]
  have hedge : bipEdge (ω.2.1 ⟨x.1, by have hx := x.isLt; omega⟩)
      (ω.2.2.1 ⟨y.1, by have hy := y.isLt; omega⟩) ∈
      (streamFinalGraph (vcFullStream A ω.1 ω.2.1 ω.2.2.1 (trueBIndQuery n k A x y))
        (isValidSimpleGraphStream_vc A ω.1 x y ω.2.1 ω.2.2.1)).edges := by
    rw [← bipPermEquiv_vcGraph_edges A ω.1 x y ω.2.1 ω.2.2.1]
    exact Finset.mem_image.mpr ⟨_, hedge₀, rfl⟩
  rcases hS.1 _ hedge with ⟨v, hv_mem, hv_cov⟩
  unfold vcCovered0 at hQ
  rw [decide_eq_false_iff_not] at hQ
  unfold bipEdge at hv_mem
  rw [Sym2.mem_iff] at hv_mem
  rcases hv_mem with rfl | rfl <;> exact hQ (by simp [hv_cov])

/-- Failure bound for `vcGoodDiag`: `Pr[¬vcGoodDiag] ≤ 1 / k^10` whenever `5_000_000 ≤ k < n`. -/
theorem probEvent_not_vcGoodDiag_le {n k : Nat} {BCoin : Type} [Fintype BCoin]
    (D_B : ProbDist BCoin) (hk_lo : 5_000_000 ≤ k) (hk_hi : k < n)
    (A : BIndMatrix n) (x y : Fin (n - k)) :
    open Classical in
    probEvent (matchRunDist n D_B) (fun ω : VCRunCoin n BCoin =>
      ¬vcGoodDiag (le_of_lt hk_hi) A x y ω) ≤ 1 / (k : ℝ) ^ 10 := by
  classical
  have hk_le : k ≤ n := le_of_lt hk_hi
  let diagInd : Fin k → BIndMatrix n → Bool := fun q X =>
    xor (A ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
           ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩)
        (X ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
           ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩)
  have hm := probEvent_pairProbDist_fst (unifProbDist (BIndMatrix n))
    (pairProbDist (unifProbDist (Equiv.Perm (Fin n)))
      (pairProbDist (unifProbDist (Equiv.Perm (Fin n))) D_B))
    (fun X => ¬((99 : ℝ) * (k : ℝ) / 200 ≤ (vcDiagZeroCount hk_le A x y X : ℝ)))
  have heq : probEvent (matchRunDist n D_B) (fun ω : VCRunCoin n BCoin =>
      ¬vcGoodDiag hk_le A x y ω) =
      probEvent (unifProbDist (BIndMatrix n))
        (fun X => ¬((99 : ℝ) * (k : ℝ) / 200 ≤ (vcDiagZeroCount hk_le A x y X : ℝ))) := by
    unfold matchRunDist vcGoodDiag
    convert hm
  rw [heq]
  have hcompl : ∀ X : BIndMatrix n,
      vcDiagZeroCount hk_le A x y X + hitCount diagInd X = k := by
    intro X
    unfold vcDiagZeroCount hitCount hitSet vcDiagZeroAt diagInd
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin k)).filter fun q =>
          (!(xor (A ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
                 ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩)
               (X ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
                 ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩))) = true)
        ((Finset.univ : Finset (Fin k)).filter fun q =>
          xor (A ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
                 ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩)
              (X ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
                 ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩) = true) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      rw [Finset.mem_filter] at h1 h2
      simp [h2.2] at h1
    have hunion :
        ((Finset.univ : Finset (Fin k)).filter fun q =>
          (!(xor (A ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
                 ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩)
               (X ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
                 ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩))) = true) ∪
        ((Finset.univ : Finset (Fin k)).filter fun q =>
          xor (A ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
                 ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩)
              (X ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
                 ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩) = true) =
        Finset.univ := by
      ext q
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases xor (A ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
                   ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩)
                (X ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩
                   ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩) <;> simp
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
    simpa [vcDiagZeroCount, hitCount, hitSet, vcDiagZeroAt] using hsum.symm
  have hmono :
      probEvent (unifProbDist (BIndMatrix n))
          (fun X => ¬((99 : ℝ) * (k : ℝ) / 200 ≤ (vcDiagZeroCount hk_le A x y X : ℝ))) ≤
        probEvent (unifProbDist (BIndMatrix n)) (fun X =>
          (1 / 200 : ℝ) * (k : ℝ) ≤ |(hitCount diagInd X : ℝ) - (1 / 2 : ℝ) * (k : ℝ)|) := by
    refine probEvent_mono _ fun X hbad => ?_
    have hc : (vcDiagZeroCount hk_le A x y X : ℝ) + (hitCount diagInd X : ℝ) = (k : ℝ) := by
      exact_mod_cast hcompl X
    have hlt : (vcDiagZeroCount hk_le A x y X : ℝ) < (99 : ℝ) * (k : ℝ) / 200 := lt_of_not_ge hbad
    have hgt : (101 : ℝ) * (k : ℝ) / 200 < (hitCount diagInd X : ℝ) := by linarith
    have hdiff : (1 / 200 : ℝ) * (k : ℝ) ≤ (hitCount diagInd X : ℝ) - (1 / 2 : ℝ) * (k : ℝ) := by
      linarith
    exact le_trans hdiff (le_abs_self _)
  have hhoeff := ik10_hoeffding_two_sided (unifProbDist (BIndMatrix n)) diagInd
    (δ := 1 / 2) (η := 1 / 200) (by norm_num) (by norm_num) (by norm_num)
    (unifMatrix_diag_hasAllSubsetProdBound hk_le A x y)
    (unifMatrix_diag_not_hasAllSubsetProdBound hk_le A x y)
  have hexp_eq : -2 * ((1 : ℝ) / 200) ^ 2 * (k : ℝ) = -(k : ℝ) / 20000 := by ring
  rw [hexp_eq] at hhoeff
  exact le_trans (le_trans hmono hhoeff) (two_mul_exp_neg_div_le_inv_pow_ten hk_lo)

/-- Swapping `0` and `q` preserves the zero count `vcDiagZeroCount` across the diagonal. -/
theorem vcDiagZeroCount_phiSwap {n k : Nat} {BCoin : Type} (hk : k ≤ n) (A : BIndMatrix n)
    (x y : Fin (n - k)) (q : Fin k) (ω : VCRunCoin n BCoin) :
    vcDiagZeroCount hk A x y (phiSwap hk A x y q ω).1 = vcDiagZeroCount hk A x y ω.1 := by
  unfold vcDiagZeroCount hitCount hitSet
  let σ : Fin k ≃ Fin k := Equiv.swap ⟨0, q.pos⟩ q
  have hzero_eq : ∀ s : Fin k,
      vcDiagZeroAt hk A x y (σ s) (phiSwap hk A x y q ω).1 =
        vcDiagZeroAt hk A x y s ω.1 := by
    intro s
    unfold vcDiagZeroAt phiSwap
    dsimp only
    by_cases hs0 : s = ⟨0, q.pos⟩
    · have hsq : σ s = q := by rw [hs0]; exact Equiv.swap_apply_left _ _
      have heqσx : (⟨x.1 + (σ s).1, by have hx := x.isLt; have hq := (σ s).isLt; omega⟩ : Fin n) =
          ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩ :=
        Fin.ext (by dsimp; rw [hsq])
      have heq0x : (⟨x.1, by have hx := x.isLt; omega⟩ : Fin n) =
          ⟨x.1 + s.1, by have hx := x.isLt; have hs' := s.isLt; omega⟩ :=
        Fin.ext (by dsimp; rw [hs0]; simp)
      have heqσy : (⟨y.1 + (σ s).1, by have hy := y.isLt; have hq := (σ s).isLt; omega⟩ : Fin n) =
          ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩ :=
        Fin.ext (by dsimp; rw [hsq])
      have heq0y : (⟨y.1, by have hy := y.isLt; omega⟩ : Fin n) =
          ⟨y.1 + s.1, by have hy := y.isLt; have hs' := s.isLt; omega⟩ :=
        Fin.ext (by dsimp; rw [hs0]; simp)
      have hx1 : diagSwap hk x q ⟨x.1 + (σ s).1, by have hx := x.isLt; have hq := (σ s).isLt; omega⟩ =
          ⟨x.1 + s.1, by have hx := x.isLt; have hs' := s.isLt; omega⟩ := by
        rw [heqσx]; unfold diagSwap; exact (Equiv.swap_apply_right _ _).trans heq0x
      have hy1 : diagSwap hk y q ⟨y.1 + (σ s).1, by have hy := y.isLt; have hq := (σ s).isLt; omega⟩ =
          ⟨y.1 + s.1, by have hy := y.isLt; have hs' := s.isLt; omega⟩ := by
        rw [heqσy]; unfold diagSwap; exact (Equiv.swap_apply_right _ _).trans heq0y
      rw [hx1, hy1]
      cases A _ _ <;> cases ω.1 _ _ <;> simp
    · by_cases hsq : s = q
      · have hs0' : σ s = ⟨0, q.pos⟩ := by rw [hsq]; exact Equiv.swap_apply_right _ _
        have heqσx : (⟨x.1 + (σ s).1, by have hx := x.isLt; have hq := (σ s).isLt; omega⟩ : Fin n) =
            ⟨x.1, by have hx := x.isLt; omega⟩ :=
          Fin.ext (by dsimp; rw [hs0']; simp)
        have heqqx : (⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩ : Fin n) =
            ⟨x.1 + s.1, by have hx := x.isLt; have hs' := s.isLt; omega⟩ :=
          Fin.ext (by dsimp; rw [hsq])
        have heqσy : (⟨y.1 + (σ s).1, by have hy := y.isLt; have hq := (σ s).isLt; omega⟩ : Fin n) =
            ⟨y.1, by have hy := y.isLt; omega⟩ :=
          Fin.ext (by dsimp; rw [hs0']; simp)
        have heqqy : (⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩ : Fin n) =
            ⟨y.1 + s.1, by have hy := y.isLt; have hs' := s.isLt; omega⟩ :=
          Fin.ext (by dsimp; rw [hsq])
        have hx1 : diagSwap hk x q ⟨x.1 + (σ s).1, by have hx := x.isLt; have hq := (σ s).isLt; omega⟩ =
            ⟨x.1 + s.1, by have hx := x.isLt; have hs' := s.isLt; omega⟩ := by
          rw [heqσx]; unfold diagSwap; exact (Equiv.swap_apply_left _ _).trans heqqx
        have hy1 : diagSwap hk y q ⟨y.1 + (σ s).1, by have hy := y.isLt; have hq := (σ s).isLt; omega⟩ =
            ⟨y.1 + s.1, by have hy := y.isLt; have hs' := s.isLt; omega⟩ := by
          rw [heqσy]; unfold diagSwap; exact (Equiv.swap_apply_left _ _).trans heqqy
        rw [hx1, hy1]
        cases A _ _ <;> cases ω.1 _ _ <;> simp
      · have hsfix : σ s = s := Equiv.swap_apply_of_ne_of_ne hs0 hsq
        have hs0v : s.1 ≠ 0 := fun h => hs0 (Fin.ext h)
        have hqv : s.1 ≠ q.1 := fun h => hsq (Fin.ext h)
        have hxne1 : (⟨x.1 + (σ s).1, by have hx := x.isLt; have hq := (σ s).isLt; omega⟩ : Fin n) ≠
            ⟨x.1, by have hx := x.isLt; omega⟩ := by
          intro h; apply hs0v
          have := congrArg Fin.val h; dsimp at this; rw [hsfix] at this; omega
        have hxne2 : (⟨x.1 + (σ s).1, by have hx := x.isLt; have hq := (σ s).isLt; omega⟩ : Fin n) ≠
            ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩ := by
          intro h; apply hqv
          have := congrArg Fin.val h; dsimp at this; rw [hsfix] at this; omega
        have hyne1 : (⟨y.1 + (σ s).1, by have hy := y.isLt; have hq := (σ s).isLt; omega⟩ : Fin n) ≠
            ⟨y.1, by have hy := y.isLt; omega⟩ := by
          intro h; apply hs0v
          have := congrArg Fin.val h; dsimp at this; rw [hsfix] at this; omega
        have hyne2 : (⟨y.1 + (σ s).1, by have hy := y.isLt; have hq := (σ s).isLt; omega⟩ : Fin n) ≠
            ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩ := by
          intro h; apply hqv
          have := congrArg Fin.val h; dsimp at this; rw [hsfix] at this; omega
        have hx1 : diagSwap hk x q ⟨x.1 + (σ s).1, by have hx := x.isLt; have hq := (σ s).isLt; omega⟩ =
            ⟨x.1 + s.1, by have hx := x.isLt; have hs' := s.isLt; omega⟩ := by
          unfold diagSwap
          rw [Equiv.swap_apply_of_ne_of_ne hxne1 hxne2]
          exact Fin.ext (by simp [hsfix])
        have hy1 : diagSwap hk y q ⟨y.1 + (σ s).1, by have hy := y.isLt; have hq := (σ s).isLt; omega⟩ =
            ⟨y.1 + s.1, by have hy := y.isLt; have hs' := s.isLt; omega⟩ := by
          unfold diagSwap
          rw [Equiv.swap_apply_of_ne_of_ne hyne1 hyne2]
          exact Fin.ext (by simp [hsfix])
        rw [hx1, hy1]
        have hs1 : (⟨x.1 + (σ s).1, by have hx := x.isLt; have hq := (σ s).isLt; omega⟩ : Fin n) =
            ⟨x.1 + s.1, by have hx := x.isLt; have hs' := s.isLt; omega⟩ := Fin.ext (by simp [hsfix])
        have hs2 : (⟨y.1 + (σ s).1, by have hy := y.isLt; have hq := (σ s).isLt; omega⟩ : Fin n) =
            ⟨y.1 + s.1, by have hy := y.isLt; have hs' := s.isLt; omega⟩ := Fin.ext (by simp [hsfix])
        rw [hs1, hs2]
        cases A _ _ <;> cases ω.1 _ _ <;> simp
  refine Finset.card_bij (fun r _ => σ.symm r) ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_filter] at hr ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h0 := hzero_eq (σ.symm r)
    rw [Equiv.apply_symm_apply] at h0
    exact h0.symm.trans hr.2
  · intro r₁ _ r₂ _ h; exact σ.symm.injective h
  · intro s hs
    refine ⟨σ s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hzero_eq s).trans (Finset.mem_filter.mp hs).2⟩,
      Equiv.symm_apply_apply _ _⟩

/-- When both `(0)` and `(q)` diagonal entries have `(A ⊕ X) = false`, Bob's full deletion
stream `bobVCDelStream` is bit-for-bit identical under `phiSwap`. -/
theorem bobVCDelStream_phiSwap_of_zeros {n k : Nat} {BCoin : Type} (hk : k ≤ n)
    (A : BIndMatrix n) (x y : Fin (n - k)) (q : Fin k) (ω : VCRunCoin n BCoin)
    (h0 : vcZeroAt0 A x y ω = true) (hq : vcDiagZeroAt hk A x y q ω.1 = true) :
    bobVCDelStream (trueBIndQuery n k A x y) (phiSwap hk A x y q ω).1
        (phiSwap hk A x y q ω).2.1 (phiSwap hk A x y q ω).2.2.1 =
      bobVCDelStream (trueBIndQuery n k A x y) ω.1 ω.2.1 ω.2.2.1 := by
  unfold bobVCDelStream
  congr 1
  refine List.filter_congr fun p _ => ?_
  unfold vcDelPred trueBIndQuery trueSubMatrix
  dsimp only
  have hsym1 : (phiSwap hk A x y q ω).2.1.symm p.1 = diagSwap hk x q (ω.2.1.symm p.1) := by
    dsimp only [phiSwap]; exact perm_mul_diagSwap_symm_vc hk ω.2.1 x q p.1
  have hsym2 : (phiSwap hk A x y q ω).2.2.1.symm p.2 = diagSwap hk y q (ω.2.2.1.symm p.2) := by
    dsimp only [phiSwap]; exact perm_mul_diagSwap_symm_vc hk ω.2.2.1 y q p.2
  rw [hsym1, hsym2]
  let i := ω.2.1.symm p.1
  let j := ω.2.2.1.symm p.2
  have hax0 : xor (A ⟨x.1, by have hx := x.isLt; omega⟩ ⟨y.1, by have hy := y.isLt; omega⟩)
      (ω.1 ⟨x.1, by have hx := x.isLt; omega⟩ ⟨y.1, by have hy := y.isLt; omega⟩) = false := by
    unfold vcZeroAt0 at h0; simpa using h0
  have haxq : xor (A ⟨x.1 + q.1, by have hx := x.isLt; have hq' := q.isLt; omega⟩
        ⟨y.1 + q.1, by have hy := y.isLt; have hq' := q.isLt; omega⟩)
      (ω.1 ⟨x.1 + q.1, by have hx := x.isLt; have hq' := q.isLt; omega⟩
        ⟨y.1 + q.1, by have hy := y.isLt; have hq' := q.isLt; omega⟩) = false := by
    unfold vcDiagZeroAt at hq; simpa using hq
  have hwin1 := diagSwap_window_iff hk x q i
  have hwin2 := diagSwap_window_iff hk y q j
  have hidx_cases :
      ((i.1 = x.1 ∧ j.1 = y.1) ∨
        (i.1 = x.1 + q.1 ∧ j.1 = y.1 + q.1) ∨
        (¬(i.1 = x.1 ∧ j.1 = y.1) ∧ ¬(i.1 = x.1 + q.1 ∧ j.1 = y.1 + q.1))) := by
    tauto
  rcases hidx_cases with ⟨hi0, hj0⟩ | ⟨hiq, hjq⟩ | ⟨hn0, hnq⟩
  · have hi_eq : i = ⟨x.1, by have hx := x.isLt; omega⟩ := Fin.ext hi0
    have hj_eq : j = ⟨y.1, by have hy := y.isLt; omega⟩ := Fin.ext hj0
    change (inS n k x y (diagSwap hk x q i) (diagSwap hk y q j) &&
      xor (if inS n k x y (diagSwap hk x q i) (diagSwap hk y q j) then
        A (diagSwap hk x q i) (diagSwap hk y q j) else false)
        ((phiSwap hk A x y q ω).1 (diagSwap hk x q i) (diagSwap hk y q j))) =
      (inS n k x y i j && xor (if inS n k x y i j then A i j else false) (ω.1 i j))
    have hsw1 : diagSwap hk x q i = ⟨x.1 + q.1, by have hx := x.isLt; have hq' := q.isLt; omega⟩ := by
      rw [hi_eq]; unfold diagSwap; exact Equiv.swap_apply_left _ _
    have hsw2 : diagSwap hk y q j = ⟨y.1 + q.1, by have hy := y.isLt; have hq' := q.isLt; omega⟩ := by
      rw [hj_eq]; unfold diagSwap; exact Equiv.swap_apply_left _ _
    rw [hsw1, hsw2, hi_eq, hj_eq]
    have hnot_inS : inS n k x y ⟨x.1, by have hx := x.isLt; omega⟩
        ⟨y.1, by have hy := y.isLt; omega⟩ = false := by
      apply Bool.eq_false_iff.mpr
      intro hmem
      exact (inS_eq_true_iff.mp hmem).2 ⟨rfl, rfl⟩
    rw [hnot_inS]
    simp only [Bool.false_and]
    unfold phiSwap
    dsimp only
    by_cases hq0 : q.1 = 0
    · have hinS0 : inS n k x y ⟨x.1 + q.1, by have hx := x.isLt; have hq' := q.isLt; omega⟩
          ⟨y.1 + q.1, by have hy := y.isLt; have hq' := q.isLt; omega⟩ = false := by
        apply Bool.eq_false_iff.mpr; intro hmem
        exact (inS_eq_true_iff.mp hmem).2 ⟨by dsimp; omega, by dsimp; omega⟩
      simp [hinS0]
    · have hinS1 : inS n k x y ⟨x.1 + q.1, by have hx := x.isLt; have hq' := q.isLt; omega⟩
          ⟨y.1 + q.1, by have hy := y.isLt; have hq' := q.isLt; omega⟩ = true :=
        inS_eq_true_iff.mpr ⟨⟨by omega, by have hq' := q.isLt; omega,
          by omega, by have hq' := q.isLt; omega⟩, fun h => hq0 (by have := h.1; dsimp at this; omega)⟩
      simp only [hinS1, Bool.true_and, ↓reduceIte]
      have hds1 : diagSwap hk x q ⟨x.1 + q.1, by have hx := x.isLt; have hq' := q.isLt; omega⟩ =
          ⟨x.1, by have hx := x.isLt; omega⟩ := by
        unfold diagSwap; exact Equiv.swap_apply_right _ _
      have hds2 : diagSwap hk y q ⟨y.1 + q.1, by have hy := y.isLt; have hq' := q.isLt; omega⟩ =
          ⟨y.1, by have hy := y.isLt; omega⟩ := by
        unfold diagSwap; exact Equiv.swap_apply_right _ _
      rw [hds1, hds2]
      have hxx : ∀ a b c : Bool, xor a (xor a (xor b c)) = xor b c :=
        fun a b c => by cases a <;> cases b <;> cases c <;> rfl
      rw [hxx, hax0]
  · have hi_eq : i = ⟨x.1 + q.1, by have hx := x.isLt; have hq' := q.isLt; omega⟩ := Fin.ext hiq
    have hj_eq : j = ⟨y.1 + q.1, by have hy := y.isLt; have hq' := q.isLt; omega⟩ := Fin.ext hjq
    change (inS n k x y (diagSwap hk x q i) (diagSwap hk y q j) &&
      xor (if inS n k x y (diagSwap hk x q i) (diagSwap hk y q j) then
        A (diagSwap hk x q i) (diagSwap hk y q j) else false)
        ((phiSwap hk A x y q ω).1 (diagSwap hk x q i) (diagSwap hk y q j))) =
      (inS n k x y i j && xor (if inS n k x y i j then A i j else false) (ω.1 i j))
    have hsw1 : diagSwap hk x q i = ⟨x.1, by have hx := x.isLt; omega⟩ := by
      rw [hi_eq]; unfold diagSwap; exact Equiv.swap_apply_right _ _
    have hsw2 : diagSwap hk y q j = ⟨y.1, by have hy := y.isLt; omega⟩ := by
      rw [hj_eq]; unfold diagSwap; exact Equiv.swap_apply_right _ _
    rw [hsw1, hsw2, hi_eq, hj_eq]
    have hnot_inS : inS n k x y ⟨x.1, by have hx := x.isLt; omega⟩
        ⟨y.1, by have hy := y.isLt; omega⟩ = false := by
      apply Bool.eq_false_iff.mpr; intro hmem; exact (inS_eq_true_iff.mp hmem).2 ⟨rfl, rfl⟩
    rw [hnot_inS]
    simp only [Bool.false_and]
    by_cases hq0 : q.1 = 0
    · have hinS0 : inS n k x y ⟨x.1 + q.1, by have hx := x.isLt; have hq' := q.isLt; omega⟩
          ⟨y.1 + q.1, by have hy := y.isLt; have hq' := q.isLt; omega⟩ = false := by
        apply Bool.eq_false_iff.mpr; intro hmem
        exact (inS_eq_true_iff.mp hmem).2 ⟨by dsimp; omega, by dsimp; omega⟩
      simp [hinS0]
    · have hinS1 : inS n k x y ⟨x.1 + q.1, by have hx := x.isLt; have hq' := q.isLt; omega⟩
          ⟨y.1 + q.1, by have hy := y.isLt; have hq' := q.isLt; omega⟩ = true :=
        inS_eq_true_iff.mpr ⟨⟨by omega, by have hq' := q.isLt; omega,
          by omega, by have hq' := q.isLt; omega⟩, fun h => hq0 (by have := h.1; dsimp at this; omega)⟩
      simp only [hinS1, Bool.true_and, ↓reduceIte, haxq]
  · change (inS n k x y (diagSwap hk x q i) (diagSwap hk y q j) &&
      xor (if inS n k x y (diagSwap hk x q i) (diagSwap hk y q j) then
        A (diagSwap hk x q i) (diagSwap hk y q j) else false)
        ((phiSwap hk A x y q ω).1 (diagSwap hk x q i) (diagSwap hk y q j))) =
      (inS n k x y i j && xor (if inS n k x y i j then A i j else false) (ω.1 i j))
    have hinS_eq : inS n k x y (diagSwap hk x q i) (diagSwap hk y q j) = inS n k x y i j := by
      apply Bool.eq_iff_iff.mpr
      simp only [inS_eq_true_iff]
      constructor
      · rintro ⟨⟨hi1, hi2, hj1, hj2⟩, hne'⟩
        refine ⟨⟨(hwin1.mp ⟨hi1, hi2⟩).1, (hwin1.mp ⟨hi1, hi2⟩).2,
          (hwin2.mp ⟨hj1, hj2⟩).1, (hwin2.mp ⟨hj1, hj2⟩).2⟩, ?_⟩
        rintro ⟨hx', hy'⟩
        have hieq : i = ⟨x.1, by have hx := x.isLt; omega⟩ := Fin.ext hx'
        have hjeq : j = ⟨y.1, by have hy := y.isLt; omega⟩ := Fin.ext hy'
        exact hn0 ⟨hx', hy'⟩
      · rintro ⟨⟨hi1, hi2, hj1, hj2⟩, hne'⟩
        refine ⟨⟨(hwin1.mpr ⟨hi1, hi2⟩).1, (hwin1.mpr ⟨hi1, hi2⟩).2,
          (hwin2.mpr ⟨hj1, hj2⟩).1, (hwin2.mpr ⟨hj1, hj2⟩).2⟩, ?_⟩
        rintro ⟨hx', hy'⟩
        apply hnq
        have hi_eq : i = diagSwap hk x q ⟨x.1, by have hx := x.isLt; omega⟩ := by
          rw [← Equiv.swap_apply_self (α := Fin n) _ _ i]
          change diagSwap hk x q (diagSwap hk x q i) = _
          congr 1; exact Fin.ext hx'
        have hj_eq : j = diagSwap hk y q ⟨y.1, by have hy := y.isLt; omega⟩ := by
          rw [← Equiv.swap_apply_self (α := Fin n) _ _ j]
          change diagSwap hk y q (diagSwap hk y q j) = _
          congr 1; exact Fin.ext hy'
        have hs1 : diagSwap hk x q ⟨x.1, by have hx := x.isLt; omega⟩ =
            ⟨x.1 + q.1, by have hx := x.isLt; have hq' := q.isLt; omega⟩ := by
          unfold diagSwap; exact Equiv.swap_apply_left _ _
        have hs2 : diagSwap hk y q ⟨y.1, by have hy := y.isLt; omega⟩ =
            ⟨y.1 + q.1, by have hy := y.isLt; have hq' := q.isLt; omega⟩ := by
          unfold diagSwap; exact Equiv.swap_apply_left _ _
        rw [hi_eq, hs1, hj_eq, hs2]
        exact ⟨rfl, rfl⟩
    rw [hinS_eq]
    by_cases hr : inS n k x y i j = true
    · simp only [hr, Bool.true_and, ↓reduceIte]
      have hid1 : diagSwap hk x q (diagSwap hk x q i) = i := Equiv.swap_apply_self _ _ _
      have hid2 : diagSwap hk y q (diagSwap hk y q j) = j := Equiv.swap_apply_self _ _ _
      unfold phiSwap
      dsimp only
      rw [hid1, hid2]
      cases A (diagSwap hk x q i) (diagSwap hk y q j) <;> cases A i j <;> cases ω.1 i j <;> simp
    · simp [hr]

/-- **`Lemma 10` (`Dark & Konrad '20`, Diagonal Zero-Entry Cover Bound):**
For `1 ≤ C` and `k < n`, under `runD = matchRunDist n B_alg.coinDist`,
`(0.99 k / 2) * Pr[ZeroAt0 ∧ AlgoSucc ∧ GoodDiag ∧ Covered0] ≤ C * (2(n - k) + 1) * Pr[ZeroAt0]`. -/
theorem dk20_lemma10_zero_diag_cover_prob {n k S : Nat}
    (B_alg : RandDynStreamAlgo (BipVert n) (Finset (BipVert n)) S)
    {C : ℝ} (hC : 1 ≤ C) (hk : k < n) (A : BIndMatrix n) (x y : Fin (n - k)) :
    open Classical in
    (99 : ℝ) * (k : ℝ) / 200 *
      probEvent (matchRunDist n B_alg.coinDist) (fun ω =>
        vcZeroAt0 A x y ω = true ∧ vcAlgoSucc B_alg C A x y ω ∧
          vcGoodDiag (le_of_lt hk) A x y ω ∧ vcCovered0 B_alg A x y ω = true) ≤
      C * (2 * ((n - k : Nat) : ℝ) + 1) *
        probEvent (matchRunDist n B_alg.coinDist) (fun ω => vcZeroAt0 A x y ω = true) := by
  classical
  have hk_le : k ≤ n := le_of_lt hk
  let D := matchRunDist n B_alg.coinDist
  let baseEv : VCRunCoin n B_alg.Coin → Prop := fun ω =>
    vcZeroAt0 A x y ω = true ∧ vcAlgoSucc B_alg C A x y ω ∧ vcGoodDiag hk_le A x y ω
  have hlow_sum :
      (99 : ℝ) * (k : ℝ) / 200 *
        probEvent D (fun ω => baseEv ω ∧ vcCovered0 B_alg A x y ω = true) ≤
      ∑ q : Fin k, probEvent D (fun ω =>
        baseEv ω ∧ vcCovered0 B_alg A x y ω = true ∧ vcDiagZeroAt hk_le A x y q ω.1 = true) := by
    have hpt :
        (99 : ℝ) * (k : ℝ) / 200 *
          probEvent D (fun ω => baseEv ω ∧ vcCovered0 B_alg A x y ω = true) ≤
        ∑ ω : VCRunCoin n B_alg.Coin,
          if baseEv ω ∧ vcCovered0 B_alg A x y ω = true then
            D.p ω * (vcDiagZeroCount hk_le A x y ω.1 : ℝ) else 0 := by
      unfold probEvent
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      split_ifs with h
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_left h.1.2.2 (D.nonneg ω)
      · simp
    have hswap :
        (∑ ω : VCRunCoin n B_alg.Coin,
          if baseEv ω ∧ vcCovered0 B_alg A x y ω = true then
            D.p ω * (vcDiagZeroCount hk_le A x y ω.1 : ℝ) else 0) =
        ∑ q : Fin k, probEvent D (fun ω =>
          baseEv ω ∧ vcCovered0 B_alg A x y ω = true ∧ vcDiagZeroAt hk_le A x y q ω.1 = true) := by
      unfold vcDiagZeroCount hitCount hitSet probEvent
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : baseEv ω ∧ vcCovered0 B_alg A x y ω = true
      · simp only [h, ↓reduceIte, true_and]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      · simp only [h, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun q _ => ?_
        split_ifs with hq
        · exact absurd ⟨hq.1, hq.2.1⟩ h
        · rfl
    linarith
  have hphi_eq : ∀ q : Fin k,
      probEvent D (fun ω =>
        baseEv ω ∧ vcCovered0 B_alg A x y ω = true ∧ vcDiagZeroAt hk_le A x y q ω.1 = true) =
      probEvent D (fun ω =>
        baseEv ω ∧ vcDiagZeroAt hk_le A x y q ω.1 = true ∧
          (Sum.inl (ω.2.1 ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩) ∈
              vcRunCover B_alg A x y ω ∨
           Sum.inr (ω.2.2.1 ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩) ∈
              vcRunCover B_alg A x y ω)) := by
    intro q
    unfold probEvent
    let φ : Equiv.Perm (VCRunCoin n B_alg.Coin) :=
      { toFun := phiSwap hk_le A x y q
        invFun := phiSwap hk_le A x y q
        left_inv := phiSwap_involutive hk_le A x y q
        right_inv := phiSwap_involutive hk_le A x y q }
    refine Fintype.sum_equiv φ _ _ fun ω => ?_
    change (if baseEv ω ∧ vcCovered0 B_alg A x y ω = true ∧ vcDiagZeroAt hk_le A x y q ω.1 = true
        then D.p ω else 0) =
      (if baseEv (phiSwap hk_le A x y q ω) ∧
          vcDiagZeroAt hk_le A x y q (phiSwap hk_le A x y q ω).1 = true ∧
          (Sum.inl ((phiSwap hk_le A x y q ω).2.1 ⟨x.1 + q.1, _⟩) ∈
              vcRunCover B_alg A x y (phiSwap hk_le A x y q ω) ∨
           Sum.inr ((phiSwap hk_le A x y q ω).2.2.1 ⟨y.1 + q.1, _⟩) ∈
              vcRunCover B_alg A x y (phiSwap hk_le A x y q ω)) then
        D.p (phiSwap hk_le A x y q ω) else 0)
    have hprob := matchRunDist_phiSwap_prob B_alg.coinDist hk_le A x y q ω
    have h0_iff :
        vcZeroAt0 A x y (phiSwap hk_le A x y q ω) = true ↔ vcDiagZeroAt hk_le A x y q ω.1 = true := by
      unfold vcZeroAt0 vcDiagZeroAt phiSwap
      dsimp only
      have hs1 : diagSwap hk_le x q ⟨x.1, by have hx := x.isLt; omega⟩ =
          ⟨x.1 + q.1, by have hx := x.isLt; have hq' := q.isLt; omega⟩ := by
        unfold diagSwap; exact Equiv.swap_apply_left _ _
      have hs2 : diagSwap hk_le y q ⟨y.1, by have hy := y.isLt; omega⟩ =
          ⟨y.1 + q.1, by have hy := y.isLt; have hq' := q.isLt; omega⟩ := by
        unfold diagSwap; exact Equiv.swap_apply_left _ _
      rw [hs1, hs2]
      cases A _ _ <;> cases ω.1 _ _ <;> simp
    have hq_iff :
        vcDiagZeroAt hk_le A x y q (phiSwap hk_le A x y q ω).1 = true ↔ vcZeroAt0 A x y ω = true := by
      unfold vcZeroAt0 vcDiagZeroAt phiSwap
      dsimp only
      have hs1 : diagSwap hk_le x q ⟨x.1 + q.1, by have hx := x.isLt; have hq' := q.isLt; omega⟩ =
          ⟨x.1, by have hx := x.isLt; omega⟩ := by
        unfold diagSwap; exact Equiv.swap_apply_right _ _
      have hs2 : diagSwap hk_le y q ⟨y.1 + q.1, by have hy := y.isLt; have hq' := q.isLt; omega⟩ =
          ⟨y.1, by have hy := y.isLt; omega⟩ := by
        unfold diagSwap; exact Equiv.swap_apply_right _ _
      rw [hs1, hs2]
      cases A _ _ <;> cases ω.1 _ _ <;> simp
    have hswap_l :
        (phiSwap hk_le A x y q ω).2.1 ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩ =
          ω.2.1 ⟨x.1, by have hx := x.isLt; omega⟩ := by
      unfold phiSwap diagSwap; simp [Equiv.swap_apply_right]
    have hswap_r :
        (phiSwap hk_le A x y q ω).2.2.1 ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩ =
          ω.2.2.1 ⟨y.1, by have hy := y.isLt; omega⟩ := by
      unfold phiSwap diagSwap; simp [Equiv.swap_apply_right]
    by_cases hzero_both : vcZeroAt0 A x y ω = true ∧ vcDiagZeroAt hk_le A x y q ω.1 = true
    · have hstream :
          vcFullStream A (phiSwap hk_le A x y q ω).1 (phiSwap hk_le A x y q ω).2.1
              (phiSwap hk_le A x y q ω).2.2.1 (trueBIndQuery n k A x y) =
            vcFullStream A ω.1 ω.2.1 ω.2.2.1 (trueBIndQuery n k A x y) := by
        unfold vcFullStream
        rw [permXorMatrix_phiSwap, bobVCDelStream_phiSwap_of_zeros hk_le A x y q ω hzero_both.1 hzero_both.2]
      have hcover_eq : vcRunCover B_alg A x y (phiSwap hk_le A x y q ω) = vcRunCover B_alg A x y ω := by
        unfold vcRunCover
        have hrB : (phiSwap hk_le A x y q ω).2.2.2 = ω.2.2.2 := rfl
        rw [hstream, hrB]
      have hsucc_eq : vcAlgoSucc B_alg C A x y (phiSwap hk_le A x y q ω) ↔ vcAlgoSucc B_alg C A x y ω := by
        unfold vcAlgoSucc
        have hG_edges :
            (streamFinalGraph (vcFullStream A (phiSwap hk_le A x y q ω).1 (phiSwap hk_le A x y q ω).2.1
                (phiSwap hk_le A x y q ω).2.2.1 (trueBIndQuery n k A x y))
              (isValidSimpleGraphStream_vc A _ x y _ _)).edges =
            (streamFinalGraph (vcFullStream A ω.1 ω.2.1 ω.2.2.1 (trueBIndQuery n k A x y))
              (isValidSimpleGraphStream_vc A _ x y _ _)).edges := by
          simp [streamFinalGraph, hstream]
        have hcov_iff : ∀ I,
            IsGraphVertexCover
              (streamFinalGraph (vcFullStream A (phiSwap hk_le A x y q ω).1 (phiSwap hk_le A x y q ω).2.1
                (phiSwap hk_le A x y q ω).2.2.1 (trueBIndQuery n k A x y))
                (isValidSimpleGraphStream_vc A _ x y _ _)) I ↔
            IsGraphVertexCover
              (streamFinalGraph (vcFullStream A ω.1 ω.2.1 ω.2.2.1 (trueBIndQuery n k A x y))
                (isValidSimpleGraphStream_vc A _ x y _ _)) I := fun I => by
          simp only [IsGraphVertexCover, hG_edges]
        have hmvc_eq :
            minVertexCoverSize
              (streamFinalGraph (vcFullStream A (phiSwap hk_le A x y q ω).1 (phiSwap hk_le A x y q ω).2.1
                (phiSwap hk_le A x y q ω).2.2.1 (trueBIndQuery n k A x y))
                (isValidSimpleGraphStream_vc A _ x y _ _)) =
            minVertexCoverSize
              (streamFinalGraph (vcFullStream A ω.1 ω.2.1 ω.2.2.1 (trueBIndQuery n k A x y))
                (isValidSimpleGraphStream_vc A _ x y _ _)) := by
          unfold minVertexCoverSize
          congr 1; ext C₀
          simp only [Finset.mem_filter, Finset.mem_powerset]
          exact and_congr Iff.rfl (hcov_iff C₀)
        dsimp only
        rw [hcover_eq, hmvc_eq]
        exact and_congr (hcov_iff _) Iff.rfl
      have hdiag_iff : vcGoodDiag hk_le A x y (phiSwap hk_le A x y q ω) ↔ vcGoodDiag hk_le A x y ω := by
        unfold vcGoodDiag
        rw [vcDiagZeroCount_phiSwap]
      by_cases hL : baseEv ω ∧ vcCovered0 B_alg A x y ω = true ∧ vcDiagZeroAt hk_le A x y q ω.1 = true
      · have hR : baseEv (phiSwap hk_le A x y q ω) ∧
            vcDiagZeroAt hk_le A x y q (phiSwap hk_le A x y q ω).1 = true ∧
            (Sum.inl ((phiSwap hk_le A x y q ω).2.1
                ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩) ∈
                vcRunCover B_alg A x y (phiSwap hk_le A x y q ω) ∨
             Sum.inr ((phiSwap hk_le A x y q ω).2.2.1
                ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩) ∈
                vcRunCover B_alg A x y (phiSwap hk_le A x y q ω)) := by
          refine ⟨⟨h0_iff.mpr hzero_both.2, hsucc_eq.mpr hL.1.2.1, hdiag_iff.mpr hL.1.2.2⟩,
            hq_iff.mpr hzero_both.1, ?_⟩
          rw [hswap_l, hswap_r, hcover_eq]
          unfold vcCovered0 at hL
          exact decide_eq_true_eq.mp hL.2.1
        simp only [hL, hR]
        exact hprob.symm
      · have hR : ¬(baseEv (phiSwap hk_le A x y q ω) ∧
            vcDiagZeroAt hk_le A x y q (phiSwap hk_le A x y q ω).1 = true ∧
            (Sum.inl ((phiSwap hk_le A x y q ω).2.1
                ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩) ∈
                vcRunCover B_alg A x y (phiSwap hk_le A x y q ω) ∨
             Sum.inr ((phiSwap hk_le A x y q ω).2.2.1
                ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩) ∈
                vcRunCover B_alg A x y (phiSwap hk_le A x y q ω))) := by
          rintro ⟨⟨_, hs, hg⟩, _, hcov⟩
          apply hL
          refine ⟨⟨hzero_both.1, hsucc_eq.mp hs, hdiag_iff.mp hg⟩, ?_, hzero_both.2⟩
          rw [hswap_l, hswap_r, hcover_eq] at hcov
          unfold vcCovered0
          exact decide_eq_true_eq.mpr hcov
        simp only [hL, hR, ↓reduceIte]
    · have hL : ¬(baseEv ω ∧ vcCovered0 B_alg A x y ω = true ∧ vcDiagZeroAt hk_le A x y q ω.1 = true) :=
        fun ⟨hb, _, hq'⟩ => hzero_both ⟨hb.1, hq'⟩
      have hR : ¬(baseEv (phiSwap hk_le A x y q ω) ∧
            vcDiagZeroAt hk_le A x y q (phiSwap hk_le A x y q ω).1 = true ∧
            (Sum.inl ((phiSwap hk_le A x y q ω).2.1
                ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩) ∈
                vcRunCover B_alg A x y (phiSwap hk_le A x y q ω) ∨
             Sum.inr ((phiSwap hk_le A x y q ω).2.2.1
                ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩) ∈
                vcRunCover B_alg A x y (phiSwap hk_le A x y q ω))) := by
        rintro ⟨hb, hq', _⟩
        exact hzero_both ⟨hq_iff.mp hq', h0_iff.mp hb.1⟩
      simp only [hL, hR, ↓reduceIte]
  have hup_sum :
      (∑ q : Fin k, probEvent D (fun ω =>
        baseEv ω ∧ vcDiagZeroAt hk_le A x y q ω.1 = true ∧
          (Sum.inl (ω.2.1 ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩) ∈
              vcRunCover B_alg A x y ω ∨
           Sum.inr (ω.2.2.1 ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩) ∈
              vcRunCover B_alg A x y ω))) ≤
      C * (2 * ((n - k : Nat) : ℝ) + 1) * probEvent D (fun ω => vcZeroAt0 A x y ω = true) := by
    have hcomm :
        (∑ q : Fin k, probEvent D (fun ω =>
          baseEv ω ∧ vcDiagZeroAt hk_le A x y q ω.1 = true ∧
            (Sum.inl (ω.2.1 ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩) ∈
                vcRunCover B_alg A x y ω ∨
             Sum.inr (ω.2.2.1 ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩) ∈
                vcRunCover B_alg A x y ω))) =
        ∑ ω : VCRunCoin n B_alg.Coin,
          if baseEv ω then D.p ω *
            (((Finset.univ : Finset (Fin k)).filter fun q =>
              vcDiagZeroAt hk_le A x y q ω.1 = true ∧
              (Sum.inl (ω.2.1 ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩) ∈
                  vcRunCover B_alg A x y ω ∨
               Sum.inr (ω.2.2.1 ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩) ∈
                  vcRunCover B_alg A x y ω)).card : ℝ)
          else 0 := by
      unfold probEvent
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases hb : baseEv ω
      · simp only [hb, true_and, ↓reduceIte]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      · simp [hb]
    rw [hcomm]
    have hpt_le : ∀ ω, baseEv ω →
        (((Finset.univ : Finset (Fin k)).filter fun q =>
          vcDiagZeroAt hk_le A x y q ω.1 = true ∧
          (Sum.inl (ω.2.1 ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩) ∈
              vcRunCover B_alg A x y ω ∨
           Sum.inr (ω.2.2.1 ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩) ∈
              vcRunCover B_alg A x y ω)).card : ℝ) ≤
        C * (2 * ((n - k : Nat) : ℝ) + 1) := by
      intro ω hb
      let I := vcRunCover B_alg A x y ω
      have hsub_disj :
          ((Finset.univ : Finset (Fin k)).filter fun q =>
            vcDiagZeroAt hk_le A x y q ω.1 = true ∧
            (Sum.inl (ω.2.1 ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩) ∈ I ∨
             Sum.inr (ω.2.2.1 ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩) ∈
                I)).card ≤ I.card := by
        let fMap : Fin k → BipVert n := fun q =>
          if Sum.inl (ω.2.1 ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩) ∈ I
          then Sum.inl (ω.2.1 ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩)
          else Sum.inr (ω.2.2.1 ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩)
        refine Finset.card_le_card_of_injOn fMap (fun q hq => ?_) (fun q₁ _ q₂ _ h => ?_)
        · rw [Finset.coe_filter] at hq
          dsimp [fMap]
          split_ifs with hL
          · exact hL
          · rcases hq.2.2 with h1 | h2
            · exact absurd h1 hL
            · exact h2
        · dsimp [fMap] at h
          by_cases h1 :
              Sum.inl (ω.2.1 ⟨x.1 + q₁.1, by have hx := x.isLt; have hq := q₁.isLt; omega⟩) ∈ I <;>
            by_cases h2 :
              Sum.inl (ω.2.1 ⟨x.1 + q₂.1, by have hx := x.isLt; have hq := q₂.isLt; omega⟩) ∈ I
          · simp only [h1, h2, ↓reduceIte] at h
            have heq := ω.2.1.injective (Sum.inl.inj h)
            exact Fin.ext (by simp [Fin.ext_iff] at heq; omega)
          · simp only [h1, h2, ↓reduceIte] at h
            cases h
          · simp only [h1, h2, ↓reduceIte] at h
            cases h
          · simp only [h1, h2, ↓reduceIte] at h
            have heq := ω.2.2.1.injective (Sum.inr.inj h)
            exact Fin.ext (by simp [Fin.ext_iff] at heq; omega)
      have hI_ub : (I.card : ℝ) ≤ C * (2 * ((n - k : Nat) : ℝ) + 1) := by
        have hS := hb.2.1
        have hmvc_eq := minVertexCoverSize_unperm_eq_final A ω.1 x y ω.2.1 ω.2.2.1
          (isValidSimpleGraphStream_vc A ω.1 x y ω.2.1 ω.2.2.1)
        have hlem9 := dk20_lemma9_vc_upper_bound hk_le A ω.1 x y
        have hmvc_le : (minVertexCoverSize
            (streamFinalGraph (vcFullStream A ω.1 ω.2.1 ω.2.2.1 (trueBIndQuery n k A x y))
              (isValidSimpleGraphStream_vc A ω.1 x y ω.2.1 ω.2.2.1)) : ℝ) ≤
            2 * ((n - k : Nat) : ℝ) + 1 := by
          rw [← hmvc_eq]
          exact_mod_cast hlem9
        have hC_nn : 0 ≤ C := le_trans zero_le_one hC
        exact le_trans hS.2 (mul_le_mul_of_nonneg_left hmvc_le hC_nn)
      have hle_r : (((Finset.univ : Finset (Fin k)).filter fun q =>
          vcDiagZeroAt hk_le A x y q ω.1 = true ∧
          (Sum.inl (ω.2.1 ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩) ∈ I ∨
           Sum.inr (ω.2.2.1 ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩) ∈
              I)).card : ℝ) ≤ (I.card : ℝ) := by
        exact_mod_cast hsub_disj
      exact le_trans hle_r hI_ub
    calc
      (∑ ω : VCRunCoin n B_alg.Coin,
        if baseEv ω then D.p ω *
          (((Finset.univ : Finset (Fin k)).filter fun q =>
            vcDiagZeroAt hk_le A x y q ω.1 = true ∧
            (Sum.inl (ω.2.1 ⟨x.1 + q.1, by have hx := x.isLt; have hq := q.isLt; omega⟩) ∈
                vcRunCover B_alg A x y ω ∨
             Sum.inr (ω.2.2.1 ⟨y.1 + q.1, by have hy := y.isLt; have hq := q.isLt; omega⟩) ∈
                vcRunCover B_alg A x y ω)).card : ℝ)
        else 0)
          ≤ ∑ ω : VCRunCoin n B_alg.Coin,
              if baseEv ω then D.p ω * (C * (2 * ((n - k : Nat) : ℝ) + 1)) else 0 := by
            refine Finset.sum_le_sum fun ω _ => ?_
            split_ifs with hb
            · exact mul_le_mul_of_nonneg_left (hpt_le ω hb) (D.nonneg ω)
            · exact le_rfl
      _ = C * (2 * ((n - k : Nat) : ℝ) + 1) * probEvent D baseEv := by
            unfold probEvent
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ => ?_
            split_ifs <;> ring
      _ ≤ C * (2 * ((n - k : Nat) : ℝ) + 1) * probEvent D (fun ω => vcZeroAt0 A x y ω = true) := by
            refine mul_le_mul_of_nonneg_left (probEvent_mono D fun _ h => h.1) ?_
            positivity
  have hcomb :
      (∑ q : Fin k, probEvent D (fun ω =>
        baseEv ω ∧ vcCovered0 B_alg A x y ω = true ∧ vcDiagZeroAt hk_le A x y q ω.1 = true)) ≤
      C * (2 * ((n - k : Nat) : ℝ) + 1) * probEvent D (fun ω => vcZeroAt0 A x y ω = true) := by
    rw [Finset.sum_congr rfl fun q _ => hphi_eq q]
    exact hup_sum
  dsimp only [D, baseEv] at hlow_sum hcomb
  simpa only [and_assoc] using le_trans hlow_sum hcomb

/-- **`Theorem 11` (`Dark & Konrad '20`, `40`-Run Reduction for Minimum Vertex Cover):**
Given any `C`-approximation randomized dynamic vertex-cover streaming algorithm `B_alg` (`C ≥ 1`,
error `≤ 1 / 400` on valid `2 * n^2`-length simple-graph streams) using `S` bits of space, and any
`k` with `5_000_000 ≤ k`, `k < n`, `200 * C ≤ k`, and `40 * C * (n - k) ≤ n`, there is a
`ProbOneWayProtocol` solving `BInd_{n,k}` with error `≤ 3 / 10 < 1 / 3` using `40 * S` bits. -/
theorem dk20_theorem11_vc_to_bInd {n k S : Nat}
    (B_alg : RandDynStreamAlgo (BipVert n) (Finset (BipVert n)) S)
    {C : ℝ} (hC : 1 ≤ C) (hk_lo : 5_000_000 ≤ k) (hk_hi : k < n)
    (hk_C : 200 * C ≤ (k : ℝ)) (hnk_C : 40 * C * ((n - k : Nat) : ℝ) ≤ (n : ℝ))
    (hApprox : IsVCDynApproxAlgo B_alg C 1 400 (2 * (n * n))) :
    ∃ π : ProbOneWayProtocol (BIndMatrix n) (BIndQuery n k) Bool,
      π.msgBits = 40 * S ∧ SolvesBIndProbReal π (3 / 10) := by
  classical
  let runD := matchRunDist n B_alg.coinDist
  let π : ProbOneWayProtocol (BIndMatrix n) (BIndQuery n k) Bool :=
    { Coin := Fin 40 → VCRunCoin n B_alg.Coin
      coinDist := iidProbDist 40 runD
      msgBits := 40 * S
      alice := fun rs A =>
        packFinTwoPowEquiv 40 S fun t =>
          (B_alg.algo (rs t).2.2.2).runFrom (B_alg.algo (rs t).2.2.2).init
            (aliceBipStream n (permXorMatrix A (rs t).1 (rs t).2.1 (rs t).2.2.1))
      bob := fun rs m q =>
        let states := (packFinTwoPowEquiv 40 S).symm m
        let pred : Fin 40 → Bool := fun t =>
          let ω := rs t
          let I := (B_alg.algo ω.2.2.2).decode
            ((B_alg.algo ω.2.2.2).runFrom (states t) (bobVCDelStream q ω.1 ω.2.1 ω.2.2.1))
          !decide (Sum.inl (ω.2.1 ⟨q.x.1, by have hx := q.x.isLt; omega⟩) ∈ I ∨
            Sum.inr (ω.2.2.1 ⟨q.y.1, by have hy := q.y.isLt; omega⟩) ∈ I)
        match (List.finRange 40).find? pred with
        | some t₀ =>
          (rs t₀).1 ⟨q.x.1, by have hx := q.x.isLt; omega⟩
            ⟨q.y.1, by have hy := q.y.isLt; omega⟩
        | none => false }
  refine ⟨π, rfl, fun A x y => ?_⟩
  have hk_le : k ≤ n := le_of_lt hk_hi
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hAlgo_fail : ∀ t : Fin 40,
      probEvent runD (fun ω => ¬vcAlgoSucc B_alg C A x y ω) ≤ 1 / 400 := by
    intro _
    have hsplit : probEvent runD (fun ω => ¬vcAlgoSucc B_alg C A x y ω) =
        ∑ X : BIndMatrix n, ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
          (unifProbDist (BIndMatrix n)).p X *
            ((unifProbDist (Equiv.Perm (Fin n))).p σ₁ *
              ((unifProbDist (Equiv.Perm (Fin n))).p σ₂ *
                probEvent B_alg.coinDist (fun rB => ¬vcAlgoSucc B_alg C A x y (X, σ₁, σ₂, rB)))) := by
      unfold probEvent runD matchRunDist pairProbDist
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun σ₁ _ =>
        Finset.sum_congr rfl fun σ₂ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun rB _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    have hpt : ∀ X σ₁ σ₂,
        probEvent B_alg.coinDist (fun rB => ¬vcAlgoSucc B_alg C A x y (X, σ₁, σ₂, rB)) ≤ 1 / 400 := by
      intro X σ₁ σ₂
      simpa [vcAlgoSucc, vcRunCover] using hApprox (vcFullStream A X σ₁ σ₂ (trueBIndQuery n k A x y))
        (isValidSimpleGraphStream_vc A X x y σ₁ σ₂)
        (vcFullStream_length_le A X σ₁ σ₂ _)
    calc
      ∑ X : BIndMatrix n, ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
          (unifProbDist (BIndMatrix n)).p X *
            ((unifProbDist (Equiv.Perm (Fin n))).p σ₁ *
              ((unifProbDist (Equiv.Perm (Fin n))).p σ₂ *
                probEvent B_alg.coinDist (fun rB => ¬vcAlgoSucc B_alg C A x y (X, σ₁, σ₂, rB))))
          ≤ ∑ X : BIndMatrix n, ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
              (unifProbDist (BIndMatrix n)).p X *
                ((unifProbDist (Equiv.Perm (Fin n))).p σ₁ *
                  ((unifProbDist (Equiv.Perm (Fin n))).p σ₂ * (1 / 400 : ℝ))) := by
                refine Finset.sum_le_sum fun X _ => Finset.sum_le_sum fun σ₁ _ =>
                  Finset.sum_le_sum fun σ₂ _ => ?_
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hpt X σ₁ σ₂) ((unifProbDist _).nonneg _))
                  ((unifProbDist _).nonneg _)) ((unifProbDist _).nonneg _)
      _ = 1 / 400 := by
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
                      ((unifProbDist (Equiv.Perm (Fin n))).p σ₂ * (1 / 400 : ℝ)))
                  = ∑ X : BIndMatrix n, (unifProbDist (BIndMatrix n)).p X *
                      (∑ σ₁ : Equiv.Perm (Fin n), (unifProbDist (Equiv.Perm (Fin n))).p σ₁ *
                        (∑ σ₂ : Equiv.Perm (Fin n),
                          (unifProbDist (Equiv.Perm (Fin n))).p σ₂ * (1 / 400 : ℝ))) := by
                    simp only [← Finset.mul_sum]
              _ = 1 / 400 := by rw [h1, h1, h2]
  have hAllSucc_fail :
      probEvent π.coinDist (fun rs => ∃ t : Fin 40, ¬vcAlgoSucc B_alg C A x y (rs t)) ≤ 1 / 10 := by
    have hsum_le :
        probEvent (iidProbDist 40 runD) (fun rs => ∃ t : Fin 40, ¬vcAlgoSucc B_alg C A x y (rs t)) ≤
          ∑ t : Fin 40, probEvent (iidProbDist 40 runD) (fun rs => ¬vcAlgoSucc B_alg C A x y (rs t)) := by
      unfold probEvent
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun rs _ => ?_
      by_cases hex : ∃ t : Fin 40, ¬vcAlgoSucc B_alg C A x y (rs t)
      · rcases hex with ⟨t₀, ht₀⟩
        have hex' : ∃ t : Fin 40, ¬vcAlgoSucc B_alg C A x y (rs t) := ⟨t₀, ht₀⟩
        refine le_trans ?_ (Finset.single_le_sum (fun t _ => by
            split_ifs <;> first | exact (iidProbDist 40 runD).nonneg rs | exact le_rfl)
            (Finset.mem_univ t₀))
        simp [hex', ht₀]
      · simp only [hex, ↓reduceIte]
        exact Finset.sum_nonneg fun t _ => by
          split_ifs <;> first | exact (iidProbDist 40 runD).nonneg rs | exact le_rfl
    have hmarg : ∀ t : Fin 40,
        probEvent (iidProbDist 40 runD) (fun rs => ¬vcAlgoSucc B_alg C A x y (rs t)) =
          probEvent runD (fun ω => ¬vcAlgoSucc B_alg C A x y ω) := by
      intro t
      unfold probEvent iidProbDist
      let fac : Fin 40 → VCRunCoin n B_alg.Coin → ℝ := fun j ω =>
        if j = t then (if ¬vcAlgoSucc B_alg C A x y ω then runD.p ω else 0) else runD.p ω
      have hfac : ∀ rs : Fin 40 → VCRunCoin n B_alg.Coin,
          (if ¬vcAlgoSucc B_alg C A x y (rs t) then ∏ j : Fin 40, runD.p (rs j) else 0) =
            ∏ j : Fin 40, fac j (rs j) := by
        intro rs
        by_cases hcond : ¬vcAlgoSucc B_alg C A x y (rs t)
        · simp only [hcond]
          refine Finset.prod_congr rfl fun j _ => ?_
          dsimp [fac]
          by_cases hjt : j = t
          · subst hjt; simp [hcond]
          · simp [hjt]
        · simp only [hcond, ↓reduceIte]
          symm
          refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
          simp [fac, hcond]
      simp_rw [hfac, ← Fintype.prod_sum]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
      have hrest : ∏ j ∈ Finset.univ.erase t, ∑ ω : VCRunCoin n B_alg.Coin, fac j ω = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        have hjne : j ≠ t := (Finset.mem_erase.mp hj).1
        simp [fac, hjne, runD.sum_one]
      rw [hrest, mul_one]
      simp [fac]
    calc
      probEvent (iidProbDist 40 runD) (fun rs => ∃ t : Fin 40, ¬vcAlgoSucc B_alg C A x y (rs t))
          ≤ ∑ t : Fin 40, probEvent (iidProbDist 40 runD) (fun rs => ¬vcAlgoSucc B_alg C A x y (rs t)) :=
            hsum_le
      _ = ∑ t : Fin 40, probEvent runD (fun ω => ¬vcAlgoSucc B_alg C A x y ω) :=
            Finset.sum_congr rfl fun t _ => hmarg t
      _ ≤ ∑ _t : Fin 40, (1 / 400 : ℝ) := Finset.sum_le_sum fun t _ => hAlgo_fail t
      _ = 1 / 10 := by norm_num
  have hNoZero_fail :
      probEvent π.coinDist (fun rs => ∀ t : Fin 40, ¬(vcZeroAt0 A x y (rs t) = true)) ≤
        (1 / 2 : ℝ) ^ 40 := by
    have hZ : probEvent runD (fun ω => vcZeroAt0 A x y ω = true) = 1 / 2 :=
      probEvent_vcZeroAt0 B_alg.coinDist hk_hi A x y
    dsimp only [π]
    unfold probEvent iidProbDist
    have hfac : ∀ rs : Fin 40 → VCRunCoin n B_alg.Coin,
        (if ∀ t : Fin 40, ¬(vcZeroAt0 A x y (rs t) = true) then ∏ t : Fin 40, runD.p (rs t) else 0) =
          ∏ t : Fin 40, (if ¬(vcZeroAt0 A x y (rs t) = true) then runD.p (rs t) else 0) := by
      intro rs
      by_cases h : ∀ t : Fin 40, ¬(vcZeroAt0 A x y (rs t) = true)
      · rw [ite_eq_left_iff.mpr fun hn => absurd h hn]
        exact Finset.prod_congr rfl fun t _ => by rw [ite_eq_left_iff.mpr fun hn => absurd (h t) hn]
      · simp only [h, ↓reduceIte]
        push Not at h
        rcases h with ⟨t, ht⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])).symm
    simp_rw [hfac]
    rw [← Fintype.prod_sum (fun (_ : Fin 40) ω =>
      if ¬(vcZeroAt0 A x y ω = true) then runD.p ω else 0)]
    have hnot := probEvent_not runD (fun ω => vcZeroAt0 A x y ω = true)
    rw [hZ] at hnot
    unfold probEvent at hnot
    have hnot' :
        (∑ ω : VCRunCoin n B_alg.Coin,
          if ¬(vcZeroAt0 A x y ω = true) then runD.p ω else 0) = 1 / 2 := by
      linarith
    simp_rw [hnot']
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let Z : VCRunCoin n B_alg.Coin → Prop := fun ω => vcZeroAt0 A x y ω = true
  let Bad : VCRunCoin n B_alg.Coin → Prop := fun ω =>
    ¬vcGoodDiag hk_le A x y ω ∨ (vcAlgoSucc B_alg C A x y ω ∧ vcCovered0 B_alg A x y ω = true)
  have hFirstHit_fail :
      probEvent π.coinDist (fun rs =>
        (∃ t : Fin 40, Z (rs t)) ∧ ∀ t : Fin 40, Z (rs t) → Bad (rs t)) ≤
      2 * (1 / (k : ℝ) ^ 10) + 440 / 3861 := by
    have hp : probEvent runD Z = 1 / 2 := probEvent_vcZeroAt0 B_alg.coinDist hk_hi A x y
    have hb_good : probEvent runD (fun ω => ¬vcGoodDiag hk_le A x y ω) ≤ 1 / (k : ℝ) ^ 10 :=
      probEvent_not_vcGoodDiag_le B_alg.coinDist hk_lo hk_hi A x y
    have hlem10 := dk20_lemma10_zero_diag_cover_prob B_alg hC hk_hi A x y
    rw [show probEvent (matchRunDist n B_alg.coinDist) (fun ω => vcZeroAt0 A x y ω = true) = 1 / 2
      from hp] at hlem10
    have h39n : (39 : ℝ) * (n : ℝ) ≤ 40 * (k : ℝ) := by
      have hnk_40 : 40 * ((n - k : Nat) : ℝ) ≤ (n : ℝ) := by
        calc
          40 * ((n - k : Nat) : ℝ) = 40 * 1 * ((n - k : Nat) : ℝ) := by ring
          _ ≤ 40 * C * ((n - k : Nat) : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
                linarith
          _ ≤ (n : ℝ) := hnk_C
      have hdiff : ((n - k : Nat) : ℝ) = (n : ℝ) - (k : ℝ) := by rw [Nat.cast_sub hk_le]
      linarith
    have hCnk_bound : C * (2 * ((n - k : Nat) : ℝ) + 1) ≤ (11 : ℝ) / 195 * (k : ℝ) := by
      have h1 : 2 * C * ((n - k : Nat) : ℝ) ≤ 2 * (k : ℝ) / 39 := by
        have ha : 40 * C * ((n - k : Nat) : ℝ) ≤ 40 * (k : ℝ) / 39 := by linarith
        linarith
      have h2 : C ≤ (k : ℝ) / 200 := by linarith
      calc
        C * (2 * ((n - k : Nat) : ℝ) + 1) = 2 * C * ((n - k : Nat) : ℝ) + C := by ring
        _ ≤ 2 * (k : ℝ) / 39 + (k : ℝ) / 200 := by linarith
        _ = (439 : ℝ) / 7800 * (k : ℝ) := by ring
        _ ≤ (11 : ℝ) / 195 * (k : ℝ) := by
              have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
              linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 5_000_000) hk_lo
    have hlem10_val :
        probEvent runD (fun ω =>
          vcZeroAt0 A x y ω = true ∧ vcAlgoSucc B_alg C A x y ω ∧
            vcGoodDiag hk_le A x y ω ∧ vcCovered0 B_alg A x y ω = true) ≤
        (1 / 2) * (440 / 3861 : ℝ) := by
      have h1 : (99 : ℝ) * (k : ℝ) / 200 *
          probEvent runD (fun ω =>
            vcZeroAt0 A x y ω = true ∧ vcAlgoSucc B_alg C A x y ω ∧
              vcGoodDiag hk_le A x y ω ∧ vcCovered0 B_alg A x y ω = true) ≤
          (11 : ℝ) / 195 * (k : ℝ) * (1 / 2) := by
        exact le_trans hlem10 (mul_le_mul_of_nonneg_right hCnk_bound (by norm_num))
      have h2 : probEvent runD (fun ω =>
          vcZeroAt0 A x y ω = true ∧ vcAlgoSucc B_alg C A x y ω ∧
            vcGoodDiag hk_le A x y ω ∧ vcCovered0 B_alg A x y ω = true) ≤
          ((11 : ℝ) / 195 * (1 / 2)) / (99 / 200) := by
        rw [le_div_iff₀ (by norm_num)]
        let pEv := probEvent runD (fun ω =>
          vcZeroAt0 A x y ω = true ∧ vcAlgoSucc B_alg C A x y ω ∧
            vcGoodDiag hk_le A x y ω ∧ vcCovered0 B_alg A x y ω = true)
        change pEv * (99 / 200) ≤ (11 : ℝ) / 195 * (1 / 2)
        have h1' : (99 : ℝ) * (k : ℝ) / 200 * pEv ≤ (11 : ℝ) / 195 * (k : ℝ) * (1 / 2) := h1
        have hk_inv : (k : ℝ) * (99 / 200 * pEv) ≤ (k : ℝ) * ((11 : ℝ) / 195 * (1 / 2)) := by
          linarith
        have hres := le_of_mul_le_mul_left hk_inv hk_pos
        linarith
      linarith
    have hZ_Bad :
        probEvent runD (fun ω => Z ω ∧ Bad ω) ≤
          (1 / 2) * (2 * (1 / (k : ℝ) ^ 10) + 440 / 3861) := by
      have hmono :
          probEvent runD (fun ω => Z ω ∧ Bad ω) ≤
            probEvent runD (fun ω => ¬vcGoodDiag hk_le A x y ω ∨
              (vcZeroAt0 A x y ω = true ∧ vcAlgoSucc B_alg C A x y ω ∧
                vcGoodDiag hk_le A x y ω ∧ vcCovered0 B_alg A x y ω = true)) := by
        refine probEvent_mono runD fun ω ⟨hZ, hB⟩ => ?_
        rcases hB with hng | ⟨hs, hc⟩
        · exact Or.inl hng
        · by_cases hg : vcGoodDiag hk_le A x y ω
          · exact Or.inr ⟨hZ, hs, hg, hc⟩
          · exact Or.inl hg
      have hor := probEvent_or_le runD
        (fun ω => ¬vcGoodDiag hk_le A x y ω)
        (fun ω => vcZeroAt0 A x y ω = true ∧ vcAlgoSucc B_alg C A x y ω ∧
          vcGoodDiag hk_le A x y ω ∧ vcCovered0 B_alg A x y ω = true)
      linarith
    exact iidProbDist_first_hit_prob runD Z Bad hp (by norm_num) hZ_Bad
  have hmono_err :
      probEvent π.coinDist (fun rs =>
        (π.bob rs (π.alice rs A) (trueBIndQuery n k A x y) !=
          A ⟨x.1, by omega⟩ ⟨y.1, by omega⟩) = true) ≤
      probEvent π.coinDist (fun rs =>
        (∃ t : Fin 40, ¬vcAlgoSucc B_alg C A x y (rs t)) ∨
        (∀ t : Fin 40, ¬Z (rs t)) ∨
        ((∃ t : Fin 40, Z (rs t)) ∧ ∀ t : Fin 40, Z (rs t) → Bad (rs t))) := by
    refine probEvent_mono π.coinDist fun rs herr => ?_
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨hAllSucc, hExZ, hNotAllBad⟩
    have hAllSucc' : ∀ t : Fin 40, vcAlgoSucc B_alg C A x y (rs t) := hAllSucc
    rcases hExZ with ⟨t₁, ht₁Z⟩
    have hex_good : ∃ t : Fin 40, Z (rs t) ∧ ¬Bad (rs t) := hNotAllBad ⟨t₁, ht₁Z⟩
    rcases hex_good with ⟨t_good, ht_Z, ht_notBad⟩
    have ht_Q_false : vcCovered0 B_alg A x y (rs t_good) = false := by
      dsimp [Bad] at ht_notBad
      push Not at ht_notBad
      exact Bool.eq_false_iff.mpr fun hT => ht_notBad.2 (hAllSucc' t_good) hT
    have hcover_run_eq : ∀ t : Fin 40,
        (B_alg.algo (rs t).2.2.2).decode
          ((B_alg.algo (rs t).2.2.2).runFrom (((packFinTwoPowEquiv 40 S).symm (π.alice rs A)) t)
            (bobVCDelStream (trueBIndQuery n k A x y) (rs t).1 (rs t).2.1 (rs t).2.2.1)) =
        vcRunCover B_alg A x y (rs t) := by
      intro t
      dsimp only [π, vcRunCover]
      rw [Equiv.symm_apply_apply]
      unfold vcFullStream OnePassStreamAlgo.eval OnePassStreamAlgo.runFrom
      rw [List.foldl_append]
    let pred : Fin 40 → Bool := fun t =>
      let ω := rs t
      let I := (B_alg.algo ω.2.2.2).decode
        ((B_alg.algo ω.2.2.2).runFrom (((packFinTwoPowEquiv 40 S).symm (π.alice rs A)) t)
          (bobVCDelStream (trueBIndQuery n k A x y) ω.1 ω.2.1 ω.2.2.1))
      !decide (Sum.inl (ω.2.1 ⟨x.1, by omega⟩) ∈ I ∨ Sum.inr (ω.2.2.1 ⟨y.1, by omega⟩) ∈ I)
    have hpred_eq : ∀ t : Fin 40, pred t = !(vcCovered0 B_alg A x y (rs t)) := by
      intro t
      dsimp only [pred]
      rw [hcover_run_eq t]
      rfl
    have hbob_case : ∃ t₀ : Fin 40,
        π.bob rs (π.alice rs A) (trueBIndQuery n k A x y) =
          (rs t₀).1 ⟨x.1, by omega⟩ ⟨y.1, by omega⟩ ∧
        vcCovered0 B_alg A x y (rs t₀) = false := by
      have hbob_match : π.bob rs (π.alice rs A) (trueBIndQuery n k A x y) =
          match (List.finRange 40).find? pred with
          | some t₀ => (rs t₀).1 ⟨x.1, by omega⟩ ⟨y.1, by omega⟩
          | none => false := rfl
      rw [hbob_match]
      cases hfind : (List.finRange 40).find? pred with
      | none =>
          exfalso
          have hnone_t := List.find?_eq_none.mp hfind t_good (List.mem_finRange t_good)
          rw [hpred_eq t_good, ht_Q_false] at hnone_t
          simp at hnone_t
      | some t₀ =>
          refine ⟨t₀, rfl, ?_⟩
          have hsome := List.find?_some hfind
          rw [hpred_eq t₀] at hsome
          cases hc : vcCovered0 B_alg A x y (rs t₀)
          · rfl
          · simp [hc] at hsome
    rcases hbob_case with ⟨t₀, hbob_eq, ht₀_Q⟩
    have heq_bit := vcAlgoSucc_uncovered_implies_eq B_alg A x y (rs t₀)
      (hAllSucc' t₀) ht₀_Q
    rw [hbob_eq, heq_bit] at herr
    simp at herr
  have hunion1 := probEvent_or_le π.coinDist
    (fun rs => ∃ t : Fin 40, ¬vcAlgoSucc B_alg C A x y (rs t))
    (fun rs => (∀ t : Fin 40, ¬Z (rs t)) ∨
      ((∃ t : Fin 40, Z (rs t)) ∧ ∀ t : Fin 40, Z (rs t) → Bad (rs t)))
  have hunion2 := probEvent_or_le π.coinDist
    (fun rs => ∀ t : Fin 40, ¬Z (rs t))
    (fun rs => (∃ t : Fin 40, Z (rs t)) ∧ ∀ t : Fin 40, Z (rs t) → Bad (rs t))
  have hk_tail : (1 : ℝ) / (k : ℝ) ^ 10 ≤ 1 / (5_000_000 : ℝ) ^ 10 := by
    have hk_r : (5_000_000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_lo
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) hk_r 10)
  have hsum_final :
      (1 / 10 : ℝ) + (1 / 2 : ℝ) ^ 40 + (2 * (1 / (k : ℝ) ^ 10) + 440 / 3861) ≤ 3 / 10 := by
    have hp40 : (1 / 2 : ℝ) ^ 40 ≤ 1 / 1000 := by norm_num
    have h5m : (2 : ℝ) * (1 / (5_000_000 : ℝ) ^ 10) ≤ 1 / 1000 := by norm_num
    linarith
  linarith

/-- **`Corollary 12` (`Dark & Konrad '20`, `Ω(n^{2 - 2ε})` Dynamic Vertex Cover Space Lower Bound):**
For every `ε ∈ (0, 1)` and sufficiently large `n` (`80 ≤ n^{1 - ε}`, `5_000_000 ≤ n * 39 / 40`,
`200 * n^ε ≤ n * 39 / 40`), any `n^ε`-approximation randomized dynamic streaming algorithm for
Minimum Vertex Cover on `2 * n`-vertex, `O(n^2)`-length **simple-graph** streams with error at
most `1 / 400` requires space `S = Ω(n^{2 - 2ε})`, specifically
`3 * n ^ (2 - 2 * ε) ≤ 297_011_200 * S`. -/
theorem dk20_corollary12_dynamic_vc_lb {n S : Nat} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hn_lo : (80 : ℝ) ≤ (n : ℝ) ^ (1 - ε))
    (hn_big : (5_000_000 : ℝ) ≤ (n : ℝ) * (39 / 40))
    (hn_C : (200 : ℝ) * (n : ℝ) ^ ε ≤ (n : ℝ) * (39 / 40))
    (B_alg : RandDynStreamAlgo (BipVert n) (Finset (BipVert n)) S)
    (hApprox : IsVCDynApproxAlgo B_alg ((n : ℝ) ^ ε) 1 400 (2 * (n * n))) :
    (3 : ℝ) * (n : ℝ) ^ (2 - 2 * ε) ≤ 297_011_200 * (S : ℝ) := by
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
    have hfl : (d : ℝ) ≤ (n : ℝ) ^ (1 - ε) / 40 := Nat.floor_le (by positivity)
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
  have hnk_C : 40 * C * ((n - k : Nat) : ℝ) ≤ (n : ℝ) := by rw [hnk_eq]; exact hd_le_40
  obtain ⟨π, hmsg, hsolve⟩ := dk20_theorem11_vc_to_bInd B_alg hC hk_lo hk_hi hk_C hnk_C hApprox
  have hlb_nat := dk20_theorem4_bInd_prob_lb_three_tenths hk_hi π hsolve
  rw [hmsg, hnk_eq] at hlb_nat
  have hS_pos : 1 ≤ S := by
    have h12 : 12 ≤ 3 * d ^ 2 := by
      have : 4 ≤ d * d := Nat.mul_le_mul hd_ge2 hd_ge2
      nlinarith [sq d]
    omega
  have h46408 : 3 * d ^ 2 ≤ 46408 * S := by omega
  have hd_lb : (n : ℝ) ^ (1 - ε) / 80 ≤ (d : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ (1 - ε) / 40)
    have h1 : (n : ℝ) ^ (1 - ε) / 80 ≤ (n : ℝ) ^ (1 - ε) / 40 - 1 := by linarith
    have h2 : (n : ℝ) ^ (1 - ε) / 40 - 1 < (d : ℝ) := by dsimp [d]; linarith
    linarith
  have hd_sq_lb : ((n : ℝ) ^ (1 - ε)) ^ 2 / 6400 ≤ (d : ℝ) ^ 2 := by
    have hpow := pow_le_pow_left₀ (by positivity) hd_lb 2
    linarith [show ((n : ℝ) ^ (1 - ε) / 80) ^ 2 = ((n : ℝ) ^ (1 - ε)) ^ 2 / 6400 by ring]
  have h46408_r : 3 * (d : ℝ) ^ 2 ≤ 46408 * (S : ℝ) := by exact_mod_cast h46408
  have hmain : 3 * (((n : ℝ) ^ (1 - ε)) ^ 2 / 6400) ≤ 46408 * (S : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hd_sq_lb (by norm_num)) h46408_r
  have hpow_2e : ((n : ℝ) ^ (1 - ε)) ^ 2 = (n : ℝ) ^ (2 - 2 * ε) := by
    rw [sq, ← Real.rpow_add hn_pos]
    congr 1; ring
  rw [hpow_2e] at hmain
  linarith

end Lemma10AndTheorem11

/-! ## Section 3: `[DK20-E6]` `Theorem 13` Deterministic `O(n^{2 - 2ε} log n)` Vertex Cover Algorithm -/

section Theorem13AndE6

/-- Canonical `(i, j)` ordered block-pair type (`i ≤ j`) over `m` contracted blocks, encoding all
`m(m + 1) / 2` pairs including intra-block self-loops `(V_i, V_i)` (`[DK20-E6]`). -/
abbrev ContractedPairIdx (m : Nat) : Type :=
  { p : Fin m × Fin m // p.1.1 ≤ p.2.1 }

/-- Canonical ordered block pair associated with vertices `u, v : Fin n` under block size `B`. -/
def canonBlockPair {n : Nat} (m B : Nat) (hdiv : ∀ v : Fin n, v.1 / B < m)
    (u v : Fin n) : ContractedPairIdx m :=
  let bi : Fin m := ⟨u.1 / B, hdiv u⟩
  let bj : Fin m := ⟨v.1 / B, hdiv v⟩
  if h : bi.1 ≤ bj.1 then ⟨(bi, bj), h⟩ else ⟨(bj, bi), Nat.le_of_not_ge h⟩

/-- **`[DK20-E6]` Exact Counter Cardinality (`m * (m + 1) / 2`):**
There are exact `m * (m + 1) / 2` ordered pairs `(i, j)` (`0 ≤ i ≤ j < m`), accounting for both
off-diagonal pairs `i < j` and intra-block self-loop pairs `(i, i)`. -/
theorem contractedPairIdx_card (m : Nat) :
    Fintype.card (ContractedPairIdx m) = m * (m + 1) / 2 := by
  let S := (Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1.1 ≤ p.2.1
  have hcard_eq : Fintype.card (ContractedPairIdx m) = S.card := by
    rw [Fintype.card_subtype]
  rw [hcard_eq]
  let Slt := (Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1.1 < p.2.1
  let Sgt := (Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.2.1 < p.1.1
  let Seq := (Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1.1 = p.2.1
  have hS_split : S.card = Slt.card + Seq.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p
      simp only [S, Slt, Seq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · rw [Finset.disjoint_left]; intro p h1 h2
      rw [Finset.mem_filter] at h1 h2; omega
  have hsymm : Sgt.card = Slt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, rfl⟩
  have huniv : Slt.card + Seq.card + Sgt.card = m * m := by
    have hdisj1 : Disjoint Slt Seq := by
      rw [Finset.disjoint_left]; intro p h1 h2
      rw [Finset.mem_filter] at h1 h2; omega
    have hdisj2 : Disjoint (Slt ∪ Seq) Sgt := by
      rw [Finset.disjoint_left]; intro p h1 h2
      rw [Finset.mem_union] at h1
      rw [Finset.mem_filter] at h2
      rcases h1 with h1 | h1 <;> rw [Finset.mem_filter] at h1 <;> omega
    have hun : (Slt ∪ Seq) ∪ Sgt = Finset.univ := by
      ext p
      simp only [Slt, Seq, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (by omega)
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, hun,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hSeq_card : Seq.card = m := by
    have hbij : Seq.card = (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun (p : Fin m × Fin m) _ => p.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ h1 p₂ h2 heq
        rw [Finset.mem_filter] at h1 h2
        exact Prod.ext heq (Fin.ext (by
          have h' := congrArg Fin.val heq
          omega))
      · intro i _
        exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    simpa [Finset.card_univ, Fintype.card_fin] using hbij
  have hmm : m * m + m = m * (m + 1) := by ring
  omega

/-- Two-block off-diagonal-only algorithm on `Fin 4` (`V₀ = {0, 1}, V₁ = {2, 3}`) illustrating
`[DK20-E6]`: counting only cross-block edges `(i ≠ j)` leaves intra-block `{0, 1}` uncounted. -/
def vc4OffDiagOnly (σ : DynGraphStream (Fin 4)) : Finset (Fin 4) :=
  let crossCount : Int := σ.foldl (fun c u =>
    if ∃ a b : Fin 4, u.edge = s(a, b) ∧ a.1 / 2 ≠ b.1 / 2 then
      (if u.isInsert then c + 1 else c - 1) else c) 0
  if crossCount = 0 then ∅ else {0, 1, 2, 3}

/-- Repaired two-block algorithm on `Fin 4` maintaining all `m(m + 1) / 2 = 3` counters
`(V₀, V₀)`, `(V₀, V₁)`, and `(V₁, V₁)`. -/
def vc4WithSelfLoops (σ : DynGraphStream (Fin 4)) : Finset (Fin 4) :=
  let c00 : Int := σ.foldl (fun c u =>
    if ∃ a b : Fin 4, u.edge = s(a, b) ∧ a.1 / 2 = 0 ∧ b.1 / 2 = 0 then
      (if u.isInsert then c + 1 else c - 1) else c) 0
  let c11 : Int := σ.foldl (fun c u =>
    if ∃ a b : Fin 4, u.edge = s(a, b) ∧ a.1 / 2 = 1 ∧ b.1 / 2 = 1 then
      (if u.isInsert then c + 1 else c - 1) else c) 0
  let c01 : Int := σ.foldl (fun c u =>
    if ∃ a b : Fin 4, u.edge = s(a, b) ∧ a.1 / 2 ≠ b.1 / 2 then
      (if u.isInsert then c + 1 else c - 1) else c) 0
  let b0 := if c00 ≠ 0 ∨ c01 ≠ 0 then ({0, 1} : Finset (Fin 4)) else ∅
  let b1 := if c11 ≠ 0 then ({2, 3} : Finset (Fin 4)) else ∅
  b0 ∪ b1

/-- **`[DK20-E6]` Concrete `4`-Vertex Intra-Block Self-Loop Counterexample:**
On `n = 4, m = 2, B = 2` (`V₀ = {0, 1}, V₁ = {2, 3}`) with valid single-edge stream
`σ = [{edge := s(0, 1), isInsert := true}]`, the off-diagonal-only algorithm omitting `(V₀, V₀)`
returns the invalid empty cover `∅`, whereas maintaining all `3` counters including `(V₀, V₀)`
returns valid cover `{0, 1}` of size `2 ≤ 2 * τ(G)`. -/
theorem dk20_e6_four_vertex_intra_block_counterexample :
    let σ : DynGraphStream (Fin 4) := [{ edge := s((0 : Fin 4), 1), isInsert := true }]
    IsValidSimpleGraphStream σ ∧
    vc4OffDiagOnly σ = ∅ ∧
    ¬(∀ e ∈ (Finset.univ.filter fun e : Sym2 (Fin 4) => streamGraphFrom (fun _ => false) σ e),
        ∃ v ∈ e, v ∈ vc4OffDiagOnly σ) ∧
    (∀ e ∈ (Finset.univ.filter fun e : Sym2 (Fin 4) => streamGraphFrom (fun _ => false) σ e),
        ∃ v ∈ e, v ∈ vc4WithSelfLoops σ) ∧
    (vc4WithSelfLoops σ).card = 2 := by
  refine ⟨by simp [IsValidSimpleGraphStream, validSimpleFrom], by decide, by decide, by decide,
    by decide⟩

private theorem canonBlockPair_symm {n m : Nat} (B : Nat) (hdiv : ∀ v : Fin n, v.1 / B < m)
    (u v : Fin n) :
    canonBlockPair m B hdiv u v = canonBlockPair m B hdiv v u := by
  unfold canonBlockPair
  dsimp only
  by_cases h1 : u.1 / B ≤ v.1 / B <;> by_cases h2 : v.1 / B ≤ u.1 / B
  · have heq : (⟨u.1 / B, hdiv u⟩ : Fin m) = ⟨v.1 / B, hdiv v⟩ := Fin.ext (le_antisymm h1 h2)
    have hfin : (⟨(⟨u.1 / B, hdiv u⟩, ⟨v.1 / B, hdiv v⟩), h1⟩ : ContractedPairIdx m) =
        ⟨(⟨v.1 / B, hdiv v⟩, ⟨u.1 / B, hdiv u⟩), h2⟩ := Subtype.ext (Prod.ext heq heq.symm)
    simpa [h1, h2] using hfin
  · simp [h1, h2]
  · simp [h1, h2]
  · omega

private def edgeBlockPair {n m : Nat} (B : Nat) (hdiv : ∀ v : Fin n, v.1 / B < m)
    (e : Sym2 (Fin n)) : ContractedPairIdx m :=
  Sym2.lift ⟨canonBlockPair m B hdiv, canonBlockPair_symm B hdiv⟩ e

private theorem edgeBlockPair_mk {n m : Nat} (B : Nat) (hdiv : ∀ v : Fin n, v.1 / B < m)
    (u v : Fin n) :
    edgeBlockPair B hdiv s(u, v) = canonBlockPair m B hdiv u v := rfl

private noncomputable def vcCounterUpdate {n m : Nat} (B : Nat) (hdiv : ∀ v : Fin n, v.1 / B < m)
    (e : Sym2 (Fin n)) (isIns : Bool) (c : Fin (Fintype.card (ContractedPairIdx m)) → Nat) :
    Fin (Fintype.card (ContractedPairIdx m)) → Nat :=
  let idx := Fintype.equivFin (ContractedPairIdx m) (edgeBlockPair B hdiv e)
  fun j => if j = idx then (if isIns then c j + 1 else c j - 1) else c j

private theorem vcCounterUpdate_exact {n m : Nat} (B : Nat) (hdiv : ∀ v : Fin n, v.1 / B < m)
    (cur : Sym2 (Fin n) → Bool)
    (c : Fin (Fintype.card (ContractedPairIdx m)) → Nat)
    (hc_eq : ∀ p : ContractedPairIdx m,
      c (Fintype.equivFin (ContractedPairIdx m) p) =
        ((Finset.univ : Finset (Sym2 (Fin n))).filter fun e =>
          cur e = true ∧ edgeBlockPair B hdiv e = p).card)
    (upd : GraphUpdate (Fin n))
    (hvalid : if upd.isInsert then cur upd.edge = false else cur upd.edge = true) :
    ∀ p : ContractedPairIdx m,
      vcCounterUpdate B hdiv upd.edge upd.isInsert c
          (Fintype.equivFin (ContractedPairIdx m) p) =
        ((Finset.univ : Finset (Sym2 (Fin n))).filter fun e =>
          (if e = upd.edge then upd.isInsert else cur e) = true ∧
          edgeBlockPair B hdiv e = p).card := by
  classical
  intro p
  let p₀ : ContractedPairIdx m := edgeBlockPair B hdiv upd.edge
  have hcnt_step : vcCounterUpdate B hdiv upd.edge upd.isInsert c
      (Fintype.equivFin (ContractedPairIdx m) p) =
      if p = p₀ then
        (if upd.isInsert then c (Fintype.equivFin (ContractedPairIdx m) p) + 1
          else c (Fintype.equivFin (ContractedPairIdx m) p) - 1)
      else c (Fintype.equivFin (ContractedPairIdx m) p) := by
    unfold vcCounterUpdate
    have hinj : (Fintype.equivFin (ContractedPairIdx m) p =
        Fintype.equivFin (ContractedPairIdx m) p₀) ↔ (p = p₀) :=
      (Fintype.equivFin (ContractedPairIdx m)).injective.eq_iff
    by_cases hpp : p = p₀
    · simp only [p₀, hpp, ↓reduceIte]
    · simp only [p₀, hinj, hpp, ↓reduceIte]
  rw [hcnt_step, hc_eq p]
  have hp_upd : (edgeBlockPair B hdiv upd.edge = p) ↔ (p = p₀) := eq_comm
  by_cases hins : upd.isInsert = true
  · simp only [hins, ↓reduceIte] at hvalid ⊢
    by_cases hpp : p = p₀
    · subst hpp
      simp only [↓reduceIte]
      have hmem : upd.edge ∉ Finset.univ.filter
          (fun e => cur e = true ∧ edgeBlockPair B hdiv e = p₀) := by
        rw [Finset.mem_filter]; intro h; simp [hvalid] at h
      have hset : Finset.univ.filter (fun e =>
          (if e = upd.edge then true else cur e) = true ∧ edgeBlockPair B hdiv e = p₀) =
          insert upd.edge (Finset.univ.filter (fun e =>
            cur e = true ∧ edgeBlockPair B hdiv e = p₀)) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
        by_cases hee : e = upd.edge
        · subst hee; simp [hp_upd.mpr rfl, hvalid]
        · simp [hee]
      rw [hset, Finset.card_insert_of_notMem hmem]
    · simp only [hpp, ↓reduceIte]
      congr 1; ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hee : e = upd.edge
      · subst hee
        have hnp : ¬(edgeBlockPair B hdiv upd.edge = p) := fun hp => hpp (hp_upd.mp hp)
        simp [hnp]
      · simp [hee]
  · have hdel : upd.isInsert = false := Bool.eq_false_iff.mpr hins
    simp only [hdel, Bool.false_eq_true, ↓reduceIte] at hvalid ⊢
    by_cases hpp : p = p₀
    · subst hpp
      simp only [↓reduceIte]
      have hmem : upd.edge ∈ Finset.univ.filter
          (fun e => cur e = true ∧ edgeBlockPair B hdiv e = p₀) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid, hp_upd.mpr rfl⟩
      have hset : Finset.univ.filter (fun e =>
          (if e = upd.edge then false else cur e) = true ∧ edgeBlockPair B hdiv e = p₀) =
          (Finset.univ.filter (fun e => cur e = true ∧ edgeBlockPair B hdiv e = p₀)).erase
            upd.edge := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
        by_cases hee : e = upd.edge
        · subst hee; simp
        · simp [hee]
      rw [hset, Finset.card_erase_of_mem hmem]
    · simp only [hpp, ↓reduceIte]
      congr 1; ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hee : e = upd.edge
      · subst hee
        have hnp : ¬(edgeBlockPair B hdiv upd.edge = p) := fun hp => hpp (hp_upd.mp hp)
        simp [hnp]
      · simp [hee]

private theorem finset_sym2_card_le_n_sq {n : Nat} (F : Finset (Sym2 (Fin n))) :
    F.card ≤ n * n := by
  have hsub : F ⊆ (Finset.univ : Finset (Fin n × Fin n)).image (fun p => s(p.1, p.2)) := by
    intro e _
    induction e using Sym2.ind with
    | _ u v => exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩
  have hle := Finset.card_le_card hsub
  refine le_trans hle (le_trans Finset.card_image_le ?_)
  simp [Finset.card_univ]

private theorem vcDivBlock_card_le {n B : Nat} (hB : 0 < B) (b : Nat) :
    ((Finset.univ : Finset (Fin n)).filter fun v => v.1 / B = b).card ≤ B := by
  have hbij : ((Finset.univ : Finset (Fin n)).filter fun v => v.1 / B = b).card ≤
      (Finset.univ : Finset (Fin B)).card := by
    refine Finset.card_le_card_of_injOn (fun v => ⟨v.1 % B, Nat.mod_lt _ hB⟩)
      (fun _ _ => Finset.mem_univ _) (fun v₁ hv₁ v₂ hv₂ h => ?_)
    rw [Finset.coe_filter] at hv₁ hv₂
    have hm : v₁.1 % B = v₂.1 % B := congrArg Fin.val h
    have hdiv_eq : v₁.1 / B = v₂.1 / B := hv₁.2.trans hv₂.2.symm
    exact Fin.ext (by
      have h1 := Nat.div_add_mod v₁.1 B
      have h2 := Nat.div_add_mod v₂.1 B
      rw [← h1, ← h2, hdiv_eq, hm])
  simpa using hbij

/-- **`Theorem 13` (`Dark & Konrad '20`, Deterministic `O(n^{2 - 2ε} log n)` Vertex Cover Algorithm):**
For every `n ≥ 1` and `ε ∈ (0, 1)`, letting `B = max 1 ⌊n^ε⌋` and `m = (n + B - 1) / B` and
maintaining **all** `m(m + 1) / 2` exact signed edge counters for `0 ≤ i ≤ j < m` (explicitly
including intra-block self-loops `(V_i, V_i)`, `[DK20-E6]`), there is a deterministic
`OnePassStreamAlgo (GraphUpdate (Fin n)) (Finset (Fin n)) S` with
`S ≤ 6 * n ^ (2 - 2 * ε) * Nat.clog 2 (n * n + 1)` that outputs on every valid simple-graph
stream a valid vertex cover `I` satisfying `|I| ≤ n^ε * minVertexCoverSize (streamFinalGraph σ)`. -/
theorem dk20_theorem13_det_vc_upper_bound {n : Nat} (hn : 1 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (S : Nat) (algo : OnePassStreamAlgo (GraphUpdate (Fin n)) (Finset (Fin n)) S),
      (S : ℝ) ≤ 6 * (n : ℝ) ^ (2 - 2 * ε) * (Nat.clog 2 (n * n + 1) : ℝ) ∧
      ∀ (σ : DynGraphStream (Fin n)) (hval : IsValidSimpleGraphStream σ),
        let G := streamFinalGraph σ hval
        let I := algo.eval σ
        IsGraphVertexCover G I ∧ (I.card : ℝ) ≤ (n : ℝ) ^ ε * (minVertexCoverSize G : ℝ) := by
  classical
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let B : Nat := max 1 (Nat.floor ((n : ℝ) ^ ε))
  have hB_pos : 0 < B := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  let m : Nat := (n + B - 1) / B
  have hm_pos : 0 < m := by
    dsimp [m]
    exact Nat.div_pos (by omega) hB_pos
  have hdiv : ∀ v : Fin n, v.1 / B < m := by
    intro v
    dsimp [m]
    rw [Nat.div_lt_iff_lt_mul hB_pos, mul_comm ((n + B - 1) / B) B]
    have hv := v.isLt
    have hlt_rem : n + B - 1 < B * ((n + B - 1) / B) + B := by
      have := Nat.div_add_mod (n + B - 1) B
      have hmod := Nat.mod_lt (n + B - 1) hB_pos
      omega
    omega
  let idxCount : Nat := Fintype.card (ContractedPairIdx m)
  let c : Nat := Nat.clog 2 (n * n + 1)
  let S : Nat := idxCount * c
  have h2c : n * n + 1 ≤ 2 ^ c := Nat.le_pow_clog (by decide) (n * n + 1)
  let pack := packFinTwoPowEquiv idxCount c
  let encodeCounters : (Fin idxCount → Nat) → Fin (2 ^ S) := fun cnt =>
    pack fun i => ⟨min (cnt i) (n * n), lt_of_le_of_lt (min_le_right _ _) h2c⟩
  let decodeCounters : Fin (2 ^ S) → (Fin idxCount → Nat) := fun s i =>
    ((pack.symm s) i).1
  let isCovContracted : (Fin idxCount → Nat) → Finset (Fin m) → Prop := fun cnt I' =>
    ∀ p : ContractedPairIdx m, cnt (Fintype.equivFin (ContractedPairIdx m) p) ≠ 0 →
      p.1.1 ∈ I' ∨ p.1.2 ∈ I'
  let decodeCover : Fin (2 ^ S) → Finset (Fin n) := fun s =>
    let cnt := decodeCounters s
    let fam := (Finset.univ : Finset (Fin m)).powerset.filter (isCovContracted cnt)
    have hne : fam.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), fun p _ => Or.inl (Finset.mem_univ _)⟩⟩
    let I' := (Finset.exists_mem_eq_inf' hne Finset.card).choose
    Finset.univ.filter fun v : Fin n => (⟨v.1 / B, hdiv v⟩ : Fin m) ∈ I'
  let algo : OnePassStreamAlgo (GraphUpdate (Fin n)) (Finset (Fin n)) S :=
    { init := encodeCounters (fun _ => 0)
      step := fun s u => encodeCounters (vcCounterUpdate B hdiv u.edge u.isInsert (decodeCounters s))
      decode := decodeCover }
  refine ⟨S, algo, ?_, fun σ hval => ?_⟩
  · -- Space bound: `S ≤ 6 * n^(2 - 2ε) * c`:
    have hidx_eq : idxCount = m * (m + 1) / 2 := contractedPairIdx_card m
    have hB_lb : (n : ℝ) ^ ε / 2 ≤ (B : ℝ) := by
      by_cases hlt2 : (n : ℝ) ^ ε < 2
      · have h1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
        linarith
      · have hge2 : 2 ≤ (n : ℝ) ^ ε := le_of_not_gt hlt2
        have hfl := Nat.lt_floor_add_one ((n : ℝ) ^ ε)
        have hfl_le : (Nat.floor ((n : ℝ) ^ ε) : ℝ) ≤ (B : ℝ) := by
          exact_mod_cast le_max_right 1 (Nat.floor ((n : ℝ) ^ ε))
        linarith
    have hm_ub_div : (m : ℝ) ≤ (n : ℝ) / (B : ℝ) + 1 := by
      have hm_le_nat : m ≤ n / B + 1 := by
        dsimp [m]
        have hdm := Nat.div_add_mod n B
        have hmod := Nat.mod_lt n hB_pos
        rw [Nat.div_le_iff_le_mul_add_pred hB_pos]
        have hmul : B * (n / B + 1) = B * (n / B) + B := by ring
        omega
      have hdiv_r : ((n / B : Nat) : ℝ) ≤ (n : ℝ) / (B : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hB_pos)]
        exact_mod_cast Nat.div_mul_le_self n B
      have hm_r : (m : ℝ) ≤ ((n / B : Nat) : ℝ) + 1 := by exact_mod_cast hm_le_nat
      linarith
    have hm_ub : (m : ℝ) ≤ 3 * (n : ℝ) ^ (1 - ε) := by
      have hdiv_n : (n : ℝ) / (B : ℝ) ≤ 2 * (n : ℝ) ^ (1 - ε) := by
        calc
          (n : ℝ) / (B : ℝ) ≤ (n : ℝ) / ((n : ℝ) ^ ε / 2) :=
            div_le_div_of_nonneg_left hn_pos_r.le (by positivity) hB_lb
          _ = 2 * ((n : ℝ) / (n : ℝ) ^ ε) := by ring
          _ = 2 * (n : ℝ) ^ (1 - ε) := by
                rw [Real.rpow_sub hn_pos_r, Real.rpow_one]
      have h1e : (1 : ℝ) ≤ (n : ℝ) ^ (1 - ε) := Real.one_le_rpow hn_ge1_r (by linarith)
      linarith
    have hm1_ub : (m : ℝ) + 1 ≤ 4 * (n : ℝ) ^ (1 - ε) := by
      have h1e : (1 : ℝ) ≤ (n : ℝ) ^ (1 - ε) := Real.one_le_rpow hn_ge1_r (by linarith)
      linarith
    have htri_ub : (idxCount : ℝ) ≤ 6 * (n : ℝ) ^ (2 - 2 * ε) := by
      have hmul : (idxCount : ℝ) ≤ (m : ℝ) * ((m : ℝ) + 1) / 2 := by
        rw [hidx_eq]
        have hnat : ((m * (m + 1) / 2 : Nat) : ℝ) ≤ (m * (m + 1) : Nat) / 2 := by
          rw [le_div_iff₀ (by norm_num)]
          exact_mod_cast Nat.div_mul_le_self (m * (m + 1)) 2
        push_cast at hnat
        exact hnat
      have hpow : (n : ℝ) ^ (1 - ε) * (n : ℝ) ^ (1 - ε) = (n : ℝ) ^ (2 - 2 * ε) := by
        rw [← Real.rpow_add hn_pos_r]
        congr 1; ring
      calc
        (idxCount : ℝ) ≤ (m : ℝ) * ((m : ℝ) + 1) / 2 := hmul
        _ ≤ (3 * (n : ℝ) ^ (1 - ε)) * (4 * (n : ℝ) ^ (1 - ε)) / 2 := by
              refine div_le_div_of_nonneg_right (mul_le_mul hm_ub hm1_ub (by positivity) (by positivity))
                (by norm_num)
        _ = 6 * ((n : ℝ) ^ (1 - ε) * (n : ℝ) ^ (1 - ε)) := by ring
        _ = 6 * (n : ℝ) ^ (2 - 2 * ε) := by rw [hpow]
    have hS_eq : (S : ℝ) = (idxCount : ℝ) * (c : ℝ) := by dsimp [S]; push_cast; rfl
    rw [hS_eq]
    exact mul_le_mul_of_nonneg_right htri_ub (Nat.cast_nonneg c)
  · -- Correctness & `n^ε`-approximation factor via induction over valid simple-graph prefixes:
    let cntPred : (Sym2 (Fin n) → Bool) → (Fin idxCount → Nat) → Prop := fun cur cnt =>
      (∀ i, cnt i ≤ n * n) ∧
      ∀ p : ContractedPairIdx m,
        cnt (Fintype.equivFin (ContractedPairIdx m) p) =
          ((Finset.univ : Finset (Sym2 (Fin n))).filter fun e =>
            cur e = true ∧ edgeBlockPair B hdiv e = p).card
    have hdecode_encode : ∀ cnt, (∀ i, cnt i ≤ n * n) → decodeCounters (encodeCounters cnt) = cnt := by
      intro cnt hle
      funext i
      dsimp only [decodeCounters, encodeCounters]
      rw [Equiv.symm_apply_apply]
      exact min_eq_left (hle i)
    have hind : ∀ (τ : DynGraphStream (Fin n)) (cur : Sym2 (Fin n) → Bool)
        (hvalτ : validSimpleFrom cur τ) (s : Fin (2 ^ S)),
        cntPred cur (decodeCounters s) →
        cntPred (streamGraphFrom cur τ) (decodeCounters (algo.runFrom s τ)) := by
      intro τ
      induction τ with
      | nil => intro cur _ s hs; exact hs
      | cons u rest ih =>
          intro cur hvalτ s hs
          dsimp only [OnePassStreamAlgo.runFrom, List.foldl_cons, streamGraphFrom]
          rcases hvalτ with ⟨_, hvu, hrest⟩
          let cur' := fun e => if e = u.edge then u.isInsert else cur e
          have hupd_eq := vcCounterUpdate_exact B hdiv cur (decodeCounters s) hs.2 u hvu
          have hupd_le : ∀ i, vcCounterUpdate B hdiv u.edge u.isInsert (decodeCounters s) i ≤ n * n := by
            intro i
            let p := (Fintype.equivFin (ContractedPairIdx m)).symm i
            have hi : i = Fintype.equivFin (ContractedPairIdx m) p := (Equiv.apply_symm_apply _ _).symm
            rw [hi, hupd_eq p]
            exact finset_sym2_card_le_n_sq _
          have hs' : cntPred cur' (decodeCounters (algo.step s u)) := by
            dsimp only [algo]
            rw [hdecode_encode _ hupd_le]
            exact ⟨fun i => hupd_le i, hupd_eq⟩
          exact ih cur' hrest (algo.step s u) hs'
    have hinit : cntPred (fun _ => false) (decodeCounters algo.init) := by
      have h0 : (∀ i : Fin idxCount, (0 : Nat) ≤ n * n) := fun _ => Nat.zero_le _
      dsimp only [algo]
      rw [hdecode_encode _ h0]
      exact ⟨h0, fun _ => by simp⟩
    have hfinal := hind σ (fun _ => false) hval algo.init hinit
    -- Extract final decoded cover `I` and contracted cover `I'`:
    let sFin := algo.runFrom algo.init σ
    let cntFin := decodeCounters sFin
    let fam := (Finset.univ : Finset (Fin m)).powerset.filter (isCovContracted cntFin)
    have hne : fam.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), fun p _ => Or.inl (Finset.mem_univ _)⟩⟩
    let I' := (Finset.exists_mem_eq_inf' hne Finset.card).choose
    have hI'_spec := (Finset.exists_mem_eq_inf' hne Finset.card).choose_spec
    have hI'_cov : isCovContracted cntFin I' := (Finset.mem_filter.mp hI'_spec.1).2
    have hI_eq : algo.eval σ =
        Finset.univ.filter fun v : Fin n => (⟨v.1 / B, hdiv v⟩ : Fin m) ∈ I' := rfl
    have hcov : IsGraphVertexCover (streamFinalGraph σ hval) (algo.eval σ) := by
      intro e he
      rw [hI_eq]
      dsimp [streamFinalGraph] at he
      rw [Finset.mem_filter] at he
      induction e using Sym2.ind with
      | _ u v =>
          let p := canonBlockPair m B hdiv u v
          have hcnt_pos : cntFin (Fintype.equivFin (ContractedPairIdx m) p) ≠ 0 := by
            dsimp only [cntFin, sFin]
            rw [hfinal.2 p]
            refine Finset.card_ne_zero.mpr ⟨s(u, v), Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, he.2, edgeBlockPair_mk B hdiv u v⟩⟩
          rcases hI'_cov p hcnt_pos with h1 | h2
          · dsimp [p, canonBlockPair] at h1
            split_ifs at h1 with hb
            · exact ⟨u, Sym2.mem_mk_left u v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
            · exact ⟨v, Sym2.mem_mk_right u v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
          · dsimp [p, canonBlockPair] at h2
            split_ifs at h2 with hb
            · exact ⟨v, Sym2.mem_mk_right u v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
            · exact ⟨u, Sym2.mem_mk_left u v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
    have hI_le_IB : (algo.eval σ).card ≤ I'.card * B := by
      rw [hI_eq]
      have hsub : (Finset.univ.filter fun v : Fin n => (⟨v.1 / B, hdiv v⟩ : Fin m) ∈ I') ⊆
          I'.biUnion fun b => (Finset.univ : Finset (Fin n)).filter fun v => v.1 / B = b.1 := by
        intro v hv
        rw [Finset.mem_filter] at hv
        exact Finset.mem_biUnion.mpr ⟨⟨v.1 / B, hdiv v⟩, hv.2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hsum := le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      have hblk : (∑ b ∈ I', ((Finset.univ : Finset (Fin n)).filter fun v => v.1 / B = b.1).card) ≤
          ∑ _b ∈ I', B := Finset.sum_le_sum fun b _ => vcDivBlock_card_le hB_pos b.1
      simpa using le_trans hsum hblk
    have hI'_le_opt : I'.card ≤ minVertexCoverSize (streamFinalGraph σ hval) := by
      obtain ⟨I_opt, hI_opt_cov, hI_opt_card⟩ := exists_minVertexCover (streamFinalGraph σ hval)
      let J' : Finset (Fin m) := I_opt.image fun v => ⟨v.1 / B, hdiv v⟩
      have hJ'_cov : isCovContracted cntFin J' := by
        intro p hp
        dsimp only [cntFin, sFin] at hp
        rw [hfinal.2 p] at hp
        rcases Finset.card_ne_zero.mp hp with ⟨e, he⟩
        rw [Finset.mem_filter] at he
        have heG : e ∈ (streamFinalGraph σ hval).edges := by
          dsimp [streamFinalGraph]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2.1⟩
        induction e using Sym2.ind with
        | _ x y =>
            have hpeq : canonBlockPair m B hdiv x y = p := by
              rw [← edgeBlockPair_mk B hdiv x y]
              exact he.2.2
            rcases hI_opt_cov s(x, y) heG with ⟨w, hw_mem, hw_opt⟩
            rw [Sym2.mem_iff] at hw_mem
            have hbw : (⟨w.1 / B, hdiv w⟩ : Fin m) ∈ J' := Finset.mem_image_of_mem _ hw_opt
            rcases hw_mem with rfl | rfl
            · rw [← hpeq]
              unfold canonBlockPair; dsimp only
              split_ifs
              · exact Or.inl hbw
              · exact Or.inr hbw
            · rw [← hpeq]
              unfold canonBlockPair; dsimp only
              split_ifs
              · exact Or.inr hbw
              · exact Or.inl hbw
      have hJ'_mem : J' ∈ fam := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hJ'_cov⟩
      have hle_inf : fam.inf' hne Finset.card ≤ J'.card := Finset.inf'_le Finset.card hJ'_mem
      have hI'_eq : fam.inf' hne Finset.card = I'.card := hI'_spec.2
      rw [hI'_eq] at hle_inf
      exact le_trans hle_inf (le_trans Finset.card_image_le (le_of_eq hI_opt_card))
    have hB_le_rpow : (B : ℝ) ≤ (n : ℝ) ^ ε := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn_ge1_r hε0.le
      have h2 : (Nat.floor ((n : ℝ) ^ ε) : ℝ) ≤ (n : ℝ) ^ ε := Nat.floor_le (by positivity)
      by_cases hfl : 1 ≤ Nat.floor ((n : ℝ) ^ ε)
      · have hB_eq : B = Nat.floor ((n : ℝ) ^ ε) := max_eq_right hfl
        rw [hB_eq]; exact h2
      · have hB_eq : B = 1 := max_eq_left (Nat.le_of_not_ge hfl)
        rw [hB_eq]; norm_num; exact h1
    have hcard_r : ((algo.eval σ).card : ℝ) ≤ (I'.card : ℝ) * (B : ℝ) := by exact_mod_cast hI_le_IB
    have hopt_r : (I'.card : ℝ) ≤ (minVertexCoverSize (streamFinalGraph σ hval) : ℝ) := by
      exact_mod_cast hI'_le_opt
    have hmul1 : (I'.card : ℝ) * (B : ℝ) ≤
        (minVertexCoverSize (streamFinalGraph σ hval) : ℝ) * (n : ℝ) ^ ε :=
      mul_le_mul hopt_r hB_le_rpow (Nat.cast_nonneg B) (Nat.cast_nonneg _)
    refine ⟨hcov, ?_⟩
    linarith [mul_comm (minVertexCoverSize (streamFinalGraph σ hval) : ℝ) ((n : ℝ) ^ ε)]

end Theorem13AndE6

end PNP.DarkKonrad20DynamicVertexCoverStreamingLB
