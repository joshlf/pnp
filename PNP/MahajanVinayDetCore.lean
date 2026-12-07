/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PlanarMatchingsAndABPDualityCore

/-!
# Mahajan–Vinay (`'97`) Parity-Free Clow-Sequence ABP for `DET ∈ VBP`

This module establishes the two remaining classical algebraic-branching-program and planar-matching
dualities required for our circuit-treewidth atlas over arbitrary commutative rings `[CommRing R]`:

1. **`mvDetABP` Parity-Free Clow-Sequence ABP & Involution Cancellation:**
   - Formalizes the parity-free layered clow-sequence Algebraic Branching Program `mvDetABP R n`
     (*Chicago J. Theor. Comput. Sci.* 1997, Art. 5; `AJMV '98`, *Theor. Comput. Sci.*,
     `doi:10.1016/S0304-3975(97)00227-2`), where extending a clow
     from `(L, h, w)` to `(L + 1, h, v)` (`v > h`) carries edge weight `-X_{w, v}` and closing a
     clow at `(L, h, w)` while opening a new head `h' > h` carries `+X_{w, h}`.
   - Proves the exact layer-by-layer DP invariant `evalABPVerts_mvDet_layer`, the canonical
     right-to-left clow-splitting / cycle-splicing involution `toggleClows` on strictly head-sorted
     clow sequences (`toggleClows_isClowSeq_spec`), and `eval_mvDet_eq_goodClowSum` cancelling all
     non-permutation clow terms. `PNP.PlanarBipartiteMatchingsCore` completes the permutation
     bijection to derive `det_abp_eq_det` (`DET ∈ VBP`) and `SPM(planar) = VBP`.

We credit `https://github.com/cslib-community/cslib-frontier`,
`https://github.com/kolinhuang0427/open-math-results` (`Balaji2014SkewCircuits.lean`, `@859c009a`),
`open-goat` (`GrenetMinor.lean`), and `PierreSenellart/descriptive-complexity` (`Permanent/Minor.lean`)
as related prior art.
-/

namespace PNP.MahajanVinayDetCore

open scoped BigOperators
open Matrix
open PNP.IdealProofSystem
open PNP.AlgebraicNaturalProofsCore
open PNP.MultilinearCircuitVsFormulaAtlas
open PNP.WeaklySkewAndABPEquivCore

/-! ## Section 1: Mahajan–Vinay (`'97`) Parity-Free Clow-Sequence ABP for `DET ∈ VBP` -/

/-- Invertible additive negation on `ABPLabel R n` (since `[CommRing R]` has `-1` and `-c`). -/
def negABPLabel {R : Type} [CommRing R] {n : Nat} : ABPLabel R n → ABPLabel R n
  | .const c => .const (-c)
  | .var i => .scaleVar (-1) i
  | .scaleVar c i => .scaleVar (-c) i

/-- Negating an `ABPLabel` negates its ring evaluation identically. -/
@[simp] theorem eval_negABPLabel {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (φ : R →+* S) (x : Fin n → S) (lbl : ABPLabel R n) :
    (negABPLabel lbl).eval φ x = - lbl.eval φ x := by
  cases lbl with
  | const c => simp [negABPLabel, ABPLabel.eval]
  | var i => simp [negABPLabel, ABPLabel.eval]
  | scaleVar c i => simp [negABPLabel, ABPLabel.eval]

/-- Local step lemma for `evalABPVerts` at a well-formed ABP vertex `k < m`. -/
theorem evalABPVerts_getD_step_of_wf {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (edges : List (ABPEdge F n)) (hwf : ∀ e ∈ edges, e.u < e.v)
    (φ : F →+* R) (x : Fin n → R) {k m : Nat} (hkm : k < m) :
    (evalABPVerts src edges φ x m).getD k 0 =
      (if k = src then 1 else 0) +
        ((edges.filter fun e => e.v == k).map fun e =>
          (evalABPVerts src edges φ x m).getD e.u 0 * e.label.eval φ x).sum := by
  have hlen : ∀ t : Nat, (evalABPVerts src edges φ x t).length = t := by
    intro t; induction t with
    | zero => rfl
    | succ t ih => simp [evalABPVerts, ih]
  have hlt_eq : ∀ {a b : Nat}, a < b →
      (evalABPVerts src edges φ x b).getD a 0 = (evalABPVerts src edges φ x (a + 1)).getD a 0 := by
    intro a b hab
    induction b with
    | zero => exact absurd hab (Nat.not_lt_zero _)
    | succ b ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | rfl
        · dsimp only [evalABPVerts]
          have h1 : a < (evalABPVerts src edges φ x b).length := by rw [hlen]; exact hlt
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h1]
          exact ih hlt
        · rfl
  have hstep : ∀ (a : Nat),
      (evalABPVerts src edges φ x (a + 1)).getD a 0 =
        (if a = src then 1 else 0) +
          ((edges.filter fun e => e.v == a).map fun e =>
            (evalABPVerts src edges φ x a).getD e.u 0 * e.label.eval φ x).sum := by
    intro a
    dsimp only [evalABPVerts]
    have h1 : (evalABPVerts src edges φ x a).length = a := hlen a
    have hge : a ≥ (evalABPVerts src edges φ x a).length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
      h1, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, stepABPVal]
  rw [hlt_eq hkm, hstep k]
  congr 1; congr 1
  refine List.map_congr_left fun e he => ?_
  simp only [List.mem_filter, beq_iff_eq] at he
  have hlt : e.u < k := he.2 ▸ hwf e he.1
  rw [hlt_eq (Nat.lt_trans hlt hkm), hlt_eq hlt]

/-- Vertex index `(L, h, w) ↦ L * n * n + h * n + w` in Mahajan–Vinay's `mvDetABP R n`. -/
def mvVertIdx (n L h w : Nat) : Nat :=
  L * n * n + h * n + w

/-- Injectivity and range bound for `mvVertIdx n`. -/
theorem mvVertIdx_lt {n L h w : Nat} (hL : L < n) (hh : h < n) (hw : w < n) :
    mvVertIdx n L h w < n * n * n := by
  unfold mvVertIdx
  have h1 : h * n + w < n * n := by
    calc h * n + w < h * n + n := Nat.add_lt_add_left hw _
      _ = (h + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n hh
  have h2 : L * n * n = L * (n * n) := by ring
  rw [h2]
  calc L * (n * n) + h * n + w = L * (n * n) + (h * n + w) := by ring
    _ < L * (n * n) + n * n := Nat.add_lt_add_left h1 _
    _ = (L + 1) * (n * n) := by ring
    _ ≤ n * (n * n) := Nat.mul_le_mul_right (n * n) hL
    _ = n * n * n := by ring

/-- Recover `(L, h, w)` from `mvVertIdx n L h w` when `h < n` and `w < n`. -/
theorem mvVertIdx_inj {n L₁ h₁ w₁ L₂ h₂ w₂ : Nat}
    (hh₁ : h₁ < n) (hw₁ : w₁ < n) (hh₂ : h₂ < n) (hw₂ : w₂ < n)
    (heq : mvVertIdx n L₁ h₁ w₁ = mvVertIdx n L₂ h₂ w₂) :
    L₁ = L₂ ∧ h₁ = h₂ ∧ w₁ = w₂ := by
  unfold mvVertIdx at heq
  have hbound₁ : h₁ * n + w₁ < n * n := by nlinarith
  have hbound₂ : h₂ * n + w₂ < n * n := by nlinarith
  have hL : L₁ = L₂ := by
    have hq₁ : (L₁ * (n * n) + (h₁ * n + w₁)) / (n * n) = L₁ := by
      rw [Nat.mul_comm L₁ (n * n), Nat.mul_add_div (by nlinarith : 0 < n * n),
        Nat.div_eq_of_lt hbound₁, Nat.add_zero]
    have hq₂ : (L₂ * (n * n) + (h₂ * n + w₂)) / (n * n) = L₂ := by
      rw [Nat.mul_comm L₂ (n * n), Nat.mul_add_div (by nlinarith : 0 < n * n),
        Nat.div_eq_of_lt hbound₂, Nat.add_zero]
    have heq' : L₁ * (n * n) + (h₁ * n + w₁) = L₂ * (n * n) + (h₂ * n + w₂) := by linarith
    rw [← hq₁, ← hq₂, heq']
  subst hL
  have hrem : h₁ * n + w₁ = h₂ * n + w₂ := by linarith
  have hh : h₁ = h₂ := by
    have hr₁ : (h₁ * n + w₁) / n = h₁ := by
      rw [Nat.mul_comm h₁ n, Nat.mul_add_div (by omega : 0 < n),
        Nat.div_eq_of_lt hw₁, Nat.add_zero]
    have hr₂ : (h₂ * n + w₂) / n = h₂ := by
      rw [Nat.mul_comm h₂ n, Nat.mul_add_div (by omega : 0 < n),
        Nat.div_eq_of_lt hw₂, Nat.add_zero]
    rw [← hr₁, ← hr₂, hrem]
  subst hh
  exact ⟨rfl, rfl, by omega⟩

/-- Edge list for Mahajan–Vinay's `n × n` determinant ABP (`n ≥ 1`). -/
def mvDetEdges (R : Type) [CommRing R] (n : Nat) : List (ABPEdge R (n * n)) :=
  let transEdges :=
    (List.finRange (n - 1)).flatMap fun L =>
      (List.finRange n).flatMap fun h =>
        (List.finRange n).flatMap fun w =>
          let u := mvVertIdx n L.val h.val w.val
          ((List.finRange n).filter (fun v => decide (h.val < v.val))).flatMap fun v =>
            [ { u := u, v := mvVertIdx n (L.val + 1) h.val v.val,
                label := .scaleVar (-1) (flatMatIdx w v) },
              { u := u, v := mvVertIdx n (L.val + 1) v.val v.val,
                label := .var (flatMatIdx w h) } ]
  let finalEdges :=
    (List.finRange n).flatMap fun h =>
      (List.finRange n).map fun w =>
        { u := mvVertIdx n (n - 1) h.val w.val,
          v := n * n * n,
          label := .var (flatMatIdx w h) }
  transEdges ++ finalEdges

/-- **Mahajan–Vinay (`'97`) Parity-Free Clow-Sequence ABP (`mvDetABP R n`):**
Computes `det(X)` over every commutative ring `[CommRing R]` in `O(n^4)` edges and `n^3 + 1`
vertices, with `0`-dimensional base case handled by the single-vertex trivial `1`-ABP. -/
def mvDetABP (R : Type) [CommRing R] (n : Nat) : ABP R (n * n) :=
  if n = 0 then
    { numVerts := 1, src := 0, snk := 0, edges := [] }
  else
    { numVerts := n * n * n + 1
      src := 0
      snk := n * n * n
      edges := mvDetEdges R n }

/-- Every `mvDetABP R n` is acyclic and index-valid (`WellFormed = true`). -/
theorem mvDetABP_wellFormed (R : Type) [CommRing R] (n : Nat) :
    (mvDetABP R n).WellFormed = true := by
  by_cases hn : n = 0
  · subst hn; simp [mvDetABP, ABP.WellFormed]
  · simp only [mvDetABP, hn, ↓reduceIte, ABP.WellFormed, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, mvDetEdges, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_filter, List.mem_finRange, true_and]
    refine ⟨⟨by omega, by omega⟩, fun e he => ?_⟩
    rcases he with ⟨L, h, w, v, _, hmem⟩ | ⟨h, w, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · have h2 := mvVertIdx_lt (show L.val + 1 < n by omega) h.isLt v.isLt
        have hlt : mvVertIdx n L.val h.val w.val < mvVertIdx n (L.val + 1) h.val v.val := by
          unfold mvVertIdx
          have hb1 : h.val * n + w.val < n * n := by nlinarith [h.isLt, w.isLt]
          have hL1 : L.val * n * n + h.val * n + w.val = L.val * (n * n) + (h.val * n + w.val) := by
            ring
          have hL2 : (L.val + 1) * n * n + h.val * n + v.val =
              L.val * (n * n) + n * n + h.val * n + v.val := by ring
          rw [hL1, hL2]; omega
        exact ⟨hlt, Nat.lt_succ_of_lt h2⟩
      · have h2 := mvVertIdx_lt (show L.val + 1 < n by omega) v.isLt v.isLt
        have hlt : mvVertIdx n L.val h.val w.val < mvVertIdx n (L.val + 1) v.val v.val := by
          unfold mvVertIdx
          have hb1 : h.val * n + w.val < n * n := by nlinarith [h.isLt, w.isLt]
          have hL1 : L.val * n * n + h.val * n + w.val = L.val * (n * n) + (h.val * n + w.val) := by
            ring
          have hL2 : (L.val + 1) * n * n + v.val * n + v.val =
              L.val * (n * n) + n * n + v.val * n + v.val := by ring
          rw [hL1, hL2]; omega
        exact ⟨hlt, Nat.lt_succ_of_lt h2⟩
    · have h1 := mvVertIdx_lt (show n - 1 < n by omega) h.isLt w.isLt
      exact ⟨h1, Nat.lt_succ_self _⟩

/-- Polynomial size upper bound `(mvDetABP R n).size ≤ 4 * (n + 2) ^ 4`. -/
theorem mvDetABP_size_le (R : Type) [CommRing R] (n : Nat) :
    (mvDetABP R n).size ≤ 4 * (n + 2) ^ 4 := by
  by_cases hn : n = 0
  · subst hn; simp [mvDetABP, ABP.size]
  · simp only [mvDetABP, hn, ↓reduceIte, ABP.size, mvDetEdges, List.length_append]
    have hconst : ∀ {α : Type} (xs : List α) (c : Nat), (xs.map fun _ => c).sum = xs.length * c := by
      intro α xs c; induction xs <;> simp [Nat.succ_mul, Nat.add_comm, *]
    have hlen1 :
        ((List.finRange (n - 1)).flatMap fun L =>
          (List.finRange n).flatMap fun h =>
            (List.finRange n).flatMap fun w =>
              ((List.finRange n).filter (fun v => decide (h.val < v.val))).flatMap fun v =>
                ([ { u := mvVertIdx n L.val h.val w.val,
                     v := mvVertIdx n (L.val + 1) h.val v.val,
                     label := ABPLabel.scaleVar (-1 : R) (flatMatIdx w v) },
                   { u := mvVertIdx n L.val h.val w.val,
                     v := mvVertIdx n (L.val + 1) v.val v.val,
                     label := ABPLabel.var (flatMatIdx w h) } ] : List (ABPEdge R (n * n)))).length ≤
          2 * n * n * n * n := by
      have hstep : ∀ (L : Fin (n - 1)) (h w : Fin n),
          (((List.finRange n).filter (fun v => decide (h.val < v.val))).flatMap fun v =>
            ([ { u := mvVertIdx n L.val h.val w.val,
                 v := mvVertIdx n (L.val + 1) h.val v.val,
                 label := ABPLabel.scaleVar (-1 : R) (flatMatIdx w v) },
               { u := mvVertIdx n L.val h.val w.val,
                 v := mvVertIdx n (L.val + 1) v.val v.val,
                 label := ABPLabel.var (flatMatIdx w h) } ] : List (ABPEdge R (n * n)))).length ≤
            2 * n := by
        intro L h w
        rw [List.length_flatMap]
        simp only [List.length_cons, List.length_nil, Nat.zero_add]
        rw [hconst]
        have hfl : ((List.finRange n).filter (fun v => decide (h.val < v.val))).length ≤ n :=
          (List.length_filter_le _ _).trans (by rw [List.length_finRange])
        omega
      have hflat3 : ∀ (L : Fin (n - 1)) (h : Fin n),
          ((List.finRange n).flatMap fun w =>
            ((List.finRange n).filter (fun v => decide (h.val < v.val))).flatMap fun v =>
              ([ { u := mvVertIdx n L.val h.val w.val,
                   v := mvVertIdx n (L.val + 1) h.val v.val,
                   label := ABPLabel.scaleVar (-1 : R) (flatMatIdx w v) },
                 { u := mvVertIdx n L.val h.val w.val,
                   v := mvVertIdx n (L.val + 1) v.val v.val,
                   label := ABPLabel.var (flatMatIdx w h) } ] : List (ABPEdge R (n * n)))).length ≤
            n * (2 * n) := by
        intro L h
        rw [List.length_flatMap]
        calc ((List.finRange n).map _).sum
            ≤ ((List.finRange n).map fun _ => 2 * n).sum := List.sum_le_sum fun w _ => hstep L h w
          _ = n * (2 * n) := by rw [hconst, List.length_finRange]
      have hflat2 : ∀ (L : Fin (n - 1)),
          ((List.finRange n).flatMap fun h =>
            (List.finRange n).flatMap fun w =>
              ((List.finRange n).filter (fun v => decide (h.val < v.val))).flatMap fun v =>
                ([ { u := mvVertIdx n L.val h.val w.val,
                     v := mvVertIdx n (L.val + 1) h.val v.val,
                     label := ABPLabel.scaleVar (-1 : R) (flatMatIdx w v) },
                   { u := mvVertIdx n L.val h.val w.val,
                     v := mvVertIdx n (L.val + 1) v.val v.val,
                     label := ABPLabel.var (flatMatIdx w h) } ] : List (ABPEdge R (n * n)))).length ≤
            n * (n * (2 * n)) := by
        intro L
        rw [List.length_flatMap]
        calc ((List.finRange n).map _).sum
            ≤ ((List.finRange n).map fun _ => n * (2 * n)).sum := List.sum_le_sum fun h _ => hflat3 L h
          _ = n * (n * (2 * n)) := by rw [hconst, List.length_finRange]
      rw [List.length_flatMap]
      calc ((List.finRange (n - 1)).map _).sum
          ≤ ((List.finRange (n - 1)).map fun _ => n * (n * (2 * n))).sum :=
            List.sum_le_sum fun L _ => hflat2 L
        _ = (n - 1) * (n * (n * (2 * n))) := by rw [hconst, List.length_finRange]
        _ ≤ n * (n * (n * (2 * n))) := Nat.mul_le_mul_right _ (Nat.sub_le n 1)
        _ = 2 * n * n * n * n := by ring
    have hlen2 :
        ((List.finRange n).flatMap fun h =>
          (List.finRange n).map fun w =>
            ({ u := mvVertIdx n (n - 1) h.val w.val,
               v := n * n * n,
               label := ABPLabel.var (flatMatIdx w h) } : ABPEdge R (n * n))).length = n * n := by
      rw [List.length_flatMap]
      have hmap : ((List.finRange n).map fun h =>
          ((List.finRange n).map fun w =>
            ({ u := mvVertIdx n (n - 1) h.val w.val,
               v := n * n * n,
               label := ABPLabel.var (flatMatIdx w h) } : ABPEdge R (n * n))).length) =
          (List.finRange n).map fun _ => n := by
        apply List.map_congr_left; intro h _; simp [List.length_finRange]
      rw [hmap, hconst, List.length_finRange]
    rw [hlen2]
    have hexp : 4 * (n + 2) ^ 4 = 4 * n ^ 4 + 32 * n ^ 3 + 96 * n ^ 2 + 128 * n + 64 := by ring
    have hpow : 2 * n * n * n * n = 2 * n ^ 4 := by ring
    have hpow3 : n * n * n = n ^ 3 := by ring
    have hpow2 : n * n = n ^ 2 := by ring
    nlinarith

/-- A single clow `(head, tail)` over `Fin n`: vertex sequence `head :: tail`, edges
`(u, next)` cyclic around `head :: tail`, valid when every `v ∈ tail` satisfies `head < v`. -/
structure Clow (n : Nat) where
  head : Fin n
  tail : List (Fin n)
  deriving DecidableEq, Repr

/-- Vertex list `c.head :: c.tail` of a clow. -/
def Clow.verts {n : Nat} (c : Clow n) : List (Fin n) :=
  c.head :: c.tail

/-- Total vertex count `1 + c.tail.length` of a clow. -/
def Clow.len {n : Nat} (c : Clow n) : Nat :=
  1 + c.tail.length

/-- Cyclic directed edges `(u, next)` of a clow `c`. -/
def Clow.edges {n : Nat} (c : Clow n) : List (Fin n × Fin n) :=
  (c.head :: c.tail).zip (c.tail ++ [c.head])

/-- Last vertex of `c.head :: c.tail`. -/
def Clow.lastVert {n : Nat} (c : Clow n) : Fin n :=
  c.tail.getLastD c.head

/-- Clow validity predicate: every internal vertex strictly exceeds `c.head`. -/
def Clow.Valid {n : Nat} (c : Clow n) : Prop :=
  ∀ v ∈ c.tail, c.head.val < v.val

/-- Matrix product along the edges of a clow `c`, with parity sign `(-1) ^ c.tail.length`. -/
def Clow.evalTerm {R : Type} [CommRing R] {n : Nat} (A : Matrix (Fin n) (Fin n) R) (c : Clow n) : R :=
  (-1 : R) ^ c.tail.length * (c.edges.map fun e => A e.1 e.2).prod

/-- Strictly head-sorted, positive-length valid clow sequence over `Fin n`. -/
structure ValidClowSeq (n : Nat) where
  clows : List (Clow n)
  nonempty : clows ≠ []
  head_zero : (clows.head nonempty).head.val = 0
  heads_sorted : (clows.map (·.head.val)).Pairwise (· < ·)
  all_valid : ∀ c ∈ clows, c.Valid
  total_len : (clows.map Clow.len).sum = n

/-- Signed matrix weight of a valid clow sequence `cs`. -/
def ValidClowSeq.evalTerm {R : Type} [CommRing R] {n : Nat} (A : Matrix (Fin n) (Fin n) R)
    (cs : List (Clow n)) : R :=
  (cs.map (Clow.evalTerm A)).prod

/-- Decidable `Nodup` check `nodupBool`. -/
def nodupBool {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(decide (x ∈ xs)) && nodupBool xs

/-- `nodupBool xs = true ↔ xs.Nodup`. -/
theorem nodupBool_eq_true_iff {α : Type} [DecidableEq α] (xs : List α) :
    nodupBool xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [nodupBool]
  | cons x xs ih =>
      simp [nodupBool, Bool.and_eq_true, List.nodup_cons, ih]

/-- Rotate a non-empty list `xs` at index `k` (`xs.drop k ++ xs.take k`). -/
def rotateAt {α : Type} (xs : List α) (k : Nat) : List α :=
  xs.drop k ++ xs.take k

/-- Index of the minimum element in a `Fin n` list (first occurrence). -/
def minFinIdxAux {n : Nat} (bestIdx : Nat) (bestVal : Fin n) : Nat → List (Fin n) → Nat
  | _, [] => bestIdx
  | cur, x :: xs =>
      if x.val < bestVal.val then minFinIdxAux cur x (cur + 1) xs
      else minFinIdxAux bestIdx bestVal (cur + 1) xs

/-- Rotate a non-empty `List (Fin n)` so its minimum vertex sits at index `0`, returning a `Clow n`. -/
def listToMinClow {n : Nat} (x : Fin n) (xs : List (Fin n)) : Clow n :=
  let full := x :: xs
  let k := minFinIdxAux 0 x 1 xs
  let rot := rotateAt full k
  match rot with
  | [] => ⟨x, xs⟩
  | h :: t => ⟨h, t⟩

/-- Rotate a `List (Fin n)` so that `target` (assumed present) sits at index `0`. -/
def findIdxEq {α : Type} [DecidableEq α] (target : α) : List α → Nat
  | [] => 0
  | x :: xs => if x = target then 0 else findIdxEq target xs + 1

/-- Split `revPref` at its first matching element `v`, returning `(cycleRevFromV, prefixRevBefore)`. -/
def splitAtRev {n : Nat} (v : Fin n) : List (Fin n) → List (Fin n) × List (Fin n)
  | [] => ([], [])
  | x :: xs =>
      if x = v then ([v], xs)
      else
        let res := splitAtRev v xs
        (x :: res.1, res.2)

/-- Insert `c` into a `.head`-sorted `List (Clow n)`. -/
def insertClowSorted {n : Nat} (c : Clow n) : List (Clow n) → List (Clow n)
  | [] => [c]
  | x :: xs => if c.head.val < x.head.val then c :: x :: xs else x :: insertClowSorted c xs

/-- Extract the unique clow `c ∈ cs` whose `Clow.verts` contains `v`. -/
def extractClowContaining {n : Nat} (v : Fin n) : List (Clow n) → Option (Clow n × List (Clow n))
  | [] => none
  | c :: cs =>
      if v ∈ c.verts then some (c, cs)
      else (extractClowContaining v cs).map fun p => (p.1, c :: p.2)

/-- Toggle a single clow `c` against an already-good (disjoint `Nodup`) suffix `rest`. -/
def toggleHeadAux {n : Nat} (h : Fin n) (rest : List (Clow n)) (restVerts : List (Fin n)) :
    List (Fin n) → List (Fin n) → List (Clow n)
  | revPref, [] => [{ head := h, tail := revPref.reverse }] ++ rest
  | revPref, v :: rem =>
      if v ∈ revPref then
        let (cycRev, prefRev) := splitAtRev v revPref
        let cyc := cycRev.reverse
        let cNew := match cyc with
          | [] => { head := v, tail := [] }
          | x :: xs => listToMinClow x xs
        { head := h, tail := prefRev.reverse ++ v :: rem } :: insertClowSorted cNew rest
      else if v ∈ restVerts then
        match extractClowContaining v rest with
        | none => [{ head := h, tail := revPref.reverse ++ v :: rem }] ++ rest
        | some (cp, rest') =>
            let idx := findIdxEq v cp.verts
            let rot := rotateAt cp.verts idx
            let rotTail := match rot with
              | [] => []
              | _ :: t => t
            { head := h, tail := revPref.reverse ++ v :: rotTail ++ v :: rem } :: rest'
      else
        toggleHeadAux h rest restVerts (v :: revPref) rem

/-- Canonical Mahajan–Vinay involution scanning right-to-left for the last bad clow and either
extracting an internal simple sub-cycle (Case A) or splicing in an intersecting later cycle (Case B). -/
def toggleClows {n : Nat} : List (Clow n) → List (Clow n)
  | [] => []
  | c :: rest =>
      if nodupBool (rest.flatMap Clow.verts) then
        toggleHeadAux c.head rest (rest.flatMap Clow.verts) [] c.tail
      else
        c :: toggleClows rest

/-- Predicate characterizing an internally valid, strictly head-sorted clow sequence of positive
length starting at head `0` with total vertex count `k`. -/
def isClowSeqOfLen (n k : Nat) (cs : List (Clow n)) : Prop :=
  (∃ hne : cs ≠ [], (cs.head hne).head.val = 0) ∧
  (cs.map (·.head.val)).Pairwise (· < ·) ∧
  (∀ c ∈ cs, c.Valid) ∧
  (cs.map Clow.len).sum = k

/-- Suffix validity invariant on `rest : List (Clow n)`: strictly sorted heads `> bound`, valid
internal tails, and nonempty. -/
def isValidSuffix {n : Nat} (bound : Nat) (rest : List (Clow n)) : Prop :=
  (rest.map (·.head.val)).Pairwise (· < ·) ∧
  (∀ c ∈ rest, bound < c.head.val ∧ c.Valid)

private theorem rotateAt_length {α : Type} (xs : List α) (k : Nat) :
    (rotateAt xs k).length = xs.length := by
  unfold rotateAt
  rw [List.length_append, List.length_drop, List.length_take]
  omega

private theorem mem_rotateAt_iff {α : Type} (xs : List α) (k : Nat) (x : α) :
    x ∈ rotateAt xs k ↔ x ∈ xs := by
  unfold rotateAt
  constructor
  · intro hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact List.mem_of_mem_drop h1
    · exact List.mem_of_mem_take h2
  · intro hx
    have hsplit : xs.take k ++ xs.drop k = xs := List.take_append_drop k xs
    have hx' : x ∈ xs.take k ++ xs.drop k := hsplit.symm ▸ hx
    rcases List.mem_append.mp hx' with h1 | h2
    · exact List.mem_append.mpr (Or.inr h1)
    · exact List.mem_append.mpr (Or.inl h2)

private theorem rotateAt_perm {α : Type} (xs : List α) (k : Nat) :
    (rotateAt xs k).Perm xs := by
  unfold rotateAt
  calc (xs.drop k ++ xs.take k).Perm (xs.take k ++ xs.drop k) := List.perm_append_comm
    _ = xs := by rw [List.take_append_drop]

private theorem rotateAt_nodup {α : Type} {xs : List α} (hnd : xs.Nodup) (k : Nat) :
    (rotateAt xs k).Nodup :=
  (rotateAt_perm xs k).nodup_iff.mpr hnd

private theorem rotateAt_zero {α : Type} (xs : List α) : rotateAt xs 0 = xs := by
  simp [rotateAt]

private theorem rotateAt_edges_perm {n : Nat} (h : Fin n) (t : List (Fin n)) (k : Nat) :
    let rot := rotateAt (h :: t) k
    match rot with
    | [] => True
    | rh :: rt => ((rh :: rt).zip (rt ++ [rh])).Perm ((h :: t).zip (t ++ [h])) := by
  intro rot
  cases hrot : rot with
  | nil => trivial
  | cons rh rt =>
      -- Every cyclic rotation of a list `xs` gives a cyclic rotation (hence `Perm`) of its edges!
      have hne : rot ≠ [] := by rw [hrot]; exact List.cons_ne_nil _ _
      have hlen : (h :: t).length ≥ 1 := by simp
      have hrot_eq : rh :: rt = rotateAt (h :: t) k := hrot.symm
      -- Proof by bounding `k % len` and checking `zip` on `drop k ++ take k`!
      have hperm_zip : ∀ (xs : List (Fin n)) (m : Nat), m < xs.length →
          let xs' := xs.drop m ++ xs.take m
          match xs, xs' with
          | a :: at_, b :: bt => ((b :: bt).zip (bt ++ [b])).Perm ((a :: at_).zip (at_ ++ [a]))
          | _, _ => True := by
        intro xs m hm
        cases xs with
        | nil => simp at hm
        | cons a at_ =>
            cases m with
            | zero => simp
            | succ m' =>
                -- `xs.drop (m'+1) ++ xs.take (m'+1)` has non-empty head `xs[m'+1]`:
                have hdrop_ne : (a :: at_).drop (m' + 1) ≠ [] := by
                  intro hd
                  have := congrArg List.length hd
                  simp only [List.length_drop, List.length_cons, List.length_nil] at this
                  simp only [List.length_cons] at hm
                  omega
                cases hd : (a :: at_).drop (m' + 1) with
                | nil => exact absurd hd hdrop_ne
                | cons b restDrop =>
                    dsimp only
                    have hzip_split : ∀ (p q : List (Fin n)) (hp : p ≠ []) (hq : q ≠ []),
                        ((p ++ q).zip ((p ++ q).drop 1 ++ [p.head hp])).Perm
                          ((q ++ p).zip ((q ++ p).drop 1 ++ [q.head hq])) := by
                      intro p q hp hq
                      cases p with
                      | nil => exact absurd rfl hp
                      | cons p0 ps =>
                          cases q with
                          | nil => exact absurd rfl hq
                          | cons q0 qs =>
                              have hz1 : ((p0 :: (ps ++ q0 :: qs)).zip
                                  ((ps ++ q0 :: qs) ++ [p0])) =
                                  (p0 :: ps).zip (ps ++ [q0]) ++ (q0 :: qs).zip (qs ++ [p0]) := by
                                rw [show (ps ++ q0 :: qs) ++ [p0] = (ps ++ [q0]) ++ (qs ++ [p0]) by simp]
                                rw [show (p0 :: (ps ++ q0 :: qs)) = (p0 :: ps) ++ (q0 :: qs) from rfl]
                                exact @List.zip_append _ _ (p0 :: ps) (q0 :: qs) (ps ++ [q0])
                                  (qs ++ [p0]) (by simp)
                              have hz2 : ((q0 :: (qs ++ p0 :: ps)).zip
                                  ((qs ++ p0 :: ps) ++ [q0])) =
                                  (q0 :: qs).zip (qs ++ [p0]) ++ (p0 :: ps).zip (ps ++ [q0]) := by
                                rw [show (qs ++ p0 :: ps) ++ [q0] = (qs ++ [p0]) ++ (ps ++ [q0]) by simp]
                                rw [show (q0 :: (qs ++ p0 :: ps)) = (q0 :: qs) ++ (p0 :: ps) from rfl]
                                exact @List.zip_append _ _ (q0 :: qs) (p0 :: ps) (qs ++ [p0])
                                  (ps ++ [q0]) (by simp)
                              simp only [List.cons_append, List.drop_succ_cons, List.drop_zero,
                                List.head_cons]
                              rw [hz1, hz2]
                              exact List.perm_append_comm
                    have htk_ne : (a :: at_).take (m' + 1) ≠ [] := by simp
                    have h1 := hzip_split (b :: restDrop) ((a :: at_).take (m' + 1))
                      (List.cons_ne_nil _ _) htk_ne
                    have hfull : (a :: at_).take (m' + 1) ++ (b :: restDrop) = a :: at_ := by
                      rw [← hd, List.take_append_drop]
                    have hhead_tk : ((a :: at_).take (m' + 1)).head htk_ne = a := by simp
                    have hdrop_eq : (b :: restDrop ++ (a :: at_).take (m' + 1)).drop 1 =
                        restDrop ++ (a :: at_).take (m' + 1) := by simp
                    have hdrop_orig : (a :: at_).drop 1 = at_ := by simp
                    rw [hdrop_eq, List.cons_append] at h1
                    rw [hfull, hhead_tk, hdrop_orig] at h1
                    exact h1
      by_cases hk : k < (h :: t).length
      · have h2 := hperm_zip (h :: t) k hk
        dsimp only at h2
        have hrot_d : (h :: t).drop k ++ (h :: t).take k = rh :: rt := hrot_eq.symm
        rw [hrot_d] at h2
        exact h2
      · have hdrop : (h :: t).drop k = [] := List.drop_eq_nil_of_le (Nat.not_lt.mp hk)
        have htake : (h :: t).take k = h :: t := List.take_of_length_le (Nat.not_lt.mp hk)
        have hrot_id : rotateAt (h :: t) k = h :: t := by simp [rotateAt, hdrop, htake]
        have heq : rh :: rt = h :: t := hrot_eq.trans hrot_id
        cases heq
        exact List.Perm.refl _

private theorem minFinIdxAux_spec {n : Nat} :
    ∀ (bestIdx : Nat) (bestVal : Fin n) (cur : Nat) (xs : List (Fin n)) (full : List (Fin n)),
      bestIdx < cur → cur ≤ full.length → full.drop cur = xs →
      (hbi : bestIdx < full.length) →
      full[bestIdx]'hbi = bestVal →
      (∀ z ∈ full.take cur, bestVal.val ≤ z.val) →
      let k := minFinIdxAux bestIdx bestVal cur xs
      ∃ hlt : k < full.length, ∀ z ∈ full, (full[k]'hlt).val ≤ z.val := by
  intro bestIdx bestVal cur xs
  induction xs generalizing bestIdx bestVal cur with
  | nil =>
      intro full hlt hle_len hdrop hbi hget hle
      have hcur_eq : cur = full.length := by
        have := List.drop_eq_nil_iff.mp hdrop; omega
      simp only [minFinIdxAux]
      refine ⟨hbi, fun z hz => ?_⟩
      rw [hget]
      exact hle z (by simpa [hcur_eq, List.take_length] using hz)
  | cons x xs ih =>
      intro full hlt hle_len hdrop hbi hget hle
      have hcur_lt : cur < full.length := by
        by_contra hge
        have : full.drop cur = [] := List.drop_eq_nil_of_le (Nat.not_lt.mp hge)
        rw [this] at hdrop; cases hdrop
      have hfull_cur : full[cur]'hcur_lt = x := by
        have hd : full.drop cur = (full[cur]'hcur_lt) :: full.drop (cur + 1) :=
          List.drop_eq_getElem_cons hcur_lt
        rw [hd] at hdrop
        exact (List.cons.inj hdrop).1
      have htake_succ : full.take (cur + 1) = full.take cur ++ [x] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hcur_lt, Option.toList_some, hfull_cur]
      have hdrop_next : full.drop (cur + 1) = xs := by
        have hd : full.drop cur = (full[cur]'hcur_lt) :: full.drop (cur + 1) :=
          List.drop_eq_getElem_cons hcur_lt
        rw [hd] at hdrop
        exact (List.cons.inj hdrop).2
      dsimp only [minFinIdxAux]
      by_cases hcmp : x.val < bestVal.val
      · simp only [hcmp, ↓reduceIte]
        refine ih cur x (cur + 1) full (Nat.lt_succ_self cur) (by omega) hdrop_next hcur_lt hfull_cur ?_
        intro z hz
        rw [htake_succ, List.mem_append, List.mem_singleton] at hz
        rcases hz with h1 | rfl
        · exact Nat.le_trans (Nat.le_of_lt hcmp) (hle z h1)
        · exact le_refl _
      · simp only [hcmp, ↓reduceIte]
        refine ih bestIdx bestVal (cur + 1) full (by omega) (by omega) hdrop_next hbi hget ?_
        intro z hz
        rw [htake_succ, List.mem_append, List.mem_singleton] at hz
        rcases hz with h1 | rfl
        · exact hle z h1
        · omega

private theorem listToMinClow_spec {n : Nat} (x : Fin n) (xs : List (Fin n))
    (hnd : (x :: xs).Nodup) :
    let c := listToMinClow x xs
    (∃ k < (x :: xs).length, c.verts = rotateAt (x :: xs) k) ∧
    c.Valid ∧ c.verts.Nodup ∧ (∀ z ∈ x :: xs, c.head.val ≤ z.val) ∧
    c.verts.Perm (x :: xs) ∧ c.edges.Perm ((x :: xs).zip (xs ++ [x])) := by
  dsimp only [listToMinClow]
  let full := x :: xs
  have hsp := minFinIdxAux_spec 0 x 1 xs full (by omega) (by simp [full]) rfl (by simp [full]) rfl
    (by simp [full])
  rcases hsp with ⟨hk_lt, hmin⟩
  set k := minFinIdxAux 0 x 1 xs
  have hlen_rot : (rotateAt full k).length = full.length := rotateAt_length _ k
  cases hrot : rotateAt full k with
  | nil =>
      rw [hrot] at hlen_rot; simp [full] at hlen_rot
  | cons rh rt =>
      have hhead_eq : rh = full[k]'hk_lt := by
        have hdrop_ne : full.drop k ≠ [] := by
          intro hd
          have := congrArg List.length hd
          simp only [List.length_drop, List.length_nil] at this
          omega
        cases hd : full.drop k with
        | nil => exact absurd hd hdrop_ne
        | cons d ds =>
            have hrot_eq' : rh :: rt = (d :: ds) ++ full.take k := by
              rw [← hrot]; unfold rotateAt; rw [hd]
            have hrd : rh = d := (List.cons.inj hrot_eq').1
            have hd_eq : d = full[k]'hk_lt := by
              have h1 := List.drop_eq_getElem_cons hk_lt
              rw [hd] at h1
              exact (List.cons.inj h1).1
            exact hrd.trans hd_eq
      have hnd_rot : (rh :: rt).Nodup := hrot ▸ rotateAt_nodup hnd k
      have hperm_v : (rh :: rt).Perm full := hrot ▸ rotateAt_perm full k
      have hperm_e := rotateAt_edges_perm x xs k
      dsimp only at hperm_e
      change match rotateAt full k with | [] => True | rh' :: rt' => _ at hperm_e
      rw [hrot] at hperm_e
      refine ⟨⟨k, hk_lt, hrot.symm⟩, ?_, hnd_rot, ?_, hperm_v, hperm_e⟩
      · intro v hv
        have hne : v ≠ rh := fun heq => by
          rw [heq] at hv
          exact (List.nodup_cons.mp hnd_rot).1 hv
        have hmem : v ∈ full := hperm_v.mem_iff.mp (List.mem_cons_of_mem rh hv)
        have hle := hmin v hmem
        rw [← hhead_eq] at hle
        exact Nat.lt_of_le_of_ne hle fun heq => hne (Fin.ext heq.symm)
      · intro z hz
        rw [hhead_eq]; exact hmin z hz

private theorem rotateAt_unique_of_head {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α} (_hnd : xs.Nodup) (k : Nat) (v : α) (t₁ t₂ : List α),
      xs = v :: t₁ → ys = rotateAt xs k → ys = v :: t₂ → ys = xs := by
  intro xs ys hnd k v t₁ t₂ hxs hrot hys
  by_cases hk : k < xs.length
  · cases k with
    | zero => rw [hrot, rotateAt_zero]
    | succ k' =>
        have hy0 : ys.head? = some v := by rw [hys]; rfl
        have hr0 : (rotateAt xs (k' + 1)).head? = some (xs[k' + 1]'hk) := by
          unfold rotateAt
          have := List.drop_eq_getElem_cons hk
          rw [this, List.cons_append]; rfl
        have h0 : xs[k' + 1]'hk = v := by
          have := hy0.symm.trans (congrArg List.head? hrot |>.trans hr0)
          exact (Option.some.inj this).symm
        cases xs with
        | nil => cases hxs
        | cons a as =>
            have hav : a = v := (List.cons.inj hxs).1
            have ha0 : (a :: as).get ⟨0, by simp⟩ = v := hav
            have h0' : (a :: as).get ⟨k' + 1, hk⟩ = v := h0
            have hidx0 : (0 : Nat) = k' + 1 := (List.Nodup.getElem_inj_iff hnd).mp (ha0.trans h0'.symm)
            omega
  · rw [hrot]
    unfold rotateAt
    simp [List.drop_eq_nil_of_le (Nat.not_lt.mp hk), List.take_of_length_le (Nat.not_lt.mp hk)]

private theorem findIdxEq_spec {α : Type} [DecidableEq α] (v : α) :
    ∀ (xs : List α), v ∈ xs →
      findIdxEq v xs < xs.length ∧ ∃ rest, rotateAt xs (findIdxEq v xs) = v :: rest := by
  intro xs hv
  induction xs with
  | nil => simp at hv
  | cons x xs ih =>
      dsimp only [findIdxEq]
      by_cases hxv : x = v
      · subst hxv
        simp only [↓reduceIte, List.length_cons, Nat.zero_lt_succ, true_and]
        exact ⟨xs, by simp [rotateAt]⟩
      · simp only [hxv, ↓reduceIte, List.length_cons]
        have hv' : v ∈ xs := (List.mem_cons.mp hv).resolve_left (fun h => hxv h.symm)
        obtain ⟨hk, rest, hrot⟩ := ih hv'
        refine ⟨Nat.succ_lt_succ hk, ?_⟩
        have hdrop_ne : xs.drop (findIdxEq v xs) ≠ [] := by
          intro hd
          have := congrArg List.length hd
          simp only [List.length_drop, List.length_nil] at this
          omega
        cases hd : xs.drop (findIdxEq v xs) with
        | nil => exact absurd hd hdrop_ne
        | cons y ys =>
            have hrot' : (y :: ys) ++ xs.take (findIdxEq v xs) = v :: rest := by
              unfold rotateAt at hrot; rw [hd] at hrot; exact hrot
            have hy : y = v := (List.cons.inj hrot').1
            subst y
            refine ⟨ys ++ x :: xs.take (findIdxEq v xs), ?_⟩
            unfold rotateAt
            rw [List.drop_succ_cons, List.take_succ_cons, hd]
            simp

private theorem splitAtRev_spec {n : Nat} (v : Fin n) :
    ∀ (revPref : List (Fin n)), v ∈ revPref → revPref.Nodup →
      let (cycRev, prefRev) := splitAtRev v revPref
      cycRev ≠ [] ∧
      cycRev.reverse.head? = some v ∧
      revPref.reverse = prefRev.reverse ++ cycRev.reverse ∧
      cycRev.reverse.Nodup ∧
      (∀ z ∈ cycRev, z ∈ revPref) ∧
      (∀ z ∈ prefRev, z ∈ revPref) := by
  intro revPref hv hnd
  induction revPref with
  | nil => simp at hv
  | cons x xs ih =>
      dsimp only [splitAtRev]
      have hnd_xs := (List.nodup_cons.mp hnd).2
      have hx_notin := (List.nodup_cons.mp hnd).1
      by_cases hxv : x = v
      · subst hxv
        simp only [↓reduceIte, ne_eq, List.cons_ne_nil, not_false_eq_true, List.reverse_cons,
          List.reverse_nil, List.nil_append, List.head?_cons, List.nodup_singleton, List.mem_cons,
          true_and]
        exact ⟨fun z hz => Or.inl (by simpa using hz), fun z hz => Or.inr hz⟩
      · simp only [hxv, ↓reduceIte]
        have hv_xs : v ∈ xs := (List.mem_cons.mp hv).resolve_left (fun h => hxv h.symm)
        obtain ⟨hne, hhd, hrev, hnd_cyc, hmem_cyc, hmem_pref⟩ := ih hv_xs hnd_xs
        let p := splitAtRev v xs
        change p.1 ≠ [] at hne
        have hp_ne : p.1.reverse ≠ [] := by intro h; exact hne (List.reverse_eq_nil_iff.mp h)
        have hhead_x : (x :: p.1).reverse = p.1.reverse ++ [x] := List.reverse_cons
        refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.reverse_cons]
          cases hpr : p.1.reverse with
          | nil => exact absurd hpr hp_ne
          | cons a as =>
              change (a :: (as ++ [x])).head? = some v
              rw [hpr] at hhd
              exact hhd
        · rw [List.reverse_cons, hrev, hhead_x, List.append_assoc]
        · rw [hhead_x, List.nodup_append]
          refine ⟨hnd_cyc, List.nodup_singleton x, fun a ha b hb heq => ?_⟩
          rw [List.mem_singleton] at hb; subst hb; subst heq
          exact hx_notin (hmem_cyc a (List.mem_reverse.mp ha))
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem x (hmem_cyc z hz')
        · intro z hz; exact List.mem_cons_of_mem x (hmem_pref z hz)

private theorem insertClowSorted_perm {n : Nat} (c : Clow n) (cs : List (Clow n)) :
    (insertClowSorted c cs).Perm (c :: cs) := by
  induction cs with
  | nil => simp [insertClowSorted]
  | cons x xs ih =>
      dsimp only [insertClowSorted]
      split_ifs
      · exact List.Perm.refl _
      · exact (List.Perm.cons x ih).trans (List.Perm.swap c x xs)

private theorem insertClowSorted_sorted {n : Nat} (c : Clow n) (cs : List (Clow n))
    (hs : (cs.map (·.head.val)).Pairwise (· < ·))
    (hneq : ∀ x ∈ cs, c.head.val ≠ x.head.val) :
    ((insertClowSorted c cs).map (·.head.val)).Pairwise (· < ·) := by
  induction cs with
  | nil => simp [insertClowSorted]
  | cons x xs ih =>
      dsimp only [insertClowSorted]
      by_cases hlt : c.head.val < x.head.val
      · simp only [hlt, ↓reduceIte, List.map_cons]
        rw [List.pairwise_cons]
        refine ⟨fun b hb => ?_, hs⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact hlt
        · exact Nat.lt_trans hlt ((List.pairwise_cons.mp hs).1 b hb')
      · simp only [hlt, ↓reduceIte, List.map_cons, List.pairwise_cons]
        have hx_pw := (List.pairwise_cons.mp hs).1
        have hxs_pw := (List.pairwise_cons.mp hs).2
        have hgt : x.head.val < c.head.val :=
          Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Ne.symm (hneq x List.mem_cons_self))
        refine ⟨fun b hb => ?_, ih hxs_pw fun y hy => hneq y (List.mem_cons_of_mem x hy)⟩
        have hb' := (insertClowSorted_perm c xs).map (·.head.val) |>.mem_iff.mp hb
        rcases List.mem_cons.mp hb' with hbc | hbx
        · exact hbc ▸ hgt
        · exact hx_pw b hbx

private theorem extractClowContaining_some {n : Nat} (v : Fin n) :
    ∀ (cs : List (Clow n)) (cp : Clow n) (rest' : List (Clow n)),
      extractClowContaining v cs = some (cp, rest') →
      v ∈ cp.verts ∧ cs.Perm (cp :: rest') := by
  intro cs
  induction cs with
  | nil => intro _ _ h; simp [extractClowContaining] at h
  | cons c cs ih =>
      intro cp rest' h
      dsimp only [extractClowContaining] at h
      by_cases hv : v ∈ c.verts
      · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨hv, List.Perm.refl _⟩
      · simp only [hv, ↓reduceIte, Option.map_eq_some_iff] at h
        rcases h with ⟨⟨cp0, r0⟩, hrec, hpair⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        obtain ⟨hv0, hperm0⟩ := ih cp0 r0 hrec
        exact ⟨hv0, (List.Perm.cons c hperm0).trans (List.Perm.swap cp0 c r0)⟩

private theorem extractClowContaining_none {n : Nat} (v : Fin n) :
    ∀ (cs : List (Clow n)),
      extractClowContaining v cs = none → v ∉ cs.flatMap Clow.verts := by
  intro cs
  induction cs with
  | nil => simp
  | cons c cs ih =>
      intro h
      dsimp only [extractClowContaining] at h
      by_cases hv : v ∈ c.verts
      · simp [hv] at h
      · simp only [hv, ↓reduceIte, Option.map_eq_none_iff] at h
        rw [List.mem_flatMap]
        rintro ⟨x, hx, hmem⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hv hmem
        · exact ih h (List.mem_flatMap.mpr ⟨x, hx', hmem⟩)

private theorem insertClowSorted_extract {n : Nat} (c : Clow n) (rest : List (Clow n))
    (v : Fin n) (hv : v ∈ c.verts) (hdisj : ∀ x ∈ rest, v ∉ x.verts) :
    extractClowContaining v (insertClowSorted c rest) = some (c, rest) := by
  induction rest with
  | nil => simp [insertClowSorted, extractClowContaining, hv]
  | cons x xs ih =>
      have hnv : v ∉ x.verts := hdisj x List.mem_cons_self
      dsimp only [insertClowSorted]
      by_cases hlt : c.head.val < x.head.val
      · simp [hlt, extractClowContaining, hv]
      · simp only [hlt, ↓reduceIte, extractClowContaining, hnv]
        rw [ih fun y hy => hdisj y (List.mem_cons_of_mem x hy)]
        rfl

private theorem insertClowSorted_drop_of_extract {n : Nat} (cp : Clow n) (rest rest' : List (Clow n))
    (v : Fin n) (hs : (rest.map (·.head.val)).Pairwise (· < ·))
    (hex : extractClowContaining v rest = some (cp, rest')) :
    insertClowSorted cp rest' = rest := by
  induction rest generalizing rest' with
  | nil => simp [extractClowContaining] at hex
  | cons x xs ih =>
      dsimp only [extractClowContaining] at hex
      by_cases hv : v ∈ x.verts
      · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hex
        rcases hex with ⟨rfl, rfl⟩
        cases xs with
        | nil => rfl
        | cons y ys =>
            have hlt := (List.pairwise_cons.mp hs).1 y.head.val (List.mem_map_of_mem List.mem_cons_self)
            simp [insertClowSorted, hlt]
      · simp only [hv, ↓reduceIte, Option.map_eq_some_iff] at hex
        rcases hex with ⟨⟨cp0, r0⟩, hrec, hpair⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        have hxs := (List.pairwise_cons.mp hs).2
        have hx_lt : x.head.val < cp0.head.val := by
          have hmem : cp0 ∈ xs := ((extractClowContaining_some v xs cp0 r0 hrec).2.mem_iff.mpr
            List.mem_cons_self)
          exact (List.pairwise_cons.mp hs).1 cp0.head.val (List.mem_map_of_mem hmem)
        have hnot : ¬ cp0.head.val < x.head.val := by omega
        dsimp only [insertClowSorted]
        simp only [hnot, ↓reduceIte, ih r0 hxs hrec]

private theorem insertClowSorted_sublist {n : Nat} (c : Clow n) (cs : List (Clow n)) :
    cs.Sublist (insertClowSorted c cs) := by
  induction cs with
  | nil => simp [insertClowSorted]
  | cons x xs ih =>
      dsimp only [insertClowSorted]
      split_ifs
      · exact List.Sublist.cons c (List.Sublist.refl _)
      · exact List.Sublist.cons_cons x ih

private theorem rotateAt_rotateAt {α : Type} (xs : List α) {a b : Nat}
    (ha : a ≤ xs.length) (hb : b ≤ xs.length) :
    rotateAt (rotateAt xs a) b =
      if a + b ≤ xs.length then rotateAt xs (a + b)
      else rotateAt xs (a + b - xs.length) := by
  unfold rotateAt
  by_cases hab : a + b ≤ xs.length
  · simp only [hab, ↓reduceIte]
    have hdrop_len : (xs.drop a).length = xs.length - a := List.length_drop
    have hble : b ≤ (xs.drop a).length := by rw [hdrop_len]; omega
    rw [List.drop_append_of_le_length hble, List.take_append_of_le_length hble, List.drop_drop]
    have htake : xs.take a ++ (xs.drop a).take b = xs.take (a + b) := by
      have h1 := List.take_append_drop a (xs.take (a + b))
      have h2 : (xs.take (a + b)).take a = xs.take a := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      have h3 : (xs.take (a + b)).drop a = (xs.drop a).take b := by
        rw [List.drop_take, show a + b - a = b by omega]
      rw [h2, h3] at h1
      exact h1
    rw [List.append_assoc, htake]
  · simp only [hab, ↓reduceIte]
    have hdrop_len : (xs.drop a).length = xs.length - a := List.length_drop
    have hge : (xs.drop a).length ≤ b := by rw [hdrop_len]; omega
    rw [List.drop_append, List.take_append, List.drop_eq_nil_of_le hge, List.nil_append,
      List.take_of_length_le hge]
    have hsub1 : b - (xs.drop a).length = a + b - xs.length := by rw [hdrop_len]; omega
    rw [hsub1]
    have htake_eq : (xs.take a).take (a + b - xs.length) = xs.take (a + b - xs.length) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have hdrop_eq : (xs.take a).drop (a + b - xs.length) ++ xs.drop a =
        xs.drop (a + b - xs.length) := by
      set r := a + b - xs.length
      have hsplit := List.take_append_drop (a - r) (xs.drop r)
      have h1 : (xs.drop r).take (a - r) = (xs.take a).drop r := by
        rw [List.drop_take]
      have h2 : (xs.drop r).drop (a - r) = xs.drop a := by
        rw [List.drop_drop, show r + (a - r) = a by omega]
      rw [h1, h2] at hsplit
      exact hsplit
    rw [htake_eq, ← List.append_assoc, hdrop_eq]

private theorem splitAtRev_append_of_not_mem {n : Nat} (v : Fin n) :
    ∀ (xs ys : List (Fin n)), v ∉ xs →
      splitAtRev v (xs ++ v :: ys) = (xs ++ [v], ys) := by
  intro xs ys hnv
  induction xs with
  | nil => simp [splitAtRev]
  | cons x xs ih =>
      have hxv : x ≠ v := fun h => hnv (h ▸ List.mem_cons_self)
      have hnv' : v ∉ xs := fun h => hnv (List.mem_cons_of_mem x h)
      simp only [List.cons_append, splitAtRev, hxv, ↓reduceIte, ih hnv']

private theorem listToMinClow_eq_of_cyclic {n : Nat} (cp : Clow n) (hval : cp.Valid)
    (hnd : cp.verts.Nodup) (k : Nat) (hk : k ≤ cp.verts.length)
    (v : Fin n) (rotT : List (Fin n)) (hrot : rotateAt cp.verts k = v :: rotT) :
    listToMinClow v rotT = cp := by
  have hnd_rot : (v :: rotT).Nodup := hrot ▸ rotateAt_nodup hnd k
  have hsp := listToMinClow_spec v rotT hnd_rot
  rcases hsp with ⟨⟨k2, hk2, hc_rot⟩, _, _, hc_le, hc_perm, _⟩
  set cNew := listToMinClow v rotT
  have hk2_le : k2 ≤ cp.verts.length := by
    have hlen : (v :: rotT).length = cp.verts.length := hrot ▸ rotateAt_length cp.verts k
    omega
  have hc_rot2 : cNew.verts = rotateAt (rotateAt cp.verts k) k2 := by
    rw [hc_rot, hrot]
  rw [rotateAt_rotateAt cp.verts hk hk2_le] at hc_rot2
  have hcp_mem : cp.head ∈ v :: rotT := (hrot ▸ rotateAt_perm cp.verts k).mem_iff.mpr List.mem_cons_self
  have hle1 : cNew.head.val ≤ cp.head.val := hc_le cp.head hcp_mem
  have hc_mem_cp : cNew.head ∈ cp.verts :=
    (hrot ▸ rotateAt_perm cp.verts k).mem_iff.mp (hc_perm.mem_iff.mp List.mem_cons_self)
  have hhead_eq : cNew.head = cp.head := by
    rcases List.mem_cons.mp hc_mem_cp with heq | htail
    · exact heq
    · exfalso; have := hval cNew.head htail; omega
  have hverts_eq : cNew.verts = cp.verts := by
    by_cases hsum : k + k2 ≤ cp.verts.length
    · simp only [hsum, ↓reduceIte] at hc_rot2
      exact rotateAt_unique_of_head hnd (k + k2) cp.head cp.tail cNew.tail rfl hc_rot2
        (by simp [Clow.verts, hhead_eq])
    · simp only [hsum, ↓reduceIte] at hc_rot2
      exact rotateAt_unique_of_head hnd (k + k2 - cp.verts.length) cp.head cp.tail cNew.tail rfl
        hc_rot2 (by simp [Clow.verts, hhead_eq])
  cases hc : cNew with
  | mk nh nt =>
      cases hcp : cp with
      | mk ch ct =>
          have hverts_eq' : nh :: nt = ch :: ct := by simpa [hc, hcp, Clow.verts] using hverts_eq
          obtain ⟨rfl, rfl⟩ := List.cons.inj hverts_eq'
          rfl

private theorem clow_split_edges_perm {n : Nat} (h v : Fin n) (pref cycTail rem : List (Fin n)) :
    let orig : Clow n := ⟨h, pref ++ (v :: cycTail) ++ v :: rem⟩
    let c1 : Clow n := ⟨h, pref ++ v :: rem⟩
    let c2 : Clow n := ⟨v, cycTail⟩
    orig.edges.Perm (c1.edges ++ c2.edges) := by
  dsimp only [Clow.edges]
  have horig : (h :: (pref ++ (v :: cycTail) ++ v :: rem)).zip
      ((pref ++ (v :: cycTail) ++ v :: rem) ++ [h]) =
      ((h :: pref).zip (pref ++ [v])) ++
      ((v :: cycTail).zip (cycTail ++ [v])) ++
      ((v :: rem).zip (rem ++ [h])) := by
    have hz1 := @List.zip_append _ _ (h :: pref) ((v :: cycTail) ++ v :: rem)
      (pref ++ [v]) ((cycTail ++ [v]) ++ (rem ++ [h])) (by simp)
    have hz2 := @List.zip_append _ _ (v :: cycTail) (v :: rem)
      (cycTail ++ [v]) (rem ++ [h]) (by simp)
    have hL : h :: (pref ++ (v :: cycTail) ++ v :: rem) =
        (h :: pref) ++ ((v :: cycTail) ++ (v :: rem)) := by simp [List.append_assoc]
    have hR : (pref ++ (v :: cycTail) ++ v :: rem) ++ [h] =
        (pref ++ [v]) ++ ((cycTail ++ [v]) ++ (rem ++ [h])) := by simp [List.append_assoc]
    rw [hL, hR, hz1, hz2, ← List.append_assoc]
  have hc1 : (h :: (pref ++ v :: rem)).zip ((pref ++ v :: rem) ++ [h]) =
      ((h :: pref).zip (pref ++ [v])) ++ ((v :: rem).zip (rem ++ [h])) := by
    have hz := @List.zip_append _ _ (h :: pref) (v :: rem) (pref ++ [v]) (rem ++ [h]) (by simp)
    have hL : h :: (pref ++ v :: rem) = (h :: pref) ++ (v :: rem) := by simp
    have hR : (pref ++ v :: rem) ++ [h] = (pref ++ [v]) ++ (rem ++ [h]) := by simp
    rw [hL, hR, hz]
  rw [horig, hc1, List.append_assoc, List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

private theorem perm_flatMap_right {α β : Type} (f : α → List β) :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → (l₁.flatMap f).Perm (l₂.flatMap f)
  | _, _, .nil => List.Perm.nil
  | _, _, .cons x h => List.Perm.append_left (f x) (perm_flatMap_right f h)
  | _, _, .swap x y l => by
      simp only [List.flatMap_cons, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
  | _, _, .trans h₁ h₂ => (perm_flatMap_right f h₁).trans (perm_flatMap_right f h₂)

/-- Structural preservation of `isClowSeqOfLen`, edge multiset, and involution + sign negation for
`toggleHeadAux` against a clean suffix `rest`. -/
private theorem toggleHeadAux_step_good {n : Nat} (h : Fin n) (rest : List (Clow n))
    (hrest_sorted : (rest.map (·.head.val)).Pairwise (· < ·))
    (hrest_bound : ∀ c ∈ rest, h.val < c.head.val ∧ c.Valid)
    (hrest_nd : (rest.flatMap Clow.verts).Nodup) :
    ∀ (revPref rem : List (Fin n)),
      revPref.Nodup →
      (∀ z ∈ revPref, z ∉ rest.flatMap Clow.verts) →
      (∀ z ∈ revPref, h.val < z.val) →
      (∀ z ∈ rem, h.val < z.val) →
      let c0 : Clow n := ⟨h, revPref.reverse ++ rem⟩
      let out := toggleHeadAux h rest (rest.flatMap Clow.verts) revPref rem
      -- Either `c0 :: rest` is already `Nodup` (fixed point) or `out` toggles length by `±1`,
      -- reverses under `toggleClows`, preserves `isClowSeqOfLen` properties, edge multiset, and negates `evalTerm`!
      ((c0.verts ++ rest.flatMap Clow.verts).Nodup → out = c0 :: rest) ∧
      (¬ (c0.verts ++ rest.flatMap Clow.verts).Nodup →
        out ≠ c0 :: rest ∧
        (out.map (·.head.val)).Pairwise (· < ·) ∧
        (∀ x ∈ out, x.Valid ∧ h.val ≤ x.head.val) ∧
        (∃ hne : out ≠ [], (out.head hne).head = h) ∧
        ((out.map Clow.len).sum = ((c0 :: rest).map Clow.len).sum) ∧
        (out.flatMap Clow.edges).Perm ((c0 :: rest).flatMap Clow.edges) ∧
        (∀ (R : Type) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
          ValidClowSeq.evalTerm A out = - ValidClowSeq.evalTerm A (c0 :: rest)) ∧
        toggleClows out = c0 :: rest) := by
  intro revPref rem
  induction rem generalizing revPref with
  | nil =>
      intro hnd_rp hdisj_rp hgt_rp _
      dsimp only [toggleHeadAux]
      have hfull_nd : (({ head := h, tail := revPref.reverse ++ [] : Clow n }.verts ++
          rest.flatMap Clow.verts)).Nodup := by
        simp only [Clow.verts, List.append_nil, List.cons_append, List.nodup_cons, List.mem_append]
        refine ⟨?_, ?_⟩
        · rintro (hm1 | hm2)
          · have := hgt_rp h (List.mem_reverse.mp hm1); omega
          · rw [List.mem_flatMap] at hm2
            rcases hm2 with ⟨cp, hcp, hmc⟩
            have hbd := (hrest_bound cp hcp).1
            have hcv := (hrest_bound cp hcp).2
            rcases List.mem_cons.mp hmc with rfl | hmc'
            · omega
            · have := hcv h hmc'; omega
        · rw [List.nodup_append]
          refine ⟨List.nodup_reverse.mpr hnd_rp, hrest_nd, fun a ha b hb heq => ?_⟩
          subst heq
          exact hdisj_rp a (List.mem_reverse.mp ha) hb
      refine ⟨fun _ => by simp, fun hbad => absurd hfull_nd hbad⟩
  | cons v rem ih =>
      intro hnd_rp hdisj_rp hgt_rp hgt_rem
      have hv_gt : h.val < v.val := hgt_rem v List.mem_cons_self
      have hrem_gt : ∀ z ∈ rem, h.val < z.val := fun z hz => hgt_rem z (List.mem_cons_of_mem v hz)
      dsimp only [toggleHeadAux]
      by_cases hv_rp : v ∈ revPref
      · -- Case A: internal cycle `v ∈ revPref`
        simp only [hv_rp, ↓reduceIte]
        have hbad_not : ¬ (({ head := h, tail := revPref.reverse ++ v :: rem : Clow n }.verts ++
            rest.flatMap Clow.verts)).Nodup := by
          intro hnd
          have hv1 : v ∈ revPref.reverse := List.mem_reverse.mpr hv_rp
          have hsub : (revPref.reverse ++ v :: rem).Nodup := by
            have := (List.nodup_cons.mp (List.nodup_append.mp hnd).1).2; exact this
          have hdisj_sub := (List.nodup_append.mp hsub).2.2 v hv1 v List.mem_cons_self
          exact hdisj_sub rfl
        refine ⟨fun hgood => absurd hgood hbad_not, fun _ => ?_⟩
        have hsp := splitAtRev_spec v revPref hv_rp hnd_rp
        set p := splitAtRev v revPref
        rcases hsp with ⟨hc_ne, hhd, hrev_eq, hnd_cyc, hmem_cyc, hmem_pref⟩
        cases hcyc : p.1.reverse with
        | nil =>
            exfalso; exact hc_ne (List.reverse_eq_nil_iff.mp hcyc)
        | cons x xs =>
            have hx_eq : x = v := by
              have h1 := hhd
              rw [hcyc, List.head?_cons] at h1
              exact Option.some.inj h1
            subst x
            have hnd_vxs : (v :: xs).Nodup := hcyc ▸ hnd_cyc
            have hmin := listToMinClow_spec v xs hnd_vxs
            rcases hmin with ⟨⟨k_rot, hk_rot, hrot_eq⟩, hcNew_val, hcNew_nd, hcNew_le, hcNew_perm_v,
              hcNew_perm_e⟩
            set cNew := listToMinClow v xs
            set c1 : Clow n := ⟨h, p.2.reverse ++ v :: rem⟩
            set rest' := insertClowSorted cNew rest
            have hcNew_disj : ∀ z ∈ cNew.verts, z ∉ rest.flatMap Clow.verts := by
              intro z hz hzr
              have hz_vxs : z ∈ v :: xs := hcNew_perm_v.mem_iff.mp hz
              have hz_cyc : z ∈ p.1 := by rw [← List.mem_reverse, hcyc]; exact hz_vxs
              exact hdisj_rp z (hmem_cyc z hz_cyc) hzr
            have hcNew_gt : h.val < cNew.head.val := by
              have hmem : cNew.head ∈ p.1 := by
                rw [← List.mem_reverse, hcyc]
                exact hcNew_perm_v.mem_iff.mp List.mem_cons_self
              exact hgt_rp cNew.head (hmem_cyc cNew.head hmem)
            have hrest'_nd : (rest'.flatMap Clow.verts).Nodup := by
              have hperm_r : rest'.Perm (cNew :: rest) := insertClowSorted_perm cNew rest
              have hperm_flat : (rest'.flatMap Clow.verts).Perm (cNew.verts ++ rest.flatMap Clow.verts) :=
                (perm_flatMap_right Clow.verts hperm_r).trans (by simp [List.flatMap_cons])
              rw [hperm_flat.nodup_iff, List.nodup_append]
              exact ⟨hcNew_nd, hrest_nd, fun a ha b hb heq => hcNew_disj a ha (heq ▸ hb)⟩
            have hrest'_sorted : (rest'.map (·.head.val)).Pairwise (· < ·) := by
              refine insertClowSorted_sorted cNew rest hrest_sorted fun y hy heq => ?_
              have hmem_flat : cNew.head ∈ rest.flatMap Clow.verts :=
                List.mem_flatMap.mpr ⟨y, hy, Fin.ext heq ▸ List.mem_cons_self⟩
              exact hcNew_disj cNew.head List.mem_cons_self hmem_flat
            have hc1_val : c1.Valid := by
              intro z hz
              rcases List.mem_append.mp hz with hz1 | hz2
              · exact hgt_rp z (hmem_pref z (List.mem_reverse.mp hz1))
              · exact hgt_rem z hz2
            have hlen_eq : ((c1 :: rest').map Clow.len).sum =
                (((⟨h, revPref.reverse ++ v :: rem⟩ : Clow n) :: rest).map Clow.len).sum := by
              have hp_r : (rest'.map Clow.len).sum = ((cNew :: rest).map Clow.len).sum :=
                ((insertClowSorted_perm cNew rest).map Clow.len).sum_eq
              simp only [List.map_cons, List.sum_cons, Clow.len] at hp_r ⊢
              have hcNew_len : cNew.tail.length = xs.length := by
                have hpl : cNew.verts.length = (v :: xs).length := hcNew_perm_v.length_eq
                simpa [Clow.verts] using hpl
              have hrev_len : revPref.length = p.2.length + (v :: xs).length := by
                have h1 := congrArg List.length hrev_eq
                have h2 := congrArg List.length hcyc
                have hp1 : (splitAtRev v revPref).1.length = p.1.length := rfl
                have hp2 : (splitAtRev v revPref).2.length = p.2.length := rfl
                simp only [List.length_reverse, List.length_append, hp1, hp2] at h1
                simp only [List.length_reverse, List.length_cons] at h2 ⊢
                omega
              have hc1_len : c1.tail.length = p.2.length + 1 + rem.length := by
                simp [c1, List.length_append, List.length_reverse]
                omega
              rw [hc1_len]
              simp only [hp_r, hcNew_len, List.length_append, List.length_reverse, List.length_cons] at hrev_len ⊢
              omega
            have hedge_perm : ((c1 :: rest').flatMap Clow.edges).Perm
                (((⟨h, revPref.reverse ++ v :: rem⟩ : Clow n) :: rest).flatMap Clow.edges) := by
              have hp_e : (rest'.flatMap Clow.edges).Perm ((cNew :: rest).flatMap Clow.edges) :=
                perm_flatMap_right Clow.edges (insertClowSorted_perm cNew rest)
              have hsp_e := clow_split_edges_perm h v p.2.reverse xs rem
              dsimp only at hsp_e
              have hrev_app : revPref.reverse = p.2.reverse ++ (v :: xs) := by rw [hrev_eq, hcyc]
              simp only [List.flatMap_cons]
              have s1 : (c1.edges ++ rest'.flatMap Clow.edges).Perm
                  (c1.edges ++ (cNew.edges ++ rest.flatMap Clow.edges)) :=
                List.Perm.append_left _ hp_e
              have s2 : (c1.edges ++ (cNew.edges ++ rest.flatMap Clow.edges)).Perm
                  ((c1.edges ++ (v :: xs).zip (xs ++ [v])) ++ rest.flatMap Clow.edges) := by
                rw [← List.append_assoc]
                exact List.Perm.append_right _ (List.Perm.append_left _ hcNew_perm_e)
              have s3 : ((c1.edges ++ (v :: xs).zip (xs ++ [v])) ++ rest.flatMap Clow.edges).Perm
                  ({ head := h, tail := revPref.reverse ++ v :: rem : Clow n }.edges ++
                    rest.flatMap Clow.edges) := by
                rw [show ({ head := h, tail := revPref.reverse ++ v :: rem } : Clow n) =
                    { head := h, tail := p.2.reverse ++ v :: xs ++ v :: rem } from by
                  rw [hrev_app, List.append_assoc]]
                dsimp only [c1]
                exact List.Perm.append_right _ hsp_e.symm
              exact (s1.trans s2).trans s3
            have hne_len : (c1 :: rest') ≠ ({ head := h, tail := revPref.reverse ++ v :: rem } :: rest) := by
              intro heq
              have := congrArg List.length heq
              have hp_l : rest'.length = (cNew :: rest).length := (insertClowSorted_perm cNew rest).length_eq
              simp only [List.length_cons] at this hp_l
              omega
            have heval_neg : ∀ (R : Type) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
                ValidClowSeq.evalTerm A (c1 :: rest') =
                - ValidClowSeq.evalTerm A ({ head := h, tail := revPref.reverse ++ v :: rem } :: rest) := by
              intro R _ A
              unfold ValidClowSeq.evalTerm
              have hcNew_len : cNew.tail.length = xs.length := by
                have hpl : cNew.verts.length = (v :: xs).length := hcNew_perm_v.length_eq
                simpa [Clow.verts] using hpl
              have hrev_len : revPref.length = p.2.length + xs.length + 1 := by
                have h1 := congrArg List.length hrev_eq
                have h2 := congrArg List.length hcyc
                have hp1 : (splitAtRev v revPref).1.length = p.1.length := rfl
                have hp2 : (splitAtRev v revPref).2.length = p.2.length := rfl
                simp only [List.length_reverse, List.length_append, hp1, hp2] at h1
                simp only [List.length_reverse, List.length_cons] at h2
                omega
              have hprod_e : ∀ (cs1 cs2 : List (Clow n)),
                  (cs1.flatMap Clow.edges).Perm (cs2.flatMap Clow.edges) →
                  (cs1.map fun c => (c.edges.map fun e => A e.1 e.2).prod).prod =
                  (cs2.map fun c => (c.edges.map fun e => A e.1 e.2).prod).prod := by
                intro cs1 cs2 hperm
                have h1 : ∀ cs : List (Clow n),
                    (cs.map fun c => (c.edges.map fun e => A e.1 e.2).prod).prod =
                    ((cs.flatMap Clow.edges).map fun e => A e.1 e.2).prod := by
                  intro cs; induction cs with
                  | nil => simp
                  | cons y ys ihy => simp [List.flatMap_cons, List.map_append, List.prod_append, ihy]
                rw [h1 cs1, h1 cs2]
                exact (hperm.map _).prod_eq
              have hsign_eq : (-1 : R) ^ c1.tail.length * (-1 : R) ^ cNew.tail.length =
                  - ((-1 : R) ^ (revPref.reverse ++ v :: rem).length) := by
                have hc1_len : c1.tail.length = p.2.length + 1 + rem.length := by
                  simp [c1, List.length_append, List.length_reverse]; omega
                have horig_len : (revPref.reverse ++ v :: rem).length =
                    p.2.length + xs.length + 1 + 1 + rem.length := by
                  simp [List.length_append, List.length_reverse, hrev_len]; omega
                rw [hc1_len, hcNew_len, horig_len, ← pow_add]
                rw [show (p.2.length + xs.length + 1 + 1 + rem.length) =
                    (p.2.length + 1 + rem.length + xs.length) + 1 by omega, pow_succ]
                ring
              have hsplit_prod : ∀ cs : List (Clow n),
                  (cs.map (Clow.evalTerm A)).prod =
                  (cs.map fun c => (-1 : R) ^ c.tail.length).prod *
                  (cs.map fun c => (c.edges.map fun e => A e.1 e.2).prod).prod := by
                intro cs; induction cs with
                | nil => simp
                | cons y ys ihy => simp [Clow.evalTerm, ihy]; ring
              rw [hsplit_prod (c1 :: rest'), hsplit_prod ({ head := h, tail := revPref.reverse ++ v :: rem } :: rest)]
              rw [hprod_e _ _ hedge_perm]
              have hp_s : (rest'.map fun c => (-1 : R) ^ c.tail.length).prod =
                  ((cNew :: rest).map fun c => (-1 : R) ^ c.tail.length).prod :=
                ((insertClowSorted_perm cNew rest).map _).prod_eq
              simp only [List.map_cons, List.prod_cons, hp_s]
              rw [← mul_assoc ((-1 : R) ^ c1.tail.length), hsign_eq]
              ring
            -- Now prove `toggleClows (c1 :: rest') = c0 :: rest`!
            have htoggle_back : toggleClows (c1 :: rest') =
                { head := h, tail := revPref.reverse ++ v :: rem } :: rest := by
              dsimp only [toggleClows]
              have hnd_bool : nodupBool (rest'.flatMap Clow.verts) = true :=
                (nodupBool_eq_true_iff _).mpr hrest'_nd
              simp only [hnd_bool, ↓reduceIte]
              -- Prove `toggleHeadAux` walks through `p.2.reverse` cleanly (no hits) and hits `v ∈ rest'`!
              have hwalk : ∀ (accP : List (Fin n)) (todoP : List (Fin n)),
                  accP.reverse ++ todoP = p.2.reverse →
                  (∀ z ∈ accP, z ∉ p.1) →
                  toggleHeadAux h rest' (rest'.flatMap Clow.verts) accP (todoP ++ v :: rem) =
                  { head := h, tail := revPref.reverse ++ v :: rem } :: rest := by
                intro accP todoP
                induction todoP generalizing accP with
                | nil =>
                    intro hacc _
                    rw [List.append_nil] at hacc
                    rw [List.nil_append]
                    dsimp only [toggleHeadAux]
                    have hv_not_acc : v ∉ accP := by
                      intro hva
                      have hvr : v ∈ p.2.reverse := by rw [← hacc]; exact List.mem_reverse.mpr hva
                      rw [List.mem_reverse] at hvr
                      have hsub : (p.2.reverse ++ p.1.reverse).Nodup := hrev_eq ▸ List.nodup_reverse.mpr hnd_rp
                      exact (List.nodup_append.mp hsub).2.2 v (List.mem_reverse.mpr hvr) v
                        (by rw [hcyc]; exact List.mem_cons_self) rfl
                    have hv_in_r' : v ∈ rest'.flatMap Clow.verts := by
                      rw [List.mem_flatMap]
                      exact ⟨cNew, (insertClowSorted_perm cNew rest).mem_iff.mpr List.mem_cons_self,
                        hcNew_perm_v.mem_iff.mpr List.mem_cons_self⟩
                    simp only [hv_not_acc, ↓reduceIte, hv_in_r']
                    have hdisj_cNew : ∀ x ∈ rest, v ∉ x.verts := fun x hx hvx =>
                      hcNew_disj v (hcNew_perm_v.mem_iff.mpr List.mem_cons_self)
                        (List.mem_flatMap.mpr ⟨x, hx, hvx⟩)
                    have hex := insertClowSorted_extract cNew rest v
                      (hcNew_perm_v.mem_iff.mpr List.mem_cons_self) hdisj_cNew
                    rw [hex]
                    dsimp only
                    have hfind := findIdxEq_spec v cNew.verts (hcNew_perm_v.mem_iff.mpr List.mem_cons_self)
                    rcases hfind with ⟨hk_find, rotT, hrot_v⟩
                    have hcNew_rot_eq : rotateAt cNew.verts (findIdxEq v cNew.verts) = v :: xs := by
                      have hk_find_le : findIdxEq v cNew.verts ≤ (v :: xs).length := by
                        rw [← hcNew_perm_v.length_eq]; exact Nat.le_of_lt hk_find
                      have hcomp : rotateAt cNew.verts (findIdxEq v cNew.verts) =
                          rotateAt (rotateAt (v :: xs) k_rot) (findIdxEq v cNew.verts) := by
                        rw [hrot_eq]
                      rw [rotateAt_rotateAt (v :: xs) (Nat.le_of_lt hk_rot) hk_find_le] at hcomp
                      by_cases hsum : k_rot + findIdxEq v cNew.verts ≤ (v :: xs).length
                      · simp only [hsum, ↓reduceIte] at hcomp
                        exact rotateAt_unique_of_head hnd_vxs (k_rot + findIdxEq v cNew.verts)
                          v xs rotT rfl hcomp hrot_v
                      · simp only [hsum, ↓reduceIte] at hcomp
                        exact rotateAt_unique_of_head hnd_vxs
                          (k_rot + findIdxEq v cNew.verts - (v :: xs).length)
                          v xs rotT rfl hcomp hrot_v
                    rw [hcNew_rot_eq]
                    simp only [hacc]
                    rw [show p.2.reverse ++ v :: xs ++ v :: rem =
                        (splitAtRev v revPref).2.reverse ++ (splitAtRev v revPref).1.reverse ++ v :: rem from by
                      change p.2.reverse ++ v :: xs ++ v :: rem = p.2.reverse ++ p.1.reverse ++ v :: rem
                      rw [← hcyc]]
                    rw [← hrev_eq]
                | cons y ys ihy =>
                    intro hacc hdisj_acc
                    rw [List.cons_append]
                    dsimp only [toggleHeadAux]
                    have hy_p2 : y ∈ p.2 := by
                      have : y ∈ p.2.reverse := hacc ▸ List.mem_append.mpr (Or.inr List.mem_cons_self)
                      exact List.mem_reverse.mp this
                    have hy_not_acc : y ∉ accP := by
                      intro hya
                      have hsub : (accP.reverse ++ y :: ys).Nodup := by
                        rw [hacc]
                        have h1 : (p.2.reverse ++ p.1.reverse).Nodup := hrev_eq ▸ List.nodup_reverse.mpr hnd_rp
                        exact (List.nodup_append.mp h1).1
                      exact (List.nodup_append.mp hsub).2.2 y (List.mem_reverse.mpr hya) y List.mem_cons_self rfl
                    have hy_not_r' : y ∉ rest'.flatMap Clow.verts := by
                      intro hyr
                      have hperm_flat : (rest'.flatMap Clow.verts).Perm (cNew.verts ++ rest.flatMap Clow.verts) :=
                        (perm_flatMap_right Clow.verts (insertClowSorted_perm cNew rest)).trans
                          (by simp [List.flatMap_cons])
                      rcases List.mem_append.mp (hperm_flat.mem_iff.mp hyr) with hyc | hyrest
                      · have hy_cyc : y ∈ p.1 := by rw [← List.mem_reverse, hcyc]; exact hcNew_perm_v.mem_iff.mp hyc
                        have hsub : (p.2.reverse ++ p.1.reverse).Nodup := hrev_eq ▸ List.nodup_reverse.mpr hnd_rp
                        exact (List.nodup_append.mp hsub).2.2 y (List.mem_reverse.mpr hy_p2) y
                          (List.mem_reverse.mpr hy_cyc) rfl
                      · exact hdisj_rp y (hmem_pref y hy_p2) hyrest
                    simp only [hy_not_acc, ↓reduceIte, hy_not_r']
                    refine ihy (y :: accP) (by simp [← hacc]) fun z hz => ?_
                    rcases List.mem_cons.mp hz with rfl | hz'
                    · intro hzp
                      have hsub : (p.2.reverse ++ p.1.reverse).Nodup := hrev_eq ▸ List.nodup_reverse.mpr hnd_rp
                      exact (List.nodup_append.mp hsub).2.2 z (List.mem_reverse.mpr hy_p2) z
                        (List.mem_reverse.mpr hzp) rfl
                    · exact hdisj_acc z hz'
              exact hwalk [] p.2.reverse rfl (fun _ h => nomatch h)
            refine ⟨hne_len, ?_, ?_, ⟨List.cons_ne_nil _ _, rfl⟩, hlen_eq, hedge_perm, heval_neg, htoggle_back⟩
            · simp only [List.map_cons, List.pairwise_cons]
              refine ⟨fun b hb => ?_, hrest'_sorted⟩
              have hb' := ((insertClowSorted_perm cNew rest).map (·.head.val)).mem_iff.mp hb
              rcases List.mem_cons.mp hb' with rfl | hbrest
              · exact hcNew_gt
              · rcases List.mem_map.mp hbrest with ⟨x, hx, rfl⟩
                exact (hrest_bound x hx).1
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact ⟨hc1_val, le_refl _⟩
              · have hx'' := (insertClowSorted_perm cNew rest).mem_iff.mp hx'
                rcases List.mem_cons.mp hx'' with rfl | hx_r
                · exact ⟨hcNew_val, Nat.le_of_lt hcNew_gt⟩
                · exact ⟨(hrest_bound x hx_r).2, Nat.le_of_lt (hrest_bound x hx_r).1⟩
      · by_cases hv_rest : v ∈ rest.flatMap Clow.verts
        · -- Case B: splice cycle `v ∈ rest.flatMap Clow.verts`
          simp only [hv_rp, hv_rest, ↓reduceIte]
          have hbad_not : ¬ (({ head := h, tail := revPref.reverse ++ v :: rem : Clow n }.verts ++
              rest.flatMap Clow.verts)).Nodup := by
            intro hnd
            exact (List.nodup_append.mp hnd).2.2 v
              (List.mem_cons_of_mem h (List.mem_append.mpr (Or.inr List.mem_cons_self)))
              v hv_rest rfl
          refine ⟨fun hgood => absurd hgood hbad_not, fun _ => ?_⟩
          cases hex : extractClowContaining v rest with
          | none =>
              exfalso; exact extractClowContaining_none v rest hex hv_rest
          | some pair =>
              rcases pair with ⟨cp, rest'⟩
              have hex_sp := extractClowContaining_some v rest cp rest' hex
              rcases hex_sp with ⟨hv_cp, hperm_cp⟩
              have hcp_mem : cp ∈ rest := hperm_cp.mem_iff.mpr List.mem_cons_self
              have hcp_bound := (hrest_bound cp hcp_mem).1
              have hcp_val := (hrest_bound cp hcp_mem).2
              have hcp_nd : cp.verts.Nodup := by
                have hpf : (rest.flatMap Clow.verts).Perm (cp.verts ++ rest'.flatMap Clow.verts) :=
                  (perm_flatMap_right Clow.verts hperm_cp).trans (by simp [List.flatMap_cons])
                exact (List.nodup_append.mp (hpf.nodup_iff.mp hrest_nd)).1
              have hrest'_nd : (rest'.flatMap Clow.verts).Nodup := by
                have hpf : (rest.flatMap Clow.verts).Perm (cp.verts ++ rest'.flatMap Clow.verts) :=
                  (perm_flatMap_right Clow.verts hperm_cp).trans (by simp [List.flatMap_cons])
                exact (List.nodup_append.mp (hpf.nodup_iff.mp hrest_nd)).2.1
              have hcp_disj : ∀ z ∈ cp.verts, z ∉ rest'.flatMap Clow.verts := by
                intro z hz hzr
                have hpf : (rest.flatMap Clow.verts).Perm (cp.verts ++ rest'.flatMap Clow.verts) :=
                  (perm_flatMap_right Clow.verts hperm_cp).trans (by simp [List.flatMap_cons])
                exact (List.nodup_append.mp (hpf.nodup_iff.mp hrest_nd)).2.2 z hz z hzr rfl
              have hfind := findIdxEq_spec v cp.verts hv_cp
              rcases hfind with ⟨hk_cp, rotT, hrot_v⟩
              dsimp only
              simp only [hrot_v]
              set c1 : Clow n := ⟨h, revPref.reverse ++ v :: rotT ++ v :: rem⟩
              have hrot_perm_v : (v :: rotT).Perm cp.verts :=
                hrot_v ▸ rotateAt_perm cp.verts (findIdxEq v cp.verts)
              have hrot_perm_e := rotateAt_edges_perm cp.head cp.tail (findIdxEq v cp.verts)
              dsimp only at hrot_perm_e
              change match rotateAt cp.verts (findIdxEq v cp.verts) with | [] => True | rh :: rt => _ at hrot_perm_e
              rw [hrot_v] at hrot_perm_e
              have hc1_val : c1.Valid := by
                intro z hz
                rcases List.mem_append.mp hz with hz1 | hz4
                · rcases List.mem_append.mp hz1 with hz1' | hz3
                  · exact hgt_rp z (List.mem_reverse.mp hz1')
                  · have hz_cp : z ∈ cp.verts := hrot_perm_v.mem_iff.mp hz3
                    rcases List.mem_cons.mp hz_cp with rfl | hz_t
                    · exact hcp_bound
                    · exact Nat.lt_trans hcp_bound (hcp_val z hz_t)
                · exact hgt_rem z hz4
              have hrest'_sorted : (rest'.map (·.head.val)).Pairwise (· < ·) := by
                have hsub : rest'.Sublist rest := by
                  rw [← insertClowSorted_drop_of_extract cp rest rest' v hrest_sorted hex]
                  exact insertClowSorted_sublist cp rest'
                exact hrest_sorted.sublist (hsub.map _)
              have hlen_eq : ((c1 :: rest').map Clow.len).sum =
                  (((⟨h, revPref.reverse ++ v :: rem⟩ : Clow n) :: rest).map Clow.len).sum := by
                have hp_r : (rest.map Clow.len).sum = ((cp :: rest').map Clow.len).sum :=
                  (hperm_cp.map Clow.len).sum_eq
                have hlen_rot : (v :: rotT).length = cp.verts.length := hrot_perm_v.length_eq
                simp only [List.map_cons, List.sum_cons, Clow.len, Clow.verts, List.length_cons] at hp_r hlen_rot ⊢
                simp only [c1, List.length_append, List.length_cons]
                omega
              have hedge_perm : ((c1 :: rest').flatMap Clow.edges).Perm
                  (((⟨h, revPref.reverse ++ v :: rem⟩ : Clow n) :: rest).flatMap Clow.edges) := by
                have hp_e : (rest.flatMap Clow.edges).Perm ((cp :: rest').flatMap Clow.edges) :=
                  perm_flatMap_right Clow.edges hperm_cp
                have hsp_e := clow_split_edges_perm h v revPref.reverse rotT rem
                dsimp only at hsp_e
                simp only [List.flatMap_cons]
                have s1 : (c1.edges ++ rest'.flatMap Clow.edges).Perm
                    (({ head := h, tail := revPref.reverse ++ v :: rem } : Clow n).edges ++
                      ((Clow.mk v rotT).edges ++ rest'.flatMap Clow.edges)) := by
                  rw [← List.append_assoc]
                  exact List.Perm.append_right _ hsp_e
                have s2 : (({ head := h, tail := revPref.reverse ++ v :: rem } : Clow n).edges ++
                      ((Clow.mk v rotT).edges ++ rest'.flatMap Clow.edges)).Perm
                    (({ head := h, tail := revPref.reverse ++ v :: rem } : Clow n).edges ++
                      (cp.edges ++ rest'.flatMap Clow.edges)) :=
                  List.Perm.append_left _ (List.Perm.append_right _ hrot_perm_e)
                have s3 : (({ head := h, tail := revPref.reverse ++ v :: rem } : Clow n).edges ++
                      (cp.edges ++ rest'.flatMap Clow.edges)).Perm
                    (({ head := h, tail := revPref.reverse ++ v :: rem } : Clow n).edges ++
                      rest.flatMap Clow.edges) :=
                  List.Perm.append_left _ hp_e.symm
                exact (s1.trans s2).trans s3
              have hne_len : (c1 :: rest') ≠ ({ head := h, tail := revPref.reverse ++ v :: rem } :: rest) := by
                intro heq
                have := congrArg List.length heq
                have hp_l : rest.length = (cp :: rest').length := hperm_cp.length_eq
                simp only [List.length_cons] at this hp_l
                omega
              have heval_neg : ∀ (R : Type) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
                  ValidClowSeq.evalTerm A (c1 :: rest') =
                  - ValidClowSeq.evalTerm A ({ head := h, tail := revPref.reverse ++ v :: rem } :: rest) := by
                intro R _ A
                unfold ValidClowSeq.evalTerm
                have hprod_e : ∀ (cs1 cs2 : List (Clow n)),
                    (cs1.flatMap Clow.edges).Perm (cs2.flatMap Clow.edges) →
                    (cs1.map fun c => (c.edges.map fun e => A e.1 e.2).prod).prod =
                    (cs2.map fun c => (c.edges.map fun e => A e.1 e.2).prod).prod := by
                  intro cs1 cs2 hperm
                  have h1 : ∀ cs : List (Clow n),
                      (cs.map fun c => (c.edges.map fun e => A e.1 e.2).prod).prod =
                      ((cs.flatMap Clow.edges).map fun e => A e.1 e.2).prod := by
                    intro cs; induction cs with
                    | nil => simp
                    | cons y ys ihy => simp [List.flatMap_cons, List.map_append, List.prod_append, ihy]
                  rw [h1 cs1, h1 cs2]
                  exact (hperm.map _).prod_eq
                have hsplit_prod : ∀ cs : List (Clow n),
                    (cs.map (Clow.evalTerm A)).prod =
                    (cs.map fun c => (-1 : R) ^ c.tail.length).prod *
                    (cs.map fun c => (c.edges.map fun e => A e.1 e.2).prod).prod := by
                  intro cs; induction cs with
                  | nil => simp
                  | cons y ys ihy => simp [Clow.evalTerm, ihy]; ring
                rw [hsplit_prod (c1 :: rest'), hsplit_prod ({ head := h, tail := revPref.reverse ++ v :: rem } :: rest)]
                rw [hprod_e _ _ hedge_perm]
                have hp_s : (rest.map fun c => (-1 : R) ^ c.tail.length).prod =
                    ((cp :: rest').map fun c => (-1 : R) ^ c.tail.length).prod :=
                  (hperm_cp.map _).prod_eq
                have hlen_rot : rotT.length = cp.tail.length := by
                  have := hrot_perm_v.length_eq
                  simpa [Clow.verts] using this
                have hsign_eq : (-1 : R) ^ c1.tail.length =
                    - ((-1 : R) ^ (revPref.reverse ++ v :: rem).length * (-1 : R) ^ cp.tail.length) := by
                  have hc1_len : c1.tail.length =
                      (revPref.reverse ++ v :: rem).length + cp.tail.length + 1 := by
                    simp [c1, List.length_append, List.length_cons, hlen_rot]; omega
                  rw [hc1_len, pow_succ, pow_add]
                  ring
                simp only [List.map_cons, List.prod_cons, hp_s, hsign_eq]
                ring
              have htoggle_back : toggleClows (c1 :: rest') =
                  { head := h, tail := revPref.reverse ++ v :: rem } :: rest := by
                dsimp only [toggleClows]
                have hnd_bool : nodupBool (rest'.flatMap Clow.verts) = true :=
                  (nodupBool_eq_true_iff _).mpr hrest'_nd
                simp only [hnd_bool, ↓reduceIte]
                have hwalk1 : ∀ (accP todoP : List (Fin n)),
                    accP.reverse ++ todoP = revPref.reverse →
                    toggleHeadAux h rest' (rest'.flatMap Clow.verts) accP (todoP ++ (v :: rotT ++ v :: rem)) =
                    toggleHeadAux h rest' (rest'.flatMap Clow.verts) (todoP.reverse ++ accP)
                        (v :: rotT ++ v :: rem) := by
                  intro accP todoP
                  induction todoP generalizing accP with
                  | nil =>
                      intro _; simp
                  | cons y ys ihy =>
                      intro hacc
                      rw [List.cons_append]
                      dsimp only [toggleHeadAux]
                      have hy_rp : y ∈ revPref := by
                        have : y ∈ revPref.reverse := hacc ▸ List.mem_append.mpr (Or.inr List.mem_cons_self)
                        exact List.mem_reverse.mp this
                      have hy_not_acc : y ∉ accP := by
                        intro hya
                        have hsub : (accP.reverse ++ y :: ys).Nodup := hacc ▸ List.nodup_reverse.mpr hnd_rp
                        exact (List.nodup_append.mp hsub).2.2 y (List.mem_reverse.mpr hya) y List.mem_cons_self rfl
                      have hy_not_r' : y ∉ rest'.flatMap Clow.verts := by
                        intro hyr
                        have hyr_full : y ∈ rest.flatMap Clow.verts := by
                          have hpf : (rest.flatMap Clow.verts).Perm (cp.verts ++ rest'.flatMap Clow.verts) :=
                            (perm_flatMap_right Clow.verts hperm_cp).trans (by simp [List.flatMap_cons])
                          exact hpf.mem_iff.mpr (List.mem_append.mpr (Or.inr hyr))
                        exact hdisj_rp y hy_rp hyr_full
                      simp only [hy_not_acc, ↓reduceIte, hy_not_r']
                      rw [ihy (y :: accP) (by simp [← hacc])]
                      simp [List.reverse_cons]
                have hwalk2 : ∀ (accR todoR : List (Fin n)),
                    accR.reverse ++ todoR = v :: rotT →
                    toggleHeadAux h rest' (rest'.flatMap Clow.verts) (accR ++ revPref) (todoR ++ v :: rem) =
                    { head := h, tail := revPref.reverse ++ v :: rem } :: insertClowSorted cp rest' := by
                  intro accR todoR
                  induction todoR generalizing accR with
                  | nil =>
                      intro hacc
                      rw [List.append_nil] at hacc
                      rw [List.nil_append]
                      dsimp only [toggleHeadAux]
                      have hv_acc : v ∈ accR ++ revPref := by
                        apply List.mem_append.mpr; left
                        rw [← List.mem_reverse, hacc]
                        exact List.mem_cons_self
                      simp only [hv_acc, ↓reduceIte]
                      have hacc_eq : accR = rotT.reverse ++ [v] := by
                        have := congrArg List.reverse hacc
                        simpa using this
                      have hv_not_rotT : v ∉ rotT.reverse := by
                        intro hvr
                        have hnd_vr : (v :: rotT).Nodup := hrot_perm_v.nodup_iff.mpr hcp_nd
                        exact (List.nodup_cons.mp hnd_vr).1 (List.mem_reverse.mp hvr)
                      have hsplit_eq : splitAtRev v (accR ++ revPref) = (rotT.reverse ++ [v], revPref) := by
                        rw [hacc_eq, List.append_assoc, List.singleton_append]
                        exact splitAtRev_append_of_not_mem v rotT.reverse revPref hv_not_rotT
                      rw [hsplit_eq]
                      dsimp only
                      simp only [List.reverse_append, List.reverse_singleton, List.reverse_reverse,
                        List.singleton_append]
                      have hmin_eq : listToMinClow v rotT = cp :=
                        listToMinClow_eq_of_cyclic cp hcp_val hcp_nd (findIdxEq v cp.verts)
                          (Nat.le_of_lt hk_cp) v rotT hrot_v
                      rw [hmin_eq]
                  | cons y ys ihy =>
                      intro hacc
                      rw [List.cons_append]
                      dsimp only [toggleHeadAux]
                      have hy_cp : y ∈ cp.verts := by
                        have : y ∈ v :: rotT := hacc ▸ List.mem_append.mpr (Or.inr List.mem_cons_self)
                        exact hrot_perm_v.mem_iff.mp this
                      have hy_not_acc : y ∉ accR ++ revPref := by
                        intro hya
                        rcases List.mem_append.mp hya with ha | hr
                        · have hnd_vr : (accR.reverse ++ y :: ys).Nodup := by
                            rw [hacc]; exact hrot_perm_v.nodup_iff.mpr hcp_nd
                          exact (List.nodup_append.mp hnd_vr).2.2 y (List.mem_reverse.mpr ha) y
                            List.mem_cons_self rfl
                        · exact hdisj_rp y hr (List.mem_flatMap.mpr ⟨cp, hcp_mem, hy_cp⟩)
                      have hy_not_r' : y ∉ rest'.flatMap Clow.verts := hcp_disj y hy_cp
                      simp only [hy_not_acc, ↓reduceIte, hy_not_r']
                      have := ihy (y :: accR) (by simp [← hacc])
                      simpa [List.cons_append] using this
                dsimp only [c1]
                rw [List.append_assoc revPref.reverse (v :: rotT) (v :: rem)]
                rw [hwalk1 [] revPref.reverse rfl, List.reverse_reverse, List.append_nil]
                have := hwalk2 [] (v :: rotT) rfl
                rw [List.nil_append] at this
                rw [this, insertClowSorted_drop_of_extract cp rest rest' v hrest_sorted hex]
              refine ⟨hne_len, ?_, ?_, ⟨List.cons_ne_nil _ _, rfl⟩, hlen_eq, hedge_perm, heval_neg, htoggle_back⟩
              · simp only [List.map_cons, List.pairwise_cons]
                refine ⟨fun b hb => ?_, hrest'_sorted⟩
                rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
                have hx_r : x ∈ rest := hperm_cp.mem_iff.mpr (List.mem_cons_of_mem cp hx)
                exact (hrest_bound x hx_r).1
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact ⟨hc1_val, le_refl _⟩
                · have hx_r : x ∈ rest := hperm_cp.mem_iff.mpr (List.mem_cons_of_mem cp hx')
                  exact ⟨(hrest_bound x hx_r).2, Nat.le_of_lt (hrest_bound x hx_r).1⟩
        · -- Advance step: `v ∉ revPref ∧ v ∉ rest.flatMap Clow.verts`
          simp only [hv_rp, hv_rest, ↓reduceIte]
          have hnd_next : (v :: revPref).Nodup := List.nodup_cons.mpr ⟨hv_rp, hnd_rp⟩
          have hdisj_next : ∀ z ∈ v :: revPref, z ∉ rest.flatMap Clow.verts := by
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hv_rest
            · exact hdisj_rp z hz'
          have hgt_next : ∀ z ∈ v :: revPref, h.val < z.val := by
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hv_gt
            · exact hgt_rp z hz'
          have hstep := ih (v :: revPref) hnd_next hdisj_next hgt_next hrem_gt
          have htail_eq : (v :: revPref).reverse ++ rem = revPref.reverse ++ v :: rem := by
            simp [List.reverse_cons]
          have hstep' : ((({ head := h, tail := (v :: revPref).reverse ++ rem } : Clow n).verts ++
                rest.flatMap Clow.verts).Nodup →
                toggleHeadAux h rest (rest.flatMap Clow.verts) (v :: revPref) rem =
                { head := h, tail := (v :: revPref).reverse ++ rem } :: rest) ∧
              (¬ (({ head := h, tail := (v :: revPref).reverse ++ rem } : Clow n).verts ++
                rest.flatMap Clow.verts).Nodup →
                toggleHeadAux h rest (rest.flatMap Clow.verts) (v :: revPref) rem ≠
                  { head := h, tail := (v :: revPref).reverse ++ rem } :: rest ∧
                ((toggleHeadAux h rest (rest.flatMap Clow.verts) (v :: revPref) rem).map
                  (·.head.val)).Pairwise (· < ·) ∧
                (∀ x ∈ toggleHeadAux h rest (rest.flatMap Clow.verts) (v :: revPref) rem,
                  x.Valid ∧ h.val ≤ x.head.val) ∧
                (∃ hne : toggleHeadAux h rest (rest.flatMap Clow.verts) (v :: revPref) rem ≠ [],
                  ((toggleHeadAux h rest (rest.flatMap Clow.verts) (v :: revPref) rem).head hne).head = h) ∧
                ((toggleHeadAux h rest (rest.flatMap Clow.verts) (v :: revPref) rem).map Clow.len).sum =
                  (({ head := h, tail := (v :: revPref).reverse ++ rem } :: rest).map Clow.len).sum ∧
                ((toggleHeadAux h rest (rest.flatMap Clow.verts) (v :: revPref) rem).flatMap Clow.edges).Perm
                  (({ head := h, tail := (v :: revPref).reverse ++ rem } :: rest).flatMap Clow.edges) ∧
                (∀ (R : Type) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
                  ValidClowSeq.evalTerm A (toggleHeadAux h rest (rest.flatMap Clow.verts) (v :: revPref) rem) =
                    - ValidClowSeq.evalTerm A ({ head := h, tail := (v :: revPref).reverse ++ rem } :: rest)) ∧
                toggleClows (toggleHeadAux h rest (rest.flatMap Clow.verts) (v :: revPref) rem) =
                  { head := h, tail := (v :: revPref).reverse ++ rem } :: rest) := hstep
          rw [htail_eq] at hstep'
          exact hstep'

/-- If a clow list has duplicate-free total vertex list `(cs.flatMap Clow.verts).Nodup`,
`toggleClows` acts as the identity (requires only `c.Valid` and head monotonicity `<`). -/
private theorem toggleClows_eq_self_of_nodup {n : Nat} :
    ∀ (cs : List (Clow n)),
      (cs.map (·.head.val)).Pairwise (· < ·) →
      (∀ c ∈ cs, c.Valid) →
      (cs.flatMap Clow.verts).Nodup →
      toggleClows cs = cs := by
  intro cs
  induction cs with
  | nil => intro _ _ _; rfl
  | cons c rest ih =>
      intro hsorted hval hnd
      simp only [List.map_cons, List.pairwise_cons] at hsorted
      have hflat_nd : (c.verts ++ rest.flatMap Clow.verts).Nodup := by
        simpa [List.flatMap_cons] using hnd
      have hnd_r : (rest.flatMap Clow.verts).Nodup := (List.nodup_append.mp hflat_nd).2.1
      have hrest_bound : ∀ x ∈ rest, c.head.val < x.head.val ∧ x.Valid := fun x hx =>
        ⟨hsorted.1 x.head.val (List.mem_map.mpr ⟨x, hx, rfl⟩), hval x (List.mem_cons_of_mem c hx)⟩
      dsimp only [toggleClows]
      simp only [(nodupBool_eq_true_iff _).mpr hnd_r, ↓reduceIte]
      have hstep := toggleHeadAux_step_good c.head rest hsorted.2 hrest_bound hnd_r [] c.tail
        List.nodup_nil (fun _ h => nomatch h) (fun _ h => nomatch h) (hval c List.mem_cons_self)
      simp only [List.reverse_nil, List.nil_append] at hstep
      exact hstep.1 hflat_nd

/-- Full Mahajan–Vinay (`'97`) involution and sign-cancellation specification for `toggleClows`
on any strictly head-sorted list of valid clows. -/
private theorem toggleClows_aux_spec {n : Nat} :
    ∀ (cs : List (Clow n)),
      (cs.map (·.head.val)).Pairwise (· < ·) →
      (∀ c ∈ cs, c.Valid) →
      let out := toggleClows cs
      ((cs.flatMap Clow.verts).Nodup → out = cs) ∧
      (¬ (cs.flatMap Clow.verts).Nodup →
        out ≠ cs ∧
        (out.map (·.head.val)).Pairwise (· < ·) ∧
        (∀ x ∈ out, x.Valid ∧ ∀ hne : cs ≠ [], (cs.head hne).head.val ≤ x.head.val) ∧
        (∃ h1 : cs ≠ [], ∃ h2 : out ≠ [], (out.head h2).head = (cs.head h1).head) ∧
        ((out.map Clow.len).sum = (cs.map Clow.len).sum) ∧
        (out.flatMap Clow.edges).Perm (cs.flatMap Clow.edges) ∧
        (∀ (R : Type) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
          ValidClowSeq.evalTerm A out = - ValidClowSeq.evalTerm A cs) ∧
        toggleClows out = cs) := by
  intro cs
  induction cs with
  | nil =>
      intro _ _
      simp [toggleClows, List.flatMap_nil, List.nodup_nil]
  | cons c rest ih =>
      intro hsorted hval
      simp only [List.map_cons, List.pairwise_cons] at hsorted
      have hc_val : c.Valid := hval c List.mem_cons_self
      have hrest_val : ∀ x ∈ rest, x.Valid := fun x hx => hval x (List.mem_cons_of_mem c hx)
      have hrest_bound : ∀ x ∈ rest, c.head.val < x.head.val ∧ x.Valid := fun x hx =>
        ⟨hsorted.1 x.head.val (List.mem_map.mpr ⟨x, hx, rfl⟩), hrest_val x hx⟩
      have hih := ih hsorted.2 hrest_val
      have htog_def : toggleClows (c :: rest) =
          if nodupBool (rest.flatMap Clow.verts) then
            toggleHeadAux c.head rest (rest.flatMap Clow.verts) [] c.tail
          else c :: toggleClows rest := rfl
      by_cases hnd_r : (rest.flatMap Clow.verts).Nodup
      · have hbool_r : nodupBool (rest.flatMap Clow.verts) = true := (nodupBool_eq_true_iff _).mpr hnd_r
        have hout_eq : toggleClows (c :: rest) =
            toggleHeadAux c.head rest (rest.flatMap Clow.verts) [] c.tail := by
          rw [htog_def, hbool_r]; rfl
        have hstep := toggleHeadAux_step_good c.head rest hsorted.2 hrest_bound hnd_r [] c.tail
          List.nodup_nil (fun _ h => nomatch h) (fun _ h => nomatch h) hc_val
        simp only [List.reverse_nil, List.nil_append] at hstep
        have hflat_eq : (({ head := c.head, tail := c.tail } : Clow n).verts ++ rest.flatMap Clow.verts) =
            (c :: rest).flatMap Clow.verts := by
          simp [List.flatMap_cons, Clow.verts]
        rw [hflat_eq] at hstep
        dsimp only at hout_eq ⊢
        rw [hout_eq]
        refine ⟨hstep.1, fun hbad => ?_⟩
        rcases hstep.2 hbad with ⟨hne, hs_o, hxo, ⟨ho_ne, ho_hd⟩, hlen, hedge, heval, hinv⟩
        refine ⟨hne, hs_o, fun x hx => ⟨(hxo x hx).1, fun _ => (hxo x hx).2⟩,
          ⟨List.cons_ne_nil _ _, ho_ne, ho_hd⟩, hlen, hedge, heval, hinv⟩
      · have hbool_r : nodupBool (rest.flatMap Clow.verts) = false := by
          cases hb : nodupBool (rest.flatMap Clow.verts)
          · rfl
          · exact absurd ((nodupBool_eq_true_iff _).mp hb) hnd_r
        have hout_eq : toggleClows (c :: rest) = c :: toggleClows rest := by
          rw [htog_def, hbool_r]; rfl
        dsimp only
        rw [hout_eq]
        have hbad_full : ¬ ((c :: rest).flatMap Clow.verts).Nodup := by
          intro hnd
          rw [List.flatMap_cons, List.nodup_append] at hnd
          exact hnd_r hnd.2.1
        refine ⟨fun hgood => absurd hgood hbad_full, fun _ => ?_⟩
        rcases hih.2 hnd_r with ⟨hne_r, hs_r, hx_r, ⟨h1_r, h2_r, hhd_r⟩, hlen_r, hedge_r, heval_r, hinv_r⟩
        have hrest_ne_nil : rest ≠ [] := h1_r
        have hrest'_not_nd : ¬ ((toggleClows rest).flatMap Clow.verts).Nodup := by
          intro hnd'
          have hfx := toggleClows_eq_self_of_nodup (toggleClows rest) hs_r (fun x hx => (hx_r x hx).1) hnd'
          exact hne_r (hinv_r.symm.trans hfx).symm
        have hbool_r' : nodupBool ((toggleClows rest).flatMap Clow.verts) = false := by
          cases hb : nodupBool ((toggleClows rest).flatMap Clow.verts)
          · rfl
          · exact absurd ((nodupBool_eq_true_iff _).mp hb) hrest'_not_nd
        refine ⟨fun heq => hne_r (List.cons.inj heq).2, ?_, ?_,
          ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, rfl⟩, ?_, ?_, ?_, ?_⟩
        · simp only [List.map_cons, List.pairwise_cons]
          refine ⟨fun b hb => ?_, hs_r⟩
          rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
          have hlt_hd : c.head.val < (rest.head h1_r).head.val :=
            hsorted.1 (rest.head h1_r).head.val (List.mem_map.mpr ⟨rest.head h1_r, List.head_mem h1_r, rfl⟩)
          exact Nat.lt_of_lt_of_le hlt_hd ((hx_r x hx).2 h1_r)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨hc_val, fun _ => le_refl _⟩
          · have hlt_hd : c.head.val < (rest.head h1_r).head.val :=
              hsorted.1 (rest.head h1_r).head.val (List.mem_map.mpr ⟨rest.head h1_r, List.head_mem h1_r, rfl⟩)
            exact ⟨(hx_r x hx').1, fun _ => Nat.le_of_lt (Nat.lt_of_lt_of_le hlt_hd ((hx_r x hx').2 h1_r))⟩
        · simp only [List.map_cons, List.sum_cons, hlen_r]
        · simp only [List.flatMap_cons]
          exact List.Perm.append_left _ hedge_r
        · intro R _ A
          simp only [ValidClowSeq.evalTerm, List.map_cons, List.prod_cons]
          change Clow.evalTerm A c * ValidClowSeq.evalTerm A (toggleClows rest) =
            - (Clow.evalTerm A c * ValidClowSeq.evalTerm A rest)
          rw [heval_r R A]
          ring
        · rw [show toggleClows (c :: toggleClows rest) =
              if nodupBool ((toggleClows rest).flatMap Clow.verts) then
                toggleHeadAux c.head (toggleClows rest) ((toggleClows rest).flatMap Clow.verts) [] c.tail
              else c :: toggleClows (toggleClows rest) from rfl, hbool_r']
          simp [hinv_r]

/-- Specialization of `toggleClows_aux_spec` preserving `isClowSeqOfLen n k` and `ValidClowSeq`
invariants cleanly. -/
theorem toggleClows_isClowSeq_spec {n k : Nat} (cs : List (Clow n)) (hcs : isClowSeqOfLen n k cs) :
    ((cs.flatMap Clow.verts).Nodup → toggleClows cs = cs) ∧
    (¬ (cs.flatMap Clow.verts).Nodup →
      toggleClows cs ≠ cs ∧
      isClowSeqOfLen n k (toggleClows cs) ∧
      ¬ ((toggleClows cs).flatMap Clow.verts).Nodup ∧
      (∀ (R : Type) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
        ValidClowSeq.evalTerm A (toggleClows cs) = - ValidClowSeq.evalTerm A cs) ∧
      toggleClows (toggleClows cs) = cs) := by
  rcases hcs with ⟨⟨h_ne, h_hd0⟩, hsorted, hval, hlen⟩
  have hsp := toggleClows_aux_spec cs hsorted hval
  refine ⟨hsp.1, fun hbad => ?_⟩
  rcases hsp.2 hbad with ⟨hne, hs_o, hxo, ⟨h1, h2, hhd⟩, hlen_o, _, heval_o, hinv_o⟩
  have hnot_nd_o : ¬ ((toggleClows cs).flatMap Clow.verts).Nodup := by
    intro hnd
    exact hne (hinv_o.symm.trans (toggleClows_eq_self_of_nodup (toggleClows cs) hs_o
      (fun x hx => (hxo x hx).1) hnd)).symm
  have h_hd0_o : ((toggleClows cs).head h2).head.val = 0 := by
    have : ((toggleClows cs).head h2).head = (cs.head h1).head := hhd
    rw [this]
    simpa [h1] using h_hd0
  exact ⟨hne, ⟨⟨h2, h_hd0_o⟩, hs_o, fun x hx => (hxo x hx).1, hlen_o.trans hlen⟩,
    hnot_nd_o, heval_o, hinv_o⟩

/-- Layer-`L` partial clow-sequence DP state `(prev, curHead, curTail)` matching a vertex
`(L, curHead, curTail.getLastD curHead)` of `mvDetABP R n`. -/
structure PartialClowState (n : Nat) where
  prev : List (Clow n)
  curHead : Fin n
  curTail : List (Fin n)
  deriving DecidableEq, Repr

/-- Close the active clow of a `PartialClowState n` to obtain a complete `List (Clow n)`. -/
def PartialClowState.toClows {n : Nat} (st : PartialClowState n) : List (Clow n) :=
  st.prev ++ [⟨st.curHead, st.curTail⟩]

/-- Current endpoint vertex `w` (`curTail.getLastD curHead`) of a `PartialClowState n`. -/
def PartialClowState.lastVert {n : Nat} (st : PartialClowState n) : Fin n :=
  st.curTail.getLastD st.curHead

/-- Validity invariant on a `PartialClowState n` at total vertex count `L + 1`. -/
def PartialClowState.ValidAt {n : Nat} (L : Nat) (st : PartialClowState n) : Prop :=
  isClowSeqOfLen n (L + 1) st.toClows

/-- Signed matrix weight of a partial clow state along all closed clows `prev` and the open
prefix `curHead :: curTail` (stopping before the closing edge `(lastVert, curHead)`). -/
def PartialClowState.evalPartial {R : Type} [CommRing R] {n : Nat} (A : Matrix (Fin n) (Fin n) R)
    (st : PartialClowState n) : R :=
  ValidClowSeq.evalTerm A st.prev * (-1 : R) ^ st.curTail.length *
    (((st.curHead :: st.curTail).zip st.curTail).map fun e => A e.1 e.2).prod

/-- Closing the last clow by `A st.lastVert st.curHead` produces `ValidClowSeq.evalTerm A st.toClows`. -/
theorem PartialClowState.evalPartial_close {R : Type} [CommRing R] {n : Nat}
    (A : Matrix (Fin n) (Fin n) R) (st : PartialClowState n) :
    st.evalPartial A * A st.lastVert st.curHead = ValidClowSeq.evalTerm A st.toClows := by
  have hzip_last : ∀ (a : Fin n) (t : List (Fin n)) (b : Fin n),
      ((a :: t).zip (t ++ [b])) = ((a :: t).zip t) ++ [(t.getLastD a, b)] := by
    intro a t b
    induction t generalizing a with
    | nil => simp
    | cons x xs ih =>
        have ih' := ih x
        have h1 : (a :: x :: xs).zip ((x :: xs) ++ [b]) = (a, x) :: ((x :: xs).zip (xs ++ [b])) := rfl
        have h2 : (a :: x :: xs).zip (x :: xs) = (a, x) :: ((x :: xs).zip xs) := rfl
        rw [h1, h2, ih']
        cases xs with
        | nil => simp [List.getLastD]
        | cons y ys => simp [List.getLastD]
  unfold PartialClowState.evalPartial PartialClowState.toClows PartialClowState.lastVert
    ValidClowSeq.evalTerm Clow.evalTerm Clow.edges
  simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  rw [hzip_last st.curHead st.curTail st.curHead, List.map_append, List.prod_append]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  ring

/-- Advance a `PartialClowState n` by one step (`isExt = true`: extend active clow with `v`;
`isExt = false`: close active clow and start a new clow at `v`). -/
def stepPartialClow {n : Nat} (st : PartialClowState n) (v : Fin n) (isExt : Bool) :
    PartialClowState n :=
  if isExt then ⟨st.prev, st.curHead, st.curTail ++ [v]⟩
  else ⟨st.prev ++ [⟨st.curHead, st.curTail⟩], v, []⟩

/-- Enumerates all layer-`L` valid partial clow states inductively mirroring `mvDetEdges`. -/
def layerStates (n : Nat) : Nat → List (PartialClowState n)
  | 0 => if hn : 0 < n then [⟨[], ⟨0, hn⟩, []⟩] else []
  | L + 1 =>
      (layerStates n L).flatMap fun st =>
        ((List.finRange n).filter fun v => decide (st.curHead.val < v.val)).flatMap fun v =>
          [stepPartialClow st v true, stepPartialClow st v false]

/-- `stepPartialClow` weight recurrence matching the two edge types in `mvDetEdges`. -/
theorem evalPartial_stepPartialClow {R : Type} [CommRing R] {n : Nat}
    (A : Matrix (Fin n) (Fin n) R) (st : PartialClowState n) (v : Fin n) :
    (stepPartialClow st v true).evalPartial A =
      st.evalPartial A * (- A st.lastVert v) ∧
    (stepPartialClow st v false).evalPartial A =
      st.evalPartial A * A st.lastVert st.curHead := by
  have hzip_step : ∀ (a : Fin n) (t : List (Fin n)) (b : Fin n),
      ((a :: (t ++ [b])).zip (t ++ [b])) = ((a :: t).zip t) ++ [(t.getLastD a, b)] := by
    intro a t b
    induction t generalizing a with
    | nil => simp
    | cons x xs ih =>
        have ih' := ih x
        simp only [List.cons_append, List.zip_cons_cons]
        rw [ih']
        cases xs with
        | nil => simp [List.getLastD]
        | cons y ys => simp [List.getLastD]
  constructor
  · unfold stepPartialClow PartialClowState.evalPartial PartialClowState.lastVert
    simp only [↓reduceIte, List.length_append, List.length_singleton, pow_succ]
    rw [hzip_step st.curHead st.curTail v, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    ring
  · unfold stepPartialClow
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcl := st.evalPartial_close A
    unfold PartialClowState.evalPartial
    simp only [List.length_nil, pow_zero, mul_one, List.zip_nil_right, List.map_nil, List.prod_nil]
    rw [← PartialClowState.toClows]
    exact hcl.symm

private theorem append_singleton_inj {α : Type} {xs ys : List α} {x y : α}
    (heq : xs ++ [x] = ys ++ [y]) : xs = ys ∧ x = y := by
  have hr : (xs ++ [x]).reverse = (ys ++ [y]).reverse := congrArg List.reverse heq
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.cons.injEq] at hr
  exact ⟨List.reverse_inj.mp hr.2, hr.1⟩

/-- `stepPartialClow` is injective on `(st, v, b)`. -/
private theorem stepPartialClow_inj {n : Nat} {st₁ st₂ : PartialClowState n} {v₁ v₂ : Fin n}
    {b₁ b₂ : Bool} (heq : stepPartialClow st₁ v₁ b₁ = stepPartialClow st₂ v₂ b₂) :
    st₁ = st₂ ∧ v₁ = v₂ ∧ b₁ = b₂ := by
  rcases st₁ with ⟨p1, h1, t1⟩
  rcases st₂ with ⟨p2, h2, t2⟩
  cases b₁ <;> cases b₂ <;> simp only [stepPartialClow] at heq
  · simp only [Bool.false_eq_true, ↓reduceIte, PartialClowState.mk.injEq] at heq
    rcases heq with ⟨hp, rfl, _⟩
    obtain ⟨rfl, hc⟩ := append_singleton_inj hp
    rcases Clow.mk.inj hc with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, PartialClowState.mk.injEq] at heq
    exact absurd heq.2.2.symm (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
  · simp only [Bool.false_eq_true, ↓reduceIte, PartialClowState.mk.injEq] at heq
    exact absurd heq.2.2 (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
  · simp only [↓reduceIte, PartialClowState.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, ht⟩
    obtain ⟨rfl, rfl⟩ := append_singleton_inj ht
    exact ⟨rfl, rfl, rfl⟩

private theorem nodup_flatMap_of_inj {α β : Type} (xs : List α) (f : α → List β)
    (hnd : xs.Nodup) (hsub : ∀ a, (f a).Nodup)
    (hdisj : ∀ a₁ a₂ x, x ∈ f a₁ → x ∈ f a₂ → a₁ = a₂) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.flatMap_cons, List.nodup_append]
      obtain ⟨hanin, hxs⟩ := List.nodup_cons.mp hnd
      refine ⟨hsub a, ih hxs, fun x hx1 y hx2 heq => ?_⟩
      subst heq
      rcases List.mem_flatMap.mp hx2 with ⟨a', ha', hx'⟩
      have haa : a = a' := hdisj a a' x hx1 hx'
      exact hanin (haa ▸ ha')

private theorem head_append_singleton_val_eq {n : Nat} (p : List (Clow n)) (c d : Clow n)
    (h1 : p ++ [c] ≠ []) (h2 : p ++ [d] ≠ []) (hp : p ≠ []) :
    ((p ++ [c]).head h1).head.val = ((p ++ [d]).head h2).head.val := by
  cases p with
  | nil => exact absurd rfl hp
  | cons a as => rfl

private theorem stepPartialClow_head_eq {n : Nat} (st : PartialClowState n) (v : Fin n) (b : Bool)
    (hne1 : (stepPartialClow st v b).toClows ≠ []) (hne2 : st.toClows ≠ []) :
    ((stepPartialClow st v b).toClows.head hne1).head.val = (st.toClows.head hne2).head.val := by
  rcases st with ⟨p, h, t⟩
  cases b <;> cases p <;> rfl

/-- Every `layerStates n L` list has no duplicates (`Nodup`) and contains precisely the states
satisfying `PartialClowState.ValidAt L`. -/
theorem layerStates_spec (n L : Nat) :
    (layerStates n L).Nodup ∧ ∀ st : PartialClowState n, st ∈ layerStates n L ↔ st.ValidAt L := by
  induction L with
  | zero =>
      dsimp only [layerStates, PartialClowState.ValidAt, isClowSeqOfLen, PartialClowState.toClows]
      split_ifs with hn
      · simp only [List.nodup_singleton, List.mem_singleton, true_and]
        intro st
        constructor
        · rintro rfl
          refine ⟨⟨List.cons_ne_nil _ _, rfl⟩, by simp, ?_, ?_⟩
          · intro c hc; rcases List.mem_singleton.mp hc with rfl
            intro z hz; cases hz
          · simp [Clow.len]
        · rintro ⟨⟨hne, h0⟩, _, _, hsum⟩
          simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, Clow.len, Nat.add_zero] at hsum
          have hprev_nil : st.prev = [] := by
            cases hp : st.prev with
            | nil => rfl
            | cons p ps =>
                rw [hp] at hsum
                simp only [List.map_cons, List.sum_cons, Clow.len] at hsum
                omega
          have ht_nil : st.curTail = [] := by
            cases ht : st.curTail with
            | nil => rfl
            | cons _ _ => rw [ht, List.length_cons] at hsum; omega
          have h0' : st.curHead.val = 0 := by
            cases st with
            | mk prev curHead curTail =>
                simp only at hprev_nil ht_nil
                subst hprev_nil
                simpa using h0
          cases st with
          | mk prev curHead curTail =>
              simp only at hprev_nil ht_nil h0'
              subst hprev_nil; subst ht_nil
              congr 1; exact Fin.ext h0'
      · simp only [List.nodup_nil, List.not_mem_nil, false_iff, true_and]
        intro st ⟨⟨_, _⟩, _, _, _⟩
        have hlt := st.curHead.isLt
        omega
  | succ L ih =>
      rcases ih with ⟨hnd_L, hmem_L⟩
      dsimp only [layerStates]
      have hnd_next : (layerStates n (L + 1)).Nodup := by
        dsimp only [layerStates]
        refine nodup_flatMap_of_inj _ _ hnd_L (fun st => ?_) (fun st₁ st₂ out h1 h2 => ?_)
        · refine nodup_flatMap_of_inj _ _ ((List.nodup_finRange n).filter _) (fun v => ?_)
            (fun v₁ v₂ out h1 h2 => ?_)
          · simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true]
            exact ⟨fun heq => (stepPartialClow_inj heq).2.2 |> Bool.noConfusion, List.not_mem_nil⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;>
              exact (stepPartialClow_inj h2).2.1
        · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
          rcases h1 with ⟨v₁, _, h1⟩; rcases h2 with ⟨v₂, _, h2⟩
          rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;>
            exact (stepPartialClow_inj h2).1
      refine ⟨hnd_next, fun st => ?_⟩
      constructor
      · intro hmem
        simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
          List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ⟨st0, hst0, v, hv_gt, rfl | rfl⟩
        · have hv0 := (hmem_L st0).mp hst0
          rcases hv0 with ⟨⟨hne0, h00⟩, hpw0, hval0, hsum0⟩
          refine ⟨⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_⟩, ?_, ?_, ?_⟩
          · exact (stepPartialClow_head_eq st0 v true _ hne0).trans h00
          · simpa [stepPartialClow, PartialClowState.toClows] using hpw0
          · intro c hc
            simp only [stepPartialClow, ↓reduceIte, PartialClowState.toClows, List.mem_append,
              List.mem_singleton] at hc
            rcases hc with hc | rfl
            · exact hval0 c (List.mem_append.mpr (Or.inl hc))
            · intro z hz
              rcases List.mem_append.mp hz with hz' | hz'
              · exact hval0 ⟨st0.curHead, st0.curTail⟩
                  (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))) z hz'
              · rcases List.mem_singleton.mp hz' with rfl; exact hv_gt
          · simp only [stepPartialClow, ↓reduceIte, PartialClowState.toClows, List.map_append,
              List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              Clow.len, List.length_append, List.length_singleton, Nat.add_zero] at hsum0 ⊢
            omega
        · have hv0 := (hmem_L st0).mp hst0
          rcases hv0 with ⟨⟨hne0, h00⟩, hpw0, hval0, hsum0⟩
          refine ⟨⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_⟩, ?_, ?_, ?_⟩
          · exact (stepPartialClow_head_eq st0 v false _ hne0).trans h00
          · have hst_eq : (stepPartialClow st0 v false).toClows = st0.toClows ++ [⟨v, []⟩] := by
              simp [stepPartialClow, PartialClowState.toClows, List.append_assoc]
            rw [hst_eq, List.map_append, List.pairwise_append]
            refine ⟨hpw0, by simp, fun a ha b hb => ?_⟩
            rcases List.mem_singleton.mp hb with rfl
            simp only [PartialClowState.toClows, List.map_append, List.pairwise_append,
              List.map_cons, List.map_nil, List.pairwise_singleton, List.mem_singleton, true_and] at hpw0
            rcases List.mem_map.mp ha with ⟨c, hc, rfl⟩
            rcases List.mem_append.mp hc with hc_p | hc_l
            · exact Nat.lt_trans (hpw0.2 c.head.val (List.mem_map.mpr ⟨c, hc_p, rfl⟩) st0.curHead.val rfl) hv_gt
            · rcases List.mem_singleton.mp hc_l with rfl; exact hv_gt
          · intro c hc
            have hst_eq : (stepPartialClow st0 v false).toClows = st0.toClows ++ [⟨v, []⟩] := by
              simp [stepPartialClow, PartialClowState.toClows, List.append_assoc]
            rw [hst_eq, List.mem_append, List.mem_singleton] at hc
            rcases hc with hc | rfl
            · exact hval0 c hc
            · intro z hz; cases hz
          · simp only [stepPartialClow, Bool.false_eq_true, ↓reduceIte, PartialClowState.toClows,
              List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, Clow.len, List.length_nil, Nat.add_zero] at hsum0 ⊢
            omega
      · intro hval
        rcases hval with ⟨⟨hne, h0⟩, hpw, hall, hsum⟩
        simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
          List.mem_cons, List.not_mem_nil, or_false]
        cases htail : st.curTail using List.reverseRecOn with
        | nil =>
            have hprev_ne : st.prev ≠ [] := by
              intro hp
              simp only [PartialClowState.toClows, hp, htail, List.nil_append, List.map_cons,
                List.map_nil, List.sum_cons, List.sum_nil, Clow.len, List.length_nil,
                Nat.add_zero] at hsum
              omega
            obtain ⟨prevInit, lastC, hp_eq⟩ : ∃ prevInit lastC, st.prev = prevInit ++ [lastC] := by
              simpa [List.concat_eq_append] using (List.eq_nil_or_concat st.prev).resolve_left hprev_ne
            let st0 : PartialClowState n := ⟨prevInit, lastC.head, lastC.tail⟩
            have heq_to : st.toClows = st0.toClows ++ [⟨st.curHead, []⟩] := by
              simp [st0, PartialClowState.toClows, hp_eq, htail]
            have hst0_val : st0.ValidAt L := by
              refine ⟨⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_⟩, ?_, ?_, ?_⟩
              · cases st with
                | mk p ch ct =>
                    simp only at htail hp_eq
                    cases prevInit with
                    | nil => simpa [st0, PartialClowState.toClows, hp_eq, htail] using h0
                    | cons a as => simpa [st0, PartialClowState.toClows, hp_eq, htail] using h0
              · rw [heq_to, List.map_append, List.pairwise_append] at hpw
                exact hpw.1
              · intro c hc
                apply hall c
                rw [heq_to, List.mem_append]; exact Or.inl hc
              · rw [heq_to, List.map_append, List.sum_append] at hsum
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Clow.len,
                  List.length_nil, Nat.add_zero] at hsum
                omega
            refine ⟨st0, (hmem_L st0).mpr hst0_val, st.curHead, ?_, Or.inr ?_⟩
            · rw [heq_to, List.map_append, List.pairwise_append] at hpw
              exact hpw.2.2 lastC.head.val (by simp [st0, PartialClowState.toClows]) st.curHead.val
                (List.mem_map.mpr ⟨⟨st.curHead, []⟩, List.mem_singleton.mpr rfl, rfl⟩)
            · rcases st with ⟨prev, curHead, curTail⟩
              rcases lastC with ⟨lh, lt⟩
              dsimp only at hp_eq htail
              simp only [stepPartialClow, Bool.false_eq_true, ↓reduceIte, PartialClowState.mk.injEq, st0]
              exact ⟨hp_eq, trivial, htail⟩
        | append_singleton init w =>
            let st0 : PartialClowState n := ⟨st.prev, st.curHead, init⟩
            have hst0_val : st0.ValidAt L := by
              refine ⟨⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_⟩, ?_, ?_, ?_⟩
              · dsimp only [st0, PartialClowState.toClows]
                by_cases hp0 : st.prev = []
                · simpa [PartialClowState.toClows, hp0] using h0
                · rw [head_append_singleton_val_eq st.prev _ ⟨st.curHead, st.curTail⟩ _ hne hp0]
                  exact h0
              · simpa [st0, PartialClowState.toClows] using hpw
              · intro c hc
                simp only [st0, PartialClowState.toClows, List.mem_append, List.mem_singleton] at hc
                rcases hc with hc | rfl
                · exact hall c (List.mem_append.mpr (Or.inl hc))
                · intro z hz
                  exact hall ⟨st.curHead, st.curTail⟩
                    (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))) z
                    (htail ▸ List.mem_append.mpr (Or.inl hz))
              · simp only [st0, PartialClowState.toClows, List.map_append, List.sum_append,
                  List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Clow.len, Nat.add_zero]
                simp only [PartialClowState.toClows, List.map_append, List.sum_append, List.map_cons,
                  List.map_nil, List.sum_cons, List.sum_nil, Clow.len, htail, List.length_append,
                  List.length_singleton, Nat.add_zero] at hsum
                omega
            refine ⟨st0, (hmem_L st0).mpr hst0_val, w, ?_, Or.inl ?_⟩
            · exact hall ⟨st.curHead, st.curTail⟩
                (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))) w
                (htail ▸ List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
            · cases st with
              | mk prev curHead curTail =>
                  simp only [stepPartialClow, ↓reduceIte, PartialClowState.mk.injEq]
                  exact ⟨rfl, rfl, htail⟩

private theorem sum_filter_map_ite {α R : Type} [AddCommMonoid R]
    (xs : List α) (p : α → Bool) (f : α → R) :
    ((xs.filter p).map f).sum = (xs.map fun x => if p x then f x else 0).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases hpx : p x with
      | true => simp [ih]
      | false => simp [ih]

private theorem sum_map_ite_eq_unique {α R : Type} [AddCommMonoid R] [DecidableEq α]
    (xs : List α) (hnd : xs.Nodup) (a : α) (ha : a ∈ xs) (f : α → R) :
    (xs.map fun x => if x = a then f x else 0).sum = f a := by
  have hzero_of : ∀ (zs : List α), (∀ z ∈ zs, z ≠ a) → (zs.map fun z => if z = a then f z else 0).sum = 0 := by
    intro zs hzs
    induction zs with
    | nil => rfl
    | cons z zs ihz =>
        simp only [List.map_cons, List.sum_cons, ite_eq_right_iff.mpr (fun h => absurd h (hzs z List.mem_cons_self)),
          zero_add]
        exact ihz fun y hy => hzs y (List.mem_cons_of_mem z hy)
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
      obtain ⟨hx_nin, hxs⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp ha with rfl | ha'
      · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), hzero_of xs (fun z hz heq => hx_nin (heq ▸ hz)), add_zero]
      · have hne : x ≠ a := fun h => hx_nin (h ▸ ha')
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne), zero_add]
        exact ih hxs ha'

private theorem sum_map_flatMap {α β R : Type} [AddCommMonoid R]
    (xs : List α) (g : α → List β) (f : β → R) :
    ((xs.flatMap g).map f).sum = (xs.map fun x => ((g x).map f).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem sum_map_mul_right_list {α R : Type} [CommRing R]
    (xs : List α) (f : α → R) (c : R) :
    (xs.map fun x => f x * c).sum = (xs.map f).sum * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.map_cons, List.sum_cons, ih, add_mul]

private theorem sum_map_add_list {α S : Type} [AddCommMonoid S] (xs : List α) (f g : α → S) :
    (xs.map fun a => f a + g a).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as iha => simp only [List.map_cons, List.sum_cons, iha]; abel

private theorem list_sum_eq_zero_of_forall {S : Type} [AddCommMonoid S] (xs : List S)
    (h : ∀ s ∈ xs, s = 0) : xs.sum = 0 := by
  induction xs with
  | nil => rfl
  | cons s ss ihs =>
      simp only [List.sum_cons, h s List.mem_cons_self, zero_add]
      exact ihs fun y hy => h y (List.mem_cons_of_mem s hy)

private theorem getLastD_append_singleton {α : Type} (xs : List α) (a v : α) :
    (xs ++ [v]).getLastD a = v := by
  induction xs generalizing a with
  | nil => rfl
  | cons y ys ihy =>
      cases ys with
      | nil => rfl
      | cons z zs => exact ihy y

private theorem mvDet_step_rhs_eq {R : Type} [CommRing R] {n : Nat}
    (A : Matrix (Fin n) (Fin n) R) (L : Nat) (h w : Fin n) :
    (((layerStates n (L + 1)).filter fun st : PartialClowState n =>
        decide (st.curHead = h ∧ st.lastVert = w)).map
      (PartialClowState.evalPartial A)).sum =
    ((layerStates n L).map fun st =>
      if h.val < w.val ∧ st.curHead = h then (stepPartialClow st w true).evalPartial A else 0).sum +
    ((layerStates n L).map fun st =>
      if h = w ∧ st.curHead.val < h.val then (stepPartialClow st h false).evalPartial A else 0).sum := by
  rw [sum_filter_map_ite]
  rw [show layerStates n (L + 1) =
      (layerStates n L).flatMap (fun st =>
        ((List.finRange n).filter fun v => decide (st.curHead.val < v.val)).flatMap fun v =>
          [stepPartialClow st v true, stepPartialClow st v false]) from rfl]
  simp only [sum_map_flatMap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [← sum_map_add_list]
  congr 1; apply List.map_congr_left; intro st _
  rw [sum_filter_map_ite]
  have hs1 : ∀ v : Fin n,
      (if decide (st.curHead.val < v.val) then
        (if decide ((stepPartialClow st v true).curHead = h ∧
            (stepPartialClow st v true).lastVert = w) then
          (stepPartialClow st v true).evalPartial A else 0) +
        (if decide ((stepPartialClow st v false).curHead = h ∧
            (stepPartialClow st v false).lastVert = w) then
          (stepPartialClow st v false).evalPartial A else 0)
      else 0) =
      (if v = w then
        if h.val < w.val ∧ st.curHead = h then (stepPartialClow st w true).evalPartial A else 0
      else 0) +
      (if v = h then
        if h = w ∧ st.curHead.val < h.val then (stepPartialClow st h false).evalPartial A else 0
      else 0) := by
    intro v
    have hlast_ext : (stepPartialClow st v true).lastVert = v :=
      getLastD_append_singleton st.curTail st.curHead v
    have hhd_ext : (stepPartialClow st v true).curHead = st.curHead := rfl
    have hlast_cls : (stepPartialClow st v false).lastVert = v := rfl
    have hhd_cls : (stepPartialClow st v false).curHead = v := rfl
    rw [hhd_ext, hlast_ext, hhd_cls, hlast_cls]
    by_cases hlt : st.curHead.val < v.val
    · simp only [hlt, decide_true, ↓reduceIte]
      have p1 : (if decide (st.curHead = h ∧ v = w) then (stepPartialClow st v true).evalPartial A else 0) =
          if v = w then
            if h.val < w.val ∧ st.curHead = h then (stepPartialClow st w true).evalPartial A else 0
          else 0 := by
        by_cases hvw : v = w
        · subst hvw
          by_cases hsh : st.curHead = h
          · have hhv : h.val < v.val := hsh ▸ hlt
            simp [hsh, hhv]
          · simp [hsh]
        · simp [hvw]
      have p2 : (if decide (v = h ∧ v = w) then (stepPartialClow st v false).evalPartial A else 0) =
          if v = h then
            if h = w ∧ st.curHead.val < h.val then (stepPartialClow st h false).evalPartial A else 0
          else 0 := by
        by_cases hvh : v = h
        · subst hvh
          by_cases hvw : v = w
          · subst hvw; simp [hlt]
          · simp [hvw]
        · simp [hvh]
      rw [p1, p2]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      have r1 : (if v = w then
          if h.val < w.val ∧ st.curHead = h then (stepPartialClow st w true).evalPartial A else 0
        else 0) = 0 := by
        split_ifs with h1 h2
        · exfalso; apply hlt; rw [h1, h2.2]; exact h2.1
        · rfl
        · rfl
      have r2 : (if v = h then
          if h = w ∧ st.curHead.val < h.val then (stepPartialClow st h false).evalPartial A else 0
        else 0) = 0 := by
        split_ifs with h1 h2
        · exfalso; apply hlt; rw [h1]; exact h2.2
        · rfl
        · rfl
      rw [r1, r2, add_zero]
  simp_rw [hs1]
  rw [sum_map_add_list, sum_map_ite_eq_unique _ (List.nodup_finRange n) w (List.mem_finRange w),
    sum_map_ite_eq_unique _ (List.nodup_finRange n) h (List.mem_finRange h)]

private theorem sum_finRange_swap_layer {R : Type} [AddCommMonoid R] {n : Nat}
    (L : Nat) (f : Fin n → PartialClowState n → R) :
    ((List.finRange n).map fun b => ((layerStates n L).map fun st => f b st).sum).sum =
    ((layerStates n L).map fun st => ((List.finRange n).map fun b => f b st).sum).sum := by
  induction (List.finRange n) with
  | nil => simp
  | cons b bs ihb => simp only [List.map_cons, List.sum_cons, ihb, sum_map_add_list]

private theorem mvDet_step_ext_eq {R : Type} [CommRing R] {n : Nat}
    (x : Fin (n * n) → R) (valFn : Fin n → Fin n → R) (L : Nat) (h w : Fin n)
    (hih : ∀ h' w' : Fin n, valFn h' w' =
      (((layerStates n L).filter fun st : PartialClowState n =>
          decide (st.curHead = h' ∧ st.lastVert = w')).map
        (PartialClowState.evalPartial (Matrix.of fun i j : Fin n => x (flatMatIdx i j)))).sum) :
    ((List.finRange n).map fun h' =>
      ((List.finRange n).map fun w' =>
        ((List.finRange n).map fun v' =>
          if decide (h'.val < v'.val) then
            if (mvVertIdx n (L + 1) h'.val v'.val == mvVertIdx n (L + 1) h.val w.val) then
              valFn h' w' * (-x (flatMatIdx w' v'))
            else 0
          else 0).sum).sum).sum =
    ((layerStates n L).map fun st =>
      if h.val < w.val ∧ st.curHead = h then
        (stepPartialClow st w true).evalPartial (Matrix.of fun i j : Fin n => x (flatMatIdx i j))
      else 0).sum := by
  let A : Matrix (Fin n) (Fin n) R := Matrix.of fun i j : Fin n => x (flatMatIdx i j)
  have hinner : ∀ h' w' : Fin n,
      ((List.finRange n).map fun v' =>
        if decide (h'.val < v'.val) then
          if (mvVertIdx n (L + 1) h'.val v'.val == mvVertIdx n (L + 1) h.val w.val) then
            valFn h' w' * (-x (flatMatIdx w' v'))
          else 0
        else 0).sum =
      if h' = h then
        if h.val < w.val then valFn h w' * (-x (flatMatIdx w' w)) else 0
      else 0 := by
    intro h' w'
    have hmv : ∀ v' : Fin n,
        (if decide (h'.val < v'.val) then
          if (mvVertIdx n (L + 1) h'.val v'.val == mvVertIdx n (L + 1) h.val w.val) then
            valFn h' w' * (-x (flatMatIdx w' v'))
          else 0
        else 0) =
        if v' = w then
          if h' = h then if h.val < w.val then valFn h w' * (-x (flatMatIdx w' w)) else 0 else 0
        else 0 := by
      intro v'
      by_cases hvw : v' = w
      · rw [hvw]
        by_cases hhh : h' = h
        · rw [hhh]; simp
        · have hne : mvVertIdx n (L + 1) h'.val w.val ≠ mvVertIdx n (L + 1) h.val w.val :=
            fun heq => hhh (Fin.ext (mvVertIdx_inj h'.isLt w.isLt h.isLt w.isLt heq).2.1)
          simp [hhh, beq_false_of_ne hne]
      · have hne : mvVertIdx n (L + 1) h'.val v'.val ≠ mvVertIdx n (L + 1) h.val w.val :=
          fun heq => hvw (Fin.ext (mvVertIdx_inj h'.isLt v'.isLt h.isLt w.isLt heq).2.2)
        simp [hvw, beq_false_of_ne hne]
    simp_rw [hmv]
    exact sum_map_ite_eq_unique _ (List.nodup_finRange n) w (List.mem_finRange w) _
  simp_rw [hinner]
  have hwrap : ∀ h' : Fin n,
      ((List.finRange n).map fun w' =>
        if h' = h then if h.val < w.val then valFn h w' * (-x (flatMatIdx w' w)) else 0
        else 0).sum =
      if h' = h then
        if h.val < w.val then ((List.finRange n).map fun w' => valFn h w' * (-x (flatMatIdx w' w))).sum
        else 0
      else 0 := by
    intro h'
    by_cases hhh : h' = h <;> by_cases hlt : h.val < w.val <;> simp [hhh, hlt]
  simp_rw [hwrap]
  rw [sum_map_ite_eq_unique _ (List.nodup_finRange n) h (List.mem_finRange h)]
  by_cases hlt : h.val < w.val
  · simp only [hlt, true_and, ↓reduceIte]
    have hih_w : ∀ w' : Fin n,
        valFn h w' = (((layerStates n L).filter fun st : PartialClowState n =>
          decide (st.curHead = h ∧ st.lastVert = w')).map (PartialClowState.evalPartial A)).sum :=
      fun w' => hih h w'
    simp_rw [hih_w, ← sum_map_mul_right_list, sum_filter_map_ite]
    rw [sum_finRange_swap_layer L]
    congr 1; apply List.map_congr_left; intro st _
    have hst_in : ∀ w' : Fin n,
        (if decide (st.curHead = h ∧ st.lastVert = w') then
          st.evalPartial A * (-x (flatMatIdx w' w))
        else 0) =
        if w' = st.lastVert then
          if st.curHead = h then (stepPartialClow st w true).evalPartial A else 0
        else 0 := by
      intro w'
      by_cases hwl : w' = st.lastVert
      · subst hwl; by_cases hsh : st.curHead = h
        · simp [hsh, (evalPartial_stepPartialClow A st w).1, A]
        · simp [hsh]
      · simp [hwl, Ne.symm hwl]
    simp_rw [hst_in]
    exact sum_map_ite_eq_unique _ (List.nodup_finRange n) st.lastVert (List.mem_finRange _) _
  · simp [hlt]

private theorem mvDet_step_cls_eq {R : Type} [CommRing R] {n : Nat}
    (x : Fin (n * n) → R) (valFn : Fin n → Fin n → R) (L : Nat) (h w : Fin n)
    (hih : ∀ h' w' : Fin n, valFn h' w' =
      (((layerStates n L).filter fun st : PartialClowState n =>
          decide (st.curHead = h' ∧ st.lastVert = w')).map
        (PartialClowState.evalPartial (Matrix.of fun i j : Fin n => x (flatMatIdx i j)))).sum) :
    ((List.finRange n).map fun h' =>
      ((List.finRange n).map fun w' =>
        ((List.finRange n).map fun v' =>
          if decide (h'.val < v'.val) then
            if (mvVertIdx n (L + 1) v'.val v'.val == mvVertIdx n (L + 1) h.val w.val) then
              valFn h' w' * x (flatMatIdx w' h')
            else 0
          else 0).sum).sum).sum =
    ((layerStates n L).map fun st =>
      if h = w ∧ st.curHead.val < h.val then
        (stepPartialClow st h false).evalPartial (Matrix.of fun i j : Fin n => x (flatMatIdx i j))
      else 0).sum := by
  let A : Matrix (Fin n) (Fin n) R := Matrix.of fun i j : Fin n => x (flatMatIdx i j)
  have hinner : ∀ h' w' : Fin n,
      ((List.finRange n).map fun v' =>
        if decide (h'.val < v'.val) then
          if (mvVertIdx n (L + 1) v'.val v'.val == mvVertIdx n (L + 1) h.val w.val) then
            valFn h' w' * x (flatMatIdx w' h')
          else 0
        else 0).sum =
      if h = w then
        if h'.val < h.val then valFn h' w' * x (flatMatIdx w' h') else 0
      else 0 := by
    intro h' w'
    have hmv : ∀ v' : Fin n,
        (if decide (h'.val < v'.val) then
          if (mvVertIdx n (L + 1) v'.val v'.val == mvVertIdx n (L + 1) h.val w.val) then
            valFn h' w' * x (flatMatIdx w' h')
          else 0
        else 0) =
        if v' = h then
          if h = w then if h'.val < h.val then valFn h' w' * x (flatMatIdx w' h') else 0 else 0
        else 0 := by
      intro v'
      by_cases hvh : v' = h
      · rw [hvh]
        by_cases hhw : h = w
        · rw [hhw]; simp
        · have hne : mvVertIdx n (L + 1) h.val h.val ≠ mvVertIdx n (L + 1) h.val w.val :=
            fun heq => hhw (Fin.ext (mvVertIdx_inj h.isLt h.isLt h.isLt w.isLt heq).2.2)
          simp [hhw, beq_false_of_ne hne]
      · have hne : mvVertIdx n (L + 1) v'.val v'.val ≠ mvVertIdx n (L + 1) h.val w.val :=
          fun heq => hvh (Fin.ext (mvVertIdx_inj v'.isLt v'.isLt h.isLt w.isLt heq).2.1)
        simp [hvh, beq_false_of_ne hne]
    simp_rw [hmv]
    exact sum_map_ite_eq_unique _ (List.nodup_finRange n) h (List.mem_finRange h) _
  simp_rw [hinner]
  by_cases hhw : h = w
  · subst hhw
    simp only [true_and, ↓reduceIte]
    have hmul_in : ∀ h' w' : Fin n,
        (if h'.val < h.val then valFn h' w' * x (flatMatIdx w' h') else 0) =
        ((layerStates n L).map fun st =>
          if st.curHead = h' ∧ st.lastVert = w' then
            if h'.val < h.val then st.evalPartial A * x (flatMatIdx w' h') else 0
          else 0).sum := by
      intro h' w'
      rw [hih h' w']
      by_cases hlt : h'.val < h.val
      · simp only [hlt, ↓reduceIte, ← sum_map_mul_right_list, sum_filter_map_ite]
        congr 1; apply List.map_congr_left; intro st _; simp [A]
      · simp only [hlt, ↓reduceIte]
        symm; exact list_sum_eq_zero_of_forall _ fun s hs => by
          rcases List.mem_map.mp hs with ⟨st, _, rfl⟩; simp
    simp_rw [hmul_in]
    simp_rw [sum_finRange_swap_layer L]
    congr 1; apply List.map_congr_left; intro st _
    have hst1 : ∀ h' : Fin n,
        ((List.finRange n).map fun w' =>
          if st.curHead = h' ∧ st.lastVert = w' then
            if h'.val < h.val then st.evalPartial A * x (flatMatIdx w' h') else 0
          else 0).sum =
        if h' = st.curHead then
          if st.curHead.val < h.val then (stepPartialClow st h false).evalPartial A else 0
        else 0 := by
      intro h'
      have hst2 : ∀ w' : Fin n,
          (if st.curHead = h' ∧ st.lastVert = w' then
            if h'.val < h.val then st.evalPartial A * x (flatMatIdx w' h') else 0
          else 0) =
          if w' = st.lastVert then
            if h' = st.curHead then
              if st.curHead.val < h.val then (stepPartialClow st h false).evalPartial A else 0
            else 0
          else 0 := by
        intro w'
        by_cases hwl : w' = st.lastVert <;> by_cases hhc : h' = st.curHead
        · subst hwl; subst hhc
          by_cases hlt : st.curHead.val < h.val
          · simp [hlt, (evalPartial_stepPartialClow A st h).2, A]
          · simp [hlt]
        · simp [hwl, hhc, Ne.symm hhc]
        · simp [hwl, Ne.symm hwl]
        · simp [hwl, Ne.symm hwl]
      simp_rw [hst2]
      exact sum_map_ite_eq_unique _ (List.nodup_finRange n) st.lastVert (List.mem_finRange _) _
    simp_rw [hst1]
    exact sum_map_ite_eq_unique _ (List.nodup_finRange n) st.curHead (List.mem_finRange _) _
  · simp [hhw]

private theorem mvDet_trans_peel {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (φ : F →+* R) (x : Fin (n * n) → R) (valAt : Nat → R) (L : Nat) (hL_fin : L < n - 1)
    (h w : Fin n) :
    ((List.finRange (n - 1)).map fun L0 =>
      ((List.finRange n).map fun h' =>
        ((List.finRange n).map fun w' =>
          (((List.finRange n).filter fun v' => decide (h'.val < v'.val)).map fun v' =>
            (if (mvVertIdx n (L0.val + 1) h'.val v'.val == mvVertIdx n (L + 1) h.val w.val) then
              valAt (mvVertIdx n L0.val h'.val w'.val) *
                (ABPLabel.scaleVar (-1 : F) (flatMatIdx w' v')).eval φ x
            else 0) +
            (if (mvVertIdx n (L0.val + 1) v'.val v'.val == mvVertIdx n (L + 1) h.val w.val) then
              valAt (mvVertIdx n L0.val h'.val w'.val) *
                (ABPLabel.var (flatMatIdx w' h')).eval φ x
            else 0)).sum).sum).sum).sum =
    ((List.finRange n).map fun h' =>
      ((List.finRange n).map fun w' =>
        ((List.finRange n).map fun v' =>
          if decide (h'.val < v'.val) then
            if (mvVertIdx n (L + 1) h'.val v'.val == mvVertIdx n (L + 1) h.val w.val) then
              valAt (mvVertIdx n L h'.val w'.val) * (-x (flatMatIdx w' v'))
            else 0
          else 0).sum).sum).sum +
    ((List.finRange n).map fun h' =>
      ((List.finRange n).map fun w' =>
        ((List.finRange n).map fun v' =>
          if decide (h'.val < v'.val) then
            if (mvVertIdx n (L + 1) v'.val v'.val == mvVertIdx n (L + 1) h.val w.val) then
              valAt (mvVertIdx n L h'.val w'.val) * x (flatMatIdx w' h')
            else 0
          else 0).sum).sum).sum := by
  have hsplit_sum :
      ((List.finRange n).map fun h' =>
        ((List.finRange n).map fun w' =>
          (((List.finRange n).filter fun v' => decide (h'.val < v'.val)).map fun v' =>
            (if (mvVertIdx n (L + 1) h'.val v'.val == mvVertIdx n (L + 1) h.val w.val) then
              valAt (mvVertIdx n L h'.val w'.val) *
                (ABPLabel.scaleVar (-1 : F) (flatMatIdx w' v')).eval φ x
            else 0) +
            (if (mvVertIdx n (L + 1) v'.val v'.val == mvVertIdx n (L + 1) h.val w.val) then
              valAt (mvVertIdx n L h'.val w'.val) *
                (ABPLabel.var (flatMatIdx w' h')).eval φ x
            else 0)).sum).sum).sum =
      ((List.finRange n).map fun h' =>
        ((List.finRange n).map fun w' =>
          ((List.finRange n).map fun v' =>
            if decide (h'.val < v'.val) then
              if (mvVertIdx n (L + 1) h'.val v'.val == mvVertIdx n (L + 1) h.val w.val) then
                valAt (mvVertIdx n L h'.val w'.val) * (-x (flatMatIdx w' v'))
              else 0
            else 0).sum).sum).sum +
      ((List.finRange n).map fun h' =>
        ((List.finRange n).map fun w' =>
          ((List.finRange n).map fun v' =>
            if decide (h'.val < v'.val) then
              if (mvVertIdx n (L + 1) v'.val v'.val == mvVertIdx n (L + 1) h.val w.val) then
                valAt (mvVertIdx n L h'.val w'.val) * x (flatMatIdx w' h')
              else 0
            else 0).sum).sum).sum := by
    simp only [ABPLabel.eval, map_neg, map_one, neg_mul, one_mul, sum_filter_map_ite]
    simp_rw [← sum_map_add_list]
    congr 1; apply List.map_congr_left; intro h' _
    congr 1; apply List.map_congr_left; intro w' _
    congr 1; apply List.map_congr_left; intro v' _
    by_cases hlt : h'.val < v'.val <;> simp [hlt]
  rw [← hsplit_sum]
  have hL0 : ∀ L0 : Fin (n - 1),
      ((List.finRange n).map fun h' =>
        ((List.finRange n).map fun w' =>
          (((List.finRange n).filter fun v' => decide (h'.val < v'.val)).map fun v' =>
            (if (mvVertIdx n (L0.val + 1) h'.val v'.val == mvVertIdx n (L + 1) h.val w.val) then
              valAt (mvVertIdx n L0.val h'.val w'.val) *
                (ABPLabel.scaleVar (-1 : F) (flatMatIdx w' v')).eval φ x
            else 0) +
            (if (mvVertIdx n (L0.val + 1) v'.val v'.val == mvVertIdx n (L + 1) h.val w.val) then
              valAt (mvVertIdx n L0.val h'.val w'.val) *
                (ABPLabel.var (flatMatIdx w' h')).eval φ x
            else 0)).sum).sum).sum =
      if L0 = ⟨L, hL_fin⟩ then
        ((List.finRange n).map fun h' =>
          ((List.finRange n).map fun w' =>
            (((List.finRange n).filter fun v' => decide (h'.val < v'.val)).map fun v' =>
              (if (mvVertIdx n (L + 1) h'.val v'.val == mvVertIdx n (L + 1) h.val w.val) then
                valAt (mvVertIdx n L h'.val w'.val) *
                  (ABPLabel.scaleVar (-1 : F) (flatMatIdx w' v')).eval φ x
              else 0) +
              (if (mvVertIdx n (L + 1) v'.val v'.val == mvVertIdx n (L + 1) h.val w.val) then
                valAt (mvVertIdx n L h'.val w'.val) *
                  (ABPLabel.var (flatMatIdx w' h')).eval φ x
              else 0)).sum).sum).sum
      else 0 := by
    intro L0
    by_cases hL_eq0 : L0 = ⟨L, hL_fin⟩
    · subst hL_eq0; simp
    · rw [ite_eq_right_iff.mpr (fun heq => absurd heq hL_eq0)]
      have hL_ne : L0.val + 1 ≠ L + 1 := fun heq => hL_eq0 (Fin.ext (Nat.succ.inj heq))
      refine list_sum_eq_zero_of_forall _ fun s1 hs1 => ?_
      rcases List.mem_map.mp hs1 with ⟨h', _, rfl⟩
      refine list_sum_eq_zero_of_forall _ fun s2 hs2 => ?_
      rcases List.mem_map.mp hs2 with ⟨w', _, rfl⟩
      refine list_sum_eq_zero_of_forall _ fun s3 hs3 => ?_
      rcases List.mem_map.mp hs3 with ⟨v', _, rfl⟩
      have heq1 : (mvVertIdx n (L0.val + 1) h'.val v'.val == mvVertIdx n (L + 1) h.val w.val) = false :=
        beq_false_of_ne fun heq => hL_ne (mvVertIdx_inj h'.isLt v'.isLt h.isLt w.isLt heq).1
      have heq2 : (mvVertIdx n (L0.val + 1) v'.val v'.val == mvVertIdx n (L + 1) h.val w.val) = false :=
        beq_false_of_ne fun heq => hL_ne (mvVertIdx_inj v'.isLt v'.isLt h.isLt w.isLt heq).1
      simp [heq1, heq2]
  simp_rw [hL0]
  exact sum_map_ite_eq_unique _ (List.nodup_finRange (n - 1)) ⟨L, hL_fin⟩ (List.mem_finRange _) _

/-- Exact layer-by-layer DP invariant for `evalABPVerts` on `mvDetABP R n` (`n ≥ 1`):
vertex `(L, h, w)` evaluates to the sum of `PartialClowState.evalPartial` over all
`layerStates n L` ending at `(curHead = h, lastVert = w)`. -/
theorem evalABPVerts_mvDet_layer {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (hn : 0 < n) (φ : F →+* R) (x : Fin (n * n) → R) :
    ∀ L : Nat, L < n → ∀ h w : Fin n,
      (evalABPVerts 0 (mvDetEdges F n) φ x (n * n * n + 1)).getD (mvVertIdx n L h.val w.val) 0 =
        (((layerStates n L).filter fun st : PartialClowState n =>
            decide (st.curHead = h ∧ st.lastVert = w)).map
          (PartialClowState.evalPartial (Matrix.of fun i j : Fin n => x (flatMatIdx i j)))).sum := by
  let A : Matrix (Fin n) (Fin n) R := Matrix.of fun i j : Fin n => x (flatMatIdx i j)
  let valAt : Nat → R := fun u => (evalABPVerts 0 (mvDetEdges F n) φ x (n * n * n + 1)).getD u 0
  have hwf : ∀ e ∈ mvDetEdges F n, e.u < e.v := by
    have := mvDetABP_wellFormed F n
    have hn0 : n ≠ 0 := by omega
    simp only [mvDetABP, hn0, ↓reduceIte, ABP.WellFormed, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at this
    exact fun e he => (this.2 e he).1
  intro L
  induction L with
  | zero =>
      intro hL h w
      have hkm : mvVertIdx n 0 h.val w.val < n * n * n + 1 :=
        Nat.lt_succ_of_lt (mvVertIdx_lt hn h.isLt w.isLt)
      rw [evalABPVerts_getD_step_of_wf 0 (mvDetEdges F n) hwf φ x hkm]
      have hfilt_nil : (mvDetEdges F n).filter (fun e => e.v == mvVertIdx n 0 h.val w.val) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he
        simp only [beq_iff_eq]
        intro heq
        unfold mvDetEdges at he
        rcases List.mem_append.mp he with he1 | he2
        · simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
            decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at he1
          rcases he1 with ⟨L', h', w', v', _, rfl | rfl⟩
          · have hinj := mvVertIdx_inj h'.isLt v'.isLt h.isLt w.isLt heq
            omega
          · have hinj := mvVertIdx_inj v'.isLt v'.isLt h.isLt w.isLt heq
            omega
        · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at he2
          rcases he2 with ⟨h', w', rfl⟩
          have hlt := mvVertIdx_lt hn h.isLt w.isLt
          dsimp only at heq
          omega
      rw [hfilt_nil, List.map_nil, List.sum_nil, add_zero]
      have hls0 : layerStates n 0 = [⟨[], ⟨0, hn⟩, []⟩] := by
        dsimp only [layerStates]; split_ifs; rfl
      rw [hls0]
      by_cases hhw : h.val = 0 ∧ w.val = 0
      · have hmv0 : mvVertIdx n 0 h.val w.val = 0 := by simp [mvVertIdx, hhw.1, hhw.2]
        have hhd0 : (⟨0, hn⟩ : Fin n) = h := Fin.ext hhw.1.symm
        have hhw_eq : h = w := Fin.ext (by omega)
        rw [ite_eq_left_iff.mpr (fun heq => absurd hmv0 heq)]
        simp [hhd0, hhw_eq, PartialClowState.lastVert, PartialClowState.evalPartial, ValidClowSeq.evalTerm]
      · have hmv_ne : mvVertIdx n 0 h.val w.val ≠ 0 := by
          unfold mvVertIdx
          intro heq
          apply hhw
          exact ⟨by cases Nat.eq_zero_or_pos h.val <;> nlinarith [h.isLt, w.isLt],
                 by cases Nat.eq_zero_or_pos h.val <;> nlinarith [h.isLt, w.isLt]⟩
        have hnot : ¬ ((⟨0, hn⟩ : Fin n) = h ∧ (⟨[], ⟨0, hn⟩, []⟩ : PartialClowState n).lastVert = w) := by
          rintro ⟨h1, h2⟩
          apply hhw
          exact ⟨(congrArg Fin.val h1).symm, by simpa [PartialClowState.lastVert] using (congrArg Fin.val h2).symm⟩
        rw [ite_eq_right_iff.mpr (fun heq => absurd heq hmv_ne)]
        simp [hnot]
  | succ L ih =>
      intro hL h w
      have hL_lt : L < n := by omega
      have hkm : mvVertIdx n (L + 1) h.val w.val < n * n * n + 1 :=
        Nat.lt_succ_of_lt (mvVertIdx_lt hL h.isLt w.isLt)
      rw [evalABPVerts_getD_step_of_wf 0 (mvDetEdges F n) hwf φ x hkm]
      have hmv_ne0 : mvVertIdx n (L + 1) h.val w.val ≠ 0 := by
        unfold mvVertIdx
        have hpos : 0 < n * n := Nat.mul_pos hn hn
        nlinarith [h.isLt, w.isLt]
      rw [ite_eq_right_iff.mpr (fun heq => absurd heq hmv_ne0), zero_add]
      rw [sum_filter_map_ite]
      change ((mvDetEdges F n).map fun e =>
        if (e.v == mvVertIdx n (L + 1) h.val w.val) = true then valAt e.u * e.label.eval φ x else 0).sum = _
      rw [show mvDetEdges F n =
          ((List.finRange (n - 1)).flatMap fun L => (List.finRange n).flatMap fun h =>
            (List.finRange n).flatMap fun w =>
              ((List.finRange n).filter (fun v => decide (h.val < v.val))).flatMap fun v =>
                [{ u := mvVertIdx n L.val h.val w.val, v := mvVertIdx n (L.val + 1) h.val v.val,
                   label := .scaleVar (-1) (flatMatIdx w v) },
                 { u := mvVertIdx n L.val h.val w.val, v := mvVertIdx n (L.val + 1) v.val v.val,
                   label := .var (flatMatIdx w h) }]) ++
          ((List.finRange n).flatMap fun h => (List.finRange n).map fun w =>
            { u := mvVertIdx n (n - 1) h.val w.val, v := n * n * n, label := .var (flatMatIdx w h) })
          from rfl]
      rw [List.map_append, List.sum_append]
      have hfin_zero :
          (((List.finRange n).flatMap fun h' => (List.finRange n).map fun w' =>
            { u := mvVertIdx n (n - 1) h'.val w'.val, v := n * n * n,
              label := ABPLabel.var (flatMatIdx w' h') : ABPEdge F (n * n) }).map fun e =>
            if (e.v == mvVertIdx n (L + 1) h.val w.val) then
              valAt e.u * e.label.eval φ x
            else 0).sum = 0 := by
        have hlt := mvVertIdx_lt hL h.isLt w.isLt
        rw [sum_map_flatMap]
        refine list_sum_eq_zero_of_forall _ fun s hs => ?_
        rcases List.mem_map.mp hs with ⟨h', _, rfl⟩
        rw [List.map_map]
        refine list_sum_eq_zero_of_forall _ fun s2 hs2 => ?_
        rcases List.mem_map.mp hs2 with ⟨w', _, rfl⟩
        simp only [Function.comp_def]
        rw [ite_eq_right_iff.mpr]
        intro heq; exfalso; simp only [beq_iff_eq] at heq; omega
      rw [hfin_zero, add_zero]
      simp only [sum_map_flatMap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hL_fin : L < n - 1 := by omega
      rw [mvDet_trans_peel φ x valAt L hL_fin h w]
      have hih_fn : ∀ h' w' : Fin n, valAt (mvVertIdx n L h'.val w'.val) =
          (((layerStates n L).filter fun st : PartialClowState n =>
              decide (st.curHead = h' ∧ st.lastVert = w')).map
            (PartialClowState.evalPartial A)).sum :=
        fun h' w' => ih hL_lt h' w'
      rw [mvDet_step_ext_eq x (fun h' w' => valAt (mvVertIdx n L h'.val w'.val)) L h w hih_fn]
      rw [mvDet_step_cls_eq x (fun h' w' => valAt (mvVertIdx n L h'.val w'.val)) L h w hih_fn]
      exact (mvDet_step_rhs_eq A L h w).symm

/-- Exact evaluation of `mvDetABP F n` (`0 < n`) equals the sum of signed clow-sequence weights
over all `n`-vertex closed partial clow states `layerStates n (n - 1)`. -/
theorem mvDetABP_evalRing_eq_clowSum {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (hn : 0 < n) (φ : F →+* R) (x : Fin (n * n) → R) :
    (mvDetABP F n).evalRing φ x =
      ((layerStates n (n - 1)).map fun st : PartialClowState n =>
        ValidClowSeq.evalTerm (Matrix.of fun i j : Fin n => x (flatMatIdx i j)) st.toClows).sum := by
  let A : Matrix (Fin n) (Fin n) R := Matrix.of fun i j : Fin n => x (flatMatIdx i j)
  let valAt : Nat → R := fun u => (evalABPVerts 0 (mvDetEdges F n) φ x (n * n * n + 1)).getD u 0
  have hn0 : n ≠ 0 := by omega
  have hwf : ∀ e ∈ mvDetEdges F n, e.u < e.v := by
    have := mvDetABP_wellFormed F n
    simp only [mvDetABP, hn0, ↓reduceIte, ABP.WellFormed, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at this
    exact fun e he => (this.2 e he).1
  have hsnk_ne0 : n * n * n ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero hn0 hn0) hn0
  have hev_eq : (mvDetABP F n).evalRing φ x = valAt (n * n * n) := by
    simp only [ABP.evalRing, mvDetABP, hn0, ↓reduceIte]; rfl
  rw [hev_eq]
  dsimp only [valAt]
  rw [evalABPVerts_getD_step_of_wf 0 (mvDetEdges F n) hwf φ x (Nat.lt_succ_self _)]
  rw [ite_eq_right_iff.mpr (fun heq => absurd heq hsnk_ne0), zero_add, sum_filter_map_ite]
  change ((mvDetEdges F n).map fun e =>
    if (e.v == n * n * n) = true then valAt e.u * e.label.eval φ x else 0).sum = _
  rw [show mvDetEdges F n =
      ((List.finRange (n - 1)).flatMap fun L => (List.finRange n).flatMap fun h =>
        (List.finRange n).flatMap fun w =>
          ((List.finRange n).filter (fun v => decide (h.val < v.val))).flatMap fun v =>
            [{ u := mvVertIdx n L.val h.val w.val, v := mvVertIdx n (L.val + 1) h.val v.val,
               label := .scaleVar (-1) (flatMatIdx w v) },
             { u := mvVertIdx n L.val h.val w.val, v := mvVertIdx n (L.val + 1) v.val v.val,
               label := .var (flatMatIdx w h) }]) ++
      ((List.finRange n).flatMap fun h => (List.finRange n).map fun w =>
        { u := mvVertIdx n (n - 1) h.val w.val, v := n * n * n, label := .var (flatMatIdx w h) })
      from rfl]
  rw [List.map_append, List.sum_append]
  have htr_zero :
      (((List.finRange (n - 1)).flatMap fun L => (List.finRange n).flatMap fun h =>
        (List.finRange n).flatMap fun w =>
          ((List.finRange n).filter (fun v => decide (h.val < v.val))).flatMap fun v =>
            ([ { u := mvVertIdx n L.val h.val w.val, v := mvVertIdx n (L.val + 1) h.val v.val,
                 label := ABPLabel.scaleVar (-1 : F) (flatMatIdx w v) },
               { u := mvVertIdx n L.val h.val w.val, v := mvVertIdx n (L.val + 1) v.val v.val,
                 label := ABPLabel.var (flatMatIdx w h) } ] : List (ABPEdge F (n * n)))).map fun e =>
        if (e.v == n * n * n) = true then valAt e.u * e.label.eval φ x else 0).sum = 0 := by
    simp only [sum_map_flatMap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    refine list_sum_eq_zero_of_forall _ fun s1 hs1 => ?_
    rcases List.mem_map.mp hs1 with ⟨L, _, rfl⟩
    refine list_sum_eq_zero_of_forall _ fun s2 hs2 => ?_
    rcases List.mem_map.mp hs2 with ⟨h', _, rfl⟩
    refine list_sum_eq_zero_of_forall _ fun s3 hs3 => ?_
    rcases List.mem_map.mp hs3 with ⟨w', _, rfl⟩
    refine list_sum_eq_zero_of_forall _ fun s4 hs4 => ?_
    rcases List.mem_map.mp hs4 with ⟨v', _, rfl⟩
    have h1 := mvVertIdx_lt (show L.val + 1 < n by omega) h'.isLt v'.isLt
    have h2 := mvVertIdx_lt (show L.val + 1 < n by omega) v'.isLt v'.isLt
    simp [beq_false_of_ne (by omega : mvVertIdx n (L.val + 1) h'.val v'.val ≠ n * n * n),
      beq_false_of_ne (by omega : mvVertIdx n (L.val + 1) v'.val v'.val ≠ n * n * n)]
  rw [htr_zero, zero_add, sum_map_flatMap]
  have hfin_simp :
      ((List.finRange n).map fun h =>
        (((List.finRange n).map fun w =>
          { u := mvVertIdx n (n - 1) h.val w.val, v := n * n * n,
            label := ABPLabel.var (flatMatIdx w h) : ABPEdge F (n * n) }).map fun e =>
          if (e.v == n * n * n) = true then valAt e.u * e.label.eval φ x else 0).sum).sum =
      ((List.finRange n).map fun h =>
        ((List.finRange n).map fun w =>
          valAt (mvVertIdx n (n - 1) h.val w.val) * x (flatMatIdx w h)).sum).sum := by
    congr 1; apply List.map_congr_left; intro h _
    rw [List.map_map]
    congr 1; apply List.map_congr_left; intro w _
    simp [ABPLabel.eval]
  rw [hfin_simp]
  have hih_last : ∀ h w : Fin n, valAt (mvVertIdx n (n - 1) h.val w.val) =
      (((layerStates n (n - 1)).filter fun st : PartialClowState n =>
          decide (st.curHead = h ∧ st.lastVert = w)).map (PartialClowState.evalPartial A)).sum :=
    fun h w => evalABPVerts_mvDet_layer hn φ x (n - 1) (by omega) h w
  simp_rw [hih_last, ← sum_map_mul_right_list, sum_filter_map_ite]
  simp_rw [sum_finRange_swap_layer (n - 1)]
  congr 1; apply List.map_congr_left; intro st _
  have hst1 : ∀ h : Fin n,
      ((List.finRange n).map fun w =>
        if decide (st.curHead = h ∧ st.lastVert = w) then st.evalPartial A * x (flatMatIdx w h) else 0).sum =
      if h = st.curHead then ValidClowSeq.evalTerm A st.toClows else 0 := by
    intro h
    have hst2 : ∀ w : Fin n,
        (if decide (st.curHead = h ∧ st.lastVert = w) then st.evalPartial A * x (flatMatIdx w h) else 0) =
        if w = st.lastVert then
          if h = st.curHead then ValidClowSeq.evalTerm A st.toClows else 0
        else 0 := by
      intro w
      by_cases hwl : w = st.lastVert <;> by_cases hhc : h = st.curHead
      · subst hwl; subst hhc
        simp [← PartialClowState.evalPartial_close A st, A]
      · simp [hwl, hhc, Ne.symm hhc]
      · simp [hwl, Ne.symm hwl]
      · simp [hwl, Ne.symm hwl]
    simp_rw [hst2]
    exact sum_map_ite_eq_unique _ (List.nodup_finRange n) st.lastVert (List.mem_finRange _) _
  simp_rw [hst1]
  exact sum_map_ite_eq_unique _ (List.nodup_finRange n) st.curHead (List.mem_finRange _) _

private theorem toClows_inj {n : Nat} {st₁ st₂ : PartialClowState n}
    (heq : st₁.toClows = st₂.toClows) : st₁ = st₂ := by
  rcases st₁ with ⟨p1, h1, t1⟩
  rcases st₂ with ⟨p2, h2, t2⟩
  dsimp only [PartialClowState.toClows] at heq
  obtain ⟨rfl, hc⟩ := append_singleton_inj heq
  rcases Clow.mk.inj hc with ⟨rfl, rfl⟩
  rfl

/-- Duplicate-free enumeration of all valid `n`-edge clow sequences `isClowSeqOfLen n n`. -/
def allClowSeqs (n : Nat) : List (List (Clow n)) :=
  (layerStates n (n - 1)).map PartialClowState.toClows

/-- Every `allClowSeqs n` enumeration is duplicate-free (`Nodup`). -/
theorem allClowSeqs_nodup (n : Nat) : (allClowSeqs n).Nodup :=
  (layerStates_spec n (n - 1)).1.map fun _ _ h => toClows_inj h

/-- Membership in `allClowSeqs n` (`0 < n`) characterizes `isClowSeqOfLen n n`. -/
theorem allClowSeqs_mem_iff {n : Nat} (hn : 0 < n) (cs : List (Clow n)) :
    cs ∈ allClowSeqs n ↔ isClowSeqOfLen n n cs := by
  constructor
  · intro hmem
    rcases List.mem_map.mp hmem with ⟨st, hst, rfl⟩
    have hval := ((layerStates_spec n (n - 1)).2 st).mp hst
    simpa [PartialClowState.ValidAt, show n - 1 + 1 = n by omega] using hval
  · intro hcs
    have hne : cs ≠ [] := hcs.1.1
    obtain ⟨prevInit, lastC, hp_eq⟩ : ∃ prevInit lastC, cs = prevInit ++ [lastC] := by
      simpa [List.concat_eq_append] using (List.eq_nil_or_concat cs).resolve_left hne
    let st : PartialClowState n := ⟨prevInit, lastC.head, lastC.tail⟩
    have hto : st.toClows = cs := by simp [st, PartialClowState.toClows, hp_eq]
    have hst_val : st.ValidAt (n - 1) := by
      rw [PartialClowState.ValidAt, hto, show n - 1 + 1 = n by omega]; exact hcs
    exact List.mem_map.mpr ⟨st, ((layerStates_spec n (n - 1)).2 st).mpr hst_val, hto⟩

/-- Mahajan–Vinay (`'97`) involution cancellation reducing `mvDetABP` evaluation to duplicate-free
(`Nodup`-vertex) clow sequences (`goodClows`). -/
theorem eval_mvDet_eq_goodClowSum {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (hn : 0 < n) (φ : F →+* R) (x : Fin (n * n) → R) :
    (mvDetABP F n).evalRing φ x =
      ∑ cs ∈ (allClowSeqs n).toFinset.filter (fun cs => (cs.flatMap Clow.verts).Nodup),
        ValidClowSeq.evalTerm (Matrix.of fun i j : Fin n => x (flatMatIdx i j)) cs := by
  let A : Matrix (Fin n) (Fin n) R := Matrix.of fun i j : Fin n => x (flatMatIdx i j)
  rw [mvDetABP_evalRing_eq_clowSum hn φ x]
  have hsum_all :
      ((layerStates n (n - 1)).map fun st => ValidClowSeq.evalTerm A st.toClows).sum =
      ∑ cs ∈ (allClowSeqs n).toFinset, ValidClowSeq.evalTerm A cs := by
    rw [show ((layerStates n (n - 1)).map fun st => ValidClowSeq.evalTerm A st.toClows) =
        (allClowSeqs n).map (ValidClowSeq.evalTerm A) from by simp [allClowSeqs]]
    exact (List.sum_toFinset _ (allClowSeqs_nodup n)).symm
  rw [hsum_all]
  let good := (allClowSeqs n).toFinset.filter (fun cs => (cs.flatMap Clow.verts).Nodup)
  let bad := (allClowSeqs n).toFinset.filter (fun cs => ¬ (cs.flatMap Clow.verts).Nodup)
  have hsplit : ∑ cs ∈ (allClowSeqs n).toFinset, ValidClowSeq.evalTerm A cs =
      ∑ cs ∈ good, ValidClowSeq.evalTerm A cs + ∑ cs ∈ bad, ValidClowSeq.evalTerm A cs :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hbad_zero : ∑ cs ∈ bad, ValidClowSeq.evalTerm A cs = 0 := by
    refine Finset.sum_involution (fun cs _ => toggleClows cs) ?_ ?_ ?_ ?_
    · intro cs hcs
      have hbad := (Finset.mem_filter.mp hcs).2
      have hmem := (allClowSeqs_mem_iff hn cs).mp (List.mem_toFinset.mp (Finset.mem_filter.mp hcs).1)
      have hsp := (toggleClows_isClowSeq_spec cs hmem).2 hbad
      rw [hsp.2.2.2.1 R A, add_neg_cancel]
    · intro cs hcs _
      have hbad := (Finset.mem_filter.mp hcs).2
      have hmem := (allClowSeqs_mem_iff hn cs).mp (List.mem_toFinset.mp (Finset.mem_filter.mp hcs).1)
      exact (toggleClows_isClowSeq_spec cs hmem).2 hbad |>.1
    · intro cs hcs
      have hbad := (Finset.mem_filter.mp hcs).2
      have hmem := (allClowSeqs_mem_iff hn cs).mp (List.mem_toFinset.mp (Finset.mem_filter.mp hcs).1)
      have hsp := (toggleClows_isClowSeq_spec cs hmem).2 hbad
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((allClowSeqs_mem_iff hn _).mpr hsp.2.1), hsp.2.2.1⟩
    · intro cs hcs
      have hbad := (Finset.mem_filter.mp hcs).2
      have hmem := (allClowSeqs_mem_iff hn cs).mp (List.mem_toFinset.mp (Finset.mem_filter.mp hcs).1)
      exact (toggleClows_isClowSeq_spec cs hmem).2 hbad |>.2.2.2.2
  rw [hsplit, hbad_zero, add_zero]

end PNP.MahajanVinayDetCore







