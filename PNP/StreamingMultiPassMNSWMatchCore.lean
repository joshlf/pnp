/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HiddenPointerChasingMultipassLBCore

/-!
# Unconditional `MNSW '98` `Ω(k / p²)` Pointer-Chasing and Layered `Ω(n²)` Reachability Lower Bounds

This module packages clean `p`-pass streaming space lower bounds bridged directly from
`PNP.HiddenPointerChasingMultipassLBCore` (`multipass_iterBlockSelect_r_minus_1_lb` and
`multipass_iterBlockSelect_wrong_start_lb`, originally derived via Miltersen–Nisan–Safra–Wigderson
`MNSW '98` asymmetric round elimination) together with the dense directed layered reachability
(`DiGraph` on `PCVert r n`) model needed to separate true `Θ(p n²)` hidden-pointer graphs from
sparse out-degree-1 `PCGraph` instances:

1. **Multi-Pass `MNSW '98` Pointer-Chasing Lower Bounds (`mnsw98_multipass_pointer_chasing_*`):**
   - For every `p ≥ 1`, any `p`-pass randomized streaming algorithm solving the `2p`-round
     pointer-chasing task `iterBlockSelect (List.replicate (2 * p) k) .alice` in Bob-first
     edge order `sB y ++ sA x` (or under arbitrary stream permutations `es.Perm (sA x ++ sB y)`)
     with error `≤ 1 / 6` must satisfy `2 * k ≤ 9 * (2 * p) ^ 2 * S` (`S = Ω(k / p²)`).
   - For the `(2p - 1)`-round wrong-start Alice-first order `sA x ++ sB y`,
     `2 * k ≤ 9 * (2 * p - 1) ^ 2 * S ≤ 9 * (2 * p) ^ 2 * S` holds unconditionally.
   - Contrasts `S = Ω(k / p²)` unconditionally with the right-start `2p`-round `O(log k)`-bit
     per-round deterministic protocol `iterBlockSelect_right_player_ub`.

2. **Directed Layered Graphs & Unconditional `1`-Pass `Ω(n²)` Wall (`hiddenPC_onePass_omega_n_sq_lb`):**
   - Defines loopless directed graphs `DiGraph V`, directed walk reachability `DiReachable`, and
     layered digraphs `IsLayeredDiGraph` on `PCVert r n` (`r * n²` potential directed edges via
     `fullLayeredDiGraph r n`).
   - Embeds `Index_{n²}` directly into `3`-layer (`4n`-vertex) `IsLayeredDiGraph` reachability,
     proving `2 * n ^ 2 ≤ 9 * S` unconditionally for every `1`-pass `S`-bit randomized algorithm
     and ruling out `O(p n log n)` space (`fullTablePCAlgo` is impossible on dense `DiGraph`).

## Citations
- Peter Bro Miltersen, Noam Nisan, Shmuel Safra, and Avi Wigderson (1998), *On Data Structures
  and Asymmetric Communication Complexity*, *Journal of Computer and System Sciences*
  **57**(1):37–49, `doi:10.1006/jcss.1998.1577`.
- Sepehr Assadi, Yu Chen, and Sanjeev Khanna (2019), *Polynomial Pass Lower Bounds for Graph
  Streaming Algorithms*, *STOC 2019*, pp. 265–276, `doi:10.1145/3313276.3316361`.
- Sepehr Assadi and Ran Raz (2020), *Near-Quadratic Lower Bounds for Two-Pass Graph Streaming
  Algorithms*, *FOCS 2020*, pp. 342–353, `doi:10.1109/FOCS46700.2020.00040`.
-/

set_option autoImplicit false

namespace PNP.StreamingMultiPassMNSWMatchCore

open Finset
open PNP.MNSW98AsymmetricCommCore
open PNP.MNSW98RoundEliminationCore
open PNP.MNSW98CellProbePredecessorTheorem
open PNP.HiddenPointerChasingMultipassLBCore
open PNP.BooleanHiddenHypermatchingAndMaxCutLBCore

/-! ## Section 1: Unconditional `MNSW '98` `p`-Pass `Ω(k / p²)` Pointer-Chasing Lower Bounds -/

private theorem multipass_iterBlockSelect_r_minus_1_cast {Item : Type} {m k S r : ℕ}
    (hk : 0 < k) (hr : r = 2 * m + 2)
    (sA : IterAlice (List.replicate r k) .alice → List Item)
    (sB : IterBob (List.replicate r k) .alice → List Item)
    (A : RandMultiPassStreamAlgo Item Bool S)
    (hA : ∀ x y, 1 - (1 / 6 : ℝ) ≤ A.successProb (m + 1) (sB y ++ sA x)
      (iterBlockSelect (List.replicate r k) .alice x y)) :
    2 * k ≤ 9 * r ^ 2 * S := by
  subst hr
  exact multipass_iterBlockSelect_r_minus_1_lb hk sA sB A hA

private theorem multipass_iterBlockSelect_wrong_start_cast {Item : Type} {m k S r : ℕ}
    (hk : 0 < k) (hr : r = 2 * m + 1)
    (sA : IterAlice (List.replicate r k) .alice → List Item)
    (sB : IterBob (List.replicate r k) .alice → List Item)
    (A : RandMultiPassStreamAlgo Item Bool S)
    (hA : A.SolvesFn (m + 1) sA sB (iterBlockSelect (List.replicate r k) .alice) (1 / 6)) :
    2 * k ≤ 9 * r ^ 2 * S := by
  subst hr
  exact multipass_iterBlockSelect_wrong_start_lb hk sA sB A hA

/-- **Unconditional `MNSW '98` `p`-Pass Pointer-Chasing Lower Bound (Bob-First `sB y ++ sA x`):**
For any pass budget `p ≥ 1` (`2 * p` communication rounds), any `p`-pass `S`-bit public-coin
randomized streaming algorithm solving `iterBlockSelect (List.replicate (2 * p) k) .alice` on the
adversarial Bob-first stream `sB y ++ sA x` with error `≤ 1 / 6` must satisfy
`2 * k ≤ 9 * (2 * p) ^ 2 * S` (`S = Ω(k / p²)`). -/
theorem mnsw98_multipass_pointer_chasing_bob_first_lb {Item : Type} {p k S : ℕ}
    (hp : 1 ≤ p) (hk : 0 < k)
    (sA : IterAlice (List.replicate (2 * p) k) .alice → List Item)
    (sB : IterBob (List.replicate (2 * p) k) .alice → List Item)
    (A : RandMultiPassStreamAlgo Item Bool S)
    (hA : ∀ x y, 1 - (1 / 6 : ℝ) ≤ A.successProb p (sB y ++ sA x)
      (iterBlockSelect (List.replicate (2 * p) k) .alice x y)) :
    2 * k ≤ 9 * (2 * p) ^ 2 * S := by
  cases p with
  | zero => omega
  | succ m =>
      exact multipass_iterBlockSelect_r_minus_1_cast hk (by ring) sA sB A hA

/-- **Unconditional `MNSW '98` `p`-Pass Pointer-Chasing Lower Bound (Permutation-Invariant Streams):**
Any `p`-pass (`1 ≤ p`) `S`-bit streaming algorithm solving `iterBlockSelect (List.replicate (2 * p) k) .alice`
over every permutation `es` of `sA x ++ sB y` with error `≤ 1 / 6` must use `2 * k ≤ 9 * (2 * p) ^ 2 * S`. -/
theorem mnsw98_multipass_pointer_chasing_perm_lb {Item : Type} {p k S : ℕ}
    (hp : 1 ≤ p) (hk : 0 < k)
    (sA : IterAlice (List.replicate (2 * p) k) .alice → List Item)
    (sB : IterBob (List.replicate (2 * p) k) .alice → List Item)
    (A : RandMultiPassStreamAlgo Item Bool S)
    (hA : ∀ x y (es : List Item), es.Perm (sA x ++ sB y) →
      1 - (1 / 6 : ℝ) ≤ A.successProb p es
        (iterBlockSelect (List.replicate (2 * p) k) .alice x y)) :
    2 * k ≤ 9 * (2 * p) ^ 2 * S :=
  mnsw98_multipass_pointer_chasing_bob_first_lb hp hk sA sB A fun x y =>
    hA x y (sB y ++ sA x) List.perm_append_comm

/-- **Unconditional `MNSW '98` `p`-Pass Pointer-Chasing Lower Bound (Alice-First `2p - 1` Rounds):**
In Alice-first stream order `sA x ++ sB y` on `(2 * p - 1)` rounds, any `p`-pass `S`-bit algorithm
solving `iterBlockSelect (List.replicate (2 * p - 1) k) .alice` with error `≤ 1 / 6` satisfies both
`2 * k ≤ 9 * (2 * p - 1) ^ 2 * S` and `2 * k ≤ 9 * (2 * p) ^ 2 * S`. -/
theorem mnsw98_multipass_pointer_chasing_alice_first_lb {Item : Type} {p k S : ℕ}
    (hp : 1 ≤ p) (hk : 0 < k)
    (sA : IterAlice (List.replicate (2 * p - 1) k) .alice → List Item)
    (sB : IterBob (List.replicate (2 * p - 1) k) .alice → List Item)
    (A : RandMultiPassStreamAlgo Item Bool S)
    (hA : A.SolvesFn p sA sB (iterBlockSelect (List.replicate (2 * p - 1) k) .alice) (1 / 6)) :
    2 * k ≤ 9 * (2 * p - 1) ^ 2 * S ∧ 2 * k ≤ 9 * (2 * p) ^ 2 * S := by
  cases p with
  | zero => omega
  | succ m =>
      have hlb : 2 * k ≤ 9 * (2 * (m + 1) - 1) ^ 2 * S :=
        multipass_iterBlockSelect_wrong_start_cast hk (by omega) sA sB A hA
      have hmono : 9 * (2 * (m + 1) - 1) ^ 2 * S ≤ 9 * (2 * (m + 1)) ^ 2 * S := by
        have hsq : (2 * (m + 1) - 1) ^ 2 ≤ (2 * (m + 1)) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        exact Nat.mul_le_mul_right S (Nat.mul_le_mul_left 9 hsq)
      exact ⟨hlb, le_trans hlb hmono⟩

/-- **`MNSW '98` `O(p log k)` Right-Order vs. `Ω(k / p²)` Wrong-Order Dichotomy:**
Pairs the exact deterministic `(2 * p)`-round `Nat.clog 2 k`-bit-per-round upper bound
(`iterBlockSelect_right_player_ub`) against the unconditional `2 * k ≤ 9 * (2 * p) ^ 2 * S`
lower bound for permutation-invariant / Bob-first streaming algorithms, plus the explicit witness
that no `S`-bit `p`-pass streaming algorithm can succeed when `k ≥ 18 * p ^ 2 * S + 1`. -/
theorem mnsw98_order_sensitive_vs_round_ub_separation :
    (∀ (p k : ℕ) (hk : 0 < k),
      (iterBlockSelect_right_player_ub hk (Nat.le_pow_clog (by norm_num) k) (2 * p) .alice).ComputesFn
        (iterBlockSelect (List.replicate (2 * p) k) .alice)) ∧
    (∀ {Item : Type} {p k S : ℕ}, 1 ≤ p → 0 < k →
      ∀ (sA : IterAlice (List.replicate (2 * p) k) .alice → List Item)
        (sB : IterBob (List.replicate (2 * p) k) .alice → List Item)
        (A : RandMultiPassStreamAlgo Item Bool S),
      (∀ x y, 1 - (1 / 6 : ℝ) ≤ A.successProb p (sB y ++ sA x)
        (iterBlockSelect (List.replicate (2 * p) k) .alice x y)) →
      2 * k ≤ 9 * (2 * p) ^ 2 * S) ∧
    (∀ {Item : Type} (p S : ℕ), 1 ≤ p →
      ∀ (sA : IterAlice (List.replicate (2 * p) (18 * p ^ 2 * S + 1)) .alice → List Item)
        (sB : IterBob (List.replicate (2 * p) (18 * p ^ 2 * S + 1)) .alice → List Item)
        (A : RandMultiPassStreamAlgo Item Bool S),
      ¬ (∀ x y, 1 - (1 / 6 : ℝ) ≤ A.successProb p (sB y ++ sA x)
        (iterBlockSelect (List.replicate (2 * p) (18 * p ^ 2 * S + 1)) .alice x y))) := by
  refine ⟨fun p k hk =>
      iterBlockSelect_right_player_ub_spec hk (Nat.le_pow_clog (by norm_num) k) (2 * p) .alice,
    fun hp hk sA sB A hA => mnsw98_multipass_pointer_chasing_bob_first_lb hp hk sA sB A hA,
    fun {Item} p S hp sA sB A hA => ?_⟩
  have hlb := mnsw98_multipass_pointer_chasing_bob_first_lb hp
    (by omega : 0 < 18 * p ^ 2 * S + 1) sA sB A hA
  have hcalc : 9 * (2 * p) ^ 2 * S = 36 * p ^ 2 * S := by ring
  have hcalc2 : 2 * (18 * p ^ 2 * S + 1) = 36 * p ^ 2 * S + 2 := by ring
  rw [hcalc] at hlb
  omega

/-! ## Section 2: Directed Graphs `DiGraph` & Dense Layered `PCVert r n` Model (`Θ(r · n²)`) -/

/-- A finite loopless directed graph on vertex type `V`. -/
@[ext]
structure DiGraph (V : Type*) where
  -- Directed edge set `(u, v)` meaning edge `u → v`.
  edges : Finset (V × V)
  -- Looplessness: no self-loops `(u, u)`.
  loopless : ∀ e ∈ edges, e.1 ≠ e.2

/-- Length-`k` directed walk predicate on a `DiGraph`. -/
def HasDiWalk {V : Type*} (G : DiGraph V) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w, HasDiWalk G k u w ∧ (w, v) ∈ G.edges

/-- Bounded directed `s-t` reachability on a finite `DiGraph`: `∃ k ≤ |V|, HasDiWalk G k s t`. -/
def DiReachable {V : Type*} [Fintype V] (G : DiGraph V) (s t : V) : Prop :=
  ∃ k : ℕ, k ≤ Fintype.card V ∧ HasDiWalk G k s t

/-- A directed graph on `PCVert r n` is layered if every edge moves strictly from layer `ℓ`
to layer `ℓ + 1` (preventing backward edges and allowing arbitrary `O(n²)` cross-layer fanout). -/
def IsLayeredDiGraph {r n : ℕ} (G : DiGraph (PCVert r n)) : Prop :=
  ∀ e ∈ G.edges, e.2.1.1 = e.1.1.1 + 1

/-- In a layered `DiGraph`, every `k`-step directed walk advances the layer coordinate by `k`. -/
theorem hasDiWalk_layered_layer {r n : ℕ} (G : DiGraph (PCVert r n))
    (hlay : IsLayeredDiGraph G) :
    ∀ k (u v : PCVert r n), HasDiWalk G k u v → v.1.1 = u.1.1 + k
  | 0, _, _, h => by cases h; rfl
  | k + 1, u, v, ⟨w, hw, he⟩ => by
      have ih := hasDiWalk_layered_layer G hlay k u w hw
      have step := hlay (w, v) he
      dsimp only at ih step ⊢
      omega

/-- In a layered `DiGraph (PCVert r n)`, bounded reachability `(0, s₀) ⇝ (r, target)` holds iff
there exists an exact length-`r` directed walk `(0, s₀) ⇝ (r, target)`. -/
theorem diReachable_layered_iff_exact {r n : ℕ} (G : DiGraph (PCVert r n))
    (hlay : IsLayeredDiGraph G) (s₀ target : Fin n) :
    DiReachable G (⟨0, Nat.zero_lt_succ r⟩, s₀) (⟨r, Nat.lt_succ_self r⟩, target) ↔
      HasDiWalk G r (⟨0, Nat.zero_lt_succ r⟩, s₀) (⟨r, Nat.lt_succ_self r⟩, target) := by
  constructor
  · rintro ⟨k, _, hk⟩
    have hlayer := hasDiWalk_layered_layer G hlay k _ _ hk
    simp only at hlayer
    have hkr : k = r := by omega
    subst hkr
    exact hk
  · intro hr
    refine ⟨r, ?_, hr⟩
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    cases n with
    | zero => exact Fin.elim0 s₀
    | succ m =>
        have h1 : r ≤ r + 1 := Nat.le_succ r
        have h2 : r + 1 ≤ (r + 1) * (m + 1) := Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ m)
        exact le_trans h1 h2

/-- Complete bipartite-layered directed graph on `PCVert r n`, containing all `r * n ^ 2`
forward cross-layer edges `(ℓ, u) → (ℓ + 1, v)`. -/
def fullLayeredDiGraph (r n : ℕ) : DiGraph (PCVert r n) where
  edges := Finset.univ.image fun p : Fin r × Fin n × Fin n =>
    ((⟨p.1.1, Nat.lt_succ_of_lt p.1.isLt⟩, p.2.1),
     (⟨p.1.1 + 1, Nat.succ_lt_succ p.1.isLt⟩, p.2.2))
  loopless e he := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at he
    rcases he with ⟨p, rfl⟩
    intro heq
    have hl := congrArg (fun v : PCVert r n => v.1.1) heq
    dsimp at hl
    omega

/-- `fullLayeredDiGraph r n` is a valid layered `DiGraph` with exact edge cardinality `r * n ^ 2`. -/
theorem fullLayeredDiGraph_layered_and_card (r n : ℕ) :
    IsLayeredDiGraph (fullLayeredDiGraph r n) ∧
    (fullLayeredDiGraph r n).edges.card = r * n ^ 2 := by
  constructor
  · intro e he
    simp only [fullLayeredDiGraph, Finset.mem_image, Finset.mem_univ, true_and] at he
    rcases he with ⟨p, rfl⟩
    rfl
  · unfold fullLayeredDiGraph
    have hinj : Function.Injective (fun p : Fin r × Fin n × Fin n =>
        (((⟨p.1.1, Nat.lt_succ_of_lt p.1.isLt⟩, p.2.1),
          (⟨p.1.1 + 1, Nat.succ_lt_succ p.1.isLt⟩, p.2.2)) : PCVert r n × PCVert r n)) := by
      rintro ⟨ℓ₁, u₁, v₁⟩ ⟨ℓ₂, u₂, v₂⟩ h
      have h1 : ℓ₁ = ℓ₂ := Fin.ext (congrArg (fun q : PCVert r n × PCVert r n => q.1.1.1) h)
      have h2 : u₁ = u₂ := Fin.ext (congrArg (fun q : PCVert r n × PCVert r n => q.1.2.1) h)
      have h3 : v₁ = v₂ := Fin.ext (congrArg (fun q : PCVert r n × PCVert r n => q.2.2.1) h)
      subst h1; subst h2; subst h3; rfl
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring

/-! ## Section 3: Unconditional `1`-Pass `Ω(n²)` Lower Bound on `3`-Layer `DiGraph` Reachability -/

/-- Explicit equivalence `Fin (n * n) ≃ Fin n × Fin n` for indexing the middle bipartite layer. -/
def finSqEquiv (n : ℕ) (hn : 0 < n) : Fin (n * n) ≃ Fin n × Fin n where
  toFun k := (⟨k.1 / n, Nat.div_lt_of_lt_mul k.isLt⟩, ⟨k.1 % n, Nat.mod_lt _ hn⟩)
  invFun p := ⟨p.1.1 * n + p.2.1, by
    have h1 : p.1.1 * n + p.2.1 < (p.1.1 + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right n p.1.isLt)⟩
  left_inv k := by
    ext
    simp only
    exact Nat.div_add_mod' k.1 n
  right_inv p := by
    rcases p with ⟨u, v⟩
    ext
    · simp only
      rw [Nat.mul_comm u.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
    · simp only
      rw [Nat.mul_comm u.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]

/-- Alice's `n²`-bit layer-`1 → 2` directed edge list in `PCVert 3 n`: emits `(1, u) → (2, v)`
whenever `x (u, v) = true`. -/
def sqReachAliceStream {n : ℕ} (x : Fin n × Fin n → Bool) :
    List (PCVert 3 n × PCVert 3 n) :=
  ((List.finRange n).flatMap fun u =>
    (List.finRange n).map fun v => (u, v)).filterMap fun p =>
      if x p then some ((⟨1, by decide⟩, p.1), (⟨2, by decide⟩, p.2)) else none

/-- Bob's `2`-edge layer-`0 → 1` and layer-`2 → 3` edge list querying pair `(a, b) : Fin n × Fin n`. -/
def sqReachBobStream {n : ℕ} (hn : 0 < n) (ab : Fin n × Fin n) :
    List (PCVert 3 n × PCVert 3 n) :=
  [((⟨0, by decide⟩, ⟨0, hn⟩), (⟨1, by decide⟩, ab.1)),
   ((⟨2, by decide⟩, ab.2), (⟨3, by decide⟩, ⟨0, hn⟩))]

private theorem mem_sqReachAliceStream_iff {n : ℕ} (x : Fin n × Fin n → Bool)
    (e : PCVert 3 n × PCVert 3 n) :
    e ∈ sqReachAliceStream x ↔
      ∃ u v : Fin n, x (u, v) = true ∧ e = ((⟨1, by decide⟩, u), (⟨2, by decide⟩, v)) := by
  unfold sqReachAliceStream
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨u, v⟩, _, hp⟩
    by_cases hx : x (u, v) = true
    · simp only [hx, ↓reduceIte, Option.some.injEq] at hp
      exact ⟨u, v, hx, hp.symm⟩
    · simp [hx] at hp
  · rintro ⟨u, v, hx, rfl⟩
    refine ⟨(u, v), List.mem_flatMap.mpr ⟨u, List.mem_finRange _,
      List.mem_map.mpr ⟨v, List.mem_finRange _, rfl⟩⟩, ?_⟩
    simp [hx]

/-- Concrete layered `DiGraph` constructed from `sqReachAliceStream x ++ sqReachBobStream hn ab`. -/
def sqReachDiGraph {n : ℕ} (hn : 0 < n) (x : Fin n × Fin n → Bool) (ab : Fin n × Fin n) :
    DiGraph (PCVert 3 n) where
  edges := (sqReachAliceStream x ++ sqReachBobStream hn ab).toFinset
  loopless e he := by
    rw [List.mem_toFinset, List.mem_append] at he
    rcases he with hA | hB
    · rcases (mem_sqReachAliceStream_iff x e).mp hA with ⟨u, v, _, rfl⟩
      intro heq
      have hl := congrArg (fun q : PCVert 3 n => q.1.1) heq
      dsimp at hl
      omega
    · simp only [sqReachBobStream, List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl <;> intro heq <;>
        have hl := congrArg (fun v : PCVert 3 n => v.1.1) heq <;> dsimp at hl <;> omega

/-- `sqReachDiGraph` is layered and its reachability `(0, 0) ⇝ (3, 0)` equals `x ab`. -/
theorem sqReachDiGraph_layered_and_iff {n : ℕ} (hn : 0 < n)
    (x : Fin n × Fin n → Bool) (ab : Fin n × Fin n) :
    IsLayeredDiGraph (sqReachDiGraph hn x ab) ∧
    (DiReachable (sqReachDiGraph hn x ab) (⟨0, by decide⟩, ⟨0, hn⟩)
        (⟨3, by decide⟩, ⟨0, hn⟩) ↔ x ab = true) := by
  have hlay : IsLayeredDiGraph (sqReachDiGraph hn x ab) := by
    intro e he
    simp only [sqReachDiGraph, List.mem_toFinset, List.mem_append] at he
    rcases he with hA | hB
    · rcases (mem_sqReachAliceStream_iff x e).mp hA with ⟨u, v, _, rfl⟩
      rfl
    · simp only [sqReachBobStream, List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl <;> rfl
  refine ⟨hlay, ?_⟩
  have h01 : ∀ w : PCVert 3 n,
      ((⟨0, by decide⟩, ⟨0, hn⟩), w) ∈ (sqReachDiGraph hn x ab).edges ↔
        w = (⟨1, by decide⟩, ab.1) := by
    intro w
    simp only [sqReachDiGraph, List.mem_toFinset, List.mem_append, mem_sqReachAliceStream_iff,
      sqReachBobStream, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨u, v, _, heq⟩ | hB)
      · have hl := congrArg (fun q : PCVert 3 n => q.1.1) (Prod.mk.inj heq).1
        dsimp at hl
        omega
      · rcases hB with h1 | h2
        · exact (Prod.mk.inj h1).2
        · have hl := congrArg (fun v : PCVert 3 n => v.1.1) (Prod.mk.inj h2).1
          dsimp at hl
          omega
    · intro hw
      right; left; rw [hw]
  have h23 : ∀ w : PCVert 3 n,
      (w, (⟨3, by decide⟩, ⟨0, hn⟩)) ∈ (sqReachDiGraph hn x ab).edges ↔
        w = (⟨2, by decide⟩, ab.2) := by
    intro w
    simp only [sqReachDiGraph, List.mem_toFinset, List.mem_append, mem_sqReachAliceStream_iff,
      sqReachBobStream, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨u, v, _, heq⟩ | hB)
      · have hl := congrArg (fun q : PCVert 3 n => q.1.1) (Prod.mk.inj heq).2
        dsimp at hl
        omega
      · rcases hB with h1 | h2
        · have hl := congrArg (fun v : PCVert 3 n => v.1.1) (Prod.mk.inj h1).2
          dsimp at hl
          omega
        · exact (Prod.mk.inj h2).1
    · intro hw
      right; right; rw [hw]
  have h12 : ∀ u v : Fin n,
      ((⟨1, by decide⟩, u), (⟨2, by decide⟩, v)) ∈ (sqReachDiGraph hn x ab).edges ↔
        x (u, v) = true := by
    intro u v
    simp only [sqReachDiGraph, List.mem_toFinset, List.mem_append, mem_sqReachAliceStream_iff,
      sqReachBobStream, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨u', v', hx, heq⟩ | hB)
      · have hp1 := (Prod.mk.inj heq).1
        have hp2 := (Prod.mk.inj heq).2
        have hu : u = u' := Fin.ext (congrArg (fun q : PCVert 3 n => q.2.1) hp1)
        have hv : v = v' := Fin.ext (congrArg (fun q : PCVert 3 n => q.2.1) hp2)
        subst hu; subst hv
        exact hx
      · rcases hB with h1 | h2
        · have hl := congrArg (fun q : PCVert 3 n => q.1.1) (Prod.mk.inj h1).1
          dsimp at hl
          omega
        · have hl := congrArg (fun q : PCVert 3 n => q.1.1) (Prod.mk.inj h2).1
          dsimp at hl
          omega
    · intro hx
      left
      exact ⟨u, v, hx, rfl⟩
  rw [diReachable_layered_iff_exact _ hlay]
  constructor
  · rintro ⟨w₂, ⟨w₁, ⟨s₀, hw₀, h0w₁⟩, h1w₂⟩, h23w₂⟩
    cases hw₀
    have hw1_eq := (h01 w₁).mp h0w₁
    have hw2_eq := (h23 w₂).mp h23w₂
    subst hw1_eq; subst hw2_eq
    exact (h12 ab.1 ab.2).mp h1w₂
  · intro hx
    refine ⟨(⟨2, by decide⟩, ab.2),
      ⟨(⟨1, by decide⟩, ab.1), ⟨_, rfl, (h01 _).mpr rfl⟩, (h12 ab.1 ab.2).mpr hx⟩,
      (h23 _).mpr rfl⟩

/-- **Unconditional `1`-Pass `Ω(n²)` Layered `DiGraph` Reachability Lower Bound
(`hiddenPC_onePass_omega_n_sq_lb`):**
Any `1`-pass `S`-bit public-coin randomized streaming algorithm deciding `DiReachable` on all
`3`-layer `4 * n`-vertex layered `DiGraph` edge streams `(sqReachAliceStream x ++ sqReachBobStream hn ab)`
with error `≤ 1 / 6` must use at least `2 * n ^ 2 ≤ 9 * S` bits (`S = Ω(n²)`). -/
theorem hiddenPC_onePass_omega_n_sq_lb {n S : ℕ} (hn : 0 < n)
    (A : RandMultiPassStreamAlgo (PCVert 3 n × PCVert 3 n) Bool S)
    (hA : ∀ (G : DiGraph (PCVert 3 n)) (es : List (PCVert 3 n × PCVert 3 n)),
      IsLayeredDiGraph G → es.toFinset = G.edges →
      ∀ (reach : Bool),
        (reach = true ↔ DiReachable G (⟨0, by decide⟩, ⟨0, hn⟩) (⟨3, by decide⟩, ⟨0, hn⟩)) →
        1 - (1 / 6 : ℝ) ≤ A.successProb 1 es reach) :
    2 * n ^ 2 ≤ 9 * S := by
  let eSq := finSqEquiv n hn
  let sA : IterAlice (List.replicate 1 (n * n)) .alice → List (PCVert 3 n × PCVert 3 n) :=
    fun xs => sqReachAliceStream (fun p => xs (eSq.symm p))
  let sB : IterBob (List.replicate 1 (n * n)) .alice → List (PCVert 3 n × PCVert 3 n) :=
    fun iy => sqReachBobStream hn (eSq iy.1)
  have hsol : A.SolvesFn 1 sA sB (iterBlockSelect (List.replicate 1 (n * n)) .alice) (1 / 6) := by
    intro xs iy
    let x' : Fin n × Fin n → Bool := fun p => xs (eSq.symm p)
    let ab := eSq iy.1
    have hprop := sqReachDiGraph_layered_and_iff hn x' ab
    have hreach : xs iy.1 = true ↔
        DiReachable (sqReachDiGraph hn x' ab)
          (⟨0, by decide⟩, ⟨0, hn⟩) (⟨3, by decide⟩, ⟨0, hn⟩) := by
      rw [hprop.2]
      simp only [x', ab, eSq.symm_apply_apply]
      rfl
    exact hA (sqReachDiGraph hn x' ab) (sqReachAliceStream x' ++ sqReachBobStream hn ab)
      hprop.1 rfl (xs iy.1) hreach
  have hlb := @multipass_iterBlockSelect_wrong_start_lb _ 0 (n * n) S (Nat.mul_pos hn hn)
    sA sB A hsol
  simpa [sq] using hlb

/-- **Impossibility of `O(p n log n)` Space on Dense Layered `DiGraph` Reachability
(`hiddenPC_onePass_beats_nlogn_impossible`):**
Concrete arithmetic witness contrasting `fullTablePCAlgo`'s `O(p n log n)` space on sparse
out-degree-1 `PCGraph` with `hiddenPC_onePass_omega_n_sq_lb` on dense `IsLayeredDiGraph`: for any
multiplier `C`, setting `n = max (9 * C) 4 ^ 2` guarantees `2 * n ^ 2 > 9 * (C * n * Nat.clog 2 n)`,
so NO `1`-pass `O(n log n)`-bit randomized algorithm can solve layered `3`-hop `DiGraph` reachability. -/
theorem hiddenPC_onePass_beats_nlogn_impossible (C : ℕ) :
    let n := (max (9 * C) 4) ^ 2
    ∃ hn : 0 < n,
      ∀ (A : RandMultiPassStreamAlgo (PCVert 3 n × PCVert 3 n) Bool (C * n * Nat.clog 2 n)),
      ¬ (∀ (G : DiGraph (PCVert 3 n)) (es : List (PCVert 3 n × PCVert 3 n)),
          IsLayeredDiGraph G → es.toFinset = G.edges →
          ∀ (reach : Bool),
            (reach = true ↔ DiReachable G (⟨0, by decide⟩, ⟨0, hn⟩) (⟨3, by decide⟩, ⟨0, hn⟩)) →
            1 - (1 / 6 : ℝ) ≤ A.successProb 1 es reach) := by
  intro n
  let m := max (9 * C) 4
  have hm4 : 4 ≤ m := le_max_right _ _
  have hm9C : 9 * C ≤ m := le_max_left _ _
  have hn0 : 0 < n := by
    dsimp [n]
    exact Nat.pow_pos (by omega : 0 < m)
  refine ⟨hn0, fun A hA => ?_⟩
  have hlb := hiddenPC_onePass_omega_n_sq_lb hn0 A hA
  have hsq_pow : ∀ k : ℕ, 4 ≤ k → k ^ 2 ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
        have h2k : 2 * k + 1 ≤ k ^ 2 := by nlinarith
        calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
          _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add ih (le_trans h2k ih)
          _ = 2 ^ (k + 1) := by ring
  have hclog_le : Nat.clog 2 n ≤ m :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (hsq_pow m hm4)
  have h9c_le : 9 * C * Nat.clog 2 n ≤ n := by
    calc 9 * C * Nat.clog 2 n ≤ m * m := Nat.mul_le_mul hm9C hclog_le
      _ = n := by dsimp [n, m]; ring
  have hlt : 9 * (C * n * Nat.clog 2 n) < 2 * n ^ 2 := by
    calc 9 * (C * n * Nat.clog 2 n) = (9 * C * Nat.clog 2 n) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n h9c_le
      _ = n ^ 2 := by ring
      _ < 2 * n ^ 2 := by
          have : 0 < n ^ 2 := Nat.pow_pos hn0
          omega
  omega

end PNP.StreamingMultiPassMNSWMatchCore
