/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.AKLLR79GraphRandomWalkCore
import PNP.AKLLR79CoverTimeAndUTSCore

/-!
# AKLLR (1979) Flagship Theorems: `USTCON ∈ RL`, `USTCON ∈ L/poly`, and Sharpness Witnesses

This module proves the flagship complexity-theoretic theorems and concrete sharpness witnesses of
Romas Aleliunas, Richard M. Karp, Richard J. Lipton, László Lovász, and Charles Rackoff,
*Random walks, universal traversal sequences, and the complexity of maze problems*,
*20th Annual Symposium on Foundations of Computer Science (FOCS 1979)*, pp. 218–223, 1979
(`doi:10.1109/sfcs.1979.34`).

## Main Results

1. **Connected-Component Restriction & Self-Loop Regularization (`Section 1`):**
   - Restricts any (possibly disconnected) `PortGraph n d` to the connected component of a start
     vertex `s` (`compPortGraph G s`), obtaining a connected `PortGraph m d` (`1 ≤ m ≤ n`) with
     exact walk and visited-set commutativity (`compPortGraph_walkPort`, `compPortGraph_visitedPort`).
   - Pads any simple/bounded-degree `UndirGraph n` via self-loops into a `PortGraph n d` while
     preserving exact `s–t` reachability (`padToPortGraph_reachable_iff`).
2. **AKLLR (1979) Theorem 1 (`akllr79_ustcon_in_rl`) — `USTCON ∈ RL` (`Section 2`):**
   - Formalizes the explicit `O(log (n * d))`-space randomized walk state `(cur, step, reached)`
     and proves exact one-sided error: acceptance probability `= 0` when `s` and `t` are
     disconnected, and `≥ 1 - 2⁻ᵏ` (`≥ 1/2` for `k = 1`) at horizon `k * 4 d n (n - 1)` when `s`
     and `t` are connected.
3. **AKLLR (1979) Theorem 2 (`akllr79_ustcon_in_l_poly`) — `USTCON ∈ L/poly` (`Section 3`):**
   - Hardwires an all-sizes polynomial-length Universal Traversal Sequence `U`
     (`|U| = utsAllLen n d ≤ 12 d² n³ (⌊log₂(n d)⌋ + 1)`) as non-uniform advice for a deterministic
     `O(log (n * d))`-space walker (`walkCheckU G t s U = true ↔ Reachable G.toUndirGraph s t`).
4. **Concrete Non-Vacuity & Sharpness Witnesses (`Section 4`):**
   - Exact hitting, commute, and cover-time computations on `K_3`, `P_4`, `C_4`, and general path
     graphs `P_n` (`pathGraph_commute_eq_two_m`: exact equality `C(i, i + 1) = 2 (n - 1) = 2 |E|`).
   - Kernel-verified short concrete Universal Traversal Sequences `uts32` (length `6`, covering all
     `32` connected `(3, 2)` port graphs) and `uts42` (length `14`, covering all `240` connected
     `(4, 2)` port graphs) via a formally verified involution checker `checkAllPairings` and `decide`.
   - **Directed-Graph Exponential Sharpness Counterexample (`akllr79_directed_lollipop_exp_hitting`):**
     The directed backward-reset chain on `n + 1` vertices has exact expected hitting time
     `2^(n + 1) - 2 ≥ 2^n` and finite-horizon hitting probability `≤ L / 2^n` (`< 1/2` for all
     `L < 2^(n - 1)`), proving undirectedness / edge reversibility is strictly necessary.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AKLLR79USTCONInRLAndUTSTheorem

open scoped BigOperators
open PNP.AKLLR79GraphRandomWalkCore
open PNP.AKLLR79CoverTimeAndUTSCore

/-! ## Section 1: Connected-Component Restriction and Self-Loop Regularization -/

section ComponentAndRegularization

/-- Connected component of vertex `s` in `G : PortGraph n d`. -/
noncomputable def compFinset {n d : Nat} (G : PortGraph n d) (s : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => Reachable G.toUndirGraph s v)

/-- The start vertex `s` belongs to its own connected component. -/
theorem self_mem_compFinset {n d : Nat} (G : PortGraph n d) (s : Fin n) :
    s ∈ compFinset G s := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, reachable_refl _ s⟩

/-- Size bounds `1 ≤ (compFinset G s).card ≤ n`. -/
theorem compFinset_card_bounds {n d : Nat} (G : PortGraph n d) (s : Fin n) :
    1 ≤ (compFinset G s).card ∧ (compFinset G s).card ≤ n := by
  refine ⟨Finset.card_pos.mpr ⟨s, self_mem_compFinset G s⟩, ?_⟩
  calc
    (compFinset G s).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = n := by simp

/-- Closure of `compFinset G s` under `G.rot`. -/
theorem rot_mem_compFinset {n d : Nat} (G : PortGraph n d) (s : Fin n)
    {v : Fin n} (hv : v ∈ compFinset G s) (p : Fin d) :
    (G.rot (v, p)).1 ∈ compFinset G s := by
  classical
  have hreach : Reachable G.toUndirGraph s v := (Finset.mem_filter.mp hv).2
  have hadj : Adj G.toUndirGraph v (G.rot (v, p)).1 := ⟨p, rfl⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  exact reachable_trans G.toUndirGraph hreach ⟨1, ReachableIn.step hadj (ReachableIn.refl _)⟩

/-- Canonical enumeration of the vertices in `compFinset G s`. -/
noncomputable def compEquiv {n d : Nat} (G : PortGraph n d) (s : Fin n) :
    Fin (compFinset G s).card ≃ {v : Fin n // v ∈ compFinset G s} :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (compFinset G s))).symm

/-- Induced `d`-regular `PortGraph` on the connected component of `s`. -/
noncomputable def compPortGraph {n d : Nat} (G : PortGraph n d) (s : Fin n) :
    PortGraph (compFinset G s).card d where
  rot := fun vp =>
    let r := G.rot ((compEquiv G s vp.1).1, vp.2)
    ((compEquiv G s).symm ⟨r.1, rot_mem_compFinset G s (compEquiv G s vp.1).2 vp.2⟩, r.2)
  rot_invol := fun ⟨i, p⟩ => by
    apply Prod.ext
    · apply (compEquiv G s).injective
      apply Subtype.ext
      dsimp only
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact congrArg Prod.fst (G.rot_invol ((compEquiv G s i).1, p))
    · dsimp only
      rw [Equiv.apply_symm_apply]
      exact congrArg Prod.snd (G.rot_invol ((compEquiv G s i).1, p))

/-- The image of `s` inside `compPortGraph G s`. -/
noncomputable def compStart {n d : Nat} (G : PortGraph n d) (s : Fin n) :
    Fin (compFinset G s).card :=
  (compEquiv G s).symm ⟨s, self_mem_compFinset G s⟩

/-- One-step commutativity between `compPortGraph G s` and `G`. -/
theorem compPortGraph_stepPort {n d : Nat} (G : PortGraph n d) (s : Fin n)
    (v : Fin (compFinset G s).card) (p : Fin d) :
    (compEquiv G s ((compPortGraph G s).stepPort v p)).1 =
      G.stepPort (compEquiv G s v).1 p := by
  simp [compPortGraph, PortGraph.stepPort]

/-- Walk commutativity between `compPortGraph G s` and `G`. -/
theorem compPortGraph_walkPort {n d : Nat} (G : PortGraph n d) (s : Fin n)
    (w : List (Fin d)) (v : Fin (compFinset G s).card) :
    (compEquiv G s ((compPortGraph G s).walkPort v w)).1 =
      G.walkPort (compEquiv G s v).1 w := by
  induction w generalizing v with
  | nil => rfl
  | cons p ps ih =>
    simp only [PortGraph.walkPort]
    rw [ih, compPortGraph_stepPort]

/-- Visited-set commutativity between `compPortGraph G s` and `G`. -/
theorem compPortGraph_visitedPort {n d : Nat} (G : PortGraph n d) (s : Fin n)
    (w : List (Fin d)) (v : Fin (compFinset G s).card) (u : Fin (compFinset G s).card) :
    (compEquiv G s u).1 ∈ G.visitedPort (compEquiv G s v).1 w ↔
      u ∈ (compPortGraph G s).visitedPort v w := by
  induction w generalizing v with
  | nil =>
    simp only [PortGraph.visitedPort, Finset.mem_singleton]
    constructor
    · intro h; exact (compEquiv G s).injective (Subtype.ext h)
    · rintro rfl; rfl
  | cons p ps ih =>
    simp only [PortGraph.visitedPort, Finset.mem_insert]
    rw [← compPortGraph_stepPort G s v p, ih]
    constructor
    · rintro (h | h)
      · exact Or.inl ((compEquiv G s).injective (Subtype.ext h))
      · exact Or.inr h
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr h

/-- `compPortGraph G s` is connected. -/
theorem compPortGraph_isConnected {n d : Nat} (G : PortGraph n d) (s : Fin n) :
    (compPortGraph G s).IsConnected := by
  classical
  have hreach_lift : ∀ {k : Nat} {u v : Fin n},
      ReachableIn G.toUndirGraph u v k →
      ∀ (a b : Fin (compFinset G s).card),
        (compEquiv G s a).1 = u → (compEquiv G s b).1 = v →
        ReachableIn (compPortGraph G s).toUndirGraph a b k := by
    intro k
    induction k with
    | zero =>
      intro u v h a b ha hb
      cases h with
      | refl =>
        have hab : a = b := (compEquiv G s).injective (Subtype.ext (ha.trans hb.symm))
        subst hab
        exact ReachableIn.refl a
    | succ k ih =>
      intro u v h a b ha hb
      cases h with
      | @step _ mid _ _ hadj hrest =>
        rcases hadj with ⟨p, hp⟩
        have hmid_mem : mid ∈ compFinset G s := by
          have : (G.rot ((compEquiv G s a).1, p)).1 = mid := by rw [ha]; exact hp
          rw [← this]
          exact rot_mem_compFinset G s (compEquiv G s a).2 p
        let mid' : Fin (compFinset G s).card := (compEquiv G s).symm ⟨mid, hmid_mem⟩
        have hmid_val : (compEquiv G s mid').1 = mid := by simp [mid']
        have hadj' : Adj (compPortGraph G s).toUndirGraph a mid' := by
          refine ⟨p, ?_⟩
          apply (compEquiv G s).injective
          apply Subtype.ext
          rw [hmid_val]
          have : (G.rot ((compEquiv G s a).1, p)).1 = mid := by rw [ha]; exact hp
          simpa [compPortGraph, PortGraph.toUndirGraph] using this
        exact ReachableIn.step hadj' (ih hrest mid' b hmid_val hb)
  intro u v
  have hu : Reachable G.toUndirGraph s (compEquiv G s u).1 :=
    (Finset.mem_filter.mp (compEquiv G s u).2).2
  have hv : Reachable G.toUndirGraph s (compEquiv G s v).1 :=
    (Finset.mem_filter.mp (compEquiv G s v).2).2
  obtain ⟨k, hk⟩ := reachable_trans G.toUndirGraph (reachable_symm G.toUndirGraph hu) hv
  exact ⟨k, hreach_lift hk u v rfl rfl⟩

/-- Self-loop padding of any `UndirGraph n` with `∀ v, G.deg v ≤ d` into a `d`-regular
`PortGraph n d`. Unused ports `(v, p)` with `G.deg v ≤ p.1` are fixed points (half-loops) of `rot`. -/
def padToPortGraph {n d : Nat} (G : UndirGraph n) (hle : ∀ v, G.deg v ≤ d) : PortGraph n d where
  rot := fun vp =>
    if h : vp.2.1 < G.deg vp.1 then
      let r := G.rot ⟨vp.1, ⟨vp.2.1, h⟩⟩
      (r.1, ⟨r.2.1, lt_of_lt_of_le r.2.isLt (hle r.1)⟩)
    else vp
  rot_invol := fun ⟨v, p⟩ => by
    let rotFn : Fin n × Fin d → Fin n × Fin d := fun vp =>
      if h : vp.2.1 < G.deg vp.1 then
        let r := G.rot ⟨vp.1, ⟨vp.2.1, h⟩⟩
        (r.1, ⟨r.2.1, lt_of_lt_of_le r.2.isLt (hle r.1)⟩)
      else vp
    change rotFn (rotFn (v, p)) = (v, p)
    by_cases h : p.1 < G.deg v
    · have hstep1 : rotFn (v, p) =
          ((G.rot ⟨v, ⟨p.1, h⟩⟩).1,
            ⟨(G.rot ⟨v, ⟨p.1, h⟩⟩).2.1,
              lt_of_lt_of_le (G.rot ⟨v, ⟨p.1, h⟩⟩).2.isLt (hle _)⟩) := by
        dsimp only [rotFn]; simp only [h, ↓reduceDIte]
      rw [hstep1]
      have h2 : (G.rot ⟨v, ⟨p.1, h⟩⟩).2.1 < G.deg (G.rot ⟨v, ⟨p.1, h⟩⟩).1 :=
        (G.rot ⟨v, ⟨p.1, h⟩⟩).2.isLt
      dsimp only [rotFn]
      simp only [h2, ↓reduceDIte]
      have hmk : (⟨(G.rot ⟨v, ⟨p.1, h⟩⟩).1, ⟨(G.rot ⟨v, ⟨p.1, h⟩⟩).2.1, h2⟩⟩ : Dart G) =
          G.rot ⟨v, ⟨p.1, h⟩⟩ := rfl
      have hinv' : G.rot ⟨(G.rot ⟨v, ⟨p.1, h⟩⟩).1, ⟨(G.rot ⟨v, ⟨p.1, h⟩⟩).2.1, h2⟩⟩ =
          ⟨v, ⟨p.1, h⟩⟩ := by rw [hmk]; exact G.rot_invol _
      apply Prod.ext
      · exact congrArg Sigma.fst hinv'
      · apply Fin.ext
        have hfin_eq : ∀ {a b : Nat} (ha : a = b) (x : Fin a) (y : Fin b), HEq x y → x.1 = y.1 := by
          rintro a _ rfl x y hxy; cases eq_of_heq hxy; rfl
        exact hfin_eq (congrArg G.deg (congrArg Sigma.fst hinv')) _ _ (Sigma.mk.inj hinv').2
    · have hstep1 : rotFn (v, p) = (v, p) := by dsimp only [rotFn]; simp only [h, ↓reduceDIte]
      rw [hstep1, hstep1]

/-- Self-loop padding preserves exact `s–t` reachability. -/
theorem padToPortGraph_reachable_iff {n d : Nat} (G : UndirGraph n) (hle : ∀ v, G.deg v ≤ d)
    (s t : Fin n) :
    Reachable (padToPortGraph G hle).toUndirGraph s t ↔ Reachable G s t := by
  constructor
  · rintro ⟨k, hk⟩
    induction hk with
    | refl u => exact reachable_refl G u
    | @step u v w _ hadj _ ih =>
      rcases hadj with ⟨p, hp⟩
      dsimp only [padToPortGraph, PortGraph.toUndirGraph] at hp
      by_cases hlt : p.1 < G.deg u
      · simp only [hlt, ↓reduceDIte] at hp
        have hadjG : Adj G u v := ⟨⟨p.1, hlt⟩, hp⟩
        exact reachable_trans G ⟨1, ReachableIn.step hadjG (ReachableIn.refl v)⟩ ih
      · simp only [hlt, ↓reduceDIte] at hp
        subst hp
        exact ih
  · rintro ⟨k, hk⟩
    induction hk with
    | refl u => exact reachable_refl _ u
    | @step u v w _ hadj _ ih =>
      rcases hadj with ⟨p, hp⟩
      have hadjP : Adj (padToPortGraph G hle).toUndirGraph u v := by
        refine ⟨⟨p.1, lt_of_lt_of_le p.isLt (hle u)⟩, ?_⟩
        dsimp only [padToPortGraph, PortGraph.toUndirGraph]
        simp only [p.isLt, ↓reduceDIte]
        exact hp
      exact reachable_trans _ ⟨1, ReachableIn.step hadjP (ReachableIn.refl v)⟩ ih

end ComponentAndRegularization

/-! ## Section 2: AKLLR (1979) Theorem 1 — `USTCON ∈ RL` -/

section USTCONInRL

/-- Explicit logspace walk configuration `(current vertex, step counter, target reached flag)`. -/
structure WalkConfig (n L : Nat) where
  -- Current vertex along the random or deterministic walk.
  cur : Fin n
  -- Number of steps taken so far (`0 ≤ step ≤ L`).
  step : Fin (L + 1)
  -- Sticky Boolean flag indicating whether target `t` has been visited.
  reached : Bool
  deriving DecidableEq

/-- Exact cardinality of `WalkConfig n L` equals `n * (L + 1) * 2`. -/
theorem card_walkConfig (n L : Nat) :
    Fintype.card (Fin n × Fin (L + 1) × Bool) = n * (L + 1) * 2 := by
  simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_assoc]

/-- Space bound in bits needed to store `(cur : Fin n, step : Fin (L + 1), reached : Bool)`. -/
def walkSpaceBits (n L : Nat) : Nat :=
  (Nat.log 2 n + 1) + (Nat.log 2 (L + 1) + 1) + 1

/-- The walk configuration state space fits in `2 ^ walkSpaceBits n L` states. -/
theorem card_walkConfig_le_two_pow (n L : Nat) :
    n * (L + 1) * 2 ≤ 2 ^ walkSpaceBits n L := by
  have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
  have h2 : L + 1 < 2 ^ (Nat.log 2 (L + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by omega : 1 < 2) (L + 1)
  unfold walkSpaceBits
  rw [pow_add, pow_add, pow_one]
  exact Nat.mul_le_mul_right 2 (Nat.mul_le_mul (le_of_lt h1) (le_of_lt h2))

/-- Logarithmic space upper bound for the AKLLR `RL` walk at block length `L₀ = 4 d n (n - 1)`:
`walkSpaceBits n (utsBlockLen n d) ≤ 4 * (Nat.log 2 n + 1) + (Nat.log 2 d + 1) + 6`. -/
theorem walkSpaceBits_utsBlockLen_le (n d : Nat) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    walkSpaceBits n (utsBlockLen n d) ≤
      4 * (Nat.log 2 n + 1) + (Nat.log 2 d + 1) + 6 := by
  unfold walkSpaceBits utsBlockLen
  have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
  have h2 : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) d
  have hbound : 4 * d * n * (n - 1) + 1 <
      2 ^ (3 + (Nat.log 2 d + 1) + 2 * (Nat.log 2 n + 1)) := by
    have hpow : 2 ^ (3 + (Nat.log 2 d + 1) + 2 * (Nat.log 2 n + 1)) =
        8 * 2 ^ (Nat.log 2 d + 1) * (2 ^ (Nat.log 2 n + 1)) ^ 2 := by
      rw [pow_add, pow_add, Nat.mul_comm 2 (Nat.log 2 n + 1), pow_mul]
      norm_num
    rw [hpow]
    have hnn : n * (n - 1) ≤ n ^ 2 := by
      have : n - 1 ≤ n := Nat.sub_le n 1
      calc n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n this
        _ = n ^ 2 := (pow_two n).symm
    have hsq : n ^ 2 < (2 ^ (Nat.log 2 n + 1)) ^ 2 := Nat.pow_lt_pow_left h1 (by omega)
    have hd_le : d ≤ 2 ^ (Nat.log 2 d + 1) := le_of_lt h2
    have hmul1 : 4 * d * (n * (n - 1)) ≤ 4 * 2 ^ (Nat.log 2 d + 1) * n ^ 2 := by
      have : 4 * d ≤ 4 * 2 ^ (Nat.log 2 d + 1) := Nat.mul_le_mul_left 4 hd_le
      exact Nat.mul_le_mul this hnn
    have hpos_d : 1 ≤ 2 ^ (Nat.log 2 d + 1) := Nat.one_le_pow _ _ (by omega)
    have hpos_n : 1 ≤ (2 ^ (Nat.log 2 n + 1)) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hmul2 : 4 * 2 ^ (Nat.log 2 d + 1) * n ^ 2 + 1 <
        8 * 2 ^ (Nat.log 2 d + 1) * (2 ^ (Nat.log 2 n + 1)) ^ 2 := by
      have h4 : 4 * 2 ^ (Nat.log 2 d + 1) * n ^ 2 ≤
          4 * 2 ^ (Nat.log 2 d + 1) * (2 ^ (Nat.log 2 n + 1)) ^ 2 :=
        Nat.mul_le_mul_left _ (le_of_lt hsq)
      have hgap : 1 < 4 * 2 ^ (Nat.log 2 d + 1) * (2 ^ (Nat.log 2 n + 1)) ^ 2 := by nlinarith
      linarith
    have hassoc : 4 * d * n * (n - 1) = 4 * d * (n * (n - 1)) := by ring
    omega
  have hlog_lt : Nat.log 2 (4 * d * n * (n - 1) + 1) <
      3 + (Nat.log 2 d + 1) + 2 * (Nat.log 2 n + 1) :=
    Nat.log_lt_of_lt_pow (by omega) hbound
  omega

/-- Deterministic step-by-step walk checker maintaining only `(cur, reached)` along port list `w`. -/
def walkCheckAux {n d : Nat} (G : PortGraph n d) (t : Fin n) :
    Fin n → Bool → List (Fin d) → Bool
  | _, acc, [] => acc
  | v, acc, p :: ps =>
      let v' := G.stepPort v p
      walkCheckAux G t v' (acc || decide (v' = t)) ps

/-- One-pass logspace walker deciding whether `t` is visited along port list `w` from `s`. -/
def walkCheckU {n d : Nat} (G : PortGraph n d) (t s : Fin n) (w : List (Fin d)) : Bool :=
  walkCheckAux G t s (decide (s = t)) w

private def visitedAfter {n d : Nat} (G : PortGraph n d) :
    Fin n → List (Fin d) → Finset (Fin n)
  | _, [] => ∅
  | v, p :: ps => G.visitedPort (G.stepPort v p) ps

private theorem walkCheckAux_spec {n d : Nat} (G : PortGraph n d) (t : Fin n) :
    ∀ (w : List (Fin d)) (v : Fin n) (acc : Bool),
      walkCheckAux G t v acc w = true ↔ acc = true ∨ t ∈ visitedAfter G v w
  | [], _, acc => by simp [walkCheckAux, visitedAfter]
  | p :: ps, v, acc => by
    simp only [walkCheckAux, visitedAfter]
    rw [walkCheckAux_spec G t ps (G.stepPort v p) (acc || decide (G.stepPort v p = t))]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    have hvp : G.visitedPort (G.stepPort v p) ps =
        insert (G.stepPort v p) (visitedAfter G (G.stepPort v p) ps) := by
      cases ps <;> simp [PortGraph.visitedPort, visitedAfter]
    rw [hvp, Finset.mem_insert]
    tauto

/-- Exact equivalence: `walkCheckU G t s w = true ↔ t ∈ G.visitedPort s w`. -/
theorem walkCheckU_eq_true_iff {n d : Nat} (G : PortGraph n d) (t s : Fin n) (w : List (Fin d)) :
    walkCheckU G t s w = true ↔ t ∈ G.visitedPort s w := by
  unfold walkCheckU
  rw [walkCheckAux_spec]
  have hvp : G.visitedPort s w = insert s (visitedAfter G s w) := by
    cases w <;> simp [PortGraph.visitedPort, visitedAfter]
  rw [hvp, Finset.mem_insert, decide_eq_true_eq]
  tauto

/-- Exact rational acceptance probability of the length-`L` simple random walk on `(G, s, t)`. -/
def hitProbPort {n d : Nat} (G : PortGraph n d) (s t : Fin n) (L : Nat) : ℚ :=
  ((Finset.univ.filter fun w : Fin L → Fin d => walkCheckU G t s (List.ofFn w) = true).card : ℚ) /
    ((d : ℚ) ^ L)

/-- **AKLLR (1979) Theorem 1 (`akllr79_ustcon_in_rl`):**
Undirected `s–t` connectivity (`USTCON`) on any `d`-regular `PortGraph n d` (`1 ≤ n, 1 ≤ d`) is
decided with one-sided error by a random walk of length `L = k * utsBlockLen n d` (`k ≥ 1`) in
`O(log (n * d))` space:
1. **Perfect soundness:** if `¬ Reachable G.toUndirGraph s t`, `hitProbPort G s t L = 0`.
2. **Amplified completeness:** if `Reachable G.toUndirGraph s t`,
   `1 - (1 / 2) ^ k ≤ hitProbPort G s t L` (in particular `≥ 1 / 2` for `k = 1`).
3. **Logarithmic space:** `(cur, step, reached)` fits in `walkSpaceBits n (utsBlockLen n d) ≤
   4 * (Nat.log 2 n + 1) + (Nat.log 2 d + 1) + 6` bits. -/
theorem akllr79_ustcon_in_rl {n d : Nat} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (G : PortGraph n d) (s t : Fin n) (k : Nat) :
    let L := k * utsBlockLen n d
    (¬ Reachable G.toUndirGraph s t → hitProbPort G s t L = 0) ∧
    (Reachable G.toUndirGraph s t → 1 - (1 / 2 : ℚ) ^ k ≤ hitProbPort G s t L) ∧
    (n * (utsBlockLen n d + 1) * 2 ≤ 2 ^ walkSpaceBits n (utsBlockLen n d) ∧
      walkSpaceBits n (utsBlockLen n d) ≤ 4 * (Nat.log 2 n + 1) + (Nat.log 2 d + 1) + 6) := by
  classical
  intro L
  have hd_pos : 0 < d := hd
  have hdL_pos : (0 : ℚ) < (d : ℚ) ^ L := by positivity
  refine ⟨?_, ?_, card_walkConfig_le_two_pow n (utsBlockLen n d),
    walkSpaceBits_utsBlockLen_le n d hn hd⟩
  · intro hnot
    unfold hitProbPort
    have hemp : (Finset.univ.filter fun w : Fin L → Fin d =>
        walkCheckU G t s (List.ofFn w) = true).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ hwalk
      have hmem := (walkCheckU_eq_true_iff G t s (List.ofFn w)).mp hwalk
      exact hnot (G.reachable_of_mem_visitedPort s (List.ofFn w) hmem)
    rw [hemp]
    simp
  · intro hreach
    -- Restrict to the connected component `C = compPortGraph G s` of size `m ≤ n`.
    let C := compPortGraph G s
    let sC := compStart G s
    have ht_mem : t ∈ compFinset G s := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hreach⟩
    let tC : Fin (compFinset G s).card := (compEquiv G s).symm ⟨t, ht_mem⟩
    have hC_conn : C.IsConnected := compPortGraph_isConnected G s
    have hm_le : (compFinset G s).card ≤ n := (compFinset_card_bounds G s).2
    have hL₀_ge : 2 * d * (compFinset G s).card * ((compFinset G s).card - 1) ≤
        utsBlockLen n d := by
      unfold utsBlockLen
      have h1 : (compFinset G s).card - 1 ≤ n - 1 := by omega
      have h2 : (compFinset G s).card * ((compFinset G s).card - 1) ≤ n * (n - 1) :=
        Nat.mul_le_mul hm_le h1
      have h3 : 2 * d * (n * (n - 1)) ≤ 4 * d * n * (n - 1) := by
        have hb : 4 * d * n * (n - 1) = (4 * d) * (n * (n - 1)) := by ring
        rw [hb]
        exact Nat.mul_le_mul_right _ (by omega)
      calc
        2 * d * (compFinset G s).card * ((compFinset G s).card - 1)
            = 2 * d * ((compFinset G s).card * ((compFinset G s).card - 1)) := by ring
        _ ≤ 2 * d * (n * (n - 1)) := Nat.mul_le_mul_left _ h2
        _ ≤ 4 * d * n * (n - 1) := h3
    have hblk : ∀ u : Fin (compFinset G s).card,
        2 * failCoverCount C (utsBlockLen n d) {u} u ≤ d ^ utsBlockLen n d := fun u =>
      portGraph_failCover_le_half C hd_pos hC_conn u hL₀_ge
    have hamp : 2 ^ k * failCoverCount C L {sC} sC ≤ d ^ L :=
      failCoverCount_mul_le C (utsBlockLen n d) hblk k sC
    -- Every word that covers `C` from `sC` visits `tC` in `C`, hence visits `t` in `G`!
    let hitSet := Finset.univ.filter fun w : Fin L → Fin d => walkCheckU G t s (List.ofFn w) = true
    let failSet := Finset.univ.filter fun w : Fin L → Fin d =>
      ({sC} : Finset (Fin (compFinset G s).card)) ∪ C.visitedPort sC (List.ofFn w) ≠ Finset.univ
    have hcompl_sub : Finset.univ \ hitSet ⊆ failSet := by
      intro w hw
      have hnot_hit : walkCheckU G t s (List.ofFn w) ≠ true := by
        have := (Finset.mem_sdiff.mp hw).2
        simpa [hitSet] using this
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
      intro huniv
      apply hnot_hit
      rw [walkCheckU_eq_true_iff]
      have htC_in : tC ∈ C.visitedPort sC (List.ofFn w) := by
        have hmem : tC ∈ ({sC} : Finset _) ∪ C.visitedPort sC (List.ofFn w) :=
          huniv ▸ Finset.mem_univ tC
        rcases Finset.mem_union.mp hmem with h1 | h2
        · rw [Finset.mem_singleton] at h1
          exact h1 ▸ C.self_mem_visitedPort _ _
        · exact h2
      have hcomm := (compPortGraph_visitedPort G s (List.ofFn w) sC tC).mpr htC_in
      simpa [sC, tC, compStart] using hcomm
    have hcard_miss : d ^ L - hitSet.card ≤ failCoverCount C L {sC} sC := by
      have h1 : (Finset.univ \ hitSet).card ≤ failSet.card := Finset.card_le_card hcompl_sub
      have h2 : (Finset.univ \ hitSet).card + hitSet.card = d ^ L := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ hitSet)
        simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using this
      have hfail_eq : failSet.card = failCoverCount C L {sC} sC := rfl
      omega
    have hhit_le : hitSet.card ≤ d ^ L := by
      calc hitSet.card ≤ (Finset.univ : Finset (Fin L → Fin d)).card := Finset.card_filter_le _ _
        _ = d ^ L := by simp [Fintype.card_fun, Fintype.card_fin]
    have hq_amp : ((2 ^ k : Nat) : ℚ) * ((d ^ L - hitSet.card : Nat) : ℚ) ≤ ((d ^ L : Nat) : ℚ) := by
      have hnat : 2 ^ k * (d ^ L - hitSet.card) ≤ d ^ L :=
        le_trans (Nat.mul_le_mul_left _ hcard_miss) hamp
      exact_mod_cast hnat
    have hsub_cast : ((d ^ L - hitSet.card : Nat) : ℚ) = (d : ℚ) ^ L - (hitSet.card : ℚ) := by
      rw [Nat.cast_sub hhit_le]; push_cast; rfl
    rw [hsub_cast] at hq_amp
    push_cast at hq_amp
    have h2k_pos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
    unfold hitProbPort
    rw [le_div_iff₀ hdL_pos]
    have h12 : (1 / 2 : ℚ) ^ k * (2 : ℚ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    nlinarith [mul_le_mul_of_nonneg_left hq_amp (show (0 : ℚ) ≤ (1 / 2 : ℚ) ^ k by positivity)]

end USTCONInRL

/-! ## Section 3: AKLLR (1979) Theorem 2 — `USTCON ∈ L/poly` -/

section USTCONInLPoly

/-- **AKLLR (1979) Theorem 2 (`akllr79_ustcon_in_l_poly`):**
For every `n ≥ 1` and `d ≥ 1`, there exists a polynomial-length deterministic advice sequence
`U : List (Fin d)` of length `utsAllLen n d ≤ 12 * d^2 * n^3 * (Nat.log 2 (n * d) + 1)` such that
for EVERY (possibly disconnected) `d`-regular `n`-vertex port graph `G` and EVERY pair `s, t`,
the deterministic `O(log (n * d))`-space walker `walkCheckU G t s U` decides `USTCON` with zero
error: `walkCheckU G t s U = true ↔ Reachable G.toUndirGraph s t`. -/
theorem akllr79_ustcon_in_l_poly (n d : Nat) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    ∃ U : List (Fin d),
      U.length = utsAllLen n d ∧
      U.length ≤ 12 * d ^ 2 * n ^ 3 * (Nat.log 2 (n * d) + 1) ∧
      n * (U.length + 1) * 2 ≤ 2 ^ walkSpaceBits n U.length ∧
      ∀ (G : PortGraph n d) (s t : Fin n),
        walkCheckU G t s U = true ↔ Reachable G.toUndirGraph s t := by
  obtain ⟨U, hlen, huts⟩ := akllr79_exists_poly_uts_all_sizes n d hn hd
  refine ⟨U, hlen, hlen ▸ utsAllLen_le_poly n d hn hd, card_walkConfig_le_two_pow n U.length, ?_⟩
  intro G s t
  rw [walkCheckU_eq_true_iff]
  constructor
  · exact G.reachable_of_mem_visitedPort s U
  · intro hreach
    classical
    let C := compPortGraph G s
    let sC := compStart G s
    have ht_mem : t ∈ compFinset G s := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hreach⟩
    let tC : Fin (compFinset G s).card := (compEquiv G s).symm ⟨t, ht_mem⟩
    obtain ⟨hm1, hmn⟩ := compFinset_card_bounds G s
    have hcov : C.visitedPort sC U = Finset.univ :=
      huts (compFinset G s).card hm1 hmn C (compPortGraph_isConnected G s) sC
    have htC_in : tC ∈ C.visitedPort sC U := hcov ▸ Finset.mem_univ tC
    have hcomm := (compPortGraph_visitedPort G s U sC tC).mpr htC_in
    simpa [sC, tC, compStart] using hcomm

end USTCONInLPoly

/-! ## Section 4: Concrete Non-Vacuity & Sharpness Witnesses -/

section ConcreteWitnesses

/-! ### 4.1 Exact Hitting, Commute, and Cover Times on `K_3`, `P_4`, `C_4`, and General `P_n` -/

/-- Complete graph `K_3` on `3` vertices (`deg = 2`, `numDarts = 6`, `numEdges = 3`). -/
def completeK3 : UndirGraph 3 where
  deg := fun _ => 2
  rot := fun
    | ⟨0, 0⟩ => ⟨1, 0⟩
    | ⟨1, 0⟩ => ⟨0, 0⟩
    | ⟨1, 1⟩ => ⟨2, 0⟩
    | ⟨2, 0⟩ => ⟨1, 1⟩
    | ⟨2, 1⟩ => ⟨0, 1⟩
    | ⟨0, 1⟩ => ⟨2, 1⟩
  rot_invol := by
    rintro ⟨v, p⟩
    fin_cases v <;> fin_cases p <;> rfl

private theorem sigma_fin_eq_of_val {n : Nat} {deg : Fin n → Nat}
    {d₁ d₂ : Σ v : Fin n, Fin (deg v)}
    (h1 : d₁.1.1 = d₂.1.1) (h2 : d₁.2.1 = d₂.2.1) : d₁ = d₂ := by
  rcases d₁ with ⟨v₁, p₁⟩; rcases d₂ with ⟨v₂, p₂⟩
  dsimp only at h1 h2
  have hv : v₁ = v₂ := Fin.ext h1
  subst hv
  exact Sigma.ext rfl (heq_of_eq (Fin.ext h2))

/-- Positivity of degrees in `K_3`. -/
theorem completeK3_deg_pos : ∀ v : Fin 3, 0 < completeK3.deg v := fun _ => by simp [completeK3]

/-- Connectedness of `K_3`. -/
theorem completeK3_connected : IsConnected completeK3 := by
  have h01 : Adj completeK3 0 1 := ⟨⟨0, by simp [completeK3]⟩, rfl⟩
  have h12 : Adj completeK3 1 2 := ⟨⟨1, by simp [completeK3]⟩, rfl⟩
  have h20 : Adj completeK3 2 0 := ⟨⟨1, by simp [completeK3]⟩, rfl⟩
  intro u v
  fin_cases u <;> fin_cases v
  · exact reachable_refl _ _
  · exact ⟨1, ReachableIn.step h01 (ReachableIn.refl _)⟩
  · exact ⟨1, ReachableIn.step (adj_symm _ h20) (ReachableIn.refl _)⟩
  · exact ⟨1, ReachableIn.step (adj_symm _ h01) (ReachableIn.refl _)⟩
  · exact reachable_refl _ _
  · exact ⟨1, ReachableIn.step h12 (ReachableIn.refl _)⟩
  · exact ⟨1, ReachableIn.step h20 (ReachableIn.refl _)⟩
  · exact ⟨1, ReachableIn.step (adj_symm _ h12) (ReachableIn.refl _)⟩
  · exact reachable_refl _ _

/-- Exact hitting, commute, and cover times on `K_3`:
`H(u, 0) = 2` for `u ≠ 0`, `C(0, 1) = 4 ≤ 6 = numDarts K_3`, and `Cover(K_3, 0) = 3`. -/
theorem completeK3_exact_times :
    numDarts completeK3 = 6 ∧
    (∀ u : Fin 3, hitTime completeK3 completeK3_deg_pos completeK3_connected u 0 =
      if u = 0 then 0 else 2) ∧
    commuteTime completeK3 completeK3_deg_pos completeK3_connected 0 1 = 4 ∧
    coverTime completeK3 completeK3_deg_pos completeK3_connected 0 = 3 := by
  have hnum : numDarts completeK3 = 6 := by decide
  have hm : ∀ u v : Fin 3, edgeMult completeK3 u v = if u = v then 0 else 1 := by decide
  have hP : ∀ u v : Fin 3, rwProb completeK3 u v = if u = v then 0 else 1 / 2 := by
    intro u v
    rw [rwProb, hm u v]
    split_ifs <;> norm_num [completeK3]
  have hhit0 : ∀ u : Fin 3, hitTime completeK3 completeK3_deg_pos completeK3_connected u 0 =
      if u = 0 then 0 else 2 := by
    have heq := chainHitTime_unique (rwChain completeK3 completeK3_deg_pos)
      (fun x => rwChain_irreducible_of_connected completeK3 completeK3_deg_pos completeK3_connected x 0)
      (fun u => if u = 0 then 0 else 2) (by simp) (by
        intro x hx
        fin_cases x
        · exact absurd rfl hx
        · change (2 : ℚ) = 1 + ∑ y : Fin 3, rwProb completeK3 1 y * (if y = 0 then 0 else 2)
          rw [Fin.sum_univ_three]
          simp [hP]
          norm_num
        · change (2 : ℚ) = 1 + ∑ y : Fin 3, rwProb completeK3 2 y * (if y = 0 then 0 else 2)
          rw [Fin.sum_univ_three]
          simp [hP]
          norm_num)
    intro u
    exact (congrFun heq u).symm
  have hhit1 : hitTime completeK3 completeK3_deg_pos completeK3_connected 0 1 = 2 := by
    have heq := chainHitTime_unique (rwChain completeK3 completeK3_deg_pos)
      (fun x => rwChain_irreducible_of_connected completeK3 completeK3_deg_pos completeK3_connected x 1)
      (fun u => if u = 1 then 0 else 2) (by simp) (by
        intro x hx
        fin_cases x
        · change (2 : ℚ) = 1 + ∑ y : Fin 3, rwProb completeK3 0 y * (if y = 1 then 0 else 2)
          rw [Fin.sum_univ_three]
          simp [hP]
          norm_num
        · exact absurd rfl hx
        · change (2 : ℚ) = 1 + ∑ y : Fin 3, rwProb completeK3 2 y * (if y = 1 then 0 else 2)
          rw [Fin.sum_univ_three]
          simp [hP]
          norm_num)
    have h0 := (congrFun heq 0).symm
    change chainHitTime (rwChain completeK3 completeK3_deg_pos) _ 0 = 2
    simpa using h0
  have hcomm01 : commuteTime completeK3 completeK3_deg_pos completeK3_connected 0 1 = 4 := by
    unfold commuteTime
    rw [hhit1, hhit0 1]
    norm_num
  -- Exact cover time on `K_3`: for any 2-element set `{a, b}`, remaining cover time is `2`.
  have hcov2 : ∀ (S : Finset (Fin 3)) (u : Fin 3), S.card = 2 → u ∈ S →
      coverTimeState completeK3 completeK3_deg_pos completeK3_connected S u = 2 := by
    intro S u hcard hu
    have hne : S ≠ Finset.univ := fun heq => by rw [heq] at hcard; simp at hcard
    have hmissing : ∃ z : Fin 3, z ∉ S := by
      by_contra hall
      push Not at hall
      exact hne (Finset.eq_univ_iff_forall.mpr hall)
    rcases hmissing with ⟨z, hz⟩
    have hins_univ : insert z S = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_insert_of_notMem hz, hcard]
      simp
    have hsol : ∀ x ∈ S, coverTimeState completeK3 completeK3_deg_pos completeK3_connected S x = 2 := by
      -- Since `S` has 2 elements `x₁, x₂` and `z ∉ S`, both satisfy `c = 1 + (1/2) c_other + (1/2) 0`.
      have huniq := exists_unique_harmonic_solution (rwChain completeK3 completeK3_deg_pos) S
        (fun x _ => ⟨z, hz, rwChain_irreducible_of_connected completeK3 completeK3_deg_pos
          completeK3_connected x z⟩)
        (fun _ => 1) (fun _ => 0)
      have hf1 : (∀ x, x ∉ S → coverTimeState completeK3 completeK3_deg_pos completeK3_connected S x = 0) ∧
          (∀ x ∈ S, coverTimeState completeK3 completeK3_deg_pos completeK3_connected S x =
            1 + ∑ y : Fin 3, (rwChain completeK3 completeK3_deg_pos).P x y *
              coverTimeState completeK3 completeK3_deg_pos completeK3_connected S y) := by
        refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · have hxz : x = z := by
            by_contra hne_xz
            have h3 : (insert x (insert z S)).card ≤ 3 := by
              calc (insert x (insert z S)).card ≤ (Finset.univ : Finset (Fin 3)).card :=
                Finset.card_le_card (Finset.subset_univ _)
                _ = 3 := by simp
            rw [hins_univ] at h3
            have : x ∈ insert z S := hins_univ ▸ Finset.mem_univ x
            rcases Finset.mem_insert.mp this with rfl | hxS
            · exact hne_xz rfl
            · exact hx hxS
          subst hxz
          rw [coverTimeState_notMem _ _ _ hz, hins_univ, coverTimeState_univ]
        · change coverTimeState completeK3 completeK3_deg_pos completeK3_connected S x =
            1 + ∑ y : Fin 3, rwProb completeK3 x y *
              coverTimeState completeK3 completeK3_deg_pos completeK3_connected S y
          rw [coverTimeState_step _ _ _ hne hx]
          congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hy : y ∈ S
          · rw [Finset.insert_eq_of_mem hy]
          · rw [coverTimeState_notMem _ _ _ hy]
      have hf2 : (∀ x, x ∉ S → (if x ∈ S then (2 : ℚ) else 0) = 0) ∧
          (∀ x ∈ S, (if x ∈ S then (2 : ℚ) else 0) =
            1 + ∑ y : Fin 3, (rwChain completeK3 completeK3_deg_pos).P x y *
              (if y ∈ S then (2 : ℚ) else 0)) := by
        refine ⟨fun x hx => by simp [hx], fun x hx => ?_⟩
        simp only [hx, ↓reduceIte]
        have hxz : x ≠ z := fun h => hz (h ▸ hx)
        have hsum_y : ∑ y : Fin 3, rwProb completeK3 x y * (if y ∈ S then (2 : ℚ) else 0) = 1 := by
          have hall_other : ∀ y : Fin 3, y ∈ S ↔ y ≠ z := fun y => by
            constructor
            · intro hy hyz; exact hz (hyz ▸ hy)
            · intro hyz
              have : y ∈ insert z S := hins_univ ▸ Finset.mem_univ y
              exact (Finset.mem_insert.mp this).resolve_left hyz
          fin_cases x <;> fin_cases z <;>
            first | exact absurd rfl hxz | (
              rw [Fin.sum_univ_three]
              simp only [hP, hall_other]
              norm_num)
        change (2 : ℚ) = 1 + ∑ y : Fin 3, rwProb completeK3 x y * (if y ∈ S then (2 : ℚ) else 0)
        linarith
      have heq := huniq.unique hf1 hf2
      intro x hx
      simpa [hx] using congrFun heq x
    exact hsol u hu
  have hcov0 : coverTime completeK3 completeK3_deg_pos completeK3_connected 0 = 3 := by
    unfold coverTime
    have hne : ({0} : Finset (Fin 3)) ≠ Finset.univ := by decide
    rw [coverTimeState_step _ _ _ hne (Finset.mem_singleton_self 0), Fin.sum_univ_three]
    have h01 : coverTimeState completeK3 completeK3_deg_pos completeK3_connected (insert 1 {0}) 1 = 2 :=
      hcov2 (insert 1 {0}) 1 (by decide) (by decide)
    have h02 : coverTimeState completeK3 completeK3_deg_pos completeK3_connected (insert 2 {0}) 2 = 2 :=
      hcov2 (insert 2 {0}) 2 (by decide) (by decide)
    rw [h01, h02, hP 0 0, hP 0 1, hP 0 2]
    norm_num
  exact ⟨hnum, hhit0, hcomm01, hcov0⟩

/-- Helper rotation map for the general path graph `P_n` (`n ≥ 2`). -/
def pathRot (n : Nat) (hn : 2 ≤ n) :
    (Σ v : Fin n, Fin (if v.1 = 0 ∨ v.1 = n - 1 then 1 else 2)) →
    (Σ v : Fin n, Fin (if v.1 = 0 ∨ v.1 = n - 1 then 1 else 2))
  | ⟨v, p⟩ =>
    if _hv0 : v.1 = 0 then
      ⟨⟨1, by omega⟩, ⟨0, by dsimp only; split_ifs <;> omega⟩⟩
    else if _hvn : v.1 = n - 1 then
      ⟨⟨n - 2, by omega⟩, ⟨if n - 2 = 0 then 0 else 1, by dsimp only; split_ifs <;> omega⟩⟩
    else if _hp0 : p.1 = 0 then
      ⟨⟨v.1 - 1, by omega⟩, ⟨if v.1 - 1 = 0 then 0 else 1, by dsimp only; split_ifs <;> omega⟩⟩
    else
      ⟨⟨v.1 + 1, by omega⟩, ⟨0, by dsimp only; split_ifs <;> omega⟩⟩

private theorem pathRot_vals (n : Nat) (hn : 2 ≤ n)
    (v : Fin n) (p : Fin (if v.1 = 0 ∨ v.1 = n - 1 then 1 else 2)) :
    (v.1 = 0 → (pathRot n hn ⟨v, p⟩).1.1 = 1 ∧ (pathRot n hn ⟨v, p⟩).2.1 = 0) ∧
    (v.1 ≠ 0 → v.1 = n - 1 →
      (pathRot n hn ⟨v, p⟩).1.1 = n - 2 ∧
      (pathRot n hn ⟨v, p⟩).2.1 = if n - 2 = 0 then 0 else 1) ∧
    (v.1 ≠ 0 → v.1 ≠ n - 1 → p.1 = 0 →
      (pathRot n hn ⟨v, p⟩).1.1 = v.1 - 1 ∧
      (pathRot n hn ⟨v, p⟩).2.1 = if v.1 - 1 = 0 then 0 else 1) ∧
    (v.1 ≠ 0 → v.1 ≠ n - 1 → p.1 ≠ 0 →
      (pathRot n hn ⟨v, p⟩).1.1 = v.1 + 1 ∧ (pathRot n hn ⟨v, p⟩).2.1 = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hv0
    have h : pathRot n hn ⟨v, p⟩ = ⟨⟨1, by omega⟩, ⟨0, by dsimp only; split_ifs <;> omega⟩⟩ := by
      dsimp only [pathRot]; simp only [hv0, ↓reduceDIte]
    rw [h]; exact ⟨rfl, rfl⟩
  · intro hv0 hvn
    have hn1 : n - 1 ≠ 0 := by omega
    have h : pathRot n hn ⟨v, p⟩ =
        ⟨⟨n - 2, by omega⟩, ⟨if n - 2 = 0 then 0 else 1, by dsimp only; split_ifs <;> omega⟩⟩ := by
      dsimp only [pathRot]; simp only [hv0, hvn, hn1, ↓reduceDIte]
    rw [h]; exact ⟨rfl, rfl⟩
  · intro hv0 hvn hp0
    have h : pathRot n hn ⟨v, p⟩ =
        ⟨⟨v.1 - 1, by omega⟩, ⟨if v.1 - 1 = 0 then 0 else 1, by dsimp only; split_ifs <;> omega⟩⟩ := by
      dsimp only [pathRot]; simp only [hv0, hvn, hp0, ↓reduceDIte]
    rw [h]; exact ⟨rfl, rfl⟩
  · intro hv0 hvn hp0
    have h : pathRot n hn ⟨v, p⟩ =
        ⟨⟨v.1 + 1, by omega⟩, ⟨0, by dsimp only; split_ifs <;> omega⟩⟩ := by
      dsimp only [pathRot]; simp only [hv0, hvn, hp0, ↓reduceDIte]
    rw [h]; exact ⟨rfl, rfl⟩

/-- General path graph `P_n` (`n ≥ 2`) on `Fin n`: endpoints `0` and `n - 1` have degree `1`,
interior vertices have degree `2`, and `numDarts = 2 * (n - 1)`. -/
def pathGraph (n : Nat) (hn : 2 ≤ n) : UndirGraph n where
  deg := fun v => if v.1 = 0 ∨ v.1 = n - 1 then 1 else 2
  rot := pathRot n hn
  rot_invol := fun ⟨v, p⟩ => by
    have hv : v.1 < n := v.isLt
    have hp_isLt := p.isLt
    set r := pathRot n hn ⟨v, p⟩ with hr_def
    have h1 := pathRot_vals n hn v p
    rw [← hr_def] at h1
    rcases h1 with ⟨h1a, h1b, h1c, h1d⟩
    have h2 := pathRot_vals n hn r.1 r.2
    rcases h2 with ⟨h2a, h2b, h2c, h2d⟩
    apply sigma_fin_eq_of_val
    · change (pathRot n hn ⟨r.1, r.2⟩).1.1 = v.1
      by_cases hv0 : v.1 = 0
      · obtain ⟨hr1, hr2⟩ := h1a hv0
        by_cases h1n : (1 : Nat) = n - 1
        · have := (h2b (by omega) (by omega)).1; omega
        · have := (h2c (by omega) (by omega) hr2).1; omega
      · by_cases hvn : v.1 = n - 1
        · obtain ⟨hr1, hr2⟩ := h1b hv0 hvn
          by_cases hsub : n - 2 = 0
          · have := (h2a (by omega)).1; omega
          · have hr2' : r.2.1 ≠ 0 := by simp [hsub] at hr2; omega
            have := (h2d (by omega) (by omega) hr2').1; omega
        · by_cases hp0 : p.1 = 0
          · obtain ⟨hr1, hr2⟩ := h1c hv0 hvn hp0
            by_cases hm : v.1 - 1 = 0
            · have := (h2a (by omega)).1; omega
            · have hr2' : r.2.1 ≠ 0 := by simp [hm] at hr2; omega
              have := (h2d (by omega) (by omega) hr2').1; omega
          · obtain ⟨hr1, hr2⟩ := h1d hv0 hvn hp0
            by_cases hpn : v.1 + 1 = n - 1
            · have := (h2b (by omega) (by omega)).1; omega
            · have := (h2c (by omega) (by omega) hr2).1; omega
    · change (pathRot n hn ⟨r.1, r.2⟩).2.1 = p.1
      by_cases hv0 : v.1 = 0
      · have hdeg1 : (if v.1 = 0 ∨ v.1 = n - 1 then 1 else 2) = 1 := by simp [hv0]
        have hp0 : p.1 = 0 := by omega
        obtain ⟨hr1, hr2⟩ := h1a hv0
        by_cases h1n : (1 : Nat) = n - 1
        · have hres := (h2b (by omega) (by omega)).2
          have hsub : n - 2 = 0 := by omega
          simp only [hsub, ↓reduceIte] at hres
          rw [hres, hp0]
        · have hres := (h2c (by omega) (by omega) hr2).2
          have hsub : r.1.1 - 1 = 0 := by omega
          simp only [hsub, ↓reduceIte] at hres
          rw [hres, hp0]
      · by_cases hvn : v.1 = n - 1
        · have hdeg1 : (if v.1 = 0 ∨ v.1 = n - 1 then 1 else 2) = 1 := by simp [hvn]
          obtain ⟨hr1, hr2⟩ := h1b hv0 hvn
          by_cases hsub : n - 2 = 0
          · have := (h2a (by omega)).2; omega
          · have hr2' : r.2.1 ≠ 0 := by simp [hsub] at hr2; omega
            have := (h2d (by omega) (by omega) hr2').2; omega
        · have hdeg2 : (if v.1 = 0 ∨ v.1 = n - 1 then 1 else 2) = 2 := by simp [hv0, hvn]
          by_cases hp0 : p.1 = 0
          · obtain ⟨hr1, hr2⟩ := h1c hv0 hvn hp0
            by_cases hm : v.1 - 1 = 0
            · have := (h2a (by omega)).2; omega
            · have hr2' : r.2.1 ≠ 0 := by simp [hm] at hr2; omega
              have := (h2d (by omega) (by omega) hr2').2; omega
          · obtain ⟨hr1, hr2⟩ := h1d hv0 hvn hp0
            by_cases hpn : v.1 + 1 = n - 1
            · have := (h2b (by omega) (by omega)).2
              have hne : n - 2 ≠ 0 := by omega
              simp [hne] at this; omega
            · have := (h2c (by omega) (by omega) hr2).2
              have hne : r.1.1 - 1 ≠ 0 := by omega
              simp [hne] at this; omega

/-- All degrees in `pathGraph n hn` are positive. -/
theorem pathGraph_deg_pos (n : Nat) (hn : 2 ≤ n) (v : Fin n) :
    0 < (pathGraph n hn).deg v := by
  dsimp only [pathGraph]; split_ifs <;> omega

/-- Total darts of `pathGraph n hn` equal `2 * (n - 1)`. -/
theorem pathGraph_numDarts (n : Nat) (hn : 2 ≤ n) :
    numDarts (pathGraph n hn) = 2 * (n - 1) := by
  unfold numDarts pathGraph
  dsimp only
  have h2 : ∑ v : Fin n, (if v.1 = 0 ∨ v.1 = n - 1 then 1 else 2) +
      ∑ v : Fin n, (if v.1 = 0 ∨ v.1 = n - 1 then 1 else 0) = 2 * n := by
    rw [← Finset.sum_add_distrib]
    have hconst : ∑ v : Fin n,
        ((if v.1 = 0 ∨ v.1 = n - 1 then 1 else 2) + (if v.1 = 0 ∨ v.1 = n - 1 then 1 else 0)) =
        ∑ _v : Fin n, 2 :=
      Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
    rw [hconst]
    simp [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hind : ∑ v : Fin n, (if v.1 = 0 ∨ v.1 = n - 1 then 1 else 0) = 2 := by
    let v0 : Fin n := ⟨0, by omega⟩
    let vn : Fin n := ⟨n - 1, by omega⟩
    have hne : v0 ≠ vn := fun h => by
      have : (0 : Nat) = n - 1 := congrArg Fin.val h
      omega
    have hsub : ∑ v : Fin n, (if v.1 = 0 ∨ v.1 = n - 1 then 1 else 0) =
        ∑ v ∈ ({v0, vn} : Finset (Fin n)), (if v.1 = 0 ∨ v.1 = n - 1 then 1 else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
      have h1 : v.1 ≠ 0 := fun h => hv (by simp [v0, Fin.ext (show v.1 = v0.1 from h)])
      have h2 : v.1 ≠ n - 1 := fun h => hv (by simp [vn, Fin.ext (show v.1 = vn.1 from h)])
      simp [h1, h2]
    rw [hsub, Finset.sum_pair hne]
    simp [v0, vn]
  omega

/-- Consecutive vertices `i` and `i + 1` are adjacent in `pathGraph n hn`. -/
theorem pathGraph_adj_succ (n : Nat) (hn : 2 ≤ n) (i : Nat) (hi : i + 1 < n) :
    Adj (pathGraph n hn) ⟨i, by omega⟩ ⟨i + 1, hi⟩ := by
  by_cases hi0 : i = 0
  · subst hi0
    exact ⟨⟨0, by dsimp [pathGraph]; simp⟩, by dsimp [pathGraph, pathRot]⟩
  · have hin : ¬ (i = n - 1) := by omega
    refine ⟨⟨1, by dsimp [pathGraph]; simp [hi0, hin]⟩, ?_⟩
    dsimp [pathGraph, pathRot]
    simp [hi0, hin]

/-- `pathGraph n hn` is connected. -/
theorem pathGraph_connected (n : Nat) (hn : 2 ≤ n) : IsConnected (pathGraph n hn) := by
  have hfrom0 : ∀ k : Nat, (hk : k < n) → Reachable (pathGraph n hn) ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact reachable_refl _ _
    | succ k ih =>
      intro hk
      exact reachable_trans _ (ih (by omega))
        ⟨1, ReachableIn.step (pathGraph_adj_succ n hn k hk) (ReachableIn.refl _)⟩
  intro u v
  exact reachable_trans _ (reachable_symm _ (hfrom0 u.1 u.isLt)) (hfrom0 v.1 v.isLt)

/-- **Infinite Tree Sharpness (`pathGraph_commute_eq_two_m`):**
Every edge `{i, i + 1}` of `pathGraph n hn` is a bridge, so its exact commute time equals
`2 * (n - 1) = numDarts (pathGraph n hn)`, proving `akllr79_edge_commute_le_two_m` is sharp! -/
theorem pathGraph_commute_eq_two_m (n : Nat) (hn : 2 ≤ n) (i : Nat) (hi : i + 1 < n) :
    commuteTime (pathGraph n hn) (pathGraph_deg_pos n hn) (pathGraph_connected n hn)
      ⟨i, by omega⟩ ⟨i + 1, hi⟩ = (2 * (n - 1) : ℚ) := by
  let u : Fin n := ⟨i, by omega⟩
  let v : Fin n := ⟨i + 1, hi⟩
  let p : Fin ((pathGraph n hn).deg u) :=
    if hi0 : i = 0 then ⟨0, by change 0 < if i = 0 ∨ i = n - 1 then 1 else 2; simp [hi0]⟩
    else ⟨1, by
      change 1 < if i = 0 ∨ i = n - 1 then 1 else 2
      have hin : i ≠ n - 1 := by omega
      simp [hi0, hin]⟩
  let e₀ : Dart (pathGraph n hn) := ⟨u, p⟩
  have he0_target : ((pathGraph n hn).rot e₀).1 = v := by
    apply Fin.ext
    obtain ⟨ha, _, _, hd⟩ := pathRot_vals n hn u p
    by_cases hi0 : i = 0
    · have h1 := (ha hi0).1
      simpa [e₀, pathGraph, u, v, hi0] using h1
    · have hp_ne : p.1 ≠ 0 := by dsimp [p]; simp [hi0]
      have h1 := (hd hi0 (by dsimp [u]; omega) hp_ne).1
      simpa [e₀, pathGraph, u, v] using h1
  let A : Finset (Fin n) := Finset.univ.filter fun w => w.1 ≤ i
  have hbr : IsBridgeCut (pathGraph n hn) e₀ A := by
    refine ⟨?_, ?_, ?_⟩
    · simp [A, e₀, u]
    · rw [he0_target]; simp [A, v]
    · intro e hcross
      rcases e with ⟨w, q⟩
      have hwlt : w.1 < n := w.isLt
      have hq_isLt := q.isLt
      obtain ⟨ha, hb, hc, hd⟩ := pathRot_vals n hn w q
      have hdiff : w.1 + 1 = ((pathGraph n hn).rot ⟨w, q⟩).1.1 ∨
          ((pathGraph n hn).rot ⟨w, q⟩).1.1 + 1 = w.1 := by
        by_cases hw0 : w.1 = 0
        · have := (ha hw0).1; left; change w.1 + 1 = (pathRot n hn ⟨w, q⟩).1.1; omega
        · by_cases hwn : w.1 = n - 1
          · have := (hb hw0 hwn).1; right; change (pathRot n hn ⟨w, q⟩).1.1 + 1 = w.1; omega
          · by_cases hq0 : q.1 = 0
            · have := (hc hw0 hwn hq0).1; right; change (pathRot n hn ⟨w, q⟩).1.1 + 1 = w.1; omega
            · have := (hd hw0 hwn hq0).1; left; change w.1 + 1 = (pathRot n hn ⟨w, q⟩).1.1; omega
      by_cases hwA : w ∈ A
      · have hrot_not : ((pathGraph n hn).rot ⟨w, q⟩).1 ∉ A := hcross.mp hwA
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hwA hrot_not
        have hwi : w.1 = i := by omega
        have hti : ((pathGraph n hn).rot ⟨w, q⟩).1.1 = i + 1 := by omega
        left
        apply sigma_fin_eq_of_val (show w.1 = e₀.1.1 from hwi)
        by_cases hi0 : i = 0
        · have hdeg1 : (pathGraph n hn).deg w = 1 := by dsimp [pathGraph]; simp [hwi, hi0]
          have hq_lt : q.1 < 1 := by omega
          dsimp only [e₀, p]; simp only [hi0, ↓reduceDIte]; omega
        · have hin : ¬ (i = n - 1) := by omega
          have hdeg2 : (pathGraph n hn).deg w = 2 := by dsimp [pathGraph]; simp [hwi, hi0, hin]
          have hq_lt : q.1 < 2 := by omega
          have hq_ne0 : q.1 ≠ 0 := by
            intro hq0
            have h1 := (hc (by omega) (by omega) hq0).1
            change (pathRot n hn ⟨w, q⟩).1.1 = i + 1 at hti
            omega
          dsimp only [e₀, p]; simp only [hi0, ↓reduceDIte]; omega
      · have hrot_in : ((pathGraph n hn).rot ⟨w, q⟩).1 ∈ A := by
          by_contra hnot
          exact hwA (hcross.mpr hnot)
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hwA hrot_in
        have hwi : w.1 = i + 1 := by omega
        have hti : ((pathGraph n hn).rot ⟨w, q⟩).1.1 = i := by omega
        right
        have hrot_eq : (pathGraph n hn).rot ⟨w, q⟩ = e₀ := by
          apply sigma_fin_eq_of_val (show ((pathGraph n hn).rot ⟨w, q⟩).1.1 = e₀.1.1 from hti)
          by_cases hi0 : i = 0
          · have hlt' := ((pathGraph n hn).rot ⟨w, q⟩).2.isLt
            have hdeg1 : (pathGraph n hn).deg ((pathGraph n hn).rot ⟨w, q⟩).1 = 1 := by
              change (if ((pathGraph n hn).rot ⟨w, q⟩).1.1 = 0 ∨
                ((pathGraph n hn).rot ⟨w, q⟩).1.1 = n - 1 then 1 else 2) = 1
              rw [hti, hi0]
              simp
            have hlt : ((pathGraph n hn).rot ⟨w, q⟩).2.1 < 1 := by omega
            dsimp only [e₀, p]; simp only [hi0, ↓reduceDIte]; omega
          · have h1 : ((pathGraph n hn).rot ⟨w, q⟩).2.1 = 1 := by
              by_cases hwn : w.1 = n - 1
              · have hr2 := (hb (by omega) hwn).2
                have hne : n - 2 ≠ 0 := by omega
                simp [hne] at hr2
                exact hr2
              · have hq0 : q.1 = 0 := by
                  by_contra hq_ne0
                  have hr1 := (hd (by omega) hwn hq_ne0).1
                  change (pathRot n hn ⟨w, q⟩).1.1 = i at hti
                  omega
                have hr2 := (hc (by omega) hwn hq0).2
                have hne : w.1 - 1 ≠ 0 := by omega
                simp [hne] at hr2
                exact hr2
            dsimp only [e₀, p]; simp only [hi0, ↓reduceDIte]; exact h1
        have := congrArg (pathGraph n hn).rot hrot_eq
        rwa [(pathGraph n hn).rot_invol] at this
  have hbridge := bridge_commute_eq_two_m (pathGraph n hn) (pathGraph_deg_pos n hn)
    (pathGraph_connected n hn) e₀ A hbr
  rw [he0_target, pathGraph_numDarts n hn] at hbridge
  have hcast : ((2 * (n - 1) : Nat) : ℚ) = (2 * (n - 1) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  simpa [u, v, hcast] using hbridge

/-- Exact `P_4` (`pathGraph 4`) hitting, commute, and cover times:
`H(1, 0) = 5`, `H(2, 0) = 8`, `H(3, 0) = 9`, `C(0, 1) = C(1, 2) = C(2, 3) = 6 = 2 |E|`, and
`Cover(P_4, 0) = 9`. -/
theorem pathP4_exact_times :
    let P4 := pathGraph 4 (by omega)
    let hd := pathGraph_deg_pos 4 (by omega)
    let hc := pathGraph_connected 4 (by omega)
    numDarts P4 = 6 ∧
    hitTime P4 hd hc 1 0 = 5 ∧
    hitTime P4 hd hc 2 0 = 8 ∧
    hitTime P4 hd hc 3 0 = 9 ∧
    commuteTime P4 hd hc 0 1 = 6 ∧
    commuteTime P4 hd hc 1 2 = 6 ∧
    commuteTime P4 hd hc 2 3 = 6 ∧
    coverTime P4 hd hc 0 = 9 := by
  intro P4 hd hc
  have hm : ∀ u v : Fin 4, edgeMult P4 u v =
      match u.1, v.1 with
      | 0, 1 => 1 | 1, 0 => 1 | 1, 2 => 1 | 2, 1 => 1 | 2, 3 => 1 | 3, 2 => 1 | _, _ => 0 := by
    decide
  have hP : ∀ u v : Fin 4, rwProb P4 u v =
      match u.1, v.1 with
      | 0, 1 => 1
      | 1, 0 => 1 / 2
      | 1, 2 => 1 / 2
      | 2, 1 => 1 / 2
      | 2, 3 => 1 / 2
      | 3, 2 => 1
      | _, _ => 0 := by
    intro u v
    rw [rwProb, hm u v]
    fin_cases u <;> fin_cases v <;> norm_num [P4, pathGraph]
  have hhit0 : ∀ u : Fin 4, hitTime P4 hd hc u 0 =
      match u.1 with | 0 => 0 | 1 => 5 | 2 => 8 | _ => 9 := by
    have heq := chainHitTime_unique (rwChain P4 hd)
      (fun x => rwChain_irreducible_of_connected P4 hd hc x 0)
      (fun u => match u.1 with | 0 => 0 | 1 => 5 | 2 => 8 | _ => 9) rfl (by
        intro x hx
        fin_cases x
        · exact absurd rfl hx
        · change (5 : ℚ) = 1 + ∑ y : Fin 4, rwProb P4 1 y * _
          rw [Fin.sum_univ_four]; simp [hP]; norm_num
        · change (8 : ℚ) = 1 + ∑ y : Fin 4, rwProb P4 2 y * _
          rw [Fin.sum_univ_four]; simp [hP]; norm_num
        · change (9 : ℚ) = 1 + ∑ y : Fin 4, rwProb P4 3 y * _
          rw [Fin.sum_univ_four]; simp [hP]; norm_num)
    intro u; exact (congrFun heq u).symm
  have hhit3 : ∀ u : Fin 4, hitTime P4 hd hc u 3 =
      match u.1 with | 0 => 9 | 1 => 8 | 2 => 5 | _ => 0 := by
    have heq := chainHitTime_unique (rwChain P4 hd)
      (fun x => rwChain_irreducible_of_connected P4 hd hc x 3)
      (fun u => match u.1 with | 0 => 9 | 1 => 8 | 2 => 5 | _ => 0) rfl (by
        intro x hx
        fin_cases x
        · change (9 : ℚ) = 1 + ∑ y : Fin 4, rwProb P4 0 y * _
          rw [Fin.sum_univ_four]; simp [hP]; norm_num
        · change (8 : ℚ) = 1 + ∑ y : Fin 4, rwProb P4 1 y * _
          rw [Fin.sum_univ_four]; simp [hP]; norm_num
        · change (5 : ℚ) = 1 + ∑ y : Fin 4, rwProb P4 2 y * _
          rw [Fin.sum_univ_four]; simp [hP]; norm_num
        · exact absurd rfl hx)
    intro u; exact (congrFun heq u).symm
  -- Cover time of `P_4` from `0` equals `H(0, 3) = 9`!
  have hcov_012 : ∀ u ∈ ({0, 1, 2} : Finset (Fin 4)),
      coverTimeState P4 hd hc {0, 1, 2} u = hitTime P4 hd hc u 3 := by
    have hS : ({0, 1, 2} : Finset (Fin 4)) ≠ Finset.univ := by decide
    have huniq := exists_unique_harmonic_solution (rwChain P4 hd) {0, 1, 2}
      (fun x _ => ⟨3, by decide, rwChain_irreducible_of_connected P4 hd hc x 3⟩)
      (fun _ => 1) (fun _ => 0)
    have hf1 : (∀ x, x ∉ ({0, 1, 2} : Finset (Fin 4)) → coverTimeState P4 hd hc {0, 1, 2} x = 0) ∧
        (∀ x ∈ ({0, 1, 2} : Finset (Fin 4)), coverTimeState P4 hd hc {0, 1, 2} x =
          1 + ∑ y : Fin 4, (rwChain P4 hd).P x y * coverTimeState P4 hd hc {0, 1, 2} y) := by
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have hx3 : x = 3 := by fin_cases x <;> simp_all
        subst hx3
        rw [coverTimeState_notMem _ _ _ (by decide : (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4))),
          show insert (3 : Fin 4) ({0, 1, 2} : Finset (Fin 4)) = Finset.univ by decide,
          coverTimeState_univ]
      · change coverTimeState P4 hd hc {0, 1, 2} x =
          1 + ∑ y : Fin 4, rwProb P4 x y * coverTimeState P4 hd hc {0, 1, 2} y
        rw [coverTimeState_step _ _ _ hS hx]
        congr 1; refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y ∈ ({0, 1, 2} : Finset (Fin 4))
        · rw [Finset.insert_eq_of_mem hy]
        · rw [coverTimeState_notMem _ _ _ hy]
    have hf2 : (∀ x, x ∉ ({0, 1, 2} : Finset (Fin 4)) → hitTime P4 hd hc x 3 = 0) ∧
        (∀ x ∈ ({0, 1, 2} : Finset (Fin 4)), hitTime P4 hd hc x 3 =
          1 + ∑ y : Fin 4, (rwChain P4 hd).P x y * hitTime P4 hd hc y 3) := by
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have hx3 : x = 3 := by fin_cases x <;> simp_all
        subst hx3; exact hitTime_self P4 hd hc 3
      · have hx3 : x ≠ 3 := by intro h; subst h; simp at hx
        exact hitTime_step P4 hd hc hx3
    have heq := huniq.unique hf1 hf2
    intro u _; exact congrFun heq u
  have hcov_01 : coverTimeState P4 hd hc {0, 1} 1 = 8 := by
    have hS : ({0, 1} : Finset (Fin 4)) ≠ Finset.univ := by decide
    have hc1 := coverTimeState_step P4 hd hc hS (by decide : (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)))
    have hc0 := coverTimeState_step P4 hd hc hS (by decide : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)))
    rw [Fin.sum_univ_four] at hc0 hc1
    simp only [hP] at hc0 hc1
    have hins01 : insert (1 : Fin 4) ({0, 1} : Finset (Fin 4)) = {0, 1} := by decide
    have hins00 : insert (0 : Fin 4) ({0, 1} : Finset (Fin 4)) = {0, 1} := by decide
    have hins2 : insert (2 : Fin 4) ({0, 1} : Finset (Fin 4)) = {0, 1, 2} := by decide
    rw [hins01] at hc0
    rw [hins00, hins2, hcov_012 2 (by decide : (2 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4))),
      hhit3 2] at hc1
    norm_num at hc0 hc1 ⊢
    linarith
  have hcov_0 : coverTime P4 hd hc 0 = 9 := by
    unfold coverTime
    have hS : ({0} : Finset (Fin 4)) ≠ Finset.univ := by decide
    rw [coverTimeState_step P4 hd hc hS (Finset.mem_singleton_self 0), Fin.sum_univ_four]
    simp only [hP]
    rw [show insert (1 : Fin 4) ({0} : Finset (Fin 4)) = {0, 1} by decide, hcov_01]
    norm_num
  refine ⟨by rw [pathGraph_numDarts], hhit0 1, hhit0 2, hhit0 3, ?_, ?_, ?_, hcov_0⟩
  · have h := pathGraph_commute_eq_two_m 4 (by omega) 0 (by omega)
    norm_num at h; exact h
  · have h := pathGraph_commute_eq_two_m 4 (by omega) 1 (by omega)
    norm_num at h; exact h
  · have h := pathGraph_commute_eq_two_m 4 (by omega) 2 (by omega)
    norm_num at h; exact h

/-- 4-cycle graph `C_4` (`0 - 1 - 2 - 3 - 0`, `deg = 2`, `numDarts = 8`, `numEdges = 4`). -/
def cycleC4 : UndirGraph 4 where
  deg := fun _ => 2
  rot := fun
    | ⟨0, 0⟩ => ⟨1, 0⟩ | ⟨1, 0⟩ => ⟨0, 0⟩
    | ⟨1, 1⟩ => ⟨2, 0⟩ | ⟨2, 0⟩ => ⟨1, 1⟩
    | ⟨2, 1⟩ => ⟨3, 0⟩ | ⟨3, 0⟩ => ⟨2, 1⟩
    | ⟨3, 1⟩ => ⟨0, 1⟩ | ⟨0, 1⟩ => ⟨3, 1⟩
  rot_invol := by rintro ⟨v, p⟩; fin_cases v <;> fin_cases p <;> rfl

/-- Positivity of degrees in `C_4`. -/
theorem cycleC4_deg_pos : ∀ v : Fin 4, 0 < cycleC4.deg v := fun _ => by simp [cycleC4]

/-- Connectedness of `C_4`. -/
theorem cycleC4_connected : IsConnected cycleC4 := by
  have h01 : Adj cycleC4 0 1 := ⟨⟨0, by simp [cycleC4]⟩, rfl⟩
  have h12 : Adj cycleC4 1 2 := ⟨⟨1, by simp [cycleC4]⟩, rfl⟩
  have h23 : Adj cycleC4 2 3 := ⟨⟨1, by simp [cycleC4]⟩, rfl⟩
  have h30 : Adj cycleC4 3 0 := ⟨⟨1, by simp [cycleC4]⟩, rfl⟩
  have hfrom0 : ∀ v : Fin 4, Reachable cycleC4 0 v := fun v => by
    fin_cases v
    · exact reachable_refl _ _
    · exact ⟨1, ReachableIn.step h01 (ReachableIn.refl _)⟩
    · exact ⟨2, ReachableIn.step h01 (ReachableIn.step h12 (ReachableIn.refl _))⟩
    · exact ⟨1, ReachableIn.step (adj_symm _ h30) (ReachableIn.refl _)⟩
  intro u v
  exact reachable_trans _ (reachable_symm _ (hfrom0 u)) (hfrom0 v)

/-- Exact hitting, commute, and cover times on `C_4`:
`H(1, 0) = H(3, 0) = 3`, `H(2, 0) = 4`, `C(0, 1) = 6 < 8 = 2 |E|`, and `Cover(C_4, 0) = 6`. -/
theorem cycleC4_exact_times :
    numDarts cycleC4 = 8 ∧
    hitTime cycleC4 cycleC4_deg_pos cycleC4_connected 1 0 = 3 ∧
    hitTime cycleC4 cycleC4_deg_pos cycleC4_connected 2 0 = 4 ∧
    hitTime cycleC4 cycleC4_deg_pos cycleC4_connected 3 0 = 3 ∧
    commuteTime cycleC4 cycleC4_deg_pos cycleC4_connected 0 1 = 6 ∧
    coverTime cycleC4 cycleC4_deg_pos cycleC4_connected 0 = 6 := by
  have hm : ∀ u v : Fin 4, edgeMult cycleC4 u v =
      match u.1, v.1 with
      | 0, 1 => 1 | 0, 3 => 1 | 1, 0 => 1 | 1, 2 => 1
      | 2, 1 => 1 | 2, 3 => 1 | 3, 2 => 1 | 3, 0 => 1
      | _, _ => 0 := by decide
  have hP : ∀ u v : Fin 4, rwProb cycleC4 u v =
      match u.1, v.1 with
      | 0, 1 => 1 / 2 | 0, 3 => 1 / 2
      | 1, 0 => 1 / 2 | 1, 2 => 1 / 2
      | 2, 1 => 1 / 2 | 2, 3 => 1 / 2
      | 3, 2 => 1 / 2 | 3, 0 => 1 / 2
      | _, _ => 0 := by
    intro u v
    rw [rwProb, hm u v]
    fin_cases u <;> fin_cases v <;> norm_num [cycleC4]
  have hhit0 : ∀ u : Fin 4, hitTime cycleC4 cycleC4_deg_pos cycleC4_connected u 0 =
      match u.1 with | 0 => 0 | 1 => 3 | 2 => 4 | _ => 3 := by
    have heq := chainHitTime_unique (rwChain cycleC4 cycleC4_deg_pos)
      (fun x => rwChain_irreducible_of_connected cycleC4 cycleC4_deg_pos cycleC4_connected x 0)
      (fun u => match u.1 with | 0 => 0 | 1 => 3 | 2 => 4 | _ => 3) rfl (by
        intro x hx
        fin_cases x
        · exact absurd rfl hx
        · change (3 : ℚ) = 1 + ∑ y : Fin 4, rwProb cycleC4 1 y * _
          rw [Fin.sum_univ_four]; simp [hP]; norm_num
        · change (4 : ℚ) = 1 + ∑ y : Fin 4, rwProb cycleC4 2 y * _
          rw [Fin.sum_univ_four]; simp [hP]; norm_num
        · change (3 : ℚ) = 1 + ∑ y : Fin 4, rwProb cycleC4 3 y * _
          rw [Fin.sum_univ_four]; simp [hP]; norm_num)
    intro u; exact (congrFun heq u).symm
  have hhit1 : hitTime cycleC4 cycleC4_deg_pos cycleC4_connected 0 1 = 3 := by
    have heq := chainHitTime_unique (rwChain cycleC4 cycleC4_deg_pos)
      (fun x => rwChain_irreducible_of_connected cycleC4 cycleC4_deg_pos cycleC4_connected x 1)
      (fun u => match u.1 with | 0 => 3 | 1 => 0 | 2 => 3 | _ => 4) rfl (by
        intro x hx
        fin_cases x
        · change (3 : ℚ) = 1 + ∑ y : Fin 4, rwProb cycleC4 0 y * _
          rw [Fin.sum_univ_four]; simp [hP]; norm_num
        · exact absurd rfl hx
        · change (3 : ℚ) = 1 + ∑ y : Fin 4, rwProb cycleC4 2 y * _
          rw [Fin.sum_univ_four]; simp [hP]; norm_num
        · change (4 : ℚ) = 1 + ∑ y : Fin 4, rwProb cycleC4 3 y * _
          rw [Fin.sum_univ_four]; simp [hP]; norm_num)
    change chainHitTime (rwChain cycleC4 cycleC4_deg_pos) _ 0 = 3
    exact (congrFun heq 0).symm
  have hcomm01 : commuteTime cycleC4 cycleC4_deg_pos cycleC4_connected 0 1 = 6 := by
    unfold commuteTime; rw [hhit1, hhit0 1]; norm_num
  -- 3-vertex subsets on `C_4`: remaining cover time at endpoints of the arc is `3`, middle is `4`.
  have hcov3_012 : coverTimeState cycleC4 cycleC4_deg_pos cycleC4_connected {0, 1, 2} 0 = 3 ∧
      coverTimeState cycleC4 cycleC4_deg_pos cycleC4_connected {0, 1, 2} 2 = 3 := by
    have hS : ({0, 1, 2} : Finset (Fin 4)) ≠ Finset.univ := by decide
    have h0 := coverTimeState_step cycleC4 cycleC4_deg_pos cycleC4_connected hS
      (by decide : (0 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)))
    have h1 := coverTimeState_step cycleC4 cycleC4_deg_pos cycleC4_connected hS
      (by decide : (1 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)))
    have h2 := coverTimeState_step cycleC4 cycleC4_deg_pos cycleC4_connected hS
      (by decide : (2 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)))
    rw [Fin.sum_univ_four] at h0 h1 h2
    simp only [hP] at h0 h1 h2
    have hi0 : insert (0 : Fin 4) ({0, 1, 2} : Finset (Fin 4)) = {0, 1, 2} := by decide
    have hi1 : insert (1 : Fin 4) ({0, 1, 2} : Finset (Fin 4)) = {0, 1, 2} := by decide
    have hi2 : insert (2 : Fin 4) ({0, 1, 2} : Finset (Fin 4)) = {0, 1, 2} := by decide
    have hi3 : insert (3 : Fin 4) ({0, 1, 2} : Finset (Fin 4)) = Finset.univ := by decide
    rw [hi1, hi3, coverTimeState_univ] at h0
    rw [hi0, hi2] at h1
    rw [hi1, hi3, coverTimeState_univ] at h2
    norm_num at h0 h1 h2
    exact ⟨by linarith, by linarith⟩
  have hcov3_013 : coverTimeState cycleC4 cycleC4_deg_pos cycleC4_connected {0, 1, 3} 1 = 3 ∧
      coverTimeState cycleC4 cycleC4_deg_pos cycleC4_connected {0, 1, 3} 3 = 3 := by
    have hS : ({0, 1, 3} : Finset (Fin 4)) ≠ Finset.univ := by decide
    have h0 := coverTimeState_step cycleC4 cycleC4_deg_pos cycleC4_connected hS
      (by decide : (0 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)))
    have h1 := coverTimeState_step cycleC4 cycleC4_deg_pos cycleC4_connected hS
      (by decide : (1 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)))
    have h3 := coverTimeState_step cycleC4 cycleC4_deg_pos cycleC4_connected hS
      (by decide : (3 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)))
    rw [Fin.sum_univ_four] at h0 h1 h3
    simp only [hP] at h0 h1 h3
    have hi0 : insert (0 : Fin 4) ({0, 1, 3} : Finset (Fin 4)) = {0, 1, 3} := by decide
    have hi1 : insert (1 : Fin 4) ({0, 1, 3} : Finset (Fin 4)) = {0, 1, 3} := by decide
    have hi2 : insert (2 : Fin 4) ({0, 1, 3} : Finset (Fin 4)) = Finset.univ := by decide
    have hi3 : insert (3 : Fin 4) ({0, 1, 3} : Finset (Fin 4)) = {0, 1, 3} := by decide
    rw [hi1, hi3] at h0
    rw [hi0, hi2, coverTimeState_univ] at h1
    rw [hi0, hi2, coverTimeState_univ] at h3
    norm_num at h0 h1 h3
    exact ⟨by linarith, by linarith⟩
  have hcov3_023 : coverTimeState cycleC4 cycleC4_deg_pos cycleC4_connected {0, 2, 3} 0 = 3 ∧
      coverTimeState cycleC4 cycleC4_deg_pos cycleC4_connected {0, 2, 3} 2 = 3 := by
    have hS : ({0, 2, 3} : Finset (Fin 4)) ≠ Finset.univ := by decide
    have h0 := coverTimeState_step cycleC4 cycleC4_deg_pos cycleC4_connected hS
      (by decide : (0 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)))
    have h2 := coverTimeState_step cycleC4 cycleC4_deg_pos cycleC4_connected hS
      (by decide : (2 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)))
    have h3 := coverTimeState_step cycleC4 cycleC4_deg_pos cycleC4_connected hS
      (by decide : (3 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)))
    rw [Fin.sum_univ_four] at h0 h2 h3
    simp only [hP] at h0 h2 h3
    have hi0 : insert (0 : Fin 4) ({0, 2, 3} : Finset (Fin 4)) = {0, 2, 3} := by decide
    have hi1 : insert (1 : Fin 4) ({0, 2, 3} : Finset (Fin 4)) = Finset.univ := by decide
    have hi2 : insert (2 : Fin 4) ({0, 2, 3} : Finset (Fin 4)) = {0, 2, 3} := by decide
    have hi3 : insert (3 : Fin 4) ({0, 2, 3} : Finset (Fin 4)) = {0, 2, 3} := by decide
    rw [hi1, hi3, coverTimeState_univ] at h0
    rw [hi1, hi3, coverTimeState_univ] at h2
    rw [hi0, hi2] at h3
    norm_num at h0 h2 h3
    exact ⟨by linarith, by linarith⟩
  have hcov2_01 : coverTimeState cycleC4 cycleC4_deg_pos cycleC4_connected {0, 1} 1 = 5 := by
    have hS : ({0, 1} : Finset (Fin 4)) ≠ Finset.univ := by decide
    have h0 := coverTimeState_step cycleC4 cycleC4_deg_pos cycleC4_connected hS
      (by decide : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)))
    have h1 := coverTimeState_step cycleC4 cycleC4_deg_pos cycleC4_connected hS
      (by decide : (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)))
    rw [Fin.sum_univ_four] at h0 h1
    simp only [hP] at h0 h1
    have hi0 : insert (0 : Fin 4) ({0, 1} : Finset (Fin 4)) = {0, 1} := by decide
    have hi1 : insert (1 : Fin 4) ({0, 1} : Finset (Fin 4)) = {0, 1} := by decide
    have hi2 : insert (2 : Fin 4) ({0, 1} : Finset (Fin 4)) = {0, 1, 2} := by decide
    have hi3 : insert (3 : Fin 4) ({0, 1} : Finset (Fin 4)) = {0, 1, 3} := by decide
    rw [hi1, hi3, hcov3_013.2] at h0
    rw [hi0, hi2, hcov3_012.2] at h1
    norm_num at h0 h1
    linarith
  have hcov2_03 : coverTimeState cycleC4 cycleC4_deg_pos cycleC4_connected {0, 3} 3 = 5 := by
    have hS : ({0, 3} : Finset (Fin 4)) ≠ Finset.univ := by decide
    have h0 := coverTimeState_step cycleC4 cycleC4_deg_pos cycleC4_connected hS
      (by decide : (0 : Fin 4) ∈ ({0, 3} : Finset (Fin 4)))
    have h3 := coverTimeState_step cycleC4 cycleC4_deg_pos cycleC4_connected hS
      (by decide : (3 : Fin 4) ∈ ({0, 3} : Finset (Fin 4)))
    rw [Fin.sum_univ_four] at h0 h3
    simp only [hP] at h0 h3
    have hi0 : insert (0 : Fin 4) ({0, 3} : Finset (Fin 4)) = {0, 3} := by decide
    have hi1 : insert (1 : Fin 4) ({0, 3} : Finset (Fin 4)) = {0, 1, 3} := by decide
    have hi2 : insert (2 : Fin 4) ({0, 3} : Finset (Fin 4)) = {0, 2, 3} := by decide
    have hi3 : insert (3 : Fin 4) ({0, 3} : Finset (Fin 4)) = {0, 3} := by decide
    rw [hi1, hi3, hcov3_013.1] at h0
    rw [hi0, hi2, hcov3_023.2] at h3
    norm_num at h0 h3
    linarith
  have hcov0 : coverTime cycleC4 cycleC4_deg_pos cycleC4_connected 0 = 6 := by
    unfold coverTime
    have hS : ({0} : Finset (Fin 4)) ≠ Finset.univ := by decide
    rw [coverTimeState_step cycleC4 cycleC4_deg_pos cycleC4_connected hS (Finset.mem_singleton_self 0),
      Fin.sum_univ_four]
    simp only [hP]
    rw [show insert (1 : Fin 4) ({0} : Finset (Fin 4)) = {0, 1} by decide,
      show insert (3 : Fin 4) ({0} : Finset (Fin 4)) = {0, 3} by decide, hcov2_01, hcov2_03]
    norm_num
  exact ⟨by decide, hhit0 1, hhit0 2, hhit0 3, hcomm01, hcov0⟩

/-! ### 4.2 Kernel-Verified Short Universal Traversal Sequences for `(3, 2)` and `(4, 2)` -/

/-- Apply a pairing list representing an involution to an index `i : Nat`. -/
def applyPairing : List (Nat × Nat) → Nat → Nat
  | [], i => i
  | (a, b) :: rest, i =>
      if i == a then b else if i == b then a else applyPairing rest i

/-- Depth-bounded recursive predicate checker over all involutions on `xs` (recursion depth at most
`xs.length`, avoiding long linear lists). -/
def checkAllPairings : Nat → List Nat → List (Nat × Nat) → (List (Nat × Nat) → Bool) → Bool
  | 0, [], acc, P => P acc
  | 0, _ :: _, _, _ => true
  | _ + 1, [], acc, P => P acc
  | k + 1, x :: rest, acc, P =>
      checkAllPairings k rest ((x, x) :: acc) P &&
      rest.all fun y => checkAllPairings k (rest.erase y) ((x, y) :: acc) P

/-- Soundness of `checkAllPairings`: if `checkAllPairings k xs acc P = true`, then `P` holds on
some extension `ps` of `acc` representing any `f`-invariant involution on `xs`. -/
theorem checkAllPairings_sound {m : Nat} (f : Fin m → Fin m) (hinv : ∀ x, f (f x) = x)
    (P : List (Nat × Nat) → Bool) :
    ∀ (k : Nat) (xs : List Nat) (acc : List (Nat × Nat)),
      xs.length ≤ k → xs.Nodup →
      ∀ (hlt : ∀ x ∈ xs, x < m),
      (∀ x (hx : x ∈ xs), (f ⟨x, hlt x hx⟩).1 ∈ xs) →
      (∀ (a b : Nat), (a, b) ∈ acc → a ∉ xs ∧ b ∉ xs) →
      checkAllPairings k xs acc P = true →
      ∃ ps : List (Nat × Nat), P ps = true ∧
        (∀ x (hx : x ∈ xs), applyPairing ps x = (f ⟨x, hlt x hx⟩).1) ∧
        (∀ z : Nat, z ∉ xs → applyPairing ps z = applyPairing acc z) := by
  intro k
  induction k with
  | zero =>
    intro xs acc hlen _ _ _ _ hchk
    cases xs with
    | nil =>
      simp only [checkAllPairings] at hchk
      exact ⟨acc, hchk, (fun _ h => nomatch h), (fun _ _ => rfl)⟩
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro xs acc hlen hnd hlt hclosed hdisj hchk
    cases xs with
    | nil =>
      simp only [checkAllPairings] at hchk
      exact ⟨acc, hchk, (fun _ h => nomatch h), (fun _ _ => rfl)⟩
    | cons x rest =>
      simp only [checkAllPairings, Bool.and_eq_true, List.all_eq_true] at hchk
      have hx_lt : x < m := hlt x (List.mem_cons_self ..)
      have hx_not : x ∉ rest := (List.nodup_cons.mp hnd).1
      have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
      let y : Nat := (f ⟨x, hx_lt⟩).1
      have hy_in : y ∈ x :: rest := hclosed x (List.mem_cons_self ..)
      have hy_lt : y < m := (f ⟨x, hx_lt⟩).isLt
      by_cases hyx : y = x
      · have hrest_closed : ∀ z (hz : z ∈ rest),
            (f ⟨z, hlt z (List.mem_cons_of_mem _ hz)⟩).1 ∈ rest := by
          intro z hz
          have hmem := hclosed z (List.mem_cons_of_mem _ hz)
          rcases List.mem_cons.mp hmem with hzx | hzr
          · exfalso
            have hfzeq : f ⟨z, hlt z (List.mem_cons_of_mem _ hz)⟩ = ⟨x, hx_lt⟩ := Fin.ext hzx
            have hinv_z := congrArg f hfzeq
            rw [hinv] at hinv_z
            have hz_eq_y : z = y := congrArg Fin.val hinv_z
            have hz_eq_x : z = x := hz_eq_y.trans hyx
            exact hx_not (hz_eq_x ▸ hz)
          · exact hzr
        have hdisj' : ∀ a b, (a, b) ∈ (x, x) :: acc → a ∉ rest ∧ b ∉ rest := by
          intro a b hab
          rcases List.mem_cons.mp hab with h1 | h2
          · cases h1; exact ⟨hx_not, hx_not⟩
          · have hd := hdisj a b h2
            exact ⟨fun h => hd.1 (List.mem_cons_of_mem _ h), fun h => hd.2 (List.mem_cons_of_mem _ h)⟩
        obtain ⟨ps, hP, hps_in, hps_out⟩ := ih rest ((x, x) :: acc) (by simp at hlen; omega)
          hnd_rest (fun z hz => hlt z (List.mem_cons_of_mem _ hz)) hrest_closed hdisj' hchk.1
        refine ⟨ps, hP, ?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hzr
          · rw [hps_out z hx_not]
            simp only [applyPairing, beq_self_eq_true, ↓reduceIte]
            exact hyx.symm
          · exact hps_in z hzr
        · intro z hz
          have hzx : z ≠ x := fun h => hz (h ▸ List.mem_cons_self ..)
          have hzr : z ∉ rest := fun h => hz (List.mem_cons_of_mem _ h)
          rw [hps_out z hzr]
          simp [applyPairing, hzx]
      · have hy_rest : y ∈ rest := (List.mem_cons.mp hy_in).resolve_left hyx
        let rest' := rest.erase y
        have hnd' : rest'.Nodup := hnd_rest.erase y
        have hlen' : rest'.length ≤ k := by
          have : rest'.length ≤ rest.length := List.length_erase_le
          simp at hlen; omega
        have hlt' : ∀ z ∈ rest', z < m := fun z hz =>
          hlt z (List.mem_cons_of_mem _ (List.mem_of_mem_erase hz))
        have hclosed' : ∀ z (hz : z ∈ rest'), (f ⟨z, hlt' z hz⟩).1 ∈ rest' := by
          intro z hz
          have hz_rest : z ∈ rest := List.mem_of_mem_erase hz
          have hz_ne_y : z ≠ y := (hnd_rest.mem_erase_iff.mp hz).1
          have hz_ne_x : z ≠ x := fun h => hx_not (h ▸ hz_rest)
          have hf_ne_x : (f ⟨z, hlt' z hz⟩).1 ≠ x := by
            intro hfx
            have hfzeq : f ⟨z, hlt' z hz⟩ = ⟨x, hx_lt⟩ := Fin.ext hfx
            have hinv_z := congrArg f hfzeq
            rw [hinv] at hinv_z
            exact hz_ne_y (congrArg Fin.val hinv_z)
          have hf_ne_y : (f ⟨z, hlt' z hz⟩).1 ≠ y := by
            intro hfy
            have hfzeq : f ⟨z, hlt' z hz⟩ = f ⟨x, hx_lt⟩ := Fin.ext hfy
            have hinv_z := congrArg f hfzeq
            rw [hinv, hinv] at hinv_z
            exact hz_ne_x (congrArg Fin.val hinv_z)
          have hmem := hclosed z (List.mem_cons_of_mem _ hz_rest)
          have hmem_rest : (f ⟨z, hlt' z hz⟩).1 ∈ rest := (List.mem_cons.mp hmem).resolve_left hf_ne_x
          exact hnd_rest.mem_erase_iff.mpr ⟨hf_ne_y, hmem_rest⟩
        have hx_not' : x ∉ rest' := fun h => hx_not (List.mem_of_mem_erase h)
        have hy_not' : y ∉ rest' := fun h => (hnd_rest.mem_erase_iff.mp h).1 rfl
        have hdisj' : ∀ a b, (a, b) ∈ (x, y) :: acc → a ∉ rest' ∧ b ∉ rest' := by
          intro a b hab
          rcases List.mem_cons.mp hab with h1 | h2
          · cases h1; exact ⟨hx_not', hy_not'⟩
          · have hd := hdisj a b h2
            exact ⟨fun h => hd.1 (List.mem_cons_of_mem _ (List.mem_of_mem_erase h)),
                   fun h => hd.2 (List.mem_cons_of_mem _ (List.mem_of_mem_erase h))⟩
        obtain ⟨ps, hP, hps_in, hps_out⟩ := ih rest' ((x, y) :: acc) hlen' hnd' hlt' hclosed'
          hdisj' (hchk.2 y hy_rest)
        refine ⟨ps, hP, ?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hzr
          · rw [hps_out z hx_not']
            simp only [applyPairing, beq_self_eq_true, ↓reduceIte]
            rfl
          · by_cases hzy : z = y
            · subst hzy
              rw [hps_out y hy_not']
              have hne_yx : y ≠ x := hyx
              simp only [applyPairing, beq_iff_eq, hne_yx, ↓reduceIte]
              have hf_y : f ⟨y, hy_lt⟩ = ⟨x, hx_lt⟩ := by
                have hy_eq : (⟨y, hy_lt⟩ : Fin m) = f ⟨x, hx_lt⟩ := Fin.ext rfl
                rw [hy_eq, hinv]
              exact (congrArg Fin.val hf_y).symm
            · exact hps_in z (hnd_rest.mem_erase_iff.mpr ⟨hzy, hzr⟩)
        · intro z hz
          have hzx : z ≠ x := fun h => hz (h ▸ List.mem_cons_self ..)
          have hzy : z ≠ y := fun h => hz (List.mem_cons_of_mem _ (h ▸ hy_rest))
          have hzr' : z ∉ rest' := fun h => hz (List.mem_cons_of_mem _ (List.mem_of_mem_erase h))
          rw [hps_out z hzr']
          simp [applyPairing, hzx, hzy]

/-- Soundness bridge from `checkAllPairings` on `List.range (n * d)` to arbitrary `PortGraph n d`. -/
theorem checkAllPairings_of_portGraph {n d : Nat} (hd : 0 < d) (P : List (Nat × Nat) → Bool)
    (hchk : checkAllPairings (n * d) (List.range (n * d)) [] P = true) (G : PortGraph n d) :
    ∃ ps : List (Nat × Nat), P ps = true ∧
      ∀ (v : Fin n) (p : Fin d),
        applyPairing ps (v.1 * d + p.1) = (G.rot (v, p)).1.1 * d + (G.rot (v, p)).2.1 := by
  let encode : Fin n × Fin d → Fin (n * d) := fun vp =>
    ⟨vp.1.1 * d + vp.2.1, by
      have h1 : vp.1.1 + 1 ≤ n := vp.1.isLt
      have h2 : vp.2.1 < d := vp.2.isLt
      have h3 : (vp.1.1 + 1) * d ≤ n * d := Nat.mul_le_mul_right d h1
      nlinarith⟩
  let decode : Fin (n * d) → Fin n × Fin d := fun idx =>
    (⟨idx.1 / d, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm n d))⟩,
     ⟨idx.1 % d, Nat.mod_lt idx.1 hd⟩)
  have hdec_enc : ∀ vp : Fin n × Fin d, decode (encode vp) = vp := fun ⟨v, p⟩ => by
    apply Prod.ext <;> apply Fin.ext
    · dsimp only [decode, encode]
      rw [Nat.mul_comm v.1 d, Nat.mul_add_div hd, Nat.div_eq_of_lt p.isLt, Nat.add_zero]
    · dsimp only [decode, encode]
      rw [Nat.mul_comm v.1 d, Nat.mul_add_mod, Nat.mod_eq_of_lt p.isLt]
  have henc_dec : ∀ idx : Fin (n * d), encode (decode idx) = idx := fun idx => by
    apply Fin.ext
    dsimp only [encode, decode]
    have hdm := Nat.div_add_mod idx.1 d
    rw [Nat.mul_comm] at hdm
    exact hdm
  let f : Fin (n * d) → Fin (n * d) := fun idx => encode (G.rot (decode idx))
  have hf_invol : ∀ idx, f (f idx) = idx := fun idx => by
    dsimp only [f]
    rw [hdec_enc, G.rot_invol, henc_dec]
  obtain ⟨ps, hP, hps_eq, _⟩ := checkAllPairings_sound f hf_invol P (n * d) (List.range (n * d)) []
    (by simp) List.nodup_range (fun x hx => List.mem_range.mp hx)
    (fun x _ => List.mem_range.mpr (f _).isLt) (fun _ _ h => nomatch h) hchk
  refine ⟨ps, hP, fun v p => ?_⟩
  have hidx_lt : v.1 * d + p.1 < n * d := (encode (v, p)).isLt
  have hmem : v.1 * d + p.1 ∈ List.range (n * d) := List.mem_range.mpr hidx_lt
  have h1 := hps_eq (v.1 * d + p.1) hmem
  have h2 : (⟨v.1 * d + p.1, hidx_lt⟩ : Fin (n * d)) = encode (v, p) := rfl
  rw [h1, h2]
  dsimp only [f]
  rw [hdec_enc]

/-- Computable step along port `p` using pairing list `ps` on a `d`-regular port graph. -/
def stepPairing (d : Nat) (ps : List (Nat × Nat)) (v p : Nat) : Nat :=
  applyPairing ps (v * d + p) / d

/-- Computable `k`-step reachability closure from vertex `0` via bitmask/list of visited vertices. -/
def reachStep (n d : Nat) (ps : List (Nat × Nat)) (vis : List Nat) : List Nat :=
  (List.range n).filter fun w =>
    vis.contains w ||
    vis.any fun u => (List.range d).any fun p => stepPairing d ps u p == w

/-- Iterated reachability closure `n` times from `0`. -/
def reachFromZero (n d : Nat) (ps : List (Nat × Nat)) : Nat → List Nat
  | 0 => [0]
  | k + 1 => reachStep n d ps (reachFromZero n d ps k)

/-- Computable connectedness test for pairing list `ps` on `n` vertices of degree `d`. -/
def isConnPairing (n d : Nat) (ps : List (Nat × Nat)) : Bool :=
  (List.range n).all fun w => (reachFromZero n d ps n).contains w

/-- Computable traversal check: returns `true` iff port sequence `U` visits all `n` vertices from
start vertex `s`. -/
def coversFromPairing (n d : Nat) (ps : List (Nat × Nat)) (s : Nat) (U : List (Fin d)) : Bool :=
  let rec go (v : Nat) (vis : List Nat) : List (Fin d) → List Nat
    | [] => vis
    | p :: rest =>
      let v' := stepPairing d ps v p.1
      go v' (v' :: vis) rest
  let vis := go s [s] U
  (List.range n).all fun w => vis.contains w

/-- Computable check that `U` covers all `n` vertices from EVERY start vertex `0..n-1`. -/
def coversAllStartsPairing (n d : Nat) (ps : List (Nat × Nat)) (U : List (Fin d)) : Bool :=
  (List.range n).all fun s => coversFromPairing n d ps s U

/-- Soundness of `isConnPairing`: if `G : PortGraph n d` (`0 < n, 0 < d`) is connected and `ps`
represents `G`, then `isConnPairing n d ps = true`. -/
theorem isConnPairing_of_connected {n d : Nat} (hn : 0 < n) (hd : 0 < d)
    (G : PortGraph n d) (ps : List (Nat × Nat))
    (hrep : ∀ (v : Fin n) (p : Fin d),
      applyPairing ps (v.1 * d + p.1) = (G.rot (v, p)).1.1 * d + (G.rot (v, p)).2.1)
    (hconn : G.IsConnected) : isConnPairing n d ps = true := by
  have hstep_eq : ∀ (u : Fin n) (p : Fin d), stepPairing d ps u.1 p.1 = (G.stepPort u p).1 := by
    intro u p
    unfold stepPairing PortGraph.stepPort
    rw [hrep u p, Nat.mul_comm (G.rot (u, p)).1.1 d, Nat.mul_add_div hd,
      Nat.div_eq_of_lt (G.rot (u, p)).2.isLt, Nat.add_zero]
  have hmono : ∀ (k : Nat) (w : Fin n),
      (reachFromZero n d ps k).contains w.1 = true →
      (reachFromZero n d ps (k + 1)).contains w.1 = true := by
    intro k w hw
    simp only [reachFromZero, reachStep, List.contains_eq_mem, List.mem_filter, List.mem_range,
      Bool.or_eq_true, decide_eq_true_eq] at hw ⊢
    exact ⟨w.isLt, Or.inl hw⟩
  have hstep_reach : ∀ (k : Nat) (u v : Fin n),
      (reachFromZero n d ps k).contains u.1 = true → Adj G.toUndirGraph u v →
      (reachFromZero n d ps (k + 1)).contains v.1 = true := by
    intro k u v hu hadj
    rcases hadj with ⟨p, hp⟩
    rw [List.contains_eq_mem, decide_eq_true_eq] at hu ⊢
    rw [reachFromZero, reachStep, List.mem_filter]
    refine ⟨List.mem_range.mpr v.isLt, ?_⟩
    rw [Bool.or_eq_true, List.any_eq_true]
    right
    refine ⟨u.1, hu, ?_⟩
    rw [List.any_eq_true]
    refine ⟨p.1, List.mem_range.mpr p.isLt, ?_⟩
    rw [beq_iff_eq, hstep_eq u p]
    exact congrArg Fin.val hp
  have hsub_all : ∀ {k : Nat} (v : Fin n),
      (reachFromZero n d ps k).contains v.1 = true →
      ∀ j, k ≤ j → (reachFromZero n d ps j).contains v.1 = true := by
    intro k v hv j hkj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkj
    induction m with
    | zero => simpa using hv
    | succ m ih => exact hmono _ _ (ih (Nat.le_add_right k m))
  have hfin : ∀ k, (reachFromZero n d ps k).toFinset ⊆ Finset.range n := by
    intro k x hx
    cases k with
    | zero =>
      have hx0 : x = 0 := by simpa [reachFromZero] using hx
      rw [hx0]
      exact Finset.mem_range.mpr hn
    | succ k =>
      simp only [reachFromZero, reachStep, List.mem_toFinset, List.mem_filter, List.mem_range] at hx
      exact Finset.mem_range.mpr hx.1
  have hcard_le : ∀ k, (reachFromZero n d ps k).toFinset.card ≤ n := fun k =>
    le_trans (Finset.card_le_card (hfin k)) (by simp)
  have hsub_fin : ∀ k, (reachFromZero n d ps k).toFinset ⊆ (reachFromZero n d ps (k + 1)).toFinset := by
    intro k x hx
    have hlt : x < n := Finset.mem_range.mp (hfin k hx)
    have hmem := hmono k ⟨x, hlt⟩ (by simpa [List.contains_eq_mem] using List.mem_toFinset.mp hx)
    simpa [List.contains_eq_mem] using hmem
  -- Either some `k < n` is a fixed point (so `reachFromZero k` already has all `n` vertices!),
  -- or `card` strictly increases at every step `0..n-1` from `≥ 1` to `≥ n + 1`, contradiction!
  have hall_n : ∀ v : Fin n, (reachFromZero n d ps n).contains v.1 = true := by
    by_cases hfix : ∃ k < n,
        (reachFromZero n d ps (k + 1)).toFinset = (reachFromZero n d ps k).toFinset
    · rcases hfix with ⟨k, hk, heq⟩
      have hby : ∀ m (z : Fin n), ReachableIn G.toUndirGraph ⟨0, hn⟩ z m →
          (reachFromZero n d ps k).contains z.1 = true := by
        intro m
        induction m with
        | zero =>
          intro z hz; cases hz
          exact hsub_all ⟨0, hn⟩ (by simp [reachFromZero]) k (Nat.zero_le k)
        | succ m ihm =>
          intro z hz
          obtain ⟨u, hu, huz⟩ := reachableIn_succ_last G.toUndirGraph hz
          have h1 := hstep_reach k u z (ihm u hu) huz
          have hmem : z.1 ∈ (reachFromZero n d ps (k + 1)).toFinset := by
            simpa [List.contains_eq_mem] using h1
          rw [heq] at hmem
          simpa [List.contains_eq_mem] using hmem
      intro v
      obtain ⟨m, hm⟩ := hconn ⟨0, hn⟩ v
      exact hsub_all v (hby m v hm) n (le_of_lt hk)
    · exfalso
      push Not at hfix
      have hstrict : ∀ k ≤ n, k + 1 ≤ (reachFromZero n d ps k).toFinset.card := by
        intro k
        induction k with
        | zero => intro _; simp [reachFromZero]
        | succ k ih =>
          intro hk
          have hne := hfix k (by omega)
          have hss : (reachFromZero n d ps k).toFinset ⊂ (reachFromZero n d ps (k + 1)).toFinset :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hsub_fin k, Ne.symm hne⟩
          have hlt := Finset.card_lt_card hss
          have := ih (by omega)
          omega
      have hbig := hstrict n (le_refl n)
      have hle := hcard_le n
      omega
  unfold isConnPairing
  rw [List.all_eq_true]
  intro w hw
  exact hall_n ⟨w, List.mem_range.mp hw⟩

/-- Soundness of `coversFromPairing` at a single start vertex `s`. -/
theorem visitedPort_univ_of_coversFromPairing {n d : Nat} (hd : 0 < d)
    (G : PortGraph n d) (ps : List (Nat × Nat)) (U : List (Fin d)) (s : Fin n)
    (hrep : ∀ (v : Fin n) (p : Fin d),
      applyPairing ps (v.1 * d + p.1) = (G.rot (v, p)).1.1 * d + (G.rot (v, p)).2.1)
    (hcov : coversFromPairing n d ps s.1 U = true) :
    G.visitedPort s U = Finset.univ := by
  have hstep_eq : ∀ (u : Fin n) (p : Fin d), stepPairing d ps u.1 p.1 = (G.stepPort u p).1 := by
    intro u p
    unfold stepPairing PortGraph.stepPort
    rw [hrep u p, Nat.mul_comm (G.rot (u, p)).1.1 d, Nat.mul_add_div hd,
      Nat.div_eq_of_lt (G.rot (u, p)).2.isLt, Nat.add_zero]
  have hgo_spec : ∀ (W : List (Fin d)) (v : Fin n) (vis : List Nat) (x : Fin n),
      x.1 ∈ coversFromPairing.go d ps v.1 vis W →
      x.1 ∈ vis ∨ x ∈ G.visitedPort v W := by
    intro W
    induction W with
    | nil =>
      intro v vis x hx
      exact Or.inl hx
    | cons p rest ih =>
      intro v vis x hx
      simp only [coversFromPairing.go, hstep_eq v p] at hx
      rcases ih (G.stepPort v p) ((G.stepPort v p).1 :: vis) x hx with h1 | h2
      · rcases List.mem_cons.mp h1 with hxv | hvis
        · exact Or.inr (Finset.mem_insert_of_mem
            ((Fin.ext hxv) ▸ G.self_mem_visitedPort (G.stepPort v p) rest))
        · exact Or.inl hvis
      · exact Or.inr (Finset.mem_insert_of_mem h2)
  unfold coversFromPairing at hcov
  rw [List.all_eq_true] at hcov
  ext x
  simp only [Finset.mem_univ, iff_true]
  have hx_mem : x.1 ∈ coversFromPairing.go d ps s.1 [s.1] U := by
    simpa [List.contains_eq_mem] using hcov x.1 (List.mem_range.mpr x.isLt)
  rcases hgo_spec U s [s.1] x hx_mem with h1 | h2
  · simp only [List.mem_singleton] at h1
    exact (Fin.ext h1) ▸ G.self_mem_visitedPort s U
  · exact h2

/-- Relabeling vertices of `G : PortGraph n d` by a permutation `σ : Equiv.Perm (Fin n)`. -/
def relabelPortGraph {n d : Nat} (G : PortGraph n d) (σ : Equiv.Perm (Fin n)) : PortGraph n d where
  rot := fun vp => (σ (G.rot (σ.symm vp.1, vp.2)).1, (G.rot (σ.symm vp.1, vp.2)).2)
  rot_invol := fun ⟨v, p⟩ => by
    apply Prod.ext
    · dsimp only
      rw [Equiv.symm_apply_apply]
      have := congrArg Prod.fst (G.rot_invol (σ.symm v, p))
      dsimp only at this
      rw [this, Equiv.apply_symm_apply]
    · dsimp only
      rw [Equiv.symm_apply_apply]
      exact congrArg Prod.snd (G.rot_invol (σ.symm v, p))

/-- Relabeling preserves connectedness of `PortGraph`. -/
theorem relabelPortGraph_isConnected {n d : Nat} (G : PortGraph n d) (σ : Equiv.Perm (Fin n))
    (hconn : G.IsConnected) : (relabelPortGraph G σ).IsConnected := by
  have hlift : ∀ {k : Nat} {u v : Fin n},
      ReachableIn G.toUndirGraph u v k →
      ReachableIn (relabelPortGraph G σ).toUndirGraph (σ u) (σ v) k := by
    intro k u v h
    induction h with
    | refl _ => exact ReachableIn.refl _
    | @step a b c _ hadj _ ih =>
      rcases hadj with ⟨p, hp⟩
      have hadj' : Adj (relabelPortGraph G σ).toUndirGraph (σ a) (σ b) := by
        refine ⟨p, ?_⟩
        dsimp only [relabelPortGraph, PortGraph.toUndirGraph]
        rw [Equiv.symm_apply_apply]
        exact congrArg σ hp
      exact ReachableIn.step hadj' ih
  intro u v
  obtain ⟨k, hk⟩ := hconn (σ.symm u) (σ.symm v)
  refine ⟨k, ?_⟩
  simpa using hlift hk

/-- Relabeling commutes with `visitedPort`. -/
theorem relabelPortGraph_visitedPort {n d : Nat} (G : PortGraph n d) (σ : Equiv.Perm (Fin n))
    (s : Fin n) (U : List (Fin d)) (x : Fin n) :
    σ x ∈ (relabelPortGraph G σ).visitedPort (σ s) U ↔ x ∈ G.visitedPort s U := by
  induction U generalizing s with
  | nil => simp [PortGraph.visitedPort]
  | cons p ps ih =>
    simp only [PortGraph.visitedPort, Finset.mem_insert]
    have hstep : (relabelPortGraph G σ).stepPort (σ s) p = σ (G.stepPort s p) := by
      simp [relabelPortGraph, PortGraph.stepPort]
    rw [hstep, ih (G.stepPort s p), Equiv.apply_eq_iff_eq]

/-- Vertex-permutation symmetry reduction: to prove `IsUniversalTraversalSeq n d U` (`0 < n`), it
suffices to verify traversal starting from vertex `0` on every connected `PortGraph n d`. -/
theorem isUniversalTraversalSeq_of_start_zero {n d : Nat} (hn : 0 < n) (U : List (Fin d))
    (h0 : ∀ G : PortGraph n d, G.IsConnected → G.visitedPort ⟨0, hn⟩ U = Finset.univ) :
    IsUniversalTraversalSeq n d U := by
  intro G hconn s
  let σ : Equiv.Perm (Fin n) := Equiv.swap s ⟨0, hn⟩
  have hcov := h0 (relabelPortGraph G σ) (relabelPortGraph_isConnected G σ hconn)
  ext x
  simp only [Finset.mem_univ, iff_true]
  have hs : σ s = ⟨0, hn⟩ := Equiv.swap_apply_left s ⟨0, hn⟩
  have hmem : σ x ∈ (relabelPortGraph G σ).visitedPort (σ s) U := by
    rw [hs, hcov]; exact Finset.mem_univ _
  exact (relabelPortGraph_visitedPort G σ s U x).mp hmem

/-- Short concrete Universal Traversal Sequence of length `6` for all `2`-regular `3`-vertex
connected port graphs. -/
def uts32 : List (Fin 2) := [1, 1, 0, 1, 0, 0]

/-- Short concrete Universal Traversal Sequence of length `14` for all `2`-regular `4`-vertex
connected port graphs. -/
def uts42 : List (Fin 2) := [1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0]

private def uts32Check (ps : List (Nat × Nat)) : Bool :=
  coversFromPairing 3 2 ps 0 uts32 || !isConnPairing 3 2 ps

private def uts42Check (ps : List (Nat × Nat)) : Bool :=
  coversFromPairing 4 2 ps 0 uts42 || !isConnPairing 4 2 ps

private theorem uts32_allPairings_ok :
    checkAllPairings 6 (List.range 6) [] uts32Check = true := by
  decide

private theorem uts42_branch_fixed :
    checkAllPairings 7 [1, 2, 3, 4, 5, 6, 7] [(0, 0)] uts42Check = true := by
  decide

private theorem uts42_branch_1 :
    checkAllPairings 7 [2, 3, 4, 5, 6, 7] [(0, 1)] uts42Check = true := by
  decide

private theorem uts42_branch_2 :
    checkAllPairings 7 [1, 3, 4, 5, 6, 7] [(0, 2)] uts42Check = true := by
  decide

private theorem uts42_branch_3 :
    checkAllPairings 7 [1, 2, 4, 5, 6, 7] [(0, 3)] uts42Check = true := by
  decide

private theorem uts42_branch_4 :
    checkAllPairings 7 [1, 2, 3, 5, 6, 7] [(0, 4)] uts42Check = true := by
  decide

private theorem uts42_branch_5 :
    checkAllPairings 7 [1, 2, 3, 4, 6, 7] [(0, 5)] uts42Check = true := by
  decide

private theorem uts42_branch_6 :
    checkAllPairings 7 [1, 2, 3, 4, 5, 7] [(0, 6)] uts42Check = true := by
  decide

private theorem uts42_branch_7 :
    checkAllPairings 7 [1, 2, 3, 4, 5, 6] [(0, 7)] uts42Check = true := by
  decide

private theorem uts42_allPairings_ok :
    checkAllPairings 8 (List.range 8) [] uts42Check = true := by
  have hrange : List.range 8 = 0 :: [1, 2, 3, 4, 5, 6, 7] := rfl
  rw [hrange]
  dsimp only [checkAllPairings]
  rw [Bool.and_eq_true, List.all_eq_true]
  refine ⟨uts42_branch_fixed, fun y hy => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact uts42_branch_1
  · exact uts42_branch_2
  · exact uts42_branch_3
  · exact uts42_branch_4
  · exact uts42_branch_5
  · exact uts42_branch_6
  · exact uts42_branch_7

/-- **Kernel-Verified Concrete UTS (`uts32_is_uts`):** `uts32` (length `6`) is a Universal Traversal
Sequence for ALL `2`-regular `3`-vertex connected port graphs (`32` connected graphs, `3` starts). -/
theorem uts32_is_uts : IsUniversalTraversalSeq 3 2 uts32 := by
  refine isUniversalTraversalSeq_of_start_zero (by omega) uts32 fun G hconn => ?_
  obtain ⟨ps, hok, hrep⟩ := checkAllPairings_of_portGraph (by omega : 0 < 2) uts32Check
    uts32_allPairings_ok G
  have hc := isConnPairing_of_connected (by omega) (by omega) G ps hrep hconn
  dsimp only [uts32Check] at hok
  simp only [hc, Bool.not_true, Bool.or_false] at hok
  exact visitedPort_univ_of_coversFromPairing (by omega) G ps uts32 ⟨0, by omega⟩ hrep hok

/-- **Kernel-Verified Concrete UTS (`uts42_is_uts`):** `uts42` (length `14`) is a Universal Traversal
Sequence for ALL `2`-regular `4`-vertex connected port graphs (`240` connected graphs, `4` starts). -/
theorem uts42_is_uts : IsUniversalTraversalSeq 4 2 uts42 := by
  refine isUniversalTraversalSeq_of_start_zero (by omega) uts42 fun G hconn => ?_
  obtain ⟨ps, hok, hrep⟩ := checkAllPairings_of_portGraph (by omega : 0 < 2) uts42Check
    uts42_allPairings_ok G
  have hc := isConnPairing_of_connected (by omega) (by omega) G ps hrep hconn
  dsimp only [uts42Check] at hok
  simp only [hc, Bool.not_true, Bool.or_false] at hok
  exact visitedPort_univ_of_coversFromPairing (by omega) G ps uts42 ⟨0, by omega⟩ hrep hok

/-! ### 4.3 Directed-Graph Exponential Sharpness Counterexample -/

/-- Directed backward-reset Markov chain on `n + 1` vertices (`0, 1, ..., n`):
from each `k < n`, step forward to `k + 1` with probability `1/2` or reset to `0` with probability
`1/2`; target `n` is absorbing. -/
def directedResetChain (n : Nat) : MarkovChain (Fin (n + 1)) where
  P := fun u v =>
    if u.1 = n then (if v = u then 1 else 0)
    else (if v.1 = u.1 + 1 then (1 / 2 : ℚ) else 0) + (if v.1 = 0 then (1 / 2 : ℚ) else 0)
  nonneg := fun u v => by split_ifs <;> positivity
  row_sum := fun u => by
    by_cases hun : u.1 = n
    · simp only [hun, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [hun, ↓reduceIte]
      rw [Finset.sum_add_distrib]
      have h1 : ∑ v : Fin (n + 1), (if v.1 = u.1 + 1 then (1 / 2 : ℚ) else 0) = 1 / 2 := by
        have hiff : ∀ v : Fin (n + 1), v.1 = u.1 + 1 ↔ v = ⟨u.1 + 1, by omega⟩ :=
          fun v => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
        simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h2 : ∑ v : Fin (n + 1), (if v.1 = 0 then (1 / 2 : ℚ) else 0) = 1 / 2 := by
        have hiff : ∀ v : Fin (n + 1), v.1 = 0 ↔ v = ⟨0, by omega⟩ :=
          fun v => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
        simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [h1, h2]
      norm_num

/-- Every vertex in `directedResetChain n` can reach target `Fin.last n`. -/
theorem directedResetChain_reach (n : Nat) (x : Fin (n + 1)) :
    ChainReach (directedResetChain n) x (Fin.last n) := by
  suffices h : ∀ d : Nat, ∀ u : Fin (n + 1), n - u.1 = d →
      ChainReach (directedResetChain n) u (Fin.last n) from h (n - x.1) x rfl
  intro d
  induction d with
  | zero =>
    intro u hu
    have heq : u = Fin.last n := Fin.ext (by dsimp [Fin.last]; omega)
    subst heq
    exact ⟨0, ChainReachIn.refl _⟩
  | succ d ih =>
    intro u hu
    have hun : u.1 ≠ n := by omega
    let nxt : Fin (n + 1) := ⟨u.1 + 1, by omega⟩
    have hpos : 0 < (directedResetChain n).P u nxt := by
      dsimp only [directedResetChain]
      simp only [hun, ↓reduceIte, nxt]
      have hne0 : ¬ (u.1 + 1 = 0) := by omega
      simp [hne0]
    exact chainReach_trans (directedResetChain n)
      ⟨1, ChainReachIn.step hpos (ChainReachIn.refl nxt)⟩
      (ih nxt (by dsimp [nxt]; omega))

/-- Exact closed-form hitting time on `directedResetChain n`:
`H_dir(k, n) = 2^(n + 1) - 2^(k + 1)`. -/
theorem directedResetChain_hitTime_exact (n : Nat) (k : Fin (n + 1)) :
    chainHitTime (directedResetChain n) (directedResetChain_reach n) k =
      (2 : ℚ) ^ (n + 1) - (2 : ℚ) ^ (k.1 + 1) := by
  let h : Fin (n + 1) → ℚ := fun x => (2 : ℚ) ^ (n + 1) - (2 : ℚ) ^ (x.1 + 1)
  have heq : h = chainHitTime (directedResetChain n) (directedResetChain_reach n) := by
    refine chainHitTime_unique (directedResetChain n) (directedResetChain_reach n) h
      (by simp [h, Fin.last]) ?_
    intro u hu
    have hun : u.1 ≠ n := fun heq => hu (Fin.ext heq)
    have hsum :
        ∑ v : Fin (n + 1), (directedResetChain n).P u v * h v =
          (1 / 2 : ℚ) * h ⟨u.1 + 1, by omega⟩ + (1 / 2 : ℚ) * h ⟨0, by omega⟩ := by
      have hexp : ∀ v : Fin (n + 1), (directedResetChain n).P u v * h v =
          (if v = ⟨u.1 + 1, by omega⟩ then (1 / 2 : ℚ) * h v else 0) +
          (if v = ⟨0, by omega⟩ then (1 / 2 : ℚ) * h v else 0) := by
        intro v
        dsimp only [directedResetChain]
        simp only [hun, ↓reduceIte]
        have hiff1 : v.1 = u.1 + 1 ↔ v = ⟨u.1 + 1, by omega⟩ :=
          ⟨fun he => Fin.ext he, fun he => congrArg Fin.val he⟩
        have hiff0 : v.1 = 0 ↔ v = ⟨0, by omega⟩ :=
          ⟨fun he => Fin.ext he, fun he => congrArg Fin.val he⟩
        simp only [hiff1, hiff0]
        split_ifs <;> ring
      simp_rw [hexp]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp
    rw [hsum]
    dsimp only [h]
    have hpow : (2 : ℚ) ^ (u.1 + 1 + 1) = 2 * (2 : ℚ) ^ (u.1 + 1) := by rw [pow_succ]; ring
    rw [hpow]
    ring
  exact (congrFun heq k).symm

/-- Deterministic trajectory of `directedResetChain n` driven by a coin-flip sequence `List Bool`
(`true` steps forward `k ↦ k + 1`, `false` resets to `0`, `n` is absorbing). -/
def directedResetWalk (n : Nat) : Nat → List Bool → Nat
  | k, [] => k
  | k, b :: bs =>
      if k = n then n
      else directedResetWalk n (if b then k + 1 else 0) bs

/-- Reaching `n` from `0` in `directedResetWalk n` requires `n` consecutive `true` flips. -/
theorem directedResetWalk_hit_implies_run (n : Nat) :
    ∀ (w : List Bool) (k : Nat), k < n →
      directedResetWalk n k w = n →
      (∃ i, i + n ≤ w.length ∧ ∀ j < n, w[i + j]?.getD false = true) ∨
      (n - k ≤ w.length ∧ ∀ j < n - k, w[j]?.getD false = true)
  | [], k, hk, hhit => by
    simp only [directedResetWalk] at hhit
    omega
  | b :: bs, k, hk, hhit => by
    simp only [directedResetWalk, Nat.ne_of_lt hk, ↓reduceIte] at hhit
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hhit
      rcases directedResetWalk_hit_implies_run n bs 0 (by omega) hhit with
        ⟨i, hi, hall⟩ | ⟨hlen, hall⟩
      · left
        refine ⟨i + 1, by simp; omega, fun j hj => ?_⟩
        simpa [Nat.succ_add] using hall j hj
      · left
        refine ⟨1, by simp; omega, fun j hj => ?_⟩
        simpa [Nat.one_add] using hall j (by omega)
    | true =>
      simp only [↓reduceIte] at hhit
      by_cases hk1 : k + 1 = n
      · right
        refine ⟨by simp; omega, fun j hj => ?_⟩
        have hj0 : j = 0 := by omega
        subst hj0; rfl
      · rcases directedResetWalk_hit_implies_run n bs (k + 1) (by omega) hhit with
          ⟨i, hi, hall⟩ | ⟨hlen, hall⟩
        · left
          refine ⟨i + 1, by simp; omega, fun j hj => ?_⟩
          simpa [Nat.succ_add] using hall j hj
        · right
          refine ⟨by simp; omega, fun j hj => ?_⟩
          cases j with
          | zero => rfl
          | succ j' => simpa using hall j' (by omega)

/-- Number of length-`L` coin-flip strings causing `directedResetWalk n` from `0` to hit `n`. -/
def directedHitCount (n L : Nat) : Nat :=
  (Finset.univ.filter fun w : Fin L → Bool => directedResetWalk n 0 (List.ofFn w) = n).card

/-- Finite-horizon upper bound: `2^n * directedHitCount n L ≤ L * 2^L` for `1 ≤ n`. -/
theorem directedHitCount_le (n L : Nat) (hn : 1 ≤ n) :
    2 ^ n * directedHitCount n L ≤ L * 2 ^ L := by
  let runAt : Fin L → Finset (Fin L → Bool) := fun i =>
    Finset.univ.filter fun w : Fin L → Bool =>
      ∃ h : i.1 + n ≤ L, ∀ j : Fin n, w ⟨i.1 + j.1, by omega⟩ = true
  have hsub :
      (Finset.univ.filter fun w : Fin L → Bool => directedResetWalk n 0 (List.ofFn w) = n) ⊆
        (Finset.univ : Finset (Fin L)).biUnion runAt := by
    intro w hw
    have hhit := (Finset.mem_filter.mp hw).2
    have hrun := directedResetWalk_hit_implies_run n (List.ofFn w) 0 (by omega) hhit
    have hidx : ∃ i, ∃ h : i + n ≤ L, ∀ j : Fin n, w ⟨i + j.1, by omega⟩ = true := by
      rcases hrun with ⟨i, hi, hall⟩ | ⟨hlen, hall⟩
      · simp only [List.length_ofFn] at hi
        refine ⟨i, hi, fun j => ?_⟩
        have hj := hall j.1 j.isLt
        have hlt : i + j.1 < L := by omega
        simpa [List.getElem?_ofFn, hlt] using hj
      · simp only [List.length_ofFn, Nat.sub_zero] at hlen hall
        refine ⟨0, by omega, fun j => ?_⟩
        have hj := hall j.1 j.isLt
        have hlt : j.1 < L := by omega
        simpa [List.getElem?_ofFn, hlt] using hj
    rcases hidx with ⟨i, hi, hall⟩
    refine Finset.mem_biUnion.mpr ⟨⟨i, by omega⟩, Finset.mem_univ _, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hi, hall⟩
  have hcard_run : ∀ i : Fin L, 2 ^ n * (runAt i).card ≤ 2 ^ L := by
    intro i
    by_cases hi : i.1 + n ≤ L
    · -- Bijection between `(runAt i)` and functions on the `L - n` unfixed coordinates.
      let freeIdx : Finset (Fin L) := Finset.univ.filter fun t => ¬ (i.1 ≤ t.1 ∧ t.1 < i.1 + n)
      have hfree_card : freeIdx.card = L - n := by
        let fixedIdx : Finset (Fin L) := Finset.univ.filter fun t => i.1 ≤ t.1 ∧ t.1 < i.1 + n
        have hfixed_card : fixedIdx.card = n := by
          have hbij : fixedIdx.card = (Finset.range n).card := by
            refine Finset.card_bij (fun (t : Fin L) _ => t.1 - i.1) ?_ ?_ ?_
            · intro t ht
              have h := (Finset.mem_filter.mp ht).2
              exact Finset.mem_range.mpr (by omega)
            · intro t₁ ht₁ t₂ ht₂ heq
              have h1 := (Finset.mem_filter.mp ht₁).2
              have h2 := (Finset.mem_filter.mp ht₂).2
              exact Fin.ext (by omega)
            · intro j hj
              have hjn : j < n := Finset.mem_range.mp hj
              refine ⟨⟨i.1 + j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
              dsimp only; omega
          simpa using hbij
        have hcomp : freeIdx = Finset.univ \ fixedIdx := by
          ext t; simp [freeIdx, fixedIdx]
        have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ fixedIdx)
        rw [← hcomp, Finset.card_univ, Fintype.card_fin, hfixed_card] at hsum
        omega
      have hinj : Set.InjOn (fun (w : Fin L → Bool) (t : freeIdx) => w t.1) (runAt i : Set _) := by
        intro w₁ hw₁ w₂ hw₂ heq
        rcases (Finset.mem_filter.mp hw₁).2 with ⟨_, h1⟩
        rcases (Finset.mem_filter.mp hw₂).2 with ⟨_, h2⟩
        funext t
        by_cases ht : i.1 ≤ t.1 ∧ t.1 < i.1 + n
        · let j : Fin n := ⟨t.1 - i.1, by omega⟩
          have hteq : (⟨i.1 + j.1, by omega⟩ : Fin L) = t := Fin.ext (by dsimp [j]; omega)
          rw [← hteq, h1 j, h2 j]
        · exact congrFun heq ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
      have hle_free : (runAt i).card ≤ 2 ^ (L - n) := by
        calc
          (runAt i).card ≤ Fintype.card (freeIdx → Bool) :=
            Finset.card_le_card_of_injOn (fun w t => w t.1) (fun _ _ => Finset.mem_univ _) hinj
          _ = 2 ^ freeIdx.card := by simp [Fintype.card_fun, Fintype.card_bool]
          _ = 2 ^ (L - n) := by rw [hfree_card]
      calc
        2 ^ n * (runAt i).card ≤ 2 ^ n * 2 ^ (L - n) := Nat.mul_le_mul_left _ hle_free
        _ = 2 ^ (n + (L - n)) := (pow_add 2 n (L - n)).symm
        _ = 2 ^ L := by congr 1; omega
    · have hemp : (runAt i).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w _ h
        exact hi h.1
      rw [hemp]; simp
  calc
    2 ^ n * directedHitCount n L
        ≤ 2 ^ n * ((Finset.univ : Finset (Fin L)).biUnion runAt).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
    _ ≤ 2 ^ n * ∑ i : Fin L, (runAt i).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ i : Fin L, 2 ^ n * (runAt i).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _i : Fin L, 2 ^ L := Finset.sum_le_sum fun i _ => hcard_run i
    _ = L * 2 ^ L := by simp [Finset.sum_const, smul_eq_mul]

/-- **AKLLR (1979) Directed-Graph Exponential Sharpness Counterexample
(`akllr79_directed_lollipop_exp_hitting`):**
On the `(n + 1)`-vertex directed backward-reset graph (`1 ≤ n`), the simple random walk from `0`
to `n` has:
1. Exact expected hitting time `2^(n + 1) - 2 ≥ 2^n` (exponential in the number of vertices!), and
2. Finite-horizon hitting probability at most `L / 2^n` (strictly `< 1/2` whenever `L < 2^(n - 1)`),
proving undirectedness (edge reversibility) is strictly necessary for AKLLR's polynomial bound. -/
theorem akllr79_directed_lollipop_exp_hitting (n : Nat) (hn : 1 ≤ n) :
    chainHitTime (directedResetChain n) (directedResetChain_reach n) ⟨0, by omega⟩ =
      (2 : ℚ) ^ (n + 1) - 2 ∧
    (2 : ℚ) ^ n ≤
      chainHitTime (directedResetChain n) (directedResetChain_reach n) ⟨0, by omega⟩ ∧
    ∀ L : Nat,
      (directedHitCount n L : ℚ) / (2 : ℚ) ^ L ≤ (L : ℚ) / (2 : ℚ) ^ n ∧
      (L < 2 ^ (n - 1) → (directedHitCount n L : ℚ) / (2 : ℚ) ^ L < 1 / 2) := by
  have hexact := directedResetChain_hitTime_exact n ⟨0, by omega⟩
  simp only [Nat.zero_add, pow_one] at hexact
  have hge : (2 : ℚ) ^ n ≤ (2 : ℚ) ^ (n + 1) - 2 := by
    have h2 : (2 : ℚ) ≤ (2 : ℚ) ^ n := by
      have : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
      exact_mod_cast this
    have hpow : (2 : ℚ) ^ (n + 1) = 2 * (2 : ℚ) ^ n := by rw [pow_succ]; ring
    linarith
  refine ⟨hexact, by linarith, fun L => ?_⟩
  have hcnt := directedHitCount_le n L hn
  have hcnt_q : (2 : ℚ) ^ n * (directedHitCount n L : ℚ) ≤ (L : ℚ) * (2 : ℚ) ^ L := by
    exact_mod_cast hcnt
  have h2L : (0 : ℚ) < (2 : ℚ) ^ L := by positivity
  have h2n : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  have hdiv : (directedHitCount n L : ℚ) / (2 : ℚ) ^ L ≤ (L : ℚ) / (2 : ℚ) ^ n := by
    rw [div_le_div_iff₀ h2L h2n]
    linarith
  refine ⟨hdiv, fun hL => ?_⟩
  have h2nm1 : (L : ℚ) < (2 : ℚ) ^ (n - 1) := by exact_mod_cast hL
  have hpow_split : (2 : ℚ) ^ n = 2 * (2 : ℚ) ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have hlt : (L : ℚ) / (2 : ℚ) ^ n < 1 / 2 := by
    rw [div_lt_div_iff₀ h2n (by norm_num : (0 : ℚ) < 2), hpow_split]
    linarith
  linarith

end ConcreteWitnesses

end PNP.AKLLR79USTCONInRLAndUTSTheorem
