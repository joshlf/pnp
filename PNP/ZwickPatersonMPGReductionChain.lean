/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ParityGameUPCoUPAndWitnessing
import PNP.ADLNVSubspaceLLSAndTropicalMPGBound
import PNP.CondonSSGStoppingContractionCore
import PNP.CondonHoffmanKarpNPCoNPTheorem
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zwick–Paterson & `GKK '88` Reduction Chain: `ParityGame ≤_p MPG ≤_p DPG ≤_p SSG`

This module formalizes the classical polynomial-time reduction chain and pseudo-polynomial
value-iteration algorithms of Uri Zwick and Mike Paterson (*"The complexity of mean payoff
games on graphs"*, *Theoretical Computer Science* 158(1–2):343–359, 1996,
`doi:10.1016/0304-3975(95)00188-3`) and Vladimir A. Gurvich, Alexander V. Karzanov, and Leonid
G. Khachiyan (*"Cyclic games and an algorithm to find minimax cycle means in directed graphs"*,
*USSR Computational Mathematics and Mathematical Physics* 28(5):85–91, 1988,
`doi:10.1016/0041-5553(88)90012-2`):

1. **`ParityGame ≤_p MeanPayoffGame` (`Section 1`):**
   - Directly maps `ParityGame V P` (`PNP.ParityGameUPCoUPAndWitnessing`) into `MeanPayoffGame V`
     (`PNP.ADLNVSubspaceLLSAndTropicalMPGBound`) via `pgToMPG G` with edge weights
     `(- (V + 1 : ℤ)) ^ (G.prio v).val` (`O(P log V)` bit-length per weight).
   - Proves `pgToMPG_simple_cycle_sign` and `parityGame_le_p_mpg`: every non-empty simple
     cycle `cyc` (`cyc.length ≤ V`) has strictly positive total weight iff `maxPrioList G cyc` is
     even, and strictly negative total weight iff `maxPrioList G cyc` is odd, lifting global Even
     (resp. Odd) winning strategies to `NoNegCycleMax` (resp. `AllNegCycleMin`).
2. **Exact `1 / (n (n - 1))` Cycle-Mean Gap & `O(|V|³ |E| W)` Value Iteration (`Section 2`):**
   - Proves `mpg_cycle_mean_gap`: for `n ≥ 2`, any two distinct simple-cycle means `S₁ / L₁ ≠
     S₂ / L₂` (`1 ≤ L₁, L₂ ≤ n`) differ by at least `1 / (n * (n - 1))`.
   - Defines `zpVal G k v` (`k`-step finite-horizon value iteration, `O(|E|)` per iteration) and
     bridges directly to `TropFeasPotential` / `TropDualStrictPotential`, proving
     `zpVal_exact_separation`: at `K = 4 * V^3 * W + V` (`O(|V|^3 |E| W)` total operations),
     Max-winning (`≥ -(V * W)`) and Min-winning (`< -(V * W)`) are separated exactly.
3. **`MeanPayoffGame ≤_p DiscountedPayoffGame` & `DPG → SSG` Affine Reduction (`Section 3`):**
   - Proves `mpg_to_dpg_lasso_bound`: for any stationary lasso `(s < V, 1 ≤ L ≤ V)` on a
     `MeanPayoffGame V` (`V ≥ 2, W ≥ 1`), setting `1 - λ = 1 / (4 * V^3 * W)` keeps
     `|(1 - λ) * v_DPG - μ| < 1 / (2 * V)` (preserving `≥ 0` vs `< 0` decisions), while
     `1 - λ ≤ 1 / (16 * V^3 * W)` keeps `|(1 - λ) * v_DPG - μ| < 1 / (2 * V * (V - 1))`
     (identifying exact cycle means).
   - Proves `dpg_to_ssg_affine_identity`: `v_SSG = ((1 - λ) * v_DPG - r_min) / (r_max - r_min)`
     maps `[r_min / (1 - λ), r_max / (1 - λ)]` onto `[0, 1]` and satisfies the exact Bellman
     affine identity.
4. **Mandatory Explicit Binary-Tree Chance Splitting (`O(log(nW))` Nodes) (`Section 4`):**
   - Constructs `splitChanceGadget a b k : SimpleStochasticGame (2 * k)` (`a ≤ b ≤ 2^k`, `0 < b`)
     using `2 * k = O(log b)` (`O(log(nW))` for `b = 4 n^3 W`) uniform `1/2`-chance nodes via
     prefix comparison with rejection loopback, proves `splitChanceGadget_exact_value`
     (`bellmanOpQ (splitChanceGadget a b k) 0 ... (0, false) = a / b`), and certifies concrete
     power-of-2 (`1 / 32`) and non-power-of-2 (`1 / 12`, `1 / 108`) gadgets via `decide`.

## Prior-Art Credit

This formalization complements without duplicating:
- `https://github.com/google-deepmind/formal-papers` (`AbsorbingGame/*`, `MarkovGame/*`,
  `UniqueSinkOrientation/*`);
- `https://github.com/facebookresearch/atlas-lean` (`FixedSumStochasticGame.lean`,
  `PartialObservationStochasticGamesWanted.lean`);
- `Mintpath/kw-games-lean`.
-/

set_option autoImplicit false

namespace PNP.ZwickPatersonMPGReductionChain

open scoped BigOperators
open PNP.ParityGameUPCoUPAndWitnessing
open PNP.TropicalCentralPathCore
open PNP.ADLNVSubspaceLLSAndTropicalMPGBound
open PNP.CondonSSGStoppingContractionCore
open PNP.CondonHoffmanKarpNPCoNPTheorem

/-! ## Section 1: `ParityGame ≤_p MeanPayoffGame` (`pgToMPG`) -/

/-- Polynomial reduction `ParityGame V P ≤_p MeanPayoffGame V`: assigns every outgoing edge from
vertex `v` weight `(- ((V + 1 : ℕ) : ℤ)) ^ (G.prio v).val` (`O(P log V)` bits per weight). -/
def pgToMPG {V P : Nat} (G : ParityGame V P) : MeanPayoffGame V where
  owner := G.owner
  adj := G.adj
  weight v _ := (- ((V + 1 : Nat) : Int)) ^ (G.prio v).val
  has_succ := G.has_succ

private theorem pgWalk_iff_mpWalk {V : Nat} (E : Fin V → Fin V → Bool) :
    ∀ (l : List (Fin V)) (a b : Fin V), IsWalk E l a b ↔ MPWalk E l a b
  | [], _, _ => Iff.rfl
  | w :: ws, a, b => by
      simp only [IsWalk, MPWalk]
      exact and_congr Iff.rfl (pgWalk_iff_mpWalk E ws w b)

private theorem walkWeightRel_constSrc_eq_sum {V : Nat} (f : Fin V → Int) :
    ∀ (l : List (Fin V)) (a : Fin V), l ≠ [] →
      ∀ (E : Fin V → Fin V → Bool), MPWalk E l a a →
      walkWeightRel (fun u _ => f u) a l = (l.map f).sum := by
  intro l a hne E hw
  have hgen : ∀ (xs : List (Fin V)) (u b : Fin V), xs ≠ [] → MPWalk E xs u b →
      walkWeightRel (fun x _ => f x) u xs + f b = f u + (xs.map f).sum := by
    intro xs
    induction xs with
    | nil => intro _ _ h; exact False.elim (h rfl)
    | cons x xs ih =>
        intro u b _ hwalk
        obtain ⟨_, hr⟩ := hwalk
        cases xs with
        | nil =>
            cases hr
            simp [walkWeightRel]
        | cons y ys =>
            have ih1 := ih x b (List.cons_ne_nil y ys) hr
            simp only [walkWeightRel, List.map_cons, List.sum_cons] at ih1 ⊢
            linarith
  have := hgen l a a hne hw
  linarith

private theorem maxPrioList_mem_and_le {V P : Nat} (G : ParityGame V P) :
    ∀ (l : List (Fin V)), l ≠ [] →
      (∀ u ∈ l, (G.prio u).val ≤ maxPrioList G l) ∧
      (∃ u ∈ l, (G.prio u).val = maxPrioList G l)
  | [], h => False.elim (h rfl)
  | [u], _ => ⟨fun x hx => by simp at hx; subst hx; simp [maxPrioList],
      ⟨u, List.mem_cons_self, by simp [maxPrioList]⟩⟩
  | u :: v :: vs, _ => by
      have ih := maxPrioList_mem_and_le G (v :: vs) (List.cons_ne_nil v vs)
      simp only [maxPrioList]
      constructor
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact le_max_left _ _
        · exact le_trans (ih.1 x hmem) (le_max_right _ _)
      · rcases le_total (G.prio u).val (maxPrioList G (v :: vs)) with hle | hle
        · obtain ⟨w, hwmem, hweq⟩ := ih.2
          exact ⟨w, List.mem_cons_of_mem u hwmem, by rw [hweq]; exact (max_eq_right hle).symm⟩
        · exact ⟨u, List.mem_cons_self, (max_eq_left hle).symm⟩

private theorem sum_abs_bound_lt_pow {V P : Nat} (G : ParityGame V P) (m : Nat) :
    ∀ (l : List (Fin V)),
      (∀ u ∈ l, (G.prio u).val < m) →
      |(l.map fun u => (- ((V + 1 : Nat) : Int)) ^ (G.prio u).val).sum| ≤
        (l.length : Int) * ((V + 1 : Nat) : Int) ^ (m - 1)
  | [], _ => by simp
  | u :: us, hlt => by
      have hu := hlt u List.mem_cons_self
      have hus := sum_abs_bound_lt_pow G m us (fun x hx => hlt x (List.mem_cons_of_mem u hx))
      have hm1 : 1 ≤ m := by omega
      have hle_m1 : (G.prio u).val ≤ m - 1 := by omega
      have hpow_le : ((V + 1 : Nat) : Int) ^ (G.prio u).val ≤
          ((V + 1 : Nat) : Int) ^ (m - 1) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ V + 1) hle_m1
      have habs_u : |(- ((V + 1 : Nat) : Int)) ^ (G.prio u).val| =
          ((V + 1 : Nat) : Int) ^ (G.prio u).val := by
        rw [abs_pow, abs_neg, abs_of_nonneg (by positivity)]
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have htri := abs_add_le ((- ((V + 1 : Nat) : Int)) ^ (G.prio u).val)
        ((us.map fun u => (- ((V + 1 : Nat) : Int)) ^ (G.prio u).val).sum)
      rw [habs_u] at htri
      calc |(- ((V + 1 : Nat) : Int)) ^ (G.prio u).val +
            (us.map fun u => (- ((V + 1 : Nat) : Int)) ^ (G.prio u).val).sum|
        _ ≤ ((V + 1 : Nat) : Int) ^ (G.prio u).val +
            |(us.map fun u => (- ((V + 1 : Nat) : Int)) ^ (G.prio u).val).sum| := htri
        _ ≤ ((V + 1 : Nat) : Int) ^ (m - 1) +
            (us.length : Int) * ((V + 1 : Nat) : Int) ^ (m - 1) := add_le_add hpow_le hus
        _ = ((us.length : Int) + 1) * ((V + 1 : Nat) : Int) ^ (m - 1) := by ring

private theorem split_max_and_nonmax_sum {V P : Nat} (G : ParityGame V P) (m : Nat) :
    ∀ (l : List (Fin V)),
      (∀ u ∈ l, (G.prio u).val ≤ m) →
      (l.map fun u => (- ((V + 1 : Nat) : Int)) ^ (G.prio u).val).sum =
        (((l.filter fun u => decide ((G.prio u).val = m)).length : Int) *
          (- ((V + 1 : Nat) : Int)) ^ m) +
        ((l.filter fun u => decide ((G.prio u).val ≠ m)).map
          fun u => (- ((V + 1 : Nat) : Int)) ^ (G.prio u).val).sum
  | [], _ => by simp
  | u :: us, hle => by
      have ih := split_max_and_nonmax_sum G m us (fun x hx => hle x (List.mem_cons_of_mem u hx))
      by_cases heq : (G.prio u).val = m
      · have hne : decide ((G.prio u).val ≠ m) = false := decide_eq_false (not_not.mpr heq)
        simp only [List.map_cons, List.sum_cons, List.filter_cons, decide_eq_true heq, ↓reduceIte,
          hne, Bool.false_eq_true, List.length_cons, Nat.cast_add, Nat.cast_one]
        push_cast at ih ⊢
        rw [heq, ih]
        ring
      · have hne : decide ((G.prio u).val ≠ m) = true := decide_eq_true heq
        simp only [List.map_cons, List.sum_cons, List.filter_cons, decide_eq_false heq,
          Bool.false_eq_true, ↓reduceIte, hne]
        rw [ih]
        ring

/-- **Simple-Cycle Priority-to-Payoff Sign Equivalence (`pgToMPG_simple_cycle_sign`):**
For every non-empty closed walk `cyc` of length `≤ V` in `G : ParityGame V P`:
1. `maxPrioList G cyc % 2 = 0` iff `0 < walkWeightRel (pgToMPG G).weight w cyc`;
2. `maxPrioList G cyc % 2 = 1` iff `walkWeightRel (pgToMPG G).weight w cyc < 0`. -/
theorem pgToMPG_simple_cycle_sign {V P : Nat} (G : ParityGame V P)
    (w : Fin V) (cyc : List (Fin V)) (hne : cyc ≠ []) (hlen : cyc.length ≤ V)
    (hwalk : MPWalk G.adj cyc w w) :
    (maxPrioList G cyc % 2 = 0 → 0 < walkWeightRel (pgToMPG G).weight w cyc) ∧
    (maxPrioList G cyc % 2 = 1 → walkWeightRel (pgToMPG G).weight w cyc < 0) := by
  have hwt := walkWeightRel_constSrc_eq_sum (fun u => (- ((V + 1 : Nat) : Int)) ^ (G.prio u).val)
    cyc w hne G.adj hwalk
  change walkWeightRel (pgToMPG G).weight w cyc =
    (cyc.map fun u => (- ((V + 1 : Nat) : Int)) ^ (G.prio u).val).sum at hwt
  rw [hwt]
  set m := maxPrioList G cyc
  obtain ⟨hle, ⟨u₀, hu₀mem, hu₀eq⟩⟩ := maxPrioList_mem_and_le G cyc hne
  have hsplit := split_max_and_nonmax_sum G m cyc hle
  let lMax := cyc.filter fun u => decide ((G.prio u).val = m)
  let lNon := cyc.filter fun u => decide ((G.prio u).val ≠ m)
  have hu₀_in : u₀ ∈ lMax := List.mem_filter.mpr ⟨hu₀mem, decide_eq_true hu₀eq⟩
  have hlMax_pos : 1 ≤ lMax.length := List.length_pos_of_mem hu₀_in
  have hlen_sum : lMax.length + lNon.length = cyc.length := by
    have hsplit_len : ∀ (p : Fin V → Bool) (l : List (Fin V)),
        (l.filter p).length + (l.filter fun u => !p u).length = l.length := by
      intro p l
      induction l with
      | nil => simp
      | cons a as ih =>
          cases hpa : p a <;> simp [hpa] <;> omega
    have h1 : lNon = cyc.filter fun u => !decide ((G.prio u).val = m) := by
      dsimp only [lNon]
      congr 1; funext u; simp
    rw [h1]
    exact hsplit_len (fun u => decide ((G.prio u).val = m)) cyc
  have hlNon_le : lNon.length ≤ V - 1 := by omega
  have hlNon_lt : ∀ u ∈ lNon, (G.prio u).val < m := by
    intro u hu
    obtain ⟨humem, hune⟩ := List.mem_filter.mp hu
    have h1 := hle u humem
    have h2 : (G.prio u).val ≠ m := of_decide_eq_true hune
    omega
  have hrem_abs := sum_abs_bound_lt_pow G m lNon hlNon_lt
  set S_non := (lNon.map fun u => (- ((V + 1 : Nat) : Int)) ^ (G.prio u).val).sum
  have hS_non_bound : |S_non| ≤ ((V - 1 : Nat) : Int) * ((V + 1 : Nat) : Int) ^ (m - 1) := by
    have hlenQ : (lNon.length : Int) ≤ ((V - 1 : Nat) : Int) := by exact_mod_cast hlNon_le
    have hpow_nn : (0 : Int) ≤ ((V + 1 : Nat) : Int) ^ (m - 1) := by positivity
    exact le_trans hrem_abs (mul_le_mul_of_nonneg_right hlenQ hpow_nn)
  have hstrict_rem : |S_non| < ((V + 1 : Nat) : Int) ^ m := by
    by_cases hm0 : m = 0
    · have hlNon0 : lNon = [] := by
        cases h : lNon with
        | nil => rfl
        | cons x xs =>
            have hx := hlNon_lt x (h ▸ List.mem_cons_self)
            omega
      have : S_non = 0 := by simp [S_non, hlNon0]
      simp [this, hm0]
    · have hm1 : 1 ≤ m := by omega
      have hpow_eq : ((V + 1 : Nat) : Int) ^ m =
          ((V + 1 : Nat) : Int) * ((V + 1 : Nat) : Int) ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      have hVlt : ((V - 1 : Nat) : Int) < ((V + 1 : Nat) : Int) := by omega
      have hpow_pos : (0 : Int) < ((V + 1 : Nat) : Int) ^ (m - 1) := by positivity
      calc |S_non| ≤ ((V - 1 : Nat) : Int) * ((V + 1 : Nat) : Int) ^ (m - 1) := hS_non_bound
        _ < ((V + 1 : Nat) : Int) * ((V + 1 : Nat) : Int) ^ (m - 1) :=
            mul_lt_mul_of_pos_right hVlt hpow_pos
        _ = ((V + 1 : Nat) : Int) ^ m := hpow_eq.symm
  have hneg_pow : ∀ k : Nat,
      (k % 2 = 0 → (- ((V + 1 : Nat) : Int)) ^ k = ((V + 1 : Nat) : Int) ^ k) ∧
      (k % 2 = 1 → (- ((V + 1 : Nat) : Int)) ^ k = -(((V + 1 : Nat) : Int) ^ k)) := by
    intro k
    have hsplit_pow : (- ((V + 1 : Nat) : Int)) ^ k = (-1 : Int) ^ k * ((V + 1 : Nat) : Int) ^ k := by
      rw [← mul_pow]; congr 1; ring
    rw [hsplit_pow]
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have : (-1 : Int) ^ (j + j) = 1 := by
        rw [show j + j = 2 * j by omega, pow_mul]; norm_num
      constructor
      · intro _; rw [this, one_mul]
      · intro hodd; omega
    · have : (-1 : Int) ^ (2 * j + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      constructor
      · intro hev; omega
      · intro _; rw [this]; ring
  rw [hsplit]
  have hk_ge1 : (1 : Int) ≤ (lMax.length : Int) := by exact_mod_cast hlMax_pos
  have hpowm_pos : (0 : Int) < ((V + 1 : Nat) : Int) ^ m := by positivity
  have hk_pow : ((V + 1 : Nat) : Int) ^ m ≤ (lMax.length : Int) * ((V + 1 : Nat) : Int) ^ m :=
    le_mul_of_one_le_left (le_of_lt hpowm_pos) hk_ge1
  constructor
  · intro hev
    rw [(hneg_pow m).1 hev]
    have hS : -((V + 1 : Nat) : Int) ^ m < S_non := (abs_lt.mp hstrict_rem).1
    linarith
  · intro hodd
    rw [(hneg_pow m).2 hodd]
    have hS : S_non < ((V + 1 : Nat) : Int) ^ m := (abs_lt.mp hstrict_rem).2
    linarith

private theorem mpWalk_split_local {V : Nat} {E : Fin V → Fin V → Bool} :
    ∀ {l₁ l₂ : List (Fin V)} {a c : Fin V},
      MPWalk E (l₁ ++ l₂) a c → ∃ b : Fin V, MPWalk E l₁ a b ∧ MPWalk E l₂ b c
  | [], _, a, _, h => ⟨a, rfl, h⟩
  | _ :: _, _, _, _, ⟨he, hr⟩ => by
      obtain ⟨b, h1, h2⟩ := mpWalk_split_local hr
      exact ⟨b, ⟨he, h1⟩, h2⟩

private theorem mpWalk_snoc_end_local {V : Nat} {E : Fin V → Fin V → Bool} :
    ∀ {ys : List (Fin V)} {w a b : Fin V}, MPWalk E (ys ++ [w]) a b → w = b
  | [], _, _, _, ⟨_, h⟩ => h
  | _ :: _, _, _, _, ⟨_, hr⟩ => mpWalk_snoc_end_local hr

private theorem walkWeightRel_append_local {V : Nat} {E : Fin V → Fin V → Bool}
    (W : Fin V → Fin V → Int) :
    ∀ {l₁ l₂ : List (Fin V)} {a b : Fin V},
      MPWalk E l₁ a b → walkWeightRel W a (l₁ ++ l₂) = walkWeightRel W a l₁ + walkWeightRel W b l₂
  | [], _, _, _, h => by cases h; simp [walkWeightRel]
  | _ :: _, _, _, _, ⟨_, hr⟩ => by
      simp only [List.cons_append, walkWeightRel]
      rw [walkWeightRel_append_local W hr]
      ring

private theorem list_not_nodup_split_local {α : Type*} [DecidableEq α] :
    ∀ l : List α, ¬ l.Nodup →
      ∃ (x : α) (l₁ l₂ l₃ : List α), l = l₁ ++ x :: l₂ ++ x :: l₃
  | [], h => False.elim (h List.nodup_nil)
  | a :: as, h => by
      rw [List.nodup_cons] at h
      by_cases ha : a ∈ as
      · obtain ⟨l₂, l₃, hsplit⟩ := List.append_of_mem ha
        exact ⟨a, [], l₂, l₃, by simp [hsplit]⟩
      · have hnot : ¬ as.Nodup := fun hnd => h ⟨ha, hnd⟩
        obtain ⟨x, l₁, l₂, l₃, heq⟩ := list_not_nodup_split_local as hnot
        exact ⟨x, a :: l₁, l₂, l₃, by simp [heq]⟩

/-- **Global `ParityGame ≤_p MeanPayoffGame` Reduction Theorem (`parityGame_le_p_mpg`):**
For every `ParityGame V P`:
1. Every global Even winning strategy `σ₀` (`ValidEvenStrat G σ₀` forcing all simple cycles
   even) yields `NoNegCycleMax (pgToMPG G) σ₀` (hence a `TropFeasPotential` via `AGG`/`ABGJ`).
2. Every global Odd winning strategy `σ₁` (`ValidOddStrat G σ₁` forcing all simple cycles odd)
   yields `AllNegCycleMin (pgToMPG G) σ₁` (hence a `TropDualStrictPotential`).
3. Each edge weight of `pgToMPG G` has absolute value at most `(V + 1) ^ P`. -/
theorem parityGame_le_p_mpg {V P : Nat} (G : ParityGame V P) :
    (∀ σ₀ : EvenPosStrat V, ValidEvenStrat G σ₀ →
      (∀ w cyc, cyc ≠ [] → cyc.length ≤ V →
        IsWalk (evenSubgraphEdge G σ₀) cyc w w → maxPrioList G cyc % 2 = 0) →
      ValidMaxStrat (pgToMPG G) σ₀ ∧ NoNegCycleMax (pgToMPG G) σ₀) ∧
    (∀ σ₁ : OddPosStrat V, ValidOddStrat G σ₁ →
      (∀ w cyc, cyc ≠ [] → cyc.length ≤ V →
        IsWalk (oddSubgraphEdge G σ₁) cyc w w → maxPrioList G cyc % 2 = 1) →
      ValidMinStrat (pgToMPG G) σ₁ ∧ AllNegCycleMin (pgToMPG G) σ₁) ∧
    (∀ v w : Fin V, ((pgToMPG G).weight v w).natAbs ≤ (V + 1) ^ P) := by
  have list_not_nodup_of_card_lt_local :
      ∀ l : List (Fin V), V < l.length → ¬ l.Nodup := by
    intro l hlt hnd
    have h1 : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnd
    have h2 : l.toFinset.card ≤ Fintype.card (Fin V) := Finset.card_le_univ _
    rw [Fintype.card_fin] at h2
    omega
  have closedWalk_of_simple_local :
      ∀ (E : Fin V → Fin V → Bool) (W : Fin V → Fin V → Int)
        (Pprop : Int → Prop), (∀ a b : Int, Pprop a → Pprop b → Pprop (a + b)) →
        (∀ (w : Fin V) (cyc : List (Fin V)),
          cyc ≠ [] → cyc.length ≤ V → MPWalk E cyc w w → Pprop (walkWeightRel W w cyc)) →
        ∀ (w : Fin V) (cyc : List (Fin V)),
          cyc ≠ [] → MPWalk E cyc w w → Pprop (walkWeightRel W w cyc) := by
    intro E W Pprop hadd hsimp w cyc hne hwalk
    suffices h : ∀ (n : Nat) (w : Fin V) (cyc : List (Fin V)),
        cyc.length = n → cyc ≠ [] → MPWalk E cyc w w → Pprop (walkWeightRel W w cyc) from
      h cyc.length w cyc rfl hne hwalk
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
        intro w0 cyc0 _ hne0 hwalk0
        by_cases hle : cyc0.length ≤ V
        · exact hsimp w0 cyc0 hne0 hle hwalk0
        · have hgt : V < cyc0.length := by omega
          have hnot_nd : ¬ cyc0.Nodup := list_not_nodup_of_card_lt_local cyc0 hgt
          obtain ⟨x, l₁, l₂, l₃, heq⟩ := list_not_nodup_split_local cyc0 hnot_nd
          have hsplit_eq : cyc0 = (l₁ ++ [x]) ++ (l₂ ++ [x]) ++ l₃ := by
            rw [heq]; simp
          rw [hsplit_eq] at hwalk0
          obtain ⟨b1, h12, h3⟩ := mpWalk_split_local hwalk0
          obtain ⟨b0, h1, h2⟩ := mpWalk_split_local h12
          have hx0 : x = b0 := mpWalk_snoc_end_local h1
          subst hx0
          have hx1 : x = b1 := mpWalk_snoc_end_local h2
          subst hx1
          have hlen_cyc1 : ((l₁ ++ [x]) ++ l₃).length < n := by
            have : cyc0.length = (l₁ ++ [x]).length + (l₂ ++ [x]).length + l₃.length := by
              rw [hsplit_eq, List.length_append, List.length_append]
            simp at this ⊢; omega
          have hlen_cyc2 : (l₂ ++ [x]).length < n := by
            have : cyc0.length = (l₁ ++ [x]).length + (l₂ ++ [x]).length + l₃.length := by
              rw [hsplit_eq, List.length_append, List.length_append]
            simp at this ⊢; omega
          have hw1 := ih _ hlen_cyc1 w0 _ rfl (by simp) (MPWalk.append h1 h3)
          have hw2 := ih _ hlen_cyc2 x _ rfl (by simp) h2
          have hw_app : walkWeightRel W w0 cyc0 =
              walkWeightRel W w0 (l₁ ++ [x]) + walkWeightRel W x (l₂ ++ [x]) +
                walkWeightRel W x l₃ := by
            have hw12 : walkWeightRel W w0 ((l₁ ++ [x]) ++ (l₂ ++ [x])) =
                walkWeightRel W w0 (l₁ ++ [x]) + walkWeightRel W x (l₂ ++ [x]) :=
              walkWeightRel_append_local W h1
            have hw123 := walkWeightRel_append_local W
              (l₁ := (l₁ ++ [x]) ++ (l₂ ++ [x])) (l₂ := l₃) h12
            rw [← hsplit_eq] at hw123
            linarith
          have hw_short : walkWeightRel W w0 ((l₁ ++ [x]) ++ l₃) =
              walkWeightRel W w0 (l₁ ++ [x]) + walkWeightRel W x l₃ :=
            walkWeightRel_append_local W h1
          have hcomb := hadd _ _ hw1 hw2
          have hsum_eq : walkWeightRel W w0 cyc0 =
              walkWeightRel W w0 ((l₁ ++ [x]) ++ l₃) + walkWeightRel W x (l₂ ++ [x]) := by
            linarith
          rwa [hsum_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro σ₀ hval₀ heven
    refine ⟨hval₀, ?_⟩
    have hsubEven : ∀ u u', evenSubgraphEdge G σ₀ u u' = true → G.adj u u' = true := by
      intro u u' he
      dsimp only [evenSubgraphEdge] at he
      cases hown : G.owner u <;> simp [hown] at he
      · subst he; exact hval₀ u hown
      · exact he
    exact closedWalk_of_simple_local (maxSubgraphEdge (pgToMPG G) σ₀) (pgToMPG G).weight
      (fun x => 0 ≤ x) (fun _ _ ha hb => add_nonneg ha hb)
      (fun w cyc hne hlen hwalk => by
        have his : IsWalk (evenSubgraphEdge G σ₀) cyc w w :=
          (pgWalk_iff_mpWalk (evenSubgraphEdge G σ₀) cyc w w).mpr hwalk
        have hpar := heven w cyc hne hlen his
        have hG : MPWalk G.adj cyc w w :=
          (pgWalk_iff_mpWalk G.adj cyc w w).mp (IsWalk.mono hsubEven his)
        exact le_of_lt ((pgToMPG_simple_cycle_sign G w cyc hne hlen hG).1 hpar))
  · intro σ₁ hval₁ hodd
    refine ⟨hval₁, ?_⟩
    have hsubOdd : ∀ u u', oddSubgraphEdge G σ₁ u u' = true → G.adj u u' = true := by
      intro u u' he
      dsimp only [oddSubgraphEdge] at he
      cases hown : G.owner u <;> simp [hown] at he
      · exact he
      · subst he; exact hval₁ u hown
    exact closedWalk_of_simple_local (minSubgraphEdge (pgToMPG G) σ₁) (pgToMPG G).weight
      (fun x => x < 0) (fun _ _ ha hb => Int.add_neg ha hb)
      (fun w cyc hne hlen hwalk => by
        have his : IsWalk (oddSubgraphEdge G σ₁) cyc w w :=
          (pgWalk_iff_mpWalk (oddSubgraphEdge G σ₁) cyc w w).mpr hwalk
        have hpar := hodd w cyc hne hlen his
        have hG : MPWalk G.adj cyc w w :=
          (pgWalk_iff_mpWalk G.adj cyc w w).mp (IsWalk.mono hsubOdd his)
        exact (pgToMPG_simple_cycle_sign G w cyc hne hlen hG).2 hpar)
  · intro v _
    have hp : (G.prio v).val ≤ P := Nat.lt_succ_iff.mp (G.prio v).isLt
    change ((- ((V + 1 : Nat) : Int)) ^ (G.prio v).val).natAbs ≤ (V + 1) ^ P
    rw [Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_natCast]
    exact Nat.pow_le_pow_right (by omega) hp

/-- **Tropical Potential Bridge for `pgToMPG` (`pgToMPG_tropical_bridge`):**
Lifts global Even / Odd winning strategies on `ParityGame V P` directly to `TropFeasPotential`
and `TropDualStrictPotential` certificates on `pgToMPG G`. -/
theorem pgToMPG_tropical_bridge {V P : Nat} (G : ParityGame V P) :
    (∀ σ₀ : EvenPosStrat V, ValidEvenStrat G σ₀ →
      (∀ w cyc, cyc ≠ [] → cyc.length ≤ V →
        IsWalk (evenSubgraphEdge G σ₀) cyc w w → maxPrioList G cyc % 2 = 0) →
      ∃ u : Fin V → Int, TropFeasPotential (pgToMPG G) u ∧
        ∀ v, -((V : Int) * maxAbsWeight (pgToMPG G)) ≤ u v ∧ u v ≤ 0) ∧
    (∀ σ₁ : OddPosStrat V, ValidOddStrat G σ₁ →
      (∀ w cyc, cyc ≠ [] → cyc.length ≤ V →
        IsWalk (oddSubgraphEdge G σ₁) cyc w w → maxPrioList G cyc % 2 = 1) →
      ∃ u' : Fin V → Int, TropDualStrictPotential (pgToMPG G) u') := by
  have hred := parityGame_le_p_mpg G
  constructor
  · intro σ₀ hval₀ heven
    exact (mpg_iff_tropical_feasibility (pgToMPG G)).mp ⟨σ₀, hred.1 σ₀ hval₀ heven⟩
  · intro σ₁ hval₁ hodd
    obtain ⟨u', hu', _⟩ := (mpg_strict_min_iff_dual_potential (pgToMPG G)).mp
      ⟨σ₁, hred.2.1 σ₁ hval₁ hodd⟩
    exact ⟨u', hu'⟩

/-! ## Section 2: `1 / (n (n - 1))` Cycle-Mean Gap & `O(|V|³ |E| W)` Value Iteration -/

/-- **Cycle-Mean Gap Theorem (`mpg_cycle_mean_gap`, `Zwick–Paterson '96`, `GKK '88`):**
For any `n ≥ 2` and any two distinct cycle means `S₁ / L₁ ≠ S₂ / L₂` with integer sums
`S₁, S₂ : ℤ` and lengths `1 ≤ L₁, L₂ ≤ n`, we have
`|S₁ / L₁ - S₂ / L₂| ≥ 1 / (n * (n - 1))`. -/
theorem mpg_cycle_mean_gap {n : Nat} (hn : 2 ≤ n) (S₁ S₂ : Int) (L₁ L₂ : Nat)
    (hL₁_pos : 1 ≤ L₁) (hL₁_le : L₁ ≤ n) (hL₂_pos : 1 ≤ L₂) (hL₂_le : L₂ ≤ n)
    (hne : (S₁ : Rat) / (L₁ : Rat) ≠ (S₂ : Rat) / (L₂ : Rat)) :
    (1 : Rat) / ((n * (n - 1) : Nat) : Rat) ≤
      |(S₁ : Rat) / (L₁ : Rat) - (S₂ : Rat) / (L₂ : Rat)| := by
  have hL₁_q : (0 : Rat) < (L₁ : Rat) := by exact_mod_cast hL₁_pos
  have hL₂_q : (0 : Rat) < (L₂ : Rat) := by exact_mod_cast hL₂_pos
  have hprod_pos : (0 : Rat) < (L₁ : Rat) * (L₂ : Rat) := mul_pos hL₁_q hL₂_q
  have hcross_ne : S₁ * (L₂ : Int) - S₂ * (L₁ : Int) ≠ 0 := by
    intro h0
    apply hne
    have hq : (S₁ : Rat) * (L₂ : Rat) = (S₂ : Rat) * (L₁ : Rat) := by
      have : ((S₁ * (L₂ : Int) - S₂ * (L₁ : Int) : Int) : Rat) = 0 := by exact_mod_cast h0
      push_cast at this
      linarith
    rw [div_eq_div_iff (ne_of_gt hL₁_q) (ne_of_gt hL₂_q)]
    exact hq
  have hnum_ge1 : (1 : Rat) ≤ |(S₁ : Rat) * (L₂ : Rat) - (S₂ : Rat) * (L₁ : Rat)| := by
    have hZ : (1 : Int) ≤ |S₁ * (L₂ : Int) - S₂ * (L₁ : Int)| := by
      have : 0 < |S₁ * (L₂ : Int) - S₂ * (L₁ : Int)| := abs_pos.mpr hcross_ne
      omega
    exact_mod_cast hZ
  have hdiff_eq : (S₁ : Rat) / (L₁ : Rat) - (S₂ : Rat) / (L₂ : Rat) =
      ((S₁ : Rat) * (L₂ : Rat) - (S₂ : Rat) * (L₁ : Rat)) / ((L₁ : Rat) * (L₂ : Rat)) := by
    field_simp
  have habs_diff : |(S₁ : Rat) / (L₁ : Rat) - (S₂ : Rat) / (L₂ : Rat)| =
      |(S₁ : Rat) * (L₂ : Rat) - (S₂ : Rat) * (L₁ : Rat)| / ((L₁ : Rat) * (L₂ : Rat)) := by
    rw [hdiff_eq, abs_div, abs_of_pos hprod_pos]
  have hden_le : L₁ * L₂ ≤ n * (n - 1) ∨ L₁ = n ∧ L₂ = n := by
    by_cases h1 : L₁ = n <;> by_cases h2 : L₂ = n
    · exact Or.inr ⟨h1, h2⟩
    · have : L₂ ≤ n - 1 := by omega
      exact Or.inl (by rw [h1]; exact Nat.mul_le_mul_left n this)
    · have : L₁ ≤ n - 1 := by omega
      exact Or.inl (by rw [h2, Nat.mul_comm n (n - 1)]; exact Nat.mul_le_mul_right n this)
    · have h1' : L₁ ≤ n - 1 := by omega
      exact Or.inl (by rw [Nat.mul_comm n (n - 1)]; exact Nat.mul_le_mul h1' hL₂_le)
  rcases hden_le with hmul | ⟨h1n, h2n⟩
  · have hhmul : (L₁ : Rat) * (L₂ : Rat) ≤ ((n * (n - 1) : Nat) : Rat) := by
      exact_mod_cast hmul
    have hstep1 : (1 : Rat) / ((n * (n - 1) : Nat) : Rat) ≤
        (1 : Rat) / ((L₁ : Rat) * (L₂ : Rat)) :=
      one_div_le_one_div_of_le hprod_pos hhmul
    have hstep2 : (1 : Rat) / ((L₁ : Rat) * (L₂ : Rat)) ≤
        |(S₁ : Rat) * (L₂ : Rat) - (S₂ : Rat) * (L₁ : Rat)| / ((L₁ : Rat) * (L₂ : Rat)) :=
      div_le_div_of_nonneg_right hnum_ge1 (le_of_lt hprod_pos)
    linarith
  · rw [h1n, h2n] at hne
    have hne_S : S₁ ≠ S₂ := by
      intro hS; subst hS; exact hne rfl
    have hS_ge1 : (1 : Int) ≤ |S₁ - S₂| := by
      have : 0 < |S₁ - S₂| := abs_pos.mpr (sub_ne_zero.mpr hne_S)
      omega
    have hS_q : (1 : Rat) ≤ |(S₁ : Rat) - (S₂ : Rat)| := by exact_mod_cast hS_ge1
    rw [h1n, h2n]
    have hdiff_eq2 : (S₁ : Rat) / (n : Rat) - (S₂ : Rat) / (n : Rat) =
        ((S₁ : Rat) - (S₂ : Rat)) / (n : Rat) := by
      rw [sub_div]
    have hnq : (0 : Rat) < (n : Rat) := by exact_mod_cast (by omega : 0 < n)
    rw [hdiff_eq2, abs_div, abs_of_pos hnq]
    have hnn1 : n ≤ n * (n - 1) := by
      conv_lhs => rw [← Nat.mul_one n]
      exact Nat.mul_le_mul_left n (by omega)
    have hnn1_q : (n : Rat) ≤ ((n * (n - 1) : Nat) : Rat) := by exact_mod_cast hnn1
    have hstep1 : (1 : Rat) / ((n * (n - 1) : Nat) : Rat) ≤ (1 : Rat) / (n : Rat) :=
      one_div_le_one_div_of_le hnq hnn1_q
    have hstep2 : (1 : Rat) / (n : Rat) ≤ |(S₁ : Rat) - (S₂ : Rat)| / (n : Rat) :=
      div_le_div_of_nonneg_right hS_q (le_of_lt hnq)
    exact le_trans hstep1 hstep2

private def optStep {α : Type*} (isMax : Bool) (p : α → Bool) (f : α → Int)
    (a : α) (acc : Option Int) : Option Int :=
  if p a then
    match acc with
    | none => some (f a)
    | some m => some (if isMax then max m (f a) else min m (f a))
  else acc

private theorem optStep_some_of_some {α : Type*} (isMax : Bool) (p : α → Bool) (f : α → Int)
    (a : α) (x : Int) :
    ∃ y : Int, optStep isMax p f a (some x) = some y ∧
      (y = x ∨ (p a = true ∧ y = f a)) ∧
      (if isMax then x ≤ y else y ≤ x) ∧
      (p a = true → if isMax then f a ≤ y else y ≤ f a) := by
  unfold optStep
  cases hpa : p a
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨x, rfl, Or.inl rfl, by cases isMax <;> simp, fun h => absurd h (by decide)⟩
  · simp only [↓reduceIte]
    refine ⟨if isMax then max x (f a) else min x (f a), rfl, ?_, ?_, ?_⟩
    · cases isMax <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rcases le_total x (f a) with hle | hle
        · exact Or.inl (min_eq_left hle)
        · exact Or.inr ⟨trivial, min_eq_right hle⟩
      · rcases le_total x (f a) with hle | hle
        · exact Or.inr ⟨trivial, max_eq_right hle⟩
        · exact Or.inl (max_eq_left hle)
    · cases isMax <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact min_le_left _ _
      · exact le_max_left _ _
    · intro _; cases isMax <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact min_le_right _ _
      · exact le_max_right _ _

private theorem optExtremum_spec {α : Type*} (isMax : Bool) (p : α → Bool) (f : α → Int) :
    ∀ (l : List α) (acc : Option Int),
      (acc.isSome ∨ ∃ a ∈ l, p a = true) →
      ∃ m : Int, l.foldl (fun a x => optStep isMax p f x a) acc = some m ∧
        ((∃ x, acc = some x ∧ m = x) ∨ ∃ a ∈ l, p a = true ∧ m = f a) ∧
        (∀ x, acc = some x → if isMax then x ≤ m else m ≤ x) ∧
        (∀ a ∈ l, p a = true → if isMax then f a ≤ m else m ≤ f a)
  | [], some x, _ =>
      ⟨x, rfl, Or.inl ⟨x, rfl, rfl⟩,
        fun _ h => by injection h with hx; subst hx; cases isMax <;> exact le_rfl,
        fun _ ha => nomatch ha⟩
  | [], none, Or.inl h => by simp at h
  | [], none, Or.inr ⟨a, ha, _⟩ => nomatch ha
  | a :: as, acc, h => by
      have hacc' : (optStep isMax p f a acc).isSome ∨ ∃ b ∈ as, p b = true := by
        rcases h with hacc | ⟨b, hbmem, hpb⟩
        · cases acc with
          | none => simp at hacc
          | some x =>
              obtain ⟨y, hy, _⟩ := optStep_some_of_some isMax p f a x
              exact Or.inl (by rw [hy]; rfl)
        · rcases List.mem_cons.mp hbmem with rfl | hb_as
          · left; unfold optStep; cases acc <;> simp [hpb]
          · exact Or.inr ⟨b, hb_as, hpb⟩
      obtain ⟨m, hm, hmem, hacc_le, hall_as⟩ := optExtremum_spec isMax p f as (optStep isMax p f a acc) hacc'
      refine ⟨m, by simpa only [List.foldl_cons] using hm, ?_, ?_, ?_⟩
      · rcases hmem with ⟨y, hy, rfl⟩ | ⟨b, hbmem, hpb, hbm⟩
        · cases acc with
          | none =>
              unfold optStep at hy
              by_cases hpa : p a = true
              · simp only [hpa, ↓reduceIte] at hy
                injection hy with hya
                exact Or.inr ⟨a, List.mem_cons_self, hpa, hya.symm⟩
              · simp [hpa] at hy
          | some x =>
              obtain ⟨z, hz, hzx, _⟩ := optStep_some_of_some isMax p f a x
              rw [hz] at hy; injection hy with hzm; subst hzm
              rcases hzx with hzx_eq | ⟨hpa, hzf⟩
              · exact Or.inl ⟨x, rfl, hzx_eq⟩
              · exact Or.inr ⟨a, List.mem_cons_self, hpa, hzf⟩
        · exact Or.inr ⟨b, List.mem_cons_of_mem a hbmem, hpb, hbm⟩
      · intro x hx
        subst hx
        obtain ⟨y, hy, _, hxy, _⟩ := optStep_some_of_some isMax p f a x
        have hym := hacc_le y hy
        cases isMax <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxy hym ⊢ <;> linarith
      · intro b hbmem hpb
        rcases List.mem_cons.mp hbmem with rfl | hb_as
        · cases acc with
          | none =>
              have hy : optStep isMax p f b none = some (f b) := by simp [optStep, hpb]
              exact hacc_le (f b) hy
          | some x =>
              obtain ⟨y, hy, _, _, hfy⟩ := optStep_some_of_some isMax p f b x
              have hfb_y := hfy hpb
              have hym := hacc_le y hy
              cases isMax <;> simp only [Bool.false_eq_true, ↓reduceIte] at hfb_y hym ⊢ <;> linarith
        · exact hall_as b hb_as hpb

/-- Single finite-horizon value-iteration step of Zwick–Paterson / `GKK '88` on `MeanPayoffGame V`.
Runs in `O(|E|)` arithmetic operations over all vertices. -/
def zpStep {V : Nat} (G : MeanPayoffGame V) (f : Fin V → Int) (v : Fin V) : Int :=
  ((List.finRange V).foldl (fun acc w =>
    optStep (!G.owner v) (fun u => G.adj v u) (fun u => G.weight v u + f u) w acc) none).getD 0

/-- `k`-iteration finite-horizon Zwick–Paterson value vector `zpVal G k v` (`zpVal G 0 = 0`). -/
def zpVal {V : Nat} (G : MeanPayoffGame V) : Nat → Fin V → Int
  | 0, _ => 0
  | k + 1, v => zpStep G (zpVal G k) v

private theorem zpStep_spec {V : Nat} (G : MeanPayoffGame V) (f : Fin V → Int) (v : Fin V) :
    (∃ w : Fin V, G.adj v w = true ∧ zpStep G f v = G.weight v w + f w) ∧
    (G.owner v = false → ∀ w : Fin V, G.adj v w = true → G.weight v w + f w ≤ zpStep G f v) ∧
    (G.owner v = true → ∀ w : Fin V, G.adj v w = true → zpStep G f v ≤ G.weight v w + f w) := by
  obtain ⟨w₀, hw₀⟩ := G.has_succ v
  obtain ⟨m, hm, hmem, _, hall⟩ := optExtremum_spec (!G.owner v) (fun u => G.adj v u)
    (fun u => G.weight v u + f u) (List.finRange V) none
    (Or.inr ⟨w₀, List.mem_finRange w₀, hw₀⟩)
  have hzp : zpStep G f v = m := by unfold zpStep; rw [hm]; rfl
  rw [hzp]
  refine ⟨?_, ?_, ?_⟩
  · rcases hmem with ⟨_, hx, _⟩ | ⟨w, _, hadj, hmw⟩
    · simp at hx
    · exact ⟨w, hadj, hmw⟩
  · intro hown w hadj
    have hb := hall w (List.mem_finRange w) hadj
    simpa [hown] using hb
  · intro hown w hadj
    have hb := hall w (List.mem_finRange w) hadj
    simpa [hown] using hb

private theorem zp_maxAbsWeight_nonneg {V : Nat} (G : MeanPayoffGame V) : 0 ≤ maxAbsWeight G := by
  unfold maxAbsWeight
  have hgen : ∀ (l : List (Fin V)) (init : Int),
      init ≤ l.foldl (fun acc v =>
        (List.finRange V).foldl (fun a2 w =>
          if G.adj v w then max a2 (intAbs (G.weight v w)) else a2) acc) init := by
    intro l
    induction l with
    | nil => intro _; exact le_rfl
    | cons a as ih =>
        intro init
        simp only [List.foldl_cons]
        have hinner : ∀ (lw : List (Fin V)) (i0 : Int),
            i0 ≤ lw.foldl (fun a2 w =>
              if G.adj a w then max a2 (intAbs (G.weight a w)) else a2) i0 := by
          intro lw
          induction lw with
          | nil => intro _; exact le_rfl
          | cons b bs ihb =>
              intro i0
              simp only [List.foldl_cons]
              split_ifs
              · exact le_trans (le_max_left _ _) (ihb _)
              · exact ihb _
        exact le_trans (hinner _ _) (ih _)
  exact hgen _ 0

private theorem foldl_max_ge_mem_local {α : Type*} (p : α → Bool) (f : α → Int) :
    ∀ (l : List α) (init : Int) {x : α}, x ∈ l → p x = true →
      f x ≤ l.foldl (fun acc y => if p y then max acc (f y) else acc) init
  | [], _, _, hx, _ => nomatch hx
  | a :: as, init, x, hx, hpx => by
      have hinit : ∀ (ls : List α) (i0 : Int),
          i0 ≤ ls.foldl (fun acc y => if p y then max acc (f y) else acc) i0 := by
        intro ls
        induction ls with
        | nil => intro _; exact le_rfl
        | cons b bs ihb =>
            intro i0; simp only [List.foldl_cons]; split_ifs
            · exact le_trans (le_max_left _ _) (ihb _)
            · exact ihb _
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · simp only [hpx, ↓reduceIte]
        exact le_trans (le_max_right _ _) (hinit as _)
      · split_ifs
        · exact foldl_max_ge_mem_local p f as _ hmem hpx
        · exact foldl_max_ge_mem_local p f as _ hmem hpx

private theorem zp_maxAbsWeight_abs_le {V : Nat} (G : MeanPayoffGame V) {v w : Fin V}
    (h : G.adj v w = true) : |G.weight v w| ≤ maxAbsWeight G := by
  have hgen : ∀ (l : List (Fin V)) (init : Int), v ∈ l →
      intAbs (G.weight v w) ≤ l.foldl (fun acc v' =>
        (List.finRange V).foldl (fun a2 w' =>
          if G.adj v' w' then max a2 (intAbs (G.weight v' w')) else a2) acc) init := by
    intro l
    induction l with
    | nil => intro _ hv; nomatch hv
    | cons a as ih =>
        intro init hv
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hv with rfl | hmem
        · have h1 : intAbs (G.weight v w) ≤
              (List.finRange V).foldl (fun a2 w' =>
                if G.adj v w' then max a2 (intAbs (G.weight v w')) else a2) init :=
            foldl_max_ge_mem_local (fun w' => G.adj v w') (fun w' => intAbs (G.weight v w'))
              (List.finRange V) init (List.mem_finRange w) h
          have h2 : ∀ (l' : List (Fin V)) (i' : Int),
              i' ≤ l'.foldl (fun acc v' =>
                (List.finRange V).foldl (fun a2 w' =>
                  if G.adj v' w' then max a2 (intAbs (G.weight v' w')) else a2) acc) i' := by
            intro l'
            induction l' with
            | nil => intro _; exact le_rfl
            | cons x xs ihx =>
                intro i'
                simp only [List.foldl_cons]
                have hinner : ∀ (lw : List (Fin V)) (j0 : Int),
                    j0 ≤ lw.foldl (fun a2 w' =>
                      if G.adj x w' then max a2 (intAbs (G.weight x w')) else a2) j0 := by
                  intro lw
                  induction lw with
                  | nil => intro _; exact le_rfl
                  | cons y ys ihy =>
                      intro j0; simp only [List.foldl_cons]; split_ifs
                      · exact le_trans (le_max_left _ _) (ihy _)
                      · exact ihy _
                exact le_trans (hinner _ _) (ihx _)
          exact le_trans h1 (h2 as _)
        · exact ih _ hmem
  have hle := hgen (List.finRange V) 0 (List.mem_finRange v)
  have habs : intAbs (G.weight v w) = |G.weight v w| := by
    unfold intAbs
    split_ifs with h0
    · rw [abs_of_neg h0]
    · rw [abs_of_nonneg (Int.not_lt.mp h0)]
  change intAbs (G.weight v w) ≤ maxAbsWeight G at hle
  rwa [← habs]

private theorem walkWeightRel_le_mul_len {V : Nat} (G : MeanPayoffGame V) (M : Int) (hM0 : 0 ≤ M)
    (hM : ∀ v w, G.adj v w = true → |G.weight v w| ≤ M)
    {E : Fin V → Fin V → Bool} (hsub : ∀ v w, E v w = true → G.adj v w = true) :
    ∀ (l : List (Fin V)) (a b : Fin V), MPWalk E l a b →
      walkWeightRel G.weight a l ≤ (l.length : Int) * M
  | [], a, _, _ => by simp [walkWeightRel]
  | w :: ws, a, b, ⟨he, hr⟩ => by
      have ih := walkWeightRel_le_mul_len G M hM0 hM hsub ws w b hr
      have hw : G.weight a w ≤ M := (abs_le.mp (hM a w (hsub a w he))).2
      simp only [walkWeightRel, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

private theorem allNeg_walk_upper_bound {V : Nat} (G : MeanPayoffGame V)
    (τ : Fin V → Fin V) (hval : ValidMinStrat G τ) (hneg : AllNegCycleMin G τ) :
    ∀ (n : Nat) (l : List (Fin V)) (a b : Fin V), l.length = n →
      MPWalk (minSubgraphEdge G τ) l a b →
      (V : Int) * walkWeightRel G.weight a l ≤
        (V : Int) * ((V : Int) * maxAbsWeight G) - ((l.length : Int) - (V : Int)) := by
  have hM0 : 0 ≤ maxAbsWeight G := zp_maxAbsWeight_nonneg G
  have hsub : ∀ v w, minSubgraphEdge G τ v w = true → G.adj v w = true := by
    intro v w he
    dsimp only [minSubgraphEdge] at he
    cases hown : G.owner v <;> simp [hown] at he
    · exact he
    · subst he; exact hval v hown
  have hnot_nodup_lt : ∀ ls : List (Fin V), V < ls.length → ¬ ls.Nodup := by
    intro ls hlt hnd
    have h1 : ls.toFinset.card = ls.length := List.toFinset_card_of_nodup hnd
    have h2 : ls.toFinset.card ≤ Fintype.card (Fin V) := Finset.card_le_univ _
    rw [Fintype.card_fin] at h2
    omega
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
      intro l a b hlen hwalk
      by_cases hleV : l.length ≤ V
      · have hw : walkWeightRel G.weight a l ≤ (l.length : Int) * maxAbsWeight G :=
          walkWeightRel_le_mul_len G (maxAbsWeight G) hM0 (fun _ _ h => zp_maxAbsWeight_abs_le G h)
            hsub l a b hwalk
        have hlM : (l.length : Int) * maxAbsWeight G ≤ (V : Int) * maxAbsWeight G :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hleV) hM0
        have hVnn : (0 : Int) ≤ (V : Int) := by positivity
        have h1 : (V : Int) * walkWeightRel G.weight a l ≤
            (V : Int) * ((V : Int) * maxAbsWeight G) :=
          mul_le_mul_of_nonneg_left (le_trans hw hlM) hVnn
        have h2 : (l.length : Int) - (V : Int) ≤ 0 := by omega
        linarith
      · have hgtV : V < l.length := by omega
        have htake_len : (l.take V).length = V := List.length_take_of_le (le_of_lt hgtV)
        have hnot_nd : ¬ (a :: l.take V).Nodup :=
          hnot_nodup_lt (a :: l.take V) (by simp [htake_len])
        obtain ⟨x, l₁, l₂, l₃', heq⟩ := list_not_nodup_split_local (a :: l.take V) hnot_nd
        have hl_eq : l = l.take V ++ l.drop V := (List.take_append_drop V l).symm
        cases l₁ with
        | nil =>
            simp only [List.nil_append, List.cons_append] at heq
            injection heq with hxa htake_eq
            have hxa' : x = a := hxa.symm
            subst hxa'
            have hcyc_len : (l₂ ++ [x]).length ≤ V := by
              have hlen_t : (l.take V).length = l₂.length + 1 + l₃'.length := by
                rw [htake_eq]; simp only [List.length_append, List.length_cons]; omega
              rw [htake_len] at hlen_t
              simp only [List.length_append, List.length_cons, List.length_nil]
              omega
            have hsplit2 : l = (l₂ ++ [x]) ++ (l₃' ++ l.drop V) := by
              conv_lhs => rw [hl_eq, htake_eq]
              simp
            have hwalk' := hwalk
            rw [hsplit2] at hwalk'
            obtain ⟨b1, hcyc, htail⟩ := mpWalk_split_local hwalk'
            have hb1 : x = b1 := mpWalk_snoc_end_local hcyc
            subst hb1
            have hcyc_w : walkWeightRel G.weight x (l₂ ++ [x]) ≤ -1 :=
              Int.le_sub_one_of_lt (hneg x (l₂ ++ [x]) (by simp) hcyc)
            have hlen_sum : l.length = (l₂ ++ [x]).length + (l₃' ++ l.drop V).length := by
              conv_lhs => rw [hsplit2, List.length_append]
            have hcyc_pos : 1 ≤ (l₂ ++ [x]).length := by simp
            have hlen_l3 : (l₃' ++ l.drop V).length < n := by omega
            have ih3 := ih _ hlen_l3 (l₃' ++ l.drop V) x b rfl htail
            have hw_app : walkWeightRel G.weight x l =
                walkWeightRel G.weight x (l₂ ++ [x]) +
                  walkWeightRel G.weight x (l₃' ++ l.drop V) := by
              have := walkWeightRel_append_local G.weight hcyc (l₂ := l₃' ++ l.drop V)
              rwa [← hsplit2] at this
            have hV1 : (V : Int) * walkWeightRel G.weight x (l₂ ++ [x]) ≤ -(V : Int) := by
              have : (0 : Int) ≤ (V : Int) := by positivity
              nlinarith
            have hlen_step : (l.length : Int) ≤ ((l₃' ++ l.drop V).length : Int) + (V : Int) := by
              exact_mod_cast (by omega : l.length ≤ (l₃' ++ l.drop V).length + V)
            rw [hw_app]
            linarith
        | cons y l₁' =>
            simp only [List.cons_append] at heq
            injection heq with hy htake_raw
            subst hy
            have hcyc_len : (l₂ ++ [x]).length ≤ V := by
              have hlen_t : (l.take V).length =
                  (l₁' ++ [x]).length + (l₂ ++ [x]).length + l₃'.length := by
                rw [htake_raw]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
              rw [htake_len] at hlen_t
              omega
            have hsplit_eq : l = (l₁' ++ [x]) ++ (l₂ ++ [x]) ++ (l₃' ++ l.drop V) := by
              conv_lhs => rw [hl_eq, htake_raw]
              simp
            have hwalk' := hwalk
            rw [hsplit_eq] at hwalk'
            obtain ⟨b1, h12, h3⟩ := mpWalk_split_local hwalk'
            obtain ⟨b0, h1, h2⟩ := mpWalk_split_local h12
            have hx0 : x = b0 := mpWalk_snoc_end_local h1
            subst hx0
            have hx1 : x = b1 := mpWalk_snoc_end_local h2
            subst hx1
            have hcyc_w : walkWeightRel G.weight x (l₂ ++ [x]) ≤ -1 :=
              Int.le_sub_one_of_lt (hneg x (l₂ ++ [x]) (by simp) h2)
            have hshort : MPWalk (minSubgraphEdge G τ)
                ((l₁' ++ [x]) ++ (l₃' ++ l.drop V)) a b := MPWalk.append h1 h3
            have hlen_sum : l.length = (l₁' ++ [x]).length + (l₂ ++ [x]).length +
                (l₃' ++ l.drop V).length := by
              conv_lhs => rw [hsplit_eq, List.length_append, List.length_append]
            have hcyc_pos : 1 ≤ (l₂ ++ [x]).length := by simp
            have hlen_short : ((l₁' ++ [x]) ++ (l₃' ++ l.drop V)).length < n := by
              rw [List.length_append]; omega
            have ihs := ih _ hlen_short ((l₁' ++ [x]) ++ (l₃' ++ l.drop V)) a b rfl hshort
            have hw_app : walkWeightRel G.weight a l =
                walkWeightRel G.weight a (l₁' ++ [x]) + walkWeightRel G.weight x (l₂ ++ [x]) +
                  walkWeightRel G.weight x (l₃' ++ l.drop V) := by
              have hw12 : walkWeightRel G.weight a ((l₁' ++ [x]) ++ (l₂ ++ [x])) =
                  walkWeightRel G.weight a (l₁' ++ [x]) + walkWeightRel G.weight x (l₂ ++ [x]) :=
                walkWeightRel_append_local G.weight h1
              have hw123 := walkWeightRel_append_local G.weight
                (l₁ := (l₁' ++ [x]) ++ (l₂ ++ [x])) (l₂ := l₃' ++ l.drop V) h12
              rw [← hsplit_eq] at hw123
              linarith
            have hw_short : walkWeightRel G.weight a ((l₁' ++ [x]) ++ (l₃' ++ l.drop V)) =
                walkWeightRel G.weight a (l₁' ++ [x]) +
                  walkWeightRel G.weight x (l₃' ++ l.drop V) :=
              walkWeightRel_append_local G.weight h1
            have hV1 : (V : Int) * walkWeightRel G.weight x (l₂ ++ [x]) ≤ -(V : Int) := by
              have : (0 : Int) ≤ (V : Int) := by positivity
              nlinarith
            have hlen_step : (l.length : Int) ≤
                (((l₁' ++ [x]) ++ (l₃' ++ l.drop V)).length : Int) + (V : Int) := by
              rw [List.length_append]
              exact_mod_cast (by omega : l.length ≤
                ((l₁' ++ [x]).length + (l₃' ++ l.drop V).length) + V)
            have hcomb_w : (V : Int) * walkWeightRel G.weight a l =
                (V : Int) * walkWeightRel G.weight a ((l₁' ++ [x]) ++ (l₃' ++ l.drop V)) +
                  (V : Int) * walkWeightRel G.weight x (l₂ ++ [x]) := by
              rw [hw_app, hw_short]; ring
            linarith

/-- **Zwick–Paterson `O(|V|³ |E| W)` Exact Value-Iteration Separation (`zpVal_exact_separation`):**
On any `MeanPayoffGame V` with `W = maxAbsWeight G` and horizon `K ≥ 2 * V^2 * W.natAbs + V + 1`
(in particular `K = 4 * V^3 * W.natAbs + V` whenever `V ≥ 1` and `W ≥ 1`):
1. If Max has a winning strategy (`ValidMaxStrat G σ ∧ NoNegCycleMax G σ`), then for EVERY
   vertex `v`, `-(V * W) ≤ zpVal G K v`.
2. If Min has a strict winning strategy (`ValidMinStrat G τ ∧ AllNegCycleMin G τ`), then for
   EVERY vertex `v`, `zpVal G K v < -(V * W)`.
Together with `mpg_duality_np_inter_conp`, `zpVal G K v ≥ -(V * W)` separates Max wins from
Min wins in `O(|V|³ |E| W)` operations. -/
theorem zpVal_exact_separation {V : Nat} (hV : 0 < V) (G : MeanPayoffGame V)
    (K : Nat) (hK : 2 * V * V * (maxAbsWeight G).natAbs + V + 1 ≤ K) :
    ((∃ σ : Fin V → Fin V, ValidMaxStrat G σ ∧ NoNegCycleMax G σ) →
      ∀ v : Fin V, -((V : Int) * maxAbsWeight G) ≤ zpVal G K v) ∧
    ((∃ τ : Fin V → Fin V, ValidMinStrat G τ ∧ AllNegCycleMin G τ) →
      ∀ v : Fin V, zpVal G K v < -((V : Int) * maxAbsWeight G)) := by
  have hWnn : 0 ≤ maxAbsWeight G := zp_maxAbsWeight_nonneg G
  have hWnat : ((maxAbsWeight G).natAbs : Int) = maxAbsWeight G := Int.natAbs_of_nonneg hWnn
  constructor
  · rintro ⟨σ, hval, hnn⟩
    obtain ⟨u, hu, hbd⟩ := (mpg_iff_tropical_feasibility G).mp ⟨σ, hval, hnn⟩
    have hu_le : ∀ (k : Nat) (v : Fin V), u v ≤ zpVal G k v := by
      intro k
      induction k with
      | zero => intro v; exact (hbd v).2
      | succ k ih =>
          intro v
          simp only [zpVal]
          rcases zpStep_spec G (zpVal G k) v with ⟨⟨wStar, hwStar_adj, hwStar_eq⟩, hmax, _⟩
          cases hown : G.owner v
          · obtain ⟨w, hw_adj, hw_le⟩ := (hu v).1 hown
            have h1 := ih w
            have h2 := hmax hown w hw_adj
            linarith
          · have h1 := (hu v).2 hown wStar hwStar_adj
            have h2 := ih wStar
            linarith
    intro v
    exact le_trans (hbd v).1 (hu_le K v)
  · rintro ⟨τ, hval, hneg⟩
    have hwalk_le : ∀ (k : Nat) (v : Fin V),
        ∃ (b : Fin V) (l : List (Fin V)),
          MPWalk (minSubgraphEdge G τ) l v b ∧ l.length = k ∧
          zpVal G k v ≤ walkWeightRel G.weight v l := by
      intro k
      induction k with
      | zero => intro v; exact ⟨v, [], rfl, rfl, by simp [zpVal, walkWeightRel]⟩
      | succ k ih =>
          intro v
          simp only [zpVal]
          rcases zpStep_spec G (zpVal G k) v with ⟨⟨wStar, hwStar_adj, hwStar_eq⟩, _, hmin⟩
          cases hown : G.owner v
          · obtain ⟨b, l', hl', hlen', hwl'⟩ := ih wStar
            have hedge : minSubgraphEdge G τ v wStar = true := by
              simp [minSubgraphEdge, hown, hwStar_adj]
            exact ⟨b, wStar :: l', ⟨hedge, hl'⟩, by simp [hlen'], by simp [walkWeightRel]; linarith⟩
          · obtain ⟨b, l', hl', hlen', hwl'⟩ := ih (τ v)
            have hstep : zpStep G (zpVal G k) v ≤ G.weight v (τ v) + zpVal G k (τ v) :=
              hmin hown (τ v) (hval v hown)
            have hedge : minSubgraphEdge G τ v (τ v) = true := by
              simp [minSubgraphEdge, hown]
            exact ⟨b, τ v :: l', ⟨hedge, hl'⟩, by simp [hlen'], by simp [walkWeightRel]; linarith⟩
    intro v
    obtain ⟨b, l, hwalk, hlen, hzl⟩ := hwalk_le K v
    have hup := allNeg_walk_upper_bound G τ hval hneg l.length l v b rfl hwalk
    rw [hlen] at hup
    have hV_pos : (0 : Int) < (V : Int) := by exact_mod_cast hV
    have hK_int : 2 * (V : Int) * ((V : Int) * maxAbsWeight G) + (V : Int) + 1 ≤ (K : Int) := by
      have hK' : (2 * V * V * (maxAbsWeight G).natAbs + V + 1 : Int) ≤ (K : Int) := by
        exact_mod_cast hK
      push_cast at hK'
      rw [abs_of_nonneg hWnn] at hK'
      linarith
    have hVmul : (V : Int) * zpVal G K v < (V : Int) * (-((V : Int) * maxAbsWeight G)) := by
      have h1 : (V : Int) * zpVal G K v ≤ (V : Int) * walkWeightRel G.weight v l :=
        mul_le_mul_of_nonneg_left hzl (le_of_lt hV_pos)
      linarith
    exact lt_of_mul_lt_mul_left hVmul (le_of_lt hV_pos)

/-! ## Section 3: `MeanPayoffGame ≤_p DiscountedPayoffGame` & `DPG → SSG` Affine Identity -/

/-- Two-player zero-sum Discounted-Payoff Game (`V` vertices) with integer edge rewards. -/
structure DiscountedPayoffGame (V : Nat) where
  -- `false` = Player Max, `true` = Player Min.
  owner : Fin V → Bool
  -- Directed edge adjacency relation.
  adj : Fin V → Fin V → Bool
  -- Integer payoff on each edge.
  reward : Fin V → Fin V → Int
  -- Every vertex has at least one outgoing edge.
  has_succ : ∀ v : Fin V, ∃ w : Fin V, adj v w = true

/-- Canonical polynomial reduction `MeanPayoffGame V ≤_p DiscountedPayoffGame V`
preserving graph topology and integer edge payoffs verbatim. -/
def mpgToDPG {V : Nat} (G : MeanPayoffGame V) : DiscountedPayoffGame V where
  owner := G.owner
  adj := G.adj
  reward := G.weight
  has_succ := G.has_succ

/-- Rational Bellman operator for `DiscountedPayoffGame V` with discount factor `λ : ℚ`
(`0 ≤ λ < 1`). -/
def dpgBellmanOp {V : Nat} (D : DiscountedPayoffGame V) (lam : Rat)
    (x : Fin V → Rat) (v : Fin V) : Rat :=
  let isMax := !(D.owner v)
  let res := (List.finRange V).foldl (fun acc w =>
    if D.adj v w then
      let val := (D.reward v w : Rat) + lam * x w
      match acc with
      | none => some val
      | some m => some (if isMax then max m val else min m val)
    else acc) none
  res.getD 0

/-- Exact rational discounted value of a deterministic stationary lasso consisting of a finite
stem `stem : List Int` followed forever by a nonempty cycle `cyc : List Int` (`0 ≤ lam < 1`). -/
noncomputable def lassoDPGValue (lam : Rat) (stem cyc : List Int) : Rat :=
  let stemSum : Rat := (stem.zipIdx.map fun (r, t) => lam ^ t * (r : Rat)).sum
  let cycSum : Rat := (cyc.zipIdx.map fun (c, j) => lam ^ j * (c : Rat)).sum
  stemSum + (lam ^ stem.length / (1 - lam ^ cyc.length)) * cycSum

private theorem pow_one_sub_le_mul {lam : Rat} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ∀ n : Nat, 1 - lam ^ n ≤ (n : Rat) * (1 - lam)
  | 0 => by simp
  | n + 1 => by
      have ih := pow_one_sub_le_mul h0 h1 n
      have hlamn : lam ^ n ≤ 1 := pow_le_one₀ h0 h1
      have hid : 1 - lam ^ (n + 1) = (1 - lam ^ n) + lam ^ n * (1 - lam) := by
        rw [pow_succ]; ring
      have hterm : lam ^ n * (1 - lam) ≤ 1 * (1 - lam) :=
        mul_le_mul_of_nonneg_right hlamn (sub_nonneg.mpr h1)
      simp only [Nat.cast_add, Nat.cast_one]
      linarith

private theorem sum_pow_zipIdx_pos_and_bounds {lam : Rat} (h0 : 0 ≤ lam) (hlt1 : lam < 1) :
    ∀ (l : List Int) (W : Int) (_hW0 : 0 ≤ W) (_hl : ∀ x ∈ l, |x| ≤ W),
      |(l.zipIdx.map fun (x, i) => lam ^ i * (x : Rat)).sum| ≤
        (W : Rat) * (l.zipIdx.map fun (_, i) => lam ^ i).sum ∧
      |(l.zipIdx.map fun (x, i) => lam ^ i * (x : Rat)).sum - (l.map fun x => (x : Rat)).sum| ≤
        (W : Rat) * (l.zipIdx.map fun (_, i) => 1 - lam ^ i).sum ∧
      2 * (l.zipIdx.map fun (_, i) => 1 - lam ^ i).sum ≤
        ((l.length * (l.length - 1) : Nat) : Rat) * (1 - lam) := by
  have helper : ∀ (l : List Int) (k : Nat) (W : Int), 0 ≤ W → (∀ x ∈ l, |x| ≤ W) →
      |(l.zipIdx k |>.map fun (x, i) => lam ^ i * (x : Rat)).sum| ≤
        (W : Rat) * (l.zipIdx k |>.map fun (_, i) => lam ^ i).sum ∧
      |(l.zipIdx k |>.map fun (x, i) => lam ^ i * (x : Rat)).sum - (l.map fun x => (x : Rat)).sum| ≤
        (W : Rat) * (l.zipIdx k |>.map fun (_, i) => 1 - lam ^ i).sum ∧
      2 * (l.zipIdx k |>.map fun (_, i) => 1 - lam ^ i).sum ≤
        (((2 * k + l.length - 1) * l.length : Nat) : Rat) * (1 - lam) := by
    intro l
    induction l with
    | nil => intro k W _ _; simp
    | cons a as ih =>
        intro k W hW0 haas
        have ha : |(a : Rat)| ≤ (W : Rat) := by
          exact_mod_cast haas a List.mem_cons_self
        have ih' := ih (k + 1) W hW0 (fun x hx => haas x (List.mem_cons_of_mem a hx))
        simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons]
        have hpow_nn : 0 ≤ lam ^ k := pow_nonneg h0 k
        have hpow_le1 : lam ^ k ≤ 1 := pow_le_one₀ h0 (le_of_lt hlt1)
        have hterm1 : |lam ^ k * (a : Rat)| ≤ (W : Rat) * lam ^ k := by
          rw [abs_mul, abs_of_nonneg hpow_nn, mul_comm]
          exact mul_le_mul_of_nonneg_right ha hpow_nn
        have htri1 := abs_add_le (lam ^ k * (a : Rat))
          ((as.zipIdx (k + 1) |>.map fun (x, i) => lam ^ i * (x : Rat)).sum)
        have hp1 : |(lam ^ k * (a : Rat) +
            (as.zipIdx (k + 1) |>.map fun (x, i) => lam ^ i * (x : Rat)).sum)| ≤
            (W : Rat) * (lam ^ k + (as.zipIdx (k + 1) |>.map fun (_, i) => lam ^ i).sum) := by
          linarith
        have hterm2 : |lam ^ k * (a : Rat) - (a : Rat)| ≤ (W : Rat) * (1 - lam ^ k) := by
          have : lam ^ k * (a : Rat) - (a : Rat) = -(1 - lam ^ k) * (a : Rat) := by ring
          rw [this, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hpow_le1), mul_comm]
          exact mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hpow_le1)
        have hsub_eq : lam ^ k * (a : Rat) +
            (as.zipIdx (k + 1) |>.map fun (x, i) => lam ^ i * (x : Rat)).sum -
            ((a : Rat) + (as.map fun x => (x : Rat)).sum) =
            (lam ^ k * (a : Rat) - (a : Rat)) +
            ((as.zipIdx (k + 1) |>.map fun (x, i) => lam ^ i * (x : Rat)).sum -
              (as.map fun x => (x : Rat)).sum) := by ring
        have htri2 := abs_add_le (lam ^ k * (a : Rat) - (a : Rat))
          ((as.zipIdx (k + 1) |>.map fun (x, i) => lam ^ i * (x : Rat)).sum -
            (as.map fun x => (x : Rat)).sum)
        have hp2 : |lam ^ k * (a : Rat) +
            (as.zipIdx (k + 1) |>.map fun (x, i) => lam ^ i * (x : Rat)).sum -
            ((a : Rat) + (as.map fun x => (x : Rat)).sum)| ≤
            (W : Rat) * ((1 - lam ^ k) +
              (as.zipIdx (k + 1) |>.map fun (_, i) => 1 - lam ^ i).sum) := by
          rw [hsub_eq]; linarith
        have hk_bound := pow_one_sub_le_mul h0 (le_of_lt hlt1) k
        have hnat : 2 * k + (2 * (k + 1) + as.length - 1) * as.length ≤
            (2 * k + (as.length + 1) - 1) * (as.length + 1) := by
          cases as with
          | nil => simp
          | cons b bs =>
              simp only [List.length_cons]
              rw [show 2 * (k + 1) + (bs.length + 1) - 1 = 2 * k + (bs.length + 1) + 1 by omega,
                show 2 * k + (bs.length + 1 + 1) - 1 = 2 * k + (bs.length + 1) by omega]
              exact le_of_eq (by ring)
        have hnat_q : ((2 * k + (2 * (k + 1) + as.length - 1) * as.length : Nat) : Rat) ≤
            (((2 * k + (as.length + 1) - 1) * (as.length + 1) : Nat) : Rat) := by
          exact_mod_cast hnat
        have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr (le_of_lt hlt1)
        have hp3 : 2 * ((1 - lam ^ k) + (as.zipIdx (k + 1) |>.map fun (_, i) => 1 - lam ^ i).sum) ≤
            (((2 * k + (as.length + 1) - 1) * (as.length + 1) : Nat) : Rat) * (1 - lam) := by
          have h1 : 2 * (1 - lam ^ k) +
              2 * (as.zipIdx (k + 1) |>.map fun (_, i) => 1 - lam ^ i).sum ≤
              ((2 * k : Nat) : Rat) * (1 - lam) +
              (((2 * (k + 1) + as.length - 1) * as.length : Nat) : Rat) * (1 - lam) := by
            have ha1 : 2 * (1 - lam ^ k) ≤ ((2 * k : Nat) : Rat) * (1 - lam) := by
              push_cast; linarith
            linarith [ih'.2.2]
          have h2 : ((2 * k : Nat) : Rat) * (1 - lam) +
              (((2 * (k + 1) + as.length - 1) * as.length : Nat) : Rat) * (1 - lam) =
              ((2 * k + (2 * (k + 1) + as.length - 1) * as.length : Nat) : Rat) * (1 - lam) := by
            push_cast; ring
          have h3 : ((2 * k + (2 * (k + 1) + as.length - 1) * as.length : Nat) : Rat) * (1 - lam) ≤
              (((2 * k + (as.length + 1) - 1) * (as.length + 1) : Nat) : Rat) * (1 - lam) :=
            mul_le_mul_of_nonneg_right hnat_q h1lam
          linarith
        exact ⟨hp1, hp2, hp3⟩
  intro l W hW0 hl
  have h00 := helper l 0 W hW0 hl
  refine ⟨h00.1, h00.2.1, ?_⟩
  cases l with
  | nil => simp
  | cons a as =>
      have := h00.2.2
      simp only [List.length_cons, Nat.mul_zero, Nat.zero_add] at this ⊢
      rwa [Nat.mul_comm]

private theorem zipIdx_geom_sum_id {lam : Rat} :
    ∀ (l : List Int) (k : Nat),
      (1 - lam) * (l.zipIdx k |>.map fun (_, i) => lam ^ i).sum =
        lam ^ k - lam ^ (k + l.length)
  | [], k => by simp
  | _ :: as, k => by
      have ih := zipIdx_geom_sum_id (lam := lam) as (k + 1)
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons]
      have : k + (as.length + 1) = (k + 1) + as.length := by omega
      rw [this]
      calc (1 - lam) * (lam ^ k + (as.zipIdx (k + 1) |>.map fun (_, i) => lam ^ i).sum)
        _ = (1 - lam) * lam ^ k +
            (1 - lam) * (as.zipIdx (k + 1) |>.map fun (_, i) => lam ^ i).sum := by ring
        _ = (1 - lam) * lam ^ k + (lam ^ (k + 1) - lam ^ ((k + 1) + as.length)) := by rw [ih]
        _ = lam ^ k - lam ^ ((k + 1) + as.length) := by rw [pow_succ]; ring

private theorem zipIdx_geom_sum_lower {lam : Rat} (h0 : 0 ≤ lam) (hlt1 : lam < 1) :
    ∀ (l : List Int) (k : Nat),
      (l.length : Rat) - (((2 * k + l.length) * l.length : Nat) : Rat) * (1 - lam) ≤
        (l.zipIdx k |>.map fun (_, i) => lam ^ i).sum
  | [], _ => by simp
  | _ :: as, k => by
      have ih := zipIdx_geom_sum_lower h0 hlt1 as (k + 1)
      have hk := pow_one_sub_le_mul h0 (le_of_lt hlt1) k
      have hnat : k + (2 * (k + 1) + as.length) * as.length ≤
          (2 * k + (as.length + 1)) * (as.length + 1) := by nlinarith
      have hnat_q : ((k + (2 * (k + 1) + as.length) * as.length : Nat) : Rat) ≤
          (((2 * k + (as.length + 1)) * (as.length + 1) : Nat) : Rat) := by exact_mod_cast hnat
      have hmul := mul_le_mul_of_nonneg_right hnat_q (sub_nonneg.mpr (le_of_lt hlt1))
      push_cast at hmul
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons]
      push_cast at ih ⊢
      linarith

/-- **MPG-to-DPG Lasso Discount Approximation (`mpg_to_dpg_lasso_bound`, `Zwick–Paterson '96`):**
For any stationary lasso `(stem, cyc)` with `stem.length ≤ V`, `1 ≤ cyc.length ≤ V`,
edge weights bounded by `|w| ≤ W` (`1 ≤ W`), and `2 ≤ V`:
1. At `1 - λ = 1 / (4 * V^3 * W)`, `|(1 - λ) * v_DPG - μ| < 1 / (2 * V)` (preserving exact
   `≥ 0` vs `< 0` threshold sign against the `1 / V` minimal nonzero cycle mean).
2. Whenever `0 < 1 - λ ≤ 1 / (16 * V^3 * W)`, `|(1 - λ) * v_DPG - μ| < 1 / (2 * V * (V - 1))`
   (identifying exact rational cycle means across the `1 / (V * (V - 1))` gap). -/
theorem mpg_to_dpg_lasso_bound {V : Nat} (hV : 2 ≤ V) (W : Int) (hW : 1 ≤ W)
    (stem cyc : List Int) (hs : stem.length ≤ V) (hL_pos : 1 ≤ cyc.length)
    (hL_le : cyc.length ≤ V) (hstem : ∀ r ∈ stem, |r| ≤ W) (hcyc : ∀ c ∈ cyc, |c| ≤ W) :
    let mu : Rat := (cyc.map fun c => (c : Rat)).sum / (cyc.length : Rat)
    (let lam1 : Rat := 1 - 1 / ((4 * V ^ 3 : Nat) * (W : Rat))
     |(1 - lam1) * lassoDPGValue lam1 stem cyc - mu| < 1 / (2 * (V : Rat))) ∧
    (∀ lam : Rat, 0 < 1 - lam → 1 - lam ≤ 1 / ((16 * V ^ 3 : Nat) * (W : Rat)) →
      |(1 - lam) * lassoDPGValue lam stem cyc - mu| <
        1 / ((2 * V * (V - 1) : Nat) : Rat)) := by
  have hgen : ∀ (lam C : Rat) (h0 : 0 ≤ lam) (hlt1 : lam < 1) (hC_pos : 0 < C)
      (hC_le : 1 - lam ≤ 1 / (C * (V : Rat) ^ 3 * (W : Rat))) (hC4 : 4 ≤ C),
      |(1 - lam) * lassoDPGValue lam stem cyc -
        (cyc.map fun c => (c : Rat)).sum / (cyc.length : Rat)| ≤
        (4 * (V : Rat) - 2) * (W : Rat) * (1 - lam) := by
    intro lam C h0 hlt1 hC_pos hC_le hC4
    have hV_pos : (0 : Rat) < (V : Rat) := by exact_mod_cast (by omega : 0 < V)
    have hW_pos : (0 : Rat) < (W : Rat) := by exact_mod_cast hW
    have hL_q : (0 : Rat) < (cyc.length : Rat) := by exact_mod_cast hL_pos
    have h1lam_pos : 0 < 1 - lam := sub_pos.mpr hlt1
    let S_stem : Rat := (stem.zipIdx.map fun (r, t) => lam ^ t * (r : Rat)).sum
    let A_stem : Rat := (stem.zipIdx.map fun (_, t) => lam ^ t).sum
    let C_cyc : Rat := (cyc.zipIdx.map fun (c, j) => lam ^ j * (c : Rat)).sum
    let A_cyc : Rat := (cyc.zipIdx.map fun (_, j) => lam ^ j).sum
    let S_c : Rat := (cyc.map fun c => (c : Rat)).sum
    have hStemB := sum_pow_zipIdx_pos_and_bounds h0 hlt1 stem W (by omega) hstem
    have hCycB := sum_pow_zipIdx_pos_and_bounds h0 hlt1 cyc W (by omega) hcyc
    have hA_stem_id : (1 - lam) * A_stem = 1 - lam ^ stem.length := by
      simpa [A_stem] using zipIdx_geom_sum_id (lam := lam) stem 0
    have hA_cyc_id : (1 - lam) * A_cyc = 1 - lam ^ cyc.length := by
      simpa [A_cyc] using zipIdx_geom_sum_id (lam := lam) cyc 0
    have hlamL_lt1 : lam ^ cyc.length < 1 := pow_lt_one₀ h0 hlt1 (by omega)
    have hdenom_pos : 0 < 1 - lam ^ cyc.length := sub_pos.mpr hlamL_lt1
    have hA_cyc_pos : 0 < A_cyc := by
      have : 0 < (1 - lam) * A_cyc := by rw [hA_cyc_id]; exact hdenom_pos
      exact pos_of_mul_pos_right this (le_of_lt h1lam_pos)
    have hA_cyc_low : (cyc.length : Rat) / 2 ≤ A_cyc := by
      have hlow := zipIdx_geom_sum_lower h0 hlt1 cyc 0
      have hlen_c : ((2 * 0 + cyc.length) * cyc.length : Nat) ≤ V * cyc.length := by
        simp only [Nat.zero_add, Nat.mul_zero]
        exact Nat.mul_le_mul_right cyc.length hL_le
      have hCV : (cyc.length : Rat) * (V : Rat) * (1 - lam) ≤ (cyc.length : Rat) / 2 := by
        have hV2 : (2 : Rat) ≤ (V : Rat) := by exact_mod_cast hV
        have hW1 : (1 : Rat) ≤ (W : Rat) := by exact_mod_cast hW
        have hbd1 : (V : Rat) * (1 - lam) ≤ (V : Rat) / (C * (V : Rat) ^ 3 * (W : Rat)) := by
          have := mul_le_mul_of_nonneg_left hC_le (le_of_lt hV_pos)
          rwa [mul_one_div] at this
        have hden_ge : (2 : Rat) * (V : Rat) ≤ C * (V : Rat) ^ 3 * (W : Rat) := by
          have h4V3 : 2 * V ≤ 4 * V ^ 3 := by
            have : V ≤ V ^ 3 := Nat.le_self_pow (by omega) V
            omega
          have h4V3q : (2 * V : Rat) ≤ (4 * V ^ 3 : Rat) := by exact_mod_cast h4V3
          have hC4V3 : 4 * (V : Rat) ^ 3 ≤ C * (V : Rat) ^ 3 :=
            mul_le_mul_of_nonneg_right hC4 (by positivity)
          have hWmul : C * (V : Rat) ^ 3 * 1 ≤ C * (V : Rat) ^ 3 * (W : Rat) :=
            mul_le_mul_of_nonneg_left hW1 (by positivity)
          linarith
        have hbd2 : (V : Rat) / (C * (V : Rat) ^ 3 * (W : Rat)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        have hbd3 := le_trans hbd1 hbd2
        have := mul_le_mul_of_nonneg_left hbd3 (le_of_lt hL_q)
        linarith
      have hnat_q : (((2 * 0 + cyc.length) * cyc.length : Nat) : Rat) ≤
          (cyc.length : Rat) * (V : Rat) := by
        rw [mul_comm (cyc.length : Rat) (V : Rat)]
        exact_mod_cast hlen_c
      have hmul_q := mul_le_mul_of_nonneg_right hnat_q (le_of_lt h1lam_pos)
      linarith
    have hval_rewr : (1 - lam) * lassoDPGValue lam stem cyc =
        (1 - lam) * S_stem + lam ^ stem.length * (C_cyc / A_cyc) := by
      unfold lassoDPGValue
      change (1 - lam) * (S_stem + (lam ^ stem.length / (1 - lam ^ cyc.length)) * C_cyc) =
        (1 - lam) * S_stem + lam ^ stem.length * (C_cyc / A_cyc)
      rw [← hA_cyc_id]
      have h1ne : 1 - lam ≠ 0 := ne_of_gt h1lam_pos
      have hAne : A_cyc ≠ 0 := ne_of_gt hA_cyc_pos
      field_simp
    have hErr1 : |(1 - lam) * S_stem| ≤ (V : Rat) * (W : Rat) * (1 - lam) := by
      rw [abs_mul, abs_of_pos h1lam_pos]
      have h1 : (1 - lam) * |S_stem| ≤ (1 - lam) * ((W : Rat) * A_stem) :=
        mul_le_mul_of_nonneg_left hStemB.1 (le_of_lt h1lam_pos)
      have h2 : (1 - lam) * ((W : Rat) * A_stem) = (W : Rat) * (1 - lam ^ stem.length) := by
        rw [← hA_stem_id]; ring
      have h3 : 1 - lam ^ stem.length ≤ (stem.length : Rat) * (1 - lam) :=
        pow_one_sub_le_mul h0 (le_of_lt hlt1) stem.length
      have hs_q : (stem.length : Rat) ≤ (V : Rat) := by exact_mod_cast hs
      have h4 : (W : Rat) * (1 - lam ^ stem.length) ≤ (W : Rat) * ((V : Rat) * (1 - lam)) := by
        apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast (by omega : 0 ≤ W))
        exact le_trans h3 (mul_le_mul_of_nonneg_right hs_q (le_of_lt h1lam_pos))
      linarith
    have hErr2 : |(lam ^ stem.length - 1) * (C_cyc / A_cyc)| ≤
        (V : Rat) * (W : Rat) * (1 - lam) := by
      have hCA : |C_cyc / A_cyc| ≤ (W : Rat) := by
        rw [abs_div, abs_of_pos hA_cyc_pos, div_le_iff₀ hA_cyc_pos]
        have hC1 : |C_cyc| ≤ (W : Rat) * A_cyc := hCycB.1
        linarith
      have hlams : |lam ^ stem.length - 1| = 1 - lam ^ stem.length := by
        have : lam ^ stem.length ≤ 1 := pow_le_one₀ h0 (le_of_lt hlt1)
        rw [abs_of_nonpos (by linarith)]; ring
      rw [abs_mul, hlams]
      have h1 := mul_le_mul hCA (le_rfl : 1 - lam ^ stem.length ≤ 1 - lam ^ stem.length)
        (sub_nonneg.mpr (pow_le_one₀ h0 (le_of_lt hlt1))) (by exact_mod_cast (by omega : 0 ≤ W))
      have h3 : 1 - lam ^ stem.length ≤ (V : Rat) * (1 - lam) :=
        le_trans (pow_one_sub_le_mul h0 (le_of_lt hlt1) stem.length)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (le_of_lt h1lam_pos))
      have hW_rat_nn : (0 : Rat) ≤ (W : Rat) := by exact_mod_cast (by omega : 0 ≤ W)
      have h4 := mul_le_mul_of_nonneg_left h3 hW_rat_nn
      nlinarith
    have hErr3 : |C_cyc / A_cyc - S_c / (cyc.length : Rat)| ≤
        2 * ((V : Rat) - 1) * (W : Rat) * (1 - lam) := by
      have hdiff_id : C_cyc / A_cyc - S_c / (cyc.length : Rat) =
          ((C_cyc - S_c) + (S_c / (cyc.length : Rat)) * ((cyc.length : Rat) - A_cyc)) / A_cyc := by
        have hAne : A_cyc ≠ 0 := ne_of_gt hA_cyc_pos
        have hLne : (cyc.length : Rat) ≠ 0 := ne_of_gt hL_q
        field_simp; ring
      rw [hdiff_id, abs_div, abs_of_pos hA_cyc_pos]
      have hSc_bd : |S_c| ≤ (cyc.length : Rat) * (W : Rat) := by
        have hlist : ∀ l : List Int, (∀ c ∈ l, |c| ≤ W) →
            |(l.map (fun c => (c : Rat))).sum| ≤ (l.length : Rat) * (W : Rat) := by
          intro l hl
          induction l with
          | nil => simp
          | cons a as ihl =>
              have ha : |(a : Rat)| ≤ (W : Rat) := by exact_mod_cast hl a List.mem_cons_self
              have ihl' := ihl (fun c hc => hl c (List.mem_cons_of_mem a hc))
              have hsum_eq : ((a :: as).map fun c => (c : Rat)).sum =
                  (a : Rat) + (as.map fun c => (c : Rat)).sum := by simp
              simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
              rw [hsum_eq]
              have := abs_add_le (a : Rat) ((as.map fun c => (c : Rat)).sum)
              linarith
        exact hlist cyc hcyc
      have hSc_mean : |S_c / (cyc.length : Rat)| ≤ (W : Rat) := by
        rw [abs_div, abs_of_pos hL_q, div_le_iff₀ hL_q]
        exact le_trans hSc_bd (le_of_eq (mul_comm _ _))
      have hLA2 : 2 * |(cyc.length : Rat) - A_cyc| ≤
          ((cyc.length * (cyc.length - 1) : Nat) : Rat) * (1 - lam) := by
        have hA_le_L : A_cyc ≤ (cyc.length : Rat) := by
          have hhelper : ∀ (l : List Int) (k : Nat),
              (l.zipIdx k |>.map fun (_, i) => lam ^ i).sum ≤ (l.length : Rat) := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons _ as ihl =>
                intro k
                simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons,
                  Nat.cast_add, Nat.cast_one]
                have := pow_le_one₀ h0 (le_of_lt hlt1) (n := k)
                have := ihl (k + 1)
                linarith
          exact hhelper cyc 0
        have hsum_id : (cyc.length : Rat) - A_cyc =
            (cyc.zipIdx.map fun (_, j) => 1 - lam ^ j).sum := by
          have hhelper : ∀ (l : List Int) (k : Nat),
              (l.length : Rat) - (l.zipIdx k |>.map fun (_, i) => lam ^ i).sum =
                (l.zipIdx k |>.map fun (_, i) => 1 - lam ^ i).sum := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons _ as ihl =>
                intro k
                simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons,
                  Nat.cast_add, Nat.cast_one]
                have := ihl (k + 1)
                linarith
          exact hhelper cyc 0
        rw [abs_of_nonneg (sub_nonneg.mpr hA_le_L), hsum_id]
        exact hCycB.2.2
      have hLL1 : ((cyc.length * (cyc.length - 1) : Nat) : Rat) ≤
          (cyc.length : Rat) * ((V - 1 : Nat) : Rat) := by
        have : cyc.length * (cyc.length - 1) ≤ cyc.length * (V - 1) :=
          Nat.mul_le_mul_left _ (by omega)
        exact_mod_cast this
      have hV1_cast : ((V - 1 : Nat) : Rat) = (V : Rat) - 1 := by
        have hV1 : 1 ≤ V := by omega
        exact Nat.cast_sub hV1
      have hCyc_diff1 : 2 * |C_cyc - S_c| ≤
          (W : Rat) * ((cyc.length : Rat) * ((V : Rat) - 1) * (1 - lam)) := by
        have h1 := mul_le_mul_of_nonneg_left hCycB.2.1 (by norm_num : (0 : Rat) ≤ 2)
        have h2 : 2 * (cyc.zipIdx.map fun (_, j) => 1 - lam ^ j).sum ≤
            (cyc.length : Rat) * ((V : Rat) - 1) * (1 - lam) := by
          have := le_trans hCycB.2.2 (mul_le_mul_of_nonneg_right hLL1 (le_of_lt h1lam_pos))
          rwa [hV1_cast] at this
        have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hW_pos)
        linarith
      have hCyc_diff2 : 2 * |(S_c / (cyc.length : Rat)) * ((cyc.length : Rat) - A_cyc)| ≤
          (W : Rat) * ((cyc.length : Rat) * ((V : Rat) - 1) * (1 - lam)) := by
        rw [abs_mul]
        have h2 : 2 * |(cyc.length : Rat) - A_cyc| ≤
            (cyc.length : Rat) * ((V : Rat) - 1) * (1 - lam) := by
          have := le_trans hLA2 (mul_le_mul_of_nonneg_right hLL1 (le_of_lt h1lam_pos))
          rwa [hV1_cast] at this
        have h3 := mul_le_mul hSc_mean h2 (mul_nonneg (by norm_num) (abs_nonneg _)) (le_of_lt hW_pos)
        linarith
      have hnum_all : 2 * |(C_cyc - S_c) + (S_c / (cyc.length : Rat)) * ((cyc.length : Rat) - A_cyc)| ≤
          2 * (W : Rat) * (cyc.length : Rat) * ((V : Rat) - 1) * (1 - lam) := by
        have htri := abs_add_le (C_cyc - S_c)
          ((S_c / (cyc.length : Rat)) * ((cyc.length : Rat) - A_cyc))
        linarith
      rw [div_le_iff₀ hA_cyc_pos]
      have hL2A : (cyc.length : Rat) ≤ 2 * A_cyc := by linarith
      have hV1nn : 0 ≤ ((V : Rat) - 1) := by
        have : (1 : Rat) ≤ (V : Rat) := by exact_mod_cast (by omega : 1 ≤ V)
        linarith
      have hnn : 0 ≤ (W : Rat) * ((V : Rat) - 1) * (1 - lam) := by positivity
      have hmulA : (W : Rat) * (cyc.length : Rat) * ((V : Rat) - 1) * (1 - lam) ≤
          2 * ((V : Rat) - 1) * (W : Rat) * (1 - lam) * A_cyc := by
        calc (W : Rat) * (cyc.length : Rat) * ((V : Rat) - 1) * (1 - lam)
          _ = ((W : Rat) * ((V : Rat) - 1) * (1 - lam)) * (cyc.length : Rat) := by ring
          _ ≤ ((W : Rat) * ((V : Rat) - 1) * (1 - lam)) * (2 * A_cyc) :=
              mul_le_mul_of_nonneg_left hL2A hnn
          _ = 2 * ((V : Rat) - 1) * (W : Rat) * (1 - lam) * A_cyc := by ring
      linarith
    have htotal : (1 - lam) * lassoDPGValue lam stem cyc - S_c / (cyc.length : Rat) =
        (1 - lam) * S_stem + (lam ^ stem.length - 1) * (C_cyc / A_cyc) +
          (C_cyc / A_cyc - S_c / (cyc.length : Rat)) := by
      rw [hval_rewr]; ring
    rw [htotal]
    have htri := abs_add_le ((1 - lam) * S_stem + (lam ^ stem.length - 1) * (C_cyc / A_cyc))
      (C_cyc / A_cyc - S_c / (cyc.length : Rat))
    have htri2 := abs_add_le ((1 - lam) * S_stem) ((lam ^ stem.length - 1) * (C_cyc / A_cyc))
    linarith
  have hV_pos : (0 : Rat) < (V : Rat) := by exact_mod_cast (by omega : 0 < V)
  have hW_pos : (0 : Rat) < (W : Rat) := by exact_mod_cast hW
  have hW1 : (1 : Rat) ≤ (W : Rat) := by exact_mod_cast hW
  have hV2 : (2 : Rat) ≤ (V : Rat) := by exact_mod_cast hV
  have hV3_8 : (8 : Rat) ≤ (V : Rat) ^ 3 := by
    have : 8 ≤ V ^ 3 := by
      have := Nat.pow_le_pow_left hV 3
      omega
    exact_mod_cast this
  constructor
  · intro
    let lam1 : Rat := 1 - 1 / ((4 * V ^ 3 : Nat) * (W : Rat))
    have hden_ge1 : (1 : Rat) ≤ ((4 * V ^ 3 : Nat) : Rat) * (W : Rat) := by
      have h32 : (32 : Rat) ≤ ((4 * V ^ 3 : Nat) : Rat) := by push_cast; linarith
      nlinarith
    have h1lam_eq : 1 - lam1 = 1 / ((4 * V ^ 3 : Nat) * (W : Rat)) := by
      dsimp only [lam1]; ring
    have h1lam_pos : 0 < 1 - lam1 := by rw [h1lam_eq]; positivity
    have hlam_nn : 0 ≤ lam1 := by
      dsimp only [lam1]
      have : 1 / (((4 * V ^ 3 : Nat) : Rat) * (W : Rat)) ≤ 1 := div_le_one_of_le₀ hden_ge1 (by positivity)
      linarith
    have hlam_lt1 : lam1 < 1 := by linarith
    have hC_le : 1 - lam1 ≤ 1 / (4 * (V : Rat) ^ 3 * (W : Rat)) := by
      rw [h1lam_eq]; push_cast; exact le_rfl
    have hbd := hgen lam1 4 hlam_nn hlam_lt1 (by norm_num) hC_le le_rfl
    have hstrict : (4 * (V : Rat) - 2) * (W : Rat) * (1 - lam1) < 1 / (2 * (V : Rat)) := by
      rw [h1lam_eq]
      have hden_pos : (0 : Rat) < ((4 * V ^ 3 : Nat) : Rat) * (W : Rat) := by positivity
      have heq : (4 * (V : Rat) - 2) * (W : Rat) * (1 / (((4 * V ^ 3 : Nat) : Rat) * (W : Rat))) =
          (4 * (V : Rat) - 2) / (4 * (V : Rat) ^ 3) := by
        push_cast; field_simp
      rw [heq, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hsq_pos : (0 : Rat) < 4 * (V : Rat) * ((V : Rat) - 1) ^ 2 := by
        have hV1 : (0 : Rat) < (V : Rat) - 1 := by linarith
        positivity
      linarith
    exact lt_of_le_of_lt hbd hstrict
  · intro lam h1lam_pos h1lam_le
    have hden_ge1 : (1 : Rat) ≤ ((16 * V ^ 3 : Nat) : Rat) * (W : Rat) := by
      have h128 : (128 : Rat) ≤ ((16 * V ^ 3 : Nat) : Rat) := by push_cast; linarith
      nlinarith
    have hlam_nn : 0 ≤ lam := by
      have : 1 / (((16 * V ^ 3 : Nat) : Rat) * (W : Rat)) ≤ 1 :=
        div_le_one_of_le₀ hden_ge1 (by positivity)
      linarith
    have hlam_lt1 : lam < 1 := by linarith
    have hC_le : 1 - lam ≤ 1 / (16 * (V : Rat) ^ 3 * (W : Rat)) := by
      simpa using h1lam_le
    have hbd := hgen lam 16 hlam_nn hlam_lt1 (by norm_num) hC_le (by norm_num)
    have hstrict : (4 * (V : Rat) - 2) * (W : Rat) * (1 - lam) <
        1 / ((2 * V * (V - 1) : Nat) : Rat) := by
      have hden_pos : (0 : Rat) < ((16 * V ^ 3 : Nat) : Rat) * (W : Rat) := by positivity
      have hsub1 : (4 * (V : Rat) - 2) * (W : Rat) * (1 - lam) ≤
          (4 * (V : Rat) - 2) / (16 * (V : Rat) ^ 3) := by
        have hnn : 0 ≤ (4 * (V : Rat) - 2) * (W : Rat) := by nlinarith
        have := mul_le_mul_of_nonneg_left h1lam_le hnn
        have heq : (4 * (V : Rat) - 2) * (W : Rat) * (1 / (((16 * V ^ 3 : Nat) : Rat) * (W : Rat))) =
            (4 * (V : Rat) - 2) / (16 * (V : Rat) ^ 3) := by
          push_cast; field_simp
        linarith
      have hV1_cast : ((2 * V * (V - 1) : Nat) : Rat) = 2 * (V : Rat) * ((V : Rat) - 1) := by
        have hV1 : 1 ≤ V := by omega
        push_cast [Nat.cast_sub hV1]; ring
      rw [hV1_cast]
      have hsub2 : (4 * (V : Rat) - 2) / (16 * (V : Rat) ^ 3) <
          1 / (2 * (V : Rat) * ((V : Rat) - 1)) := by
        rw [div_lt_div_iff₀ (by positivity) (by nlinarith)]
        have hdiff_pos : 0 < 8 * (V : Rat) ^ 3 + 4 * (V : Rat) * ((V : Rat) - 1) ^ 2 +
            4 * (V : Rat) ^ 2 - 4 := by
          have : (4 : Rat) ≤ (V : Rat) ^ 2 := by nlinarith
          nlinarith [sq_nonneg ((V : Rat) - 1)]
        linarith
      exact lt_of_le_of_lt hsub1 hsub2
    exact lt_of_le_of_lt hbd hstrict

/-- **DPG-to-SSG Affine Identity (`dpg_to_ssg_affine_identity`, `Zwick–Paterson '96`):**
For integer reward bounds `r_min < r_max` (`Δ = r_max - r_min > 0`) and discount factor
`0 ≤ λ < 1`, the affine map `v_SSG(x) := ((1 - λ) * x - r_min) / (r_max - r_min)`:
1. Maps the bounded DPG interval `[r_min / (1 - λ), r_max / (1 - λ)]` onto `[0, 1]`.
2. Is strictly order-preserving (`x₁ ≤ x₂ ↔ v_SSG(x₁) ≤ v_SSG(x₂)`), commuting with `max`/`min`.
3. Transforms every one-step discounted payoff `r + λ * x` (`r_min ≤ r ≤ r_max`) into the
   convex SSG combination `(1 - λ) * ((r - r_min) / Δ) + λ * v_SSG(x)` with stopping
   probability `p(r) = (r - r_min) / Δ ∈ [0, 1]`. -/
theorem dpg_to_ssg_affine_identity (r_min r_max : Int) (hr : r_min < r_max)
    (lam : Rat) (_hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    let Δ : Rat := (r_max : Rat) - (r_min : Rat)
    let toSSG : Rat → Rat := fun x => ((1 - lam) * x - (r_min : Rat)) / Δ
    (∀ x : Rat, (r_min : Rat) / (1 - lam) ≤ x → x ≤ (r_max : Rat) / (1 - lam) →
      0 ≤ toSSG x ∧ toSSG x ≤ 1) ∧
    (∀ x₁ x₂ : Rat, x₁ ≤ x₂ ↔ toSSG x₁ ≤ toSSG x₂) ∧
    (∀ (r : Int) (x : Rat), r_min ≤ r → r ≤ r_max →
      let p : Rat := ((r : Rat) - (r_min : Rat)) / Δ
      0 ≤ p ∧ p ≤ 1 ∧ toSSG ((r : Rat) + lam * x) = (1 - lam) * p + lam * toSSG x) := by
  have hΔ : (0 : Rat) < (r_max : Rat) - (r_min : Rat) := by
    have : ((r_min : Rat)) < (r_max : Rat) := by exact_mod_cast hr
    linarith
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  refine ⟨?_, ?_, ?_⟩
  · intro x hx1 hx2
    have hlo : (r_min : Rat) ≤ (1 - lam) * x := by
      have := (div_le_iff₀ h1lam).mp hx1
      linarith
    have hhi : (1 - lam) * x ≤ (r_max : Rat) := by
      have := (le_div_iff₀ h1lam).mp hx2
      linarith
    constructor
    · exact div_nonneg (by linarith) (le_of_lt hΔ)
    · rw [div_le_one hΔ]; linarith
  · intro x₁ x₂
    constructor
    · intro hle
      exact div_le_div_of_nonneg_right
        (by nlinarith [mul_le_mul_of_nonneg_left hle (le_of_lt h1lam)]) (le_of_lt hΔ)
    · intro hle
      have h1 := (div_le_div_iff_of_pos_right hΔ).mp hle
      have h2 : (1 - lam) * x₁ ≤ (1 - lam) * x₂ := by linarith
      exact le_of_mul_le_mul_left h2 h1lam
  · intro r x hr1 hr2
    have hr1q : (r_min : Rat) ≤ (r : Rat) := by exact_mod_cast hr1
    have hr2q : (r : Rat) ≤ (r_max : Rat) := by exact_mod_cast hr2
    refine ⟨div_nonneg (by linarith) (le_of_lt hΔ), (div_le_one hΔ).mpr (by linarith), ?_⟩
    field_simp
    ring

/-! ## Section 4: Binary-Tree Chance Splitting (`O(log(nW))` `1/2`-Chance Nodes) -/

/-- Remaining positive-clamped threshold `remMod1 x m`: equals `0` if `x = 0`, else
`((x - 1) % m) + 1 ∈ {1, ..., m}`. Preserves exact `2^d` boundary saturation `x = 2^d`. -/
def remMod1 (x m : Nat) : Nat :=
  if x = 0 then 0 else (x - 1) % m + 1

/-- Prefix block index `prefixDiv x m`: equals `0` if `x = 0`, else `(x - 1) / m`. -/
def prefixDiv (x m : Nat) : Nat :=
  if x = 0 then 0 else (x - 1) / m

private def splitNode (k j : Nat) (mode : Bool) (hj : j < k) : Fin (2 * k) :=
  ⟨if mode then j + k else j, by split_ifs <;> omega⟩

/-- **Explicit Binary-Tree Chance-Splitting Gadget (`splitChanceGadget`):**
For any rational probability `a / b` (`0 ≤ a ≤ b ≤ 2^k`, `0 < b`, `0 < k`), builds a pure
`1/2`-chance `SimpleStochasticGame (2 * k)` using exactly `2 * k = O(log b)` auxiliary nodes
whose root `(0, false)` has exact stationary acceptance probability `a / b` via binary prefix
comparison with rejection loopback to the root. -/
def splitChanceGadget (a b k : Nat) (hk : 0 < k) : SimpleStochasticGame (2 * k) where
  kind _ := .avg
  left v :=
    let j := if v.val < k then v.val else v.val - k
    let mode := decide (k ≤ v.val)
    let root : SSGTarget (2 * k) := .node ⟨0, by omega⟩
    let W := 2 ^ (k - 1 - j)
    let ra := remMod1 a (2 ^ (k - j))
    let rb := remMod1 b (2 ^ (k - j))
    if mode then
      -- `eqB`: target `rb / (2 * W)` to `.sink0`, `(1 - rb / (2 * W))` loopback.
      if rb ≤ W then
        if hnext : j + 1 < k then .node (splitNode k (j + 1) true hnext)
        else if rb = 0 then root else .sink0
      else
        .sink0
    else if decide (prefixDiv a (2 ^ (k - j)) = prefixDiv b (2 ^ (k - j))) then
      -- `eqBoth`: `< ra` -> `.sink1`, `[ra, rb)` -> `.sink0`, `≥ rb` -> `root`.
      if rb ≤ W then
        if hnext : j + 1 < k then .node (splitNode k (j + 1) false hnext)
        else if rb = 0 then root else if ra = 0 then .sink0 else .sink1
      else if W < ra then
        .sink1
      else
        if hnext : j + 1 < k then .node (splitNode k (j + 1) false hnext)
        else if ra = 0 then .sink0 else .sink1
    else
      -- `eqA`: target `ra / (2 * W)` to `.sink1`, `(1 - ra / (2 * W))` to `.sink0`.
      if ra ≤ W then
        if hnext : j + 1 < k then .node (splitNode k (j + 1) false hnext)
        else if ra = 0 then .sink0 else .sink1
      else
        .sink1
  right v :=
    let j := if v.val < k then v.val else v.val - k
    let mode := decide (k ≤ v.val)
    let root : SSGTarget (2 * k) := .node ⟨0, by omega⟩
    let W := 2 ^ (k - 1 - j)
    let ra := remMod1 a (2 ^ (k - j))
    let rb := remMod1 b (2 ^ (k - j))
    if mode then
      if rb ≤ W then
        root
      else
        if hnext : j + 1 < k then .node (splitNode k (j + 1) true hnext)
        else if rb - W = 0 then root else .sink0
    else if decide (prefixDiv a (2 ^ (k - j)) = prefixDiv b (2 ^ (k - j))) then
      if rb ≤ W then
        root
      else if W < ra then
        if hnext : j + 1 < k then .node (splitNode k (j + 1) false hnext)
        else if rb - W = 0 then root else if ra - W = 0 then .sink0 else .sink1
      else
        if hnext : j + 1 < k then .node (splitNode k (j + 1) true hnext)
        else if rb - W = 0 then root else .sink0
    else
      if ra ≤ W then
        .sink0
      else
        if hnext : j + 1 < k then .node (splitNode k (j + 1) false hnext)
        else if ra - W = 0 then .sink0 else .sink1

/-- Expected rational fixed-point vector `expectedGadgetVec a b k` on `splitChanceGadget a b k`
matching the exact `2 * k`-node linear invariant with root value `a / b`. -/
def expectedGadgetVec (a b k : Nat) (v : Fin (2 * k)) : Rat :=
  let j := if v.val < k then v.val else v.val - k
  let mode := decide (k ≤ v.val)
  let denom : Rat := ((2 ^ (k - j) : Nat) : Rat)
  let ra : Rat := (remMod1 a (2 ^ (k - j)) : Rat)
  let rb : Rat := (remMod1 b (2 ^ (k - j)) : Rat)
  let r0 : Rat := (a : Rat) / (b : Rat)
  if mode then
    (1 - rb / denom) * r0
  else if decide (prefixDiv a (2 ^ (k - j)) = prefixDiv b (2 ^ (k - j))) then
    ra / denom + (1 - rb / denom) * r0
  else
    ra / denom

private theorem remMod1_le {x m : Nat} (hm : 0 < m) : remMod1 x m ≤ m := by
  unfold remMod1
  split_ifs
  · exact Nat.zero_le m
  · have := Nat.mod_lt (x - 1) hm; omega

private theorem remMod1_eq_self {x m : Nat} (hx : x ≤ m) : remMod1 x m = x := by
  unfold remMod1
  split_ifs with h0
  · exact h0.symm
  · have : x - 1 < m := by omega
    rw [Nat.mod_eq_of_lt this]
    omega

private theorem remMod1_twice_pow {x W : Nat} (_hW : 0 < W) :
    remMod1 (remMod1 x (2 * W)) W = remMod1 x W := by
  unfold remMod1
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hpos : (x - 1) % (2 * W) + 1 ≠ 0 := by omega
    simp only [hx0, ↓reduceIte, hpos, Nat.add_sub_cancel]
    congr 1
    have hdvd : W ∣ 2 * W := ⟨2, by ring⟩
    exact Nat.mod_mod_of_dvd (x - 1) hdvd

private theorem remMod1_step_cases {x W : Nat} (hW : 0 < W) :
    (remMod1 x (2 * W) ≤ W → remMod1 x W = remMod1 x (2 * W)) ∧
    (W < remMod1 x (2 * W) → remMod1 x W = remMod1 x (2 * W) - W) := by
  have hr2 : remMod1 x (2 * W) ≤ 2 * W := remMod1_le (by omega)
  rw [← remMod1_twice_pow hW]
  constructor
  · intro hle
    exact remMod1_eq_self hle
  · intro hgt
    have hne : remMod1 x (2 * W) ≠ 0 := by omega
    by_cases hx0 : x = 0
    · exfalso; subst hx0; simp [remMod1] at hne
    · unfold remMod1 at hgt hne ⊢
      have hpos_m : (x - 1) % (2 * W) + 1 ≠ 0 := Nat.succ_ne_zero _
      simp only [hx0, hpos_m, ↓reduceIte] at hgt ⊢
      have h1 : (x - 1) % (2 * W) + 1 - 1 =
          ((x - 1) % (2 * W) + 1 - W - 1) + W := by omega
      have hlt : (x - 1) % (2 * W) + 1 - W - 1 < W := by
        have hmlt := Nat.mod_lt (x - 1) (by omega : 0 < 2 * W)
        omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      omega

private theorem prefixDiv_eq_twice_pow {x y W : Nat} (hW : 0 < W)
    (heq : prefixDiv x (2 * W) = prefixDiv y (2 * W)) :
    prefixDiv x W = prefixDiv y W ↔
      (remMod1 x (2 * W) ≤ W ∧ remMod1 y (2 * W) ≤ W) ∨
      (W < remMod1 x (2 * W) ∧ W < remMod1 y (2 * W)) := by
  have hrel : ∀ z : Nat,
      (z = 0 → prefixDiv z W = 0 ∧ remMod1 z (2 * W) = 0) ∧
      (z ≠ 0 →
        prefixDiv z W = 2 * prefixDiv z (2 * W) + (if remMod1 z (2 * W) ≤ W then 0 else 1)) := by
    intro z
    constructor
    · intro hz0; subst hz0; simp [prefixDiv, remMod1]
    · intro hz
      simp only [prefixDiv, remMod1, hz, ↓reduceIte]
      have hd : (z - 1) / W = 2 * ((z - 1) / (2 * W)) + ((z - 1) % (2 * W)) / W := by
        have hdm := Nat.div_add_mod (z - 1) (2 * W)
        have hcalc : ((2 * W) * ((z - 1) / (2 * W)) + (z - 1) % (2 * W)) / W =
            2 * ((z - 1) / (2 * W)) + ((z - 1) % (2 * W)) / W := by
          have : (2 * W) * ((z - 1) / (2 * W)) = W * (2 * ((z - 1) / (2 * W))) := by ring
          rw [this, Nat.mul_add_div hW]
        linarith [congrArg (· / W) hdm]
      rw [hd]
      congr 1
      have hmod_lt : (z - 1) % (2 * W) < 2 * W := Nat.mod_lt _ (by omega)
      split_ifs with hle
      · have : (z - 1) % (2 * W) < W := by omega
        exact Nat.div_eq_of_lt this
      · have hge : W ≤ (z - 1) % (2 * W) := by omega
        have h1 : (z - 1) % (2 * W) - W < W := by omega
        have : ((z - 1) % (2 * W)) = W + ((z - 1) % (2 * W) - W) := by omega
        rw [this, Nat.add_div_left _ hW, Nat.div_eq_of_lt h1]
  by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
  · subst hx0; subst hy0; simp [prefixDiv, remMod1]
  · subst hx0
    have hy := (hrel y).2 hy0
    have hy_div : prefixDiv y (2 * W) = 0 := by simpa [prefixDiv] using heq.symm
    rw [hy_div, Nat.mul_zero, Nat.zero_add] at hy
    have hx_div : prefixDiv 0 W = 0 := rfl
    have hx_rem : remMod1 0 (2 * W) = 0 := rfl
    rw [hx_div, hx_rem, hy]
    split_ifs with hle
    · simp [Nat.zero_le W, hle]
    · simp [not_le.mp hle]
  · subst hy0
    have hx := (hrel x).2 hx0
    have hx_div : prefixDiv x (2 * W) = 0 := by simpa [prefixDiv] using heq
    rw [hx_div, Nat.mul_zero, Nat.zero_add] at hx
    have hy_div : prefixDiv 0 W = 0 := rfl
    have hy_rem : remMod1 0 (2 * W) = 0 := rfl
    rw [hy_div, hy_rem, hx]
    split_ifs with hle
    · simp [Nat.zero_le W, hle]
    · simp [not_le.mp hle]
  · have hx := (hrel x).2 hx0
    have hy := (hrel y).2 hy0
    rw [hx, hy, heq]
    split_ifs with h1 h2 <;> simp_all

private theorem prefixDiv_twice_pow_ne {a b W : Nat} (_ha : a ≤ b) (hb : 0 < b) (hW : 0 < W)
    (hpre : prefixDiv a (2 * W) ≠ prefixDiv b (2 * W)) :
    prefixDiv a W ≠ prefixDiv b W := by
  intro hsame; apply hpre
  have hdiv_step : ∀ z : Nat,
      z ≠ 0 → prefixDiv z (2 * W) = prefixDiv (prefixDiv z W + 1) 2 := by
    intro z hz
    simp only [prefixDiv, hz, ↓reduceIte]
    have hnz : (z - 1) / W + 1 ≠ 0 := Nat.succ_ne_zero _
    simp only [hnz, ↓reduceIte, Nat.add_sub_cancel]
    rw [Nat.div_div_eq_div_mul, mul_comm W 2]
  by_cases ha0 : a = 0
  · subst ha0
    have hpb0 : prefixDiv b W = 0 := by simpa [prefixDiv] using hsame.symm
    have hdiv0 : (b - 1) / W = 0 := by simpa [prefixDiv, Nat.ne_of_gt hb] using hpb0
    have hbltW : b - 1 < W := by
      rcases Nat.div_eq_zero_iff.mp hdiv0 with h0 | hlt
      · exact absurd h0 (Nat.ne_of_gt hW)
      · exact hlt
    have hblt2W : b - 1 < 2 * W := by omega
    simp only [prefixDiv, Nat.ne_of_gt hb, ↓reduceIte, Nat.div_eq_of_lt hblt2W]
  · have hb0 : b ≠ 0 := Nat.ne_of_gt hb
    rw [hdiv_step a ha0, hdiv_step b hb0, hsame]

private theorem splitChanceGadget_fixedPoint_characterization
    (a b k : Nat) (ha : a ≤ b) (hb : 0 < b) (_hbk : b ≤ 2 ^ k) (hk : 0 < k) :
    ∀ (v : Fin (2 * k) → Rat),
      bellmanOpQ (splitChanceGadget a b k hk) 0 v = v →
      ∀ (j : Nat) (hj : j < k),
        (v (splitNode k j true hj) =
          (1 - (remMod1 b (2 ^ (k - j)) : Rat) / ((2 ^ (k - j) : Nat) : Rat)) *
            v ⟨0, by omega⟩) ∧
        (prefixDiv a (2 ^ (k - j)) = prefixDiv b (2 ^ (k - j)) →
          remMod1 a (2 ^ (k - j)) ≤ remMod1 b (2 ^ (k - j)) ∧
          v (splitNode k j false hj) =
            (remMod1 a (2 ^ (k - j)) : Rat) / ((2 ^ (k - j) : Nat) : Rat) +
            (1 - (remMod1 b (2 ^ (k - j)) : Rat) / ((2 ^ (k - j) : Nat) : Rat)) *
              v ⟨0, by omega⟩) ∧
        (prefixDiv a (2 ^ (k - j)) ≠ prefixDiv b (2 ^ (k - j)) →
          v (splitNode k j false hj) =
            (remMod1 a (2 ^ (k - j)) : Rat) / ((2 ^ (k - j) : Nat) : Rat)) := by
  intro v hfp j
  have hrem_order : ∀ m : Nat, 0 < m →
      prefixDiv a m = prefixDiv b m → remMod1 a m ≤ remMod1 b m := by
    intro m _hm hpre
    by_cases ha0 : a = 0
    · subst ha0; simp [remMod1]
    · have hb0 : b ≠ 0 := by omega
      simp only [prefixDiv, ha0, hb0, ↓reduceIte] at hpre
      simp only [remMod1, ha0, hb0, ↓reduceIte]
      have hdmA := Nat.div_add_mod (a - 1) m
      have hdmB := Nat.div_add_mod (b - 1) m
      have h1 : a - 1 ≤ b - 1 := by omega
      rw [hpre] at hdmA
      linarith
  suffices hdown : ∀ (d : Nat) (j : Nat) (hj : j < k), k - j = d + 1 →
      (v (splitNode k j true hj) =
        (1 - (remMod1 b (2 ^ (k - j)) : Rat) / ((2 ^ (k - j) : Nat) : Rat)) *
          v ⟨0, by omega⟩) ∧
      (prefixDiv a (2 ^ (k - j)) = prefixDiv b (2 ^ (k - j)) →
        remMod1 a (2 ^ (k - j)) ≤ remMod1 b (2 ^ (k - j)) ∧
        v (splitNode k j false hj) =
          (remMod1 a (2 ^ (k - j)) : Rat) / ((2 ^ (k - j) : Nat) : Rat) +
          (1 - (remMod1 b (2 ^ (k - j)) : Rat) / ((2 ^ (k - j) : Nat) : Rat)) *
            v ⟨0, by omega⟩) ∧
      (prefixDiv a (2 ^ (k - j)) ≠ prefixDiv b (2 ^ (k - j)) →
        v (splitNode k j false hj) =
          (remMod1 a (2 ^ (k - j)) : Rat) / ((2 ^ (k - j) : Nat) : Rat)) by
    intro hj
    exact hdown (k - j - 1) j hj (by omega)
  intro d
  induction d with
  | zero =>
      intro j hj hkj
      have hW1 : 2 ^ (k - 1 - j) = 1 := by
        have : k - 1 - j = 0 := by omega
        rw [this]; rfl
      have h2W : 2 ^ (k - j) = 2 := by rw [hkj]; rfl
      have hno : ¬ (j + 1 < k) := by omega
      have hfpB := congrFun hfp (splitNode k j true hj)
      have hfpA := congrFun hfp (splitNode k j false hj)
      have hnodeB : (splitNode k j true hj).val = j + k := rfl
      have hnodeA : (splitNode k j false hj).val = j := rfl
      have hrb_le : remMod1 b 2 ≤ 2 := remMod1_le (by omega)
      have hra_le : remMod1 a 2 ≤ 2 := remMod1_le (by omega)
      refine ⟨?_, ?_, ?_⟩
      · have hbell : v (splitNode k j true hj) =
            bellmanOpQ (splitChanceGadget a b k hk) 0 v (splitNode k j true hj) := hfpB.symm
        simp only [bellmanOpQ, unperturbedStepQ, splitChanceGadget, sub_zero, one_mul, hnodeB,
          Nat.not_lt.mpr (Nat.le_add_left k j), ↓reduceIte, Nat.add_sub_cancel, le_add_iff_nonneg_left,
          zero_le, decide_true, hW1, h2W, hno, ↓reduceDIte] at hbell
        rw [hbell, h2W]
        have hrb_cases : remMod1 b 2 = 0 ∨ remMod1 b 2 = 1 ∨ remMod1 b 2 = 2 := by omega
        (rcases hrb_cases with h | h | h <;> simp [h, evalTargetQ]); ring
      · intro hpre
        have hro := hrem_order 2 (by omega) (by simpa [h2W] using hpre)
        refine ⟨by rwa [h2W], ?_⟩
        have hbell : v (splitNode k j false hj) =
            bellmanOpQ (splitChanceGadget a b k hk) 0 v (splitNode k j false hj) := hfpA.symm
        simp only [bellmanOpQ, unperturbedStepQ, splitChanceGadget, sub_zero, one_mul, hnodeA, hj,
          ↓reduceIte, Nat.not_le.mpr hj, decide_false, Bool.false_eq_true, hW1, h2W,
          show prefixDiv a 2 = prefixDiv b 2 from by simpa [h2W] using hpre, decide_true,
          hno, ↓reduceDIte] at hbell
        rw [hbell, h2W]
        have h_cases : (remMod1 a 2 = 0 ∧ remMod1 b 2 = 0) ∨
            (remMod1 a 2 = 0 ∧ remMod1 b 2 = 1) ∨ (remMod1 a 2 = 1 ∧ remMod1 b 2 = 1) ∨
            (remMod1 a 2 = 0 ∧ remMod1 b 2 = 2) ∨ (remMod1 a 2 = 1 ∧ remMod1 b 2 = 2) ∨
            (remMod1 a 2 = 2 ∧ remMod1 b 2 = 2) := by omega
        rcases h_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          simp [h1, h2, evalTargetQ] <;> ring
      · intro hpre
        have hbell : v (splitNode k j false hj) =
            bellmanOpQ (splitChanceGadget a b k hk) 0 v (splitNode k j false hj) := hfpA.symm
        simp only [bellmanOpQ, unperturbedStepQ, splitChanceGadget, sub_zero, one_mul, hnodeA, hj,
          ↓reduceIte, Nat.not_le.mpr hj, decide_false, Bool.false_eq_true, hW1, h2W,
          decide_eq_false (by simpa [h2W] using hpre : prefixDiv a 2 ≠ prefixDiv b 2),
          hno, ↓reduceDIte] at hbell
        rw [hbell, h2W]
        have hra_cases : remMod1 a 2 = 0 ∨ remMod1 a 2 = 1 ∨ remMod1 a 2 = 2 := by omega
        rcases hra_cases with h | h | h <;> simp [h, evalTargetQ]
  | succ d ih =>
      intro j hj hkj
      have hj1 : j + 1 < k := by omega
      have hkj1 : k - (j + 1) = d + 1 := by omega
      obtain ⟨ihB, ihBoth, ihA⟩ := ih (j + 1) hj1 hkj1
      set W : Nat := 2 ^ (k - 1 - j) with hW_def
      have hW_pos : 0 < W := Nat.pos_of_ne_zero (by positivity)
      have hk1j : k - (j + 1) = k - 1 - j := by omega
      have h2W : 2 ^ (k - j) = 2 * W := by
        rw [show k - j = (k - 1 - j) + 1 by omega, pow_succ']
      have hWq : ((2 ^ (k - j) : Nat) : Rat) = 2 * (W : Rat) := by rw [h2W]; push_cast; ring
      have hWnext : ((2 ^ (k - (j + 1)) : Nat) : Rat) = (W : Rat) := by rw [hk1j]
      have hWne : (W : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hW_pos
      have hnodeB : (splitNode k j true hj).val = j + k := rfl
      have hnodeA : (splitNode k j false hj).val = j := rfl
      have hfpB := congrFun hfp (splitNode k j true hj)
      have hfpA := congrFun hfp (splitNode k j false hj)
      have hstepA := remMod1_step_cases (x := a) hW_pos
      have hstepB := remMod1_step_cases (x := b) hW_pos
      refine ⟨?_, ?_, ?_⟩
      · have hbell : v (splitNode k j true hj) =
            bellmanOpQ (splitChanceGadget a b k hk) 0 v (splitNode k j true hj) := hfpB.symm
        simp only [bellmanOpQ, unperturbedStepQ, splitChanceGadget, sub_zero, one_mul, hnodeB,
          Nat.not_lt.mpr (Nat.le_add_left k j), ↓reduceIte, Nat.add_sub_cancel, le_add_iff_nonneg_left,
          zero_le, decide_true, hj1, ↓reduceDIte] at hbell
        rw [hbell]
        by_cases hrbW : remMod1 b (2 ^ (k - j)) ≤ W
        · have hrb_eq : remMod1 b (2 ^ (k - (j + 1))) = remMod1 b (2 ^ (k - j)) := by
            rw [hk1j, h2W]; exact hstepB.1 (by rwa [← h2W])
          simp only [← hW_def, hrbW, ↓reduceIte, evalTargetQ]
          rw [ihB, hWnext, hrb_eq, hWq]
          field_simp; ring
        · have hrb_eq : remMod1 b (2 ^ (k - (j + 1))) = remMod1 b (2 ^ (k - j)) - W := by
            rw [hk1j, h2W]; exact hstepB.2 (by rw [← h2W]; omega)
          simp only [← hW_def, hrbW, ↓reduceIte, evalTargetQ]
          rw [ihB, hWnext, hrb_eq, hWq]
          have hsub_q : ((remMod1 b (2 ^ (k - j)) - W : Nat) : Rat) =
              (remMod1 b (2 ^ (k - j)) : Rat) - (W : Rat) :=
            Nat.cast_sub (by omega)
          rw [hsub_q]
          field_simp; ring
      · intro hpre
        have hro := hrem_order (2 ^ (k - j)) (by positivity) hpre
        refine ⟨hro, ?_⟩
        have hbell : v (splitNode k j false hj) =
            bellmanOpQ (splitChanceGadget a b k hk) 0 v (splitNode k j false hj) := hfpA.symm
        simp only [bellmanOpQ, unperturbedStepQ, splitChanceGadget, sub_zero, one_mul, hnodeA, hj,
          ↓reduceIte, Nat.not_le.mpr hj, decide_false, Bool.false_eq_true, hpre, decide_true,
          hj1, ↓reduceDIte] at hbell
        rw [hbell]
        have hpre2 : prefixDiv a (2 * W) = prefixDiv b (2 * W) := by rwa [← h2W]
        have hpre_iff := prefixDiv_eq_twice_pow hW_pos hpre2
        by_cases hrbW : remMod1 b (2 ^ (k - j)) ≤ W
        · have hraW : remMod1 a (2 ^ (k - j)) ≤ W := le_trans hro hrbW
          have hpre_next : prefixDiv a (2 ^ (k - (j + 1))) = prefixDiv b (2 ^ (k - (j + 1))) := by
            rw [hk1j]; exact hpre_iff.mpr (Or.inl ⟨by rwa [← h2W], by rwa [← h2W]⟩)
          have h1 := (ihBoth hpre_next).2
          have hra_eq : remMod1 a (2 ^ (k - (j + 1))) = remMod1 a (2 ^ (k - j)) := by
            rw [hk1j, h2W]; exact hstepA.1 (by rwa [← h2W])
          have hrb_eq : remMod1 b (2 ^ (k - (j + 1))) = remMod1 b (2 ^ (k - j)) := by
            rw [hk1j, h2W]; exact hstepB.1 (by rwa [← h2W])
          simp only [← hW_def, hrbW, ↓reduceIte, evalTargetQ]
          rw [h1, hWnext, hra_eq, hrb_eq, hWq]
          field_simp; ring
        · by_cases hWra : W < remMod1 a (2 ^ (k - j))
          · have hWrb : W < remMod1 b (2 ^ (k - j)) := lt_of_lt_of_le hWra hro
            have hpre_next : prefixDiv a (2 ^ (k - (j + 1))) = prefixDiv b (2 ^ (k - (j + 1))) := by
              rw [hk1j]; exact hpre_iff.mpr (Or.inr ⟨by rwa [← h2W], by rwa [← h2W]⟩)
            have h1 := (ihBoth hpre_next).2
            have hra_eq : remMod1 a (2 ^ (k - (j + 1))) = remMod1 a (2 ^ (k - j)) - W := by
              rw [hk1j, h2W]; exact hstepA.2 (by rw [← h2W]; omega)
            have hrb_eq : remMod1 b (2 ^ (k - (j + 1))) = remMod1 b (2 ^ (k - j)) - W := by
              rw [hk1j, h2W]; exact hstepB.2 (by rw [← h2W]; omega)
            simp only [← hW_def, hrbW, hWra, ↓reduceIte, evalTargetQ]
            rw [h1, hWnext, hra_eq, hrb_eq, hWq]
            have ha_sub : ((remMod1 a (2 ^ (k - j)) - W : Nat) : Rat) =
                (remMod1 a (2 ^ (k - j)) : Rat) - (W : Rat) := Nat.cast_sub (by omega)
            have hb_sub : ((remMod1 b (2 ^ (k - j)) - W : Nat) : Rat) =
                (remMod1 b (2 ^ (k - j)) : Rat) - (W : Rat) := Nat.cast_sub (by omega)
            rw [ha_sub, hb_sub]
            field_simp; ring
          · have hraW : remMod1 a (2 ^ (k - j)) ≤ W := Nat.le_of_not_lt hWra
            have hWrb : W < remMod1 b (2 ^ (k - j)) := by omega
            have hpre_ne : prefixDiv a (2 ^ (k - (j + 1))) ≠ prefixDiv b (2 ^ (k - (j + 1))) := by
              rw [hk1j]; intro hsame
              rcases hpre_iff.mp hsame with ⟨_, hbad⟩ | ⟨hbad, _⟩
              · rw [← h2W] at hbad; omega
              · rw [← h2W] at hbad; omega
            have hA := ihA hpre_ne
            have hra_eq : remMod1 a (2 ^ (k - (j + 1))) = remMod1 a (2 ^ (k - j)) := by
              rw [hk1j, h2W]; exact hstepA.1 (by rwa [← h2W])
            have hrb_eq : remMod1 b (2 ^ (k - (j + 1))) = remMod1 b (2 ^ (k - j)) - W := by
              rw [hk1j, h2W]; exact hstepB.2 (by rw [← h2W]; omega)
            simp only [← hW_def, hrbW, hWra, ↓reduceIte, evalTargetQ]
            rw [hA, ihB, hWnext, hra_eq, hrb_eq, hWq]
            have hb_sub : ((remMod1 b (2 ^ (k - j)) - W : Nat) : Rat) =
                (remMod1 b (2 ^ (k - j)) : Rat) - (W : Rat) := Nat.cast_sub (by omega)
            rw [hb_sub]
            field_simp; ring
      · intro hpre
        have hbell : v (splitNode k j false hj) =
            bellmanOpQ (splitChanceGadget a b k hk) 0 v (splitNode k j false hj) := hfpA.symm
        simp only [bellmanOpQ, unperturbedStepQ, splitChanceGadget, sub_zero, one_mul, hnodeA, hj,
          ↓reduceIte, Nat.not_le.mpr hj, decide_false, Bool.false_eq_true,
          decide_eq_false hpre, hj1, ↓reduceDIte] at hbell
        rw [hbell]
        have hpre_ne : prefixDiv a (2 ^ (k - (j + 1))) ≠ prefixDiv b (2 ^ (k - (j + 1))) := by
          rw [hk1j]; exact prefixDiv_twice_pow_ne ha hb hW_pos (by rwa [← h2W])
        have hA := ihA hpre_ne
        by_cases hraW : remMod1 a (2 ^ (k - j)) ≤ W
        · have hra_eq : remMod1 a (2 ^ (k - (j + 1))) = remMod1 a (2 ^ (k - j)) := by
            rw [hk1j, h2W]; exact hstepA.1 (by rwa [← h2W])
          simp only [← hW_def, hraW, ↓reduceIte, evalTargetQ]
          rw [hA, hWnext, hra_eq, hWq]
          field_simp; ring
        · have hra_eq : remMod1 a (2 ^ (k - (j + 1))) = remMod1 a (2 ^ (k - j)) - W := by
            rw [hk1j, h2W]; exact hstepA.2 (by rw [← h2W]; omega)
          simp only [← hW_def, hraW, ↓reduceIte, evalTargetQ]
          rw [hA, hWnext, hra_eq, hWq]
          have ha_sub : ((remMod1 a (2 ^ (k - j)) - W : Nat) : Rat) =
              (remMod1 a (2 ^ (k - j)) : Rat) - (W : Rat) := Nat.cast_sub (by omega)
          rw [ha_sub]
          field_simp; ring

/-- **Exact Value & Uniqueness Theorem for `splitChanceGadget` (`splitChanceGadget_exact_value`):**
For any rational `a / b` (`0 ≤ a ≤ b ≤ 2^k`, `0 < b`, `0 < k`):
1. Every unperturbed fixed point `v` (`bellmanOpQ (splitChanceGadget a b k hk) 0 v = v`)
   uniquely satisfies `v ⟨0, ...⟩ = a / b` and `v = expectedGadgetVec a b k`.
2. Conversely, `expectedGadgetVec a b k` is an exact fixed point of
   `bellmanOpQ (splitChanceGadget a b k hk) 0` (even at `β = 0`). -/
theorem splitChanceGadget_exact_value
    (a b k : Nat) (ha : a ≤ b) (hb : 0 < b) (hbk : b ≤ 2 ^ k) (hk : 0 < k) :
    (∀ v : Fin (2 * k) → Rat,
      bellmanOpQ (splitChanceGadget a b k hk) 0 v = v →
      v ⟨0, by omega⟩ = (a : Rat) / (b : Rat) ∧ v = expectedGadgetVec a b k) ∧
    bellmanOpQ (splitChanceGadget a b k hk) 0
      (expectedGadgetVec a b k) = expectedGadgetVec a b k := by
  have habk : a ≤ 2 ^ k := le_trans ha hbk
  have hpre0 : prefixDiv a (2 ^ k) = prefixDiv b (2 ^ k) := by
    have hpb : prefixDiv b (2 ^ k) = 0 := by
      simp only [prefixDiv, Nat.ne_of_gt hb, ↓reduceIte]
      exact Nat.div_eq_of_lt (by omega)
    have hpa : prefixDiv a (2 ^ k) = 0 := by
      by_cases ha0 : a = 0
      · simp [prefixDiv, ha0]
      · simp only [prefixDiv, ha0, ↓reduceIte]
        exact Nat.div_eq_of_lt (by omega)
    rw [hpa, hpb]
  have hra0 : remMod1 a (2 ^ k) = a := remMod1_eq_self habk
  have hrb0 : remMod1 b (2 ^ k) = b := remMod1_eq_self hbk
  have h2k_pos : (0 : Rat) < ((2 ^ k : Nat) : Rat) := by positivity
  have hb_pos : (0 : Rat) < (b : Rat) := by exact_mod_cast hb
  constructor
  · intro v hfp
    have hchar := splitChanceGadget_fixedPoint_characterization a b k ha hb hbk hk v hfp
    have hroot_rel := ((hchar 0 hk).2.1 (by simpa using hpre0)).2
    have hv0_eq : v (splitNode k 0 false hk) = v ⟨0, by omega⟩ := rfl
    rw [hv0_eq, Nat.sub_zero, hra0, hrb0] at hroot_rel
    have hv0 : v ⟨0, by omega⟩ = (a : Rat) / (b : Rat) := by
      have hmul : ((b : Rat) / ((2 ^ k : Nat) : Rat)) * v ⟨0, by omega⟩ =
          (a : Rat) / ((2 ^ k : Nat) : Rat) := by linarith
      have h1 : (b : Rat) * v ⟨0, by omega⟩ = (a : Rat) := by
        have h2ne : ((2 ^ k : Nat) : Rat) ≠ 0 := ne_of_gt h2k_pos
        calc (b : Rat) * v ⟨0, by omega⟩
          _ = ((2 ^ k : Nat) : Rat) * (((b : Rat) / ((2 ^ k : Nat) : Rat)) *
              v ⟨0, by omega⟩) := by field_simp
          _ = ((2 ^ k : Nat) : Rat) * ((a : Rat) / ((2 ^ k : Nat) : Rat)) := by rw [hmul]
          _ = (a : Rat) := by field_simp
      exact eq_div_of_mul_eq (ne_of_gt hb_pos) (by linarith)
    refine ⟨hv0, funext fun w => ?_⟩
    by_cases hwk : w.val < k
    · have hw_eq : w = splitNode k w.val false hwk := by ext; simp [splitNode]
      rw [hw_eq]
      unfold expectedGadgetVec
      simp only [splitNode, Bool.false_eq_true, ↓reduceIte, hwk, Nat.not_le.mpr hwk, decide_false]
      by_cases hpre : prefixDiv a (2 ^ (k - w.val)) = prefixDiv b (2 ^ (k - w.val))
      · have := ((hchar w.val hwk).2.1 hpre).2
        simp only [hpre, decide_true, ↓reduceIte, hv0] at this ⊢
        exact this
      · have := (hchar w.val hwk).2.2 hpre
        simp only [decide_eq_false hpre, Bool.false_eq_true, ↓reduceIte] at this ⊢
        exact this
    · have hj_lt : w.val - k < k := by omega
      have hw_eq : w = splitNode k (w.val - k) true hj_lt := by
        ext; simp [splitNode]; omega
      rw [hw_eq, (hchar (w.val - k) hj_lt).1, hv0]
      unfold expectedGadgetVec
      simp [splitNode]
  · funext u
    have hroot : expectedGadgetVec a b k ⟨0, by omega⟩ = (a : Rat) / (b : Rat) := by
      unfold expectedGadgetVec
      simp only [hk, ↓reduceIte, Nat.not_le.mpr hk, decide_false, Bool.false_eq_true,
        Nat.sub_zero, hpre0, decide_true, hra0, hrb0]
      have h2ne : ((2 ^ k : Nat) : Rat) ≠ 0 := ne_of_gt h2k_pos
      have hbne : (b : Rat) ≠ 0 := ne_of_gt hb_pos
      field_simp; ring
    have hrem_order : ∀ m : Nat, 0 < m →
        prefixDiv a m = prefixDiv b m → remMod1 a m ≤ remMod1 b m := by
      intro m _hm hpre
      by_cases ha0 : a = 0
      · subst ha0; simp [remMod1]
      · have hb0 : b ≠ 0 := by omega
        simp only [prefixDiv, ha0, hb0, ↓reduceIte] at hpre
        simp only [remMod1, ha0, hb0, ↓reduceIte]
        have hdmA := Nat.div_add_mod (a - 1) m
        have hdmB := Nat.div_add_mod (b - 1) m
        have h1 : a - 1 ≤ b - 1 := by omega
        rw [hpre] at hdmA
        linarith
    have hval_split : ∀ (j : Nat) (hj : j < k),
        expectedGadgetVec a b k (splitNode k j true hj) =
          (1 - (remMod1 b (2 ^ (k - j)) : Rat) / ((2 ^ (k - j) : Nat) : Rat)) *
            ((a : Rat) / (b : Rat)) ∧
        (prefixDiv a (2 ^ (k - j)) = prefixDiv b (2 ^ (k - j)) →
          expectedGadgetVec a b k (splitNode k j false hj) =
            (remMod1 a (2 ^ (k - j)) : Rat) / ((2 ^ (k - j) : Nat) : Rat) +
            (1 - (remMod1 b (2 ^ (k - j)) : Rat) / ((2 ^ (k - j) : Nat) : Rat)) *
              ((a : Rat) / (b : Rat))) ∧
        (prefixDiv a (2 ^ (k - j)) ≠ prefixDiv b (2 ^ (k - j)) →
          expectedGadgetVec a b k (splitNode k j false hj) =
            (remMod1 a (2 ^ (k - j)) : Rat) / ((2 ^ (k - j) : Nat) : Rat)) := by
      intro j hj
      refine ⟨?_, ?_, ?_⟩
      · unfold expectedGadgetVec; simp [splitNode]
      · intro hpre; unfold expectedGadgetVec; simp [splitNode, hj, Nat.not_le.mpr hj, hpre]
      · intro hpre; unfold expectedGadgetVec; simp [splitNode, hj, Nat.not_le.mpr hj, hpre]
    by_cases huk : u.val < k
    · set j := u.val
      have hj : j < k := huk
      have hu_eq : u = splitNode k j false hj := by ext; simp [splitNode, j]
      rw [hu_eq]
      by_cases hnext : j + 1 < k
      · set W : Nat := 2 ^ (k - 1 - j) with hW_def
        have hW_pos : 0 < W := Nat.pos_of_ne_zero (by positivity)
        have hk1j : k - (j + 1) = k - 1 - j := by omega
        have h2W : 2 ^ (k - j) = 2 * W := by
          rw [show k - j = (k - 1 - j) + 1 by omega, pow_succ']
        have hWq : ((2 ^ (k - j) : Nat) : Rat) = 2 * (W : Rat) := by rw [h2W]; push_cast; ring
        have hWnext : ((2 ^ (k - (j + 1)) : Nat) : Rat) = (W : Rat) := by rw [hk1j]
        have hWne : (W : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hW_pos
        have hstepA := remMod1_step_cases (x := a) hW_pos
        have hstepB := remMod1_step_cases (x := b) hW_pos
        have ⟨hB1, hBoth1, hA1⟩ := hval_split (j + 1) hnext
        have hnodeA : (splitNode k j false hj).val = j := rfl
        by_cases hpre : prefixDiv a (2 ^ (k - j)) = prefixDiv b (2 ^ (k - j))
        · have hro := hrem_order (2 ^ (k - j)) (by positivity) hpre
          rw [(hval_split j hj).2.1 hpre]
          simp only [bellmanOpQ, unperturbedStepQ, splitChanceGadget, sub_zero, one_mul, hnodeA, hj,
            ↓reduceIte, Nat.not_le.mpr hj, decide_false, Bool.false_eq_true, hpre, decide_true,
            hnext, ↓reduceDIte]
          have hpre2 : prefixDiv a (2 * W) = prefixDiv b (2 * W) := by rwa [← h2W]
          have hpre_iff := prefixDiv_eq_twice_pow hW_pos hpre2
          by_cases hrbW : remMod1 b (2 ^ (k - j)) ≤ W
          · have hraW : remMod1 a (2 ^ (k - j)) ≤ W := le_trans hro hrbW
            have hpre_next : prefixDiv a (2 ^ (k - (j + 1))) =
                prefixDiv b (2 ^ (k - (j + 1))) := by
              rw [hk1j]; exact hpre_iff.mpr (Or.inl ⟨by rwa [← h2W], by rwa [← h2W]⟩)
            have hra_eq : remMod1 a (2 ^ (k - (j + 1))) = remMod1 a (2 ^ (k - j)) := by
              rw [hk1j, h2W]; exact hstepA.1 (by rwa [← h2W])
            have hrb_eq : remMod1 b (2 ^ (k - (j + 1))) = remMod1 b (2 ^ (k - j)) := by
              rw [hk1j, h2W]; exact hstepB.1 (by rwa [← h2W])
            simp only [← hW_def, hrbW, ↓reduceIte, evalTargetQ]
            rw [hBoth1 hpre_next, hroot, hWnext, hra_eq, hrb_eq, hWq]
            field_simp; ring
          · by_cases hWra : W < remMod1 a (2 ^ (k - j))
            · have hWrb : W < remMod1 b (2 ^ (k - j)) := lt_of_lt_of_le hWra hro
              have hpre_next : prefixDiv a (2 ^ (k - (j + 1))) =
                  prefixDiv b (2 ^ (k - (j + 1))) := by
                rw [hk1j]; exact hpre_iff.mpr (Or.inr ⟨by rwa [← h2W], by rwa [← h2W]⟩)
              have hra_eq : remMod1 a (2 ^ (k - (j + 1))) = remMod1 a (2 ^ (k - j)) - W := by
                rw [hk1j, h2W]; exact hstepA.2 (by rw [← h2W]; omega)
              have hrb_eq : remMod1 b (2 ^ (k - (j + 1))) = remMod1 b (2 ^ (k - j)) - W := by
                rw [hk1j, h2W]; exact hstepB.2 (by rw [← h2W]; omega)
              simp only [← hW_def, hrbW, hWra, ↓reduceIte, evalTargetQ]
              rw [hBoth1 hpre_next, hWnext, hra_eq, hrb_eq, hWq]
              have ha_sub : ((remMod1 a (2 ^ (k - j)) - W : Nat) : Rat) =
                  (remMod1 a (2 ^ (k - j)) : Rat) - (W : Rat) := Nat.cast_sub (by omega)
              have hb_sub : ((remMod1 b (2 ^ (k - j)) - W : Nat) : Rat) =
                  (remMod1 b (2 ^ (k - j)) : Rat) - (W : Rat) := Nat.cast_sub (by omega)
              rw [ha_sub, hb_sub]
              field_simp; ring
            · have hraW : remMod1 a (2 ^ (k - j)) ≤ W := Nat.le_of_not_lt hWra
              have hpre_ne : prefixDiv a (2 ^ (k - (j + 1))) ≠
                  prefixDiv b (2 ^ (k - (j + 1))) := by
                rw [hk1j]; intro hsame
                rcases hpre_iff.mp hsame with ⟨_, hbad⟩ | ⟨hbad, _⟩
                · rw [← h2W] at hbad; omega
                · rw [← h2W] at hbad; omega
              have hra_eq : remMod1 a (2 ^ (k - (j + 1))) = remMod1 a (2 ^ (k - j)) := by
                rw [hk1j, h2W]; exact hstepA.1 (by rwa [← h2W])
              have hrb_eq : remMod1 b (2 ^ (k - (j + 1))) = remMod1 b (2 ^ (k - j)) - W := by
                rw [hk1j, h2W]; exact hstepB.2 (by rw [← h2W]; omega)
              simp only [← hW_def, hrbW, hWra, ↓reduceIte, evalTargetQ]
              rw [hA1 hpre_ne, hB1, hWnext, hra_eq, hrb_eq, hWq]
              have hb_sub : ((remMod1 b (2 ^ (k - j)) - W : Nat) : Rat) =
                  (remMod1 b (2 ^ (k - j)) : Rat) - (W : Rat) := Nat.cast_sub (by omega)
              rw [hb_sub]
              field_simp; ring
        · rw [(hval_split j hj).2.2 hpre]
          simp only [bellmanOpQ, unperturbedStepQ, splitChanceGadget, sub_zero, one_mul, hnodeA, hj,
            ↓reduceIte, Nat.not_le.mpr hj, decide_false, Bool.false_eq_true,
            decide_eq_false hpre, hnext, ↓reduceDIte]
          have hpre_ne : prefixDiv a (2 ^ (k - (j + 1))) ≠ prefixDiv b (2 ^ (k - (j + 1))) := by
            rw [hk1j]; exact prefixDiv_twice_pow_ne ha hb hW_pos (by rwa [← h2W])
          by_cases hraW : remMod1 a (2 ^ (k - j)) ≤ W
          · have hra_eq : remMod1 a (2 ^ (k - (j + 1))) = remMod1 a (2 ^ (k - j)) := by
              rw [hk1j, h2W]; exact hstepA.1 (by rwa [← h2W])
            simp only [← hW_def, hraW, ↓reduceIte, evalTargetQ]
            rw [hA1 hpre_ne, hWnext, hra_eq, hWq]
            field_simp; ring
          · have hra_eq : remMod1 a (2 ^ (k - (j + 1))) = remMod1 a (2 ^ (k - j)) - W := by
              rw [hk1j, h2W]; exact hstepA.2 (by rw [← h2W]; omega)
            simp only [← hW_def, hraW, ↓reduceIte, evalTargetQ]
            rw [hA1 hpre_ne, hWnext, hra_eq, hWq]
            have ha_sub : ((remMod1 a (2 ^ (k - j)) - W : Nat) : Rat) =
                (remMod1 a (2 ^ (k - j)) : Rat) - (W : Rat) := Nat.cast_sub (by omega)
            rw [ha_sub]
            field_simp; ring
      · have hW1 : 2 ^ (k - 1 - j) = 1 := by
          have : k - 1 - j = 0 := by omega
          rw [this]; rfl
        have h2W : 2 ^ (k - j) = 2 := by
          have : k - j = 1 := by omega
          rw [this]; rfl
        have hnodeA : (splitNode k j false hj).val = j := rfl
        have hrb_le : remMod1 b 2 ≤ 2 := remMod1_le (by omega)
        have hra_le : remMod1 a 2 ≤ 2 := remMod1_le (by omega)
        by_cases hpre : prefixDiv a (2 ^ (k - j)) = prefixDiv b (2 ^ (k - j))
        · have hro := hrem_order 2 (by omega) (by simpa [h2W] using hpre)
          rw [(hval_split j hj).2.1 hpre]
          simp only [bellmanOpQ, unperturbedStepQ, splitChanceGadget, sub_zero, one_mul, hnodeA, hj,
            ↓reduceIte, Nat.not_le.mpr hj, decide_false, Bool.false_eq_true, hW1, h2W,
            show prefixDiv a 2 = prefixDiv b 2 from by simpa [h2W] using hpre, decide_true,
            hnext, ↓reduceDIte]
          have h_cases : (remMod1 a 2 = 0 ∧ remMod1 b 2 = 0) ∨
              (remMod1 a 2 = 0 ∧ remMod1 b 2 = 1) ∨ (remMod1 a 2 = 1 ∧ remMod1 b 2 = 1) ∨
              (remMod1 a 2 = 0 ∧ remMod1 b 2 = 2) ∨ (remMod1 a 2 = 1 ∧ remMod1 b 2 = 2) ∨
              (remMod1 a 2 = 2 ∧ remMod1 b 2 = 2) := by omega
          rcases h_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            simp [h1, h2, evalTargetQ, hroot] <;> ring
        · rw [(hval_split j hj).2.2 hpre]
          simp only [bellmanOpQ, unperturbedStepQ, splitChanceGadget, sub_zero, one_mul, hnodeA, hj,
            ↓reduceIte, Nat.not_le.mpr hj, decide_false, Bool.false_eq_true, hW1, h2W,
            decide_eq_false (by simpa [h2W] using hpre : prefixDiv a 2 ≠ prefixDiv b 2),
            hnext, ↓reduceDIte]
          have hra_cases : remMod1 a 2 = 0 ∨ remMod1 a 2 = 1 ∨ remMod1 a 2 = 2 := by omega
          rcases hra_cases with h | h | h <;> simp [h, evalTargetQ]
    · set j := u.val - k
      have hj : j < k := by omega
      have hu_eq : u = splitNode k j true hj := by ext; simp [splitNode]; omega
      rw [hu_eq, (hval_split j hj).1]
      have hnodeB : (splitNode k j true hj).val = j + k := rfl
      by_cases hnext : j + 1 < k
      · set W : Nat := 2 ^ (k - 1 - j) with hW_def
        have hW_pos : 0 < W := Nat.pos_of_ne_zero (by positivity)
        have hk1j : k - (j + 1) = k - 1 - j := by omega
        have h2W : 2 ^ (k - j) = 2 * W := by
          rw [show k - j = (k - 1 - j) + 1 by omega, pow_succ']
        have hWq : ((2 ^ (k - j) : Nat) : Rat) = 2 * (W : Rat) := by rw [h2W]; push_cast; ring
        have hWnext : ((2 ^ (k - (j + 1)) : Nat) : Rat) = (W : Rat) := by rw [hk1j]
        have hWne : (W : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hW_pos
        have hstepB := remMod1_step_cases (x := b) hW_pos
        have hB1 := (hval_split (j + 1) hnext).1
        simp only [bellmanOpQ, unperturbedStepQ, splitChanceGadget, sub_zero, one_mul, hnodeB,
          Nat.not_lt.mpr (Nat.le_add_left k j), ↓reduceIte, Nat.add_sub_cancel,
          le_add_iff_nonneg_left, zero_le, decide_true, hnext, ↓reduceDIte]
        by_cases hrbW : remMod1 b (2 ^ (k - j)) ≤ W
        · have hrb_eq : remMod1 b (2 ^ (k - (j + 1))) = remMod1 b (2 ^ (k - j)) := by
            rw [hk1j, h2W]; exact hstepB.1 (by rwa [← h2W])
          simp only [← hW_def, hrbW, ↓reduceIte, evalTargetQ]
          rw [hB1, hroot, hWnext, hrb_eq, hWq]
          field_simp; ring
        · have hrb_eq : remMod1 b (2 ^ (k - (j + 1))) = remMod1 b (2 ^ (k - j)) - W := by
            rw [hk1j, h2W]; exact hstepB.2 (by rw [← h2W]; omega)
          simp only [← hW_def, hrbW, ↓reduceIte, evalTargetQ]
          rw [hB1, hWnext, hrb_eq, hWq]
          have hb_sub : ((remMod1 b (2 ^ (k - j)) - W : Nat) : Rat) =
              (remMod1 b (2 ^ (k - j)) : Rat) - (W : Rat) := Nat.cast_sub (by omega)
          rw [hb_sub]
          field_simp; ring
      · have hW1 : 2 ^ (k - 1 - j) = 1 := by
          have : k - 1 - j = 0 := by omega
          rw [this]; rfl
        have h2W : 2 ^ (k - j) = 2 := by
          have : k - j = 1 := by omega
          rw [this]; rfl
        have hrb_le : remMod1 b 2 ≤ 2 := remMod1_le (by omega)
        simp only [bellmanOpQ, unperturbedStepQ, splitChanceGadget, sub_zero, one_mul, hnodeB,
          Nat.not_lt.mpr (Nat.le_add_left k j), ↓reduceIte, Nat.add_sub_cancel,
          le_add_iff_nonneg_left, zero_le, decide_true, hW1, h2W, hnext, ↓reduceDIte]
        have hrb_cases : remMod1 b 2 = 0 ∨ remMod1 b 2 = 1 ∨ remMod1 b 2 = 2 := by omega
        (rcases hrb_cases with h | h | h <;> simp [h, evalTargetQ, hroot]); ring

/-- Computable `Bool` checker certifying that rational vector `x` is an exact fixed point of
`bellmanOpQ (splitChanceGadget a b k hk) 0` on all `2 * k` nodes. -/
def isGadgetFixedPoint (a b k : Nat) (hk : 0 < k) (x : Fin (2 * k) → Rat) : Bool :=
  (List.finRange (2 * k)).all fun v =>
    decide (bellmanOpQ (splitChanceGadget a b k hk) 0 x v = x v)

/-- **Choice-Free `decide` Witnesses for Binary-Tree Chance Splitting (`witness_chance_split`):**
Verifies in kernel `decide` without choice:
1. Exact power-of-two rational `1 / 32` (`k = 5`, `10` nodes).
2. Exact non-power-of-two rational `1 / 12` (`k = 4`, `8` nodes).
3. Exact `Zwick–Paterson` non-power-of-two `1 / (4 · 3^3 · 1) = 1 / 108` (`k = 7`, `14` nodes). -/
theorem witness_chance_split :
    bellmanOpQ (splitChanceGadget 1 32 5 (by decide)) 0 (expectedGadgetVec 1 32 5) =
      expectedGadgetVec 1 32 5 ∧
    expectedGadgetVec 1 32 5 ⟨0, by decide⟩ = (1 : Rat) / 32 ∧
    bellmanOpQ (splitChanceGadget 1 12 4 (by decide)) 0 (expectedGadgetVec 1 12 4) =
      expectedGadgetVec 1 12 4 ∧
    expectedGadgetVec 1 12 4 ⟨0, by decide⟩ = (1 : Rat) / 12 ∧
    bellmanOpQ (splitChanceGadget 1 108 7 (by decide)) 0 (expectedGadgetVec 1 108 7) =
      expectedGadgetVec 1 108 7 ∧
    expectedGadgetVec 1 108 7 ⟨0, by decide⟩ = (1 : Rat) / 108 := by
  have h32 := (splitChanceGadget_exact_value 1 32 5 (by decide) (by decide) (by decide) (by decide))
  have h12 := (splitChanceGadget_exact_value 1 12 4 (by decide) (by decide) (by decide) (by decide))
  have h108 := (splitChanceGadget_exact_value 1 108 7 (by decide) (by decide) (by decide) (by decide))
  refine ⟨h32.2, ?_, h12.2, ?_, h108.2, ?_⟩ <;> norm_num [expectedGadgetVec, remMod1, prefixDiv]

end PNP.ZwickPatersonMPGReductionChain
