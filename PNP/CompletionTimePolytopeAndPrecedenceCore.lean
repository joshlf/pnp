/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ShmoysTardosGAPBicriteriaRoundingCore
import PNP.GJ78ThreePartitionReductionCore
import PNP.GJS76ReductionAndBrooksCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Completion-Time Polytope (`Queyranne '93`), `HSSW '97`, `GQSSW '02`, & Five Scheduling `NP`-Completeness Cores

This module formalizes the polyhedral and randomized-rounding theory of weighted completion-time
scheduling together with five complete combinatorial `NP`-completeness reductions discharging all
five open `facebookresearch/atlas-lean` completion-time `WantedExt` specifications:

1. **Queyranne '93 Supermodular Completion-Time Polytope (`Section 1`):**
   - Formalizes `queyranneRHS p S := (1/2)[(∑_{j ∈ S} p_j)² + ∑_{j ∈ S} p_j²]` and
     `InQueyrannePolytope p C` (M. Queyranne, *Math. Program.* 58:89–93, 1993,
     `doi:10.1007/bf01581271`).
   - Proves exact supermodularity (`queyranne_supermodular`), validity for every permutation
     schedule (`perm_completion_in_queyranne_polytope`), exact tightness on every prefix
     (`perm_completion_tight_on_prefix`), and exact linear-minimization equivalence via Smith
     order and Abel summation (`queyranne_smith_linear_minimization`).
2. **Hall–Schulz–Shmoys–Wein '97 (`Section 2`, *MOR* 22:513–544, `doi:10.1287/moor.22.3.513`):**
   - Proves the `2`-approximation theorem for `1 | prec | ∑ w_j C_j` from Queyranne's parallel
     inequalities (`hssw97_prec_two_approx`), sorting by LP completion times.
   - Proves the interval-LP `8`-approximation theorem for `R | r_j | ∑ w_j C_j`
     (`hssw97_interval_lp_eight_approx`) by directly composing
     `PNP.ShmoysTardosGAPBicriteriaRoundingCore.shmoys_tardos_bicriteria_rounding` over dyadic
     machine-interval slots.
3. **Goemans–Queyranne–Schulz–Skutella–Wang '02 `e / (e - 1)` `α`-Point Rounding (`Section 3`):**
   - Formalizes preemptive cumulative-work schedules, greedy non-preemptive list scheduling with
     release times (`listSchedCompletion`), and the exact busy-block pointwise upper bound
     `C_j(α) ≤ C_j^P + ∑_k p_k · 1_{α ≤ β_k} · (1 - β_k + α)` (M. X. Goemans, M. Queyranne,
     A. S. Schulz, M. Skutella, & Y. Wang, *SIAM J. Discrete Math.* 15(2):165–177, 2002,
     `doi:10.1137/s089548019936223x`).
   - Proves the exact antiderivative identity `∫_0^β (1 - β + α) e^α dα = β` via the Fundamental
     Theorem of Calculus and derives deterministic `e / (e - 1)`-approximation
     (`gqssw02_alpha_point_e_over_e_minus_one_approx`).
4. **Strong `NP`-Completeness of `1 | r_j | ∑ C_j` and `1 | r_j | ∑ w_j C_j` (`Section 4`):**
   - Constructs a direct polynomial-size, polynomial-value reduction from Garey–Johnson '78
     `3-PARTITION` (`PNP.GJ78ThreePartitionReductionCore.gj78_3sat_to_3partition_poly_val`) to
     single-machine release-time total completion time (`TotalCompletionReleaseInst`) and weighted
     completion time (`WeightedCompletionReleaseInst`), discharging
     `TotalCompletionTimeWithReleaseTimesWanted.lean` and
     `WeightedCompletionTimeWithReleaseTimesWanted.lean` with exact decidable `NP` verifiers.
5. **Strong `NP`-Completeness of `1 | prec | ∑ w_j C_j`, `1 | prec, p_j = 1 | ∑ w_j C_j`, &
   `P | size_j, p_j = 1 | ∑ C_j` (`Section 5`):**
   - Composes live `PNP.GJS76ReductionAndBrooksCore` (`3-SAT → MAX-2SAT → SIMPLE MAX-CUT`) through
     Optimal Linear Arrangement (`SIMPLE MAX-CUT → OLA → 1 | prec | ∑ w_j C_j → 1 | prec, p_j = 1 |
     ∑ w_j C_j`) following J. K. Lenstra & A. H. G. Rinnooy Kan (*Oper. Res.* 26(1):22–35, 1978,
     `doi:10.1287/opre.26.1.22`), discharging `PrecedenceWeightedCompletionWanted.lean` and
     `PrecedenceWeightedCompletionUnitLengthsWanted.lean`.
   - Reduces `3-PARTITION` directly to unit-time parallel-task total completion time
     (`P | size_j, p_j = 1 | ∑ C_j`) following M. Drozdowski & P. Dell'Olmo (*Comput. Oper. Res.*
     27(6):571–585, 2000, `doi:10.1016/s0305-0548(99)00048-9`), discharging
     `UnitParallelTaskCompletionTimeWanted.lean`.

## Prior-Art Credit & Deductions

- Deducts and credits `PNP.GraphBalancingAndSchedulingHardnessAtlas` in this repository (`LST '90`
  makespan-`2` hardness and `EKS '14` graph balancing).
- Deducts and credits `https://github.com/google-deepmind/formal-papers`
  (`91adefe6461210c45db016e24d90cbff62062886`: `UnrelatedMachineRounding/Rounding.lean`,
  `WeightedCompletion.lean`, `MinCostAssignment.lean`, `MinimaxAssignment.lean`,
  `MakespanComplexity.lean`).
- Deducts and credits `https://github.com/facebookresearch/atlas-lean`
  (`2ad3174227de761d00a1151ad6bd8703c5eaef53`: `UnrelatedMachinesRounding.lean`, `SmithRule.lean`,
  `FlowShopScheduling.lean`), while discharging the five combinatorial `NP`-completeness cores
  specified in `TotalCompletionTimeWithReleaseTimesWanted.lean`,
  `WeightedCompletionTimeWithReleaseTimesWanted.lean`,
  `PrecedenceWeightedCompletionWanted.lean`,
  `PrecedenceWeightedCompletionUnitLengthsWanted.lean`, and
  `UnitParallelTaskCompletionTimeWanted.lean`.

## Peer-Reviewed References

- Maurice Queyranne (1993), *Structure of a simple scheduling polyhedron*, *Mathematical Programming*
  58(1–3):89–93 (`doi:10.1007/bf01581271`).
- Leslie A. Hall, Andreas S. Schulz, David B. Shmoys, and Joel Wein (1997), *Scheduling to Minimize
  Average Completion Time: Off-Line and On-Line Approximation Algorithms*, *Mathematics of Operations
  Research* 22(3):513–544 (`doi:10.1287/moor.22.3.513`).
- Michel X. Goemans, Maurice Queyranne, Andreas S. Schulz, Martin Skutella, and Yaoguang Wang
  (2002), *Single Machine Scheduling with Release Dates*, *SIAM Journal on Discrete Mathematics*
  15(2):165–177 (`doi:10.1137/s089548019936223x`).
- Jan Karel Lenstra and Alexander H. G. Rinnooy Kan (1978), *Complexity of Scheduling under
  Precedence Constraints*, *Operations Research* 26(1):22–35 (`doi:10.1287/opre.26.1.22`).
- Maciej Drozdowski and Paolo Dell'Olmo (2000), *Scheduling multiprocessor tasks for mean flow
  time criterion*, *Computers & Operations Research* 27(6):571–585
  (`doi:10.1016/s0305-0548(99)00048-9`).
- Michael R. Garey and David S. Johnson (1978), *Strong NP-completeness results: Motivation,
  examples, and implications*, *J. ACM* 25(3):499–508 (`doi:10.1145/322077.322090`).
-/

set_option autoImplicit false

namespace PNP.CompletionTimePolytopeAndPrecedenceCore

open scoped BigOperators
open Finset
open PNP.ShmoysTardosGAPBicriteriaRoundingCore
open PNP.GJ78StrongNP
open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore
open PNP.GJS76PlanarAndDegreeGraphCore
open PNP.GJS76CrossoverAndDegreeGadgetCore
open PNP.GJS76ReductionAndBrooksCore

/-! ## Shared Finite Combinatorial & Sorting Helpers -/

/-- Cardinality of `{r : Fin n | r ≤ k}` equals `k.1 + 1`. -/
private theorem card_fin_le {n : ℕ} (k : Fin n) :
    (Finset.univ.filter fun r : Fin n => r ≤ k).card = k.1 + 1 := by
  have hbij : (Finset.univ.filter fun r : Fin n => r ≤ k).card = (Finset.range (k.1 + 1)).card := by
    refine Finset.card_bij (fun r _ => r.1) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
    · intro r hr; have := Fin.le_iff_val_le_val.mp (Finset.mem_filter.mp hr).2
      exact Finset.mem_range.mpr (by omega)
    · intro x hx; have hlt := Finset.mem_range.mp hx
      exact ⟨⟨x, lt_of_lt_of_le hlt k.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_iff_val_le_val.mpr (by dsimp only; omega)⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- Cardinality of `{r : Fin n | r < k}` equals `k.1`. -/
private theorem card_fin_lt {n : ℕ} (k : Fin n) :
    (Finset.univ.filter fun r : Fin n => r < k).card = k.1 := by
  have hbij : (Finset.univ.filter fun r : Fin n => r < k).card = (Finset.range k.1).card := by
    refine Finset.card_bij (fun r _ => r.1) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
    · intro r hr; exact Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hr).2)
    · intro x hx; have hlt := Finset.mem_range.mp hx
      exact ⟨⟨x, lt_trans hlt k.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hlt⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- Cardinality of `{r : Fin n | r.1 < c}` equals `c` whenever `c ≤ n`. -/
private theorem card_fin_val_lt {n : ℕ} (c : ℕ) (hc : c ≤ n) :
    (Finset.univ.filter fun r : Fin n => r.1 < c).card = c := by
  have hbij : (Finset.univ.filter fun r : Fin n => r.1 < c).card = (Finset.range c).card := by
    refine Finset.card_bij (fun r _ => r.1) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
    · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
    · intro x hx; have hlt := Finset.mem_range.mp hx
      exact ⟨⟨x, lt_of_lt_of_le hlt hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- Cardinality of half-open interval `{r : Fin n | a ≤ r ∧ r < b}` equals `b.1 - a.1`. -/
private theorem card_fin_Ico {n : ℕ} (a b : Fin n) (hab : a.1 ≤ b.1) :
    (Finset.univ.filter fun r : Fin n => a ≤ r ∧ r < b).card = b.1 - a.1 := by
  have hbij : (Finset.univ.filter fun r : Fin n => a ≤ r ∧ r < b).card =
      (Finset.range (b.1 - a.1)).card := by
    refine Finset.card_bij (fun r _ => r.1 - a.1) ?_ ?_ ?_
    · intro r hr; have h1 := Fin.le_iff_val_le_val.mp (Finset.mem_filter.mp hr).2.1
      have h2 := Fin.lt_def.mp (Finset.mem_filter.mp hr).2.2
      exact Finset.mem_range.mpr (by omega)
    · intro r₁ hr₁ r₂ hr₂ h; have h1 := Fin.le_iff_val_le_val.mp (Finset.mem_filter.mp hr₁).2.1
      have h2 := Fin.le_iff_val_le_val.mp (Finset.mem_filter.mp hr₂).2.1
      exact Fin.ext (by omega)
    · intro x hx; have hxlt := Finset.mem_range.mp hx; have hltb : a.1 + x < b.1 := by omega
      refine ⟨⟨a.1 + x, lt_trans hltb b.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.le_iff_val_le_val.mpr (by dsimp only; omega), Fin.lt_def.mpr hltb⟩,
        by dsimp only; omega⟩
  rw [hbij, Finset.card_range]

/-- Total length of `xs.flatMap fun x => List.replicate L (f x)` equals `xs.length * L`. -/
private theorem flatMap_replicate_length {α β : Type*} (xs : List α) (L : ℕ) (f : α → β) :
    (xs.flatMap fun x => List.replicate L (f x)).length = xs.length * L := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, List.length_replicate, ih, List.length_cons]; ring

/-- Equality of `l₁[k]` and `l₂[k]` when `l₁ = l₂`, sidestepping dependent bound proofs. -/
private theorem list_getElem_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) (k : ℕ)
    (h1 : k < l₁.length) (h2 : k < l₂.length) : l₁[k]'h1 = l₂[k]'h2 := by
  subst h; rfl

/-- Entry lookup in `(List.range k).flatMap fun x => List.replicate L (f x)` at `b * L + i`. -/
private theorem list_range_flatMap_replicate_getElem {β : Type*} (L : ℕ) (f : ℕ → β) :
    ∀ (k b i : ℕ) (_ : b < k) (_ : i < L)
      (h : b * L + i < (List.flatMap (fun x => List.replicate L (f x)) (List.range k)).length),
      getElem (List.flatMap (fun x => List.replicate L (f x)) (List.range k)) (b * L + i) h = f b
  | 0, _, _, hb, _, _ => absurd hb (Nat.not_lt_zero _)
  | k + 1, b, i, hb, hi, h => by
    have hlen_r : (List.flatMap (fun x => List.replicate L (f x)) (List.range k)).length = k * L := by
      rw [flatMap_replicate_length, List.length_range]
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton] at h ⊢
    by_cases hlt : b < k
    · have hlt' : b * L + i < (List.flatMap (fun x => List.replicate L (f x)) (List.range k)).length := by
        rw [hlen_r]; have := Nat.mul_le_mul_right L (show b + 1 ≤ k by omega); rw [Nat.add_one_mul] at this; omega
      rw [List.getElem_append_left hlt']
      exact list_range_flatMap_replicate_getElem L f k b i hlt hi hlt'
    · have hbe : b = k := by omega
      subst hbe
      rw [List.getElem_append_right (by rw [hlen_r]; exact Nat.le_add_right _ _)]
      simp only [hlen_r, Nat.add_sub_cancel_left, List.getElem_replicate]

/-- Index of `l[i]` in a duplicate-free list `l` equals `i`. -/
private theorem nodup_idxOf_getElem {α : Type*} [BEq α] [LawfulBEq α] {l : List α}
    (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) : l.idxOf l[i] = i := by
  have h1 : l.get ⟨l.idxOf l[i], List.idxOf_lt_length_iff.mpr (List.getElem_mem hi)⟩ = l.get ⟨i, hi⟩ := by
    simp only [List.get_eq_getElem]; exact List.getElem_idxOf _
  exact congrArg Fin.val ((List.nodup_iff_injective_get.mp hnd) h1)

/-- Elements of a list `l` having equal `idxOf` must be equal. -/
private theorem list_idxOf_inj_of_lt {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (h : l.idxOf x = l.idxOf y) : x = y := by
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx)
  have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hy)
  have heq : l[l.idxOf x]'(List.idxOf_lt_length_iff.mpr hx) =
      l[l.idxOf y]'(List.idxOf_lt_length_iff.mpr hy) := by simp [h]
  exact h1.symm.trans (heq.trans h2)

/-- Canonical `List ℕ` permutation induced by `π : Equiv.Perm (Fin n)`, with `Nodup`, `Perm`, and `idxOf`. -/
private theorem perm_range_order_spec {n : ℕ} (π : Equiv.Perm (Fin n)) :
    let order : List ℕ := (List.finRange n).map fun r => (π r).1
    order.Nodup ∧ order.Perm (List.range n) ∧ ∀ x : Fin n, order.idxOf x.1 = (π.symm x).1 := by
  intro order
  have hnd : order.Nodup := (List.nodup_finRange n).map (fun _ _ h => π.injective (Fin.ext h))
  have hperm : order.Perm (List.range n) := by
    rw [List.perm_ext_iff_of_nodup hnd List.nodup_range]
    intro x; simp only [order, List.mem_map, List.mem_finRange, true_and, List.mem_range]
    exact ⟨fun ⟨r, hr⟩ => hr ▸ (π r).isLt, fun hx => ⟨π.symm ⟨x, hx⟩, by simp⟩⟩
  refine ⟨hnd, hperm, fun x => ?_⟩
  have hi : (π.symm x).1 < order.length := by simp [order]
  have h1 := nodup_idxOf_getElem hnd hi
  have hgx : order[(π.symm x).1]'hi = x.1 := by simp [order]
  rwa [hgx] at h1

/-- Injectivity of mixed-radix pair encoding `a * m + r` when `r < m`. -/
private theorem nat_pair_encode_inj {m a b r₁ r₂ : ℕ} (hr₁ : r₁ < m) (hr₂ : r₂ < m)
    (heq : a * m + r₁ = b * m + r₂) : a = b ∧ r₁ = r₂ := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hr₁
  have hdiv : (a * m + r₁) / m = (b * m + r₂) / m := congrArg (· / m) heq
  rw [Nat.mul_comm a m, Nat.mul_comm b m, Nat.mul_add_div hm, Nat.mul_add_div hm,
    Nat.div_eq_of_lt hr₁, Nat.div_eq_of_lt hr₂, Nat.add_zero, Nat.add_zero] at hdiv
  exact ⟨hdiv, by subst hdiv; omega⟩

/-- Triangular-sum identity `2 * ∑_{b : Fin m} b.1 = m * (m - 1)`. -/
private theorem two_mul_sum_fin_val (m : ℕ) : 2 * ∑ b : Fin m, b.1 = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel]
    cases k with
    | zero => simp
    | succ k' => simp only [Nat.add_sub_cancel] at ih; nlinarith

/-- Triangular-sum identity `2 * ∑_{b : Fin m} (b.1 + 1) = m * (m + 1)`. -/
private theorem two_mul_sum_fin_succ (m : ℕ) : 2 * ∑ b : Fin m, (b.1 + 1) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; nlinarith

/-- Existence of a non-decreasing sorting permutation for any natural key function `f : Fin k → ℕ`. -/
private theorem exists_nondecreasing_perm_nat :
    ∀ (k : ℕ) (f : Fin k → ℕ), ∃ π : Equiv.Perm (Fin k), ∀ a b : Fin k, a ≤ b → f (π a) ≤ f (π b)
  | 0, _ => ⟨Equiv.refl _, fun a => Fin.elim0 a⟩
  | k + 1, f => by
    classical
    obtain ⟨jMin, _, hjMin⟩ :=
      Finset.exists_min_image (Finset.univ : Finset (Fin (k + 1))) f Finset.univ_nonempty
    let swap0 : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 jMin
    obtain ⟨πTail, hπTail⟩ := exists_nondecreasing_perm_nat k (fun i => f (swap0 i.succ))
    let liftTail : Equiv.Perm (Fin (k + 1)) :=
      { toFun := Fin.cases 0 (fun i => (πTail i).succ)
        invFun := Fin.cases 0 (fun i => (πTail.symm i).succ)
        left_inv := fun x => Fin.cases (by simp) (fun i => by simp) x
        right_inv := fun x => Fin.cases (by simp) (fun i => by simp) x }
    refine ⟨liftTail.trans swap0, fun a b hab => ?_⟩
    refine Fin.cases (fun b _ => ?_) (fun a' b hab => ?_) a b hab
    · simp only [Equiv.trans_apply, liftTail, Equiv.coe_fn_mk, Fin.cases_zero, swap0,
        Equiv.swap_apply_left]
      exact hjMin _ (Finset.mem_univ _)
    · refine Fin.cases (fun hab => absurd (Fin.le_iff_val_le_val.mp hab) (Nat.not_succ_le_zero _))
        (fun b' hab => ?_) b hab
      exact hπTail a' b' (Fin.le_iff_val_le_val.mpr (Nat.le_of_succ_le_succ hab))

/-- Strict monotonicity corollary for injective natural keys `f : Fin k → ℕ`. -/
private theorem exists_strictMono_perm_nat {k : ℕ} (f : Fin k → ℕ) (hfinj : Function.Injective f) :
    ∃ π : Equiv.Perm (Fin k), ∀ a b : Fin k, a < b → f (π a) < f (π b) := by
  obtain ⟨π, hπ⟩ := exists_nondecreasing_perm_nat k f
  exact ⟨π, fun a b hab => lt_of_le_of_ne (hπ a b (le_of_lt hab))
    (fun h => ne_of_lt hab (π.injective (hfinj h)))⟩

/-- Position `<` under a non-decreasing sorting permutation `π`. -/
private theorem mono_perm_lt_pos {k : ℕ} {f : Fin k → ℕ} {π : Equiv.Perm (Fin k)}
    (hmono : ∀ a b : Fin k, a ≤ b → f (π a) ≤ f (π b)) {x y : Fin k} (hlt : f x < f y) :
    π.symm x < π.symm y := by
  by_contra hge
  have := hmono (π.symm y) (π.symm x) (not_lt.mp hge); simp only [Equiv.apply_symm_apply] at this; omega

/-- Position `<` equivalence under a strictly monotone sorting permutation `π`. -/
private theorem strictMono_perm_lt_iff {k : ℕ} {f : Fin k → ℕ} {π : Equiv.Perm (Fin k)}
    (hmono : ∀ a b : Fin k, a < b → f (π a) < f (π b)) (x y : Fin k) :
    π.symm x < π.symm y ↔ f x < f y :=
  ⟨fun h => by simpa using hmono _ _ h, fun h => by
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with hEq | hgt
    · rw [π.symm.injective hEq] at h; exact lt_irrefl _ h
    · have := hmono (π.symm y) (π.symm x) hgt; simp only [Equiv.apply_symm_apply] at this; omega⟩

/-! ## Section 1: Queyranne '93 Supermodular Completion-Time Polytope (`doi:10.1007/bf01581271`) -/

/-- Queyranne's parallel-inequality right-hand side
`g(S) := (1/2) * [(∑_{j ∈ S} p_j)² + ∑_{j ∈ S} p_j²]`. -/
def queyranneRHS {n : ℕ} (p : Fin n → ℚ) (S : Finset (Fin n)) : ℚ :=
  (1 / 2 : ℚ) * ((∑ j ∈ S, p j) ^ 2 + ∑ j ∈ S, (p j) ^ 2)

/-- Membership in Queyranne's completion-time polytope `Q(p)`:
`∀ S, queyranneRHS p S ≤ ∑_{j ∈ S} p_j C_j`. -/
def InQueyrannePolytope {n : ℕ} (p C : Fin n → ℚ) : Prop :=
  ∀ S : Finset (Fin n), queyranneRHS p S ≤ ∑ j ∈ S, p j * C j

/-- **Supermodularity of Queyranne's Function (`queyranne_supermodular`):**
The supermodular excess `g(A ∪ B) + g(A ∩ B) - g(A) - g(B)` equals the exact product
`(∑_{j ∈ A \ B} p_j) * (∑_{j ∈ B \ A} p_j) ≥ 0` whenever `p ≥ 0`. -/
theorem queyranne_supermodular {n : ℕ} {p : Fin n → ℚ} (hp : ∀ j, 0 ≤ p j)
    (A B : Finset (Fin n)) :
    queyranneRHS p (A ∪ B) + queyranneRHS p (A ∩ B) - (queyranneRHS p A + queyranneRHS p B) =
      (∑ j ∈ A \ B, p j) * (∑ j ∈ B \ A, p j) ∧
    0 ≤ (∑ j ∈ A \ B, p j) * (∑ j ∈ B \ A, p j) := by
  classical
  have hA : A = (A ∩ B) ∪ (A \ B) := by ext x; simp; tauto
  have hB : B = (A ∩ B) ∪ (B \ A) := by ext x; simp; tauto
  have hAB : A ∪ B = ((A ∩ B) ∪ (A \ B)) ∪ (B \ A) := by ext x; simp; tauto
  have hd1 : Disjoint (A ∩ B) (A \ B) := Finset.disjoint_left.mpr fun x h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hd2 : Disjoint (A ∩ B) (B \ A) := Finset.disjoint_left.mpr fun x h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hd3 : Disjoint ((A ∩ B) ∪ (A \ B)) (B \ A) := Finset.disjoint_left.mpr fun x h1 h2 => by
    rcases Finset.mem_union.mp h1 with hi | hs
    · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp hi).1
    · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp hs).1
  have hsum_split : ∀ f : Fin n → ℚ,
      (∑ j ∈ A, f j = (∑ j ∈ A ∩ B, f j) + ∑ j ∈ A \ B, f j) ∧
      (∑ j ∈ B, f j = (∑ j ∈ A ∩ B, f j) + ∑ j ∈ B \ A, f j) ∧
      (∑ j ∈ A ∪ B, f j = (∑ j ∈ A ∩ B, f j) + (∑ j ∈ A \ B, f j) + ∑ j ∈ B \ A, f j) := fun f =>
    ⟨by conv_lhs => rw [hA]; exact Finset.sum_union hd1,
     by conv_lhs => rw [hB]; exact Finset.sum_union hd2,
     by conv_lhs => rw [hAB]; rw [Finset.sum_union hd3, Finset.sum_union hd1]⟩
  obtain ⟨hsA, hsB, hsU⟩ := hsum_split p
  obtain ⟨hqA, hqB, hqU⟩ := hsum_split (fun j => (p j) ^ 2)
  refine ⟨?_, mul_nonneg (Finset.sum_nonneg fun j _ => hp j) (Finset.sum_nonneg fun j _ => hp j)⟩
  unfold queyranneRHS; rw [hsA, hsB, hsU, hqA, hqB, hqU]; ring

/-- Completion time `C_j(π) = ∑_{r ≤ π⁻¹(j)} p_{π(r)}` of job `j` under single-machine
permutation ordering `π : Equiv.Perm (Fin n)`. -/
def permCompletion {n : ℕ} (p : Fin n → ℚ) (π : Equiv.Perm (Fin n)) (j : Fin n) : ℚ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin n => r ≤ π.symm j), p (π r)

/-- Exact double-sum pairing identity on any subset `S` ordered by permutation `π`. -/
private theorem two_mul_ordered_pair_sum {n : ℕ} (p : Fin n → ℚ) (π : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) :
    2 * ∑ j ∈ S, p j * ∑ k ∈ S.filter (fun k => π.symm k ≤ π.symm j), p k =
      (∑ j ∈ S, p j) ^ 2 + ∑ j ∈ S, (p j) ^ 2 := by
  have hlhs : ∑ j ∈ S, p j * ∑ k ∈ S.filter (fun k => π.symm k ≤ π.symm j), p k =
      ∑ j ∈ S, ∑ k ∈ S, if π.symm k ≤ π.symm j then p j * p k else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_filter]
  have hswap : ∑ j ∈ S, ∑ k ∈ S, (if π.symm k ≤ π.symm j then p j * p k else 0) =
      ∑ j ∈ S, ∑ k ∈ S, (if π.symm j ≤ π.symm k then p j * p k else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases h : π.symm j ≤ π.symm k
    · simp only [h, ↓reduceIte]; ring
    · simp only [h, ↓reduceIte]
  have hsq : (∑ j ∈ S, p j) ^ 2 = ∑ j ∈ S, ∑ k ∈ S, p j * p k := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.mul_sum S (fun k => p k) (p j)
  have hdiag : ∑ j ∈ S, (p j) ^ 2 = ∑ j ∈ S, ∑ k ∈ S, if j = k then p j * p k else 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_ite_eq S j (fun k => p j * p k)]; simp only [hj, ↓reduceIte, sq]
  rw [hlhs, two_mul]; conv_lhs => rhs; rw [hswap]
  rw [← Finset.sum_add_distrib, hsq, hdiag, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases lt_trichotomy (π.symm k) (π.symm j) with hlt | heq | hgt
  · have hne : j ≠ k := fun h => ne_of_lt hlt (by rw [h])
    simp only [le_of_lt hlt, not_le.mpr hlt, hne, ↓reduceIte, add_zero]
  · have hjk : j = k := π.symm.injective heq.symm; subst hjk; simp only [le_rfl, ↓reduceIte]
  · have hne : j ≠ k := fun h => ne_of_gt hgt (by rw [h])
    simp only [not_le.mpr hgt, le_of_lt hgt, hne, ↓reduceIte, zero_add, add_zero]

/-- **Validity of Queyranne's Parallel Inequalities (`perm_completion_in_queyranne_polytope`):**
For every `p ≥ 0` and every permutation schedule `π`, `permCompletion p π ∈ Q(p)`. -/
theorem perm_completion_in_queyranne_polytope {n : ℕ} {p : Fin n → ℚ} (hp : ∀ j, 0 ≤ p j)
    (π : Equiv.Perm (Fin n)) :
    InQueyrannePolytope p (permCompletion p π) := by
  intro S
  unfold queyranneRHS
  rw [← two_mul_ordered_pair_sum p π S]
  have hle : ∑ j ∈ S, p j * ∑ k ∈ S.filter (fun k => π.symm k ≤ π.symm j), p k ≤
      ∑ j ∈ S, p j * permCompletion p π j := by
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp j)
    unfold permCompletion
    have hbij : ∑ k ∈ S.filter (fun k => π.symm k ≤ π.symm j), p k =
        ∑ r ∈ (S.filter (fun k => π.symm k ≤ π.symm j)).image π.symm, p (π r) := by
      rw [Finset.sum_image (fun a _ b _ h => π.symm.injective h)]
      refine Finset.sum_congr rfl fun k _ => by simp
    rw [hbij]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ => hp (π r))
    intro r hr; rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
  linarith

/-- **Exact Prefix Tightness (`perm_completion_tight_on_prefix`):**
On every prefix `S_t := {π(r) | r ≤ t}` of `π`, Queyranne's inequality holds with exact equality. -/
theorem perm_completion_tight_on_prefix {n : ℕ} (p : Fin n → ℚ) (π : Equiv.Perm (Fin n))
    (t : Fin n) :
    let pref := (Finset.univ.filter (fun r : Fin n => r ≤ t)).image π
    ∑ j ∈ pref, p j * permCompletion p π j = queyranneRHS p pref := by
  intro pref
  unfold queyranneRHS
  rw [← two_mul_ordered_pair_sum p π pref]
  have heq : ∑ j ∈ pref, p j * ∑ k ∈ pref.filter (fun k => π.symm k ≤ π.symm j), p k =
      ∑ j ∈ pref, p j * permCompletion p π j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    congr 1
    rcases Finset.mem_image.mp hj with ⟨rj, hrj, rfl⟩
    have hrj_le : rj ≤ t := (Finset.mem_filter.mp hrj).2
    unfold permCompletion
    have himg : pref.filter (fun k => π.symm k ≤ π.symm (π rj)) =
        (Finset.univ.filter (fun r : Fin n => r ≤ rj)).image π := by
      ext k
      simp only [pref, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Equiv.symm_apply_apply]
      constructor
      · rintro ⟨⟨r, _, rfl⟩, hrle⟩; exact ⟨r, by simpa using hrle, rfl⟩
      · rintro ⟨r, hrle, rfl⟩; exact ⟨⟨r, le_trans hrle hrj_le, rfl⟩, by simpa using hrle⟩
    rw [himg, Finset.sum_image (fun a _ b _ h => π.injective h)]
    simp
  linarith

/-- **Queyranne '93 Exact Linear-Minimization Theorem (`queyranne_smith_linear_minimization`,
*Math. Program.* 58:89–93, `doi:10.1007/bf01581271`):**
For any positive processing times `p > 0` and nonnegative weights `w ≥ 0`, there exists a
Smith-ordered permutation `π` whose completion-time vector `permCompletion p π ∈ Q(p)` globally
minimizes `∑_j w_j C_j` over all `C ∈ Q(p)`. -/
theorem queyranne_smith_linear_minimization {n : ℕ} {p w : Fin n → ℚ}
    (hp : ∀ j, 0 < p j) (hw : ∀ j, 0 ≤ w j) :
    ∃ π : Equiv.Perm (Fin n),
      InQueyrannePolytope p (permCompletion p π) ∧
      (∀ a b : Fin n, a ≤ b → w (π b) * p (π a) ≤ w (π a) * p (π b)) ∧
      ∀ C : Fin n → ℚ, InQueyrannePolytope p C →
        ∑ j : Fin n, w j * permCompletion p π j ≤ ∑ j : Fin n, w j * C j := by
  classical
  obtain ⟨π, hπ⟩ := exists_nonincreasing_perm (fun j => w j / p j)
  have hsmith : ∀ a b : Fin n, a ≤ b → w (π b) * p (π a) ≤ w (π a) * p (π b) := fun a b hab =>
    (div_le_div_iff₀ (hp (π b)) (hp (π a))).mp (hπ a b hab)
  refine ⟨π, perm_completion_in_queyranne_polytope (fun j => le_of_lt (hp j)) π, hsmith, ?_⟩
  intro C hC
  let r : Fin n → ℚ := fun t => w (π t) / p (π t)
  let δ : Fin n → ℚ := fun t => if h : t.1 + 1 < n then r t - r ⟨t.1 + 1, h⟩ else r t
  have hδ_nn : ∀ t : Fin n, 0 ≤ δ t := fun t => by
    dsimp only [δ]
    by_cases h : t.1 + 1 < n
    · simp only [h, ↓reduceDIte]
      linarith [hπ t ⟨t.1 + 1, h⟩ (show t.1 ≤ t.1 + 1 by omega)]
    · simp only [h, ↓reduceDIte]; exact div_nonneg (hw (π t)) (le_of_lt (hp (π t)))
  have hr_sum : ∀ a : Fin n, r a = ∑ t ∈ Finset.univ.filter (fun t : Fin n => a ≤ t), δ t := by
    intro a
    suffices hdesc : ∀ (d : ℕ) (a : Fin n), a.1 + d + 1 = n →
        r a = ∑ t ∈ Finset.univ.filter (fun t : Fin n => a ≤ t), δ t by
      exact hdesc (n - 1 - a.1) a (by omega)
    intro d
    induction d with
    | zero =>
      intro a ha
      have hfilt : Finset.univ.filter (fun t : Fin n => a ≤ t) = {a} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        exact ⟨fun h => by have := Fin.le_iff_val_le_val.mp h; omega, fun h => by rw [Fin.ext h]⟩
      rw [hfilt, Finset.sum_singleton]; dsimp only [δ]; simp only [show ¬ (a.1 + 1 < n) by omega, ↓reduceDIte]
    | succ d ih =>
      intro a ha
      have hlt : a.1 + 1 < n := by omega
      let a' : Fin n := ⟨a.1 + 1, hlt⟩
      have hfilt : Finset.univ.filter (fun t : Fin n => a ≤ t) =
          insert a (Finset.univ.filter (fun t : Fin n => a' ≤ t)) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        exact ⟨fun h => (eq_or_lt_of_le (Fin.le_iff_val_le_val.mp h)).elim (fun hEq => Or.inl hEq.symm)
            (fun hlt' => Or.inr (Fin.le_iff_val_le_val.mpr (by dsimp [a']; omega))),
          fun h => h.elim (fun he => Fin.le_iff_val_le_val.mpr (by omega))
            (fun hle => Fin.le_iff_val_le_val.mpr (by have := Fin.le_iff_val_le_val.mp hle; dsimp [a'] at this; omega))⟩
      have hnotmem : a ∉ Finset.univ.filter (fun t : Fin n => a' ≤ t) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; intro h
        have := Fin.le_iff_val_le_val.mp h; dsimp [a'] at this; omega
      rw [hfilt, Finset.sum_insert hnotmem, ← ih a' (by dsimp [a']; omega)]; dsimp only [δ, a']
      simp only [hlt, ↓reduceDIte]; ring
  have habel : ∀ X : Fin n → ℚ,
      ∑ j : Fin n, w j * X j =
        ∑ t : Fin n, δ t *
          ∑ j ∈ (Finset.univ.filter (fun a : Fin n => a ≤ t)).image π, p j * X j := by
    intro X
    rw [← Equiv.sum_comp π (fun j => w j * X j)]
    have h1 : ∑ a : Fin n, w (π a) * X (π a) =
        ∑ a : Fin n, ∑ t : Fin n, if a ≤ t then δ t * (p (π a) * X (π a)) else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hpa : p (π a) ≠ 0 := ne_of_gt (hp (π a))
      have hw_eq : w (π a) * X (π a) = r a * (p (π a) * X (π a)) := by dsimp [r]; field_simp [hpa]
      rw [hw_eq, hr_sum a, Finset.sum_mul, Finset.sum_filter]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_image (fun a _ b _ h => π.injective h), Finset.mul_sum, Finset.sum_filter]
  rw [habel (permCompletion p π), habel C]
  refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hδ_nn t)
  rw [perm_completion_tight_on_prefix p π t]; exact hC _

/-! ## Section 2: Hall–Schulz–Shmoys–Wein '97 (`doi:10.1287/moor.22.3.513`) -/

/-- **HSSW '97 `2`-Approximation for `1 | prec | ∑ w_j C_j` (`hssw97_prec_two_approx`,
*MOR* 22(3):513–544, `doi:10.1287/moor.22.3.513`):**
Sorting jobs in non-decreasing order of any Queyranne-polytope LP vector `C` respecting strict
precedences yields a precedence-feasible schedule with `permCompletion p π j ≤ 2 * C j` and
total weighted completion time `≤ 2 * ∑ w_j C_j`. -/
theorem hssw97_prec_two_approx {n : ℕ} {p w C : Fin n → ℚ}
    (hp : ∀ j, 0 ≤ p j) (hw : ∀ j, 0 ≤ w j) (hC_nn : ∀ j, 0 ≤ C j)
    (prec : Fin n → Fin n → Bool) (hQ : InQueyrannePolytope p C)
    (hprec : ∀ j k : Fin n, prec j k = true → C j < C k) :
    ∃ π : Equiv.Perm (Fin n),
      (∀ j k : Fin n, prec j k = true → π.symm j < π.symm k) ∧
      (∀ j : Fin n, permCompletion p π j ≤ 2 * C j) ∧
      ∑ j : Fin n, w j * permCompletion p π j ≤ 2 * ∑ j : Fin n, w j * C j := by
  classical
  obtain ⟨π, hπ_anti⟩ := exists_nonincreasing_perm (fun j => - C j)
  have hπ_mono : ∀ a b : Fin n, a ≤ b → C (π a) ≤ C (π b) := fun a b hab => by
    linarith [hπ_anti a b hab]
  have hresp : ∀ j k : Fin n, prec j k = true → π.symm j < π.symm k := by
    intro j k hjk; by_contra hnot
    have hCle := hπ_mono (π.symm k) (π.symm j) (not_lt.mp hnot)
    simp only [Equiv.apply_symm_apply] at hCle; linarith [hprec j k hjk]
  have hpt : ∀ j : Fin n, permCompletion p π j ≤ 2 * C j := by
    intro j
    let S := (Finset.univ.filter (fun r : Fin n => r ≤ π.symm j)).image π
    have hsumS : ∑ k ∈ S, p k = permCompletion p π j := Finset.sum_image (fun _ _ _ _ h => π.injective h)
    have hQ_S := hQ S; unfold queyranneRHS at hQ_S
    have hsq_nn : 0 ≤ ∑ k ∈ S, (p k) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg (p k)
    have hC_ub : ∑ k ∈ S, p k * C k ≤ C j * ∑ k ∈ S, p k := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk => ?_
      rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
      have hCk : C (π r) ≤ C j := by simpa using hπ_mono r (π.symm j) (Finset.mem_filter.mp hr).2
      nlinarith [hp (π r)]
    have hP_nn : 0 ≤ permCompletion p π j := Finset.sum_nonneg fun r _ => hp (π r)
    by_cases hP0 : permCompletion p π j = 0
    · rw [hP0]; linarith [hC_nn j]
    · have hPpos : 0 < permCompletion p π j := lt_of_le_of_ne hP_nn (Ne.symm hP0)
      nlinarith [hsumS]
  refine ⟨π, hresp, hpt, ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by have := mul_le_mul_of_nonneg_left (hpt j) (hw j); linarith

/-- Dyadic interval upper endpoint `τ_ℓ := 2^ℓ` in the `HSSW '97` interval-indexed LP. -/
def dyadicTau (ℓ : ℕ) : ℚ := (2 : ℚ) ^ ℓ

/-- Dyadic interval lower bound `τLB_ℓ := 1` for `ℓ = 0` and `2^{ℓ - 1}` for `ℓ ≥ 1`. -/
def dyadicTauLB (ℓ : ℕ) : ℚ := if ℓ = 0 then 1 else (2 : ℚ) ^ (ℓ - 1)

/-- Dedicated window completion upper bound: `2^{ℓ + 2} - 1 ≤ 8 * dyadicTauLB ℓ` for all `ℓ`. -/
theorem dyadic_window_le_eight_lb (ℓ : ℕ) : (2 : ℚ) ^ (ℓ + 2) - 1 ≤ 8 * dyadicTauLB ℓ := by
  cases ℓ with
  | zero => norm_num [dyadicTauLB]
  | succ k =>
    simp only [dyadicTauLB, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hpow : (2 : ℚ) ^ (k + 1 + 2) = 8 * (2 : ℚ) ^ k := by ring
    linarith

/-- Pruned interval-indexed LP solution for `R | r_j | ∑ w_j C_j` (`HSSW '97` Section 4). -/
structure IntervalLPSol (m L n : ℕ) (p : Fin m → Fin n → ℚ) (r w : Fin n → ℚ) where
  -- Fractional assignment `x_{i, ℓ, j} ≥ 0`.
  x : Fin m → Fin L → Fin n → ℚ
  -- Nonnegativity of `x`.
  nonneg : ∀ i ℓ j, 0 ≤ x i ℓ j
  -- Every job is fully assigned across machine-interval pairs.
  assign : ∀ j, ∑ i : Fin m, ∑ ℓ : Fin L, x i ℓ j = 1
  -- Machine-interval load capacity `∑_j p_{ij} x_{i,ℓ,j} ≤ 2^ℓ`.
  cap : ∀ i ℓ, ∑ j : Fin n, p i j * x i ℓ j ≤ dyadicTau ℓ.1
  -- Processing-time pruning `p_{ij} > 2^ℓ ⟹ x_{i,ℓ,j} = 0`.
  proc_pruned : ∀ i ℓ j, dyadicTau ℓ.1 < p i j → x i ℓ j = 0
  -- Release-time pruning `r_j > 2^ℓ ⟹ x_{i,ℓ,j} = 0`.
  rel_pruned : ∀ i ℓ j, dyadicTau ℓ.1 < r j → x i ℓ j = 0

/-- Interval-LP objective lower bound `∑_i ∑_ℓ ∑_j w_j τLB_ℓ x_{i, ℓ, j}`. -/
def intervalLPVal {m L n : ℕ} {p : Fin m → Fin n → ℚ} {r w : Fin n → ℚ}
    (lp : IntervalLPSol m L n p r w) : ℚ :=
  ∑ i : Fin m, ∑ ℓ : Fin L, ∑ j : Fin n, (w j * dyadicTauLB ℓ.1) * lp.x i ℓ j

/-- **HSSW '97 Interval-LP `8`-Approximation for `R | r_j | ∑ w_j C_j`
(`hssw97_interval_lp_eight_approx`, composing Module 1's `shmoys_tardos_bicriteria_rounding`):**
Invokes Shmoys–Tardos `(1, 2)` bicriteria rounding over the `m * L` machine-interval slots to
produce non-overlapping release-respecting windows `[2^{ℓ + 1} - 1, 2^{ℓ + 2} - 1]` achieving total
weighted completion time at most `8 * intervalLPVal lp`. -/
theorem hssw97_interval_lp_eight_approx {m L n : ℕ}
    {p : Fin m → Fin n → ℚ} {r w : Fin n → ℚ}
    (hp : ∀ i j, 0 ≤ p i j) (hw : ∀ j, 0 ≤ w j) (lp : IntervalLPSol m L n p r w) :
    ∃ (mach : Fin n → Fin m) (intv : Fin n → Fin L),
      (∀ j : Fin n, r j ≤ (2 : ℚ) ^ ((intv j).1 + 1) - 1) ∧
      (∀ (i : Fin m) (ℓ : Fin L),
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => mach j = i ∧ intv j = ℓ), p i j) ≤
          ((2 : ℚ) ^ (ℓ.1 + 2) - 1) - ((2 : ℚ) ^ (ℓ.1 + 1) - 1)) ∧
      (∀ ℓ₁ ℓ₂ : Fin L, ℓ₁ < ℓ₂ →
        (2 : ℚ) ^ (ℓ₁.1 + 2) - 1 ≤ (2 : ℚ) ^ (ℓ₂.1 + 1) - 1) ∧
      ∑ j : Fin n, w j * ((2 : ℚ) ^ ((intv j).1 + 2) - 1) ≤ 8 * intervalLPVal lp := by
  classical
  let e : Fin m × Fin L ≃ Fin (m * L) := finProdFinEquiv
  let gapInst : GAPInst (m * L) n :=
    { cost := fun slot j => w j * dyadicTauLB (e.symm slot).2.1
      proc := fun slot j => p (e.symm slot).1 j
      cost_nonneg := fun slot j => mul_nonneg (hw j) (by unfold dyadicTauLB; split_ifs <;> positivity)
      proc_nonneg := fun slot j => hp _ _ }
  let T : Fin (m * L) → ℚ := fun slot => dyadicTau (e.symm slot).2.1
  let gapLP : GAPPrunedLPSol gapInst T :=
    { x := fun slot j => lp.x (e.symm slot).1 (e.symm slot).2 j
      nonneg := fun slot j => lp.nonneg _ _ _
      assign := fun j => by
        rw [← Equiv.sum_comp e (fun slot => lp.x (e.symm slot).1 (e.symm slot).2 j)]
        simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]; exact lp.assign j
      load_le := fun slot => lp.cap (e.symm slot).1 (e.symm slot).2
      pruned := fun slot j hgt => lp.proc_pruned (e.symm slot).1 (e.symm slot).2 j hgt }
  obtain ⟨a, hcost, hload, hsupp⟩ := shmoys_tardos_bicriteria_rounding gapInst T gapLP
  let mach : Fin n → Fin m := fun j => (e.symm (a j)).1
  let intv : Fin n → Fin L := fun j => (e.symm (a j)).2
  refine ⟨mach, intv, ?_, ?_, ?_, ?_⟩
  · intro j
    have hr_le : r j ≤ dyadicTau (intv j).1 := by
      by_contra hgt; linarith [hsupp j, lp.rel_pruned (mach j) (intv j) j (not_le.mp hgt)]
    have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ (intv j).1 := one_le_pow₀ (by norm_num)
    have hpow : (2 : ℚ) ^ ((intv j).1 + 1) = 2 * (2 : ℚ) ^ (intv j).1 := by ring
    unfold dyadicTau at hr_le; linarith
  · intro i ℓ
    have hfilt_eq : Finset.univ.filter (fun j : Fin n => mach j = i ∧ intv j = ℓ) =
        Finset.univ.filter (fun j : Fin n => a j = e (i, ℓ)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mach, intv]
      exact ⟨fun ⟨h1, h2⟩ => (e.symm_apply_eq).mp (Prod.ext h1 h2),
        fun h => by rw [h, Equiv.symm_apply_apply]; exact ⟨rfl, rfl⟩⟩
    have hgap_eq : gapIntegralLoad gapInst a (e (i, ℓ)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => mach j = i ∧ intv j = ℓ), p i j := by
      unfold gapIntegralLoad; rw [hfilt_eq]
      exact Finset.sum_congr rfl fun j _ => by simp [gapInst]
    have hwidth : ((2 : ℚ) ^ (ℓ.1 + 2) - 1) - ((2 : ℚ) ^ (ℓ.1 + 1) - 1) = 2 * dyadicTau ℓ.1 := by
      unfold dyadicTau; ring
    rw [hwidth, ← hgap_eq]; simpa [T] using hload (e (i, ℓ))
  · intro ℓ₁ ℓ₂ hlt
    have hpow : (2 : ℚ) ^ (ℓ₁.1 + 2) ≤ (2 : ℚ) ^ (ℓ₂.1 + 1) :=
      pow_le_pow_right₀ (by norm_num) (by have := Fin.lt_def.mp hlt; omega)
    linarith
  · have hlp_eq : gapLPCost gapInst gapLP.x = intervalLPVal lp := by
      unfold gapLPCost intervalLPVal
      rw [← Equiv.sum_comp e (fun slot => ∑ j : Fin n, gapInst.cost slot j * gapLP.x slot j)]
      simp only [Fintype.sum_prod_type, gapInst, gapLP, Equiv.symm_apply_apply]
    have h8 : ∑ j : Fin n, w j * ((2 : ℚ) ^ ((intv j).1 + 2) - 1) ≤ 8 * gapIntegralCost gapInst a := by
      unfold gapIntegralCost; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hmul := mul_le_mul_of_nonneg_left (dyadic_window_le_eight_lb (intv j).1) (hw j)
      dsimp only [gapInst, intv] at hmul ⊢; linarith
    linarith [hcost, hlp_eq, h8]

/-! ## Section 3: Goemans–Queyranne–Schulz–Skutella–Wang '02 `e / (e - 1)` `α`-Point Rounding -/

/-- Greedy non-preemptive single-machine completion times by position under permutation order `π`. -/
noncomputable def listSchedPos {n : ℕ} (r p : Fin n → ℝ) (π : Equiv.Perm (Fin n)) : ℕ → ℝ
  | 0 => if h : 0 < n then r (π ⟨0, h⟩) + p (π ⟨0, h⟩) else 0
  | k + 1 =>
    if h : k + 1 < n then max (listSchedPos r p π k) (r (π ⟨k + 1, h⟩)) + p (π ⟨k + 1, h⟩) else 0

/-- Completion time of job `j` under non-preemptive list scheduling in order `π`. -/
noncomputable def listSchedCompletion {n : ℕ} (r p : Fin n → ℝ) (π : Equiv.Perm (Fin n))
    (j : Fin n) : ℝ :=
  listSchedPos r p π (π.symm j).1

/-- Busy-block decomposition of greedy list scheduling: every position `k < n` completes a contiguous
busy block starting at some `r (π k₀)` (`k₀ ≤ k`). -/
theorem listSchedPos_busy_block {n : ℕ} (r p : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    ∀ k : ℕ, k < n →
      ∃ k₀ : Fin n, k₀.1 ≤ k ∧
        listSchedPos r p π k =
          r (π k₀) + ∑ q ∈ Finset.univ.filter (fun q : Fin n => k₀.1 ≤ q.1 ∧ q.1 ≤ k), p (π q) := by
  intro k
  induction k with
  | zero =>
    intro hk; refine ⟨⟨0, hk⟩, le_rfl, ?_⟩
    simp only [listSchedPos, hk, ↓reduceDIte]
    have hfilt : Finset.univ.filter (fun q : Fin n => 0 ≤ q.1 ∧ q.1 ≤ 0) = {⟨0, hk⟩} := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_singleton]
  | succ k ih =>
    intro hk; simp only [listSchedPos, hk, ↓reduceDIte]
    rcases le_total (listSchedPos r p π k) (r (π ⟨k + 1, hk⟩)) with hidle | hbusy
    · rw [max_eq_right hidle]; refine ⟨⟨k + 1, hk⟩, le_rfl, ?_⟩
      have hfilt : Finset.univ.filter (fun q : Fin n => k + 1 ≤ q.1 ∧ q.1 ≤ k + 1) = {⟨k + 1, hk⟩} := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_singleton]
    · rw [max_eq_left hbusy]; obtain ⟨k₀, hk₀_le, hblk⟩ := ih (by omega); refine ⟨k₀, by omega, ?_⟩
      have hfilt : Finset.univ.filter (fun q : Fin n => k₀.1 ≤ q.1 ∧ q.1 ≤ k + 1) =
          insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun q : Fin n => k₀.1 ≤ q.1 ∧ q.1 ≤ k)) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      have hnotmem : (⟨k + 1, hk⟩ : Fin n) ∉ Finset.univ.filter (fun q : Fin n => k₀.1 ≤ q.1 ∧ q.1 ≤ k) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hfilt, Finset.sum_insert hnotmem, hblk]; ring

/-- Preemptive single-machine schedule with cumulative work fractions `P j t ∈ [0, 1]` and
`α`-points `tAlpha j α` (`GQSSW '02`, `doi:10.1137/s089548019936223x`). -/
structure PreemptiveAlphaSchedule (n : ℕ) (r p : Fin n → ℝ) where
  -- Preemptive completion time `C_j^P ≥ 0`.
  C_P : Fin n → ℝ
  -- Cumulative processed fraction `P j t ∈ [0, 1]` of job `j` by time `t`.
  P : Fin n → ℝ → ℝ
  -- `α`-point `t_j(α)` when job `j` reaches fraction `α`.
  tAlpha : Fin n → ℝ → ℝ
  -- Nonnegativity of `C_P`.
  C_P_nonneg : ∀ j, 0 ≤ C_P j
  -- Fraction bounds `0 ≤ P j t ≤ 1`.
  P_nonneg : ∀ j t, 0 ≤ P j t
  P_le_one : ∀ j t, P j t ≤ 1
  -- Monotonicity of cumulative work in time `t`.
  P_mono : ∀ j {t₁ t₂}, t₁ ≤ t₂ → P j t₁ ≤ P j t₂
  -- Single-machine capacity over any interval `[t₁, t₂]`.
  cap_interval : ∀ {t₁ t₂}, t₁ ≤ t₂ → ∑ k : Fin n, p k * (P k t₂ - P k t₁) ≤ t₂ - t₁
  -- Total work completed by time `t ≥ 0` is at most `t`.
  cap_prefix : ∀ {t}, 0 ≤ t → ∑ k : Fin n, p k * P k t ≤ t
  -- Every `α`-point lies in `[r_j, C_j^P]`.
  release_le_tAlpha : ∀ j {α}, 0 < α → α ≤ 1 → r j ≤ tAlpha j α
  tAlpha_le_CP : ∀ j {α}, 0 < α → α ≤ 1 → tAlpha j α ≤ C_P j
  -- Defining `α`-point threshold bounds.
  P_le_alpha_of_le_tAlpha : ∀ k {t α}, 0 < α → α ≤ 1 → t ≤ tAlpha k α → P k t ≤ α
  alpha_le_P_of_tAlpha_le : ∀ k {t α}, 0 < α → α ≤ 1 → tAlpha k α ≤ t → α ≤ P k t

/-- Existence of a non-decreasing sorting permutation for real keys `f : Fin n → ℝ`. -/
private theorem exists_nondecreasing_perm_real :
    ∀ (n : ℕ) (f : Fin n → ℝ), ∃ π : Equiv.Perm (Fin n), ∀ a b : Fin n, a ≤ b → f (π a) ≤ f (π b)
  | 0, _ => ⟨Equiv.refl _, fun a => Fin.elim0 a⟩
  | k + 1, f => by
    classical
    obtain ⟨jMin, _, hjMin⟩ :=
      Finset.exists_min_image (Finset.univ : Finset (Fin (k + 1))) f Finset.univ_nonempty
    let swap0 : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 jMin
    obtain ⟨πTail, hπTail⟩ := exists_nondecreasing_perm_real k (fun i => f (swap0 i.succ))
    let liftTail : Equiv.Perm (Fin (k + 1)) :=
      { toFun := Fin.cases 0 (fun i => (πTail i).succ)
        invFun := Fin.cases 0 (fun i => (πTail.symm i).succ)
        left_inv := fun x => Fin.cases (by simp) (fun i => by simp) x
        right_inv := fun x => Fin.cases (by simp) (fun i => by simp) x }
    refine ⟨liftTail.trans swap0, fun a b hab => ?_⟩
    refine Fin.cases (fun b _ => ?_) (fun a' b hab => ?_) a b hab
    · simp only [Equiv.trans_apply, liftTail, Equiv.coe_fn_mk, Fin.cases_zero, swap0,
        Equiv.swap_apply_left]
      exact hjMin _ (Finset.mem_univ _)
    · refine Fin.cases (fun hab => absurd (Fin.le_iff_val_le_val.mp hab) (Nat.not_succ_le_zero _))
        (fun b' hab => ?_) b hab
      exact hπTail a' b' (Fin.le_iff_val_le_val.mpr (Nat.le_of_succ_le_succ hab))

/-- Pointwise `α`-point upper bound envelope `U_j(α)` for job `j`. -/
noncomputable def gqsswEnvelope {n : ℕ} {r p : Fin n → ℝ}
    (S : PreemptiveAlphaSchedule n r p) (j : Fin n) (α : ℝ) : ℝ :=
  S.C_P j + ∑ k : Fin n, if α ≤ S.P k (S.C_P j) then p k * (1 - S.P k (S.C_P j) + α) else 0

/-- **Pointwise Busy-Block `α`-Point Bound (`gqssw_pointwise_alpha_bound`):**
For every `α ∈ (0, 1]`, sorting by `tAlpha · α` gives `listSchedCompletion r p π j ≤ gqsswEnvelope S j α`. -/
theorem gqssw_pointwise_alpha_bound {n : ℕ} {r p : Fin n → ℝ} (hp : ∀ k, 0 ≤ p k)
    (S : PreemptiveAlphaSchedule n r p) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (π : Equiv.Perm (Fin n)) (hord : ∀ a b : Fin n, a ≤ b → S.tAlpha (π a) α ≤ S.tAlpha (π b) α)
    (j : Fin n) :
    listSchedCompletion r p π j ≤ gqsswEnvelope S j α := by
  classical
  unfold listSchedCompletion gqsswEnvelope
  obtain ⟨k₀, hk₀_le, hblk⟩ := listSchedPos_busy_block r p π (π.symm j).1 (π.symm j).isLt
  rw [hblk]
  let B := (Finset.univ.filter (fun q : Fin n => k₀.1 ≤ q.1 ∧ q.1 ≤ (π.symm j).1)).image π
  have hsumB : ∑ q ∈ Finset.univ.filter (fun q : Fin n => k₀.1 ≤ q.1 ∧ q.1 ≤ (π.symm j).1),
      p (π q) = ∑ k ∈ B, p k := (Finset.sum_image (fun _ _ _ _ h => π.injective h)).symm
  rw [hsumB]
  let t₀ : ℝ := r (π k₀)
  have ht₀_le : ∀ k ∈ B, t₀ ≤ S.tAlpha k α := fun k hk => by
    rcases Finset.mem_image.mp hk with ⟨q, hq, rfl⟩
    exact le_trans (S.release_le_tAlpha (π k₀) hα0 hα1)
      (hord k₀ q (Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp hq).2.1))
  have htA_le : ∀ k ∈ B, S.tAlpha k α ≤ S.C_P j := fun k hk => by
    rcases Finset.mem_image.mp hk with ⟨q, hq, rfl⟩
    have h1 := hord q (π.symm j) (Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp hq).2.2)
    rw [Equiv.apply_symm_apply] at h1; exact le_trans h1 (S.tAlpha_le_CP j hα0 hα1)
  have ht₀_CP : t₀ ≤ S.C_P j := by
    have hk₀_mem : π k₀ ∈ B := Finset.mem_image.mpr
      ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hk₀_le⟩, rfl⟩
    exact le_trans (ht₀_le _ hk₀_mem) (htA_le _ hk₀_mem)
  have hcapB : ∑ k ∈ B, p k * (S.P k (S.C_P j) - S.P k t₀) ≤ S.C_P j - t₀ :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun k _ _ =>
      mul_nonneg (hp k) (sub_nonneg.mpr (S.P_mono k ht₀_CP))) (S.cap_interval ht₀_CP)
  have hB_bound : ∑ k ∈ B, p k * (1 - S.P k (S.C_P j) + S.P k t₀) ≤
      ∑ k : Fin n, if α ≤ S.P k (S.C_P j) then p k * (1 - S.P k (S.C_P j) + α) else 0 := by
    refine le_trans (Finset.sum_le_sum fun k hk => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun k _ _ => ?_)
    · have hα_le := S.alpha_le_P_of_tAlpha_le k hα0 hα1 (htA_le k hk)
      have hP_le := S.P_le_alpha_of_le_tAlpha k hα0 hα1 (ht₀_le k hk)
      simp only [hα_le, ↓reduceIte]; nlinarith [hp k]
    · split_ifs
      · exact mul_nonneg (hp k) (by linarith [S.P_le_one k (S.C_P j)])
      · exact le_rfl
  have hsum_id : (∑ k ∈ B, p k) - (∑ k ∈ B, p k * (S.P k (S.C_P j) - S.P k t₀)) =
      ∑ k ∈ B, p k * (1 - S.P k (S.C_P j) + S.P k t₀) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  linarith

/-- Exact FTC antiderivative identity for `GQSSW '02`:
`∫_0^1 (if α ≤ β then 1 - β + α else 0) * e^α dα = β` for all `β ∈ [0, 1]`. -/
theorem gqssw_exact_exp_kernel_integral {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (∫ α in (0 : ℝ)..1, (if α ≤ β then 1 - β + α else 0) * Real.exp α) = β ∧
    IntervalIntegrable (fun α : ℝ => (if α ≤ β then 1 - β + α else 0) * Real.exp α)
      MeasureTheory.volume 0 1 := by
  let g : ℝ → ℝ := fun α => (if α ≤ β then 1 - β + α else 0) * Real.exp α
  let f : ℝ → ℝ := fun α => (1 - β + α) * Real.exp α
  have hf_int : IntervalIntegrable f MeasureTheory.volume 0 β := (by fun_prop : Continuous f).intervalIntegrable 0 β
  have hg_eq_left : Set.EqOn g f (Set.uIoc 0 β) := fun α hα => by
    rw [Set.uIoc_of_le hβ0] at hα; simp only [g, f, hα.2, ↓reduceIte]
  have hg_int_left : IntervalIntegrable g MeasureTheory.volume 0 β :=
    hf_int.congr_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun α hα => (hg_eq_left hα).symm)
  have hg_eq_right : Set.EqOn g (fun _ => 0) (Set.uIoc β 1) := fun α hα => by
    rw [Set.uIoc_of_le hβ1] at hα; simp only [g, not_le.mpr hα.1, ↓reduceIte, zero_mul]
  have hg_int_right : IntervalIntegrable g MeasureTheory.volume β 1 :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun α hα => (hg_eq_right hα).symm)
  have hint_left : (∫ α in (0 : ℝ)..β, g α) = β := by
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun α hα => hg_eq_left hα)]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) β, HasDerivAt (fun α => (α - β) * Real.exp α) (f x) x := by
      intro x _
      have hprod := ((hasDerivAt_id x).sub_const β).mul (Real.hasDerivAt_exp x)
      have hf : (1 : ℝ) * Real.exp x + (x - β) * Real.exp x = f x := by dsimp only [f]; ring
      rw [← hf]; exact hprod
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hf_int]; simp
  have hint_right : (∫ α in β..1, g α) = 0 := by
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun α hα => hg_eq_right hα),
      intervalIntegral.integral_zero]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hg_int_left hg_int_right
  exact ⟨by rw [← hsplit, hint_left, hint_right, add_zero], hg_int_left.trans hg_int_right⟩

/-- **Goemans–Queyranne–Schulz–Skutella–Wang '02 `e / (e - 1)` `α`-Point Rounding Theorem
(`gqssw02_alpha_point_e_over_e_minus_one_approx`, *SIAM J. Discrete Math.* 15(2):165–177,
`doi:10.1137/s089548019936223x`):**
For every valid preemptive schedule `S`, there exists a deterministic non-preemptive permutation
schedule `π` achieving weighted completion time at most `(e / (e - 1)) * ∑_j w_j C_j^P`. -/
theorem gqssw02_alpha_point_e_over_e_minus_one_approx {n : ℕ} {r p w : Fin n → ℝ}
    (hp : ∀ k, 0 ≤ p k) (hw : ∀ j, 0 ≤ w j) (S : PreemptiveAlphaSchedule n r p) :
    ∃ π : Equiv.Perm (Fin n),
      ∑ j : Fin n, w j * listSchedCompletion r p π j ≤
        (Real.exp 1 / (Real.exp 1 - 1)) * ∑ j : Fin n, w j * S.C_P j := by
  classical
  obtain ⟨πStar, _, hπStar_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm (Fin n)))
      (fun π => ∑ j : Fin n, w j * listSchedCompletion r p π j) ⟨Equiv.refl _, Finset.mem_univ _⟩
  let M : ℝ := ∑ j : Fin n, w j * listSchedCompletion r p πStar j
  let G : ℝ → ℝ := fun α => ∑ j : Fin n, w j * gqsswEnvelope S j α
  have hM_le_pos : ∀ α : ℝ, 0 < α → α ≤ 1 → M ≤ G α := fun α hα0 hα1 => by
    obtain ⟨π_α, hπ_α⟩ := exists_nondecreasing_perm_real n (fun j => S.tAlpha j α)
    exact le_trans (hπStar_min π_α (Finset.mem_univ _))
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (gqssw_pointwise_alpha_bound hp S hα0 hα1 π_α hπ_α j) (hw j))
  have hM_le_zero : M ≤ G 0 := by
    let C_lip : ℝ := (∑ j : Fin n, w j) * (∑ k : Fin n, p k)
    have hC_nn : 0 ≤ C_lip := mul_nonneg (Finset.sum_nonneg fun j _ => hw j) (Finset.sum_nonneg fun k _ => hp k)
    have hstep : ∀ α : ℝ, 0 < α → α ≤ 1 → M ≤ G 0 + α * C_lip := fun α hα0 hα1 => by
      have hC_exp : α * C_lip = ∑ j : Fin n, w j * (∑ k : Fin n, p k * α) := by
        dsimp only [C_lip]
        calc α * ((∑ j : Fin n, w j) * ∑ k : Fin n, p k)
            = ∑ j : Fin n, α * (w j * ∑ k : Fin n, p k) := by
              rw [Finset.sum_mul, Finset.mul_sum]
          _ = ∑ j : Fin n, w j * ∑ k : Fin n, p k * α :=
              Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul]; ring
      have hG_le : G α ≤ G 0 + α * C_lip := by
        rw [hC_exp]; dsimp only [G]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (hw j)
        unfold gqsswEnvelope; rw [add_assoc, ← Finset.sum_add_distrib]
        refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
        have hβ0 := S.P_nonneg k (S.C_P j); have hβ1 := S.P_le_one k (S.C_P j)
        simp only [hβ0, ↓reduceIte]
        by_cases hαβ : α ≤ S.P k (S.C_P j)
        · simp only [hαβ, ↓reduceIte]; linarith
        · simp only [hαβ, ↓reduceIte]; nlinarith [hp k]
      exact le_trans (hM_le_pos α hα0 hα1) hG_le
    by_contra hlt
    have hgap : 0 < M - G 0 := sub_pos.mpr (not_le.mp hlt)
    let α₀ : ℝ := min 1 ((M - G 0) / (2 * (C_lip + 1)))
    have hbound := hstep α₀ (lt_min zero_lt_one (div_pos hgap (by linarith))) (min_le_left _ _)
    have hprod : α₀ * C_lip ≤ (M - G 0) / 2 := le_trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hC_nn)
      (by rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith)
    linarith
  have hM_le_Icc : ∀ α ∈ Set.Icc (0 : ℝ) 1, M * Real.exp α ≤ G α * Real.exp α := fun α hα =>
    mul_le_mul_of_nonneg_right (by
      by_cases h0 : α = 0
      · rw [h0]; exact hM_le_zero
      · exact hM_le_pos α (lt_of_le_of_ne hα.1 (Ne.symm h0)) hα.2) (le_of_lt (Real.exp_pos α))
  have hexp_int1 : (∫ α in (0 : ℝ)..1, Real.exp α) = Real.exp 1 - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_exp x)
      (Real.continuous_exp.intervalIntegrable 0 1), Real.exp_zero]
  have hj_int : ∀ j : Fin n,
      (∫ α in (0 : ℝ)..1, gqsswEnvelope S j α * Real.exp α) ≤ Real.exp 1 * S.C_P j ∧
      IntervalIntegrable (fun α : ℝ => gqsswEnvelope S j α * Real.exp α) MeasureTheory.volume 0 1 := by
    intro j
    have hexp_int : IntervalIntegrable (fun α : ℝ => S.C_P j * Real.exp α) MeasureTheory.volume 0 1 :=
      (continuous_const.mul Real.continuous_exp).intervalIntegrable 0 1
    have hterm_int : ∀ k : Fin n,
        (∫ α in (0 : ℝ)..1,
          (if α ≤ S.P k (S.C_P j) then p k * (1 - S.P k (S.C_P j) + α) else 0) * Real.exp α) =
          p k * S.P k (S.C_P j) ∧
        IntervalIntegrable (fun α : ℝ =>
          (if α ≤ S.P k (S.C_P j) then p k * (1 - S.P k (S.C_P j) + α) else 0) * Real.exp α)
          MeasureTheory.volume 0 1 := fun k => by
      have hk := gqssw_exact_exp_kernel_integral (S.P_nonneg k (S.C_P j)) (S.P_le_one k (S.C_P j))
      have heq_fn : (fun α : ℝ =>
          (if α ≤ S.P k (S.C_P j) then p k * (1 - S.P k (S.C_P j) + α) else 0) * Real.exp α) =
          (fun α : ℝ => p k * ((if α ≤ S.P k (S.C_P j) then 1 - S.P k (S.C_P j) + α else 0) * Real.exp α)) := by
        funext α; split_ifs <;> ring
      rw [heq_fn]; exact ⟨by rw [intervalIntegral.integral_const_mul, hk.1], hk.2.const_mul (p k)⟩
    have hsum_int : IntervalIntegrable (fun α : ℝ =>
        ∑ k : Fin n, (if α ≤ S.P k (S.C_P j) then p k * (1 - S.P k (S.C_P j) + α) else 0) * Real.exp α)
        MeasureTheory.volume 0 1 := by
      convert IntervalIntegrable.sum Finset.univ (fun k _ => (hterm_int k).2) using 1
      ext α; simp
    have hfn_eq : (fun α : ℝ => gqsswEnvelope S j α * Real.exp α) =
        (fun α : ℝ => S.C_P j * Real.exp α +
          ∑ k : Fin n, (if α ≤ S.P k (S.C_P j) then p k * (1 - S.P k (S.C_P j) + α) else 0) * Real.exp α) := by
      funext α; unfold gqsswEnvelope; rw [add_mul, Finset.sum_mul]
    rw [hfn_eq]
    refine ⟨?_, hexp_int.add hsum_int⟩
    rw [intervalIntegral.integral_add hexp_int hsum_int,
      intervalIntegral.integral_const_mul, hexp_int1,
      intervalIntegral.integral_finsetSum fun k _ => (hterm_int k).2]
    have hsum_val : (∑ k : Fin n, ∫ α in (0 : ℝ)..1,
        (if α ≤ S.P k (S.C_P j) then p k * (1 - S.P k (S.C_P j) + α) else 0) * Real.exp α) =
        ∑ k : Fin n, p k * S.P k (S.C_P j) := Finset.sum_congr rfl fun k _ => (hterm_int k).1
    rw [hsum_val]; linarith [S.cap_prefix (S.C_P_nonneg j)]
  have hG_eq : (fun α : ℝ => G α * Real.exp α) =
      (fun α : ℝ => ∑ j : Fin n, w j * (gqsswEnvelope S j α * Real.exp α)) := by
    funext α; dsimp only [G]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  have hG_int : IntervalIntegrable (fun α : ℝ => G α * Real.exp α) MeasureTheory.volume 0 1 := by
    rw [hG_eq]
    convert IntervalIntegrable.sum Finset.univ (fun j _ => (hj_int j).2.const_mul (w j)) using 1
    ext α; simp
  have hM_int : IntervalIntegrable (fun α : ℝ => M * Real.exp α) MeasureTheory.volume 0 1 :=
    (continuous_const.mul Real.continuous_exp).intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1) hM_int hG_int hM_le_Icc
  have hLHS : (∫ α in (0 : ℝ)..1, M * Real.exp α) = M * (Real.exp 1 - 1) := by
    rw [intervalIntegral.integral_const_mul, hexp_int1]
  have hRHS : (∫ α in (0 : ℝ)..1, G α * Real.exp α) ≤ Real.exp 1 * ∑ j : Fin n, w j * S.C_P j := by
    rw [hG_eq, intervalIntegral.integral_finsetSum fun j _ => (hj_int j).2.const_mul (w j), Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [intervalIntegral.integral_const_mul]
      have := mul_le_mul_of_nonneg_left (hj_int j).1 (hw j); linarith
  have he_pos : (0 : ℝ) < Real.exp 1 - 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
  refine ⟨πStar, ?_⟩
  change M ≤ (Real.exp 1 / (Real.exp 1 - 1)) * ∑ j : Fin n, w j * S.C_P j
  rw [div_mul_eq_mul_div, le_div_iff₀ he_pos]; linarith

/-! ## Section 4: Strong `NP`-Completeness of `1 | r_j | ∑ C_j` and `1 | r_j | ∑ w_j C_j` -/

/-- One-processor non-overlapping schedule predicate matching
`TotalCompletionTimeWithReleaseTimesDefs.lean` and `WeightedCompletionTimeWithReleaseTimesWanted.lean`. -/
def IsOneProcessorSchedule {n : ℕ} (len : Fin n → ℕ) (σ : Fin n → ℕ) : Prop :=
  Function.Injective σ ∧ ∀ t t' : Fin n, σ t' < σ t → σ t' + len t' ≤ σ t

/-- **Chain Criterion for `IsOneProcessorSchedule` (`isOneProcessorSchedule_of_chain`):**
If jobs have positive lengths and a bijection `ord : Fin n ≃ Fin n` satisfies
`σ (ord k) + len (ord k) ≤ σ (ord (k + 1))` for all consecutive `k`, then `σ` is a valid
one-processor schedule. -/
private theorem isOneProcessorSchedule_of_chain {n : ℕ} {len σ : Fin n → ℕ}
    (hlen : ∀ t, 0 < len t) (ord : Equiv.Perm (Fin n))
    (hstep : ∀ (k : ℕ) (hk : k + 1 < n),
      σ (ord ⟨k, by omega⟩) + len (ord ⟨k, by omega⟩) ≤ σ (ord ⟨k + 1, hk⟩)) :
    IsOneProcessorSchedule len σ := by
  have hmono : ∀ a b : Fin n, a.1 < b.1 → σ (ord a) + len (ord a) ≤ σ (ord b) := by
    suffices hd : ∀ (d : ℕ) (a b : Fin n), a.1 + d + 1 = b.1 →
        σ (ord a) + len (ord a) ≤ σ (ord b) by
      intro a b hab; exact hd (b.1 - a.1 - 1) a b (by omega)
    intro d
    induction d with
    | zero => intro a b hab; have h1 := hstep a.1 (by omega)
              have heq : (⟨a.1 + 1, by omega⟩ : Fin n) = b := Fin.ext (by omega)
              simpa [heq] using h1
    | succ d ih =>
      intro a b hab
      let m : Fin n := ⟨a.1 + d + 1, by omega⟩
      have h1 := ih a m rfl
      have h2 := hstep m.1 (by dsimp [m]; omega)
      have hm_eq : (⟨m.1, by omega⟩ : Fin n) = m := Fin.ext rfl
      have heq : (⟨m.1 + 1, by dsimp [m]; omega⟩ : Fin n) = b := Fin.ext (by dsimp [m]; omega)
      have hmpos := hlen (ord m)
      rw [hm_eq, heq] at h2; omega
  have hstrict : ∀ a b : Fin n, a.1 < b.1 → σ (ord a) < σ (ord b) := fun a b hab => by
    have := hmono a b hab; have := hlen (ord a); omega
  refine ⟨fun t₁ t₂ h => ?_, fun t t' hlt => ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (fun he => hne (ord.symm.injective he))) with h1 | h2
    · have := hstrict (ord.symm t₁) (ord.symm t₂) h1; simp only [Equiv.apply_symm_apply] at this; omega
    · have := hstrict (ord.symm t₂) (ord.symm t₁) h2; simp only [Equiv.apply_symm_apply] at this; omega
  · rcases lt_trichotomy (ord.symm t').1 (ord.symm t).1 with h1 | hEq | h2
    · simpa only [Equiv.apply_symm_apply] using hmono (ord.symm t') (ord.symm t) h1
    · have := ord.symm.injective (Fin.ext hEq); rw [this] at hlt; exact absurd hlt (lt_irrefl _)
    · have := hstrict (ord.symm t) (ord.symm t') h2; simp only [Equiv.apply_symm_apply] at this; omega

/-- **Fundamental Packing Lemma for One-Processor Schedules (`oneProc_sum_len_le_gap`):**
For any non-empty subset `S` of jobs scheduled in `[lo, hi]`, `lo + ∑ t ∈ S, len t ≤ hi`. -/
theorem oneProc_sum_len_le_gap {n : ℕ} {len σ : Fin n → ℕ} (hσ : IsOneProcessorSchedule len σ) :
    ∀ (S : Finset (Fin n)) (lo hi : ℕ), S.Nonempty →
      (∀ t ∈ S, lo ≤ σ t ∧ σ t + len t ≤ hi) → lo + ∑ t ∈ S, len t ≤ hi := by
  classical
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro lo hi hne hbd
    obtain ⟨tMax, htMax_mem, htMax_ge⟩ := Finset.exists_max_image S σ hne
    let S' := S.erase tMax
    have hsplit : ∑ t ∈ S, len t = ∑ t ∈ S', len t + len tMax := by
      have := Finset.add_sum_erase S len htMax_mem; dsimp only [S']; omega
    rw [hsplit]
    by_cases hS' : S'.Nonempty
    · have hrec := ih S' (Finset.erase_ssubset htMax_mem) lo (σ tMax) hS' fun t ht => by
        have ht_ne := (Finset.mem_erase.mp ht).1; have ht_S := (Finset.mem_erase.mp ht).2
        have hlt : σ t < σ tMax := lt_of_le_of_ne (htMax_ge t ht_S) (fun heq => ht_ne (hσ.1 heq))
        exact ⟨(hbd t ht_S).1, hσ.2 tMax t hlt⟩
      have := (hbd tMax htMax_mem).2; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS', Finset.sum_empty, zero_add]
      have := hbd tMax htMax_mem; omega

/-- Concrete instance of `1 | r_j | ∑ C_j` matching
`TotalCompletionTimeWithReleaseTimesInstance = List (ℕ × ℕ) × ℕ`. -/
abbrev TotalCompletionReleaseInst := List (ℕ × ℕ) × ℕ

/-- Well-formedness of `TotalCompletionReleaseInst`. -/
def TotalCompletionReleaseWellFormed (i : TotalCompletionReleaseInst) : Prop :=
  (∀ x ∈ i.1, 0 < x.1) ∧ 0 < i.2

/-- Feasibility of `TotalCompletionReleaseInst`. -/
def TotalCompletionReleaseFeasible (i : TotalCompletionReleaseInst) : Prop :=
  ∃ σ : Fin i.1.length → ℕ,
    IsOneProcessorSchedule (fun t => (i.1.get t).1) σ ∧
    (∀ t, (i.1.get t).2 ≤ σ t) ∧
    ∑ t : Fin i.1.length, (σ t + (i.1.get t).1) ≤ i.2

/-- Decidable polynomial-time `NP` verifier for `TotalCompletionReleaseInst`. -/
def checkTotalCompletionRelease (i : TotalCompletionReleaseInst) (σ : Fin i.1.length → ℕ) : Bool :=
  (List.finRange i.1.length).all (fun t =>
    decide ((i.1.get t).2 ≤ σ t) &&
    (List.finRange i.1.length).all (fun t' =>
      decide (t = t' ∨ (σ t ≠ σ t' ∧ (σ t' < σ t → σ t' + (i.1.get t').1 ≤ σ t))))) &&
  decide (∑ t : Fin i.1.length, (σ t + (i.1.get t).1) ≤ i.2)

/-- Exact soundness and completeness of `checkTotalCompletionRelease`. -/
theorem checkTotalCompletionRelease_eq_true_iff (i : TotalCompletionReleaseInst)
    (σ : Fin i.1.length → ℕ) :
    checkTotalCompletionRelease i σ = true ↔
      IsOneProcessorSchedule (fun t => (i.1.get t).1) σ ∧
      (∀ t, (i.1.get t).2 ≤ σ t) ∧ ∑ t : Fin i.1.length, (σ t + (i.1.get t).1) ≤ i.2 := by
  unfold checkTotalCompletionRelease IsOneProcessorSchedule
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_implies]
  refine ⟨fun ⟨hmain, hsum⟩ => ⟨⟨fun t₁ t₂ heq => ?_, fun t t' hlt => ?_⟩, fun t => (hmain t).1, hsum⟩,
    fun ⟨⟨hinj, hpack⟩, hrel, hsum⟩ => ⟨fun t => ⟨hrel t, fun t' => ?_⟩, hsum⟩⟩
  · exact ((hmain t₁).2 t₂).elim id (fun h => absurd heq h.1)
  · exact ((hmain t).2 t').elim (fun heq => absurd (heq ▸ hlt) (lt_irrefl _)) (fun h => h.2 hlt)
  · exact if h : t = t' then Or.inl h else Or.inr ⟨fun heq => h (hinj heq), hpack t t'⟩

/-- Concrete instance of `1 | r_j | ∑ w_j C_j` matching
`WeightedCompletionTimeWithReleaseTimesInstance = List (ℕ × ℕ × ℕ) × ℕ`. -/
abbrev WeightedCompletionReleaseInst := List (ℕ × ℕ × ℕ) × ℕ

/-- Well-formedness of `WeightedCompletionReleaseInst`. -/
def WeightedCompletionReleaseWellFormed (i : WeightedCompletionReleaseInst) : Prop :=
  (∀ x ∈ i.1, 0 < x.1 ∧ 0 < x.2.2) ∧ 0 < i.2

/-- Feasibility of `WeightedCompletionReleaseInst`. -/
def WeightedCompletionReleaseFeasible (i : WeightedCompletionReleaseInst) : Prop :=
  ∃ σ : Fin i.1.length → ℕ,
    IsOneProcessorSchedule (fun t => (i.1.get t).1) σ ∧
    (∀ t, (i.1.get t).2.1 ≤ σ t) ∧
    ∑ t : Fin i.1.length, (i.1.get t).2.2 * (σ t + (i.1.get t).1) ≤ i.2

/-- Decidable polynomial-time `NP` verifier for `WeightedCompletionReleaseInst`. -/
def checkWeightedCompletionRelease (i : WeightedCompletionReleaseInst)
    (σ : Fin i.1.length → ℕ) : Bool :=
  (List.finRange i.1.length).all (fun t =>
    decide ((i.1.get t).2.1 ≤ σ t) &&
    (List.finRange i.1.length).all (fun t' =>
      decide (t = t' ∨ (σ t ≠ σ t' ∧ (σ t' < σ t → σ t' + (i.1.get t').1 ≤ σ t))))) &&
  decide (∑ t : Fin i.1.length, (i.1.get t).2.2 * (σ t + (i.1.get t).1) ≤ i.2)

/-- Exact soundness and completeness of `checkWeightedCompletionRelease`. -/
theorem checkWeightedCompletionRelease_eq_true_iff (i : WeightedCompletionReleaseInst)
    (σ : Fin i.1.length → ℕ) :
    checkWeightedCompletionRelease i σ = true ↔
      IsOneProcessorSchedule (fun t => (i.1.get t).1) σ ∧
      (∀ t, (i.1.get t).2.1 ≤ σ t) ∧
      ∑ t : Fin i.1.length, (i.1.get t).2.2 * (σ t + (i.1.get t).1) ≤ i.2 := by
  unfold checkWeightedCompletionRelease IsOneProcessorSchedule
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_implies]
  refine ⟨fun ⟨hmain, hsum⟩ => ⟨⟨fun t₁ t₂ heq => ?_, fun t t' hlt => ?_⟩, fun t => (hmain t).1, hsum⟩,
    fun ⟨⟨hinj, hpack⟩, hrel, hsum⟩ => ⟨fun t => ⟨hrel t, fun t' => ?_⟩, hsum⟩⟩
  · exact ((hmain t₁).2 t₂).elim id (fun h => absurd heq h.1)
  · exact ((hmain t).2 t').elim (fun heq => absurd (heq ▸ hlt) (lt_irrefl _)) (fun h => h.2 hlt)
  · exact if h : t = t' then Or.inl h else Or.inr ⟨fun heq => h (hinj heq), hpack t t'⟩

/-- Base item shift `D := m * B + 2` for `3-PARTITION → 1 | r_j | ∑ C_j`. -/
def relRedD (m B : ℕ) : ℕ := m * B + 2

/-- Block gap width `G := 3 * D + B`. -/
def relRedG (m B : ℕ) : ℕ := 3 * relRedD m B + B

/-- Item-weight slack `Slack := (3 * m * (m + 1) / 2) * B`. -/
def relRedSlack (m B : ℕ) : ℕ := (3 * m * (m + 1) / 2) * B

/-- Barrier block length `L := Slack + 1`. -/
def relRedL (m B : ℕ) : ℕ := relRedSlack m B + 1

/-- Release time `R_b := b * (G + L) + G` of the `b`-th barrier block. -/
def relRedR (m B b : ℕ) : ℕ := b * (relRedG m B + relRedL m B) + relRedG m B

/-- Ideal sum of completion times of all `m * L` unit barrier jobs. -/
def relRedKBar (m B : ℕ) : ℕ :=
  ∑ b : Fin m, ∑ i : Fin (relRedL m B), (relRedR m B b.1 + i.1 + 1)

/-- Total completion-time threshold `K` for `3-PARTITION → 1 | r_j | ∑ C_j`. -/
def relRedK (m B : ℕ) : ℕ :=
  relRedKBar m B + 3 * (m * (m - 1) / 2) * relRedL m B +
    (3 * m * (3 * m + 1) / 2) * relRedD m B + relRedSlack m B

/-- Explicit task list of `3-PARTITION → 1 | r_j | ∑ C_j`. -/
def relRedTasks (inst : ThreePartInst) : List (ℕ × ℕ) :=
  (inst.weights.map fun a => (relRedD inst.m inst.B + a, 0)) ++
    ((List.finRange inst.m).flatMap fun b =>
      List.replicate (relRedL inst.m inst.B) (1, relRedR inst.m inst.B b.1))

/-- **Direct Strong `3-PARTITION → 1 | r_j | ∑ C_j` Reduction (`reduce3PartToTotalCompletionRelease`):**
Maps `m = 0` to `([(1, 0)], 1)` and `m ≥ 1` to `(relRedTasks inst, relRedK inst.m inst.B)`. -/
def reduce3PartToTotalCompletionRelease (inst : ThreePartInst) : TotalCompletionReleaseInst :=
  if inst.m = 0 then ([(1, 0)], 1) else (relRedTasks inst, relRedK inst.m inst.B)

/-- Exact length `3 * m + m * L` of `relRedTasks inst`. -/
theorem relRedTasks_length (inst : ThreePartInst) :
    (relRedTasks inst).length = 3 * inst.m + inst.m * relRedL inst.m inst.B := by
  unfold relRedTasks
  rw [List.length_append, List.length_map, inst.hlen, flatMap_replicate_length, List.length_finRange]

/-- Entry lookup for an item task `j < 3 * m` inside `relRedTasks inst`. -/
private theorem relRedTasks_get_item (inst : ThreePartInst) (j : Fin (3 * inst.m))
    (hj : j.1 < (relRedTasks inst).length) :
    (relRedTasks inst).get ⟨j.1, hj⟩ =
      (relRedD inst.m inst.B + inst.weights[j.1]'(inst.hlen.symm ▸ j.2), 0) := by
  rw [List.get_eq_getElem]; unfold relRedTasks
  have hlt : j.1 < (inst.weights.map fun a => (relRedD inst.m inst.B + a, 0)).length := by
    rw [List.length_map, inst.hlen]; exact j.2
  rw [List.getElem_append_left hlt, List.getElem_map]

/-- Entry lookup for a barrier task `(b, i)` at offset `3 * m + b * L + i` inside `relRedTasks inst`. -/
private theorem relRedTasks_get_barrier (inst : ThreePartInst) (b : Fin inst.m)
    (i : Fin (relRedL inst.m inst.B))
    (hidx : 3 * inst.m + (b.1 * relRedL inst.m inst.B + i.1) < (relRedTasks inst).length) :
    (relRedTasks inst).get ⟨3 * inst.m + (b.1 * relRedL inst.m inst.B + i.1), hidx⟩ =
      (1, relRedR inst.m inst.B b.1) := by
  have hdef : relRedTasks inst = (inst.weights.map fun a => (relRedD inst.m inst.B + a, 0)) ++
      ((List.range inst.m).flatMap fun x =>
        List.replicate (relRedL inst.m inst.B) (1, relRedR inst.m inst.B x)) := by
    unfold relRedTasks; rw [← List.map_coe_finRange_eq_range (n := inst.m), List.flatMap_map]
  have hlen1 : (inst.weights.map fun a => (relRedD inst.m inst.B + a, 0)).length = 3 * inst.m := by
    rw [List.length_map, inst.hlen]
  have hlen2 : ((List.range inst.m).flatMap fun x =>
      List.replicate (relRedL inst.m inst.B) (1, relRedR inst.m inst.B x)).length =
      inst.m * relRedL inst.m inst.B := by rw [flatMap_replicate_length, List.length_range]
  have hlt_b : b.1 * relRedL inst.m inst.B + i.1 < inst.m * relRedL inst.m inst.B := by
    have h1 := Nat.mul_le_mul_right (relRedL inst.m inst.B) b.isLt; rw [Nat.add_one_mul] at h1; omega
  rw [List.get_eq_getElem]
  have helem : getElem (relRedTasks inst) (3 * inst.m + (b.1 * relRedL inst.m inst.B + i.1)) hidx =
      getElem ((inst.weights.map fun a => (relRedD inst.m inst.B + a, 0)) ++
        ((List.range inst.m).flatMap fun x =>
          List.replicate (relRedL inst.m inst.B) (1, relRedR inst.m inst.B x)))
        (3 * inst.m + (b.1 * relRedL inst.m inst.B + i.1)) (by rw [List.length_append, hlen1, hlen2]; omega) :=
    list_getElem_eq_of_eq hdef _ _ _
  change getElem (relRedTasks inst) (3 * inst.m + (b.1 * relRedL inst.m inst.B + i.1)) hidx = _
  rw [helem, List.getElem_append_right (by rw [hlen1]; exact Nat.le_add_right _ _)]
  simp only [hlen1, Nat.add_sub_cancel_left]
  exact list_range_flatMap_replicate_getElem (relRedL inst.m inst.B)
    (fun x => (1, relRedR inst.m inst.B x)) inst.m b.1 i.1 b.isLt i.isLt (by rw [hlen2]; exact hlt_b)

/-- **Exact Correctness of `3-PARTITION → 1 | r_j | ∑ C_j` (`reduce3PartToTotalCompletionRelease_iff`):**
For every well-formed `3-PARTITION` instance `inst`, `reduce3PartToTotalCompletionRelease inst` is
well-formed and feasible if and only if `ThreePartYes inst`. -/
theorem reduce3PartToTotalCompletionRelease_iff (inst : ThreePartInst)
    (hwf : ThreePartWellFormed inst) :
    TotalCompletionReleaseWellFormed (reduce3PartToTotalCompletionRelease inst) ∧
    (ThreePartYes inst ↔ TotalCompletionReleaseFeasible (reduce3PartToTotalCompletionRelease inst)) := by
  classical
  by_cases hm0 : inst.m = 0
  · simp only [reduce3PartToTotalCompletionRelease, hm0, ↓reduceIte]
    refine ⟨⟨by simp, by omega⟩, ⟨fun _ => ?_, fun _ => ?_⟩⟩
    · refine ⟨fun _ => 0, ⟨fun a b _ => by fin_cases a; fin_cases b; rfl,
        fun a b hlt => by fin_cases a; fin_cases b; exact absurd hlt (lt_irrefl _)⟩,
        fun t => by fin_cases t; simp, by simp⟩
    · refine ⟨fun i => Fin.elim0 (⟨i.1, by omega⟩ : Fin 0), fun b => Fin.elim0 (⟨b.1, by omega⟩ : Fin 0)⟩
  have hm_pos : 0 < inst.m := Nat.pos_of_ne_zero hm0
  have hB_pos : 0 < inst.B := by
    have hlen_pos : 0 < inst.weights.length := by rw [inst.hlen]; omega
    have h2 := (hwf.1 _ (List.getElem_mem hlen_pos)).2; omega
  simp only [reduce3PartToTotalCompletionRelease, hm0, ↓reduceIte]
  let m := inst.m; let B := inst.B; let D := relRedD m B; let G := relRedG m B
  let Slack := relRedSlack m B; let L := relRedL m B
  have hL_pos : 0 < L := by dsimp [L, relRedL]; omega
  have hD_pos : 0 < D := by dsimp [D, relRedD]; omega
  have hlen := relRedTasks_length inst
  let eTask : Fin (3 * m) ⊕ (Fin m × Fin L) ≃ Fin (relRedTasks inst).length :=
    (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans
      ((finSumFinEquiv).trans (finCongr hlen.symm))
  have heTask_item : ∀ j : Fin (3 * m),
      (relRedTasks inst).get (eTask (Sum.inl j)) =
        (D + inst.weights[j.1]'(inst.hlen.symm ▸ j.2), 0) := fun j => by
    have hval : (eTask (Sum.inl j)).1 = j.1 := by simp [eTask]
    have hfin : eTask (Sum.inl j) = ⟨j.1, by rw [hlen]; omega⟩ := Fin.ext hval
    rw [hfin]; exact relRedTasks_get_item inst j _
  have heTask_bar : ∀ (b : Fin m) (i : Fin L),
      (relRedTasks inst).get (eTask (Sum.inr (b, i))) = (1, relRedR m B b.1) := fun b i => by
    have hval : (eTask (Sum.inr (b, i))).1 = 3 * m + (b.1 * L + i.1) := by
      simp only [eTask, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
        finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
        finProdFinEquiv, Equiv.coe_fn_mk]
      ring
    have hlt : 3 * m + (b.1 * L + i.1) < (relRedTasks inst).length := by
      rw [hlen]
      have h1 : b.1 * L + i.1 < (b.1 + 1) * L := by rw [Nat.add_one_mul]; omega
      have h2 := lt_of_lt_of_le h1 (Nat.mul_le_mul_right L b.isLt); omega
    have hfin : eTask (Sum.inr (b, i)) = ⟨3 * m + (b.1 * L + i.1), hlt⟩ := Fin.ext hval
    rw [hfin]; exact relRedTasks_get_barrier inst b i hlt
  have hall_len_pos : ∀ t : Fin (relRedTasks inst).length, 0 < ((relRedTasks inst).get t).1 := fun t => by
    rcases eTask.surjective t with ⟨j | ⟨b, i⟩, rfl⟩
    · rw [heTask_item]; dsimp only; omega
    · rw [heTask_bar]; dsimp only; omega
  let wOf (j : Fin (3 * m)) : ℕ := inst.weights[j.1]'(inst.hlen.symm ▸ j.2)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
    exact hall_len_pos ⟨idx, hidx⟩
  · have hK_pos : 0 < relRedKBar m B := by
      unfold relRedKBar
      have hle1 : relRedR m B 0 + 0 + 1 ≤ ∑ i : Fin L, (relRedR m B 0 + i.1 + 1) :=
        Finset.single_le_sum (f := fun i : Fin L => relRedR m B 0 + i.1 + 1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, hL_pos⟩ : Fin L))
      have hle2 : (∑ i : Fin L, (relRedR m B 0 + i.1 + 1)) ≤
          ∑ b : Fin m, ∑ i : Fin L, (relRedR m B b.1 + i.1 + 1) :=
        Finset.single_le_sum (f := fun b : Fin m => ∑ i : Fin L, (relRedR m B b.1 + i.1 + 1))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, hm_pos⟩ : Fin m))
      change 0 < ∑ b : Fin m, ∑ i : Fin L, (relRedR m B b.1 + i.1 + 1)
      omega
    change 0 < relRedK m B
    unfold relRedK; omega
  · -- Forward: pack each triple `S_b` in `[b(G+L), R_b)` and barriers `b` in `[R_b, R_b + L)`.
    rintro ⟨assign, hbin⟩
    have henum : ∀ b : Fin m, ∃ f : Fin 3 ≃ { j : Fin (3 * m) // assign j = b }, True := fun b =>
      ⟨(Fintype.equivFinOfCardEq (by
        rw [Fintype.card_subtype]; exact threePart_subset_card_eq_three hB_pos hwf.1 _ (hbin b))).symm, trivial⟩
    choose fBin _ using henum
    have hbin_sum3 : ∀ b : Fin m, ∑ r : Fin 3, wOf (fBin b r).1 = B := fun b => by
      rw [Equiv.sum_comp (fBin b) (fun x : { j : Fin (3 * m) // assign j = b } => wOf x.1),
        ← Finset.sum_subtype (Finset.univ.filter (fun j : Fin (3 * m) => assign j = b)) (by intro x; simp)]
      exact hbin b
    let slotToTask : Fin m × Fin (3 + L) → Fin (relRedTasks inst).length := fun p =>
      if h3 : p.2.1 < 3 then eTask (Sum.inl (fBin p.1 ⟨p.2.1, h3⟩).1)
      else eTask (Sum.inr (p.1, ⟨p.2.1 - 3, by omega⟩))
    have hslot_inj : Function.Injective slotToTask := by
      intro ⟨b₁, s₁⟩ ⟨b₂, s₂⟩ h; dsimp only [slotToTask] at h
      by_cases h1 : s₁.1 < 3 <;> by_cases h2 : s₂.1 < 3
      · simp only [h1, h2, ↓reduceDIte] at h
        have hj := Sum.inl.inj (eTask.injective h)
        have hb : b₁ = b₂ := by
          have ha1 := (fBin b₁ ⟨s₁.1, h1⟩).2; have ha2 := (fBin b₂ ⟨s₂.1, h2⟩).2
          rw [hj] at ha1; exact ha1.symm.trans ha2
        subst hb; have hr := Fin.mk.inj ((fBin b₁).injective (Subtype.ext hj)); exact Prod.ext rfl (Fin.ext hr)
      · simp only [h1, h2, ↓reduceDIte] at h; cases eTask.injective h
      · simp only [h1, h2, ↓reduceDIte] at h; cases eTask.injective h
      · simp only [h1, h2, ↓reduceDIte] at h
        have hp := Sum.inr.inj (eTask.injective h)
        have hs := Fin.mk.inj (Prod.mk.inj hp).2
        have h3a : 3 ≤ s₁.1 := not_lt.mp h1; have h3b : 3 ≤ s₂.1 := not_lt.mp h2
        exact Prod.ext (Prod.mk.inj hp).1
          (Fin.ext (by rw [← Nat.sub_add_cancel h3a, ← Nat.sub_add_cancel h3b, hs]))
    let eSlot : Fin m × Fin (3 + L) ≃ Fin (relRedTasks inst).length :=
      Equiv.ofBijective slotToTask ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hslot_inj, by simp [hlen]; ring⟩)
    let eChain : Equiv.Perm (Fin (relRedTasks inst).length) :=
      ((finCongr (by rw [hlen]; ring)).trans finProdFinEquiv.symm).trans eSlot
    let slotStart (b : Fin m) (s : Fin (3 + L)) : ℕ :=
      if s.1 < 3 then b.1 * (G + L) + ∑ r ∈ Finset.univ.filter (fun r : Fin 3 => r.1 < s.1), (D + wOf (fBin b r).1)
      else relRedR m B b.1 + (s.1 - 3)
    let σ : Fin (relRedTasks inst).length → ℕ := fun t => let p := eSlot.symm t; slotStart p.1 p.2
    have hσ_slot : ∀ (b : Fin m) (s : Fin (3 + L)), σ (eSlot (b, s)) = slotStart b s := fun b s => by simp [σ]
    have hlen_slot : ∀ (b : Fin m) (s : Fin (3 + L)),
        ((relRedTasks inst).get (eSlot (b, s))).1 = if h3 : s.1 < 3 then D + wOf (fBin b ⟨s.1, h3⟩).1 else 1 :=
      fun b s => by
        change ((relRedTasks inst).get (slotToTask (b, s))).1 = _; dsimp only [slotToTask]
        by_cases h3 : s.1 < 3
        · simp only [h3, ↓reduceDIte, heTask_item, wOf]
        · simp only [h3, ↓reduceDIte, heTask_bar]
    have hstep_chain : ∀ (k : ℕ) (hk : k + 1 < (relRedTasks inst).length),
        σ (eChain ⟨k, by omega⟩) + ((relRedTasks inst).get (eChain ⟨k, by omega⟩)).1 ≤
          σ (eChain ⟨k + 1, hk⟩) := by
      intro k hk; have hpos3L : 0 < 3 + L := by omega
      have hmul_eq : m * (3 + L) = (relRedTasks inst).length := by rw [hlen]; ring
      change σ (eSlot (finProdFinEquiv.symm (⟨k, by rw [hmul_eq]; omega⟩ : Fin (m * (3 + L))))) +
          ((relRedTasks inst).get
            (eSlot (finProdFinEquiv.symm (⟨k, by rw [hmul_eq]; omega⟩ : Fin (m * (3 + L)))))).1 ≤
        σ (eSlot (finProdFinEquiv.symm (⟨k + 1, by rw [hmul_eq]; exact hk⟩ : Fin (m * (3 + L)))))
      generalize hp1_def : finProdFinEquiv.symm (⟨k, by rw [hmul_eq]; omega⟩ : Fin (m * (3 + L))) = p1
      generalize hp2_def : finProdFinEquiv.symm (⟨k + 1, by rw [hmul_eq]; exact hk⟩ : Fin (m * (3 + L))) = p2
      rw [hσ_slot, hσ_slot, hlen_slot]
      have hp1_1 : p1.1.1 = k / (3 + L) := by rw [← hp1_def]; rfl
      have hp1_2 : p1.2.1 = k % (3 + L) := by rw [← hp1_def]; rfl
      have hp2_1 : p2.1.1 = (k + 1) / (3 + L) := by rw [← hp2_def]; rfl
      have hp2_2 : p2.2.1 = (k + 1) % (3 + L) := by rw [← hp2_def]; rfl
      have hdiv := Nat.div_add_mod k (3 + L)
      by_cases hwrap : p1.2.1 + 1 < 3 + L
      · have hk1_eq : k + 1 = (3 + L) * (k / (3 + L)) + (k % (3 + L) + 1) := by omega
        have hrem_lt : k % (3 + L) + 1 < 3 + L := by omega
        have hsame_b : p2.1 = p1.1 := Fin.ext (by
          rw [hp2_1, hp1_1, hk1_eq, Nat.mul_add_div hpos3L, Nat.div_eq_of_lt hrem_lt, Nat.add_zero])
        have hsucc_s : p2.2.1 = p1.2.1 + 1 := by
          rw [hp2_2, hk1_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt, hp1_2]
        rw [hsame_b]
        by_cases h1 : p1.2.1 < 3
        · have hins : Finset.univ.filter (fun r : Fin 3 => r.1 < p1.2.1 + 1) =
              insert ⟨p1.2.1, h1⟩ (Finset.univ.filter (fun r : Fin 3 => r.1 < p1.2.1)) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
          have hnot : (⟨p1.2.1, h1⟩ : Fin 3) ∉ Finset.univ.filter (fun r : Fin 3 => r.1 < p1.2.1) := by simp
          by_cases h2 : p2.2.1 < 3
          · dsimp only [slotStart]; simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
            rw [hsucc_s, hins, Finset.sum_insert (f := fun r : Fin 3 => D + wOf (fBin p1.1 r).1) hnot]; omega
          · have hp1_eq : p1.2.1 = 2 := by omega
            have hall3 : Finset.univ.filter (fun r : Fin 3 => r.1 < 3) = Finset.univ := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact r.isLt
            have hsumG : ∑ r : Fin 3, (D + wOf (fBin p1.1 r).1) = G := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, hbin_sum3]; rfl
            have hsum_add : (∑ r ∈ Finset.univ.filter (fun r : Fin 3 => r.1 < p1.2.1),
                (D + wOf (fBin p1.1 r).1)) + (D + wOf (fBin p1.1 ⟨p1.2.1, h1⟩).1) = G := by
              rw [add_comm, ← Finset.sum_insert (f := fun r : Fin 3 => D + wOf (fBin p1.1 r).1) hnot,
                ← hins, hp1_eq, hall3, hsumG]
            dsimp only [slotStart]; simp only [h1, h2, ↓reduceIte, ↓reduceDIte]; unfold relRedR
            change p1.1.1 * (G + L) + (∑ r ∈ Finset.univ.filter (fun r : Fin 3 => r.1 < p1.2.1),
                (D + wOf (fBin p1.1 r).1)) + (D + wOf (fBin p1.1 ⟨p1.2.1, h1⟩).1) ≤
              p1.1.1 * (G + L) + G + (p2.2.1 - 3)
            omega
        · have h2 : ¬ (p2.2.1 < 3) := by omega
          dsimp only [slotStart]; simp only [h1, h2, ↓reduceIte, ↓reduceDIte]; omega
      · have hp1_last : p1.2.1 = 2 + L := by have := p1.2.isLt; omega
        have hk1_wrap : k + 1 = (3 + L) * (k / (3 + L) + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        have hnext_b : p2.1.1 = p1.1.1 + 1 := by rw [hp2_1, hp1_1, hk1_wrap, Nat.mul_div_right _ hpos3L]
        have hzero_s : p2.2.1 = 0 := by rw [hp2_2, hk1_wrap, Nat.mul_mod_right]
        have h1 : ¬ (p1.2.1 < 3) := by omega
        have h2 : p2.2.1 < 3 := by omega
        have hem : Finset.univ.filter (fun r : Fin 3 => r.1 < 0) = ∅ := by ext r; simp
        dsimp only [slotStart]; simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        rw [hzero_s, hnext_b, hem, Finset.sum_empty, add_zero, Nat.add_one_mul]; unfold relRedR
        change p1.1.1 * (G + L) + G + (p1.2.1 - 3) + 1 ≤ p1.1.1 * (G + L) + (G + L); omega
    refine ⟨σ, isOneProcessorSchedule_of_chain hall_len_pos eChain hstep_chain, fun t => ?_, ?_⟩
    · rcases eSlot.surjective t with ⟨⟨b, s⟩, rfl⟩
      rw [hσ_slot]; change (slotToTask (b, s) |> (relRedTasks inst).get).2 ≤ slotStart b s
      dsimp only [slotToTask, slotStart]
      by_cases h3 : s.1 < 3
      · simp only [h3, ↓reduceDIte, ↓reduceIte, heTask_item, Nat.zero_le]
      · simp only [h3, ↓reduceDIte, ↓reduceIte, heTask_bar]; omega
    · rw [← Equiv.sum_comp eSlot, Fintype.sum_prod_type]
      have hsplit_s : ∀ b : Fin m,
          ∑ s : Fin (3 + L), (σ (eSlot (b, s)) + ((relRedTasks inst).get (eSlot (b, s))).1) ≤
            (3 * (b.1 * (G + L)) + 6 * D + 3 * B) + ∑ i : Fin L, (relRedR m B b.1 + i.1 + 1) := by
        intro b; rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        refine add_le_add ?_ (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
        · have hpt : ∀ r : Fin 3,
              σ (eSlot (b, finSumFinEquiv (Sum.inl r))) +
                ((relRedTasks inst).get (eSlot (b, finSumFinEquiv (Sum.inl r)))).1 ≤
                b.1 * (G + L) + (r.1 + 1) * D + B := fun r => by
            rw [hσ_slot, hlen_slot]
            have hval_r : (finSumFinEquiv (Sum.inl r : Fin 3 ⊕ Fin L)).1 = r.1 := by
              rw [finSumFinEquiv_apply_left, Fin.val_castAdd]
            have hlt3 : (finSumFinEquiv (Sum.inl r : Fin 3 ⊕ Fin L)).1 < 3 := by rw [hval_r]; exact r.isLt
            dsimp only [slotStart]; simp only [hlt3, ↓reduceIte, ↓reduceDIte]
            rw [show (⟨(finSumFinEquiv (Sum.inl r : Fin 3 ⊕ Fin L)).1, hlt3⟩ : Fin 3) = r from Fin.ext hval_r, hval_r]
            have hadd : (∑ q ∈ Finset.univ.filter (fun q : Fin 3 => q.1 < r.1), (D + wOf (fBin b q).1)) +
                (D + wOf (fBin b r).1) =
                ∑ q ∈ Finset.univ.filter (fun q : Fin 3 => q.1 ≤ r.1), (D + wOf (fBin b q).1) := by
              have hins : Finset.univ.filter (fun q : Fin 3 => q.1 ≤ r.1) =
                  insert r (Finset.univ.filter (fun q : Fin 3 => q.1 < r.1)) := by
                ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
              rw [hins, Finset.sum_insert (by simp), add_comm]
            have hcard : (Finset.univ.filter (fun q : Fin 3 => q.1 ≤ r.1)).card = r.1 + 1 := by
              have hfilt : Finset.univ.filter (fun q : Fin 3 => q.1 ≤ r.1) =
                  Finset.univ.filter (fun q : Fin 3 => q ≤ r) := by
                ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Fin.le_iff_val_le_val.symm
              rw [hfilt, card_fin_le]
            have hwle : ∑ q ∈ Finset.univ.filter (fun q : Fin 3 => q.1 ≤ r.1), wOf (fBin b q).1 ≤ B :=
              hbin_sum3 b ▸ Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            rw [add_assoc, hadd, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard]; omega
          have hs3 := Finset.sum_le_sum fun r (_ : r ∈ (Finset.univ : Finset (Fin 3))) => hpt r
          have hrhs : (∑ r : Fin 3, (b.1 * (G + L) + (r.1 + 1) * D + B)) = 3 * (b.1 * (G + L)) + 6 * D + 3 * B := by
            rw [Fin.sum_univ_three]; change (b.1 * (G + L) + (0 + 1) * D + B) +
              (b.1 * (G + L) + (1 + 1) * D + B) + (b.1 * (G + L) + (2 + 1) * D + B) = _; ring
          rwa [hrhs] at hs3
        · rw [hσ_slot, hlen_slot]
          have hval_i : (finSumFinEquiv (Sum.inr i : Fin 3 ⊕ Fin L)).1 = 3 + i.1 := by
            rw [finSumFinEquiv_apply_right, Fin.val_natAdd]
          have hge3 : ¬ ((finSumFinEquiv (Sum.inr i : Fin 3 ⊕ Fin L)).1 < 3) := by omega
          dsimp only [slotStart]; simp only [hge3, ↓reduceIte, ↓reduceDIte]; rw [hval_i]; omega
      have htot := Finset.sum_le_sum fun b (_ : b ∈ (Finset.univ : Finset (Fin m))) => hsplit_s b
      rw [Finset.sum_add_distrib] at htot
      have hsum_val := two_mul_sum_fin_val m; have hsum_succ := two_mul_sum_fin_succ m
      have h2_item : 2 * ∑ b : Fin m, (3 * (b.1 * (G + L)) + 6 * D + 3 * B) =
          2 * (3 * (m * (m - 1) / 2) * L + (3 * m * (3 * m + 1) / 2) * D + Slack) := by
        have hsum_exp : ∑ b : Fin m, (3 * (b.1 * (G + L)) + 6 * D + 3 * B) =
            3 * (G + L) * (∑ b : Fin m, b.1) + (6 * D + 3 * B) * m := by
          simp_rw [add_assoc]; rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul]
          have : ∑ b : Fin m, 3 * (b.1 * (G + L)) = 3 * (G + L) * ∑ b : Fin m, b.1 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
          rw [this]; ring
        have hm1 : 2 * (m * (m - 1) / 2) = m * (m - 1) := Nat.mul_div_cancel' ⟨∑ b : Fin m, b.1, by omega⟩
        have hm3 : 2 * (3 * m * (3 * m + 1) / 2) = 3 * m * (3 * m + 1) :=
          Nat.mul_div_cancel' ⟨∑ b : Fin (3 * m), (b.1 + 1), (two_mul_sum_fin_succ (3 * m)).symm⟩
        have hms : 2 * (3 * m * (m + 1) / 2) = 3 * m * (m + 1) :=
          Nat.mul_div_cancel' ⟨3 * ∑ b : Fin m, (b.1 + 1), by linarith⟩
        have hsub : m * (m - 1) + m = m * m := by cases m with | zero => omega | succ k => simp; ring
        rw [hsum_exp]; dsimp only [G, relRedG, Slack, relRedSlack]
        clear * - hsum_val hsum_succ hm1 hm3 hms hsub; nlinarith
      change ∑ b : Fin m, ∑ s : Fin (3 + L),
          (σ (eSlot (b, s)) + ((relRedTasks inst).get (eSlot (b, s))).1) ≤ relRedK m B
      unfold relRedK relRedKBar
      change ∑ b : Fin m, ∑ s : Fin (3 + L),
          (σ (eSlot (b, s)) + ((relRedTasks inst).get (eSlot (b, s))).1) ≤
        (∑ b : Fin m, ∑ i : Fin L, (relRedR m B b.1 + i.1 + 1)) +
          3 * (m * (m - 1) / 2) * L + (3 * m * (3 * m + 1) / 2) * D + Slack
      omega
  · -- Backward: sort items `uPerm` and barriers `vPerm`; zero-excess barrier per block slices exact triples!
    rintro ⟨σ, hσ, hrel, hsumK⟩
    obtain ⟨uPerm, huMono⟩ := exists_strictMono_perm_nat (fun j : Fin (3 * m) => σ (eTask (Sum.inl j)))
      (fun a b h => Sum.inl.inj (eTask.injective (hσ.1 h)))
    obtain ⟨vPerm, hvMono⟩ := exists_strictMono_perm_nat
      (fun idx : Fin (m * L) => σ (eTask (Sum.inr (finProdFinEquiv.symm idx))))
      (fun a b h => finProdFinEquiv.symm.injective (Sum.inr.inj (eTask.injective (hσ.1 h))))
    let uTask (k : Fin (3 * m)) := eTask (Sum.inl (uPerm k))
    let vTask (q : Fin (m * L)) := eTask (Sum.inr (finProdFinEquiv.symm (vPerm q)))
    let idxBI (b : Fin m) (i : Fin L) : Fin (m * L) := finProdFinEquiv (b, i)
    have hu_item : ∀ k : Fin (3 * m), (relRedTasks inst).get (uTask k) = (D + wOf (uPerm k), 0) :=
      fun k => heTask_item (uPerm k)
    have hv_bar : ∀ q : Fin (m * L),
        (relRedTasks inst).get (vTask q) = (1, relRedR m B (finProdFinEquiv.symm (vPerm q)).1.1) :=
      fun q => heTask_bar (finProdFinEquiv.symm (vPerm q)).1 (finProdFinEquiv.symm (vPerm q)).2
    have huInj : Function.Injective uTask := fun _ _ h => uPerm.injective (Sum.inl.inj (eTask.injective h))
    have hvInj : Function.Injective vTask := fun _ _ h =>
      vPerm.injective (finProdFinEquiv.symm.injective (Sum.inr.inj (eTask.injective h)))
    have hdisj_uv : ∀ (A : Finset (Fin (3 * m))) (B' : Finset (Fin (m * L))),
        Disjoint (A.image uTask) (B'.image vTask) := fun A B' =>
      Finset.disjoint_left.mpr fun _ h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩; cases eTask.injective hEq
    -- Step 1 (Pigeonhole): `R_b + i ≤ σ (vTask (idxBI b i))`.
    have hbar_lb : ∀ (b : Fin m) (i : Fin L), relRedR m B b.1 + i.1 ≤ σ (vTask (idxBI b i)) := by
      intro b i
      let pref := Finset.univ.filter fun q : Fin (m * L) => q ≤ idxBI b i
      let high := pref.filter fun q => b.1 ≤ (finProdFinEquiv.symm (vPerm q)).1.1
      let low := pref.filter fun q => (finProdFinEquiv.symm (vPerm q)).1.1 < b.1
      have hlow_card : low.card ≤ b.1 * L := by
        have hinj : Function.Injective (fun q : Fin (m * L) => finProdFinEquiv.symm (vPerm q)) :=
          finProdFinEquiv.symm.injective.comp vPerm.injective
        have hsub : low.image (fun q => finProdFinEquiv.symm (vPerm q)) ⊆
            (Finset.univ.filter fun b' : Fin m => b'.1 < b.1) ×ˢ (Finset.univ : Finset (Fin L)) := by
          intro p hp; rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
          exact Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj, Finset.card_product, card_fin_val_lt b.1 (le_of_lt b.isLt),
          Finset.card_univ, Fintype.card_fin] at hle; exact hle
      have hhigh_card : i.1 + 1 ≤ high.card := by
        have hd : Disjoint high low := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
        have hu : high ∪ low = pref := by
          ext q; simp only [high, low, Finset.mem_union, Finset.mem_filter]
          exact ⟨fun h => h.elim And.left And.left,
            fun h => (le_or_gt b.1 _).elim (fun h1 => Or.inl ⟨h, h1⟩) (fun h2 => Or.inr ⟨h, h2⟩)⟩
        have hc : high.card + low.card = (idxBI b i).1 + 1 := by
          rw [← Finset.card_union_of_disjoint hd, hu, card_fin_le]
        have hidx_val : (idxBI b i).1 = b.1 * L + i.1 := by
          change i.1 + L * b.1 = b.1 * L + i.1; ring
        omega
      have hpack := oneProc_sum_len_le_gap hσ (high.image vTask) (relRedR m B b.1)
        (σ (vTask (idxBI b i)) + 1) (Finset.card_pos.mp (by rw [Finset.card_image_of_injective _ hvInj]; omega))
        (fun t ht => by
          rcases Finset.mem_image.mp ht with ⟨q, hq, rfl⟩
          have hq_p := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
          have hq_h := (Finset.mem_filter.mp hq).2
          have hlen1 : ((relRedTasks inst).get (vTask q)).1 = 1 := by rw [hv_bar]
          have hrel_t : relRedR m B (finProdFinEquiv.symm (vPerm q)).1.1 ≤ σ (vTask q) := by
            have := hrel (vTask q); rw [hv_bar] at this; exact this
          have hR_m : relRedR m B b.1 ≤ relRedR m B (finProdFinEquiv.symm (vPerm q)).1.1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hq_h) _
          refine ⟨le_trans hR_m hrel_t, ?_⟩
          change σ (vTask q) + ((relRedTasks inst).get (vTask q)).1 ≤ σ (vTask (idxBI b i)) + 1
          rw [hlen1]
          rcases eq_or_lt_of_le hq_p with rfl | hlt
          · exact le_rfl
          · have h2 : σ (vTask q) + ((relRedTasks inst).get (vTask q)).1 ≤ σ (vTask (idxBI b i)) :=
              hσ.2 (vTask (idxBI b i)) (vTask q) (hvMono q (idxBI b i) hlt)
            rw [hlen1] at h2; omega)
      have hsum1 : ∑ t ∈ high.image vTask, ((relRedTasks inst).get t).1 = high.card := by
        rw [Finset.sum_image (fun _ _ _ _ h => hvInj h)]
        have h1 : ∀ q ∈ high, ((relRedTasks inst).get (vTask q)).1 = 1 := fun q _ => by rw [hv_bar]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
      change relRedR m B b.1 + ∑ t ∈ high.image vTask, ((relRedTasks inst).get t).1 ≤
        σ (vTask (idxBI b i)) + 1 at hpack
      rw [hsum1] at hpack; omega
    -- Step 2: Count items before each barrier `cBar q` and lower-bound items + double count.
    let cBar (q : Fin (m * L)) : ℕ :=
      (Finset.univ.filter fun k : Fin (3 * m) => σ (uTask k) < σ (vTask q)).card
    have hitem_lb : ∀ k : Fin (3 * m),
        (k.1 + 1) * D + (Finset.univ.filter fun q : Fin (m * L) => σ (vTask q) < σ (uTask k)).card ≤
          σ (uTask k) + ((relRedTasks inst).get (uTask k)).1 := by
      intro k
      let S1 := (Finset.univ.filter fun r : Fin (3 * m) => r ≤ k).image uTask
      let S2 := (Finset.univ.filter fun q : Fin (m * L) => σ (vTask q) < σ (uTask k)).image vTask
      have hpack := oneProc_sum_len_le_gap hσ (S1 ∪ S2) 0 (σ (uTask k) + ((relRedTasks inst).get (uTask k)).1)
        ⟨uTask k, Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩)⟩
        (fun t ht => ⟨Nat.zero_le _, by
          rcases Finset.mem_union.mp ht with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨r, hr, rfl⟩
            rcases eq_or_lt_of_le (Finset.mem_filter.mp hr).2 with rfl | hlt
            · exact le_rfl
            · exact le_trans (hσ.2 (uTask k) (uTask r) (huMono r k hlt)) (Nat.le_add_right _ _)
          · rcases Finset.mem_image.mp h2 with ⟨q, hq, rfl⟩
            exact le_trans (hσ.2 (uTask k) (vTask q) (Finset.mem_filter.mp hq).2) (Nat.le_add_right _ _)⟩)
      change 0 + ∑ t ∈ S1 ∪ S2, ((relRedTasks inst).get t).1 ≤
        σ (uTask k) + ((relRedTasks inst).get (uTask k)).1 at hpack
      rw [zero_add, Finset.sum_union (hdisj_uv _ _)] at hpack
      have hS1 : (k.1 + 1) * D ≤ ∑ t ∈ S1, ((relRedTasks inst).get t).1 := by
        rw [Finset.sum_image (fun _ _ _ _ h => huInj h)]
        have hle := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ.filter (fun r : Fin (3 * m) => r ≤ k)) =>
          show D ≤ ((relRedTasks inst).get (uTask r)).1 by rw [hu_item]; exact Nat.le_add_right _ _
        rwa [Finset.sum_const, smul_eq_mul, card_fin_le] at hle
      have hS2 : ∑ t ∈ S2, ((relRedTasks inst).get t).1 =
          (Finset.univ.filter fun q : Fin (m * L) => σ (vTask q) < σ (uTask k)).card := by
        rw [Finset.sum_image (fun _ _ _ _ h => hvInj h)]
        have h1 : ∀ q ∈ Finset.univ.filter (fun q : Fin (m * L) => σ (vTask q) < σ (uTask k)),
            ((relRedTasks inst).get (vTask q)).1 = 1 := fun q _ => by rw [hv_bar]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
      exact le_trans (Nat.add_le_add hS1 (le_of_eq hS2.symm)) hpack
    have hdouble : ∑ k : Fin (3 * m),
          (Finset.univ.filter fun q : Fin (m * L) => σ (vTask q) < σ (uTask k)).card =
        ∑ q : Fin (m * L), (3 * m - cBar q) := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.card_filter]
      have hd : Disjoint (Finset.univ.filter fun k : Fin (3 * m) => σ (uTask k) < σ (vTask q))
          (Finset.univ.filter fun k : Fin (3 * m) => σ (vTask q) < σ (uTask k)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hu : (Finset.univ.filter fun k : Fin (3 * m) => σ (uTask k) < σ (vTask q)) ∪
          (Finset.univ.filter fun k : Fin (3 * m) => σ (vTask q) < σ (uTask k)) = Finset.univ := by
        ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact lt_or_gt_of_ne (fun h => by cases eTask.injective (hσ.1 h))
      have hc : cBar q + (Finset.univ.filter fun k : Fin (3 * m) => σ (vTask q) < σ (uTask k)).card =
          3 * m := by
        dsimp only [cBar]; rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
      omega
    -- Step 3: Nonnegative penalty `Tpen b i` with zero-penalty characterization and sum `≤ Slack < L`!
    let Tpen (b : Fin m) (i : Fin L) : ℤ :=
      ((σ (vTask (idxBI b i)) : ℤ) - ((relRedR m B b.1 + i.1 : ℕ) : ℤ)) +
      ((3 * (b.1 + 1) : ℤ) - (cBar (idxBI b i) : ℤ))
    have hTpen_spec : ∀ (b : Fin m) (i : Fin L),
        0 ≤ Tpen b i ∧
        (Tpen b i = 0 →
          σ (vTask (idxBI b i)) = relRedR m B b.1 + i.1 ∧ cBar (idxBI b i) = 3 * (b.1 + 1)) := by
      intro b i
      have hΔ := hbar_lb b i
      by_cases hc : cBar (idxBI b i) ≤ 3 * (b.1 + 1)
      · exact ⟨by dsimp [Tpen]; omega, fun h0 => by dsimp [Tpen] at h0; omega⟩
      · have hc_gt : 3 * (b.1 + 1) < cBar (idxBI b i) := not_le.mp hc
        let S1 := (Finset.univ.filter fun k : Fin (3 * m) =>
          σ (uTask k) < σ (vTask (idxBI b i))).image uTask
        let S2 := (Finset.univ.filter fun q : Fin (m * L) => q < idxBI b i).image vTask
        have hS1_pos : 0 < S1.card := by
          rw [Finset.card_image_of_injective _ huInj]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) hc_gt
        have hne_u : (S1 ∪ S2).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_union_of_disjoint (hdisj_uv _ _)]
          exact Nat.lt_of_lt_of_le hS1_pos (Nat.le_add_right _ _))
        have hpack := oneProc_sum_len_le_gap hσ (S1 ∪ S2) 0 (σ (vTask (idxBI b i))) hne_u
          (fun t ht => ⟨Nat.zero_le _, by
            rcases Finset.mem_union.mp ht with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨k, hk, rfl⟩
              exact hσ.2 _ _ (Finset.mem_filter.mp hk).2
            · rcases Finset.mem_image.mp h2 with ⟨q, hq, rfl⟩
              exact hσ.2 _ _ (hvMono q _ (Finset.mem_filter.mp hq).2)⟩)
        change 0 + ∑ t ∈ S1 ∪ S2, ((relRedTasks inst).get t).1 ≤ σ (vTask (idxBI b i)) at hpack
        rw [zero_add, Finset.sum_union (hdisj_uv _ _)] at hpack
        have hS1 : cBar (idxBI b i) * D ≤ ∑ t ∈ S1, ((relRedTasks inst).get t).1 := by
          rw [Finset.sum_image (fun _ _ _ _ h => huInj h)]
          have hle := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ.filter
              (fun k : Fin (3 * m) => σ (uTask k) < σ (vTask (idxBI b i)))) =>
            show D ≤ ((relRedTasks inst).get (uTask k)).1 by rw [hu_item]; exact Nat.le_add_right _ _
          rwa [Finset.sum_const, smul_eq_mul] at hle
        have hS2 : ∑ t ∈ S2, ((relRedTasks inst).get t).1 = b.1 * L + i.1 := by
          rw [Finset.sum_image (fun _ _ _ _ h => hvInj h)]
          have h1 : ∀ q ∈ Finset.univ.filter (fun q : Fin (m * L) => q < idxBI b i),
              ((relRedTasks inst).get (vTask q)).1 = 1 := fun q _ => by rw [hv_bar]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, card_fin_lt]
          change i.1 + L * b.1 = b.1 * L + i.1; ring
        have hpos : (1 : ℤ) ≤ Tpen b i := by
          have hpackN : cBar (idxBI b i) * D + (b.1 * L + i.1) ≤ σ (vTask (idxBI b i)) :=
            le_trans (Nat.add_le_add hS1 (le_of_eq hS2.symm)) hpack
          have hpackZ : (cBar (idxBI b i) : ℤ) * ((m : ℤ) * (B : ℤ) + 2) +
              ((b.1 : ℤ) * (L : ℤ) + (i.1 : ℤ)) ≤ (σ (vTask (idxBI b i)) : ℤ) := by
            have hD_eq : (D : ℤ) = (m : ℤ) * (B : ℤ) + 2 := by dsimp [D, relRedD]
            rw [← hD_eq]; exact_mod_cast hpackN
          have hbB : ((b.1 : ℤ) + 1) * (B : ℤ) ≤ (m : ℤ) * (B : ℤ) := by exact_mod_cast Nat.mul_le_mul_right B b.isLt
          have hR_exp : ((relRedR m B b.1 + i.1 : ℕ) : ℤ) =
              3 * ((b.1 : ℤ) + 1) * ((m : ℤ) * (B : ℤ) + 2) + ((b.1 : ℤ) + 1) * (B : ℤ) +
                (b.1 : ℤ) * (L : ℤ) + (i.1 : ℤ) := by
            unfold relRedR relRedG relRedD; push_cast; ring
          have hdiff_ge : (1 : ℤ) ≤ (cBar (idxBI b i) : ℤ) - 3 * ((b.1 : ℤ) + 1) := by omega
          have hmul_ge : ((m : ℤ) * (B : ℤ) + 1) ≤
              ((cBar (idxBI b i) : ℤ) - 3 * ((b.1 : ℤ) + 1)) * ((m : ℤ) * (B : ℤ) + 1) := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hdiff_ge
              (by positivity : (0 : ℤ) ≤ (m : ℤ) * (B : ℤ) + 1)
          dsimp only [Tpen]; clear * - hpackZ hbB hR_exp hmul_ge; linarith
        exact ⟨by omega, fun h0 => by omega⟩
    have hsum_Tpen : ∑ b : Fin m, ∑ i : Fin L, Tpen b i ≤ (Slack : ℤ) := by
      change ∑ t : Fin (relRedTasks inst).length, (σ t + ((relRedTasks inst).get t).1) ≤ relRedK m B at hsumK
      rw [← Equiv.sum_comp eTask, Fintype.sum_sum_type] at hsumK
      have hitem_rew : ∑ j : Fin (3 * m), (σ (eTask (Sum.inl j)) + ((relRedTasks inst).get (eTask (Sum.inl j))).1) =
          ∑ k : Fin (3 * m), (σ (uTask k) + ((relRedTasks inst).get (uTask k)).1) := (Equiv.sum_comp uPerm _).symm
      have hbar_rew : ∑ p : Fin m × Fin L, (σ (eTask (Sum.inr p)) + ((relRedTasks inst).get (eTask (Sum.inr p))).1) =
          ∑ b : Fin m, ∑ i : Fin L, (σ (vTask (idxBI b i)) + 1) := by
        rw [← Equiv.sum_comp finProdFinEquiv.symm, ← Equiv.sum_comp vPerm,
          ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
        have hlen1 : ((relRedTasks inst).get (vTask (idxBI b i))).1 = 1 := by rw [hv_bar]
        dsimp only [vTask, idxBI] at hlen1 ⊢; rw [hlen1]
      rw [hitem_rew, hbar_rew] at hsumK
      have hitem_sum := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin (3 * m)))) => hitem_lb k
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hdouble] at hitem_sum
      have htri : ∑ k : Fin (3 * m), (k.1 + 1) = 3 * m * (3 * m + 1) / 2 := by
        have := two_mul_sum_fin_succ (3 * m); omega
      have hbar_sp : ∑ q : Fin (m * L), (3 * m - cBar q) = ∑ b : Fin m, ∑ i : Fin L, (3 * m - cBar (idxBI b i)) := by
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      rw [htri, hbar_sp] at hitem_sum
      have hc_le : ∀ b i, cBar (idxBI b i) ≤ 3 * m := fun b i => le_trans (Finset.card_filter_le _ _) (by simp)
      have h1N : (3 * m * (3 * m + 1) / 2) * D + (∑ b : Fin m, ∑ i : Fin L, (3 * m - cBar (idxBI b i))) +
          (∑ b : Fin m, ∑ i : Fin L, (σ (vTask (idxBI b i)) + 1)) ≤ relRedK m B := by clear * - hsumK hitem_sum; omega
      have hcast1 : ((∑ b : Fin m, ∑ i : Fin L, (3 * m - cBar (idxBI b i)) : ℕ) : ℤ) =
          ∑ b : Fin m, ∑ i : Fin L, ((3 * m : ℤ) - (cBar (idxBI b i) : ℤ)) := by
        simp only [Nat.cast_sum]; exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by
          rw [Nat.cast_sub (hc_le b i), Nat.cast_mul, Nat.cast_ofNat]
      have hcast2 : ((∑ b : Fin m, ∑ i : Fin L, (σ (vTask (idxBI b i)) + 1) : ℕ) : ℤ) =
          ∑ b : Fin m, ∑ i : Fin L, ((σ (vTask (idxBI b i)) : ℤ) + 1) := by
        simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_one]
      have hcomb_Z : (((3 * m * (3 * m + 1) / 2) * D : ℕ) : ℤ) +
          ∑ b : Fin m, ∑ i : Fin L, ((3 * m : ℤ) - (cBar (idxBI b i) : ℤ)) +
          ∑ b : Fin m, ∑ i : Fin L, ((σ (vTask (idxBI b i)) : ℤ) + 1) ≤ (relRedK m B : ℤ) := by
        have h1Z : (((3 * m * (3 * m + 1) / 2) * D + (∑ b : Fin m, ∑ i : Fin L, (3 * m - cBar (idxBI b i))) +
            (∑ b : Fin m, ∑ i : Fin L, (σ (vTask (idxBI b i)) + 1)) : ℕ) : ℤ) ≤
            (relRedK m B : ℤ) := by exact_mod_cast h1N
        rw [Nat.cast_add, Nat.cast_add, hcast1, hcast2] at h1Z; exact h1Z
      have hconst_id : ∑ b : Fin m, ∑ _i : Fin L, ((3 * m : ℤ) - 3 * ((b.1 : ℤ) + 1)) =
          ((3 * (m * (m - 1) / 2) * L : ℕ) : ℤ) := by
        simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        have hsum_nat : (∑ b : Fin m, (3 * m - 3 * (b.1 + 1))) = 3 * (m * (m - 1) / 2) := by
          have hsplit : (∑ b : Fin m, (3 * m - 3 * (b.1 + 1))) + ∑ b : Fin m, 3 * (b.1 + 1) = 3 * m * m := by
            rw [← Finset.sum_add_distrib,
              Finset.sum_congr rfl fun b _ => Nat.sub_add_cancel (Nat.mul_le_mul_left 3 b.isLt),
              Finset.sum_const, Finset.card_fin, smul_eq_mul]; ring
          have hs := two_mul_sum_fin_succ m; have hv := two_mul_sum_fin_val m
          have hle1 : ∑ b : Fin m, 3 * (b.1 + 1) = 3 * ∑ b : Fin m, (b.1 + 1) := (Finset.mul_sum _ _ _).symm
          have hdiv1 : 2 * (m * (m - 1) / 2) = m * (m - 1) := Nat.mul_div_cancel' ⟨∑ b : Fin m, b.1, hv.symm⟩
          have hsub1 : m * (m - 1) + m = m * m := by cases m with | zero => omega | succ k => simp; ring
          clear * - hsplit hs hle1 hdiv1 hsub1; nlinarith
        have hsum_b : ∑ b : Fin m, ((3 * m : ℤ) - 3 * ((b.1 : ℤ) + 1)) = ((3 * (m * (m - 1) / 2) : ℕ) : ℤ) := by
          have hcast : ((∑ b : Fin m, (3 * m - 3 * (b.1 + 1)) : ℕ) : ℤ) =
              ∑ b : Fin m, ((3 * m : ℤ) - 3 * ((b.1 : ℤ) + 1)) := by
            rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun b _ => by
              rw [Nat.cast_sub (Nat.mul_le_mul_left 3 b.isLt)]; push_cast; ring
          rw [← hcast]; exact_mod_cast hsum_nat
        rw [hsum_b, ← Nat.cast_mul]; congr 1; ring
      have hsplit_eq : (relRedKBar m B : ℤ) + ((3 * (m * (m - 1) / 2) * L : ℕ) : ℤ) +
          ∑ b : Fin m, ∑ i : Fin L, Tpen b i =
          ∑ b : Fin m, ∑ i : Fin L, ((3 * m : ℤ) - (cBar (idxBI b i) : ℤ)) +
          ∑ b : Fin m, ∑ i : Fin L, ((σ (vTask (idxBI b i)) : ℤ) + 1) := by
        have hKBar_cast : (relRedKBar m B : ℤ) =
            ∑ b : Fin m, ∑ i : Fin L, (((relRedR m B b.1 + i.1 : ℕ) : ℤ) + 1) := by
          unfold relRedKBar; rw [Nat.cast_sum]; simp_rw [Nat.cast_sum]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => Nat.cast_succ _
        rw [hKBar_cast, ← hconst_id, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by dsimp only [Tpen]; ring
      have hK_cast : (relRedK m B : ℤ) = (relRedKBar m B : ℤ) + ((3 * (m * (m - 1) / 2) * L : ℕ) : ℤ) +
          (((3 * m * (3 * m + 1) / 2) * D : ℕ) : ℤ) + (Slack : ℤ) := by unfold relRedK; simp only [Nat.cast_add]; rfl
      clear * - hcomb_Z hsplit_eq hK_cast; linarith
    -- Step 4: Pick one zero-penalty barrier `iGood b` per block `b`, then slice every triple `≤ B`!
    have hex_zero : ∀ b : Fin m, ∃ i : Fin L,
        σ (vTask (idxBI b i)) = relRedR m B b.1 + i.1 ∧ cBar (idxBI b i) = 3 * (b.1 + 1) := fun b => by
      have hb_le : ∑ i : Fin L, Tpen b i ≤ (Slack : ℤ) := le_trans
        (Finset.single_le_sum (fun b' _ => Finset.sum_nonneg fun i _ => (hTpen_spec b' i).1) (Finset.mem_univ b))
        hsum_Tpen
      have hex_i : ∃ i : Fin L, Tpen b i = 0 := by
        by_contra hno; push Not at hno
        have hge := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin L))) =>
          show (1 : ℤ) ≤ Tpen b i by have := (hTpen_spec b i).1; have := hno i; omega
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hge
        have : (Slack : ℤ) < (L : ℤ) := by dsimp [L, relRedL]; omega
        omega
      obtain ⟨i, hi0⟩ := hex_i; exact ⟨i, (hTpen_spec b i).2 hi0⟩
    choose iGood hiStart hiCount using hex_zero
    have hprefix_items : ∀ (q : Fin (m * L)) (c : ℕ), cBar q = c →
        ∀ k : Fin (3 * m), σ (uTask k) < σ (vTask q) ↔ k.1 < c := fun q c hc => by
      let S := Finset.univ.filter fun k : Fin (3 * m) => σ (uTask k) < σ (vTask q)
      have hSc : S.card = c := hc
      have hc_le : c ≤ 3 * m := hSc ▸ le_trans (Finset.card_filter_le _ _) (by simp)
      have hS_eq : S = Finset.univ.filter fun k : Fin (3 * m) => k.1 < c := by
        refine Finset.eq_of_subset_of_card_le (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          (by rw [card_fin_val_lt c hc_le, hSc])
        by_contra hge
        have hsub : (Finset.univ.filter fun r : Fin (3 * m) => r ≤ k) ⊆ S := fun r hr =>
          (eq_or_lt_of_le (Finset.mem_filter.mp hr).2).elim (fun h => h ▸ hk)
            (fun hlt => Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, lt_trans (huMono r k hlt) (Finset.mem_filter.mp hk).2⟩)
        have hcard := Finset.card_le_card hsub; rw [card_fin_le] at hcard; omega
      intro k; simpa [S] using Finset.ext_iff.mp hS_eq k
    have htriple_le : ∀ b : Fin m,
        ∑ k ∈ Finset.univ.filter (fun k : Fin (3 * m) => k.1 / 3 = b.1), wOf (uPerm k) ≤ B := by
      intro b
      let Items_b := Finset.univ.filter fun k : Fin (3 * m) => k.1 / 3 = b.1
      have hItems_card : Items_b.card = 3 := by
        have h3m : 3 * b.1 + 3 ≤ 3 * m := by have := Nat.mul_le_mul_left 3 b.isLt; omega
        have hbij : Items_b.card = (Finset.range 3).card :=
          Finset.card_bij (fun k _ => k.1 - 3 * b.1)
            (fun k hk => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hk).2; omega))
            (fun k₁ hk₁ k₂ hk₂ h => Fin.ext (by
              have := (Finset.mem_filter.mp hk₁).2; have := (Finset.mem_filter.mp hk₂).2; omega))
            (fun r hr =>
              let hrl := Finset.mem_range.mp hr
              ⟨⟨3 * b.1 + r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                change (3 * b.1 + r) / 3 = b.1
                rw [Nat.mul_add_div (by omega : 0 < 3), Nat.div_eq_of_lt hrl, Nat.add_zero]⟩,
                by dsimp only; omega⟩)
        rw [hbij, Finset.card_range]
      let S1 := Items_b.image uTask
      have hS1_sum : ∑ t ∈ S1, ((relRedTasks inst).get t).1 = 3 * D + ∑ k ∈ Items_b, wOf (uPerm k) := by
        rw [Finset.sum_image (fun _ _ _ _ h => huInj h),
          Finset.sum_congr rfl fun k _ => show ((relRedTasks inst).get (uTask k)).1 = D + wOf (uPerm k) by rw [hu_item],
          Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hItems_card]
      by_cases hb0 : b.1 = 0
      · let S2 := (Finset.univ.filter fun q : Fin (m * L) => q < idxBI b (iGood b)).image vTask
        have hpack := oneProc_sum_len_le_gap hσ (S1 ∪ S2) 0 (σ (vTask (idxBI b (iGood b))))
          (Finset.card_pos.mp (by rw [Finset.card_union_of_disjoint (hdisj_uv _ _),
            Finset.card_image_of_injective _ huInj, hItems_card]; omega))
          (fun t ht => ⟨Nat.zero_le _, by
            rcases Finset.mem_union.mp ht with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨k, hk, rfl⟩
              have hd := (Finset.mem_filter.mp hk).2
              exact hσ.2 _ _ ((hprefix_items _ _ (hiCount b) k).mpr (by omega))
            · rcases Finset.mem_image.mp h2 with ⟨q, hq, rfl⟩
              exact hσ.2 _ _ (hvMono q _ (Finset.mem_filter.mp hq).2)⟩)
        have hS2 : ∑ t ∈ S2, ((relRedTasks inst).get t).1 = (iGood b).1 := by
          rw [Finset.sum_image (fun _ _ _ _ h => hvInj h),
            Finset.sum_congr rfl fun q _ => show ((relRedTasks inst).get (vTask q)).1 = 1 by rw [hv_bar],
            Finset.sum_const, smul_eq_mul, mul_one, card_fin_lt]
          change (iGood b).1 + L * b.1 = (iGood b).1; rw [hb0, mul_zero, add_zero]
        change 0 + ∑ t ∈ S1 ∪ S2, ((relRedTasks inst).get t).1 ≤ σ (vTask (idxBI b (iGood b))) at hpack
        rw [zero_add, Finset.sum_union (hdisj_uv _ _), hS1_sum, hS2, hiStart b] at hpack
        unfold relRedR relRedG at hpack; rw [hb0, Nat.zero_mul, Nat.zero_add] at hpack
        change 3 * D + ∑ k ∈ Items_b, wOf (uPerm k) + (iGood b).1 ≤ 3 * D + B + (iGood b).1 at hpack
        dsimp only [Items_b] at hpack; omega
      · let bPrev : Fin m := ⟨b.1 - 1, by omega⟩
        let qLo := idxBI bPrev (iGood bPrev); let qHi := idxBI b (iGood b)
        have hqLo_v : qLo.1 = (b.1 - 1) * L + (iGood bPrev).1 := by change (iGood bPrev).1 + L * (b.1 - 1) = _; ring
        have hqHi_v : qHi.1 = b.1 * L + (iGood b).1 := by change (iGood b).1 + L * b.1 = _; ring
        have hstep_L : (b.1 - 1) * L + L = b.1 * L := by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
        have hq_le : qLo.1 ≤ qHi.1 := by have := (iGood bPrev).isLt; omega
        let S2 := (Finset.univ.filter fun q : Fin (m * L) => qLo ≤ q ∧ q < qHi).image vTask
        have hpack := oneProc_sum_len_le_gap hσ (S1 ∪ S2) (σ (vTask qLo)) (σ (vTask qHi))
          (Finset.card_pos.mp (by rw [Finset.card_union_of_disjoint (hdisj_uv _ _),
            Finset.card_image_of_injective _ huInj, hItems_card]; omega))
          (fun t ht => by
            rcases Finset.mem_union.mp ht with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨k, hk, rfl⟩
              have hd := (Finset.mem_filter.mp hk).2
              have hge : σ (vTask qLo) ≤ σ (uTask k) := by
                have hnot : ¬ (σ (uTask k) < σ (vTask qLo)) := by
                  rw [hprefix_items qLo _ (hiCount bPrev) k]; dsimp [bPrev]; omega
                omega
              exact ⟨hge, hσ.2 _ _ ((hprefix_items qHi _ (hiCount b) k).mpr (by omega))⟩
            · rcases Finset.mem_image.mp h2 with ⟨q, hq, rfl⟩
              obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hq).2
              exact ⟨(eq_or_lt_of_le h1).elim (fun h => by rw [h]) (fun h => le_of_lt (hvMono _ _ h)),
                hσ.2 _ _ (hvMono _ _ h2)⟩)
        have hS2 : ∑ t ∈ S2, ((relRedTasks inst).get t).1 = qHi.1 - qLo.1 := by
          rw [Finset.sum_image (fun _ _ _ _ h => hvInj h),
            Finset.sum_congr rfl fun q _ => show ((relRedTasks inst).get (vTask q)).1 = 1 by rw [hv_bar],
            Finset.sum_const, smul_eq_mul, mul_one, card_fin_Ico _ _ hq_le]
        change σ (vTask qLo) + ∑ t ∈ S1 ∪ S2, ((relRedTasks inst).get t).1 ≤ σ (vTask qHi) at hpack
        rw [Finset.sum_union (hdisj_uv _ _), hS1_sum, hS2, hiStart bPrev, hiStart b] at hpack
        have hstep_b : (b.1 - 1) * (G + L) + (G + L) = b.1 * (G + L) := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
        have hR_b : relRedR m B b.1 = b.1 * (G + L) + G := rfl
        have hR_p : relRedR m B bPrev.1 = (b.1 - 1) * (G + L) + G := rfl
        have hG_def : G = 3 * D + B := rfl
        have hdiff_q : qHi.1 - qLo.1 + (iGood bPrev).1 + (b.1 - 1) * L = b.1 * L + (iGood b).1 := by
          rw [hqLo_v, hqHi_v]; omega
        rw [hR_b, hR_p, ← hstep_b, hG_def] at hpack; dsimp only [Items_b] at hpack
        clear * - hpack hstep_L hdiff_q; omega
    let assign : Fin (3 * m) → Fin m := fun j => ⟨(uPerm.symm j).1 / 3, by omega⟩
    have hbin_le : ∀ b : Fin m,
        ∑ j ∈ Finset.univ.filter (fun j : Fin (3 * m) => assign j = b), wOf j ≤ B := fun b => by
      have heq : ∑ j ∈ Finset.univ.filter (fun j : Fin (3 * m) => assign j = b), wOf j =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (3 * m) => k.1 / 3 = b.1), wOf (uPerm k) := by
        symm; refine Finset.sum_nbij uPerm (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Fin.ext (by simp [assign, (Finset.mem_filter.mp hk).2])⟩)
          (fun _ _ _ _ h => uPerm.injective h)
          (fun j hj => ⟨uPerm.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            congrArg Fin.val (Finset.mem_filter.mp hj).2⟩, Equiv.apply_symm_apply _ _⟩)
          (fun _ _ => rfl)
      rw [heq]; exact htriple_le b
    have hsum_all : ∑ b : Fin m,
        ∑ j ∈ Finset.univ.filter (fun j : Fin (3 * m) => assign j = b), wOf j = m * B := by
      rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := assign) (fun _ _ => Finset.mem_univ _)]
      have heqW : ∑ j : Fin (3 * m), wOf j = ∑ j : Fin inst.weights.length, inst.weights[j.1] :=
        Finset.sum_equiv (finCongr inst.hlen.symm) (by simp) fun _ _ => rfl
      rw [heqW, ← list_sum_eq_fin_sum inst.weights, hwf.2]
    refine ⟨assign, fun b => ?_⟩
    by_contra hne
    have hstrict := Finset.sum_lt_sum (fun b' _ => hbin_le b')
      ⟨b, Finset.mem_univ b, lt_of_le_of_ne (hbin_le b) hne⟩
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, hsum_all] at hstrict
    exact lt_irrefl _ hstrict

/-- **Strong `NP`-Completeness Reduction for `1 | r_j | ∑ C_j` (`reduce3SATToTotalCompletionRelease`):**
Discharges `TotalCompletionTimeWithReleaseTimesWanted.lean`. -/
def reduce3SATToTotalCompletionRelease (φ : Formula3SAT) : TotalCompletionReleaseInst :=
  reduce3PartToTotalCompletionRelease (reduce3SATTo3Part φ)

/-- **Strong `NP`-Completeness Theorem for `1 | r_j | ∑ C_j`
(`total_completion_release_np_complete_reduction`):**
For every `3-CNF` formula `φ`, `reduce3SATToTotalCompletionRelease φ` is well-formed and feasible
if and only if `Satisfiable3SAT φ`. -/
theorem total_completion_release_np_complete_reduction (φ : Formula3SAT) :
    TotalCompletionReleaseWellFormed (reduce3SATToTotalCompletionRelease φ) ∧
    (Satisfiable3SAT φ ↔ TotalCompletionReleaseFeasible (reduce3SATToTotalCompletionRelease φ)) := by
  have hgj := gj78_3sat_to_3partition_poly_val φ
  have hred := reduce3PartToTotalCompletionRelease_iff (reduce3SATTo3Part φ) hgj.2.1
  exact ⟨hred.1, hgj.1.trans hred.2⟩

/-- Lift any `1 | r_j | ∑ C_j` instance into `1 | r_j | ∑ w_j C_j` with unit weights `w_j = 1`. -/
def totalToWeightedCompletionRelease (i : TotalCompletionReleaseInst) :
    WeightedCompletionReleaseInst :=
  (i.1.map fun p => (p.1, p.2, 1), i.2)

/-- Exact equivalence between `TotalCompletionRelease` and unit-weight `WeightedCompletionRelease`. -/
theorem totalToWeightedCompletionRelease_iff (i : TotalCompletionReleaseInst)
    (hwf : TotalCompletionReleaseWellFormed i) :
    WeightedCompletionReleaseWellFormed (totalToWeightedCompletionRelease i) ∧
    (TotalCompletionReleaseFeasible i ↔
      WeightedCompletionReleaseFeasible (totalToWeightedCompletionRelease i)) := by
  refine ⟨⟨fun x hx => by rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact ⟨hwf.1 p hp, Nat.zero_lt_one⟩,
    hwf.2⟩, ?_⟩
  let e : Fin i.1.length ≃ Fin (totalToWeightedCompletionRelease i).1.length :=
    finCongr (by simp [totalToWeightedCompletionRelease])
  have hget : ∀ t : Fin i.1.length,
      (totalToWeightedCompletionRelease i).1.get (e t) = ((i.1.get t).1, (i.1.get t).2, 1) := fun t => by
    rw [List.get_eq_getElem, List.get_eq_getElem]
    change getElem (List.map (fun p => (p.1, p.2, 1)) i.1) t.1 (by simp) = _
    rw [List.getElem_map]
  constructor
  · rintro ⟨σ, hσ, hrel, hsum⟩
    refine ⟨fun s => σ (e.symm s), ⟨fun _ _ h => e.symm.injective (hσ.1 h), fun s s' hlt => ?_⟩, fun s => ?_, ?_⟩
    · dsimp only; have hg := hget (e.symm s'); rw [Equiv.apply_symm_apply] at hg; rw [hg]
      exact hσ.2 (e.symm s) (e.symm s') hlt
    · dsimp only; have hg := hget (e.symm s); rw [Equiv.apply_symm_apply] at hg; rw [hg]; exact hrel (e.symm s)
    · rw [← Equiv.sum_comp e]
      have hrew : ∑ t : Fin i.1.length, ((totalToWeightedCompletionRelease i).1.get (e t)).2.2 *
            (σ (e.symm (e t)) + ((totalToWeightedCompletionRelease i).1.get (e t)).1) =
          ∑ t : Fin i.1.length, (σ t + (i.1.get t).1) :=
        Finset.sum_congr rfl fun t _ => by rw [hget t, Equiv.symm_apply_apply, one_mul]
      rw [hrew]; exact hsum
  · rintro ⟨σ, hσ, hrel, hsum⟩
    refine ⟨fun t => σ (e t), ⟨fun _ _ h => e.injective (hσ.1 h), fun t t' hlt => ?_⟩, fun t => ?_, ?_⟩
    · have h1 := hσ.2 (e t) (e t') hlt; dsimp only at h1 ⊢; rw [hget t'] at h1; exact h1
    · have h1 := hrel (e t); dsimp only at h1 ⊢; rw [hget t] at h1; exact h1
    · rw [← Equiv.sum_comp e] at hsum
      have hrew : ∑ t : Fin i.1.length, ((totalToWeightedCompletionRelease i).1.get (e t)).2.2 *
            (σ (e t) + ((totalToWeightedCompletionRelease i).1.get (e t)).1) =
          ∑ t : Fin i.1.length, (σ (e t) + (i.1.get t).1) :=
        Finset.sum_congr rfl fun t _ => by rw [hget t, one_mul]
      rwa [hrew] at hsum

/-- **Strong `NP`-Completeness Reduction for `1 | r_j | ∑ w_j C_j`
(`reduce3SATToWeightedCompletionRelease`):**
Discharges `WeightedCompletionTimeWithReleaseTimesWanted.lean`. -/
def reduce3SATToWeightedCompletionRelease (φ : Formula3SAT) : WeightedCompletionReleaseInst :=
  totalToWeightedCompletionRelease (reduce3SATToTotalCompletionRelease φ)

/-- **Strong `NP`-Completeness Theorem for `1 | r_j | ∑ w_j C_j`
(`weighted_completion_release_np_complete_reduction`):**
For every `3-CNF` formula `φ`, `reduce3SATToWeightedCompletionRelease φ` is well-formed and
feasible if and only if `Satisfiable3SAT φ`. -/
theorem weighted_completion_release_np_complete_reduction (φ : Formula3SAT) :
    WeightedCompletionReleaseWellFormed (reduce3SATToWeightedCompletionRelease φ) ∧
    (Satisfiable3SAT φ ↔
      WeightedCompletionReleaseFeasible (reduce3SATToWeightedCompletionRelease φ)) := by
  have h1 := total_completion_release_np_complete_reduction φ
  have h2 := totalToWeightedCompletionRelease_iff (reduce3SATToTotalCompletionRelease φ) h1.1
  exact ⟨h2.1, h1.2.trans h2.2⟩

/-! ## Section 5: `LRK '78` (`1 | prec | ∑ w_j C_j`, `p_j = 1`) & `DD '00` (`P | size_j, p_j = 1 | ∑ C_j`) -/

/-- Concrete instance of `1 | prec | ∑ w_j C_j` matching
`PrecedenceWeightedCompletionInstance = List (ℕ × ℕ) × List (ℕ × ℕ) × ℕ`. -/
abbrev PrecWeightedCompInst := List (ℕ × ℕ) × List (ℕ × ℕ) × ℕ

/-- Single fold step computing `(elapsed_time, weighted_completion_sum)`. -/
def precWCStep (jobs : List (ℕ × ℕ)) (state : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
  let t := state.1 + (jobs.getD j (0, 0)).1
  (t, state.2 + (jobs.getD j (0, 0)).2 * t)

/-- Total weighted completion time of ordering `order` over `jobs`. -/
def precWC (jobs : List (ℕ × ℕ)) (order : List ℕ) : ℕ :=
  (order.foldl (precWCStep jobs) (0, 0)).2

/-- Well-formedness of `PrecWeightedCompInst`. -/
def PrecWCWellFormed (i : PrecWeightedCompInst) : Prop :=
  ∀ p ∈ i.2.1, p.1 < i.1.length ∧ p.2 < i.1.length ∧ p.1 ≠ p.2

/-- Restricted well-formedness for unit-length positive-weight instances. -/
def PrecWCUnitWellFormed (i : PrecWeightedCompInst) : Prop :=
  PrecWCWellFormed i ∧ (∀ j ∈ i.1, j.1 = 1 ∧ 0 < j.2) ∧ 0 < i.2.2

/-- Feasibility of `PrecWeightedCompInst`. -/
def PrecWCFeasible (i : PrecWeightedCompInst) : Prop :=
  ∃ order : List ℕ,
    order.Perm (List.range i.1.length) ∧
    (∀ p ∈ i.2.1, order.idxOf p.1 < order.idxOf p.2) ∧
    precWC i.1 order ≤ i.2.2

/-- Decidable polynomial-time `NP` verifier for `PrecWeightedCompInst`. -/
def checkPrecWCOrder (i : PrecWeightedCompInst) (order : List ℕ) : Bool :=
  decide (order.length = i.1.length) &&
  decide order.Nodup &&
  (List.range i.1.length).all (fun k => decide (k ∈ order)) &&
  i.2.1.all (fun p => decide (order.idxOf p.1 < order.idxOf p.2)) &&
  decide (precWC i.1 order ≤ i.2.2)

/-- Exact soundness and completeness of `checkPrecWCOrder`. -/
theorem checkPrecWCOrder_eq_true_iff (i : PrecWeightedCompInst) (order : List ℕ) :
    checkPrecWCOrder i order = true ↔
      order.Perm (List.range i.1.length) ∧
      (∀ p ∈ i.2.1, order.idxOf p.1 < order.idxOf p.2) ∧
      precWC i.1 order ≤ i.2.2 := by
  unfold checkPrecWCOrder
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨hlen, hnd⟩, hmem⟩, hprec⟩, hcost⟩
    have hperm : order.Perm (List.range i.1.length) := by
      rw [List.perm_ext_iff_of_nodup hnd List.nodup_range]; intro k
      refine ⟨fun hk => ?_, fun hk => hmem k hk⟩; by_contra hnot
      have hss : (List.range i.1.length).toFinset ⊂ order.toFinset :=
        Finset.ssubset_iff_of_subset (fun x hx => List.mem_toFinset.mpr (hmem x (List.mem_toFinset.mp hx))) |>.mpr
          ⟨k, List.mem_toFinset.mpr hk, fun h => hnot (List.mem_toFinset.mp h)⟩
      have hlt := Finset.card_lt_card hss
      rw [List.toFinset_card_of_nodup List.nodup_range, List.toFinset_card_of_nodup hnd, List.length_range] at hlt
      omega
    exact ⟨hperm, hprec, hcost⟩
  · rintro ⟨hperm, hprec, hcost⟩
    exact ⟨⟨⟨⟨by rw [hperm.length_eq, List.length_range], hperm.nodup_iff.mpr List.nodup_range⟩,
      fun k hk => hperm.mem_iff.mpr hk⟩, hprec⟩, hcost⟩

/-- Exact closed-form evaluation of `foldl (precWCStep jobs) (t0, s0)`. -/
private theorem foldl_precWCStep_eq (jobs : List (ℕ × ℕ)) :
    ∀ (order : List ℕ) (t0 s0 : ℕ),
      (order.foldl (precWCStep jobs) (t0, s0)).1 =
        t0 + ∑ idx : Fin order.length, (jobs.getD (order.get idx) (0, 0)).1 ∧
      (order.foldl (precWCStep jobs) (t0, s0)).2 =
        s0 + ∑ idx : Fin order.length,
          (jobs.getD (order.get idx) (0, 0)).2 *
            (t0 + ∑ r ∈ Finset.univ.filter (fun r : Fin order.length => r ≤ idx),
              (jobs.getD (order.get r) (0, 0)).1)
  | [], t0, s0 => by simp
  | j :: rest, t0, s0 => by
    simp only [List.foldl_cons, precWCStep]
    have ih := foldl_precWCStep_eq jobs rest (t0 + (jobs.getD j (0, 0)).1)
      (s0 + (jobs.getD j (0, 0)).2 * (t0 + (jobs.getD j (0, 0)).1))
    refine ⟨?_, ?_⟩
    · rw [ih.1]; dsimp only [List.length_cons]; rw [Fin.sum_univ_succ]
      simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
        List.getElem_cons_succ]; omega
    · rw [ih.2]; dsimp only [List.length_cons]
      conv_rhs => rw [Fin.sum_univ_succ]
      have h0 : ∑ r ∈ Finset.univ.filter (fun r : Fin (rest.length + 1) => r ≤ 0),
          (jobs.getD ((j :: rest).get r) (0, 0)).1 = (jobs.getD j (0, 0)).1 := by
        have hfilt : Finset.univ.filter (fun r : Fin (rest.length + 1) => r ≤ 0) = {0} := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_zero_iff]
        rw [hfilt, Finset.sum_singleton]; rfl
      have htail : ∀ idx : Fin rest.length,
          t0 + (jobs.getD j (0, 0)).1 +
            ∑ r ∈ Finset.univ.filter (fun r : Fin rest.length => r ≤ idx), (jobs.getD (rest.get r) (0, 0)).1 =
          t0 + ∑ r ∈ Finset.univ.filter (fun r : Fin (rest.length + 1) => r ≤ idx.succ),
            (jobs.getD ((j :: rest).get r) (0, 0)).1 := by
        intro idx
        have hsplit : Finset.univ.filter (fun r : Fin (rest.length + 1) => r ≤ idx.succ) =
            insert 0 ((Finset.univ.filter (fun r : Fin rest.length => r ≤ idx)).image Fin.succ) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
          refine Fin.cases (by simp) (fun r' => ?_) r
          exact ⟨fun h => Or.inr ⟨r', Fin.le_iff_val_le_val.mpr
              (Nat.le_of_succ_le_succ (Fin.le_iff_val_le_val.mp h)), rfl⟩,
            fun h => h.elim (fun h0' => absurd h0' (Fin.succ_ne_zero _))
              (fun ⟨q, hq, hEq⟩ => by
                have hqr : q = r' := Fin.succ_injective _ hEq; subst hqr
                exact Fin.le_iff_val_le_val.mpr (Nat.succ_le_succ (Fin.le_iff_val_le_val.mp hq)))⟩
        rw [hsplit, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Fin.succ_injective _ h)]
        have hz : (j :: rest).get 0 = j := rfl
        have hs : ∀ r' : Fin rest.length, (j :: rest).get r'.succ = rest.get r' := fun _ => rfl
        simp_rw [hz, hs]; omega
      change _ = s0 + ((jobs.getD ((j :: rest).get 0) (0, 0)).2 *
          (t0 + ∑ r ∈ Finset.univ.filter (fun r : Fin (rest.length + 1) => r ≤ 0),
            (jobs.getD ((j :: rest).get r) (0, 0)).1) +
        ∑ idx : Fin rest.length, (jobs.getD ((j :: rest).get idx.succ) (0, 0)).2 *
          (t0 + ∑ r ∈ Finset.univ.filter (fun r : Fin (rest.length + 1) => r ≤ idx.succ),
            (jobs.getD ((j :: rest).get r) (0, 0)).1))
      have hz0 : (j :: rest).get 0 = j := rfl
      have hss : ∀ idx : Fin rest.length, (j :: rest).get idx.succ = rest.get idx := fun _ => rfl
      simp_rw [hz0, hss, h0, ← htail, add_assoc]

/-- Exact finite-sum expression for `precWC jobs order`. -/
theorem precWC_eq_sum (jobs : List (ℕ × ℕ)) (order : List ℕ) :
    precWC jobs order =
      ∑ idx : Fin order.length,
        (jobs.getD (order.get idx) (0, 0)).2 *
          ∑ r ∈ Finset.univ.filter (fun r : Fin order.length => r ≤ idx),
            (jobs.getD (order.get r) (0, 0)).1 := by
  unfold precWC; simpa using (foldl_precWCStep_eq jobs order 0 0).2

/-- Convert `Formula3SAT` into an equivalent `GJS3SAT`. -/
def formula3SATToGJS (φ : Formula3SAT) : GJS3SAT φ.numVars :=
  φ.clauses.map fun c => (⟨c.l1.var, !c.l1.pos⟩, ⟨c.l2.var, !c.l2.pos⟩, ⟨c.l3.var, !c.l3.pos⟩)

/-- Exact equivalence `Satisfiable3SAT φ ↔ IsSat3SAT (formula3SATToGJS φ)`. -/
theorem formula3SATToGJS_iff (φ : Formula3SAT) :
    Satisfiable3SAT φ ↔ IsSat3SAT (formula3SATToGJS φ) := by
  have hlit : ∀ (a : Fin φ.numVars → Bool) (l : Lit3 φ.numVars),
      evalGJS2Lit a ⟨l.var, !l.pos⟩ = evalLit3 a l := fun a l => by
    unfold evalGJS2Lit evalLit3; cases l.pos <;> simp
  refine ⟨fun ⟨a, ha⟩ => ⟨a, fun c hc => by
      rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩
      unfold evalGJS3Clause; rw [hlit, hlit, hlit]; exact ha c0 hc0⟩,
    fun ⟨a, ha⟩ => ⟨a, fun c hc => by
      have hev := ha _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
      unfold evalGJS3Clause at hev; rwa [hlit, hlit, hlit] at hev⟩⟩

/-- Optimal Linear Arrangement (`OLA`) cost `∑_{(u, v) ∈ E(H)} |π(u) - π(v)|`. -/
def olaCost {N : ℕ} (H : GJSGraph N) (π : Equiv.Perm (Fin N)) : ℕ :=
  ((orderedEdges H).map fun e => Int.natAbs (((π e.1).1 : ℤ) - ((π e.2).1 : ℤ))).sum

/-- Decision predicate `HasOLA H K`. -/
def HasOLA {N : ℕ} (H : GJSGraph N) (K : ℕ) : Prop :=
  ∃ π : Equiv.Perm (Fin N), olaCost H π ≤ K

/-- Exact complete-graph linear arrangement identity `6 * ∑_{a < b < N} (b - a) = N * (N² - 1)`. -/
private theorem six_mul_complete_ola_sum :
    ∀ N : ℕ, 6 * (∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b : Fin N => a.1 < b.1), (b.1 - a.1)) =
      N * (N ^ 2 - 1) := by
  intro N
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : (Finset.univ.filter fun b : Fin (k + 1) => (Fin.last k).1 < b.1) = ∅ := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, Fin.val_last]; omega
    rw [hlast, Finset.sum_empty, add_zero]
    have hsplit : ∀ a : Fin k,
        ∑ b ∈ Finset.univ.filter (fun b : Fin (k + 1) => a.castSucc.1 < b.1), (b.1 - a.castSucc.1) =
        (∑ b ∈ Finset.univ.filter (fun b : Fin k => a.1 < b.1), (b.1 - a.1)) + (k - a.1) := fun a => by
      have hset : Finset.univ.filter (fun b : Fin (k + 1) => a.castSucc.1 < b.1) =
          insert (Fin.last k) ((Finset.univ.filter (fun b : Fin k => a.1 < b.1)).image Fin.castSucc) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_image, Fin.val_castSucc]
        refine Fin.lastCases (by simp [a.isLt]) (fun b' => ?_) b
        exact ⟨fun hlt => Or.inr ⟨b', by simpa using hlt, rfl⟩,
          fun h => h.elim (fun he => absurd he (Fin.castSucc_ne_last _))
            (fun ⟨q, hq, hEq⟩ => by have := Fin.castSucc_injective _ hEq; subst this; simpa using hq)⟩
      rw [hset, Finset.sum_insert (by simp [Fin.castSucc_ne_last]),
        Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective _ h)]
      simp only [Fin.val_last, Fin.val_castSucc]; omega
    simp_rw [hsplit, Finset.sum_add_distrib]
    have htri : 2 * ∑ a : Fin k, (k - a.1) = k * (k + 1) := by
      have hbij : ∑ a : Fin k, (k - a.1) = ∑ a : Fin k, (a.1 + 1) := by
        rw [← Equiv.sum_comp Fin.revPerm]; exact Finset.sum_congr rfl fun a _ => by simp; omega
      rw [hbij]; exact two_mul_sum_fin_succ k
    cases k with
    | zero => simp
    | succ k' =>
      have hsub1 : ((k' + 1) ^ 2 - 1) + 1 = (k' + 1) ^ 2 := Nat.sub_add_cancel (by nlinarith)
      have hsub2 : ((k' + 1 + 1) ^ 2 - 1) + 1 = (k' + 1 + 1) ^ 2 := Nat.sub_add_cancel (by nlinarith)
      nlinarith [ih, htri, hsub1, hsub2]

/-- Complement-with-padding graph `H` on `N = n + M` vertices for `SIMPLE MAX-CUT → OLA`. -/
def maxCutComplementGraph {n : ℕ} (G : GJSGraph n) (M : ℕ) : GJSGraph (n + M) where
  adj u v :=
    decide (u ≠ v) &&
      !(if hu : u.1 < n then if hv : v.1 < n then G.adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ else false else false)
  symm u v := by
    by_cases heq : u = v
    · subst heq; simp
    · have h1 : decide (u ≠ v) = true := decide_eq_true heq
      have h2 : decide (v ≠ u) = true := decide_eq_true (Ne.symm heq)
      simp only [h1, h2, Bool.true_and]
      by_cases hu : u.1 < n <;> by_cases hv : v.1 < n
      · rw [dite_eq_left hu, dite_eq_left hv, dite_eq_left hv, dite_eq_left hu]; exact congrArg (! ·) (G.symm _ _)
      · rw [dite_eq_left hu, dite_eq_right hv, dite_eq_right hv]
      · rw [dite_eq_right hu, dite_eq_left hv, dite_eq_right hu]
      · rw [dite_eq_right hu, dite_eq_right hv]
  irrefl u := by simp

/-- Cut-layer decomposition `|a - b| = ∑_{t : Fin (N - 1)} 1_{(a ≤ t) ≠ (b ≤ t)}`. -/
private theorem natAbs_sub_eq_cut_sum {N : ℕ} (a b : Fin N) :
    Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)) =
      ∑ t : Fin (N - 1), if (decide (a.1 ≤ t.1) != decide (b.1 ≤ t.1)) then 1 else 0 := by
  wlog hle : a.1 ≤ b.1 generalizing a b
  · have h1 := this b a (le_of_not_ge hle)
    have habs : Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)) = Int.natAbs ((b.1 : ℤ) - (a.1 : ℤ)) := by omega
    rw [habs, h1]; exact Finset.sum_congr rfl fun t _ => by
      cases decide (a.1 ≤ t.1) <;> cases decide (b.1 ≤ t.1) <;> rfl
  have habs : Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)) = b.1 - a.1 := by omega
  rw [habs]
  have hfilt : ∑ t : Fin (N - 1), (if (decide (a.1 ≤ t.1) != decide (b.1 ≤ t.1)) then 1 else 0) =
      (Finset.univ.filter fun t : Fin (N - 1) => a.1 ≤ t.1 ∧ t.1 < b.1).card := by
    rw [Finset.card_filter]; refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h1 : a.1 ≤ t.1 <;> by_cases h2 : b.1 ≤ t.1
    · simp [h1, h2, show ¬ (t.1 < b.1) by omega]
    · simp [h1, h2, show t.1 < b.1 by omega]
    · exfalso; omega
    · simp [h1, h2]
  rw [hfilt]
  have hbij : (Finset.univ.filter fun t : Fin (N - 1) => a.1 ≤ t.1 ∧ t.1 < b.1).card =
      (Finset.range (b.1 - a.1)).card := by
    refine Finset.card_bij (fun t _ => t.1 - a.1)
      (fun t ht => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp ht).2; omega))
      (fun _ ht₁ _ ht₂ h => Fin.ext (by
        have := (Finset.mem_filter.mp ht₁).2.1; have := (Finset.mem_filter.mp ht₂).2.1; omega))
      (fun x hx => by
        have hxlt := Finset.mem_range.mp hx
        have hltN : a.1 + x < N - 1 := by have := b.isLt; omega
        exact ⟨⟨a.1 + x, hltN⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
          by dsimp only; omega⟩)
  rw [hbij, Finset.card_range]

/-- **Core `SIMPLE MAX-CUT → OLA` Theorem (`simpleMaxCut_to_ola_core`):** For
`1 ≤ k ≤ (orderedEdges G).length`, `HasSimpleMaxCut G k ↔ HasOLA (maxCutComplementGraph G M) ...`. -/
theorem simpleMaxCut_to_ola_core {n : ℕ} (G : GJSGraph n) (k : ℕ)
    (hk1 : 1 ≤ k) (hkm : k ≤ (orderedEdges G).length) :
    let m := (orderedEdges G).length
    let M := n * m + 2
    let N := n + M
    HasSimpleMaxCut G k ↔ HasOLA (maxCutComplementGraph G M) (N * (N ^ 2 - 1) / 6 - k * (M + 1)) := by
  classical
  intro m M N
  let H := maxCutComplementGraph G M
  let gDist (π : Equiv.Perm (Fin N)) : ℕ :=
    ((orderedEdges G).map fun e =>
      Int.natAbs (((π ⟨e.1.1, by omega⟩).1 : ℤ) - ((π ⟨e.2.1, by omega⟩).1 : ℤ))).sum
  have hsum_ordered : ∀ {V : ℕ} (G' : GJSGraph V) (f : Fin V × Fin V → ℕ),
      ((orderedEdges G').map f).sum =
        ∑ u : Fin V, ∑ v ∈ Finset.univ.filter (fun v : Fin V => u.1 < v.1),
          if G'.adj u v = true then f (u, v) else 0 := by
    intro V G' f
    rw [← List.sum_toFinset _ (orderedEdges_nodup G')]
    have hset : (orderedEdges G').toFinset =
        Finset.univ.filter (fun p : Fin V × Fin V => p.1.1 < p.2.1 ∧ G'.adj p.1 p.2 = true) := by
      ext p; simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_orderedEdges_iff G' p.1 p.2
    rw [hset, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun v _ => by
      by_cases hlt : u.1 < v.1 <;> by_cases ha : G'.adj u v = true <;> simp [hlt, ha]
  have hcomplete_id : ∀ π : Equiv.Perm (Fin N), olaCost H π + gDist π = N * (N ^ 2 - 1) / 6 := by
    intro π
    have hG_pad : gDist π =
        ∑ u : Fin N, ∑ v ∈ Finset.univ.filter (fun v : Fin N => u.1 < v.1),
          if (if hu : u.1 < n then if hv : v.1 < n then G.adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ else false else false) = true
          then Int.natAbs (((π u).1 : ℤ) - ((π v).1 : ℤ)) else 0 := by
      change ((orderedEdges G).map _).sum = _; rw [hsum_ordered]
      let emb : Fin n ↪ Fin N := ⟨fun u => ⟨u.1, by omega⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
      symm; rw [← Finset.sum_subset (s₁ := Finset.univ.map emb) (Finset.subset_univ _)]
      · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun u _ => ?_
        have hsub_u : (Finset.univ.filter fun v : Fin n => u.1 < v.1).map emb ⊆
            Finset.univ.filter fun v : Fin N => (emb u).1 < v.1 := by
          intro x hx; rcases Finset.mem_map.mp hx with ⟨v, hv, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
        rw [← Finset.sum_subset hsub_u]
        · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun v _ => ?_
          change (if (if hu : u.1 < n then if hv : v.1 < n then G.adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ else false else false) = true
            then _ else _) = _
          rw [dite_eq_left u.isLt, dite_eq_left v.isLt]; rfl
        · intro v hv hnot
          have hvn : ¬ (v.1 < n) := fun hlt => hnot (Finset.mem_map.mpr ⟨⟨v.1, hlt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, Fin.ext rfl⟩)
          change (if (if hu : u.1 < n then if hv : v.1 < n then G.adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ else false else false) = true
            then _ else _) = 0
          rw [dite_eq_left u.isLt, dite_eq_right hvn]; simp
      · intro u _ hnot
        have hun : ¬ (u.1 < n) := fun hlt => hnot (Finset.mem_map.mpr ⟨⟨u.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        exact Finset.sum_eq_zero fun v _ => by rw [dite_eq_right hun]; simp
    have htotal : olaCost H π + gDist π =
        ∑ u : Fin N, ∑ v ∈ Finset.univ.filter (fun v : Fin N => u.1 < v.1),
          Int.natAbs (((π u).1 : ℤ) - ((π v).1 : ℤ)) := by
      change ((orderedEdges H).map _).sum + gDist π = _
      rw [hsum_ordered, hG_pad, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hne : u ≠ v := Fin.ne_of_lt (Fin.lt_def.mpr (Finset.mem_filter.mp hv).2)
      by_cases hG :
          (if hu : u.1 < n then if hv' : v.1 < n then G.adj ⟨u.1, hu⟩ ⟨v.1, hv'⟩ else false else false) = true
      · have hH : H.adj u v = false := by dsimp only [H, maxCutComplementGraph]; simp [decide_eq_true hne, hG]
        simp [hG, hH]
      · have hG' := Bool.eq_false_iff.mpr hG
        have hH : H.adj u v = true := by dsimp only [H, maxCutComplementGraph]; simp [decide_eq_true hne, hG']
        simp [hG', hH]
    have hall_sym : ∀ f : Fin N → Fin N → ℕ, (∀ x y, f x y = f y x) → (∀ x, f x x = 0) →
        2 * (∑ u : Fin N, ∑ v ∈ Finset.univ.filter (fun v : Fin N => u.1 < v.1), f u v) =
        ∑ u : Fin N, ∑ v : Fin N, f u v := fun f hsym hdiag => by
      have hswap : ∑ u : Fin N, ∑ v ∈ Finset.univ.filter (fun v : Fin N => u.1 < v.1), f u v =
          ∑ u : Fin N, ∑ v : Fin N, if v.1 < u.1 then f u v else 0 := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by split_ifs <;> [exact hsym v u; rfl]
      rw [two_mul]; conv_lhs => rhs; rw [hswap]
      simp_rw [Finset.sum_filter]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
      · simp [hlt, show ¬ (v.1 < u.1) by omega]
      · have huv : u = v := Fin.ext heq; subst huv; simp [hdiag]
      · simp [hgt, show ¬ (u.1 < v.1) by omega]
    have h2 : 2 * (∑ u : Fin N, ∑ v ∈ Finset.univ.filter (fun v : Fin N => u.1 < v.1),
          Int.natAbs (((π u).1 : ℤ) - ((π v).1 : ℤ))) =
        2 * (∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b : Fin N => a.1 < b.1), (b.1 - a.1)) := by
      rw [hall_sym _ (fun _ _ => by omega) (fun _ => by simp)]
      have hbi : ∑ u : Fin N, ∑ v : Fin N, Int.natAbs (((π u).1 : ℤ) - ((π v).1 : ℤ)) =
          ∑ a : Fin N, ∑ b : Fin N, Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)) := by
        have hinner : ∀ u : Fin N, ∑ v : Fin N, Int.natAbs (((π u).1 : ℤ) - ((π v).1 : ℤ)) =
            ∑ b : Fin N, Int.natAbs (((π u).1 : ℤ) - (b.1 : ℤ)) := fun u =>
          Equiv.sum_comp π (fun b : Fin N => Int.natAbs (((π u).1 : ℤ) - (b.1 : ℤ)))
        simp_rw [hinner]; exact Equiv.sum_comp π (fun a : Fin N => ∑ b : Fin N, Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)))
      rw [hbi, ← hall_sym _ (fun _ _ => by omega) (fun _ => by simp)]
      congr 1; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => by
        have := (Finset.mem_filter.mp hb).2; omega
    have h6 := six_mul_complete_ola_sum N; rw [htotal]; omega
  have hn2 : 2 ≤ n := by
    have hne : orderedEdges G ≠ [] := fun hem => by rw [hem] at hkm; simp at hkm; omega
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
    have hlt := ((mem_orderedEdges_iff G e.1 e.2).mp he).1; omega
  have hk_fits : k * (M + 1) ≤ N * (N ^ 2 - 1) / 6 := by
    have h6 : 6 * (k * (M + 1)) ≤ N * (N ^ 2 - 1) := by
      have hN_ge : M + 2 ≤ N := by dsimp [N]; omega
      have hM_ge : 2 * m + 2 ≤ M := by dsimp [M]; nlinarith
      have hsub : (N ^ 2 - 1) + 1 = N ^ 2 := Nat.sub_add_cancel (by nlinarith)
      nlinarith
    have hmul6 : 6 * (N * (N ^ 2 - 1) / 6) = N * (N ^ 2 - 1) :=
      Nat.mul_div_cancel' ⟨_, (six_mul_complete_ola_sum N).symm⟩
    omega
  constructor
  · rintro ⟨f, hcut⟩
    let S0 := Finset.univ.filter fun v : Fin n => f v = false
    let S1 := Finset.univ.filter fun v : Fin n => f v = true
    have hcards : S0.card + S1.card = n := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h0 h1 => by rw [h0] at h1; cases h1)]
      have hu : S0 ∪ S1 = Finset.univ := by ext v; simp [S0, S1]
      rw [hu, Finset.card_univ, Fintype.card_fin]
    let e0 : { v : Fin n // f v = false } ≃ Fin S0.card := Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype])
    let e1 : { v : Fin n // f v = true } ≃ Fin S1.card := Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype])
    let πVal (u : Fin N) : ℕ :=
      if hu : u.1 < n then
        if hf : f ⟨u.1, hu⟩ = false then (e0 ⟨⟨u.1, hu⟩, hf⟩).1
        else S0.card + M + (e1 ⟨⟨u.1, hu⟩, Bool.eq_true_of_not_eq_false hf⟩).1
      else S0.card + (u.1 - n)
    have hπVal_lt : ∀ u : Fin N, πVal u < N := fun u => by
      dsimp only [πVal]
      by_cases hu : u.1 < n
      · rw [dite_eq_left hu]
        by_cases hf : f ⟨u.1, hu⟩ = false
        · rw [dite_eq_left hf]; have := (e0 ⟨⟨u.1, hu⟩, hf⟩).isLt; omega
        · rw [dite_eq_right hf]; have := (e1 ⟨⟨u.1, hu⟩, Bool.eq_true_of_not_eq_false hf⟩).isLt; omega
      · rw [dite_eq_right hu]; have := u.isLt; omega
    let πFn : Fin N → Fin N := fun u => ⟨πVal u, hπVal_lt u⟩
    have hπFn_inj : Function.Injective πFn := fun u₁ u₂ heq => by
      have hval : πVal u₁ = πVal u₂ := congrArg Fin.val heq
      dsimp only [πVal] at hval
      by_cases hu1 : u₁.1 < n <;> by_cases hu2 : u₂.1 < n
      · rw [dite_eq_left hu1, dite_eq_left hu2] at hval
        by_cases hf1 : f ⟨u₁.1, hu1⟩ = false <;> by_cases hf2 : f ⟨u₂.1, hu2⟩ = false
        · rw [dite_eq_left hf1, dite_eq_left hf2] at hval
          exact Fin.ext (congrArg (fun x : { v : Fin n // f v = false } => x.1.1) (e0.injective (Fin.ext hval)))
        · rw [dite_eq_left hf1, dite_eq_right hf2] at hval; have := (e0 ⟨⟨u₁.1, hu1⟩, hf1⟩).isLt; omega
        · rw [dite_eq_right hf1, dite_eq_left hf2] at hval; have := (e0 ⟨⟨u₂.1, hu2⟩, hf2⟩).isLt; omega
        · rw [dite_eq_right hf1, dite_eq_right hf2] at hval
          have hsub : (e1 ⟨⟨u₁.1, hu1⟩, Bool.eq_true_of_not_eq_false hf1⟩).1 =
              (e1 ⟨⟨u₂.1, hu2⟩, Bool.eq_true_of_not_eq_false hf2⟩).1 := by omega
          exact Fin.ext (congrArg (fun x : { v : Fin n // f v = true } => x.1.1) (e1.injective (Fin.ext hsub)))
      · rw [dite_eq_left hu1, dite_eq_right hu2] at hval
        by_cases hf1 : f ⟨u₁.1, hu1⟩ = false
        · rw [dite_eq_left hf1] at hval; have := (e0 ⟨⟨u₁.1, hu1⟩, hf1⟩).isLt; omega
        · rw [dite_eq_right hf1] at hval; have := u₂.isLt; omega
      · rw [dite_eq_right hu1, dite_eq_left hu2] at hval
        by_cases hf2 : f ⟨u₂.1, hu2⟩ = false
        · rw [dite_eq_left hf2] at hval; have := (e0 ⟨⟨u₂.1, hu2⟩, hf2⟩).isLt; omega
        · rw [dite_eq_right hf2] at hval; have := u₁.isLt; omega
      · rw [dite_eq_right hu1, dite_eq_right hu2] at hval; exact Fin.ext (by omega)
    let π : Equiv.Perm (Fin N) := Equiv.ofBijective πFn ((Finite.injective_iff_bijective).mp hπFn_inj)
    refine ⟨π, ?_⟩
    have hdist_ge : k * (M + 1) ≤ gDist π := by
      have hpt : ∀ e ∈ orderedEdges G, (if f e.1 != f e.2 then M + 1 else 0) ≤
          Int.natAbs (((π ⟨e.1.1, by omega⟩).1 : ℤ) - ((π ⟨e.2.1, by omega⟩).1 : ℤ)) := fun e _ => by
        by_cases hne : (f e.1 != f e.2) = true
        · rw [ite_eq_left hne]; have hfne := bne_iff_ne.mp hne
          have h12 : (f e.1 = false ∧ f e.2 = true) ∨ (f e.1 = true ∧ f e.2 = false) := by
            cases h1 : f e.1 <;> cases h2 : f e.2 <;> simp_all
          change M + 1 ≤ Int.natAbs ((πVal ⟨e.1.1, by omega⟩ : ℤ) - (πVal ⟨e.2.1, by omega⟩ : ℤ))
          dsimp only [πVal]; rw [dite_eq_left e.1.isLt, dite_eq_left e.2.isLt]
          rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [dite_eq_left (by simpa using h1), dite_eq_right (by simp [h2])]
            have := (e0 ⟨e.1, h1⟩).isLt; omega
          · rw [dite_eq_right (by simp [h1]), dite_eq_left (by simpa using h2)]
            have := (e0 ⟨e.2, h2⟩).isLt; omega
        · rw [ite_eq_right hne]; exact Nat.zero_le _
      have hlist_le : ∀ (l : List (Fin n × Fin n)) (g1 g2 : Fin n × Fin n → ℕ),
          (∀ e ∈ l, g1 e ≤ g2 e) → (l.map g1).sum ≤ (l.map g2).sum := fun l g1 g2 hle => by
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hle x List.mem_cons_self) (ih fun y hy => hle y (List.mem_cons_of_mem _ hy))
      have hcut_eq : ∀ l : List (Fin n × Fin n),
          (l.map fun e => if f e.1 != f e.2 then M + 1 else 0).sum =
            (l.filter fun e => f e.1 != f e.2).length * (M + 1) := fun l => by
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          cases hx : f x.1 != f x.2
          · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, ih]
          · simp only [↓reduceIte, List.length_cons, ih, Nat.add_one_mul]; omega
      have hle1 := hlist_le (orderedEdges G) _ _ hpt
      rw [hcut_eq] at hle1; exact le_trans (Nat.mul_le_mul_right _ hcut) hle1
    have hid := hcomplete_id π; dsimp only [H] at hid; omega
  · rintro ⟨π, hola⟩
    have hid := hcomplete_id π; dsimp only [H] at hid; have hg_ge : k * (M + 1) ≤ gDist π := by omega
    have hdecomp : gDist π =
        ∑ t : Fin (N - 1), cutSize G (fun v : Fin n => decide ((π ⟨v.1, by omega⟩).1 ≤ t.1)) := by
      have hsum_list : ∀ l : List (Fin n × Fin n),
          (l.map fun e => Int.natAbs (((π ⟨e.1.1, by omega⟩).1 : ℤ) - ((π ⟨e.2.1, by omega⟩).1 : ℤ))).sum =
          ∑ t : Fin (N - 1), (l.filter fun e =>
            decide ((π ⟨e.1.1, by omega⟩).1 ≤ t.1) != decide ((π ⟨e.2.1, by omega⟩).1 ≤ t.1)).length := fun l => by
        induction l with
        | nil => simp
        | cons e es ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
          rw [natAbs_sub_eq_cut_sum (π ⟨e.1.1, by omega⟩) (π ⟨e.2.1, by omega⟩), ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun t _ => by
            cases decide ((π ⟨e.1.1, by omega⟩).1 ≤ t.1) != decide ((π ⟨e.2.1, by omega⟩).1 ≤ t.1) <;> simp [add_comm]
      exact hsum_list (orderedEdges G)
    by_contra hno; unfold HasSimpleMaxCut at hno; push Not at hno
    have hsum_le := Finset.sum_le_sum fun t (_ : t ∈ (Finset.univ : Finset (Fin (N - 1)))) =>
      show cutSize G (fun v : Fin n => decide ((π ⟨v.1, by omega⟩).1 ≤ t.1)) ≤ k - 1 by
        have := hno (fun v : Fin n => decide ((π ⟨v.1, by omega⟩).1 ≤ t.1)); omega
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, ← hdecomp] at hsum_le
    have hsubN : (N - 1) + 1 = N := Nat.sub_add_cancel (by dsimp [N, M]; omega)
    have hsubk : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
    have hnm : n * k ≤ n * m := Nat.mul_le_mul_left n hkm
    dsimp only [N, M] at hsubN hsum_le hg_ge; nlinarith

/-- **Lenstra–Rinnooy Kan '78 `OLA → 1 | prec | ∑ w_j C_j` Reduction (`olaToPrecWC`):**
Produces `N` vertex jobs `(P, N - deg_H(v))` and `e_cnt` edge jobs `(1, 2)` with precedences
`u ≺ e, v ≺ e` and `P := N² · e_cnt + 1`. -/
def olaToPrecWC {N : ℕ} (H : GJSGraph N) (K_OLA : ℕ) : PrecWeightedCompInst :=
  let E := orderedEdges H
  let e_cnt := E.length
  let P := N ^ 2 * e_cnt + 1
  let vJobs := (List.finRange N).map fun v => (P, N - deg H v)
  let eJobs := List.replicate e_cnt (1, 2)
  let precs := (List.finRange e_cnt).flatMap fun idx =>
    let e := E.get idx; [(e.1.1, N + idx.1), (e.2.1, N + idx.1)]
  (vJobs ++ eJobs, precs, (N * (N * (N + 1) / 2) + K_OLA) * P + N ^ 2 * e_cnt)

/-- Handshaking lemma & strict degree bound `deg H v < N` for loopless simple graphs `GJSGraph N`. -/
private theorem gjs_deg_lt_and_handshake {N : ℕ} (H : GJSGraph N) :
    (∀ v : Fin N, deg H v < N) ∧ ∑ v : Fin N, deg H v = 2 * (orderedEdges H).length := by
  classical
  have hdeg_card : ∀ v : Fin N, deg H v = (Finset.univ.filter fun u : Fin N => H.adj v u = true).card := fun v => by
    unfold deg nbrs; rw [← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
    congr 1; ext u; simp
  refine ⟨fun v => by
    rw [hdeg_card v]
    let S := Finset.univ.filter fun u : Fin N => H.adj v u = true
    have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.subset_univ S)).mpr
      ⟨v, Finset.mem_univ v, fun hv => by have := (Finset.mem_filter.mp hv).2; simp [H.irrefl v] at this⟩)
    rw [Finset.card_univ, Fintype.card_fin] at hlt; exact hlt, ?_⟩
  simp_rw [hdeg_card, Finset.card_filter]
  have hord_card : (orderedEdges H).length =
      ∑ u : Fin N, ∑ v : Fin N, if u.1 < v.1 ∧ H.adj u v = true then 1 else 0 := by
    rw [← List.toFinset_card_of_nodup (orderedEdges_nodup H)]
    have hset : (orderedEdges H).toFinset =
        Finset.univ.filter (fun p : Fin N × Fin N => p.1.1 < p.2.1 ∧ H.adj p.1 p.2 = true) := by
      ext p; simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_orderedEdges_iff H p.1 p.2
    rw [hset, Finset.card_filter, Fintype.sum_prod_type]
  rw [hord_card, two_mul]
  have hswap : ∑ u : Fin N, ∑ v : Fin N, (if u.1 < v.1 ∧ H.adj u v = true then 1 else 0) =
      ∑ u : Fin N, ∑ v : Fin N, (if v.1 < u.1 ∧ H.adj u v = true then 1 else 0) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [H.symm v u]
  conv_rhs => rhs; rw [hswap]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
  · by_cases ha : H.adj u v = true <;> simp [hlt, ha, show ¬ (v.1 < u.1) by omega]
  · have huv : u = v := Fin.ext heq; subst huv; simp [H.irrefl]
  · by_cases ha : H.adj u v = true <;> simp [hgt, ha, show ¬ (u.1 < v.1) by omega]

/-- Exact algebraic identity `∑_v (N - deg_H v)(π v + 1) + ∑_{e} 2(max(π u, π v) + 1) = N²(N+1)/2 + olaCost H π`. -/
private theorem ola_coeff_identity {N : ℕ} (H : GJSGraph N) (π : Equiv.Perm (Fin N)) :
    (∑ v : Fin N, (N - deg H v) * ((π v).1 + 1)) +
      ((orderedEdges H).map fun e => 2 * (max (π e.1).1 (π e.2).1 + 1)).sum =
      N * (N * (N + 1) / 2) + olaCost H π := by
  classical
  have hdeg_lt := (gjs_deg_lt_and_handshake H).1
  have hdeg_sum_weighted : ∑ v : Fin N, deg H v * ((π v).1 + 1) =
      ((orderedEdges H).map fun e => ((π e.1).1 + 1) + ((π e.2).1 + 1)).sum := by
    have hdeg_eq : ∀ v : Fin N, deg H v * ((π v).1 + 1) =
        ∑ u : Fin N, if H.adj v u = true then ((π v).1 + 1) else 0 := fun v => by
      unfold deg nbrs; rw [← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
      have hset : ((List.finRange N).filter fun u => H.adj v u).toFinset =
          Finset.univ.filter fun u : Fin N => H.adj v u = true := by ext u; simp
      rw [hset, ← smul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    simp_rw [hdeg_eq]
    have hord : ((orderedEdges H).map fun e => ((π e.1).1 + 1) + ((π e.2).1 + 1)).sum =
        ∑ v : Fin N, ∑ u : Fin N, if v.1 < u.1 ∧ H.adj v u = true then ((π v).1 + 1) + ((π u).1 + 1) else 0 := by
      rw [← List.sum_toFinset _ (orderedEdges_nodup H)]
      have hset : (orderedEdges H).toFinset =
          Finset.univ.filter (fun p : Fin N × Fin N => p.1.1 < p.2.1 ∧ H.adj p.1 p.2 = true) := by
        ext p; simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact mem_orderedEdges_iff H p.1 p.2
      rw [hset, Finset.sum_filter, Fintype.sum_prod_type]
    rw [hord]
    have hsplit : ∑ v : Fin N, ∑ u : Fin N,
          (if v.1 < u.1 ∧ H.adj v u = true then ((π v).1 + 1) + ((π u).1 + 1) else 0) =
        (∑ v : Fin N, ∑ u : Fin N, if v.1 < u.1 ∧ H.adj v u = true then (π v).1 + 1 else 0) +
        (∑ v : Fin N, ∑ u : Fin N, if v.1 < u.1 ∧ H.adj v u = true then (π u).1 + 1 else 0) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ => by split_ifs <;> omega
    rw [hsplit]
    have hswap : ∑ v : Fin N, ∑ u : Fin N, (if v.1 < u.1 ∧ H.adj v u = true then (π u).1 + 1 else 0) =
        ∑ v : Fin N, ∑ u : Fin N, (if u.1 < v.1 ∧ H.adj v u = true then (π v).1 + 1 else 0) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by rw [H.symm u v]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rcases lt_trichotomy v.1 u.1 with hlt | heq | hgt
    · by_cases ha : H.adj v u = true <;> simp [hlt, ha, show ¬ (u.1 < v.1) by omega]
    · have huv : v = u := Fin.ext heq; subst huv; simp [H.irrefl]
    · by_cases ha : H.adj v u = true <;> simp [hgt, ha, show ¬ (v.1 < u.1) by omega]
  have hN_sum : ∑ v : Fin N, N * ((π v).1 + 1) = N * (N * (N + 1) / 2) := by
    rw [← Finset.mul_sum, Equiv.sum_comp π (fun a : Fin N => a.1 + 1)]
    have := two_mul_sum_fin_succ N; congr 1; omega
  have hsub_sum : (∑ v : Fin N, (N - deg H v) * ((π v).1 + 1)) + (∑ v : Fin N, deg H v * ((π v).1 + 1)) =
      ∑ v : Fin N, N * ((π v).1 + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt (hdeg_lt v))]
  have hedge_id : ∀ l : List (Fin N × Fin N),
      (l.map fun e => 2 * (max (π e.1).1 (π e.2).1 + 1)).sum =
        (l.map fun e => ((π e.1).1 + 1) + ((π e.2).1 + 1)).sum +
        (l.map fun e => Int.natAbs (((π e.1).1 : ℤ) - ((π e.2).1 : ℤ))).sum := fun l => by
    induction l with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rcases le_total (π e.1).1 (π e.2).1 with hle | hle
      · rw [max_eq_right hle]; omega
      · rw [max_eq_left hle]; omega
  unfold olaCost; have := hedge_id (orderedEdges H); omega

/-- **Exact Correctness of `OLA → 1 | prec | ∑ w_j C_j` (`olaToPrecWC_iff`, `LRK '78`):**
Proved cleanly via non-decreasing key sorting `key(v) = π(v)·(e_cnt+1)`, `key(e) = max(π u, π v)·(e_cnt+1) + 1`! -/
theorem olaToPrecWC_iff {N : ℕ} (H : GJSGraph N) (K_OLA : ℕ) (hN : 1 ≤ N) :
    PrecWCWellFormed (olaToPrecWC H K_OLA) ∧
    (∀ j ∈ (olaToPrecWC H K_OLA).1, 0 < j.1 ∧ 0 < j.2) ∧
    0 < (olaToPrecWC H K_OLA).1.length ∧
    (HasOLA H K_OLA ↔ PrecWCFeasible (olaToPrecWC H K_OLA)) := by
  classical
  let E := orderedEdges H; let e_cnt := E.length; let P := N ^ 2 * e_cnt + 1
  let inst := olaToPrecWC H K_OLA
  have hdeg := gjs_deg_lt_and_handshake H
  have hlen : inst.1.length = N + e_cnt := by simp [inst, olaToPrecWC, E, e_cnt]
  have hInst1 : inst.1 = ((List.finRange N).map fun v => (P, N - deg H v)) ++ List.replicate e_cnt (1, 2) := rfl
  have hlenV : ((List.finRange N).map fun v => (P, N - deg H v)).length = N := by simp
  have hgetV : ∀ v : Fin N, inst.1.getD v.1 (0, 0) = (P, N - deg H v) := fun v => by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right _ _)),
      list_getElem_eq_of_eq hInst1 _ _ (by rw [List.length_append, hlenV, List.length_replicate]; omega),
      List.getElem_append_left (by rw [hlenV]; exact v.isLt)]
    simp
  have hgetE : ∀ idx : Fin e_cnt, inst.1.getD (N + idx.1) (0, 0) = (1, 2) := fun idx => by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact Nat.add_lt_add_left idx.isLt N),
      list_getElem_eq_of_eq hInst1 _ _ (by rw [List.length_append, hlenV, List.length_replicate]; omega),
      List.getElem_append_right (by rw [hlenV]; exact Nat.le_add_right N idx.1)]
    simp [hlenV]
  refine ⟨?_, ?_, by rw [hlen]; omega, ?_⟩
  · intro p hp; dsimp only [inst, olaToPrecWC] at hp
    rcases List.mem_flatMap.mp hp with ⟨idx, _, hpm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
    have h1 := (E.get idx).1.isLt; have h2 := (E.get idx).2.isLt; have h3 := idx.isLt
    rcases hpm with rfl | rfl
    · exact ⟨by rw [hlen]; exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _),
        by rw [hlen]; exact Nat.add_lt_add_left h3 N, Nat.ne_of_lt (lt_of_lt_of_le h1 (Nat.le_add_right _ _))⟩
    · exact ⟨by rw [hlen]; exact Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _),
        by rw [hlen]; exact Nat.add_lt_add_left h3 N, Nat.ne_of_lt (lt_of_lt_of_le h2 (Nat.le_add_right _ _))⟩
  · intro j hj; dsimp only [inst, olaToPrecWC] at hj
    rcases List.mem_append.mp hj with hv | he
    · rcases List.mem_map.mp hv with ⟨v, _, rfl⟩; have := hdeg.1 v; exact ⟨by dsimp [P]; omega, by omega⟩
    · rcases List.mem_replicate.mp he with ⟨_, rfl⟩; exact ⟨by omega, by omega⟩
  · constructor
    · rintro ⟨π, hπ_ola⟩
      let eRank (idx : Fin e_cnt) : Fin N := max (π (E.get idx).1) (π (E.get idx).2)
      let key : Fin (N + e_cnt) → ℕ := fun x =>
        if h : x.1 < N then 2 * (π ⟨x.1, h⟩).1 else 2 * (eRank ⟨x.1 - N, by omega⟩).1 + 1
      obtain ⟨σOrd, hσ_mono⟩ := exists_nondecreasing_perm_nat (N + e_cnt) key
      let order : List ℕ := (List.finRange (N + e_cnt)).map fun r => (σOrd r).1
      obtain ⟨hord_nd, hord_perm', hord_idx⟩ := perm_range_order_spec σOrd
      have hord_perm : order.Perm (List.range inst.1.length) := hlen ▸ hord_perm'
      refine ⟨order, hord_perm, ?_, ?_⟩
      · intro p hp; dsimp only [inst, olaToPrecWC] at hp
        rcases List.mem_flatMap.mp hp with ⟨idx, _, hpm⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
        have hlt_v : ∀ v : Fin N, π v ≤ eRank idx → order.idxOf v.1 < order.idxOf (N + idx.1) := fun v hle => by
          have hvlt : v.1 < N + e_cnt := Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right _ _)
          have hilt : N + idx.1 < N + e_cnt := Nat.add_lt_add_left idx.isLt N
          change _ < _; rw [hord_idx ⟨v.1, hvlt⟩, hord_idx ⟨N + idx.1, hilt⟩]
          refine Fin.lt_def.mp (mono_perm_lt_pos hσ_mono (x := ⟨v.1, hvlt⟩) (y := ⟨N + idx.1, hilt⟩) ?_)
          change (if h : v.1 < N then _ else _) < (if h : N + idx.1 < N then _ else _)
          rw [dite_eq_left v.isLt, dite_eq_right (by omega),
            show (⟨N + idx.1 - N, by omega⟩ : Fin e_cnt) = idx from Fin.ext (Nat.add_sub_cancel_left N idx.1),
            show (⟨v.1, v.isLt⟩ : Fin N) = v from Fin.ext rfl]
          have hle' : (π v).1 ≤ (eRank idx).1 := Fin.le_iff_val_le_val.mp hle; omega
        rcases hpm with rfl | rfl
        · exact hlt_v (E.get idx).1 (le_max_left _ _)
        · exact hlt_v (E.get idx).2 (le_max_right _ _)
      · rw [precWC_eq_sum]
        have hord_len : order.length = N + e_cnt := by simp [order]
        have hget_ord : ∀ r : Fin order.length, order.get r = (σOrd (finCongr hord_len r)).1 := fun r => by
          simp [order, List.get_eq_getElem]; rfl
        have hC_ub : ∀ pos : Fin order.length,
            ∑ r ∈ Finset.univ.filter (fun r : Fin order.length => r ≤ pos),
              (inst.1.getD (order.get r) (0, 0)).1 ≤
            (Finset.univ.filter (fun r : Fin order.length => r ≤ pos ∧ order.get r < N)).card * P + e_cnt := by
          intro pos
          let Vset := Finset.univ.filter fun r : Fin order.length => r ≤ pos ∧ order.get r < N
          let Eset := Finset.univ.filter fun r : Fin order.length => r ≤ pos ∧ N ≤ order.get r
          have hd : Disjoint Vset Eset := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
          have hu : Vset ∪ Eset = Finset.univ.filter fun r : Fin order.length => r ≤ pos := by
            ext r; simp only [Vset, Eset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [← hu, Finset.sum_union hd]
          have hV : ∑ r ∈ Vset, (inst.1.getD (order.get r) (0, 0)).1 = Vset.card * P := by
            have hpt : ∀ r ∈ Vset, (inst.1.getD (order.get r) (0, 0)).1 = P := fun r hr => by
              have hg := hgetV ⟨order.get r, (Finset.mem_filter.mp hr).2.2⟩; exact congrArg Prod.fst hg
            rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul]
          have hE : ∑ r ∈ Eset, (inst.1.getD (order.get r) (0, 0)).1 ≤ e_cnt := by
            have hpt : ∀ r ∈ Eset, (inst.1.getD (order.get r) (0, 0)).1 = 1 := fun r hr => by
              have hge := (Finset.mem_filter.mp hr).2.2
              have hlt : order.get r < N + e_cnt := by rw [hget_ord]; exact (σOrd _).isLt
              have hg := hgetE ⟨order.get r - N, by omega⟩
              rw [show N + (order.get r - N) = order.get r by omega] at hg; exact congrArg Prod.fst hg
            rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_one]
            have hsub : Eset.image (fun r : Fin order.length => order.get r - N) ⊆ Finset.range e_cnt := fun x hx => by
              rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
              have hge := (Finset.mem_filter.mp hr).2.2
              have hlt : order.get r < N + e_cnt := by rw [hget_ord]; exact (σOrd _).isLt
              exact Finset.mem_range.mpr (by omega)
            have hci := Finset.card_image_of_injOn (s := Eset) (f := fun r : Fin order.length => order.get r - N)
              (fun a ha b hb h => by
                have ha' : N ≤ order.get a := (Finset.mem_filter.mp ha).2.2
                have hb' : N ≤ order.get b := (Finset.mem_filter.mp hb).2.2
                have h' : order.get a - N = order.get b - N := h
                exact (List.nodup_iff_injective_get.mp hord_nd)
                  (by rw [← Nat.sub_add_cancel ha', ← Nat.sub_add_cancel hb', h']))
            have hle := Finset.card_le_card hsub; rwa [hci, Finset.card_range] at hle
          exact Nat.add_le_add (le_of_eq hV) hE
        have hVcount_le : ∀ (pos : Fin order.length) (kMax : Fin N),
            key (σOrd (finCongr hord_len pos)) ≤ 2 * kMax.1 + 1 →
            (Finset.univ.filter (fun r : Fin order.length => r ≤ pos ∧ order.get r < N)).card ≤ kMax.1 + 1 := by
          intro pos kMax hkMax
          let Vset := Finset.univ.filter fun r : Fin order.length => r ≤ pos ∧ order.get r < N
          let vImg : Fin order.length → ℕ := fun r => if h : order.get r < N then (π ⟨order.get r, h⟩).1 else 0
          have hsub : Vset.image vImg ⊆ Finset.range (kMax.1 + 1) := by
            intro y hy; rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩
            have hrle := (Finset.mem_filter.mp hr).2.1; have hrlt := (Finset.mem_filter.mp hr).2.2
            have hmono := hσ_mono (finCongr hord_len r) (finCongr hord_len pos)
              (Fin.le_iff_val_le_val.mpr (by simpa using Fin.le_iff_val_le_val.mp hrle))
            have hkr : key (σOrd (finCongr hord_len r)) = 2 * (π ⟨order.get r, hrlt⟩).1 := by
              have hval : (σOrd (finCongr hord_len r)).1 = order.get r := (hget_ord r).symm
              change (if h : (σOrd (finCongr hord_len r)).1 < N then _ else _) = _
              rw [dite_eq_left (hval ▸ hrlt)]; simp only [hval]
            dsimp only [vImg]; rw [dite_eq_left hrlt]; exact Finset.mem_range.mpr (by omega)
          have hci : (Vset.image vImg).card = Vset.card :=
            Finset.card_image_of_injOn fun a ha b hb h => by
              have ha' := (Finset.mem_filter.mp ha).2.2; have hb' := (Finset.mem_filter.mp hb).2.2
              dsimp only [vImg] at h; rw [dite_eq_left ha', dite_eq_left hb'] at h
              exact (List.nodup_iff_injective_get.mp hord_nd) (Fin.mk.inj (π.injective (Fin.ext h)))
          have hle := Finset.card_le_card hsub; rwa [hci, Finset.card_range] at hle
        let posE : Fin N ⊕ Fin e_cnt ≃ Fin order.length :=
          (finSumFinEquiv.trans σOrd.symm).trans (finCongr hord_len.symm)
        rw [← Equiv.sum_comp posE, Fintype.sum_sum_type]
        have hV_ub : ∑ v : Fin N, (inst.1.getD (order.get (posE (Sum.inl v))) (0, 0)).2 *
            ∑ r ∈ Finset.univ.filter (fun r : Fin order.length => r ≤ posE (Sum.inl v)),
              (inst.1.getD (order.get r) (0, 0)).1 ≤
            ∑ v : Fin N, (N - deg H v) * (((π v).1 + 1) * P + e_cnt) := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hgv : order.get (posE (Sum.inl v)) = v.1 := by rw [hget_ord]; simp [posE, finSumFinEquiv]
          have hσp_fin : σOrd (finCongr hord_len (posE (Sum.inl v))) =
              ⟨v.1, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right _ _)⟩ := Fin.ext (by simp [posE, finSumFinEquiv])
          rw [hgv, hgetV v]
          refine Nat.mul_le_mul_left _ (le_trans (hC_ub _) (Nat.add_le_add_right (Nat.mul_le_mul_right P ?_) e_cnt))
          refine hVcount_le _ (π v) ?_
          rw [hσp_fin]; change (if h : v.1 < N then _ else _) ≤ _; rw [dite_eq_left v.isLt]; exact Nat.le_add_right _ _
        have hE_ub : ∑ idx : Fin e_cnt, (inst.1.getD (order.get (posE (Sum.inr idx))) (0, 0)).2 *
            ∑ r ∈ Finset.univ.filter (fun r : Fin order.length => r ≤ posE (Sum.inr idx)),
              (inst.1.getD (order.get r) (0, 0)).1 ≤
            ∑ idx : Fin e_cnt, 2 * (((eRank idx).1 + 1) * P + e_cnt) := by
          refine Finset.sum_le_sum fun idx _ => ?_
          have hge : order.get (posE (Sum.inr idx)) = N + idx.1 := by rw [hget_ord]; simp [posE, finSumFinEquiv]
          have hσp_fin : σOrd (finCongr hord_len (posE (Sum.inr idx))) =
              ⟨N + idx.1, Nat.add_lt_add_left idx.isLt N⟩ := Fin.ext (by simp [posE, finSumFinEquiv])
          rw [hge, hgetE idx]
          refine Nat.mul_le_mul_left _ (le_trans (hC_ub _) (Nat.add_le_add_right (Nat.mul_le_mul_right P ?_) e_cnt))
          refine hVcount_le _ (eRank idx) ?_
          rw [hσp_fin]; change (if h : N + idx.1 < N then _ else _) ≤ _
          rw [dite_eq_right (by omega),
            show (⟨N + idx.1 - N, by omega⟩ : Fin e_cnt) = idx from Fin.ext (Nat.add_sub_cancel_left N idx.1)]
        have hW_tot : (∑ v : Fin N, (N - deg H v)) + 2 * e_cnt = N ^ 2 := by
          have hadd : (∑ v : Fin N, (N - deg H v)) + ∑ v : Fin N, deg H v = ∑ _v : Fin N, N := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (le_of_lt (hdeg.1 v))
          rwa [hdeg.2, Finset.sum_const, Finset.card_fin, smul_eq_mul, ← sq] at hadd
        have hE_map : ∑ idx : Fin e_cnt, 2 * ((eRank idx).1 + 1) =
            (E.map fun e => 2 * (max (π e.1).1 (π e.2).1 + 1)).sum := by
          rw [list_sum_eq_fin_sum]
          refine Finset.sum_equiv (finCongr (by simp [e_cnt])) (by simp) fun idx _ => by
            simp [List.getElem_map, eRank, List.get_eq_getElem]
        have hV_exp : ∑ v : Fin N, (N - deg H v) * (((π v).1 + 1) * P + e_cnt) =
            (∑ v : Fin N, (N - deg H v) * ((π v).1 + 1)) * P + (∑ v : Fin N, (N - deg H v)) * e_cnt := by
          rw [Finset.sum_congr rfl fun v _ => show (N - deg H v) * (((π v).1 + 1) * P + e_cnt) =
            ((N - deg H v) * ((π v).1 + 1)) * P + (N - deg H v) * e_cnt by ring,
            Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
        have hE_exp : ∑ idx : Fin e_cnt, 2 * (((eRank idx).1 + 1) * P + e_cnt) =
            (∑ idx : Fin e_cnt, 2 * ((eRank idx).1 + 1)) * P + (2 * e_cnt) * e_cnt := by
          rw [Finset.sum_congr rfl fun idx _ => show 2 * (((eRank idx).1 + 1) * P + e_cnt) =
            (2 * ((eRank idx).1 + 1)) * P + 2 * e_cnt by ring,
            Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_fin, smul_eq_mul]; ring
        have hcoeff := ola_coeff_identity H π
        have hmulP := Nat.mul_le_mul_right P (Nat.add_le_add_left hπ_ola (N * (N * (N + 1) / 2)))
        change _ ≤ (N * (N * (N + 1) / 2) + K_OLA) * P + N ^ 2 * e_cnt
        nlinarith [hV_ub, hE_ub, hV_exp, hE_exp, hE_map, hcoeff, hW_tot, hmulP]
    · rintro ⟨order, hord_perm, hord_prec, hord_cost⟩
      have hord_mem : ∀ x : ℕ, x ∈ order ↔ x < N + e_cnt := fun x => by rw [hord_perm.mem_iff, List.mem_range, hlen]
      have hidx_inj : ∀ {x y : ℕ}, x < N + e_cnt → y < N + e_cnt → order.idxOf x = order.idxOf y → x = y :=
        fun hx hy h => list_idxOf_inj_of_lt ((hord_mem _).mpr hx) ((hord_mem _).mpr hy) h
      obtain ⟨ordV, hordV_mono⟩ := exists_strictMono_perm_nat (fun v : Fin N => order.idxOf v.1)
        (fun a b h => Fin.ext (hidx_inj (by omega) (by omega) h))
      let π : Equiv.Perm (Fin N) := ordV.symm
      have hπ_iff : ∀ u v : Fin N, π u < π v ↔ order.idxOf u.1 < order.idxOf v.1 := fun u v => by
        change ordV.symm u < ordV.symm v ↔ _
        exact strictMono_perm_lt_iff (f := fun v : Fin N => order.idxOf v.1) hordV_mono u v
      refine ⟨π, ?_⟩; rw [precWC_eq_sum] at hord_cost
      have hord_len : order.length = N + e_cnt := by rw [hord_perm.length_eq, List.length_range, hlen]
      let posE : Fin N ⊕ Fin e_cnt ≃ Fin order.length :=
        Equiv.ofBijective
          (fun x => match x with
            | Sum.inl v => ⟨order.idxOf v.1, List.idxOf_lt_length_iff.mpr ((hord_mem v.1).mpr (by omega))⟩
            | Sum.inr idx =>
              ⟨order.idxOf (N + idx.1), List.idxOf_lt_length_iff.mpr ((hord_mem (N + idx.1)).mpr (by omega))⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h => by
            have hv := congrArg Fin.val h
            rcases a with v₁ | idx₁ <;> rcases b with v₂ | idx₂
            · exact congrArg Sum.inl (Fin.ext (hidx_inj (by omega) (by omega) hv))
            · have := hidx_inj (by omega) (by omega) hv; have := v₁.isLt; omega
            · have := hidx_inj (by omega) (by omega) hv; have := v₂.isLt; omega
            · exact congrArg Sum.inr (Fin.ext (by have := hidx_inj (by omega) (by omega) hv; omega)),
            by simp [hord_len]⟩)
      have hC_lb : ∀ (pos : Fin order.length) (vMax : Fin N), order.idxOf vMax.1 ≤ pos.1 → ((π vMax).1 + 1) * P ≤
          ∑ r ∈ Finset.univ.filter (fun r : Fin order.length => r ≤ pos), (inst.1.getD (order.get r) (0, 0)).1 := by
        intro pos vMax hvle
        let S_u := (Finset.univ.filter fun u : Fin N => π u ≤ π vMax).image (fun u => posE (Sum.inl u))
        have hsub : S_u ⊆ Finset.univ.filter fun r : Fin order.length => r ≤ pos := fun r hr => by
          rcases Finset.mem_image.mp hr with ⟨u, hu, rfl⟩
          have hle_u : order.idxOf u.1 ≤ order.idxOf vMax.1 :=
            (eq_or_lt_of_le (Finset.mem_filter.mp hu).2).elim (fun h => by rw [π.injective h])
              (fun h => le_of_lt ((hπ_iff u vMax).mp h))
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_iff_val_le_val.mpr (by dsimp [posE]; omega)⟩
        have hS_sum : ∑ r ∈ S_u, (inst.1.getD (order.get r) (0, 0)).1 = ((π vMax).1 + 1) * P := by
          rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj (posE.injective h))]
          have hpt : ∀ u : Fin N, (inst.1.getD (order.get (posE (Sum.inl u))) (0, 0)).1 = P := fun u => by
            have hgu : order.get (posE (Sum.inl u)) = u.1 := by rw [List.get_eq_getElem]; exact List.getElem_idxOf _
            rw [hgu]; exact congrArg Prod.fst (hgetV u)
          simp_rw [hpt, Finset.sum_const, smul_eq_mul]
          have hcard : (Finset.univ.filter fun u : Fin N => π u ≤ π vMax).card = (π vMax).1 + 1 := by
            have h1 := card_fin_le (π vMax)
            have himg : (Finset.univ.filter fun u : Fin N => π u ≤ π vMax).image π =
                Finset.univ.filter fun r : Fin N => r ≤ π vMax := by
              ext r; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨u, hu, hEq⟩ => hEq ▸ hu, fun hr => ⟨π.symm r, by simpa using hr, by simp⟩⟩
            rw [← himg, Finset.card_image_of_injective _ π.injective] at h1; exact h1
          rw [hcard]
        rw [← hS_sum]; exact Finset.sum_le_sum_of_subset hsub
      rw [← Equiv.sum_comp posE, Fintype.sum_sum_type] at hord_cost
      have hV_lb : ∑ v : Fin N, (N - deg H v) * (((π v).1 + 1) * P) ≤
          ∑ v : Fin N, (inst.1.getD (order.get (posE (Sum.inl v))) (0, 0)).2 *
            ∑ r ∈ Finset.univ.filter (fun r : Fin order.length => r ≤ posE (Sum.inl v)),
              (inst.1.getD (order.get r) (0, 0)).1 := Finset.sum_le_sum fun v _ => by
        have hgv : order.get (posE (Sum.inl v)) = v.1 := by rw [List.get_eq_getElem]; exact List.getElem_idxOf _
        rw [hgv, hgetV v]; exact Nat.mul_le_mul_left _ (hC_lb _ v le_rfl)
      have hE_lb : ∑ idx : Fin e_cnt, 2 * ((max (π (E.get idx).1).1 (π (E.get idx).2).1 + 1) * P) ≤
          ∑ idx : Fin e_cnt, (inst.1.getD (order.get (posE (Sum.inr idx))) (0, 0)).2 *
            ∑ r ∈ Finset.univ.filter (fun r : Fin order.length => r ≤ posE (Sum.inr idx)),
              (inst.1.getD (order.get r) (0, 0)).1 := Finset.sum_le_sum fun idx _ => by
        have hge : order.get (posE (Sum.inr idx)) = N + idx.1 := by rw [List.get_eq_getElem]; exact List.getElem_idxOf _
        rw [hge, hgetE idx]
        have hlt1 := hord_prec _ (List.mem_flatMap.mpr ⟨idx, List.mem_finRange idx, List.mem_cons_self⟩)
        have hlt2 := hord_prec _ (List.mem_flatMap.mpr ⟨idx, List.mem_finRange idx,
          List.mem_cons_of_mem _ List.mem_cons_self⟩)
        let vMax : Fin N := if (π (E.get idx).1).1 ≤ (π (E.get idx).2).1 then (E.get idx).2 else (E.get idx).1
        have hrk : (π vMax).1 = max (π (E.get idx).1).1 (π (E.get idx).2).1 := by
          dsimp [vMax]; split_ifs with h <;> [exact (max_eq_right h).symm; exact (max_eq_left (le_of_not_ge h)).symm]
        have hle_pos : order.idxOf vMax.1 ≤ (posE (Sum.inr idx)).1 := by
          dsimp only [posE]; by_cases h : (π (E.get idx).1).1 ≤ (π (E.get idx).2).1 <;>
            simp only [vMax, h, ↓reduceIte]
          · exact le_of_lt hlt2
          · exact le_of_lt hlt1
        rw [← hrk]; exact Nat.mul_le_mul_left _ (hC_lb _ vMax hle_pos)
      have hE_map : ∑ idx : Fin e_cnt, 2 * (max (π (E.get idx).1).1 (π (E.get idx).2).1 + 1) =
          (E.map fun e => 2 * (max (π e.1).1 (π e.2).1 + 1)).sum := by
        rw [list_sum_eq_fin_sum]; exact Finset.sum_equiv (finCongr (by simp [e_cnt])) (by simp) fun idx _ => by
          simp [List.getElem_map, List.get_eq_getElem]
      have hfactor : (∑ v : Fin N, (N - deg H v) * (((π v).1 + 1) * P)) +
          (∑ idx : Fin e_cnt, 2 * ((max (π (E.get idx).1).1 (π (E.get idx).2).1 + 1) * P)) =
          (N * (N * (N + 1) / 2) + olaCost H π) * P := by
        have h1 : ∑ v : Fin N, (N - deg H v) * (((π v).1 + 1) * P) =
            (∑ v : Fin N, (N - deg H v) * ((π v).1 + 1)) * P := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ => by ring
        have h2 : ∑ idx : Fin e_cnt, 2 * ((max (π (E.get idx).1).1 (π (E.get idx).2).1 + 1) * P) =
            (∑ idx : Fin e_cnt, 2 * (max (π (E.get idx).1).1 (π (E.get idx).2).1 + 1)) * P := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun idx _ => by ring
        rw [h1, h2, ← Nat.add_mul, hE_map, ola_coeff_identity H π]
      have hbound : (N * (N * (N + 1) / 2) + olaCost H π) * P ≤
          (N * (N * (N + 1) / 2) + K_OLA) * P + N ^ 2 * e_cnt := by
        rw [← hfactor]; exact le_trans (Nat.add_le_add hV_lb hE_lb) hord_cost
      by_contra hgt
      have hmul := Nat.mul_le_mul_right P (show N * (N * (N + 1) / 2) + K_OLA + 1 ≤
        N * (N * (N + 1) / 2) + olaCost H π by omega)
      rw [Nat.add_one_mul] at hmul; dsimp only [P] at hmul hbound; omega

/-- Prefix-sum offset `off J j := ((J.take j).map Prod.fst).sum` under unit-chain expansion. -/
def chainOffset (J : List (ℕ × ℕ)) (j : ℕ) : ℕ :=
  ((J.take j).map Prod.fst).sum

/-- **Unit-Length Positive-Weight Chain Compression (`precWCToUnitLength`, `LRK '78`):**
Expands each job `j = (p_j, w_j)` into a chain of `p_j` unit jobs `(1, 1), ..., (1, w_j + 1)`,
shifting the threshold by `N_tot * (N_tot + 1) / 2`. -/
def precWCToUnitLength (inst : PrecWeightedCompInst) : PrecWeightedCompInst :=
  let J := inst.1; let n := J.length; let N_tot := (J.map Prod.fst).sum
  let unitJobs := (List.finRange n).flatMap fun j =>
    List.replicate ((J.get j).1 - 1) (1, 1) ++ [(1, (J.get j).2 + 1)]
  let chainPrecs := (List.finRange n).flatMap fun j =>
    (List.range ((J.get j).1 - 1)).map fun t => (chainOffset J j.1 + t, chainOffset J j.1 + t + 1)
  let origPrecs := inst.2.1.map fun e =>
    (chainOffset J e.1 + ((J.getD e.1 (1, 0)).1 - 1), chainOffset J e.2)
  (unitJobs, chainPrecs ++ origPrecs, inst.2.2 + N_tot * (N_tot + 1) / 2)

/-- Step identity `chainOffset J (j + 1) = chainOffset J j + J[j].1`. -/
private theorem chainOffset_succ (J : List (ℕ × ℕ)) (j : ℕ) (hj : j < J.length) :
    chainOffset J (j + 1) = chainOffset J j + J[j].1 := by
  unfold chainOffset; rw [List.take_succ_eq_append_getElem hj, List.map_append, List.sum_append]; simp

/-- Monotonicity of `chainOffset`. -/
private theorem chainOffset_mono (J : List (ℕ × ℕ)) {a b : ℕ} (hab : a ≤ b) :
    chainOffset J a ≤ chainOffset J b := by
  unfold chainOffset
  have htake : J.take a = (J.take b).take a := by rw [List.take_take, Nat.min_eq_left hab]
  conv_lhs => rw [htake]
  conv_rhs => rw [← List.take_append_drop a (J.take b), List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

/-- **Exact Correctness of Unit-Length Chain Compression (`precWCToUnitLength_iff`):**
For every well-formed nonempty `PrecWeightedCompInst` with positive lengths,
`precWCToUnitLength inst` is unit-well-formed and equivalent in feasibility! -/
theorem precWCToUnitLength_iff (inst : PrecWeightedCompInst)
    (hwf : PrecWCWellFormed inst) (hpos : ∀ j ∈ inst.1, 0 < j.1) (hne : 0 < inst.1.length) :
    PrecWCUnitWellFormed (precWCToUnitLength inst) ∧
    (PrecWCFeasible inst ↔ PrecWCFeasible (precWCToUnitLength inst)) := by
  classical
  let J := inst.1; let n := J.length; let N_tot := (J.map Prod.fst).sum
  let inst' := precWCToUnitLength inst
  have hp_pos : ∀ j : Fin n, 0 < (J.get j).1 := fun j => hpos _ (List.get_mem _ _)
  have hN_pos : 0 < N_tot := by
    have h0 := hp_pos ⟨0, hne⟩
    have hle0 := List.single_le_sum (fun _ _ => Nat.zero_le _) (J.get ⟨0, hne⟩).1
      (List.mem_map.mpr ⟨_, List.get_mem _ ⟨0, hne⟩, rfl⟩)
    change (J.get ⟨0, hne⟩).1 ≤ N_tot at hle0; exact lt_of_lt_of_le h0 hle0
  have hlen_prefix : ∀ k : ℕ, k ≤ n →
      (((List.finRange n).take k).flatMap fun j =>
        List.replicate ((J.get j).1 - 1) (1, 1) ++ [(1, (J.get j).2 + 1)]).length = chainOffset J k := by
    intro k; induction k with
    | zero => intro _; simp [chainOffset]
    | succ k ih =>
      intro hk
      rw [List.take_succ_eq_append_getElem (by rw [List.length_finRange]; omega), List.getElem_finRange,
        List.flatMap_append, List.length_append, ih (by omega), List.flatMap_singleton,
        List.length_append, List.length_replicate, List.length_singleton, chainOffset_succ J k (by omega)]
      have h0 : 0 < (J.get ⟨k, by omega⟩).1 := hp_pos ⟨k, by omega⟩
      rw [List.get_eq_getElem] at h0 ⊢; simp only [Fin.val_cast] at h0 ⊢; omega
  have hlen' : inst'.1.length = N_tot := by
    have h1 := hlen_prefix n le_rfl
    have h2 : chainOffset J n = N_tot := by unfold chainOffset; rw [show n = J.length from rfl, List.take_length]
    rwa [show (List.finRange n).take n = List.finRange n by simp, h2] at h1
  have hget_chain : ∀ (j : Fin n) (t : ℕ), t < (J.get j).1 →
      chainOffset J j.1 + t < N_tot ∧
      inst'.1.getD (chainOffset J j.1 + t) (0, 0) =
        (1, if t + 1 = (J.get j).1 then (J.get j).2 + 1 else 1) := by
    intro j t ht; have hj_pos : 0 < (J.get j).1 := hp_pos j
    have hlt_tot : chainOffset J j.1 + t < N_tot := by
      have h1 := chainOffset_succ J j.1 j.isLt; have h2 := chainOffset_mono J (show j.1 + 1 ≤ n by omega)
      have h3 : chainOffset J n = N_tot := by unfold chainOffset; rw [show n = J.length from rfl, List.take_length]
      rw [← List.get_eq_getElem (l := J) (i := j)] at h1; omega
    refine ⟨hlt_tot, ?_⟩; rw [List.getD_eq_getElem _ _ (by rw [hlen']; exact hlt_tot)]
    let f : Fin n → List (ℕ × ℕ) := fun u => List.replicate ((J.get u).1 - 1) (1, 1) ++ [(1, (J.get u).2 + 1)]
    have hsp : List.finRange n = (List.finRange n).take j.1 ++ [j] ++ (List.finRange n).drop (j.1 + 1) := by
      have h1 := List.take_append_drop (j.1 + 1) (List.finRange n)
      have h2 : (List.finRange n).take (j.1 + 1) = (List.finRange n).take j.1 ++ [j] := by
        rw [List.take_succ_eq_append_getElem (by rw [List.length_finRange]; exact j.isLt), List.getElem_finRange]
        simp
      rw [← h2, h1]
    have hL1 : (((List.finRange n).take j.1).flatMap f).length = chainOffset J j.1 := hlen_prefix j.1 (le_of_lt j.isLt)
    have hL2 : (f j).length = (J.get j).1 := by
      dsimp only [f]; rw [List.length_append, List.length_replicate, List.length_singleton]; omega
    have hrew : inst'.1 = ((List.finRange n).take j.1).flatMap f ++ f j ++
        ((List.finRange n).drop (j.1 + 1)).flatMap f := by
      change (List.finRange n).flatMap f = _
      conv_lhs => rw [hsp]; simp only [List.flatMap_append, List.flatMap_singleton]
    rw [list_getElem_eq_of_eq hrew _ _ (by rw [← hrew, hlen']; exact hlt_tot),
      List.getElem_append_left (by rw [List.length_append, hL1, hL2]; exact Nat.add_lt_add_left ht _),
      List.getElem_append_right (by rw [hL1]; exact Nat.le_add_right _ _)]
    simp only [hL1, Nat.add_sub_cancel_left]; dsimp only [f]
    by_cases hlast : t + 1 = (J.get j).1
    · rw [ite_eq_left hlast,
        List.getElem_append_right (by rw [List.length_replicate]; omega)]
      simp only [List.length_replicate, List.getElem_singleton]
    · rw [ite_eq_right hlast, List.getElem_append_left (by rw [List.length_replicate]; omega), List.getElem_replicate]
  have hchain_unique : ∀ (j₁ j₂ : Fin n) (t₁ t₂ : ℕ), t₁ < (J.get j₁).1 → t₂ < (J.get j₂).1 →
      chainOffset J j₁.1 + t₁ = chainOffset J j₂.1 + t₂ → j₁ = j₂ ∧ t₁ = t₂ := by
    intro j₁ j₂ t₁ t₂ ht₁ ht₂ hEq
    have hj : j₁ = j₂ := by
      rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
      · have h1 := chainOffset_succ J j₁.1 j₁.isLt; have h2 := chainOffset_mono J (show j₁.1 + 1 ≤ j₂.1 by omega)
        rw [← List.get_eq_getElem (l := J) (i := j₁)] at h1; omega
      · exact Fin.ext heq
      · have h1 := chainOffset_succ J j₂.1 j₂.isLt; have h2 := chainOffset_mono J (show j₂.1 + 1 ≤ j₁.1 by omega)
        rw [← List.get_eq_getElem (l := J) (i := j₂)] at h1; omega
    subst hj; exact ⟨rfl, by omega⟩
  have hlocate : ∀ u : ℕ, u < N_tot → ∃ (j0 : Fin n) (t0 : ℕ), t0 < (J.get j0).1 ∧ chainOffset J j0.1 + t0 = u := by
    intro u hu
    let cand := Finset.univ.filter fun j : Fin n => chainOffset J j.1 ≤ u
    obtain ⟨j0, hj0_mem, hj0_max⟩ := Finset.exists_max_image cand (fun j : Fin n => j.1)
      ⟨⟨0, hne⟩, by simp [cand, chainOffset]⟩
    have hj0_le : chainOffset J j0.1 ≤ u := (Finset.mem_filter.mp hj0_mem).2
    have hlt_next : u < chainOffset J j0.1 + (J.get j0).1 := by
      have hsucc := chainOffset_succ J j0.1 j0.isLt; rw [← List.get_eq_getElem (l := J) (i := j0)] at hsucc
      by_cases hlast : j0.1 + 1 < n
      · have hgt : u < chainOffset J (j0.1 + 1) := by
          by_contra hle'
          have := hj0_max ⟨j0.1 + 1, hlast⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle'⟩)
          dsimp only at this; omega
        omega
      · have h2 : chainOffset J n = N_tot := by unfold chainOffset; rw [show n = J.length from rfl, List.take_length]
        rw [show j0.1 + 1 = n by omega] at hsucc; omega
    exact ⟨j0, u - chainOffset J j0.1, by omega, by omega⟩
  let tailOf (j : Fin n) : ℕ := chainOffset J j.1 + ((J.get j).1 - 1)
  have htail_lt : ∀ j : Fin n, tailOf j < N_tot := fun j => (hget_chain j _ (by have := hp_pos j; omega)).1
  have hunit_wc : ∀ order' : List ℕ, order'.Perm (List.range N_tot) →
      precWC inst'.1 order' = N_tot * (N_tot + 1) / 2 + ∑ j : Fin n, (J.get j).2 * (order'.idxOf (tailOf j) + 1) := by
    intro order' hperm'; rw [precWC_eq_sum]
    have hnd' := hperm'.nodup_iff.mpr List.nodup_range
    have hlen_o : order'.length = N_tot := by rw [hperm'.length_eq, List.length_range]
    have hC_unit : ∀ idx : Fin order'.length,
        ∑ r ∈ Finset.univ.filter (fun r : Fin order'.length => r ≤ idx),
          (inst'.1.getD (order'.get r) (0, 0)).1 = idx.1 + 1 := fun idx => by
      have hpt : ∀ r : Fin order'.length, (inst'.1.getD (order'.get r) (0, 0)).1 = 1 := fun r => by
        obtain ⟨j0, t0, ht0, hEq0⟩ := hlocate _ (List.mem_range.mp (hperm'.mem_iff.mp (List.get_mem _ _)))
        rw [← hEq0, (hget_chain j0 t0 ht0).2]
      simp_rw [hpt, Finset.sum_const, smul_eq_mul, mul_one, card_fin_le]
    simp_rw [hC_unit]
    have hw_split : ∀ idx : Fin order'.length,
        (inst'.1.getD (order'.get idx) (0, 0)).2 =
          1 + ∑ j : Fin n, if order'.get idx = tailOf j then (J.get j).2 else 0 := fun idx => by
      obtain ⟨j0, t0, ht0, hEq0⟩ := hlocate _ (List.mem_range.mp (hperm'.mem_iff.mp (List.get_mem _ _)))
      rw [← hEq0, (hget_chain j0 t0 ht0).2]; dsimp only
      by_cases hlast : t0 + 1 = (J.get j0).1
      · rw [ite_eq_left hlast, Finset.sum_eq_single j0]
        · have ht_eq : chainOffset J j0.1 + t0 = tailOf j0 := by
            dsimp [tailOf]; simp only [List.get_eq_getElem] at hlast ⊢; omega
          rw [ite_eq_left ht_eq, add_comm]
        · intro j _ hne_j; have hneq : chainOffset J j0.1 + t0 ≠ tailOf j := fun h =>
              hne_j ((hchain_unique j0 j t0 _ ht0 (by have := hp_pos j; omega) h).1.symm)
          rw [ite_eq_right hneq]
        · simp
      · rw [ite_eq_right hlast]
        have hz : ∑ j : Fin n, (if chainOffset J j0.1 + t0 = tailOf j then (J.get j).2 else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            have hneq : chainOffset J j0.1 + t0 ≠ tailOf j := fun h => by
              have hu := hchain_unique j0 j t0 _ ht0 (by have := hp_pos j; omega) h
              have hj0 : j0 = j := hu.1; subst hj0; exact hlast (by omega)
            rw [ite_eq_right hneq]
        rw [hz, add_zero]
    simp_rw [hw_split, add_mul, one_mul, Finset.sum_add_distrib]; congr 1
    · have hsum_ord : 2 * ∑ b : Fin order'.length, (b.1 + 1) = N_tot * (N_tot + 1) := by
        rw [← hlen_o]; exact two_mul_sum_fin_succ order'.length
      rw [Finset.sum_add_distrib] at hsum_ord; clear * - hsum_ord; omega
    · simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
      have hmem_t : tailOf j ∈ order' := hperm'.mem_iff.mpr (List.mem_range.mpr (htail_lt j))
      let posT : Fin order'.length := ⟨order'.idxOf (tailOf j), List.idxOf_lt_length_iff.mpr hmem_t⟩
      have hget_t : order'.get posT = tailOf j := by rw [List.get_eq_getElem]; exact List.getElem_idxOf _
      rw [Finset.sum_eq_single posT]
      · dsimp only [posT]; rw [hget_t, ite_eq_left rfl]
      · intro idx _ hne_idx
        have hneq : order'.get idx ≠ tailOf j :=
          fun h => hne_idx ((List.nodup_iff_injective_get.mp hnd') (h.trans hget_t.symm))
        rw [ite_eq_right hneq, zero_mul]
      · simp
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp; dsimp only [inst', precWCToUnitLength] at hp
    rcases List.mem_append.mp hp with hch | hor
    · rcases List.mem_flatMap.mp hch with ⟨j, _, hpm⟩; rcases List.mem_map.mp hpm with ⟨t, ht, rfl⟩
      have htlt : t < (J.get j).1 - 1 := List.mem_range.mp ht; have := hp_pos j
      have h1 := (hget_chain j t (by omega)).1; have h2 := (hget_chain j (t + 1) (by omega)).1
      change _ < inst'.1.length ∧ _ < inst'.1.length ∧ _; rw [hlen']; exact ⟨h1, by omega, by omega⟩
    · rcases List.mem_map.mp hor with ⟨e, he, rfl⟩; obtain ⟨he1, he2, hene⟩ := hwf e he
      have hgd : (J.getD e.1 (1, 0)).1 = (J.get ⟨e.1, he1⟩).1 := by rw [List.getD_eq_getElem _ _ he1]; rfl
      have h1 := htail_lt ⟨e.1, he1⟩
      have h2 : chainOffset J e.2 < N_tot := by simpa using (hget_chain ⟨e.2, he2⟩ 0 (hp_pos ⟨e.2, he2⟩)).1
      change _ < inst'.1.length ∧ _ < inst'.1.length ∧ _; rw [hlen', hgd]
      refine ⟨h1, h2, fun hEq => ?_⟩
      have hEq' : chainOffset J (⟨e.1, he1⟩ : Fin n).1 + ((J.get ⟨e.1, he1⟩).1 - 1) =
          chainOffset J (⟨e.2, he2⟩ : Fin n).1 + 0 := by simpa using hEq
      exact hene (Fin.mk.inj (hchain_unique ⟨e.1, he1⟩ ⟨e.2, he2⟩ ((J.get ⟨e.1, he1⟩).1 - 1) 0
        (by have := hp_pos ⟨e.1, he1⟩; omega) (hp_pos ⟨e.2, he2⟩) hEq').1)
  · intro u hu; dsimp only [inst', precWCToUnitLength] at hu
    rcases List.mem_flatMap.mp hu with ⟨_, _, hjm⟩; rcases List.mem_append.mp hjm with hrep | hsing
    · rcases List.mem_replicate.mp hrep with ⟨_, rfl⟩; exact ⟨rfl, Nat.zero_lt_one⟩
    · rcases List.mem_singleton.mp hsing with rfl; exact ⟨rfl, Nat.succ_pos _⟩
  · have hsumN := two_mul_sum_fin_succ N_tot
    have h1 : 1 ≤ ∑ r : Fin N_tot, (r.1 + 1) :=
      le_trans (by omega) (Finset.single_le_sum (f := fun r : Fin N_tot => r.1 + 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, hN_pos⟩ : Fin N_tot)))
    change 0 < inst.2.2 + N_tot * (N_tot + 1) / 2; clear * - hsumN h1; omega
  · constructor
    · rintro ⟨order, hord_perm, hord_prec, hord_cost⟩
      choose origJ origT horig_lt horig_eq using fun u : Fin N_tot => hlocate u.1 u.isLt
      have horig_of : ∀ (j : Fin n) (t : ℕ) (ht : t < (J.get j).1),
          let u : Fin N_tot := ⟨chainOffset J j.1 + t, (hget_chain j t ht).1⟩
          origJ u = j ∧ origT u = t := fun j t ht => hchain_unique _ j _ t (horig_lt _) ht (horig_eq _)
      let key : Fin N_tot → ℕ := fun u => order.idxOf (origJ u).1 * (N_tot + 1) + origT u
      have hkey_inj : Function.Injective key := fun u₁ u₂ h => by
        have h1 := (hget_chain (origJ u₁) (origT u₁) (horig_lt u₁)).1
        have h2 := (hget_chain (origJ u₂) (origT u₂) (horig_lt u₂)).1
        have hpair := nat_pair_encode_inj (by omega : origT u₁ < N_tot + 1) (by omega : origT u₂ < N_tot + 1) h
        have hj : origJ u₁ = origJ u₂ := Fin.ext (list_idxOf_inj_of_lt
          (hord_perm.mem_iff.mpr (List.mem_range.mpr (origJ u₁).isLt))
          (hord_perm.mem_iff.mpr (List.mem_range.mpr (origJ u₂).isLt)) hpair.1)
        exact Fin.ext (by rw [← horig_eq u₁, ← horig_eq u₂, hj, hpair.2])
      obtain ⟨σ', hσ'_mono⟩ := exists_strictMono_perm_nat key hkey_inj
      let order' : List ℕ := (List.finRange N_tot).map fun r => (σ' r).1
      obtain ⟨hord'_nd, hord'_perm, hord'_idx⟩ := perm_range_order_spec σ'
      have hidx_iff : ∀ u₁ u₂ : Fin N_tot, order'.idxOf u₁.1 < order'.idxOf u₂.1 ↔ key u₁ < key u₂ := fun u₁ u₂ => by
        rw [hord'_idx, hord'_idx]; exact Fin.lt_def.symm.trans (strictMono_perm_lt_iff hσ'_mono u₁ u₂)
      refine ⟨order', by rwa [hlen'], ?_, ?_⟩
      · intro p hp; dsimp only [inst', precWCToUnitLength] at hp
        rcases List.mem_append.mp hp with hch | hor
        · rcases List.mem_flatMap.mp hch with ⟨j, _, hpm⟩; rcases List.mem_map.mp hpm with ⟨t, ht, rfl⟩
          have htlt : t < (J.get j).1 - 1 := List.mem_range.mp ht; have hj_pos := hp_pos j
          let u1 : Fin N_tot := ⟨chainOffset J j.1 + t, (hget_chain j t (by omega)).1⟩
          let u2 : Fin N_tot := ⟨chainOffset J j.1 + (t + 1), (hget_chain j (t + 1) (by omega)).1⟩
          change order'.idxOf u1.1 < order'.idxOf u2.1; rw [hidx_iff]; dsimp only [key]
          have h1 := horig_of j t (by omega); have h2 := horig_of j (t + 1) (by omega)
          rw [h1.1, h1.2, h2.1, h2.2]; omega
        · rcases List.mem_map.mp hor with ⟨e, he, rfl⟩; obtain ⟨he1, he2, _⟩ := hwf e he
          have hgd : (J.getD e.1 (1, 0)).1 = (J.get ⟨e.1, he1⟩).1 := by rw [List.getD_eq_getElem _ _ he1]; rfl
          let u1 : Fin N_tot := ⟨tailOf ⟨e.1, he1⟩, htail_lt _⟩
          let u2 : Fin N_tot := ⟨chainOffset J e.2 + 0, (hget_chain ⟨e.2, he2⟩ 0 (hp_pos _)).1⟩
          rw [hgd]; change order'.idxOf u1.1 < order'.idxOf u2.1; rw [hidx_iff]; dsimp only [key]
          have h1 := horig_of ⟨e.1, he1⟩ ((J.get ⟨e.1, he1⟩).1 - 1) (by have := hp_pos ⟨e.1, he1⟩; omega)
          have h2 := horig_of ⟨e.2, he2⟩ 0 (hp_pos ⟨e.2, he2⟩)
          rw [h1.1, h1.2, h2.1, h2.2]; have hlt_o := hord_prec e he; dsimp only at hlt_o ⊢
          have hmul := Nat.mul_le_mul_right (N_tot + 1) hlt_o; rw [Nat.add_one_mul] at hmul
          have htl := htail_lt ⟨e.1, he1⟩; dsimp only [tailOf] at htl; omega
      · rw [hunit_wc order' hord'_perm]
        have hord_len : order.length = n := by rw [hord_perm.length_eq, List.length_range]
        let ePos : Fin n ≃ Fin order.length := Equiv.ofBijective
          (fun j => ⟨order.idxOf j.1, List.idxOf_lt_length_iff.mpr (hord_perm.mem_iff.mpr (List.mem_range.mpr j.isLt))⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h => Fin.ext (list_idxOf_inj_of_lt
            (hord_perm.mem_iff.mpr (List.mem_range.mpr a.isLt))
            (hord_perm.mem_iff.mpr (List.mem_range.mpr b.isLt)) (congrArg Fin.val h)), by simp [hord_len]⟩)
        have hcost_eq : ∑ j : Fin n, (J.get j).2 * (order'.idxOf (tailOf j) + 1) = precWC J order := by
          rw [precWC_eq_sum, ← Equiv.sum_comp ePos]; refine Finset.sum_congr rfl fun j _ => ?_
          have hget_j : order.get (ePos j) = j.1 := by rw [List.get_eq_getElem]; exact List.getElem_idxOf _
          rw [hget_j, List.getD_eq_getElem _ _ j.isLt]; congr 1
          let uT : Fin N_tot := ⟨tailOf j, htail_lt j⟩
          have hpos_eq : order'.idxOf (tailOf j) + 1 =
              (Finset.univ.filter fun u : Fin N_tot => key u ≤ key uT).card := by
            rw [show order'.idxOf (tailOf j) = (σ'.symm uT).1 from hord'_idx uT, ← card_fin_le (σ'.symm uT)]
            have himg : (Finset.univ.filter fun r : Fin N_tot => r ≤ σ'.symm uT).image σ' =
                Finset.univ.filter fun u : Fin N_tot => key u ≤ key uT := by
              ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨r, hr, rfl⟩; exact (eq_or_lt_of_le hr).elim (fun h => by rw [h]; simp)
                  (fun hlt => le_of_lt (by simpa using hσ'_mono r (σ'.symm uT) hlt))
              · intro hle; refine ⟨σ'.symm u, ?_, by simp⟩
                exact (eq_or_lt_of_le hle).elim (fun hEq => by rw [hkey_inj hEq])
                  (fun hlt => le_of_lt (Fin.lt_def.mpr (by
                    have := (hidx_iff u uT).mpr hlt; rw [hord'_idx, hord'_idx] at this; exact this)))
            rw [← himg, Finset.card_image_of_injective _ σ'.injective]
          rw [hpos_eq]
          have hfilt_eq : Finset.univ.filter (fun u : Fin N_tot => key u ≤ key uT) =
              Finset.univ.filter (fun u : Fin N_tot => order.idxOf (origJ u).1 ≤ order.idxOf j.1) := by
            have huT := horig_of j ((J.get j).1 - 1) (by have := hp_pos j; omega)
            have hkey_uT : key uT = order.idxOf j.1 * (N_tot + 1) + ((J.get j).1 - 1) := by
              dsimp only [key]; rw [huT.1, huT.2]
            have htT_l := htail_lt j; dsimp only [tailOf] at htT_l
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hkey_uT]
            have htu_l := (hget_chain (origJ u) (origT u) (horig_lt u)).1; dsimp only [key]
            constructor
            · intro hle; by_contra hgt
              have h1 := Nat.mul_le_mul_right (N_tot + 1) (show order.idxOf j.1 + 1 ≤ order.idxOf (origJ u).1 by omega)
              rw [Nat.add_one_mul] at h1; omega
            · intro hle
              rcases eq_or_lt_of_le hle with hEq | hlt
              · have hj : origJ u = j := Fin.ext (list_idxOf_inj_of_lt
                  (hord_perm.mem_iff.mpr (List.mem_range.mpr (origJ u).isLt))
                  (hord_perm.mem_iff.mpr (List.mem_range.mpr j.isLt)) hEq)
                have hlt_u := horig_lt u; rw [hj] at hlt_u ⊢; have := hp_pos j; omega
              · have h1 := Nat.mul_le_mul_right (N_tot + 1)
                  (show order.idxOf (origJ u).1 + 1 ≤ order.idxOf j.1 by omega)
                rw [Nat.add_one_mul] at h1; omega
          rw [hfilt_eq, Finset.card_eq_sum_ones,
            ← Finset.sum_fiberwise_of_maps_to
              (t := Finset.univ.filter fun i : Fin n => order.idxOf i.1 ≤ order.idxOf j.1)
              (g := origJ) (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)]
          have hfib : ∀ i ∈ Finset.univ.filter (fun i : Fin n => order.idxOf i.1 ≤ order.idxOf j.1),
              (∑ _u ∈ (Finset.univ.filter (fun u : Fin N_tot => order.idxOf (origJ u).1 ≤ order.idxOf j.1)).filter
                (fun u => origJ u = i), 1) = (J.get i).1 := fun i hi => by
            rw [Finset.sum_const, smul_eq_mul, mul_one]
            have hbij : ((Finset.univ.filter (fun u : Fin N_tot => order.idxOf (origJ u).1 ≤ order.idxOf j.1)).filter
                (fun u => origJ u = i)).card = (Finset.range (J.get i).1).card :=
              Finset.card_bij (fun u _ => origT u)
                (fun u hu => Finset.mem_range.mpr (by rw [← (Finset.mem_filter.mp hu).2]; exact horig_lt u))
                (fun u₁ hu₁ u₂ hu₂ h => Fin.ext (by
                  rw [← horig_eq u₁, ← horig_eq u₂, (Finset.mem_filter.mp hu₁).2, (Finset.mem_filter.mp hu₂).2, h]))
                (fun t ht => by
                  have htlt := Finset.mem_range.mp ht
                  let u : Fin N_tot := ⟨chainOffset J i.1 + t, (hget_chain i t htlt).1⟩
                  have hu := horig_of i t htlt
                  exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    by rw [hu.1]; exact (Finset.mem_filter.mp hi).2⟩, hu.1⟩, hu.2⟩)
            rw [hbij, Finset.card_range]
          rw [Finset.sum_congr rfl hfib]
          refine Finset.sum_nbij ePos
            (fun i hi => Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ _ _ h => ePos.injective h)
            (fun r hr => ⟨ePos.symm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hle_v : r.1 ≤ order.idxOf j.1 := Fin.le_iff_val_le_val.mp (Finset.mem_filter.mp hr).2
              have hval : order.idxOf (ePos.symm r).1 = r.1 := congrArg Fin.val (Equiv.apply_symm_apply ePos r)
              omega⟩, Equiv.apply_symm_apply _ _⟩)
            (fun i _ => by
              have hgi : order.get (ePos i) = i.1 := by rw [List.get_eq_getElem]; exact List.getElem_idxOf _
              rw [hgi, List.getD_eq_getElem _ _ i.isLt]; rfl)
        change precWC J order ≤ inst.2.2 at hord_cost
        rw [add_comm (N_tot * (N_tot + 1) / 2), hcost_eq]; exact Nat.add_le_add_right hord_cost _
    · rintro ⟨order', hord'_perm, hord'_prec, hord'_cost⟩
      have hord'_nd := hord'_perm.nodup_iff.mpr List.nodup_range
      have hord'_perm' : order'.Perm (List.range N_tot) := by rwa [hlen'] at hord'_perm
      have htail_mem : ∀ j : Fin n, tailOf j ∈ order' :=
        fun j => hord'_perm'.mem_iff.mpr (List.mem_range.mpr (htail_lt j))
      have htail_idx_inj : Function.Injective (fun j : Fin n => order'.idxOf (tailOf j)) := fun j₁ j₂ h =>
        (hchain_unique j₁ j₂ _ _ (by have := hp_pos j₁; omega) (by have := hp_pos j₂; omega)
          (list_idxOf_inj_of_lt (htail_mem j₁) (htail_mem j₂) h)).1
      obtain ⟨π, hπ_mono⟩ := exists_strictMono_perm_nat (fun j : Fin n => order'.idxOf (tailOf j)) htail_idx_inj
      let order : List ℕ := (List.finRange n).map fun r => (π r).1
      obtain ⟨hord_nd, hord_perm, hord_idx⟩ := perm_range_order_spec π
      have hchain_mono : ∀ (j : Fin n) (t : ℕ), t < (J.get j).1 →
          order'.idxOf (chainOffset J j.1 + t) ≤ order'.idxOf (tailOf j) := fun j => by
        suffices hd : ∀ (d t : ℕ), t + d = (J.get j).1 - 1 →
            order'.idxOf (chainOffset J j.1 + t) ≤ order'.idxOf (tailOf j) by
          intro t ht; exact hd ((J.get j).1 - 1 - t) t (by have := hp_pos j; omega)
        intro d; induction d with
        | zero =>
          intro t ht; simp only [Nat.add_zero] at ht; subst ht; dsimp only [tailOf]
          try rw [List.get_eq_getElem (l := J) (i := j)]
        | succ d ih =>
          intro t ht
          have hstep := hord'_prec _ (List.mem_append_left _ (List.mem_flatMap.mpr
            ⟨j, List.mem_finRange j,
              List.mem_map.mpr ⟨t, List.mem_range.mpr (by change t < (J.get j).1 - 1; omega), rfl⟩⟩))
          exact le_trans (le_of_lt hstep) (ih (t + 1) (by omega))
      refine ⟨order, hord_perm, ?_, ?_⟩
      · intro e he; obtain ⟨he1, he2, _⟩ := hwf e he
        have hstep := hord'_prec _ (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))
        have hgd : (J.getD e.1 (1, 0)).1 = (J.get ⟨e.1, he1⟩).1 := by rw [List.getD_eq_getElem _ _ he1]; rfl
        rw [hgd] at hstep
        have hlt_tail : order'.idxOf (tailOf ⟨e.1, he1⟩) < order'.idxOf (tailOf ⟨e.2, he2⟩) :=
          lt_of_lt_of_le hstep (by simpa using hchain_mono ⟨e.2, he2⟩ 0 (hp_pos ⟨e.2, he2⟩))
        change _ < _; rw [hord_idx ⟨e.1, he1⟩, hord_idx ⟨e.2, he2⟩]
        exact Fin.lt_def.mp ((strictMono_perm_lt_iff (f := fun j : Fin n => order'.idxOf (tailOf j))
          hπ_mono ⟨e.1, he1⟩ ⟨e.2, he2⟩).mpr hlt_tail)
      · rw [hunit_wc order' hord'_perm'] at hord'_cost; rw [precWC_eq_sum]
        have hord_len : order.length = n := by simp [order]
        have hsum_le : ∑ idx : Fin order.length, (J.getD (order.get idx) (0, 0)).2 *
              ∑ r ∈ Finset.univ.filter (fun r : Fin order.length => r ≤ idx), (J.getD (order.get r) (0, 0)).1 ≤
            ∑ j : Fin n, (J.get j).2 * (order'.idxOf (tailOf j) + 1) := by
          rw [← Equiv.sum_comp (finCongr hord_len.symm), ← Equiv.sum_comp π.symm]
          refine Finset.sum_le_sum fun j _ => ?_
          have hget_j : order.get (finCongr hord_len.symm (π.symm j)) = j.1 := by simp [order, List.get_eq_getElem]
          rw [hget_j, List.getD_eq_getElem _ _ j.isLt]; refine Nat.mul_le_mul_left _ ?_
          let posSet : Finset ℕ :=
            (Finset.univ.filter (fun r : Fin order.length => r ≤ finCongr hord_len.symm (π.symm j))).biUnion
              fun r => (Finset.range (J.getD (order.get r) (0, 0)).1).image
                fun t => order'.idxOf (chainOffset J (order.get r) + t)
          have hcard_pos : posSet.card =
              ∑ r ∈ Finset.univ.filter (fun r : Fin order.length => r ≤ finCongr hord_len.symm (π.symm j)),
                (J.getD (order.get r) (0, 0)).1 := by
            rw [Finset.card_biUnion]
            · refine Finset.sum_congr rfl fun r _ => ?_
              have hr_lt : order.get r < n := List.mem_range.mp (hord_perm.mem_iff.mp (List.get_mem _ _))
              rw [Finset.card_image_of_injOn, Finset.card_range]
              intro t₁ ht₁ t₂ ht₂ hEq
              have h1 : t₁ < (J.get ⟨order.get r, hr_lt⟩).1 := by
                have := Finset.mem_range.mp ht₁; rwa [List.getD_eq_getElem _ _ hr_lt] at this
              have h2 : t₂ < (J.get ⟨order.get r, hr_lt⟩).1 := by
                have := Finset.mem_range.mp ht₂; rwa [List.getD_eq_getElem _ _ hr_lt] at this
              have heq_idx := list_idxOf_inj_of_lt
                (hord'_perm'.mem_iff.mpr (List.mem_range.mpr (hget_chain ⟨order.get r, hr_lt⟩ t₁ h1).1))
                (hord'_perm'.mem_iff.mpr (List.mem_range.mpr (hget_chain ⟨order.get r, hr_lt⟩ t₂ h2).1)) hEq
              dsimp only at heq_idx; omega
            · intro r₁ _ r₂ _ hne_r; change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
              rcases Finset.mem_image.mp hx1 with ⟨t₁, ht₁, rfl⟩
              rcases Finset.mem_image.mp hx2 with ⟨t₂, ht₂, hEq⟩
              have hr1 : order.get r₁ < n := List.mem_range.mp (hord_perm.mem_iff.mp (List.get_mem _ _))
              have hr2 : order.get r₂ < n := List.mem_range.mp (hord_perm.mem_iff.mp (List.get_mem _ _))
              have h1 : t₁ < (J.get ⟨order.get r₁, hr1⟩).1 := by
                have := Finset.mem_range.mp ht₁; rwa [List.getD_eq_getElem _ _ hr1] at this
              have h2 : t₂ < (J.get ⟨order.get r₂, hr2⟩).1 := by
                have := Finset.mem_range.mp ht₂; rwa [List.getD_eq_getElem _ _ hr2] at this
              have hEq' : order'.idxOf (chainOffset J (⟨order.get r₁, hr1⟩ : Fin n).1 + t₁) =
                  order'.idxOf (chainOffset J (⟨order.get r₂, hr2⟩ : Fin n).1 + t₂) := hEq.symm
              have hEq_c := list_idxOf_inj_of_lt
                (hord'_perm'.mem_iff.mpr (List.mem_range.mpr (hget_chain ⟨order.get r₁, hr1⟩ t₁ h1).1))
                (hord'_perm'.mem_iff.mpr (List.mem_range.mpr (hget_chain ⟨order.get r₂, hr2⟩ t₂ h2).1)) hEq'
              have hu := hchain_unique ⟨order.get r₁, hr1⟩ ⟨order.get r₂, hr2⟩ t₁ t₂ h1 h2 hEq_c
              exact hne_r ((List.nodup_iff_injective_get.mp hord_nd) (Fin.mk.inj hu.1))
          have hsub : posSet ⊆ Finset.range (order'.idxOf (tailOf j) + 1) := fun x hx => by
            rcases Finset.mem_biUnion.mp hx with ⟨r, hr, hxr⟩
            rcases Finset.mem_image.mp hxr with ⟨t, ht, rfl⟩
            have hr_le := (Finset.mem_filter.mp hr).2
            have hr_lt : order.get r < n := List.mem_range.mp (hord_perm.mem_iff.mp (List.get_mem _ _))
            have htlt : t < (J.get ⟨order.get r, hr_lt⟩).1 := by
              have := Finset.mem_range.mp ht; rwa [List.getD_eq_getElem _ _ hr_lt] at this
            have h1 := hchain_mono ⟨order.get r, hr_lt⟩ t htlt; dsimp only at h1
            have hr_val : (⟨order.get r, hr_lt⟩ : Fin n) = π (finCongr hord_len r) :=
              Fin.ext (by simp [order, List.get_eq_getElem]; rfl)
            have hle_fin : finCongr hord_len r ≤ π.symm j :=
              Fin.le_iff_val_le_val.mpr (by simpa using Fin.le_iff_val_le_val.mp hr_le)
            have h2 : order'.idxOf (tailOf ⟨order.get r, hr_lt⟩) ≤ order'.idxOf (tailOf j) := by
              rw [hr_val]
              exact (eq_or_lt_of_le hle_fin).elim (fun h => by rw [h, Equiv.apply_symm_apply])
                (fun h => le_of_lt (by simpa using hπ_mono _ _ h))
            exact Finset.mem_range.mpr (by omega)
          have hle := Finset.card_le_card hsub; rwa [hcard_pos, Finset.card_range] at hle
        have hcost' : N_tot * (N_tot + 1) / 2 + ∑ j : Fin n, (J.get j).2 * (order'.idxOf (tailOf j) + 1) ≤
            inst.2.2 + N_tot * (N_tot + 1) / 2 := hord'_cost
        exact Nat.le_of_add_le_add_left (le_trans (Nat.add_le_add_left hsum_le _)
          (hcost'.trans_eq (add_comm inst.2.2 _)))

/-- **Complete `3-SAT → 1 | prec | ∑ w_j C_j` Reduction (`reduce3SATToPrecWC`, `LRK '78`):**
Discharges `PrecedenceWeightedCompletionWanted.lean`. -/
def reduce3SATToPrecWC (φ : Formula3SAT) : PrecWeightedCompInst :=
  let ψ := threeSATToMax2SAT (formula3SATToGJS φ)
  let G := max2SATToSimpleMaxCut ψ
  let k := max2SATToCutTarget ψ (7 * (formula3SATToGJS φ).length)
  let n := max2SATToCutVerts ψ
  let m := (orderedEdges G).length
  if k = 0 then ([(1, 1)], [], 1)
  else if k ≤ m then
    let M := n * m + 2; let N := n + M
    olaToPrecWC (maxCutComplementGraph G M) (N * (N ^ 2 - 1) / 6 - k * (M + 1))
  else olaToPrecWC (graphFromEdges 2 [(0, 1)]) 0

/-- **Complete `3-SAT → 1 | prec, p_j = 1, w_j > 0 | ∑ w_j C_j` Reduction
(`reduce3SATToPrecWCUnit`, `LRK '78`):**
Discharges `PrecedenceWeightedCompletionUnitLengthsWanted.lean`. -/
def reduce3SATToPrecWCUnit (φ : Formula3SAT) : PrecWeightedCompInst :=
  precWCToUnitLength (reduce3SATToPrecWC φ)

/-- **Lenstra–Rinnooy Kan '78 `NP`-Completeness Theorem (`lrk78_prec_weighted_completion_np_complete_reduction`,
*Oper. Res.* 26(1):22–35, `doi:10.1287/opre.26.1.22`):**
Simultaneously discharges BOTH `PrecedenceWeightedCompletionWanted.lean` and
`PrecedenceWeightedCompletionUnitLengthsWanted.lean`. -/
theorem lrk78_prec_weighted_completion_np_complete_reduction (φ : Formula3SAT) :
    PrecWCWellFormed (reduce3SATToPrecWC φ) ∧
    (Satisfiable3SAT φ ↔ PrecWCFeasible (reduce3SATToPrecWC φ)) ∧
    PrecWCUnitWellFormed (reduce3SATToPrecWCUnit φ) ∧
    (Satisfiable3SAT φ ↔ PrecWCFeasible (reduce3SATToPrecWCUnit φ)) := by
  let ψ := threeSATToMax2SAT (formula3SATToGJS φ)
  let G := max2SATToSimpleMaxCut ψ
  let k := max2SATToCutTarget ψ (7 * (formula3SATToGJS φ).length)
  let n := max2SATToCutVerts ψ; let m := (orderedEdges G).length
  have hsat_cut : Satisfiable3SAT φ ↔ HasSimpleMaxCut G k :=
    (formula3SATToGJS_iff φ).trans ((threeSATToMax2SAT_iff _).trans (max2SATToSimpleMaxCut_iff _ _))
  have hred_eq : reduce3SATToPrecWC φ =
      if k = 0 then ([(1, 1)], [], 1)
      else if k ≤ m then
        let M := n * m + 2; let N := n + M
        olaToPrecWC (maxCutComplementGraph G M) (N * (N ^ 2 - 1) / 6 - k * (M + 1))
      else olaToPrecWC (graphFromEdges 2 [(0, 1)]) 0 := rfl
  have hbase : PrecWCWellFormed (reduce3SATToPrecWC φ) ∧
      (∀ j ∈ (reduce3SATToPrecWC φ).1, 0 < j.1) ∧ 0 < (reduce3SATToPrecWC φ).1.length ∧
      (Satisfiable3SAT φ ↔ PrecWCFeasible (reduce3SATToPrecWC φ)) := by
    by_cases hk0 : k = 0
    · have hval : reduce3SATToPrecWC φ = ([(1, 1)], [], 1) := by rw [hred_eq, ite_eq_left hk0]
      rw [hval]
      refine ⟨by simp [PrecWCWellFormed], by simp, by simp, ?_⟩
      rw [hsat_cut, hk0]
      exact ⟨fun _ => ⟨[0], List.Perm.refl _, by simp, by decide⟩, fun _ => ⟨fun _ => false, Nat.zero_le _⟩⟩
    · by_cases hkm : k ≤ m
      · have hval : reduce3SATToPrecWC φ =
            let M := n * m + 2; let N := n + M
            olaToPrecWC (maxCutComplementGraph G M) (N * (N ^ 2 - 1) / 6 - k * (M + 1)) := by
          rw [hred_eq, ite_eq_right hk0, ite_eq_left hkm]
        rw [hval]
        have hola_iff := simpleMaxCut_to_ola_core G k (Nat.pos_of_ne_zero hk0) hkm
        have hprec := olaToPrecWC_iff (maxCutComplementGraph G (n * m + 2))
          ((n + (n * m + 2)) * ((n + (n * m + 2)) ^ 2 - 1) / 6 - k * (n * m + 2 + 1)) (by omega)
        exact ⟨hprec.1, fun j hj => (hprec.2.1 j hj).1, hprec.2.2.1, hsat_cut.trans (hola_iff.trans hprec.2.2.2)⟩
      · have hval : reduce3SATToPrecWC φ = olaToPrecWC (graphFromEdges 2 [(0, 1)]) 0 := by
          rw [hred_eq, ite_eq_right hk0, ite_eq_right hkm]
        rw [hval]
        have hprec := olaToPrecWC_iff (graphFromEdges 2 [(0, 1)]) 0 (by omega)
        refine ⟨hprec.1, fun j hj => (hprec.2.1 j hj).1, hprec.2.2.1, ?_⟩
        rw [hsat_cut, ← hprec.2.2.2]
        refine ⟨fun ⟨f, hf⟩ => absurd (le_trans hf (List.length_filter_le _ _)) (by omega), fun ⟨π, hπ⟩ => ?_⟩
        have hmem : ((0 : Fin 2), (1 : Fin 2)) ∈ orderedEdges (graphFromEdges 2 [(0, 1)]) := by decide
        have hne : (π 0).1 ≠ (π 1).1 := Fin.val_ne_of_ne (fun h => by cases π.injective h)
        have hle : Int.natAbs (((π 0).1 : ℤ) - ((π 1).1 : ℤ)) ≤ olaCost (graphFromEdges 2 [(0, 1)]) π :=
          List.single_le_sum (fun _ _ => Nat.zero_le _) _
            (List.mem_map.mpr ⟨((0 : Fin 2), (1 : Fin 2)), hmem, rfl⟩)
        omega
  have hunit := precWCToUnitLength_iff (reduce3SATToPrecWC φ) hbase.1 hbase.2.1 hbase.2.2.1
  exact ⟨hbase.1, hbase.2.2.2, hunit.1, hbase.2.2.2.trans hunit.2⟩

/-- Concrete instance of `P | size_j, p_j = 1 | ∑ C_j` matching
`UnitParallelTaskInstance = ℕ × List ℕ × ℕ`. -/
abbrev UnitParallelTaskInst := ℕ × List ℕ × ℕ

/-- Well-formedness of `UnitParallelTaskInst`. -/
def UnitParallelTaskWellFormed (i : UnitParallelTaskInst) : Prop :=
  0 < i.1 ∧ (∀ q ∈ i.2.1, 0 < q ∧ q ≤ i.1) ∧ 0 < i.2.2

/-- Feasibility of `UnitParallelTaskInst`. -/
def UnitParallelTaskFeasible (i : UnitParallelTaskInst) : Prop :=
  ∃ s : Fin i.2.1.length → ℕ,
    (∀ t : ℕ, (∑ j ∈ Finset.univ.filter (fun j : Fin i.2.1.length => s j = t), i.2.1.get j) ≤ i.1) ∧
    ∑ j : Fin i.2.1.length, (s j + 1) ≤ i.2.2

/-- Decidable polynomial-time `NP` verifier for `UnitParallelTaskInst`. -/
def checkUnitParallelTask (i : UnitParallelTaskInst) (s : Fin i.2.1.length → ℕ) : Bool :=
  (List.finRange i.2.1.length).all (fun j0 =>
    decide ((∑ j ∈ Finset.univ.filter (fun j : Fin i.2.1.length => s j = s j0), i.2.1.get j) ≤ i.1)) &&
  decide (∑ j : Fin i.2.1.length, (s j + 1) ≤ i.2.2)

/-- Exact soundness and completeness of `checkUnitParallelTask`. -/
theorem checkUnitParallelTask_eq_true_iff (i : UnitParallelTaskInst)
    (s : Fin i.2.1.length → ℕ) :
    checkUnitParallelTask i s = true ↔
      (∀ t : ℕ, (∑ j ∈ Finset.univ.filter (fun j : Fin i.2.1.length => s j = t), i.2.1.get j) ≤ i.1) ∧
      ∑ j : Fin i.2.1.length, (s j + 1) ≤ i.2.2 := by
  unfold checkUnitParallelTask
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_implies]
  refine ⟨fun ⟨hcap, hsum⟩ => ⟨fun t => ?_, hsum⟩, fun ⟨hcap, hsum⟩ => ⟨fun j0 => hcap (s j0), hsum⟩⟩
  by_cases hex : ∃ j0 : Fin i.2.1.length, s j0 = t
  · obtain ⟨j0, rfl⟩ := hex; exact hcap j0
  · have hem : Finset.univ.filter (fun j : Fin i.2.1.length => s j = t) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h => hex ⟨j, h⟩
    rw [hem, Finset.sum_empty]; exact Nat.zero_le _

/-- **Drozdowski–Dell'Olmo '00 Direct `3-PARTITION → P | size_j, p_j = 1 | ∑ C_j` Reduction
(`reduce3PartToUnitParallelTask`, `doi:10.1016/s0305-0548(99)00048-9`):**
Sets processor count `M := B`, task sizes `inst.weights`, and bound `K := 3 * m * (m + 1) / 2`. -/
def reduce3PartToUnitParallelTask (inst : ThreePartInst) : UnitParallelTaskInst :=
  if inst.m = 0 then (1, [], 1) else (inst.B, inst.weights, 3 * inst.m * (inst.m + 1) / 2)

/-- Exact correctness of `reduce3PartToUnitParallelTask`. -/
theorem reduce3PartToUnitParallelTask_iff (inst : ThreePartInst)
    (hwf : ThreePartWellFormed inst) :
    UnitParallelTaskWellFormed (reduce3PartToUnitParallelTask inst) ∧
    (ThreePartYes inst ↔ UnitParallelTaskFeasible (reduce3PartToUnitParallelTask inst)) := by
  classical
  by_cases hm0 : inst.m = 0
  · simp only [reduce3PartToUnitParallelTask, hm0, ↓reduceIte]
    exact ⟨⟨Nat.zero_lt_one, by simp, Nat.zero_lt_one⟩,
      ⟨fun _ => ⟨fun j => Fin.elim0 j, fun _ => by simp, by simp⟩,
       fun _ => ⟨fun j => Fin.elim0 (⟨j.1, by omega⟩ : Fin 0), fun b => Fin.elim0 (⟨b.1, by omega⟩ : Fin 0)⟩⟩⟩
  have hm_pos : 0 < inst.m := Nat.pos_of_ne_zero hm0
  have hB_pos : 0 < inst.B := by
    have hlen_pos : 0 < inst.weights.length := by rw [inst.hlen]; omega
    have := (hwf.1 _ (List.getElem_mem hlen_pos)).2; omega
  simp only [reduce3PartToUnitParallelTask, hm0, ↓reduceIte]
  have hK_eq : ∑ t : Fin inst.m, 3 * (t.1 + 1) = 3 * inst.m * (inst.m + 1) / 2 := by
    rw [← Finset.mul_sum]
    have h2 := two_mul_sum_fin_succ inst.m
    rcases (⟨∑ r : Fin inst.m, (r.1 + 1), h2.symm⟩ : 2 ∣ inst.m * (inst.m + 1)) with ⟨q, hq⟩
    have : 3 * inst.m * (inst.m + 1) = 2 * (3 * q) := by linarith
    omega
  have hK_pos : 0 < 3 * inst.m * (inst.m + 1) / 2 := by
    have h1 : 3 ≤ ∑ t : Fin inst.m, 3 * (t.1 + 1) :=
      le_trans (by omega) (Finset.single_le_sum (f := fun t : Fin inst.m => 3 * (t.1 + 1))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, hm_pos⟩ : Fin inst.m)))
    omega
  refine ⟨⟨hB_pos, fun q hq => by have := hwf.1 q hq; omega, hK_pos⟩, ?_⟩
  let eLen : Fin (3 * inst.m) ≃ Fin inst.weights.length := finCongr inst.hlen.symm
  constructor
  · rintro ⟨assign, hbin⟩
    let s : Fin inst.weights.length → ℕ := fun j => (assign (eLen.symm j)).1
    refine ⟨s, fun t => ?_, ?_⟩
    · dsimp only
      by_cases ht : t < inst.m
      · let b : Fin inst.m := ⟨t, ht⟩
        have heq : ∑ j ∈ Finset.univ.filter (fun j : Fin inst.weights.length => s j = t), inst.weights.get j =
            ∑ i ∈ Finset.univ.filter (fun i : Fin (3 * inst.m) => assign i = b),
              inst.weights[i.1]'(inst.hlen.symm ▸ i.2) :=
          Finset.sum_nbij eLen.symm
            (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ _ _ h => eLen.symm.injective h)
            (fun i hi => ⟨eLen i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simp [s, (Finset.mem_filter.mp hi).2, b]⟩, Equiv.symm_apply_apply _ _⟩)
            (fun j _ => by simp [List.get_eq_getElem, eLen])
        rw [heq, hbin b]
      · have hem : Finset.univ.filter (fun j : Fin inst.weights.length => s j = t) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, s]
          have := (assign (eLen.symm j)).isLt; omega
        rw [hem, Finset.sum_empty]; exact Nat.zero_le _
    · dsimp only
      rw [← Equiv.sum_comp eLen, ← Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ) (t := Finset.univ) (g := assign) (fun _ _ => Finset.mem_univ _)]
      have hbin3 : ∀ b : Fin inst.m,
          ∑ i ∈ Finset.univ.filter (fun i : Fin (3 * inst.m) => assign i = b),
            (s (eLen i) + 1) = 3 * (b.1 + 1) := fun b => by
        rw [Finset.sum_congr rfl fun i hi => show s (eLen i) + 1 = b.1 + 1 by simp [s, (Finset.mem_filter.mp hi).2],
          Finset.sum_const, smul_eq_mul, threePart_subset_card_eq_three hB_pos hwf.1 _ (hbin b)]
      simp_rw [hbin3]; rw [hK_eq]
  · rintro ⟨s, hcap, hsumK⟩; dsimp only at hcap hsumK
    let nSlot (t : ℕ) : ℕ := (Finset.univ.filter fun j : Fin inst.weights.length => s j = t).card
    have hn_le3 : ∀ t : ℕ, nSlot t ≤ 3 := fun t => by
      by_contra hgt; have h4 : 4 ≤ nSlot t := not_le.mp hgt
      let S := Finset.univ.filter fun j : Fin inst.weights.length => s j = t
      have hS_ne : S.Nonempty := Finset.card_pos.mp (show 0 < S.card by dsimp [S, nSlot] at *; omega)
      have hstrict : ∑ _j ∈ S, inst.B < ∑ j ∈ S, 4 * inst.weights.get j :=
        Finset.sum_lt_sum_of_nonempty hS_ne fun j _ => (hwf.1 _ (List.get_mem _ _)).1
      rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hstrict
      have hcap_t : ∑ j ∈ S, inst.weights.get j ≤ inst.B := hcap t
      have hS4 : 4 * inst.B ≤ S.card * inst.B := Nat.mul_le_mul_right inst.B h4
      omega
    let early := Finset.univ.filter fun j : Fin inst.weights.length => s j < inst.m
    let late := Finset.univ.filter fun j : Fin inst.weights.length => inst.m ≤ s j
    have hd : Disjoint early late := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hu : early ∪ late = Finset.univ := by
      ext j; simp only [early, late, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    let slotMap : Fin inst.weights.length → Fin inst.m := fun j => if h : s j < inst.m then ⟨s j, h⟩ else ⟨0, hm_pos⟩
    have hfib_eq : ∀ t : Fin inst.m, early.filter (fun j => slotMap j = t) =
        Finset.univ.filter fun j : Fin inst.weights.length => s j = t.1 := fun t => by
      ext j; simp only [early, slotMap, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hlt, hEq⟩ => by simp only [hlt, ↓reduceDIte] at hEq; exact congrArg Fin.val hEq, fun hEq => ?_⟩
      exact ⟨by rw [hEq]; exact t.isLt, by simp [hEq]⟩
    have hearly_card : early.card = ∑ t : Fin inst.m, nSlot t.1 := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
        (t := Finset.univ) (g := slotMap) (fun _ _ => Finset.mem_univ _)]
      exact Finset.sum_congr rfl fun t _ => by rw [hfib_eq t, Finset.sum_const, smul_eq_mul, mul_one]
    have hcard_tot : early.card + late.card = 3 * inst.m := by
      rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin, inst.hlen]
    have hlate_card : late.card = ∑ t : Fin inst.m, (3 - nSlot t.1) := by
      have hsum3 : (∑ t : Fin inst.m, (3 - nSlot t.1)) + ∑ t : Fin inst.m, nSlot t.1 = 3 * inst.m := by
        rw [← Finset.sum_add_distrib]
        simp_rw [fun t : Fin inst.m => Nat.sub_add_cancel (hn_le3 t.1), Finset.sum_const, Finset.card_fin, smul_eq_mul]
        ring
      omega
    have hearly_sum : ∑ j ∈ early, (s j + 1) = ∑ t : Fin inst.m, nSlot t.1 * (t.1 + 1) := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := slotMap) (fun _ _ => Finset.mem_univ _)]
      exact Finset.sum_congr rfl fun t _ => by
        rw [hfib_eq t, Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2],
          Finset.sum_const, smul_eq_mul]
    have hlate_lb : late.card * (inst.m + 1) ≤ ∑ j ∈ late, (s j + 1) := by
      have hle := Finset.sum_le_sum fun j (hj : j ∈ late) =>
        show inst.m + 1 ≤ s j + 1 by have := (Finset.mem_filter.mp hj).2; omega
      rwa [Finset.sum_const, smul_eq_mul] at hle
    have hsurplus : (∑ t : Fin inst.m, nSlot t.1 * (t.1 + 1)) + late.card * (inst.m + 1) =
        (∑ t : Fin inst.m, 3 * (t.1 + 1)) + ∑ t : Fin inst.m, (3 - nSlot t.1) * (inst.m - t.1) := by
      rw [hlate_card, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      have h3 := Nat.sub_add_cancel (hn_le3 t.1); have hmt : (inst.m - t.1) + (t.1 + 1) = inst.m + 1 := by omega
      nlinarith
    have htot_split : ∑ j : Fin inst.weights.length, (s j + 1) = (∑ j ∈ early, (s j + 1)) + ∑ j ∈ late, (s j + 1) := by
      rw [← Finset.sum_union hd, hu]
    have hsurp0 : ∑ t : Fin inst.m, (3 - nSlot t.1) * (inst.m - t.1) = 0 := by
      rw [htot_split, hearly_sum] at hsumK; rw [hK_eq] at hsurplus; omega
    have hall3 : ∀ t : Fin inst.m, nSlot t.1 = 3 := fun t => by
      have h0 := (Finset.sum_eq_zero_iff.mp hsurp0) t (Finset.mem_univ t)
      have hsub0 := (mul_eq_zero.mp h0).resolve_right (show inst.m - t.1 ≠ 0 by omega)
      have := hn_le3 t.1; omega
    have hlate0 : late.card = 0 := by rw [hlate_card]; exact Finset.sum_eq_zero fun t _ => by rw [hall3 t]; simp
    have hall_lt : ∀ j : Fin inst.weights.length, s j < inst.m := fun j => by
      by_contra hge
      have hj_late : j ∈ late := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩
      have := Finset.card_pos.mpr ⟨j, hj_late⟩; omega
    let assign : Fin (3 * inst.m) → Fin inst.m := fun i => ⟨s (eLen i), hall_lt (eLen i)⟩
    have hbin_le : ∀ b : Fin inst.m,
        ∑ i ∈ Finset.univ.filter (fun i : Fin (3 * inst.m) => assign i = b),
          inst.weights[i.1]'(inst.hlen.symm ▸ i.2) ≤ inst.B := fun b => by
      have heq : ∑ i ∈ Finset.univ.filter (fun i : Fin (3 * inst.m) => assign i = b),
            inst.weights[i.1]'(inst.hlen.symm ▸ i.2) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin inst.weights.length => s j = b.1), inst.weights.get j :=
        Finset.sum_nbij eLen
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Fin.val (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ _ _ h => eLen.injective h)
          (fun j hj => ⟨eLen.symm j,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by simp [assign, (Finset.mem_filter.mp hj).2])⟩,
            Equiv.apply_symm_apply _ _⟩)
          (fun i _ => by simp [List.get_eq_getElem, eLen])
      rw [heq]; exact hcap b.1
    have hsum_all : ∑ b : Fin inst.m,
        ∑ i ∈ Finset.univ.filter (fun i : Fin (3 * inst.m) => assign i = b),
          inst.weights[i.1]'(inst.hlen.symm ▸ i.2) = inst.m * inst.B := by
      rw [Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ) (t := Finset.univ) (g := assign) (fun _ _ => Finset.mem_univ _)]
      have heqW : ∑ i : Fin (3 * inst.m), inst.weights[i.1]'(inst.hlen.symm ▸ i.2) =
          ∑ j : Fin inst.weights.length, inst.weights[j.1] := Finset.sum_equiv eLen (by simp) fun _ _ => rfl
      have hlist := list_sum_eq_fin_sum inst.weights; rw [hwf.2] at hlist; rw [heqW, ← hlist]
    refine ⟨assign, fun b => ?_⟩
    by_contra hne
    have hstrict := Finset.sum_lt_sum (fun b' _ => hbin_le b') ⟨b, Finset.mem_univ b, lt_of_le_of_ne (hbin_le b) hne⟩
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, hsum_all] at hstrict
    exact lt_irrefl _ hstrict

/-- **Drozdowski–Dell'Olmo '00 `3-SAT → P | size_j, p_j = 1 | ∑ C_j` Reduction
(`reduce3SATToUnitParallelTask`):**
Discharges `UnitParallelTaskCompletionTimeWanted.lean`. -/
def reduce3SATToUnitParallelTask (φ : Formula3SAT) : UnitParallelTaskInst :=
  reduce3PartToUnitParallelTask (reduce3SATTo3Part φ)

/-- **Drozdowski–Dell'Olmo '00 Strong `NP`-Completeness Theorem (`dd00_unit_parallel_task_np_complete_reduction`,
*Comput. Oper. Res.* 27(6):571–585, `doi:10.1016/s0305-0548(99)00048-9`):**
Discharges `UnitParallelTaskCompletionTimeWanted.lean`. -/
theorem dd00_unit_parallel_task_np_complete_reduction (φ : Formula3SAT) :
    UnitParallelTaskWellFormed (reduce3SATToUnitParallelTask φ) ∧
    (Satisfiable3SAT φ ↔ UnitParallelTaskFeasible (reduce3SATToUnitParallelTask φ)) := by
  have hgj := gj78_3sat_to_3partition_poly_val φ
  have hred := reduce3PartToUnitParallelTask_iff (reduce3SATTo3Part φ) hgj.2.1
  exact ⟨hred.1, hgj.1.trans hred.2⟩

end PNP.CompletionTimePolytopeAndPrecedenceCore
