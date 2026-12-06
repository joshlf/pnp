/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TropicalCentralPathCore
import PNP.ABGJLogBarrierAndAGVLowerBoundCore
import PNP.ADLNVSubspaceLLSAndTropicalMPGBound
import PNP.RW17SlacknessAndLaurentZetaCore
import PNP.BPTParityGameUpperBounds
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis
import PNP.RothvossMatchingPolytopeEFLBCore
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Cross-Domain Synthesis: Tropical Central Paths, Parity/Mean-Payoff Games, Interior Slackness, & Barriers

This atlas bridges the tropical interior-point, self-concordant Dikin, straight-line complexity,
and tropical game framework (`PNP.TropicalCentralPathCore`, `PNP.ABGJLogBarrierAndAGVLowerBoundCore`,
`PNP.ADLNVSubspaceLLSAndTropicalMPGBound`) with five live modules across the repository:

1. **Section 1 — `PLS / GI_1 / PG / MPG / Tropical Feasibility` Hierarchy (`pls_pg_mpg_tropical_hierarchy`):**
   - Constructs the exact priority-weight reduction `parityToMPG G` assigning vertex-outgoing
     weights `(-1)^{prio u} * (V + 1)^{prio u}`.
   - Proves `parityToMPG_simple_cycle_iff` and `parityToMPG_global_win_iff`: a positional Even
     strategy is globally winning on a finite parity game iff every cycle in the induced Mean-Payoff
     Game has nonnegative total weight iff the tropical feasibility system `TropFeasPotential` admits
     a polynomial-bit integer potential.
   - Bridges this equivalence with `PNP.ParityGameUPCoUPAndWitnessing` (`parityGame_positional_determinacy`,
     `parityGame_up_inter_coup_canonical_witness`) and `PNP.BPTParityGameUpperBounds`
     (`hubPG_dagRes_poly_ub`, `hubPG_frege_poly_ub`, `pgWitness_total`, `gi1_reduces_to_pg`).
2. **Section 2 — `RW17` Interior Slackness vs. `ABGJ/AGV` Conditioning (`rw17_slackness_vs_abgj_conditioning_bridge`):**
   - Connects `PNP.RW17SlacknessAndLaurentZetaCore` (positive interior slack `δ` collapsing
     degree-2 SoS bit complexity vs. O'Donnell boundary `2^{n-1}` blowup, strict PSD dyadic
     quantization, and Lasserre-1 vs. SA-1 on `K_4`) with the opposite conditioning regime of
     `realCEX(r, t)` (`t ≥ 2^{2^{r-1}}`, exponential bit-length `L ≥ 2^{r-1} + 1`, exponential
     subdeterminant `(-t)^{r-1}`, and small-`t` Maslov washout).
3. **Section 3 — `Rothvoss` Extended Formulation (`xc`) vs. `ABGJ/ADLNV` `SLC` (`rothvoss_xc_vs_abgj_slc_dichotomy`):**
   - Contrasts `PNP.RothvossMatchingPolytopeEFLBCore` (perfect matching polytope `PM(K_{2n})`:
     `CG`-rank `1` yet `xc = 2^Ω(n)` with `OpenMatchingPSDEFPoly` open) against `realCEX(r, t)`
     (linear `3r + 1` facet count `xc ≤ 3r + 1`, yet `2^{r-1} ≤ SLC ≤ M * 2^{2r}`).
4. **Section 4 — Grand Barrier Synthesis & Explicit Scope Invariants (`grand_tropical_ipm_and_barrier_atlas`):**
   - Unites all four choice-free `decide` witnesses, `PNP.NaturalProofsBarrier`
     (`razborov_rudich_natural_proofs_barrier`, `firstHardTable_useful_yet_anti_large`), and
     `PNP.GrandBarrierSynthesis` (`unconditional_constructive_separations_choice_free`,
     `unconditional_proved_separations_and_conservativity_panorama`,
     `four_barrier_and_escape_route_synthesis`), while enforcing strict `P`-compatibility boundaries:
     `ABGJ`/`AGV`/`ADLNV` refute strongly-polynomial condition-free IPMs without claiming `P ≠ NP`,
     `EF`/`DAGRes` lower bounds, or `VP ≠ VNP`.

## Prior Art Attribution

- Prior formalization work credited: https://github.com/cslib-community/cslib-frontier
  (`Foundations/Algebra/Tropical.lean`, `Computability/Circuit/Tropical.lean`,
  `Algorithms/Lean/Simplex/KleeMinty.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.TropicalInteriorPointAndSlacknessAtlas

open PNP.TropicalCentralPathCore
open PNP.ABGJLogBarrierAndAGVLowerBoundCore
open PNP.ADLNVSubspaceLLSAndTropicalMPGBound
open PNP.ParityGameUPCoUPAndWitnessing
open PNP.BPTParityGameUpperBounds
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: `ParityGame` ↔ `MeanPayoffGame` Reduction & `PLS / PG / MPG` Hierarchy -/

/-- Priority-dominance outgoing vertex weight `(-1)^{p} * (V + 1)^{p}` for `ParityGame → MPG`. -/
def pWeight {V P : Nat} (G : ParityGame V P) (u : Fin V) : Int :=
  ((-1 : Int) ^ (G.prio u).val) * ((V + 1 : Nat) : Int) ^ (G.prio u).val

/-- Exact reduction mapping any finite `ParityGame V P` to a `MeanPayoffGame V` with identical
player ownership (`false = Even/Max`, `true = Odd/Min`) and priority-dominant edge weights. -/
def parityToMPG {V P : Nat} (G : ParityGame V P) : MeanPayoffGame V where
  owner := G.owner
  adj := G.adj
  weight u _ := pWeight G u
  has_succ := G.has_succ

/-- `IsWalk` in `ParityGameUPCoUPAndWitnessing` coincides identically with `MPWalk` in
`ADLNVSubspaceLLSAndTropicalMPGBound`. -/
theorem isWalk_iff_mpWalk {V : Nat} {E : Fin V → Fin V → Bool} :
    ∀ (l : List (Fin V)) (a b : Fin V), IsWalk E l a b ↔ MPWalk E l a b
  | [], _, _ => Iff.rfl
  | _ :: xs, _, _ => and_congr_right fun _ => isWalk_iff_mpWalk xs _ _

/-- `evenSubgraphEdge G σ` is definitionally identical to `maxSubgraphEdge (parityToMPG G) σ`. -/
theorem evenSubgraphEdge_eq_maxSubgraphEdge {V P : Nat} (G : ParityGame V P) (σ : Fin V → Fin V) :
    evenSubgraphEdge G σ = maxSubgraphEdge (parityToMPG G) σ := rfl

private theorem walkWeightRel_parityToMPG_eq {V P : Nat} (G : ParityGame V P)
    {E : Fin V → Fin V → Bool} :
    ∀ {l : List (Fin V)} {a b : Fin V}, MPWalk E l a b →
      walkWeightRel (parityToMPG G).weight a l + pWeight G b =
        pWeight G a + (l.map (pWeight G)).sum
  | [], a, b, h => by cases h; simp [walkWeightRel]
  | x :: xs, a, b, ⟨_, hr⟩ => by
      have ih := walkWeightRel_parityToMPG_eq G hr
      change pWeight G a + walkWeightRel (parityToMPG G).weight x xs + pWeight G b =
        pWeight G a + (pWeight G x + (xs.map (pWeight G)).sum)
      linarith

/-- On any closed walk `w → ... → w`, the `parityToMPG` edge sum equals the sum of vertex
priority weights `pWeight` over the visited vertices `cyc`. -/
theorem walkWeightRel_parityToMPG_cycle {V P : Nat} (G : ParityGame V P)
    {E : Fin V → Fin V → Bool} {w : Fin V} {cyc : List (Fin V)} (hwalk : MPWalk E cyc w w) :
    walkWeightRel (parityToMPG G).weight w cyc = (cyc.map (pWeight G)).sum := by
  have h := walkWeightRel_parityToMPG_eq G hwalk
  linarith

private theorem maxPrioList_attained {V P : Nat} (G : ParityGame V P) :
    ∀ {l : List (Fin V)}, l ≠ [] → ∃ z ∈ l, (G.prio z).val = maxPrioList G l
  | [], h => False.elim (h rfl)
  | [v], _ => ⟨v, List.mem_cons_self, by simp [maxPrioList]⟩
  | v :: u :: us, _ => by
      obtain ⟨z, hzMem, hzEq⟩ := maxPrioList_attained G (List.cons_ne_nil u us)
      change ∃ z ∈ v :: u :: us, (G.prio z).val = max (G.prio v).val (maxPrioList G (u :: us))
      by_cases hle : (G.prio v).val ≤ maxPrioList G (u :: us)
      · exact ⟨z, List.mem_cons_of_mem _ hzMem, by omega⟩
      · exact ⟨v, List.mem_cons_self, by omega⟩

private theorem mem_le_maxPrioList {V P : Nat} (G : ParityGame V P) :
    ∀ {l : List (Fin V)} {u : Fin V}, u ∈ l → (G.prio u).val ≤ maxPrioList G l
  | [], _, hu => nomatch hu
  | _ :: vs, u, hu => by
      rcases List.mem_cons.mp hu with rfl | hmem
      · simp [maxPrioList]
      · simp only [maxPrioList]
        exact le_trans (mem_le_maxPrioList G hmem) (le_max_right _ _)

private theorem maxPrioList_append {V P : Nat} (G : ParityGame V P) :
    ∀ (l₁ l₂ : List (Fin V)),
      maxPrioList G (l₁ ++ l₂) = max (maxPrioList G l₁) (maxPrioList G l₂)
  | [], l₂ => by simp [maxPrioList]
  | x :: xs, l₂ => by
      simp only [List.cons_append, maxPrioList]
      rw [maxPrioList_append G xs l₂, max_assoc]

private theorem signed_pWeight_pos_dom {V P : Nat} (G : ParityGame V P)
    {cyc : List (Fin V)} (hne : cyc ≠ []) (hlen : cyc.length ≤ V) :
    2 ≤ (-1 : Int) ^ (maxPrioList G cyc) * (cyc.map (pWeight G)).sum ∨
    (maxPrioList G cyc = 0 ∧ 1 ≤ (cyc.map (pWeight G)).sum) := by
  let m := maxPrioList G cyc
  have hVpos : 1 ≤ V := by
    cases cyc with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => simp at hlen; omega
  by_cases hm0 : m = 0
  · right
    refine ⟨hm0, ?_⟩
    have hall : ∀ u ∈ cyc, pWeight G u = 1 := by
      intro u hu
      have hle := mem_le_maxPrioList G hu
      have h0 : (G.prio u).val = 0 := by dsimp [m] at hm0; omega
      simp [pWeight, h0]
    have hsum : (cyc.map (pWeight G)).sum = (cyc.length : Int) := by
      clear hm0 hlen
      induction cyc with
      | nil => exact False.elim (hne rfl)
      | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have ha1 : pWeight G a = 1 := hall a List.mem_cons_self
          cases as with
          | nil => simp [ha1]
          | cons b bs =>
              have hih := ih (List.cons_ne_nil b bs) (fun u hu => hall u (List.mem_cons_of_mem _ hu))
              rw [ha1, hih]
              push_cast
              ring
    rw [hsum]
    have hpos : 1 ≤ cyc.length := List.length_pos_of_ne_nil hne
    exact_mod_cast hpos
  · left
    have hm1 : 1 ≤ m := by omega
    obtain ⟨z, hzMem, hzEq⟩ := maxPrioList_attained G hne
    obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hzMem
    let q : Int := ((V + 1 : Nat) : Int)
    have hq2 : 2 ≤ q := by dsimp [q]; omega
    have hpow_nn : ∀ k : Nat, 0 ≤ q ^ k := fun k => pow_nonneg (by linarith) k
    have hzEq' : (G.prio z).val = m := hzEq
    have hz_term : (-1 : Int) ^ m * pWeight G z = q ^ m := by
      unfold pWeight
      change (-1 : Int) ^ m * (((-1 : Int) ^ (G.prio z).val) * q ^ (G.prio z).val) = q ^ m
      rw [hzEq', ← mul_assoc, ← mul_pow]
      norm_num
    have hrest_lb : ∀ u ∈ l₁ ++ l₂, -(q ^ (m - 1)) ≤ (-1 : Int) ^ m * pWeight G u := by
      intro u hu
      have hu_cyc : u ∈ cyc := by rw [hsplit]; simp only [List.mem_append] at hu ⊢; tauto
      have hle_m : (G.prio u).val ≤ m := mem_le_maxPrioList G hu_cyc
      by_cases heq : (G.prio u).val = m
      · have hpos : (-1 : Int) ^ m * pWeight G u = q ^ m := by
          unfold pWeight
          change (-1 : Int) ^ m * (((-1 : Int) ^ (G.prio u).val) * q ^ (G.prio u).val) = q ^ m
          rw [heq, ← mul_assoc, ← mul_pow]
          norm_num
        have h1 : 0 ≤ q ^ m := hpow_nn m
        have h2 : 0 ≤ q ^ (m - 1) := hpow_nn (m - 1)
        linarith
      · have hlt : (G.prio u).val ≤ m - 1 := by omega
        have habs : |(-1 : Int) ^ m * pWeight G u| = q ^ (G.prio u).val := by
          unfold pWeight
          change |(-1 : Int) ^ m * (((-1 : Int) ^ (G.prio u).val) * q ^ (G.prio u).val)| =
            q ^ (G.prio u).val
          simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (hpow_nn _)]
        have hmono : q ^ (G.prio u).val ≤ q ^ (m - 1) :=
          pow_le_pow_right₀ (by linarith) hlt
        have := neg_abs_le ((-1 : Int) ^ m * pWeight G u)
        linarith
    have hsum_split : (cyc.map (pWeight G)).sum = pWeight G z + ((l₁ ++ l₂).map (pWeight G)).sum := by
      rw [hsplit]
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      ring
    have hsum_rest : -(((l₁ ++ l₂).length : Int) * q ^ (m - 1)) ≤
        (-1 : Int) ^ m * ((l₁ ++ l₂).map (pWeight G)).sum := by
      have hgen : ∀ (xs : List (Fin V)),
          (∀ u ∈ xs, -(q ^ (m - 1)) ≤ (-1 : Int) ^ m * pWeight G u) →
          -((xs.length : Int) * q ^ (m - 1)) ≤ (-1 : Int) ^ m * (xs.map (pWeight G)).sum := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons a as iha =>
            simp only [List.length_cons, List.map_cons, List.sum_cons, mul_add]
            have ha := hxs a List.mem_cons_self
            have has := iha (fun u hu => hxs u (List.mem_cons_of_mem _ hu))
            push_cast
            linarith
      exact hgen (l₁ ++ l₂) hrest_lb
    have hlen_rest : (l₁ ++ l₂).length ≤ V - 1 := by
      have hlen_eq : cyc.length = l₁.length + 1 + l₂.length := by rw [hsplit]; simp; omega
      simp only [List.length_append]
      omega
    have hlen_cast : ((l₁ ++ l₂).length : Int) ≤ (V : Int) - 1 := by
      have : ((l₁ ++ l₂).length : Int) ≤ ((V - 1 : Nat) : Int) := by exact_mod_cast hlen_rest
      have : ((V - 1 : Nat) : Int) = (V : Int) - 1 := by omega
      linarith
    have hpow_succ : q ^ m = q * q ^ (m - 1) := by
      calc q ^ m = q ^ ((m - 1) + 1) := by rw [Nat.sub_add_cancel hm1]
        _ = q * q ^ (m - 1) := by rw [pow_succ', mul_comm]
    have hpow_ge1 : 1 ≤ q ^ (m - 1) := one_le_pow₀ (by linarith)
    have hmul_rest : ((l₁ ++ l₂).length : Int) * q ^ (m - 1) ≤ ((V : Int) - 1) * q ^ (m - 1) :=
      mul_le_mul_of_nonneg_right hlen_cast (hpow_nn (m - 1))
    rw [hsum_split, mul_add, hz_term, hpow_succ]
    dsimp [q] at *
    nlinarith

/-- **Exact Simple-Cycle Parity ↔ Mean-Payoff Equivalence (`parityToMPG_simple_cycle_iff`):**
For every nonempty simple closed walk `cyc` (`cyc.length ≤ V`) in `evenSubgraphEdge G σ`,
Even wins the cycle (`maxPrioList G cyc % 2 = 0`) if and only if its weight in `parityToMPG G`
is nonnegative (`0 ≤ walkWeightRel (parityToMPG G).weight w cyc`). -/
theorem parityToMPG_simple_cycle_iff {V P : Nat} (G : ParityGame V P) (σ : EvenPosStrat V)
    {w : Fin V} {cyc : List (Fin V)} (hne : cyc ≠ []) (hlen : cyc.length ≤ V)
    (hwalk : IsWalk (evenSubgraphEdge G σ) cyc w w) :
    maxPrioList G cyc % 2 = 0 ↔ 0 ≤ walkWeightRel (parityToMPG G).weight w cyc := by
  have hmp : MPWalk (maxSubgraphEdge (parityToMPG G) σ) cyc w w := by
    rw [← evenSubgraphEdge_eq_maxSubgraphEdge, ← isWalk_iff_mpWalk]
    exact hwalk
  rw [walkWeightRel_parityToMPG_cycle G hmp]
  rcases signed_pWeight_pos_dom G hne hlen with h2 | ⟨hm0, hsum⟩
  · rcases Nat.mod_two_eq_zero_or_one (maxPrioList G cyc) with hev | hodd
    · have hsign : (-1 : Int) ^ (maxPrioList G cyc) = 1 := by
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hev
        rw [hk, pow_mul]
        norm_num
      rw [hsign, one_mul] at h2
      constructor <;> intro _ <;> [linarith; exact hev]
    · have hsign : (-1 : Int) ^ (maxPrioList G cyc) = -1 := by
        have hk : maxPrioList G cyc = 2 * (maxPrioList G cyc / 2) + 1 := by omega
        rw [hk, pow_add, pow_mul]
        norm_num
      rw [hsign] at h2
      have hneg : (cyc.map (pWeight G)).sum ≤ -2 := by linarith
      constructor
      · intro hev; omega
      · intro hge; linarith
  · constructor
    · intro _; linarith
    · intro _; omega

/-- Global positional winning strategy for Even on `G` (winning from every start vertex). -/
def GlobalEvenWinning {V P : Nat} (G : ParityGame V P) (σ : EvenPosStrat V) : Prop :=
  ValidEvenStrat G σ ∧ ∀ v₀ : Fin V, IsEvenWinningStratFrom G σ v₀

private theorem list_not_nodup_of_card_lt_pg {V : Nat} (l : List (Fin V)) (hlt : V < l.length) :
    ¬ l.Nodup := by
  intro hnd
  have h1 : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnd
  have h2 : l.toFinset.card ≤ Fintype.card (Fin V) := Finset.card_le_univ _
  rw [Fintype.card_fin] at h2
  omega

private theorem list_not_nodup_split_pg {α : Type*} [DecidableEq α] :
    ∀ l : List α, ¬ l.Nodup →
      ∃ (x : α) (l₁ l₂ l₃ : List α), l = l₁ ++ x :: l₂ ++ x :: l₃
  | [], h => False.elim (h List.nodup_nil)
  | a :: as, h => by
      rw [List.nodup_cons] at h
      by_cases ha : a ∈ as
      · obtain ⟨l₂, l₃, hsplit⟩ := List.append_of_mem ha
        exact ⟨a, [], l₂, l₃, by simp [hsplit]⟩
      · have hnot : ¬ as.Nodup := fun hnd => h ⟨ha, hnd⟩
        obtain ⟨x, l₁, l₂, l₃, heq⟩ := list_not_nodup_split_pg as hnot
        exact ⟨x, a :: l₁, l₂, l₃, by simp [heq]⟩

private theorem pg_walk_split {V : Nat} {E : Fin V → Fin V → Bool} :
    ∀ {l₁ l₂ : List (Fin V)} {a c : Fin V},
      IsWalk E (l₁ ++ l₂) a c → ∃ b : Fin V, IsWalk E l₁ a b ∧ IsWalk E l₂ b c
  | [], _, a, _, h => ⟨a, rfl, h⟩
  | _ :: _, _, _, _, ⟨he, hr⟩ => by
      obtain ⟨b, h1, h2⟩ := pg_walk_split hr
      exact ⟨b, ⟨he, h1⟩, h2⟩

private theorem pg_walk_snoc_end {V : Nat} {E : Fin V → Fin V → Bool} :
    ∀ {ys : List (Fin V)} {w a b : Fin V},
      IsWalk E (ys ++ [w]) a b → w = b
  | [], _, _, _, ⟨_, h⟩ => h
  | _ :: _, _, _, _, ⟨_, hr⟩ => pg_walk_snoc_end hr

private theorem evenMaxPrio_of_simple {V P : Nat} (G : ParityGame V P) (σ : EvenPosStrat V)
    (hsimp : ∀ (w : Fin V) (cyc : List (Fin V)),
      cyc ≠ [] → cyc.length ≤ V → IsWalk (evenSubgraphEdge G σ) cyc w w →
      maxPrioList G cyc % 2 = 0) :
    ∀ (w : Fin V) (cyc : List (Fin V)),
      cyc ≠ [] → IsWalk (evenSubgraphEdge G σ) cyc w w → maxPrioList G cyc % 2 = 0 := by
  intro w cyc hne hwalk
  suffices h : ∀ (n : Nat) (w : Fin V) (cyc : List (Fin V)),
      cyc.length = n → cyc ≠ [] → IsWalk (evenSubgraphEdge G σ) cyc w w →
      maxPrioList G cyc % 2 = 0 from
    h cyc.length w cyc rfl hne hwalk
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
      intro w0 cyc0 hlen0 hne0 hwalk0
      by_cases hle : cyc0.length ≤ V
      · exact hsimp w0 cyc0 hne0 hle hwalk0
      · have hgt : V < cyc0.length := by omega
        have hnot_nd : ¬ cyc0.Nodup := list_not_nodup_of_card_lt_pg cyc0 hgt
        obtain ⟨x, l₁, l₂, l₃, heq⟩ := list_not_nodup_split_pg cyc0 hnot_nd
        have hsplit_eq : cyc0 = (l₁ ++ [x]) ++ (l₂ ++ [x]) ++ l₃ := by rw [heq]; simp
        have hwalk' := hwalk0
        rw [hsplit_eq] at hwalk'
        obtain ⟨b1, h12, h3⟩ := pg_walk_split hwalk'
        obtain ⟨b0, h1, h2⟩ := pg_walk_split h12
        have hx0 : x = b0 := pg_walk_snoc_end h1
        subst hx0
        have hx1 : x = b1 := pg_walk_snoc_end h2
        subst hx1
        have hlen1 : ((l₁ ++ [x]) ++ l₃).length < n := by
          have : cyc0.length = (l₁ ++ [x]).length + (l₂ ++ [x]).length + l₃.length := by
            rw [hsplit_eq, List.length_append, List.length_append]
          simp at this ⊢; omega
        have hlen2 : (l₂ ++ [x]).length < n := by
          have : cyc0.length = (l₁ ++ [x]).length + (l₂ ++ [x]).length + l₃.length := by
            rw [hsplit_eq, List.length_append, List.length_append]
          simp at this ⊢; omega
        have hev1 := ih _ hlen1 w0 _ rfl (by simp) (IsWalk.append h1 h3)
        have hev2 := ih _ hlen2 x _ rfl (by simp) h2
        have hmax_eq : maxPrioList G cyc0 =
            max (maxPrioList G ((l₁ ++ [x]) ++ l₃)) (maxPrioList G (l₂ ++ [x])) := by
          rw [hsplit_eq]
          simp only [maxPrioList_append]
          apply le_antisymm <;> simp only [max_le_iff, le_max_iff] <;> omega
        rw [hmax_eq]
        rcases le_total (maxPrioList G ((l₁ ++ [x]) ++ l₃)) (maxPrioList G (l₂ ++ [x])) with h | h
        · rwa [max_eq_right h]
        · rwa [max_eq_left h]

/-- **Global Parity-Game ↔ Mean-Payoff Game Equivalence (`parityToMPG_global_win_iff`):**
A positional Even strategy `σ` globally wins `G` from every starting vertex if and only if `σ` is
a valid non-negative-cycle strategy for Player Max on `parityToMPG G`. -/
theorem parityToMPG_global_win_iff {V P : Nat} (G : ParityGame V P) (σ : EvenPosStrat V) :
    GlobalEvenWinning G σ ↔ ValidMaxStrat (parityToMPG G) σ ∧ NoNegCycleMax (parityToMPG G) σ := by
  constructor
  · rintro ⟨hval, hwin⟩
    refine ⟨hval, ?_⟩
    apply noNegCycleRel_of_simple
    intro w cyc hne hlen hwalk
    have his : IsWalk (evenSubgraphEdge G σ) cyc w w := by
      rw [isWalk_iff_mpWalk, evenSubgraphEdge_eq_maxSubgraphEdge]
      exact hwalk
    exact (parityToMPG_simple_cycle_iff G σ hne hlen his).mp ((hwin w).2 [] cyc w rfl hne his)
  · rintro ⟨hval, hnn⟩
    refine ⟨hval, fun v₀ => ⟨hval, fun stem cyc w _ hne his => ?_⟩⟩
    apply evenMaxPrio_of_simple G σ ?_ w cyc hne his
    intro w0 cyc0 hne0 hlen0 his0
    apply (parityToMPG_simple_cycle_iff G σ hne0 hlen0 his0).mpr
    have hmp : MPWalk (maxSubgraphEdge (parityToMPG G) σ) cyc0 w0 w0 := by
      rw [← evenSubgraphEdge_eq_maxSubgraphEdge, ← isWalk_iff_mpWalk]
      exact his0
    exact hnn w0 cyc0 hne0 hmp

/-- **`PLS / GI_1 / PG / MPG / Tropical Feasibility` Hierarchy (`pls_pg_mpg_tropical_hierarchy`):**
Unifies four complexity-theoretic layers:
1. Global positional Even winning on a parity game `G` holds iff `parityToMPG G` admits a
   polynomial-bit tropical feasibility potential (`O(V log(V W))`, `MPG ∈ NP ∩ coNP`).
2. `ParityGameUPCoUPAndWitnessing`: positional determinacy and canonical `UP ∩ coUP` progress-measure
   witnesses for every `ParityGame`.
3. `BPTParityGameUpperBounds`: explicit polynomial `DAG-Res` (`hubPG_dagRes_poly_ub`) and `Frege`
   (`hubPG_frege_poly_ub`) upper bounds, totality of `PGWitness` (`pgWitness_total`), and the
   exact `GI_1` (`PLS`) reduction into 2-priority parity games (`gi1_reduces_to_pg`). -/
theorem pls_pg_mpg_tropical_hierarchy :
    (∀ {V P : Nat} (G : ParityGame V P),
      (∃ σ : EvenPosStrat V, GlobalEvenWinning G σ) ↔
        (∃ u : Fin V → Int, TropFeasPotential (parityToMPG G) u ∧
          ∀ v, binBitLen (u v).natAbs ≤ binBitLen (V * (maxAbsWeight (parityToMPG G)).natAbs))) ∧
    (∀ {V P : Nat} (G : ParityGame V P) (v₀ : Fin V),
      ((EvenWinsFrom G v₀ ∨ OddWinsFrom G v₀) ∧ ¬ (EvenWinsFrom G v₀ ∧ OddWinsFrom G v₀)) ∧
      ((EvenWinsFrom G v₀ ↔ leastEvenProgressMeasure G v₀ ≠ none) ∧
       (OddWinsFrom G v₀ ↔ leastEvenProgressMeasure G.dual v₀ ≠ none) ∧
       (leastEvenProgressMeasure G v₀ ≠ none ↔ leastEvenProgressMeasure G.dual v₀ = none))) ∧
    ((∀ n : Nat,
      (∃ π : PNP.DAGResolutionWidthSize.DAGResProof
          (PNP.ParityGamePropositionalCore.pgDisjointCNF (hubGame n) (hubV n)),
        π.size ≤ ((n + 1) + (n + 1) * ((n + 1) * (n + 1)) + (n + 1)) * (2 * n + 9) +
          (3 * (n + 1) ^ 3 + 3 * (n + 1))) ∧
      (∃ π : PNP.BussFregePHP.FregeRefutation
          (PNP.ParityGamePropositionalCore.pgDisjointCNF (hubGame n) (hubV n)),
        π.symbolSize ≤ 132 * (hubDagBound n + PNP.BussFregePHP.cnfSize
          (PNP.ParityGamePropositionalCore.pgDisjointCNF (hubGame n) (hubV n)) +
          PNP.ParityGamePropositionalCore.pgNumVars (n + 2) 1 + 2) ^ 3)) ∧
     (∀ {V P : Nat} (G : ParityGame V P) (v₀ : Fin V) (σ τ : Fin V → Fin V),
      Nonempty (PGWitness G v₀ σ τ)) ∧
     (∀ (I : PNP.GameInductionAndKTurnSearchCore.GIKInstance 1)
        (W : PGWitness (gi1Game I) (gi1Root I) (gi1Succ I) (gi1Succ I)),
      ∃ v ∈ W.cycle,
        ∃ s : PNP.GameInductionAndKTurnSearchCore.GIKSolution I,
          giSolMoves s = fun _ => gi1Mv I v)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V P G
    constructor
    · rintro ⟨σ, hglob⟩
      have hmpg : ∃ σ', ValidMaxStrat (parityToMPG G) σ' ∧ NoNegCycleMax (parityToMPG G) σ' :=
        ⟨σ, (parityToMPG_global_win_iff G σ).mp hglob⟩
      by_cases hV : V = 0
      · subst hV
        exact ⟨fun v => v.elim0, fun v => v.elim0, fun v => v.elim0⟩
      · exact (mpg_duality_np_inter_conp (Nat.pos_of_ne_zero hV) (parityToMPG G)).1 hmpg
    · rintro ⟨u, hu, _⟩
      obtain ⟨σ, hval, hnn⟩ := tropFeasPotential_to_maxStrat (parityToMPG G) hu
      exact ⟨σ, (parityToMPG_global_win_iff G σ).mpr ⟨hval, hnn⟩⟩
  · intro V P G v₀
    exact ⟨parityGame_positional_determinacy G v₀,
      parityGame_up_inter_coup_canonical_witness G v₀⟩
  · refine ⟨fun n => ⟨hubPG_dagRes_poly_ub n, hubPG_frege_poly_ub n⟩,
      fun G v₀ σ τ => pgWitness_total G v₀ σ τ,
      fun I W => gi1_reduces_to_pg I W⟩

/-! ## Section 2: `RW17` Interior Slackness vs. `ABGJ/AGV` Conditioning Blowup -/

/-- **`RW17` Interior Slackness vs. `ABGJ/AGV` Conditioning Bridge
(`rw17_slackness_vs_abgj_conditioning_bridge`):**
Demonstrates the dual role of interior slackness and coefficient scale across optimization:
1. **`RW17` positive interior slackness collapses SoS/SDP bit length:**
   While O'Donnell's boundary (`δ = 0`) forces `2^{n-1}` bit complexity on degree-2 SoS
   refutations, any interior slack `δ = 2^{-2k}` restores polynomial bit complexity `≤ 2k + 20`,
   strict PSD interiority `η > 0` admits `η/2`-stable polynomial dyadic quantization, and `K_4`
   strictly separates `Lasserre_1 ≤ 1` from `SA_1 = 4/3`.
2. **`ABGJ/AGV` condition blowup forces exponential iterations despite `LP ∈ P`:**
   Avoiding small-`t` Maslov washout (`log_10(2) > 1/4` at `t = 10` vs. `t ≥ 10^6`) forces
   `t ≥ 2^{2^{r-1}}`, creating exponential bit-length `binBitLen t ≥ 2^{r-1} + 1` and
   exponential subdeterminant `det(realCEXSubmat r t) = (-t)^{r-1}`, consistent with `O(√n L)`
   bit-model IPMs. -/
theorem rw17_slackness_vs_abgj_conditioning_bridge :
    (∀ {n : Nat} (_hn : 1 ≤ n) (k : Nat),
      ((∃ P : PNP.ODonnellSoSBitComplexity.RealSoSRefutation n,
          P.certConst = -1 ∧ P.degree ≤ 2) ∧
        (∀ (P : PNP.ODonnellSoSBitComplexity.RealSoSRefutation n)
            (enc : List (List (PNP.ODonnellSoSBitComplexity.BinaryRatTerm n))),
          P.certConst ≤ -(1 / 2 : Rat) →
          enc.map PNP.ODonnellSoSBitComplexity.decodeBinaryRatTerms = P.sqTarget ++ P.sqBoth →
          2 ^ (n - 1) ≤ 2 * PNP.ODonnellSoSBitComplexity.binaryPolyListBitLen enc + 1)) ∧
      (let delta : Rat := 1 / ((2 ^ (2 * k) : Nat) : Rat)
       ∃ P : PNP.RW17SlacknessAndLaurentZetaCore.PerturbedOdonnellSoSRefutation n delta,
         P.certConst = -1 ∧ P.degree ≤ 2 ∧
         ∃ enc : List (List (PNP.ODonnellSoSBitComplexity.BinaryRatTerm n)),
           enc.map PNP.ODonnellSoSBitComplexity.decodeBinaryRatTerms = P.sqTarget ++ P.sqBoth ∧
           PNP.ODonnellSoSBitComplexity.binaryPolyListBitLen enc ≤ 2 * k + 20)) ∧
    (∀ {m : Nat} (_hm : 0 < m) {G : PNP.RW17SlacknessAndLaurentZetaCore.QMat m} {eta : Rat},
      PNP.RW17SlacknessAndLaurentZetaCore.IsStrictInteriorPSD G eta →
      ∀ (B s : Nat), (∀ i j, |G i j| ≤ (B : Rat)) →
      2 * (m : Rat) ≤ eta * ((2 ^ s : Nat) : Rat) →
      PNP.RW17SlacknessAndLaurentZetaCore.IsStrictInteriorPSD
        (PNP.RW17SlacknessAndLaurentZetaCore.dyadicQuantizeMat s G) (eta / 2)) ∧
    (∀ y : PNP.RW17SlacknessAndLaurentZetaCore.K4Moment,
      PNP.RW17SlacknessAndLaurentZetaCore.IsLasserre1FeasibleK4 y →
      Finset.univ.sum y.y1 ≤ 1) ∧
    (∀ r t C : Nat, 1 ≤ r → 1 ≤ C → 2 ^ (2 ^ (r - 1)) ≤ t →
      2 ^ (r - 1) + 1 ≤ binBitLen t ∧
      (r - 1) * 2 ^ (r - 1) + 1 ≤ binBitLen (t ^ (r - 1)) ∧
      2 ^ (r - 1) ≤ C * (2 * r) * binBitLen t) ∧
    (∀ r : Nat, ∀ t : ℝ, (realCEXSubmat r t).det = (-t) ^ (r - 1)) := by
  refine ⟨fun hn k => PNP.RW17SlacknessAndLaurentZetaCore.rw17_vs_odonnell_bit_complexity_sharpness hn k,
    ?_, fun y hy => PNP.RW17SlacknessAndLaurentZetaCore.laurent_k4_lasserre1_le_one hy,
    ?_, fun r t => tardos86_subdeterminant_log_blowup r t⟩
  · intro m hm G eta hG B s hB hs
    exact (PNP.RW17SlacknessAndLaurentZetaCore.rw17_dyadic_quantize_preserves_psd_and_poly_bits
      hm hG B s hB hs).1
  · intro r t C hr hC ht
    have hbit := realCEX_bit_length_exp_lower_bound (2 ^ (r - 1)) t ht
    have hsub := tardos86_subdeterminant_bit_length ht
    have hipm := abgj_consistent_with_poly_bit_ipm hr hC (Nat.le_of_succ_le hbit)
    exact ⟨hbit, hsub, hipm⟩

/-! ## Section 3: `Rothvoss` Extended Formulation `xc` vs. `ABGJ/ADLNV` `SLC` Dichotomy -/

/-- **Geometric Independence of Extended Formulation Size `xc` and Straight-Line Complexity `SLC`
(`rothvoss_xc_vs_abgj_slc_dichotomy`):**
1. **High `xc`, Low `CG`-rank (`PM(K_{2n})`):**
   `fracMatchingSystem 3` has `CG`-rank `1`, `k6_matching_slack_fooling_ten` proves fooling rank
   `≥ 10`, and `rothvoss_matching_ef_exp_lb` / `braun_pokutta_sinha_approx_matching_ef_lb` establish
   `xc(PM(K_{2n})) = 2^Ω(n)`, while polynomial PSD extended formulation size
   (`OpenMatchingPSDEFPoly`) remains open.
2. **Low `xc`, High `SLC` (`realCEX(r, t)`):**
   `realCEXRows r t` has linear facet count `3 * r + 1` (hence trivial LP extension complexity
   `xc ≤ 3r + 1`), yet every straight-line cover satisfies the exponential sandwich
   `2^{r-1} ≤ SLC ≤ M * 2^{2r}`. -/
theorem rothvoss_xc_vs_abgj_slc_dichotomy :
    (PNP.ChvatalGomoryRankCore.CGPolytope 0
        (PNP.RothvossMatchingPolytopeEFLBCore.fracMatchingSystem 3)
        PNP.RothvossMatchingPolytopeEFLBCore.twoTrianglesHalf ∧
      ¬ PNP.ChvatalGomoryRankCore.CGPolytope 1
        (PNP.RothvossMatchingPolytopeEFLBCore.fracMatchingSystem 3)
        PNP.RothvossMatchingPolytopeEFLBCore.twoTrianglesHalf) ∧
    (∀ k : Nat,
      PNP.RothvossMatchingPolytopeEFLBCore.NonnegMatFactor
        PNP.RothvossMatchingPolytopeEFLBCore.k6Slack10 k → 10 ≤ k) ∧
    (∀ {n rCut k r : Nat} {δ : ℝ},
      1 ≤ n → Odd k → Odd rCut → 401 ≤ k → k ≤ rCut → rCut + k ≤ 2 * n →
      PNP.RothvossMatchingPolytopeEFLBCore.RothvossRectInequality n rCut k δ →
      ∀ (eU : Fin (Fintype.card (PNP.RothvossMatchingPolytopeEFLBCore.OddCutDom n rCut)) ≃
          PNP.RothvossMatchingPolytopeEFLBCore.OddCutDom n rCut)
        (eM : Fin (Fintype.card (PNP.RothvossMatchingPolytopeEFLBCore.PerfMatching n)) ≃
          PNP.RothvossMatchingPolytopeEFLBCore.PerfMatching n)
        (_F : PNP.RothvossMatchingPolytopeEFLBCore.NonnegMatFactor
          (fun i j => (PNP.RothvossMatchingPolytopeEFLBCore.matchingSlack (eU i).val (eM j) : ℝ)) r),
      Real.exp (δ * (n : ℝ)) / (n : ℝ) ≤ (r : ℝ)) ∧
    (∀ r : Nat, 1 ≤ r → ∀ t : ℝ, (realCEXRows r t).length = 3 * r + 1) ∧
    (∀ {r K M : Nat} (hr : 2 ≤ r) {_t : ℝ} (_ht : 1 < _t)
      {witness : Fin (2 ^ (r - 1) + 1) → (Fin (2 * r) → ℝ)},
      (∀ k : Fin (2 ^ (r - 1) + 1),
        witness k ⟨2 * r - 2, by omega⟩ - witness k ⟨2 * r - 1, by omega⟩ =
          (tropCEXDiff (r - 1) (2 - (k.val : ℚ) / ((2 ^ (r - 2) : Nat) : ℚ)) : ℝ)) →
      StraightLineCover (2 * r) K (2 ^ (r - 1)) witness
        ((1 : ℝ) / (2 * ((2 ^ (r - 1) : Nat) : ℝ))) →
      ∀ phase : Fin K → (Fin (2 * r) → Bool),
      (∀ p : Fin (2 * r) → Bool, (Finset.univ.filter fun k : Fin K => phase k = p).card ≤ M) →
      2 ^ (r - 1) ≤ K ∧ K ≤ M * 2 ^ (2 * r)) := by
  refine ⟨?_, fun k F => PNP.RothvossMatchingPolytopeEFLBCore.k6_matching_slack_fooling_ten F,
    ?_, fun r hr t => realCEXRows_length hr t, ?_⟩
  · have h := PNP.RothvossMatchingPolytopeEFLBCore.fracMatchingSystem_cgRank_eq_one_K6
    exact ⟨h.1, h.2.2⟩
  · intro n rCut k r δ hn hk hr h401 hkr hbd hrect eU eM F
    exact PNP.RothvossMatchingPolytopeEFLBCore.rothvoss_matching_ef_exp_lb
      hn hk hr h401 hkr hbd hrect eU eM F
  · intro r K M hr t ht witness hwit C phase hfib
    exact adlnv_vs_abgj_complexity_sandwich hr ht hwit C phase hfib

/-! ## Section 4: Grand Synthesis with Natural Proofs, Barrier Atlas, & Scope Boundaries -/

/-- **Choice-Free Cross-Domain Witness Bundle (`tropical_ipm_choice_free_atlas`):**
Collects all four kernel-verified `decide` witnesses across tropical staircase turns, Maslov
washout resolution, `Klee–Minty` vs. `ABGJ` bit contrast, and `MPG` cycle values alongside the
constructive separation core of `PNP.GrandBarrierSynthesis`. -/
theorem tropical_ipm_choice_free_atlas :
    (realCEXStaircaseTurns 2 = 2 ∧ realCEXStaircaseTurns 3 = 4 ∧
     realCEXStaircaseTurns 4 = 8 ∧ realCEXStaircaseTurns 5 = 16) ∧
    (10 ^ 3 < 2 ^ 10 ∧ 2 ^ 16 < 10 ^ 6 ∧ 13 ^ 8 < 10 ^ 12) ∧
    (∀ r : Nat, 5 ≤ r → kleeMintyBitLen r < abgjBitLenFloor r) ∧
    (isTropFeasPotential sampleMPG sampleMPGPotential = true ∧
     isTropDualStrictPotential sampleNegMPG sampleNegDualPotential = true) ∧
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) := by
  refine ⟨?_, ?_, kleeMinty_vs_abgj_structural_contrast, ?_, ?_⟩
  · exact ⟨witness_realCEX_staircase_2_4_8_16.1, witness_realCEX_staircase_2_4_8_16.2.1,
      witness_realCEX_staircase_2_4_8_16.2.2.1, witness_realCEX_staircase_2_4_8_16.2.2.2.1⟩
  · exact ⟨witness_maslov_washout_t10_vs_t10p12.1,
      witness_maslov_washout_t10_vs_t10p12.2.2.1,
      witness_maslov_washout_t10_vs_t10p12.2.2.2.2.1⟩
  · exact ⟨witness_mpg_two_player_cycle_value.1,
      witness_mpg_two_player_cycle_value.2.2.2.2.2.2.1⟩
  · exact PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1

/-- **Grand Tropical IPM, Slackness, & Complexity Barrier Atlas (`grand_tropical_ipm_and_barrier_atlas`):**
Synthesizes the full tropical interior-point, self-concordant Dikin, straight-line complexity, and
tropical game reduction chain with `PNP.RW17SlacknessAndLaurentZetaCore`,
`PNP.BPTParityGameUpperBounds`, `PNP.RothvossMatchingPolytopeEFLBCore`,
`PNP.NaturalProofsBarrier`, and `PNP.GrandBarrierSynthesis` — while explicitly preserving the
`LP ∈ P` and `MPG ∈ NP ∩ coNP` consistency boundaries (no claims of `P ≠ NP`, `EF`/`DAGRes`
lower bounds, or `VP ≠ VNP`). -/
theorem grand_tropical_ipm_and_barrier_atlas [Entailment.Consistent Peano] :
    (∀ {n : Nat} (_hn : 1 ≤ n) (k : Nat),
      let delta : Rat := 1 / ((2 ^ (2 * k) : Nat) : Rat)
      ∃ P : PNP.RW17SlacknessAndLaurentZetaCore.PerturbedOdonnellSoSRefutation n delta,
        P.certConst = -1 ∧ P.degree ≤ 2) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize (PNP.NaturalProofsBarrier.isFirstHardProp S) S) ∧
    (∀ {V P : Nat} (G : ParityGame V P),
      (∃ σ : EvenPosStrat V, GlobalEvenWinning G σ) ↔
        (∃ u : Fin V → Int, TropFeasPotential (parityToMPG G) u ∧
          ∀ v, binBitLen (u v).natAbs ≤ binBitLen (V * (maxAbsWeight (parityToMPG G)).natAbs))) ∧
    (∀ r : Nat, ∀ t : ℝ, (realCEXSubmat r t).det = (-t) ^ (r - 1)) ∧
    (∀ {r L C : Nat}, 1 ≤ r → 1 ≤ C → 2 ^ (r - 1) ≤ L → 2 ^ (r - 1) ≤ C * (2 * r) * L) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  refine ⟨?_, ?_, ?_, pls_pg_mpg_tropical_hierarchy.1,
    fun r t => tardos86_subdeterminant_log_blowup r t,
    fun hr hC hL => abgj_consistent_with_poly_bit_ipm hr hC hL, ?_⟩
  · intro n hn k
    obtain ⟨P, h1, h2, _⟩ :=
      PNP.RW17SlacknessAndLaurentZetaCore.rw17_perturbed_odonnell_deg2_poly_bits hn k
    exact ⟨P, h1, h2⟩
  · intro S invDenom F hSec P
    exact PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P
  · intro S hS
    exact (PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS).1
  · have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
    have hcons := PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama
    exact ⟨hbar.1.1.2.1, hcons.1.1.1⟩

end PNP.TropicalInteriorPointAndSlacknessAtlas
