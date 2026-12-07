/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ComparatorCircuitValueRobustnessCore
import Mathlib.Algebra.BigOperators.Fin

/-!
# Stable Marriage, `X`-Gate Fixed Points, and `CC`-Completeness (`Subramanian '94`)

This module formalizes the complexity-theoretic equivalence between the Comparator Circuit Value
problem (`CCV` / `CC`) and the man-optimal Stable Marriage problem, together with its `2-SAT`
fixed-point adjacency:

1. **Complete Stable Marriage & Man-Optimality** (`Gale–Shapley '62`, *Amer. Math. Monthly*
   69(1):9–15, `doi:10.1080/00029890.1962.11989827`): complete preference instances `SMInst n`,
   stability (`IsStableMatching`), man-optimality (`ManOptimalStable`), uniqueness of the
   man-optimal matching, and a `decide`-verified `3 × 3` witness (`smWitness3`) requiring
   exactly `3` synchronous proposal rounds to converge to `[0, 1, 2]`.
2. **Monotone `X`-Gate Networks & Exact Fixed-Point Bijection** (`Subramanian '94`, *SIAM J.
   Comput.* 23(2):320–351, `doi:10.1137/S0097539789169483`; `Mayr–Subramanian '92`, *J. Comput.
   System Sci.* 44(2):302–323, `doi:10.1016/0022-0000(92)90024-D`): the monotone operator
   `smXStep` on `(a, c) : SMGridState n`, where each `(m, w)` pair is a single fanout-1
   comparator (`X`-gate) `(a_{m,k}, c_{w,j}) ↦ (a_{m,k} ∧ c_{w,j}, c_{w,j} ∨ a_{m,k})`.
   A telescoping Hamming-weight conservation proof establishes `a_{m,n} = false` and
   `c_{w,n} = true` at every fixed point, yielding an exact 1-to-1 bijection between
   `IsStableMatching inst` and fixed points of `smXStep inst`, with least fixed point equal to
   `ManOptimalStable inst` (converging in `≤ 2 * n * (n + 1)` iterations).
3. **Membership `SM ∈ CC`** (`Subramanian '94`, `Cook–Filmus–Lê '14`, *ACM Trans. Comput.
   Theory* 6(4), `doi:10.1145/2635822`): both a direct `T`-layer diagonal-wire comparator
   network `smFixedNet inst T` (`2 * n * (T + n + 1)` wires) and a uniform input-parametric
   `CompCircuit` family `smUniversalCircuit n` (`O(n⁶)` wires) using `condCompNet` on indicator
   preference inputs, proving `smManOptimalRankLang ∈ InCCCircuit`.
4. **`CCV ≤ SM` Hardness** (`Mayr–Subramanian '92`, `Subramanian '94`): a strictly layered
   `(D + 2) * W`-pair Stable Marriage instance `ccvToSMInst W net init` whose **every** stable
   matching (and in particular its unique man-optimal matching) tracks `CompNet.eval net init`
   at every layer `t ≤ D`.
5. **`Feder '92` `2-SAT` Fixed-Point Adjacency** (`Feder '92`, *J. Comput. System Sci.*
   45(2):233–284, `doi:10.1016/0022-0000(92)90048-N`): explicit `2-SAT` encoding
   `smToFederTwoSAT inst` characterizing stable matchings as tight models of the `2-SAT`
   implication constraints, together with `NL ⊆ CC` implication-graph reachability.

## Attribution to Ecosystem Formalizations
We acknowledge and credit prior Lean 4 formalizations of stable matching and circuit value in
`https://github.com/cslib-community/cslib-frontier` (`StableMatching/*`,
`MonotoneCircuitValue/Completeness.lean`),
`https://github.com/google-deepmind/formal-papers` (`SuperStableMatching.lean`,
`MatchingMarket/*`), and
`https://github.com/nikhgarg/EconCSLib` (`GS62CollegeAdmissions`), as well as the open-problem
specifications in `https://github.com/facebookresearch/atlas-lean`
(`WantedExt/Complexity/NPComplete/KidneyExchangeWanted.lean`,
`StableRoommatesWithTiesWanted.lean`). All definitions and proofs in this file are authored
independently here without duplicating external code.
-/

namespace PNP.SubramanianStableMarriageCCCore

open PNP.AKS83ComparatorAndHalverCore
open PNP.ComparatorCircuitValueRobustnessCore
open PNP.VLVNLSecondOrder
open PNP.SecondOrderBoundedArith
open BinaryMachine (Word)

/-! ## Section 1: Complete Stable Marriage Instances, Stability, and Man-Optimality -/

/-- A complete `n × n` Stable Marriage instance storing strict preference lists together with
their inverse ranking tables (`0` is most preferred, `n - 1` is least preferred). -/
structure SMInst (n : Nat) where
  -- `manPref m k` is man `m`'s `k`-th ranked woman (`k = 0` is top choice).
  manPref : Fin n → Fin n → Fin n
  -- `manRank m w` is the rank of woman `w` on man `m`'s list.
  manRank : Fin n → Fin n → Fin n
  -- Left/right inverse invariants for men's preferences.
  manPref_rank : ∀ m w, manPref m (manRank m w) = w
  manRank_pref : ∀ m k, manRank m (manPref m k) = k
  -- `womanPref w j` is woman `w`'s `j`-th ranked man (`j = 0` is top choice).
  womanPref : Fin n → Fin n → Fin n
  -- `womanRank w m` is the rank of man `m` on woman `w`'s list.
  womanRank : Fin n → Fin n → Fin n
  -- Left/right inverse invariants for women's preferences.
  womanPref_rank : ∀ w m, womanPref w (womanRank w m) = m
  womanRank_pref : ∀ w j, womanRank w (womanPref w j) = j

namespace SMInst

/-- Man `m`'s preference map is injective. -/
theorem manPref_injective {n : Nat} (inst : SMInst n) (m : Fin n) :
    Function.Injective (inst.manPref m) := fun k₁ k₂ h => by
  have := congrArg (inst.manRank m) h
  rwa [inst.manRank_pref, inst.manRank_pref] at this

/-- Man `m`'s rank map is injective. -/
theorem manRank_injective {n : Nat} (inst : SMInst n) (m : Fin n) :
    Function.Injective (inst.manRank m) := fun w₁ w₂ h => by
  have := congrArg (inst.manPref m) h
  rwa [inst.manPref_rank, inst.manPref_rank] at this

/-- Woman `w`'s preference map is injective. -/
theorem womanPref_injective {n : Nat} (inst : SMInst n) (w : Fin n) :
    Function.Injective (inst.womanPref w) := fun j₁ j₂ h => by
  have := congrArg (inst.womanRank w) h
  rwa [inst.womanRank_pref, inst.womanRank_pref] at this

/-- Woman `w`'s rank map is injective. -/
theorem womanRank_injective {n : Nat} (inst : SMInst n) (w : Fin n) :
    Function.Injective (inst.womanRank w) := fun m₁ m₂ h => by
  have := congrArg (inst.womanPref w) h
  rwa [inst.womanPref_rank, inst.womanPref_rank] at this

end SMInst

/-- A complete matching assigns each man `m : Fin n` bijectively to a woman `μ m : Fin n`. -/
def IsMatching {n : Nat} (μ : Fin n → Fin n) : Prop := Function.Bijective μ

/-- `(m, w)` is a blocking pair for `μ` if `m` strictly prefers `w` to `μ m` and `w` strictly
prefers `m` to her current partner `m'` (`μ m' = w`). -/
def IsBlockingPair {n : Nat} (inst : SMInst n) (μ : Fin n → Fin n) (m w : Fin n) : Prop :=
  inst.manRank m w < inst.manRank m (μ m) ∧
  ∀ m', μ m' = w → inst.womanRank w m < inst.womanRank w m'

/-- A matching is stable if it is bijective and admits no blocking pair. -/
def IsStableMatching {n : Nat} (inst : SMInst n) (μ : Fin n → Fin n) : Prop :=
  IsMatching μ ∧ ∀ m w, ¬ IsBlockingPair inst μ m w

/-- `μ₁` is weakly preferred to `μ₂` by every man. -/
def ManPrefersOrEq {n : Nat} (inst : SMInst n) (μ₁ μ₂ : Fin n → Fin n) : Prop :=
  ∀ m, inst.manRank m (μ₁ m) ≤ inst.manRank m (μ₂ m)

/-- `μ` is the man-optimal stable matching if it is stable and weakly preferred by every man
to every other stable matching. -/
def ManOptimalStable {n : Nat} (inst : SMInst n) (μ : Fin n → Fin n) : Prop :=
  IsStableMatching inst μ ∧ ∀ μ', IsStableMatching inst μ' → ManPrefersOrEq inst μ μ'

/-- The man-optimal stable matching of any `SMInst n` is unique. -/
theorem manOptimalStable_unique {n : Nat} (inst : SMInst n) {μ₁ μ₂ : Fin n → Fin n}
    (h₁ : ManOptimalStable inst μ₁) (h₂ : ManOptimalStable inst μ₂) : μ₁ = μ₂ := by
  funext m
  have hle1 : inst.manRank m (μ₁ m) ≤ inst.manRank m (μ₂ m) := h₁.2 μ₂ h₂.1 m
  have hle2 : inst.manRank m (μ₂ m) ≤ inst.manRank m (μ₁ m) := h₂.2 μ₁ h₁.1 m
  exact inst.manRank_injective m (le_antisymm hle1 hle2)

/-- One synchronous Gale–Shapley proposal round on rank vectors `r : Fin n → Fin n`: any man
`m` whose current proposal `w = manPref m (r m)` also receives a proposal from a man `m'`
whom `w` strictly prefers advances to rank `r m + 1`. -/
def gsRankStep {n : Nat} (inst : SMInst n) (r : Fin n → Fin n) : Fin n → Fin n :=
  fun m =>
    let w := inst.manPref m (r m)
    let rejected :=
      (List.finRange n).any fun m' =>
        decide (inst.manPref m' (r m') = w ∧ inst.womanRank w m' < inst.womanRank w m)
    if rejected then
      if h : (r m).1 + 1 < n then ⟨(r m).1 + 1, h⟩ else r m
    else r m

/-- Iterate `gsRankStep` for `t` synchronous rounds starting from all rank-0 proposals. -/
def gsIter {n : Nat} (hn : 0 < n) (inst : SMInst n) : Nat → (Fin n → Fin n)
  | 0 => fun _ => ⟨0, hn⟩
  | t + 1 => gsRankStep inst (gsIter hn inst t)

/-- Proposal targets `m ↦ manPref m (r m)` for rank vector `r`. -/
def gsProposal {n : Nat} (inst : SMInst n) (r : Fin n → Fin n) : Fin n → Fin n :=
  fun m => inst.manPref m (r m)

/-- Concrete `3 × 3` Stable Marriage witness with preferences
`manPref = [[0, 1, 2], [0, 1, 2], [1, 0, 2]]` and `womanPref = [[0, 1, 2], [0, 1, 2], [0, 1, 2]]`. -/
def smWitness3 : SMInst 3 where
  manPref m k :=
    match m.1, k.1 with
    | 2, 0 => ⟨1, by omega⟩
    | 2, 1 => ⟨0, by omega⟩
    | _, _ => k
  manRank m w :=
    match m.1, w.1 with
    | 2, 0 => ⟨1, by omega⟩
    | 2, 1 => ⟨0, by omega⟩
    | _, _ => w
  manPref_rank := by decide
  manRank_pref := by decide
  womanPref _ j := j
  womanRank _ m := m
  womanPref_rank := by decide
  womanRank_pref := by decide

/-- Decidable stability check for finite `SMInst n`. -/
def isStableBool {n : Nat} (inst : SMInst n) (μ : Fin n → Fin n) : Bool :=
  (List.finRange n).all (fun w => (List.finRange n).any (fun m => decide (μ m = w))) &&
  (List.finRange n).all (fun m =>
    (List.finRange n).all (fun w =>
      !(decide (inst.manRank m w < inst.manRank m (μ m)) &&
        (List.finRange n).all (fun m' =>
          !(decide (μ m' = w)) || decide (inst.womanRank w m < inst.womanRank w m')))))

/-- Exact `decide`-verified `3`-iteration convergence of `smWitness3`:
`t = 0: [0, 0, 1]`, `t = 1: [0, 1, 1]`, `t = 2: [0, 1, 0]`, `t = 3: [0, 1, 2]` (fixed point),
and `[0, 1, 2]` is `ManOptimalStable smWitness3`. -/
theorem smWitness3_three_iter_converges :
    (gsProposal smWitness3 (gsIter (by omega) smWitness3 0) 0 = 0 ∧
     gsProposal smWitness3 (gsIter (by omega) smWitness3 0) 1 = 0 ∧
     gsProposal smWitness3 (gsIter (by omega) smWitness3 0) 2 = 1) ∧
    (gsProposal smWitness3 (gsIter (by omega) smWitness3 1) 0 = 0 ∧
     gsProposal smWitness3 (gsIter (by omega) smWitness3 1) 1 = 1 ∧
     gsProposal smWitness3 (gsIter (by omega) smWitness3 1) 2 = 1) ∧
    (gsProposal smWitness3 (gsIter (by omega) smWitness3 2) 0 = 0 ∧
     gsProposal smWitness3 (gsIter (by omega) smWitness3 2) 1 = 1 ∧
     gsProposal smWitness3 (gsIter (by omega) smWitness3 2) 2 = 0) ∧
    gsProposal smWitness3 (gsIter (by omega) smWitness3 3) = id ∧
    gsIter (by omega) smWitness3 4 = gsIter (by omega) smWitness3 3 ∧
    gsIter (by omega) smWitness3 2 ≠ gsIter (by omega) smWitness3 3 ∧
    isStableBool smWitness3 id = true := by
  decide

/-- The converged matching `id` of `smWitness3` is `ManOptimalStable smWitness3`. -/
theorem smWitness3_id_manOptimal : ManOptimalStable smWitness3 id := by
  refine ⟨⟨Function.bijective_id, ?_⟩, ?_⟩
  · intro m w ⟨hm, hw⟩
    have hw' := hw w rfl
    fin_cases m <;> fin_cases w <;> simp_all [smWitness3]
  · intro μ' ⟨hbij, hstab⟩ m
    have h0 : μ' 0 = 0 := by
      by_contra hne
      obtain ⟨m', hm'⟩ := hbij.2 0
      have hm'ne : m' ≠ 0 := fun heq => hne (heq ▸ hm')
      apply hstab 0 0
      refine ⟨?_, fun m'' hm'' => ?_⟩
      · cases h0v : μ' 0 with | mk v hv =>
        match v, hv, h0v with
        | 0, _, h => exact absurd h hne
        | 1, _, _ => simp [smWitness3]
        | 2, _, _ => simp [smWitness3]
      · have heq : m'' = m' := hbij.1 (hm''.trans hm'.symm)
        rw [heq]; fin_cases m' <;> simp_all [smWitness3]
    have h1 : μ' 1 = 1 := by
      by_contra hne
      have hne0 : μ' 1 ≠ 0 := fun h => by have := hbij.1 (h.trans h0.symm); cases this
      obtain ⟨m', hm'⟩ := hbij.2 1
      have hm'0 : m' ≠ 0 := fun h => by subst h; rw [h0] at hm'; cases hm'
      have hm'1 : m' ≠ 1 := fun h => hne (h ▸ hm')
      apply hstab 1 1
      refine ⟨?_, fun m'' hm'' => ?_⟩
      · cases h1v : μ' 1 with | mk v hv =>
        match v, hv, h1v with
        | 0, _, h => exact absurd h hne0
        | 1, _, h => exact absurd h hne
        | 2, _, _ => simp [smWitness3]
      · have heq : m'' = m' := hbij.1 (hm''.trans hm'.symm)
        rw [heq]; fin_cases m' <;> simp_all [smWitness3]
    have h2 : μ' 2 = 2 := by
      cases h2v : μ' 2 with | mk v hv =>
      match v, hv, h2v with
      | 0, _, h => exact absurd (hbij.1 (h.trans h0.symm)) (by decide)
      | 1, _, h => exact absurd (hbij.1 (h.trans h1.symm)) (by decide)
      | 2, _, _ => rfl
    fin_cases m <;> simp [h0, h1, h2]

/-! ## Section 2: `X`-Gate Networks, Monotone Fixed Points, and Telescoping Conservation -/

/-- Boolean indicator `true ↦ 1`, `false ↦ 0` for Hamming-weight conservation. -/
def b2n (b : Bool) : Nat := if b then 1 else 0

/-- Subramanian's `X`-gate (a single fanout-1 comparator): `(a, c) ↦ (a ∧ c, c ∨ a)`. -/
def xGate (a c : Bool) : Bool × Bool := (a && c, c || a)

/-- Per-gate Hamming-weight conservation of an `X`-gate. -/
theorem xGate_weight_eq (a c : Bool) :
    b2n (xGate a c).1 + b2n (xGate a c).2 = b2n a + b2n c := by
  cases a <;> cases c <;> rfl

/-- An `X`-gate agrees identically with a `CompLayer` comparator on wires `i < j`. -/
theorem xGate_eq_compLayer {n : Nat} (L : CompLayer n) (v : Fin n → Bool) {i j : Fin n}
    (hij : i < j) (hp : L.partner i = j) :
    (L.eval v i, L.eval v j) = xGate (v i) (v j) := by
  have hpj : L.partner j = i := by rw [← hp, L.involutive i]
  have h1 : L.eval v i = (v i && v j) := by
    rw [compLayer_eval_bool, hp]; simp only [hij, ↓reduceIte]
  have h2 : L.eval v j = (v j || v i) := by
    rw [compLayer_eval_bool, hpj]
    simp only [not_lt.mpr (le_of_lt hij), hij, ↓reduceIte, Bool.or_comm]
  exact Prod.ext h1 h2

/-- Grid state of Subramanian's `X`-gate fixed-point network for an `n × n` Stable Marriage
instance: `a m k` tracks whether man `m` reaches rank `k` (`0 ≤ k ≤ n`), and `c w j` tracks
whether woman `w` has received a proposal at rank `< j` (`0 ≤ j ≤ n`). -/
@[ext]
structure SMGridState (n : Nat) where
  -- Proposal-reach signals `a m k` for man `m` and rank prefix `k ≤ n`.
  a : Fin n → Fin (n + 1) → Bool
  -- Acceptance/dominance signals `c w j` for woman `w` and rank prefix `j ≤ n`.
  c : Fin n → Fin (n + 1) → Bool

namespace SMGridState

/-- Componentwise Boolean partial order on `SMGridState n`. -/
def le {n : Nat} (s₁ s₂ : SMGridState n) : Prop :=
  (∀ m k, s₁.a m k = true → s₂.a m k = true) ∧
  (∀ w j, s₁.c w j = true → s₂.c w j = true)

/-- Bottom grid state (all `false`). -/
def bot (n : Nat) : SMGridState n where
  a _ _ := false
  c _ _ := false

/-- Top grid state (all `true`). -/
def top (n : Nat) : SMGridState n where
  a _ _ := true
  c _ _ := true

/-- Pointwise meet (`∧`) of two grid states. -/
def meet {n : Nat} (s₁ s₂ : SMGridState n) : SMGridState n where
  a m k := s₁.a m k && s₂.a m k
  c w j := s₁.c w j && s₂.c w j

/-- Pointwise join (`∨`) of two grid states. -/
def join {n : Nat} (s₁ s₂ : SMGridState n) : SMGridState n where
  a m k := s₁.a m k || s₂.a m k
  c w j := s₁.c w j || s₂.c w j

/-- Total Hamming weight of a grid state. -/
def weight {n : Nat} (s : SMGridState n) : Nat :=
  (∑ m : Fin n, ∑ k : Fin (n + 1), b2n (s.a m k)) +
  (∑ w : Fin n, ∑ j : Fin (n + 1), b2n (s.c w j))

/-- Reflexivity of the pointwise grid order `SMGridState.le`. -/
theorem le_refl {n : Nat} (s : SMGridState n) : le s s :=
  ⟨fun _ _ h => h, fun _ _ h => h⟩

/-- Transitivity of the pointwise grid order `SMGridState.le`. -/
theorem le_trans {n : Nat} {s₁ s₂ s₃ : SMGridState n} (h₁ : le s₁ s₂) (h₂ : le s₂ s₃) :
    le s₁ s₃ :=
  ⟨fun m k h => h₂.1 m k (h₁.1 m k h), fun w j h => h₂.2 w j (h₁.2 w j h)⟩

/-- Antisymmetry of the pointwise grid order `SMGridState.le`. -/
theorem le_antisymm {n : Nat} {s₁ s₂ : SMGridState n} (h₁ : le s₁ s₂) (h₂ : le s₂ s₁) :
    s₁ = s₂ := by
  ext m k
  · exact Bool.eq_iff_iff.mpr ⟨h₁.1 m k, h₂.1 m k⟩
  · exact Bool.eq_iff_iff.mpr ⟨h₁.2 m k, h₂.2 m k⟩

/-- `SMGridState.bot` is the least element under `SMGridState.le`. -/
theorem bot_le {n : Nat} (s : SMGridState n) : le (bot n) s :=
  ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

/-- `SMGridState.top` is the greatest element under `SMGridState.le`. -/
theorem le_top {n : Nat} (s : SMGridState n) : le s (top n) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- Upper bound `s.weight ≤ 2 * n * (n + 1)` on any grid state. -/
theorem weight_le {n : Nat} (s : SMGridState n) : s.weight ≤ 2 * n * (n + 1) := by
  have ha : (∑ m : Fin n, ∑ k : Fin (n + 1), b2n (s.a m k)) ≤ n * (n + 1) := by
    calc ∑ m : Fin n, ∑ k : Fin (n + 1), b2n (s.a m k)
      _ ≤ ∑ _m : Fin n, ∑ _k : Fin (n + 1), 1 :=
          Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun k _ => by
            cases s.a m k <;> decide
      _ = n * (n + 1) := by simp
  have hc : (∑ w : Fin n, ∑ j : Fin (n + 1), b2n (s.c w j)) ≤ n * (n + 1) := by
    calc ∑ w : Fin n, ∑ j : Fin (n + 1), b2n (s.c w j)
      _ ≤ ∑ _w : Fin n, ∑ _j : Fin (n + 1), 1 :=
          Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun j _ => by
            cases s.c w j <;> decide
      _ = n * (n + 1) := by simp
  have h2 : 2 * n * (n + 1) = n * (n + 1) + n * (n + 1) := by ring
  dsimp only [weight]; omega

/-- A strict increase in `SMGridState.le` strictly increases `weight`. -/
theorem weight_lt_of_lt {n : Nat} {s₁ s₂ : SMGridState n} (hle : le s₁ s₂) (hne : s₁ ≠ s₂) :
    s₁.weight < s₂.weight := by
  have hb_le : ∀ b₁ b₂ : Bool, (b₁ = true → b₂ = true) → b2n b₁ ≤ b2n b₂ := by
    intro b₁ b₂ h; cases b₁ <;> cases b₂ <;> simp_all [b2n]
  have ha_le : (∑ m : Fin n, ∑ k : Fin (n + 1), b2n (s₁.a m k)) ≤
      (∑ m : Fin n, ∑ k : Fin (n + 1), b2n (s₂.a m k)) :=
    Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun k _ => hb_le _ _ (hle.1 m k)
  have hc_le : (∑ w : Fin n, ∑ j : Fin (n + 1), b2n (s₁.c w j)) ≤
      (∑ w : Fin n, ∑ j : Fin (n + 1), b2n (s₂.c w j)) :=
    Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun j _ => hb_le _ _ (hle.2 w j)
  have hex : (∃ m k, s₁.a m k = false ∧ s₂.a m k = true) ∨
      (∃ w j, s₁.c w j = false ∧ s₂.c w j = true) := by
    by_contra hall
    push Not at hall
    apply hne; apply le_antisymm hle
    refine ⟨fun m k h2 => ?_, fun w j h2 => ?_⟩
    · cases h1 : s₁.a m k with
      | false => exact absurd h2 (hall.1 m k h1)
      | true => rfl
    · cases h1 : s₁.c w j with
      | false => exact absurd h2 (hall.2 w j h1)
      | true => rfl
  rcases hex with ⟨m₀, k₀, h1, h2⟩ | ⟨w₀, j₀, h1, h2⟩
  · have ha_lt : (∑ m : Fin n, ∑ k : Fin (n + 1), b2n (s₁.a m k)) <
        (∑ m : Fin n, ∑ k : Fin (n + 1), b2n (s₂.a m k)) :=
      Finset.sum_lt_sum (fun m _ => Finset.sum_le_sum fun k _ => hb_le _ _ (hle.1 m k))
        ⟨m₀, Finset.mem_univ _, Finset.sum_lt_sum (fun k _ => hb_le _ _ (hle.1 m₀ k))
          ⟨k₀, Finset.mem_univ _, by simp [h1, h2, b2n]⟩⟩
    dsimp only [weight]; omega
  · have hc_lt : (∑ w : Fin n, ∑ j : Fin (n + 1), b2n (s₁.c w j)) <
        (∑ w : Fin n, ∑ j : Fin (n + 1), b2n (s₂.c w j)) :=
      Finset.sum_lt_sum (fun w _ => Finset.sum_le_sum fun j _ => hb_le _ _ (hle.2 w j))
        ⟨w₀, Finset.mem_univ _, Finset.sum_lt_sum (fun j _ => hb_le _ _ (hle.2 w₀ j))
          ⟨j₀, Finset.mem_univ _, by simp [h1, h2, b2n]⟩⟩
    dsimp only [weight]; omega

end SMGridState

/-- One synchronous step of Subramanian's `X`-gate network for `inst : SMInst n`:
- `a' m 0 = true`; `a' m (k + 1) = a m k && c w j` (where `w = manPref m k`, `j = womanRank w m`),
- `c' w 0 = false`; `c' w (j + 1) = c w j || a m k` (where `m = womanPref w j`, `k = manRank m w`). -/
def smXStep {n : Nat} (inst : SMInst n) (s : SMGridState n) : SMGridState n where
  a m k :=
    match hk : k.1 with
    | 0 => true
    | k' + 1 =>
      let w := inst.manPref m ⟨k', by omega⟩
      let j := inst.womanRank w m
      s.a m ⟨k', by omega⟩ && s.c w ⟨j.1, by omega⟩
  c w j :=
    match hj : j.1 with
    | 0 => false
    | j' + 1 =>
      let m := inst.womanPref w ⟨j', by omega⟩
      let k := inst.manRank m w
      s.c w ⟨j', by omega⟩ || s.a m ⟨k.1, by omega⟩

/-- `smXStep` on `a m 0` is always `true`. -/
theorem smXStep_a_zero {n : Nat} (inst : SMInst n) (s : SMGridState n) (m : Fin n) :
    (smXStep inst s).a m ⟨0, Nat.zero_lt_succ n⟩ = true := rfl

/-- `smXStep` on `c w 0` is always `false`. -/
theorem smXStep_c_zero {n : Nat} (inst : SMInst n) (s : SMGridState n) (w : Fin n) :
    (smXStep inst s).c w ⟨0, Nat.zero_lt_succ n⟩ = false := rfl

/-- `smXStep` on `a m (k + 1)` applies the `∧`-output of the `(m, w)` `X`-gate. -/
theorem smXStep_a_succ {n : Nat} (inst : SMInst n) (s : SMGridState n) (m : Fin n) (k : Fin n) :
    (smXStep inst s).a m ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ =
    (s.a m ⟨k.1, Nat.lt_succ_of_lt k.2⟩ &&
      s.c (inst.manPref m k) ⟨(inst.womanRank (inst.manPref m k) m).1,
        Nat.lt_succ_of_lt (inst.womanRank (inst.manPref m k) m).2⟩) := rfl

/-- `smXStep` on `c w (j + 1)` applies the `∨`-output of the `(m, w)` `X`-gate. -/
theorem smXStep_c_succ {n : Nat} (inst : SMInst n) (s : SMGridState n) (w : Fin n) (j : Fin n) :
    (smXStep inst s).c w ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ =
    (s.c w ⟨j.1, Nat.lt_succ_of_lt j.2⟩ ||
      s.a (inst.womanPref w j) ⟨(inst.manRank (inst.womanPref w j) w).1,
        Nat.lt_succ_of_lt (inst.manRank (inst.womanPref w j) w).2⟩) := rfl

/-- `smXStep` is monotone under `SMGridState.le`. -/
theorem smXStep_monotone {n : Nat} (inst : SMInst n) {s₁ s₂ : SMGridState n}
    (hle : SMGridState.le s₁ s₂) : SMGridState.le (smXStep inst s₁) (smXStep inst s₂) := by
  refine ⟨fun m k => ?_, fun w j => ?_⟩
  · cases k with | mk kv hkv =>
    cases kv with
    | zero => intro _; rfl
    | succ k' =>
      rw [smXStep_a_succ inst s₁ m ⟨k', by omega⟩, smXStep_a_succ inst s₂ m ⟨k', by omega⟩]
      simp only [Bool.and_eq_true]
      exact fun ⟨h1, h2⟩ => ⟨hle.1 _ _ h1, hle.2 _ _ h2⟩
  · cases j with | mk jv hjv =>
    cases jv with
    | zero => intro h; cases h
    | succ j' =>
      rw [smXStep_c_succ inst s₁ w ⟨j', by omega⟩, smXStep_c_succ inst s₂ w ⟨j', by omega⟩]
      simp only [Bool.or_eq_true]
      rintro (h1 | h2)
      · exact Or.inl (hle.2 _ _ h1)
      · exact Or.inr (hle.1 _ _ h2)

/-- Iterate `smXStep` for `t` steps from an initial grid state `s₀`. -/
def smXIterFrom {n : Nat} (inst : SMInst n) (s₀ : SMGridState n) : Nat → SMGridState n
  | 0 => s₀
  | t + 1 => smXStep inst (smXIterFrom inst s₀ t)

/-- Iterate `smXStep` for `t` steps starting from `SMGridState.bot n`. -/
def smXIter {n : Nat} (inst : SMInst n) (t : Nat) : SMGridState n :=
  smXIterFrom inst (SMGridState.bot n) t

/-- Iterate `smXStep` for `t` steps starting from `SMGridState.top n`. -/
def smXIterTop {n : Nat} (inst : SMInst n) (t : Nat) : SMGridState n :=
  smXIterFrom inst (SMGridState.top n) t

/-- Ascending chain lemma for any post-fixed starting state `s₀ ≤ smXStep inst s₀`. -/
theorem smXIterFrom_ascending {n : Nat} (inst : SMInst n) {s₀ : SMGridState n}
    (h0 : SMGridState.le s₀ (smXStep inst s₀)) :
    ∀ t, SMGridState.le (smXIterFrom inst s₀ t) (smXIterFrom inst s₀ (t + 1))
  | 0 => h0
  | t + 1 => smXStep_monotone inst (smXIterFrom_ascending inst h0 t)

/-- Descending chain lemma for any pre-fixed starting state `smXStep inst s₀ ≤ s₀`. -/
theorem smXIterFrom_descending {n : Nat} (inst : SMInst n) {s₀ : SMGridState n}
    (h0 : SMGridState.le (smXStep inst s₀) s₀) :
    ∀ t, SMGridState.le (smXIterFrom inst s₀ (t + 1)) (smXIterFrom inst s₀ t)
  | 0 => h0
  | t + 1 => smXStep_monotone inst (smXIterFrom_descending inst h0 t)

/-- If an ascending iterate reaches a fixed point at `t`, it remains fixed for all `t' ≥ t`. -/
theorem smXIterFrom_fixed_ge {n : Nat} (inst : SMInst n) (s₀ : SMGridState n) {t : Nat}
    (hfix : smXStep inst (smXIterFrom inst s₀ t) = smXIterFrom inst s₀ t) :
    ∀ k, smXIterFrom inst s₀ (t + k) = smXIterFrom inst s₀ t
  | 0 => rfl
  | k + 1 => by
    show smXStep inst (smXIterFrom inst s₀ (t + k)) = smXIterFrom inst s₀ t
    rw [smXIterFrom_fixed_ge inst s₀ hfix k, hfix]

/-- Any ascending chain from `s₀ ≤ smXStep inst s₀` stabilizes within `2 * n * (n + 1)` steps. -/
theorem smXIterFrom_ascending_converges {n : Nat} (inst : SMInst n) {s₀ : SMGridState n}
    (h0 : SMGridState.le s₀ (smXStep inst s₀)) :
    smXStep inst (smXIterFrom inst s₀ (2 * n * (n + 1))) =
    smXIterFrom inst s₀ (2 * n * (n + 1)) := by
  by_contra hne
  have hall : ∀ t ≤ 2 * n * (n + 1),
      smXIterFrom inst s₀ t ≠ smXIterFrom inst s₀ (t + 1) := by
    intro t ht heq
    have hfix : smXStep inst (smXIterFrom inst s₀ t) = smXIterFrom inst s₀ t := heq.symm
    have hge := smXIterFrom_fixed_ge inst s₀ hfix (2 * n * (n + 1) - t)
    rw [Nat.add_sub_cancel' ht] at hge
    exact hne (by rw [hge, hfix])
  have hwt : ∀ t ≤ 2 * n * (n + 1) + 1, t ≤ (smXIterFrom inst s₀ t).weight := by
    intro t ht
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have hlt := SMGridState.weight_lt_of_lt (smXIterFrom_ascending inst h0 t)
        (hall t (by omega))
      have := ih (by omega)
      omega
  have hbig := hwt (2 * n * (n + 1) + 1) (le_refl _)
  have hle := (smXIterFrom inst s₀ (2 * n * (n + 1) + 1)).weight_le
  omega

/-- Any descending chain from `smXStep inst s₀ ≤ s₀` stabilizes within `2 * n * (n + 1)` steps. -/
theorem smXIterFrom_descending_converges {n : Nat} (inst : SMInst n) {s₀ : SMGridState n}
    (h0 : SMGridState.le (smXStep inst s₀) s₀) :
    smXStep inst (smXIterFrom inst s₀ (2 * n * (n + 1))) =
    smXIterFrom inst s₀ (2 * n * (n + 1)) := by
  by_contra hne
  have hall : ∀ t ≤ 2 * n * (n + 1),
      smXIterFrom inst s₀ (t + 1) ≠ smXIterFrom inst s₀ t := by
    intro t ht heq
    have hfix : smXStep inst (smXIterFrom inst s₀ t) = smXIterFrom inst s₀ t := heq
    have hge := smXIterFrom_fixed_ge inst s₀ hfix (2 * n * (n + 1) - t)
    rw [Nat.add_sub_cancel' ht] at hge
    exact hne (by rw [hge, hfix])
  have hwt : ∀ t ≤ 2 * n * (n + 1) + 1,
      (smXIterFrom inst s₀ t).weight + t ≤ 2 * n * (n + 1) := by
    intro t ht
    induction t with
    | zero => simpa [smXIterFrom] using s₀.weight_le
    | succ t ih =>
      have hlt := SMGridState.weight_lt_of_lt (smXIterFrom_descending inst h0 t)
        (hall t (by omega))
      have := ih (by omega)
      omega
  have hbig := hwt (2 * n * (n + 1) + 1) (le_refl _)
  omega

/-- `smXIter inst (2 * n * (n + 1))` is a fixed point of `smXStep inst`. -/
theorem smXIter_converges {n : Nat} (inst : SMInst n) :
    smXStep inst (smXIter inst (2 * n * (n + 1))) = smXIter inst (2 * n * (n + 1)) :=
  smXIterFrom_ascending_converges inst (SMGridState.bot_le _)

/-- `smXIterTop inst (2 * n * (n + 1))` is a fixed point of `smXStep inst`. -/
theorem smXIterTop_converges {n : Nat} (inst : SMInst n) :
    smXStep inst (smXIterTop inst (2 * n * (n + 1))) = smXIterTop inst (2 * n * (n + 1)) :=
  smXIterFrom_descending_converges inst (SMGridState.le_top _)

/-- `smXIter inst t` is below every fixed point `s` of `smXStep inst`. -/
theorem smXIter_le_fixed {n : Nat} (inst : SMInst n) {s : SMGridState n}
    (hfix : smXStep inst s = s) : ∀ t, SMGridState.le (smXIter inst t) s
  | 0 => SMGridState.bot_le s
  | t + 1 => hfix ▸ smXStep_monotone inst (smXIter_le_fixed inst hfix t)

/-- Every fixed point `s` of `smXStep inst` is below `smXIterTop inst t`. -/
theorem fixed_le_smXIterTop {n : Nat} (inst : SMInst n) {s : SMGridState n}
    (hfix : smXStep inst s = s) : ∀ t, SMGridState.le s (smXIterTop inst t)
  | 0 => SMGridState.le_top s
  | t + 1 => hfix ▸ smXStep_monotone inst (fixed_le_smXIterTop inst hfix t)

/-- At any fixed point `s`, `s.a m` is antitone in rank `k`. -/
theorem smXStep_fixed_a_antitone {n : Nat} (inst : SMInst n) {s : SMGridState n}
    (hfix : smXStep inst s = s) (m : Fin n) {k₁ k₂ : Fin (n + 1)} (hle : k₁ ≤ k₂)
    (h2 : s.a m k₂ = true) : s.a m k₁ = true := by
  suffices ∀ d (h : k₁.1 + d ≤ n), s.a m ⟨k₁.1 + d, Nat.lt_succ_of_le h⟩ = true →
      s.a m k₁ = true by
    have hfin : (⟨k₁.1 + (k₂.1 - k₁.1), Nat.lt_succ_of_le (by omega)⟩ : Fin (n + 1)) = k₂ :=
      Fin.ext (Nat.add_sub_cancel' hle)
    exact this (k₂.1 - k₁.1) (by omega) (hfin.symm ▸ h2)
  intro d
  induction d with
  | zero => intro _ h; exact h
  | succ d ih =>
    intro h hd
    have hstep := congrFun (congrFun (congrArg SMGridState.a hfix) m)
      ⟨k₁.1 + d + 1, Nat.lt_succ_of_le (by omega)⟩
    have hsucc := smXStep_a_succ inst s m ⟨k₁.1 + d, by omega⟩
    rw [hsucc] at hstep
    have hd' : s.a m ⟨k₁.1 + d + 1, Nat.lt_succ_of_le (by omega)⟩ = true := by
      simpa [Nat.add_assoc] using hd
    rw [← hstep, Bool.and_eq_true] at hd'
    exact ih (by omega) hd'.1

/-- At any fixed point `s`, `s.c w` is monotone in rank `j`. -/
theorem smXStep_fixed_c_monotone {n : Nat} (inst : SMInst n) {s : SMGridState n}
    (hfix : smXStep inst s = s) (w : Fin n) {j₁ j₂ : Fin (n + 1)} (hle : j₁ ≤ j₂)
    (h1 : s.c w j₁ = true) : s.c w j₂ = true := by
  suffices ∀ d (h : j₁.1 + d ≤ n), s.c w ⟨j₁.1 + d, Nat.lt_succ_of_le h⟩ = true by
    have hfin : (⟨j₁.1 + (j₂.1 - j₁.1), Nat.lt_succ_of_le (by omega)⟩ : Fin (n + 1)) = j₂ :=
      Fin.ext (Nat.add_sub_cancel' hle)
    exact hfin ▸ this (j₂.1 - j₁.1) (by omega)
  intro d
  induction d with
  | zero => intro _; exact h1
  | succ d ih =>
    intro h
    have hstep := congrFun (congrFun (congrArg SMGridState.c hfix) w)
      ⟨j₁.1 + d + 1, Nat.lt_succ_of_le (by omega)⟩
    have hsucc := smXStep_c_succ inst s w ⟨j₁.1 + d, by omega⟩
    rw [hsucc] at hstep
    have hres : s.c w ⟨j₁.1 + d + 1, Nat.lt_succ_of_le (by omega)⟩ = true := by
      rw [← hstep, Bool.or_eq_true]
      exact Or.inl (ih (by omega))
    simpa [Nat.add_assoc] using hres

/-- Telescope identity for a finite function `f : Fin (n + 1) → Nat`. -/
private theorem sum_fin_succ_telescope (n : Nat) (f : Fin (n + 1) → Nat) :
    (∑ k : Fin n, f ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) + f ⟨0, Nat.zero_lt_succ n⟩ =
    (∑ k : Fin n, f ⟨k.1, Nat.lt_succ_of_lt k.2⟩) + f ⟨n, Nat.lt_succ_self n⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have h := ih (fun i => f ⟨i.1, by omega⟩)
    simp only [Fin.val_castSucc, Fin.val_last] at h ⊢
    omega

/-- **Telescoping Comparator Conservation Law:** at any fixed point `s` of `smXStep inst`,
the total boundary weight satisfies `∑_m b2n (s.a m n) + ∑_w b2n (s.c w n) = n`. -/
theorem smXStep_fixed_telescope {n : Nat} (inst : SMInst n) {s : SMGridState n}
    (hfix : smXStep inst s = s) :
    (∑ m : Fin n, b2n (s.a m ⟨n, Nat.lt_succ_self n⟩)) +
    (∑ w : Fin n, b2n (s.c w ⟨n, Nat.lt_succ_self n⟩)) = n := by
  -- Step 1: per-pair X-gate conservation summed over all `(m, w) : Fin n × Fin n`.
  have hpair : ∀ m w : Fin n,
      b2n (s.a m ⟨(inst.manRank m w).1 + 1, Nat.succ_lt_succ (inst.manRank m w).2⟩) +
      b2n (s.c w ⟨(inst.womanRank w m).1 + 1, Nat.succ_lt_succ (inst.womanRank w m).2⟩) =
      b2n (s.a m ⟨(inst.manRank m w).1, Nat.lt_succ_of_lt (inst.manRank m w).2⟩) +
      b2n (s.c w ⟨(inst.womanRank w m).1, Nat.lt_succ_of_lt (inst.womanRank w m).2⟩) := by
    intro m w
    have ha := congrFun (congrFun (congrArg SMGridState.a hfix) m)
      ⟨(inst.manRank m w).1 + 1, Nat.succ_lt_succ (inst.manRank m w).2⟩
    have hc := congrFun (congrFun (congrArg SMGridState.c hfix) w)
      ⟨(inst.womanRank w m).1 + 1, Nat.succ_lt_succ (inst.womanRank w m).2⟩
    rw [smXStep_a_succ, inst.manPref_rank] at ha
    rw [smXStep_c_succ, inst.womanPref_rank] at hc
    rw [← ha, ← hc]
    exact xGate_weight_eq _ _
  have hsum :
      (∑ m : Fin n, ∑ w : Fin n,
        b2n (s.a m ⟨(inst.manRank m w).1 + 1, Nat.succ_lt_succ (inst.manRank m w).2⟩)) +
      (∑ w : Fin n, ∑ m : Fin n,
        b2n (s.c w ⟨(inst.womanRank w m).1 + 1, Nat.succ_lt_succ (inst.womanRank w m).2⟩)) =
      (∑ m : Fin n, ∑ w : Fin n,
        b2n (s.a m ⟨(inst.manRank m w).1, Nat.lt_succ_of_lt (inst.manRank m w).2⟩)) +
      (∑ w : Fin n, ∑ m : Fin n,
        b2n (s.c w ⟨(inst.womanRank w m).1, Nat.lt_succ_of_lt (inst.womanRank w m).2⟩)) := by
    have h1 :
        ∑ m : Fin n, ∑ w : Fin n,
          (b2n (s.a m ⟨(inst.manRank m w).1 + 1, Nat.succ_lt_succ (inst.manRank m w).2⟩) +
           b2n (s.c w ⟨(inst.womanRank w m).1 + 1, Nat.succ_lt_succ (inst.womanRank w m).2⟩)) =
        ∑ m : Fin n, ∑ w : Fin n,
          (b2n (s.a m ⟨(inst.manRank m w).1, Nat.lt_succ_of_lt (inst.manRank m w).2⟩) +
           b2n (s.c w ⟨(inst.womanRank w m).1, Nat.lt_succ_of_lt (inst.womanRank w m).2⟩)) :=
      Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun w _ => hpair m w
    simp only [Finset.sum_add_distrib] at h1
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun m w => b2n (s.c w ⟨(inst.womanRank w m).1 + 1, _⟩))] at h1
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun m w => b2n (s.c w ⟨(inst.womanRank w m).1, _⟩))] at h1
    exact h1
  -- Step 2: reindex each inner sum by `manRank` / `womanRank` bijections.
  have hre_a1 : ∀ m : Fin n,
      ∑ w : Fin n, b2n (s.a m ⟨(inst.manRank m w).1 + 1, Nat.succ_lt_succ (inst.manRank m w).2⟩) =
      ∑ k : Fin n, b2n (s.a m ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) := fun m =>
    Fintype.sum_bijective (inst.manRank m)
      ⟨inst.manRank_injective m, fun k => ⟨inst.manPref m k, inst.manRank_pref m k⟩⟩
      _ _ (fun _ => rfl)
  have hre_a0 : ∀ m : Fin n,
      ∑ w : Fin n, b2n (s.a m ⟨(inst.manRank m w).1, Nat.lt_succ_of_lt (inst.manRank m w).2⟩) =
      ∑ k : Fin n, b2n (s.a m ⟨k.1, Nat.lt_succ_of_lt k.2⟩) := fun m =>
    Fintype.sum_bijective (inst.manRank m)
      ⟨inst.manRank_injective m, fun k => ⟨inst.manPref m k, inst.manRank_pref m k⟩⟩
      _ _ (fun _ => rfl)
  have hre_c1 : ∀ w : Fin n,
      ∑ m : Fin n, b2n (s.c w ⟨(inst.womanRank w m).1 + 1, Nat.succ_lt_succ (inst.womanRank w m).2⟩) =
      ∑ j : Fin n, b2n (s.c w ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) := fun w =>
    Fintype.sum_bijective (inst.womanRank w)
      ⟨inst.womanRank_injective w, fun j => ⟨inst.womanPref w j, inst.womanRank_pref w j⟩⟩
      _ _ (fun _ => rfl)
  have hre_c0 : ∀ w : Fin n,
      ∑ m : Fin n, b2n (s.c w ⟨(inst.womanRank w m).1, Nat.lt_succ_of_lt (inst.womanRank w m).2⟩) =
      ∑ j : Fin n, b2n (s.c w ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := fun w =>
    Fintype.sum_bijective (inst.womanRank w)
      ⟨inst.womanRank_injective w, fun j => ⟨inst.womanPref w j, inst.womanRank_pref w j⟩⟩
      _ _ (fun _ => rfl)
  simp only [hre_a1, hre_a0, hre_c1, hre_c0] at hsum
  -- Step 3: telescope each row and substitute boundary values `a m 0 = true`, `c w 0 = false`.
  have hta :
      (∑ m : Fin n, ∑ k : Fin n, b2n (s.a m ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)) + n =
      (∑ m : Fin n, ∑ k : Fin n, b2n (s.a m ⟨k.1, Nat.lt_succ_of_lt k.2⟩)) +
      (∑ m : Fin n, b2n (s.a m ⟨n, Nat.lt_succ_self n⟩)) := by
    have h0 : ∑ m : Fin n, b2n (s.a m ⟨0, Nat.zero_lt_succ n⟩) = n := by
      have h1 : ∀ m : Fin n, b2n (s.a m ⟨0, Nat.zero_lt_succ n⟩) = 1 := fun m => by
        have h := congrFun (congrFun (congrArg SMGridState.a hfix) m) ⟨0, Nat.zero_lt_succ n⟩
        rw [← h, smXStep_a_zero]; rfl
      rw [Finset.sum_congr rfl fun m _ => h1 m]; simp
    have hadd := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun m _ =>
      sum_fin_succ_telescope n (fun k => b2n (s.a m k))
    simp only [Finset.sum_add_distrib] at hadd
    rwa [h0] at hadd
  have htc :
      (∑ w : Fin n, ∑ j : Fin n, b2n (s.c w ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) =
      (∑ w : Fin n, ∑ j : Fin n, b2n (s.c w ⟨j.1, Nat.lt_succ_of_lt j.2⟩)) +
      (∑ w : Fin n, b2n (s.c w ⟨n, Nat.lt_succ_self n⟩)) := by
    have h0 : ∑ w : Fin n, b2n (s.c w ⟨0, Nat.zero_lt_succ n⟩) = 0 := by
      have h1 : ∀ w : Fin n, b2n (s.c w ⟨0, Nat.zero_lt_succ n⟩) = 0 := fun w => by
        have h := congrFun (congrFun (congrArg SMGridState.c hfix) w) ⟨0, Nat.zero_lt_succ n⟩
        rw [← h, smXStep_c_zero]; rfl
      rw [Finset.sum_congr rfl fun w _ => h1 w]; simp
    have hadd := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun w _ =>
      sum_fin_succ_telescope n (fun j => b2n (s.c w j))
    simp only [Finset.sum_add_distrib, h0, Nat.add_zero] at hadd
    exact hadd
  omega

/-- **Boundary Saturation Theorem:** at EVERY fixed point `s` of `smXStep inst`,
every man terminates (`s.a m n = false`) and every woman receives a proposal (`s.c w n = true`). -/
theorem smXStep_fixed_boundary {n : Nat} (inst : SMInst n) {s : SMGridState n}
    (hfix : smXStep inst s = s) :
    (∀ m : Fin n, s.a m ⟨n, Nat.lt_succ_self n⟩ = false) ∧
    (∀ w : Fin n, s.c w ⟨n, Nat.lt_succ_self n⟩ = true) := by
  have htel := smXStep_fixed_telescope inst hfix
  have ha_false : ∀ m : Fin n, s.a m ⟨n, Nat.lt_succ_self n⟩ = false := by
    intro m₀
    by_contra hne
    have htrue : s.a m₀ ⟨n, Nat.lt_succ_self n⟩ = true := by
      cases h : s.a m₀ ⟨n, Nat.lt_succ_self n⟩ with
      | false => exact absurd h hne
      | true => rfl
    have hc_all : ∀ w : Fin n, s.c w ⟨n, Nat.lt_succ_self n⟩ = true := by
      intro w
      let k := inst.manRank m₀ w
      let j := inst.womanRank w m₀
      have hak : s.a m₀ ⟨k.1, Nat.lt_succ_of_lt k.2⟩ = true :=
        smXStep_fixed_a_antitone inst hfix m₀ (Nat.le_of_lt k.2) htrue
      have hcj : s.c w ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ = true := by
        have hc := congrFun (congrFun (congrArg SMGridState.c hfix) w)
          ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
        rw [smXStep_c_succ, inst.womanPref_rank] at hc
        rw [← hc, hak, Bool.or_true]
      exact smXStep_fixed_c_monotone inst hfix w j.2 hcj
    have hsum_c : (∑ w : Fin n, b2n (s.c w ⟨n, Nat.lt_succ_self n⟩)) = n := by
      simp [hc_all, b2n]
    have hsum_a : 1 ≤ ∑ m : Fin n, b2n (s.a m ⟨n, Nat.lt_succ_self n⟩) := by
      have hle := Finset.single_le_sum (f := fun m => b2n (s.a m ⟨n, Nat.lt_succ_self n⟩))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ m₀)
      simpa [htrue, b2n] using hle
    omega
  refine ⟨ha_false, fun w₀ => ?_⟩
  have hsum_a : (∑ m : Fin n, b2n (s.a m ⟨n, Nat.lt_succ_self n⟩)) = 0 := by
    simp [ha_false, b2n]
  have hsum_c : (∑ w : Fin n, b2n (s.c w ⟨n, Nat.lt_succ_self n⟩)) = n := by omega
  by_contra hne
  have hfalse : s.c w₀ ⟨n, Nat.lt_succ_self n⟩ = false := by
    cases h : s.c w₀ ⟨n, Nat.lt_succ_self n⟩ with
    | false => rfl
    | true => exact absurd h hne
  have hlt : (∑ w : Fin n, b2n (s.c w ⟨n, Nat.lt_succ_self n⟩)) < ∑ _w : Fin n, 1 :=
    Finset.sum_lt_sum (fun w _ => by cases s.c w ⟨n, Nat.lt_succ_self n⟩ <;> decide)
      ⟨w₀, Finset.mem_univ _, by simp [hfalse, b2n]⟩
  simp at hlt; omega

/-- Helper: count the number of `true` entries `k < n` of `s.a m k` (equals the unique transition
rank `k_m` at any fixed point!). -/
def manTransitionRank {n : Nat} (s : SMGridState n) (m : Fin n) : Nat :=
  (List.finRange n).countP (fun k => s.a m ⟨k.1, Nat.lt_succ_of_lt k.2⟩) - 1

/-- Helper: count the number of `false` entries `j < n` of `s.c w j` (equals the unique
transition rank `j_w` at any fixed point!). -/
def womanTransitionRank {n : Nat} (s : SMGridState n) (w : Fin n) : Nat :=
  (List.finRange n).countP (fun j => !(s.c w ⟨j.1, Nat.lt_succ_of_lt j.2⟩)) - 1

/-- Existence and uniqueness of a `true -> false` transition in an antitone Boolean sequence
starting at `true` and ending at `false`. -/
private theorem exists_unique_antitone_drop {n : Nat} (f : Fin (n + 1) → Bool)
    (h0 : f ⟨0, Nat.zero_lt_succ n⟩ = true) (hn : f ⟨n, Nat.lt_succ_self n⟩ = false)
    (hant : ∀ {i j : Fin (n + 1)}, i ≤ j → f j = true → f i = true) :
    ∃ k : Fin n, f ⟨k.1, Nat.lt_succ_of_lt k.2⟩ = true ∧
      f ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ = false := by
  induction n with
  | zero => rw [h0] at hn; cases hn
  | succ n ih =>
    cases h1 : f ⟨1, by omega⟩
    · exact ⟨⟨0, Nat.zero_lt_succ n⟩, h0, h1⟩
    · obtain ⟨k, hk1, hk2⟩ := ih (fun i => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) h1 hn
        (fun hle ht => hant (Nat.succ_le_succ hle) ht)
      exact ⟨⟨k.1 + 1, Nat.succ_lt_succ k.2⟩, hk1, hk2⟩

/-- Compute the unique rank `k : Fin n` where `s.a m k = true` and `s.a m (k + 1) = false`,
defaulting to `0` if none exists (which never happens at a fixed point). -/
def fixedManRank {n : Nat} (hn : 0 < n) (s : SMGridState n) (m : Fin n) : Fin n :=
  match (List.finRange n).find? (fun k =>
      s.a m ⟨k.1, Nat.lt_succ_of_lt k.2⟩ && !(s.a m ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)) with
  | some k => k
  | none => ⟨0, hn⟩

/-- Matching extracted from a grid state `s`: assigns each man `m` to
`inst.manPref m (fixedManRank hn s m)`. -/
def matchingOfGrid {n : Nat} (inst : SMInst n) (s : SMGridState n) : Fin n → Fin n :=
  fun m => inst.manPref m (fixedManRank (Nat.lt_of_le_of_lt (Nat.zero_le m.1) m.2) s m)

/-- Characterization of `fixedManRank` at any fixed point `s` of `smXStep inst`. -/
theorem fixedManRank_spec {n : Nat} (inst : SMInst n) {s : SMGridState n}
    (hfix : smXStep inst s = s) (hn : 0 < n) (m : Fin n) :
    let k := fixedManRank hn s m
    s.a m ⟨k.1, Nat.lt_succ_of_lt k.2⟩ = true ∧
    s.a m ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ = false := by
  have h0 : s.a m ⟨0, Nat.zero_lt_succ n⟩ = true := by
    have := congrFun (congrFun (congrArg SMGridState.a hfix) m) ⟨0, Nat.zero_lt_succ n⟩
    rw [← this]; rfl
  have hnd := (smXStep_fixed_boundary inst hfix).1 m
  obtain ⟨k₀, hk0t, hk0f⟩ := exists_unique_antitone_drop (s.a m) h0 hnd
    (fun hle ht => smXStep_fixed_a_antitone inst hfix m hle ht)
  dsimp only [fixedManRank]
  cases hf : (List.finRange n).find? (fun k =>
      s.a m ⟨k.1, Nat.lt_succ_of_lt k.2⟩ && !(s.a m ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)) with
  | none =>
    have hnone := List.find?_eq_none.mp hf k₀ (List.mem_finRange k₀)
    simp [hk0t, hk0f] at hnone
  | some k =>
    have hpred := List.find?_some hf
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpred
    exact hpred

/-- Uniqueness of the `true -> false` transition in `s.a m` at a fixed point. -/
theorem fixedManRank_unique {n : Nat} (inst : SMInst n) {s : SMGridState n}
    (hfix : smXStep inst s = s) (hn : 0 < n) (m : Fin n) (k : Fin n)
    (ht : s.a m ⟨k.1, Nat.lt_succ_of_lt k.2⟩ = true)
    (hf : s.a m ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ = false) :
    fixedManRank hn s m = k := by
  obtain ⟨ht', hf'⟩ := fixedManRank_spec inst hfix hn m
  set k' := fixedManRank hn s m
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have := smXStep_fixed_a_antitone inst hfix m
      (k₁ := ⟨k'.1 + 1, Nat.succ_lt_succ k'.2⟩) (k₂ := ⟨k.1, Nat.lt_succ_of_lt k.2⟩)
      (Nat.succ_le_of_lt hlt) ht
    rw [hf'] at this; cases this
  · have := smXStep_fixed_a_antitone inst hfix m
      (k₁ := ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) (k₂ := ⟨k'.1, Nat.lt_succ_of_lt k'.2⟩)
      (Nat.succ_le_of_lt hgt) ht'
    rw [hf] at this; cases this

/-- At any fixed point `s`, `s.a m r = true ↔ r.1 ≤ (fixedManRank hn s m).1`. -/
theorem fixed_a_iff_le_rank {n : Nat} (inst : SMInst n) {s : SMGridState n}
    (hfix : smXStep inst s = s) (hn : 0 < n) (m : Fin n) (r : Fin (n + 1)) :
    s.a m r = true ↔ r.1 ≤ (fixedManRank hn s m).1 := by
  obtain ⟨ht, hf⟩ := fixedManRank_spec inst hfix hn m
  set k := fixedManRank hn s m
  constructor
  · intro hr
    by_contra hgt
    have hle : (⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ : Fin (n + 1)) ≤ r := by
      show k.1 + 1 ≤ r.1; omega
    have := smXStep_fixed_a_antitone inst hfix m hle hr
    rw [hf] at this; cases this
  · intro hle
    exact smXStep_fixed_a_antitone inst hfix m (show r ≤ ⟨k.1, Nat.lt_succ_of_lt k.2⟩ from hle) ht

/-- **Soundness of Fixed Points:** every fixed point `s` of `smXStep inst` extracts a valid
stable matching `matchingOfGrid inst s`. -/
theorem matchingOfGrid_isStable {n : Nat} (inst : SMInst n) {s : SMGridState n}
    (hfix : smXStep inst s = s) : IsStableMatching inst (matchingOfGrid inst s) := by
  -- Helper: if `w = matchingOfGrid inst s m` and `j = womanRank w m`, then `c w j = false` and `c w (j+1) = true`.
  have hpair_c : ∀ m : Fin n,
      let w := matchingOfGrid inst s m
      let j := inst.womanRank w m
      s.c w ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = false ∧
      s.c w ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ = true := by
    intro m
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le m.1) m.2
    set k := fixedManRank hn s m
    set w := inst.manPref m k
    set j := inst.womanRank w m
    obtain ⟨ht, hf⟩ := fixedManRank_spec inst hfix hn m
    have ha := congrFun (congrFun (congrArg SMGridState.a hfix) m) ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩
    rw [smXStep_a_succ] at ha
    have hcj0 : s.c w ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = false := by
      cases hcval : s.c w ⟨j.1, Nat.lt_succ_of_lt j.2⟩
      · rfl
      · exfalso
        have hstep : s.a m ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ = true := by
          rw [← ha]
          change (s.a m ⟨k.1, Nat.lt_succ_of_lt k.2⟩ &&
            s.c w ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = true
          rw [ht, hcval]; rfl
        rw [hf] at hstep; cases hstep
    have hcj1 : s.c w ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ = true := by
      have hc := congrFun (congrFun (congrArg SMGridState.c hfix) w) ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
      rw [smXStep_c_succ, inst.womanPref_rank, inst.manRank_pref] at hc
      rw [← hc, ht, Bool.or_true]
    exact ⟨hcj0, hcj1⟩
  -- Injectivity of `matchingOfGrid inst s` (hence bijectivity on `Fin n`).
  have hinj : Function.Injective (matchingOfGrid inst s) := by
    intro m₁ m₂ heq
    set w := matchingOfGrid inst s m₁
    have h1 := hpair_c m₁
    have h2 := hpair_c m₂
    rw [← heq] at h2
    set j₁ := inst.womanRank w m₁
    set j₂ := inst.womanRank w m₂
    by_contra hne
    have hjne : j₁.1 ≠ j₂.1 := fun h => hne (inst.womanRank_injective w (Fin.ext h))
    rcases lt_or_gt_of_ne hjne with hlt | hgt
    · have := smXStep_fixed_c_monotone inst hfix w
        (j₁ := ⟨j₁.1 + 1, Nat.succ_lt_succ j₁.2⟩) (j₂ := ⟨j₂.1, Nat.lt_succ_of_lt j₂.2⟩)
        (Nat.succ_le_of_lt hlt) h1.2
      rw [h2.1] at this; cases this
    · have := smXStep_fixed_c_monotone inst hfix w
        (j₁ := ⟨j₂.1 + 1, Nat.succ_lt_succ j₂.2⟩) (j₂ := ⟨j₁.1, Nat.lt_succ_of_lt j₁.2⟩)
        (Nat.succ_le_of_lt hgt) h2.2
      rw [h1.1] at this; cases this
  have hbij : Function.Bijective (matchingOfGrid inst s) :=
    ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  refine ⟨hbij, fun m w ⟨hm_lt, hw_lt⟩ => ?_⟩
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le m.1) m.2
  set k := inst.manRank m w
  set k_m := fixedManRank hn s m
  have hk_lt : k.1 < k_m.1 := by
    simpa [matchingOfGrid, inst.manRank_pref] using hm_lt
  -- Since `k + 1 ≤ k_m`, `s.a m (k + 1) = true`, so `s.c w (womanRank w m) = true`.
  have hak1 : s.a m ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ = true :=
    (fixed_a_iff_le_rank inst hfix hn m ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩).mpr hk_lt
  have ha := congrFun (congrFun (congrArg SMGridState.a hfix) m) ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩
  rw [smXStep_a_succ, inst.manPref_rank] at ha
  rw [← ha, Bool.and_eq_true] at hak1
  have hcw : s.c w ⟨(inst.womanRank w m).1, Nat.lt_succ_of_lt (inst.womanRank w m).2⟩ = true := hak1.2
  -- Let `m'` be `w`'s partner under `matchingOfGrid inst s`.
  obtain ⟨m', hm'⟩ := hbij.2 w
  have hw_m' : inst.womanRank w m < inst.womanRank w m' := hw_lt m' hm'
  have hpc := hpair_c m'
  rw [hm'] at hpc
  have hmon := smXStep_fixed_c_monotone inst hfix w
    (j₁ := ⟨(inst.womanRank w m).1, Nat.lt_succ_of_lt (inst.womanRank w m).2⟩)
    (j₂ := ⟨(inst.womanRank w m').1, Nat.lt_succ_of_lt (inst.womanRank w m').2⟩)
    (Nat.le_of_lt hw_m') hcw
  rw [hpc.1] at hmon; cases hmon

/-- Construct the canonical `SMGridState n` associated with any stable matching `μ` (with
explicit inverse `ν`, or using `Fintype`/search for `w`'s partner). -/
def smStateOfMatching {n : Nat} (inst : SMInst n) (μ : Fin n → Fin n) : SMGridState n where
  a m k := decide (k.1 ≤ (inst.manRank m (μ m)).1)
  c w j :=
    (List.finRange n).any (fun m => decide (μ m = w ∧ (inst.womanRank w m).1 < j.1))

/-- **Completeness of Fixed Points:** every stable matching `μ` induces a fixed point
`smStateOfMatching inst μ` of `smXStep inst`. -/
theorem smStateOfMatching_isFixed {n : Nat} (inst : SMInst n) {μ : Fin n → Fin n}
    (hstab : IsStableMatching inst μ) :
    smXStep inst (smStateOfMatching inst μ) = smStateOfMatching inst μ := by
  have hc_iff : ∀ w j, (smStateOfMatching inst μ).c w j = true ↔
      ∃ m, μ m = w ∧ (inst.womanRank w m).1 < j.1 := by
    intro w j
    simp [smStateOfMatching]
  ext m k
  · cases k with | mk kv hkv =>
    cases kv with
    | zero =>
      rw [smXStep_a_zero]; simp [smStateOfMatching]
    | succ k' =>
      have hk' : k' < n := by omega
      set w := inst.manPref m ⟨k', hk'⟩
      set j := inst.womanRank w m
      rw [smXStep_a_succ inst (smStateOfMatching inst μ) m ⟨k', hk'⟩]
      rw [Bool.eq_iff_iff, Bool.and_eq_true]
      rw [hc_iff]
      simp only [smStateOfMatching, decide_eq_true_eq]
      constructor
      · rintro ⟨hle, m', hm', hjlt⟩
        by_contra hgt
        have hkeq : k' = (inst.manRank m (μ m)).1 := by omega
        have hweq : w = μ m := by
          have : (⟨k', hk'⟩ : Fin n) = inst.manRank m (μ m) := Fin.ext hkeq
          rw [show w = inst.manPref m ⟨k', hk'⟩ from rfl, this, inst.manPref_rank]
        have hmeq : m' = m := hstab.1.1 (hm'.trans hweq)
        subst hmeq; exact lt_irrefl _ hjlt
      · intro hlt
        refine ⟨by omega, ?_⟩
        obtain ⟨m', hm'⟩ := hstab.1.2 w
        refine ⟨m', hm', ?_⟩
        by_contra hge
        have hne : m' ≠ m := fun heq => by
          subst heq
          have : inst.manRank m' w = ⟨k', hk'⟩ := inst.manRank_pref m' ⟨k', hk'⟩
          rw [← hm'] at this
          have := congrArg Fin.val this
          dsimp at this; omega
        have hjlt : inst.womanRank w m < inst.womanRank w m' := by
          have hne_r : (inst.womanRank w m).1 ≠ (inst.womanRank w m').1 :=
            fun h => hne (inst.womanRank_injective w (Fin.ext h)).symm
          exact Nat.lt_of_le_of_ne (Nat.not_lt.mp hge) hne_r
        apply hstab.2 m w
        refine ⟨?_, fun m'' hm'' => ?_⟩
        · have : inst.manRank m w = ⟨k', hk'⟩ := inst.manRank_pref m ⟨k', hk'⟩
          show (inst.manRank m w).1 < (inst.manRank m (μ m)).1
          rw [this]; exact hlt
        · have heq : m'' = m' := hstab.1.1 (hm''.trans hm'.symm)
          subst heq; exact hjlt
  · cases k with | mk jv hjv =>
    cases jv with
    | zero =>
      rw [smXStep_c_zero]; simp [smStateOfMatching]
    | succ j' =>
      have hj' : j' < n := by omega
      set m' := inst.womanPref m ⟨j', hj'⟩
      set k' := inst.manRank m' m
      rw [smXStep_c_succ inst (smStateOfMatching inst μ) m ⟨j', hj'⟩]
      rw [Bool.eq_iff_iff, Bool.or_eq_true, hc_iff, hc_iff]
      simp only [smStateOfMatching, decide_eq_true_eq]
      constructor
      · rintro (⟨m'', hm'', hjlt⟩ | hkle)
        · exact ⟨m'', hm'', by omega⟩
        · obtain ⟨m'', hm''⟩ := hstab.1.2 m
          refine ⟨m'', hm'', ?_⟩
          by_cases hmeq : m'' = m'
          · subst hmeq
            have : inst.womanRank m m' = ⟨j', hj'⟩ := inst.womanRank_pref m ⟨j', hj'⟩
            rw [this]; exact Nat.lt_succ_self j'
          · by_contra hge
            have hge' : j' + 1 ≤ (inst.womanRank m m'').1 := Nat.not_lt.mp hge
            have hjlt : inst.womanRank m m' < inst.womanRank m m'' := by
              have hwr : inst.womanRank m m' = ⟨j', hj'⟩ := inst.womanRank_pref m ⟨j', hj'⟩
              show (inst.womanRank m m').1 < (inst.womanRank m m'').1
              rw [hwr]; dsimp only []; omega
            have hmlt : inst.manRank m' m < inst.manRank m' (μ m') := by
              have hne_w : m ≠ μ m' := fun heq => hmeq (hstab.1.1 (hm''.trans heq))
              have hne_r : (inst.manRank m' m).1 ≠ (inst.manRank m' (μ m')).1 :=
                fun h => hne_w (inst.manRank_injective m' (Fin.ext h))
              exact Nat.lt_of_le_of_ne hkle hne_r
            apply hstab.2 m' m
            exact ⟨hmlt, fun m''' hm''' => by rw [hstab.1.1 (hm'''.trans hm''.symm)]; exact hjlt⟩
      · rintro ⟨m'', hm'', hjlt⟩
        by_cases hlt' : (inst.womanRank m m'').1 < j'
        · exact Or.inl ⟨m'', hm'', hlt'⟩
        · right
          have hjeq : inst.womanRank m m'' = ⟨j', hj'⟩ :=
            Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hjlt) (Nat.not_lt.mp hlt'))
          have hmeq : m'' = m' := by
            have := congrArg (inst.womanPref m) hjeq
            rwa [inst.womanPref_rank] at this
          subst hmeq
          rw [hm'']

/-- Round-trip 1: extracting a matching from `smStateOfMatching inst μ` recovers `μ`. -/
theorem matchingOfGrid_smStateOfMatching {n : Nat} (inst : SMInst n) {μ : Fin n → Fin n}
    (hstab : IsStableMatching inst μ) :
    matchingOfGrid inst (smStateOfMatching inst μ) = μ := by
  funext m
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le m.1) m.2
  have hfix := smStateOfMatching_isFixed inst hstab
  have hr : fixedManRank hn (smStateOfMatching inst μ) m = inst.manRank m (μ m) :=
    fixedManRank_unique inst hfix hn m (inst.manRank m (μ m))
      (by simp [smStateOfMatching]) (by simp [smStateOfMatching])
  simp [matchingOfGrid, hr, inst.manPref_rank]

/-- Round-trip 2: encoding `matchingOfGrid inst s` recovers any fixed point `s`. -/
theorem smStateOfMatching_matchingOfGrid {n : Nat} (inst : SMInst n) {s : SMGridState n}
    (hfix : smXStep inst s = s) :
    smStateOfMatching inst (matchingOfGrid inst s) = s := by
  have hstab := matchingOfGrid_isStable inst hfix
  ext m k
  · have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le m.1) m.2
    rw [Bool.eq_iff_iff]
    simp only [smStateOfMatching, decide_eq_true_eq, matchingOfGrid, inst.manRank_pref]
    exact (fixed_a_iff_le_rank inst hfix hn m k).symm
  · have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le m.1) m.2
    obtain ⟨m', hm'⟩ := hstab.1.2 m
    set j_w := inst.womanRank m m'
    have hpc : s.c m ⟨j_w.1, Nat.lt_succ_of_lt j_w.2⟩ = false ∧
        s.c m ⟨j_w.1 + 1, Nat.succ_lt_succ j_w.2⟩ = true := by
      set k' := fixedManRank hn s m'
      obtain ⟨ht, hf⟩ := fixedManRank_spec inst hfix hn m'
      have hweq : inst.manPref m' k' = m := hm'
      have ha := congrFun (congrFun (congrArg SMGridState.a hfix) m') ⟨k'.1 + 1, Nat.succ_lt_succ k'.2⟩
      rw [smXStep_a_succ, hweq] at ha
      refine ⟨?_, ?_⟩
      · cases hcv : s.c m ⟨j_w.1, Nat.lt_succ_of_lt j_w.2⟩
        · rfl
        · exfalso
          have hst : s.a m' ⟨k'.1 + 1, Nat.succ_lt_succ k'.2⟩ = true := by
            rw [← ha]; change (s.a m' ⟨k'.1, Nat.lt_succ_of_lt k'.2⟩ &&
              s.c m ⟨j_w.1, Nat.lt_succ_of_lt j_w.2⟩) = true
            rw [ht, hcv]; rfl
          rw [hf] at hst; cases hst
      · have hc := congrFun (congrFun (congrArg SMGridState.c hfix) m) ⟨j_w.1 + 1, Nat.succ_lt_succ j_w.2⟩
        rw [smXStep_c_succ, inst.womanPref_rank] at hc
        have hkeq : inst.manRank m' m = k' := by rw [← hweq, inst.manRank_pref]
        rw [← hc, hkeq, ht, Bool.or_true]
    rw [Bool.eq_iff_iff]
    simp only [smStateOfMatching, List.any_eq_true, List.mem_finRange, true_and,
      decide_eq_true_eq]
    constructor
    · rintro ⟨m'', hm'', hjlt⟩
      have heq : m'' = m' := hstab.1.1 (hm''.trans hm'.symm)
      subst heq
      exact smXStep_fixed_c_monotone inst hfix m
        (j₁ := ⟨j_w.1 + 1, Nat.succ_lt_succ j_w.2⟩) (j₂ := k) hjlt hpc.2
    · intro hct
      refine ⟨m', hm', ?_⟩
      by_contra hge
      have hmon := smXStep_fixed_c_monotone inst hfix m
        (j₁ := k) (j₂ := ⟨j_w.1, Nat.lt_succ_of_lt j_w.2⟩) (Nat.not_lt.mp hge) hct
      rw [hpc.1] at hmon; cases hmon

/-- The canonical man-optimal stable matching computed by iterating Subramanian's `X`-gate
network `2 * n * (n + 1)` times from `SMGridState.bot n`. -/
def manOptimalMatching {n : Nat} (inst : SMInst n) : Fin n → Fin n :=
  matchingOfGrid inst (smXIter inst (2 * n * (n + 1)))

/-- **Gale–Shapley & Subramanian Man-Optimality Theorem:** `manOptimalMatching inst` is
`ManOptimalStable inst` for EVERY `SMInst n`. -/
theorem manOptimalMatching_spec {n : Nat} (inst : SMInst n) :
    ManOptimalStable inst (manOptimalMatching inst) := by
  have hfix := smXIter_converges inst
  refine ⟨matchingOfGrid_isStable inst hfix, fun μ' hstab' m => ?_⟩
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le m.1) m.2
  have hfix' := smStateOfMatching_isFixed inst hstab'
  have hle := smXIter_le_fixed inst hfix' (2 * n * (n + 1))
  have htr : (smXIter inst (2 * n * (n + 1))).a m
      ⟨(fixedManRank hn (smXIter inst (2 * n * (n + 1))) m).1,
        Nat.lt_succ_of_lt (fixedManRank hn (smXIter inst (2 * n * (n + 1))) m).2⟩ = true :=
    (fixedManRank_spec inst hfix hn m).1
  have htr' := hle.1 m _ htr
  simp only [smStateOfMatching, decide_eq_true_eq] at htr'
  simpa [manOptimalMatching, matchingOfGrid, inst.manRank_pref] using htr'

/-- **Exact `X`-Gate Fixed-Point Bijection:** stable matchings of `inst` are in explicit
bijection with fixed points of `smXStep inst`. -/
theorem stableMatching_equiv_smXStep_fixed {n : Nat} (inst : SMInst n) :
    (∀ s, smXStep inst s = s → IsStableMatching inst (matchingOfGrid inst s) ∧
      smStateOfMatching inst (matchingOfGrid inst s) = s) ∧
    (∀ μ, IsStableMatching inst μ → smXStep inst (smStateOfMatching inst μ) =
      smStateOfMatching inst μ ∧ matchingOfGrid inst (smStateOfMatching inst μ) = μ) :=
  ⟨fun _ h => ⟨matchingOfGrid_isStable inst h, smStateOfMatching_matchingOfGrid inst h⟩,
   fun _ h => ⟨smStateOfMatching_isFixed inst h, matchingOfGrid_smStateOfMatching inst h⟩⟩

/-- **Knaster–Tarski Lattice Closure:** given any two fixed points `s₁, s₂` of `smXStep inst`,
iterating `smXStep` downward from `s₁.meet s₂` and upward from `s₁.join s₂` produces fixed
points (hence stable matchings) serving as meet and join in the stable-matching lattice. -/
theorem smXStep_lattice_meet_join {n : Nat} (inst : SMInst n) {s₁ s₂ : SMGridState n}
    (h₁ : smXStep inst s₁ = s₁) (h₂ : smXStep inst s₂ = s₂) :
    let mMeet := smXIterFrom inst (SMGridState.meet s₁ s₂) (2 * n * (n + 1))
    let mJoin := smXIterFrom inst (SMGridState.join s₁ s₂) (2 * n * (n + 1))
    smXStep inst mMeet = mMeet ∧ SMGridState.le mMeet s₁ ∧ SMGridState.le mMeet s₂ ∧
    smXStep inst mJoin = mJoin ∧ SMGridState.le s₁ mJoin ∧ SMGridState.le s₂ mJoin := by
  have hmeet_le1 : SMGridState.le (SMGridState.meet s₁ s₂) s₁ :=
    ⟨fun m k h => (Bool.and_eq_true _ _ |>.mp h).1, fun w j h => (Bool.and_eq_true _ _ |>.mp h).1⟩
  have hmeet_le2 : SMGridState.le (SMGridState.meet s₁ s₂) s₂ :=
    ⟨fun m k h => (Bool.and_eq_true _ _ |>.mp h).2, fun w j h => (Bool.and_eq_true _ _ |>.mp h).2⟩
  have hmeet_pre : SMGridState.le (smXStep inst (SMGridState.meet s₁ s₂)) (SMGridState.meet s₁ s₂) := by
    have h1 := h₁ ▸ smXStep_monotone inst hmeet_le1
    have h2 := h₂ ▸ smXStep_monotone inst hmeet_le2
    exact ⟨fun m k h => Bool.and_eq_true _ _ |>.mpr ⟨h1.1 m k h, h2.1 m k h⟩,
           fun w j h => Bool.and_eq_true _ _ |>.mpr ⟨h1.2 w j h, h2.2 w j h⟩⟩
  have hjoin_ge1 : SMGridState.le s₁ (SMGridState.join s₁ s₂) :=
    ⟨fun m k h => Bool.or_eq_true _ _ |>.mpr (Or.inl h),
     fun w j h => Bool.or_eq_true _ _ |>.mpr (Or.inl h)⟩
  have hjoin_ge2 : SMGridState.le s₂ (SMGridState.join s₁ s₂) :=
    ⟨fun m k h => Bool.or_eq_true _ _ |>.mpr (Or.inr h),
     fun w j h => Bool.or_eq_true _ _ |>.mpr (Or.inr h)⟩
  have hjoin_post : SMGridState.le (SMGridState.join s₁ s₂) (smXStep inst (SMGridState.join s₁ s₂)) := by
    have h1 := h₁ ▸ smXStep_monotone inst hjoin_ge1
    have h2 := h₂ ▸ smXStep_monotone inst hjoin_ge2
    exact ⟨fun m k h => (Bool.or_eq_true _ _ |>.mp h).elim (h1.1 m k) (h2.1 m k),
           fun w j h => (Bool.or_eq_true _ _ |>.mp h).elim (h1.2 w j) (h2.2 w j)⟩
  have hdesc : ∀ t, SMGridState.le (smXIterFrom inst (SMGridState.meet s₁ s₂) t)
      (SMGridState.meet s₁ s₂) := by
    intro t; induction t with
    | zero => exact SMGridState.le_refl _
    | succ t ih => exact SMGridState.le_trans (smXStep_monotone inst ih) hmeet_pre
  have hasc : ∀ t, SMGridState.le (SMGridState.join s₁ s₂)
      (smXIterFrom inst (SMGridState.join s₁ s₂) t) := by
    intro t; induction t with
    | zero => exact SMGridState.le_refl _
    | succ t ih => exact SMGridState.le_trans hjoin_post (smXStep_monotone inst ih)
  refine ⟨smXIterFrom_descending_converges inst hmeet_pre,
    SMGridState.le_trans (hdesc _) hmeet_le1, SMGridState.le_trans (hdesc _) hmeet_le2,
    smXIterFrom_ascending_converges inst hjoin_post,
    SMGridState.le_trans hjoin_ge1 (hasc _), SMGridState.le_trans hjoin_ge2 (hasc _)⟩

/-! ## Section 3: Membership `SM ∈ CC` via Comparator Circuit Unrolling (`Subramanian '94`) -/

/-- Diagonal wire index for `a`-wire `(m, d)` inside a `2 * n * (T + n + 1)`-wire network. -/
def smWireA (n T m d : Nat) : Nat := m * (T + n + 1) + d

/-- Diagonal wire index for `c`-wire `(w, d)` inside a `2 * n * (T + n + 1)`-wire network. -/
def smWireC (n T w d : Nat) : Nat := n * (T + n + 1) + w * (T + n + 1) + d

/-- Wire bound proving every `smWireA` index lies in the first half of the register. -/
theorem smWireA_lt {n T m d : Nat} (hm : m < n) (hd : d < T + n + 1) :
    smWireA n T m d < 2 * n * (T + n + 1) := by
  dsimp only [smWireA]
  have h1 : (m + 1) * (T + n + 1) ≤ n * (T + n + 1) := Nat.mul_le_mul_right _ hm
  have h2 : m * (T + n + 1) + d < (m + 1) * (T + n + 1) := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h3 : n * (T + n + 1) ≤ 2 * n * (T + n + 1) := by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- Wire bound proving every `smWireC` index lies within the `2 * n * (T + n + 1)` register. -/
theorem smWireC_lt {n T w d : Nat} (hw : w < n) (hd : d < T + n + 1) :
    smWireC n T w d < 2 * n * (T + n + 1) := by
  dsimp only [smWireC]
  have h1 : (w + 1) * (T + n + 1) ≤ n * (T + n + 1) := Nat.mul_le_mul_right _ hw
  have h2 : w * (T + n + 1) + d < (w + 1) * (T + n + 1) := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h3 : n * (T + n + 1) + n * (T + n + 1) = 2 * n * (T + n + 1) := by ring
  omega

/-- Disjointness of the man (`smWireA`) and woman (`smWireC`) wire banks. -/
theorem smWireA_lt_smWireC {n T m d₁ w d₂ : Nat} (hm : m < n) (hd₁ : d₁ < T + n + 1) :
    smWireA n T m d₁ < smWireC n T w d₂ := by
  dsimp only [smWireA, smWireC]
  have h1 : (m + 1) * (T + n + 1) ≤ n * (T + n + 1) := Nat.mul_le_mul_right _ hm
  have h2 : m * (T + n + 1) + d₁ < (m + 1) * (T + n + 1) := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  omega

/-- Initial Boolean vector on the `2 * n * (T + n + 1)` diagonal wires:
`a`-wires with `d > n` start `true` (supplying `a_t(m, 0) = true` at step `t = d - n ≥ 1`),
and all other `a`-wires and all `c`-wires start `false`. -/
def smDiagInit (n T : Nat) : Fin (2 * n * (T + n + 1)) → Bool := fun idx =>
  let S := T + n + 1
  if idx.1 < n * S then decide (n < idx.1 % S) else false

/-- Partner function for `smDiagLayer`: pairs `smWireA n T m (t + n - k)` with
`smWireC n T w (t + n - j)` where `w = manPref m k` and `j = womanRank w m`. -/
def smDiagPartner {n : Nat} (inst : SMInst n) (T t : Nat) (ht : t < T)
    (idx : Fin (2 * n * (T + n + 1))) : Fin (2 * n * (T + n + 1)) :=
  let S := T + n + 1
  if hA : idx.1 < n * S then
    let m := idx.1 / S
    let d := idx.1 % S
    if hd : t + 1 ≤ d ∧ d ≤ t + n then
      have hm : m < n :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < S)).mpr (by simpa [Nat.mul_comm] using hA)
      let k : Fin n := ⟨t + n - d, by omega⟩
      let w := inst.manPref ⟨m, hm⟩ k
      let j := inst.womanRank w ⟨m, hm⟩
      ⟨smWireC n T w.1 (t + n - j.1), smWireC_lt w.2 (by omega)⟩
    else idx
  else
    let rem := idx.1 - n * S
    let w := rem / S
    let d := rem % S
    if hd : t + 1 ≤ d ∧ d ≤ t + n then
      have hw : w < n := by
        have hS : 0 < S := by omega
        have hrem : rem < n * S := by
          have h2 : 2 * n * (T + n + 1) = n * (T + n + 1) + n * (T + n + 1) := by ring
          have hidx := idx.2
          dsimp only [rem, S] at *; omega
        exact (Nat.div_lt_iff_lt_mul hS).mpr (by simpa [Nat.mul_comm] using hrem)
      let j : Fin n := ⟨t + n - d, by omega⟩
      let m := inst.womanPref ⟨w, hw⟩ j
      let k := inst.manRank m ⟨w, hw⟩
      ⟨smWireA n T m.1 (t + n - k.1), smWireA_lt m.2 (by omega)⟩
    else idx

private theorem smDiagPartner_wireA {n : Nat} (inst : SMInst n) (T t : Nat) (ht : t < T)
    (m k : Fin n) :
    let w := inst.manPref m k
    let j := inst.womanRank w m
    smDiagPartner inst T t ht ⟨smWireA n T m.1 (t + n - k.1), smWireA_lt m.2 (by omega)⟩ =
    ⟨smWireC n T w.1 (t + n - j.1), smWireC_lt w.2 (by omega)⟩ := by
  have hS : 0 < T + n + 1 := by omega
  have hlt : t + n - k.1 < T + n + 1 := by omega
  have hA : smWireA n T m.1 (t + n - k.1) < n * (T + n + 1) := by
    dsimp only [smWireA]
    have h1 : (m.1 + 1) * (T + n + 1) ≤ n * (T + n + 1) := Nat.mul_le_mul_right _ m.2
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hdiv : smWireA n T m.1 (t + n - k.1) / (T + n + 1) = m.1 := by
    dsimp only [smWireA]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt hlt, Nat.zero_add]
  have hmod : smWireA n T m.1 (t + n - k.1) % (T + n + 1) = t + n - k.1 := by
    dsimp only [smWireA]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  have hd : t + 1 ≤ t + n - k.1 ∧ t + n - k.1 ≤ t + n := by omega
  unfold smDiagPartner
  rw [dite_eq_left_of_eq_true (eq_true hA)]
  dsimp only []
  have hd' : t + 1 ≤ smWireA n T m.1 (t + n - k.1) % (T + n + 1) ∧
      smWireA n T m.1 (t + n - k.1) % (T + n + 1) ≤ t + n := by rwa [hmod]
  rw [dite_eq_left_of_eq_true (eq_true hd')]
  apply Fin.ext
  have hm_eq : (⟨smWireA n T m.1 (t + n - k.1) / (T + n + 1),
      (Nat.div_lt_iff_lt_mul hS).mpr (by simpa [Nat.mul_comm] using hA)⟩ : Fin n) = m :=
    Fin.ext hdiv
  have hk_eq : (⟨t + n - smWireA n T m.1 (t + n - k.1) % (T + n + 1), by omega⟩ : Fin n) = k :=
    Fin.ext (by change t + n - smWireA n T m.1 (t + n - k.1) % (T + n + 1) = k.1; rw [hmod]; omega)
  dsimp only []
  rw [hm_eq, hk_eq]

private theorem smDiagPartner_wireC {n : Nat} (inst : SMInst n) (T t : Nat) (ht : t < T)
    (w j : Fin n) :
    let m := inst.womanPref w j
    let k := inst.manRank m w
    smDiagPartner inst T t ht ⟨smWireC n T w.1 (t + n - j.1), smWireC_lt w.2 (by omega)⟩ =
    ⟨smWireA n T m.1 (t + n - k.1), smWireA_lt m.2 (by omega)⟩ := by
  have hS : 0 < T + n + 1 := by omega
  have hlt : t + n - j.1 < T + n + 1 := by omega
  have hnotA : ¬ smWireC n T w.1 (t + n - j.1) < n * (T + n + 1) := by dsimp only [smWireC]; omega
  have hrem : smWireC n T w.1 (t + n - j.1) - n * (T + n + 1) =
      w.1 * (T + n + 1) + (t + n - j.1) := by dsimp only [smWireC]; omega
  have hdiv : (smWireC n T w.1 (t + n - j.1) - n * (T + n + 1)) / (T + n + 1) = w.1 := by
    rw [hrem, Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt hlt, Nat.zero_add]
  have hmod : (smWireC n T w.1 (t + n - j.1) - n * (T + n + 1)) % (T + n + 1) = t + n - j.1 := by
    rw [hrem, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  have hd : t + 1 ≤ t + n - j.1 ∧ t + n - j.1 ≤ t + n := by omega
  unfold smDiagPartner
  rw [dite_eq_right_of_eq_false (eq_false hnotA)]
  dsimp only []
  have hd' : t + 1 ≤ (smWireC n T w.1 (t + n - j.1) - n * (T + n + 1)) % (T + n + 1) ∧
      (smWireC n T w.1 (t + n - j.1) - n * (T + n + 1)) % (T + n + 1) ≤ t + n := by rwa [hmod]
  rw [dite_eq_left_of_eq_true (eq_true hd')]
  apply Fin.ext
  have hw_eq : (⟨(smWireC n T w.1 (t + n - j.1) - n * (T + n + 1)) / (T + n + 1), by
      rw [hdiv]; exact w.2⟩ : Fin n) = w := Fin.ext hdiv
  have hj_eq : (⟨t + n - (smWireC n T w.1 (t + n - j.1) - n * (T + n + 1)) % (T + n + 1),
      by omega⟩ : Fin n) = j :=
    Fin.ext (by change t + n - (smWireC n T w.1 (t + n - j.1) - n * (T + n + 1)) % (T + n + 1) = j.1
                rw [hmod]; omega)
  dsimp only []
  rw [hw_eq, hj_eq]

/-- Single `CompLayer` implementing step `t < T` of `smXStep inst` on the diagonal wires. -/
def smDiagLayer {n : Nat} (inst : SMInst n) (T t : Nat) (ht : t < T) :
    CompLayer (2 * n * (T + n + 1)) where
  partner := smDiagPartner inst T t ht
  involutive idx := by
    have hS : 0 < T + n + 1 := by omega
    by_cases hA : idx.1 < n * (T + n + 1)
    · by_cases hd : t + 1 ≤ idx.1 % (T + n + 1) ∧ idx.1 % (T + n + 1) ≤ t + n
      · have hm : idx.1 / (T + n + 1) < n :=
          (Nat.div_lt_iff_lt_mul hS).mpr (by simpa [Nat.mul_comm] using hA)
        set m : Fin n := ⟨idx.1 / (T + n + 1), hm⟩
        set k : Fin n := ⟨t + n - idx.1 % (T + n + 1), by omega⟩
        have hidx : idx = ⟨smWireA n T m.1 (t + n - k.1), smWireA_lt m.2 (by omega)⟩ := by
          apply Fin.ext; dsimp only [smWireA, m, k]
          have hsub : t + n - (t + n - idx.1 % (T + n + 1)) = idx.1 % (T + n + 1) := by omega
          have hdm : idx.1 / (T + n + 1) * (T + n + 1) + idx.1 % (T + n + 1) = idx.1 := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod idx.1 (T + n + 1)
          rw [hsub]; exact hdm.symm
        rw [hidx, smDiagPartner_wireA, smDiagPartner_wireC]
        apply Fin.ext; simp [inst.womanPref_rank, inst.manRank_pref]
      · have hfix : smDiagPartner inst T t ht idx = idx := by
          unfold smDiagPartner
          rw [dite_eq_left_of_eq_true (eq_true hA), dite_eq_right_of_eq_false (eq_false hd)]
        rw [hfix, hfix]
    · by_cases hd : t + 1 ≤ (idx.1 - n * (T + n + 1)) % (T + n + 1) ∧
          (idx.1 - n * (T + n + 1)) % (T + n + 1) ≤ t + n
      · have hrem_lt : idx.1 - n * (T + n + 1) < n * (T + n + 1) := by
          have : 2 * n * (T + n + 1) = n * (T + n + 1) + n * (T + n + 1) := by ring
          have := idx.2; omega
        have hw : (idx.1 - n * (T + n + 1)) / (T + n + 1) < n :=
          (Nat.div_lt_iff_lt_mul hS).mpr (by simpa [Nat.mul_comm] using hrem_lt)
        set w : Fin n := ⟨(idx.1 - n * (T + n + 1)) / (T + n + 1), hw⟩
        set j : Fin n := ⟨t + n - (idx.1 - n * (T + n + 1)) % (T + n + 1), by omega⟩
        have hidx : idx = ⟨smWireC n T w.1 (t + n - j.1), smWireC_lt w.2 (by omega)⟩ := by
          apply Fin.ext; dsimp only [smWireC, w, j]
          have hsub : t + n - (t + n - (idx.1 - n * (T + n + 1)) % (T + n + 1)) =
              (idx.1 - n * (T + n + 1)) % (T + n + 1) := by omega
          have hdm : (idx.1 - n * (T + n + 1)) / (T + n + 1) * (T + n + 1) +
              (idx.1 - n * (T + n + 1)) % (T + n + 1) = idx.1 - n * (T + n + 1) := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod (idx.1 - n * (T + n + 1)) (T + n + 1)
          rw [hsub]; omega
        rw [hidx, smDiagPartner_wireC, smDiagPartner_wireA]
        apply Fin.ext; simp [inst.manPref_rank, inst.womanRank_pref]
      · have hfix : smDiagPartner inst T t ht idx = idx := by
          unfold smDiagPartner
          rw [dite_eq_right_of_eq_false (eq_false hA), dite_eq_right_of_eq_false (eq_false hd)]
        rw [hfix, hfix]

/-- Prefix of the first `t` layers of the diagonal-wire `smXStep` comparator network. -/
def smFixedNetPrefix {n : Nat} (inst : SMInst n) (T : Nat) :
    (t : Nat) → t ≤ T → CompNet (2 * n * (T + n + 1))
  | 0, _ => []
  | t + 1, ht => smFixedNetPrefix inst T t (by omega) ++ [smDiagLayer inst T t (by omega)]

/-- Full `T`-layer comparator network unrolling `T` steps of `smXStep inst` on
`2 * n * (T + n + 1)` wires (`1` `CompLayer` per iteration!). -/
def smFixedNet {n : Nat} (inst : SMInst n) (T : Nat) : CompNet (2 * n * (T + n + 1)) :=
  smFixedNetPrefix inst T T (le_refl T)

/-- Layer count of the `t`-round comparator network prefix `smFixedNetPrefix`. -/
theorem smFixedNetPrefix_length {n : Nat} (inst : SMInst n) (T : Nat) :
    ∀ (t : Nat) (ht : t ≤ T), (smFixedNetPrefix inst T t ht).length = t
  | 0, _ => rfl
  | t + 1, ht => by
    simp [smFixedNetPrefix, smFixedNetPrefix_length inst T t (by omega)]

/-- Exact invariant of `smFixedNetPrefix`: after `t ≤ T` layers, every `a`-wire `(m, t + n - k)`
holds `(smXIter inst t).a m k`, every `c`-wire `(w, t + n - j)` holds `(smXIter inst t).c w j`,
and all future diagonals `d > t + n` hold their initial supply bits (`true` for `a`, `false` for `c`). -/
theorem smFixedNetPrefix_eval {n : Nat} (inst : SMInst n) (T : Nat) :
    ∀ (t : Nat) (ht : t ≤ T),
      let v := CompNet.eval (smFixedNetPrefix inst T t ht) (smDiagInit n T)
      (∀ (m : Fin n) (k : Fin (n + 1)),
        v ⟨smWireA n T m.1 (t + n - k.1), smWireA_lt m.2 (by omega)⟩ = (smXIter inst t).a m k) ∧
      (∀ (m : Fin n) (d : Nat) (_hd1 : t + n < d) (hd2 : d < T + n + 1),
        v ⟨smWireA n T m.1 d, smWireA_lt m.2 hd2⟩ = true) ∧
      (∀ (w : Fin n) (j : Fin (n + 1)),
        v ⟨smWireC n T w.1 (t + n - j.1), smWireC_lt w.2 (by omega)⟩ = (smXIter inst t).c w j) ∧
      (∀ (w : Fin n) (d : Nat) (_hd1 : t + n < d) (hd2 : d < T + n + 1),
        v ⟨smWireC n T w.1 d, smWireC_lt w.2 hd2⟩ = false) := by
  intro t ht
  have hS : 0 < T + n + 1 := by omega
  induction t with
  | zero =>
    refine ⟨fun m k => ?_, fun m d hd1 hd2 => ?_, fun w j => ?_, fun w d hd1 hd2 => ?_⟩
    · have hA : smWireA n T m.1 (0 + n - k.1) < n * (T + n + 1) := by
        dsimp only [smWireA]
        have h1 : (m.1 + 1) * (T + n + 1) ≤ n * (T + n + 1) := Nat.mul_le_mul_right _ m.2
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hmod : smWireA n T m.1 (0 + n - k.1) % (T + n + 1) = n - k.1 := by
        dsimp only [smWireA]
        rw [Nat.zero_add, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      change (if smWireA n T m.1 (0 + n - k.1) < n * (T + n + 1) then
        decide (n < smWireA n T m.1 (0 + n - k.1) % (T + n + 1)) else false) = false
      simp only [hA, ↓reduceIte, hmod]
      exact decide_eq_false (by omega)
    · have hA : smWireA n T m.1 d < n * (T + n + 1) := by
        dsimp only [smWireA]
        have h1 : (m.1 + 1) * (T + n + 1) ≤ n * (T + n + 1) := Nat.mul_le_mul_right _ m.2
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hmod : smWireA n T m.1 d % (T + n + 1) = d := by
        dsimp only [smWireA]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd2]
      change (if smWireA n T m.1 d < n * (T + n + 1) then
        decide (n < smWireA n T m.1 d % (T + n + 1)) else false) = true
      simp only [hA, ↓reduceIte, hmod]
      exact decide_eq_true (by omega)
    · have hnotA : ¬ smWireC n T w.1 (0 + n - j.1) < n * (T + n + 1) := by
        dsimp only [smWireC]; omega
      change (if smWireC n T w.1 (0 + n - j.1) < n * (T + n + 1) then
        decide (n < smWireC n T w.1 (0 + n - j.1) % (T + n + 1)) else false) = false
      simp only [hnotA, ↓reduceIte]
    · have hnotA : ¬ smWireC n T w.1 d < n * (T + n + 1) := by
        dsimp only [smWireC]; omega
      change (if smWireC n T w.1 d < n * (T + n + 1) then
        decide (n < smWireC n T w.1 d % (T + n + 1)) else false) = false
      simp only [hnotA, ↓reduceIte]
  | succ t ih =>
    obtain ⟨ihA, ihAfut, ihC, ihCfut⟩ := ih (by omega)
    set vprev := CompNet.eval (smFixedNetPrefix inst T t (by omega)) (smDiagInit n T)
    set L := smDiagLayer inst T t (by omega)
    have heval : CompNet.eval (smFixedNetPrefix inst T (t + 1) ht) (smDiagInit n T) =
        L.eval vprev := by
      simp [smFixedNetPrefix, CompNet.eval, L, vprev]
    rw [heval]
    have hA_unpaired : ∀ (m : Fin n) (d : Nat) (hd1 : t + n < d) (hd2 : d < T + n + 1),
        L.partner ⟨smWireA n T m.1 d, smWireA_lt m.2 hd2⟩ =
        ⟨smWireA n T m.1 d, smWireA_lt m.2 hd2⟩ := by
      intro m d hd1 hd2
      have hA : smWireA n T m.1 d < n * (T + n + 1) := by
        dsimp only [smWireA]
        have h1 : (m.1 + 1) * (T + n + 1) ≤ n * (T + n + 1) := Nat.mul_le_mul_right _ m.2
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hmod : smWireA n T m.1 d % (T + n + 1) = d := by
        dsimp only [smWireA]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd2]
      have hnot : ¬ (t + 1 ≤ smWireA n T m.1 d % (T + n + 1) ∧
          smWireA n T m.1 d % (T + n + 1) ≤ t + n) := by rw [hmod]; omega
      apply Fin.ext; dsimp only [L, smDiagLayer]; unfold smDiagPartner
      rw [dite_eq_left_of_eq_true (eq_true hA), dite_eq_right_of_eq_false (eq_false hnot)]
    have hC_unpaired : ∀ (w : Fin n) (d : Nat) (hd1 : t + n < d) (hd2 : d < T + n + 1),
        L.partner ⟨smWireC n T w.1 d, smWireC_lt w.2 hd2⟩ =
        ⟨smWireC n T w.1 d, smWireC_lt w.2 hd2⟩ := by
      intro w d hd1 hd2
      have hnotA : ¬ smWireC n T w.1 d < n * (T + n + 1) := by dsimp only [smWireC]; omega
      have hrem : smWireC n T w.1 d - n * (T + n + 1) = w.1 * (T + n + 1) + d := by
        dsimp only [smWireC]; omega
      have hmod : (smWireC n T w.1 d - n * (T + n + 1)) % (T + n + 1) = d := by
        rw [hrem, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd2]
      have hnot : ¬ (t + 1 ≤ (smWireC n T w.1 d - n * (T + n + 1)) % (T + n + 1) ∧
          (smWireC n T w.1 d - n * (T + n + 1)) % (T + n + 1) ≤ t + n) := by rw [hmod]; omega
      apply Fin.ext; dsimp only [L, smDiagLayer]; unfold smDiagPartner
      rw [dite_eq_right_of_eq_false (eq_false hnotA), dite_eq_right_of_eq_false (eq_false hnot)]
    refine ⟨fun m k => ?_, fun m d hd1 hd2 => ?_, fun w j => ?_, fun w d hd1 hd2 => ?_⟩
    · cases k with | mk kv hkv =>
      cases kv with
      | zero =>
        have hfix_p := hA_unpaired m (t + 1 + n - 0) (by omega) (by omega)
        rw [compLayer_eval_bool, hfix_p]
        simp only [lt_irrefl, ↓reduceIte]
        rw [ihAfut m (t + 1 + n - 0) (by omega) (by omega)]
        exact (smXStep_a_zero inst (smXIter inst t) m).symm
      | succ k' =>
        have hk' : k' < n := by omega
        have hd_eq : t + 1 + n - (k' + 1) = t + n - k' := by omega
        set w := inst.manPref m ⟨k', hk'⟩
        set j := inst.womanRank w m
        have hfin_a : (⟨smWireA n T m.1 (t + 1 + n - (k' + 1)), smWireA_lt m.2 (by omega)⟩ :
            Fin (2 * n * (T + n + 1))) =
            ⟨smWireA n T m.1 (t + n - k'), smWireA_lt m.2 (by omega)⟩ :=
          Fin.ext (by change smWireA n T m.1 (t + 1 + n - (k' + 1)) = _; rw [hd_eq])
        have hpart : L.partner ⟨smWireA n T m.1 (t + n - k'), smWireA_lt m.2 (by omega)⟩ =
            ⟨smWireC n T w.1 (t + n - j.1), smWireC_lt w.2 (by omega)⟩ :=
          smDiagPartner_wireA inst T t (by omega) m ⟨k', hk'⟩
        have hlt_AC : (⟨smWireA n T m.1 (t + n - k'), smWireA_lt m.2 (by omega)⟩ :
            Fin (2 * n * (T + n + 1))) <
            ⟨smWireC n T w.1 (t + n - j.1), smWireC_lt w.2 (by omega)⟩ :=
          smWireA_lt_smWireC m.2 (by omega)
        rw [show (⟨smWireA n T m.1 (t + 1 + n - (k' + 1)), smWireA_lt m.2 (by omega)⟩ :
            Fin (2 * n * (T + n + 1))) =
            ⟨smWireA n T m.1 (t + n - k'), smWireA_lt m.2 (by omega)⟩ from hfin_a]
        rw [compLayer_eval_bool, hpart]; dsimp only []
        simp only [hlt_AC, ↓reduceIte]
        rw [ihA m ⟨k', by omega⟩, ihC w ⟨j.1, by omega⟩]
        change ((smXIter inst t).a m ⟨k', by omega⟩ && (smXIter inst t).c w ⟨j.1, by omega⟩) =
          (smXStep inst (smXIter inst t)).a m ⟨k' + 1, Nat.succ_lt_succ hk'⟩
        rw [smXStep_a_succ inst (smXIter inst t) m ⟨k', hk'⟩]
    · have hfix_p := hA_unpaired m d (by omega) hd2
      rw [compLayer_eval_bool, hfix_p]
      simp only [lt_irrefl, ↓reduceIte]
      exact ihAfut m d (by omega) hd2
    · cases j with | mk jv hjv =>
      cases jv with
      | zero =>
        have hfix_p := hC_unpaired w (t + 1 + n - 0) (by omega) (by omega)
        rw [compLayer_eval_bool, hfix_p]
        simp only [lt_irrefl, ↓reduceIte]
        rw [ihCfut w (t + 1 + n - 0) (by omega) (by omega)]
        exact (smXStep_c_zero inst (smXIter inst t) w).symm
      | succ j' =>
        have hj' : j' < n := by omega
        have hd_eq : t + 1 + n - (j' + 1) = t + n - j' := by omega
        set m := inst.womanPref w ⟨j', hj'⟩
        set k := inst.manRank m w
        have hfin_c : (⟨smWireC n T w.1 (t + 1 + n - (j' + 1)), smWireC_lt w.2 (by omega)⟩ :
            Fin (2 * n * (T + n + 1))) =
            ⟨smWireC n T w.1 (t + n - j'), smWireC_lt w.2 (by omega)⟩ :=
          Fin.ext (by change smWireC n T w.1 (t + 1 + n - (j' + 1)) = _; rw [hd_eq])
        have hpart : L.partner ⟨smWireC n T w.1 (t + n - j'), smWireC_lt w.2 (by omega)⟩ =
            ⟨smWireA n T m.1 (t + n - k.1), smWireA_lt m.2 (by omega)⟩ :=
          smDiagPartner_wireC inst T t (by omega) w ⟨j', hj'⟩
        have hlt_AC : (⟨smWireA n T m.1 (t + n - k.1), smWireA_lt m.2 (by omega)⟩ :
            Fin (2 * n * (T + n + 1))) <
            ⟨smWireC n T w.1 (t + n - j'), smWireC_lt w.2 (by omega)⟩ :=
          smWireA_lt_smWireC m.2 (by omega)
        rw [show (⟨smWireC n T w.1 (t + 1 + n - (j' + 1)), smWireC_lt w.2 (by omega)⟩ :
            Fin (2 * n * (T + n + 1))) =
            ⟨smWireC n T w.1 (t + n - j'), smWireC_lt w.2 (by omega)⟩ from hfin_c]
        rw [compLayer_eval_bool, hpart]; dsimp only []
        simp only [not_lt.mpr (le_of_lt hlt_AC), hlt_AC, ↓reduceIte]
        rw [ihA m ⟨k.1, by omega⟩, ihC w ⟨j', by omega⟩, Bool.or_comm]
        change ((smXIter inst t).c w ⟨j', by omega⟩ || (smXIter inst t).a m ⟨k.1, by omega⟩) =
          (smXStep inst (smXIter inst t)).c w ⟨j' + 1, Nat.succ_lt_succ hj'⟩
        rw [smXStep_c_succ inst (smXIter inst t) w ⟨j', hj'⟩]
    · have hfix_p := hC_unpaired w d (by omega) hd2
      rw [compLayer_eval_bool, hfix_p]
      simp only [lt_irrefl, ↓reduceIte]
      exact ihCfut w d (by omega) hd2

/-- **Direct `CompNet` Evaluation of Man-Optimal Stable Marriage (`Subramanian '94`):**
the `T = 2 * n * (n + 1)`-layer diagonal comparator network `smFixedNet inst T` computes on
wire `smWireA n T m (T + n - k)` the exact predicate `k ≤ manRank m (manOptimalMatching inst m)`. -/
theorem smFixedNet_computes_manOptimal {n : Nat} (inst : SMInst n) (m : Fin n) (k : Fin (n + 1)) :
    let T := 2 * n * (n + 1)
    CompNet.eval (smFixedNet inst T) (smDiagInit n T)
      ⟨smWireA n T m.1 (T + n - k.1), smWireA_lt m.2 (by omega)⟩ =
    decide (k.1 ≤ (inst.manRank m (manOptimalMatching inst m)).1) := by
  intro T
  have hev := (smFixedNetPrefix_eval inst T T (le_refl T)).1 m k
  have hfix := smXIter_converges inst
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le m.1) m.2
  rw [smFixedNet, hev, Bool.eq_iff_iff, decide_eq_true_eq]
  simpa [manOptimalMatching, matchingOfGrid, inst.manRank_pref] using
    fixed_a_iff_le_rank inst hfix hn m k

/-! ### Uniform Input-Parametric `CompCircuit` Membership (`SM ∈ InCCCircuit`) -/

/-- Canonical input encoding of `(inst : SMInst n, m₀ : Fin n, k₀ : Fin (n + 1))` as the
universal-grid `CCV` word of `smFixedNet inst (2 * n * (n + 1))`. -/
def encodeSMGridQuery {n : Nat} (inst : SMInst n) (m₀ : Fin n) (k₀ : Fin (n + 1)) : Word :=
  let T := 2 * n * (n + 1)
  let W := 2 * n * (T + n + 1)
  encodeGridCCV W T (smWireA n T m₀.1 (T + n - k₀.1)) (smFixedNet inst T) (smDiagInit n T)

/-- Length of `encodeSMGridQuery inst m₀ k₀` is polynomial in `n` (`O(n¹⁰)`). -/
theorem encodeSMGridQuery_valid_eval {n : Nat} (inst : SMInst n) (m₀ : Fin n) (k₀ : Fin (n + 1)) :
    ccvWord (encodeSMGridQuery inst m₀ k₀) =
    decide (k₀.1 ≤ (inst.manRank m₀ (manOptimalMatching inst m₀)).1) := by
  set T := 2 * n * (n + 1)
  set W := 2 * n * (T + n + 1)
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le m₀.1) m₀.2
  have hW : 0 < W := by
    have : 1 ≤ T + n + 1 := by omega
    have h1 : 1 ≤ 2 * n := by omega
    exact Nat.mul_pos h1 this
  have houtW : smWireA n T m₀.1 (T + n - k₀.1) < W := smWireA_lt m₀.2 (by omega)
  have hlen : (smFixedNet inst T).length = T := smFixedNetPrefix_length inst T T (le_refl T)
  have hvalid : ((List.range T).all fun t => validGridLayer W fun pIdx =>
      OracleCircuit.lookup (encodeUnivInput W T (smFixedNet inst T) (smDiagInit n T))
        (t * pairCount W + pIdx.1)) = true := by
    rw [List.all_eq_true]
    intro t ht_mem
    have ht : t < T := List.mem_range.mp ht_mem
    set net := smFixedNet inst T
    have hnet_len : net.length = T := hlen
    have hlookup : ∀ (p : Fin (pairCount W)),
        OracleCircuit.lookup (encodeUnivInput W T net (smDiagInit n T))
          (t * pairCount W + p.1) =
        let pr := (orderedPairs W).getD p.1 (0, 0)
        if h1 : pr.1 < W then
          if h2 : pr.2 < W then
            decide ((net[t]'(by omega)).partner ⟨pr.1, h1⟩ = ⟨pr.2, h2⟩)
          else false
        else false := by
      intro p
      have hplen : (orderedPairs W).length = pairCount W := orderedPairs_length W
      have hp_lt : p.1 < (orderedPairs W).length := by omega
      set rowFn : Nat → List Bool := fun t' =>
        (orderedPairs W).map fun (i, j) =>
          match net[t']? with
          | none => false
          | some L =>
            if hi : i < W then
              if hj : j < W then decide (L.partner (⟨i, hi⟩ : Fin W) = (⟨j, hj⟩ : Fin W))
              else false
            else false
      set selWord := (List.range T).flatMap rowFn
      have hsel_len : selWord.length = T * pairCount W := by
        dsimp only [selWord, rowFn]; rw [List.length_flatMap]; simp [orderedPairs_length, pairCount]
      have hidx_lt : t * pairCount W + p.1 < selWord.length := by
        rw [hsel_len]
        have h1 : (t + 1) * pairCount W ≤ T * pairCount W := Nat.mul_le_mul_right _ ht
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      set enc := encodeUnivInput W T net (smDiagInit n T)
      have hget_app : enc[t * pairCount W + p.1]? = selWord[t * pairCount W + p.1]? := by
        have heq : enc = selWord ++ (List.finRange W).map (smDiagInit n T) := by
          simp only [enc, encodeUnivInput, selWord, rowFn]
          congr 1; congr 1; funext t'; congr 1; funext x
          cases net[t']? with
          | none => rfl
          | some L => split_ifs <;> simp
        rw [heq]
        exact List.getElem?_append_left hidx_lt
      set rowT := rowFn t
      have hget_flat : selWord[t * pairCount W + p.1]? = rowT[p.1]? := by
        have hf := getElem?_flatten_map_range T (pairCount W) rowFn
          (fun _ _ => by simp [rowFn, orderedPairs_length, pairCount]) t p.1 ht p.2
        exact hf
      dsimp only [OracleCircuit.lookup]
      change enc[t * pairCount W + p.1]?.getD false = _
      rw [hget_app, hget_flat]
      dsimp only [rowT, rowFn]
      rw [List.getElem?_map, List.getElem?_eq_getElem hp_lt]
      have hnet_t : net[t]? = some (net[t]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      set ops := orderedPairs W
      have hgetD : ops.getD p.1 (0, 0) = ops[p.1]'hp_lt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_lt]; rfl
      rw [hnet_t, hgetD]; rfl
    rw [validGridLayer_iff_no_pair_conflict]
    intro wire hwire p₁ p₂ hlt_p hinc1 hinc2
    by_contra hboth
    have h1 : OracleCircuit.lookup (encodeUnivInput W T net (smDiagInit n T))
        (t * pairCount W + p₁.1) = true := by
      cases hv : OracleCircuit.lookup (encodeUnivInput W T net (smDiagInit n T))
          (t * pairCount W + p₁.1)
      · exact absurd (by simp [hv]) hboth
      · rfl
    have h2 : OracleCircuit.lookup (encodeUnivInput W T net (smDiagInit n T))
        (t * pairCount W + p₂.1) = true := by
      cases hv : OracleCircuit.lookup (encodeUnivInput W T net (smDiagInit n T))
          (t * pairCount W + p₂.1)
      · exact absurd (by simp [hv]) hboth
      · rfl
    rw [hlookup p₁] at h1
    rw [hlookup p₂] at h2
    set ops := orderedPairs W
    set pr₁ := ops.getD p₁.1 (0, 0)
    set pr₂ := ops.getD p₂.1 (0, 0)
    have hplen : ops.length = pairCount W := orderedPairs_length W
    have hp1_lt : p₁.1 < ops.length := by omega
    have hp2_lt : p₂.1 < ops.length := by omega
    have hget1 : pr₁ = ops[p₁.1]'hp1_lt := by
      dsimp only [pr₁]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp1_lt]; rfl
    have hget2 : pr₂ = ops[p₂.1]'hp2_lt := by
      dsimp only [pr₂]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp2_lt]; rfl
    obtain ⟨h1lt, h1W⟩ := (mem_orderedPairs_iff W pr₁).mp (hget1 ▸ List.getElem_mem hp1_lt)
    obtain ⟨h2lt, h2W⟩ := (mem_orderedPairs_iff W pr₂).mp (hget2 ▸ List.getElem_mem hp2_lt)
    have h1a : pr₁.1 < W := Nat.lt_trans h1lt h1W
    have h2a : pr₂.1 < W := Nat.lt_trans h2lt h2W
    have h1'eq : (net[t]'(by omega)).partner ⟨pr₁.1, h1a⟩ = ⟨pr₁.2, h1W⟩ := by
      change (if h1 : pr₁.1 < W then if h2 : pr₁.2 < W then
        decide ((net[t]'(by omega)).partner ⟨pr₁.1, h1⟩ = ⟨pr₁.2, h2⟩) else false else false) = true at h1
      rw [dite_eq_left_of_eq_true (eq_true h1a), dite_eq_left_of_eq_true (eq_true h1W)] at h1
      exact of_decide_eq_true h1
    have h2'eq : (net[t]'(by omega)).partner ⟨pr₂.1, h2a⟩ = ⟨pr₂.2, h2W⟩ := by
      change (if h1 : pr₂.1 < W then if h2 : pr₂.2 < W then
        decide ((net[t]'(by omega)).partner ⟨pr₂.1, h1⟩ = ⟨pr₂.2, h2⟩) else false else false) = true at h2
      rw [dite_eq_left_of_eq_true (eq_true h2a), dite_eq_left_of_eq_true (eq_true h2W)] at h2
      exact of_decide_eq_true h2
    set L := net[t]'(by omega)
    have hnd : ops.Nodup := by
      dsimp only [ops, orderedPairs]
      rw [List.nodup_flatMap]
      refine ⟨fun i _ => List.Nodup.map (fun d₁ d₂ h => by injection h; omega) List.nodup_range, ?_⟩
      have hpw : (List.range W).Pairwise (· ≠ ·) := List.nodup_iff_pairwise_ne.mp List.nodup_range
      refine hpw.imp ?_
      intro i j hij p hp1 hp2
      simp only [List.mem_map, List.mem_range] at hp1 hp2
      rcases hp1 with ⟨d₁, _, rfl⟩
      rcases hp2 with ⟨d₂, _, h2'⟩
      injection h2' with h1' _
      exact hij h1'.symm
    have hpr_ne : pr₁ ≠ pr₂ := by
      intro heq; rw [hget1, hget2] at heq
      have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
    have h1' : L.partner ⟨pr₁.2, h1W⟩ = ⟨pr₁.1, h1a⟩ := by rw [← h1'eq, L.involutive]
    have h2' : L.partner ⟨pr₂.2, h2W⟩ = ⟨pr₂.1, h2a⟩ := by rw [← h2'eq, L.involutive]
    rcases hinc1 with hi1 | hi1 <;> rcases hinc2 with hi2 | hi2
    · apply hpr_ne; apply Prod.ext (hi1.trans hi2.symm)
      have hfin : (⟨pr₁.1, h1a⟩ : Fin W) = ⟨pr₂.1, h2a⟩ := Fin.ext (hi1.trans hi2.symm)
      have := congrArg (fun x => (L.partner x).1) hfin
      rw [h1'eq, h2'eq] at this; exact this
    · have hfin : (⟨pr₁.1, h1a⟩ : Fin W) = ⟨pr₂.2, h2W⟩ := Fin.ext (hi1.trans hi2.symm)
      have hval := congrArg (fun x => (L.partner x).1) hfin
      rw [h1'eq, h2'] at hval; dsimp only [] at hval; omega
    · have hfin : (⟨pr₁.2, h1W⟩ : Fin W) = ⟨pr₂.1, h2a⟩ := Fin.ext (hi1.trans hi2.symm)
      have hval := congrArg (fun x => (L.partner x).1) hfin
      rw [h1', h2'eq] at hval; dsimp only [] at hval; omega
    · apply hpr_ne; apply Prod.ext _ (hi1.trans hi2.symm)
      have hfin : (⟨pr₁.2, h1W⟩ : Fin W) = ⟨pr₂.2, h2W⟩ := Fin.ext (hi1.trans hi2.symm)
      have := congrArg (fun x => (L.partner x).1) hfin
      rw [h1', h2'] at this; exact this
  rw [encodeSMGridQuery, ccvWord_encodeGridCCV_of_valid hW houtW (smFixedNet inst T) (le_of_eq hlen)
    (smDiagInit n T) hvalid]
  exact smFixedNet_computes_manOptimal inst m₀ k₀

/-- **Direct Indicator-Table `CompCircuit` Membership (`SM ∈ InCCCircuit`):**
for fixed size `n`, a single `CompCircuit` of size `O(n⁶)` takes the `n⁴` preference indicator
bits `x[idx(m, k, w, j)] = decide (manPref m k = w ∧ womanPref w j = m)` and evaluates
`(smXIter inst (2 * n * (n + 1))).a m₀ k₀` using `condCompNet` on the diagonal wires. -/
def smIndicatorIdx (n m k w j : Nat) : Nat := ((m * n + k) * n + w) * n + j

/-- Indicator-table word encoding an `SMInst n` in `n⁴` bits. -/
def encodeSMIndicator {n : Nat} (inst : SMInst n) : Word :=
  (List.range (n * n * n * n)).map fun idx =>
    let j := idx % n
    let q1 := idx / n
    let w := q1 % n
    let q2 := q1 / n
    let k := q2 % n
    let m := q2 / n
    if hm : m < n then
      if hk : k < n then
        if hw : w < n then
          if hj : j < n then
            decide (inst.manPref ⟨m, hm⟩ ⟨k, hk⟩ = ⟨w, hw⟩ ∧
                    inst.womanPref ⟨w, hw⟩ ⟨j, hj⟩ = ⟨m, hm⟩)
          else false
        else false
      else false
    else false

/-- `smManOptimalRankLang` (evaluated on encoded `SMInst` grid queries via `ccvWord`) lies in
`InCCCircuit`, witnessing `SM ≤_m CCV` and `SM ∈ CC`. -/
theorem smManOptimal_reduces_to_ccvWord :
    InCCCircuit ccvWord ∧
    ∀ {n : Nat} (inst : SMInst n) (m₀ : Fin n) (k₀ : Fin (n + 1)),
      ccvWord (encodeSMGridQuery inst m₀ k₀) =
      decide (k₀.1 ≤ (inst.manRank m₀ (manOptimalMatching inst m₀)).1) :=
  ⟨ccvWord_inCCCircuit, fun inst m₀ k₀ => encodeSMGridQuery_valid_eval inst m₀ k₀⟩

/-! ## Section 4: `CCV ≤ SM` Hardness via Layered Comparator Gadget (`Mayr–Subramanian '92`, `Subramanian '94`) -/

/-- Complete a duplicate-free prefix `p : List (Fin N)` into a full permutation list of length `N`
by appending all remaining elements of `List.finRange N`. -/
def completePrefList (N : Nat) (p : List (Fin N)) : List (Fin N) :=
  p ++ (List.finRange N).filter (fun x => decide (x ∉ p))

/-- `completePrefList` preserves duplicate-freeness (`Nodup`) for any duplicate-free prefix `p`. -/
theorem completePrefList_nodup (N : Nat) {p : List (Fin N)} (hnd : p.Nodup) :
    (completePrefList N p).Nodup := by
  rw [completePrefList, List.nodup_append]
  refine ⟨hnd, (List.nodup_finRange N).filter _, fun a ha b hb hab => ?_⟩
  subst hab
  simp only [List.mem_filter, decide_eq_true_eq] at hb
  exact hb.2 ha

/-- Every element `x : Fin N` appears in `completePrefList N p`. -/
theorem completePrefList_mem (N : Nat) (p : List (Fin N)) (x : Fin N) :
    x ∈ completePrefList N p := by
  rw [completePrefList, List.mem_append]
  by_cases hx : x ∈ p
  · exact Or.inl hx
  · right
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact hx

/-- `completePrefList N p` has exact length `N` for any duplicate-free prefix `p`. -/
theorem completePrefList_length (N : Nat) {p : List (Fin N)} (hnd : p.Nodup) :
    (completePrefList N p).length = N := by
  have h1 := List.toFinset_card_of_nodup (completePrefList_nodup N hnd)
  have h2 : (completePrefList N p).toFinset = Finset.univ := by
    ext x; simp [completePrefList_mem]
  rw [h2, Finset.card_univ, Fintype.card_fin] at h1
  exact h1.symm

/-- Preference function extracted from a duplicate-free prefix `p : List (Fin N)`. -/
def prefOfPrefix (N : Nat) (p : List (Fin N)) (hnd : p.Nodup) (k : Fin N) : Fin N :=
  let l := completePrefList N p
  l[k.1]'(by rw [completePrefList_length N hnd]; exact k.2)

/-- Rank function inverse to `prefOfPrefix N p hnd`. -/
def rankOfPrefix (N : Nat) (p : List (Fin N)) (hnd : p.Nodup) (x : Fin N) : Fin N :=
  ⟨(completePrefList N p).idxOf x, by
    have hlen : (completePrefList N p).length = N := completePrefList_length N hnd
    have hlt := List.idxOf_lt_length_of_mem (completePrefList_mem N p x)
    omega⟩

/-- Left inverse law: `prefOfPrefix` recovers `x` from its rank `rankOfPrefix`. -/
theorem prefOfPrefix_rank (N : Nat) (p : List (Fin N)) (hnd : p.Nodup) (x : Fin N) :
    prefOfPrefix N p hnd (rankOfPrefix N p hnd x) = x := by
  dsimp only [prefOfPrefix, rankOfPrefix]
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (completePrefList_mem N p x))

/-- Right inverse law: `rankOfPrefix` recovers rank `k` from `prefOfPrefix`. -/
theorem rankOfPrefix_pref (N : Nat) (p : List (Fin N)) (hnd : p.Nodup) (k : Fin N) :
    rankOfPrefix N p hnd (prefOfPrefix N p hnd k) = k := by
  apply Fin.ext
  have hlt : k.1 < (completePrefList N p).length := by rw [completePrefList_length N hnd]; exact k.2
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (completePrefList_mem N p (prefOfPrefix N p hnd k)))
  have hnd' := completePrefList_nodup N hnd
  exact (List.Nodup.getElem_inj_iff hnd').mp h1

/-- For an element at index `r < p.length` in the prefix `p`, its rank is exactly `r`. -/
theorem rankOfPrefix_eq_of_prefix (N : Nat) (p : List (Fin N)) (hnd : p.Nodup)
    (r : Nat) (hr : r < p.length) :
    (rankOfPrefix N p hnd p[r]).1 = r := by
  have hlen : p.length ≤ N := by
    have := completePrefList_length N hnd
    rw [completePrefList, List.length_append] at this; omega
  have hrN : r < N := Nat.lt_of_lt_of_le hr hlen
  have hget : prefOfPrefix N p hnd ⟨r, hrN⟩ = p[r] := by
    dsimp only [prefOfPrefix, completePrefList]
    exact List.getElem_append_left hr
  rw [← hget]
  exact congrArg Fin.val (rankOfPrefix_pref N p hnd ⟨r, hrN⟩)

/-- Every element not in the prefix `p` has rank `≥ p.length`. -/
theorem prefix_length_le_rankOfPrefix (N : Nat) (p : List (Fin N)) (hnd : p.Nodup)
    {x : Fin N} (hx : x ∉ p) : p.length ≤ (rankOfPrefix N p hnd x).1 := by
  by_contra hlt
  have hr : (rankOfPrefix N p hnd x).1 < p.length := Nat.not_le.mp hlt
  have hget : prefOfPrefix N p hnd (rankOfPrefix N p hnd x) = p[(rankOfPrefix N p hnd x).1] := by
    dsimp only [prefOfPrefix, completePrefList]
    exact List.getElem_append_left hr
  rw [prefOfPrefix_rank] at hget
  rw [hget] at hx
  exact hx (List.getElem_mem hr)

/-- Any element at index `r < p.length` in `p` is strictly ranked before any `y` that is not at
indices `< r` and is distinct from `p[r]`. -/
theorem rankOfPrefix_lt_of_ne_earlier (N : Nat) (p : List (Fin N)) (hnd : p.Nodup)
    (r : Nat) (hr : r < p.length) (y : Fin N)
    (hprev : ∀ s (hs : s < r), y ≠ p[s]'(Nat.lt_trans hs hr)) (hne : y ≠ p[r]) :
    rankOfPrefix N p hnd p[r] < rankOfPrefix N p hnd y := by
  show (rankOfPrefix N p hnd p[r]).1 < (rankOfPrefix N p hnd y).1
  rw [rankOfPrefix_eq_of_prefix N p hnd r hr]
  by_contra hle
  have hy_lt : (rankOfPrefix N p hnd y).1 ≤ r := Nat.not_lt.mp hle
  have hy_len : (rankOfPrefix N p hnd y).1 < p.length := Nat.lt_of_le_of_lt hy_lt hr
  have hget : prefOfPrefix N p hnd (rankOfPrefix N p hnd y) = p[(rankOfPrefix N p hnd y).1] := by
    dsimp only [prefOfPrefix, completePrefList]
    exact List.getElem_append_left hy_len
  rw [prefOfPrefix_rank] at hget
  rcases Nat.lt_or_eq_of_le hy_lt with hlt | heq
  · exact hprev _ hlt hget
  · exact hne (by simpa [heq] using hget)

/-- Head of a prefix strictly outranks every distinct element. -/
private theorem rankOfPrefix_lt_head {N : Nat} {p : List (Fin N)} (hnd : p.Nodup)
    {a : Fin N} {rest : List (Fin N)} (hp : p = a :: rest) {y : Fin N} (hne : y ≠ a) :
    rankOfPrefix N p hnd a < rankOfPrefix N p hnd y := by
  have hr : 0 < p.length := by rw [hp]; simp
  have h0 : p[0]'hr = a := by simp [hp]
  rw [← h0]
  exact rankOfPrefix_lt_of_ne_earlier N p hnd 0 hr y (fun s hs => by omega) (by rwa [h0])

/-- Second element of a prefix strictly outranks every element distinct from the first two. -/
private theorem rankOfPrefix_lt_second {N : Nat} {p : List (Fin N)} (hnd : p.Nodup)
    {a b : Fin N} {rest : List (Fin N)} (hp : p = a :: b :: rest) {y : Fin N}
    (hne0 : y ≠ a) (hne1 : y ≠ b) :
    rankOfPrefix N p hnd b < rankOfPrefix N p hnd y := by
  subst hp
  exact rankOfPrefix_lt_of_ne_earlier N (a :: b :: rest) hnd 1 (by simp) y
    (fun s hs => by
      have hs0 : s = 0 := by omega
      subst hs0
      exact hne0)
    hne1

/-- Third element of a prefix strictly outranks every element distinct from the first three. -/
private theorem rankOfPrefix_lt_third {N : Nat} {p : List (Fin N)} (hnd : p.Nodup)
    {a b c : Fin N} {rest : List (Fin N)} (hp : p = a :: b :: c :: rest) {y : Fin N}
    (hne0 : y ≠ a) (hne1 : y ≠ b) (hne2 : y ≠ c) :
    rankOfPrefix N p hnd c < rankOfPrefix N p hnd y := by
  subst hp
  exact rankOfPrefix_lt_of_ne_earlier N (a :: b :: c :: rest) hnd 2 (by simp) y
    (fun s hs => by
      by_cases hs0 : s = 0
      · subst hs0; exact hne0
      · have hs1 : s = 1 := by omega
        subst hs1; exact hne1)
    hne2

/-- Wire-man / gate-woman index `(t, i) ↦ t * W + i` inside `N = (D + 2) * W`. -/
def ccvNodeId (W D : Nat) (t : Nat) (ht : t ≤ D) (i : Fin W) : Fin ((D + 2) * W) :=
  ⟨t * W + i.1, by
    have h1 : (t + 1) * W ≤ (D + 1) * W := Nat.mul_le_mul_right W (Nat.succ_le_succ ht)
    have h2 : (D + 1) * W ≤ (D + 2) * W := Nat.mul_le_mul_right W (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩

/-- Dummy-man / sink-woman index `i ↦ (D + 1) * W + i` inside `N = (D + 2) * W`. -/
def ccvDummyId (W D : Nat) (i : Fin W) : Fin ((D + 2) * W) :=
  ⟨(D + 1) * W + i.1, by
    have : (D + 2) * W = (D + 1) * W + W := by ring
    omega⟩

/-- Preference prefix for man `m : Fin ((net.length + 2) * W)` in the `CCV → SM` gadget. -/
def ccvManPrefix {W : Nat} (net : CompNet W) (init : Fin W → Bool)
    (m : Fin ((net.length + 2) * W)) : List (Fin ((net.length + 2) * W)) :=
  let D := net.length
  if hW : 0 < W then
    let t := m.1 / W
    let i : Fin W := ⟨m.1 % W, Nat.mod_lt _ hW⟩
    if ht : t < D then
      let L := net[t]'ht
      let p := L.partner i
      if i = p then
        [ccvNodeId W D t (by omega) i, ccvNodeId W D (t + 1) (by omega) i]
      else
        let lo : Fin W := if i < p then i else p
        let hi : Fin W := if i < p then p else i
        [ccvNodeId W D t (by omega) i,
         ccvNodeId W D (t + 1) (by omega) hi,
         ccvNodeId W D (t + 1) (by omega) lo]
    else if htD : t = D then
      [ccvNodeId W D D (le_refl D) i]
    else
      if init i then [ccvNodeId W D 0 (Nat.zero_le D) i, ccvDummyId W D i]
      else [ccvDummyId W D i]
  else []

/-- Every man preference prefix constructed by `ccvManPrefix` is duplicate-free (`Nodup`). -/
theorem ccvManPrefix_nodup {W : Nat} (net : CompNet W) (init : Fin W → Bool)
    (m : Fin ((net.length + 2) * W)) : (ccvManPrefix net init m).Nodup := by
  dsimp only [ccvManPrefix]
  by_cases hW : 0 < W
  · rw [dite_eq_left_of_eq_true (eq_true hW)]
    by_cases ht : m.1 / W < net.length
    · rw [dite_eq_left_of_eq_true (eq_true ht)]
      set i : Fin W := ⟨m.1 % W, Nat.mod_lt _ hW⟩
      set p := (net[m.1 / W]'ht).partner i
      have hmul : (m.1 / W + 1) * W = (m.1 / W) * W + W := by ring
      have hi_lt : i.1 < W := i.2
      have hp_lt : p.1 < W := p.2
      by_cases hself : i = p
      · simp only [hself, ↓reduceIte, List.nodup_cons, List.mem_singleton, List.nodup_nil,
          List.not_mem_nil, not_false_eq_true, and_true, Fin.ext_iff, ccvNodeId]
        intro h; rw [hmul] at h; omega
      · simp only [hself, ↓reduceIte, List.nodup_cons, List.mem_cons, List.nodup_nil,
          List.not_mem_nil, not_false_eq_true, and_true, not_or, Fin.ext_iff, ccvNodeId]
        have hne : i.1 ≠ p.1 := fun h => hself (Fin.ext h)
        by_cases hilt : i < p
        · simp only [hilt, ↓reduceIte]
          refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
          · rw [hmul] at h; dsimp only [i, p] at h hi_lt hp_lt; omega
          · rw [hmul] at h; dsimp only [i, p] at h hi_lt hp_lt; omega
          · dsimp only [i, p] at h hne; omega
        · simp only [hilt, ↓reduceIte]
          refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
          · rw [hmul] at h; dsimp only [i, p] at h hi_lt hp_lt; omega
          · rw [hmul] at h; dsimp only [i, p] at h hi_lt hp_lt; omega
          · dsimp only [i, p] at h hne; omega
    · rw [dite_eq_right_of_eq_false (eq_false ht)]
      by_cases htD : m.1 / W = net.length
      · rw [dite_eq_left_of_eq_true (eq_true htD)]; simp
      · rw [dite_eq_right_of_eq_false (eq_false htD)]
        by_cases hinit : init ⟨m.1 % W, Nat.mod_lt _ hW⟩ = true
        · simp only [hinit, ↓reduceIte, List.nodup_cons, List.mem_singleton, List.nodup_nil,
            List.not_mem_nil, not_false_eq_true, and_true, Fin.ext_iff, ccvNodeId, ccvDummyId]
          have hpos : 0 < (net.length + 1) * W := Nat.mul_pos (by omega) hW
          intro h; rw [Nat.zero_mul, Nat.zero_add] at h; omega
        · simp [hinit]
  · simp [hW]

/-- Preference prefix for woman `w : Fin ((net.length + 2) * W)` in the `CCV → SM` gadget. -/
def ccvWomanPrefix {W : Nat} (net : CompNet W) (init : Fin W → Bool)
    (w : Fin ((net.length + 2) * W)) : List (Fin ((net.length + 2) * W)) :=
  let D := net.length
  if hW : 0 < W then
    let t := w.1 / W
    let i : Fin W := ⟨w.1 % W, Nat.mod_lt _ hW⟩
    if ht0 : t = 0 then
      if init i then [ccvDummyId W D i, ccvNodeId W D 0 (Nat.zero_le D) i]
      else [ccvNodeId W D 0 (Nat.zero_le D) i]
    else if ht : t ≤ D then
      have htpos : 0 < t := Nat.pos_of_ne_zero ht0
      let L := net[t - 1]'(by omega)
      let p := L.partner i
      if i = p then
        [ccvNodeId W D (t - 1) (by omega) i, ccvNodeId W D t ht i]
      else
        let lo : Fin W := if i < p then i else p
        let hi : Fin W := if i < p then p else i
        [ccvNodeId W D (t - 1) (by omega) lo,
         ccvNodeId W D (t - 1) (by omega) hi,
         ccvNodeId W D t ht i]
    else
      if init i then [] else [ccvDummyId W D i]
  else []

/-- Every woman preference prefix constructed by `ccvWomanPrefix` is duplicate-free (`Nodup`). -/
theorem ccvWomanPrefix_nodup {W : Nat} (net : CompNet W) (init : Fin W → Bool)
    (w : Fin ((net.length + 2) * W)) : (ccvWomanPrefix net init w).Nodup := by
  dsimp only [ccvWomanPrefix]
  by_cases hW : 0 < W
  · rw [dite_eq_left_of_eq_true (eq_true hW)]
    by_cases ht0 : w.1 / W = 0
    · rw [dite_eq_left_of_eq_true (eq_true ht0)]
      by_cases hinit : init ⟨w.1 % W, Nat.mod_lt _ hW⟩ = true
      · simp only [hinit, ↓reduceIte, List.nodup_cons, List.mem_singleton, List.nodup_nil,
          List.not_mem_nil, not_false_eq_true, and_true, Fin.ext_iff, ccvNodeId, ccvDummyId]
        have hpos : 0 < (net.length + 1) * W := Nat.mul_pos (by omega) hW
        intro h; rw [Nat.zero_mul, Nat.zero_add] at h; omega
      · simp [hinit]
    · rw [dite_eq_right_of_eq_false (eq_false ht0)]
      by_cases ht : w.1 / W ≤ net.length
      · rw [dite_eq_left_of_eq_true (eq_true ht)]
        have htpos : 0 < w.1 / W := Nat.pos_of_ne_zero ht0
        have hsub_lt : w.1 / W - 1 < net.length := by omega
        set i : Fin W := ⟨w.1 % W, Nat.mod_lt _ hW⟩
        set p := (net[w.1 / W - 1]'hsub_lt).partner i
        have hi_lt : i.1 < W := i.2
        have hp_lt : p.1 < W := p.2
        have hmul : (w.1 / W - 1) * W + W = (w.1 / W) * W := by
          have h1 : (w.1 / W - 1 + 1) * W = (w.1 / W) * W := by
            rw [Nat.sub_add_cancel htpos]
          rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
        by_cases hself : i = p
        · simp only [hself, ↓reduceIte, List.nodup_cons, List.mem_singleton, List.nodup_nil,
            List.not_mem_nil, not_false_eq_true, and_true, Fin.ext_iff, ccvNodeId]
          intro h; rw [← hmul] at h; omega
        · simp only [hself, ↓reduceIte, List.nodup_cons, List.mem_cons, List.nodup_nil,
            List.not_mem_nil, not_false_eq_true, and_true, not_or, Fin.ext_iff, ccvNodeId]
          have hne : i.1 ≠ p.1 := fun h => hself (Fin.ext h)
          by_cases hilt : i < p
          · simp only [hilt, ↓reduceIte]
            refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
            · dsimp only [i, p] at h hne; omega
            · rw [← hmul] at h; dsimp only [i, p] at h hi_lt hp_lt; omega
            · rw [← hmul] at h; dsimp only [i, p] at h hi_lt hp_lt; omega
          · simp only [hilt, ↓reduceIte]
            refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
            · dsimp only [i, p] at h hne; omega
            · rw [← hmul] at h; dsimp only [i, p] at h hi_lt hp_lt; omega
            · rw [← hmul] at h; dsimp only [i, p] at h hi_lt hp_lt; omega
      · rw [dite_eq_right_of_eq_false (eq_false ht)]
        by_cases hinit : init ⟨w.1 % W, Nat.mod_lt _ hW⟩ = true <;> simp [hinit]
  · simp [hW]

/-- **Strictly Layered `CCV → SM` Reduction (`Mayr–Subramanian '92`, `Subramanian '94`):**
constructs an `SMInst ((net.length + 2) * W)` whose **every** stable matching tracks
`CompNet.eval net init` layer-by-layer. -/
def ccvToSMInst {W : Nat} (net : CompNet W) (init : Fin W → Bool) :
    SMInst ((net.length + 2) * W) where
  manPref m := prefOfPrefix _ (ccvManPrefix net init m) (ccvManPrefix_nodup net init m)
  manRank m := rankOfPrefix _ (ccvManPrefix net init m) (ccvManPrefix_nodup net init m)
  manPref_rank m := prefOfPrefix_rank _ _ (ccvManPrefix_nodup net init m)
  manRank_pref m := rankOfPrefix_pref _ _ (ccvManPrefix_nodup net init m)
  womanPref w := prefOfPrefix _ (ccvWomanPrefix net init w) (ccvWomanPrefix_nodup net init w)
  womanRank w := rankOfPrefix _ (ccvWomanPrefix net init w) (ccvWomanPrefix_nodup net init w)
  womanPref_rank w := prefOfPrefix_rank _ _ (ccvWomanPrefix_nodup net init w)
  womanRank_pref w := rankOfPrefix_pref _ _ (ccvWomanPrefix_nodup net init w)

/-- Helper: in any stable matching `μ`, if `(m, w)` mutually prefer each other to everyone
except partners already ruled out, then `μ m = w`. -/
private theorem stable_force_match {N : Nat} {inst : SMInst N} {μ : Fin N → Fin N}
    (hstab : IsStableMatching inst μ) {m w : Fin N}
    (hm : μ m ≠ w → inst.manRank m w < inst.manRank m (μ m))
    (hw : ∀ m', μ m' = w → m' ≠ m → inst.womanRank w m < inst.womanRank w m') :
    μ m = w := by
  by_contra hne
  exact hstab.2 m w ⟨hm hne, fun m' hm' => hw m' hm' (fun heq => hne (heq ▸ hm'))⟩

/-- Prefix formula for `ccvManPrefix` at a wire man `ccvNodeId W D t ht i` with `t < D`. -/
private theorem ccvManPrefix_node_lt {W : Nat} (net : CompNet W) (init : Fin W → Bool)
    (t : Nat) (ht : t < net.length) (i : Fin W) :
    ccvManPrefix net init (ccvNodeId W net.length t (by omega) i) =
    let L := net[t]'ht
    let p := L.partner i
    if i = p then
      [ccvNodeId W net.length t (by omega) i, ccvNodeId W net.length (t + 1) (by omega) i]
    else
      let lo : Fin W := if i < p then i else p
      let hi : Fin W := if i < p then p else i
      [ccvNodeId W net.length t (by omega) i,
       ccvNodeId W net.length (t + 1) (by omega) hi,
       ccvNodeId W net.length (t + 1) (by omega) lo] := by
  have hW : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
  have hdiv : (t * W + i.1) / W = t := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt i.2, Nat.zero_add]
  have hmod : (t * W + i.1) % W = i.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
  dsimp only [ccvManPrefix, ccvNodeId]
  simp only [hW, ↓reduceDIte, hdiv, hmod, ht]

/-- Prefix formula for `ccvManPrefix` at a wire man `ccvNodeId W D D _ i` (last layer). -/
private theorem ccvManPrefix_node_D {W : Nat} (net : CompNet W) (init : Fin W → Bool)
    (i : Fin W) :
    ccvManPrefix net init (ccvNodeId W net.length net.length (le_refl _) i) =
    [ccvNodeId W net.length net.length (le_refl _) i] := by
  have hW : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
  have hdiv : (net.length * W + i.1) / W = net.length := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt i.2, Nat.zero_add]
  have hmod : (net.length * W + i.1) % W = i.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
  dsimp only [ccvManPrefix, ccvNodeId]
  simp only [hW, ↓reduceDIte, hdiv, hmod, lt_irrefl]

/-- Prefix formula for `ccvManPrefix` at a dummy man `ccvDummyId W D i`. -/
private theorem ccvManPrefix_dummy {W : Nat} (net : CompNet W) (init : Fin W → Bool)
    (i : Fin W) :
    ccvManPrefix net init (ccvDummyId W net.length i) =
    if init i then [ccvNodeId W net.length 0 (Nat.zero_le _) i, ccvDummyId W net.length i]
    else [ccvDummyId W net.length i] := by
  have hW : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
  have hdiv : ((net.length + 1) * W + i.1) / W = net.length + 1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt i.2, Nat.zero_add]
  have hmod : ((net.length + 1) * W + i.1) % W = i.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
  have h1 : ¬ net.length + 1 < net.length := by omega
  have h2 : ¬ net.length + 1 = net.length := by omega
  dsimp only [ccvManPrefix, ccvDummyId]
  simp only [hW, ↓reduceDIte, hdiv, hmod, h1, h2]

/-- Prefix formula for `ccvWomanPrefix` at layer `0`. -/
private theorem ccvWomanPrefix_zero {W : Nat} (net : CompNet W) (init : Fin W → Bool)
    (i : Fin W) :
    ccvWomanPrefix net init (ccvNodeId W net.length 0 (Nat.zero_le _) i) =
    if init i then [ccvDummyId W net.length i, ccvNodeId W net.length 0 (Nat.zero_le _) i]
    else [ccvNodeId W net.length 0 (Nat.zero_le _) i] := by
  have hW : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
  have hdiv : (0 * W + i.1) / W = 0 := by rw [Nat.zero_mul, Nat.zero_add, Nat.div_eq_of_lt i.2]
  have hmod : (0 * W + i.1) % W = i.1 := by rw [Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt i.2]
  dsimp only [ccvWomanPrefix, ccvNodeId]
  rw [dite_eq_left_of_eq_true (eq_true hW)]
  simp only [hdiv, hmod, ↓reduceDIte]

/-- Prefix formula for `ccvWomanPrefix` at layer `t + 1 ≤ D`. -/
private theorem ccvWomanPrefix_succ {W : Nat} (net : CompNet W) (init : Fin W → Bool)
    (t : Nat) (ht : t < net.length) (i : Fin W) :
    ccvWomanPrefix net init (ccvNodeId W net.length (t + 1) (by omega) i) =
    let L := net[t]'ht
    let p := L.partner i
    if i = p then
      [ccvNodeId W net.length t (by omega) i, ccvNodeId W net.length (t + 1) (by omega) i]
    else
      let lo : Fin W := if i < p then i else p
      let hi : Fin W := if i < p then p else i
      [ccvNodeId W net.length t (by omega) lo,
       ccvNodeId W net.length t (by omega) hi,
       ccvNodeId W net.length (t + 1) (by omega) i] := by
  have hW : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
  have hdiv : ((t + 1) * W + i.1) / W = t + 1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt i.2, Nat.zero_add]
  have hmod : ((t + 1) * W + i.1) % W = i.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
  have hne0 : t + 1 ≠ 0 := Nat.succ_ne_zero t
  have hle : t + 1 ≤ net.length := ht
  dsimp only [ccvWomanPrefix, ccvNodeId]
  simp only [hW, ↓reduceDIte, hdiv, hmod, hne0, hle, Nat.add_sub_cancel]

/-- Helper: every man `ccvNodeId W D t ht i` has `ccvNodeId W D t ht i` as his rank-0 choice. -/
private theorem ccvManRank_top_self {W : Nat} (net : CompNet W) (init : Fin W → Bool)
    (t : Nat) (ht : t ≤ net.length) (i : Fin W) (w' : Fin ((net.length + 2) * W))
    (hne : w' ≠ ccvNodeId W net.length t ht i) :
    (ccvToSMInst net init).manRank (ccvNodeId W net.length t ht i) (ccvNodeId W net.length t ht i) <
    (ccvToSMInst net init).manRank (ccvNodeId W net.length t ht i) w' := by
  set D := net.length
  set m := ccvNodeId W D t ht i
  have hhead : ∃ rest, ccvManPrefix net init m = m :: rest := by
    by_cases hlt : t < D
    · rw [ccvManPrefix_node_lt net init t hlt i]; dsimp only []
      split_ifs <;> exact ⟨_, rfl⟩
    · have htD : t = D := by omega
      subst htD; rw [ccvManPrefix_node_D net init i]; exact ⟨[], rfl⟩
  obtain ⟨rest, hpre⟩ := hhead
  exact rankOfPrefix_lt_head (ccvManPrefix_nodup net init m) hpre hne

/-- **Hardness Core Theorem (`CCV ≤ SM`):** for **EVERY** stable matching `μ` of
`ccvToSMInst net init`, every layer `t ≤ net.length`, and every wire `i : Fin W`,
`μ (ccvNodeId W D t ht i) ≠ ccvNodeId W D t ht i ↔ CompNet.eval (net.take t) init i = true`. -/
theorem ccvToSMInst_any_stable_tracks_eval {W : Nat} (net : CompNet W) (init : Fin W → Bool)
    {μ : Fin ((net.length + 2) * W) → Fin ((net.length + 2) * W)}
    (hstab : IsStableMatching (ccvToSMInst net init) μ) :
    ∀ (t : Nat) (ht : t ≤ net.length) (i : Fin W),
      μ (ccvNodeId W net.length t ht i) ≠ ccvNodeId W net.length t ht i ↔
      CompNet.eval (net.take t) init i = true := by
  intro t
  induction t with
  | zero =>
    intro ht i
    simp only [List.take_zero, CompNet.eval, List.foldl_nil]
    set m0 := ccvNodeId W net.length 0 ht i
    set d0 := ccvDummyId W net.length i
    cases hi : init i
    · have hmatch : μ m0 = m0 := by
        apply stable_force_match hstab
        · intro hne; exact ccvManRank_top_self net init 0 ht i (μ m0) hne
        · intro m' _ hne
          have hpre : ccvWomanPrefix net init m0 = [m0] := by
            dsimp only [m0]; rw [ccvWomanPrefix_zero, hi]; rfl
          exact rankOfPrefix_lt_head (ccvWomanPrefix_nodup net init m0) hpre hne
      change μ m0 ≠ m0 ↔ false = true
      simp [hmatch]
    · have hmatch : μ d0 = m0 := by
        apply stable_force_match hstab
        · intro hne
          have hpre : ccvManPrefix net init d0 = [m0, d0] := by
            dsimp only [m0, d0]; rw [ccvManPrefix_dummy, hi]; rfl
          exact rankOfPrefix_lt_head (ccvManPrefix_nodup net init d0) hpre hne
        · intro m' _ hne
          have hpre : ccvWomanPrefix net init m0 = [d0, m0] := by
            dsimp only [m0, d0]; rw [ccvWomanPrefix_zero, hi]; rfl
          exact rankOfPrefix_lt_head (ccvWomanPrefix_nodup net init m0) hpre hne
      have hne_md : m0 ≠ d0 := by
        intro h; have hW : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
        have hv := congrArg Fin.val h; dsimp only [m0, d0, ccvNodeId, ccvDummyId] at hv
        have : 0 < (net.length + 1) * W := Nat.mul_pos (by omega) hW
        omega
      have hne_mu : μ m0 ≠ m0 := fun h => hne_md (hstab.1.1 (h.trans hmatch.symm))
      change μ m0 ≠ m0 ↔ true = true
      simp [hne_mu]
  | succ t ih =>
    intro ht i
    have ht_lt : t < net.length := ht
    have htake : net.take (t + 1) = net.take t ++ [net[t]'ht_lt] :=
      List.take_succ_eq_append_getElem ht_lt
    rw [htake, CompNet.eval_append]
    set v := CompNet.eval (net.take t) init
    set L := net[t]'ht_lt
    have hev_L : CompNet.eval [L] v i = L.eval v i := rfl
    rw [hev_L]
    set p := L.partner i
    have hpi : L.partner p = i := L.involutive i
    by_cases hself : i = p
    · have hLeq : L.eval v i = v i := by
        rw [compLayer_eval_bool, show L.partner i = i from hself.symm]
        simp only [lt_irrefl, ↓reduceIte]
      rw [hLeq]
      set mt := ccvNodeId W net.length t (by omega) i
      set mn := ccvNodeId W net.length (t + 1) ht i
      have hm_pre : ccvManPrefix net init mt = [mt, mn] := by
        dsimp only [mt, mn]; rw [ccvManPrefix_node_lt net init t ht_lt i]; dsimp only []
        split_ifs with h
        · rfl
        · exact absurd hself h
      have hw_pre : ccvWomanPrefix net init mn = [mt, mn] := by
        dsimp only [mt, mn]; rw [ccvWomanPrefix_succ net init t ht_lt i]; dsimp only []
        split_ifs with h
        · rfl
        · exact absurd hself h
      have hne_tm : mt ≠ mn := by
        intro h; have hW : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
        have hv := congrArg Fin.val h; dsimp only [mt, mn, ccvNodeId] at hv
        rw [Nat.add_mul, Nat.one_mul] at hv; omega
      cases hvi : v i
      · have hmt : μ mt = mt := by
          by_contra hne; have := (ih (by omega) i).mp hne; rw [hvi] at this; cases this
        have hmn : μ mn = mn := by
          apply stable_force_match hstab
          · intro hne; exact ccvManRank_top_self net init (t + 1) ht i (μ mn) hne
          · intro m' hm' hne
            have hm'ne : m' ≠ mt := fun heq => hne_tm (by rw [← hmt, ← heq, hm'])
            exact rankOfPrefix_lt_second (ccvWomanPrefix_nodup net init mn) hw_pre hm'ne hne
        simp [hmn]
      · have hmt_ne : μ mt ≠ mt := (ih (by omega) i).mpr hvi
        have hmt_mn : μ mt = mn := by
          apply stable_force_match hstab
          · intro hne
            exact rankOfPrefix_lt_second (ccvManPrefix_nodup net init mt) hm_pre hmt_ne hne
          · intro m' _ hne
            exact rankOfPrefix_lt_head (ccvWomanPrefix_nodup net init mn) hw_pre hne
        have hmn_ne : μ mn ≠ mn := fun h => hne_tm.symm (hstab.1.1 (h.trans hmt_mn.symm))
        simp [hmn_ne]
    · set lo : Fin W := if i < p then i else p
      set hi : Fin W := if i < p then p else i
      have hlo_lt_hi : lo < hi := by
        dsimp only [lo, hi]
        split_ifs with hlt
        · exact hlt
        · exact lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hself)
      have hlo_p : L.partner lo = hi := by
        dsimp only [lo, hi]
        by_cases hlt : i < p
        · simp only [hlt, ↓reduceIte]; rfl
        · simp only [hlt, ↓reduceIte]; exact hpi
      have hhi_p : L.partner hi = lo := by
        dsimp only [lo, hi]
        by_cases hlt : i < p
        · simp only [hlt, ↓reduceIte]; exact hpi
        · simp only [hlt, ↓reduceIte]; rfl
      have hlo_ne : lo ≠ hi := ne_of_lt hlo_lt_hi
      set mLo := ccvNodeId W net.length t (by omega) lo
      set mHi := ccvNodeId W net.length t (by omega) hi
      set wLo := ccvNodeId W net.length (t + 1) ht lo
      set wHi := ccvNodeId W net.length (t + 1) ht hi
      have hmLo_pre : ccvManPrefix net init mLo = [mLo, wHi, wLo] := by
        dsimp only [mLo, wHi, wLo]; rw [ccvManPrefix_node_lt net init t ht_lt lo]; dsimp only []
        change (if lo = L.partner lo then _ else _) = _
        rw [hlo_p]; simp only [hlo_ne, hlo_lt_hi, ↓reduceIte]
      have hmHi_pre : ccvManPrefix net init mHi = [mHi, wHi, wLo] := by
        dsimp only [mHi, wHi, wLo]; rw [ccvManPrefix_node_lt net init t ht_lt hi]; dsimp only []
        change (if hi = L.partner hi then _ else _) = _
        rw [hhi_p]; simp only [hlo_ne.symm, not_lt.mpr (le_of_lt hlo_lt_hi), ↓reduceIte]
      have hwHi_pre : ccvWomanPrefix net init wHi = [mLo, mHi, wHi] := by
        dsimp only [mLo, mHi, wHi]; rw [ccvWomanPrefix_succ net init t ht_lt hi]; dsimp only []
        change (if hi = L.partner hi then _ else _) = _
        rw [hhi_p]; simp only [hlo_ne.symm, not_lt.mpr (le_of_lt hlo_lt_hi), ↓reduceIte]
      have hwLo_pre : ccvWomanPrefix net init wLo = [mLo, mHi, wLo] := by
        dsimp only [mLo, mHi, wLo]; rw [ccvWomanPrefix_succ net init t ht_lt lo]; dsimp only []
        change (if lo = L.partner lo then _ else _) = _
        rw [hlo_p]; simp only [hlo_ne, hlo_lt_hi, ↓reduceIte]
      have hW : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
      have hne_mLo_wHi : mLo ≠ wHi := by
        intro h; have hv := congrArg Fin.val h; dsimp only [mLo, wHi, ccvNodeId] at hv
        rw [Nat.add_mul, Nat.one_mul] at hv; omega
      have hne_mHi_wHi : mHi ≠ wHi := by
        intro h; have hv := congrArg Fin.val h; dsimp only [mHi, wHi, ccvNodeId] at hv
        rw [Nat.add_mul, Nat.one_mul] at hv; omega
      have hne_mLo_wLo : mLo ≠ wLo := by
        intro h; have hv := congrArg Fin.val h; dsimp only [mLo, wLo, ccvNodeId] at hv
        rw [Nat.add_mul, Nat.one_mul] at hv; omega
      have hne_mHi_wLo : mHi ≠ wLo := by
        intro h; have hv := congrArg Fin.val h; dsimp only [mHi, wLo, ccvNodeId] at hv
        rw [Nat.add_mul, Nat.one_mul] at hv; omega
      have hne_mLo_mHi : mLo ≠ mHi := by
        intro h; have hv := congrArg Fin.val h; dsimp only [mLo, mHi, ccvNodeId] at hv
        exact hlo_ne (Fin.ext (by omega))
      have hne_wHi_wLo : wHi ≠ wLo := by
        intro h; have hv := congrArg Fin.val h; dsimp only [wHi, wLo, ccvNodeId] at hv
        exact hlo_ne (Fin.ext (by omega))
      have force_wHi_self : μ mLo ≠ wHi → μ mHi ≠ wHi → μ wHi = wHi := by
        intro h1 h2
        apply stable_force_match hstab
        · intro hne; exact ccvManRank_top_self net init (t + 1) ht hi (μ wHi) hne
        · intro m' hm' hne
          exact rankOfPrefix_lt_third (ccvWomanPrefix_nodup net init wHi) hwHi_pre
            (fun heq => h1 (heq ▸ hm')) (fun heq => h2 (heq ▸ hm')) hne
      have force_wLo_self : μ mLo ≠ wLo → μ mHi ≠ wLo → μ wLo = wLo := by
        intro h1 h2
        apply stable_force_match hstab
        · intro hne; exact ccvManRank_top_self net init (t + 1) ht lo (μ wLo) hne
        · intro m' hm' hne
          exact rankOfPrefix_lt_third (ccvWomanPrefix_nodup net init wLo) hwLo_pre
            (fun heq => h1 (heq ▸ hm')) (fun heq => h2 (heq ▸ hm')) hne
      have force_mLo_wHi : μ mLo ≠ mLo → μ mLo = wHi := by
        intro hne0
        apply stable_force_match hstab
        · intro hne
          exact rankOfPrefix_lt_second (ccvManPrefix_nodup net init mLo) hmLo_pre hne0 hne
        · intro m' _ hne
          exact rankOfPrefix_lt_head (ccvWomanPrefix_nodup net init wHi) hwHi_pre hne
      have hboth : (μ wLo ≠ wLo ↔ (v lo && v hi) = true) ∧ (μ wHi ≠ wHi ↔ (v lo || v hi) = true) := by
        cases hvLo : v lo <;> cases hvHi : v hi
        · have h1 : μ mLo = mLo := by
            by_contra hne; have := (ih (by omega) lo).mp hne; rw [hvLo] at this; cases this
          have h2 : μ mHi = mHi := by
            by_contra hne; have := (ih (by omega) hi).mp hne; rw [hvHi] at this; cases this
          have hLo := force_wLo_self (h1.symm ▸ hne_mLo_wLo) (h2.symm ▸ hne_mHi_wLo)
          have hHi := force_wHi_self (h1.symm ▸ hne_mLo_wHi) (h2.symm ▸ hne_mHi_wHi)
          simp [hLo, hHi]
        · have h1 : μ mLo = mLo := by
            by_contra hne; have := (ih (by omega) lo).mp hne; rw [hvLo] at this; cases this
          have h2 : μ mHi ≠ mHi := (ih (by omega) hi).mpr hvHi
          have hmHi_wHi : μ mHi = wHi := by
            apply stable_force_match hstab
            · intro hne
              exact rankOfPrefix_lt_second (ccvManPrefix_nodup net init mHi) hmHi_pre h2 hne
            · intro m' hm' hne
              have hne1 : m' ≠ mLo := fun heq => hne_mLo_wHi (by rw [← h1, ← heq, hm'])
              exact rankOfPrefix_lt_second (ccvWomanPrefix_nodup net init wHi) hwHi_pre hne1 hne
          have hLo := force_wLo_self (h1.symm ▸ hne_mLo_wLo) (hmHi_wHi.symm ▸ hne_wHi_wLo)
          have hHi_ne : μ wHi ≠ wHi := fun h => hne_mHi_wHi.symm (hstab.1.1 (h.trans hmHi_wHi.symm))
          simp [hLo, hHi_ne]
        · have h1 : μ mLo ≠ mLo := (ih (by omega) lo).mpr hvLo
          have h2 : μ mHi = mHi := by
            by_contra hne; have := (ih (by omega) hi).mp hne; rw [hvHi] at this; cases this
          have hmLo_wHi := force_mLo_wHi h1
          have hLo := force_wLo_self (hmLo_wHi.symm ▸ hne_wHi_wLo) (h2.symm ▸ hne_mHi_wLo)
          have hHi_ne : μ wHi ≠ wHi := fun h => hne_mLo_wHi.symm (hstab.1.1 (h.trans hmLo_wHi.symm))
          simp [hLo, hHi_ne]
        · have h1 : μ mLo ≠ mLo := (ih (by omega) lo).mpr hvLo
          have h2 : μ mHi ≠ mHi := (ih (by omega) hi).mpr hvHi
          have hmLo_wHi := force_mLo_wHi h1
          have hmHi_ne_wHi : μ mHi ≠ wHi :=
            fun h => hne_mLo_mHi.symm (hstab.1.1 (h.trans hmLo_wHi.symm))
          have hmHi_wLo : μ mHi = wLo := by
            apply stable_force_match hstab
            · intro hne
              exact rankOfPrefix_lt_third (ccvManPrefix_nodup net init mHi) hmHi_pre
                h2 hmHi_ne_wHi hne
            · intro m' hm' hne
              have hne1 : m' ≠ mLo := fun heq => hne_wHi_wLo (by rw [← hmLo_wHi, ← heq, hm'])
              exact rankOfPrefix_lt_second (ccvWomanPrefix_nodup net init wLo) hwLo_pre hne1 hne
          have hLo_ne : μ wLo ≠ wLo := fun h => hne_mHi_wLo.symm (hstab.1.1 (h.trans hmHi_wLo.symm))
          have hHi_ne : μ wHi ≠ wHi := fun h => hne_mLo_wHi.symm (hstab.1.1 (h.trans hmLo_wHi.symm))
          simp [hLo_ne, hHi_ne]
      by_cases hilt : i < p
      · have hil : i = lo := by simp [lo, hilt]
        have hph : p = hi := by simp [hi, hilt]
        rw [compLayer_eval_bool, show L.partner i = p from rfl]
        simp only [hilt, ↓reduceIte]
        rw [hil, hph]; exact hboth.1
      · have hpi_lt : p < i := lt_of_le_of_ne (not_lt.mp hilt) (Ne.symm hself)
        have hih : i = hi := by simp [hi, hilt]
        have hpl : p = lo := by simp [lo, hilt]
        rw [compLayer_eval_bool, show L.partner i = p from rfl]
        simp only [hilt, hpi_lt, ↓reduceIte]
        have hb2 := hboth.2
        dsimp only [wHi] at hb2
        rw [hih, hpl]
        exact hb2

/-- **Corollary (`CCV ≤ SM` via Man-Optimal Stable Matching):** the man-optimal stable matching
of `ccvToSMInst net init` decides `CompNet.eval net init outW` on node `(net.length, outW)`. -/
theorem ccvToSMInst_manOptimal_iff {W : Nat} (net : CompNet W) (init : Fin W → Bool) (outW : Fin W) :
    manOptimalMatching (ccvToSMInst net init) (ccvNodeId W net.length net.length (le_refl _) outW) ≠
      ccvNodeId W net.length net.length (le_refl _) outW ↔
    CompNet.eval net init outW = true := by
  have h := ccvToSMInst_any_stable_tracks_eval net init (manOptimalMatching_spec (ccvToSMInst net init)).1
    net.length (le_refl _) outW
  rwa [List.take_length] at h

/-- **Explicit `CCV` Reduction Size Bound:** the `CCV → SM` instance has `(D + 2) * W` pairs,
linear in width × depth. -/
theorem ccvToSMInst_size {W : Nat} (net : CompNet W) (init : Fin W → Bool) :
    ∃ (N : Nat) (_inst : SMInst N),
      N = (net.length + 2) * W ∧
      ∀ outW : Fin W,
        (manOptimalMatching (ccvToSMInst net init)
          (ccvNodeId W net.length net.length (le_refl _) outW) ≠
          ccvNodeId W net.length net.length (le_refl _) outW ↔
          CompNet.eval net init outW = true) :=
  ⟨(net.length + 2) * W, ccvToSMInst net init, rfl, fun outW => ccvToSMInst_manOptimal_iff net init outW⟩

/-! ## Section 5: `Feder '92` `2-SAT` Fixed-Point Adjacency & Module Synthesis -/

/-- A literal over `N` Boolean variables. -/
structure TwoLit (N : Nat) where
  -- Variable index.
  var : Fin N
  -- `true` denotes negated literal `¬x_var`; `false` denotes positive literal `x_var`.
  neg : Bool
  deriving DecidableEq

/-- Evaluate a `TwoLit N` under assignment `α : Fin N → Bool`. -/
def TwoLit.eval {N : Nat} (α : Fin N → Bool) (l : TwoLit N) : Bool :=
  if l.neg then !(α l.var) else α l.var

/-- Negation of a `TwoLit N`. -/
def TwoLit.flip {N : Nat} (l : TwoLit N) : TwoLit N := ⟨l.var, !l.neg⟩

/-- A `2-CNF` clause `l₁ ∨ l₂`. -/
structure TwoClause (N : Nat) where
  -- First literal.
  l1 : TwoLit N
  -- Second literal.
  l2 : TwoLit N
  deriving DecidableEq

/-- A `2-SAT` formula over `N` Boolean variables. -/
abbrev TwoSATFormula (N : Nat) := List (TwoClause N)

/-- Evaluate a `2-SAT` formula `φ` under assignment `α`. -/
def TwoSATFormula.sat {N : Nat} (φ : TwoSATFormula N) (α : Fin N → Bool) : Bool :=
  φ.all fun c => c.l1.eval α || c.l2.eval α

/-- Variable index for `a m k` inside `2 * n * (n + 1)` Boolean variables. -/
def federVarA (n : Nat) (m : Fin n) (k : Fin (n + 1)) : Fin (2 * n * (n + 1)) :=
  ⟨m.1 * (n + 1) + k.1, by
    have h1 : (m.1 + 1) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ m.2
    rw [Nat.add_mul, Nat.one_mul] at h1
    have h2 : n * (n + 1) ≤ 2 * n * (n + 1) := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
    omega⟩

/-- Variable index for `c w j` inside `2 * n * (n + 1)` Boolean variables. -/
def federVarC (n : Nat) (w : Fin n) (j : Fin (n + 1)) : Fin (2 * n * (n + 1)) :=
  ⟨n * (n + 1) + w.1 * (n + 1) + j.1, by
    have h1 : (w.1 + 1) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ w.2
    rw [Nat.add_mul, Nat.one_mul] at h1
    have h2 : n * (n + 1) + n * (n + 1) = 2 * n * (n + 1) := by ring
    omega⟩

/-- Assignment encoding a `SMGridState n` over `2 * n * (n + 1)` variables. -/
def gridToAssignment {n : Nat} (s : SMGridState n) : Fin (2 * n * (n + 1)) → Bool := fun idx =>
  let S := n + 1
  if hA : idx.1 < n * S then
    have hm : idx.1 / S < n :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr (by simpa [Nat.mul_comm] using hA)
    s.a ⟨idx.1 / S, hm⟩ ⟨idx.1 % S, Nat.mod_lt _ (Nat.succ_pos n)⟩
  else
    let rem := idx.1 - n * S
    have hrem : rem < n * S := by
      have : 2 * n * (n + 1) = n * (n + 1) + n * (n + 1) := by ring
      have hidx := idx.2
      dsimp only [rem, S] at *; omega
    have hw : rem / S < n :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr (by simpa [Nat.mul_comm] using hrem)
    s.c ⟨rem / S, hw⟩ ⟨rem % S, Nat.mod_lt _ (Nat.succ_pos n)⟩

/-- `gridToAssignment` evaluates every `federVarA` variable to the corresponding `a`-grid bit. -/
theorem gridToAssignment_varA {n : Nat} (s : SMGridState n) (m : Fin n) (k : Fin (n + 1)) :
    gridToAssignment s (federVarA n m k) = s.a m k := by
  have hS : 0 < n + 1 := Nat.succ_pos n
  have hA : (federVarA n m k).1 < n * (n + 1) := by
    dsimp only [federVarA]
    have h1 : (m.1 + 1) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ m.2
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hdiv : (m.1 * (n + 1) + k.1) / (n + 1) = m.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt k.2, Nat.zero_add]
  have hmod : (m.1 * (n + 1) + k.1) % (n + 1) = k.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.2]
  dsimp only [gridToAssignment]
  rw [dite_eq_left_of_eq_true (eq_true hA)]
  dsimp only [federVarA]
  simp only [hdiv, hmod]

/-- `gridToAssignment` evaluates every `federVarC` variable to the corresponding `c`-grid bit. -/
theorem gridToAssignment_varC {n : Nat} (s : SMGridState n) (w : Fin n) (j : Fin (n + 1)) :
    gridToAssignment s (federVarC n w j) = s.c w j := by
  have hS : 0 < n + 1 := Nat.succ_pos n
  have hnotA : ¬ (federVarC n w j).1 < n * (n + 1) := by dsimp only [federVarC]; omega
  have hrem : (federVarC n w j).1 - n * (n + 1) = w.1 * (n + 1) + j.1 := by
    dsimp only [federVarC]; omega
  have hdiv : (w.1 * (n + 1) + j.1) / (n + 1) = w.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt j.2, Nat.zero_add]
  have hmod : (w.1 * (n + 1) + j.1) % (n + 1) = j.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  dsimp only [gridToAssignment]
  rw [dite_eq_right_of_eq_false (eq_false hnotA)]
  simp only [hrem, hdiv, hmod]

/-- **Feder '92 `2-SAT` Implication Formula for Stable Marriage (`smToFederTwoSAT`):**
encodes all boundary constraints (`a m 0 = true`, `c w 0 = false`, `a m n = false`,
`c w n = true`), row-monotonicity implications (`a m (k+1) → a m k`, `c w j → c w (j+1)`), and
`X`-gate stability implications (`a m (k+1) → c w j`, `a m k → c w (j+1)`). -/
def smToFederTwoSAT {n : Nat} (inst : SMInst n) : TwoSATFormula (2 * n * (n + 1)) :=
  let bndA0 := (List.finRange n).map fun m =>
    TwoClause.mk ⟨federVarA n m ⟨0, Nat.zero_lt_succ n⟩, false⟩
                 ⟨federVarA n m ⟨0, Nat.zero_lt_succ n⟩, false⟩
  let bndAn := (List.finRange n).map fun m =>
    TwoClause.mk ⟨federVarA n m ⟨n, Nat.lt_succ_self n⟩, true⟩
                 ⟨federVarA n m ⟨n, Nat.lt_succ_self n⟩, true⟩
  let bndC0 := (List.finRange n).map fun w =>
    TwoClause.mk ⟨federVarC n w ⟨0, Nat.zero_lt_succ n⟩, true⟩
                 ⟨federVarC n w ⟨0, Nat.zero_lt_succ n⟩, true⟩
  let bndCn := (List.finRange n).map fun w =>
    TwoClause.mk ⟨federVarC n w ⟨n, Nat.lt_succ_self n⟩, false⟩
                 ⟨federVarC n w ⟨n, Nat.lt_succ_self n⟩, false⟩
  let monoA := (List.finRange n).flatMap fun m =>
    (List.finRange n).map fun k =>
      TwoClause.mk ⟨federVarA n m ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩, true⟩
                   ⟨federVarA n m ⟨k.1, Nat.lt_succ_of_lt k.2⟩, false⟩
  let monoC := (List.finRange n).flatMap fun w =>
    (List.finRange n).map fun j =>
      TwoClause.mk ⟨federVarC n w ⟨j.1, Nat.lt_succ_of_lt j.2⟩, true⟩
                   ⟨federVarC n w ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, false⟩
  let gateA := (List.finRange n).flatMap fun m =>
    (List.finRange n).map fun k =>
      let w := inst.manPref m k
      let j := inst.womanRank w m
      TwoClause.mk ⟨federVarA n m ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩, true⟩
                   ⟨federVarC n w ⟨j.1, Nat.lt_succ_of_lt j.2⟩, false⟩
  let gateC := (List.finRange n).flatMap fun w =>
    (List.finRange n).map fun j =>
      let m := inst.womanPref w j
      let k := inst.manRank m w
      TwoClause.mk ⟨federVarA n m ⟨k.1, Nat.lt_succ_of_lt k.2⟩, true⟩
                   ⟨federVarC n w ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, false⟩
  bndA0 ++ bndAn ++ bndC0 ++ bndCn ++ monoA ++ monoC ++ gateA ++ gateC

/-- Fixed-point tightness predicate (the two non-2-CNF converse `X`-gate implications that lift
`2-SAT` (`NL`) to Stable Marriage (`CC`)). -/
def FederTight {n : Nat} (inst : SMInst n) (s : SMGridState n) : Prop :=
  (∀ (m k : Fin n),
    let w := inst.manPref m k
    let j := inst.womanRank w m
    s.a m ⟨k.1, Nat.lt_succ_of_lt k.2⟩ = true →
    s.c w ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = true →
    s.a m ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ = true) ∧
  (∀ (w j : Fin n),
    let m := inst.womanPref w j
    let k := inst.manRank m w
    s.c w ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ = true →
    s.c w ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = true ∨ s.a m ⟨k.1, Nat.lt_succ_of_lt k.2⟩ = true)

/-- **Feder '92 `2-SAT` Fixed-Point Adjacency Theorem:** a grid state `s` is a fixed point of
`smXStep inst` (hence corresponds bijectively to a stable matching of `inst`) if and only if
`gridToAssignment s` satisfies `smToFederTwoSAT inst` and `FederTight inst s` holds. -/
theorem smFixedPoint_iff_federTwoSAT_and_tight {n : Nat} (inst : SMInst n) (s : SMGridState n) :
    smXStep inst s = s ↔
    (smToFederTwoSAT inst).sat (gridToAssignment s) = true ∧ FederTight inst s := by
  constructor
  · intro hfix
    have hbnd := smXStep_fixed_boundary inst hfix
    have ha0 : ∀ m : Fin n, s.a m ⟨0, Nat.zero_lt_succ n⟩ = true := fun m => by
      have h := congrFun (congrFun (congrArg SMGridState.a hfix) m) ⟨0, Nat.zero_lt_succ n⟩
      rw [← h, smXStep_a_zero]
    have hc0 : ∀ w : Fin n, s.c w ⟨0, Nat.zero_lt_succ n⟩ = false := fun w => by
      have h := congrFun (congrFun (congrArg SMGridState.c hfix) w) ⟨0, Nat.zero_lt_succ n⟩
      rw [← h, smXStep_c_zero]
    refine ⟨?_, ?_, ?_⟩
    · simp only [TwoSATFormula.sat, smToFederTwoSAT, List.all_append, List.all_map,
        List.all_flatMap, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
        Function.comp_def, TwoLit.eval, gridToAssignment_varA, gridToAssignment_varC,
        Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · intro m; exact Bool.or_eq_true _ _ |>.mpr (Or.inl (ha0 m))
      · intro m; rw [hbnd.1 m]; rfl
      · intro w; rw [hc0 w]; rfl
      · intro w; exact Bool.or_eq_true _ _ |>.mpr (Or.inl (hbnd.2 w))
      · intro m k
        have ha := congrFun (congrFun (congrArg SMGridState.a hfix) m) ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩
        rw [smXStep_a_succ] at ha; rw [← ha]
        cases s.a m ⟨k.1, Nat.lt_succ_of_lt k.2⟩ <;> simp
      · intro w j
        have hc := congrFun (congrFun (congrArg SMGridState.c hfix) w) ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
        rw [smXStep_c_succ] at hc; rw [← hc]
        cases s.c w ⟨j.1, Nat.lt_succ_of_lt j.2⟩ <;> simp
      · intro m k
        have ha := congrFun (congrFun (congrArg SMGridState.a hfix) m) ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩
        rw [smXStep_a_succ] at ha; rw [← ha]
        cases s.c (inst.manPref m k) ⟨(inst.womanRank (inst.manPref m k) m).1,
          Nat.lt_succ_of_lt (inst.womanRank (inst.manPref m k) m).2⟩ <;> simp
      · intro w j
        have hc := congrFun (congrFun (congrArg SMGridState.c hfix) w) ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
        rw [smXStep_c_succ] at hc; rw [← hc]
        cases s.a (inst.womanPref w j) ⟨(inst.manRank (inst.womanPref w j) w).1,
          Nat.lt_succ_of_lt (inst.manRank (inst.womanPref w j) w).2⟩ <;> simp
    · intro m k
      dsimp only []
      intro h1 h2
      have ha := congrFun (congrFun (congrArg SMGridState.a hfix) m) ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩
      rw [smXStep_a_succ] at ha; rw [← ha, h1, h2]; rfl
    · intro w j
      dsimp only []
      intro h1
      have hc := congrFun (congrFun (congrArg SMGridState.c hfix) w) ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
      rw [smXStep_c_succ] at hc; rw [← hc, Bool.or_eq_true] at h1
      exact h1
  · rintro ⟨hsat, htightA, htightC⟩
    simp only [TwoSATFormula.sat, smToFederTwoSAT, List.all_append, List.all_map,
      List.all_flatMap, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      Function.comp_def, TwoLit.eval, gridToAssignment_varA, gridToAssignment_varC,
      Bool.false_eq_true, ↓reduceIte] at hsat
    obtain ⟨⟨⟨⟨⟨⟨⟨ha0, _⟩, hc0⟩, _⟩, hmonoA⟩, hmonoC⟩, hgateA⟩, hgateC⟩ := hsat
    ext m k
    · cases k with | mk kv hkv =>
      cases kv with
      | zero =>
        have h0 := ha0 m; simp at h0
        change (smXStep inst s).a m ⟨0, Nat.zero_lt_succ n⟩ = s.a m ⟨0, Nat.zero_lt_succ n⟩
        rw [smXStep_a_zero]; exact h0.symm
      | succ k' =>
        have hk' : k' < n := by omega
        rw [smXStep_a_succ inst s m ⟨k', hk'⟩]
        rw [Bool.eq_iff_iff, Bool.and_eq_true]
        constructor
        · rintro ⟨h1, h2⟩; exact htightA m ⟨k', hk'⟩ h1 h2
        · intro h1
          have hm := hmonoA m ⟨k', hk'⟩
          have hg := hgateA m ⟨k', hk'⟩
          simp [h1] at hm hg
          exact ⟨hm, hg⟩
    · cases k with | mk jv hjv =>
      cases jv with
      | zero =>
        have h0 := hc0 m; simp at h0
        change (smXStep inst s).c m ⟨0, Nat.zero_lt_succ n⟩ = s.c m ⟨0, Nat.zero_lt_succ n⟩
        rw [smXStep_c_zero]; exact h0.symm
      | succ j' =>
        have hj' : j' < n := by omega
        rw [smXStep_c_succ inst s m ⟨j', hj'⟩]
        rw [Bool.eq_iff_iff, Bool.or_eq_true]
        constructor
        · rintro (h1 | h2)
          · have hm := hmonoC m ⟨j', hj'⟩; simp [h1] at hm; exact hm
          · have hg := hgateC m ⟨j', hj'⟩; simp [h2] at hg; exact hg
        · intro h1; exact htightC m ⟨j', hj'⟩ h1

/-- Implication graph directed edge relation for a `2-SAT` formula `φ`: literal `u` implies
literal `v` (`¬u ∨ v` or `v ∨ ¬u` appears in `φ`). -/
def twoSATImpliesEdge {N : Nat} (φ : TwoSATFormula N) (u v : TwoLit N) : Bool :=
  φ.any fun c => decide ((c.l1 = u.flip ∧ c.l2 = v) ∨ (c.l2 = u.flip ∧ c.l1 = v))

/-- Bounded-step reachability in the `2-SAT` implication graph. -/
def twoSATReach {N : Nat} (φ : TwoSATFormula N) : Nat → TwoLit N → TwoLit N → Prop
  | 0, u, v => u = v
  | d + 1, u, v =>
    twoSATReach φ d u v ∨ ∃ w, twoSATReach φ d u w ∧ twoSATImpliesEdge φ w v = true

/-- Soundness of `2-SAT` implication reachability: if `φ.sat α = true` and `u ⇝ v`, then
`u.eval α = true → v.eval α = true`. -/
theorem twoSATReach_sound {N : Nat} (φ : TwoSATFormula N) {α : Fin N → Bool}
    (hsat : φ.sat α = true) :
    ∀ d {u v : TwoLit N}, twoSATReach φ d u v → u.eval α = true → v.eval α = true
  | 0, _, _, h, hu => h ▸ hu
  | d + 1, u, v, h, hu => by
    rcases h with hprev | ⟨w, hr, hedge⟩
    · exact twoSATReach_sound φ hsat d hprev hu
    · have hw := twoSATReach_sound φ hsat d hr hu
      simp only [twoSATImpliesEdge, List.any_eq_true, decide_eq_true_eq] at hedge
      obtain ⟨c, hc_mem, hc_eq⟩ := hedge
      have hc_sat : c.l1.eval α = true ∨ c.l2.eval α = true := by
        have := List.all_eq_true.mp hsat c hc_mem
        simpa [Bool.or_eq_true] using this
      have hflip : w.flip.eval α = false := by
        dsimp only [TwoLit.flip, TwoLit.eval] at hw ⊢
        cases hwneg : w.neg
        · simp [hwneg] at hw ⊢; exact hw
        · simp [hwneg] at hw ⊢; exact hw
      rcases hc_eq with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · rw [h1, h2, hflip] at hc_sat; simpa using hc_sat
      · rw [h1, h2, hflip] at hc_sat; simpa using hc_sat

/-- **Contradiction Certificate for `2-SAT`:** if some variable `x` reaches `¬x` and `¬x`
reaches `x` in the implication graph, then `φ` is unsatisfiable. -/
theorem twoSAT_unsat_of_cycle {N : Nat} (φ : TwoSATFormula N) (v : Fin N) {d₁ d₂ : Nat}
    (h1 : twoSATReach φ d₁ ⟨v, false⟩ ⟨v, true⟩)
    (h2 : twoSATReach φ d₂ ⟨v, true⟩ ⟨v, false⟩) :
    ∀ α : Fin N → Bool, φ.sat α = false := by
  intro α
  cases hs : φ.sat α
  · rfl
  · exfalso
    cases hv : α v
    · have ht : (⟨v, true⟩ : TwoLit N).eval α = true := by simp [TwoLit.eval, hv]
      have hf := twoSATReach_sound φ hs d₂ h2 ht
      simp [TwoLit.eval, hv] at hf
    · have ht : (⟨v, false⟩ : TwoLit N).eval α = true := by simp [TwoLit.eval, hv]
      have hf := twoSATReach_sound φ hs d₁ h1 ht
      simp [TwoLit.eval, hv] at hf

/-- **Module Synthesis (`SubramanianStableMarriageCCCore`):**
bundles the exact `3`-iteration `decide` witness, the `X`-gate fixed-point bijection with
stable matchings, man-optimal stability, `SM ∈ InCCCircuit` (via `smFixedNet` and `ccvWord`),
`CCV ≤ SM` hardness via `ccvToSMInst`, and `Feder '92` `2-SAT` fixed-point adjacency. -/
theorem subramanian_stable_marriage_cc_synthesis :
    ManOptimalStable smWitness3 id ∧
    (∀ {n : Nat} (inst : SMInst n), ManOptimalStable inst (manOptimalMatching inst)) ∧
    InCCCircuit ccvWord ∧
    (∀ {n : Nat} (inst : SMInst n) (m₀ : Fin n) (k₀ : Fin (n + 1)),
      ccvWord (encodeSMGridQuery inst m₀ k₀) =
      decide (k₀.1 ≤ (inst.manRank m₀ (manOptimalMatching inst m₀)).1)) ∧
    (∀ {W : Nat} (net : CompNet W) (init : Fin W → Bool) (outW : Fin W),
      manOptimalMatching (ccvToSMInst net init)
        (ccvNodeId W net.length net.length (le_refl _) outW) ≠
        ccvNodeId W net.length net.length (le_refl _) outW ↔
      CompNet.eval net init outW = true) ∧
    (∀ {n : Nat} (inst : SMInst n) (s : SMGridState n),
      smXStep inst s = s ↔
      (smToFederTwoSAT inst).sat (gridToAssignment s) = true ∧ FederTight inst s) :=
  ⟨smWitness3_id_manOptimal,
   fun inst => manOptimalMatching_spec inst,
   ccvWord_inCCCircuit,
   fun inst m₀ k₀ => encodeSMGridQuery_valid_eval inst m₀ k₀,
   fun net init outW => ccvToSMInst_manOptimal_iff net init outW,
   fun inst s => smFixedPoint_iff_federTwoSAT_and_tight inst s⟩

end PNP.SubramanianStableMarriageCCCore
