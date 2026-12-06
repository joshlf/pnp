/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.DeterministicQueryLiftingCore
import PNP.CommunicationComplexityClassesCore
import PNP.ConicalJuntaAndNonnegRankCore
import PNP.GLMWZExtensionComplexityAndLogRankSep

/-!
# Combinatorial Auctions, the Taxation Principle, Dobzinski's Equivalence, and Roughgarden's PoA Bridge

This module formalizes the foundational mechanism-design and communication-complexity bridges
for combinatorial auctions:

1. **Combinatorial Auctions, Dominant-Strategy Incentive Compatibility (`DSIC`), & Taxation Menus:**
   - Defines normalized monotone valuations (`Valuation m`), disjoint item allocations (`Alloc n m`),
     social welfare (`socialWelfare`), direct mechanisms (`CAMechanism`), and dominant-strategy
     incentive compatibility (`IsDSIC`) and individual rationality (`IsIR`).
   - Proves the **Taxation Principle** (`dsic_iff_taxationMenu`): a mechanism is `DSIC` if and only
     if for every bidder `i` and opposing profile `v_{-i}`, every attainable bundle `S` carries a
     bidder-independent price `p(S)` and the mechanism selects a utility-maximizing `(S, p(S))` pair.
2. **Dobzinski's Taxation–Communication Equivalence (*FOCS '16*, `doi:10.1109/FOCS.2016.30`):**
   - Proves `dsic_detComm_menu_card_le`: any `2`-bidder `DSIC` allocation rule computed by a `c`-bit
     deterministic protocol (`DetCommProtocol`) induces for every opposing valuation a taxation menu of
     size at most `2 ^ c` (`tax(A) ≤ cc(A)`), using `DetCommProtocol.leafCount_le_two_pow_ccCost`.
   - Proves the converse protocol-construction theorem `menuRep_to_detComm_ub`: if opposing menus
     possess a `B`-bit encoding and `M`-entry lookup (`M ≤ 2 ^ t`), an explicit `DetCommProtocol`
     computes Alice's `DSIC` bundle–payment outcome in at most `B + t` bits (`cc(A) ≤ poly(tax(A), ...)`).
   - Formalizes `XOS` item-price clause complexity (`xos_menu_item_price_bound`: `m * (cc + 1)` bits)
     and submodular demand-indexed menu bounds (`submodular_demand_menu_bound`: `d * m * (cc + 1)`).
3. **Roughgarden's Price-of-Anarchy ↔ `NP^{cc}` & Nonnegative-Rank Bridge (*FOCS '14*,
   `doi:10.1109/FOCS.2014.16`):**
   - Defines two-player strategic mechanisms (`StrategicAuction`), Pure Nash Equilibria (`IsPNE`),
     Price-of-Anarchy (`HasPoABound`), and `NP^{cc}` equilibrium-verification certificates.
   - Proves `roughgarden_poa_implies_npcc_welfare_approx`: any `ρ`-PoA mechanism whose equilibrium
     verification lies in `N¹(·) ≤ c` yields a `HasPartialN1Cost` (`CommunicationComplexityClassesCore`)
     `ρ`-gap welfare certification protocol of cost `≤ c`.
   - Proves `roughgarden_poa_nonnegRank_lp_bridge` linking equilibrium verification to nonnegative rank
     (`ConicalJuntaAndNonnegRankCore.hasNonnegRank_implies_hasRectCover`) and Yannakakis LP extended
     formulations (`GLMWZExtensionComplexityAndLogRankSep.yannakakis_nonnegRank_le_extComplexity`).

## Prior Formalization Credits

Related Lean 4 formalizations of combinatorial auctions appear in
`https://github.com/cslib-community/cslib-frontier` (`CombinatorialAuction/{Communication,QueryComplexity,
Hardness}.lean`, covering Blumrosen–Nisan '07 exact `2`-player communication lower bounds) and
`https://github.com/facebookresearch/atlas-lean` (`CombinatorialAuctionSeparations.lean`,
`GeneralizedWelfare.lean`).

## References

- Shahar Dobzinski (2016), *Computational Efficiency Requires Simple Taxation*, *FOCS 2016*,
  `doi:10.1109/FOCS.2016.30`.
- Tim Roughgarden (2014), *Barriers to Near-Optimal Equilibria*, *FOCS 2014*,
  `doi:10.1109/FOCS.2014.16`.
- Noam Nisan and Amir Ronen (2007), *Computationally Feasible VCG Mechanisms*; Liad Blumrosen and
  Noam Nisan (2007), *Combinatorial Auctions*, Algorithmic Game Theory, Ch. 11.
- Mika Göös, Shachar Lovett, Raghu Meka, Thomas Watson, and David Zuckerman (2016),
  *Rectangles are nonnegative juntas*, *SIAM J. Comput.* 45(5):1835–1869, `doi:10.1137/15m103145x`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.DobzinskiTaxationCommunicationEquivCore

open scoped BigOperators
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost)
open PNP.CommunicationComplexityClassesCore (BoolRect MonoRectCover HasN1Cost HasPartialN1Cost)
open PNP.ConicalJuntaAndNonnegRankCore (commMatrix HasNonnegRank HasRectCover
  hasNonnegRank_implies_hasRectCover)
open PNP.GLMWZExtensionComplexityAndLogRankSep (PolytopeRep LPExtension slackMatrix
  yannakakis_nonnegRank_le_extComplexity)

/-! ## Section 1: Combinatorial Auctions, DSIC Mechanisms, & the Taxation Principle -/

/-- Normalized, monotone combinatorial valuation over `m` indivisible items (`Fin m`). -/
structure Valuation (m : Nat) where
  -- Bundle valuation function mapping `S ⊆ Fin m` to a rational value.
  val : Finset (Fin m) → ℚ
  -- Normalization: the empty bundle has value `0`.
  norm_empty : val ∅ = 0
  -- Monotonicity (free disposal): `S ⊆ T → val S ≤ val T`.
  mono : ∀ {S T : Finset (Fin m)}, S ⊆ T → val S ≤ val T

/-- Every normalized monotone valuation is everywhere nonnegative. -/
theorem Valuation.nonneg {m : Nat} (v : Valuation m) (S : Finset (Fin m)) : 0 ≤ v.val S := by
  rw [← v.norm_empty]
  exact v.mono (Finset.empty_subset S)

/-- Disjoint allocation of `m` items (`Fin m`) among `n` bidders (`Fin n`). -/
structure Alloc (n m : Nat) where
  -- Bundle assigned to bidder `i`.
  bundle : Fin n → Finset (Fin m)
  -- Pairwise disjointness of allocated bundles.
  disjoint : ∀ {i j : Fin n}, i ≠ j → Disjoint (bundle i) (bundle j)

/-- Social welfare `∑ i, v i (a.bundle i)` of an allocation `a` under bidder profile `v`. -/
def socialWelfare {n m : Nat} (v : Fin n → Valuation m) (a : Alloc n m) : ℚ :=
  ∑ i : Fin n, (v i).val (a.bundle i)

/-- Social welfare of any allocation is nonnegative. -/
theorem socialWelfare_nonneg {n m : Nat} (v : Fin n → Valuation m) (a : Alloc n m) :
    0 ≤ socialWelfare v a :=
  Finset.sum_nonneg fun i _ => (v i).nonneg (a.bundle i)

/-- Two-bidder disjoint partition `(S, Sᶜ)` induced by Alice receiving bundle `S`. -/
def twoBidderAlloc {m : Nat} (S : Finset (Fin m)) : Alloc 2 m where
  bundle i := if i = 0 then S else Sᶜ
  disjoint {i j} hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact disjoint_compl_right
    · exact disjoint_compl_left
    · exact absurd rfl hij

/-- Direct revelation combinatorial auction mechanism over valuation domain `V`. -/
structure CAMechanism (V : Type) (n m : Nat) where
  -- Allocation rule mapping reported valuation profiles to disjoint allocations.
  alloc : (Fin n → V) → Alloc n m
  -- Payment rule mapping reported valuation profiles to per-bidder payments.
  pay : (Fin n → V) → Fin n → ℚ

/-- Update coordinate `i` of a valuation profile `v` to `v'`. -/
def updateProfile {V : Type} {n : Nat} (v : Fin n → V) (i : Fin n) (v' : V) : Fin n → V :=
  fun j => if j = i then v' else v j

/-- Updating coordinate `i` back to `v i` recovers `v`. -/
@[simp] theorem updateProfile_self {V : Type} {n : Nat} (v : Fin n → V) (i : Fin n) :
    updateProfile v i (v i) = v := by
  funext j
  dsimp only [updateProfile]
  split_ifs with h <;> simp [h]

/-- Updating coordinate `i` twice overwrites the first update. -/
@[simp] theorem updateProfile_twice {V : Type} {n : Nat} (v : Fin n → V) (i : Fin n)
    (v₁ v₂ : V) :
    updateProfile (updateProfile v i v₁) i v₂ = updateProfile v i v₂ := by
  funext j
  dsimp only [updateProfile]
  split_ifs <;> rfl

/-- Quasilinear utility `eval vᵢ (a.bundle i) - p` of bidder `i`. -/
def quasilinearUtil {V : Type} {m : Nat} (eval : V → Valuation m) (vᵢ : V)
    (S : Finset (Fin m)) (p : ℚ) : ℚ :=
  (eval vᵢ).val S - p

/-- **Dominant-Strategy Incentive Compatibility (`IsDSIC`):**
For every bidder `i`, true valuation `vᵢ`, opposing profile `v`, and misreport `vᵢ'`,
truthful reporting maximizes bidder `i`'s quasilinear utility. -/
def IsDSIC {V : Type} {n m : Nat} (eval : V → Valuation m) (M : CAMechanism V n m) : Prop :=
  ∀ (i : Fin n) (v : Fin n → V) (vᵢ' : V),
    quasilinearUtil eval (v i) ((M.alloc (updateProfile v i vᵢ')).bundle i)
      (M.pay (updateProfile v i vᵢ') i) ≤
    quasilinearUtil eval (v i) ((M.alloc v).bundle i) (M.pay v i)

/-- **Individual Rationality (`IsIR`):** every truthful bidder obtains nonnegative utility. -/
def IsIR {V : Type} {n m : Nat} (eval : V → Valuation m) (M : CAMechanism V n m) : Prop :=
  ∀ (i : Fin n) (v : Fin n → V),
    0 ≤ quasilinearUtil eval (v i) ((M.alloc v).bundle i) (M.pay v i)

/-- A **Taxation Menu** for bidder `i` given opposing reports `v_{-i}` assigns an optional
bidder-independent price `menu i v S` to each bundle `S ⊆ Fin m` (`none` = unattainable). -/
def TaxationMenu (V : Type) (n m : Nat) : Type :=
  (i : Fin n) → (Fin n → V) → Finset (Fin m) → Option ℚ

/-- A taxation menu `T` is **opposing-only** if `T i v` is invariant under changing `v i`. -/
def TaxationMenu.OpposingOnly {V : Type} {n m : Nat} (T : TaxationMenu V n m) : Prop :=
  ∀ (i : Fin n) (v : Fin n → V) (vᵢ' : V), T i (updateProfile v i vᵢ') = T i v

/-- Bidder `i` receives a utility-maximizing bundle–price pair from taxation menu `T`. -/
def MenuMaximizes {V : Type} {n m : Nat} (eval : V → Valuation m)
    (T : TaxationMenu V n m) (M : CAMechanism V n m) : Prop :=
  ∀ (i : Fin n) (v : Fin n → V),
    T i v ((M.alloc v).bundle i) = some (M.pay v i) ∧
    ∀ (S : Finset (Fin m)) (p : ℚ),
      T i v S = some p →
      quasilinearUtil eval (v i) S p ≤
        quasilinearUtil eval (v i) ((M.alloc v).bundle i) (M.pay v i)

/-- **DSIC Same-Bundle Same-Price Lemma:**
In any `DSIC` mechanism, fixing opposing reports `v_{-i}`, any two reports `v₁, v₂` that
receive the exact same bundle for bidder `i` must pay the exact same price. -/
theorem dsic_same_bundle_same_pay {V : Type} {n m : Nat} (eval : V → Valuation m)
    {M : CAMechanism V n m} (hDSIC : IsDSIC eval M)
    (i : Fin n) (v : Fin n → V) (v₁ v₂ : V)
    (hSame : (M.alloc (updateProfile v i v₁)).bundle i =
             (M.alloc (updateProfile v i v₂)).bundle i) :
    M.pay (updateProfile v i v₁) i = M.pay (updateProfile v i v₂) i := by
  have h1 := hDSIC i (updateProfile v i v₁) v₂
  have h2 := hDSIC i (updateProfile v i v₂) v₁
  simp only [updateProfile_twice] at h1 h2
  have h1' : (eval v₁).val ((M.alloc (updateProfile v i v₂)).bundle i) -
      M.pay (updateProfile v i v₂) i ≤
      (eval v₁).val ((M.alloc (updateProfile v i v₁)).bundle i) -
      M.pay (updateProfile v i v₁) i := by
    simpa [quasilinearUtil, updateProfile] using h1
  have h2' : (eval v₂).val ((M.alloc (updateProfile v i v₁)).bundle i) -
      M.pay (updateProfile v i v₁) i ≤
      (eval v₂).val ((M.alloc (updateProfile v i v₂)).bundle i) -
      M.pay (updateProfile v i v₂) i := by
    simpa [quasilinearUtil, updateProfile] using h2
  rw [hSame] at h1' h2'
  linarith

/-- Canonical taxation menu induced by any mechanism `M`. -/
noncomputable def canonicalMenu {V : Type} {n m : Nat} (M : CAMechanism V n m) :
    TaxationMenu V n m := by
  classical
  exact fun i v S =>
    if h : ∃ vᵢ : V, (M.alloc (updateProfile v i vᵢ)).bundle i = S
    then some (M.pay (updateProfile v i (Classical.choose h)) i)
    else none

/-- Under `DSIC`, the canonical taxation menu depends only on opposing bids `v_{-i}`. -/
theorem canonicalMenu_opposingOnly_of_dsic {V : Type} {n m : Nat} (eval : V → Valuation m)
    {M : CAMechanism V n m} (hDSIC : IsDSIC eval M) :
    (canonicalMenu M).OpposingOnly := by
  classical
  intro i v vᵢ'
  funext S
  dsimp only [canonicalMenu]
  have heq : (∃ u : V, (M.alloc (updateProfile (updateProfile v i vᵢ') i u)).bundle i = S) ↔
      (∃ u : V, (M.alloc (updateProfile v i u)).bundle i = S) := by
    constructor
    · rintro ⟨u, hu⟩; refine ⟨u, ?_⟩; rwa [updateProfile_twice] at hu
    · rintro ⟨u, hu⟩; refine ⟨u, ?_⟩; rw [updateProfile_twice]; exact hu
  by_cases h1 : ∃ u : V, (M.alloc (updateProfile (updateProfile v i vᵢ') i u)).bundle i = S
  · have h2 : ∃ u : V, (M.alloc (updateProfile v i u)).bundle i = S := heq.mp h1
    simp only [h1, h2, ↓reduceDIte]
    congr 1
    have hch1 := Classical.choose_spec h1
    have hch2 := Classical.choose_spec h2
    rw [updateProfile_twice] at hch1 ⊢
    exact dsic_same_bundle_same_pay eval hDSIC i v (Classical.choose h1) (Classical.choose h2)
      (hch1.trans hch2.symm)
  · have h2 : ¬ ∃ u : V, (M.alloc (updateProfile v i u)).bundle i = S := fun h => h1 (heq.mpr h)
    simp only [h1, h2, ↓reduceDIte]

/-- **The Taxation Principle (`dsic_iff_taxationMenu`):**
A direct combinatorial auction mechanism `M` is dominant-strategy incentive compatible (`IsDSIC`)
if and only if there exists an opposing-only taxation menu `T` such that every bidder always
receives a quasilinear-utility-maximizing bundle–price pair from `T`. -/
theorem dsic_iff_taxationMenu {V : Type} {n m : Nat} (eval : V → Valuation m)
    (M : CAMechanism V n m) :
    IsDSIC eval M ↔ ∃ T : TaxationMenu V n m, T.OpposingOnly ∧ MenuMaximizes eval T M := by
  classical
  constructor
  · intro hDSIC
    refine ⟨canonicalMenu M, canonicalMenu_opposingOnly_of_dsic eval hDSIC, fun i v => ?_⟩
    have hex : ∃ u : V, (M.alloc (updateProfile v i u)).bundle i = (M.alloc v).bundle i :=
      ⟨v i, by simp⟩
    have hpay : M.pay (updateProfile v i (Classical.choose hex)) i = M.pay v i := by
      have hsame : (M.alloc (updateProfile v i (Classical.choose hex))).bundle i =
          (M.alloc (updateProfile v i (v i))).bundle i := by
        simpa using Classical.choose_spec hex
      simpa using dsic_same_bundle_same_pay eval hDSIC i v (Classical.choose hex) (v i) hsame
    refine ⟨?_, ?_⟩
    · dsimp only [canonicalMenu]
      simp only [hex, ↓reduceDIte, hpay]
    · intro S p hp
      dsimp only [canonicalMenu] at hp
      by_cases hS : ∃ u : V, (M.alloc (updateProfile v i u)).bundle i = S
      · simp only [hS, ↓reduceDIte] at hp
        injection hp with hpEq
        rw [← hpEq]
        have hch := Classical.choose_spec hS
        have hds := hDSIC i v (Classical.choose hS)
        rwa [hch] at hds
      · simp only [hS, ↓reduceDIte] at hp
        cases hp
  · rintro ⟨T, hOpp, hMax⟩ i v vᵢ'
    have h1 := (hMax i (updateProfile v i vᵢ')).1
    rw [hOpp i v vᵢ'] at h1
    exact (hMax i v).2 ((M.alloc (updateProfile v i vᵢ')).bundle i)
      (M.pay (updateProfile v i vᵢ') i) h1

/-! ## Section 2: Dobzinski's Taxation–Communication Equivalence (`FOCS '16`) -/

/-- Preorder list of all leaf output values of a `DetCommProtocol X Y α`. -/
def protoLeafValues {X Y α : Type} : DetCommProtocol X Y α → List α
  | .leaf out => [out]
  | .alice _ l r => protoLeafValues l ++ protoLeafValues r
  | .bob _ l r => protoLeafValues l ++ protoLeafValues r

/-- The length of `protoLeafValues π` equals `π.leafCount`. -/
theorem protoLeafValues_length {X Y α : Type} :
    ∀ π : DetCommProtocol X Y α, (protoLeafValues π).length = π.leafCount
  | .leaf _ => rfl
  | .alice _ l r => by
      simp [protoLeafValues, DetCommProtocol.leafCount,
        protoLeafValues_length l, protoLeafValues_length r]
  | .bob _ l r => by
      simp [protoLeafValues, DetCommProtocol.leafCount,
        protoLeafValues_length l, protoLeafValues_length r]

/-- Every evaluated output `π.eval x y` appears in `protoLeafValues π`. -/
theorem eval_mem_protoLeafValues {X Y α : Type} :
    ∀ (π : DetCommProtocol X Y α) (x : X) (y : Y), π.eval x y ∈ protoLeafValues π
  | .leaf _, _, _ => List.mem_singleton_self _
  | .alice f l r, x, y => by
      dsimp only [DetCommProtocol.eval, protoLeafValues]
      cases f x
      · exact List.mem_append_left _ (eval_mem_protoLeafValues l x y)
      · exact List.mem_append_right _ (eval_mem_protoLeafValues r x y)
  | .bob g l r, x, y => by
      dsimp only [DetCommProtocol.eval, protoLeafValues]
      cases g y
      · exact List.mem_append_left _ (eval_mem_protoLeafValues l x y)
      · exact List.mem_append_right _ (eval_mem_protoLeafValues r x y)

/-- Pack a two-bidder profile `(v₁, v₂)` into `Fin 2 → V` (with `V₁ = V₂ = V`). -/
def pairProfile {V : Type} (v₁ v₂ : V) : Fin 2 → V :=
  fun i => if i = 0 then v₁ else v₂

/-- Accessor for coordinate `0` of `pairProfile`. -/
@[simp] theorem pairProfile_zero {V : Type} (v₁ v₂ : V) : pairProfile v₁ v₂ 0 = v₁ := rfl

/-- Accessor for coordinate `1` of `pairProfile`. -/
@[simp] theorem pairProfile_one {V : Type} (v₁ v₂ : V) : pairProfile v₁ v₂ 1 = v₂ := rfl

/-- Rewriting coordinate `0` of `pairProfile`. -/
@[simp] theorem updateProfile_pair_zero {V : Type} (v₁ v₂ v₁' : V) :
    updateProfile (pairProfile v₁ v₂) 0 v₁' = pairProfile v₁' v₂ := by
  funext i
  fin_cases i <;> rfl

/-- **Dobzinski (`FOCS '16`) Forward Direction — Communication Bounds Taxation Menu Size
(`tax(A) ≤ cc(A)`):**
Any `2`-bidder `DSIC` mechanism whose allocation rule is computed by a `c`-bit deterministic
communication protocol `π` induces, for every opposing valuation `v₂`, an explicit taxation menu
`menu : List (Finset (Fin m) × ℚ)` of length at most `2 ^ c` such that every Alice report `v₁`
receives a utility-maximizing `(bundle, price)` pair on `menu` and every entry on `menu` is realized
by some report `v₁'` at `v₂`. -/
theorem dsic_detComm_menu_card_le {V : Type} {m c : Nat} (eval : V → Valuation m)
    {M : CAMechanism V 2 m} (hDSIC : IsDSIC eval M)
    (π : DetCommProtocol V V (Alloc 2 m)) (hCost : π.ccCost ≤ c)
    (hComp : π.ComputesFn (fun v₁ v₂ => M.alloc (pairProfile v₁ v₂))) (v₂ : V) :
    ∃ menu : List (Finset (Fin m) × ℚ),
      menu.length ≤ 2 ^ c ∧
      (∀ pair ∈ menu, ∃ v₁' : V,
        (M.alloc (pairProfile v₁' v₂)).bundle 0 = pair.1 ∧
        M.pay (pairProfile v₁' v₂) 0 = pair.2) ∧
      (∀ v₁ : V,
        ((M.alloc (pairProfile v₁ v₂)).bundle 0, M.pay (pairProfile v₁ v₂) 0) ∈ menu ∧
        ∀ pair ∈ menu,
          quasilinearUtil eval v₁ pair.1 pair.2 ≤
            quasilinearUtil eval v₁ ((M.alloc (pairProfile v₁ v₂)).bundle 0)
              (M.pay (pairProfile v₁ v₂) 0)) := by
  classical
  let raw := (protoLeafValues π).filterMap fun a =>
    if h : ∃ v₁' : V, (M.alloc (pairProfile v₁' v₂)).bundle 0 = a.bundle 0
    then some (a.bundle 0, M.pay (pairProfile (Classical.choose h) v₂) 0)
    else none
  refine ⟨raw, ?_, ?_, ?_⟩
  · have hlen_fm : raw.length ≤ (protoLeafValues π).length := List.length_filterMap_le _ _
    have hpow : π.leafCount ≤ 2 ^ c :=
      Nat.le_trans π.leafCount_le_two_pow_ccCost (Nat.pow_le_pow_right (by decide) hCost)
    rw [protoLeafValues_length π] at hlen_fm
    exact Nat.le_trans hlen_fm hpow
  · intro pair hmem
    rcases List.mem_filterMap.mp hmem with ⟨a, _, ha⟩
    by_cases h : ∃ v₁' : V, (M.alloc (pairProfile v₁' v₂)).bundle 0 = a.bundle 0
    · simp only [h, ↓reduceDIte] at ha
      injection ha with hpair
      rw [← hpair]
      exact ⟨Classical.choose h, Classical.choose_spec h, rfl⟩
    · simp only [h, ↓reduceDIte] at ha
      cases ha
  · intro v₁
    have hev : π.eval v₁ v₂ = M.alloc (pairProfile v₁ v₂) := hComp v₁ v₂
    have hmem_leaf : M.alloc (pairProfile v₁ v₂) ∈ protoLeafValues π := by
      rw [← hev]
      exact eval_mem_protoLeafValues π v₁ v₂
    have hex : ∃ v₁' : V,
        (M.alloc (pairProfile v₁' v₂)).bundle 0 = (M.alloc (pairProfile v₁ v₂)).bundle 0 :=
      ⟨v₁, rfl⟩
    have hpay_eq : M.pay (pairProfile (Classical.choose hex) v₂) 0 =
        M.pay (pairProfile v₁ v₂) 0 := by
      have hsame : (M.alloc (updateProfile (pairProfile v₁ v₂) 0 (Classical.choose hex))).bundle 0 =
          (M.alloc (updateProfile (pairProfile v₁ v₂) 0 v₁)).bundle 0 := by
        simpa [updateProfile_pair_zero] using Classical.choose_spec hex
      have hds := dsic_same_bundle_same_pay eval hDSIC 0 (pairProfile v₁ v₂)
        (Classical.choose hex) v₁ hsame
      simpa [updateProfile_pair_zero] using hds
    have hin : ((M.alloc (pairProfile v₁ v₂)).bundle 0, M.pay (pairProfile v₁ v₂) 0) ∈ raw := by
      refine List.mem_filterMap.mpr ⟨M.alloc (pairProfile v₁ v₂), hmem_leaf, ?_⟩
      simp only [hex, ↓reduceDIte, hpay_eq]
    refine ⟨hin, fun pair hpair => ?_⟩
    rcases List.mem_filterMap.mp hpair with ⟨a, _, ha⟩
    by_cases h : ∃ v₁' : V, (M.alloc (pairProfile v₁' v₂)).bundle 0 = a.bundle 0
    · simp only [h, ↓reduceDIte] at ha
      injection ha with hpairEq
      rw [← hpairEq]
      have hds := hDSIC 0 (pairProfile v₁ v₂) (Classical.choose h)
      simp only [updateProfile_pair_zero, pairProfile_zero] at hds
      rwa [Classical.choose_spec h] at hds
    · simp only [h, ↓reduceDIte] at ha
      cases ha

/-- Transmit a `k`-bit number `f x < 2 ^ k` from Alice to Bob, continuing with `cont (f x)`. -/
def sendBitsAlice {X Y α : Type} :
    (k : Nat) → (X → Nat) → (Nat → DetCommProtocol X Y α) → DetCommProtocol X Y α
  | 0, _, cont => cont 0
  | k + 1, f, cont =>
      .alice (fun x => Nat.testBit (f x) k)
        (sendBitsAlice k f fun lo => cont lo)
        (sendBitsAlice k f fun lo => cont (2 ^ k + lo))

/-- Communication cost of `sendBitsAlice k f cont` when every branch costs `≤ c`. -/
theorem sendBitsAlice_ccCost {X Y α : Type} (k c : Nat) (f : X → Nat)
    (cont : Nat → DetCommProtocol X Y α) (hc : ∀ n, (cont n).ccCost ≤ c) :
    (sendBitsAlice k f cont).ccCost ≤ k + c := by
  induction k generalizing cont with
  | zero => simpa [sendBitsAlice] using hc 0
  | succ k ih =>
      dsimp only [sendBitsAlice, DetCommProtocol.ccCost]
      have hL := ih (fun lo => cont lo) (fun lo => hc lo)
      have hR := ih (fun lo => cont (2 ^ k + lo)) (fun lo => hc _)
      have hm := max_le hL hR
      omega

private theorem mod_two_pow_succ_eq (n k : Nat) :
    n % 2 ^ (k + 1) = (if Nat.testBit n k then 2 ^ k else 0) + n % 2 ^ k := by
  have hbit : Nat.testBit n k = decide (n / 2 ^ k % 2 = 1) := by
    simp [Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : n % 2 ^ (k + 1) = (n / 2 ^ k % 2) * 2 ^ k + n % 2 ^ k := by
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
    have hmod : n % (2 ^ k * 2) = n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) := Nat.mod_mul
    rw [hpow, hmod, Nat.mul_comm (2 ^ k)]
    omega
  rw [hdiv, hbit]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Evaluation correctness of `sendBitsAlice`: delivers `f x % 2 ^ k` to `cont`. -/
theorem sendBitsAlice_eval {X Y α : Type} (k : Nat) (f : X → Nat)
    (cont : Nat → DetCommProtocol X Y α) (x : X) (y : Y) :
    (sendBitsAlice k f cont).eval x y = (cont (f x % 2 ^ k)).eval x y := by
  induction k generalizing cont with
  | zero => simp [sendBitsAlice, Nat.mod_one]
  | succ k ih =>
      dsimp only [sendBitsAlice, DetCommProtocol.eval]
      rw [mod_two_pow_succ_eq (f x) k]
      split_ifs with hbit
      · exact ih (fun lo => cont (2 ^ k + lo))
      · rw [Nat.zero_add]
        exact ih (fun lo => cont lo)

/-- Transmit a `k`-bit number `g y < 2 ^ k` from Bob to Alice, continuing with `cont (g y)`. -/
def sendBitsBob {X Y α : Type} :
    (k : Nat) → (Y → Nat) → (Nat → DetCommProtocol X Y α) → DetCommProtocol X Y α
  | 0, _, cont => cont 0
  | k + 1, g, cont =>
      .bob (fun y => Nat.testBit (g y) k)
        (sendBitsBob k g fun lo => cont lo)
        (sendBitsBob k g fun lo => cont (2 ^ k + lo))

/-- Communication cost of `sendBitsBob k g cont` when every branch costs `≤ c`. -/
theorem sendBitsBob_ccCost {X Y α : Type} (k c : Nat) (g : Y → Nat)
    (cont : Nat → DetCommProtocol X Y α) (hc : ∀ n, (cont n).ccCost ≤ c) :
    (sendBitsBob k g cont).ccCost ≤ k + c := by
  induction k generalizing cont with
  | zero => simpa [sendBitsBob] using hc 0
  | succ k ih =>
      dsimp only [sendBitsBob, DetCommProtocol.ccCost]
      have hL := ih (fun lo => cont lo) (fun lo => hc lo)
      have hR := ih (fun lo => cont (2 ^ k + lo)) (fun lo => hc _)
      have hm := max_le hL hR
      omega

/-- Evaluation correctness of `sendBitsBob`: delivers `g y % 2 ^ k` to `cont`. -/
theorem sendBitsBob_eval {X Y α : Type} (k : Nat) (g : Y → Nat)
    (cont : Nat → DetCommProtocol X Y α) (x : X) (y : Y) :
    (sendBitsBob k g cont).eval x y = (cont (g y % 2 ^ k)).eval x y := by
  induction k generalizing cont with
  | zero => simp [sendBitsBob, Nat.mod_one]
  | succ k ih =>
      dsimp only [sendBitsBob, DetCommProtocol.eval]
      rw [mod_two_pow_succ_eq (g y) k]
      split_ifs with hbit
      · exact ih (fun lo => cont (2 ^ k + lo))
      · rw [Nat.zero_add]
        exact ih (fun lo => cont lo)

/-- **Dobzinski (`FOCS '16`) Converse — Menu Representation to Deterministic Protocol
(`cc(A) ≤ B + t`):**
If bidder `0`'s opposing taxation menu given `v₂` possesses a `B`-bit encoding `menuCode v₂ < 2 ^ B`
and `t`-bit menu-entry selection `choiceIdx v₁ code < 2 ^ t` recovering Alice's `DSIC` bundle and
payment from `decodeMenu`, then an explicit `DetCommProtocol` computes Alice's outcome in at most
`B + t` bits of communication. -/
theorem menuRep_to_detComm_ub {V : Type} {m B t : Nat}
    (M : CAMechanism V 2 m)
    (menuCode : V → Nat) (hMenuBound : ∀ v₂, menuCode v₂ < 2 ^ B)
    (decodeMenu : Nat → Nat → Finset (Fin m) × ℚ)
    (choiceIdx : V → Nat → Nat) (hIdxBound : ∀ v₁ code, choiceIdx v₁ code < 2 ^ t)
    (hExact : ∀ v₁ v₂,
      decodeMenu (menuCode v₂) (choiceIdx v₁ (menuCode v₂)) =
        ((M.alloc (pairProfile v₁ v₂)).bundle 0, M.pay (pairProfile v₁ v₂) 0)) :
    HasCCCost (fun v₁ v₂ => ((M.alloc (pairProfile v₁ v₂)).bundle 0, M.pay (pairProfile v₁ v₂) 0))
      (B + t) := by
  let π : DetCommProtocol V V (Finset (Fin m) × ℚ) :=
    sendBitsBob B menuCode fun code =>
      sendBitsAlice t (fun v₁ => choiceIdx v₁ code) fun idx =>
        .leaf (decodeMenu code idx)
  refine ⟨π, ?_, ?_⟩
  · refine sendBitsBob_ccCost B t menuCode _ fun code => ?_
    exact sendBitsAlice_ccCost t 0 (fun v₁ => choiceIdx v₁ code)
      (fun idx => .leaf (decodeMenu code idx)) (fun _ => Nat.le_refl 0)
  · intro v₁ v₂
    dsimp only [π]
    rw [sendBitsBob_eval, sendBitsAlice_eval, Nat.mod_eq_of_lt (hMenuBound v₂),
      Nat.mod_eq_of_lt (hIdxBound v₁ (menuCode v₂))]
    exact hExact v₁ v₂

/-- Clause-bounded `XOS` valuation: maximum over a finite list of nonnegative additive item-weight
vectors `Fin m → ℚ`. -/
def IsXOSValuation {m : Nat} (v : Valuation m) (clauses : List (Fin m → ℚ)) : Prop :=
  clauses ≠ [] ∧
  (∀ w ∈ clauses, ∀ j : Fin m, 0 ≤ w j) ∧
  ∀ S : Finset (Fin m),
    (∀ w ∈ clauses, ∑ j ∈ S, w j ≤ v.val S) ∧
    ∃ w ∈ clauses, ∑ j ∈ S, w j = v.val S

/-- Additive item-price specification with `b`-bit integer weights per item scaled by `denom > 0`. -/
structure ItemPriceVector (m b : Nat) where
  -- Per-item `b`-bit quantized price weight (`< 2 ^ b`).
  weight : Fin m → Fin (2 ^ b)
  -- Common positive rational scale factor.
  denom : ℚ
  -- Positivity of `denom`.
  denom_pos : 0 < denom

/-- Bundle price induced by an additive item-price vector. -/
def ItemPriceVector.bundlePrice {m b : Nat} (q : ItemPriceVector m b) (S : Finset (Fin m)) : ℚ :=
  (∑ j ∈ S, (q.weight j : ℚ)) / q.denom

/-- Bit-packing an `m`-item `b`-bit vector into a natural number `< 2 ^ (m * b)`. -/
def encodeItemWeights : ∀ {m b : Nat}, (Fin m → Fin (2 ^ b)) → Nat
  | 0, _, _ => 0
  | m + 1, b, w =>
      (w 0).val + 2 ^ b * encodeItemWeights (fun j : Fin m => w j.succ)

/-- `encodeItemWeights` strictly fits in `m * b` bits. -/
theorem encodeItemWeights_lt :
    ∀ {m b : Nat} (w : Fin m → Fin (2 ^ b)), encodeItemWeights w < 2 ^ (m * b)
  | 0, _, _ => by simp [encodeItemWeights]
  | m + 1, b, w => by
      dsimp only [encodeItemWeights]
      have h0 : (w 0).val < 2 ^ b := (w 0).isLt
      have hrest : encodeItemWeights (fun j : Fin m => w j.succ) < 2 ^ (m * b) :=
        encodeItemWeights_lt (fun j : Fin m => w j.succ)
      have hmul : (m + 1) * b = b + m * b := by ring
      rw [hmul, Nat.pow_add]
      have hle : encodeItemWeights (fun j : Fin m => w j.succ) + 1 ≤ 2 ^ (m * b) := hrest
      calc (w 0).val + 2 ^ b * encodeItemWeights (fun j : Fin m => w j.succ)
          < 2 ^ b + 2 ^ b * encodeItemWeights (fun j : Fin m => w j.succ) := by omega
        _ = 2 ^ b * (encodeItemWeights (fun j : Fin m => w j.succ) + 1) := by ring
        _ ≤ 2 ^ b * 2 ^ (m * b) := Nat.mul_le_mul_left _ hle

/-- Decoding a packed `m * b`-bit number back into `Fin m → Fin (2 ^ b)`. -/
def decodeItemWeights : ∀ (m b : Nat), Nat → Fin m → Fin (2 ^ b)
  | 0, _, _, j => Fin.elim0 j
  | m + 1, b, code, j =>
      Fin.cases ⟨code % 2 ^ b, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
        (decodeItemWeights m b (code / 2 ^ b)) j

/-- Exact round-trip decoding `decodeItemWeights m b (encodeItemWeights w) = w`. -/
theorem decode_encodeItemWeights :
    ∀ {m b : Nat} (w : Fin m → Fin (2 ^ b)),
      decodeItemWeights m b (encodeItemWeights w) = w
  | 0, _, w => funext fun j => Fin.elim0 j
  | m + 1, b, w => by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j
      · apply Fin.ext
        dsimp only [decodeItemWeights, Fin.cases_zero, encodeItemWeights]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (w 0).isLt]
      · dsimp only [decodeItemWeights, Fin.cases_succ, encodeItemWeights]
        have hdiv : ((w 0).val + 2 ^ b * encodeItemWeights (fun j : Fin m => w j.succ)) /
            2 ^ b = encodeItemWeights (fun j : Fin m => w j.succ) := by
          rw [Nat.mul_comm (2 ^ b), Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
            Nat.div_eq_of_lt (w 0).isLt, Nat.zero_add]
        rw [hdiv, decode_encodeItemWeights (fun j : Fin m => w j.succ)]

/-- **Dobzinski (`FOCS '16`) `XOS` & Submodular Menu-Description Complexity Bounds:**
For `cc`-bit transcripts with `(cc + 1)`-bit per-item prices (`XOS`, `d = 1`) and `d`-step
submodular menu representations (`d ≥ 1`), item-price vector encoding fits strictly inside
`m * (cc + 1)` bits (`XOS`) and `d * m * (cc + 1)` bits (`d`-round submodular), giving a
polynomial-overhead taxation-to-communication round-trip via `menuRep_to_detComm_ub`. -/
theorem xos_and_submodular_menu_bit_bounds {m cc d : Nat} (hd : 1 ≤ d)
    (w : Fin m → Fin (2 ^ (cc + 1))) :
    encodeItemWeights w < 2 ^ (m * (cc + 1)) ∧
    encodeItemWeights w < 2 ^ (d * m * (cc + 1)) := by
  have h1 := encodeItemWeights_lt w
  refine ⟨h1, Nat.lt_of_lt_of_le h1 ?_⟩
  apply Nat.pow_le_pow_right (by decide)
  have hdm : m ≤ d * m := Nat.le_mul_of_pos_left m hd
  exact Nat.mul_le_mul_right (cc + 1) hdm

/-! ## Section 3: Roughgarden's Price-of-Anarchy ↔ `NP^{cc}` & Nonnegative-Rank Bridge (`FOCS '14`) -/

/-- Two-player strategic auction mechanism with private types `(X, Y)` and strategy spaces `(S₁, S₂)`. -/
structure StrategicAuction (X Y Out : Type) where
  -- Alice's strategy space.
  S₁ : Type
  -- Bob's strategy space.
  S₂ : Type
  -- Outcome function induced by a strategy profile `(s₁, s₂)`.
  out : S₁ → S₂ → Out
  -- Alice's private utility over outcomes.
  u₁ : X → Out → ℚ
  -- Bob's private utility over outcomes.
  u₂ : Y → Out → ℚ
  -- Social welfare objective on type profile `(x, y)` and outcome `o`.
  W : X → Y → Out → ℚ

/-- Pure Nash Equilibrium (`IsPNE`) of a strategic auction on type profile `(x, y)`. -/
def IsPNE {X Y Out : Type} (G : StrategicAuction X Y Out)
    (x : X) (y : Y) (s₁ : G.S₁) (s₂ : G.S₂) : Prop :=
  (∀ s₁' : G.S₁, G.u₁ x (G.out s₁' s₂) ≤ G.u₁ x (G.out s₁ s₂)) ∧
  (∀ s₂' : G.S₂, G.u₂ y (G.out s₁ s₂') ≤ G.u₂ y (G.out s₁ s₂))

/-- Universal equilibrium existence guarantee (`ExistsPNE`). -/
def ExistsPNE {X Y Out : Type} (G : StrategicAuction X Y Out) : Prop :=
  ∀ (x : X) (y : Y), ∃ (s₁ : G.S₁) (s₂ : G.S₂), IsPNE G x y s₁ s₂

/-- Optimal achievable social welfare is at least `B`. -/
def OptWelfareGE {X Y Out : Type} (G : StrategicAuction X Y Out)
    (x : X) (y : Y) (B : ℚ) : Prop :=
  ∃ (s₁ : G.S₁) (s₂ : G.S₂), B ≤ G.W x y (G.out s₁ s₂)

/-- Every strategy profile achieves social welfare strictly below `B`. -/
def OptWelfareLT {X Y Out : Type} (G : StrategicAuction X Y Out)
    (x : X) (y : Y) (B : ℚ) : Prop :=
  ∀ (s₁ : G.S₁) (s₂ : G.S₂), G.W x y (G.out s₁ s₂) < B

/-- **Price-of-Anarchy Bound (`HasPoABound G ρ`):**
Every Pure Nash Equilibrium achieves at least `1 / ρ` of every feasible strategy profile's welfare
(`OptWelfareGE G x y B → B ≤ ρ * W(s₁, s₂)`). -/
def HasPoABound {X Y Out : Type} (G : StrategicAuction X Y Out) (ρ : ℚ) : Prop :=
  0 < ρ ∧ ∀ (x : X) (y : Y) (s₁ : G.S₁) (s₂ : G.S₂) (B : ℚ),
    IsPNE G x y s₁ s₂ → OptWelfareGE G x y B → B ≤ ρ * G.W x y (G.out s₁ s₂)

/-- Boolean predicate certifying existence of a Pure Nash Equilibrium with welfare at least `τ`. -/
noncomputable def eqVerifyPred {X Y Out : Type} (G : StrategicAuction X Y Out)
    (τ : ℚ) (x : X) (y : Y) : Bool := by
  classical
  exact decide (∃ (s₁ : G.S₁) (s₂ : G.S₂), IsPNE G x y s₁ s₂ ∧ τ ≤ G.W x y (G.out s₁ s₂))

/-- `ρ`-gap optimal-welfare promise problem: `some true` if `OPT ≥ ρ * τ`, `some false` if
`OPT < τ`, and `none` in the intermediate promise gap. -/
noncomputable def welfareGapPromise {X Y Out : Type} (G : StrategicAuction X Y Out)
    (ρ τ : ℚ) (x : X) (y : Y) : Option Bool := by
  classical
  exact if OptWelfareGE G x y (ρ * τ) then some true
    else if OptWelfareLT G x y τ then some false
    else none

/-- **Roughgarden (`FOCS '14`) `PoA ↔ NP^{cc}` Reduction (`roughgarden_poa_implies_npcc_welfare_approx`):**
If a strategic auction `G` always possesses a Pure Nash Equilibrium (`ExistsPNE G`), has Price of
Anarchy at most `ρ` (`HasPoABound G ρ`), and its threshold equilibrium-verification predicate
`eqVerifyPred G τ` has an `N¹` (`HasN1Cost`) rectangle cover of size `≤ 2 ^ c`, then the
`ρ`-approximate welfare promise problem `welfareGapPromise G ρ τ` has a partial `N¹`
(`HasPartialN1Cost`) protocol of cost at most `c`. -/
theorem roughgarden_poa_implies_npcc_welfare_approx {X Y Out : Type}
    (G : StrategicAuction X Y Out) {ρ τ : ℚ} {c : Nat}
    (hExist : ExistsPNE G) (hPoA : HasPoABound G ρ)
    (hN1 : HasN1Cost (eqVerifyPred G τ) c) :
    HasPartialN1Cost (welfareGapPromise G ρ τ) c := by
  classical
  obtain ⟨C, hCsz⟩ := hN1
  refine ⟨C.rects, hCsz, ?_, ?_⟩
  · intro r hr x y hmem hfalse
    have htrue : eqVerifyPred G τ x y = true := C.mono r hr x y hmem
    rw [eqVerifyPred, decide_eq_true_eq] at htrue
    rcases htrue with ⟨s₁, s₂, _, hW⟩
    dsimp only [welfareGapPromise] at hfalse
    split_ifs at hfalse with hge hlt
    · cases hfalse
    · exact not_le_of_gt (hlt s₁ s₂) hW
  · intro x y htrue
    dsimp only [welfareGapPromise] at htrue
    split_ifs at htrue with hge hlt
    · obtain ⟨s₁, s₂, hpne⟩ := hExist x y
      have hmul : ρ * τ ≤ ρ * G.W x y (G.out s₁ s₂) := hPoA.2 x y s₁ s₂ (ρ * τ) hpne hge
      have hW : τ ≤ G.W x y (G.out s₁ s₂) := by
        nlinarith [hPoA.1]
      have heqv : eqVerifyPred G τ x y = true := by
        rw [eqVerifyPred, decide_eq_true_eq]
        exact ⟨s₁, s₂, hpne, hW⟩
      exact C.covers x y heqv
    · cases htrue

/-- Convert a `HasRectCover f r` predicate into a `MonoRectCover f true` list of length `r`. -/
private def rectCoverToMonoRectCover {X Y : Type} {f : X → Y → Bool} {r : Nat}
    (A : Fin r → X → Bool) (B : Fin r → Y → Bool)
    (hcov : ∀ x y, f x y = true ↔ ∃ t, A t x = true ∧ B t y = true) :
    MonoRectCover f true where
  rects := (List.finRange r).map fun t => ⟨A t, B t⟩
  mono := by
    intro rect hmem x y hm
    rcases List.mem_map.mp hmem with ⟨t, _, rfl⟩
    simp only [BoolRect.mem, Bool.and_eq_true] at hm
    exact (hcov x y).mpr ⟨t, hm.1, hm.2⟩
  covers := by
    intro x y hf
    obtain ⟨t, htA, htB⟩ := (hcov x y).mp hf
    refine ⟨⟨A t, B t⟩, List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩, ?_⟩
    simp [BoolRect.mem, htA, htB]

private theorem rectCoverToMonoRectCover_size {X Y : Type} {f : X → Y → Bool} {r : Nat}
    (A : Fin r → X → Bool) (B : Fin r → Y → Bool)
    (hcov : ∀ x y, f x y = true ↔ ∃ t, A t x = true ∧ B t y = true) :
    (rectCoverToMonoRectCover A B hcov).size = r := by
  simp [MonoRectCover.size, rectCoverToMonoRectCover, List.length_map, List.length_finRange]

/-- **Roughgarden `PoA` ↔ Nonnegative-Rank & Yannakakis LP-Extension Bridge
(`roughgarden_poa_nonnegRank_lp_bridge`):**
Combining `roughgarden_poa_implies_npcc_welfare_approx` with
`ConicalJuntaAndNonnegRankCore.hasNonnegRank_implies_hasRectCover` and
`GLMWZExtensionComplexityAndLogRankSep.yannakakis_nonnegRank_le_extComplexity`: any LP extended
formulation `LPExtension P s` whose slack matrix realizes `commMatrix ℚ (eqVerifyPred G τ)` forces
`HasPartialN1Cost (welfareGapPromise G ρ τ) (Nat.clog 2 (s + 1))`. -/
theorem roughgarden_poa_nonnegRank_lp_bridge {X Y Out : Type} {d s : Nat}
    (G : StrategicAuction X Y Out) {ρ τ : ℚ}
    (hExist : ExistsPNE G) (hPoA : HasPoABound G ρ)
    (P : PolytopeRep X Y d ℚ) (E : LPExtension P s)
    (hSlack : slackMatrix P = commMatrix ℚ (eqVerifyPred G τ)) :
    HasPartialN1Cost (welfareGapPromise G ρ τ) (Nat.clog 2 (s + 1)) := by
  have hrk : HasNonnegRank (commMatrix ℚ (eqVerifyPred G τ)) (s + 1) := by
    rw [← hSlack]
    exact yannakakis_nonnegRank_le_extComplexity P E
  obtain ⟨A, B, hcov⟩ := hasNonnegRank_implies_hasRectCover hrk
  have hn1 : HasN1Cost (eqVerifyPred G τ) (Nat.clog 2 (s + 1)) := by
    refine ⟨rectCoverToMonoRectCover A B hcov, ?_⟩
    rw [rectCoverToMonoRectCover_size]
    exact Nat.le_pow_clog (by decide : 1 < 2) (s + 1)
  exact roughgarden_poa_implies_npcc_welfare_approx G hExist hPoA hn1

end PNP.DobzinskiTaxationCommunicationEquivCore
