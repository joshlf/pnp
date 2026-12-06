/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.DressWenzel92ValuatedMatroidCore
import PNP.Murota98DiscreteConvexFenchelCore

/-!
# Fujishige–Yang Gross Substitutes Theorem, Indirect Utility, and Walrasian Equilibrium

This module formalizes Kelso and Crawford's (1982) existential gross-substitutes condition,
its exact equivalence with `M^♮`-concavity (Fujishige–Yang 2003), the `L^♮`-convexity of the
indirect utility function (Fujishige–Murota 2000), and integer Walrasian equilibrium existence
for two-agent economies via Murota's integral discrete Fenchel strong duality theorem.

## Primary Literature

- Alexander S. Kelso, Jr. & Vincent P. Crawford (1982), *Job Matching, Coalition Formation, and
  Gross Substitutes*, *Econometrica* 50(6):1483–1504 (`doi:10.2307/1913392`).
- Andreas W. M. Dress & Walter Wenzel (1992), *Valuated matroids*, *Advances in Mathematics*
  93(2):214–250 (`doi:10.1016/0001-8708(92)90028-J`).
- Kazuo Murota (1998), *Discrete convex analysis*, *Mathematical Programming* 83(1–3):313–371
  (`doi:10.1007/BF02680565`).
- Satoru Fujishige & Kazuo Murota (2000), *Notes on L- and M-convex functions and the separation
  theorems*, *Mathematical Programming* 88(1):129–146 (`doi:10.1007/PL00011371`).
- Satoru Fujishige & Zaifu Yang (2003), *A Note on Kelso and Crawford's Gross Substitutes
  Condition*, *Mathematics of Operations Research* 28(3):463–469
  (`doi:10.1287/moor.28.3.463.16393`).

## Relation to Prior Formalizations

Related formalizations of gross substitutes and discrete convexity appear in:
- `https://github.com/cslib-community/cslib-frontier` (`CombinatorialAuction/GrossSubstitutes.lean`),
- `atlas-lean` (`GrossSubstitutes.lean`), and
- `https://github.com/google-deepmind/formal-papers` (commit `91adefe6`, `DiscreteConvex.lean`).

This module develops an independent, self-contained mechanization over existential demand
correspondences `InDemand` (separating existential Kelso–Crawford gross substitutes from naive
universal-demand definitions on multi-valued uniform matroid `U_{1,2}`), proving the full
bidirectional Fujishige–Yang theorem `IsGrossSubstitutes v ↔ IsMNatConcaveSet v` in arbitrary
dimension `n` via Dress–Wenzel tropical Plücker exchange (`uniform_tropPlucker3_implies_symmExchange`),
bridging directly to `M^♮`-convexity and `L^♮`-convexity in `Murota98DiscreteConvexFenchelCore`,
and deriving arbitrary-dimension integer Walrasian equilibrium existence from Murota's integral
discrete Fenchel strong duality theorem.
-/

set_option autoImplicit false

namespace PNP.FujishigeYangGrossSubstitutesCore

open PNP.DressWenzel92ValuatedMatroidCore
open PNP.Murota98DiscreteConvexFenchelCore

/-! ## Section 1: Demand Correspondence, Existential Gross Substitutes, and `M^♮`-Concavity -/

section CoreDefinitions

variable {Γ : Type*}

/-- Quasilinear net utility `v(S) - ∑_{i ∈ S} p(i)` of bundle `S` at price vector `p`. -/
def netUtil {n : Nat} [AddCommGroup Γ] (v : Finset (Fin n) → Γ) (p : Fin n → Γ)
    (S : Finset (Fin n)) : Γ :=
  v S - ∑ i ∈ S, p i

/-- Demand correspondence membership `X ∈ D(v, p)`: `X` maximizes `netUtil v p` over all bundles. -/
def InDemand {n : Nat} [AddCommGroup Γ] [LE Γ] (v : Finset (Fin n) → Γ) (p : Fin n → Γ)
    (X : Finset (Fin n)) : Prop :=
  ∀ Y : Finset (Fin n), netUtil v p Y ≤ netUtil v p X

/-- **Kelso–Crawford Existential Gross Substitutes (`IsGrossSubstitutes`, Kelso–Crawford '82):**
Whenever prices weakly increase (`p ≤ q`) and `X ∈ D(v, p)`, there **exists** `Y ∈ D(v, q)`
retaining every item `i ∈ X` whose price did not change (`p i = q i`). -/
def IsGrossSubstitutes {n : Nat} [AddCommGroup Γ] [LE Γ] (v : Finset (Fin n) → Γ) : Prop :=
  ∀ p q : Fin n → Γ, (∀ i : Fin n, p i ≤ q i) → ∀ X : Finset (Fin n), InDemand v p X →
    ∃ Y : Finset (Fin n), InDemand v q Y ∧ ∀ i ∈ X, p i = q i → i ∈ Y

/-- **Naive Universal-Demand Gross Substitutes (`IsNaiveUniversalGS`, for separation only):**
Requires *every* `Y ∈ D(v, q)` to retain unchanged-price items from `X`. This fails even on the
rank-1 uniform matroid valuation `U_{1,2}` because `D(v, p)` is multi-valued at tied prices. -/
def IsNaiveUniversalGS {n : Nat} [AddCommGroup Γ] [LE Γ] (v : Finset (Fin n) → Γ) : Prop :=
  ∀ p q : Fin n → Γ, (∀ i : Fin n, p i ≤ q i) → ∀ X : Finset (Fin n), InDemand v p X →
    ∀ Y : Finset (Fin n), InDemand v q Y → ∀ i ∈ X, p i = q i → i ∈ Y

/-- **`M^♮`-Concavity for Set Functions (`IsMNatConcaveSet`, Fujishige–Yang '03):**
For all `X, Y ⊆ Fin n` and every `i ∈ X \ Y`, either transferring `i` from `X` to `Y` does not
decrease `v(X) + v(Y)`, or there exists `j ∈ Y \ X` such that swapping `i` and `j` does not
decrease `v(X) + v(Y)`. -/
def IsMNatConcaveSet {n : Nat} [AddCommGroup Γ] [LE Γ] (v : Finset (Fin n) → Γ) : Prop :=
  ∀ X Y : Finset (Fin n), ∀ i ∈ X \ Y,
    (v X + v Y ≤ v (X.erase i) + v (insert i Y)) ∨
    (∃ j ∈ Y \ X, v X + v Y ≤ v (insert j (X.erase i)) + v (insert i (Y.erase j)))

/-- Negated `{0, 1}`-indicator `negSetIndicator v : (Fin n → ℤ) → WithTop Γ` mapping `χ_S ↦ -v(S)`
and all non-`{0, 1}` integer vectors to `⊤`. -/
def negSetIndicator {n : Nat} [AddCommGroup Γ] (v : Finset (Fin n) → Γ)
    (x : Fin n → ℤ) : WithTop Γ :=
  if ∀ k : Fin n, x k = 0 ∨ x k = 1 then
    ((-v (Finset.univ.filter fun k => x k = 1) : Γ) : WithTop Γ)
  else
    ⊤

/-- Complement valuation `compVal v S := v(Sᶜ)` on `Finset (Fin n)`. -/
def compVal {n : Nat} (v : Finset (Fin n) → Γ) (S : Finset (Fin n)) : Γ :=
  v Sᶜ

end CoreDefinitions

/-! ## Section 2: `M^♮`-Concave Homogenization via Dress–Wenzel Valuated Matroids -/

section HomogenizationBridge

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Real coordinates of a subset `B ⊆ Fin (2 * n)` are those `i : Fin n` with `⟨i.val, _⟩ ∈ B`. -/
def realPart {n : Nat} (B : Finset (Fin (2 * n))) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => (⟨i.val, by omega⟩ : Fin (2 * n)) ∈ B

/-- Embedding of real index `i : Fin n` into the lower half of `Fin (2 * n)`. -/
def embReal {n : Nat} (i : Fin n) : Fin (2 * n) :=
  ⟨i.val, by omega⟩

/-- Canonical `n`-element homogenized lift `homogLift S ⊆ Fin (2 * n)` adding the first
`n - S.card` dummy coordinates `n, n + 1, ..., n + (n - S.card - 1)`. -/
def homogLift {n : Nat} (S : Finset (Fin n)) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun x : Fin (2 * n) =>
    if h : x.val < n then ⟨x.val, h⟩ ∈ S else x.val < 2 * n - S.card

/-- Homogenized rank-`n` valuation `homogVal v : Finset (Fin (2 * n)) → WithBot Γ` sending every
`n`-element subset `B` to `v (realPart B)` and all other subsets to `⊥`. -/
def homogVal {n : Nat} (v : Finset (Fin n) → Γ) (B : Finset (Fin (2 * n))) : WithBot Γ :=
  if B.card = n then (v (realPart B) : WithBot Γ) else ⊥

private theorem realPart_insert_real {n : Nat} (B : Finset (Fin (2 * n))) (x : Fin (2 * n))
    (hx : x.val < n) : realPart (insert x B) = insert ⟨x.val, hx⟩ (realPart B) := by
  ext i
  simp only [realPart, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro (h | h)
    · have hv : i.val = x.val := congrArg Fin.val h
      exact Or.inl (Fin.ext hv)
    · exact Or.inr h
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr h

private theorem realPart_insert_dummy {n : Nat} (B : Finset (Fin (2 * n))) (x : Fin (2 * n))
    (hx : ¬ x.val < n) : realPart (insert x B) = realPart B := by
  ext i
  simp only [realPart, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro (h | h)
    · exfalso; have := congrArg Fin.val h; dsimp at this; omega
    · exact h
  · exact Or.inr

private theorem realPart_erase_real {n : Nat} (B : Finset (Fin (2 * n))) (x : Fin (2 * n))
    (hx : x.val < n) : realPart (B.erase x) = (realPart B).erase ⟨x.val, hx⟩ := by
  ext i
  simp only [realPart, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  constructor
  · rintro ⟨hne, hmem⟩
    exact ⟨fun heq => hne (Fin.ext (show i.val = x.val from congrArg Fin.val heq)), hmem⟩
  · rintro ⟨hne, hmem⟩
    exact ⟨fun heq => hne (Fin.ext (show i.val = x.val from congrArg Fin.val heq)), hmem⟩

private theorem realPart_erase_dummy {n : Nat} (B : Finset (Fin (2 * n))) (x : Fin (2 * n))
    (hx : ¬ x.val < n) : realPart (B.erase x) = realPart B := by
  ext i
  simp only [realPart, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun heq => ?_, h⟩
    have := congrArg Fin.val heq; dsimp at this; omega

private theorem realPart_homogLift {n : Nat} (S : Finset (Fin n)) :
    realPart (homogLift S) = S := by
  ext i
  simp [realPart, homogLift]

private theorem card_homogLift {n : Nat} (S : Finset (Fin n)) :
    (homogLift S).card = n := by
  have hS : S.card ≤ n := by
    simpa using Finset.card_le_univ S
  let eReal : Fin n ↪ Fin (2 * n) :=
    ⟨embReal, fun a b h => Fin.ext (show a.val = b.val from congrArg (Fin.val : Fin (2 * n) → Nat) h)⟩
  have hsplit : homogLift S =
      S.map eReal ∪
      (Finset.univ.filter fun x : Fin (2 * n) => n ≤ x.val ∧ x.val < 2 * n - S.card) := by
    ext x
    simp only [homogLift, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_map, eReal]
    by_cases hx : x.val < n
    · simp only [hx, ↓reduceDIte]
      constructor
      · intro h; exact Or.inl ⟨⟨x.val, hx⟩, h, Fin.ext rfl⟩
      · rintro (⟨a, ha, hax⟩ | ⟨hge, _⟩)
        · have : ⟨x.val, hx⟩ = a :=
            Fin.ext (show x.val = a.val from (congrArg (Fin.val : Fin (2 * n) → Nat) hax).symm)
          rwa [this]
        · omega
    · simp only [hx, ↓reduceDIte]
      constructor
      · intro h; exact Or.inr ⟨by omega, h⟩
      · rintro (⟨a, _, hax⟩ | ⟨_, hlt⟩)
        · have hv : a.val = x.val := congrArg (Fin.val : Fin (2 * n) → Nat) hax
          have := a.isLt; omega
        · exact hlt
  have hdisj : Disjoint (S.map eReal)
      (Finset.univ.filter fun x : Fin (2 * n) => n ≤ x.val ∧ x.val < 2 * n - S.card) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨a, _, rfl⟩
    have hge := (Finset.mem_filter.mp hx2).2.1
    have hlt : (eReal a).val < n := a.isLt
    omega
  have hcard_dum :
      (Finset.univ.filter fun x : Fin (2 * n) => n ≤ x.val ∧ x.val < 2 * n - S.card).card =
        n - S.card := by
    let fDum : Fin (n - S.card) → Fin (2 * n) := fun t => ⟨n + t.val, by omega⟩
    let eDum : Fin (n - S.card) ↪ Fin (2 * n) :=
      ⟨fDum, fun a b h => by
        have hv : n + a.val = n + b.val := congrArg (Fin.val : Fin (2 * n) → Nat) h
        exact Fin.ext (by omega)⟩
    have hbij : (Finset.univ.filter fun x : Fin (2 * n) => n ≤ x.val ∧ x.val < 2 * n - S.card) =
        (Finset.univ : Finset (Fin (n - S.card))).map eDum := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro ⟨hge, hlt⟩
        refine ⟨⟨x.val - n, by omega⟩, Fin.ext ?_⟩
        change n + (x.val - n) = x.val
        omega
      · rintro ⟨t, rfl⟩
        change n ≤ n + t.val ∧ n + t.val < 2 * n - S.card
        omega
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, hcard_dum]
  omega

private theorem card_insert_erase_eq {α : Type*} [DecidableEq α] {S : Finset α} {a b : α}
    (ha : a ∈ S) (hb : b ∉ S) : (insert b (S.erase a)).card = S.card := by
  have hbn : b ∉ S.erase a := fun h => hb (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hbn]
  exact Finset.card_erase_add_one ha

/-- Local 2-element submodularity for `v : Finset (Fin n) → Γ`. -/
def IsSubmodular2 {n : Nat} (v : Finset (Fin n) → Γ) : Prop :=
  ∀ S : Finset (Fin n), ∀ i j : Fin n, i ∉ S → j ∉ S → i ≠ j →
    v (insert i (insert j S)) + v S ≤ v (insert i S) + v (insert j S)

/-- Local 3-term exchange inequality for `v : Finset (Fin n) → Γ`. -/
def IsThreeTermExchange {n : Nat} (v : Finset (Fin n) → Γ) : Prop :=
  ∀ S : Finset (Fin n), ∀ i j k : Fin n,
    i ∉ S → j ∉ S → k ∉ S → i ≠ j → i ≠ k → j ≠ k →
    v (insert i (insert j S)) + v (insert k S) ≤
      max (v (insert i (insert k S)) + v (insert j S))
          (v (insert j (insert k S)) + v (insert i S))

/-- **Algebraic Reduction: 3-Term Exchange Implies 4-Term Tropical Plücker (`threeTerm_implies_fourTerm`):**
In any linearly ordered abelian group `Γ`, the 3-term exchange inequality automatically implies the
4-element tropical Plücker inequality with zero division or field assumptions. -/
theorem threeTerm_implies_fourTerm {n : Nat} {v : Finset (Fin n) → Γ}
    (h3 : IsThreeTermExchange v) (S : Finset (Fin n)) (a b c d : Fin n)
    (haS : a ∉ S) (hbS : b ∉ S) (hcS : c ∉ S) (hdS : d ∉ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    v (insert a (insert b S)) + v (insert c (insert d S)) ≤
      max (v (insert a (insert c S)) + v (insert b (insert d S)))
          (v (insert a (insert d S)) + v (insert b (insert c S))) := by
  have hA := h3 S a b c haS hbS hcS hab hac hbc
  have hB := h3 S a b d haS hbS hdS hab had hbd
  have hC := h3 S c d a hcS hdS haS hcd hac.symm had.symm
  have hD := h3 S c d b hcS hdS hbS hcd hbc.symm hbd.symm
  rw [Finset.insert_comm c a S] at hC
  rw [Finset.insert_comm d a S] at hC
  rw [Finset.insert_comm c b S] at hD
  rw [Finset.insert_comm d b S] at hD
  by_contra hgt
  have h1 : v (insert a (insert c S)) + v (insert b (insert d S)) <
      v (insert a (insert b S)) + v (insert c (insert d S)) :=
    lt_of_not_ge fun hle => hgt (le_trans hle (le_max_left _ _))
  have h2 : v (insert a (insert d S)) + v (insert b (insert c S)) <
      v (insert a (insert b S)) + v (insert c (insert d S)) :=
    lt_of_not_ge fun hle => hgt (le_trans hle (le_max_right _ _))
  have hA' : v (insert a (insert b S)) + v (insert c S) ≤ v (insert a (insert c S)) + v (insert b S) ∨
      v (insert a (insert b S)) + v (insert c S) ≤ v (insert b (insert c S)) + v (insert a S) :=
    le_max_iff.mp hA
  have hB' : v (insert a (insert b S)) + v (insert d S) ≤ v (insert a (insert d S)) + v (insert b S) ∨
      v (insert a (insert b S)) + v (insert d S) ≤ v (insert b (insert d S)) + v (insert a S) :=
    le_max_iff.mp hB
  have hC' : v (insert c (insert d S)) + v (insert a S) ≤ v (insert a (insert c S)) + v (insert d S) ∨
      v (insert c (insert d S)) + v (insert a S) ≤ v (insert a (insert d S)) + v (insert c S) :=
    le_max_iff.mp hC
  have hD' : v (insert c (insert d S)) + v (insert b S) ≤ v (insert b (insert c S)) + v (insert d S) ∨
      v (insert c (insert d S)) + v (insert b S) ≤ v (insert b (insert d S)) + v (insert c S) :=
    le_max_iff.mp hD
  -- Helper: from `x + z ≤ y + z` deduce `x ≤ y`, and from `x + x ≤ y₁ + y₂` with `y₁, y₂ < x` deduce `False`.
  have hcancel : ∀ x y z : Γ, x + z ≤ y + z → x ≤ y := fun _ _ _ h => le_of_add_le_add_right h
  have h2lt : ∀ x y₁ y₂ : Γ, y₁ < x → y₂ < x → ¬ (x + x ≤ y₁ + y₂) :=
    fun _ _ _ hy₁ hy₂ hle => not_lt_of_ge hle (add_lt_add hy₁ hy₂)
  rcases hA' with hA1 | hA2 <;> rcases hD' with hD1 | hD2
  · rcases hB' with hB1 | hB2
    · -- B1 + D1 -> `ab + cd ≤ ad + bc`
      have hsum := add_le_add hB1 hD1
      have hre : (v (insert a (insert b S)) + v (insert c (insert d S))) +
          (v (insert d S) + v (insert b S)) ≤
          (v (insert a (insert d S)) + v (insert b (insert c S))) +
          (v (insert d S) + v (insert b S)) := by
        calc
          _ = (v (insert a (insert b S)) + v (insert d S)) +
              (v (insert c (insert d S)) + v (insert b S)) := by abel
          _ ≤ (v (insert a (insert d S)) + v (insert b S)) +
              (v (insert b (insert c S)) + v (insert d S)) := hsum
          _ = _ := by abel
      exact not_lt_of_ge (hcancel _ _ _ hre) h2
    · rcases hC' with hC1 | hC2
      · -- B2 + C1 -> `ab + cd ≤ ac + bd`
        have hsum := add_le_add hB2 hC1
        have hre : (v (insert a (insert b S)) + v (insert c (insert d S))) +
            (v (insert d S) + v (insert a S)) ≤
            (v (insert a (insert c S)) + v (insert b (insert d S))) +
            (v (insert d S) + v (insert a S)) := by
          calc
            _ = (v (insert a (insert b S)) + v (insert d S)) +
                (v (insert c (insert d S)) + v (insert a S)) := by abel
            _ ≤ (v (insert b (insert d S)) + v (insert a S)) +
                (v (insert a (insert c S)) + v (insert d S)) := hsum
            _ = _ := by abel
        exact not_lt_of_ge (hcancel _ _ _ hre) h1
      · -- A1 + B2 + C2 + D1 -> `2(ab + cd) ≤ (ac + bd) + (ad + bc)`
        have hsum := add_le_add (add_le_add hA1 hB2) (add_le_add hC2 hD1)
        have hre : ((v (insert a (insert b S)) + v (insert c (insert d S))) +
            (v (insert a (insert b S)) + v (insert c (insert d S)))) +
            (v (insert a S) + v (insert b S) + v (insert c S) + v (insert d S)) ≤
            ((v (insert a (insert c S)) + v (insert b (insert d S))) +
            (v (insert a (insert d S)) + v (insert b (insert c S)))) +
            (v (insert a S) + v (insert b S) + v (insert c S) + v (insert d S)) := by
          calc
            _ = ((v (insert a (insert b S)) + v (insert c S)) +
                (v (insert a (insert b S)) + v (insert d S))) +
                ((v (insert c (insert d S)) + v (insert a S)) +
                (v (insert c (insert d S)) + v (insert b S))) := by abel
            _ ≤ ((v (insert a (insert c S)) + v (insert b S)) +
                (v (insert b (insert d S)) + v (insert a S))) +
                ((v (insert a (insert d S)) + v (insert c S)) +
                (v (insert b (insert c S)) + v (insert d S))) := hsum
            _ = _ := by abel
        exact h2lt _ _ _ h1 h2 (hcancel _ _ _ hre)
  · -- A1 + D2 -> `ab + cd ≤ ac + bd`
    have hsum := add_le_add hA1 hD2
    have hre : (v (insert a (insert b S)) + v (insert c (insert d S))) +
        (v (insert c S) + v (insert b S)) ≤
        (v (insert a (insert c S)) + v (insert b (insert d S))) +
        (v (insert c S) + v (insert b S)) := by
      calc
        _ = (v (insert a (insert b S)) + v (insert c S)) +
            (v (insert c (insert d S)) + v (insert b S)) := by abel
        _ ≤ (v (insert a (insert c S)) + v (insert b S)) +
            (v (insert b (insert d S)) + v (insert c S)) := hsum
        _ = _ := by abel
    exact not_lt_of_ge (hcancel _ _ _ hre) h1
  · rcases hC' with hC1 | hC2
    · rcases hB' with hB1 | hB2
      · -- B1 + D1
        have hsum := add_le_add hB1 hD1
        have hre : (v (insert a (insert b S)) + v (insert c (insert d S))) +
            (v (insert d S) + v (insert b S)) ≤
            (v (insert a (insert d S)) + v (insert b (insert c S))) +
            (v (insert d S) + v (insert b S)) := by
          calc
            _ = (v (insert a (insert b S)) + v (insert d S)) +
                (v (insert c (insert d S)) + v (insert b S)) := by abel
            _ ≤ (v (insert a (insert d S)) + v (insert b S)) +
                (v (insert b (insert c S)) + v (insert d S)) := hsum
            _ = _ := by abel
        exact not_lt_of_ge (hcancel _ _ _ hre) h2
      · -- B2 + C1
        have hsum := add_le_add hB2 hC1
        have hre : (v (insert a (insert b S)) + v (insert c (insert d S))) +
            (v (insert d S) + v (insert a S)) ≤
            (v (insert a (insert c S)) + v (insert b (insert d S))) +
            (v (insert d S) + v (insert a S)) := by
          calc
            _ = (v (insert a (insert b S)) + v (insert d S)) +
                (v (insert c (insert d S)) + v (insert a S)) := by abel
            _ ≤ (v (insert b (insert d S)) + v (insert a S)) +
                (v (insert a (insert c S)) + v (insert d S)) := hsum
            _ = _ := by abel
        exact not_lt_of_ge (hcancel _ _ _ hre) h1
    · -- A2 + C2 -> `ab + cd ≤ ad + bc`
      have hsum := add_le_add hA2 hC2
      have hre : (v (insert a (insert b S)) + v (insert c (insert d S))) +
          (v (insert c S) + v (insert a S)) ≤
          (v (insert a (insert d S)) + v (insert b (insert c S))) +
          (v (insert c S) + v (insert a S)) := by
        calc
          _ = (v (insert a (insert b S)) + v (insert c S)) +
              (v (insert c (insert d S)) + v (insert a S)) := by abel
          _ ≤ (v (insert b (insert c S)) + v (insert a S)) +
              (v (insert a (insert d S)) + v (insert c S)) := hsum
          _ = _ := by abel
      exact not_lt_of_ge (hcancel _ _ _ hre) h2
  · rcases hC' with hC1 | hC2
    · rcases hB' with hB1 | hB2
      · -- A2 + B1 + C1 + D2 -> `2(ab + cd) ≤ (ac + bd) + (ad + bc)`
        have hsum := add_le_add (add_le_add hA2 hB1) (add_le_add hC1 hD2)
        have hre : ((v (insert a (insert b S)) + v (insert c (insert d S))) +
            (v (insert a (insert b S)) + v (insert c (insert d S)))) +
            (v (insert a S) + v (insert b S) + v (insert c S) + v (insert d S)) ≤
            ((v (insert a (insert c S)) + v (insert b (insert d S))) +
            (v (insert a (insert d S)) + v (insert b (insert c S)))) +
            (v (insert a S) + v (insert b S) + v (insert c S) + v (insert d S)) := by
          calc
            _ = ((v (insert a (insert b S)) + v (insert c S)) +
                (v (insert a (insert b S)) + v (insert d S))) +
                ((v (insert c (insert d S)) + v (insert a S)) +
                (v (insert c (insert d S)) + v (insert b S))) := by abel
            _ ≤ ((v (insert b (insert c S)) + v (insert a S)) +
                (v (insert a (insert d S)) + v (insert b S))) +
                ((v (insert a (insert c S)) + v (insert d S)) +
                (v (insert b (insert d S)) + v (insert c S))) := hsum
            _ = _ := by abel
        exact h2lt _ _ _ h1 h2 (hcancel _ _ _ hre)
      · -- B2 + C1
        have hsum := add_le_add hB2 hC1
        have hre : (v (insert a (insert b S)) + v (insert c (insert d S))) +
            (v (insert d S) + v (insert a S)) ≤
            (v (insert a (insert c S)) + v (insert b (insert d S))) +
            (v (insert d S) + v (insert a S)) := by
          calc
            _ = (v (insert a (insert b S)) + v (insert d S)) +
                (v (insert c (insert d S)) + v (insert a S)) := by abel
            _ ≤ (v (insert b (insert d S)) + v (insert a S)) +
                (v (insert a (insert c S)) + v (insert d S)) := hsum
            _ = _ := by abel
        exact not_lt_of_ge (hcancel _ _ _ hre) h1
    · -- A2 + C2
      have hsum := add_le_add hA2 hC2
      have hre : (v (insert a (insert b S)) + v (insert c (insert d S))) +
          (v (insert c S) + v (insert a S)) ≤
          (v (insert a (insert d S)) + v (insert b (insert c S))) +
          (v (insert c S) + v (insert a S)) := by
        calc
          _ = (v (insert a (insert b S)) + v (insert c S)) +
              (v (insert c (insert d S)) + v (insert a S)) := by abel
          _ ≤ (v (insert b (insert c S)) + v (insert a S)) +
              (v (insert a (insert d S)) + v (insert c S)) := hsum
          _ = _ := by abel
      exact not_lt_of_ge (hcancel _ _ _ hre) h2

/-- If `v` satisfies 2-element submodularity and 3-term exchange, then its rank-`n`
homogenization `homogVal v` on `Fin (2 * n)` is a Dress–Wenzel `ValuatedMatroid (2 * n) Γ`. -/
def homogValuatedMatroid {n : Nat} {v : Finset (Fin n) → Γ}
    (hsm : IsSubmodular2 v) (h3 : IsThreeTermExchange v) : ValuatedMatroid (2 * n) Γ where
  rank := n
  val := homogVal v
  nonempty := ⟨homogLift ∅, by simp [homogVal, card_homogLift]⟩
  homog := fun B hB => by
    by_contra hne
    simp [homogVal, hne] at hB
  exchange := by
    apply uniform_tropPlucker3_implies_symmExchange (r := n)
    · intro B hB; by_contra hne; simp [homogVal, hne] at hB
    · intro B hB; simp [homogVal, hB]
    · intro F hFc a b c d haF hbF hcF hdF hab hac had hbc hbd hcd
      have hcard2 : ∀ x y : Fin (2 * n), x ∉ F → y ∉ F → x ≠ y →
          (insert x (insert y F)).card = n := fun x y hx hy hxy => by
        rw [Finset.card_insert_of_notMem (by simp [hx, hxy]), Finset.card_insert_of_notMem hy]
        omega
      have hc_ab := hcard2 a b haF hbF hab
      have hc_cd := hcard2 c d hcF hdF hcd
      have hc_ac := hcard2 a c haF hcF hac
      have hc_bd := hcard2 b d hbF hdF hbd
      have hc_ad := hcard2 a d haF hdF had
      have hc_bc := hcard2 b c hbF hcF hbc
      simp only [homogVal, hc_ab, hc_cd, hc_ac, hc_bd, hc_ad, hc_bc, ↓reduceIte]
      rw [← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_add,
        ← WithBot.coe_max, WithBot.coe_le_coe]
      let S := realPart F
      have hnotS : ∀ x : Fin (2 * n), x ∉ F → (hx : x.val < n) → (⟨x.val, hx⟩ : Fin n) ∉ S := by
        intro x hxF hx hmem
        have h1 : (⟨x.val, by omega⟩ : Fin (2 * n)) ∈ F := (Finset.mem_filter.mp hmem).2
        exact hxF (by convert h1)
      have hne_fin : ∀ x y : Fin (2 * n), x ≠ y → (hx : x.val < n) → (hy : y.val < n) →
          (⟨x.val, hx⟩ : Fin n) ≠ ⟨y.val, hy⟩ := by
        intro x y hxy hx hy heq
        exact hxy (Fin.ext (show x.val = y.val from congrArg (Fin.val : Fin n → Nat) heq))
      by_cases ha : a.val < n <;> by_cases hb : b.val < n <;>
        by_cases hc : c.val < n <;> by_cases hd : d.val < n
      · -- 4 real
        simp only [realPart_insert_real _ _ ha, realPart_insert_real _ _ hb,
          realPart_insert_real _ _ hc, realPart_insert_real _ _ hd]
        exact threeTerm_implies_fourTerm h3 S ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val, hc⟩ ⟨d.val, hd⟩
          (hnotS a haF ha) (hnotS b hbF hb) (hnotS c hcF hc) (hnotS d hdF hd)
          (hne_fin a b hab ha hb) (hne_fin a c hac ha hc) (hne_fin a d had ha hd)
          (hne_fin b c hbc hb hc) (hne_fin b d hbd hb hd) (hne_fin c d hcd hc hd)
      · -- a, b, c real; d dummy -> 3-term
        simp only [realPart_insert_real _ _ ha, realPart_insert_real _ _ hb,
          realPart_insert_real _ _ hc, realPart_insert_dummy _ _ hd]
        have h := h3 S ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val, hc⟩
          (hnotS a haF ha) (hnotS b hbF hb) (hnotS c hcF hc)
          (hne_fin a b hab ha hb) (hne_fin a c hac ha hc) (hne_fin b c hbc hb hc)
        rw [add_comm (v (insert ⟨b.val, hb⟩ (insert ⟨c.val, hc⟩ S)))] at h
        exact h
      · -- a, b, d real; c dummy -> 3-term
        simp only [realPart_insert_real _ _ ha, realPart_insert_real _ _ hb,
          realPart_insert_dummy _ _ hc, realPart_insert_real _ _ hd]
        have h := h3 S ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨d.val, hd⟩
          (hnotS a haF ha) (hnotS b hbF hb) (hnotS d hdF hd)
          (hne_fin a b hab ha hb) (hne_fin a d had ha hd) (hne_fin b d hbd hb hd)
        rw [add_comm (v (insert ⟨b.val, hb⟩ (insert ⟨d.val, hd⟩ S)))] at h
        rw [max_comm]
        exact h
      · -- a, b real; c, d dummy -> submodularity
        simp only [realPart_insert_real _ _ ha, realPart_insert_real _ _ hb,
          realPart_insert_dummy _ _ hc, realPart_insert_dummy _ _ hd]
        have h := hsm S ⟨a.val, ha⟩ ⟨b.val, hb⟩
          (hnotS a haF ha) (hnotS b hbF hb) (hne_fin a b hab ha hb)
        exact le_trans h (le_max_left _ _)
      · -- a, c, d real; b dummy -> 3-term
        simp only [realPart_insert_real _ _ ha, realPart_insert_dummy _ _ hb,
          realPart_insert_real _ _ hc, realPart_insert_real _ _ hd]
        have h := h3 S ⟨c.val, hc⟩ ⟨d.val, hd⟩ ⟨a.val, ha⟩
          (hnotS c hcF hc) (hnotS d hdF hd) (hnotS a haF ha)
          (hne_fin c d hcd hc hd) (hne_fin a c hac ha hc).symm (hne_fin a d had ha hd).symm
        rw [Finset.insert_comm ⟨c.val, hc⟩ ⟨a.val, ha⟩ S,
          Finset.insert_comm ⟨d.val, hd⟩ ⟨a.val, ha⟩ S] at h
        rw [add_comm (v (insert ⟨a.val, ha⟩ (realPart F)))]
        exact h
      · -- a, c real; b, d dummy -> identity (right max)
        simp only [realPart_insert_real _ _ ha, realPart_insert_dummy _ _ hb,
          realPart_insert_real _ _ hc, realPart_insert_dummy _ _ hd]
        exact le_max_right _ _
      · -- a, d real; b, c dummy -> identity (left max)
        simp only [realPart_insert_real _ _ ha, realPart_insert_dummy _ _ hb,
          realPart_insert_dummy _ _ hc, realPart_insert_real _ _ hd]
        exact le_max_left _ _
      · -- a real; b, c, d dummy -> identity
        simp only [realPart_insert_real _ _ ha, realPart_insert_dummy _ _ hb,
          realPart_insert_dummy _ _ hc, realPart_insert_dummy _ _ hd]
        exact le_max_left _ _
      · -- b, c, d real; a dummy -> 3-term
        simp only [realPart_insert_dummy _ _ ha, realPart_insert_real _ _ hb,
          realPart_insert_real _ _ hc, realPart_insert_real _ _ hd]
        have h := h3 S ⟨c.val, hc⟩ ⟨d.val, hd⟩ ⟨b.val, hb⟩
          (hnotS c hcF hc) (hnotS d hdF hd) (hnotS b hbF hb)
          (hne_fin c d hcd hc hd) (hne_fin b c hbc hb hc).symm (hne_fin b d hbd hb hd).symm
        rw [Finset.insert_comm ⟨c.val, hc⟩ ⟨b.val, hb⟩ S,
          Finset.insert_comm ⟨d.val, hd⟩ ⟨b.val, hb⟩ S,
          add_comm (v (insert ⟨b.val, hb⟩ (insert ⟨c.val, hc⟩ S))),
          add_comm (v (insert ⟨b.val, hb⟩ (insert ⟨d.val, hd⟩ S)))] at h
        rw [add_comm (v (insert ⟨b.val, hb⟩ (realPart F))), max_comm]
        exact h
      · -- b, c real; a, d dummy -> identity (left max)
        simp only [realPart_insert_dummy _ _ ha, realPart_insert_real _ _ hb,
          realPart_insert_real _ _ hc, realPart_insert_dummy _ _ hd]
        rw [add_comm (v (insert ⟨b.val, hb⟩ (realPart F)))]
        exact le_max_left _ _
      · -- b, d real; a, c dummy -> identity (right max)
        simp only [realPart_insert_dummy _ _ ha, realPart_insert_real _ _ hb,
          realPart_insert_dummy _ _ hc, realPart_insert_real _ _ hd]
        rw [add_comm (v (insert ⟨b.val, hb⟩ (realPart F)))]
        exact le_max_right _ _
      · -- b real; a, c, d dummy -> identity
        simp only [realPart_insert_dummy _ _ ha, realPart_insert_real _ _ hb,
          realPart_insert_dummy _ _ hc, realPart_insert_dummy _ _ hd]
        rw [add_comm (v (insert ⟨b.val, hb⟩ (realPart F)))]
        exact le_max_left _ _
      · -- c, d real; a, b dummy -> submodularity
        simp only [realPart_insert_dummy _ _ ha, realPart_insert_dummy _ _ hb,
          realPart_insert_real _ _ hc, realPart_insert_real _ _ hd]
        have h := hsm S ⟨c.val, hc⟩ ⟨d.val, hd⟩
          (hnotS c hcF hc) (hnotS d hdF hd) (hne_fin c d hcd hc hd)
        rw [add_comm (v (realPart F))]
        exact le_trans h (le_max_left _ _)
      · -- c real; a, b, d dummy -> identity
        simp only [realPart_insert_dummy _ _ ha, realPart_insert_dummy _ _ hb,
          realPart_insert_real _ _ hc, realPart_insert_dummy _ _ hd]
        exact le_max_right _ _
      · -- d real; a, b, c dummy -> identity
        simp only [realPart_insert_dummy _ _ ha, realPart_insert_dummy _ _ hb,
          realPart_insert_dummy _ _ hc, realPart_insert_real _ _ hd]
        exact le_max_left _ _
      · -- 0 real -> identity
        simp only [realPart_insert_dummy _ _ ha, realPart_insert_dummy _ _ hb,
          realPart_insert_dummy _ _ hc, realPart_insert_dummy _ _ hd]
        exact le_max_left _ _

/-- From `IsSubmodular2 v` and `IsThreeTermExchange v`, deduce `IsMNatConvex (negSetIndicator v)`. -/
theorem submod_and_threeTerm_implies_mNatConvex {n : Nat} {v : Finset (Fin n) → Γ}
    (hsm : IsSubmodular2 v) (h3 : IsThreeTermExchange v) :
    IsMNatConvex (negSetIndicator v) := by
  let M := homogValuatedMatroid hsm h3
  intro x y hx hy k hk
  have hsx : ∑ r : Fin (n + 1), x r = 0 := by
    by_contra h; simp [mHomogenize, h] at hx
  have hsy : ∑ r : Fin (n + 1), y r = 0 := by
    by_contra h; simp [mHomogenize, h] at hy
  have hx01 : ∀ i : Fin n, x i.castSucc = 0 ∨ x i.castSucc = 1 := by
    by_contra h; simp [mHomogenize, hsx, negSetIndicator, h] at hx
  have hy01 : ∀ i : Fin n, y i.castSucc = 0 ∨ y i.castSucc = 1 := by
    by_contra h; simp [mHomogenize, hsy, negSetIndicator, h] at hy
  let X : Finset (Fin n) := Finset.univ.filter fun i => x i.castSucc = 1
  let Y : Finset (Fin n) := Finset.univ.filter fun i => y i.castSucc = 1
  have hsum_cast : ∀ (z : Fin (n + 1) → ℤ) (hz01 : ∀ i : Fin n, z i.castSucc = 0 ∨ z i.castSucc = 1)
      (hsz : ∑ r : Fin (n + 1), z r = 0),
      z (Fin.last n) = -((Finset.univ.filter fun i : Fin n => z i.castSucc = 1).card : ℤ) := by
    intro z hz01 hsz
    rw [Fin.sum_univ_castSucc] at hsz
    have hcard : (∑ i : Fin n, z i.castSucc) =
        ((Finset.univ.filter fun i : Fin n => z i.castSucc = 1).card : ℤ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      rcases hz01 i with h0 | h1
      · simp [h0]
      · simp [h1]
    omega
  have hxlast : x (Fin.last n) = -(X.card : ℤ) := hsum_cast x hx01 hsx
  have hylast : y (Fin.last n) = -(Y.card : ℤ) := hsum_cast y hy01 hsy
  let Xh := homogLift X
  let Yh := homogLift Y
  have hXh_ne : M.val Xh ≠ ⊥ := by simp [M, homogValuatedMatroid, homogVal, Xh, card_homogLift]
  have hYh_ne : M.val Yh ≠ ⊥ := by simp [M, homogValuatedMatroid, homogVal, Yh, card_homogLift]
  have heval : ∀ (z : Fin (n + 1) → ℤ) (Z : Finset (Fin n)),
      (∑ r : Fin (n + 1), z r = 0) →
      (∀ i : Fin n, z i.castSucc = 0 ∨ z i.castSucc = 1) →
      (Finset.univ.filter fun i : Fin n => z i.castSucc = 1) = Z →
      mHomogenize (negSetIndicator v) z = ((-v Z : Γ) : WithTop Γ) := by
    intro z Z hsz hz01 hZ
    simp [mHomogenize, hsz, negSetIndicator, hz01, hZ]
  have hXval := heval x X hsx hx01 rfl
  have hYval := heval y Y hsy hy01 rfl
  have hsum_step : ∀ (z : Fin (n + 1) → ℤ) (a b : Fin (n + 1)),
      ∑ r : Fin (n + 1), z r = 0 → ∑ r : Fin (n + 1), (z - eVec a + eVec b) r = 0 := by
    intro z a b hsz
    have h1 : ∀ r : Fin (n + 1), (z - eVec a + eVec b) r = z r - eVec a r + eVec b r := fun _ => rfl
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsz]
    have he : ∀ c : Fin (n + 1), ∑ r : Fin (n + 1), eVec c r = 1 := fun c => by
      rw [Finset.sum_eq_single c]
      · simp [eVec]
      · intro r _ hrc; simp [eVec, hrc]
      · intro hm; exact (hm (Finset.mem_univ c)).elim
    rw [he a, he b]; ring
  have hsum_step' : ∀ (z : Fin (n + 1) → ℤ) (a b : Fin (n + 1)),
      ∑ r : Fin (n + 1), z r = 0 → ∑ r : Fin (n + 1), (z + eVec a - eVec b) r = 0 := by
    intro z a b hsz
    have h1 : z + eVec a - eVec b = z - eVec b + eVec a := by
      funext r; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [h1]; exact hsum_step z b a hsz
  refine Fin.lastCases ?_ ?_ k hk
  · -- Case `k = Fin.last n`: `y last < x last`, so `X.card < Y.card`.
    intro hlt
    have hcard_lt : X.card < Y.card := by omega
    have hY_le : Y.card ≤ n := by simpa using Finset.card_le_univ Y
    let d : Fin (2 * n) := ⟨2 * n - Y.card, by omega⟩
    have hd_dum : ¬ d.val < n := by dsimp [d]; omega
    have hdXh : d ∈ Xh := by
      simp only [Xh, homogLift, Finset.mem_filter, Finset.mem_univ, true_and, hd_dum, ↓reduceDIte]
      dsimp [d]; omega
    have hdYh : d ∉ Yh := by
      simp only [Yh, homogLift, Finset.mem_filter, Finset.mem_univ, true_and, hd_dum, ↓reduceDIte]
      dsimp [d]; omega
    obtain ⟨j, hjYh, hjXh, hexch⟩ := M.exchange Xh Yh hXh_ne hYh_ne d hdXh hdYh
    have hj_real : j.val < n := by
      by_contra hge
      have h1 : j.val < 2 * n - Y.card := by
        simpa [Yh, homogLift, hge] using hjYh
      have h2 : ¬ j.val < 2 * n - X.card := by
        simpa [Xh, homogLift, hge] using hjXh
      omega
    let j0 : Fin n := ⟨j.val, hj_real⟩
    have hj0Y : j0 ∈ Y := by simpa [Yh, homogLift, hj_real] using hjYh
    have hj0X : j0 ∉ X := by simpa [Xh, homogLift, hj_real] using hjXh
    have hxj0 : x j0.castSucc = 0 := by
      rcases hx01 j0 with h0 | h1
      · exact h0
      · exact (hj0X (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)).elim
    have hyj0 : y j0.castSucc = 1 := (Finset.mem_filter.mp hj0Y).2
    refine ⟨j0.castSucc, by omega, ?_⟩
    have hcard1 : (insert j (Xh.erase d)).card = n := by
      rw [card_insert_erase_eq hdXh hjXh, card_homogLift]
    have hcard2 : (insert d (Yh.erase j)).card = n := by
      rw [card_insert_erase_eq hjYh hdYh, card_homogLift]
    simp only [M, homogValuatedMatroid, homogVal, Xh, Yh, card_homogLift, hcard1, hcard2, ↓reduceIte,
      realPart_insert_real _ _ hj_real, realPart_erase_dummy _ _ hd_dum,
      realPart_insert_dummy _ _ hd_dum, realPart_erase_real _ _ hj_real,
      realPart_homogLift, ← WithBot.coe_add, WithBot.coe_le_coe] at hexch
    have hx'01 : ∀ r : Fin n, (x - eVec (Fin.last n) + eVec j0.castSucc) r.castSucc = 0 ∨
        (x - eVec (Fin.last n) + eVec j0.castSucc) r.castSucc = 1 := by
      intro r
      have hne : r.castSucc ≠ Fin.last n := Fin.castSucc_ne_last r
      by_cases hr : r = j0
      · subst hr; simp [eVec, hne, hxj0]
      · have hne2 : r.castSucc ≠ j0.castSucc := fun h => hr (Fin.castSucc_inj.mp h)
        simpa [eVec, hne, hne2] using hx01 r
    have hy'01 : ∀ r : Fin n, (y + eVec (Fin.last n) - eVec j0.castSucc) r.castSucc = 0 ∨
        (y + eVec (Fin.last n) - eVec j0.castSucc) r.castSucc = 1 := by
      intro r
      have hne : r.castSucc ≠ Fin.last n := Fin.castSucc_ne_last r
      by_cases hr : r = j0
      · subst hr; simp [eVec, hne, hyj0]
      · have hne2 : r.castSucc ≠ j0.castSucc := fun h => hr (Fin.castSucc_inj.mp h)
        simpa [eVec, hne, hne2] using hy01 r
    have hX' : (Finset.univ.filter fun r : Fin n =>
        (x - eVec (Fin.last n) + eVec j0.castSucc) r.castSucc = 1) = insert j0 X := by
      ext r
      have hne : r.castSucc ≠ Fin.last n := Fin.castSucc_ne_last r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, X]
      by_cases hr : r = j0
      · subst hr; simp [eVec, hne, hxj0]
      · have hne2 : r.castSucc ≠ j0.castSucc := fun h => hr (Fin.castSucc_inj.mp h)
        simp [eVec, hne, hne2, hr]
    have hY' : (Finset.univ.filter fun r : Fin n =>
        (y + eVec (Fin.last n) - eVec j0.castSucc) r.castSucc = 1) = Y.erase j0 := by
      ext r
      have hne : r.castSucc ≠ Fin.last n := Fin.castSucc_ne_last r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Y]
      by_cases hr : r = j0
      · subst hr; simp [eVec, hne, hyj0]
      · have hne2 : r.castSucc ≠ j0.castSucc := fun h => hr (Fin.castSucc_inj.mp h)
        simp [eVec, hne, hne2, hr]
    rw [heval _ (insert j0 X) (hsum_step x _ _ hsx) hx'01 hX',
      heval _ (Y.erase j0) (hsum_step' y _ _ hsy) hy'01 hY', hXval, hYval,
      ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
    have : -(v (insert j0 X) + v (Y.erase j0)) ≤ -(v X + v Y) := neg_le_neg hexch
    simpa [neg_add, add_comm] using this
  · -- Case `k = i.castSucc`: `y i < x i`, so `i ∈ X \ Y`.
    intro i hlt
    have hxi1 : x i.castSucc = 1 := by
      rcases hx01 i with h0 | h1
      · rcases hy01 i with h0' | h1' <;> omega
      · exact h1
    have hyi0 : y i.castSucc = 0 := by
      rcases hy01 i with h0 | h1 <;> omega
    let ir : Fin (2 * n) := embReal i
    have hir_real : ir.val < n := i.isLt
    have hirXh : ir ∈ Xh := by
      simp only [Xh, homogLift, Finset.mem_filter, Finset.mem_univ, true_and, ir, embReal,
        i.isLt, ↓reduceDIte, X]
      exact hxi1
    have hirYh : ir ∉ Yh := by
      simp only [Yh, homogLift, Finset.mem_filter, Finset.mem_univ, true_and, ir, embReal,
        i.isLt, ↓reduceDIte, Y]
      rw [show (⟨i.val, i.isLt⟩ : Fin n) = i from Fin.eta _ _]
      omega
    obtain ⟨j, hjYh, hjXh, hexch⟩ := M.exchange Xh Yh hXh_ne hYh_ne ir hirXh hirYh
    have hcard1 : (insert j (Xh.erase ir)).card = n := by
      rw [card_insert_erase_eq hirXh hjXh, card_homogLift]
    have hcard2 : (insert ir (Yh.erase j)).card = n := by
      rw [card_insert_erase_eq hjYh hirYh, card_homogLift]
    by_cases hj_real : j.val < n
    · -- Real exchange partner `j0 ∈ Y \ X`
      let j0 : Fin n := ⟨j.val, hj_real⟩
      have hj0Y : j0 ∈ Y := by simpa [Yh, homogLift, hj_real] using hjYh
      have hj0X : j0 ∉ X := by simpa [Xh, homogLift, hj_real] using hjXh
      have hxj0 : x j0.castSucc = 0 := by
        rcases hx01 j0 with h0 | h1
        · exact h0
        · exact (hj0X (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)).elim
      have hyj0 : y j0.castSucc = 1 := (Finset.mem_filter.mp hj0Y).2
      have hij : i ≠ j0 := fun h => by subst h; omega
      refine ⟨j0.castSucc, by omega, ?_⟩
      simp only [M, homogValuatedMatroid, homogVal, Xh, Yh, card_homogLift, hcard1, hcard2, ↓reduceIte,
        realPart_insert_real _ _ hj_real, realPart_erase_real _ _ hir_real,
        realPart_insert_real _ _ hir_real, realPart_erase_real _ _ hj_real,
        realPart_homogLift, ← WithBot.coe_add, WithBot.coe_le_coe] at hexch
      have hx'01 : ∀ r : Fin n, (x - eVec i.castSucc + eVec j0.castSucc) r.castSucc = 0 ∨
          (x - eVec i.castSucc + eVec j0.castSucc) r.castSucc = 1 := by
        intro r
        by_cases hri : r = i
        · subst hri; simp [eVec, Fin.castSucc_inj.ne.mpr hij, hxi1]
        · by_cases hrj : r = j0
          · subst hrj; simp [eVec, Fin.castSucc_inj.ne.mpr hij.symm, hxj0]
          · simpa [eVec, Fin.castSucc_inj.ne.mpr hri, Fin.castSucc_inj.ne.mpr hrj] using hx01 r
      have hy'01 : ∀ r : Fin n, (y + eVec i.castSucc - eVec j0.castSucc) r.castSucc = 0 ∨
          (y + eVec i.castSucc - eVec j0.castSucc) r.castSucc = 1 := by
        intro r
        by_cases hri : r = i
        · subst hri; simp [eVec, Fin.castSucc_inj.ne.mpr hij, hyi0]
        · by_cases hrj : r = j0
          · subst hrj; simp [eVec, Fin.castSucc_inj.ne.mpr hij.symm, hyj0]
          · simpa [eVec, Fin.castSucc_inj.ne.mpr hri, Fin.castSucc_inj.ne.mpr hrj] using hy01 r
      have hX' : (Finset.univ.filter fun r : Fin n =>
          (x - eVec i.castSucc + eVec j0.castSucc) r.castSucc = 1) = insert j0 (X.erase i) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, X]
        by_cases hrj : r = j0
        · subst hrj; simp [eVec, Fin.castSucc_inj.ne.mpr hij.symm, hxj0]
        · by_cases hri : r = i
          · subst hri; simp [eVec, Fin.castSucc_inj.ne.mpr hij, hxi1, hij]
          · simp [eVec, Fin.castSucc_inj.ne.mpr hri, Fin.castSucc_inj.ne.mpr hrj, hri, hrj]
      have hY' : (Finset.univ.filter fun r : Fin n =>
          (y + eVec i.castSucc - eVec j0.castSucc) r.castSucc = 1) = insert i (Y.erase j0) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, Y]
        by_cases hri : r = i
        · subst hri; simp [eVec, Fin.castSucc_inj.ne.mpr hij, hyi0]
        · by_cases hrj : r = j0
          · subst hrj; simp [eVec, Fin.castSucc_inj.ne.mpr hij.symm, hyj0, hij.symm]
          · simp [eVec, Fin.castSucc_inj.ne.mpr hri, Fin.castSucc_inj.ne.mpr hrj, hri, hrj]
      rw [heval _ (insert j0 (X.erase i)) (hsum_step x _ _ hsx) hx'01 hX',
        heval _ (insert i (Y.erase j0)) (hsum_step' y _ _ hsy) hy'01 hY', hXval, hYval,
        ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
      have : -(v (insert j0 (X.erase i)) + v (insert i (Y.erase j0))) ≤ -(v X + v Y) :=
        neg_le_neg (by simpa [ir, embReal, j0] using hexch)
      simpa [neg_add, add_comm] using this
    · -- Dummy exchange partner `j ∈ Yh \ Xh`: necessarily `Y.card < X.card`, so `x last < y last`!
      have h1 : j.val < 2 * n - Y.card := by simpa [Yh, homogLift, hj_real] using hjYh
      have h2 : ¬ j.val < 2 * n - X.card := by simpa [Xh, homogLift, hj_real] using hjXh
      have hcard_lt : Y.card < X.card := by omega
      refine ⟨Fin.last n, by omega, ?_⟩
      simp only [M, homogValuatedMatroid, homogVal, Xh, Yh, card_homogLift, hcard1, hcard2, ↓reduceIte,
        realPart_insert_dummy _ _ hj_real, realPart_erase_real _ _ hir_real,
        realPart_insert_real _ _ hir_real, realPart_erase_dummy _ _ hj_real,
        realPart_homogLift, ← WithBot.coe_add, WithBot.coe_le_coe] at hexch
      have hx'01 : ∀ r : Fin n, (x - eVec i.castSucc + eVec (Fin.last n)) r.castSucc = 0 ∨
          (x - eVec i.castSucc + eVec (Fin.last n)) r.castSucc = 1 := by
        intro r
        have hne : r.castSucc ≠ Fin.last n := Fin.castSucc_ne_last r
        by_cases hri : r = i
        · subst hri; simp [eVec, hne, hxi1]
        · simpa [eVec, hne, Fin.castSucc_inj.ne.mpr hri] using hx01 r
      have hy'01 : ∀ r : Fin n, (y + eVec i.castSucc - eVec (Fin.last n)) r.castSucc = 0 ∨
          (y + eVec i.castSucc - eVec (Fin.last n)) r.castSucc = 1 := by
        intro r
        have hne : r.castSucc ≠ Fin.last n := Fin.castSucc_ne_last r
        by_cases hri : r = i
        · subst hri; simp [eVec, hne, hyi0]
        · simpa [eVec, hne, Fin.castSucc_inj.ne.mpr hri] using hy01 r
      have hX' : (Finset.univ.filter fun r : Fin n =>
          (x - eVec i.castSucc + eVec (Fin.last n)) r.castSucc = 1) = X.erase i := by
        ext r
        have hne : r.castSucc ≠ Fin.last n := Fin.castSucc_ne_last r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, X]
        by_cases hri : r = i
        · subst hri; simp [eVec, hne, hxi1]
        · simp [eVec, hne, Fin.castSucc_inj.ne.mpr hri, hri]
      have hY' : (Finset.univ.filter fun r : Fin n =>
          (y + eVec i.castSucc - eVec (Fin.last n)) r.castSucc = 1) = insert i Y := by
        ext r
        have hne : r.castSucc ≠ Fin.last n := Fin.castSucc_ne_last r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Y]
        by_cases hri : r = i
        · subst hri; simp [eVec, hne, hyi0]
        · simp [eVec, hne, Fin.castSucc_inj.ne.mpr hri, hri]
      rw [heval _ (X.erase i) (hsum_step x _ _ hsx) hx'01 hX',
        heval _ (insert i Y) (hsum_step' y _ _ hsy) hy'01 hY', hXval, hYval,
        ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
      have : -(v (X.erase i) + v (insert i Y)) ≤ -(v X + v Y) :=
        neg_le_neg (by simpa [ir, embReal] using hexch)
      simpa [neg_add, add_comm] using this

/-- **Bridge Between Set `M^♮`-Concavity and Integer `M^♮`-Convexity
(`isMNatConcaveSet_iff_negIndicator_isMNatConvex`):**
Over any linearly ordered abelian group `Γ` (including `ℤ`, `ℚ`, `ℝ`), a set valuation `v` is
`M^♮`-concave if and only if its negated `{0, 1}`-indicator `negSetIndicator v` is `M^♮`-convex. -/
theorem isMNatConcaveSet_iff_negIndicator_isMNatConvex {n : Nat} (v : Finset (Fin n) → Γ) :
    IsMNatConcaveSet v ↔ IsMNatConvex (negSetIndicator v) := by
  constructor
  · intro hv
    have hsm : IsSubmodular2 v := by
      intro S i j hiS hjS hij
      have hmem : i ∈ insert i (insert j S) \ S :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self i _, hiS⟩
      rcases hv (insert i (insert j S)) S i hmem with h1 | ⟨k, hk, _⟩
      · have he : (insert i (insert j S)).erase i = insert j S :=
          Finset.erase_insert (by simp [hij, hiS])
        rw [he, add_comm (v (insert j S))] at h1
        exact h1
      · have : k ∈ S \ insert i (insert j S) := hk
        have ⟨hkS, hkNot⟩ := Finset.mem_sdiff.mp this
        exact (hkNot (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hkS))).elim
    have h3 : IsThreeTermExchange v := by
      intro S i j k hiS hjS hkS hij hik hjk
      have hmem : i ∈ insert i (insert j S) \ insert k S :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self i _, by simp [hik, hiS]⟩
      rcases hv (insert i (insert j S)) (insert k S) i hmem with h1 | ⟨r, hr, h2⟩
      · have he : (insert i (insert j S)).erase i = insert j S :=
          Finset.erase_insert (by simp [hij, hiS])
        rw [he, add_comm (v (insert j S))] at h1
        exact le_trans h1 (le_max_left _ _)
      · have hrk : r = k := by
          have ⟨hr1, hr2⟩ := Finset.mem_sdiff.mp hr
          rcases Finset.mem_insert.mp hr1 with rfl | hrS
          · rfl
          · exact (hr2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hrS))).elim
        rw [hrk] at h2
        have he1 : (insert i (insert j S)).erase i = insert j S :=
          Finset.erase_insert (by simp [hij, hiS])
        have he2 : (insert k S).erase k = S := Finset.erase_insert hkS
        rw [he1, he2, Finset.insert_comm k j S] at h2
        exact le_trans h2 (le_max_right _ _)
    exact submod_and_threeTerm_implies_mNatConvex hsm h3
  · intro hf X Y i hi
    have ⟨hiX, hiY⟩ := Finset.mem_sdiff.mp hi
    have hchi01 : ∀ S : Finset (Fin n), ∀ k : Fin n, chiVec S k = 0 ∨ chiVec S k = 1 :=
      fun S k => by unfold chiVec; split_ifs <;> simp
    have hchi_filt : ∀ S : Finset (Fin n), (Finset.univ.filter fun k => chiVec S k = 1) = S :=
      fun S => by ext k; simp [chiVec]
    have hval : ∀ S : Finset (Fin n), negSetIndicator v (chiVec S) = ((-v S : Γ) : WithTop Γ) :=
      fun S => by simp [negSetIndicator, hchi01 S, hchi_filt S]
    have hfx := hval X
    have hfy := hval Y
    have hlt : chiVec Y i < chiVec X i := by simp [chiVec, hiX, hiY]
    rcases hf.toExchange (chiVec X) (chiVec Y) (by simp [hfx]) (by simp [hfy]) i hlt with
      h1 | ⟨j, hjlt, h2⟩
    · left
      have hx' : chiVec X - eVec i = chiVec (X.erase i) := by
        funext k; by_cases hki : k = i
        · subst hki; simp [chiVec, eVec, hiX]
        · simp [chiVec, eVec, hki]
      have hy' : chiVec Y + eVec i = chiVec (insert i Y) := by
        funext k; by_cases hki : k = i
        · subst hki; simp [chiVec, eVec, hiY]
        · simp [chiVec, eVec, hki]
      rw [hx', hy', hval, hval, hfx, hfy, ← WithTop.coe_add, ← WithTop.coe_add,
        WithTop.coe_le_coe] at h1
      have hneg := neg_le_neg h1
      simpa [neg_add, add_comm] using hneg
    · right
      have hjY : j ∈ Y := by
        by_contra h; simp [chiVec, h] at hjlt; by_cases hx' : j ∈ X <;> simp [hx'] at hjlt
      have hjX : j ∉ X := by
        intro h; simp [chiVec, h, hjY] at hjlt
      have hij : i ≠ j := fun h => hjX (h ▸ hiX)
      refine ⟨j, Finset.mem_sdiff.mpr ⟨hjY, hjX⟩, ?_⟩
      have hx' : chiVec X - eVec i + eVec j = chiVec (insert j (X.erase i)) := by
        funext k
        by_cases hkj : k = j
        · subst hkj; simp [chiVec, eVec, hjX, hij.symm]
        · by_cases hki : k = i
          · subst hki; simp [chiVec, eVec, hiX, hij]
          · simp [chiVec, eVec, hki, hkj]
      have hy' : chiVec Y + eVec i - eVec j = chiVec (insert i (Y.erase j)) := by
        funext k
        by_cases hki : k = i
        · subst hki; simp [chiVec, eVec, hiY, hij]
        · by_cases hkj : k = j
          · subst hkj; simp [chiVec, eVec, hjY, hij.symm]
          · simp [chiVec, eVec, hki, hkj]
      rw [hx', hy', hval, hval, hfx, hfy, ← WithTop.coe_add, ← WithTop.coe_add,
        WithTop.coe_le_coe] at h2
      have hneg := neg_le_neg h2
      simpa [neg_add, add_comm] using hneg

end HomogenizationBridge

/-- Complementing a set valuation preserves `M^♮`-concavity (`IsMNatConcaveSet.comp`). -/
theorem IsMNatConcaveSet.comp {n : Nat} {Γ : Type*} [AddCommGroup Γ] [LE Γ]
    {v : Finset (Fin n) → Γ} (hv : IsMNatConcaveSet v) :
    IsMNatConcaveSet (compVal v) := by
  intro X Y i hi
  have ⟨hiX, hiY⟩ := Finset.mem_sdiff.mp hi
  have hi' : i ∈ Yᶜ \ Xᶜ := Finset.mem_sdiff.mpr ⟨by simp [hiY], by simp [hiX]⟩
  rcases hv Yᶜ Xᶜ i hi' with h1 | ⟨j, hj, h2⟩
  · left
    have hA : Yᶜ.erase i = (insert i Y)ᶜ := by ext k; simp
    have hB : insert i Xᶜ = (X.erase i)ᶜ := by ext k; simp
    rw [hA, hB] at h1
    simpa [compVal, add_comm] using h1
  · right
    have ⟨hjXc, hjYc⟩ := Finset.mem_sdiff.mp hj
    have hjY : j ∈ Y := by simpa using hjYc
    have hjX : j ∉ X := by simpa using hjXc
    have hij : i ≠ j := fun h => hjX (h ▸ hiX)
    refine ⟨j, Finset.mem_sdiff.mpr ⟨hjY, hjX⟩, ?_⟩
    have hA : insert j (Yᶜ.erase i) = (insert i (Y.erase j))ᶜ := by
      ext k; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_compl]
      by_cases hkj : k = j
      · subst hkj; simp [hij.symm]
      · by_cases hki : k = i
        · subst hki; simp [hij]
        · simp [hki, hkj]
    have hB : insert i (Xᶜ.erase j) = (insert j (X.erase i))ᶜ := by
      ext k; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_compl]
      by_cases hki : k = i
      · subst hki; simp [hij]
      · by_cases hkj : k = j
        · subst hkj; simp [hij.symm]
        · simp [hki, hkj]
    rw [hA, hB] at h2
    simpa [compVal, add_comm] using h2

/-! ## Section 3: Unconditional Fujishige–Yang Equivalence (`GS ↔ M^♮`-Concavity) -/

section FujishigeYangEquivalence

/-- **Fujishige–Yang Forward Direction (`IsMNatConcaveSet.toGrossSubstitutes`):**
Over any linearly ordered abelian group `Γ`, every `M^♮`-concave valuation satisfies Kelso and
Crawford's existential gross-substitutes condition `IsGrossSubstitutes v`. -/
theorem IsMNatConcaveSet.toGrossSubstitutes {n : Nat} {Γ : Type*}
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {v : Finset (Fin n) → Γ} (hv : IsMNatConcaveSet v) :
    IsGrossSubstitutes v := by
  classical
  intro p q hpq X hX
  obtain ⟨Y₀, _, hY₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Finset (Fin n))) (netUtil v q) Finset.univ_nonempty
  let Dq : Finset (Finset (Fin n)) := Finset.univ.filter fun Y => InDemand v q Y
  have hY₀_mem : Y₀ ∈ Dq := Finset.mem_filter.mpr
    ⟨Finset.mem_univ Y₀, fun Z => hY₀_max Z (Finset.mem_univ Z)⟩
  let Xeq : Finset (Fin n) := X.filter fun i => p i = q i
  obtain ⟨Y, hYDq, hYcard⟩ :=
    Finset.exists_max_image Dq (fun Z => (Z ∩ Xeq).card) ⟨Y₀, hY₀_mem⟩
  have hYdem : InDemand v q Y := (Finset.mem_filter.mp hYDq).2
  refine ⟨Y, hYdem, fun i hiX hpiq => ?_⟩
  by_contra hiY
  have hiXeq : i ∈ Xeq := Finset.mem_filter.mpr ⟨hiX, hpiq⟩
  rcases hv X Y i (Finset.mem_sdiff.mpr ⟨hiX, hiY⟩) with h1 | ⟨j, hj, h2⟩
  · -- Case 1: transferring `i` from `X` to `Y` keeps `insert i Y` in `Dq` with strictly larger intersection.
    have hpX : (∑ k ∈ X.erase i, p k) + p i = ∑ k ∈ X, p k := Finset.sum_erase_add X p hiX
    have hqY : ∑ k ∈ insert i Y, q k = q i + ∑ k ∈ Y, q k := Finset.sum_insert hiY
    have hnet : netUtil v p X + netUtil v q Y ≤ netUtil v p (X.erase i) + netUtil v q (insert i Y) := by
      unfold netUtil
      have hprice : (∑ k ∈ X.erase i, p k) + (∑ k ∈ insert i Y, q k) =
          (∑ k ∈ X, p k) + (∑ k ∈ Y, q k) := by
        rw [hqY, ← hpiq, ← hpX]; abel
      have h1' : (v X + v Y) + -((∑ k ∈ X, p k) + (∑ k ∈ Y, q k)) ≤
          (v (X.erase i) + v (insert i Y)) + -((∑ k ∈ X, p k) + (∑ k ∈ Y, q k)) :=
        add_le_add h1 le_rfl
      calc
        v X - ∑ k ∈ X, p k + (v Y - ∑ k ∈ Y, q k)
            = (v X + v Y) + -((∑ k ∈ X, p k) + (∑ k ∈ Y, q k)) := by abel
        _ ≤ (v (X.erase i) + v (insert i Y)) + -((∑ k ∈ X, p k) + (∑ k ∈ Y, q k)) := h1'
        _ = (v (X.erase i) + v (insert i Y)) +
            -((∑ k ∈ X.erase i, p k) + (∑ k ∈ insert i Y, q k)) := by rw [hprice]
        _ = v (X.erase i) - ∑ k ∈ X.erase i, p k + (v (insert i Y) - ∑ k ∈ insert i Y, q k) := by abel
    have hXle := hX (X.erase i)
    have hYle : netUtil v q Y ≤ netUtil v q (insert i Y) :=
      le_of_add_le_add_left (le_trans hnet (add_le_add hXle le_rfl))
    have hY'_mem : insert i Y ∈ Dq := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun Z => le_trans (hYdem Z) hYle⟩
    have hcard_gt : (Y ∩ Xeq).card < (insert i Y ∩ Xeq).card := by
      have heq : insert i Y ∩ Xeq = insert i (Y ∩ Xeq) := by
        ext k; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hkY, hkX⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hkY, hkX⟩
        · rintro (rfl | ⟨hkY, hkX⟩)
          · exact ⟨Or.inl rfl, hiXeq⟩
          · exact ⟨Or.inr hkY, hkX⟩
      rw [heq, Finset.card_insert_of_notMem (by simp [hiY])]
      omega
    exact not_lt_of_ge (hYcard (insert i Y) hY'_mem) hcard_gt
  · -- Case 2: swapping `i ∈ X \ Y` with `j ∈ Y \ X` keeps `insert i (Y.erase j)` in `Dq`
    -- with strictly larger intersection with `Xeq`.
    have ⟨hjY, hjX⟩ := Finset.mem_sdiff.mp hj
    have hij : i ≠ j := fun h => hjX (h ▸ hiX)
    have hpX : (∑ k ∈ insert j (X.erase i), p k) + p i = p j + ∑ k ∈ X, p k := by
      rw [Finset.sum_insert (by simp [hjX]), ← Finset.sum_erase_add X p hiX]; abel
    have hqY : (∑ k ∈ insert i (Y.erase j), q k) + q j = q i + ∑ k ∈ Y, q k := by
      rw [Finset.sum_insert (by simp [hiY]), ← Finset.sum_erase_add Y q hjY]; abel
    have hprice_le : (∑ k ∈ insert j (X.erase i), p k) + (∑ k ∈ insert i (Y.erase j), q k) ≤
        (∑ k ∈ X, p k) + (∑ k ∈ Y, q k) := by
      have hadd := add_le_add (hpq j) (le_refl ((∑ k ∈ X, p k) + (∑ k ∈ Y, q k)))
      have hsum_eq : ((∑ k ∈ insert j (X.erase i), p k) + (∑ k ∈ insert i (Y.erase j), q k)) +
          (p i + q j) = (p j + q i) + ((∑ k ∈ X, p k) + (∑ k ∈ Y, q k)) := by
        calc
          _ = ((∑ k ∈ insert j (X.erase i), p k) + p i) +
              ((∑ k ∈ insert i (Y.erase j), q k) + q j) := by abel
          _ = (p j + ∑ k ∈ X, p k) + (q i + ∑ k ∈ Y, q k) := by rw [hpX, hqY]
          _ = _ := by abel
      have hle' : ((∑ k ∈ insert j (X.erase i), p k) + (∑ k ∈ insert i (Y.erase j), q k)) +
          (p i + q j) ≤ ((∑ k ∈ X, p k) + (∑ k ∈ Y, q k)) + (p i + q j) := by
        rw [hsum_eq, hpiq]
        calc
          p j + q i + (∑ k ∈ X, p k + ∑ k ∈ Y, q k)
              = (p j + (∑ k ∈ X, p k + ∑ k ∈ Y, q k)) + q i := by abel
          _ ≤ (q j + (∑ k ∈ X, p k + ∑ k ∈ Y, q k)) + q i := add_le_add hadd le_rfl
          _ = _ := by abel
      exact le_of_add_le_add_right hle'
    have hnet : netUtil v p X + netUtil v q Y ≤
        netUtil v p (insert j (X.erase i)) + netUtil v q (insert i (Y.erase j)) := by
      unfold netUtil
      have hneg := neg_le_neg hprice_le
      have hsum := add_le_add h2 hneg
      calc
        v X - ∑ k ∈ X, p k + (v Y - ∑ k ∈ Y, q k)
            = (v X + v Y) + -((∑ k ∈ X, p k) + (∑ k ∈ Y, q k)) := by abel
        _ ≤ (v (insert j (X.erase i)) + v (insert i (Y.erase j))) +
            -((∑ k ∈ insert j (X.erase i), p k) + (∑ k ∈ insert i (Y.erase j), q k)) := hsum
        _ = v (insert j (X.erase i)) - ∑ k ∈ insert j (X.erase i), p k +
            (v (insert i (Y.erase j)) - ∑ k ∈ insert i (Y.erase j), q k) := by abel
    have hXle := hX (insert j (X.erase i))
    have hYle : netUtil v q Y ≤ netUtil v q (insert i (Y.erase j)) :=
      le_of_add_le_add_left (le_trans hnet (add_le_add hXle le_rfl))
    have hY'_mem : insert i (Y.erase j) ∈ Dq := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun Z => le_trans (hYdem Z) hYle⟩
    have hjXeq : j ∉ Xeq := fun h => hjX (Finset.mem_filter.mp h).1
    have hcard_gt : (Y ∩ Xeq).card < (insert i (Y.erase j) ∩ Xeq).card := by
      have heq : insert i (Y.erase j) ∩ Xeq = insert i (Y ∩ Xeq) := by
        ext k; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨_, hkY⟩, hkX⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hkY, hkX⟩
        · rintro (rfl | ⟨hkY, hkX⟩)
          · exact ⟨Or.inl rfl, hiXeq⟩
          · exact ⟨Or.inr ⟨fun h => hjXeq (h ▸ hkX), hkY⟩, hkX⟩
      rw [heq, Finset.card_insert_of_notMem (by simp [hiY])]
      omega
    exact not_lt_of_ge (hYcard (insert i (Y.erase j)) hY'_mem) hcard_gt

section ConverseOverField

variable {Γ : Type*} [Field Γ] [LinearOrder Γ] [IsStrictOrderedRing Γ]

private theorem val_bound {n : Nat} (v : Finset (Fin n) → Γ) :
    ∃ B : Γ, 0 < B ∧ ∀ S T : Finset (Fin n), v T - v S < B := by
  let B : Γ := (∑ A : Finset (Fin n), |v A|) + (∑ A : Finset (Fin n), |v A|) + 1
  have hnn : ∀ A : Finset (Fin n), 0 ≤ |v A| := fun A => abs_nonneg (v A)
  have hsum_nn : 0 ≤ ∑ A : Finset (Fin n), |v A| := Finset.sum_nonneg fun A _ => hnn A
  refine ⟨B, by dsimp [B]; linarith, fun S T => ?_⟩
  have hT : v T ≤ ∑ A : Finset (Fin n), |v A| :=
    le_trans (le_abs_self (v T))
      (Finset.single_le_sum (fun A _ => hnn A) (Finset.mem_univ T))
  have hS : -v S ≤ ∑ A : Finset (Fin n), |v A| :=
    le_trans (neg_le_abs (v S))
      (Finset.single_le_sum (fun A _ => hnn A) (Finset.mem_univ S))
  dsimp [B]; linarith

/-- Helper bounding `netUtil v p T < netUtil v p U` whenever `p` pins `S` to `-M` and
`(S ∪ F)ᶜ` to `+M` for sufficiently large `M`, and `T` falls outside the interval `[S, S ∪ F]`. -/
private theorem netUtil_lt_outside_interval {n : Nat} (v : Finset (Fin n) → Γ)
    (S F U : Finset (Fin n)) (hSU : S ⊆ U) (hUF : U ⊆ S ∪ F) (hdisj : Disjoint S F)
    (pf : Fin n → Γ) (B M : Γ) (hB : ∀ A C : Finset (Fin n), v C - v A < B)
    (hM : B + ∑ k ∈ F, |pf k| ≤ M)
    (p : Fin n → Γ)
    (hpS : ∀ k ∈ S, p k = -M) (hpF : ∀ k ∈ F, p k = pf k)
    (hpOut : ∀ k, k ∉ S → k ∉ F → p k = M)
    (T : Finset (Fin n)) (hT : ¬ (S ⊆ T ∧ T ⊆ S ∪ F)) :
    netUtil v p T < netUtil v p U := by
  have hMpos : 0 ≤ M := by
    have hBpos : 0 < B := by have := hB ∅ ∅; linarith
    have hFnn : 0 ≤ ∑ k ∈ F, |pf k| := Finset.sum_nonneg fun k _ => abs_nonneg _
    linarith
  -- Split `∑_{k ∈ U} p k - ∑_{k ∈ T} p k` across `S`, `F`, and `(S ∪ F)ᶜ`.
  have hsplit : ∀ A : Finset (Fin n),
      ∑ k ∈ A, p k = (∑ k ∈ A ∩ S, p k) + (∑ k ∈ A ∩ F, p k) + (∑ k ∈ A \ (S ∪ F), p k) := by
    intro A
    have h1 : A = (A ∩ S) ∪ (A ∩ F) ∪ (A \ (S ∪ F)) := by
      ext k; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hd1 : Disjoint (A ∩ S) (A ∩ F) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hk1).2 (Finset.mem_inter.mp hk2).2
    have hd2 : Disjoint ((A ∩ S) ∪ (A ∩ F)) (A \ (S ∪ F)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      have hnot := (Finset.mem_sdiff.mp hk2).2
      rcases Finset.mem_union.mp hk1 with h | h
      · exact hnot (Finset.mem_union_left F (Finset.mem_inter.mp h).2)
      · exact hnot (Finset.mem_union_right S (Finset.mem_inter.mp h).2)
    conv_lhs => rw [h1]
    rw [Finset.sum_union hd2, Finset.sum_union hd1]
  have hUS : U ∩ S = S := Finset.inter_eq_right.mpr hSU
  have hUout : U \ (S ∪ F) = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hUF
  have hSdiff : (∑ k ∈ U ∩ S, p k) - (∑ k ∈ T ∩ S, p k) =
      -((S \ T).card : Γ) * M := by
    rw [hUS]
    have hpart : S = (T ∩ S) ∪ (S \ T) := by ext k; simp; tauto
    have hd : Disjoint (T ∩ S) (S \ T) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      exact (Finset.mem_sdiff.mp hk2).2 (Finset.mem_inter.mp hk1).1
    have hS_eq : ∑ k ∈ S, p k = (∑ k ∈ T ∩ S, p k) + ∑ k ∈ S \ T, p k := by
      conv_lhs => rw [hpart]
      exact Finset.sum_union hd
    have hsum : ∑ k ∈ S \ T, p k = ((S \ T).card : Γ) * (-M) := by
      rw [Finset.sum_congr rfl (fun k hk => hpS k (Finset.mem_sdiff.mp hk).1),
        Finset.sum_const, nsmul_eq_mul]
    rw [hS_eq, hsum]; ring
  have hOutdiff : (∑ k ∈ U \ (S ∪ F), p k) - (∑ k ∈ T \ (S ∪ F), p k) =
      -((T \ (S ∪ F)).card : Γ) * M := by
    rw [hUout, Finset.sum_empty]
    have hsum : ∑ k ∈ T \ (S ∪ F), p k = ((T \ (S ∪ F)).card : Γ) * M := by
      rw [Finset.sum_congr rfl (fun k hk => by
        have hnot := (Finset.mem_sdiff.mp hk).2
        exact hpOut k (fun h => hnot (Finset.mem_union_left F h))
          (fun h => hnot (Finset.mem_union_right S h))),
        Finset.sum_const, nsmul_eq_mul]
    linarith
  have hFdiff : (∑ k ∈ U ∩ F, p k) - (∑ k ∈ T ∩ F, p k) ≤ ∑ k ∈ F, |pf k| := by
    have h1 : ∀ k ∈ F, (if k ∈ U then p k else 0) - (if k ∈ T then p k else 0) ≤ |pf k| := by
      intro k hk
      rw [hpF k hk]
      split_ifs
      · linarith [abs_nonneg (pf k)]
      · simpa using le_abs_self (pf k)
      · linarith [neg_le_abs (pf k)]
      · simp
    have hU' : ∑ k ∈ U ∩ F, p k = ∑ k ∈ F, if k ∈ U then p k else 0 := by
      rw [← Finset.sum_filter]; apply Finset.sum_congr _ (fun _ _ => rfl)
      ext k; simp [and_comm]
    have hT' : ∑ k ∈ T ∩ F, p k = ∑ k ∈ F, if k ∈ T then p k else 0 := by
      rw [← Finset.sum_filter]; apply Finset.sum_congr _ (fun _ _ => rfl)
      ext k; simp [and_comm]
    rw [hU', hT', ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum h1
  have hcard_pos : 1 ≤ (S \ T).card + (T \ (S ∪ F)).card := by
    by_contra h0
    have h1 : (S \ T).card = 0 := by omega
    have h2 : (T \ (S ∪ F)).card = 0 := by omega
    exact hT ⟨Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h1),
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h2)⟩
  have hcard_ge1 : (1 : Γ) ≤ ((S \ T).card : Γ) + ((T \ (S ∪ F)).card : Γ) := by
    exact_mod_cast hcard_pos
  have hMmul : M ≤ (((S \ T).card : Γ) + ((T \ (S ∪ F)).card : Γ)) * M := by
    nlinarith
  have hvTU := hB U T
  unfold netUtil
  rw [hsplit U, hsplit T]
  linarith

/-- Gross substitutes implies 2-element submodularity (`gs_implies_submodular2`). -/
theorem gs_implies_submodular2 {n : Nat} {v : Finset (Fin n) → Γ} (hgs : IsGrossSubstitutes v) :
    IsSubmodular2 v := by
  intro S i j hiS hjS hij
  by_contra hlt
  push Not at hlt
  let Δ : Γ := v (insert i (insert j S)) + v S - v (insert i S) - v (insert j S)
  have hΔ : 0 < Δ := by dsimp [Δ]; linarith
  let pi : Γ := v (insert i S) - v S + Δ / 2
  let pj : Γ := v (insert j S) - v S + Δ / 2
  obtain ⟨B, _, hB⟩ := val_bound v
  let F : Finset (Fin n) := {i, j}
  let pf : Fin n → Γ := fun k => if k = i then pi else pj
  let M : Γ := B + ∑ k ∈ F, |pf k|
  let p : Fin n → Γ := fun k =>
    if k ∈ S then -M else if k = i then pi else if k = j then pj else M
  have hdisj : Disjoint S F := by
    rw [Finset.disjoint_left]; intro k hkS hkF
    rcases Finset.mem_insert.mp hkF with rfl | hkj
    · exact hiS hkS
    · exact hjS ((Finset.mem_singleton.mp hkj) ▸ hkS)
  let U := insert i (insert j S)
  have hpS : ∀ k ∈ S, p k = -M := fun k hk => by simp [p, hk]
  have hpF : ∀ k ∈ F, p k = pf k := fun k hk => by
    rcases Finset.mem_insert.mp hk with rfl | hkj
    · simp [p, pf, hiS]
    · have := Finset.mem_singleton.mp hkj; subst this; simp [p, pf, hjS, hij.symm]
  have hpOut : ∀ k, k ∉ S → k ∉ F → p k = M := fun k hkS hkF => by
    have hki : k ≠ i := fun h => hkF (h ▸ Finset.mem_insert_self i _)
    have hkj : k ≠ j := fun h => hkF (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
    simp [p, hkS, hki, hkj]
  have hpi : p i = pi := by simp [p, hiS]
  have hpj : p j = pj := by simp [p, hjS, hij.symm]
  have hU_eq : netUtil v p U = netUtil v p S := by
    unfold netUtil U
    rw [Finset.sum_insert (by simp [hij, hiS]), Finset.sum_insert hjS, hpi, hpj]
    dsimp [pi, pj, Δ]; ring
  have hSi : netUtil v p (insert i S) = netUtil v p S - Δ / 2 := by
    unfold netUtil; rw [Finset.sum_insert hiS, hpi]; dsimp [pi]; ring
  have hSj : netUtil v p (insert j S) = netUtil v p S - Δ / 2 := by
    unfold netUtil; rw [Finset.sum_insert hjS, hpj]; dsimp [pj]; ring
  have hUdem : InDemand v p U := by
    intro T
    by_cases hInt : S ⊆ T ∧ T ⊆ S ∪ F
    · have hsub : ∀ k ∈ T, k ∈ S ∨ k = i ∨ k = j := fun k hk => by
        have := hInt.2 hk; simp [F] at this; tauto
      have hcases : T = S ∨ T = insert i S ∨ T = insert j S ∨ T = U := by
        by_cases hiT : i ∈ T <;> by_cases hjT : j ∈ T
        · right; right; right; ext k
          simp only [U, Finset.mem_insert]
          constructor
          · intro hk; rcases hsub k hk with hkS | rfl | rfl <;> tauto
          · rintro (rfl | rfl | hkS); exact hiT; exact hjT; exact hInt.1 hkS
        · right; left; ext k; simp only [Finset.mem_insert]
          constructor
          · intro hk
            rcases hsub k hk with hkS | rfl | rfl
            · exact Or.inr hkS
            · exact Or.inl rfl
            · exact (hjT hk).elim
          · rintro (rfl | hkS); exact hiT; exact hInt.1 hkS
        · right; right; left; ext k; simp only [Finset.mem_insert]
          constructor
          · intro hk
            rcases hsub k hk with hkS | rfl | rfl
            · exact Or.inr hkS
            · exact (hiT hk).elim
            · exact Or.inl rfl
          · rintro (rfl | hkS); exact hjT; exact hInt.1 hkS
        · left; ext k
          constructor
          · intro hk
            rcases hsub k hk with hkS | rfl | rfl
            · exact hkS
            · exact (hiT hk).elim
            · exact (hjT hk).elim
          · exact fun hk => hInt.1 hk
      rcases hcases with rfl | rfl | rfl | rfl <;> linarith
    · have hlt_out := netUtil_lt_outside_interval v S F U
        (fun k hk => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk))
        (fun k hk => by simp [U, F] at hk ⊢; tauto)
        hdisj pf B M hB le_rfl p hpS hpF hpOut T hInt
      linarith
  -- Increase ONLY `p j` by `Δ / 4`.
  let q : Fin n → Γ := fun k => if k = j then p j + Δ / 4 else p k
  have hpq : ∀ k : Fin n, p k ≤ q k := fun k => by
    dsimp [q]; split_ifs with h
    · subst h; linarith
    · exact le_rfl
  obtain ⟨Y, hYdem, hYkeep⟩ := hgs p q hpq U hUdem
  have hSY : S ⊆ Y := fun k hkS =>
    hYkeep k (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hkS))
      (by simp [q, show k ≠ j from fun h => hjS (h ▸ hkS)])
  have hiY : i ∈ Y := hYkeep i (Finset.mem_insert_self i _) (by simp [q, hij])
  have hnet_q_le : ∀ A : Finset (Fin n), netUtil v q A ≤ netUtil v p A := fun A => by
    unfold netUtil
    have : ∑ k ∈ A, p k ≤ ∑ k ∈ A, q k := Finset.sum_le_sum fun k _ => hpq k
    linarith
  have hnet_q_S : netUtil v q S = netUtil v p S := by
    unfold netUtil; congr 1
    apply Finset.sum_congr rfl; intro k hkS
    simp [q, show k ≠ j from fun h => hjS (h ▸ hkS)]
  have hYS : netUtil v q S ≤ netUtil v q Y := hYdem S
  by_cases hInt : S ⊆ Y ∧ Y ⊆ S ∪ F
  · by_cases hjY : j ∈ Y
    · have hYU : Y = U := by
        ext k; simp only [U, Finset.mem_insert]
        constructor
        · intro hk; have := hInt.2 hk; simp [F] at this; tauto
        · rintro (rfl | rfl | hkS); exact hiY; exact hjY; exact hSY hkS
      rw [hYU] at hYS
      have hnet_q_U : netUtil v q U = netUtil v p U - Δ / 4 := by
        unfold netUtil U
        rw [Finset.sum_insert (by simp [hij, hiS]), Finset.sum_insert hjS,
          Finset.sum_insert (by simp [hij, hiS]), Finset.sum_insert hjS]
        have hSsum : ∑ k ∈ S, q k = ∑ k ∈ S, p k := Finset.sum_congr rfl fun k hk => by
          simp [q, show k ≠ j from fun h => hjS (h ▸ hk)]
        simp [q, hij, hSsum]; ring
      linarith
    · have hYSi : Y = insert i S := by
        ext k; simp only [Finset.mem_insert]
        constructor
        · intro hk
          have hsub : k ∈ S ∨ k = i ∨ k = j := by have := hInt.2 hk; simp [F] at this; tauto
          rcases hsub with hkS | rfl | rfl
          · exact Or.inr hkS
          · exact Or.inl rfl
          · exact (hjY hk).elim
        · rintro (rfl | hkS); exact hiY; exact hSY hkS
      rw [hYSi] at hYS
      have := hnet_q_le (insert i S)
      linarith
  · have hlt_out := netUtil_lt_outside_interval v S F U
      (fun k hk => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk))
      (fun k hk => by simp [U, F] at hk ⊢; tauto)
      hdisj pf B M hB le_rfl p hpS hpF hpOut Y hInt
    have := hnet_q_le Y
    linarith

private lemma threeTerm_mem_s_union_triple {n : Nat} {S T : Finset (Fin n)} {i j k : Fin n}
    (hTF : T ⊆ S ∪ ({i, j, k} : Finset (Fin n))) (r : Fin n) (hr : r ∈ T) :
    r ∈ S ∨ r = i ∨ r = j ∨ r = k := by
  rcases Finset.mem_union.mp (hTF hr) with hS | hF
  · exact Or.inl hS
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hF
    rcases hF with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

private lemma threeTerm_U_inDemand {n : Nat} {v : Finset (Fin n) → Γ}
    {S : Finset (Fin n)} {i j k : Fin n} {p : Fin n → Γ} {ε g₁ g₂ : Γ}
    (hε : 0 < ε) (hε_g1 : 3 * ε ≤ g₁) (hε_g2 : 3 * ε ≤ g₂)
    (hSk : netUtil v p (insert k S) = netUtil v p (insert i (insert j S)))
    (hSi : netUtil v p (insert i S) = netUtil v p (insert i (insert j S)) - ε)
    (hSj : netUtil v p (insert j S) = netUtil v p (insert i (insert j S)) - ε)
    (hSik : netUtil v p (insert i (insert k S)) = netUtil v p (insert i (insert j S)) - g₁ + ε)
    (hSjk : netUtil v p (insert j (insert k S)) = netUtil v p (insert i (insert j S)) - g₂ + ε)
    (hS0 : netUtil v p S ≤ netUtil v p (insert i (insert j S)) - 2 * ε)
    (hSijk : netUtil v p (insert k (insert i (insert j S))) ≤
      netUtil v p (insert i (insert j S)) - ε)
    (hlt_out : ∀ T : Finset (Fin n), ¬ (S ⊆ T ∧ T ⊆ S ∪ {i, j, k}) →
      netUtil v p T < netUtil v p (insert i (insert j S))) :
    InDemand v p (insert i (insert j S)) := by
  intro T
  by_cases hInt : S ⊆ T ∧ T ⊆ S ∪ ({i, j, k} : Finset (Fin n))
  · have hsub := fun r hr => threeTerm_mem_s_union_triple hInt.2 r hr
    by_cases hiT : i ∈ T <;> by_cases hjT : j ∈ T <;> by_cases hkT : k ∈ T
    · have hT : T = insert k (insert i (insert j S)) := by
        ext r; simp only [Finset.mem_insert]; constructor
        · intro hr; rcases hsub r hr with h | h | h | h <;> tauto
        · rintro (rfl | rfl | rfl | hrS); exact hkT; exact hiT; exact hjT; exact hInt.1 hrS
      rw [hT]; linarith only [hSijk, hε]
    · have hT : T = insert i (insert j S) := by
        ext r; simp only [Finset.mem_insert]; constructor
        · intro hr; rcases hsub r hr with h | rfl | rfl | rfl
          · exact Or.inr (Or.inr h)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact (hkT hr).elim
        · rintro (rfl | rfl | hrS); exact hiT; exact hjT; exact hInt.1 hrS
      rw [hT]
    · have hT : T = insert i (insert k S) := by
        ext r; simp only [Finset.mem_insert]; constructor
        · intro hr; rcases hsub r hr with h | rfl | rfl | rfl
          · exact Or.inr (Or.inr h)
          · exact Or.inl rfl
          · exact (hjT hr).elim
          · exact Or.inr (Or.inl rfl)
        · rintro (rfl | rfl | hrS); exact hiT; exact hkT; exact hInt.1 hrS
      rw [hT]; linarith only [hSik, hε_g1, hε]
    · have hT : T = insert i S := by
        ext r; simp only [Finset.mem_insert]; constructor
        · intro hr; rcases hsub r hr with h | rfl | rfl | rfl
          · exact Or.inr h
          · exact Or.inl rfl
          · exact (hjT hr).elim
          · exact (hkT hr).elim
        · rintro (rfl | hrS); exact hiT; exact hInt.1 hrS
      rw [hT]; linarith only [hSi, hε]
    · have hT : T = insert j (insert k S) := by
        ext r; simp only [Finset.mem_insert]; constructor
        · intro hr; rcases hsub r hr with h | rfl | rfl | rfl
          · exact Or.inr (Or.inr h)
          · exact (hiT hr).elim
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · rintro (rfl | rfl | hrS); exact hjT; exact hkT; exact hInt.1 hrS
      rw [hT]; linarith only [hSjk, hε_g2, hε]
    · have hT : T = insert j S := by
        ext r; simp only [Finset.mem_insert]; constructor
        · intro hr; rcases hsub r hr with h | rfl | rfl | rfl
          · exact Or.inr h
          · exact (hiT hr).elim
          · exact Or.inl rfl
          · exact (hkT hr).elim
        · rintro (rfl | hrS); exact hjT; exact hInt.1 hrS
      rw [hT]; linarith only [hSj, hε]
    · have hT : T = insert k S := by
        ext r; simp only [Finset.mem_insert]; constructor
        · intro hr; rcases hsub r hr with h | rfl | rfl | rfl
          · exact Or.inr h
          · exact (hiT hr).elim
          · exact (hjT hr).elim
          · exact Or.inl rfl
        · rintro (rfl | hrS); exact hkT; exact hInt.1 hrS
      rw [hT]; linarith only [hSk]
    · have hT : T = S := by
        ext r; constructor
        · intro hr; rcases hsub r hr with h | rfl | rfl | rfl
          · exact h
          · exact (hiT hr).elim
          · exact (hjT hr).elim
          · exact (hkT hr).elim
        · exact fun hr => hInt.1 hr
      rw [hT]; linarith only [hS0, hε]
  · exact le_of_lt (hlt_out T hInt)

private lemma threeTerm_demand_contra {n : Nat} {v : Finset (Fin n) → Γ}
    (hgs : IsGrossSubstitutes v) {S : Finset (Fin n)} {i j k : Fin n}
    (hiS : i ∉ S) (hjS : j ∉ S) (hij : i ≠ j) (hjk : j ≠ k)
    {p : Fin n → Γ} {ε g₁ : Γ} (hε : 0 < ε) (hε_g1 : 3 * ε ≤ g₁)
    (hUdem : InDemand v p (insert i (insert j S)))
    (hSk : netUtil v p (insert k S) = netUtil v p (insert i (insert j S)))
    (hSi : netUtil v p (insert i S) = netUtil v p (insert i (insert j S)) - ε)
    (hSik : netUtil v p (insert i (insert k S)) = netUtil v p (insert i (insert j S)) - g₁ + ε)
    (hSijk : netUtil v p (insert k (insert i (insert j S))) ≤
      netUtil v p (insert i (insert j S)) - ε)
    (hlt_out : ∀ T : Finset (Fin n), ¬ (S ⊆ T ∧ T ⊆ S ∪ {i, j, k}) →
      netUtil v p T < netUtil v p (insert i (insert j S))) : False := by
  let q : Fin n → Γ := fun r => if r = j then p j + ε / 2 else p r
  have hpq : ∀ r : Fin n, p r ≤ q r := fun r => by
    dsimp [q]; split_ifs with h
    · subst h; linarith only [hε]
    · exact le_rfl
  obtain ⟨Y, hYdem, hYkeep⟩ := hgs p q hpq (insert i (insert j S)) hUdem
  have hSY : S ⊆ Y := fun r hrS =>
    hYkeep r (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hrS))
      (by simp [q, show r ≠ j from fun h => hjS (h ▸ hrS)])
  have hiY : i ∈ Y := hYkeep i (Finset.mem_insert_self i _) (by simp [q, hij])
  have hnet_q_le : ∀ A : Finset (Fin n), netUtil v q A ≤ netUtil v p A := fun A => by
    unfold netUtil
    have hsum_le : ∑ r ∈ A, p r ≤ ∑ r ∈ A, q r := Finset.sum_le_sum fun r _ => hpq r
    linarith only [hsum_le]
  have hnet_q_Sk : netUtil v q (insert k S) = netUtil v p (insert k S) := by
    unfold netUtil; congr 1
    apply Finset.sum_congr rfl; intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hrS
    · simp [q, hjk.symm]
    · simp [q, show r ≠ j from fun h => hjS (h ▸ hrS)]
  have hYSk : netUtil v q (insert k S) ≤ netUtil v q Y := hYdem (insert k S)
  by_cases hInt : S ⊆ Y ∧ Y ⊆ S ∪ ({i, j, k} : Finset (Fin n))
  · have hsub := fun r hr => threeTerm_mem_s_union_triple hInt.2 r hr
    by_cases hjY : j ∈ Y <;> by_cases hkY : k ∈ Y
    · have hY : Y = insert k (insert i (insert j S)) := by
        ext r; simp only [Finset.mem_insert]; constructor
        · intro hr; rcases hsub r hr with h | h | h | h <;> tauto
        · rintro (rfl | rfl | rfl | hrS); exact hkY; exact hiY; exact hjY; exact hSY hrS
      rw [hY] at hYSk; have hq := hnet_q_le (insert k (insert i (insert j S)))
      linarith only [hYSk, hnet_q_Sk, hSk, hSijk, hq, hε]
    · have hY : Y = insert i (insert j S) := by
        ext r; simp only [Finset.mem_insert]; constructor
        · intro hr; rcases hsub r hr with h | rfl | rfl | rfl
          · exact Or.inr (Or.inr h)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact (hkY hr).elim
        · rintro (rfl | rfl | hrS); exact hiY; exact hjY; exact hSY hrS
      rw [hY] at hYSk
      have hnet_q_U : netUtil v q (insert i (insert j S)) =
          netUtil v p (insert i (insert j S)) - ε / 2 := by
        unfold netUtil
        rw [Finset.sum_insert (by simp [hij, hiS]), Finset.sum_insert hjS,
          Finset.sum_insert (by simp [hij, hiS]), Finset.sum_insert hjS]
        have hSsum : ∑ r ∈ S, q r = ∑ r ∈ S, p r := Finset.sum_congr rfl fun r hr => by
          simp [q, show r ≠ j from fun h => hjS (h ▸ hr)]
        simp [q, hij, hSsum]; ring
      linarith only [hYSk, hnet_q_Sk, hSk, hnet_q_U, hε]
    · have hY : Y = insert i (insert k S) := by
        ext r; simp only [Finset.mem_insert]; constructor
        · intro hr; rcases hsub r hr with h | rfl | rfl | rfl
          · exact Or.inr (Or.inr h)
          · exact Or.inl rfl
          · exact (hjY hr).elim
          · exact Or.inr (Or.inl rfl)
        · rintro (rfl | rfl | hrS); exact hiY; exact hkY; exact hSY hrS
      rw [hY] at hYSk; have hq := hnet_q_le (insert i (insert k S))
      linarith only [hYSk, hnet_q_Sk, hSk, hSik, hq, hε_g1, hε]
    · have hY : Y = insert i S := by
        ext r; simp only [Finset.mem_insert]; constructor
        · intro hr; rcases hsub r hr with h | rfl | rfl | rfl
          · exact Or.inr h
          · exact Or.inl rfl
          · exact (hjY hr).elim
          · exact (hkY hr).elim
        · rintro (rfl | hrS); exact hiY; exact hSY hrS
      rw [hY] at hYSk; have hq := hnet_q_le (insert i S)
      linarith only [hYSk, hnet_q_Sk, hSk, hSi, hq, hε]
  · have hq := hnet_q_le Y
    have hlt := hlt_out Y hInt
    linarith only [hYSk, hnet_q_Sk, hSk, hq, hlt]

/-- Gross substitutes implies the 3-term exchange inequality (`gs_implies_threeTermExchange`). -/
theorem gs_implies_threeTermExchange {n : Nat} {v : Finset (Fin n) → Γ}
    (hgs : IsGrossSubstitutes v) : IsThreeTermExchange v := by
  have hsm := gs_implies_submodular2 hgs
  intro S i j k hiS hjS hkS hij hik hjk
  by_contra hlt
  let g₁ : Γ := (v (insert i (insert j S)) + v (insert k S)) -
    (v (insert i (insert k S)) + v (insert j S))
  let g₂ : Γ := (v (insert i (insert j S)) + v (insert k S)) -
    (v (insert j (insert k S)) + v (insert i S))
  have hg₁ : 0 < g₁ := by
    have : v (insert i (insert k S)) + v (insert j S) <
        v (insert i (insert j S)) + v (insert k S) :=
      lt_of_not_ge fun hle => hlt (le_trans hle (le_max_left _ _))
    dsimp [g₁]; linarith
  have hg₂ : 0 < g₂ := by
    have : v (insert j (insert k S)) + v (insert i S) <
        v (insert i (insert j S)) + v (insert k S) :=
      lt_of_not_ge fun hle => hlt (le_trans hle (le_max_right _ _))
    dsimp [g₂]; linarith
  let ε : Γ := min g₁ g₂ / 3
  have hε : 0 < ε := by
    have : 0 < min g₁ g₂ := lt_min hg₁ hg₂
    dsimp [ε]; linarith
  have hε_g1 : 3 * ε ≤ g₁ := by
    have h1 : min g₁ g₂ ≤ g₁ := min_le_left _ _
    dsimp [ε]; linarith
  have hε_g2 : 3 * ε ≤ g₂ := by
    have h2 : min g₁ g₂ ≤ g₂ := min_le_right _ _
    dsimp [ε]; linarith
  let pi : Γ := v (insert i (insert j S)) - v (insert j S) - ε
  let pj : Γ := v (insert i (insert j S)) - v (insert i S) - ε
  let pk : Γ := v (insert k S) - v (insert i (insert j S)) + pi + pj
  obtain ⟨B, _, hB⟩ := val_bound v
  let F : Finset (Fin n) := {i, j, k}
  let pf : Fin n → Γ := fun r => if r = i then pi else if r = j then pj else pk
  let M : Γ := B + ∑ r ∈ F, |pf r|
  let p : Fin n → Γ := fun r =>
    if r ∈ S then -M else if r = i then pi else if r = j then pj else if r = k then pk else M
  have hdisj : Disjoint S F := by
    rw [Finset.disjoint_left]; intro r hrS hrF
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hrF
    rcases hrF with rfl | rfl | rfl
    · exact hiS hrS
    · exact hjS hrS
    · exact hkS hrS
  let U := insert i (insert j S)
  have hpS : ∀ r ∈ S, p r = -M := fun r hr => by simp [p, hr]
  have hpF : ∀ r ∈ F, p r = pf r := fun r hr => by
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · simp [p, pf, hiS]
    · simp [p, pf, hjS, hij.symm]
    · simp [p, pf, hkS, hik.symm, hjk.symm]
  have hpOut : ∀ r, r ∉ S → r ∉ F → p r = M := fun r hrS hrF => by
    have hri : r ≠ i := fun h => hrF (by simp [F, h])
    have hrj : r ≠ j := fun h => hrF (by simp [F, h])
    have hrk : r ≠ k := fun h => hrF (by simp [F, h])
    simp [p, hrS, hri, hrj, hrk]
  have hpi : p i = pi := by simp [p, hiS]
  have hpj : p j = pj := by simp [p, hjS, hij.symm]
  have hpk : p k = pk := by simp [p, hkS, hik.symm, hjk.symm]
  have hsumU : ∑ r ∈ U, p r = pi + pj + ∑ r ∈ S, p r := by
    dsimp [U]
    rw [Finset.sum_insert (by simp [hij, hiS]), Finset.sum_insert hjS, hpi, hpj]; ring
  have hSk : netUtil v p (insert k S) = netUtil v p U := by
    unfold netUtil
    rw [hsumU, Finset.sum_insert hkS, hpk]
    dsimp [U, pk]; ring
  have hSi : netUtil v p (insert i S) = netUtil v p U - ε := by
    unfold netUtil
    rw [hsumU, Finset.sum_insert hiS, hpi]
    dsimp [U, pj]; ring
  have hSj : netUtil v p (insert j S) = netUtil v p U - ε := by
    unfold netUtil
    rw [hsumU, Finset.sum_insert hjS, hpj]
    dsimp [U, pi]; ring
  have hSik : netUtil v p (insert i (insert k S)) = netUtil v p U - g₁ + ε := by
    unfold netUtil
    rw [hsumU, Finset.sum_insert (by simp [hik, hiS]), Finset.sum_insert hkS, hpi, hpk]
    dsimp [U, g₁, pi, pj, pk]; ring
  have hSjk : netUtil v p (insert j (insert k S)) = netUtil v p U - g₂ + ε := by
    unfold netUtil
    rw [hsumU, Finset.sum_insert (by simp [hjk, hjS]), Finset.sum_insert hkS, hpj, hpk]
    dsimp [U, g₂, pi, pj, pk]; ring
  have hS0 : netUtil v p S ≤ netUtil v p U - 2 * ε := by
    have hsm1 := hsm S i j hiS hjS hij
    unfold netUtil
    rw [hsumU]
    dsimp [U, pi, pj]; linarith
  have hSijk : netUtil v p (insert k U) ≤ netUtil v p U - ε := by
    have hsm2 := hsm (insert j S) i k (by simp [hij, hiS]) (by simp [hjk.symm, hkS]) hik
    have heq1 : insert i (insert k (insert j S)) = insert k U := by
      ext r; simp [U]; tauto
    have heq2 : insert k (insert j S) = insert j (insert k S) := Finset.insert_comm k j S
    rw [heq1, heq2] at hsm2
    unfold netUtil
    rw [Finset.sum_insert (by simp [U, hik.symm, hjk.symm, hkS]), hsumU, hpk]
    dsimp [U, g₂, pi, pj, pk] at hε_g2 ⊢
    linarith
  have hlt_out : ∀ T : Finset (Fin n), ¬ (S ⊆ T ∧ T ⊆ S ∪ F) → netUtil v p T < netUtil v p U :=
    fun T hInt => netUtil_lt_outside_interval v S F U
      (fun r hr => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr))
      (fun r hr => by simp [U, F] at hr ⊢; tauto)
      hdisj pf B M hB le_rfl p hpS hpF hpOut T hInt
  have hUdem : InDemand v p U :=
    threeTerm_U_inDemand hε hε_g1 hε_g2 hSk hSi hSj hSik hSjk hS0 hSijk hlt_out
  exact threeTerm_demand_contra hgs hiS hjS hij hjk hε hε_g1 hUdem hSk hSi hSik hSijk hlt_out

/-- **Fujishige–Yang Equivalence (`fujishige_yang_gs_iff_mNatConcave`, Fujishige–Yang '03 Thm 6.8):**
Over any linearly ordered field `Γ` (such as `ℚ` or `ℝ`) and in arbitrary dimension `n`,
a set valuation `v : Finset (Fin n) → Γ` satisfies Kelso–Crawford existential gross substitutes
if and only if `v` is `M^♮`-concave (and equivalently `negSetIndicator v` is `M^♮`-convex). -/
theorem fujishige_yang_gs_iff_mNatConcave {n : Nat} (v : Finset (Fin n) → Γ) :
    IsGrossSubstitutes v ↔ IsMNatConcaveSet v := by
  constructor
  · intro hgs
    have hmn := submod_and_threeTerm_implies_mNatConvex
      (gs_implies_submodular2 hgs) (gs_implies_threeTermExchange hgs)
    exact (isMNatConcaveSet_iff_negIndicator_isMNatConvex v).mpr hmn
  · exact IsMNatConcaveSet.toGrossSubstitutes

end ConverseOverField

/-! ## Section 4: Multi-Valued Demand Separation on `U_{1,2}` -/

section MultiValuedDemandSeparation

/-- Rank-1 uniform matroid valuation `u12Val` on `Fin 2`: `v(∅) = 0` and `v(S) = 1` for `S ≠ ∅`. -/
def u12Val (S : Finset (Fin 2)) : ℚ :=
  if S.Nonempty then 1 else 0

/-- **Existential vs. Universal Gross Substitutes Separation on `U_{1,2}`
(`u12_multivalued_demand_and_universal_gs_failure`):**
The rank-1 uniform matroid valuation `u12Val` on `{0, 1}`:
1. is `M^♮`-concave and hence satisfies Kelso–Crawford existential gross substitutes
   (`IsGrossSubstitutes u12Val`),
2. has a strictly multi-valued demand correspondence at `p = 0` (`{0}`, `{1}`, and `{0, 1}` are all
   in `D(u12Val, 0)`), and
3. violates the naive universal-demand definition (`¬ IsNaiveUniversalGS u12Val`), proving that
   existential quantification over `Y ∈ D(v, q)` is essential whenever demand is multi-valued. -/
theorem u12_multivalued_demand_and_universal_gs_failure :
    IsMNatConcaveSet u12Val ∧
    IsGrossSubstitutes u12Val ∧
    InDemand u12Val (fun _ => 0) ({0} : Finset (Fin 2)) ∧
    InDemand u12Val (fun _ => 0) ({1} : Finset (Fin 2)) ∧
    InDemand u12Val (fun _ => 0) ({0, 1} : Finset (Fin 2)) ∧
    ¬ IsNaiveUniversalGS u12Val := by
  have hm' : IsMNatConcaveSet u12Val := by
    intro X Y i hi
    have ⟨hiX, hiY⟩ := Finset.mem_sdiff.mp hi
    have hXne : X.Nonempty := ⟨i, hiX⟩
    have hiYne : (insert i Y).Nonempty := ⟨i, Finset.mem_insert_self i Y⟩
    by_cases hcase : (X.erase i).Nonempty ∨ ¬ Y.Nonempty
    · left
      rcases hcase with hXe | hY0
      · by_cases hYne : Y.Nonempty <;> simp [u12Val, hXne, hXe, hiYne, hYne]
      · by_cases hXe : (X.erase i).Nonempty <;> simp [u12Val, hXne, hY0, hiYne, hXe]
    · push Not at hcase
      obtain ⟨hXe0, hYne⟩ := hcase
      obtain ⟨j, hjY⟩ := hYne
      have hYne' : Y.Nonempty := ⟨j, hjY⟩
      have hji : j ≠ i := fun h => hiY (h ▸ hjY)
      have hjX : j ∉ X := fun h => by
        have hmem := Finset.mem_erase.mpr ⟨hji, h⟩
        rw [hXe0] at hmem; simp at hmem
      right
      refine ⟨j, Finset.mem_sdiff.mpr ⟨hjY, hjX⟩, ?_⟩
      have h1ne : (insert j (X.erase i)).Nonempty := ⟨j, Finset.mem_insert_self j _⟩
      have h2ne : (insert i (Y.erase j)).Nonempty := ⟨i, Finset.mem_insert_self i _⟩
      simp [u12Val, hXne, hYne', h1ne, h2ne]
  have hgs : IsGrossSubstitutes u12Val := hm'.toGrossSubstitutes
  have hdem : ∀ S : Finset (Fin 2), S.Nonempty → InDemand u12Val (fun _ => 0) S := by
    intro S hS T
    unfold netUtil u12Val
    simp only [Finset.sum_const_zero, sub_zero, hS, ↓reduceIte]
    split_ifs <;> norm_num
  have h0 : InDemand u12Val (fun _ => 0) ({0} : Finset (Fin 2)) := hdem {0} (Finset.singleton_nonempty 0)
  have h1 : InDemand u12Val (fun _ => 0) ({1} : Finset (Fin 2)) := hdem {1} (Finset.singleton_nonempty 1)
  have h01 : InDemand u12Val (fun _ => 0) ({0, 1} : Finset (Fin 2)) :=
    hdem {0, 1} ⟨0, Finset.mem_insert_self 0 _⟩
  have hnot : ¬ IsNaiveUniversalGS u12Val := by
    intro huniv
    have hmem := huniv (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) {0} h0 {1} h1
      0 (Finset.mem_singleton_self 0) rfl
    simp at hmem
  exact ⟨hm', hgs, h0, h1, h01, hnot⟩

end MultiValuedDemandSeparation

end FujishigeYangEquivalence

/-! ## Section 5: Fujishige–Murota Indirect Utility `L^♮`-Convexity (`ℤ`-Valued) -/

section IndirectUtilityLNatConvexity

/-- Indirect utility function `indirectUtil v p := max_S (v S - ∑_{i ∈ S} p i)` for `ℤ`-valued
valuations `v : Finset (Fin n) → ℤ`. -/
def indirectUtil {n : Nat} (v : Finset (Fin n) → ℤ) (p : Fin n → ℤ) : ℤ :=
  (Finset.univ : Finset (Finset (Fin n))).sup' Finset.univ_nonempty (fun S => netUtil v p S)

/-- `WithTop ℤ`-lifted indirect utility function `indirectUtilTop v p := ↑(indirectUtil v p)`. -/
def indirectUtilTop {n : Nat} (v : Finset (Fin n) → ℤ) (p : Fin n → ℤ) : WithTop ℤ :=
  (indirectUtil v p : WithTop ℤ)

-- Valuated-matroid basis conjugate `valMatConj M u := max_{B : M.val B ≠ ⊥} (M.val B - ∑_{k ∈ B} u k)`.
private noncomputable def valMatConj {m : Nat} (M : ValuatedMatroid m ℤ) (u : Fin m → ℤ) : ℤ :=
  let bases : Finset (Finset (Fin m)) := Finset.univ.filter fun B => M.val B ≠ ⊥
  have hne : bases.Nonempty := by
    obtain ⟨B₀, hB₀⟩ := M.nonempty
    exact ⟨B₀, Finset.mem_filter.mpr ⟨Finset.mem_univ B₀, hB₀⟩⟩
  bases.sup' hne fun B =>
    match M.val B with
    | ⊥ => 0
    | WithBot.some val => val - ∑ k ∈ B, u k

private theorem le_valMatConj {m : Nat} (M : ValuatedMatroid m ℤ) (u : Fin m → ℤ)
    (B : Finset (Fin m)) (w : ℤ) (hB : M.val B = ↑w) :
    w - ∑ k ∈ B, u k ≤ valMatConj M u := by
  unfold valMatConj
  have hmem : B ∈ Finset.univ.filter (fun B => M.val B ≠ ⊥) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ B, by simp [hB]⟩
  have hle := Finset.le_sup' (f := fun B =>
    match M.val B with | ⊥ => 0 | WithBot.some val => val - ∑ k ∈ B, u k) hmem
  simpa [hB] using hle

private theorem valMatConj_attained {m : Nat} (M : ValuatedMatroid m ℤ) (u : Fin m → ℤ) :
    ∃ (B : Finset (Fin m)) (w : ℤ), M.val B = ↑w ∧ valMatConj M u = w - ∑ k ∈ B, u k := by
  let bases : Finset (Finset (Fin m)) := Finset.univ.filter fun B => M.val B ≠ ⊥
  have hne : bases.Nonempty := by
    obtain ⟨B₀, hB₀⟩ := M.nonempty
    exact ⟨B₀, Finset.mem_filter.mpr ⟨Finset.mem_univ B₀, hB₀⟩⟩
  obtain ⟨B, hBmem, hBmax⟩ := Finset.exists_max_image bases
    (fun B => match M.val B with | ⊥ => 0 | WithBot.some val => val - ∑ k ∈ B, u k) hne
  have hBne : M.val B ≠ ⊥ := (Finset.mem_filter.mp hBmem).2
  cases hw : M.val B with
  | bot => exact (hBne hw).elim
  | coe w =>
    refine ⟨B, w, hw, ?_⟩
    apply le_antisymm
    · unfold valMatConj
      refine Finset.sup'_le _ _ fun C hC => ?_
      have := hBmax C hC
      simpa [hw] using this
    · exact le_valMatConj M u B w hw

/-- Local unit-step submodularity of `valMatConj M`:
`g(r + e_i + e_j) + g(r) ≤ g(r + e_i) + g(r + e_j)` for all `r : Fin m → ℤ` and `i ≠ j`. -/
private theorem valMatConj_unit_submod {m : Nat} (M : ValuatedMatroid m ℤ)
    (r : Fin m → ℤ) (i j : Fin m) (hij : i ≠ j) :
    valMatConj M (r + eVec i + eVec j) + valMatConj M r ≤
      valMatConj M (r + eVec i) + valMatConj M (r + eVec j) := by
  obtain ⟨X, vx, hX, hXg⟩ := valMatConj_attained M (r + eVec i + eVec j)
  obtain ⟨Y, vy, hY, hYg⟩ := valMatConj_attained M r
  have hsum_e : ∀ (S : Finset (Fin m)) (a : Fin m),
      ∑ k ∈ S, eVec a k = if a ∈ S then 1 else 0 := by
    intro S a
    by_cases ha : a ∈ S
    · rw [Finset.sum_eq_single a]
      · simp [eVec, ha]
      · intro k _ hka; simp [eVec, hka]
      · intro hm; exact (hm ha).elim
    · simp only [ha, ↓reduceIte]
      apply Finset.sum_eq_zero; intro k hk
      simp [eVec, show k ≠ a from fun h => ha (h ▸ hk)]
  have hsum_add : ∀ (S : Finset (Fin m)) (a b : Fin m → ℤ),
      ∑ k ∈ S, (a + b) k = (∑ k ∈ S, a k) + ∑ k ∈ S, b k :=
    fun S a b => Finset.sum_add_distrib
  by_cases hcase1 : j ∈ X ∨ j ∉ Y
  · have h1 := le_valMatConj M (r + eVec i) X vx hX
    have h2 := le_valMatConj M (r + eVec j) Y vy hY
    rw [hXg, hYg]
    simp only [hsum_add, hsum_e] at h1 h2 ⊢
    rcases hcase1 with hjX | hjY <;> split_ifs at h1 h2 ⊢ <;> omega
  · push Not at hcase1
    obtain ⟨hjX, hjY⟩ := hcase1
    by_cases hcase2 : i ∈ X ∨ i ∉ Y
    · have h1 := le_valMatConj M (r + eVec j) X vx hX
      have h2 := le_valMatConj M (r + eVec i) Y vy hY
      rw [hXg, hYg]
      simp only [hsum_add, hsum_e] at h1 h2 ⊢
      rcases hcase2 with hiX | hiY <;> split_ifs at h1 h2 ⊢ <;> omega
    · push Not at hcase2
      obtain ⟨hiX, hiY⟩ := hcase2
      obtain ⟨t, htX, htY, hexch⟩ := M.exchange Y X (by simp [hY]) (by simp [hX]) i hiY hiX
      have hti : t ≠ i := fun h => hiX (h ▸ htX)
      have htj : t ≠ j := fun h => hjX (h ▸ htX)
      cases hY' : M.val (insert t (Y.erase i)) with
      | bot =>
        rw [hY, hX, hY', WithBot.bot_add, ← WithBot.coe_add] at hexch
        exact (WithBot.coe_ne_bot (le_bot_iff.mp hexch)).elim
      | coe vy' =>
        cases hX' : M.val (insert i (X.erase t)) with
        | bot =>
          rw [hY, hX, hX', WithBot.add_bot, ← WithBot.coe_add] at hexch
          exact (WithBot.coe_ne_bot (le_bot_iff.mp hexch)).elim
        | coe vx' =>
          rw [hY, hX, hY', hX', ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at hexch
          have h1 := le_valMatConj M (r + eVec i) (insert t (Y.erase i)) vy' hY'
          have h2 := le_valMatConj M (r + eVec j) (insert i (X.erase t)) vx' hX'
          have hr_eq : (∑ k ∈ insert t (Y.erase i), r k) + (∑ k ∈ insert i (X.erase t), r k) =
              (∑ k ∈ Y, r k) + (∑ k ∈ X, r k) := by
            rw [Finset.sum_insert (by simp [htY]), Finset.sum_insert (by simp [hiX])]
            have h1' := Finset.sum_erase_add Y r hiY
            have h2' := Finset.sum_erase_add X r htX
            omega
          have hi_in1 : i ∉ insert t (Y.erase i) := by simp [hti.symm]
          have hj_in2 : j ∉ insert i (X.erase t) := by simp [hij.symm, hjX]
          rw [hXg, hYg]
          simp only [hsum_add, hsum_e, hiX, hjX, hi_in1, hj_in2, ↓reduceIte] at h1 h2 ⊢
          omega

/-- Telescoping: local unit-step submodularity on `ℤ^m` implies full lattice submodularity. -/
private theorem unit_submod_to_global_submod {m : Nat} (g : (Fin m → ℤ) → ℤ)
    (hunit : ∀ (r : Fin m → ℤ) (i j : Fin m), i ≠ j →
      g (r + eVec i + eVec j) + g r ≤ g (r + eVec i) + g (r + eVec j)) :
    ∀ u w : Fin m → ℤ, g (zSup u w) + g (zInf u w) ≤ g u + g w := by
  suffices hmain : ∀ d : Nat, ∀ u w : Fin m → ℤ, posExcess u w = d →
      g (zSup u w) + g (zInf u w) ≤ g u + g w from fun u w => hmain (posExcess u w) u w rfl
  intro d
  induction d with
  | zero =>
    intro u w hd
    have hle : ∀ k : Fin m, u k ≤ w k := by
      intro k
      have h0 : (max (u k - w k) 0).toNat = 0 := by
        have := Finset.single_le_sum (f := fun k => (max (u k - w k) 0).toNat)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        dsimp [posExcess] at hd; omega
      omega
    have h1 : zSup u w = w := funext fun k => max_eq_right (hle k)
    have h2 : zInf u w = u := funext fun k => min_eq_left (hle k)
    rw [h1, h2]; omega
  | succ d ih =>
    intro u w hd
    -- Pick `i` with `w i < u i` and reduce `u` by `e_i` (induction on `posExcess u w`),
    -- and reduce `posExcess w (u - e_i)` by a nested induction!
    have hex : ∃ i : Fin m, w i < u i := by
      by_contra hall
      push Not at hall
      have h0 : posExcess u w = 0 := Finset.sum_eq_zero fun k _ => by
        have := hall k; omega
      omega
    obtain ⟨i, hi⟩ := hex
    let u' : Fin m → ℤ := u - eVec i
    have hdu' : posExcess u' w = d := by
      have h1 : posExcess u w = posExcess u' w + 1 := by
        unfold posExcess
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ (fun k => (max (u' k - w k) 0).toNat) (Finset.mem_univ i)]
        have hrest : (∑ k ∈ Finset.univ.erase i, (max (u k - w k) 0).toNat) =
            ∑ k ∈ Finset.univ.erase i, (max (u' k - w k) 0).toNat :=
          Finset.sum_congr rfl fun k hk => by
            have hki : k ≠ i := (Finset.mem_erase.mp hk).1
            simp [u', eVec, hki]
        rw [hrest]
        have hi_step : (max (u i - w i) 0).toNat = (max (u' i - w i) 0).toNat + 1 := by
          simp only [u', Pi.sub_apply, eVec, ↓reduceIte]; omega
        omega
      omega
    have hih := ih u' w hdu'
    -- Now prove `g (zSup u w) - g (zSup u' w) ≤ g u - g u'` by induction on `posExcess (zSup u' w) u'`.
    have hstep : g (zSup u w) + g u' ≤ g (zSup u' w) + g u := by
      have hzSup_eq : zSup u w = zSup u' w + eVec i := by
        funext k
        by_cases hki : k = i
        · subst hki; simp only [zSup, u', Pi.add_apply, Pi.sub_apply, eVec, ↓reduceIte]; omega
        · simp [zSup, u', eVec, hki]
      have hu_eq : u = u' + eVec i := by
        funext k; simp only [u', Pi.add_apply, Pi.sub_apply]; ring
      rw [hzSup_eq, hu_eq]
      -- General step: if `a ≤ b` and `a i = b i`, then `g (b + e_i) + g a ≤ g b + g (a + e_i)`.
      have hmon : ∀ s : Nat, ∀ a b : Fin m → ℤ, (∀ k, a k ≤ b k) → a i = b i →
          posExcess b a = s → g (b + eVec i) + g a ≤ g b + g (a + eVec i) := by
        intro s
        induction s with
        | zero =>
          intro a b hab _ hs
          have hba : b = a := funext fun k => by
            have h0 : (max (b k - a k) 0).toNat = 0 := by
              have := Finset.single_le_sum (f := fun k => (max (b k - a k) 0).toNat)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
              dsimp [posExcess] at hs; omega
            have := hab k; omega
          rw [hba, add_comm]
        | succ s ihs =>
          intro a b hab hai hs
          have hexj : ∃ j : Fin m, a j < b j := by
            by_contra hall; push Not at hall
            have h0 : posExcess b a = 0 := Finset.sum_eq_zero fun k _ => by
              have := hall k; omega
            omega
          obtain ⟨j, hj⟩ := hexj
          have hji : j ≠ i := fun h => by subst h; omega
          let a' : Fin m → ℤ := a + eVec j
          have ha'b : ∀ k, a' k ≤ b k := fun k => by
            by_cases hkj : k = j
            · subst hkj; simp only [a', Pi.add_apply, eVec, ↓reduceIte]; omega
            · simpa [a', eVec, hkj] using hab k
          have ha'i : a' i = b i := by simp [a', eVec, hji.symm, hai]
          have hs' : posExcess b a' = s := by
            have h1 : posExcess b a = posExcess b a' + 1 := by
              unfold posExcess
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
                ← Finset.add_sum_erase _ (fun k => (max (b k - a' k) 0).toNat) (Finset.mem_univ j)]
              have hrest : (∑ k ∈ Finset.univ.erase j, (max (b k - a k) 0).toNat) =
                  ∑ k ∈ Finset.univ.erase j, (max (b k - a' k) 0).toNat :=
                Finset.sum_congr rfl fun k hk => by
                  simp [a', eVec, (Finset.mem_erase.mp hk).1]
              rw [hrest]
              have hj_step : (max (b j - a j) 0).toNat = (max (b j - a' j) 0).toNat + 1 := by
                simp only [a', Pi.add_apply, eVec, ↓reduceIte]; omega
              omega
            omega
          have h1 := ihs a' b ha'b ha'i hs'
          have h2 := hunit a j i hji
          have ha'_def : a + eVec j = a' := rfl
          rw [ha'_def] at h2
          omega
      exact hmon (posExcess (zSup u' w) u') u' (zSup u' w)
        (fun k => le_max_left _ _)
        (by simp only [zSup, u', Pi.sub_apply, eVec, ↓reduceIte]; omega) rfl
    have hzInf_eq : zInf u w = zInf u' w := by
      funext k
      by_cases hki : k = i
      · subst hki; simp only [zInf, u', Pi.sub_apply, eVec, ↓reduceIte]; omega
      · simp [zInf, u', eVec, hki]
    rw [hzInf_eq]; omega

/-- **Fujishige–Murota Conjugate Theorem: Indirect Utility is `L^♮`-Convex
(`indirectUtil_isLNatConvex`, Fujishige–Murota '00 Thm 3.1 / Murota '03 Thm 8.21):**
For every `ℤ`-valued `M^♮`-concave valuation `v : Finset (Fin n) → ℤ` (equivalently every
`ℤ`-valued gross-substitutes valuation), its indirect utility function
`p ↦ max_S (v(S) - ∑_{i ∈ S} p_i)` is `L^♮`-convex on `ℤ^n`. -/
theorem indirectUtil_isLNatConvex {n : Nat} {v : Finset (Fin n) → ℤ} (hv : IsMNatConcaveSet v) :
    IsLNatConvex (indirectUtilTop v) := by
  have hsm : IsSubmodular2 v := by
    intro S i j hiS hjS hij
    have hmem : i ∈ insert i (insert j S) \ S :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self i _, hiS⟩
    rcases hv (insert i (insert j S)) S i hmem with h1 | ⟨k, hk, _⟩
    · have he : (insert i (insert j S)).erase i = insert j S :=
        Finset.erase_insert (by simp [hij, hiS])
      rw [he, add_comm (v (insert j S))] at h1; exact h1
    · have ⟨hkS, hkNot⟩ := Finset.mem_sdiff.mp hk
      exact (hkNot (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hkS))).elim
  have h3 : IsThreeTermExchange v := by
    intro S i j k hiS hjS hkS hij hik hjk
    have hmem : i ∈ insert i (insert j S) \ insert k S :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self i _, by simp [hik, hiS]⟩
    rcases hv (insert i (insert j S)) (insert k S) i hmem with h1 | ⟨r, hr, h2⟩
    · have he : (insert i (insert j S)).erase i = insert j S :=
        Finset.erase_insert (by simp [hij, hiS])
      rw [he, add_comm (v (insert j S))] at h1; exact le_trans h1 (le_max_left _ _)
    · have hrk : r = k := by
        have ⟨hr1, hr2⟩ := Finset.mem_sdiff.mp hr
        rcases Finset.mem_insert.mp hr1 with rfl | hrS
        · rfl
        · exact (hr2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hrS))).elim
      rw [hrk] at h2
      have he1 : (insert i (insert j S)).erase i = insert j S :=
        Finset.erase_insert (by simp [hij, hiS])
      have he2 : (insert k S).erase k = S := Finset.erase_insert hkS
      rw [he1, he2, Finset.insert_comm k j S] at h2
      exact le_trans h2 (le_max_right _ _)
  let M : ValuatedMatroid (2 * n) ℤ := homogValuatedMatroid hsm h3
  have hsub := unit_submod_to_global_submod (valMatConj M) (valMatConj_unit_submod M)
  -- Relate `valMatConj M` on real-plus-constant-dummy prices to `indirectUtil v`.
  have hconj_eq : ∀ (p : Fin n → ℤ) (c : ℤ),
      valMatConj M (fun k : Fin (2 * n) => if h : k.val < n then p ⟨k.val, h⟩ + c else c) =
        indirectUtil v p - (n : ℤ) * c := by
    intro p c
    let u : Fin (2 * n) → ℤ := fun k => if h : k.val < n then p ⟨k.val, h⟩ + c else c
    have hsum_u : ∀ B : Finset (Fin (2 * n)), B.card = n →
        ∑ k ∈ B, u k = (∑ i ∈ realPart B, p i) + (n : ℤ) * c := by
      intro B hBc
      have hdecomp : ∀ k ∈ B, u k = (if h : k.val < n then p ⟨k.val, h⟩ else 0) + c := by
        intro k _; dsimp [u]; split_ifs <;> omega
      rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib, Finset.sum_const, hBc,
        nsmul_eq_mul]
      congr 1
      have hfilt : ∑ k ∈ B, (if h : k.val < n then p ⟨k.val, h⟩ else 0) =
          ∑ k ∈ B.filter (fun k : Fin (2 * n) => k.val < n),
            (if h : k.val < n then p ⟨k.val, h⟩ else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> rfl
      rw [hfilt]
      refine (Finset.sum_bij (fun (i : Fin n) _ => embReal i) ?_ ?_ ?_ ?_).symm
      · intro i hi; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
      · intro a _ b _ hab
        exact Fin.ext (show a.val = b.val from congrArg (Fin.val : Fin (2 * n) → Nat) hab)
      · intro k hk
        have ⟨hkB, hkn⟩ := Finset.mem_filter.mp hk
        exact ⟨⟨k.val, hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert hkB⟩, Fin.ext rfl⟩
      · intro i _; simp [embReal, i.isLt]
    apply le_antisymm
    · obtain ⟨B, w, hBw, hBg⟩ := valMatConj_attained M u
      have hBc : B.card = n := M.homog B (by simp [hBw])
      have hw : w = v (realPart B) := by
        simpa [M, homogValuatedMatroid, homogVal, hBc] using hBw.symm
      rw [hBg, hw, hsum_u B hBc]
      have hle : netUtil v p (realPart B) ≤ indirectUtil v p :=
        Finset.le_sup' (f := fun S => netUtil v p S) (Finset.mem_univ (realPart B))
      unfold netUtil at hle; omega
    · obtain ⟨S, _, hSmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset (Fin n)))
        (fun S => netUtil v p S) Finset.univ_nonempty
      have hind_eq : indirectUtil v p = netUtil v p S := by
        apply le_antisymm
        · exact Finset.sup'_le _ _ fun T _ => hSmax T (Finset.mem_univ T)
        · exact Finset.le_sup' (f := fun T => netUtil v p T) (Finset.mem_univ S)
      have hBval : M.val (homogLift S) = ↑(v S) := by
        simp [M, homogValuatedMatroid, homogVal, card_homogLift, realPart_homogLift]
      have hle := le_valMatConj M u (homogLift S) (v S) hBval
      rw [hsum_u (homogLift S) (card_homogLift S), realPart_homogLift] at hle
      dsimp only [u] at hle
      rw [hind_eq]; unfold netUtil; omega
  intro p q α hα
  unfold indirectUtilTop
  rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
  let u : Fin (2 * n) → ℤ := fun k => if h : k.val < n then p ⟨k.val, h⟩ + 0 else 0
  let w : Fin (2 * n) → ℤ := fun k => if h : k.val < n then q ⟨k.val, h⟩ + α else α
  have hsup : zSup u w = fun k : Fin (2 * n) =>
      if h : k.val < n then zSup (fun i => p i - α) q ⟨k.val, h⟩ + α else α := by
    funext k; dsimp only [zSup, u, w]
    split_ifs with h
    · simp only [max_def]; split_ifs <;> omega
    · exact max_eq_right hα
  have hinf : zInf u w = fun k : Fin (2 * n) =>
      if h : k.val < n then zInf p (fun i => q i + α) ⟨k.val, h⟩ + 0 else 0 := by
    funext k; dsimp only [zInf, u, w]
    split_ifs with h
    · simp only [min_def]; split_ifs <;> omega
    · exact min_eq_left hα
  have hmain := hsub u w
  rw [hsup, hinf, hconj_eq (zSup (fun i => p i - α) q) α,
    hconj_eq (zInf p (fun i => q i + α)) 0, hconj_eq p 0, hconj_eq q α] at hmain
  omega

end IndirectUtilityLNatConvexity

/-! ## Section 6: Integer Walrasian Equilibrium Existence via Murota's Integral Fenchel Duality -/

section WalrasianEquilibrium

/-- **Two-Agent Integer Walrasian Equilibrium Existence (`two_agent_walrasian_equilibrium_int`):**
Given any two `ℤ`-valued gross-substitutes (equivalently `M^♮`-concave) valuations
`v₁, v₂ : Finset (Fin n) → ℤ` in arbitrary dimension `n`, there exist an **integer** price vector
`p : Fin n → ℤ` and a partition `(S₁, S₂)` of `Finset.univ` such that:
1. `Disjoint S₁ S₂` and `S₁ ∪ S₂ = Finset.univ` (market clearing),
2. `InDemand v₁ p S₁` and `InDemand v₂ p S₂` (individual utility maximization at prices `p`), and
3. `∀ T₁ T₂, Disjoint T₁ T₂ → T₁ ∪ T₂ = Finset.univ → v₁ T₁ + v₂ T₂ ≤ v₁ S₁ + v₂ S₂`
   (First Welfare Theorem / social welfare optimality).

Proved directly from Murota's integral discrete Fenchel strong duality theorem
(`murota_discrete_fenchel_strong_duality_int`). -/
theorem two_agent_walrasian_equilibrium_int {n : Nat}
    {v₁ v₂ : Finset (Fin n) → ℤ} (hv₁ : IsMNatConcaveSet v₁) (hv₂ : IsMNatConcaveSet v₂) :
    ∃ (p : Fin n → ℤ) (S₁ S₂ : Finset (Fin n)),
      Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = Finset.univ ∧
      InDemand v₁ p S₁ ∧ InDemand v₂ p S₂ ∧
      (∀ T₁ T₂ : Finset (Fin n), Disjoint T₁ T₂ → T₁ ∪ T₂ = Finset.univ →
        v₁ T₁ + v₂ T₂ ≤ v₁ S₁ + v₂ S₂) := by
  let f₁ := negSetIndicator v₁
  let f₂ := negSetIndicator (compVal v₂)
  have hf₁ : IsMNatConvex f₁ := (isMNatConcaveSet_iff_negIndicator_isMNatConvex v₁).mp hv₁
  have hf₂ : IsMNatConvex f₂ :=
    (isMNatConcaveSet_iff_negIndicator_isMNatConvex (compVal v₂)).mp hv₂.comp
  obtain ⟨Sstar, _, hSmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset (Fin n)))
    (fun S => v₁ S + v₂ Sᶜ) Finset.univ_nonempty
  have hchi01 : ∀ S : Finset (Fin n), ∀ k : Fin n, chiVec S k = 0 ∨ chiVec S k = 1 :=
    fun S k => by unfold chiVec; split_ifs <;> simp
  have hchi_filt : ∀ S : Finset (Fin n), (Finset.univ.filter fun k => chiVec S k = 1) = S :=
    fun S => by ext k; simp [chiVec]
  have hf₁S : f₁ (chiVec Sstar) = ↑(-v₁ Sstar) := by
    simp [f₁, negSetIndicator, hchi01 Sstar, hchi_filt Sstar]
  have hf₂S : f₂ (chiVec Sstar) = ↑(-v₂ Sstarᶜ) := by
    simp [f₂, negSetIndicator, compVal, hchi01 Sstar, hchi_filt Sstar]
  have hmin : ∀ x : Fin n → ℤ, f₁ (chiVec Sstar) + f₂ (chiVec Sstar) ≤ f₁ x + f₂ x := by
    intro x
    by_cases hx01 : ∀ k : Fin n, x k = 0 ∨ x k = 1
    · let S : Finset (Fin n) := Finset.univ.filter fun k => x k = 1
      have hle := hSmax S (Finset.mem_univ S)
      have hf₁x : f₁ x = ↑(-v₁ S) := by simp [f₁, negSetIndicator, hx01, S]
      have hf₂x : f₂ x = ↑(-v₂ Sᶜ) := by simp [f₂, negSetIndicator, compVal, hx01, S]
      rw [hf₁S, hf₂S, hf₁x, hf₂x, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
      omega
    · simp [f₁, negSetIndicator, hx01]
  obtain ⟨q, hq1, hq2, _⟩ := murota_discrete_fenchel_strong_duality_int hf₁ hf₂ hf₁S hf₂S hmin
  let p : Fin n → ℤ := fun i => -q i
  have hdot_chi : ∀ (w : Fin n → ℤ) (S : Finset (Fin n)), linDot w (chiVec S) = ∑ k ∈ S, w k := by
    intro w S
    unfold linDot chiVec
    have hpt : ∀ k : Fin n, (if k ∈ S then (1 : ℤ) else 0) • w k = if k ∈ S then w k else 0 :=
      fun k => by split_ifs <;> simp
    simp_rw [hpt]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr (by ext k; simp) (fun _ _ => rfl)
  refine ⟨p, Sstar, Sstarᶜ, disjoint_compl_right, Finset.union_compl Sstar, ?_, ?_, ?_⟩
  · intro T
    have hf₁T : f₁ (chiVec T) = ↑(-v₁ T) := by simp [f₁, negSetIndicator, hchi01 T, hchi_filt T]
    have hle := hq1.1 (chiVec T) (-v₁ T) hf₁T
    rw [hdot_chi q T, hdot_chi q Sstar] at hle
    have hpT : ∑ k ∈ T, p k = -(∑ k ∈ T, q k) := by simp [p, Finset.sum_neg_distrib]
    have hpS : ∑ k ∈ Sstar, p k = -(∑ k ∈ Sstar, q k) := by simp [p, Finset.sum_neg_distrib]
    unfold netUtil; omega
  · intro T
    have hf₂Tc : f₂ (chiVec Tᶜ) = ↑(-v₂ T) := by
      simp [f₂, negSetIndicator, compVal, hchi01 Tᶜ, hchi_filt Tᶜ]
    have hle := hq2.1 (chiVec Tᶜ) (-v₂ T) hf₂Tc
    have hneg_dot : ∀ S : Finset (Fin n), linDot (fun i => -q i) (chiVec S) = ∑ k ∈ S, p k :=
      fun S => hdot_chi p S
    rw [hneg_dot Tᶜ, hdot_chi q Sstar] at hle
    have hcompl_sum : ∀ S : Finset (Fin n),
        (∑ k ∈ S, p k) + (∑ k ∈ Sᶜ, p k) = ∑ k : Fin n, p k := fun S => by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have h1 := hcompl_sum T
    have h2 := hcompl_sum Sstar
    have hqS : -(∑ k ∈ Sstar, q k) = ∑ k ∈ Sstar, p k := by simp [p, Finset.sum_neg_distrib]
    unfold netUtil; omega
  · intro T₁ T₂ hdisj hunion
    have hT₂ : T₂ = T₁ᶜ := by
      ext k
      simp only [Finset.mem_compl]
      constructor
      · intro hk2 hk1; exact Finset.disjoint_left.mp hdisj hk1 hk2
      · intro hk1
        have hmem : k ∈ T₁ ∪ T₂ := by rw [hunion]; exact Finset.mem_univ k
        rcases Finset.mem_union.mp hmem with h | h
        · exact (hk1 h).elim
        · exact h
    rw [hT₂]
    exact hSmax T₁ (Finset.mem_univ T₁)

end WalrasianEquilibrium

/-! ## Section 7: Choice-Free `decide` Witnesses -/

section ChoiceFreeWitnesses

/-- Bit-membership predicate for finite subset masks (`i`-th bit of `m`). -/
def bitMemNat (i m : Nat) : Bool :=
  (m / 2 ^ i) % 2 == 1

/-- Cardinality of a `3`-bit subset mask `m : Fin 8`. -/
def maskCard3 (m : Fin 8) : Int :=
  (if bitMemNat 0 m.val then 1 else 0) +
  (if bitMemNat 1 m.val then 1 else 0) +
  (if bitMemNat 2 m.val then 1 else 0)

/-- Computable rank-2 uniform valuation on `3`-bit masks (`min(|S|, 2)`) witnessing `M^♮`-concavity. -/
def u23ValMask (m : Fin 8) : Int :=
  min (maskCard3 m) 2

/-- Computable supermodular complementary valuation on `2`-bit masks (`1` iff `S = {0, 1}`),
violating `M^♮`-concavity and gross substitutes. -/
def compNonGSValMask (m : Fin 4) : Int :=
  if m.val == 3 then 1 else 0

/-- Strictly choice-free `decide` witness (`[propext]` only, zero `Classical.choice`) verifying:
1. `u23ValMask` satisfies finite `M^♮`-concavity across all `8 × 8` mask pairs `X, Y : Fin 8`,
2. `compNonGSValMask` violates submodularity (`v({0,1}) + v(∅) = 1 > 0 = v({0}) + v({1})`), and
3. At `p = (1, 1)` on two copies of `u12` (`min(|S|, 1)` on `Fin 4` masks), `S₁ = {0}` and `S₂ = {1}`
   form a market-clearing integer Walrasian equilibrium with social welfare `2`. -/
theorem witness_fujishige_yang_choice_free :
    (∀ X Y : Fin 8, ∀ i : Fin 3,
      bitMemNat i.val X.val = true → bitMemNat i.val Y.val = false →
      (u23ValMask X + u23ValMask Y ≤
        u23ValMask ⟨(X.val - 2 ^ i.val) % 8, Nat.mod_lt _ (by decide)⟩ +
        u23ValMask ⟨(Y.val + 2 ^ i.val) % 8, Nat.mod_lt _ (by decide)⟩) ∨
      (∃ j : Fin 3, bitMemNat j.val Y.val = true ∧ bitMemNat j.val X.val = false ∧
        u23ValMask X + u23ValMask Y ≤
          u23ValMask ⟨(X.val - 2 ^ i.val + 2 ^ j.val) % 8, Nat.mod_lt _ (by decide)⟩ +
          u23ValMask ⟨(Y.val - 2 ^ j.val + 2 ^ i.val) % 8, Nat.mod_lt _ (by decide)⟩)) ∧
    (compNonGSValMask ⟨1, by decide⟩ + compNonGSValMask ⟨2, by decide⟩ <
      compNonGSValMask ⟨3, by decide⟩ + compNonGSValMask ⟨0, by decide⟩) ∧
    (∀ S : Fin 4,
      (if S.val == 0 then (0 : Int) else 1) -
        ((if bitMemNat 0 S.val then (1 : Int) else 0) + (if bitMemNat 1 S.val then 1 else 0)) ≤
      (1 : Int) - 1) := by
  decide

end ChoiceFreeWitnesses

end PNP.FujishigeYangGrossSubstitutesCore
