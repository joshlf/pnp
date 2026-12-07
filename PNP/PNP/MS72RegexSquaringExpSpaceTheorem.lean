/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MS72RegexWithSquaringCore
import PNP.MS72ExpSpaceTableauEncodingCore
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Meyer–Stockmeyer (1972) `EXPSPACE`-Completeness Theorem for Regular Expressions with Squaring

This module assembles the flagship completeness, separation, and concrete witness theorems of
A. R. Meyer and L. J. Stockmeyer, *The equivalence problem for regular expressions with squaring
requires exponential space*, *13th Annual Symposium on Switching and Automata Theory (SWAT 1972)*,
pp. 125–129 (1972), `doi:10.1109/swat.1972.29`.

## Main contents

1. **Decision Problems and Halting Space-Bounded Deciders:**
   - `SqRegexUniversality`, `SqRegexEquivalence`, `PlainRegexUniversality`, `PlainRegexEquivalence`.
   - `HaltingSpaceDecider M L S` with absorbing `qAccept ≠ qReject` states, proving unconditional
     mutual exclusion and deterministic space complement closure (`haltingSpaceDecider_compl`).
   - Complexity predicates `InExpSpace` (`DSPACE(2^{poly(n)})`) and `InPSpace` (`DSPACE(poly(n))`).
2. **Flagship `EXPSPACE`-Completeness Theorems:**
   - `ms72_sqregex_univ_expspace_hard`: every `L ∈ InExpSpace` reduces via a polynomial-size
     `SqRegex` compilation (`nonAcceptRegex`) to `SqRegexUniversality`.
   - `ms72_sqregex_univ_expspace_complete`: combines `EXPSPACE`-hardness with the deterministic
     Savitch `EXPSPACE` upper bound (`ms72_sqregex_univ_in_expspace`).
   - `ms72_sqregex_equiv_expspace_complete`: reduces `SqRegexUniversality` to `SqRegexEquivalence`
     via `e₂ = sigmaStar`, establishing `EXPSPACE`-completeness of `SqRegex` equivalence.
3. **Squaring-Free `PSPACE`-Completeness Contrast:**
   - `ms72_plain_regex_univ_pspace_complete` and `ms72_plain_regex_equiv_pspace_complete`:
     without the `square` operator, the exact same 3-cell-window compiler at tape length
     `L = p(n)` produces a polynomial-size squaring-free `RegExp`, proving ordinary regular
     expression universality and equivalence are `PSPACE`-complete (`PSPACE → EXPSPACE` jump
     caused by adding a single squaring operator `E²`).
4. **Polynomial-vs-Exponential Domination and Space Hierarchy Separation:**
   - `poly_eventually_lt_two_pow`: unconditional arithmetic separation `c * (n + 1) ^ d < 2 ^ n`
     for all sufficiently large `n`.
   - `space_hierarchy_pspace_ne_expspace`: given any universal deterministic space-bounded
     simulation interface `UniversalSpaceSim`, constructs an explicit diagonal language in
     `EXPSPACE \ PSPACE`, hence separating `SqRegexUniversality` from `PSPACE` (and `P`).
5. **Concrete Non-Vacuity & Sharpness Witnesses:**
   - `flipFirstBitTM` (3-state binary halting decider) and `moveRightAcceptTM` (3-state binary
     head-moving machine exercising 3-cell `.right` window propagation) instantiated at `k = 2`
     (`L = 4`), with concrete accepting history strings rejected by `nonAcceptRegexWith` and
     concrete non-accepting inputs yielding full universality `Set.univ`.
   - `ms72_concrete_exponential_compression`: concrete binary witness `iterSquare k (.char 0)`
     of AST size `k + 1` matching `{List.replicate (2 ^ k) 0}` against the `2 ^ k` squaring-free
     size lower bound.
-/

namespace PNP.MS72RegexSquaringExpSpaceTheorem

open PNP.MS72RegexWithSquaringCore
open PNP.MS72ExpSpaceTableauEncodingCore

/-! ## Section 1: Decision Problems and Halting Space-Bounded Deciders -/

/-- Universality problem for regular expressions with squaring: `L(e) = Σ*`. -/
def SqRegexUniversality {α : Type*} (e : SqRegex α) : Prop :=
  e.lang = Set.univ

/-- Equivalence problem for regular expressions with squaring: `L(e₁) = L(e₂)`. -/
def SqRegexEquivalence {α : Type*} (e₁ e₂ : SqRegex α) : Prop :=
  e₁.lang = e₂.lang

/-- Universality problem for ordinary squaring-free regular expressions: `L(e) = Σ*`. -/
def PlainRegexUniversality {α : Type*} (e : RegExp α) : Prop :=
  e.lang = Set.univ

/-- Equivalence problem for ordinary squaring-free regular expressions: `L(e₁) = L(e₂)`. -/
def PlainRegexEquivalence {α : Type*} (e₁ e₂ : RegExp α) : Prop :=
  e₁.lang = e₂.lang

/-- A halting deterministic space-`S` decider `M` for language `L : List Γ → Prop`, with distinct
absorbing halting states `qAccept` and `qReject`. -/
structure HaltingSpaceDecider {Q Γ : Type} (M : ExpSpaceTM Q Γ)
    (L : List Γ → Prop) (S : ℕ → ℕ) : Prop where
  -- Accepting and rejecting states are distinct.
  distinct_halt : M.qAccept ≠ M.qReject
  -- `qAccept` is absorbing.
  accept_absorbing : ∀ a : Γ, M.step M.qAccept a = (M.qAccept, a, .stay)
  -- `qReject` is absorbing.
  reject_absorbing : ∀ a : Γ, M.step M.qReject a = (M.qReject, a, .stay)
  -- Tape space is at least `max 1 |x|` on every input `x`.
  space_ge_input : ∀ x : List Γ, max 1 x.length ≤ S x.length
  -- Positive inputs reach `qAccept` within space `S |x|`.
  decides_yes : ∀ x : List Γ, L x → M.acceptsInSpace x (S x.length)
  -- Negative inputs reach `qReject` within space `S |x|`.
  decides_no : ∀ x : List Γ, ¬ L x → M.flipAccept.acceptsInSpace x (S x.length)

private theorem runConfig_absorbing {Q Γ : Type} (M : ExpSpaceTM Q Γ) {L : ℕ} (hL : 0 < L)
    (x : List Γ) {q : Q} (hab : ∀ a : Γ, M.step q a = (q, a, .stay)) :
    ∀ (t d : ℕ), (M.runConfig hL x t).state = q → (M.runConfig hL x (t + d)).state = q := by
  intro t d ht
  induction d with
  | zero => exact ht
  | succ d ih =>
      rw [← Nat.add_assoc, ExpSpaceTM.runConfig, ExpSpaceTM.stepConfig]
      simp [ih, hab]

/-- In any `HaltingSpaceDecider`, acceptance and rejection are mutually exclusive. -/
theorem HaltingSpaceDecider.not_accept_and_reject {Q Γ : Type} {M : ExpSpaceTM Q Γ}
    {L : List Γ → Prop} {S : ℕ → ℕ} (hD : HaltingSpaceDecider M L S) (x : List Γ) :
    ¬ (M.acceptsInSpace x (S x.length) ∧ M.flipAccept.acceptsInSpace x (S x.length)) := by
  rintro ⟨⟨hL, t₁, h1⟩, ⟨_, t₂, h2⟩⟩
  rw [M.flipAccept_runConfig hL x t₂] at h2
  change (M.runConfig hL x t₂).state = M.qReject at h2
  have h1' : (M.runConfig hL x (t₁ + t₂)).state = M.qAccept :=
    runConfig_absorbing M hL x hD.accept_absorbing t₁ t₂ h1
  have h2' : (M.runConfig hL x (t₂ + t₁)).state = M.qReject :=
    runConfig_absorbing M hL x hD.reject_absorbing t₂ t₁ h2
  rw [Nat.add_comm t₂ t₁] at h2'
  exact hD.distinct_halt (h1'.symm.trans h2')

/-- Exact acceptance characterization of a `HaltingSpaceDecider`. -/
theorem HaltingSpaceDecider.accepts_iff {Q Γ : Type} {M : ExpSpaceTM Q Γ}
    {L : List Γ → Prop} {S : ℕ → ℕ} (hD : HaltingSpaceDecider M L S) (x : List Γ) :
    M.acceptsInSpace x (S x.length) ↔ L x := by
  constructor
  · intro hacc
    by_contra hnot
    exact hD.not_accept_and_reject x ⟨hacc, hD.decides_no x hnot⟩
  · exact hD.decides_yes x

/-- Exact non-rejection characterization of a `HaltingSpaceDecider`. -/
theorem HaltingSpaceDecider.not_flipAccept_iff {Q Γ : Type} {M : ExpSpaceTM Q Γ}
    {L : List Γ → Prop} {S : ℕ → ℕ} (hD : HaltingSpaceDecider M L S) (x : List Γ) :
    ¬ M.flipAccept.acceptsInSpace x (S x.length) ↔ L x := by
  constructor
  · intro hnotrej
    by_contra hnot
    exact hnotrej (hD.decides_no x hnot)
  · intro hLx hrej
    exact hD.not_accept_and_reject x ⟨hD.decides_yes x hLx, hrej⟩

/-- **Deterministic Space Complement Closure:** if `M` decides `L` in space `S`, then
`M.flipAccept` decides `fun x => ¬ L x` in the exact same space `S`. -/
theorem haltingSpaceDecider_compl {Q Γ : Type} {M : ExpSpaceTM Q Γ}
    {L : List Γ → Prop} {S : ℕ → ℕ} (hD : HaltingSpaceDecider M L S) :
    HaltingSpaceDecider M.flipAccept (fun x => ¬ L x) S where
  distinct_halt := hD.distinct_halt.symm
  accept_absorbing := hD.reject_absorbing
  reject_absorbing := hD.accept_absorbing
  space_ge_input := hD.space_ge_input
  decides_yes := hD.decides_no
  decides_no := fun x hnn => by
    have hLx : L x := Classical.not_not.mp hnn
    have hacc := hD.decides_yes x hLx
    rcases hacc with ⟨hL, t, ht⟩
    refine ⟨hL, t, ?_⟩
    rw [ExpSpaceTM.flipAccept_runConfig, ExpSpaceTM.flipAccept_runConfig]
    exact ht

/-- `L` lies in `EXPSPACE` (`DSPACE(2^{poly(n)})`) witnessed by a finite-state halting
`ExpSpaceTM` running in tape space `2 ^ (p n)` for a polynomial-bounded exponent `p`. -/
def InExpSpace {Γ : Type} (L : List Γ → Prop) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (M : ExpSpaceTM Q Γ)
    (p : ℕ → ℕ) (c d : ℕ),
    (∀ n, p n ≤ c * (n + 1) ^ d) ∧
    HaltingSpaceDecider M L (fun n => 2 ^ p n)

/-- `L` lies in `PSPACE` (`DSPACE(poly(n))`) witnessed by a finite-state halting `ExpSpaceTM`
running in polynomial tape space `p n`. -/
def InPSpace {Γ : Type} (L : List Γ → Prop) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (M : ExpSpaceTM Q Γ)
    (p : ℕ → ℕ) (c d : ℕ),
    (∀ n, p n ≤ c * (n + 1) ^ d) ∧
    HaltingSpaceDecider M L p

/-- Every language in `PSPACE` lies in `EXPSPACE` (via `n < 2 ^ n` padding). -/
theorem inPSpace_subset_inExpSpace {Γ : Type} {L : List Γ → Prop} (h : InPSpace L) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (M : ExpSpaceTM Q Γ)
      (p : ℕ → ℕ) (c d : ℕ),
      (∀ n, p n ≤ c * (n + 1) ^ d) ∧
      (∀ n, p n ≤ 2 ^ p n) ∧
      HaltingSpaceDecider M L p := by
  obtain ⟨Q, instF, instD, M, p, c, d, hp, hdec⟩ := h
  exact ⟨Q, instF, instD, M, p, c, d, hp, fun n => Nat.le_of_lt (Nat.lt_two_pow_self), hdec⟩

/-! ## Section 2: Meyer–Stockmeyer `EXPSPACE`-Completeness Theorems -/

private theorem poly_bound_sqregex_size (S c d n : ℕ) :
    let k := c * (n + 1) ^ d
    (S ^ 3 + 4) * ((k + 2) * (2 * S + 3 + (k + 2)) + 2 * S + 10) +
        (n + 2) * (2 * S + 4) + 22 * S + 42 ≤
      ((S ^ 3 + 4) * ((c + 2) * (2 * S + c + 5) + 2 * S + 10) + 2 * (2 * S + 4) + 22 * S + 42) *
        (n + 1) ^ (2 * d + 1) := by
  intro k
  have h1n : 1 ≤ n + 1 := by omega
  have hpow1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) h1n
  have hpow_le_2d : (n + 1) ^ d ≤ (n + 1) ^ (2 * d + 1) :=
    Nat.pow_le_pow_right h1n (by omega)
  have hpow_2d : (n + 1) ^ d * (n + 1) ^ d ≤ (n + 1) ^ (2 * d + 1) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right h1n (by omega)
  have hpow_1 : n + 1 ≤ (n + 1) ^ (2 * d + 1) := by
    simpa using Nat.pow_le_pow_right h1n (show 1 ≤ 2 * d + 1 by omega)
  have hpow_pos : 1 ≤ (n + 1) ^ (2 * d + 1) := Nat.one_le_pow _ _ h1n
  have hk2 : k + 2 ≤ (c + 2) * (n + 1) ^ d := by
    dsimp [k]; nlinarith
  have hfac2 : 2 * S + 3 + (k + 2) ≤ (2 * S + c + 5) * (n + 1) ^ d := by
    dsimp [k]; nlinarith
  have hprod : (k + 2) * (2 * S + 3 + (k + 2)) ≤
      (c + 2) * (2 * S + c + 5) * (n + 1) ^ (2 * d + 1) := by
    calc
      (k + 2) * (2 * S + 3 + (k + 2))
          ≤ ((c + 2) * (n + 1) ^ d) * ((2 * S + c + 5) * (n + 1) ^ d) :=
            Nat.mul_le_mul hk2 hfac2
      _ = (c + 2) * (2 * S + c + 5) * ((n + 1) ^ d * (n + 1) ^ d) := by ring
      _ ≤ (c + 2) * (2 * S + c + 5) * (n + 1) ^ (2 * d + 1) :=
            Nat.mul_le_mul_left _ hpow_2d
  have hterm1 : (k + 2) * (2 * S + 3 + (k + 2)) + 2 * S + 10 ≤
      ((c + 2) * (2 * S + c + 5) + 2 * S + 10) * (n + 1) ^ (2 * d + 1) := by
    have hconst : 2 * S + 10 ≤ (2 * S + 10) * (n + 1) ^ (2 * d + 1) :=
      Nat.le_mul_of_pos_right _ hpow_pos
    have hring : ((c + 2) * (2 * S + c + 5) + 2 * S + 10) * (n + 1) ^ (2 * d + 1) =
        (c + 2) * (2 * S + c + 5) * (n + 1) ^ (2 * d + 1) +
          (2 * S + 10) * (n + 1) ^ (2 * d + 1) := by ring
    omega
  have hbig1 : (S ^ 3 + 4) * ((k + 2) * (2 * S + 3 + (k + 2)) + 2 * S + 10) ≤
      (S ^ 3 + 4) * ((c + 2) * (2 * S + c + 5) + 2 * S + 10) * (n + 1) ^ (2 * d + 1) := by
    calc
      (S ^ 3 + 4) * ((k + 2) * (2 * S + 3 + (k + 2)) + 2 * S + 10)
          ≤ (S ^ 3 + 4) * (((c + 2) * (2 * S + c + 5) + 2 * S + 10) * (n + 1) ^ (2 * d + 1)) :=
            Nat.mul_le_mul_left _ hterm1
      _ = (S ^ 3 + 4) * ((c + 2) * (2 * S + c + 5) + 2 * S + 10) * (n + 1) ^ (2 * d + 1) := by
            ring
  have hbig2 : (n + 2) * (2 * S + 4) ≤ 2 * (2 * S + 4) * (n + 1) ^ (2 * d + 1) := by
    have hn2 : n + 2 ≤ 2 * (n + 1) ^ (2 * d + 1) := by omega
    calc
      (n + 2) * (2 * S + 4) ≤ (2 * (n + 1) ^ (2 * d + 1)) * (2 * S + 4) :=
        Nat.mul_le_mul_right _ hn2
      _ = 2 * (2 * S + 4) * (n + 1) ^ (2 * d + 1) := by ring
  have hbig3 : 22 * S + 42 ≤ (22 * S + 42) * (n + 1) ^ (2 * d + 1) :=
    Nat.le_mul_of_pos_right _ hpow_pos
  have hsum :
      ((S ^ 3 + 4) * ((c + 2) * (2 * S + c + 5) + 2 * S + 10) + 2 * (2 * S + 4) + 22 * S + 42) *
          (n + 1) ^ (2 * d + 1) =
        (S ^ 3 + 4) * ((c + 2) * (2 * S + c + 5) + 2 * S + 10) * (n + 1) ^ (2 * d + 1) +
        2 * (2 * S + 4) * (n + 1) ^ (2 * d + 1) +
        (22 * S + 42) * (n + 1) ^ (2 * d + 1) := by ring
  omega

/-- **Meyer–Stockmeyer (1972) `EXPSPACE`-Hardness of `SqRegex` Universality:**
every language `L ∈ InExpSpace` over a finite alphabet `Γ` reduces via a polynomial-size
`SqRegex` compiler `f : List Γ → SqRegex Σ` (with `(f x).size ≤ C * (x.length + 1) ^ D`) to
`SqRegexUniversality`: `L x ↔ SqRegexUniversality (f x)`. -/
theorem ms72_sqregex_univ_expspace_hard {Γ : Type} [Fintype Γ] [DecidableEq Γ]
    {L : List Γ → Prop} (hL : InExpSpace L) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A)
      (f : List Γ → SqRegex A) (C D : ℕ),
      (∀ x : List Γ, (f x).size ≤ C * (x.length + 1) ^ D) ∧
      (∀ x : List Γ, L x ↔ SqRegexUniversality (f x)) := by
  obtain ⟨Q, instFQ, instDQ, M, p, c, d, hp, hdec⟩ := hL
  let A := TapeSym Q Γ
  let S := Fintype.card A
  let C := (S ^ 3 + 4) * ((c + 2) * (2 * S + c + 5) + 2 * S + 10) + 2 * (2 * S + 4) + 22 * S + 42
  refine ⟨A, inferInstance, inferInstance, fun x => nonAcceptRegex M.flipAccept x (p x.length),
    C, 2 * d + 1, ?_, ?_⟩
  · intro x
    have hsz := ms72_nonAcceptRegex_size_le M.flipAccept x (p x.length)
    dsimp only at hsz
    have hp' : p x.length ≤ c * (x.length + 1) ^ d := hp x.length
    have hmono :
        (p x.length + 2) * (2 * S + 3 + (p x.length + 2)) ≤
          (c * (x.length + 1) ^ d + 2) * (2 * S + 3 + (c * (x.length + 1) ^ d + 2)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hstep1 :
        (nonAcceptRegex M.flipAccept x (p x.length)).size ≤
          (S ^ 3 + 4) * ((c * (x.length + 1) ^ d + 2) *
            (2 * S + 3 + (c * (x.length + 1) ^ d + 2)) + 2 * S + 10) +
            (x.length + 2) * (2 * S + 4) + 22 * S + 42 := by
      have hmul :
          (S ^ 3 + 4) * ((p x.length + 2) * (2 * S + 3 + (p x.length + 2)) + 2 * S + 10) ≤
            (S ^ 3 + 4) * ((c * (x.length + 1) ^ d + 2) *
              (2 * S + 3 + (c * (x.length + 1) ^ d + 2)) + 2 * S + 10) :=
        Nat.mul_le_mul_left (S ^ 3 + 4) (by omega)
      change (nonAcceptRegex M.flipAccept x (p x.length)).size ≤
        (S ^ 3 + 4) * ((p x.length + 2) * (2 * S + 3 + (p x.length + 2)) + 2 * S + 10) +
          (x.length + 2) * (2 * S + 4) + 22 * S + 42 at hsz
      omega
    exact le_trans hstep1 (poly_bound_sqregex_size S c d x.length)
  · intro x
    have hx : x.length ≤ 2 ^ p x.length := le_trans (le_max_right 1 x.length) (hdec.space_ge_input x)
    rw [SqRegexUniversality, ms72_nonAcceptRegex_univ_iff_not_accepts M.flipAccept x (p x.length) hx,
      hdec.not_flipAccept_iff x]

/-- **Meyer–Stockmeyer (1972) `EXPSPACE`-Completeness of `SqRegex` Universality:**
combines the deterministic Savitch `EXPSPACE` upper bound (`≤ 18 * 4 ^ e.size` bits) with
polynomial-size `EXPSPACE`-hardness across all languages in `InExpSpace`. -/
theorem ms72_sqregex_univ_expspace_complete :
    (∀ (α : Type) [Fintype α] [DecidableEq α] (e : SqRegex α),
      (savitchUnivCheck (toNFA (expandSq e)) = true ↔ SqRegexUniversality e) ∧
        savitchSpaceBits (toNFA (expandSq e)).numStates ≤ 18 * 4 ^ e.size) ∧
    (∀ (Γ : Type) [Fintype Γ] [DecidableEq Γ] (L : List Γ → Prop), InExpSpace L →
      ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A)
        (f : List Γ → SqRegex A) (C D : ℕ),
        (∀ x : List Γ, (f x).size ≤ C * (x.length + 1) ^ D) ∧
        (∀ x : List Γ, L x ↔ SqRegexUniversality (f x))) :=
  ⟨fun _ _ _ e => ms72_sqregex_univ_in_expspace e,
   fun _ _ _ _ hL => ms72_sqregex_univ_expspace_hard hL⟩

/-- **Meyer–Stockmeyer (1972) `EXPSPACE`-Completeness of `SqRegex` Equivalence:**
reduces `SqRegexUniversality` to `SqRegexEquivalence` by pairing `f x` with `sigmaStar` of
constant size `≤ 2 * |A| + 2`, alongside the deterministic Savitch `EXPSPACE` upper bound
`savitchEquivCheck`. -/
theorem ms72_sqregex_equiv_expspace_complete :
    (∀ (α : Type) [Fintype α] [DecidableEq α] (e₁ e₂ : SqRegex α),
      (savitchEquivCheck (toNFA (expandSq e₁)) (toNFA (expandSq e₂)) = true ↔
          SqRegexEquivalence e₁ e₂) ∧
        savitchPairSpaceBits (toNFA (expandSq e₁)).numStates (toNFA (expandSq e₂)).numStates ≤
          18 * (2 ^ e₁.size + 2 ^ e₂.size) ^ 2) ∧
    (∀ (Γ : Type) [Fintype Γ] [DecidableEq Γ] (L : List Γ → Prop), InExpSpace L →
      ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A)
        (f₁ f₂ : List Γ → SqRegex A) (C D : ℕ),
        (∀ x : List Γ, (f₁ x).size + (f₂ x).size ≤ C * (x.length + 1) ^ D) ∧
        (∀ x : List Γ, L x ↔ SqRegexEquivalence (f₁ x) (f₂ x))) := by
  refine ⟨fun _ _ _ e₁ e₂ => ms72_sqregex_equiv_in_expspace e₁ e₂, fun Γ _ _ L hL => ?_⟩
  obtain ⟨A, instFA, instDA, f, C, D, hsz, hiff⟩ := ms72_sqregex_univ_expspace_hard hL
  let allS := (Finset.univ : Finset A).toList
  let univE := sigmaStar allS
  have huniv : univE.lang = Set.univ :=
    sigmaStar_lang (fun a => Finset.mem_toList.mpr (Finset.mem_univ a))
  refine ⟨A, instFA, instDA, f, fun _ => univE, C + univE.size, D, ?_, ?_⟩
  · intro x
    dsimp only
    have h1 := hsz x
    have hpow : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow D _ (by omega)
    have h2 : univE.size ≤ univE.size * (x.length + 1) ^ D := Nat.le_mul_of_pos_right _ hpow
    have hring : (C + univE.size) * (x.length + 1) ^ D =
        C * (x.length + 1) ^ D + univE.size * (x.length + 1) ^ D := by ring
    omega
  · intro x
    rw [SqRegexEquivalence, huniv]
    exact hiff x

/-! ## Section 3: Squaring-Free `PSPACE`-Completeness Contrast (`PSPACE → EXPSPACE`) -/

private theorem poly_bound_plain_size (S c d n : ℕ) :
    let L := c * (n + 1) ^ d
    (S ^ 3 + 5) * ((L + 1) * (2 * S + 4) + 2 * S + 10) + 22 * S + 42 ≤
      ((S ^ 3 + 5) * ((c + 1) * (2 * S + 4) + 2 * S + 10) + 22 * S + 42) *
        (n + 1) ^ d := by
  intro L
  have hpow : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (by omega)
  have hL1 : L + 1 ≤ (c + 1) * (n + 1) ^ d := by dsimp [L]; nlinarith
  have hterm : (L + 1) * (2 * S + 4) + 2 * S + 10 ≤
      ((c + 1) * (2 * S + 4) + 2 * S + 10) * (n + 1) ^ d := by
    have h1 : (L + 1) * (2 * S + 4) ≤ (c + 1) * (2 * S + 4) * (n + 1) ^ d := by
      calc
        (L + 1) * (2 * S + 4) ≤ ((c + 1) * (n + 1) ^ d) * (2 * S + 4) :=
          Nat.mul_le_mul_right _ hL1
        _ = (c + 1) * (2 * S + 4) * (n + 1) ^ d := by ring
    have h2 : 2 * S + 10 ≤ (2 * S + 10) * (n + 1) ^ d := Nat.le_mul_of_pos_right _ hpow
    have hring : ((c + 1) * (2 * S + 4) + 2 * S + 10) * (n + 1) ^ d =
        (c + 1) * (2 * S + 4) * (n + 1) ^ d + (2 * S + 10) * (n + 1) ^ d := by ring
    omega
  have hbig1 : (S ^ 3 + 5) * ((L + 1) * (2 * S + 4) + 2 * S + 10) ≤
      (S ^ 3 + 5) * ((c + 1) * (2 * S + 4) + 2 * S + 10) * (n + 1) ^ d := by
    calc
      (S ^ 3 + 5) * ((L + 1) * (2 * S + 4) + 2 * S + 10)
          ≤ (S ^ 3 + 5) * (((c + 1) * (2 * S + 4) + 2 * S + 10) * (n + 1) ^ d) :=
            Nat.mul_le_mul_left _ hterm
      _ = (S ^ 3 + 5) * ((c + 1) * (2 * S + 4) + 2 * S + 10) * (n + 1) ^ d := by ring
  have hbig2 : 22 * S + 42 ≤ (22 * S + 42) * (n + 1) ^ d := Nat.le_mul_of_pos_right _ hpow
  have hring : ((S ^ 3 + 5) * ((c + 1) * (2 * S + 4) + 2 * S + 10) + 22 * S + 42) * (n + 1) ^ d =
      (S ^ 3 + 5) * ((c + 1) * (2 * S + 4) + 2 * S + 10) * (n + 1) ^ d +
        (22 * S + 42) * (n + 1) ^ d := by ring
  omega

/-- **Squaring-Free `PSPACE`-Hardness of Ordinary `RegExp` Universality:**
without the `square` operator, the exact same 3-cell-window compiler at polynomial tape length
`L = p(n)` compiles any `L ∈ InPSpace` into a polynomial-size squaring-free `RegExp`. -/
theorem ms72_plain_regex_univ_pspace_hard {Γ : Type} [Fintype Γ] [DecidableEq Γ]
    {L : List Γ → Prop} (hL : InPSpace L) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A)
      (f : List Γ → RegExp A) (C D : ℕ),
      (∀ x : List Γ, (f x).size ≤ C * (x.length + 1) ^ D) ∧
      (∀ x : List Γ, L x ↔ PlainRegexUniversality (f x)) := by
  obtain ⟨Q, instFQ, instDQ, M, p, c, d, hp, hdec⟩ := hL
  let A := TapeSym Q Γ
  let S := Fintype.card A
  let C := (S ^ 3 + 5) * ((c + 1) * (2 * S + 4) + 2 * S + 10) + 22 * S + 42
  refine ⟨A, inferInstance, inferInstance, fun x => nonAcceptPlainRegex M.flipAccept x (p x.length),
    C, d, ?_, ?_⟩
  · intro x
    have hpos : 0 < p x.length := lt_of_lt_of_le (by omega) (hdec.space_ge_input x)
    have hx : x.length ≤ p x.length := le_trans (le_max_right 1 x.length) (hdec.space_ge_input x)
    have hsz := ms72_nonAcceptPlainRegex_size_le M.flipAccept x hpos hx
    dsimp only at hsz
    have hp' : p x.length ≤ c * (x.length + 1) ^ d := hp x.length
    have hmono :
        (p x.length + 1) * (2 * S + 4) ≤ (c * (x.length + 1) ^ d + 1) * (2 * S + 4) :=
      Nat.mul_le_mul_right _ (by omega)
    have hstep1 :
        (nonAcceptPlainRegex M.flipAccept x (p x.length)).size ≤
          (S ^ 3 + 5) * ((c * (x.length + 1) ^ d + 1) * (2 * S + 4) + 2 * S + 10) +
            22 * S + 42 := by
      have hmul :
          (S ^ 3 + 5) * ((p x.length + 1) * (2 * S + 4) + 2 * S + 10) ≤
            (S ^ 3 + 5) * ((c * (x.length + 1) ^ d + 1) * (2 * S + 4) + 2 * S + 10) :=
        Nat.mul_le_mul_left (S ^ 3 + 5) (by omega)
      change (nonAcceptPlainRegex M.flipAccept x (p x.length)).size ≤
        (S ^ 3 + 5) * ((p x.length + 1) * (2 * S + 4) + 2 * S + 10) + 22 * S + 42 at hsz
      omega
    exact le_trans hstep1 (poly_bound_plain_size S c d x.length)
  · intro x
    have hpos : 0 < p x.length := lt_of_lt_of_le (by omega) (hdec.space_ge_input x)
    have hx : x.length ≤ p x.length := le_trans (le_max_right 1 x.length) (hdec.space_ge_input x)
    rw [PlainRegexUniversality,
      ms72_nonAcceptPlainRegex_univ_iff_not_accepts M.flipAccept x hpos hx,
      hdec.not_flipAccept_iff x]

/-- **Squaring-Free `PSPACE`-Completeness Contrast (`ms72_plain_regex_univ_pspace_complete`):**
ordinary squaring-free regular expression universality is `PSPACE`-complete (`O(|e|²)` Savitch
upper bound + polynomial-size `PSPACE`-hardness), contrasting sharply with the `EXPSPACE` jump
triggered by adding the single squaring operator `E²`. -/
theorem ms72_plain_regex_univ_pspace_complete :
    (∀ (α : Type) [Fintype α] [DecidableEq α] (e : RegExp α),
      (savitchUnivCheck (toNFA e) = true ↔ PlainRegexUniversality e) ∧
        savitchSpaceBits (toNFA e).numStates ≤ 12 * e.size ^ 2 + 6 * e.size) ∧
    (∀ (Γ : Type) [Fintype Γ] [DecidableEq Γ] (L : List Γ → Prop), InPSpace L →
      ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A)
        (f : List Γ → RegExp A) (C D : ℕ),
        (∀ x : List Γ, (f x).size ≤ C * (x.length + 1) ^ D) ∧
        (∀ x : List Γ, L x ↔ PlainRegexUniversality (f x))) :=
  ⟨fun _ _ _ e => ms72_plain_regex_univ_in_pspace e,
   fun _ _ _ _ hL => ms72_plain_regex_univ_pspace_hard hL⟩

/-- **Squaring-Free `PSPACE`-Completeness of Ordinary `RegExp` Equivalence:**
ordinary regular expression equivalence is also `PSPACE`-complete (`O((|e₁| + |e₂|)²)` Savitch
upper bound + polynomial-size `PSPACE`-hardness via `plainSigmaStar`). -/
theorem ms72_plain_regex_equiv_pspace_complete :
    (∀ (α : Type) [Fintype α] [DecidableEq α] (e₁ e₂ : RegExp α),
      (savitchEquivCheck (toNFA e₁) (toNFA e₂) = true ↔ PlainRegexEquivalence e₁ e₂) ∧
        savitchPairSpaceBits (toNFA e₁).numStates (toNFA e₂).numStates ≤
          12 * (e₁.size + e₂.size) ^ 2 + 6 * (e₁.size + e₂.size)) ∧
    (∀ (Γ : Type) [Fintype Γ] [DecidableEq Γ] (L : List Γ → Prop), InPSpace L →
      ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A)
        (f₁ f₂ : List Γ → RegExp A) (C D : ℕ),
        (∀ x : List Γ, (f₁ x).size + (f₂ x).size ≤ C * (x.length + 1) ^ D) ∧
        (∀ x : List Γ, L x ↔ PlainRegexEquivalence (f₁ x) (f₂ x))) := by
  refine ⟨fun _ _ _ e₁ e₂ => ?_, fun Γ _ _ L hL => ?_⟩
  · constructor
    · rw [savitchEquivCheck_iff]
      simp only [toNFA_accepts_iff, PlainRegexEquivalence, Set.ext_iff]
    · have hN1 := toNFA_numStates_le e₁
      have hN2 := toNFA_numStates_le e₂
      have hsum : (toNFA e₁).numStates + (toNFA e₂).numStates ≤ 2 * (e₁.size + e₂.size) := by omega
      unfold savitchPairSpaceBits
      have hmul :
          ((toNFA e₁).numStates + (toNFA e₂).numStates) *
            ((toNFA e₁).numStates + (toNFA e₂).numStates + 1) ≤
          (2 * (e₁.size + e₂.size)) * (2 * (e₁.size + e₂.size) + 1) :=
        Nat.mul_le_mul hsum (by omega)
      calc
        3 * ((toNFA e₁).numStates + (toNFA e₂).numStates) *
            ((toNFA e₁).numStates + (toNFA e₂).numStates + 1)
            = 3 * (((toNFA e₁).numStates + (toNFA e₂).numStates) *
                ((toNFA e₁).numStates + (toNFA e₂).numStates + 1)) := by ring
        _ ≤ 3 * ((2 * (e₁.size + e₂.size)) * (2 * (e₁.size + e₂.size) + 1)) :=
              Nat.mul_le_mul_left 3 hmul
        _ = 12 * (e₁.size + e₂.size) ^ 2 + 6 * (e₁.size + e₂.size) := by ring
  · obtain ⟨A, instFA, instDA, f, C, D, hsz, hiff⟩ := ms72_plain_regex_univ_pspace_hard hL
    let allS := (Finset.univ : Finset A).toList
    let univE := plainSigmaStar allS
    have huniv : univE.lang = Set.univ :=
      plainSigmaStar_lang (fun a => Finset.mem_toList.mpr (Finset.mem_univ a))
    refine ⟨A, instFA, instDA, f, fun _ => univE, C + univE.size, D, ?_, ?_⟩
    · intro x
      dsimp only
      have h1 := hsz x
      have hpow : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow D _ (by omega)
      have h2 : univE.size ≤ univE.size * (x.length + 1) ^ D := Nat.le_mul_of_pos_right _ hpow
      have hring : (C + univE.size) * (x.length + 1) ^ D =
          C * (x.length + 1) ^ D + univE.size * (x.length + 1) ^ D := by ring
      omega
    · intro x
      rw [PlainRegexEquivalence, huniv]
      exact hiff x

/-! ## Section 4: Polynomial-vs-Exponential Domination and Space Hierarchy Separation -/

private theorem add_one_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ]
      have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      omega

/-- **Unconditional Polynomial-vs-Exponential Domination:** for every polynomial `c * (n + 1) ^ d`,
there exists a threshold `n₀` beyond which `c * (n + 1) ^ d < 2 ^ n`. -/
theorem poly_eventually_lt_two_pow (c d : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, c * (n + 1) ^ d < 2 ^ n := by
  -- Set `t = d + 1` and `q = n / t`. Then `n + 1 ≤ t * (q + 1) ≤ t * 2 ^ q`, so
  -- `(n + 1) ^ d ≤ t ^ d * 2 ^ (q * d)`, while `q + q * d = t * q ≤ n`.
  let t := d + 1
  have ht : 0 < t := by omega
  refine ⟨t * (c * t ^ d + 1), fun n hn => ?_⟩
  let q := n / t
  have hnq : n + 1 ≤ t * (q + 1) := by
    have hdiv := Nat.div_add_mod n t
    have hmod := Nat.mod_lt n ht
    dsimp [q]
    nlinarith
  have hqpow : q + 1 ≤ 2 ^ q := add_one_le_two_pow q
  have hn_le : n + 1 ≤ t * 2 ^ q := le_trans hnq (Nat.mul_le_mul_left t hqpow)
  have hpow_d : (n + 1) ^ d ≤ t ^ d * 2 ^ (q * d) := by
    calc
      (n + 1) ^ d ≤ (t * 2 ^ q) ^ d := Nat.pow_le_pow_left hn_le d
      _ = t ^ d * (2 ^ q) ^ d := Nat.mul_pow t (2 ^ q) d
      _ = t ^ d * 2 ^ (q * d) := by rw [← pow_mul]
  have hq_ge : c * t ^ d + 1 ≤ q := by
    have hdiv := Nat.div_le_div_right (c := t) hn
    rwa [Nat.mul_div_right _ ht] at hdiv
  have hct_lt : c * t ^ d < 2 ^ q := by
    have := Nat.lt_two_pow_self (n := q)
    omega
  have hexp_le : q + q * d ≤ n := by
    have hdiv : t * q + n % t = n := Nat.div_add_mod n t
    have hring : q + q * d = t * q := by dsimp [t]; ring
    omega
  have h2pow_pos : 0 < 2 ^ (q * d) := Nat.one_le_pow _ _ (by omega)
  calc
    c * (n + 1) ^ d ≤ c * (t ^ d * 2 ^ (q * d)) := Nat.mul_le_mul_left c hpow_d
    _ = (c * t ^ d) * 2 ^ (q * d) := by ring
    _ < 2 ^ q * 2 ^ (q * d) := Nat.mul_lt_mul_of_pos_right hct_lt h2pow_pos
    _ = 2 ^ (q + q * d) := (pow_add 2 q (q * d)).symm
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hexp_le

/-- Universal deterministic space-bounded simulation interface for binary languages:
indexes every `PSPACE`-decidable binary language by a code `e : ℕ` whose polynomial space bound
is exceeded by a universal `EXPSPACE` diagonalizing decider `diagLang`. -/
structure UniversalSpaceSim where
  -- Indexed family of binary languages covering `InPSpace`.
  langOf : ℕ → List Bool → Prop
  -- Polynomial space bound exponent/coefficient witness for index `e`.
  polyCoeff : ℕ → ℕ
  -- Polynomial space bound degree witness for index `e`.
  polyDeg : ℕ → ℕ
  -- Completeness of the enumeration for binary `PSPACE`.
  covers_pspace : ∀ L : List Bool → Prop, InPSpace L → ∃ e : ℕ, L = langOf e
  -- Universal diagonalizing machine in `EXPSPACE` flipping `langOf e` on inputs of the form
  -- `List.replicate e true ++ [false] ++ List.replicate m false` once `2 ^ n` exceeds
  -- `polyCoeff e * (n + 1) ^ polyDeg e`.
  diagLang : List Bool → Prop
  -- `diagLang` is decidable in `EXPSPACE`.
  diag_in_expspace : InExpSpace diagLang
  -- Diagonalization property: for every `e`, on all sufficiently long coded inputs of `e`,
  -- `diagLang` disagrees with `langOf e`.
  diag_flips : ∀ e : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ x : List Bool, x.length = n ∧ (diagLang x ↔ ¬ langOf e x)

/-- **Space Hierarchy Separation (`PSPACE ⊊ EXPSPACE`):**
under any universal deterministic space-bounded simulation interface `U`, `U.diagLang` lies in
`InExpSpace` yet NOT in `InPSpace`. -/
theorem space_hierarchy_pspace_ne_expspace (U : UniversalSpaceSim) :
    InExpSpace U.diagLang ∧ ¬ InPSpace U.diagLang := by
  refine ⟨U.diag_in_expspace, fun hps => ?_⟩
  obtain ⟨e, heq⟩ := U.covers_pspace U.diagLang hps
  obtain ⟨n₀, hflip⟩ := U.diag_flips e
  obtain ⟨x, _, hiff⟩ := hflip n₀ (le_refl n₀)
  rw [← heq] at hiff
  exact iff_not_self hiff

/-- **Collapse Refutation (`SqRegexUniversality ∉ PSPACE` under `UniversalSpaceSim`):**
`SqRegexUniversality` cannot have polynomial-size pullbacks inside `InPSpace`, since
`ms72_sqregex_univ_expspace_hard` would collapse `InExpSpace` into `InPSpace`. -/
theorem ms72_sqregex_univ_outside_pspace (U : UniversalSpaceSim) :
    ¬ (∀ (A : Type) [Fintype A] [DecidableEq A] (f : List Bool → SqRegex A) (C D : ℕ),
        (∀ x : List Bool, (f x).size ≤ C * (x.length + 1) ^ D) →
        InPSpace (fun x => SqRegexUniversality (f x))) := by
  intro hsq
  obtain ⟨hExp, hNotPS⟩ := space_hierarchy_pspace_ne_expspace U
  obtain ⟨A, _, _, f, C, D, hsz, hiff⟩ := ms72_sqregex_univ_expspace_hard hExp
  have hps_f := hsq A f C D hsz
  have hEq : U.diagLang = fun x => SqRegexUniversality (f x) := funext fun x => propext (hiff x)
  rw [← hEq] at hps_f
  exact hNotPS hps_f

/-! ## Section 5: Concrete Non-Vacuity & Sharpness Witnesses -/

/-- Concrete 3-state binary TM `flipFirstBitTM`: checks whether cell `0` holds `true`, writes
`false`, and enters absorbing `qAccept` (`1`) or `qReject` (`2`). -/
def flipFirstBitTM : ExpSpaceTM (Fin 3) Bool where
  qStart := ⟨0, by omega⟩
  qAccept := ⟨1, by omega⟩
  qReject := ⟨2, by omega⟩
  blank := false
  step q a :=
    if q.val = 0 then
      if a then (⟨1, by omega⟩, false, .stay) else (⟨2, by omega⟩, false, .stay)
    else
      (q, a, .stay)

/-- Concrete 3-state binary TM `moveRightAcceptTM`: moves right from cell `0` to cell `1`, then
accepts iff cell `1` holds `true` (exercising multi-cell `.right` transition windows). -/
def moveRightAcceptTM : ExpSpaceTM (Fin 3) Bool where
  qStart := ⟨0, by omega⟩
  qAccept := ⟨1, by omega⟩
  qReject := ⟨2, by omega⟩
  blank := false
  step q a :=
    if q.val = 0 then
      if a then (⟨1, by omega⟩, a, .stay) else (⟨0, by omega⟩, a, .right)
    else
      (q, a, .stay)

/-- `flipFirstBitTM` is a genuine `HaltingSpaceDecider` for `fun x => x[0]? = some true` at any
space bound `S` satisfying `max 1 |x| ≤ S |x|`. -/
theorem flipFirstBitTM_haltingDecider (S : ℕ → ℕ)
    (hS : ∀ x : List Bool, max 1 x.length ≤ S x.length) :
    HaltingSpaceDecider flipFirstBitTM (fun x => x[0]? = some true) S where
  distinct_halt := by decide
  accept_absorbing a := by simp [flipFirstBitTM]
  reject_absorbing a := by simp [flipFirstBitTM]
  space_ge_input := hS
  decides_yes x hx := by
    have hL : 0 < S x.length := lt_of_lt_of_le (by omega) (hS x)
    refine ⟨hL, 1, ?_⟩
    simp [ExpSpaceTM.runConfig, ExpSpaceTM.stepConfig, ExpSpaceTM.initConfig, flipFirstBitTM, hx]
  decides_no x hx := by
    have hL : 0 < S x.length := lt_of_lt_of_le (by omega) (hS x)
    refine ⟨hL, 1, ?_⟩
    have hfalse : (x[0]?.getD false) = false := by
      cases h0 : x[0]? with
      | none => rfl
      | some b =>
          cases b with
          | false => rfl
          | true => exact absurd h0 hx
    simp [ExpSpaceTM.runConfig, ExpSpaceTM.stepConfig, ExpSpaceTM.initConfig,
      ExpSpaceTM.flipAccept, flipFirstBitTM, hfalse]

/-- Concrete explicit alphabet list for `TapeSym (Fin 3) Bool` (cardinality `1 + 2 * 4 = 9`). -/
def bin3Chars : List (TapeSym (Fin 3) Bool) :=
  allTapeSyms [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] [false, true]

/-- `bin3Chars` covers every symbol of `TapeSym (Fin 3) Bool`. -/
theorem mem_bin3Chars (s : TapeSym (Fin 3) Bool) : s ∈ bin3Chars :=
  mem_allTapeSyms
    (fun q => by
      match q with
      | ⟨0, _⟩ => simp
      | ⟨1, _⟩ => simp
      | ⟨2, _⟩ => simp)
    (fun b => by cases b <;> simp) s

/-- Exact length of `bin3Chars`: `9`. -/
theorem length_bin3Chars : bin3Chars.length = 9 := by
  decide

/-- **Concrete Non-Vacuity Witness (`flipFirstBitTM` at `k = 2`, `L = 4`):**
1. On `x = [true, false]`, `flipFirstBitTM` accepts at step `T = 1`, its explicit 11-symbol
   history word `w_acc` is NOT matched by `nonAcceptRegexWith bin3Chars flipFirstBitTM x 2`
   (so the compiled `SqRegex` is strictly non-universal), and its AST size is explicitly bounded.
2. On `x' = [false, true]`, `flipFirstBitTM` rejects, and
   `nonAcceptRegexWith bin3Chars flipFirstBitTM x' 2` matches ALL strings `Set.univ`! -/
theorem ms72_concrete_flipFirstBit_k2_witness :
    let eYes := nonAcceptRegexWith bin3Chars flipFirstBitTM [true, false] 2
    let eNo := nonAcceptRegexWith bin3Chars flipFirstBitTM [false, true] 2
    let wAcc := flipFirstBitTM.historyWord (by omega : 0 < 4) [true, false] 1
    wAcc.length = 11 ∧
      wAcc ∉ eYes.lang ∧
      eYes.lang ≠ Set.univ ∧
      eNo.lang = Set.univ ∧
      eYes.size ≤ 100000 := by
  dsimp only
  have hL : 0 < 2 ^ 2 := by decide
  have hacc_yes : (flipFirstBitTM.runConfig hL [true, false] 1).state = flipFirstBitTM.qAccept := by
    simp [ExpSpaceTM.runConfig, ExpSpaceTM.stepConfig, ExpSpaceTM.initConfig, flipFirstBitTM]
  have hnot_acc_no : ¬ flipFirstBitTM.acceptsInSpace [false, true] (2 ^ 2) := by
    rintro ⟨hL', t, ht⟩
    cases t with
    | zero =>
        simp [ExpSpaceTM.runConfig, ExpSpaceTM.initConfig, flipFirstBitTM] at ht
    | succ t =>
        have h1 : (flipFirstBitTM.runConfig hL' [false, true] 1).state = flipFirstBitTM.qReject := by
          simp [ExpSpaceTM.runConfig, ExpSpaceTM.stepConfig, ExpSpaceTM.initConfig, flipFirstBitTM]
        have habs : (flipFirstBitTM.runConfig hL' [false, true] (1 + t)).state =
            flipFirstBitTM.qReject :=
          runConfig_absorbing flipFirstBitTM hL' [false, true]
            (fun a => by simp [flipFirstBitTM]) 1 t h1
        rw [Nat.add_comm] at habs
        rw [ht] at habs
        exact absurd habs (by decide)
  refine ⟨by simp [ExpSpaceTM.historyWord], ?_, ?_, ?_, ?_⟩
  · rw [nonAcceptRegexWith_lang mem_bin3Chars flipFirstBitTM [true, false] 2 (by decide)]
    exact historyWord_no_defect flipFirstBitTM [true, false] hL (by decide) hacc_yes
  · intro huniv
    rw [nonAcceptRegexWith_univ_iff_not_accepts mem_bin3Chars flipFirstBitTM [true, false] 2
      (by decide)] at huniv
    exact huniv ⟨hL, 1, hacc_yes⟩
  · rw [nonAcceptRegexWith_univ_iff_not_accepts mem_bin3Chars flipFirstBitTM [false, true] 2 (by decide)]
    exact hnot_acc_no
  · have hsz := nonAcceptRegexWith_size_le bin3Chars flipFirstBitTM [true, false] 2
    rw [length_bin3Chars] at hsz
    simp at hsz
    omega

/-- **Concrete Multi-Cell Head-Motion Witness (`moveRightAcceptTM` at `k = 2`, `L = 4`):**
on `x = [false, true]`, `moveRightAcceptTM` moves right from cell `0` to cell `1` at `t = 1` and
enters `qAccept` at `t = 2`, producing a 16-symbol computation history rejected by
`nonAcceptRegexWith bin3Chars moveRightAcceptTM [false, true] 2`. -/
theorem ms72_concrete_moveRight_k2_witness :
    let e := nonAcceptRegexWith bin3Chars moveRightAcceptTM [false, true] 2
    let wAcc := moveRightAcceptTM.historyWord (by omega : 0 < 4) [false, true] 2
    wAcc.length = 16 ∧ wAcc ∉ e.lang ∧ e.lang ≠ Set.univ := by
  dsimp only
  have hacc :
      (moveRightAcceptTM.runConfig (by decide : 0 < 2 ^ 2) [false, true] 2).state =
        moveRightAcceptTM.qAccept := by
    decide
  refine ⟨by simp [ExpSpaceTM.historyWord], ?_, ?_⟩
  · rw [nonAcceptRegexWith_lang mem_bin3Chars moveRightAcceptTM [false, true] 2 (by decide)]
    exact historyWord_no_defect moveRightAcceptTM [false, true] (by decide : 0 < 2 ^ 2)
      (by decide) hacc
  · intro huniv
    rw [nonAcceptRegexWith_univ_iff_not_accepts mem_bin3Chars moveRightAcceptTM [false, true] 2
      (by decide)] at huniv
    exact huniv ⟨by decide, 2, hacc⟩

/-- **Concrete Exponential Compression Witness (`iterSquare k (.char 0)`):**
over the binary alphabet `Fin 2`, `iterSquare k (.char 0)` has AST size `k + 1` and recognizes
the singleton word `{List.replicate (2 ^ k) 0}`, whereas every equivalent squaring-free `RegExp`
requires AST size at least `2 ^ k`. -/
theorem ms72_concrete_exponential_compression (k : ℕ) :
    let a0 : Fin 2 := ⟨0, by omega⟩
    (iterSquare k (.char a0)).size = k + 1 ∧
      (iterSquare k (.char a0)).lang = {List.replicate (2 ^ k) a0} ∧
      ∀ r : RegExp (Fin 2), r.lang = (iterSquare k (.char a0)).lang → 2 ^ k ≤ r.size :=
  ms72_iterSquare_succinctness_gap k (⟨0, by omega⟩ : Fin 2)

end PNP.MS72RegexSquaringExpSpaceTheorem
