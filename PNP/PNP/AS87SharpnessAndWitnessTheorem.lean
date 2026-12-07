/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AS87NPMinimalPairsCore

/-!
# Ambos-Spies (1987): Sharpness Contrasts and Executable Finite Witnesses

This module establishes the sharpness boundaries of the Ambos-Spies (1987) minimal-pair
theorems together with executable `decide`-checked finite witnesses for the underlying
band-switching, oracle-truncation, disjoint-support, and degree-obstruction mechanisms:

1. **Section 1 (Sharpness Contrasts):**
   - `as87_p_eq_np_eliminates_np_minimal_pairs` and `as87_p_ne_np_iff_exists_np_minimal_pair`:
     `P ≠ NP` is both necessary and sufficient for the existence of a `≤_T^p`- (or `≤_m^p`-)
     minimal pair inside `NP`.
   - `as87_np_complete_never_in_np_minimal_pair` and `as87_minimal_pair_members_are_np_intermediate`:
     no `≤_T^p`-hard (or `≤_m^p`-hard) `NP` language can belong to any `NP` minimal pair; every
     component of an `NP` minimal pair is strictly `NP`-intermediate.
   - `as87_dense_overlap_breaks_switcher`: identical or non-`P`-overlapping languages fail both
     minimal-pairhood and the super-polynomial band-gap/disjoint-support conditions required by
     the polynomial-time switcher.
2. **Section 2 (Executable `decide`-Checked Finite Witnesses):**
   - `as87_witness_parity_band_switcher`: tower-band sparsity on `[Nat.log2 n, n + 2]` for all `n < 64`.
   - `as87_witness_disjoint_band_oracle_agreement`: zero-extended truncated-oracle agreement across
     disjoint bands on all queries `≤ n + 2` for every `n < 64`.
   - `as87_witness_disjoint_support_incomparability`: finite disjoint-support separation and
     parity-preserving non-reducibility on `Fin 4`.
   - `as87_witness_np_complete_diamond_obstruction`: finite degree-diamond verification that the
     top `NP`-complete element never forms a minimal pair with any intermediate element.
   - `as87_witness_ladner_phase_cycle`: strict monotonicity of `ladnerRank` across the 4-phase
     delayed-diagonalization cycle.
-/

set_option autoImplicit false

namespace PNP.AS87

/-! ## Section 1: Sharpness Contrasts -/

/-- A language `A` is `≤_T^p`-hard for `NP` iff every `B ∈ NP` Turing-reduces to `A`. -/
def IsNPHardT (A : Lang) : Prop :=
  ∀ B : Lang, InNP B → PolyTuringRed B A

/-- A language `A` is `≤_T^p`-complete for `NP` iff `A ∈ NP` and `A` is `≤_T^p`-hard for `NP`. -/
def IsNPCompleteT (A : Lang) : Prop :=
  InNP A ∧ IsNPHardT A

/-- A language `A` is `≤_m^p`-hard for `NP` iff every `B ∈ NP` many-one-reduces to `A`. -/
def IsNPHardM (A : Lang) : Prop :=
  ∀ B : Lang, InNP B → PolyManyOneRed B A

/-- A language `A` is `≤_m^p`-complete for `NP` iff `A ∈ NP` and `A` is `≤_m^p`-hard for `NP`. -/
def IsNPCompleteM (A : Lang) : Prop :=
  InNP A ∧ IsNPHardM A

/-- Every `≤_m^p`-hard language for `NP` is also `≤_T^p`-hard for `NP`. -/
theorem isNPHardM_implies_isNPHardT {A : Lang} (h : IsNPHardM A) : IsNPHardT A :=
  fun B hB => polyManyOneRed_implies_polyTuringRed (h B hB)

/-- **Sharpness Contrast 1 (`P = NP` eliminates all `NP` minimal pairs):**
If every language in `NP` lies in `P`, then no `≤_T^p`-minimal pair and no `≤_m^p`-minimal pair
exists inside `NP`. -/
theorem as87_p_eq_np_eliminates_np_minimal_pairs
    (hPeqNP : ∀ L : Lang, InNP L → InP L) :
    (¬∃ A B : Lang, InNP A ∧ InNP B ∧ IsMinimalPairT A B) ∧
    (¬∃ A B : Lang, InNP A ∧ InNP B ∧ IsMinimalPairM A B) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨A, _, hANP, _, hMinT⟩
    exact hMinT.1 (hPeqNP A hANP)
  · rintro ⟨A, _, hANP, _, hMinM⟩
    exact hMinM.1 (hPeqNP A hANP)

/-- **Exact Characterization (`P ≠ NP ↔ ∃ A B ∈ NP, IsMinimalPairT A B`):**
The separation `P ≠ NP` is equivalent to the existence of a `≤_T^p`-minimal pair in `NP`. -/
theorem as87_p_ne_np_iff_exists_np_minimal_pair :
    (¬∀ L : Lang, InNP L → InP L) ↔
      (∃ A B : Lang, InNP A ∧ InNP B ∧ IsMinimalPairT A B) := by
  constructor
  · intro hNe
    obtain ⟨A, B, hA, hB, hMinT, _, _, _⟩ := as87_p_ne_np_implies_np_turing_minimal_pair hNe
    exact ⟨A, B, hA, hB, hMinT⟩
  · rintro ⟨A, _, hA, _, hMinT⟩ hEq
    exact hMinT.1 (hEq A hA)

/-- **Exact Characterization (`P ≠ NP ↔ ∃ A B ∈ NP, IsMinimalPairM A B`):**
The separation `P ≠ NP` is also equivalent to the existence of a `≤_m^p`-minimal pair in `NP`. -/
theorem as87_p_ne_np_iff_exists_np_minimal_pair_m :
    (¬∀ L : Lang, InNP L → InP L) ↔
      (∃ A B : Lang, InNP A ∧ InNP B ∧ IsMinimalPairM A B) := by
  constructor
  · intro hNe
    obtain ⟨A, B, hA, hB, _, hMinM, _, _⟩ := as87_p_ne_np_implies_np_turing_minimal_pair hNe
    exact ⟨A, B, hA, hB, hMinM⟩
  · rintro ⟨A, _, hA, _, hMinM⟩ hEq
    exact hMinM.1 (hEq A hA)

/-- **Sharpness Contrast 2 (`NP`-hard sets never belong to any `NP` `≤_T^p`-minimal pair):**
If `A` is `≤_T^p`-hard for `NP` and `B ∈ NP \ P`, then `B` itself is a non-`P` common `≤_T^p`
lower bound of `A` and `B`, so neither `(A, B)` nor `(B, A)` can be a `≤_T^p`-minimal pair. -/
theorem as87_np_complete_never_in_np_minimal_pair {A B : Lang}
    (hHard : IsNPHardT A) (hBNP : InNP B) (hBNotP : ¬InP B) :
    ¬IsMinimalPairT A B ∧ ¬IsMinimalPairT B A := by
  have hBA : PolyTuringRed B A := hHard B hBNP
  have hBB : PolyTuringRed B B := polyTuringRed_refl B
  exact ⟨fun hMin => hBNotP (hMin.2.2 B hBA hBB),
         fun hMin => hBNotP (hMin.2.2 B hBB hBA)⟩

/-- Many-one counterpart of `as87_np_complete_never_in_np_minimal_pair`: no `≤_m^p`-hard `NP`
language forms a `≤_m^p`-minimal pair with any `B ∈ NP \ P`. -/
theorem as87_np_complete_m_never_in_np_minimal_pair {A B : Lang}
    (hHard : IsNPHardM A) (hBNP : InNP B) (hBNotP : ¬InP B) :
    ¬IsMinimalPairM A B ∧ ¬IsMinimalPairM B A := by
  have hBA : PolyManyOneRed B A := hHard B hBNP
  have hBB : PolyManyOneRed B B := polyManyOneRed_refl B
  exact ⟨fun hMin => hBNotP (hMin.2.2 B hBA hBB),
         fun hMin => hBNotP (hMin.2.2 B hBB hBA)⟩

/-- Every component of an `NP` `≤_T^p`-minimal pair is strictly `NP`-intermediate:
neither in `P` nor `≤_T^p`-hard (nor `≤_m^p`-hard) for `NP`. -/
theorem as87_minimal_pair_members_are_np_intermediate {A B : Lang}
    (hANP : InNP A) (hBNP : InNP B) (hMinT : IsMinimalPairT A B) :
    (¬InP A ∧ ¬IsNPHardT A ∧ ¬IsNPHardM A) ∧
    (¬InP B ∧ ¬IsNPHardT B ∧ ¬IsNPHardM B) := by
  have hANotHardT : ¬IsNPHardT A := fun hHard =>
    (as87_np_complete_never_in_np_minimal_pair hHard hBNP hMinT.2.1).1 hMinT
  have hBNotHardT : ¬IsNPHardT B := fun hHard =>
    (as87_np_complete_never_in_np_minimal_pair hHard hANP hMinT.1).2 hMinT
  exact ⟨⟨hMinT.1, hANotHardT, fun hM => hANotHardT (isNPHardM_implies_isNPHardT hM)⟩,
         ⟨hMinT.2.1, hBNotHardT, fun hM => hBNotHardT (isNPHardM_implies_isNPHardT hM)⟩⟩

/-- **Sharpness Contrast 3 (Overlap breaks both minimal-pairhood and the gap switcher):**
1. Any non-`P` common `≤_m^p` lower bound `C` of `(A, B)` refutes both `IsMinimalPairM A B`
   and `IsMinimalPairT A B`.
2. In particular, duplicating any language `L ∉ P` (`A = B = L`) fails both minimal-pair
   conditions.
3. Any shared accepted word `A x = true ∧ B x = true` breaks both `IsDisjointSupport A B` and
   `PolyTimeGap A B`. -/
theorem as87_dense_overlap_breaks_switcher :
    (∀ A B C : Lang, ¬InP C → PolyManyOneRed C A → PolyManyOneRed C B →
      ¬IsMinimalPairM A B ∧ ¬IsMinimalPairT A B) ∧
    (∀ L : Lang, ¬InP L → ¬IsMinimalPairM L L ∧ ¬IsMinimalPairT L L) ∧
    (∀ A B : Lang, (∃ x : Word, A x = true ∧ B x = true) →
      ¬IsDisjointSupport A B ∧ ¬PolyTimeGap A B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B C hCNotP hCA hCB
    have hNotM : ¬IsMinimalPairM A B := fun hM => hCNotP (hM.2.2 C hCA hCB)
    exact ⟨hNotM, fun hT => hNotM (isMinimalPairT_implies_isMinimalPairM hT)⟩
  · intro L hLNotP
    have hNotM : ¬IsMinimalPairM L L :=
      fun hM => hLNotP (hM.2.2 L (polyManyOneRed_refl L) (polyManyOneRed_refl L))
    exact ⟨hNotM, fun hT => hNotM (isMinimalPairT_implies_isMinimalPairM hT)⟩
  · intro A B ⟨x, hAx, hBx⟩
    have hNotDisj : ¬IsDisjointSupport A B := fun hD => hD x ⟨hAx, hBx⟩
    exact ⟨hNotDisj, fun hGap => hNotDisj (polyTimeGap_implies_disjointSupport hGap)⟩

/-! ## Section 2: Executable `decide`-Checked Finite Witnesses -/

/-- Count of tower bands from `[2, 16, 256]` falling inside the window `[Nat.log2 n, n + 2]`. -/
def finiteBandWindowCount (n : Nat) : Nat :=
  ([2, 16, 256].filter fun b => decide (Nat.log2 n ≤ b ∧ b ≤ n + 2)).length

/-- **Executable Witness 1 (Parity-band switcher sparsity):**
The first two tower bands are `band 0 = 2` and `band 1 = 16`, and for every input length
`n < 64`, at most one band of `{2, 16, 256}` lies inside the query window `[Nat.log2 n, n + 2]`
(equivalently, at least one of the even bands `{2, 256}` or odd band `{16}` is empty on that
window). -/
theorem as87_witness_parity_band_switcher :
    band 0 = 2 ∧ band 1 = 16 ∧
    (∀ n : Fin 64, finiteBandWindowCount n.val ≤ 1) ∧
    (∀ n : Fin 64,
      (([2, 256].all fun b => !(decide (Nat.log2 n.val ≤ b ∧ b ≤ n.val + 2))) = true) ∨
      (([16].all fun b => !(decide (Nat.log2 n.val ≤ b ∧ b ≤ n.val + 2))) = true)) := by
  decide

/-- Finite band-0 oracle accepting exactly length `2`. -/
def finBandOracleA (q : Nat) : Bool := decide (q = 2)

/-- Finite band-1 oracle accepting exactly length `16`. -/
def finBandOracleB (q : Nat) : Bool := decide (q = 16)

/-- Zero-extended truncated oracle answering queries `< lo` via `O` and all queries `≥ lo`
with `false`. -/
def finTruncOracle (O : Nat → Bool) (lo q : Nat) : Bool :=
  if q < lo then O q else false

/-- **Executable Witness 2 (Disjoint-band truncated-oracle agreement):**
For every input length `n < 64`, at least one of `finBandOracleA` or `finBandOracleB` agrees
pointwise on every query length `q ≤ n + 2` with its zero-extended truncated oracle cut off at
`Nat.log2 n`. -/
theorem as87_witness_disjoint_band_oracle_agreement :
    ∀ n : Fin 64,
      ((List.range (n.val + 3)).all fun q =>
        finBandOracleA q == finTruncOracle finBandOracleA (Nat.log2 n.val) q) = true ∨
      ((List.range (n.val + 3)).all fun q =>
        finBandOracleB q == finTruncOracle finBandOracleB (Nat.log2 n.val) q) = true := by
  decide

/-- Finite disjoint-support predicate supported at odd index `1 : Fin 4`. -/
def finDisjA (i : Fin 4) : Bool := decide (i.val = 1)

/-- Finite disjoint-support predicate supported at even index `2 : Fin 4`. -/
def finDisjB (i : Fin 4) : Bool := decide (i.val = 2)

/-- Evaluates a finite table `(f0, f1, f2, f3)` as a map `Fin 4 → Fin 4`. -/
def finMap4 (f0 f1 f2 f3 : Fin 4) (i : Fin 4) : Fin 4 :=
  match i.val with
  | 0 => f0
  | 1 => f1
  | 2 => f2
  | _ => f3

/-- **Executable Witness 3 (Finite disjoint-support separation and parity-map incomparability):**
`finDisjA` and `finDisjB` are non-constant predicates on `Fin 4` with disjoint support, and no
parity-preserving map `f : Fin 4 → Fin 4` (tabulated by `finMap4 f0 f1 f2 f3`) can reduce
either to the other. -/
theorem as87_witness_disjoint_support_incomparability :
    (∀ i : Fin 4, ¬(finDisjA i = true ∧ finDisjB i = true)) ∧
    (∃ i : Fin 4, finDisjA i = true) ∧
    (∃ i : Fin 4, finDisjB i = true) ∧
    (∀ f0 f1 f2 f3 : Fin 4,
      (∀ i : Fin 4, (finMap4 f0 f1 f2 f3 i).val % 2 = i.val % 2) →
      (¬∀ i : Fin 4, finDisjA i = finDisjB (finMap4 f0 f1 f2 f3 i)) ∧
      (¬∀ i : Fin 4, finDisjB i = finDisjA (finMap4 f0 f1 f2 f3 i))) := by
  decide

/-- Four-element diamond preorder on `Fin 4` modeling `0 = P`, `1 = A`, `2 = B`, `3 = NP-complete`. -/
def diamondLe (x y : Fin 4) : Bool :=
  decide (x.val = 0 ∨ y.val = 3 ∨ x = y)

/-- **Executable Witness 4 (`NP`-complete obstruction on the finite degree diamond):**
In the 4-element degree diamond `(0 = P, 1 = A, 2 = B, 3 = NP-complete)`:
1. `diamondLe` is reflexive and transitive;
2. `(1, 2)` is a minimal pair above `0` and incomparable;
3. the top `NP`-complete degree `3` forms a minimal pair with neither `1` nor `2`. -/
theorem as87_witness_np_complete_diamond_obstruction :
    (∀ x : Fin 4, diamondLe x x = true) ∧
    (∀ x y z : Fin 4, diamondLe x y = true → diamondLe y z = true → diamondLe x z = true) ∧
    (∀ c : Fin 4, diamondLe c 1 = true → diamondLe c 2 = true → c = 0) ∧
    (diamondLe 1 2 = false ∧ diamondLe 2 1 = false) ∧
    (∃ c : Fin 4, c ≠ 0 ∧ diamondLe c 3 = true ∧ diamondLe c 1 = true) ∧
    (∃ c : Fin 4, c ≠ 0 ∧ diamondLe c 3 = true ∧ diamondLe c 2 = true) := by
  decide

/-- **Executable Witness 5 (Ladner 4-phase rank progression):**
Across the first `16` stages, `ladnerRank` strictly increases along every step of the 4-phase
cycle `3 → 0 → 1 → 2 → 3(stg + 1)`. -/
theorem as87_witness_ladner_phase_cycle :
    ∀ stg : Fin 16,
      ladnerRank 3 stg.val < ladnerRank 0 stg.val ∧
      ladnerRank 0 stg.val < ladnerRank 1 stg.val ∧
      ladnerRank 1 stg.val < ladnerRank 2 stg.val ∧
      ladnerRank 2 stg.val < ladnerRank 3 (stg.val + 1) := by
  decide

end PNP.AS87
