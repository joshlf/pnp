/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.IPZSERFReductionsAndETHSETH
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ranked Fast Möbius Subset Convolution (`BHKK '07`) & `SETH`/`⊕-SETH` Reductions (`CDLMNOPSW '16`)

This module formalizes the ranked fast Möbius subset convolution of Björklund, Husfeldt, Kaski,
and Koivisto (*STOC '07*, `doi:10.1145/1250790.1250801`) together with the `SETH`, `⊕-SETH`, and
`#SETH`-tight fine-grained reductions of Cygan, Dell, Lokshtanov, Marx, Nederlof, Okamoto, Paturi,
Saurabh, and Wahlström (*ACM Trans. Algorithms* 12(3):41, 2016, `doi:10.1145/2925416`):

1. **Ranked Fast Möbius Subset Convolution (`Section 1`):**
   - Defines `subsetConv`, `coveringProduct`, `zetaTransform`, `mobiusTransform`, `rankedSlice`,
     and `rankedFastSubsetConv` over `Finset (Fin n) → ℤ`.
   - Proves exact Möbius inversion (`mobiusTransform_zetaTransform`), the zeta-product identity for
     the unranked covering product (`zetaTransform_coveringProduct`), the cardinality-rank filter
     (`coveringProduct_rankedSlice_eq`), and exactness of `rankedFastSubsetConv`
     (`rankedFastSubsetConv_eq_subsetConv`).
   - Implements the computable Yates butterfly transforms (`yatesZeta`, `yatesMobius`) on `List ℤ`
     of length `2 ^ n`, proves involutive inversion (`yatesMobius_yatesZeta`), and proves the exact
     `O(n^2 2^n)` operation advantage over unranked `3 ^ n` covering-product summation (with an
     explicit `decide` contrast at `n = 6`: `3 ^ 6 = 729 ≠ 64 = 2 ^ 6`).
2. **Min-Sum Semiring Embedding (`β = 2^n + 1`), Overflow Trap, & Steiner Tree (`Section 2`):**
   - Formalizes min-sum subset convolution `minSumConv` over `Option ℕ` (`none = +∞`) and proves the
     exact tight-base integer ring embedding (`bhkk_minSum_tight_base_correct`) at **`β = 2 ^ n + 1`**:
     base-`β` valuation `natValuation` recovers `minSumConv` identically without carry overflow.
   - Exhibits an explicit `decide` overflow trap at `n = 3` and `β = 2 ^ 3 = 8`
     (`bhkk_beta_overflow_trap_n3_decide`), where `8 % 8 = 0` flips the recovered minimum exponent
     from `0` to `1`, whereas `β = 2 ^ 3 + 1 = 9` preserves `0`.
   - Formulates weighted Steiner Tree cost and the `O*(2 ^ |K|)` subtree-combination recurrence, with
     a concrete `decide` optimality witness on `C_4`.
3. **`SETH`, `⊕-SETH`, & `#SETH` Tight Reductions (`Section 3`):**
   - Defines `ParitySETH` (`⊕-SETH`) and `CountTimeModel` / `SharpSETH` (`#SETH`) over
     `PNP.IPZSERFReductionsAndETHSETH`, proving `SETH ⇒ #SETH` and `⊕-SETH ⇒ #SETH`.
   - Proves the exact parsimonious block-encoding reduction `kSAT_to_hittingSet_parsimonious` from
     `k`-SAT (`n` vars) to `HittingSet` with universe size `|U| ≤ (1 + ε) n` (using
     `exists_block_params_hittingSet` via `2 ^ q ≤ (q + 1) * choose q (q / 2)`), yielding
     `SETH`, `⊕-SETH`, and `#SETH` `(2 - ε) ^ |U|` lower bounds for `HittingSet` and
     set-parameterized `SetCover` (`hittingSet_equiv_setCover_sets_parsimonious`).
   - Proves exact `SetCover → SteinerTree` (`|K| = |U| + 1` terminals, with exact feasibility and
     exact-cover parsimony) and exact `1-to-1` parsimonious `SetCover → ConnectedVertexCover`
     (`budget = |U| + 1 + s`), preserving decision, exact counts, and parity (`% 2`).

Prior-art attribution: extends `https://github.com/cslib-community/cslib-frontier`
(`CoveringProduct.lean`, `SubsetZeta.lean`, `Yates.lean`) from unranked covering products (`3 ^ n`)
to full ranked fast Möbius subset convolution (`O(n^2 2^n)`), tight `β = 2 ^ n + 1` min-sum
embedding, and `CDLMNOPSW '16` `SETH`/`⊕-SETH` tight reductions.

## References

- Andreas Björklund, Thore Husfeldt, Petteri Kaski, and Mikko Koivisto (2007), *"Fourier Meets
  Möbius: Fast Subset Convolution"*, *Proc. 39th ACM STOC*, pp. 67–74
  (`doi:10.1145/1250790.1250801`).
- Marek Cygan, Holger Dell, Daniel Lokshtanov, Dániel Marx, Jesper Nederlof, Yoshio Okamoto,
  Ramamohan Paturi, Saket Saurabh, and Magnus Wahlström (2016), *"On Problems as Hard as
  CNF-SAT"*, *ACM Trans. Algorithms* 12(3):Art. 41 (`doi:10.1145/2925416`).
-/

set_option autoImplicit false

namespace PNP.BHKK07CDLMNOPSW16SubsetSETHCore

open scoped BigOperators
open Finset
open PNP.IPZSparsificationCore (Lit Clause CNF Assignment clauseHolds cnfHolds Satisfiable IsKCNF)
open PNP.IPZSERFReductionsAndETHSETH
  (ParamProblem TimeModel ExpBound InTime SubExp SETH kSAT expBound_oracle query_bound
   le_mul_of_pow_le add_pow_le_two_pow)
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)

/-! ## Section 1: Ranked Fast Möbius Subset Convolution & Yates Butterfly (`BHKK '07`) -/

/-- Direct subset convolution `(f ★ g)(S) = ∑_{T ⊆ S} f(T) · g(S \ T)` over `Finset (Fin n)`. -/
def subsetConv {n : ℕ} (f g : Finset (Fin n) → ℤ) (S : Finset (Fin n)) : ℤ :=
  ∑ T ∈ S.powerset, f T * g (S \ T)

/-- Unranked covering product `(f ★_c g)(S) = ∑_{A, B ⊆ S, A ∪ B = S} f(A) · g(B)`. -/
def coveringProduct {n : ℕ} (f g : Finset (Fin n) → ℤ) (S : Finset (Fin n)) : ℤ :=
  ∑ A ∈ S.powerset, ∑ B ∈ S.powerset, if A ∪ B = S then f A * g B else 0

/-- Subset zeta transform `ζ(f)(T) = ∑_{A ⊆ T} f(A)`. -/
def zetaTransform {n : ℕ} (f : Finset (Fin n) → ℤ) (T : Finset (Fin n)) : ℤ :=
  ∑ A ∈ T.powerset, f A

/-- Subset Möbius inversion transform `μ(h)(S) = ∑_{T ⊆ S} (-1)^{|S| - |T|} h(T)`. -/
def mobiusTransform {n : ℕ} (h : Finset (Fin n) → ℤ) (S : Finset (Fin n)) : ℤ :=
  ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * h T

/-- Alternating-sign powersum on subsets of a finite set `R`: equals `1` iff `R = ∅`, else `0`. -/
private theorem sum_powerset_neg_one {α : Type} [DecidableEq α] (R : Finset α) :
    (∑ X ∈ R.powerset, (-1 : ℤ) ^ (R.card - X.card)) = if R = ∅ then 1 else 0 := by
  by_cases hR : R = ∅
  · subst hR
    simp
  · simp only [hR, ↓reduceIte]
    have hpos : 0 < R.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hR)
    have hpart :
        (∑ X ∈ R.powerset, (-1 : ℤ) ^ (R.card - X.card)) =
          ∑ k ∈ Finset.range (R.card + 1), (Nat.choose R.card k : ℤ) * (-1 : ℤ) ^ (R.card - k) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
        (fun X hX => Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hX))))]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hcard_eq : (R.powerset.filter (fun X => X.card = k)).card = Nat.choose R.card k := by
        rw [← Finset.powersetCard_eq_filter, Finset.card_powersetCard]
      calc ∑ X ∈ R.powerset.filter (fun X => X.card = k), (-1 : ℤ) ^ (R.card - X.card)
          = ∑ _X ∈ R.powerset.filter (fun X => X.card = k), (-1 : ℤ) ^ (R.card - k) := by
              refine Finset.sum_congr rfl fun X hX => ?_
              rw [(Finset.mem_filter.mp hX).2]
        _ = ((R.powerset.filter (fun X => X.card = k)).card : ℤ) * (-1 : ℤ) ^ (R.card - k) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = (Nat.choose R.card k : ℤ) * (-1 : ℤ) ^ (R.card - k) := by rw [hcard_eq]
    rw [hpart]
    have hbin : (∑ m ∈ Finset.range (R.card + 1),
        (1 : ℤ) ^ m * (-1 : ℤ) ^ (R.card - m) * (Nat.choose R.card m : ℤ)) = 0 := by
      rw [← add_pow (1 : ℤ) (-1 : ℤ) R.card, add_neg_cancel, zero_pow (Nat.ne_of_gt hpos)]
    calc ∑ k ∈ Finset.range (R.card + 1), (Nat.choose R.card k : ℤ) * (-1 : ℤ) ^ (R.card - k)
        = ∑ m ∈ Finset.range (R.card + 1),
            (1 : ℤ) ^ m * (-1 : ℤ) ^ (R.card - m) * (Nat.choose R.card m : ℤ) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [one_pow, one_mul, mul_comm]
      _ = 0 := hbin

/-- **Subset Möbius Inversion (`mobiusTransform_zetaTransform`):**
For every `f : Finset (Fin n) → ℤ` and every `S : Finset (Fin n)`, `μ(ζ(f))(S) = f(S)`. -/
theorem mobiusTransform_zetaTransform {n : ℕ} (f : Finset (Fin n) → ℤ) (S : Finset (Fin n)) :
    mobiusTransform (zetaTransform f) S = f S := by
  unfold mobiusTransform zetaTransform
  simp_rw [Finset.mul_sum]
  have hrewrite :
      (∑ T ∈ S.powerset, ∑ A ∈ T.powerset, (-1 : ℤ) ^ (S.card - T.card) * f A) =
        ∑ T ∈ S.powerset, ∑ A ∈ S.powerset,
          if A ⊆ T then (-1 : ℤ) ^ (S.card - T.card) * f A else 0 := by
    refine Finset.sum_congr rfl fun T hT => ?_
    have hsub : T.powerset ⊆ S.powerset := Finset.powerset_mono.mpr (Finset.mem_powerset.mp hT)
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext A
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun h => ⟨h.trans (Finset.mem_powerset.mp hT), h⟩, fun h => h.2⟩
  rw [hrewrite, Finset.sum_comm]
  have hinner : ∀ A ∈ S.powerset,
      (∑ T ∈ S.powerset, if A ⊆ T then (-1 : ℤ) ^ (S.card - T.card) * f A else 0) =
        if A = S then f S else 0 := by
    intro A hA
    have hAS : A ⊆ S := Finset.mem_powerset.mp hA
    let R := S \ A
    have hbij :
        (∑ T ∈ S.powerset, if A ⊆ T then (-1 : ℤ) ^ (S.card - T.card) * f A else 0) =
          ∑ X ∈ R.powerset, (-1 : ℤ) ^ (R.card - X.card) * f A := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun T _ => T \ A) ?_ ?_ ?_ ?_
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hT.1 Finset.Subset.rfl)
      · intro T₁ hT₁ T₂ hT₂ heq
        rw [Finset.mem_filter] at hT₁ hT₂
        have h1 : A ∪ (T₁ \ A) = T₁ := Finset.union_sdiff_of_subset hT₁.2
        have h2 : A ∪ (T₂ \ A) = T₂ := Finset.union_sdiff_of_subset hT₂.2
        rw [← h1, ← h2, heq]
      · intro X hX
        rw [Finset.mem_powerset] at hX
        have hXsub : X ⊆ S := hX.trans Finset.sdiff_subset
        refine ⟨A ∪ X, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.union_subset hAS hXsub), Finset.subset_union_left⟩, ?_⟩
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hy | hy, hnot⟩
          · exact absurd hy hnot
          · exact hy
        · intro hy
          have hyR : y ∈ R := hX hy
          rw [Finset.mem_sdiff] at hyR
          exact ⟨Or.inr hy, hyR.2⟩
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        have hST : S.card - T.card = R.card - (T \ A).card := by
          have hcR : R.card = S.card - A.card := Finset.card_sdiff_of_subset hAS
          have hcX : (T \ A).card = T.card - A.card := Finset.card_sdiff_of_subset hT.2
          have hAT : A.card ≤ T.card := Finset.card_le_card hT.2
          have hTS : T.card ≤ S.card := Finset.card_le_card hT.1
          rw [hcR, hcX]
          omega
        rw [hST]
    rw [hbij, ← Finset.sum_mul, sum_powerset_neg_one R]
    have hRemp : R = ∅ ↔ A = S := by
      dsimp only [R]
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun h => Finset.Subset.antisymm hAS h, fun h => h ▸ Finset.Subset.rfl⟩
    by_cases heq : A = S
    · simp only [hRemp.mpr heq, heq, ↓reduceIte, one_mul]
    · simp only [mt hRemp.mp heq, heq, ↓reduceIte, zero_mul]
  calc ∑ A ∈ S.powerset, ∑ T ∈ S.powerset,
        (if A ⊆ T then (-1 : ℤ) ^ (S.card - T.card) * f A else 0)
      = ∑ A ∈ S.powerset, if A = S then f S else 0 := Finset.sum_congr rfl hinner
    _ = f S := by simp [Finset.mem_powerset]

/-- **Zeta-Product Identity for Unranked Covering Product (`zetaTransform_coveringProduct`):**
For every `f, g : Finset (Fin n) → ℤ` and every `T : Finset (Fin n)`,
`ζ(f ★_c g)(T) = ζ(f)(T) · ζ(g)(T)`. -/
theorem zetaTransform_coveringProduct {n : ℕ} (f g : Finset (Fin n) → ℤ) (T : Finset (Fin n)) :
    zetaTransform (coveringProduct f g) T = zetaTransform f T * zetaTransform g T := by
  unfold zetaTransform coveringProduct
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hinner : ∀ U ∈ T.powerset,
      (∑ A ∈ U.powerset, ∑ B ∈ U.powerset, if A ∪ B = U then f A * g B else 0) =
        ∑ A ∈ T.powerset, ∑ B ∈ T.powerset, if A ∪ B = U then f A * g B else 0 := by
    intro U hU
    have hUT : U ⊆ T := Finset.mem_powerset.mp hU
    have hsub : U.powerset ⊆ T.powerset := Finset.powerset_mono.mpr hUT
    calc (∑ A ∈ U.powerset, ∑ B ∈ U.powerset, if A ∪ B = U then f A * g B else 0)
        = ∑ A ∈ U.powerset, ∑ B ∈ T.powerset, if A ∪ B = U then f A * g B else 0 := by
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [← Finset.sum_sdiff hsub]
            have hzero :
                (∑ B ∈ T.powerset \ U.powerset, if A ∪ B = U then f A * g B else 0) = 0 := by
              refine Finset.sum_eq_zero fun B hB => ?_
              rw [Finset.mem_sdiff, Finset.mem_powerset, Finset.mem_powerset] at hB
              have hne : A ∪ B ≠ U := fun heq => hB.2 (heq ▸ Finset.subset_union_right)
              simp only [hne, ↓reduceIte]
            rw [hzero, zero_add]
      _ = ∑ A ∈ T.powerset, ∑ B ∈ T.powerset, if A ∪ B = U then f A * g B else 0 := by
            rw [← Finset.sum_sdiff hsub]
            have hzero :
                (∑ A ∈ T.powerset \ U.powerset, ∑ B ∈ T.powerset,
                  if A ∪ B = U then f A * g B else 0) = 0 := by
              refine Finset.sum_eq_zero fun A hA => Finset.sum_eq_zero fun B _ => ?_
              rw [Finset.mem_sdiff, Finset.mem_powerset, Finset.mem_powerset] at hA
              have hne : A ∪ B ≠ U := fun heq => hA.2 (heq ▸ Finset.subset_union_left)
              simp only [hne, ↓reduceIte]
            rw [hzero, zero_add]
  calc ∑ U ∈ T.powerset, ∑ A ∈ U.powerset, ∑ B ∈ U.powerset,
        (if A ∪ B = U then f A * g B else 0)
      = ∑ U ∈ T.powerset, ∑ A ∈ T.powerset, ∑ B ∈ T.powerset,
          if A ∪ B = U then f A * g B else 0 := Finset.sum_congr rfl hinner
    _ = ∑ A ∈ T.powerset, ∑ U ∈ T.powerset, ∑ B ∈ T.powerset,
          if A ∪ B = U then f A * g B else 0 := Finset.sum_comm
    _ = ∑ A ∈ T.powerset, ∑ B ∈ T.powerset, ∑ U ∈ T.powerset,
          if A ∪ B = U then f A * g B else 0 := by
        refine Finset.sum_congr rfl fun A _ => Finset.sum_comm
    _ = ∑ A ∈ T.powerset, ∑ B ∈ T.powerset, f A * g B := by
        refine Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun B hB => ?_
        have hAB : A ∪ B ∈ T.powerset :=
          Finset.mem_powerset.mpr
            (Finset.union_subset (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB))
        simp [hAB]

/-- Cardinality-ranked slice `f_k(A) = f(A)` when `|A| = k`, and `0` otherwise. -/
def rankedSlice {n : ℕ} (f : Finset (Fin n) → ℤ) (k : ℕ) (A : Finset (Fin n)) : ℤ :=
  if A.card = k then f A else 0

/-- Ranked pointwise product in the zeta domain at rank `k`:
`ĥ[k](T) = ∑_{i=0}^k ζ(f_i)(T) · ζ(g_{k - i})(T)`. -/
def rankedConvPointwise {n : ℕ} (f g : Finset (Fin n) → ℤ) (k : ℕ) (T : Finset (Fin n)) : ℤ :=
  ∑ i ∈ Finset.range (k + 1),
    zetaTransform (rankedSlice f i) T * zetaTransform (rankedSlice g (k - i)) T

/-- Ranked fast Möbius subset convolution evaluating `μ(ĥ[|S|])(S)`. -/
def rankedFastSubsetConv {n : ℕ} (f g : Finset (Fin n) → ℤ) (S : Finset (Fin n)) : ℤ :=
  mobiusTransform (rankedConvPointwise f g S.card) S

/-- Cardinality filtering identity: when `A ∪ B = S`, `|A| = i`, and `|B| = |S| - i` (`i ≤ |S|`),
`A` and `B` are forced to be disjoint with `B = S \ A`. -/
theorem coveringProduct_rankedSlice_eq {n : ℕ} (f g : Finset (Fin n) → ℤ)
    (S : Finset (Fin n)) {i : ℕ} (hi : i ≤ S.card) :
    coveringProduct (rankedSlice f i) (rankedSlice g (S.card - i)) S =
      ∑ A ∈ S.powerset, if A.card = i then f A * g (S \ A) else 0 := by
  unfold coveringProduct rankedSlice
  refine Finset.sum_congr rfl fun A hA => ?_
  by_cases hAi : A.card = i
  · have hSA : (S \ A).card = S.card - i := by
      rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hA), hAi]
    have hSA_mem : S \ A ∈ S.powerset := Finset.mem_powerset.mpr Finset.sdiff_subset
    have huniq : ∀ B ∈ S.powerset,
        (if A ∪ B = S then
          (if A.card = i then f A else 0) * (if B.card = S.card - i then g B else 0)
        else 0) = if B = S \ A then f A * g (S \ A) else 0 := by
      intro B _
      by_cases hB : B = S \ A
      · subst hB
        have hAS : A ⊆ S := Finset.mem_powerset.mp hA
        simp only [Finset.union_sdiff_of_subset hAS, hAi, hSA, ↓reduceIte]
      · by_cases hU : A ∪ B = S
        · by_cases hBc : B.card = S.card - i
          · exfalso
            have hsum := Finset.card_union_add_card_inter A B
            rw [hU, hAi, hBc] at hsum
            have hinter : (A ∩ B).card = 0 := by omega
            have hdisj : Disjoint A B :=
              Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter)
            apply hB
            calc B = (A ∪ B) \ A := (Finset.union_sdiff_cancel_left hdisj).symm
              _ = S \ A := by rw [hU]
          · simp only [hU, hB, hAi, hBc, ↓reduceIte, mul_zero]
        · simp only [hU, hB, ↓reduceIte]
    rw [Finset.sum_congr rfl huniq]
    simp [hAi, hSA_mem]
  · simp only [hAi, ↓reduceIte]
    refine Finset.sum_eq_zero fun B _ => ?_
    simp only [zero_mul, ite_self]

/-- **BHKK '07 Ranked Subset Convolution Theorem (`rankedFastSubsetConv_eq_subsetConv`):**
For every `f, g : Finset (Fin n) → ℤ` and every `S : Finset (Fin n)`,
`rankedFastSubsetConv f g S = subsetConv f g S`. -/
theorem rankedFastSubsetConv_eq_subsetConv {n : ℕ} (f g : Finset (Fin n) → ℤ)
    (S : Finset (Fin n)) :
    rankedFastSubsetConv f g S = subsetConv f g S := by
  unfold rankedFastSubsetConv rankedConvPointwise
  have hlin :
      mobiusTransform (fun T => ∑ i ∈ Finset.range (S.card + 1),
        zetaTransform (rankedSlice f i) T * zetaTransform (rankedSlice g (S.card - i)) T) S =
      ∑ i ∈ Finset.range (S.card + 1),
        mobiusTransform (fun T =>
          zetaTransform (rankedSlice f i) T * zetaTransform (rankedSlice g (S.card - i)) T) S := by
    unfold mobiusTransform
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hlin]
  have hterm : ∀ i ∈ Finset.range (S.card + 1),
      mobiusTransform (fun T =>
        zetaTransform (rankedSlice f i) T * zetaTransform (rankedSlice g (S.card - i)) T) S =
      ∑ A ∈ S.powerset, if A.card = i then f A * g (S \ A) else 0 := by
    intro i hi
    have hi_le : i ≤ S.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hfun : (fun T => zetaTransform (rankedSlice f i) T *
        zetaTransform (rankedSlice g (S.card - i)) T) =
        zetaTransform (coveringProduct (rankedSlice f i) (rankedSlice g (S.card - i))) := by
      funext T
      exact (zetaTransform_coveringProduct _ _ T).symm
    rw [hfun, mobiusTransform_zetaTransform, coveringProduct_rankedSlice_eq f g S hi_le]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  unfold subsetConv
  refine Finset.sum_congr rfl fun A hA => ?_
  have hAc : A.card ∈ Finset.range (S.card + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hA)))
  simp [hAc]

/-- Computable Yates butterfly zeta transform on a dense array `List ℤ` of length `2 ^ n`. -/
def yatesZeta : ℕ → List ℤ → List ℤ
  | 0, v => [v.headD 0]
  | n + 1, v =>
      let half := 2 ^ n
      let zLo := yatesZeta n (v.take half)
      let zHi := yatesZeta n (v.drop half)
      zLo ++ List.zipWith (· + ·) zLo zHi

/-- Computable Yates butterfly Möbius inverse on a dense array `List ℤ` of length `2 ^ n`. -/
def yatesMobius : ℕ → List ℤ → List ℤ
  | 0, v => [v.headD 0]
  | n + 1, v =>
      let half := 2 ^ n
      let mLo := yatesMobius n (v.take half)
      let mHi := yatesMobius n (v.drop half)
      mLo ++ List.zipWith (fun a b => b - a) mLo mHi

/-- Output length invariant `(yatesZeta n v).length = 2 ^ n`. -/
theorem yatesZeta_length : ∀ (n : ℕ) (v : List ℤ), (yatesZeta n v).length = 2 ^ n
  | 0, _ => rfl
  | n + 1, v => by
      have hlo := yatesZeta_length n (v.take (2 ^ n))
      have hhi := yatesZeta_length n (v.drop (2 ^ n))
      simp only [yatesZeta, List.length_append, List.length_zipWith, hlo, hhi, Nat.min_self,
        Nat.pow_succ, Nat.mul_two]

/-- Output length invariant `(yatesMobius n v).length = 2 ^ n`. -/
theorem yatesMobius_length : ∀ (n : ℕ) (v : List ℤ), (yatesMobius n v).length = 2 ^ n
  | 0, _ => rfl
  | n + 1, v => by
      have hlo := yatesMobius_length n (v.take (2 ^ n))
      have hhi := yatesMobius_length n (v.drop (2 ^ n))
      simp only [yatesMobius, List.length_append, List.length_zipWith, hlo, hhi, Nat.min_self,
        Nat.pow_succ, Nat.mul_two]

private theorem zipWith_append_eq {α β : Type} (f : α → α → β)
    {a₁ a₂ b₁ b₂ : List α} (ha : a₁.length = b₁.length) :
    List.zipWith f (a₁ ++ a₂) (b₁ ++ b₂) = List.zipWith f a₁ b₁ ++ List.zipWith f a₂ b₂ := by
  induction a₁ generalizing b₁ with
  | nil =>
      cases b₁ with
      | nil => rfl
      | cons _ _ => simp at ha
  | cons x xs ih =>
      cases b₁ with
      | nil => simp at ha
      | cons y ys =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at ha
          simp only [List.cons_append, List.zipWith_cons_cons, ih ha]

private theorem zipWith_quad {α : Type} (f g : α → α → α)
    (hcomm : ∀ a b c d, g (f a b) (f c d) = f (g a c) (g b d)) :
    ∀ (u₁ u₂ v₁ v₂ : List α),
      u₁.length = u₂.length → u₁.length = v₁.length → u₁.length = v₂.length →
      List.zipWith g (List.zipWith f u₁ u₂) (List.zipWith f v₁ v₂) =
        List.zipWith f (List.zipWith g u₁ v₁) (List.zipWith g u₂ v₂)
  | [], [], [], [], _, _, _ => rfl
  | a :: u₁, b :: u₂, c :: v₁, d :: v₂, h1, h2, h3 => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2 h3
      simp only [List.zipWith_cons_cons, hcomm a b c d,
        zipWith_quad f g hcomm u₁ u₂ v₁ v₂ h1 h2 h3]
  | [], _ :: _, _, _, h1, _, _ => by simp at h1
  | _ :: _, [], _, _, h1, _, _ => by simp at h1
  | [], [], _ :: _, _, _, h2, _ => by simp at h2
  | _ :: _, _ :: _, [], _, _, h2, _ => by simp at h2
  | [], [], [], _ :: _, _, _, h3 => by simp at h3
  | _ :: _, _ :: _, _ :: _, [], _, _, h3 => by simp at h3

/-- Helper: `yatesMobius` distributes over pointwise list subtraction `fun a b => b - a`. -/
private theorem yatesMobius_zipWith_sub : ∀ (n : ℕ) (u v : List ℤ),
    u.length = 2 ^ n → v.length = 2 ^ n →
    yatesMobius n (List.zipWith (fun a b => b - a) u v) =
      List.zipWith (fun a b => b - a) (yatesMobius n u) (yatesMobius n v)
  | 0, u, v, hu, hv => by
      rcases u with _ | ⟨a, _ | _⟩ <;> rcases v with _ | ⟨b, _ | _⟩ <;>
        simp at hu hv ⊢
      rfl
  | n + 1, u, v, hu, hv => by
      have hu_lo : (u.take (2 ^ n)).length = 2 ^ n := by
        rw [List.length_take, hu, Nat.pow_succ, Nat.mul_two]; omega
      have hu_hi : (u.drop (2 ^ n)).length = 2 ^ n := by
        rw [List.length_drop, hu, Nat.pow_succ, Nat.mul_two]; omega
      have hv_lo : (v.take (2 ^ n)).length = 2 ^ n := by
        rw [List.length_take, hv, Nat.pow_succ, Nat.mul_two]; omega
      have hv_hi : (v.drop (2 ^ n)).length = 2 ^ n := by
        rw [List.length_drop, hv, Nat.pow_succ, Nat.mul_two]; omega
      have htake : (List.zipWith (fun a b => b - a) u v).take (2 ^ n) =
          List.zipWith (fun a b => b - a) (u.take (2 ^ n)) (v.take (2 ^ n)) := by
        apply List.ext_getElem
        · simp [hu, hv, Nat.pow_succ, Nat.mul_two]
        · intro i _ _
          simp [List.getElem_take, List.getElem_zipWith]
      have hdrop : (List.zipWith (fun a b => b - a) u v).drop (2 ^ n) =
          List.zipWith (fun a b => b - a) (u.drop (2 ^ n)) (v.drop (2 ^ n)) := by
        apply List.ext_getElem
        · simp [hu, hv, Nat.pow_succ, Nat.mul_two]
        · intro i _ _
          simp [List.getElem_drop, List.getElem_zipWith]
      dsimp only [yatesMobius]
      rw [htake, hdrop, yatesMobius_zipWith_sub n _ _ hu_lo hv_lo,
        yatesMobius_zipWith_sub n _ _ hu_hi hv_hi]
      let u1 := yatesMobius n (u.take (2 ^ n))
      let u2 := yatesMobius n (u.drop (2 ^ n))
      let v1 := yatesMobius n (v.take (2 ^ n))
      let v2 := yatesMobius n (v.drop (2 ^ n))
      have hlen_u1 : u1.length = 2 ^ n := yatesMobius_length n _
      have hlen_u2 : u2.length = 2 ^ n := yatesMobius_length n _
      have hlen_v1 : v1.length = 2 ^ n := yatesMobius_length n _
      have hlen_v2 : v2.length = 2 ^ n := yatesMobius_length n _
      change List.zipWith (fun a b => b - a) u1 v1 ++
          List.zipWith (fun a b => b - a)
            (List.zipWith (fun a b => b - a) u1 v1)
            (List.zipWith (fun a b => b - a) u2 v2) =
        List.zipWith (fun a b => b - a)
          (u1 ++ List.zipWith (fun a b => b - a) u1 u2)
          (v1 ++ List.zipWith (fun a b => b - a) v1 v2)
      rw [zipWith_append_eq _ (by rw [hlen_u1, hlen_v1])]
      congr 1
      exact zipWith_quad (fun a b : ℤ => b - a) (fun a b : ℤ => b - a)
        (fun a b c d => by ring) u1 v1 u2 v2
        (by rw [hlen_u1, hlen_v1]) (by rw [hlen_u1, hlen_u2]) (by rw [hlen_u1, hlen_v2])

/-- **Computable Yates Butterfly Exact Inverse (`yatesMobius_yatesZeta`):**
For every `v : List ℤ` of length `2 ^ n`, `yatesMobius n (yatesZeta n v) = v`. -/
theorem yatesMobius_yatesZeta : ∀ (n : ℕ) (v : List ℤ),
    v.length = 2 ^ n → yatesMobius n (yatesZeta n v) = v
  | 0, v, hv => by rcases v with _ | ⟨a, _ | _⟩ <;> simp at hv ⊢; rfl
  | n + 1, v, hv => by
      have hlo_len : (v.take (2 ^ n)).length = 2 ^ n := by
        rw [List.length_take, hv, Nat.pow_succ, Nat.mul_two]; omega
      have hhi_len : (v.drop (2 ^ n)).length = 2 ^ n := by
        rw [List.length_drop, hv, Nat.pow_succ, Nat.mul_two]; omega
      let zLo := yatesZeta n (v.take (2 ^ n))
      let zHi := yatesZeta n (v.drop (2 ^ n))
      have hzlo_len : zLo.length = 2 ^ n := yatesZeta_length n _
      have hzhi_len : zHi.length = 2 ^ n := yatesZeta_length n _
      have htake_z : (yatesZeta (n + 1) v).take (2 ^ n) = zLo := by
        change (zLo ++ List.zipWith (· + ·) zLo zHi).take (2 ^ n) = zLo
        rw [List.take_append, hzlo_len, Nat.sub_self, List.take_zero, List.append_nil,
          List.take_of_length_le hzlo_len.le]
      have hdrop_z : (yatesZeta (n + 1) v).drop (2 ^ n) = List.zipWith (· + ·) zLo zHi := by
        change (zLo ++ List.zipWith (· + ·) zLo zHi).drop (2 ^ n) = List.zipWith (· + ·) zLo zHi
        rw [List.drop_append, hzlo_len, Nat.sub_self, List.drop_of_length_le hzlo_len.le,
          List.nil_append, List.drop_zero]
      dsimp only [yatesMobius]
      rw [htake_z, hdrop_z]
      have ih_lo : yatesMobius n zLo = v.take (2 ^ n) := yatesMobius_yatesZeta n _ hlo_len
      have ih_hi : yatesMobius n zHi = v.drop (2 ^ n) := yatesMobius_yatesZeta n _ hhi_len
      have hadd_eq : yatesMobius n (List.zipWith (· + ·) zLo zHi) =
          List.zipWith (· + ·) (yatesMobius n zLo) (yatesMobius n zHi) := by
        have hmob_add : ∀ (k : ℕ) (x y : List ℤ), x.length = 2 ^ k → y.length = 2 ^ k →
            yatesMobius k (List.zipWith (· + ·) x y) =
              List.zipWith (· + ·) (yatesMobius k x) (yatesMobius k y) := by
          intro k
          induction k with
          | zero =>
              intro x y hx hy
              rcases x with _ | ⟨a, _ | _⟩ <;> rcases y with _ | ⟨b, _ | _⟩ <;>
                simp at hx hy ⊢
              rfl
          | succ k ihk =>
              intro x y hx hy
              have hx1 : (x.take (2 ^ k)).length = 2 ^ k := by
                rw [List.length_take, hx, Nat.pow_succ, Nat.mul_two]; omega
              have hx2 : (x.drop (2 ^ k)).length = 2 ^ k := by
                rw [List.length_drop, hx, Nat.pow_succ, Nat.mul_two]; omega
              have hy1 : (y.take (2 ^ k)).length = 2 ^ k := by
                rw [List.length_take, hy, Nat.pow_succ, Nat.mul_two]; omega
              have hy2 : (y.drop (2 ^ k)).length = 2 ^ k := by
                rw [List.length_drop, hy, Nat.pow_succ, Nat.mul_two]; omega
              have ht : (List.zipWith (· + ·) x y).take (2 ^ k) =
                  List.zipWith (· + ·) (x.take (2 ^ k)) (y.take (2 ^ k)) := by
                apply List.ext_getElem
                · simp [hx, hy, Nat.pow_succ, Nat.mul_two]
                · intro i _ _; simp [List.getElem_take, List.getElem_zipWith]
              have hd : (List.zipWith (· + ·) x y).drop (2 ^ k) =
                  List.zipWith (· + ·) (x.drop (2 ^ k)) (y.drop (2 ^ k)) := by
                apply List.ext_getElem
                · simp [hx, hy, Nat.pow_succ, Nat.mul_two]
                · intro i _ _; simp [List.getElem_drop, List.getElem_zipWith]
              dsimp only [yatesMobius]
              rw [ht, hd, ihk _ _ hx1 hy1, ihk _ _ hx2 hy2]
              let x1 := yatesMobius k (x.take (2 ^ k))
              let x2 := yatesMobius k (x.drop (2 ^ k))
              let y1 := yatesMobius k (y.take (2 ^ k))
              let y2 := yatesMobius k (y.drop (2 ^ k))
              have hlx1 : x1.length = 2 ^ k := yatesMobius_length k _
              have hlx2 : x2.length = 2 ^ k := yatesMobius_length k _
              have hly1 : y1.length = 2 ^ k := yatesMobius_length k _
              have hly2 : y2.length = 2 ^ k := yatesMobius_length k _
              change List.zipWith (· + ·) x1 y1 ++
                  List.zipWith (fun a b => b - a)
                    (List.zipWith (· + ·) x1 y1)
                    (List.zipWith (· + ·) x2 y2) =
                List.zipWith (· + ·)
                  (x1 ++ List.zipWith (fun a b => b - a) x1 x2)
                  (y1 ++ List.zipWith (fun a b => b - a) y1 y2)
              rw [zipWith_append_eq _ (by rw [hlx1, hly1])]
              congr 1
              exact (zipWith_quad (fun a b : ℤ => b - a) (fun a b : ℤ => a + b)
                (fun a b c d => by ring) x1 x2 y1 y2
                (by rw [hlx1, hlx2]) (by rw [hlx1, hly1]) (by rw [hlx1, hly2])).symm
        exact hmob_add n zLo zHi hzlo_len hzhi_len
      rw [hadd_eq, ih_lo, ih_hi]
      have hsub_cancel :
          List.zipWith (fun a b => b - a) (v.take (2 ^ n))
            (List.zipWith (· + ·) (v.take (2 ^ n)) (v.drop (2 ^ n))) =
          v.drop (2 ^ n) := by
        apply List.ext_getElem
        · simp [hlo_len, hhi_len]
        · intro i _ _
          simp [List.getElem_zipWith]
      rw [hsub_cancel, List.take_append_drop]

/-- Exact butterfly addition count `yatesAddCount n = n * 2 ^ (n - 1)` for `yatesZeta`. -/
def yatesAddCount (n : ℕ) : ℕ := n * 2 ^ (n - 1)

/-- Ranked fast subset convolution arithmetic cost (`O(n^2 2^n)`): `(n + 1)` ranked zeta
transforms for `f`, `(n + 1)` for `g`, `(n + 1)^2` pointwise convolutions, and `(n + 1)` ranked
Möbius transforms. -/
def rankedSubsetConvOps (n : ℕ) : ℕ :=
  3 * (n + 1) * yatesAddCount n + (n + 1) * (n + 1) * 2 ^ n

/-- Naive subset-enumeration convolution cost `∑_{S ⊆ U} ∑_{T ⊆ S} 1 = 3 ^ n`. -/
def unrankedSubsetConvOps (n : ℕ) : ℕ := 3 ^ n

/-- Pure-kernel `decide` separation at `n = 6` contrasting unranked `3 ^ 6 = 729` covering-product
states against `2 ^ 6 = 64` Boolean hypercube states (`cslib-frontier` `CoveringProduct.lean`). -/
theorem unrankedCoveringContrast_decide :
    unrankedSubsetConvOps 6 = 729 ∧ 2 ^ 6 = 64 ∧ unrankedSubsetConvOps 6 ≠ 2 ^ 6 := by
  decide

/-- For `n ≥ 18`, `rankedSubsetConvOps n < unrankedSubsetConvOps n` (`O(n^2 2^n) < 3^n`). -/
theorem rankedSubsetConvOps_lt_unranked {n : ℕ} (hn : 18 ≤ n) :
    rankedSubsetConvOps n < unrankedSubsetConvOps n := by
  have hle : rankedSubsetConvOps n ≤ (3 * (n + 1) * n + (n + 1) ^ 2) * 2 ^ n := by
    unfold rankedSubsetConvOps yatesAddCount
    have hpow : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (Nat.sub_le n 1)
    have h1 : 3 * (n + 1) * (n * 2 ^ (n - 1)) ≤ 3 * (n + 1) * (n * 2 ^ n) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
    nlinarith
  have hexp : ∀ k : ℕ, 18 ≤ k → (3 * (k + 1) * k + (k + 1) ^ 2) * 2 ^ k < 3 ^ k := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => decide
    | succ m ih =>
        have ih' := ih (by omega)
        set t := m + 18
        have hstep : 3 * (t + 2) * (t + 1) + (t + 2) ^ 2 ≤
            2 * (3 * (t + 1) * t + (t + 1) ^ 2) := by
          have ht : 18 ≤ t := by omega
          nlinarith
        have hpoly : 0 ≤ (3 * (t + 1) * t + (t + 1) ^ 2) := by omega
        have h4_le_3 : (3 * (t + 2) * (t + 1) + (t + 2) ^ 2) * 2 ^ (t + 1) ≤
            4 * ((3 * (t + 1) * t + (t + 1) ^ 2) * 2 ^ t) := by
          calc (3 * (t + 2) * (t + 1) + (t + 2) ^ 2) * 2 ^ (t + 1)
              = (3 * (t + 2) * (t + 1) + (t + 2) ^ 2) * (2 * 2 ^ t) := by
                  rw [Nat.pow_succ 2 t, mul_comm (2 ^ t) 2]
            _ ≤ (2 * (3 * (t + 1) * t + (t + 1) ^ 2)) * (2 * 2 ^ t) :=
                  Nat.mul_le_mul_right _ hstep
            _ = 4 * ((3 * (t + 1) * t + (t + 1) ^ 2) * 2 ^ t) := by ring
        have hstep2 : 2 * (3 * (t + 2) * (t + 1) + (t + 2) ^ 2) ≤
            3 * (3 * (t + 1) * t + (t + 1) ^ 2) := by
          have ht : 18 ≤ t := by omega
          nlinarith
        have h3 : (3 * (t + 2) * (t + 1) + (t + 2) ^ 2) * 2 ^ (t + 1) < 3 * 3 ^ t := by
          calc (3 * (t + 2) * (t + 1) + (t + 2) ^ 2) * 2 ^ (t + 1)
              = (2 * (3 * (t + 2) * (t + 1) + (t + 2) ^ 2)) * 2 ^ t := by
                  rw [Nat.pow_succ 2 t]; ring
            _ ≤ (3 * (3 * (t + 1) * t + (t + 1) ^ 2)) * 2 ^ t :=
                  Nat.mul_le_mul_right _ hstep2
            _ = 3 * ((3 * (t + 1) * t + (t + 1) ^ 2) * 2 ^ t) := by ring
            _ < 3 * 3 ^ t := Nat.mul_lt_mul_of_pos_left ih' (by omega)
        calc (3 * (m + 1 + 18 + 1) * (m + 1 + 18) + (m + 1 + 18 + 1) ^ 2) * 2 ^ (m + 1 + 18)
            = (3 * (t + 2) * (t + 1) + (t + 2) ^ 2) * 2 ^ (t + 1) := by
                rw [show m + 1 + 18 = t + 1 by omega]
          _ < 3 * 3 ^ t := h3
          _ = 3 ^ (m + 1 + 18) := by
                rw [show m + 1 + 18 = t + 1 by omega, Nat.pow_succ 3 t]; ring
  exact lt_of_le_of_lt hle (hexp n hn)

/-! ## Section 2: Min-Sum Semiring Embedding (`β = 2^n + 1`), Overflow Trap, & Steiner Tree -/

/-- Option addition over `ℕ ∪ {+∞}` (`none` represents `+∞`). -/
def optAdd : Option ℕ → Option ℕ → Option ℕ
  | some a, some b => some (a + b)
  | _, _ => none

/-- Option minimum over `ℕ ∪ {+∞}` (`none` represents `+∞`). -/
def optMin : Option ℕ → Option ℕ → Option ℕ
  | none, y => y
  | x, none => x
  | some a, some b => some (min a b)

/-- `optMin` is commutative. -/
instance : Std.Commutative optMin where
  comm a b := by
    rcases a with _ | a <;> rcases b with _ | b <;> simp [optMin, min_comm]

/-- `optMin` is associative. -/
instance : Std.Associative optMin where
  assoc a b c := by
    rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;>
      simp [optMin, min_assoc]

/-- Direct min-sum subset convolution `(f ★_{min} g)(S) = min_{T ⊆ S} (f(T) + g(S \ T))`. -/
def minSumConv {n : ℕ} (f g : Finset (Fin n) → Option ℕ) (S : Finset (Fin n)) : Option ℕ :=
  S.powerset.fold optMin none (fun T => optAdd (f T) (g (S \ T)))

/-- Base-`β` ring embedding `none ↦ 0`, `some w ↦ β ^ w` for min-sum subset convolution. -/
def embedWeight (β : ℕ) : Option ℕ → ℤ
  | none => 0
  | some w => (β : ℤ) ^ w

/-- Natural-number base-`β` weight `none ↦ 0`, `some w ↦ β ^ w`. -/
def embedWeightNat (β : ℕ) : Option ℕ → ℕ
  | none => 0
  | some w => β ^ w

/-- Structurally recursive fuel helper for base-`β` valuation. -/
def natValuationFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, β, x =>
      if x = 0 ∨ β ≤ 1 then 0
      else if x % β = 0 then 1 + natValuationFuel fuel β (x / β)
      else 0

/-- Computable base-`β` valuation `v_β(x)`: exponent of highest power of `β` dividing `x > 0`. -/
def natValuation (β x : ℕ) : ℕ := natValuationFuel x β x

private theorem natValuationFuel_eq :
    ∀ (x fuel₁ fuel₂ β : ℕ), x ≤ fuel₁ → x ≤ fuel₂ →
      natValuationFuel fuel₁ β x = natValuationFuel fuel₂ β x := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
      intro fuel₁ fuel₂ β h1 h2
      rcases x with _ | x'
      · cases fuel₁ <;> cases fuel₂ <;> simp [natValuationFuel]
      · obtain ⟨f₁, rfl⟩ : ∃ f₁, fuel₁ = f₁ + 1 := ⟨fuel₁ - 1, by omega⟩
        obtain ⟨f₂, rfl⟩ : ∃ f₂, fuel₂ = f₂ + 1 := ⟨fuel₂ - 1, by omega⟩
        simp only [natValuationFuel, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or]
        by_cases hβ : β ≤ 1
        · simp [hβ]
        · simp only [hβ, ↓reduceIte]
          by_cases hmod : (x' + 1) % β = 0
          · simp only [hmod, ↓reduceIte]
            have hlt : (x' + 1) / β < x' + 1 := Nat.div_lt_self (by omega) (by omega)
            have hle1 : (x' + 1) / β ≤ f₁ := by omega
            have hle2 : (x' + 1) / β ≤ f₂ := by omega
            rw [ih _ hlt f₁ f₂ β hle1 hle2]
          · simp [hmod]

/-- `natValuation β (β * y) = 1 + natValuation β y` for `β ≥ 2` and `y > 0`. -/
theorem natValuation_mul_base {β y : ℕ} (hβ : 2 ≤ β) (hy : 0 < y) :
    natValuation β (β * y) = 1 + natValuation β y := by
  have hpos : 0 < β * y := Nat.mul_pos (by omega) hy
  obtain ⟨f, hf⟩ : ∃ f, β * y = f + 1 := ⟨β * y - 1, by omega⟩
  have hy_le : y ≤ f := by
    have : 2 * y ≤ β * y := Nat.mul_le_mul_right y hβ
    omega
  unfold natValuation
  conv_lhs => rw [hf, natValuationFuel]
  have hne : f + 1 ≠ 0 := by omega
  have hmod : (f + 1) % β = 0 := by rw [← hf]; exact Nat.mul_mod_right β y
  have hdiv : (f + 1) / β = y := by rw [← hf]; exact Nat.mul_div_right y (by omega)
  simp only [hne, false_or, show ¬(β ≤ 1) by omega, ↓reduceIte, hmod, hdiv]
  rw [natValuationFuel_eq y f y β hy_le (le_refl y)]

/-- `natValuation β (β ^ m * q) = m` whenever `β ≥ 2`, `0 < q`, and `q % β ≠ 0`. -/
theorem natValuation_pow_mul {β m q : ℕ} (hβ : 2 ≤ β) (hq_pos : 0 < q) (hq_mod : q % β ≠ 0) :
    natValuation β (β ^ m * q) = m := by
  induction m with
  | zero =>
      simp only [pow_zero, one_mul]
      obtain ⟨f, hf⟩ : ∃ f, q = f + 1 := ⟨q - 1, by omega⟩
      unfold natValuation
      rw [hf, natValuationFuel]
      simp [show ¬(β ≤ 1) by omega, ← hf, hq_mod]
  | succ m ih =>
      have hpos : 0 < β ^ m * q := Nat.mul_pos (Nat.pow_pos (by omega)) hq_pos
      rw [pow_succ', mul_assoc, natValuation_mul_base hβ hpos, ih]
      omega

/-- Exact count of subsets `T ⊆ S` attaining finite combined sum `w`. -/
def minSumCountAt {n : ℕ} (f g : Finset (Fin n) → Option ℕ) (S : Finset (Fin n)) (w : ℕ) : ℕ :=
  (S.powerset.filter fun T => optAdd (f T) (g (S \ T)) = some w).card

/-- Characterization of `fold optMin` over a `Finset`: returns `none` iff every element maps to
`none`, and `some m` iff `m` is attained by at least one element and lower-bounds all others. -/
private theorem fold_optMin_spec {α : Type} (s : Finset α) (h : α → Option ℕ) :
    (s.fold optMin none h = none ↔ ∀ a ∈ s, h a = none) ∧
    (∀ m : ℕ, s.fold optMin none h = some m ↔
      (∃ a ∈ s, h a = some m) ∧ (∀ a ∈ s, ∀ w : ℕ, h a = some w → m ≤ w)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.fold_insert ha]
      have hnone :
          (optMin (h a) (s.fold optMin none h) = none ↔ ∀ b ∈ insert a s, h b = none) := by
        constructor
        · intro hopt b hb
          cases hfa : h a <;> cases hfs : s.fold optMin none h <;>
            simp only [hfa, hfs, optMin] at hopt <;> try cases hopt
          rcases Finset.mem_insert.mp hb with rfl | hbs
          · exact hfa
          · exact ih.1.mp hfs b hbs
        · intro hall
          have hfa : h a = none := hall a (Finset.mem_insert_self a s)
          have hfs : s.fold optMin none h = none :=
            ih.1.mpr fun b hbs => hall b (Finset.mem_insert_of_mem hbs)
          simp [hfa, hfs, optMin]
      refine ⟨hnone, fun m => ?_⟩
      cases hfa : h a with
      | none =>
          simp only [optMin]
          rw [ih.2 m]
          constructor
          · rintro ⟨⟨b, hb, hbm⟩, hall⟩
            refine ⟨⟨b, Finset.mem_insert_of_mem hb, hbm⟩, fun c hc w hcw => ?_⟩
            rcases Finset.mem_insert.mp hc with rfl | hcs
            · rw [hfa] at hcw; cases hcw
            · exact hall c hcs w hcw
          · rintro ⟨⟨b, hb, hbm⟩, hall⟩
            rcases Finset.mem_insert.mp hb with rfl | hbs
            · rw [hfa] at hbm; cases hbm
            · exact ⟨⟨b, hbs, hbm⟩, fun c hc w hcw => hall c (Finset.mem_insert_of_mem hc) w hcw⟩
      | some w0 =>
          cases hfs : s.fold optMin none h with
          | none =>
              have hall_none := ih.1.mp hfs
              simp only [optMin, Option.some.injEq]
              constructor
              · rintro rfl
                refine ⟨⟨a, Finset.mem_insert_self a s, hfa⟩, fun c hc w hcw => ?_⟩
                rcases Finset.mem_insert.mp hc with rfl | hcs
                · rw [hfa] at hcw; cases hcw; exact le_refl _
                · rw [hall_none c hcs] at hcw; cases hcw
              · rintro ⟨⟨b, hb, hbm⟩, _⟩
                rcases Finset.mem_insert.mp hb with rfl | hbs
                · rw [hfa] at hbm; cases hbm; rfl
                · rw [hall_none b hbs] at hbm; cases hbm
          | some m0 =>
              obtain ⟨⟨b0, hb0, hm0⟩, hall0⟩ := (ih.2 m0).mp hfs
              simp only [optMin, Option.some.injEq]
              constructor
              · intro hmin
                subst hmin
                constructor
                · by_cases hle : w0 ≤ m0
                  · rw [min_eq_left hle]
                    exact ⟨a, Finset.mem_insert_self a s, hfa⟩
                  · rw [min_eq_right (le_of_not_ge hle)]
                    exact ⟨b0, Finset.mem_insert_of_mem hb0, hm0⟩
                · intro c hc w hcw
                  rcases Finset.mem_insert.mp hc with rfl | hcs
                  · rw [hfa] at hcw; cases hcw; exact min_le_left _ _
                  · exact le_trans (min_le_right _ _) (hall0 c hcs w hcw)
              · rintro ⟨⟨b, hb, hbm⟩, hall⟩
                have hm_le_w0 : m ≤ w0 := hall a (Finset.mem_insert_self a s) w0 hfa
                have hm_le_m0 : m ≤ m0 := hall b0 (Finset.mem_insert_of_mem hb0) m0 hm0
                rcases Finset.mem_insert.mp hb with rfl | hbs
                · rw [hfa] at hbm; cases hbm; exact min_eq_left hm_le_m0
                · have hm0_le : m0 ≤ m := hall0 b hbs m hbm
                  have hmm0 : m = m0 := le_antisymm hm_le_m0 hm0_le
                  rw [hmm0, min_eq_right (hmm0 ▸ hm_le_w0)]

/-- Exact polynomial-in-`β` decomposition of `subsetConv (embedWeight β ∘ f) (embedWeight β ∘ g) S`:
equals `∑_{T ⊆ S} embedWeightNat β (optAdd (f T) (g (S \ T)))`. -/
theorem subsetConv_embedWeight_eq {n : ℕ} (β : ℕ) (f g : Finset (Fin n) → Option ℕ)
    (S : Finset (Fin n)) :
    subsetConv (fun T => embedWeight β (f T)) (fun T => embedWeight β (g T)) S =
      ∑ T ∈ S.powerset, (embedWeightNat β (optAdd (f T) (g (S \ T))) : ℤ) := by
  unfold subsetConv
  refine Finset.sum_congr rfl fun T _ => ?_
  cases hft : f T <;> cases hgs : g (S \ T) <;>
    simp [hft, hgs, optAdd, embedWeight, embedWeightNat, pow_add]

/-- **Tight Base `β = 2^n + 1` Min-Sum Embedding Theorem (`bhkk_minSum_tight_base_correct`):**
With base `β = 2 ^ n + 1`, ordinary `(+, ×)` subset convolution of `embedWeight β ∘ f` and
`embedWeight β ∘ g` computes `minSumConv f g S` with zero carry overflow:
1. If `minSumConv f g S = none`, the subset convolution is `0`.
2. If `minSumConv f g S = some m`, the subset convolution is strictly positive and has exact
   base-`β` valuation `m`. -/
theorem bhkk_minSum_tight_base_correct {n : ℕ} (f g : Finset (Fin n) → Option ℕ)
    (S : Finset (Fin n)) :
    let β := 2 ^ n + 1
    let val := subsetConv (fun T => embedWeight β (f T)) (fun T => embedWeight β (g T)) S
    (minSumConv f g S = none → val = 0) ∧
    (∀ m : ℕ, minSumConv f g S = some m →
      0 < val ∧ natValuation β val.toNat = m) := by
  intro β val
  have hβ_ge : 2 ≤ β := by
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  have hspec := fold_optMin_spec S.powerset (fun T => optAdd (f T) (g (S \ T)))
  have hdec := subsetConv_embedWeight_eq β f g S
  constructor
  · intro hnone
    have hall := hspec.1.mp hnone
    change val = 0
    rw [show val = subsetConv (fun T => embedWeight β (f T))
        (fun T => embedWeight β (g T)) S from rfl, hdec]
    refine Finset.sum_eq_zero fun T hT => ?_
    rw [hall T hT]
    rfl
  · intro m hsome
    obtain ⟨⟨T0, hT0, hm0⟩, hall⟩ := (hspec.2 m).mp hsome
    let fsum : ℕ := ∑ T ∈ S.powerset, embedWeightNat β (optAdd (f T) (g (S \ T)))
    have hfsum_cast : (fsum : ℤ) = val := by
      dsimp only [fsum]
      push_cast
      exact hdec.symm
    let c_m : ℕ := (S.powerset.filter fun T => optAdd (f T) (g (S \ T)) = some m).card
    let tailTerm : Finset (Fin n) → ℕ := fun T =>
      match optAdd (f T) (g (S \ T)) with
      | none => 0
      | some w => β ^ (w - (m + 1))
    let tail : ℕ := ∑ T ∈ S.powerset.filter (fun T => optAdd (f T) (g (S \ T)) ≠ some m),
      tailTerm T
    have hfsum_factor : fsum = β ^ m * (c_m + β * tail) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not S.powerset
        (fun T => optAdd (f T) (g (S \ T)) = some m)
        (fun T => embedWeightNat β (optAdd (f T) (g (S \ T))))).symm
      have h1 : (∑ T ∈ S.powerset.filter (fun T => optAdd (f T) (g (S \ T)) = some m),
          embedWeightNat β (optAdd (f T) (g (S \ T)))) = β ^ m * c_m := by
        calc ∑ T ∈ S.powerset.filter (fun T => optAdd (f T) (g (S \ T)) = some m),
              embedWeightNat β (optAdd (f T) (g (S \ T)))
            = ∑ _T ∈ S.powerset.filter (fun T => optAdd (f T) (g (S \ T)) = some m), β ^ m := by
                refine Finset.sum_congr rfl fun T hT => ?_
                rw [(Finset.mem_filter.mp hT).2]
                rfl
          _ = c_m * β ^ m := by dsimp only [c_m]; rw [Finset.sum_const, smul_eq_mul]
          _ = β ^ m * c_m := mul_comm _ _
      have h2 : (∑ T ∈ S.powerset.filter (fun T => ¬ optAdd (f T) (g (S \ T)) = some m),
          embedWeightNat β (optAdd (f T) (g (S \ T)))) = β ^ m * (β * tail) := by
        dsimp only [tail]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [Finset.mem_filter] at hT
        cases hopt : optAdd (f T) (g (S \ T)) with
        | none => simp [hopt, embedWeightNat, tailTerm]
        | some w =>
            have hm_le : m ≤ w := hall T hT.1 w hopt
            have hm_ne : m ≠ w := by
              intro hmw
              apply hT.2
              rw [hopt, hmw]
            have hm_lt : m + 1 ≤ w := by omega
            have hpow : β ^ m * (β * β ^ (w - (m + 1))) = β ^ w := by
              rw [← mul_assoc, ← pow_succ, ← pow_add, Nat.add_sub_cancel' hm_lt]
            simp only [embedWeightNat, tailTerm, hopt]
            exact hpow.symm
      calc fsum
          = (∑ T ∈ S.powerset.filter (fun T => optAdd (f T) (g (S \ T)) = some m),
              embedWeightNat β (optAdd (f T) (g (S \ T)))) +
            (∑ T ∈ S.powerset.filter (fun T => ¬ optAdd (f T) (g (S \ T)) = some m),
              embedWeightNat β (optAdd (f T) (g (S \ T)))) := hpart
        _ = β ^ m * c_m + β ^ m * (β * tail) := by rw [h1, h2]
        _ = β ^ m * (c_m + β * tail) := by rw [mul_add]
    have hcm_pos : 0 < c_m :=
      Finset.card_pos.mpr ⟨T0, Finset.mem_filter.mpr ⟨hT0, hm0⟩⟩
    have hcm_lt : c_m < β := by
      have hle_pow : c_m ≤ S.powerset.card := Finset.card_filter_le _ _
      have hpow_card : S.powerset.card = 2 ^ S.card := Finset.card_powerset S
      have hScard : S.card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ S
      have hpow_le : 2 ^ S.card ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hScard
      omega
    have hq_pos : 0 < c_m + β * tail := by omega
    have hq_mod : (c_m + β * tail) % β ≠ 0 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcm_lt]
      omega
    have hfsum_pos : 0 < fsum := by
      rw [hfsum_factor]
      exact Nat.mul_pos (Nat.pow_pos (by omega)) hq_pos
    have hval_pos : 0 < val := by
      rw [← hfsum_cast]
      exact Int.natCast_pos.mpr hfsum_pos
    have hval_toNat : val.toNat = fsum := by
      rw [← hfsum_cast, Int.toNat_natCast]
    refine ⟨hval_pos, ?_⟩
    rw [hval_toNat, hfsum_factor]
    exact natValuation_pow_mul hβ_ge hq_pos hq_mod

/-- **Mandatory Overflow Trap at `β = 2^3 = 8` (`bhkk_beta_overflow_trap_n3_decide`):**
At `n = 3` with `f ≡ some 0` and `g ≡ some 0` over `S = Finset.univ`:
- `minSumConv f g Finset.univ = some 0`,
- Choosing `β_bad = 2 ^ 3 = 8` produces sum `8`, so `8 % 8 = 0` causes carry overflow and
  `natValuation 8 8 = 1 ≠ 0`,
- Choosing `β_tight = 2 ^ 3 + 1 = 9` avoids carry overflow (`8 % 9 = 8 ≠ 0`, `natValuation 9 8 = 0`). -/
theorem bhkk_beta_overflow_trap_n3_decide :
    let f : Finset (Fin 3) → Option ℕ := fun _ => some 0
    let g : Finset (Fin 3) → Option ℕ := fun _ => some 0
    let S : Finset (Fin 3) := Finset.univ
    minSumConv f g S = some 0 ∧
    (subsetConv (fun T => embedWeight (2 ^ 3) (f T))
        (fun T => embedWeight (2 ^ 3) (g T)) S).toNat = 8 ∧
    natValuation (2 ^ 3) 8 = 1 ∧
    (subsetConv (fun T => embedWeight (2 ^ 3 + 1) (f T))
        (fun T => embedWeight (2 ^ 3 + 1) (g T)) S).toNat = 8 ∧
    natValuation (2 ^ 3 + 1) 8 = 0 := by
  decide

/-- Undirected weighted graph on `n` vertices (`adj u v = some w` iff edge `(u, v)` has weight
`w`, symmetric and irreflexive). -/
structure WeightedGraph (n : ℕ) : Type where
  -- Edge weight function (`none` if no edge).
  adj : Fin n → Fin n → Option ℕ
  -- Symmetry of weighted adjacency.
  symm : ∀ u v, adj u v = adj v u
  -- No self-loops.
  irrefl : ∀ u, adj u u = none

/-- Canonical undirected edge pair `{u, v}` with `u < v`. -/
abbrev WEdge (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

/-- Decidable finset of active edges of `G : WeightedGraph n`. -/
def activeWEdges {n : ℕ} (G : WeightedGraph n) : Finset (WEdge n) :=
  Finset.univ.filter fun e => (G.adj e.1.1 e.1.2).isSome

/-- Total weight of an edge subset `E : Finset (WEdge n)` in `G`. -/
def wEdgeCost {n : ℕ} (G : WeightedGraph n) (E : Finset (WEdge n)) : ℕ :=
  ∑ e ∈ E, (G.adj e.1.1 e.1.2).getD 0

/-- Undirected adjacency predicate induced by `E : Finset (WEdge n)`. -/
def wSubAdj {n : ℕ} (E : Finset (WEdge n)) (u v : Fin n) : Bool :=
  if h : u < v then decide (⟨(u, v), h⟩ ∈ E)
  else if h' : v < u then decide (⟨(v, u), h'⟩ ∈ E)
  else false

/-- One BFS reachability step along edge subset `E`. -/
def wSubReachStep {n : ℕ} (E : Finset (WEdge n)) (S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ Finset.univ.filter fun v => (List.finRange n).any fun u => decide (u ∈ S) && wSubAdj E u v

/-- `k`-step BFS reachable vertex set from `s` in `E`. -/
def wSubReachSet {n : ℕ} (E : Finset (WEdge n)) (s : Fin n) : ℕ → Finset (Fin n)
  | 0 => {s}
  | k + 1 => wSubReachStep E (wSubReachSet E s k)

/-- Decidable connectivity of terminal set `K` via edge subset `E`. -/
def isSteinerSubgraph {n : ℕ} (G : WeightedGraph n) (K : Finset (Fin n))
    (E : Finset (WEdge n)) : Bool :=
  decide (E ⊆ activeWEdges G) &&
    (List.finRange n).all fun u =>
      !decide (u ∈ K) || (List.finRange n).all fun v =>
        !decide (v ∈ K) || decide (v ∈ wSubReachSet E u n)

/-- Exact minimum Steiner tree cost for terminal set `K` in `G` (`none` if disconnected). -/
def minSteinerCost {n : ℕ} (G : WeightedGraph n) (K : Finset (Fin n)) : Option ℕ :=
  ((activeWEdges G).powerset.filter fun E => isSteinerSubgraph G K E).fold optMin none
    (fun E => some (wEdgeCost G E))

private theorem wSubReachSet_mono {n : ℕ} (E : Finset (WEdge n)) (s : Fin n) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → wSubReachSet E s k₁ ⊆ wSubReachSet E s k₂ := by
  intro k₁ k₂ hle
  induction hle with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact Finset.Subset.trans ih Finset.subset_union_left

private theorem wSubReachSet_stable {n : ℕ} (E : Finset (WEdge n)) (s : Fin n) :
    wSubReachStep E (wSubReachSet E s n) = wSubReachSet E s n := by
  by_contra hne
  have hstrict : ∀ k ≤ n, wSubReachSet E s k ⊂ wSubReachSet E s (k + 1) := by
    intro k hk
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_union_left, fun heq => hne ?_⟩
    have hconst : ∀ m, wSubReachSet E s (k + m) = wSubReachSet E s k := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
          change wSubReachStep E (wSubReachSet E s (k + m)) = wSubReachSet E s k
          rw [ihm]
          exact heq.symm
    have h1 := hconst (n - k)
    have h2 := hconst (n - k + 1)
    rw [Nat.add_sub_of_le hk] at h1
    change wSubReachStep E (wSubReachSet E s (k + (n - k))) = wSubReachSet E s k at h2
    rw [Nat.add_sub_of_le hk, h1] at h2
    rw [h1, h2]
  have hcard : ∀ k ≤ n + 1, k + 1 ≤ (wSubReachSet E s k).card := by
    intro k hk
    induction k with
    | zero => simp [wSubReachSet]
    | succ k ih =>
        have hlt := Finset.card_lt_card (hstrict k (by omega))
        have ihk := ih (by omega)
        omega
  have hle_univ : (wSubReachSet E s (n + 1)).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (wSubReachSet E s (n + 1))
  have hbig := hcard (n + 1) (le_refl _)
  omega

private theorem wSubReachSet_trans {n : ℕ} (E : Finset (WEdge n)) {u v w : Fin n}
    (huv : v ∈ wSubReachSet E u n) (hvw : w ∈ wSubReachSet E v n) :
    w ∈ wSubReachSet E u n := by
  have hinv : ∀ k, ∀ z ∈ wSubReachSet E v k, z ∈ wSubReachSet E u n := by
    intro k
    induction k with
    | zero =>
        intro z hz
        rw [wSubReachSet, Finset.mem_singleton] at hz
        rwa [hz]
    | succ k ih =>
        intro z hz
        rw [wSubReachSet, wSubReachStep, Finset.mem_union] at hz
        rcases hz with hz | hz
        · exact ih z hz
        · rw [Finset.mem_filter] at hz
          obtain ⟨_, hany⟩ := hz
          rw [List.any_eq_true] at hany
          obtain ⟨y, _, hy⟩ := hany
          rw [Bool.and_eq_true, decide_eq_true_eq] at hy
          rw [← wSubReachSet_stable E u]
          refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          rw [List.any_eq_true]
          exact ⟨y, List.mem_finRange _, Bool.and_eq_true_iff.mpr
            ⟨decide_eq_true (ih y hy.1), hy.2⟩⟩
  exact hinv n w hvw

private theorem wSubReachSet_edge_mono {n : ℕ} {E₁ E₂ : Finset (WEdge n)} (hsub : E₁ ⊆ E₂)
    (s : Fin n) (k : ℕ) : wSubReachSet E₁ s k ⊆ wSubReachSet E₂ s k := by
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih =>
      intro v hv
      rw [wSubReachSet, wSubReachStep, Finset.mem_union] at hv ⊢
      rcases hv with hv | hv
      · exact Or.inl (ih hv)
      · right
        rw [Finset.mem_filter] at hv ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [List.any_eq_true] at hv ⊢
        obtain ⟨u, hu_mem, hu⟩ := hv.2
        rw [Bool.and_eq_true, decide_eq_true_eq] at hu
        refine ⟨u, hu_mem, Bool.and_eq_true_iff.mpr ⟨decide_eq_true (ih hu.1), ?_⟩⟩
        have hadj := hu.2
        dsimp only [wSubAdj] at hadj ⊢
        by_cases h1 : u < v
        · simp only [h1, ↓reduceDIte, decide_eq_true_eq] at hadj ⊢
          exact hsub hadj
        · by_cases h2 : v < u
          · simp only [h1, ↓reduceDIte, h2, decide_eq_true_eq] at hadj ⊢
            exact hsub hadj
          · simp [h1, h2] at hadj

private theorem isSteinerSubgraph_iff {n : ℕ} (G : WeightedGraph n) (K : Finset (Fin n))
    (E : Finset (WEdge n)) :
    isSteinerSubgraph G K E = true ↔
      E ⊆ activeWEdges G ∧ ∀ u ∈ K, ∀ v ∈ K, v ∈ wSubReachSet E u n := by
  unfold isSteinerSubgraph
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    true_implies, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨hsub, hconn⟩
    refine ⟨hsub, fun u hu v hv => ?_⟩
    rcases hconn u with hnu | hinner
    · exact absurd hu hnu
    · rcases hinner v with hnv | hreach
      · exact absurd hv hnv
      · exact hreach
  · rintro ⟨hsub, hconn⟩
    refine ⟨hsub, fun u => ?_⟩
    by_cases hu : u ∈ K
    · right; intro v
      by_cases hv : v ∈ K
      · exact Or.inr (hconn u hu v hv)
      · exact Or.inl hv
    · exact Or.inl hu

/-- **Subtree Combination Upper Bound for `BHKK '07` Steiner DP (`steiner_combine_subtrees`):**
For any vertex `v`, terminal subset `X`, and `T ⊆ X`, combining a Steiner tree `E₁` for
`insert v T` and `E₂` for `insert v (X \ T)` yields a valid Steiner tree for `insert v X` of
cost `≤ wEdgeCost G E₁ + wEdgeCost G E₂`. -/
theorem steiner_combine_subtrees {n : ℕ} (G : WeightedGraph n) (v : Fin n)
    (X : Finset (Fin n)) (E₁ E₂ : Finset (WEdge n)) (T : Finset (Fin n))
    (h1 : isSteinerSubgraph G (insert v T) E₁ = true)
    (h2 : isSteinerSubgraph G (insert v (X \ T)) E₂ = true) :
    isSteinerSubgraph G (insert v X) (E₁ ∪ E₂) = true ∧
    wEdgeCost G (E₁ ∪ E₂) ≤ wEdgeCost G E₁ + wEdgeCost G E₂ := by
  rw [isSteinerSubgraph_iff] at h1 h2 ⊢
  refine ⟨⟨Finset.union_subset h1.1 h2.1, fun x hx y hy => ?_⟩, ?_⟩
  · have hreach1 : ∀ a ∈ insert v T, ∀ b ∈ insert v T, b ∈ wSubReachSet (E₁ ∪ E₂) a n :=
      fun a ha b hb => wSubReachSet_edge_mono Finset.subset_union_left a n (h1.2 a ha b hb)
    have hreach2 : ∀ a ∈ insert v (X \ T), ∀ b ∈ insert v (X \ T), b ∈ wSubReachSet (E₁ ∪ E₂) a n :=
      fun a ha b hb => wSubReachSet_edge_mono Finset.subset_union_right a n (h2.2 a ha b hb)
    have hv1 : v ∈ insert v T := Finset.mem_insert_self v T
    have hv2 : v ∈ insert v (X \ T) := Finset.mem_insert_self v (X \ T)
    have hto_v : ∀ z ∈ insert v X, v ∈ wSubReachSet (E₁ ∪ E₂) z n := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hzv | hzX
      · rw [hzv]; exact hreach1 v hv1 v hv1
      · by_cases hzT : z ∈ T
        · exact hreach1 z (Finset.mem_insert_of_mem hzT) v hv1
        · exact hreach2 z (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hzX, hzT⟩)) v hv2
    have hfrom_v : ∀ z ∈ insert v X, z ∈ wSubReachSet (E₁ ∪ E₂) v n := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hzv | hzX
      · rw [hzv]; exact hreach1 v hv1 v hv1
      · by_cases hzT : z ∈ T
        · exact hreach1 v hv1 z (Finset.mem_insert_of_mem hzT)
        · exact hreach2 v hv2 z (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hzX, hzT⟩))
    exact wSubReachSet_trans (E₁ ∪ E₂) (hto_v x hx) (hfrom_v y hy)
  · unfold wEdgeCost
    have hui := Finset.sum_union_inter (s₁ := E₁) (s₂ := E₂)
      (f := fun e => (G.adj e.1.1 e.1.2).getD 0)
    omega

/-- Monotonicity of `minSteinerCost` against `minSumConv`: if `minSumConv` finds a finite
combination over `T ⊆ X` for root `v`, then `minSteinerCost G (insert v X)` is at most that value. -/
theorem minSteinerCost_le_minSumConv {n : ℕ} (G : WeightedGraph n) (v : Fin n)
    (X : Finset (Fin n)) {m : ℕ}
    (hm : minSumConv (fun A => minSteinerCost G (insert v A))
        (fun A => minSteinerCost G (insert v A)) X = some m) :
    ∃ opt : ℕ, minSteinerCost G (insert v X) = some opt ∧ opt ≤ m := by
  have hfold := (fold_optMin_spec X.powerset
    (fun T => optAdd (minSteinerCost G (insert v T))
      (minSteinerCost G (insert v (X \ T))))).2 m
  obtain ⟨⟨T, _, hT⟩, _⟩ := hfold.mp hm
  cases h1 : minSteinerCost G (insert v T) with
  | none => simp [h1, optAdd] at hT
  | some c₁ =>
      cases h2 : minSteinerCost G (insert v (X \ T)) with
      | none => simp [h1, h2, optAdd] at hT
      | some c₂ =>
          simp only [h1, h2, optAdd, Option.some.injEq] at hT
          have hf1 := (fold_optMin_spec
            ((activeWEdges G).powerset.filter fun E => isSteinerSubgraph G (insert v T) E)
            (fun E => some (wEdgeCost G E))).2 c₁
          obtain ⟨⟨E₁, hE₁, hc₁⟩, _⟩ := hf1.mp h1
          have hf2 := (fold_optMin_spec
            ((activeWEdges G).powerset.filter fun E => isSteinerSubgraph G (insert v (X \ T)) E)
            (fun E => some (wEdgeCost G E))).2 c₂
          obtain ⟨⟨E₂, hE₂, hc₂⟩, _⟩ := hf2.mp h2
          rw [Finset.mem_filter, Finset.mem_powerset] at hE₁ hE₂
          obtain ⟨hcomb, hcost⟩ :=
            steiner_combine_subtrees G v X E₁ E₂ T hE₁.2 hE₂.2
          have hE₁₂_mem : E₁ ∪ E₂ ∈
              (activeWEdges G).powerset.filter fun E => isSteinerSubgraph G (insert v X) E :=
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hE₁.1 hE₂.1), hcomb⟩
          cases hopt : minSteinerCost G (insert v X) with
          | none =>
              have hall_none := (fold_optMin_spec
                ((activeWEdges G).powerset.filter fun E => isSteinerSubgraph G (insert v X) E)
                (fun E => some (wEdgeCost G E))).1.mp hopt
              have := hall_none (E₁ ∪ E₂) hE₁₂_mem
              cases this
          | some opt =>
              have hle := (fold_optMin_spec
                ((activeWEdges G).powerset.filter fun E => isSteinerSubgraph G (insert v X) E)
                (fun E => some (wEdgeCost G E))).2 opt |>.mp hopt |>.2
                (E₁ ∪ E₂) hE₁₂_mem (wEdgeCost G (E₁ ∪ E₂)) rfl
              have hc1eq : wEdgeCost G E₁ = c₁ := Option.some.inj hc₁
              have hc2eq : wEdgeCost G E₂ = c₂ := Option.some.inj hc₂
              refine ⟨opt, rfl, ?_⟩
              omega

/-- Concrete 4-vertex diamond graph where Steiner tree on terminals `{0, 1, 2}` has cost `3` via
Steiner vertex `3` (strictly below terminal-only spanning tree cost `4`). -/
def steinerDiamondGraph : WeightedGraph 4 where
  adj u v :=
    if (u.val = 3 ∧ v.val < 3) ∨ (v.val = 3 ∧ u.val < 3) then some 1
    else if (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
            (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1) then some 2
    else none
  symm u v := by fin_cases u <;> fin_cases v <;> decide
  irrefl u := by fin_cases u <;> decide

/-- Pure-kernel `decide` verification of optimal Steiner tree cost `3` on `steinerDiamondGraph`. -/
theorem steinerDiamondGraph_opt_decide :
    minSteinerCost steinerDiamondGraph {0, 1, 2} = some 3 := by
  decide

/-! ## Section 3: `SETH`, `⊕-SETH`, & `#SETH` Tight Reductions (`CDLMNOPSW '16`) -/

/-- Decidability of `clauseHolds σ C`. -/
instance instDecidableClauseHolds {n : ℕ} (σ : Assignment n) (C : Clause n) :
    Decidable (clauseHolds σ C) :=
  inferInstanceAs (Decidable (∃ l ∈ C, σ l.var = l.val))

/-- Decidability of `cnfHolds σ φ`. -/
instance instDecidableCNFHolds {n : ℕ} (σ : Assignment n) (φ : CNF n) :
    Decidable (cnfHolds σ φ) :=
  inferInstanceAs (Decidable (∀ C ∈ φ, clauseHolds σ C))

/-- Exact satisfying-assignment count `#SAT(φ)` of a `CNF n` formula. -/
noncomputable def satCountCNF {n : ℕ} (φ : CNF n) : ℕ :=
  ((Finset.univ : Finset (Assignment n)).filter fun σ => cnfHolds σ φ).card

/-- A `CNF n` formula is satisfiable iff `satCountCNF φ > 0`. -/
theorem satCountCNF_pos_iff {n : ℕ} (φ : CNF n) : 0 < satCountCNF φ ↔ Satisfiable φ := by
  unfold satCountCNF Satisfiable
  rw [Finset.card_pos]
  simp [Finset.Nonempty]

/-- Parity `⊕-k-SAT` parameterized problem (`Yes` iff `#SAT(φ)` is odd). -/
noncomputable def parityKSAT (k : ℕ) : ParamProblem where
  Inst := (kSAT k).Inst
  param := (kSAT k).param
  size := (kSAT k).size
  Yes x := satCountCNF x.2.1 % 2 = 1

/-- Parity Strong Exponential Time Hypothesis (`⊕-SETH`) in `M`. -/
def ParitySETH (M : TimeModel) : Prop :=
  ∀ b, 1 ≤ b → ∃ k, ¬ InTime M (parityKSAT k) (b - 1) b

/-- Counting parameterized problem (`param`, `size`, and `ℕ`-valued `count`). -/
structure CountParamProblem where
  -- Instance type.
  Inst : Type
  -- Fine-grained complexity parameter.
  param : Inst → ℕ
  -- Instance description size.
  size : Inst → ℕ
  -- Exact solution count.
  count : Inst → ℕ

/-- Induced decision problem `0 < P.count x`. -/
def CountParamProblem.toDecision (P : CountParamProblem) : ParamProblem where
  Inst := P.Inst
  param := P.param
  size := P.size
  Yes x := 0 < P.count x

/-- Induced parity problem `P.count x % 2 = 1`. -/
def CountParamProblem.toParity (P : CountParamProblem) : ParamProblem where
  Inst := P.Inst
  param := P.param
  size := P.size
  Yes x := P.count x % 2 = 1

/-- Counting time model layered over `TimeModel`. -/
structure CountTimeModel where
  -- Underlying decision time model.
  base : TimeModel
  -- `ComputesCount P T`: some algorithm computes `P.count` within time `T`.
  ComputesCount : (P : CountParamProblem) → (P.Inst → ℕ) → Prop
  -- Positivity (`0 < count x`) is decidable within the same time bound.
  toDecision_decides : ∀ {P T}, ComputesCount P T → base.Decides P.toDecision T
  -- Parity (`count x % 2 = 1`) is decidable within the same time bound.
  toParity_decides : ∀ {P T}, ComputesCount P T → base.Decides P.toParity T
  -- Exact-count reduction closure along deterministic maps.
  reduce_count : ∀ {P Q : CountParamProblem} {f : P.Inst → Q.Inst} {U : P.Inst → ℕ}
      {T : Q.Inst → ℕ},
      base.Computes (fun x => [f x]) U → (∀ x, P.count x = Q.count (f x)) →
      ComputesCount Q T → ComputesCount P (fun x => U x + T (f x))

/-- Counting exponential bound for `CountParamProblem`. -/
def CountInTime (C : CountTimeModel) (P : CountParamProblem) (a b : ℕ) : Prop :=
  ∃ T : P.Inst → ℕ, ExpBound P.toDecision a b T ∧ C.ComputesCount P T

/-- `#k-SAT` as a `CountParamProblem`. -/
noncomputable def sharpKSAT (k : ℕ) : CountParamProblem where
  Inst := (kSAT k).Inst
  param := (kSAT k).param
  size := (kSAT k).size
  count x := satCountCNF x.2.1

/-- Counting Strong Exponential Time Hypothesis (`#SETH`) in `C`. -/
def SharpSETH (C : CountTimeModel) : Prop :=
  ∀ b, 1 ≤ b → ∃ k, ¬ CountInTime C (sharpKSAT k) (b - 1) b

/-- `SETH` implies `#SETH`. -/
theorem seth_implies_sharpSETH (C : CountTimeModel) (h : SETH C.base) : SharpSETH C := by
  intro b hb
  obtain ⟨k, hk⟩ := h b hb
  refine ⟨k, fun ⟨T, hExp, hComp⟩ => hk ⟨T, hExp, ?_⟩⟩
  have hdec := C.toDecision_decides hComp
  have hYes : (fun x : (kSAT k).Inst => 0 < satCountCNF x.2.1) = (kSAT k).Yes := by
    funext x; exact propext (satCountCNF_pos_iff x.2.1)
  have hcongr : C.base.Decides
      { Inst := (kSAT k).Inst, param := (kSAT k).param, size := (kSAT k).size
        Yes := (fun x : (kSAT k).Inst => 0 < satCountCNF x.2.1) } T =
      C.base.Decides (kSAT k) T :=
    congrArg (fun Y => C.base.Decides
      { Inst := (kSAT k).Inst, param := (kSAT k).param, size := (kSAT k).size, Yes := Y } T)
      hYes
  exact hcongr.mp hdec

/-- `⊕-SETH` implies `#SETH`. -/
theorem paritySETH_implies_sharpSETH (C : CountTimeModel) (h : ParitySETH C.base) : SharpSETH C := by
  intro b hb
  obtain ⟨k, hk⟩ := h b hb
  exact ⟨k, fun ⟨T, hExp, hComp⟩ => hk ⟨T, hExp, C.toParity_decides hComp⟩⟩

/-- Helper: `2 ^ q ≤ (q + 1) * Nat.choose q (q / 2)` for every `q : ℕ`. -/
theorem two_pow_le_succ_mul_central_binom (q : ℕ) :
    2 ^ q ≤ (q + 1) * Nat.choose q (q / 2) := by
  calc 2 ^ q = ∑ r ∈ Finset.range (q + 1), Nat.choose q r := (Nat.sum_range_choose q).symm
    _ ≤ ∑ _r ∈ Finset.range (q + 1), Nat.choose q (q / 2) :=
        Finset.sum_le_sum fun r _ => Nat.choose_le_middle r q
    _ = (q + 1) * Nat.choose q (q / 2) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private theorem linear_le_pow_two_block (b : ℕ) :
    (b + 1) * (2 * b + 10) + 1 ≤ 2 ^ (2 * b + 10) := by
  have hsmall : ∀ k : ℕ, 4 * k + 14 ≤ 2 ^ (2 * k + 10) := by
    intro k
    induction k with
    | zero => decide
    | succ k ihk =>
        rw [show 2 * (k + 1) + 10 = (2 * k + 10) + 2 by omega, pow_add]
        have h4 : (2 : ℕ) ^ 2 = 4 := rfl
        rw [h4]; omega
  induction b with
  | zero => decide
  | succ b ih =>
      have h1 : (b + 1 + 1) * (2 * (b + 1) + 10) + 1 =
          ((b + 1) * (2 * b + 10) + 1) + (4 * b + 14) := by ring
      have hk := hsmall b
      have h4 : 2 ^ (2 * (b + 1) + 10) = 4 * 2 ^ (2 * b + 10) := by
        rw [show 2 * (b + 1) + 10 = (2 * b + 10) + 2 by omega, pow_add, mul_comm]; rfl
      omega

/-- **Explicit Block-Encoding Parameter Lemma (`exists_block_params_hittingSet`):**
For every `b ≥ 1`, there exist explicit block sizes `p ≥ 1` and `q ≥ 2` with
`2 ^ p ≤ Nat.choose q (q / 2)` and `b * q ≤ (b + 1) * p`. -/
theorem exists_block_params_hittingSet (b : ℕ) (hb : 1 ≤ b) :
    ∃ p q : ℕ, 1 ≤ p ∧ 2 ≤ q ∧ 2 ^ p ≤ Nat.choose q (q / 2) ∧ b * q ≤ (b + 1) * p := by
  let s := 2 * b + 10
  let p := b * s
  let q := (b + 1) * s
  refine ⟨p, q, ?_, ?_, ?_, ?_⟩
  · exact Nat.mul_pos hb (by omega)
  · calc 2 ≤ 1 * 10 := by decide
      _ ≤ (b + 1) * s := Nat.mul_le_mul (by omega) (by omega)
  · have hlin : q + 1 ≤ 2 ^ s := linear_le_pow_two_block b
    have hmul : (q + 1) * 2 ^ p ≤ (q + 1) * Nat.choose q (q / 2) := by
      calc (q + 1) * 2 ^ p ≤ 2 ^ s * 2 ^ p := Nat.mul_le_mul_right _ hlin
        _ = 2 ^ (s + p) := (pow_add 2 s p).symm
        _ = 2 ^ q := by rw [show s + p = q by dsimp only [p, q]; ring]
        _ ≤ (q + 1) * Nat.choose q (q / 2) := two_pow_le_succ_mul_central_binom q
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos q)
  · dsimp only [p, q]; exact le_of_eq (by ring)

/-- `HittingSet` instance: universe `Fin u`, list of sets in `Finset (Fin u)`, and budget `s`. -/
structure HittingSetInst : Type where
  -- Universe size `|U|`.
  u : ℕ
  -- Family of sets to hit.
  sets : List (Finset (Fin u))
  -- Maximum hitting-set size.
  s : ℕ

/-- Decidable hitting-set predicate: `H.card ≤ x.s` and `H` intersects every set in `x.sets`. -/
def IsHittingSet (x : HittingSetInst) (H : Finset (Fin x.u)) : Prop :=
  H.card ≤ x.s ∧ ∀ S ∈ x.sets, (H ∩ S).Nonempty

/-- Decidability of `IsHittingSet x H`. -/
instance instDecidableIsHittingSet (x : HittingSetInst) (H : Finset (Fin x.u)) :
    Decidable (IsHittingSet x H) := by
  unfold IsHittingSet; infer_instance

/-- Decision predicate for `HittingSet`. -/
def HasHittingSet (x : HittingSetInst) : Prop :=
  ∃ H : Finset (Fin x.u), IsHittingSet x H

/-- Exact count `#HITTING-SET(x)` of valid hitting sets of size `≤ x.s`. -/
noncomputable def hittingSetCount (x : HittingSetInst) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin x.u))).filter fun H => IsHittingSet x H).card

/-- `HasHittingSet x ↔ 0 < hittingSetCount x`. -/
theorem hittingSetCount_pos_iff (x : HittingSetInst) : 0 < hittingSetCount x ↔ HasHittingSet x := by
  unfold hittingSetCount HasHittingSet
  rw [Finset.card_pos]
  simp [Finset.Nonempty]

/-- Input description size of a `HittingSetInst`. -/
def hittingSetSize (x : HittingSetInst) : ℕ := x.u + x.sets.length

/-- `HittingSet` as a `CountParamProblem` parameterized by universe size `x.u`. -/
noncomputable def hsSharpProblem : CountParamProblem where
  Inst := HittingSetInst
  param x := x.u
  size := hittingSetSize
  count := hittingSetCount

/-- `HittingSet` decision problem parameterized by `|U| = x.u`. -/
noncomputable def hsProblem : ParamProblem := hsSharpProblem.toDecision

/-- Parity `⊕-HittingSet` parameterized by `|U| = x.u`. -/
noncomputable def hsParityProblem : ParamProblem := hsSharpProblem.toParity

private noncomputable def blockSubsetList (q : ℕ) : List (Finset (Fin q)) :=
  (Finset.powersetCard (q / 2) (Finset.univ : Finset (Fin q))).toList

private theorem length_blockSubsetList (q : ℕ) :
    (blockSubsetList q).length = Nat.choose q (q / 2) := by
  unfold blockSubsetList
  rw [Finset.length_toList, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem mem_blockSubsetList_card {q : ℕ} {T : Finset (Fin q)}
    (hT : T ∈ blockSubsetList q) : T.card = q / 2 := by
  unfold blockSubsetList at hT
  rw [Finset.mem_toList, Finset.mem_powersetCard] at hT
  exact hT.2

private noncomputable def allBoolVecs (p : ℕ) : List (Fin p → Bool) :=
  (Finset.univ : Finset (Fin p → Bool)).toList

private theorem mem_allBoolVecs {p : ℕ} (v : Fin p → Bool) : v ∈ allBoolVecs p := by
  simp [allBoolVecs]

private theorem length_allBoolVecs (p : ℕ) : (allBoolVecs p).length = 2 ^ p := by
  simp [allBoolVecs]

private noncomputable def encBoolVec {p q : ℕ} (henc : 2 ^ p ≤ Nat.choose q (q / 2))
    (v : Fin p → Bool) : Finset (Fin q) :=
  let vs := allBoolVecs p
  let bs := blockSubsetList q
  let idx := vs.idxOf v
  bs[idx]'(by
    have hlt : idx < vs.length := List.idxOf_lt_length_iff.mpr (mem_allBoolVecs v)
    rw [length_allBoolVecs] at hlt
    dsimp only [bs]
    rw [length_blockSubsetList]
    exact lt_of_lt_of_le hlt henc)

private theorem encBoolVec_card {p q : ℕ} (henc : 2 ^ p ≤ Nat.choose q (q / 2))
    (v : Fin p → Bool) : (encBoolVec henc v).card = q / 2 := by
  unfold encBoolVec
  exact mem_blockSubsetList_card (List.getElem_mem _)

private theorem encBoolVec_inj {p q : ℕ} (henc : 2 ^ p ≤ Nat.choose q (q / 2)) :
    Function.Injective (encBoolVec henc) := by
  intro v₁ v₂ h
  unfold encBoolVec at h
  have hnd : (blockSubsetList q).Nodup := Finset.nodup_toList _
  have hget := (List.Nodup.getElem_inj_iff hnd).mp h
  let vs := allBoolVecs p
  have hi1 : vs.idxOf v₁ < vs.length := List.idxOf_lt_length_iff.mpr (mem_allBoolVecs v₁)
  have hi2 : vs.idxOf v₂ < vs.length := List.idxOf_lt_length_iff.mpr (mem_allBoolVecs v₂)
  have hval := congrArg (fun k => vs[k]?) hget
  rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
    List.getElem_idxOf hi1, List.getElem_idxOf hi2] at hval
  exact Option.some.inj hval

private def liftBlockElt {t q : ℕ} (j : Fin t) (a : Fin q) : Fin (t * q) :=
  ⟨j.val * q + a.val, by
    calc j.val * q + a.val < j.val * q + q := Nat.add_lt_add_left a.isLt _
      _ = (j.val + 1) * q := (Nat.succ_mul _ _).symm
      _ ≤ t * q := Nat.mul_le_mul_right q j.isLt⟩

private theorem liftBlockElt_eq_iff {t q : ℕ} {j₁ j₂ : Fin t} {a₁ a₂ : Fin q} :
    liftBlockElt j₁ a₁ = liftBlockElt j₂ a₂ ↔ j₁ = j₂ ∧ a₁ = a₂ := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hv := congrArg Fin.val h
  dsimp only [liftBlockElt] at hv
  have hmod : a₁.val = a₂.val := by
    have := congrArg (· % q) hv
    simpa [Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt a₁.isLt,
      Nat.mod_eq_of_lt a₂.isLt] using this
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) a₁.isLt
  have hdiv : j₁.val = j₂.val := Nat.eq_of_mul_eq_mul_right hq (by omega)
  exact ⟨Fin.ext hdiv, Fin.ext hmod⟩

private def embedInBlock {t q : ℕ} (j : Fin t) (T : Finset (Fin q)) : Finset (Fin (t * q)) :=
  T.map ⟨liftBlockElt j, fun _ _ h => (liftBlockElt_eq_iff.mp h).2⟩

@[simp] private theorem mem_embedInBlock {t q : ℕ} (j : Fin t) (T : Finset (Fin q))
    (z : Fin (t * q)) : z ∈ embedInBlock j T ↔ ∃ a ∈ T, liftBlockElt j a = z :=
  Finset.mem_map

private theorem card_embedInBlock {t q : ℕ} (j : Fin t) (T : Finset (Fin q)) :
    (embedInBlock j T).card = T.card :=
  Finset.card_map _

private theorem embedInBlock_disjoint {t q : ℕ} {j₁ j₂ : Fin t} (hne : j₁ ≠ j₂)
    (T₁ T₂ : Finset (Fin q)) : Disjoint (embedInBlock j₁ T₁) (embedInBlock j₂ T₂) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [mem_embedInBlock] at hx1 hx2
  obtain ⟨a₁, _, rfl⟩ := hx1
  obtain ⟨a₂, _, heq⟩ := hx2
  exact hne (liftBlockElt_eq_iff.mp heq).1.symm

private def blockCompl {t q : ℕ} (j : Fin t) (T : Finset (Fin q)) : Finset (Fin (t * q)) :=
  embedInBlock j (Finset.univ \ T)

private noncomputable def listBlockMaps {t p : ℕ} : List (Fin t) → List (Fin t → (Fin p → Bool))
  | [] => [fun _ _ => false]
  | j :: js =>
      (allBoolVecs p).flatMap fun v =>
        (listBlockMaps js).map fun f j' => if j' = j then v else f j'

private theorem length_listBlockMaps {t p : ℕ} (bs : List (Fin t)) :
    (listBlockMaps (p := p) bs).length = (2 ^ p) ^ bs.length := by
  induction bs with
  | nil => simp [listBlockMaps]
  | cons j js ih =>
      simp only [listBlockMaps, List.length_flatMap, List.length_map, List.map_const',
        List.sum_replicate, smul_eq_mul, length_allBoolVecs, ih, List.length_cons, pow_succ']

private theorem exists_agree_listBlockMaps {t p : ℕ} (g : Fin t → (Fin p → Bool)) :
    ∀ bs : List (Fin t), bs.Nodup →
      ∃ f ∈ listBlockMaps bs, ∀ j ∈ bs, f j = g j
  | [], _ => ⟨fun _ _ => false, by simp [listBlockMaps], fun _ h => by cases h⟩
  | j :: js, hnd => by
      rw [List.nodup_cons] at hnd
      obtain ⟨f', hf', hagree⟩ := exists_agree_listBlockMaps g js hnd.2
      refine ⟨fun j' => if j' = j then g j else f' j', ?_, fun j' hj' => ?_⟩
      · simp only [listBlockMaps, List.mem_flatMap, List.mem_map]
        exact ⟨g j, mem_allBoolVecs (g j), f', hf', rfl⟩
      · rcases List.mem_cons.mp hj' with rfl | hjs
        · simp
        · have hne : j' ≠ j := fun h => hnd.1 (h ▸ hjs)
          simp [hne, hagree j' hjs]

private def varToBlockOffset (p n t : ℕ) (hp : 1 ≤ p) (ht : t = (n + p - 1) / p)
    (v : Fin n) : Fin t × Fin p :=
  have hv_lt : v.val / p < t := by
    rw [ht, Nat.div_lt_iff_lt_mul hp]
    have hdiv := Nat.div_add_mod (n + p - 1) p
    have hmod : (n + p - 1) % p < p := Nat.mod_lt _ hp
    rw [Nat.mul_comm] at hdiv
    have := v.isLt
    omega
  (⟨v.val / p, hv_lt⟩, ⟨v.val % p, Nat.mod_lt _ hp⟩)

private def unblockAssign (p n t : ℕ) (hp : 1 ≤ p) (ht : t = (n + p - 1) / p)
    (g : Fin t → (Fin p → Bool)) : Assignment n :=
  fun v => let bo := varToBlockOffset p n t hp ht v; g bo.1 bo.2

private noncomputable def encodeBlockAssign {t p q : ℕ} (henc : 2 ^ p ≤ Nat.choose q (q / 2))
    (g : Fin t → (Fin p → Bool)) : Finset (Fin (t * q)) :=
  (Finset.univ : Finset (Fin t)).biUnion fun j => embedInBlock j (encBoolVec henc (g j))

private theorem encodeBlockAssign_inter {t p q : ℕ} (henc : 2 ^ p ≤ Nat.choose q (q / 2))
    (g : Fin t → (Fin p → Bool)) (j : Fin t) (T : Finset (Fin q)) :
    (encodeBlockAssign henc g ∩ embedInBlock j T) = embedInBlock j (encBoolVec henc (g j) ∩ T) := by
  ext x
  simp only [encodeBlockAssign, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and,
    mem_embedInBlock]
  constructor
  · rintro ⟨⟨j', a, ha, rfl⟩, b, hb, heq⟩
    obtain ⟨hj', hab⟩ := liftBlockElt_eq_iff.mp heq
    subst hj' hab
    exact ⟨b, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩
    exact ⟨⟨j, a, ha1, rfl⟩, a, ha2, rfl⟩

private theorem encodeBlockAssign_card {t p q : ℕ} (henc : 2 ^ p ≤ Nat.choose q (q / 2))
    (g : Fin t → (Fin p → Bool)) : (encodeBlockAssign henc g).card = t * (q / 2) := by
  unfold encodeBlockAssign
  rw [Finset.card_biUnion]
  · simp [card_embedInBlock, encBoolVec_card]
  · intro j₁ _ j₂ _ hne; exact embedInBlock_disjoint hne _ _

private noncomputable def blockForceSets {t p q : ℕ} (n : ℕ)
    (henc : 2 ^ p ≤ Nat.choose q (q / 2)) : List (Finset (Fin (t * q))) :=
  let cardSets := (List.finRange t).flatMap fun j =>
    ((Finset.univ : Finset (Fin q)).powersetCard (q - q / 2 + 1)).toList.map (embedInBlock j)
  let unusedSets := (List.finRange t).flatMap fun j =>
    ((blockSubsetList q).filter fun T =>
      decide (∀ v ∈ allBoolVecs p,
        encBoolVec henc v = T → ∃ o : Fin p, n ≤ j.val * p + o.val ∧ v o = true)).map
      (blockCompl j)
  cardSets ++ unusedSets

private noncomputable def clauseBadSets {n : ℕ} (p t q : ℕ) (hp : 1 ≤ p)
    (ht : t = (n + p - 1) / p) (henc : 2 ^ p ≤ Nat.choose q (q / 2))
    (C : Clause n) : List (Finset (Fin (t * q))) :=
  let bs : List (Fin t) := (C.image fun l => (varToBlockOffset p n t hp ht l.var).1).toList
  ((listBlockMaps (p := p) bs).filter fun f =>
      !decide (clauseHolds (unblockAssign p n t hp ht f) C)).map
    fun f => bs.foldr (fun j acc => blockCompl j (encBoolVec henc (f j)) ∪ acc) ∅

/-- **Parsimonious `k`-SAT `→` `HittingSet` Block-Encoding (`kSATToHittingSet`):**
Maps a `k`-CNF `φ` over `n` variables to a `HittingSetInst` over `t * q` elements
(`t = ⌈n / p⌉`, `s = t * (q / 2)`). -/
noncomputable def kSATToHittingSet {n : ℕ} (p q : ℕ) (hp : 1 ≤ p)
    (henc : 2 ^ p ≤ Nat.choose q (q / 2)) (φ : CNF n) : HittingSetInst :=
  let t := (n + p - 1) / p
  { u := t * q
    sets := blockForceSets n henc ++ φ.toList.flatMap (clauseBadSets p t q hp rfl henc)
    s := t * (q / 2) }

private theorem mem_foldr_union_iff {α β : Type} [DecidableEq α] (xs : List β) (F : β → Finset α)
    (x : α) : x ∈ xs.foldr (fun j acc => F j ∪ acc) ∅ ↔ ∃ j ∈ xs, x ∈ F j := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
      simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
      exact ⟨by rintro (hy | ⟨j, hj, hx⟩); exacts [⟨y, Or.inl rfl, hy⟩, ⟨j, Or.inr hj, hx⟩],
        by rintro ⟨j, rfl | hj, hx⟩; exacts [Or.inl hx, Or.inr ⟨j, hj, hx⟩]⟩

private theorem hittingSet_cardForce_iff {t q : ℕ} (hq : 2 ≤ q) (j : Fin t) (H : Finset (Fin (t * q))) :
    (∀ S ∈ ((Finset.univ : Finset (Fin q)).powersetCard (q - q / 2 + 1)).toList.map
        (embedInBlock j), (H ∩ S).Nonempty) ↔
      q / 2 ≤ (embedInBlock j Finset.univ ∩ H).card := by
  let Hj : Finset (Fin q) := (Finset.univ : Finset (Fin q)).filter fun a => liftBlockElt j a ∈ H
  have hHj_eq : embedInBlock j Finset.univ ∩ H = embedInBlock j Hj := by
    ext x
    simp only [Finset.mem_inter, mem_embedInBlock, Finset.mem_univ, true_and, Hj, Finset.mem_filter]
    exact ⟨fun ⟨⟨a, ha⟩, hx⟩ => ⟨a, ha ▸ hx, ha⟩, fun ⟨a, hx, ha⟩ => ⟨⟨a, ha⟩, ha ▸ hx⟩⟩
  rw [hHj_eq, card_embedInBlock]
  constructor
  · intro hhit
    by_contra hlt
    have hcomp : q - q / 2 + 1 ≤ (Finset.univ \ Hj).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcomp
    have hmem : embedInBlock j S ∈
        ((Finset.univ : Finset (Fin q)).powersetCard (q - q / 2 + 1)).toList.map
          (embedInBlock j) :=
      List.mem_map.mpr ⟨S, Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, hScard⟩), rfl⟩
    obtain ⟨x, hx⟩ := hhit _ hmem
    rw [Finset.mem_inter, mem_embedInBlock] at hx
    obtain ⟨a, haS, rfl⟩ := hx.2
    exact (Finset.mem_sdiff.mp (hSsub haS)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩)
  · intro hge _ hmem
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hmem
    rw [Finset.mem_toList, Finset.mem_powersetCard] at hS
    have hdisj_not : ¬ Disjoint Hj S := by
      intro hd
      have hcard_u := Finset.card_union_of_disjoint hd
      have hle_u : (Hj ∪ S).card ≤ q := by simpa [Fintype.card_fin] using Finset.card_le_univ (Hj ∪ S)
      have hhalf : q / 2 ≤ q := Nat.div_le_self q 2
      omega
    obtain ⟨a, haHj, haS⟩ := Finset.not_disjoint_iff.mp hdisj_not
    refine ⟨liftBlockElt j a, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp haHj).2, ?_⟩⟩
    exact (mem_embedInBlock j S _).mpr ⟨a, haS, rfl⟩

private theorem mem_kSATToHittingSet_sets {n p q : ℕ} (hp : 1 ≤ p)
    (henc : 2 ^ p ≤ Nat.choose q (q / 2)) (φ : CNF n)
    (S : Finset (Fin (((n + p - 1) / p) * q))) :
    S ∈ (kSATToHittingSet p q hp henc φ).sets ↔
      (∃ j : Fin ((n + p - 1) / p), S ∈
        ((Finset.univ : Finset (Fin q)).powersetCard (q - q / 2 + 1)).toList.map (embedInBlock j)) ∨
      (∃ j : Fin ((n + p - 1) / p), ∃ T ∈ blockSubsetList q,
        (∀ v ∈ allBoolVecs p, encBoolVec henc v = T →
          ∃ o : Fin p, n ≤ j.val * p + o.val ∧ v o = true) ∧
        blockCompl j T = S) ∨
      (∃ C ∈ φ, S ∈ clauseBadSets p ((n + p - 1) / p) q hp rfl henc C) := by
  unfold kSATToHittingSet blockForceSets
  simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq, Finset.mem_toList, or_assoc, and_assoc]

private theorem isHittingSet_kSAT_iff {n : ℕ} (p q : ℕ) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (henc : 2 ^ p ≤ Nat.choose q (q / 2)) (φ : CNF n)
    (H : Finset (Fin (((n + p - 1) / p) * q))) :
    IsHittingSet (kSATToHittingSet p q hp henc φ) H ↔
      H.card = ((n + p - 1) / p) * (q / 2) ∧
        ∃ g : Fin ((n + p - 1) / p) → (Fin p → Bool),
          (∀ (j : Fin ((n + p - 1) / p)) (o : Fin p), n ≤ j.val * p + o.val → g j o = false) ∧
          H = encodeBlockAssign henc g ∧ cnfHolds (unblockAssign p n _ hp rfl g) φ := by
  let t := (n + p - 1) / p
  constructor
  · rintro ⟨hcard, hhit⟩
    have hblock_ge : ∀ j : Fin t, q / 2 ≤ (embedInBlock j Finset.univ ∩ H).card := by
      intro j
      refine (hittingSet_cardForce_iff hq j H).mp fun S hS => ?_
      exact hhit S ((mem_kSATToHittingSet_sets hp henc φ S).mpr (Or.inl ⟨j, hS⟩))
    have hsum_eq : (∑ j : Fin t, (embedInBlock j Finset.univ ∩ H).card) =
        ((Finset.univ : Finset (Fin t)).biUnion fun j => embedInBlock j Finset.univ ∩ H).card := by
      symm
      refine Finset.card_biUnion fun j₁ _ j₂ _ hne =>
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
          (embedInBlock_disjoint hne _ _)
    have hbi_sub : (Finset.univ : Finset (Fin t)).biUnion
        (fun j => embedInBlock j Finset.univ ∩ H) ⊆ H :=
      Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right
    have hsum_le : (∑ j : Fin t, (embedInBlock j Finset.univ ∩ H).card) ≤ H.card := by
      rw [hsum_eq]; exact Finset.card_le_card hbi_sub
    have hsum_ge : t * (q / 2) ≤ ∑ j : Fin t, (embedInBlock j Finset.univ ∩ H).card := by
      calc t * (q / 2) = ∑ _j : Fin t, q / 2 := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
        _ ≤ ∑ j : Fin t, (embedInBlock j Finset.univ ∩ H).card := Finset.sum_le_sum fun j _ => hblock_ge j
    have hcard_eq : H.card = t * (q / 2) := by
      have hxs : (kSATToHittingSet p q hp henc φ).s = t * (q / 2) := rfl
      rw [hxs] at hcard
      exact le_antisymm hcard (le_trans hsum_ge hsum_le)
    have hblock_eq : ∀ j : Fin t, (embedInBlock j Finset.univ ∩ H).card = q / 2 := by
      intro j
      by_contra hne
      have hlt_sum : t * (q / 2) < ∑ i : Fin t, (embedInBlock i Finset.univ ∩ H).card := by
        calc t * (q / 2) = ∑ _i : Fin t, q / 2 := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
          _ < ∑ i : Fin t, (embedInBlock i Finset.univ ∩ H).card :=
              Finset.sum_lt_sum (fun i _ => hblock_ge i)
                ⟨j, Finset.mem_univ _, lt_of_le_of_ne (hblock_ge j) (Ne.symm hne)⟩
      omega
    have hH_part : H = (Finset.univ : Finset (Fin t)).biUnion
        (fun j => embedInBlock j Finset.univ ∩ H) := by
      symm; refine Finset.eq_of_subset_of_card_le hbi_sub ?_; rw [← hsum_eq, hcard_eq]; exact hsum_ge
    let Hj : Fin t → Finset (Fin q) := fun j =>
      (Finset.univ : Finset (Fin q)).filter fun a => liftBlockElt j a ∈ H
    have hHj_inter : ∀ j, embedInBlock j Finset.univ ∩ H = embedInBlock j (Hj j) := by
      intro j; ext z
      simp only [Finset.mem_inter, mem_embedInBlock, Finset.mem_univ, true_and, Hj, Finset.mem_filter]
      exact ⟨fun ⟨⟨a, ha⟩, hz⟩ => ⟨a, ha ▸ hz, ha⟩, fun ⟨a, hz, ha⟩ => ⟨⟨a, ha⟩, ha ▸ hz⟩⟩
    have hHj_card : ∀ j, (Hj j).card = q / 2 := fun j => by
      have := hblock_eq j; rwa [hHj_inter j, card_embedInBlock] at this
    have hHj_enc : ∀ j, ∃ v : Fin p → Bool,
        encBoolVec henc v = Hj j ∧ ∀ o : Fin p, n ≤ j.val * p + o.val → v o = false := by
      intro j; by_contra hno
      have hall_bad : ∀ v ∈ allBoolVecs p, encBoolVec henc v = Hj j →
          ∃ o : Fin p, n ≤ j.val * p + o.val ∧ v o = true := by
        intro v _ hv; by_contra hok; push Not at hok
        exact hno ⟨v, hv, fun o ho => Bool.eq_false_iff.mpr (hok o ho)⟩
      have hmem_unused : blockCompl j (Hj j) ∈ (kSATToHittingSet p q hp henc φ).sets := by
        refine (mem_kSATToHittingSet_sets hp henc φ _).mpr (Or.inr (Or.inl ⟨j, Hj j, ?_, hall_bad, rfl⟩))
        exact Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hHj_card j⟩)
      obtain ⟨z, hz⟩ := hhit _ hmem_unused
      have hz' : z ∈ H ∧ z ∈ blockCompl j (Hj j) := Finset.mem_inter.mp hz
      obtain ⟨a, haS, rfl⟩ := (mem_embedInBlock j _ _).mp hz'.2
      exact (Finset.mem_sdiff.mp haS).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'.1⟩)
    let g : Fin t → (Fin p → Bool) := fun j => Classical.choose (hHj_enc j)
    have hg_enc : ∀ j, encBoolVec henc (g j) = Hj j := fun j => (Classical.choose_spec (hHj_enc j)).1
    have hg_pad : ∀ (j : Fin t) (o : Fin p), n ≤ j.val * p + o.val → g j o = false :=
      fun j o ho => (Classical.choose_spec (hHj_enc j)).2 o ho
    have hH_enc : H = encodeBlockAssign henc g := by
      rw [hH_part]; unfold encodeBlockAssign
      exact Finset.biUnion_congr rfl fun j _ => by rw [hHj_inter j, hg_enc j]
    refine ⟨hcard_eq, g, hg_pad, hH_enc, fun C hC => ?_⟩
    by_contra hbad
    let bs : List (Fin t) := (C.image fun l => (varToBlockOffset p n t hp rfl l.var).1).toList
    obtain ⟨f, hf_mem, hf_agree⟩ := exists_agree_listBlockMaps g bs (Finset.nodup_toList _)
    have hf_bad : (!decide (clauseHolds (unblockAssign p n ((n + p - 1) / p) hp rfl f) C)) = true := by
      have hnf : ¬ clauseHolds (unblockAssign p n ((n + p - 1) / p) hp rfl f) C := by
        rintro ⟨l, hlC, hlval⟩; apply hbad; refine ⟨l, hlC, ?_⟩
        have hj_bs : (varToBlockOffset p n t hp rfl l.var).1 ∈ bs :=
          Finset.mem_toList.mpr (Finset.mem_image_of_mem _ hlC)
        dsimp only [unblockAssign] at hlval ⊢; rwa [← hf_agree _ hj_bs]
      rw [decide_eq_false hnf]; rfl
    have hS_mem : bs.foldr (fun j acc => blockCompl j (encBoolVec henc (f j)) ∪ acc) ∅ ∈
        (kSATToHittingSet p q hp henc φ).sets := by
      refine (mem_kSATToHittingSet_sets hp henc φ _).mpr (Or.inr (Or.inr ⟨C, hC, ?_⟩))
      exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf_mem, hf_bad⟩, rfl⟩
    obtain ⟨z, hz⟩ := hhit _ hS_mem
    have hz' := Finset.mem_inter.mp hz
    obtain ⟨j, hj_bs, hz_compl⟩ := (mem_foldr_union_iff bs
      (fun j => blockCompl j (encBoolVec henc (f j))) z).mp hz'.2
    have hzH := hz'.1
    rw [hH_enc] at hzH
    obtain ⟨a, ha_enc, rfl⟩ := (mem_embedInBlock j _ _).mp hz_compl
    have hmem_inter : liftBlockElt j a ∈ encodeBlockAssign henc g ∩ embedInBlock j Finset.univ :=
      Finset.mem_inter.mpr ⟨hzH, (mem_embedInBlock j _ _).mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
    rw [encodeBlockAssign_inter henc g j Finset.univ, Finset.inter_univ, mem_embedInBlock] at hmem_inter
    obtain ⟨a', ha', heq⟩ := hmem_inter
    have ha_eq : a' = a := (liftBlockElt_eq_iff.mp heq).2
    subst ha_eq; rw [hf_agree j hj_bs] at ha_enc
    exact (Finset.mem_sdiff.mp ha_enc).2 ha'
  · rintro ⟨hcard, g, hg_pad, rfl, hsat⟩
    refine ⟨le_of_eq hcard, ?_⟩
    change ∀ S : Finset (Fin (((n + p - 1) / p) * q)),
      S ∈ (kSATToHittingSet p q hp henc φ).sets → (encodeBlockAssign henc g ∩ S).Nonempty
    intro S hS
    rcases (mem_kSATToHittingSet_sets hp henc φ S).mp hS with ⟨j, hj⟩ | ⟨j, T, hT, hbad, rfl⟩ |
        ⟨C, hC, hS_cl⟩
    · refine (hittingSet_cardForce_iff hq j (encodeBlockAssign henc g)).mpr ?_ S hj
      rw [Finset.inter_comm (embedInBlock j Finset.univ), encodeBlockAssign_inter henc g j Finset.univ,
        Finset.inter_univ, card_embedInBlock, encBoolVec_card]
    · have hne : encBoolVec henc (g j) ≠ T := fun heq => by
        obtain ⟨o, ho_le, ho_true⟩ := hbad (g j) (mem_allBoolVecs _) heq
        rw [hg_pad j o ho_le] at ho_true; cases ho_true
      have hnot_sub : ¬ (encBoolVec henc (g j) ⊆ T) := fun hsub =>
        hne (Finset.eq_of_subset_of_card_le hsub (by rw [encBoolVec_card, mem_blockSubsetList_card hT]))
      obtain ⟨a, ha1, ha2⟩ := Finset.not_subset.mp hnot_sub
      refine ⟨liftBlockElt j a, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, (mem_embedInBlock j _ _).mpr ⟨a, ha1, rfl⟩⟩
      · exact (mem_embedInBlock j _ _).mpr ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha2⟩, rfl⟩
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hS_cl
      rw [List.mem_filter] at hf
      have hex_var : ∃ l ∈ C, g (varToBlockOffset p n t hp rfl l.var).1 ≠
          f (varToBlockOffset p n t hp rfl l.var).1 := by
        by_contra hsame; push Not at hsame
        have hholds : clauseHolds (unblockAssign p n ((n + p - 1) / p) hp rfl f) C := by
          obtain ⟨l, hlC, hlval⟩ := hsat C hC
          refine ⟨l, hlC, ?_⟩
          dsimp only [unblockAssign] at hlval ⊢; rwa [← hsame l hlC]
        have hf2 := hf.2
        rw [decide_eq_true hholds] at hf2
        cases hf2
      obtain ⟨l, hlC, hne⟩ := hex_var
      let j := (varToBlockOffset p n ((n + p - 1) / p) hp rfl l.var).1
      have hnot_sub : ¬ (encBoolVec henc (g j) ⊆ encBoolVec henc (f j)) := fun hsub =>
        hne (encBoolVec_inj henc (Finset.eq_of_subset_of_card_le hsub
          (by rw [encBoolVec_card, encBoolVec_card])))
      obtain ⟨a, ha1, ha2⟩ := Finset.not_subset.mp hnot_sub
      refine ⟨liftBlockElt j a, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, (mem_embedInBlock j _ _).mpr ⟨a, ha1, rfl⟩⟩
      · rw [mem_foldr_union_iff]
        exact ⟨j, Finset.mem_toList.mpr (Finset.mem_image_of_mem _ hlC),
          (mem_embedInBlock j _ _).mpr ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha2⟩, rfl⟩⟩

private theorem encodeBlockAssign_inj {t p q : ℕ} (henc : 2 ^ p ≤ Nat.choose q (q / 2)) :
    Function.Injective (encodeBlockAssign (t := t) henc) := by
  intro g₁ g₂ h
  funext j
  apply encBoolVec_inj henc
  have heq : embedInBlock j (encBoolVec henc (g₁ j)) = embedInBlock j (encBoolVec henc (g₂ j)) := by
    have h1 := encodeBlockAssign_inter henc g₁ j Finset.univ
    have h2 := encodeBlockAssign_inter henc g₂ j Finset.univ
    rw [Finset.inter_univ] at h1 h2
    rw [← h1, ← h2, h]
  ext a
  have ha1 : liftBlockElt j a ∈ embedInBlock j (encBoolVec henc (g₁ j)) ↔ a ∈ encBoolVec henc (g₁ j) := by
    rw [mem_embedInBlock]
    exact ⟨fun ⟨b, hb, he⟩ => (liftBlockElt_eq_iff.mp he).2 ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩
  have ha2 : liftBlockElt j a ∈ embedInBlock j (encBoolVec henc (g₂ j)) ↔ a ∈ encBoolVec henc (g₂ j) := by
    rw [mem_embedInBlock]
    exact ⟨fun ⟨b, hb, he⟩ => (liftBlockElt_eq_iff.mp he).2 ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩
  rw [← ha1, ← ha2, heq]

/-- Every valid hitting set of `kSATToHittingSet p q hp henc φ` attains exact budget `s`. -/
theorem kSATToHittingSet_card_eq {n : ℕ} (p q : ℕ) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (henc : 2 ^ p ≤ Nat.choose q (q / 2)) (φ : CNF n)
    {H : Finset (Fin (((n + p - 1) / p) * q))}
    (hH : IsHittingSet (kSATToHittingSet p q hp henc φ) H) :
    H.card = (kSATToHittingSet p q hp henc φ).s :=
  ((isHittingSet_kSAT_iff p q hp hq henc φ H).mp hH).1

/-- **Exact `1-to-1` Bijection `kSAT` `≃` `HittingSet` (`kSAT_to_hittingSet_equiv`).** -/
noncomputable def kSAT_to_hittingSet_equiv {n : ℕ} (p q : ℕ) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (henc : 2 ^ p ≤ Nat.choose q (q / 2)) (φ : CNF n) :
    { σ : Assignment n // cnfHolds σ φ } ≃
      { H : Finset (Fin (((n + p - 1) / p) * q)) //
          IsHittingSet (kSATToHittingSet p q hp henc φ) H } :=
  let t := (n + p - 1) / p
  let pack : Assignment n → (Fin t → (Fin p → Bool)) := fun σ j o =>
    if h : j.val * p + o.val < n then σ ⟨j.val * p + o.val, h⟩ else false
  let unpack : (Fin t → (Fin p → Bool)) → Assignment n := unblockAssign p n t hp rfl
  have hunpack_pack : ∀ σ, unpack (pack σ) = σ := by
    intro σ; funext v
    dsimp only [unpack, unblockAssign, pack, varToBlockOffset]
    have heq : v.val / p * p + v.val % p = v.val := by rw [mul_comm]; exact Nat.div_add_mod v.val p
    simp only [heq, v.isLt, ↓reduceDIte, Fin.eta]
  { toFun := fun σ =>
      ⟨encodeBlockAssign henc (pack σ.1),
        (isHittingSet_kSAT_iff p q hp hq henc φ _).mpr
          ⟨encodeBlockAssign_card henc _, pack σ.1, fun j o ho => by
              dsimp only [pack]; simp [not_lt_of_ge ho],
            rfl, by
              have hs : unblockAssign p n ((n + p - 1) / p) hp rfl (pack σ.1) = σ.1 :=
                hunpack_pack σ.1
              rw [hs]; exact σ.2⟩⟩
    invFun := fun H =>
      let g := Classical.choose ((isHittingSet_kSAT_iff p q hp hq henc φ H.1).mp H.2).2
      ⟨unpack g, (Classical.choose_spec ((isHittingSet_kSAT_iff p q hp hq henc φ H.1).mp H.2).2).2.2⟩
    left_inv := fun σ => by
      ext v; dsimp only
      have hex := ((isHittingSet_kSAT_iff p q hp hq henc φ (encodeBlockAssign henc (pack σ.1))).mp
        ((isHittingSet_kSAT_iff p q hp hq henc φ _).mpr
          ⟨encodeBlockAssign_card henc _, pack σ.1, fun j o ho => by
              dsimp only [pack]; simp [not_lt_of_ge ho],
            rfl, by
              have hs : unblockAssign p n ((n + p - 1) / p) hp rfl (pack σ.1) = σ.1 :=
                hunpack_pack σ.1
              rw [hs]; exact σ.2⟩)).2
      have hge := encodeBlockAssign_inj henc (Classical.choose_spec hex).2.1.symm
      exact (congrFun (congrArg unpack hge) v).trans (congrFun (hunpack_pack σ.1) v)
    right_inv := fun H => by
      apply Subtype.ext; dsimp only
      have hex := ((isHittingSet_kSAT_iff p q hp hq henc φ H.1).mp H.2).2
      let g := Classical.choose hex
      have hg_pad := (Classical.choose_spec hex).1
      have hg : H.1 = encodeBlockAssign henc g := (Classical.choose_spec hex).2.1
      have hpack : pack (unpack g) = g := by
        funext j o
        dsimp only [pack, unpack, unblockAssign, varToBlockOffset]
        split_ifs with hlt
        · have hdiv : (j.val * p + o.val) / p = j.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt o.isLt, Nat.add_zero]
          have hmod : (j.val * p + o.val) % p = o.val := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt o.isLt]
          congr 1; exact Fin.ext hdiv; exact Fin.ext hmod
        · exact (hg_pad j o (le_of_not_gt hlt)).symm
      rw [hpack, ← hg] }

/-- **Parsimonious Counting, Parity, & Decision Preservation (`kSAT_to_hittingSet_parsimonious`).** -/
theorem kSAT_to_hittingSet_parsimonious {n : ℕ} (p q : ℕ) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (henc : 2 ^ p ≤ Nat.choose q (q / 2)) (φ : CNF n) :
    satCountCNF φ = hittingSetCount (kSATToHittingSet p q hp henc φ) ∧
    satCountCNF φ % 2 = hittingSetCount (kSATToHittingSet p q hp henc φ) % 2 ∧
    (Satisfiable φ ↔ HasHittingSet (kSATToHittingSet p q hp henc φ)) := by
  have heq : satCountCNF φ = hittingSetCount (kSATToHittingSet p q hp henc φ) := by
    unfold satCountCNF hittingSetCount
    have e1 : { σ : Assignment n // σ ∈ (Finset.univ : Finset (Assignment n)).filter fun σ => cnfHolds σ φ } ≃
        { σ : Assignment n // cnfHolds σ φ } :=
      ⟨fun ⟨σ, h⟩ => ⟨σ, (Finset.mem_filter.mp h).2⟩,
       fun ⟨σ, h⟩ => ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩, fun _ => rfl, fun _ => rfl⟩
    have e2 : { H : Finset (Fin _) // IsHittingSet (kSATToHittingSet p q hp henc φ) H } ≃
        { H : Finset (Fin _) // H ∈ (Finset.univ : Finset (Finset (Fin _))).filter fun H =>
          IsHittingSet (kSATToHittingSet p q hp henc φ) H } :=
      ⟨fun ⟨H, h⟩ => ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩,
       fun ⟨H, h⟩ => ⟨H, (Finset.mem_filter.mp h).2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr ((e1.trans (kSAT_to_hittingSet_equiv p q hp hq henc φ)).trans e2)
  refine ⟨heq, congrArg (· % 2) heq, ?_⟩
  rw [← satCountCNF_pos_iff, ← hittingSetCount_pos_iff, heq]

/-- Universe size & description-size bounds for `kSATToHittingSet`. -/
theorem kSATToHittingSet_bounds {k n : ℕ} (p q : ℕ) (hp : 1 ≤ p)
    (henc : 2 ^ p ≤ Nat.choose q (q / 2)) (φ : CNF n) (hφ : IsKCNF k φ) :
    (kSATToHittingSet p q hp henc φ).u ≤ (q * n) / p + q ∧
    hittingSetSize (kSATToHittingSet p q hp henc φ) + 1 ≤
      (2 ^ (q + 2) + (2 ^ p) ^ k + q + 2) * (φ.card + n + 1) := by
  let t := (n + p - 1) / p
  have ht_le_div : t ≤ n / p + 1 := by
    have hdiv := Nat.div_add_mod n p
    have hmod : n % p < p := Nat.mod_lt n hp
    have hmul : n + p - 1 < (n / p + 2) * p := by
      have : (n / p + 2) * p = p * (n / p) + p + p := by ring
      omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp).mpr hmul)
  have hnp_q : (n / p) * q ≤ (q * n) / p := by
    rw [Nat.le_div_iff_mul_le hp]
    calc (n / p) * q * p = ((n / p) * p) * q := by ring
      _ ≤ n * q := Nat.mul_le_mul_right q (Nat.div_mul_le_self n p)
      _ = q * n := mul_comm n q
  have hu_le : (kSATToHittingSet p q hp henc φ).u ≤ (q * n) / p + q := by
    change t * q ≤ (q * n) / p + q
    calc t * q ≤ (n / p + 1) * q := Nat.mul_le_mul_right q ht_le_div
      _ = (n / p) * q + q := by ring
      _ ≤ (q * n) / p + q := Nat.add_le_add_right hnp_q q
  have ht_le_n : t ≤ n + 1 := le_trans ht_le_div (Nat.add_le_add_right (Nat.div_le_self n p) 1)
  have hu_le_n : t * q ≤ q * (n + 1) := (Nat.mul_le_mul_right q ht_le_n).trans_eq (mul_comm _ _)
  have hcardSets_len :
      ((List.finRange t).flatMap fun j =>
        ((Finset.univ : Finset (Fin q)).powersetCard (q - q / 2 + 1)).toList.map
          (embedInBlock j)).length ≤ (n + 1) * 2 ^ q := by
    rw [List.length_flatMap]
    calc (((List.finRange t).map fun j =>
            (((Finset.univ : Finset (Fin q)).powersetCard (q - q / 2 + 1)).toList.map
              (embedInBlock j)).length).sum)
        ≤ ((List.finRange t).map fun _ => 2 ^ q).sum := by
            refine List.sum_le_sum fun j _ => ?_
            rw [List.length_map, Finset.length_toList]
            calc (((Finset.univ : Finset (Fin q)).powersetCard (q - q / 2 + 1)).card)
                ≤ (Finset.univ : Finset (Fin q)).powerset.card :=
                    Finset.card_le_card fun T hT =>
                      Finset.mem_powerset.mpr (Finset.subset_univ _)
              _ = 2 ^ q := by rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
      _ = t * 2 ^ q := by rw [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
      _ ≤ (n + 1) * 2 ^ q := Nat.mul_le_mul_right _ ht_le_n
  have hunused_len :
      ((List.finRange t).flatMap fun j =>
        ((blockSubsetList q).filter fun T =>
          decide (∀ v ∈ allBoolVecs p,
            encBoolVec henc v = T → ∃ o : Fin p, n ≤ j.val * p + o.val ∧ v o = true)).map
          (blockCompl j)).length ≤ (n + 1) * 2 ^ q := by
    rw [List.length_flatMap]
    have hch : Nat.choose q (q / 2) ≤ 2 ^ q :=
      calc Nat.choose q (q / 2) ≤ ∑ r ∈ Finset.range (q + 1), Nat.choose q r :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self q 2)))
        _ = 2 ^ q := Nat.sum_range_choose q
    calc (((List.finRange t).map fun j =>
            (((blockSubsetList q).filter fun T =>
              decide (∀ v ∈ allBoolVecs p,
                encBoolVec henc v = T → ∃ o : Fin p, n ≤ j.val * p + o.val ∧ v o = true)).map
              (blockCompl j)).length).sum)
        ≤ ((List.finRange t).map fun _ => 2 ^ q).sum := by
            refine List.sum_le_sum fun j _ => ?_
            rw [List.length_map]
            exact le_trans (List.length_filter_le _ _) (by rw [length_blockSubsetList]; exact hch)
      _ = t * 2 ^ q := by rw [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
      _ ≤ (n + 1) * 2 ^ q := Nat.mul_le_mul_right _ ht_le_n
  have hcl_len : (φ.toList.flatMap (clauseBadSets p t q hp rfl henc)).length ≤ φ.card * (2 ^ p) ^ k := by
    rw [List.length_flatMap]
    have hitem : ∀ C ∈ φ.toList, (clauseBadSets p t q hp rfl henc C).length ≤ (2 ^ p) ^ k := by
      intro C hC
      rw [Finset.mem_toList] at hC
      unfold clauseBadSets; rw [List.length_map]
      have hf := List.length_filter_le
        (fun f => !decide (clauseHolds (unblockAssign p n t hp rfl f) C))
        (listBlockMaps (p := p) (C.image fun l => (varToBlockOffset p n t hp rfl l.var).1).toList)
      rw [length_listBlockMaps] at hf
      have hbs_le : (C.image fun l => (varToBlockOffset p n t hp rfl l.var).1).toList.length ≤ k := by
        rw [Finset.length_toList]; exact Finset.card_image_le.trans (hφ C hC)
      exact hf.trans (Nat.pow_le_pow_right Nat.one_le_two_pow hbs_le)
    calc (φ.toList.map fun C => (clauseBadSets p t q hp rfl henc C).length).sum
        ≤ (φ.toList.map fun _ => (2 ^ p) ^ k).sum := List.sum_le_sum fun C hC => hitem C hC
      _ = φ.card * (2 ^ p) ^ k := by
          rw [List.map_const', List.sum_replicate, Finset.length_toList, smul_eq_mul]
  refine ⟨hu_le, ?_⟩
  unfold hittingSetSize kSATToHittingSet
  dsimp only [t] at hu_le_n hcardSets_len hunused_len hcl_len
  simp only [List.length_append, blockForceSets]
  have h2q : 2 ^ (q + 2) = 4 * 2 ^ q := by rw [pow_add]; ring
  rw [h2q]
  have hn1_le : n + 1 ≤ φ.card + n + 1 := by omega
  have h1 : (n + p - 1) / p * q ≤ q * (φ.card + n + 1) :=
    hu_le_n.trans (Nat.mul_le_mul_left q hn1_le)
  have h2 : ((List.finRange ((n + p - 1) / p)).flatMap fun j =>
      ((Finset.univ : Finset (Fin q)).powersetCard (q - q / 2 + 1)).toList.map
        (embedInBlock j)).length ≤ (φ.card + n + 1) * 2 ^ q :=
    hcardSets_len.trans (Nat.mul_le_mul_right _ hn1_le)
  have h3 : ((List.finRange ((n + p - 1) / p)).flatMap fun j =>
      ((blockSubsetList q).filter fun T =>
        decide (∀ v ∈ allBoolVecs p,
          encBoolVec henc v = T → ∃ o : Fin p, n ≤ j.val * p + o.val ∧ v o = true)).map
        (blockCompl j)).length ≤ (φ.card + n + 1) * 2 ^ q :=
    hunused_len.trans (Nat.mul_le_mul_right _ hn1_le)
  have h4 : (φ.toList.flatMap (clauseBadSets p ((n + p - 1) / p) q hp rfl henc)).length ≤
      (φ.card + n + 1) * (2 ^ p) ^ k :=
    hcl_len.trans (Nat.mul_le_mul_right _ (by omega))
  have h5 : 1 ≤ 2 * (φ.card + n + 1) := by omega
  calc (n + p - 1) / p * q +
        (((List.finRange ((n + p - 1) / p)).flatMap fun j =>
            ((Finset.univ : Finset (Fin q)).powersetCard (q - q / 2 + 1)).toList.map
              (embedInBlock j)).length +
          ((List.finRange ((n + p - 1) / p)).flatMap fun j =>
            ((blockSubsetList q).filter fun T =>
              decide (∀ v ∈ allBoolVecs p,
                encBoolVec henc v = T → ∃ o : Fin p, n ≤ j.val * p + o.val ∧ v o = true)).map
              (blockCompl j)).length +
          (φ.toList.flatMap (clauseBadSets p ((n + p - 1) / p) q hp rfl henc)).length) + 1
      ≤ q * (φ.card + n + 1) + ((φ.card + n + 1) * 2 ^ q + (φ.card + n + 1) * 2 ^ q +
          (φ.card + n + 1) * (2 ^ p) ^ k) + 2 * (φ.card + n + 1) := by omega
    _ = (2 * 2 ^ q + (2 ^ p) ^ k + q + 2) * (φ.card + n + 1) := by ring
    _ ≤ (4 * 2 ^ q + (2 ^ p) ^ k + q + 2) * (φ.card + n + 1) := by nlinarith

/-- Set Cover instance: universe `Fin m`, `t` indexed sets, and budget `s`. -/
structure SetCoverInst : Type where
  -- Universe size `|U|`.
  m : ℕ
  -- Number of candidate sets `|ℱ|`.
  t : ℕ
  -- Candidate sets `S_j ⊆ Fin m`.
  sets : Fin t → Finset (Fin m)
  -- Budget on number of selected sets.
  s : ℕ

/-- Decidable set-cover predicate. -/
def IsSetCover (x : SetCoverInst) (C : Finset (Fin x.t)) : Prop :=
  C.card ≤ x.s ∧ ∀ e : Fin x.m, ∃ j ∈ C, e ∈ x.sets j

/-- Decidability of `IsSetCover x C`. -/
instance instDecidableIsSetCover (x : SetCoverInst) (C : Finset (Fin x.t)) :
    Decidable (IsSetCover x C) := by
  unfold IsSetCover; infer_instance

/-- Decision predicate for `SetCover`. -/
def HasSetCover (x : SetCoverInst) : Prop := ∃ C : Finset (Fin x.t), IsSetCover x C

/-- Exact count `#SET-COVER(x)`. -/
def setCoverCount (x : SetCoverInst) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin x.t))).filter fun C => IsSetCover x C).card

/-- Input description size `x.m + x.t` for `SetCoverInst`. -/
def setCoverSize (x : SetCoverInst) : ℕ := x.m + x.t

/-- `SetCover` parameterized by number of sets `|ℱ| = x.t`. -/
def setCoverSetsProblem : ParamProblem where
  Inst := SetCoverInst; param x := x.t; size := setCoverSize; Yes := HasSetCover

/-- Parity `⊕-SetCover` parameterized by number of sets `|ℱ| = x.t`. -/
def setCoverSetsParityProblem : ParamProblem where
  Inst := SetCoverInst; param x := x.t; size := setCoverSize; Yes x := setCoverCount x % 2 = 1

/-- `SetCover` parameterized by universe size `|U| = x.m`. -/
def setCoverUnivProblem : ParamProblem where
  Inst := SetCoverInst; param x := x.m; size := setCoverSize; Yes := HasSetCover

/-- **Set Cover Conjecture (`SCC` of `CDLMNOPSW '16`).** -/
def SetCoverConjecture (M : TimeModel) : Prop :=
  ∀ b, 1 ≤ b → ¬ InTime M setCoverUnivProblem (b - 1) b

/-- Dualize a `HittingSetInst` to a `SetCoverInst` with `|ℱ| = x.u` and `|U'| = x.sets.length`. -/
def hittingSetToSetCover (x : HittingSetInst) : SetCoverInst where
  m := x.sets.length
  t := x.u
  sets v := Finset.univ.filter fun idx : Fin x.sets.length => v ∈ x.sets[idx]
  s := x.s

/-- **Exact Dual Bijection `HittingSet(|U|)` `≃` `SetCover(|ℱ|)`
(`hittingSet_equiv_setCover_sets_parsimonious`).** -/
theorem hittingSet_equiv_setCover_sets_parsimonious (x : HittingSetInst) :
    (∀ H, IsHittingSet x H ↔ IsSetCover (hittingSetToSetCover x) H) ∧
    hittingSetCount x = setCoverCount (hittingSetToSetCover x) ∧
    hittingSetCount x % 2 = setCoverCount (hittingSetToSetCover x) % 2 ∧
    (HasHittingSet x ↔ HasSetCover (hittingSetToSetCover x)) ∧
    x.u = (hittingSetToSetCover x).t := by
  have hiff : ∀ H : Finset (Fin x.u), IsHittingSet x H ↔ IsSetCover (hittingSetToSetCover x) H := by
    intro H; unfold IsHittingSet IsSetCover hittingSetToSetCover
    constructor
    · rintro ⟨hcard, hhit⟩
      refine ⟨hcard, fun idx => ?_⟩
      obtain ⟨v, hv⟩ := hhit x.sets[idx] (List.getElem_mem idx.isLt)
      rw [Finset.mem_inter] at hv
      exact ⟨v, hv.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2⟩⟩
    · rintro ⟨hcard, hcov⟩
      refine ⟨hcard, fun S hS => ?_⟩
      obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hS
      obtain ⟨v, hvH, hvmem⟩ := hcov ⟨idx, hidx_lt⟩
      exact ⟨v, Finset.mem_inter.mpr ⟨hvH, (Finset.mem_filter.mp hvmem).2⟩⟩
  have hcnt : hittingSetCount x = setCoverCount (hittingSetToSetCover x) := by
    unfold hittingSetCount setCoverCount hittingSetToSetCover
    dsimp only; congr 1; ext H; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff H
  exact ⟨hiff, hcnt, congrArg (· % 2) hcnt,
    ⟨fun ⟨H, hH⟩ => ⟨H, (hiff H).mp hH⟩, fun ⟨H, hH⟩ => ⟨H, (hiff H).mpr hH⟩⟩, rfl⟩

private theorem blockEncoding_inTime_transfer (M : TimeModel)
    (PYes : (k : ℕ) → (kSAT k).Inst → Prop) (Q : ParamProblem)
    (red : HittingSetInst → Q.Inst)
    (hQ_param : ∀ y, Q.param (red y) = y.u)
    (hQ_size : ∀ y, Q.size (red y) = hittingSetSize y)
    (hcomp : ∀ (k p q : ℕ) (hp : 1 ≤ p) (henc : 2 ^ p ≤ Nat.choose q (q / 2)),
      ∃ U : (kSAT k).Inst → ℕ, ∃ S e : ℕ,
        (∀ x, U x ≤ S * ((kSAT k).size x + 1) ^ e) ∧
        M.Computes (fun x : (kSAT k).Inst => [red (kSATToHittingSet p q hp henc x.2.1)]) U)
    (hcorr : ∀ (k p q : ℕ) (hp : 1 ≤ p) (_hq : 2 ≤ q) (henc : 2 ^ p ≤ Nat.choose q (q / 2))
      (x : (kSAT k).Inst), PYes k x ↔ Q.Yes (red (kSATToHittingSet p q hp henc x.2.1)))
    {c : ℕ} (hc : 1 ≤ c) (hIn : InTime M Q (c - 1) c)
    {k : ℕ} {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) (henc : 2 ^ p ≤ Nat.choose q (q / 2))
    (hbp : 2 * c * q ≤ (2 * c + 1) * p) :
    InTime M ⟨(kSAT k).Inst, (kSAT k).param, (kSAT k).size, PYes k⟩ (2 * c * c - 1) (2 * c * c) := by
  let P : ParamProblem := ⟨(kSAT k).Inst, (kSAT k).param, (kSAT k).size, PYes k⟩
  obtain ⟨T, ⟨K, cExp, hT⟩, hdec⟩ := hIn
  obtain ⟨U, S, eU, hU_bound, hU_comp⟩ := hcomp k p q hp henc
  let mapX : P.Inst → Q.Inst := fun x => red (kSATToHittingSet p q hp henc x.2.1)
  have hcorrP : ∀ x : P.Inst, P.Yes x ↔ ∃ y ∈ [mapX x], Q.Yes y := fun x => by
    simp only [P, List.mem_singleton, exists_eq_left]; exact hcorr k p q hp hq henc x
  have hdecP : M.Decides P (fun x => U x + T (mapX x)) :=
    M.decides_mono (M.oracle (A := P) hU_comp hcorrP hdec) fun x => by
      simp only [List.map_singleton, List.sum_singleton]; exact le_refl _
  refine ⟨fun x => U x + T (mapX x), ?_, hdecP⟩
  let Msize := 2 ^ (q + 2) + (2 ^ p) ^ k + q + 2
  refine ⟨2 ^ (2 * c * c) * (S ^ (2 * c * c) +
      K ^ (2 * c) * 2 ^ (2 * c * (c - 1) * q) * Msize ^ (2 * c * cExp)),
    eU * (2 * c * c) + 2 * c * cExp, fun x => ?_⟩
  let y0 := kSATToHittingSet p q hp henc x.2.1
  let y := mapX x
  obtain ⟨hu_le, hsize_le⟩ := kSATToHittingSet_bounds p q hp henc x.2.1 x.2.2
  have hs1 : 1 ≤ P.size x + 1 := by omega
  have hU_pow : U x ^ (2 * c * c) ≤ S ^ (2 * c * c) * (P.size x + 1) ^ (eU * (2 * c * c)) :=
    calc U x ^ (2 * c * c) ≤ (S * (P.size x + 1) ^ eU) ^ (2 * c * c) := Nat.pow_le_pow_left (hU_bound x) _
      _ = S ^ (2 * c * c) * (P.size x + 1) ^ (eU * (2 * c * c)) := by rw [mul_pow, ← pow_mul]
  have h2cu : 2 * c * y0.u ≤ (2 * c + 1) * x.1 + 2 * c * q := by
    have h1 : (q * x.1) / p * p ≤ q * x.1 := Nat.div_mul_le_self (q * x.1) p
    have hdiv_le : 2 * c * ((q * x.1) / p) ≤ (2 * c + 1) * x.1 := by
      refine Nat.le_of_mul_le_mul_right ?_ hp
      nlinarith
    have hadd_le : 2 * c * y0.u ≤ 2 * c * ((q * x.1) / p + q) := Nat.mul_le_mul_left _ hu_le
    nlinarith
  have hexp_le : 2 * c * (c - 1) * y0.u ≤ (2 * c * c - 1) * x.1 + 2 * c * (c - 1) * q := by
    have hc1 : (c - 1) * (2 * c + 1) ≤ 2 * c * c - 1 := by
      rcases c with _ | c'
      · omega
      · rw [Nat.add_sub_cancel]
        have h1 : c' * (2 * (c' + 1) + 1) + 1 = 2 * c' * c' + 3 * c' + 1 := by ring
        have h2 : 2 * (c' + 1) * (c' + 1) = 2 * c' * c' + 4 * c' + 2 := by ring
        omega
    calc 2 * c * (c - 1) * y0.u = (c - 1) * (2 * c * y0.u) := by ring
      _ ≤ (c - 1) * ((2 * c + 1) * x.1 + 2 * c * q) := Nat.mul_le_mul_left _ h2cu
      _ = (c - 1) * (2 * c + 1) * x.1 + 2 * c * (c - 1) * q := by ring
      _ ≤ (2 * c * c - 1) * x.1 + 2 * c * (c - 1) * q :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hc1) _
  have hT_pow : T y ^ (2 * c * c) ≤
      (K ^ (2 * c) * 2 ^ (2 * c * (c - 1) * q) * Msize ^ (2 * c * cExp)) *
        2 ^ ((2 * c * c - 1) * P.param x) * (P.size x + 1) ^ (2 * c * cExp) := by
    have ht1 : T y ^ c ≤ K * 2 ^ ((c - 1) * y0.u) * (hittingSetSize y0 + 1) ^ cExp := by
      have ht := hT y
      rwa [show Q.param y = y0.u from hQ_param y0, show Q.size y = hittingSetSize y0 from hQ_size y0] at ht
    have hsz_p : (hittingSetSize y0 + 1) ^ (2 * c * cExp) ≤
        Msize ^ (2 * c * cExp) * (P.size x + 1) ^ (2 * c * cExp) :=
      calc (hittingSetSize y0 + 1) ^ (2 * c * cExp)
          ≤ (Msize * (P.size x + 1)) ^ (2 * c * cExp) := Nat.pow_le_pow_left hsize_le _
        _ = Msize ^ (2 * c * cExp) * (P.size x + 1) ^ (2 * c * cExp) := mul_pow _ _ _
    have hpow2 : 2 ^ (2 * c * (c - 1) * y0.u) ≤
        2 ^ (2 * c * (c - 1) * q) * 2 ^ ((2 * c * c - 1) * P.param x) := by
      rw [← pow_add, add_comm]; exact Nat.pow_le_pow_right (by omega) hexp_le
    calc T y ^ (2 * c * c) = (T y ^ c) ^ (2 * c) := by rw [← pow_mul, mul_comm]
      _ ≤ (K * 2 ^ ((c - 1) * y0.u) * (hittingSetSize y0 + 1) ^ cExp) ^ (2 * c) :=
          Nat.pow_le_pow_left ht1 _
      _ = K ^ (2 * c) * 2 ^ (2 * c * (c - 1) * y0.u) * (hittingSetSize y0 + 1) ^ (2 * c * cExp) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm cExp (2 * c),
            show (c - 1) * y0.u * (2 * c) = 2 * c * (c - 1) * y0.u by ring]
      _ ≤ K ^ (2 * c) * (2 ^ (2 * c * (c - 1) * q) * 2 ^ ((2 * c * c - 1) * P.param x)) *
          (Msize ^ (2 * c * cExp) * (P.size x + 1) ^ (2 * c * cExp)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow2) hsz_p
      _ = (K ^ (2 * c) * 2 ^ (2 * c * (c - 1) * q) * Msize ^ (2 * c * cExp)) *
          2 ^ ((2 * c * c - 1) * P.param x) * (P.size x + 1) ^ (2 * c * cExp) := by ring
  have hU_full : U x ^ (2 * c * c) ≤
      S ^ (2 * c * c) * 2 ^ ((2 * c * c - 1) * P.param x) *
        (P.size x + 1) ^ (eU * (2 * c * c) + 2 * c * cExp) := by
    have h2 : 1 ≤ 2 ^ ((2 * c * c - 1) * P.param x) := Nat.one_le_two_pow
    have hsz_pow := Nat.pow_le_pow_right hs1 (show eU * (2 * c * c) ≤ eU * (2 * c * c) + 2 * c * cExp by omega)
    calc U x ^ (2 * c * c)
        ≤ S ^ (2 * c * c) * (P.size x + 1) ^ (eU * (2 * c * c)) := hU_pow
      _ ≤ S ^ (2 * c * c) * ((P.size x + 1) ^ (eU * (2 * c * c) + 2 * c * cExp)) :=
          Nat.mul_le_mul_left _ hsz_pow
      _ ≤ S ^ (2 * c * c) * (P.size x + 1) ^ (eU * (2 * c * c) + 2 * c * cExp) *
            2 ^ ((2 * c * c - 1) * P.param x) := Nat.le_mul_of_pos_right _ h2
      _ = S ^ (2 * c * c) * 2 ^ ((2 * c * c - 1) * P.param x) *
            (P.size x + 1) ^ (eU * (2 * c * c) + 2 * c * cExp) := by ring
  have hT_full : T y ^ (2 * c * c) ≤
      (K ^ (2 * c) * 2 ^ (2 * c * (c - 1) * q) * Msize ^ (2 * c * cExp)) *
        2 ^ ((2 * c * c - 1) * P.param x) * (P.size x + 1) ^ (eU * (2 * c * c) + 2 * c * cExp) :=
    hT_pow.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (by omega)))
  calc (U x + T y) ^ (2 * c * c) ≤ 2 ^ (2 * c * c) * (U x ^ (2 * c * c) + T y ^ (2 * c * c)) :=
        add_pow_le_two_pow _ _ _
    _ ≤ 2 ^ (2 * c * c) *
          (S ^ (2 * c * c) * 2 ^ ((2 * c * c - 1) * P.param x) *
            (P.size x + 1) ^ (eU * (2 * c * c) + 2 * c * cExp) +
          (K ^ (2 * c) * 2 ^ (2 * c * (c - 1) * q) * Msize ^ (2 * c * cExp)) *
            2 ^ ((2 * c * c - 1) * P.param x) * (P.size x + 1) ^ (eU * (2 * c * c) + 2 * c * cExp)) :=
        Nat.mul_le_mul_left _ (add_le_add hU_full hT_full)
    _ = 2 ^ (2 * c * c) * (S ^ (2 * c * c) +
          K ^ (2 * c) * 2 ^ (2 * c * (c - 1) * q) * Msize ^ (2 * c * cExp)) *
          2 ^ ((2 * c * c - 1) * P.param x) * (P.size x + 1) ^ (eU * (2 * c * c) + 2 * c * cExp) := by
        ring

/-- **`SETH` implies `(2 - ε)^{|U|}` hardness for `HittingSet`.** -/
theorem seth_implies_hittingSet_hard (M : TimeModel) (hSETH : SETH M)
    (hcomp : ∀ (k p q : ℕ) (hp : 1 ≤ p) (henc : 2 ^ p ≤ Nat.choose q (q / 2)),
      ∃ U : (kSAT k).Inst → ℕ, ∃ S e : ℕ,
        (∀ x, U x ≤ S * ((kSAT k).size x + 1) ^ e) ∧
        M.Computes (fun x : (kSAT k).Inst => [kSATToHittingSet p q hp henc x.2.1]) U) :
    ∀ c : ℕ, 1 ≤ c → ¬ InTime M hsProblem (c - 1) c := by
  intro c hc hIn
  obtain ⟨p, q, hp, hq, henc, hbp⟩ := exists_block_params_hittingSet (2 * c) (by omega)
  obtain ⟨k, hk⟩ := hSETH (2 * c * c) (by nlinarith)
  apply hk
  exact blockEncoding_inTime_transfer M (fun k x => (kSAT k).Yes x) hsProblem id
    (fun _ => rfl) (fun _ => rfl) hcomp (fun _ p' q' hp' hq' henc' x => by
      simpa [hsProblem, CountParamProblem.toDecision, hsSharpProblem, hittingSetCount_pos_iff] using
        (kSAT_to_hittingSet_parsimonious p' q' hp' hq' henc' x.2.1).2.2)
    hc hIn hp hq henc hbp

/-- **`⊕-SETH` implies `(2 - ε)^{|U|}` hardness for `⊕-HittingSet`.** -/
theorem paritySETH_implies_parityHittingSet_hard (M : TimeModel) (hPSETH : ParitySETH M)
    (hcomp : ∀ (k p q : ℕ) (hp : 1 ≤ p) (henc : 2 ^ p ≤ Nat.choose q (q / 2)),
      ∃ U : (kSAT k).Inst → ℕ, ∃ S e : ℕ,
        (∀ x, U x ≤ S * ((kSAT k).size x + 1) ^ e) ∧
        M.Computes (fun x : (kSAT k).Inst => [kSATToHittingSet p q hp henc x.2.1]) U) :
    ∀ c : ℕ, 1 ≤ c → ¬ InTime M hsParityProblem (c - 1) c := by
  intro c hc hIn
  obtain ⟨p, q, hp, hq, henc, hbp⟩ := exists_block_params_hittingSet (2 * c) (by omega)
  obtain ⟨k, hk⟩ := hPSETH (2 * c * c) (by nlinarith)
  apply hk
  exact blockEncoding_inTime_transfer M (fun k x => (parityKSAT k).Yes x) hsParityProblem id
    (fun _ => rfl) (fun _ => rfl) hcomp (fun _ p' q' hp' hq' henc' x => by
      have h1 := (kSAT_to_hittingSet_parsimonious p' q' hp' hq' henc' x.2.1).2.1
      unfold parityKSAT hsParityProblem CountParamProblem.toParity hsSharpProblem
      dsimp only [id]
      rw [h1]) hc hIn hp hq henc hbp

/-- **`SETH` implies `(2 - ε)^{|ℱ|}` hardness for `SetCover(|ℱ|)`.** -/
theorem seth_implies_setCover_sets_hard (M : TimeModel) (hSETH : SETH M)
    (hcomp : ∀ (k p q : ℕ) (hp : 1 ≤ p) (henc : 2 ^ p ≤ Nat.choose q (q / 2)),
      ∃ U : (kSAT k).Inst → ℕ, ∃ S e : ℕ,
        (∀ x, U x ≤ S * ((kSAT k).size x + 1) ^ e) ∧
        M.Computes (fun x : (kSAT k).Inst =>
          [hittingSetToSetCover (kSATToHittingSet p q hp henc x.2.1)]) U) :
    ∀ c : ℕ, 1 ≤ c → ¬ InTime M setCoverSetsProblem (c - 1) c := by
  intro c hc hIn
  obtain ⟨p, q, hp, hq, henc, hbp⟩ := exists_block_params_hittingSet (2 * c) (by omega)
  obtain ⟨k, hk⟩ := hSETH (2 * c * c) (by nlinarith)
  apply hk
  exact blockEncoding_inTime_transfer M (fun k x => (kSAT k).Yes x) setCoverSetsProblem
    hittingSetToSetCover (fun _ => rfl)
    (fun y => by simp [setCoverSetsProblem, setCoverSize, hittingSetToSetCover, hittingSetSize, Nat.add_comm])
    hcomp (fun _ p' q' hp' hq' henc' x =>
      (kSAT_to_hittingSet_parsimonious p' q' hp' hq' henc' x.2.1).2.2.trans
        (hittingSet_equiv_setCover_sets_parsimonious _).2.2.2.1)
    hc hIn hp hq henc hbp

/-- **`⊕-SETH` implies `(2 - ε)^{|ℱ|}` hardness for `⊕-SetCover(|ℱ|)`.** -/
theorem paritySETH_implies_paritySetCover_sets_hard (M : TimeModel) (hPSETH : ParitySETH M)
    (hcomp : ∀ (k p q : ℕ) (hp : 1 ≤ p) (henc : 2 ^ p ≤ Nat.choose q (q / 2)),
      ∃ U : (kSAT k).Inst → ℕ, ∃ S e : ℕ,
        (∀ x, U x ≤ S * ((kSAT k).size x + 1) ^ e) ∧
        M.Computes (fun x : (kSAT k).Inst =>
          [hittingSetToSetCover (kSATToHittingSet p q hp henc x.2.1)]) U) :
    ∀ c : ℕ, 1 ≤ c → ¬ InTime M setCoverSetsParityProblem (c - 1) c := by
  intro c hc hIn
  obtain ⟨p, q, hp, hq, henc, hbp⟩ := exists_block_params_hittingSet (2 * c) (by omega)
  obtain ⟨k, hk⟩ := hPSETH (2 * c * c) (by nlinarith)
  apply hk
  exact blockEncoding_inTime_transfer M (fun k x => (parityKSAT k).Yes x) setCoverSetsParityProblem
    hittingSetToSetCover (fun _ => rfl)
    (fun y => by simp [setCoverSetsParityProblem, setCoverSize, hittingSetToSetCover, hittingSetSize,
      Nat.add_comm])
    hcomp (fun _ p' q' hp' hq' henc' x => by
      have h1 := (kSAT_to_hittingSet_parsimonious p' q' hp' hq' henc' x.2.1).2.1
      have h2 := (hittingSet_equiv_setCover_sets_parsimonious
        (kSATToHittingSet p' q' hp' henc' x.2.1)).2.2.1
      unfold parityKSAT setCoverSetsParityProblem
      dsimp only
      rw [h1, h2])
    hc hIn hp hq henc hbp

/-! ### Part 3B: `SetCover → SteinerTree` & `SetCover → ConnectedVertexCover` (`CDLMNOPSW '16`) -/

private theorem wSubReachSet_closed {n : ℕ} (E : Finset (WEdge n)) (A : Finset (Fin n))
    (hclosed : ∀ u ∈ A, ∀ v : Fin n, wSubAdj E u v = true → v ∈ A)
    {s : Fin n} (hs : s ∈ A) (k : ℕ) :
    wSubReachSet E s k ⊆ A := by
  induction k with
  | zero =>
      intro v hv
      rw [wSubReachSet, Finset.mem_singleton] at hv
      rwa [hv]
  | succ k ih =>
      intro v hv
      rw [wSubReachSet, wSubReachStep, Finset.mem_union] at hv
      rcases hv with hv | hv
      · exact ih hv
      · rw [Finset.mem_filter] at hv
        rw [List.any_eq_true] at hv
        obtain ⟨u, _, hu⟩ := hv.2
        rw [Bool.and_eq_true, decide_eq_true_eq] at hu
        exact hclosed u (ih hu.1) v hu.2

private theorem wSubAdj_symm {n : ℕ} (E : Finset (WEdge n)) (u v : Fin n) :
    wSubAdj E u v = wSubAdj E v u := by
  dsimp only [wSubAdj]
  rcases lt_trichotomy u v with huv | rfl | hvu
  · have h1 : ¬ v < u := not_lt_of_gt huv
    simp [huv, h1]
  · simp
  · have h1 : ¬ u < v := not_lt_of_gt hvu
    simp [h1, hvu]

private theorem wSubReachSet_self {n : ℕ} (E : Finset (WEdge n)) (u : Fin n) (k : ℕ) :
    u ∈ wSubReachSet E u k :=
  wSubReachSet_mono E u (Nat.zero_le k) (by simp [wSubReachSet])

private theorem wSubReachSet_step_adj_one {n : ℕ} (E : Finset (WEdge n)) {u v : Fin n}
    (huv : wSubAdj E u v = true) :
    v ∈ wSubReachSet E u 1 := by
  rw [wSubReachSet, wSubReachStep, Finset.mem_union]; right
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.any_eq_true.mpr ?_⟩
  exact ⟨u, List.mem_finRange u, Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Finset.mem_singleton_self u), huv⟩⟩

private theorem wSubReachSet_step_adj {n : ℕ} (E : Finset (WEdge n)) {u v : Fin n}
    (huv : wSubAdj E u v = true) :
    v ∈ wSubReachSet E u (n + 1) :=
  wSubReachSet_mono E u (by omega) (wSubReachSet_step_adj_one E huv)

private theorem wSubReachSet_symm {n : ℕ} (E : Finset (WEdge n)) {u v : Fin n}
    (h : v ∈ wSubReachSet E u n) : u ∈ wSubReachSet E v n := by
  have hgen : ∀ k, ∀ w ∈ wSubReachSet E u k, u ∈ wSubReachSet E w n := by
    intro k
    induction k with
    | zero =>
        intro w hw
        rw [wSubReachSet, Finset.mem_singleton] at hw
        rw [hw]
        exact wSubReachSet_self E u n
    | succ k ih =>
        intro w hw
        rw [wSubReachSet, wSubReachStep, Finset.mem_union] at hw
        rcases hw with hw | hw
        · exact ih w hw
        · rw [Finset.mem_filter] at hw
          rw [List.any_eq_true] at hw
          obtain ⟨y, _, hy⟩ := hw.2
          rw [Bool.and_eq_true, decide_eq_true_eq] at hy
          have hwy : y ∈ wSubReachSet E w n := by
            rw [← wSubReachSet_stable E w]
            exact wSubReachSet_step_adj E (by rw [wSubAdj_symm]; exact hy.2)
          exact wSubReachSet_trans E hwy (ih y hy.1)
  exact hgen n v h

/-- Terminal-parameterized Steiner Tree instance (`graph`, `terminals`, and `budget`). -/
structure SteinerTreeInst : Type where
  -- Number of vertices.
  n : ℕ
  -- Undirected weighted graph.
  graph : WeightedGraph n
  -- Terminal vertex set `K`.
  terminals : Finset (Fin n)
  -- Cost budget `B`.
  budget : ℕ

/-- Valid Steiner subgraph solution `E` within budget `st.budget`. -/
def IsSteinerSol (st : SteinerTreeInst) (E : Finset (WEdge st.n)) : Prop :=
  isSteinerSubgraph st.graph st.terminals E = true ∧ wEdgeCost st.graph E ≤ st.budget

/-- Decidability of `IsSteinerSol st E`. -/
instance instDecidableIsSteinerSol (st : SteinerTreeInst) (E : Finset (WEdge st.n)) :
    Decidable (IsSteinerSol st E) := by
  unfold IsSteinerSol; infer_instance

/-- Decision predicate for `SteinerTree`. -/
def HasSteinerTree (st : SteinerTreeInst) : Prop :=
  ∃ E : Finset (WEdge st.n), IsSteinerSol st E

/-- Exact count of valid Steiner subgraphs within budget `st.budget`. -/
def steinerTreeCount (st : SteinerTreeInst) : ℕ :=
  ((Finset.univ : Finset (Finset (WEdge st.n))).filter fun E => IsSteinerSol st E).card

/-- Input description size bound `st.n * st.n + 1` for `SteinerTreeInst`. -/
def steinerTreeSize (st : SteinerTreeInst) : ℕ := st.n * st.n + 1

/-- `SteinerTree` parameterized by number of terminals `|K| = st.terminals.card`. -/
def steinerTreeProblem : ParamProblem where
  Inst := SteinerTreeInst
  param st := st.terminals.card
  size := steinerTreeSize
  Yes := HasSteinerTree

/-- Root vertex `0` in `setCoverToSteiner x`. -/
def scSteinerRoot (x : SetCoverInst) : Fin (x.t + x.m + 1) := ⟨0, by omega⟩

@[simp] private theorem scSteinerRoot_val (x : SetCoverInst) : (scSteinerRoot x).val = 0 := rfl

/-- Candidate-set vertex `1 + j` in `setCoverToSteiner x`. -/
def scSteinerSetV (x : SetCoverInst) (j : Fin x.t) : Fin (x.t + x.m + 1) := ⟨1 + j.val, by omega⟩

@[simp] private theorem scSteinerSetV_val (x : SetCoverInst) (j : Fin x.t) :
    (scSteinerSetV x j).val = 1 + j.val := rfl

/-- Universe-element vertex `1 + x.t + e` in `setCoverToSteiner x`. -/
def scSteinerElemV (x : SetCoverInst) (e : Fin x.m) : Fin (x.t + x.m + 1) :=
  ⟨1 + x.t + e.val, by omega⟩

@[simp] private theorem scSteinerElemV_val (x : SetCoverInst) (e : Fin x.m) :
    (scSteinerElemV x e).val = 1 + x.t + e.val := rfl

/-- Terminal set `{scSteinerRoot x} ∪ {scSteinerElemV x e | e}` of cardinality `x.m + 1`. -/
def setCoverSteinerTerminals (x : SetCoverInst) : Finset (Fin (x.t + x.m + 1)) :=
  insert (scSteinerRoot x) (Finset.univ.image (scSteinerElemV x))

/-- Exact terminal cardinality `|K| = x.m + 1`. -/
theorem card_setCoverSteinerTerminals (x : SetCoverInst) :
    (setCoverSteinerTerminals x).card = x.m + 1 := by
  unfold setCoverSteinerTerminals
  have hnot : scSteinerRoot x ∉ Finset.univ.image (scSteinerElemV x) := by
    intro hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨e, _, he⟩ := hmem
    have hv := congrArg Fin.val he
    simp only [scSteinerRoot_val, scSteinerElemV_val] at hv
    omega
  rw [Finset.card_insert_of_notMem hnot]
  have hinj : Function.Injective (scSteinerElemV x) := by
    intro a b hab
    have hv := congrArg Fin.val hab
    simp only [scSteinerElemV_val] at hv
    exact Fin.ext (by omega)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private def scSteinerDirAdj (x : SetCoverInst) (u v : Fin (x.t + x.m + 1)) : Option ℕ :=
  if u.val = 0 ∧ 1 ≤ v.val ∧ v.val < 1 + x.t then some 1
  else if hu : 1 ≤ u.val ∧ u.val < 1 + x.t ∧ 1 + x.t ≤ v.val then
    if (⟨v.val - (1 + x.t), by omega⟩ : Fin x.m) ∈ x.sets ⟨u.val - 1, by omega⟩ then some (x.s + 1)
    else none
  else none

private theorem scSteinerDirAdj_lt {x : SetCoverInst} {u v : Fin (x.t + x.m + 1)} {w : ℕ}
    (h : scSteinerDirAdj x u v = some w) : u.val < v.val := by
  unfold scSteinerDirAdj at h
  split_ifs at h with h1 h2
  · omega
  · omega

private def scSteinerAdj (x : SetCoverInst) (u v : Fin (x.t + x.m + 1)) : Option ℕ :=
  match scSteinerDirAdj x u v with
  | some w => some w
  | none => scSteinerDirAdj x v u

/-- Weighted Steiner graph for `SetCoverInst x`: root-to-set edges have weight `1` and
set-to-element edges have weight `x.s + 1`. -/
def setCoverToSteinerGraph (x : SetCoverInst) : WeightedGraph (x.t + x.m + 1) where
  adj := scSteinerAdj x
  symm u v := by
    unfold scSteinerAdj
    rcases h1 : scSteinerDirAdj x u v with _ | w1 <;> rcases h2 : scSteinerDirAdj x v u with _ | w2
    · rfl
    · rfl
    · rfl
    · have hl1 := scSteinerDirAdj_lt h1; have hl2 := scSteinerDirAdj_lt h2; omega
  irrefl u := by
    unfold scSteinerAdj
    cases h : scSteinerDirAdj x u u with
    | none => rfl
    | some _ => have := scSteinerDirAdj_lt h; omega

/-- Canonical `CDLMNOPSW '16` `SetCover → SteinerTree` reduction (`|K| = x.m + 1`). -/
def setCoverToSteiner (x : SetCoverInst) : SteinerTreeInst where
  n := x.t + x.m + 1
  graph := setCoverToSteinerGraph x
  terminals := setCoverSteinerTerminals x
  budget := x.s + x.m * (x.s + 1)

private def scRootSetEdge (x : SetCoverInst) (j : Fin x.t) : WEdge (x.t + x.m + 1) :=
  ⟨(scSteinerRoot x, scSteinerSetV x j), by simp [Fin.lt_def]⟩

@[simp] private theorem scRootSetEdge_fst (x : SetCoverInst) (j : Fin x.t) :
    (scRootSetEdge x j).1.1 = scSteinerRoot x := rfl

@[simp] private theorem scRootSetEdge_snd (x : SetCoverInst) (j : Fin x.t) :
    (scRootSetEdge x j).1.2 = scSteinerSetV x j := rfl

private def scSetElemEdge (x : SetCoverInst) (j : Fin x.t) (e : Fin x.m) : WEdge (x.t + x.m + 1) :=
  ⟨(scSteinerSetV x j, scSteinerElemV x e), by simp [Fin.lt_def]; omega⟩

@[simp] private theorem scSetElemEdge_fst (x : SetCoverInst) (j : Fin x.t) (e : Fin x.m) :
    (scSetElemEdge x j e).1.1 = scSteinerSetV x j := rfl

@[simp] private theorem scSetElemEdge_snd (x : SetCoverInst) (j : Fin x.t) (e : Fin x.m) :
    (scSetElemEdge x j e).1.2 = scSteinerElemV x e := rfl

private theorem scRootSetEdge_adj (x : SetCoverInst) (j : Fin x.t) :
    (setCoverToSteinerGraph x).adj (scSteinerRoot x) (scSteinerSetV x j) = some 1 := by
  change scSteinerAdj x (scSteinerRoot x) (scSteinerSetV x j) = some 1
  unfold scSteinerAdj scSteinerDirAdj
  have h : (scSteinerRoot x).val = 0 ∧ 1 ≤ (scSteinerSetV x j).val ∧
      (scSteinerSetV x j).val < 1 + x.t := by simp
  simp only [h, and_self, ↓reduceIte]

private theorem scSetElemEdge_adj (x : SetCoverInst) (j : Fin x.t) (e : Fin x.m) :
    (setCoverToSteinerGraph x).adj (scSteinerSetV x j) (scSteinerElemV x e) =
      if e ∈ x.sets j then some (x.s + 1) else none := by
  have hd : scSteinerDirAdj x (scSteinerSetV x j) (scSteinerElemV x e) =
      if e ∈ x.sets j then some (x.s + 1) else none := by
    unfold scSteinerDirAdj
    have h1 : ¬ ((scSteinerSetV x j).val = 0 ∧ 1 ≤ (scSteinerElemV x e).val ∧
        (scSteinerElemV x e).val < 1 + x.t) := by simp
    have h2 : 1 ≤ (scSteinerSetV x j).val ∧ (scSteinerSetV x j).val < 1 + x.t ∧
        1 + x.t ≤ (scSteinerElemV x e).val := by simp
    have hje : (⟨(scSteinerSetV x j).val - 1, by simp⟩ : Fin x.t) = j := Fin.ext (by simp)
    have hee : (⟨(scSteinerElemV x e).val - (1 + x.t), by simp⟩ : Fin x.m) = e := Fin.ext (by simp)
    by_cases he : e ∈ x.sets j
    · simp only [he, ↓reduceIte]
      split_ifs with ha
      · rfl
      · exfalso; apply ha; rwa [hje, hee]
    · simp only [he, ↓reduceIte]
      split_ifs with ha
      · exfalso; rw [hje, hee] at ha; exact he ha
      · rfl
  have hrev : scSteinerDirAdj x (scSteinerElemV x e) (scSteinerSetV x j) = none := by
    cases hr : scSteinerDirAdj x (scSteinerElemV x e) (scSteinerSetV x j) with
    | none => rfl
    | some _ => have := scSteinerDirAdj_lt hr; simp at this; omega
  change scSteinerAdj x (scSteinerSetV x j) (scSteinerElemV x e) = _
  unfold scSteinerAdj; rw [hd]; split_ifs <;> simp [hrev]

private theorem scSteiner_active_edge_cases (x : SetCoverInst) {p : WEdge (x.t + x.m + 1)}
    (hp : p ∈ activeWEdges (setCoverToSteinerGraph x)) :
    (∃ j : Fin x.t, p = scRootSetEdge x j ∧
        ((setCoverToSteinerGraph x).adj p.1.1 p.1.2).getD 0 = 1) ∨
      (∃ (j : Fin x.t) (e : Fin x.m), e ∈ x.sets j ∧ p = scSetElemEdge x j e ∧
        ((setCoverToSteinerGraph x).adj p.1.1 p.1.2).getD 0 = x.s + 1) := by
  rw [activeWEdges, Finset.mem_filter] at hp
  have hsome := hp.2
  have hlt : p.1.1.val < p.1.2.val := p.2
  change ((scSteinerAdj x p.1.1 p.1.2).isSome) = true at hsome
  unfold scSteinerAdj at hsome
  cases hd : scSteinerDirAdj x p.1.1 p.1.2 with
  | none =>
      rw [hd] at hsome; dsimp only at hsome
      cases hd2 : scSteinerDirAdj x p.1.2 p.1.1 with
      | none => rw [hd2] at hsome; simp at hsome
      | some _ => have := scSteinerDirAdj_lt hd2; omega
  | some w =>
      unfold scSteinerDirAdj at hd
      split_ifs at hd with h1 h2 h3
      · left
        let j : Fin x.t := ⟨p.1.2.val - 1, by omega⟩
        have heq : p = scRootSetEdge x j := Subtype.ext (Prod.ext
          (Fin.ext (by dsimp [scRootSetEdge, scSteinerRoot]; exact h1.1))
          (Fin.ext (by dsimp [j, scRootSetEdge, scSteinerSetV]; omega)))
        refine ⟨j, heq, ?_⟩
        rw [heq]; change ((setCoverToSteinerGraph x).adj (scSteinerRoot x) (scSteinerSetV x j)).getD 0 = 1
        rw [scRootSetEdge_adj]; rfl
      · right
        let j : Fin x.t := ⟨p.1.1.val - 1, by omega⟩
        let e : Fin x.m := ⟨p.1.2.val - (1 + x.t), by omega⟩
        have heq : p = scSetElemEdge x j e := Subtype.ext (Prod.ext
          (Fin.ext (by dsimp [j, scSetElemEdge, scSteinerSetV]; omega))
          (Fin.ext (by dsimp [e, scSetElemEdge, scSteinerElemV]; omega)))
        refine ⟨j, e, h3, heq, ?_⟩
        rw [heq]; change ((setCoverToSteinerGraph x).adj (scSteinerSetV x j) (scSteinerElemV x e)).getD 0 = x.s + 1
        rw [scSetElemEdge_adj]; split_ifs with hm
        · rfl
        · exact absurd h3 hm

private theorem scSteiner_cover_to_sol (x : SetCoverInst) {C : Finset (Fin x.t)}
    (hC : IsSetCover x C) :
    let E : Finset (WEdge (x.t + x.m + 1)) :=
      C.image (scRootSetEdge x) ∪
        (Finset.univ : Finset (Fin x.m)).image fun e =>
          scSetElemEdge x (Classical.choose (hC.2 e)) e
    IsSteinerSol (setCoverToSteiner x) E := by
  intro E
  let pick : Fin x.m → Fin x.t := fun e => Classical.choose (hC.2 e)
  have hpick_mem : ∀ e, pick e ∈ C := fun e => (Classical.choose_spec (hC.2 e)).1
  have hpick_cov : ∀ e, e ∈ x.sets (pick e) := fun e => (Classical.choose_spec (hC.2 e)).2
  have hsub : E ⊆ activeWEdges (setCoverToSteinerGraph x) := by
    intro p hp
    rw [Finset.mem_union] at hp
    rcases hp with hp | hp <;> rw [Finset.mem_image] at hp
    · obtain ⟨j, _, rfl⟩ := hp
      rw [activeWEdges, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      change ((setCoverToSteinerGraph x).adj (scSteinerRoot x) (scSteinerSetV x j)).isSome = true
      rw [scRootSetEdge_adj]; rfl
    · obtain ⟨e, _, rfl⟩ := hp
      rw [activeWEdges, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      change ((setCoverToSteinerGraph x).adj (scSteinerSetV x (pick e)) (scSteinerElemV x e)).isSome = true
      simp only [scSetElemEdge_adj, hpick_cov e, ↓reduceIte]; rfl
  have hto_root : ∀ u ∈ setCoverSteinerTerminals x,
      scSteinerRoot x ∈ wSubReachSet E u (x.t + x.m + 1) := by
    intro u hu
    rw [setCoverSteinerTerminals, Finset.mem_insert] at hu
    rcases hu with rfl | hu
    · exact wSubReachSet_self E _ _
    · rw [Finset.mem_image] at hu; obtain ⟨e, _, rfl⟩ := hu
      have hn1 : 1 ≤ x.t + x.m + 1 := by omega
      have h1 : scSteinerSetV x (pick e) ∈ wSubReachSet E (scSteinerElemV x e) 1 := by
        rw [wSubReachSet, wSubReachStep, Finset.mem_union]; right
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.any_eq_true.mpr ?_⟩
        refine ⟨scSteinerElemV x e, List.mem_finRange _, Bool.and_eq_true_iff.mpr
          ⟨decide_eq_true (Finset.mem_singleton_self _), ?_⟩⟩
        rw [wSubAdj_symm]
        have hlt : scSteinerSetV x (pick e) < scSteinerElemV x e := by simp [Fin.lt_def]; omega
        simp only [wSubAdj, hlt, ↓reduceDIte, decide_eq_true_eq]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩)
      have h2 : scSteinerRoot x ∈ wSubReachSet E (scSteinerSetV x (pick e)) 1 := by
        rw [wSubReachSet, wSubReachStep, Finset.mem_union]; right
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.any_eq_true.mpr ?_⟩
        refine ⟨scSteinerSetV x (pick e), List.mem_finRange _, Bool.and_eq_true_iff.mpr
          ⟨decide_eq_true (Finset.mem_singleton_self _), ?_⟩⟩
        rw [wSubAdj_symm]
        have hlt : scSteinerRoot x < scSteinerSetV x (pick e) := by simp [Fin.lt_def]
        simp only [wSubAdj, hlt, ↓reduceDIte, decide_eq_true_eq]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨pick e, hpick_mem e, rfl⟩)
      exact wSubReachSet_trans E (wSubReachSet_mono E _ hn1 h1) (wSubReachSet_mono E _ hn1 h2)
  have hconn : isSteinerSubgraph (setCoverToSteinerGraph x) (setCoverSteinerTerminals x) E = true := by
    rw [isSteinerSubgraph_iff]
    exact ⟨hsub, fun u hu v hv => wSubReachSet_trans E (hto_root u hu) (wSubReachSet_symm E (hto_root v hv))⟩
  have hcost : wEdgeCost (setCoverToSteinerGraph x) E ≤ x.s + x.m * (x.s + 1) := by
    unfold wEdgeCost
    have hdisj : Disjoint (C.image (scRootSetEdge x))
        ((Finset.univ : Finset (Fin x.m)).image fun e => scSetElemEdge x (pick e) e) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2; rw [Finset.mem_image] at hp1 hp2
      obtain ⟨j1, _, rfl⟩ := hp1; obtain ⟨e, _, heq⟩ := hp2
      have hv := congrArg (fun q => q.1.1.val) heq; simp at hv
    rw [Finset.sum_union hdisj]
    have hsum1 : (∑ p ∈ C.image (scRootSetEdge x),
        ((setCoverToSteinerGraph x).adj p.1.1 p.1.2).getD 0) = C.card := by
      have hinj : Function.Injective (scRootSetEdge x) := fun a b hab => Fin.ext (by
        have hv := congrArg (fun q => q.1.2.val) hab; simp at hv; exact hv)
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      calc ∑ j ∈ C, ((setCoverToSteinerGraph x).adj (scSteinerRoot x) (scSteinerSetV x j)).getD 0
          = ∑ _j ∈ C, 1 := Finset.sum_congr rfl fun j _ => by rw [scRootSetEdge_adj]; rfl
        _ = C.card := by simp
    have hsum2 : (∑ p ∈ (Finset.univ : Finset (Fin x.m)).image (fun e => scSetElemEdge x (pick e) e),
        ((setCoverToSteinerGraph x).adj p.1.1 p.1.2).getD 0) = x.m * (x.s + 1) := by
      have hinj : Function.Injective (fun e => scSetElemEdge x (pick e) e) := fun a b hab => Fin.ext (by
        have hv := congrArg (fun q => q.1.2.val) hab; simp at hv; exact hv)
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      calc ∑ e : Fin x.m,
            ((setCoverToSteinerGraph x).adj (scSteinerSetV x (pick e)) (scSteinerElemV x e)).getD 0
          = ∑ _e : Fin x.m, (x.s + 1) := Finset.sum_congr rfl fun e _ => by
              simp only [scSetElemEdge_adj, hpick_cov e, ↓reduceIte]; rfl
        _ = x.m * (x.s + 1) := by simp
    rw [hsum1, hsum2]; exact Nat.add_le_add_right hC.1 _
  exact ⟨hconn, hcost⟩

private theorem scSteiner_sol_structure (x : SetCoverInst) {E : Finset (WEdge (x.t + x.m + 1))}
    (hE : IsSteinerSol (setCoverToSteiner x) E) :
    let ERoot := E.filter fun p => p.1.1 = scSteinerRoot x
    let EElem := E.filter fun p => p.1.1 ≠ scSteinerRoot x
    let C : Finset (Fin x.t) := Finset.univ.filter fun j => scRootSetEdge x j ∈ E
    EElem.card = x.m ∧
    ERoot.card ≤ x.s ∧
    C.card = ERoot.card ∧
    (∀ e : Fin x.m, ∃! p ∈ EElem, p.1.2 = scSteinerElemV x e) ∧
    (∀ (j : Fin x.t) (e : Fin x.m), scSetElemEdge x j e ∈ E → j ∈ C) ∧
    IsSetCover x C := by
  intro ERoot EElem C
  obtain ⟨hconn, hcost⟩ := hE
  dsimp only [setCoverToSteiner] at hconn hcost
  rw [isSteinerSubgraph_iff] at hconn
  obtain ⟨hsub, hreach⟩ := hconn
  have hpart : wEdgeCost (setCoverToSteinerGraph x) E = ERoot.card + EElem.card * (x.s + 1) := by
    unfold wEdgeCost
    rw [← Finset.sum_filter_add_sum_filter_not E (fun p => p.1.1 = scSteinerRoot x)]
    have h1 : (∑ p ∈ ERoot, ((setCoverToSteinerGraph x).adj p.1.1 p.1.2).getD 0) = ERoot.card := by
      calc ∑ p ∈ ERoot, ((setCoverToSteinerGraph x).adj p.1.1 p.1.2).getD 0
          = ∑ _p ∈ ERoot, 1 := by
              refine Finset.sum_congr rfl fun p hp => ?_
              rw [Finset.mem_filter] at hp
              rcases scSteiner_active_edge_cases x (hsub hp.1) with ⟨j, rfl, hwt⟩ | ⟨j, e, _, rfl, _⟩
              · exact hwt
              · exfalso; have hv := congrArg Fin.val hp.2; simp at hv
        _ = ERoot.card := by simp
    have h2 : (∑ p ∈ EElem, ((setCoverToSteinerGraph x).adj p.1.1 p.1.2).getD 0) =
        EElem.card * (x.s + 1) := by
      calc ∑ p ∈ EElem, ((setCoverToSteinerGraph x).adj p.1.1 p.1.2).getD 0
          = ∑ _p ∈ EElem, (x.s + 1) := by
              refine Finset.sum_congr rfl fun p hp => ?_
              rw [Finset.mem_filter] at hp
              rcases scSteiner_active_edge_cases x (hsub hp.1) with ⟨j, rfl, _⟩ | ⟨j, e, _, rfl, hwt⟩
              · exact absurd rfl hp.2
              · exact hwt
        _ = EElem.card * (x.s + 1) := by simp
    rw [h1, h2]
  have hreach_root : ∀ e : Fin x.m,
      ∃ p ∈ EElem, p.1.2 = scSteinerElemV x e := by
    intro e
    have hmem_e : scSteinerElemV x e ∈ setCoverSteinerTerminals x :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩)
    have hmem_r : scSteinerRoot x ∈ setCoverSteinerTerminals x := Finset.mem_insert_self _ _
    have hr := hreach (scSteinerElemV x e) hmem_e (scSteinerRoot x) hmem_r
    by_contra hnone
    have hclosed : ∀ u ∈ ({scSteinerElemV x e} : Finset (Fin (x.t + x.m + 1))),
        ∀ v, wSubAdj E u v = true → v ∈ ({scSteinerElemV x e} : Finset (Fin (x.t + x.m + 1))) := by
      intro u hu v hadj
      rw [Finset.mem_singleton] at hu
      subst hu
      dsimp only [wSubAdj] at hadj
      split_ifs at hadj with hlt1 hlt2
      · rw [decide_eq_true_eq] at hadj
        rcases scSteiner_active_edge_cases x (hsub hadj) with ⟨j, heq, _⟩ | ⟨j, e', _, heq, _⟩
        · have hv := congrArg (fun q => q.1.1.val) heq; simp at hv
        · have hv := congrArg (fun q => q.1.1.val) heq; simp at hv; omega
      · rw [decide_eq_true_eq] at hadj
        rcases scSteiner_active_edge_cases x (hsub hadj) with ⟨j, heq, _⟩ | ⟨j, e', _, heq, _⟩
        · have hv := congrArg (fun q => q.1.2.val) heq; simp at hv; omega
        · exfalso
          apply hnone
          refine ⟨⟨(v, scSteinerElemV x e), hlt2⟩, Finset.mem_filter.mpr ⟨hadj, ?_⟩, rfl⟩
          intro hroot
          change v = scSteinerRoot x at hroot
          have hv := congrArg Fin.val (hroot.symm.trans (congrArg (fun q => q.1.1) heq))
          simp at hv; omega
    have hr_in := wSubReachSet_closed E {scSteinerElemV x e} hclosed (Finset.mem_singleton_self _)
      (x.t + x.m + 1) hr
    rw [Finset.mem_singleton] at hr_in
    have hv := congrArg Fin.val hr_in; simp at hv; omega
  have hm_le : x.m ≤ EElem.card := by
    let g : EElem → Fin x.m := fun p => ⟨p.1.1.2.val - (1 + x.t), by
      have hm := (Finset.mem_filter.mp p.2).1
      rcases scSteiner_active_edge_cases x (hsub hm) with ⟨j, hp_eq, _⟩ | ⟨j, e, _, hp_eq, _⟩
      · exact absurd (congrArg (fun q => q.1.1) hp_eq) (Finset.mem_filter.mp p.2).2
      · simp [hp_eq]⟩
    have hsurj : Function.Surjective g := by
      intro e
      obtain ⟨p, hp, hpe⟩ := hreach_root e
      refine ⟨⟨p, hp⟩, Fin.ext ?_⟩
      dsimp [g]; rw [hpe]; simp
    have hcard_le := Fintype.card_le_of_surjective g hsurj
    simpa [Fintype.card_coe, Fintype.card_fin] using hcard_le
  rw [hpart] at hcost
  have helem_eq : EElem.card = x.m := by
    by_contra hne
    have hge : x.m + 1 ≤ EElem.card := by omega
    have hbig : (x.m + 1) * (x.s + 1) ≤ ERoot.card + EElem.card * (x.s + 1) :=
      le_trans (Nat.mul_le_mul_right _ hge) (Nat.le_add_left _ _)
    nlinarith
  have hroot_le : ERoot.card ≤ x.s := by rw [helem_eq] at hcost; omega
  have hC_card : C.card = ERoot.card := by
    have eCE : C ≃ ERoot :=
      { toFun := fun ⟨j, hj⟩ => ⟨scRootSetEdge x j, Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hj).2, rfl⟩⟩
        invFun := fun ⟨p, hp⟩ =>
          ⟨⟨p.1.2.val - 1, by
              have hmem := (Finset.mem_filter.mp hp).1
              rcases scSteiner_active_edge_cases x (hsub hmem) with ⟨j, rfl, _⟩ | ⟨j, e, _, rfl, _⟩
              · simp
              · exfalso; have hv := congrArg Fin.val (Finset.mem_filter.mp hp).2; simp at hv⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hmem := (Finset.mem_filter.mp hp).1
              rcases scSteiner_active_edge_cases x (hsub hmem) with ⟨j, hp_eq, _⟩ | ⟨j, e, _, hp_eq, _⟩
              · have hj_eq : (⟨p.1.2.val - 1, by simp [hp_eq]⟩ : Fin x.t) = j := Fin.ext (by simp [hp_eq])
                rwa [hj_eq, ← hp_eq]
              · exfalso; have hp0 := (Finset.mem_filter.mp hp).2
                rw [hp_eq] at hp0; have hv := congrArg Fin.val hp0; dsimp at hv; omega⟩⟩
        left_inv := fun ⟨j, _⟩ => Subtype.ext (Fin.ext (by simp))
        right_inv := fun ⟨p, hp⟩ => by
          apply Subtype.ext
          have hmem := (Finset.mem_filter.mp hp).1
          rcases scSteiner_active_edge_cases x (hsub hmem) with ⟨j, rfl, _⟩ | ⟨j, e, _, hp_eq, _⟩
          · exact Subtype.ext (Prod.ext rfl (Fin.ext (by simp)))
          · exfalso; have hp0 := (Finset.mem_filter.mp hp).2
            rw [hp_eq] at hp0; have hv := congrArg Fin.val hp0; dsimp at hv; omega }
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr eCE
  have huniq : ∀ e : Fin x.m, ∃! p ∈ EElem, p.1.2 = scSteinerElemV x e := by
    let g : EElem → Fin x.m := fun p => ⟨p.1.1.2.val - (1 + x.t), by
      have hmem := (Finset.mem_filter.mp p.2).1
      rcases scSteiner_active_edge_cases x (hsub hmem) with ⟨j, hp_eq, _⟩ | ⟨j, e', _, hp_eq, _⟩
      · exact absurd (congrArg (fun q => q.1.1) hp_eq) (Finset.mem_filter.mp p.2).2
      · simp [hp_eq]⟩
    have hsurj : Function.Surjective g := by
      intro e
      obtain ⟨p, hp, hpe⟩ := hreach_root e
      refine ⟨⟨p, hp⟩, Fin.ext ?_⟩
      dsimp [g]; rw [hpe]; simp
    have hbij : Function.Bijective g :=
      (Fintype.bijective_iff_surjective_and_card g).mpr
        ⟨hsurj, by rw [Fintype.card_coe, Fintype.card_fin, helem_eq]⟩
    intro e
    obtain ⟨p, hp, hpe⟩ := hreach_root e
    refine ⟨p, ⟨hp, hpe⟩, fun q ⟨hq, hqe⟩ => ?_⟩
    have hgeq : g ⟨q, hq⟩ = g ⟨p, hp⟩ := Fin.ext (by dsimp [g]; rw [hqe, hpe])
    exact congrArg Subtype.val (hbij.1 hgeq)
  have hmemC : ∀ (j : Fin x.t) (e : Fin x.m), scSetElemEdge x j e ∈ E → j ∈ C := by
    intro j e hjE
    by_contra hj_not
    let A : Finset (Fin (x.t + x.m + 1)) :=
      insert (scSteinerSetV x j)
        (Finset.univ.filter fun v => ∃ i : Fin x.m, v = scSteinerElemV x i ∧ scSetElemEdge x j i ∈ E)
    have hA_closed : ∀ u ∈ A, ∀ v, wSubAdj E u v = true → v ∈ A := by
      intro u hu v hadj
      dsimp only [A] at hu ⊢
      rw [Finset.mem_insert] at hu
      rcases hu with rfl | hu
      · dsimp only [wSubAdj] at hadj
        split_ifs at hadj with hlt1 hlt2
        · rw [decide_eq_true_eq] at hadj
          rcases scSteiner_active_edge_cases x (hsub hadj) with ⟨j1, heq, _⟩ | ⟨j1, i, _, heq, _⟩
          · have hv := congrArg (fun q => q.1.1.val) heq; simp at hv
          · have hj1 : j1 = j := Fin.ext (by
              have hv := congrArg (fun q => q.1.1.val) heq; simp at hv; exact hv.symm)
            subst hj1
            have hv_eq : v = scSteinerElemV x i := by
              simpa using congrArg (fun q => q.1.2) heq
            refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hv_eq, ?_⟩)
            rw [← heq]; exact hadj
        · rw [decide_eq_true_eq] at hadj
          rcases scSteiner_active_edge_cases x (hsub hadj) with ⟨j1, heq, _⟩ | ⟨j1, i, _, heq, _⟩
          · have hv1 : v = scSteinerRoot x := by
              simpa using congrArg (fun q => q.1.1) heq
            have hj1 : j1 = j := Fin.ext (by
              have hv := congrArg (fun q => q.1.2.val) heq; simp at hv; exact hv.symm)
            subst hv1 hj1
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← heq]; exact hadj⟩) hj_not
          · have hv := congrArg (fun q => q.1.2.val) heq; simp at hv; omega
      · rw [Finset.mem_filter] at hu
        obtain ⟨_, i, rfl, hie⟩ := hu
        dsimp only [wSubAdj] at hadj
        split_ifs at hadj with hlt1 hlt2
        · rw [decide_eq_true_eq] at hadj
          rcases scSteiner_active_edge_cases x (hsub hadj) with ⟨j1, heq, _⟩ | ⟨j1, i', _, heq, _⟩
          · have hv := congrArg (fun q => q.1.1.val) heq; simp at hv
          · have hv := congrArg (fun q => q.1.1.val) heq; simp at hv; omega
        · rw [decide_eq_true_eq] at hadj
          rcases scSteiner_active_edge_cases x (hsub hadj) with ⟨j1, heq, _⟩ | ⟨j1, i', _, heq, _⟩
          · have hv := congrArg (fun q => q.1.2.val) heq; simp at hv; omega
          · have q_mem : ⟨(v, scSteinerElemV x i), hlt2⟩ ∈ EElem :=
              Finset.mem_filter.mpr ⟨hadj, fun hr => by
                change v = scSteinerRoot x at hr
                have hv := congrArg Fin.val (hr.symm.trans (congrArg (fun q => q.1.1) heq))
                simp at hv; omega⟩
            have hje_mem : scSetElemEdge x j i ∈ EElem :=
              Finset.mem_filter.mpr ⟨hie, fun hr => by have hv := congrArg Fin.val hr; simp at hv⟩
            have hv_eq : v = scSteinerSetV x j :=
              congrArg (fun q => q.1.1) ((huniq i).unique ⟨q_mem, rfl⟩ ⟨hje_mem, rfl⟩)
            rw [hv_eq]; exact Finset.mem_insert_self _ _
    have he_inA : scSteinerElemV x e ∈ A :=
      Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, rfl, hjE⟩)
    have hroot_inA := wSubReachSet_closed E A hA_closed he_inA (x.t + x.m + 1)
      (hreach (scSteinerElemV x e) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩))
        (scSteinerRoot x) (Finset.mem_insert_self _ _))
    dsimp only [A] at hroot_inA
    rw [Finset.mem_insert] at hroot_inA
    rcases hroot_inA with hr | hr
    · have hv := congrArg Fin.val hr; simp at hv; omega
    · rw [Finset.mem_filter] at hr; obtain ⟨_, i, hi, _⟩ := hr
      have hv := congrArg Fin.val hi; simp at hv; omega
  have hcov : IsSetCover x C := by
    refine ⟨by omega, fun e => ?_⟩
    obtain ⟨p, ⟨hp, hpe⟩, _⟩ := huniq e
    have hp_act := hsub (Finset.mem_filter.mp hp).1
    rcases scSteiner_active_edge_cases x hp_act with ⟨j, rfl, _⟩ | ⟨j, e', he', rfl, _⟩
    · exact absurd rfl (Finset.mem_filter.mp hp).2
    · have hee' : e' = e := Fin.ext (by have hv := congrArg Fin.val hpe; simp [scSetElemEdge] at hv; exact hv)
      subst hee'
      exact ⟨j, hmemC j e' (Finset.mem_filter.mp hp).1, he'⟩
  exact ⟨helem_eq, hroot_le, hC_card, huniq, hmemC, hcov⟩

/-- **Decision Equivalence `SetCover(|U|)` `↔` `SteinerTree(|K|)` (`setCover_to_steinerTree_iff`).** -/
theorem setCover_to_steinerTree_iff (x : SetCoverInst) :
    HasSetCover x ↔ HasSteinerTree (setCoverToSteiner x) := by
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨_, scSteiner_cover_to_sol x hC⟩
  · rintro ⟨E, hE⟩
    exact ⟨_, (scSteiner_sol_structure x hE).2.2.2.2.2⟩

/-- Exact Set Cover predicate: every element is covered by a unique chosen set (`card = 1`). -/
def IsExactSetCover (x : SetCoverInst) (C : Finset (Fin x.t)) : Prop :=
  C.card ≤ x.s ∧ ∀ e : Fin x.m, (C.filter fun j => e ∈ x.sets j).card = 1

/-- **Exact-Cover Parsimonious Equivalence `SetCover` `≃` `SteinerTree`
(`exactSetCover_to_steinerTree_parsimonious`):** whenever every valid set cover of `x` is exact
(unique covering set per element), `setCoverCount x = steinerTreeCount (setCoverToSteiner x)`. -/
theorem exactSetCover_to_steinerTree_parsimonious (x : SetCoverInst)
    (hexact : ∀ C, IsSetCover x C → IsExactSetCover x C) :
    setCoverCount x = steinerTreeCount (setCoverToSteiner x) := by
  let pickEdge (x : SetCoverInst) (C : Finset (Fin x.t)) (hC : IsSetCover x C) :
      Finset (WEdge (x.t + x.m + 1)) :=
    C.image (scRootSetEdge x) ∪
      (Finset.univ : Finset (Fin x.m)).image fun e => scSetElemEdge x (Classical.choose (hC.2 e)) e
  have hinj_map : ∀ C₁ (h1 : IsSetCover x C₁) C₂ (h2 : IsSetCover x C₂),
      pickEdge x C₁ h1 = pickEdge x C₂ h2 → C₁ = C₂ := by
    intro C₁ h1 C₂ h2 heq
    have hmem : ∀ (C : Finset (Fin x.t)) (hC : IsSetCover x C) (j : Fin x.t),
        scRootSetEdge x j ∈ pickEdge x C hC ↔ j ∈ C := by
      intro C hC j; rw [Finset.mem_union]
      refine ⟨?_, fun hj => Or.inl (Finset.mem_image.mpr ⟨j, hj, rfl⟩)⟩
      rintro (hm | hm) <;> rw [Finset.mem_image] at hm
      · obtain ⟨j', hj', he⟩ := hm
        have hv := congrArg (fun q => q.1.2.val) he; simp [scRootSetEdge] at hv
        convert hj'; exact Fin.ext hv.symm
      · obtain ⟨e, _, he⟩ := hm
        have hv := congrArg (fun q => q.1.1.val) he; simp [scRootSetEdge, scSetElemEdge] at hv
    ext j; rw [← hmem C₁ h1 j, heq, hmem C₂ h2 j]
  have hsurj_map : ∀ E : Finset (WEdge (x.t + x.m + 1)), IsSteinerSol (setCoverToSteiner x) E →
      ∃ (C : Finset (Fin x.t)) (hC : IsSetCover x C), pickEdge x C hC = E := by
    intro E hE
    obtain ⟨_, _, _, huniq, hmemC, hC⟩ := scSteiner_sol_structure x hE
    let C : Finset (Fin x.t) := Finset.univ.filter fun j => scRootSetEdge x j ∈ E
    refine ⟨C, hC, ?_⟩
    have hsubE := ((isSteinerSubgraph_iff _ _ _).mp hE.1).1
    have hpick_eq : ∀ (j : Fin x.t) (e : Fin x.m),
        e ∈ x.sets j → scSetElemEdge x j e ∈ E → Classical.choose (hC.2 e) = j := by
      intro j e he' hjE
      have hj_inC : j ∈ C := hmemC j e hjE
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp ((hexact C hC).2 e)
      have hm1 : Classical.choose (hC.2 e) ∈ C.filter fun j' => e ∈ x.sets j' :=
        Finset.mem_filter.mpr (Classical.choose_spec (hC.2 e))
      have hm2 : j ∈ C.filter fun j' => e ∈ x.sets j' := Finset.mem_filter.mpr ⟨hj_inC, he'⟩
      rw [ha, Finset.mem_singleton] at hm1 hm2
      rw [hm1, hm2]
    ext p; rw [Finset.mem_union]
    constructor
    · rintro (hp | hp) <;> rw [Finset.mem_image] at hp
      · obtain ⟨j, hj, rfl⟩ := hp; exact (Finset.mem_filter.mp hj).2
      · obtain ⟨e, _, rfl⟩ := hp
        obtain ⟨q, ⟨hq_mem, hqe⟩, _⟩ := huniq e
        have hq_act := hsubE (Finset.mem_filter.mp hq_mem).1
        rcases scSteiner_active_edge_cases x hq_act with ⟨j', rfl, _⟩ | ⟨j', e', he', rfl, _⟩
        · exact absurd rfl (Finset.mem_filter.mp hq_mem).2
        · have hee' : e' = e := Fin.ext (by have hv := congrArg Fin.val hqe; simp at hv; exact hv)
          subst hee'
          rw [hpick_eq j' e' he' (Finset.mem_filter.mp hq_mem).1]
          exact (Finset.mem_filter.mp hq_mem).1
    · intro hp
      rcases scSteiner_active_edge_cases x (hsubE hp) with ⟨j, rfl, _⟩ | ⟨j, e, he', rfl, _⟩
      · exact Or.inl (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩)
      · exact Or.inr (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, by rw [hpick_eq j e he' hp]⟩)
  unfold setCoverCount steinerTreeCount
  let S1 := (Finset.univ : Finset (Finset (Fin x.t))).filter fun C => IsSetCover x C
  let S2 := (Finset.univ : Finset (Finset (WEdge (x.t + x.m + 1)))).filter fun E =>
    IsSteinerSol (setCoverToSteiner x) E
  change S1.card = S2.card
  let f : S1 → S2 := fun ⟨C, hC⟩ =>
    ⟨pickEdge x C (Finset.mem_filter.mp hC).2,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, scSteiner_cover_to_sol x (Finset.mem_filter.mp hC).2⟩⟩
  have hbij : Function.Bijective f :=
    ⟨fun ⟨_, h1⟩ ⟨_, h2⟩ heq => Subtype.ext (hinj_map _ (Finset.mem_filter.mp h1).2 _
        (Finset.mem_filter.mp h2).2 (congrArg Subtype.val heq)),
     fun ⟨E, hE⟩ => by
       obtain ⟨C, hC, hEq⟩ := hsurj_map E (Finset.mem_filter.mp hE).2
       exact ⟨⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩⟩, Subtype.ext hEq⟩⟩
  rw [← Fintype.card_coe S1, ← Fintype.card_coe S2]
  exact Fintype.card_congr (Equiv.ofBijective f hbij)

/-- **`SetCover` Conjecture implies `(2 - ε)^{|K|}` hardness for `SteinerTree(|K|)`
(`scc_implies_steinerTree_hard`).** -/
theorem scc_implies_steinerTree_hard (M : TimeModel) (hSCC : SetCoverConjecture M)
    (hcomp : ∃ U : SetCoverInst → ℕ, ∃ S e : ℕ,
      (∀ x, U x ≤ S * (setCoverSize x + 1) ^ e) ∧
      M.Computes (fun x => [setCoverToSteiner x]) U) :
    ∀ b : ℕ, 1 ≤ b → ¬ InTime M steinerTreeProblem (b - 1) b := by
  intro b hb ⟨T, ⟨K, c, hT⟩, hdec⟩
  obtain ⟨U, S, eU, hU_bd, hU_comp⟩ := hcomp
  apply hSCC b hb
  have hcorr : ∀ x : setCoverUnivProblem.Inst, setCoverUnivProblem.Yes x ↔
      ∃ y ∈ [setCoverToSteiner x], steinerTreeProblem.Yes y := fun x =>
    (setCover_to_steinerTree_iff x).trans
      ⟨fun h => ⟨setCoverToSteiner x, List.mem_singleton.mpr rfl, h⟩,
       fun ⟨_, hy, h⟩ => (List.mem_singleton.mp hy) ▸ h⟩
  have hdecSC : M.Decides setCoverUnivProblem (fun x => U x + T (setCoverToSteiner x)) :=
    M.decides_mono (M.oracle (A := setCoverUnivProblem) hU_comp hcorr hdec) fun x =>
      le_of_eq (congrArg (U x + ·) (Nat.add_zero _))
  refine ⟨fun x => U x + T (setCoverToSteiner x),
    ⟨2 ^ b * (S ^ b + K * 2 ^ (b - 1) * 4 ^ c), eU * b + 2 * c, fun x => ?_⟩, hdecSC⟩
  have hU_pow : U x ^ b ≤ S ^ b * (setCoverSize x + 1) ^ (eU * b) :=
    calc U x ^ b ≤ (S * (setCoverSize x + 1) ^ eU) ^ b := Nat.pow_le_pow_left (hU_bd x) b
      _ = S ^ b * (setCoverSize x + 1) ^ (eU * b) := by rw [mul_pow, ← pow_mul]
  have hsz_le : steinerTreeSize (setCoverToSteiner x) + 1 ≤ 4 * (setCoverSize x + 1) ^ 2 := by
    unfold steinerTreeSize setCoverToSteiner setCoverSize; dsimp only; nlinarith
  have hT_pow : T (setCoverToSteiner x) ^ b ≤
      (K * 2 ^ (b - 1) * 4 ^ c) * 2 ^ ((b - 1) * x.m) * (setCoverSize x + 1) ^ (2 * c) := by
    have ht0 : T (setCoverToSteiner x) ^ b ≤
        K * 2 ^ ((b - 1) * (setCoverToSteiner x).terminals.card) *
          (steinerTreeSize (setCoverToSteiner x) + 1) ^ c := hT (setCoverToSteiner x)
    have hcard : (setCoverToSteiner x).terminals.card = x.m + 1 := card_setCoverSteinerTerminals x
    have hpow2 : 2 ^ ((b - 1) * (x.m + 1)) = 2 ^ (b - 1) * 2 ^ ((b - 1) * x.m) := by
      rw [Nat.mul_add, Nat.mul_one, pow_add, mul_comm]
    have hszc : (steinerTreeSize (setCoverToSteiner x) + 1) ^ c ≤
        4 ^ c * (setCoverSize x + 1) ^ (2 * c) :=
      calc (steinerTreeSize (setCoverToSteiner x) + 1) ^ c
          ≤ (4 * (setCoverSize x + 1) ^ 2) ^ c := Nat.pow_le_pow_left hsz_le c
        _ = 4 ^ c * (setCoverSize x + 1) ^ (2 * c) := by rw [mul_pow, ← pow_mul]
    rw [hcard, hpow2] at ht0
    calc T (setCoverToSteiner x) ^ b
        ≤ K * (2 ^ (b - 1) * 2 ^ ((b - 1) * x.m)) *
            (steinerTreeSize (setCoverToSteiner x) + 1) ^ c := ht0
      _ ≤ K * (2 ^ (b - 1) * 2 ^ ((b - 1) * x.m)) *
            (4 ^ c * (setCoverSize x + 1) ^ (2 * c)) :=
          Nat.mul_le_mul_left _ hszc
      _ = (K * 2 ^ (b - 1) * 4 ^ c) * 2 ^ ((b - 1) * x.m) * (setCoverSize x + 1) ^ (2 * c) := by ring
  have hs1 : 1 ≤ setCoverSize x + 1 := by omega
  have h1 : U x ^ b ≤ S ^ b * 2 ^ ((b - 1) * x.m) * (setCoverSize x + 1) ^ (eU * b + 2 * c) :=
    calc U x ^ b ≤ S ^ b * (setCoverSize x + 1) ^ (eU * b) := hU_pow
      _ ≤ S ^ b * (setCoverSize x + 1) ^ (eU * b + 2 * c) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (by omega))
      _ ≤ S ^ b * (setCoverSize x + 1) ^ (eU * b + 2 * c) * 2 ^ ((b - 1) * x.m) :=
          Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
      _ = S ^ b * 2 ^ ((b - 1) * x.m) * (setCoverSize x + 1) ^ (eU * b + 2 * c) := by ring
  have h2 : T (setCoverToSteiner x) ^ b ≤
      (K * 2 ^ (b - 1) * 4 ^ c) * 2 ^ ((b - 1) * x.m) * (setCoverSize x + 1) ^ (eU * b + 2 * c) :=
    hT_pow.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (by omega)))
  calc (U x + T (setCoverToSteiner x)) ^ b
      ≤ 2 ^ b * (U x ^ b + T (setCoverToSteiner x) ^ b) := add_pow_le_two_pow _ _ _
    _ ≤ 2 ^ b * (S ^ b * 2 ^ ((b - 1) * x.m) * (setCoverSize x + 1) ^ (eU * b + 2 * c) +
          (K * 2 ^ (b - 1) * 4 ^ c) * 2 ^ ((b - 1) * x.m) * (setCoverSize x + 1) ^ (eU * b + 2 * c)) :=
        Nat.mul_le_mul_left _ (add_le_add h1 h2)
    _ = 2 ^ b * (S ^ b + K * 2 ^ (b - 1) * 4 ^ c) * 2 ^ ((b - 1) * setCoverUnivProblem.param x) *
          (setCoverSize x + 1) ^ (eU * b + 2 * c) := by
        change 2 ^ b * _ = 2 ^ b * (S ^ b + K * 2 ^ (b - 1) * 4 ^ c) * 2 ^ ((b - 1) * x.m) *
          (setCoverSize x + 1) ^ (eU * b + 2 * c)
        ring

/-- Induced edges of `SimpleGraphSpec G` with both endpoints inside vertex subset `C`. -/
def inducedWEdges {n : ℕ} (G : SimpleGraphSpec n) (C : Finset (Fin n)) : Finset (WEdge n) :=
  Finset.univ.filter fun e => G.adj e.1.1 e.1.2 = true ∧ e.1.1 ∈ C ∧ e.1.2 ∈ C

/-- Connected Vertex Cover predicate (`IsConnectedVC G s C`): `C.card ≤ s`, every edge of `G` has
an endpoint in `C`, and `C` induces a connected subgraph via Section 2's `wSubReachSet`. -/
def IsConnectedVC {n : ℕ} (G : SimpleGraphSpec n) (s : ℕ) (C : Finset (Fin n)) : Prop :=
  C.card ≤ s ∧
    (∀ u v : Fin n, G.adj u v = true → u ∈ C ∨ v ∈ C) ∧
    (∀ u ∈ C, ∀ v ∈ C, v ∈ wSubReachSet (inducedWEdges G C) u n)

/-- Decidability of `IsConnectedVC G s C`. -/
instance instDecidableIsConnectedVC {n : ℕ} (G : SimpleGraphSpec n) (s : ℕ) (C : Finset (Fin n)) :
    Decidable (IsConnectedVC G s C) := by
  unfold IsConnectedVC; infer_instance

/-- Decision predicate for `ConnectedVertexCover`. -/
def HasConnectedVC {n : ℕ} (G : SimpleGraphSpec n) (s : ℕ) : Prop :=
  ∃ C : Finset (Fin n), IsConnectedVC G s C

/-- Exact count `#CVC(G, s)` of connected vertex covers of size at most `s`. -/
def countConnectedVC {n : ℕ} (G : SimpleGraphSpec n) (s : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter fun C => IsConnectedVC G s C).card

private def cvcRoot (x : SetCoverInst) : Fin (x.t + 2 * x.m + 2) := ⟨0, by omega⟩
private def cvcRLeaf (x : SetCoverInst) : Fin (x.t + 2 * x.m + 2) := ⟨1, by omega⟩
private def cvcSetV (x : SetCoverInst) (j : Fin x.t) : Fin (x.t + 2 * x.m + 2) := ⟨2 + j.val, by omega⟩
private def cvcElemV (x : SetCoverInst) (e : Fin x.m) : Fin (x.t + 2 * x.m + 2) :=
  ⟨2 + x.t + e.val, by omega⟩
private def cvcElemLeaf (x : SetCoverInst) (e : Fin x.m) : Fin (x.t + 2 * x.m + 2) :=
  ⟨2 + x.t + x.m + e.val, by omega⟩

@[simp] private theorem cvcRoot_val (x : SetCoverInst) : (cvcRoot x).val = 0 := rfl
@[simp] private theorem cvcRLeaf_val (x : SetCoverInst) : (cvcRLeaf x).val = 1 := rfl
@[simp] private theorem cvcSetV_val (x : SetCoverInst) (j : Fin x.t) : (cvcSetV x j).val = 2 + j.val := rfl
@[simp] private theorem cvcElemV_val (x : SetCoverInst) (e : Fin x.m) :
    (cvcElemV x e).val = 2 + x.t + e.val := rfl
@[simp] private theorem cvcElemLeaf_val (x : SetCoverInst) (e : Fin x.m) :
    (cvcElemLeaf x e).val = 2 + x.t + x.m + e.val := rfl

private def isCVCAdjOrd (x : SetCoverInst) (u v : Fin (x.t + 2 * x.m + 2)) : Bool :=
  (u.val == 0 && v.val == 1) ||
  (u.val == 0 && decide (2 ≤ v.val ∧ v.val < 2 + x.t)) ||
  (if h : 2 ≤ u.val ∧ u.val < 2 + x.t ∧ 2 + x.t ≤ v.val ∧ v.val < 2 + x.t + x.m then
    decide ((⟨v.val - (2 + x.t), by omega⟩ : Fin x.m) ∈ x.sets ⟨u.val - 2, by omega⟩)
  else false) ||
  (decide (2 + x.t ≤ u.val ∧ u.val < 2 + x.t + x.m) && (v.val == u.val + x.m))

/-- Simple graph for the `SetCover → ConnectedVertexCover` reduction on `x.t + 2 * x.m + 2`
vertices (`root`, `rLeaf`, `x.t` set vertices, `x.m` element vertices, and `x.m` element leaves). -/
def setCoverToCVCGraph (x : SetCoverInst) : SimpleGraphSpec (x.t + 2 * x.m + 2) where
  adj u v := isCVCAdjOrd x u v || isCVCAdjOrd x v u
  symm u v := Bool.or_comm _ _
  irrefl u := by
    have hfalse : isCVCAdjOrd x u u = false := by
      unfold isCVCAdjOrd
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
        decide_eq_false_iff_not, ne_eq, not_and, not_lt]
      refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      split_ifs with h
      · omega
      · rfl
    simp [hfalse]

/-- Image vertex cover `cvcImageSet x C` in `setCoverToCVCGraph x` corresponding to `C`. -/
def cvcImageSet (x : SetCoverInst) (C : Finset (Fin x.t)) : Finset (Fin (x.t + 2 * x.m + 2)) :=
  insert (cvcRoot x) (C.image (cvcSetV x) ∪ Finset.univ.image (cvcElemV x))

private theorem card_cvcImageSet (x : SetCoverInst) (C : Finset (Fin x.t)) :
    (cvcImageSet x C).card = x.m + 1 + C.card := by
  unfold cvcImageSet
  have hdisj : Disjoint (C.image (cvcSetV x)) (Finset.univ.image (cvcElemV x)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2; rw [Finset.mem_image] at hv1 hv2
    obtain ⟨j, _, rfl⟩ := hv1; obtain ⟨e, _, he⟩ := hv2
    have hval := congrArg Fin.val he; simp at hval; omega
  have hnot : cvcRoot x ∉ C.image (cvcSetV x) ∪ Finset.univ.image (cvcElemV x) := by
    rw [Finset.mem_union]
    rintro (h | h) <;> rw [Finset.mem_image] at h <;> obtain ⟨_, _, he⟩ := h <;>
      [have hv := congrArg Fin.val he; have hv := congrArg Fin.val he] <;> simp at hv
  have hinj1 : Function.Injective (cvcSetV x) := fun a b h =>
    Fin.ext (by have hv := congrArg Fin.val h; simp at hv; exact hv)
  have hinj2 : Function.Injective (cvcElemV x) := fun a b h =>
    Fin.ext (by have hv := congrArg Fin.val h; simp at hv; omega)
  rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
    Finset.card_univ, Fintype.card_fin]
  omega

private theorem cvc_adj_cases (x : SetCoverInst) (u v : Fin (x.t + 2 * x.m + 2))
    (h : (setCoverToCVCGraph x).adj u v = true) :
    (u = cvcRoot x ∧ v = cvcRLeaf x) ∨ (v = cvcRoot x ∧ u = cvcRLeaf x) ∨
    (∃ j : Fin x.t, (u = cvcRoot x ∧ v = cvcSetV x j) ∨ (v = cvcRoot x ∧ u = cvcSetV x j)) ∨
    (∃ (j : Fin x.t) (e : Fin x.m), e ∈ x.sets j ∧
      ((u = cvcSetV x j ∧ v = cvcElemV x e) ∨ (v = cvcSetV x j ∧ u = cvcElemV x e))) ∨
    (∃ e : Fin x.m,
      (u = cvcElemV x e ∧ v = cvcElemLeaf x e) ∨ (v = cvcElemV x e ∧ u = cvcElemLeaf x e)) := by
  have ord_cases : ∀ a b : Fin (x.t + 2 * x.m + 2), isCVCAdjOrd x a b = true →
      (a = cvcRoot x ∧ b = cvcRLeaf x) ∨
      (∃ j : Fin x.t, a = cvcRoot x ∧ b = cvcSetV x j) ∨
      (∃ j : Fin x.t, ∃ e : Fin x.m, e ∈ x.sets j ∧ a = cvcSetV x j ∧ b = cvcElemV x e) ∨
      (∃ e : Fin x.m, a = cvcElemV x e ∧ b = cvcElemLeaf x e) := by
    intro a b hab
    unfold isCVCAdjOrd at hab
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hab
    rcases hab with (((⟨ha, hb⟩ | ⟨ha, hb1, hb2⟩) | hab3) | ⟨⟨ha1, ha2⟩, hab4⟩)
    · exact Or.inl ⟨Fin.ext ha, Fin.ext hb⟩
    · exact Or.inr (Or.inl ⟨⟨b.val - 2, by omega⟩, Fin.ext ha, Fin.ext (by simp; omega)⟩)
    · split_ifs at hab3 with h3
      · rw [decide_eq_true_eq] at hab3
        exact Or.inr (Or.inr (Or.inl ⟨⟨a.val - 2, by omega⟩, ⟨b.val - (2 + x.t), by omega⟩,
          hab3, Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨a.val - (2 + x.t), by omega⟩,
        Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩))
  dsimp only [setCoverToCVCGraph] at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rcases ord_cases u v h with h1 | ⟨j, h2⟩ | ⟨j, e, he, h3⟩ | ⟨e, h4⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl ⟨j, Or.inl h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, e, he, Or.inl h3⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e, Or.inl h4⟩)))
  · rcases ord_cases v u h with h1 | ⟨j, h2⟩ | ⟨j, e, he, h3⟩ | ⟨e, h4⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨j, Or.inr h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, e, he, Or.inr h3⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e, Or.inr h4⟩)))

private theorem cvc_adj_root_leaf (x : SetCoverInst) :
    (setCoverToCVCGraph x).adj (cvcRoot x) (cvcRLeaf x) = true := by
  dsimp [setCoverToCVCGraph, isCVCAdjOrd]; simp

private theorem cvc_adj_root_set (x : SetCoverInst) (j : Fin x.t) :
    (setCoverToCVCGraph x).adj (cvcRoot x) (cvcSetV x j) = true := by
  dsimp [setCoverToCVCGraph, isCVCAdjOrd]
  simp [show 2 + j.val < 2 + x.t by omega]

private theorem cvc_adj_set_elem (x : SetCoverInst) (j : Fin x.t) (e : Fin x.m) (he : e ∈ x.sets j) :
    (setCoverToCVCGraph x).adj (cvcSetV x j) (cvcElemV x e) = true := by
  have htrue : isCVCAdjOrd x (cvcSetV x j) (cvcElemV x e) = true := by
    unfold isCVCAdjOrd
    have h1 : 2 ≤ (cvcSetV x j).val ∧ (cvcSetV x j).val < 2 + x.t ∧
        2 + x.t ≤ (cvcElemV x e).val ∧ (cvcElemV x e).val < 2 + x.t + x.m := by simp
    have hje : (⟨(cvcSetV x j).val - 2, by simp⟩ : Fin x.t) = j := Fin.ext (by simp)
    have hee : (⟨(cvcElemV x e).val - (2 + x.t), by simp⟩ : Fin x.m) = e := Fin.ext (by simp)
    simp only [Bool.or_eq_true]; left; right
    split_ifs
    rw [decide_eq_true]; rwa [hje, hee]
  dsimp only [setCoverToCVCGraph]; rw [htrue, Bool.true_or]

private theorem cvc_adj_elem_leaf (x : SetCoverInst) (e : Fin x.m) :
    (setCoverToCVCGraph x).adj (cvcElemV x e) (cvcElemLeaf x e) = true := by
  have htrue : isCVCAdjOrd x (cvcElemV x e) (cvcElemLeaf x e) = true := by
    unfold isCVCAdjOrd
    have h1 : 2 + x.t ≤ (cvcElemV x e).val ∧ (cvcElemV x e).val < 2 + x.t + x.m := by simp
    have h2 : (cvcElemLeaf x e).val = (cvcElemV x e).val + x.m := by simp; omega
    simp only [h1, and_self, decide_true, h2, beq_self_eq_true, Bool.and_self, Bool.or_true]
  dsimp only [setCoverToCVCGraph]; rw [htrue, Bool.true_or]

private theorem cvc_wSubAdj_pair {n : ℕ} (G : SimpleGraphSpec n) (C : Finset (Fin n))
    {u v : Fin n} (hu : u ∈ C) (hv : v ∈ C) (hadj : G.adj u v = true) :
    wSubAdj (inducedWEdges G C) u v = true := by
  dsimp only [wSubAdj]
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · simp only [hlt, ↓reduceDIte, decide_eq_true_eq, inducedWEdges, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨hadj, hu, hv⟩
  · exfalso; rw [G.irrefl u] at hadj; cases hadj
  · have hnl : ¬ u < v := not_lt_of_gt hgt
    simp only [hnl, ↓reduceDIte, hgt, decide_eq_true_eq, inducedWEdges, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨(G.symm u v).symm.trans hadj, hv, hu⟩

/-- Forward image correctness: any valid set cover `C` maps to a connected vertex cover
`cvcImageSet x C` of budget `x.m + 1 + x.s`. -/
theorem isConnectedVC_cvcImageSet (x : SetCoverInst) {C : Finset (Fin x.t)} (hC : IsSetCover x C) :
    IsConnectedVC (setCoverToCVCGraph x) (x.m + 1 + x.s) (cvcImageSet x C) := by
  refine ⟨by have := hC.1; rw [card_cvcImageSet]; omega, ?_, ?_⟩
  · intro u v hadj
    rcases cvc_adj_cases x u v hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨j, e, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [cvcImageSet]
  · have hn1 : 1 ≤ x.t + 2 * x.m + 2 := by omega
    have hto_root : ∀ u ∈ cvcImageSet x C,
        cvcRoot x ∈ wSubReachSet (inducedWEdges (setCoverToCVCGraph x) (cvcImageSet x C)) u
          (x.t + 2 * x.m + 2) := by
      intro u hu
      have hroot_mem : cvcRoot x ∈ cvcImageSet x C := Finset.mem_insert_self _ _
      unfold cvcImageSet at hu
      rw [Finset.mem_insert, Finset.mem_union] at hu
      rcases hu with rfl | hu | hu
      · exact wSubReachSet_self _ _ _
      · rw [Finset.mem_image] at hu; obtain ⟨j, hj, rfl⟩ := hu
        have hset_mem : cvcSetV x j ∈ cvcImageSet x C :=
          Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩))
        exact wSubReachSet_mono _ _ hn1
          (wSubReachSet_step_adj_one _ (cvc_wSubAdj_pair _ _ hset_mem hroot_mem
            (by rw [(setCoverToCVCGraph x).symm]; exact cvc_adj_root_set x j)))
      · rw [Finset.mem_image] at hu; obtain ⟨e, _, rfl⟩ := hu
        obtain ⟨j, hjC, hej⟩ := hC.2 e
        have he_mem : cvcElemV x e ∈ cvcImageSet x C :=
          Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩))
        have hset_mem : cvcSetV x j ∈ cvcImageSet x C :=
          Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hjC, rfl⟩))
        have h1 := wSubReachSet_step_adj_one _ (cvc_wSubAdj_pair _ _ he_mem hset_mem
          (by rw [(setCoverToCVCGraph x).symm]; exact cvc_adj_set_elem x j e hej))
        have h2 := wSubReachSet_step_adj_one _ (cvc_wSubAdj_pair _ _ hset_mem hroot_mem
          (by rw [(setCoverToCVCGraph x).symm]; exact cvc_adj_root_set x j))
        exact wSubReachSet_trans _ (wSubReachSet_mono _ _ hn1 h1) (wSubReachSet_mono _ _ hn1 h2)
    exact fun u hu v hv => wSubReachSet_trans _ (hto_root u hu) (wSubReachSet_symm _ (hto_root v hv))

private theorem cvc_induced_edge_adj {n : ℕ} (G : SimpleGraphSpec n) (V : Finset (Fin n))
    {u v : Fin n} (hadj : wSubAdj (inducedWEdges G V) u v = true) :
    G.adj u v = true ∧ u ∈ V ∧ v ∈ V := by
  dsimp only [wSubAdj] at hadj
  split_ifs at hadj with hlt1 hlt2 <;> rw [decide_eq_true_eq, inducedWEdges, Finset.mem_filter] at hadj
  · exact hadj.2
  · exact ⟨(G.symm u v).trans hadj.2.1, hadj.2.2.2, hadj.2.2.1⟩

private theorem cvc_pendant_parent {n : ℕ} (G : SimpleGraphSpec n) (V : Finset (Fin n))
    (hconn : ∀ u ∈ V, ∀ v ∈ V, v ∈ wSubReachSet (inducedWEdges G V) u n)
    {lf p w : Fin n} (hlf : lf ∈ V) (hw : w ∈ V) (hne : w ≠ lf)
    (huniq : ∀ z, G.adj lf z = true → z = p) : p ∈ V := by
  by_contra hnot
  have hcl : ∀ u ∈ ({lf} : Finset (Fin n)), ∀ z,
      wSubAdj (inducedWEdges G V) u z = true → z ∈ ({lf} : Finset (Fin n)) := by
    intro u hu z hadj
    rw [Finset.mem_singleton] at hu; subst hu
    obtain ⟨hg, _, hzV⟩ := cvc_induced_edge_adj G V hadj
    exact absurd ((huniq z hg) ▸ hzV) hnot
  have hsub := wSubReachSet_closed _ {lf} hcl (Finset.mem_singleton_self lf) n (hconn lf hlf w hw)
  rw [Finset.mem_singleton] at hsub
  exact hne hsub

/-- Structural characterization of connected vertex covers in `setCoverToCVCGraph x` when
`1 ≤ x.m`. -/
theorem isConnectedVC_setCover_char (x : SetCoverInst) (hm : 1 ≤ x.m)
    {V : Finset (Fin (x.t + 2 * x.m + 2))} (hV : IsConnectedVC (setCoverToCVCGraph x) (x.m + 1 + x.s) V) :
    let C : Finset (Fin x.t) := Finset.univ.filter fun j => cvcSetV x j ∈ V
    cvcRoot x ∈ V ∧ (∀ e : Fin x.m, cvcElemV x e ∈ V) ∧
    cvcImageSet x C ⊆ V ∧ C.card ≤ x.s ∧ IsSetCover x C := by
  intro C
  obtain ⟨hcard, hvc, hconn⟩ := hV
  have e0 : Fin x.m := ⟨0, hm⟩
  have hroot_mem : cvcRoot x ∈ V := by
    rcases hvc _ _ (cvc_adj_root_leaf x) with h | hrl
    · exact h
    · obtain ⟨v, hv, hv_ne⟩ : ∃ v ∈ V, v ≠ cvcRLeaf x := by
        rcases hvc _ _ (cvc_adj_elem_leaf x e0) with h | h <;>
          exact ⟨_, h, fun heq => by have hv := congrArg Fin.val heq; simp at hv; omega⟩
      exact cvc_pendant_parent (setCoverToCVCGraph x) V hconn hrl hv hv_ne fun z hg => by
        rcases cvc_adj_cases x _ _ hg with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨j, ⟨h1, _⟩ | ⟨_, h2⟩⟩ |
            ⟨j, e, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨e, ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · have hv := congrArg Fin.val h1; simp at hv
        · exact h1
        · have hv := congrArg Fin.val h1; simp at hv
        · have hv := congrArg Fin.val h2; simp at hv; omega
        · have hv := congrArg Fin.val h1; simp at hv; omega
        · have hv := congrArg Fin.val h2; simp at hv; omega
        · have hv := congrArg Fin.val h1; simp at hv; omega
        · have hv := congrArg Fin.val h2; simp at hv; omega
  have helem_mem : ∀ e : Fin x.m, cvcElemV x e ∈ V := by
    intro e
    rcases hvc _ _ (cvc_adj_elem_leaf x e) with h | hel
    · exact h
    · exact cvc_pendant_parent (setCoverToCVCGraph x) V hconn hel hroot_mem
        (fun heq => by have hv := congrArg Fin.val heq; simp at hv; omega) fun z hg => by
        rcases cvc_adj_cases x _ _ hg with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨j, ⟨h1, _⟩ | ⟨_, h2⟩⟩ |
            ⟨j, e', _, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨e', ⟨h1, _⟩ | ⟨h1, h2⟩⟩
        · have hv := congrArg Fin.val h1; simp at hv
        · have hv := congrArg Fin.val h2; simp at hv; omega
        · have hv := congrArg Fin.val h1; simp at hv
        · have hv := congrArg Fin.val h2; simp at hv; omega
        · have hv := congrArg Fin.val h1; simp at hv; omega
        · have hv := congrArg Fin.val h2; simp at hv; omega
        · have hv := congrArg Fin.val h1; simp at hv; omega
        · have hee' : e' = e := Fin.ext (by have hv := congrArg Fin.val h2; simp at hv; exact hv.symm)
          rw [hee'] at h1; exact h1
  have hsub : cvcImageSet x C ⊆ V := by
    intro v hv; unfold cvcImageSet at hv
    rw [Finset.mem_insert, Finset.mem_union] at hv
    rcases hv with rfl | hv | hv
    · exact hroot_mem
    · rw [Finset.mem_image] at hv; obtain ⟨j, hj, rfl⟩ := hv; exact (Finset.mem_filter.mp hj).2
    · rw [Finset.mem_image] at hv; obtain ⟨e, _, rfl⟩ := hv; exact helem_mem e
  have hC_le : C.card ≤ x.s := by
    have := Finset.card_le_card hsub
    rw [card_cvcImageSet] at this
    omega
  have hC_cov : ∀ e : Fin x.m, ∃ j ∈ C, e ∈ x.sets j := by
    intro e
    by_contra hno
    let A : Finset (Fin (x.t + 2 * x.m + 2)) := {cvcElemV x e, cvcElemLeaf x e}
    have hcl : ∀ u ∈ A, ∀ w,
        wSubAdj (inducedWEdges (setCoverToCVCGraph x) V) u w = true → w ∈ A := by
      intro u hu w hadj
      obtain ⟨hg, _, hwV⟩ := cvc_induced_edge_adj _ _ hadj
      dsimp only [A] at hu
      rw [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · rcases cvc_adj_cases x _ _ hg with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨j, ⟨h1, _⟩ | ⟨_, h2⟩⟩ |
            ⟨j, e', he', ⟨h1, _⟩ | ⟨h1, h2⟩⟩ | ⟨e', ⟨he1, rfl⟩ | ⟨_, h2⟩⟩
        · have hv := congrArg Fin.val h1; simp at hv
        · have hv := congrArg Fin.val h2; simp at hv; omega
        · have hv := congrArg Fin.val h1; simp at hv
        · have hv := congrArg Fin.val h2; simp at hv; omega
        · have hv := congrArg Fin.val h1; simp at hv; omega
        · have hee' : e' = e := Fin.ext (by have hv := congrArg Fin.val h2; simp at hv; exact hv.symm)
          rw [hee'] at he'
          exact absurd ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← h1]⟩, he'⟩ hno
        · have hee' : e' = e := Fin.ext (by have hv := congrArg Fin.val he1; simp at hv; exact hv.symm)
          rw [hee']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · have hv := congrArg Fin.val h2; simp at hv; omega
      · rcases cvc_adj_cases x _ _ hg with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨j, ⟨h1, _⟩ | ⟨_, h2⟩⟩ |
            ⟨j, e', _, ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨e', ⟨h1, _⟩ | ⟨rfl, h2⟩⟩
        · have hv := congrArg Fin.val h1; simp at hv
        · have hv := congrArg Fin.val h2; simp at hv; omega
        · have hv := congrArg Fin.val h1; simp at hv
        · have hv := congrArg Fin.val h2; simp at hv; omega
        · have hv := congrArg Fin.val h1; simp at hv; omega
        · have hv := congrArg Fin.val h2; simp at hv; omega
        · have hv := congrArg Fin.val h1; simp at hv; omega
        · have hee' : e' = e := Fin.ext (by have hv := congrArg Fin.val h2; simp at hv; exact hv.symm)
          rw [hee']; exact Finset.mem_insert_self _ _
    have hroot_inA := wSubReachSet_closed _ A hcl (Finset.mem_insert_self _ _) _
      (hconn (cvcElemV x e) (helem_mem e) (cvcRoot x) hroot_mem)
    dsimp only [A] at hroot_inA
    rw [Finset.mem_insert, Finset.mem_singleton] at hroot_inA
    rcases hroot_inA with hr | hr <;> [have hv := congrArg Fin.val hr; have hv := congrArg Fin.val hr] <;>
      simp at hv <;> omega
  exact ⟨hroot_mem, helem_mem, hsub, hC_le, ⟨hC_le, hC_cov⟩⟩

/-- **Decision Equivalence `SetCover` `↔` `ConnectedVertexCover` (`setCover_to_cvc_iff`).** -/
theorem setCover_to_cvc_iff (x : SetCoverInst) :
    HasSetCover x ↔ HasConnectedVC (setCoverToCVCGraph x) (x.m + 1 + x.s) := by
  constructor
  · rintro ⟨C, hC⟩; exact ⟨cvcImageSet x C, isConnectedVC_cvcImageSet x hC⟩
  · rintro ⟨V, hV⟩
    rcases Nat.eq_zero_or_pos x.m with hm0 | hm_pos
    · refine ⟨∅, ⟨Nat.zero_le _, fun e => Fin.elim0 (hm0 ▸ e)⟩⟩
    · exact ⟨_, (isConnectedVC_setCover_char x hm_pos hV).2.2.2.2⟩

/-- **Exact `1-to-1` Parsimonious Equivalence `SetCover` `≃` `ConnectedVertexCover`
(`setCover_to_cvc_parsimonious_equiv`):** when `1 ≤ x.m` and every valid set cover uses the full
budget `x.s` (as holds for all nontrivial `kSATToHittingSet` instances), `cvcImageSet` gives an
exact bijection `{ C // IsSetCover x C } ≃ { V // IsConnectedVC (setCoverToCVCGraph x) (x.m + 1 + x.s) V }`,
preserving exact solution counts and parity (`% 2`). -/
noncomputable def setCover_to_cvc_parsimonious_equiv (x : SetCoverInst) (hm : 1 ≤ x.m)
    (hexact_size : ∀ C, IsSetCover x C → C.card = x.s) :
    { C : Finset (Fin x.t) // IsSetCover x C } ≃
      { V : Finset (Fin (x.t + 2 * x.m + 2)) //
          IsConnectedVC (setCoverToCVCGraph x) (x.m + 1 + x.s) V } where
  toFun C := ⟨cvcImageSet x C.1, isConnectedVC_cvcImageSet x C.2⟩
  invFun V := ⟨Finset.univ.filter (fun j => cvcSetV x j ∈ V.1),
    (isConnectedVC_setCover_char x hm V.2).2.2.2.2⟩
  left_inv C := by
    apply Subtype.ext; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cvcImageSet, Finset.mem_insert,
      Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h | ⟨j', hj', he⟩ | ⟨e, he⟩)
      · exfalso; have hv := congrArg Fin.val h; simp at hv
      · convert hj'; exact Fin.ext (by have hv := congrArg Fin.val he; simp at hv; exact hv.symm)
      · exfalso; have hv := congrArg Fin.val he; simp at hv; omega
    · intro hj; exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
  right_inv V := by
    apply Subtype.ext
    have hch := isConnectedVC_setCover_char x hm V.2
    let C := Finset.univ.filter fun j => cvcSetV x j ∈ V.1
    have hCeq : C.card = x.s := hexact_size C hch.2.2.2.2
    exact Finset.eq_of_subset_of_card_le hch.2.2.1 (by rw [card_cvcImageSet, hCeq]; exact V.2.1)

/-- Exact count and parity equality (`% 2`) from `setCover_to_cvc_parsimonious_equiv`. -/
theorem setCover_to_cvc_count_eq (x : SetCoverInst) (hm : 1 ≤ x.m)
    (hexact_size : ∀ C, IsSetCover x C → C.card = x.s) :
    setCoverCount x = countConnectedVC (setCoverToCVCGraph x) (x.m + 1 + x.s) ∧
    setCoverCount x % 2 = countConnectedVC (setCoverToCVCGraph x) (x.m + 1 + x.s) % 2 := by
  unfold setCoverCount countConnectedVC
  have e1 : { C // C ∈ (Finset.univ : Finset (Finset (Fin x.t))).filter fun C => IsSetCover x C } ≃
      { C // IsSetCover x C } :=
    ⟨fun ⟨C, h⟩ => ⟨C, (Finset.mem_filter.mp h).2⟩,
     fun ⟨C, h⟩ => ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩, fun _ => rfl, fun _ => rfl⟩
  have e2 : { V // IsConnectedVC (setCoverToCVCGraph x) (x.m + 1 + x.s) V } ≃
      { V // V ∈ (Finset.univ : Finset (Finset (Fin (x.t + 2 * x.m + 2)))).filter fun V =>
        IsConnectedVC (setCoverToCVCGraph x) (x.m + 1 + x.s) V } :=
    ⟨fun ⟨V, h⟩ => ⟨V, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩,
     fun ⟨V, h⟩ => ⟨V, (Finset.mem_filter.mp h).2⟩, fun _ => rfl, fun _ => rfl⟩
  have hcnt :
      ((Finset.univ : Finset (Finset (Fin x.t))).filter fun C => IsSetCover x C).card =
      ((Finset.univ : Finset (Finset (Fin (x.t + 2 * x.m + 2)))).filter fun V =>
        IsConnectedVC (setCoverToCVCGraph x) (x.m + 1 + x.s) V).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr ((e1.trans (setCover_to_cvc_parsimonious_equiv x hm hexact_size)).trans e2)
  exact ⟨hcnt, congrArg (· % 2) hcnt⟩

/-- Concrete minimal-size `SetCoverInst` witness (`m = 1, t = 2, s = 1`, `N = 6`, budget `3`). -/
def smallSetCoverEx : SetCoverInst where
  m := 1
  t := 2
  sets j := if j.val = 0 then {0} else ∅
  s := 1

/-- Pure-kernel `decide` check verifying exact parsimonious count equality `1 = 1` between
`smallSetCoverEx` and `setCoverToCVCGraph smallSetCoverEx` (`budget = 3` on `6` vertices). -/
theorem setCover_to_cvc_small_decide :
    setCoverCount smallSetCoverEx = 1 ∧
    countConnectedVC (setCoverToCVCGraph smallSetCoverEx) 3 = 1 := by
  decide

end PNP.BHKK07CDLMNOPSW16SubsetSETHCore

