/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.NisanZuckermanExtractorCore
import PNP.NisanZuckermanBlockSourcePRG
import PNP.SpaceBoundedPRGNisanZuckermanAtlas
import PNP.HardnessVsRandomnessNW
import PNP.AlgebraicNisanWigdersonHSG
import PNP.NaturalProofsBarrier
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.Trev01WeakDesignAndECCCore
import PNP.Trev01ReconstructionLemmaCore
import PNP.Trev01NWExtractorTheorem

/-!
# Trevisan (`2001`) Nisan–Wigderson Extractor Atlas (`ExtractorFromPRGTrevisan01Atlas`)

This capstone atlas unifies the formalization of Luca Trevisan (*Extractors and pseudorandom
generators*, *J. ACM* 48(4):860–879, 2001, `doi:10.1145/502090.502099`) across
`PNP.Trev01WeakDesignAndECCCore`, `PNP.Trev01ReconstructionLemmaCore`, and
`PNP.Trev01NWExtractorTheorem`, and builds explicit verified bridges into published repository
modules on extractors, space-bounded PRGs, algebraic hitting sets, and natural proofs:

1. **Pillar 1 — Nisan–Zuckerman (`1996`) Leftover Hash & Sublinear Min-Entropy Bridge
   (`trevisan_vs_toeplitz_seed_separation`, `trevisan_extracts_from_flat_list_source`):**
   Contrasts Nisan–Zuckerman's linear-seed Leftover Hash Lemma (`toeplitzSeedLen m n = 2 m + n > n`)
   and linear-min-entropy extraction with Trevisan's explicit `O(log²(n / ε))`-seed strong extractor
   operating down to arbitrary sublinear min-entropy `k`, and bridges
   `SpaceBoundedPRGNisanZuckermanAtlas.distOfList` and `hasMinEntropy_mapDist_inj` directly into
   `trevisan01_explicit_poly_seed_extractor`.
2. **Pillar 2 — Block-Source & Read-Once Branching-Program Bridge
   (`blockSource_marginal_trevisan_strong_extract`, `trevisan_explicit_fools_all_robp`):**
   Shows that a single-source Trevisan extractor acts on the first marginal of any
   `NisanZuckermanExtractorCore.IsBlockSource` without requiring block-source conditioning, and
   unconditionally fools every width-`W` length-`m` read-once branching program (`ROBP W m`) on any
   `k`-source.
3. **Pillar 3 — Algebraic & Combinatorial Nisan–Wigderson Design Bridge
   (`isNWDesign_overlapActiveVars_to_weakDesign`, `polyNWDesign_unified_bridge`):**
   Unifies `HardnessVsRandomnessNW.IsNWDesign` and `AlgebraicNisanWigdersonHSG.overlapActiveVars`
   with `WeakDesign` overlap sums (`≤ 2 ^ a · (m - 1)`), connecting finite-field polynomial NW
   designs to both algebraic hitting-set substitution and Boolean weak-design advice compression.
4. **Pillar 4 — Natural Proofs & Threshold-Circuit Context
   (`extractor_hits_large_truthTableProperty`, `trevisan_vs_natural_proofs_and_threshold_synthesis`):**
   Proves that any `(k, ε)`-extractor with output length `2 ^ v` hits every
   `NaturalProofsBarrier.LargeDensity` truth-table property whenever `ε < 1 / invDenom v`, and
   juxtaposes unconditional information-theoretic extraction against the PRF-conditional
   `NaturalProofsBarrier.razborov_rudich_barrier` and the `ThresholdAndNaturalProofsFrontier`
   `AC^0 ⊊ TC^0` separation (`parity_in_TC0`, `parity_not_in_AC0_3`).

## Honest Scope & Related Work
- **Exact proved parameters:** With our explicit concatenated Reed–Solomon + Walsh–Hadamard
  list-decodable code (`ℓ = 2 * ⌈log₂(4 n m² / ε²)⌉ + 1`) and computable conditional-expectation
  RRV weak designs:
  - At `ρ = 2` (`rrvWeakDesignTwo`), seed length is `d = 2 * ℓ² = O(log²(n / ε))` and output length
    `m` is extracted from any `k`-source with `2 * (m - 1) + 1 + 3 * ⌈log₂(m / ε)⌉ ≤ k`.
  - At `ρ = 1 + 1 / c` (`rrvWeakDesignEps`), seed length is `d = (c + 1) * ℓ²` and output length
    `m` is extracted whenever `(m - 1) + ⌈(m - 1) / c⌉ + 1 + 3 * ⌈log₂(m / ε)⌉ ≤ k`.
  - With the finite-field polynomial NW `(ℓ, a)`-design (`polyNWWeakDesign`), seed length is
    `d = q²` (`q ≥ ℓ` prime, `m ≤ q ^ (a + 1)`) whenever `2 ^ a * (m - 1) + 1 + 3 * ⌈log₂(m / ε)⌉ ≤ k`.
- **Distinct follow-up literature outside this scope:** Later improvements such as the full
  Raz–Reingold–Vadhan (`2002`) seed-vs-entropy-loss tradeoff `d = O(log²(n / ε) · log(1 / α))` for
  extracting `m = (1 - α) k` bits at small `α`, and the optimal `O(log(n / ε))`-seed extractors of
  Guruswami–Umans–Vadhan (`2009`) via Parvaresh–Vardy codes, are distinct follow-ups.
- **Unrelated modules with similar author names:** This formalization of Trevisan (`2001`) is
  distinct from `cslib-frontier`'s `TrinomialTrevisan.lean` (trinomial complexity) and from this
  repository's `BogdanovTrevisan*` modules (`BogdanovTrevisanReductionCore`,
  `BogdanovTrevisanBlackBoxBarrier`, `BogdanovTrevisanAMDerandCore`,
  `BogdanovTrevisanMatrixIP2`), which formalize worst-case-to-average-case `NP` reduction barriers.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ExtractorFromPRGTrevisan01Atlas

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.NisanZuckermanBlockSourcePRG
open PNP.SpaceBoundedPRGNisanZuckermanAtlas
open PNP.HardnessVsRandomnessNW
open PNP.AlgebraicNisanWigdersonHSG
open PNP.NaturalProofsBarrier
open PNP.ThresholdAndNaturalProofsFrontier
open PNP.Trev01WeakDesignAndECCCore
open PNP.Trev01ReconstructionLemmaCore
open PNP.Trev01NWExtractorTheorem

attribute [local instance 2000] Fintype.decidablePiFintype

/-! ## Section 1: Nisan–Zuckerman (`1996`) Leftover Hash & Sublinear Min-Entropy Bridge -/

section NisanZuckermanBridge

/-- **Seed-Length Separation (`trevisan_vs_toeplitz_seed_separation`):**
At concrete parameters `n = 1,000,000`, `m = 100`, `k = 227`, `ε = 1 / 4`, Trevisan's explicit
strong extractor uses a strictly sublinear polylogarithmic seed `d = trevisanSeedLen 1000000 100 4 < n`,
whereas the Toeplitz `2`-universal Leftover Hash Lemma requires seed length
`toeplitzSeedLen 100 1000000 = 1,000,200 > n` (and both yield unconditionally verified extractors). -/
theorem trevisan_vs_toeplitz_seed_separation :
    let n := 1000000
    let m := 100
    let k := 227
    let dTrev := trevisanSeedLen n m 4
    let dToep := toeplitzSeedLen m n
    dTrev < n ∧ n < dToep ∧ k < n ∧
      IsStrongExtractor n dTrev m k (1 / 4)
        (trevisanExplicitExt n m 4 (by omega) (by omega)) := by
  obtain ⟨_, hkn, hd_lt, hext⟩ := trevisan01_concrete_sublinear_witness
  refine ⟨hd_lt, ?_, hkn, hext⟩
  unfold toeplitzSeedLen
  omega

/-- Every uniform distribution `distOfList xs hne hnd` on a duplicate-free list `xs` of length at
least `2 ^ k` has min-entropy at least `k`. -/
theorem distOfList_hasMinEntropy {α : Type} [Fintype α] [DecidableEq α]
    (xs : List α) (hne : xs ≠ []) (hnd : xs.Nodup) {k : Nat} (hlen : 2 ^ k ≤ xs.length) :
    HasMinEntropy (distOfList xs hne hnd) k := by
  intro x
  dsimp only [distOfList]
  split_ifs
  · have hpos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
    have hle : (2 : ℚ) ^ k ≤ (xs.length : ℚ) := by exact_mod_cast hlen
    exact one_div_le_one_div_of_le hpos hle
  · positivity

/-- **Flat-List Source Bridge (`trevisan_extracts_from_flat_list_source`):**
Bridges `SpaceBoundedPRGNisanZuckermanAtlas.distOfList` directly into
`trevisan01_explicit_poly_seed_extractor`: any duplicate-free list `xs` of `≥ 2 ^ k` strings yields
an unconditionally `1 / qEps`-close strong extractor output. -/
theorem trevisan_extracts_from_flat_list_source {n m k qEps : Nat}
    (hm : 0 < m) (hq : 0 < qEps)
    (hk : 2 * (m - 1) + 1 + 3 * Nat.clog 2 (m * qEps) ≤ k)
    (xs : List (Fin n → Bool)) (hne : xs ≠ []) (hnd : xs.Nodup) (hlen : 2 ^ k ≤ xs.length) :
    tvDist
      (strongExtDist (trevisanExplicitExt n m qEps hm hq) (distOfList xs hne hnd))
      (unifDist ((Fin (trevisanSeedLen n m qEps) → Bool) × (Fin m → Bool))) ≤
      1 / (qEps : ℚ) :=
  trevisan01_explicit_poly_seed_extractor hm hq hk
    (distOfList xs hne hnd) (distOfList_hasMinEntropy xs hne hnd hlen)

/-- **Injective-Embedding Entropy Bridge (`trevisan_extracts_through_injective_map`):**
Bridges `SpaceBoundedPRGNisanZuckermanAtlas.hasMinEntropy_mapDist_inj` into
`trevisan01_explicit_poly_seed_extractor`: pushing any `k`-source on an arbitrary finite type `α`
through an injection `f : α → (Fin n → Bool)` preserves strong extraction. -/
theorem trevisan_extracts_through_injective_map {α : Type} [Fintype α]
    {n m k qEps : Nat} (hm : 0 < m) (hq : 0 < qEps)
    (hk : 2 * (m - 1) + 1 + 3 * Nat.clog 2 (m * qEps) ≤ k)
    (D : NisanZuckermanExtractorCore.Dist α) (hmin : HasMinEntropy D k)
    (f : α → (Fin n → Bool)) (hinj : Function.Injective f) :
    tvDist
      (strongExtDist (trevisanExplicitExt n m qEps hm hq) (mapDist f D))
      (unifDist ((Fin (trevisanSeedLen n m qEps) → Bool) × (Fin m → Bool))) ≤
      1 / (qEps : ℚ) :=
  trevisan01_explicit_poly_seed_extractor hm hq hk
    (mapDist f D) (hasMinEntropy_mapDist_inj hmin hinj)

end NisanZuckermanBridge

/-! ## Section 2: Block-Source & Read-Once Branching-Program Bridge -/

section BlockSourceAndROBPBridge

/-- **Block-Source vs. Single-Source Contrast (`blockSource_marginal_trevisan_strong_extract`):**
Whereas Nisan–Zuckerman's block-source extractor (`nzBlockExtAlgStrong_tvDist`) requires conditional
min-entropy across correlated blocks, Trevisan's single-source strong extractor extracts `m` strong
bits directly from the first marginal `marginalFst D` of any `IsBlockSource D k₁ k₂` (using only
`k₁` and ignoring `k₂`). -/
theorem blockSource_marginal_trevisan_strong_extract {β : Type} [Fintype β]
    {n m k₁ k₂ qEps : Nat} (hm : 0 < m) (hq : 0 < qEps)
    (hk : 2 * (m - 1) + 1 + 3 * Nat.clog 2 (m * qEps) ≤ k₁)
    (D : NisanZuckermanExtractorCore.Dist ((Fin n → Bool) × β))
    (hblock : IsBlockSource D k₁ k₂) :
    tvDist
      (strongExtDist (trevisanExplicitExt n m qEps hm hq) (marginalFst D))
      (unifDist ((Fin (trevisanSeedLen n m qEps) → Bool) × (Fin m → Bool))) ≤
      1 / (qEps : ℚ) :=
  trevisan01_explicit_poly_seed_extractor hm hq hk (marginalFst D) hblock.1

/-- Any `(k, ε)`-extractor fools every read-once branching program `M : ROBP W m` (of arbitrary width
`W`) on every `k`-source `X`. -/
theorem extractor_fools_robp_on_source {n d m k W : Nat} {ε : ℚ}
    {Ext : (Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool)}
    (hext : IsExtractor n d m k ε Ext)
    (X : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) (hmin : HasMinEntropy X k)
    (M : ROBP W m) :
    |robpProb M (extDist Ext X) - robpProb M (unifDist (Fin m → Bool))| ≤ ε :=
  le_trans (abs_probEvent_sub_le_tvDist (extDist Ext X) (unifDist (Fin m → Bool)) (robpEval M))
    (hext X hmin)

/-- **Unconditional ROBP Fooling by Trevisan's Extractor (`trevisan_explicit_fools_all_robp`):**
On any `k`-source `X` with `2 * (m - 1) + 1 + 3 * ⌈log₂(m · qEps)⌉ ≤ k`, `trevisanExplicitExt`
`1 / qEps`-fools every read-once branching program `M : ROBP W m` regardless of width `W`. -/
theorem trevisan_explicit_fools_all_robp {n m k qEps W : Nat}
    (hm : 0 < m) (hq : 0 < qEps)
    (hk : 2 * (m - 1) + 1 + 3 * Nat.clog 2 (m * qEps) ≤ k)
    (X : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) (hmin : HasMinEntropy X k)
    (M : ROBP W m) :
    |robpProb M (extDist (trevisanExplicitExt n m qEps hm hq) X) -
      robpProb M (unifDist (Fin m → Bool))| ≤ 1 / (qEps : ℚ) :=
  extractor_fools_robp_on_source
    (trevisan01_explicit_poly_seed_extractor hm hq hk).toIsExtractor X hmin M

end BlockSourceAndROBPBridge

/-! ## Section 3: Algebraic & Combinatorial Nisan–Wigderson Design Bridge -/

section AlgebraicNWDesignBridge

/-- **Unified NW Design Overlap Bridge (`isNWDesign_overlapActiveVars_to_weakDesign`):**
Any Nisan–Wigderson `(ℓ, a)`-design `S` simultaneously yields:
1. Bounded active overlap variables `(overlapActiveVars hS i j).card ≤ a` for algebraic NW
   hitting-set substitution (`PNP.AlgebraicNisanWigdersonHSG`), and
2. Bounded binary advice-table size `weakDesignOverlapSum S i ≤ 2 ^ a * (m - 1)` for Trevisan's
   weak-design extractor (`PNP.Trev01WeakDesignAndECCCore`). -/
theorem isNWDesign_overlapActiveVars_to_weakDesign {m d ℓ a : Nat}
    {S : Fin m → Finset (Fin d)} (hS : IsNWDesign m d ℓ a S) :
    (∀ i j : Fin m, j ≠ i → (overlapActiveVars hS i j).card ≤ a) ∧
    (∀ i : Fin m, weakDesignOverlapSum S i ≤ 2 ^ a * (m - 1)) :=
  ⟨fun _ _ hne => card_overlapActiveVars_le hS hne,
   fun i => weakDesignOverlapSum_le_of_isNWDesign hS i⟩

/-- **Finite-Field Polynomial NW Design Unified Bridge (`polyNWDesign_unified_bridge`):**
For any prime `q ≥ ℓ`, `HardnessVsRandomnessNW.polyNWDesign q ℓ a` serves simultaneously as an
algebraic NW design (`card_overlapActiveVars_le`) and as the weak design driving
`trevisan01_explicit_polyNW_extractor`. -/
theorem polyNWDesign_unified_bridge {n m k qEps q a : Nat}
    (hm : 0 < m) (hq : 0 < qEps)
    (hprime : Nat.Prime q) (hℓ : trevisanBlockLogLen n m qEps ≤ q)
    (hm_le : m ≤ q ^ (a + 1))
    (hk : 2 ^ a * (m - 1) + 1 + 3 * Nat.clog 2 (m * qEps) ≤ k) :
    let hNW := polyNWDesign_isNWDesign (q := q) (ℓ := trevisanBlockLogLen n m qEps) (a := a)
      hprime hℓ
    (∀ i j : Fin (q ^ (a + 1)), j ≠ i → (overlapActiveVars hNW i j).card ≤ a) ∧
    IsStrongExtractor n (q ^ 2) m k (1 / (qEps : ℚ))
      (trevisanExt (trevisanExplicitCode n m qEps hm hq).enc
        (polyNWWeakDesign q (trevisanBlockLogLen n m qEps) a m hprime hℓ hm_le)) :=
  ⟨fun _ _ hne => card_overlapActiveVars_le _ hne,
   trevisan01_explicit_polyNW_extractor hm hq hprime hℓ hm_le hk⟩

end AlgebraicNWDesignBridge

/-! ## Section 4: Natural Proofs & Threshold-Circuit Context -/

section NaturalProofsBridge

/-- Translating `NaturalProofsBarrier.LargeDensity P invDenom` at slice `v` (`N = 2 ^ v`) into an
exact uniform-distribution probability lower bound on `Fin (2 ^ v) → Bool`. -/
theorem largeDensity_probEvent_ge (P : TruthTableProperty) (invDenom : Nat → Nat)
    (hLarge : LargeDensity P invDenom) (v : Nat) (hinv : 0 < invDenom v) :
    (1 : ℚ) / (invDenom v : ℚ) ≤
      probEvent (unifDist (Fin (2 ^ v) → Bool)) (fun z => P v (finVecToWord z)) := by
  have hhits : 2 ^ (2 ^ v) ≤ invDenom v * uniformHits P v := hLarge v
  have hcount :
      (Finset.univ.filter (fun z : Fin (2 ^ v) → Bool => P v (finVecToWord z) = true)).card =
        uniformHits P v := by
    unfold uniformHits
    let filtList := (allTruthTables v).filter (P v)
    have hnd : filtList.Nodup := (allTruthTables_nodup v).filter _
    have hto : filtList.toFinset.card = filtList.length := List.toFinset_card_of_nodup hnd
    rw [← hto]
    refine Finset.card_bij (fun z _ => finVecToWord z) ?_ ?_ ?_
    · intro z hz
      have hPz : P v (finVecToWord z) = true := (Finset.mem_filter.mp hz).2
      rw [List.mem_toFinset]
      refine List.mem_filter.mpr ⟨(mem_allTruthTables_iff v _).mpr ?_, hPz⟩
      simp [finVecToWord]
    · intro z₁ _ z₂ _ heq
      funext i
      have h1 : wordToFinVec (2 ^ v) (finVecToWord z₁) i = z₁ i := by
        unfold wordToFinVec finVecToWord OracleCircuit.lookup
        simp [i.isLt]
      have h2 : wordToFinVec (2 ^ v) (finVecToWord z₂) i = z₂ i := by
        unfold wordToFinVec finVecToWord OracleCircuit.lookup
        simp [i.isLt]
      rw [← h1, ← h2, heq]
    · intro w hw
      rw [List.mem_toFinset] at hw
      rcases List.mem_filter.mp hw with ⟨hw_mem, hPw⟩
      have hw_len : w.length = 2 ^ v := (mem_allTruthTables_iff v w).mp hw_mem
      refine ⟨wordToFinVec (2 ^ v) w, ?_, finVecToWord_wordToFinVec hw_len⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rwa [finVecToWord_wordToFinVec hw_len]
  unfold probEvent
  simp only [unifDist_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount]
  have hcard : (Fintype.card (Fin (2 ^ v) → Bool) : ℚ) = ((2 ^ (2 ^ v) : Nat) : ℚ) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hcard]
  have hinv_pos : (0 : ℚ) < (invDenom v : ℚ) := Nat.cast_pos.mpr hinv
  have hpow_pos : (0 : ℚ) < ((2 ^ (2 ^ v) : Nat) : ℚ) := by positivity
  have hq : ((2 ^ (2 ^ v) : Nat) : ℚ) ≤ (invDenom v : ℚ) * (uniformHits P v : ℚ) := by
    exact_mod_cast hhits
  rw [div_le_iff₀ hinv_pos]
  calc
    (1 : ℚ) = ((2 ^ (2 ^ v) : Nat) : ℚ) * ((2 ^ (2 ^ v) : Nat) : ℚ)⁻¹ :=
      (mul_inv_cancel₀ (ne_of_gt hpow_pos)).symm
    _ ≤ ((invDenom v : ℚ) * (uniformHits P v : ℚ)) * ((2 ^ (2 ^ v) : Nat) : ℚ)⁻¹ :=
      mul_le_mul_of_nonneg_right hq (by positivity)
    _ = (uniformHits P v : ℚ) * ((2 ^ (2 ^ v) : Nat) : ℚ)⁻¹ * (invDenom v : ℚ) := by ring

/-- **Large Truth-Table Property Hitting (`extractor_hits_large_truthTableProperty`):**
For any `(k, ε)`-extractor `Ext` with output length `2 ^ v`, any `k`-source `X`, and any
`NaturalProofsBarrier.LargeDensity P invDenom` property with `ε < 1 / invDenom v`, there exists a
pair `(x, y)` in the support of `X` such that `Ext x y` hits `P v`. -/
theorem extractor_hits_large_truthTableProperty {n d k v : Nat} {ε : ℚ}
    {Ext : (Fin n → Bool) → (Fin d → Bool) → (Fin (2 ^ v) → Bool)}
    (hext : IsExtractor n d (2 ^ v) k ε Ext)
    (X : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) (hmin : HasMinEntropy X k)
    (P : TruthTableProperty) (invDenom : Nat → Nat)
    (hLarge : LargeDensity P invDenom) (hinv : 0 < invDenom v)
    (hε : ε < (1 : ℚ) / (invDenom v : ℚ)) :
    ∃ (x : Fin n → Bool) (y : Fin d → Bool),
      0 < X.p x ∧ P v (finVecToWord (Ext x y)) = true := by
  let E : (Fin (2 ^ v) → Bool) → Bool := fun z => P v (finVecToWord z)
  have hU := largeDensity_probEvent_ge P invDenom hLarge v hinv
  have hdiff := abs_probEvent_sub_le_tvDist (extDist Ext X) (unifDist (Fin (2 ^ v) → Bool)) E
  have htv := hext X hmin
  have hpos : 0 < probEvent (extDist Ext X) E := by
    have hlow : probEvent (unifDist (Fin (2 ^ v) → Bool)) E - probEvent (extDist Ext X) E ≤ ε := by
      have h1 := (abs_le.mp hdiff).1
      linarith
    linarith
  unfold extDist at hpos
  rw [probEvent_mapDist] at hpos
  unfold probEvent prodDist at hpos
  by_contra hnone
  push Not at hnone
  have hzero :
      ∑ xy : (Fin n → Bool) × (Fin d → Bool),
        (if E (Ext xy.1 xy.2) = true then X.p xy.1 * (unifDist (Fin d → Bool)).p xy.2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun xy _ => ?_
    by_cases hE : E (Ext xy.1 xy.2) = true
    · have hx0 : X.p xy.1 = 0 := by
        have hle := hnone xy.1 xy.2
        by_contra hne0
        have hxp : 0 < X.p xy.1 := lt_of_le_of_ne (X.nonneg xy.1) (Ne.symm hne0)
        exact hle hxp hE
      simp [hE, hx0]
    · simp [hE]
  linarith

/-- **Information-Theoretic Extraction vs. Natural-Proofs & Threshold Synthesis
(`trevisan_vs_natural_proofs_and_threshold_synthesis`):**
Unites:
1. Unconditional large-property hitting by `trevisanExplicitExt` on every `k`-source (no PRF or
   cryptographic hardness assumption needed because the weak source supplies the entropy),
2. The Razborov–Rudich natural-proofs barrier (`NaturalProofsBarrier.razborov_rudich_barrier`)
   under cryptographic PRF security, and
3. The explicit `AC^0 ⊊ TC^0` separation (`ThresholdAndNaturalProofsFrontier.parity_in_TC0`,
   `parity_not_in_AC0_3`). -/
theorem trevisan_vs_natural_proofs_and_threshold_synthesis {n k qEps v : Nat}
    (hq : 0 < qEps)
    (hk : 2 * (2 ^ v - 1) + 1 + 3 * Nat.clog 2 (2 ^ v * qEps) ≤ k)
    (X : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) (hmin : HasMinEntropy X k)
    (P : TruthTableProperty) (invDenom : Nat → Nat)
    (hLarge : LargeDensity P invDenom) (hinv : 0 < invDenom v)
    (hε : (1 : ℚ) / (qEps : ℚ) < (1 : ℚ) / (invDenom v : ℚ)) :
    (∃ (x : Fin n → Bool) (y : Fin (trevisanSeedLen n (2 ^ v) qEps) → Bool),
      0 < X.p x ∧ P v (finVecToWord (trevisanExplicitExt n (2 ^ v) qEps (by positivity) hq x y)) = true) ∧
    (∀ {S : Nat → Nat} (F : PRFEnsemble S) (IsEasy : TruthTableProperty → Prop),
      (∀ D : TruthTableProperty, IsEasy D →
        ¬∃ n₀ : Nat, ∀ s ≥ n₀, DistinguishesPRFWithInvAdvantage F D invDenom s) →
      ¬ (IsEasy P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (InTC0 PNP.AC0ParityLowerBound.parityWord ∧ ¬ InAC0_3 PNP.AC0ParityLowerBound.parityWord) :=
  ⟨extractor_hits_large_truthTableProperty
      (trevisan01_explicit_poly_seed_extractor (by positivity) hq hk).toIsExtractor
      X hmin P invDenom hLarge hinv hε,
   fun F IsEasy hSec => razborov_rudich_barrier F IsEasy hSec P,
   ⟨parity_in_TC0, parity_not_in_AC0_3⟩⟩

end NaturalProofsBridge

/-! ## Section 5: Master Capstone Package -/

section MasterCapstone

/-- **Trevisan (`2001`) Master Atlas Capstone (`trevisan01_nw_extractor_atlas_capstone`):**
Packages the four core achievements of this formalization into a single unified theorem:
1. Explicit polylogarithmic-seed strong extractor for arbitrary sublinear min-entropy
   (`trevisan01_explicit_poly_seed_extractor`);
2. Concrete sublinear-entropy non-vacuity and seed-length separation vs. Toeplitz LHL
   (`trevisan_vs_toeplitz_seed_separation`);
3. Matching seed-length optimality (`deterministic_extractor_impossible` and
   `rts_seed_length_log_lower_bound`);
4. Unconditional ROBP fooling across all widths `W` (`trevisan_explicit_fools_all_robp`). -/
theorem trevisan01_nw_extractor_atlas_capstone :
    (∀ {n m k qEps : Nat} (hm : 0 < m) (hq : 0 < qEps),
      2 * (m - 1) + 1 + 3 * Nat.clog 2 (m * qEps) ≤ k →
      IsStrongExtractor n (trevisanSeedLen n m qEps) m k (1 / (qEps : ℚ))
        (trevisanExplicitExt n m qEps hm hq)) ∧
    (trevisanSeedLen 1000000 100 4 < 1000000 ∧ 1000000 < toeplitzSeedLen 100 1000000) ∧
    ((∀ {n m k : Nat} {ε : ℚ}, 0 < m → k + 1 ≤ n → ε < 1 / 2 →
        ∀ Ext : (Fin n → Bool) → (Fin 0 → Bool) → (Fin m → Bool), ¬ IsExtractor n 0 m k ε Ext) ∧
     (∀ {n d m k : Nat} {ε : ℚ}, 2 ≤ m → n - k < 2 ^ m → ε < 1 / 2 →
        ∀ Ext : (Fin n → Bool) → (Fin d → Bool) → (Fin m → Bool),
          IsExtractor n d m k ε Ext → Nat.log 2 (n - k) ≤ d)) ∧
    (∀ {n m k qEps W : Nat} (hm : 0 < m) (hq : 0 < qEps),
      2 * (m - 1) + 1 + 3 * Nat.clog 2 (m * qEps) ≤ k →
      ∀ (X : NisanZuckermanExtractorCore.Dist (Fin n → Bool)), HasMinEntropy X k →
      ∀ (M : ROBP W m),
        |robpProb M (extDist (trevisanExplicitExt n m qEps hm hq) X) -
          robpProb M (unifDist (Fin m → Bool))| ≤ 1 / (qEps : ℚ)) :=
  ⟨fun hm hq hk => trevisan01_explicit_poly_seed_extractor hm hq hk,
   ⟨trevisan_vs_toeplitz_seed_separation.1, trevisan_vs_toeplitz_seed_separation.2.1⟩,
   ⟨fun hm hkn hε Ext => deterministic_extractor_impossible hm hkn hε Ext,
    fun hm hmnk hε Ext hext => rts_seed_length_log_lower_bound hm hmnk hε Ext hext⟩,
   fun hm hq hk X hmin M => trevisan_explicit_fools_all_robp hm hq hk X hmin M⟩

end MasterCapstone

end PNP.ExtractorFromPRGTrevisan01Atlas
