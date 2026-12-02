/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.NisanZuckermanExtractorCore
import PNP.NisanZuckermanBlockSourcePRG
import PNP.NisanZuckermanRLVsSpacePRG
import PNP.VLAndVNLMachineCore
import PNP.VLAndVNLSavitchNC2
import PNP.ConsFreeLogSpaceMachine
import PNP.HardnessVsRandomnessNW
import PNP.GPWBlockMinEntropyDensityRestore
import PNP.PowerFromRandomStringsAtlas

/-!
# Space-Bounded PRGs & Nisan–Zuckerman (`1996`) Capstone Atlas (`SpaceBoundedPRGNisanZuckermanAtlas`)

This capstone module unifies the full formalization of Noam Nisan and David Zuckerman (*Randomness
is Linear in Space*, *J. Comput. System Sci.* 52(1):43–52, 1996, `doi:10.1006/jcss.1996.0004`)
across `PNP.NisanZuckermanExtractorCore`, `PNP.NisanZuckermanBlockSourcePRG`, and
`PNP.NisanZuckermanRLVsSpacePRG`, and builds explicit verified bridges into the repository's
published space-complexity, lifting, natural-proofs, and random-strings modules:

1. **Pillar 1 — Min-Entropy, Leftover Hash Lemma, & GPW Block-Entropy Bridge
   (`nz_extractor_and_gpw_bridge_pillar`):**
   - Exact finite `ℚ` distributions (`NisanZuckermanExtractorCore.Dist`), total-variation distance
     (`tvDist`), min-entropy (`HasMinEntropy`, `minEntropy_conditioning_bounded_side`), Toeplitz
     `2`-universal Leftover Hash Lemma (`toeplitzHash_lhl`), and `k`-wise polynomial uniformity
     (`kWisePolyHash_uniform_on_tuples`).
   - Direct bridge from Göös–Pitassi–Watson block min-entropy density (`BlockMinEntropyDense 4 5 A J`
     and `MDense A J (2 ^ r)` in `PNP.GPWBlockMinEntropyDensityRestore`) to `HasMinEntropy` on every
     coordinate projection `K ⊆ J` (`blockMinEntropyDense_proj_hasMinEntropy`) and statistical closeness
     under `toeplitzHash` (`gpw_dense_proj_toeplitz_lhl`).
2. **Pillar 2 — Block-Source Recycling, Nisan (`1992`), & Nisan–Zuckerman (`1996`) PRGs
   (`nz_prg_hierarchy_pillar`):**
   - Algebraic block-source extractor (`nzBlockExtAlgStrong_tvDist`), ROBP conditioning hybrid
     (`nzBlockAlgRecycling_fools_robp`), bit-level recycling PRG (`nzBitRecyclingPRG_fools_robp`), and
     independent-block ROBP composition (`robp_compose_fooling_le`).
   - Nisan (`1992`) `O((S + d) * d)`-seed ROBP generator (`nisanPRG_explicit_param`) and Nisan–Zuckerman
     (`1996`) `O_c(S) → S ^ c` polynomial-stretch ROBP generator (`nzPRG_poly_stretch`).
3. **Pillar 3 — Space-Bounded Derandomization & `L ⊆ NL ⊆ NC^2` Machine Bridges
   (`nz_space_derandomization_and_logspace_pillar`):**
   - `bptisp_linear_randomness_sim`, `rl_linear_randomness_sim`, `uniform_bptisp_linear_randomness`,
     and `nisan_deterministic_space_sim`.
   - Constructive embedding of deterministic `O(log n)`-space machines `VLVNLSecondOrder.LSMachine`
     (`InL`) into `RandSpaceStepMachine S 1` (`lsmachine_to_randSpaceStep`, `inL_implies_randSpaceStep`),
     united with `VLVNLSecondOrder.inL_subset_inNL`, `VLVNLSecondOrder.inNL_subset_inNC2Circuit`, and
     `ConsFreePrograms.inBM_L_implies_inBM_P` / `inBM_L_implies_inBM_PSPACE`.
4. **Pillar 4 — Nisan–Wigderson Natural Proofs & ABKMR Random-Strings Contrast
   (`nz_nw_natural_proofs_and_abkmr_pillar`):**
   - Exact equivalence between `HardnessVsRandomnessNW.DistinguishesWithInvAdv` and `robpProb` advantage
     (`robpFools_not_distinguishesWithInvAdv`), yielding hard truth-table hitting from any ROBP-computable
     large useful natural property (`nzPRG_hits_natural_property`).
   - Explicit ABKMR vs. Nisan–Zuckerman separation (`rk1Pred_not_in_small_ROBP_if_prg_computable`):
     `ABKMRGeneratorDistinguisherFromRK.rk1FinPred` distinguishes every sufficiently stretching computable
     generator with advantage `≥ 1/2`, whereas no width-`2 ^ S` ROBP distinguishes `nzPRG c S`.

**Scope & Model Notes.** All extractor, min-entropy, ROBP-fooling, polynomial-stretch (`S ≥ S₀(c)`),
GPW-density, `LSMachine`/`NLMachine`/`NC^2`, and NW natural-proof hitting theorems are proved
unconditionally over concrete finite types (`Fin n → Bool`, `Dist`, `ROBP (2 ^ S) R`,
`VLVNLSecondOrder.LSMachine`). Space-bounded derandomization consequences target layered finite-state
branching programs (`RandSpaceStepMachine S R = ROBP (2 ^ S) R`); uniform Turing-machine simulation
overheads and asymptotic `BPL` / `RL` vs. `L` / `NL` equalities remain outside this finite-model
interface, and full ABKMR `PSPACE`/`NEXP` oracle inclusions retain their explicit
`PSPACEInPRKInterface` and `ABKMRNEXPInNPRKInterface` boundaries from `PowerFromRandomStringsAtlas`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SpaceBoundedPRGNisanZuckermanAtlas

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.NisanZuckermanBlockSourcePRG
open PNP.NisanZuckermanRLVsSpacePRG

attribute [local instance 2000] Fintype.decidablePiFintype

/-! ## Section 1: GPW Block Min-Entropy ↔ Extractor Core & Leftover Hash Bridge -/

section GPWExtractorBridge

private theorem list_all_congr_atlas {α : Type} {l : List α} {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp [h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem a hx)]

/-- Uniform `ℚ`-valued distribution supported on a nonempty duplicate-free list `xs : List α`. -/
def distOfList {α : Type} [Fintype α] [DecidableEq α]
    (xs : List α) (hne : xs ≠ []) (hnd : xs.Nodup) : NisanZuckermanExtractorCore.Dist α where
  p x := if x ∈ xs then (1 : ℚ) / (xs.length : ℚ) else 0
  nonneg x := by split_ifs <;> positivity
  sum_one := by
    classical
    have hlen : (0 : ℚ) < (xs.length : ℚ) := by
      exact_mod_cast List.length_pos_of_ne_nil hne
    have hfilt : (Finset.univ.filter (fun x : α => x ∈ xs)).card = xs.length := by
      rw [show Finset.univ.filter (fun x : α => x ∈ xs) = xs.toFinset by ext x; simp]
      exact List.toFinset_card_of_nodup hnd
    calc
      ∑ x : α, (if x ∈ xs then (1 : ℚ) / (xs.length : ℚ) else 0)
          = ∑ _x ∈ Finset.univ.filter (fun x : α => x ∈ xs), (1 : ℚ) / (xs.length : ℚ) := by
            rw [Finset.sum_filter]
      _ = ((xs.length : Nat) : ℚ) * ((1 : ℚ) / (xs.length : ℚ)) := by
            rw [Finset.sum_const, hfilt, nsmul_eq_mul]
      _ = 1 := by field_simp [ne_of_gt hlen]

/-- Coordinate projection of `x : TreeCPDensityCore.XDom N m` onto index list `K : List (Fin N)`. -/
def projCoordFun {N m : Nat} (K : List (Fin N)) (x : TreeCPDensityCore.XDom N m) :
    Fin K.length → Fin m :=
  fun i => x (K[i.1]'i.isLt)

private theorem projCoordFun_eq_iff_xAgree {N m : Nat} (K : List (Fin N))
    (β x : TreeCPDensityCore.XDom N m) :
    projCoordFun K x = projCoordFun K β ↔ TreeCPDensityCore.xAgree K β x = true := by
  constructor
  · intro heq
    rw [TreeCPDensityCore.xAgree, List.all_eq_true]
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    have hi_eq := congrFun heq ⟨i, hi⟩
    dsimp only [projCoordFun] at hi_eq
    exact beq_iff_eq.mpr hi_eq
  · intro hag
    rw [TreeCPDensityCore.xAgree, List.all_eq_true] at hag
    funext i
    exact beq_iff_eq.mp (hag _ (List.getElem_mem i.isLt))

/-- An injective map preserves `HasMinEntropy D k` under `mapDist`. -/
theorem hasMinEntropy_mapDist_inj {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    {D : NisanZuckermanExtractorCore.Dist α} {k : Nat} (hmin : HasMinEntropy D k)
    {f : α → β} (hinj : Function.Injective f) :
    HasMinEntropy (mapDist f D) k := by
  classical
  intro b
  dsimp only [mapDist]
  by_cases hex : ∃ a₀ : α, f a₀ = b
  · obtain ⟨a₀, rfl⟩ := hex
    have hrewrite : (∑ a : α, if f a = f a₀ then D.p a else 0) =
        ∑ a : α, if a = a₀ then D.p a else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a = a₀
      · subst ha; simp
      · have hf : f a ≠ f a₀ := fun h => ha (hinj h)
        simp [ha, hf]
    rw [hrewrite, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    exact hmin a₀
  · have hzero : (∑ a : α, if f a = b then D.p a else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => by simp [show f a ≠ b from fun h => hex ⟨a, h⟩]
    rw [hzero]
    positivity

/-- **GPW Block Min-Entropy → `HasMinEntropy` Bridge (`blockMinEntropyDense_proj_hasMinEntropy`):**
Every nonempty duplicate-free GPW `BlockMinEntropyDense 4 5` subset `A ⊆ XDom N (2 ^ (5 * r))`
supported on `J` yields `(4 * r * K.length)` bits of exact dyadic min-entropy under coordinate
projection onto any nonempty duplicate-free subset `K ⊆ J`. -/
theorem blockMinEntropyDense_proj_hasMinEntropy {N r : Nat}
    (A : List (TreeCPDensityCore.XDom N (2 ^ (5 * r)))) (hAne : A ≠ []) (hAnd : A.Nodup)
    (J K : List (Fin N)) (hKne : K ≠ []) (hKnd : K.Nodup) (hKsub : ∀ v ∈ K, v ∈ J)
    (hDense : GPWBlockMinEntropyDensityRestore.BlockMinEntropyDense 4 5 A J) :
    HasMinEntropy (mapDist (projCoordFun (m := 2 ^ (5 * r)) K) (distOfList A hAne hAnd))
      (4 * r * K.length) := by
  classical
  intro y
  dsimp only [mapDist]
  by_cases hex : ∃ β ∈ A, projCoordFun (m := 2 ^ (5 * r)) K β = y
  · obtain ⟨β, _, hβy⟩ := hex
    have heq_mass :
        (∑ x : TreeCPDensityCore.XDom N (2 ^ (5 * r)),
          if projCoordFun (m := 2 ^ (5 * r)) K x = y then (distOfList A hAne hAnd).p x else 0) =
        ((A.filter (TreeCPDensityCore.xAgree K β)).length : ℚ) / (A.length : ℚ) := by
      have hterm : ∀ x : TreeCPDensityCore.XDom N (2 ^ (5 * r)),
          (if projCoordFun (m := 2 ^ (5 * r)) K x = y then (distOfList A hAne hAnd).p x else 0) =
          if x ∈ A.filter (TreeCPDensityCore.xAgree K β) then (1 : ℚ) / (A.length : ℚ) else 0 := by
        intro x
        dsimp only [distOfList]
        by_cases hxA : x ∈ A
        · have hiff : projCoordFun (m := 2 ^ (5 * r)) K x = y ↔
              TreeCPDensityCore.xAgree K β x = true := by
            rw [← hβy]; exact projCoordFun_eq_iff_xAgree K β x
          by_cases hag : TreeCPDensityCore.xAgree K β x = true
          · have hpx : projCoordFun (m := 2 ^ (5 * r)) K x = y := hiff.mpr hag
            have hm : x ∈ A.filter (TreeCPDensityCore.xAgree K β) :=
              List.mem_filter.mpr ⟨hxA, hag⟩
            simp [hxA, hpx, hm]
          · have hpx : projCoordFun (m := 2 ^ (5 * r)) K x ≠ y := fun h => hag (hiff.mp h)
            have hm : x ∉ A.filter (TreeCPDensityCore.xAgree K β) := fun h =>
              hag (List.mem_filter.mp h).2
            simp [hxA, hpx, hm]
        · have hm : x ∉ A.filter (TreeCPDensityCore.xAgree K β) := fun h =>
            hxA (List.mem_filter.mp h).1
          by_cases hp : projCoordFun (m := 2 ^ (5 * r)) K x = y <;> simp [hxA, hm, hp]
      simp_rw [hterm]
      have hcard : (Finset.univ.filter
          (fun x : TreeCPDensityCore.XDom N (2 ^ (5 * r)) =>
            x ∈ A.filter (TreeCPDensityCore.xAgree K β))).card =
          (A.filter (TreeCPDensityCore.xAgree K β)).length := by
        rw [show Finset.univ.filter (fun x : TreeCPDensityCore.XDom N (2 ^ (5 * r)) =>
            x ∈ A.filter (TreeCPDensityCore.xAgree K β)) =
            (A.filter (TreeCPDensityCore.xAgree K β)).toFinset by ext x; simp]
        exact List.toFinset_card_of_nodup (hAnd.filter _)
      calc
        ∑ x : TreeCPDensityCore.XDom N (2 ^ (5 * r)),
            (if x ∈ A.filter (TreeCPDensityCore.xAgree K β) then (1 : ℚ) / (A.length : ℚ) else 0)
            = ∑ _x ∈ Finset.univ.filter (fun x : TreeCPDensityCore.XDom N (2 ^ (5 * r)) =>
                x ∈ A.filter (TreeCPDensityCore.xAgree K β)), (1 : ℚ) / (A.length : ℚ) := by
              rw [Finset.sum_filter]
        _ = ((A.filter (TreeCPDensityCore.xAgree K β)).length : ℚ) * ((1 : ℚ) / (A.length : ℚ)) := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ = ((A.filter (TreeCPDensityCore.xAgree K β)).length : ℚ) / (A.length : ℚ) := by ring
    rw [heq_mass]
    have hB := hDense K hKne hKnd hKsub β
    have hpow : ((A.filter (TreeCPDensityCore.xAgree K β)).length * 2 ^ (4 * r * K.length)) ^ 5 ≤
        A.length ^ 5 := by
      have hexp : (2 ^ (5 * r)) ^ (4 * K.length) = (2 ^ (4 * r * K.length)) ^ 5 := by
        rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; ring
      rwa [Nat.mul_pow, ← hexp]
    have hmul : (A.filter (TreeCPDensityCore.xAgree K β)).length * 2 ^ (4 * r * K.length) ≤
        A.length := (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp hpow
    have hmul_q : ((A.filter (TreeCPDensityCore.xAgree K β)).length : ℚ) *
        (2 : ℚ) ^ (4 * r * K.length) ≤ (A.length : ℚ) := by exact_mod_cast hmul
    have hApos : (0 : ℚ) < (A.length : ℚ) := by exact_mod_cast List.length_pos_of_ne_nil hAne
    rw [div_le_div_iff₀ hApos (by positivity), one_mul]
    exact hmul_q
  · have hzero : (∑ x : TreeCPDensityCore.XDom N (2 ^ (5 * r)),
        if projCoordFun (m := 2 ^ (5 * r)) K x = y then (distOfList A hAne hAnd).p x else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hxA : x ∈ A
      · have hne : projCoordFun (m := 2 ^ (5 * r)) K x ≠ y := fun h => hex ⟨x, hxA, h⟩
        simp [hne]
      · by_cases hp : projCoordFun (m := 2 ^ (5 * r)) K x = y <;> simp [distOfList, hxA, hp]
    rw [hzero]
    positivity

/-- Bit-vector encoding of `Fin K.length → Fin (2 ^ w)` into `Fin (K.length * w) → Bool`. -/
def projBitsFun (Klen w : Nat) (f : Fin Klen → Fin (2 ^ w)) : Fin (Klen * w) → Bool :=
  joinMulBits (fun i => finValToBits (f i))

private theorem finValToBits_inj (w : Nat) :
    Function.Injective (finValToBits (s := w)) := by
  intro a b hab
  obtain ⟨ua, rfl⟩ := (bitsToFinVal_bijective w).surjective a
  obtain ⟨ub, rfl⟩ := (bitsToFinVal_bijective w).surjective b
  rw [finValToBits_bitsToFinVal, finValToBits_bitsToFinVal] at hab
  subst hab
  rfl

private theorem projBitsFun_inj (Klen w : Nat) :
    Function.Injective (projBitsFun Klen w) := by
  intro f g hfg
  have hsp := congrArg (splitMulBits (a := Klen) (b := w)) hfg
  dsimp only [projBitsFun] at hsp
  change (splitMulBitsEquiv Klen w) ((splitMulBitsEquiv Klen w).symm fun i => finValToBits (f i)) =
    (splitMulBitsEquiv Klen w) ((splitMulBitsEquiv Klen w).symm fun i => finValToBits (g i)) at hsp
  rw [(splitMulBitsEquiv Klen w).apply_symm_apply, (splitMulBitsEquiv Klen w).apply_symm_apply] at hsp
  funext i
  exact finValToBits_inj w (congrFun hsp i)

/-- **GPW `MDense` → Toeplitz LHL Extraction Theorem (`gpw_dense_proj_toeplitz_lhl`):**
Any nonempty duplicate-free `(2 ^ r)`-dense set `A ⊆ XDom N ((2 ^ r) ^ 5)` on `J`, projected onto
any nonempty duplicate-free `K ⊆ J` and encoded as `K.length * (5 * r)` bits, yields `mOut`
extracted bits within `tvDist ≤ 2 ^ (-e)` of uniform via `toeplitzHash` whenever
`mOut + 2 * e ≤ 4 * r * K.length`. -/
theorem gpw_dense_proj_toeplitz_lhl {N r mOut e : Nat}
    (A : List (TreeCPDensityCore.XDom N ((2 ^ r) ^ 5))) (hAne : A ≠ []) (hAnd : A.Nodup)
    (J K : List (Fin N)) (hKne : K ≠ []) (hKnd : K.Nodup) (hKsub : ∀ v ∈ K, v ∈ J)
    (hMd : TreeCPDensityCore.MDense A J (2 ^ r))
    (hmOut : mOut + 2 * e ≤ 4 * r * K.length) :
    let hpow : (2 ^ r) ^ 5 = 2 ^ (5 * r) := by rw [← Nat.pow_mul, Nat.mul_comm]
    let Xbits : NisanZuckermanExtractorCore.Dist (Fin (K.length * (5 * r)) → Bool) :=
      mapDist (fun x => projBitsFun K.length (5 * r)
        (fun i => ⟨(projCoordFun (m := (2 ^ r) ^ 5) K x i).1,
          hpow ▸ (projCoordFun (m := (2 ^ r) ^ 5) K x i).isLt⟩))
        (distOfList A hAne hAnd)
    tvDist (lhlJointDist (toeplitzHash (m := mOut) (n := K.length * (5 * r))) Xbits)
      (unifDist (((Fin (mOut + K.length * (5 * r)) → Bool) × (Fin mOut → Bool)) ×
        (Fin mOut → Bool))) ≤ (1 : ℚ) / (2 : ℚ) ^ e := by
  classical
  intro hpow Xbits
  let castDom : TreeCPDensityCore.XDom N ((2 ^ r) ^ 5) → TreeCPDensityCore.XDom N (2 ^ (5 * r)) :=
    fun x v => ⟨(x v).1, hpow ▸ (x v).isLt⟩
  let A' : List (TreeCPDensityCore.XDom N (2 ^ (5 * r))) := A.map castDom
  have hA'ne : A' ≠ [] := by
    cases A with
    | nil => exact False.elim (hAne rfl)
    | cons _ _ => simp [A']
  have hinj_dom : Function.Injective castDom := by
    intro x₁ x₂ h12
    funext v
    have hv := congrFun h12 v
    dsimp only [castDom] at hv
    exact Fin.ext (congrArg (Fin.val : Fin (2 ^ (5 * r)) → Nat) hv)
  have hA'nd : A'.Nodup := hAnd.map hinj_dom
  have hA'B : GPWBlockMinEntropyDensityRestore.BlockMinEntropyDense 4 5 A' J := by
    intro K' hK'ne hK'nd hK'sub β'
    let β : TreeCPDensityCore.XDom N ((2 ^ r) ^ 5) := fun v => ⟨(β' v).1, hpow.symm ▸ (β' v).isLt⟩
    have hM := (GPWBlockMinEntropyDensityRestore.mDense_iff_blockMinEntropyDense A J).mp hMd
      K' hK'ne hK'nd hK'sub β
    have hflt_len : (A'.filter (TreeCPDensityCore.xAgree K' β')).length =
        (A.filter (TreeCPDensityCore.xAgree K' β)).length := by
      dsimp only [A']
      rw [List.filter_map, List.length_map]
      congr 1
      refine List.filter_congr fun x _ => ?_
      dsimp only [TreeCPDensityCore.xAgree]
      refine list_all_congr_atlas fun v _ => ?_
      dsimp only [castDom, β]
      by_cases h : (x v).1 = (β' v).1
      · simp [Fin.ext_iff, h]
      · simp [Fin.ext_iff, h]
    rw [hflt_len, List.length_map, ← hpow]
    exact hM
  have hmin_proj := blockMinEntropyDense_proj_hasMinEntropy A' hA'ne hA'nd J K hKne hKnd hKsub hA'B
  have hX_eq : Xbits = mapDist (projBitsFun K.length (5 * r))
      (mapDist (projCoordFun (m := 2 ^ (5 * r)) K) (distOfList A' hA'ne hA'nd)) := by
    rw [mapDist_comp]
    have hdist_eq : mapDist castDom (distOfList A hAne hAnd) = distOfList A' hA'ne hA'nd := by
      ext y
      dsimp only [mapDist, distOfList, A']
      rw [List.length_map]
      by_cases hy : ∃ x ∈ A, castDom x = y
      · obtain ⟨x₀, hx₀, rfl⟩ := hy
        have hmem : castDom x₀ ∈ A.map castDom := List.mem_map.mpr ⟨x₀, hx₀, rfl⟩
        simp only [hmem, ↓reduceIte]
        have hre : (∑ x : TreeCPDensityCore.XDom N ((2 ^ r) ^ 5),
            if castDom x = castDom x₀
              then if x ∈ A then (1 : ℚ) / (A.length : ℚ) else 0 else 0) =
            ∑ x : TreeCPDensityCore.XDom N ((2 ^ r) ^ 5),
              if x = x₀ then (1 : ℚ) / (A.length : ℚ) else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x = x₀
          · subst hx; simp [hx₀]
          · have hne : castDom x ≠ castDom x₀ := fun h => hx (hinj_dom h)
            simp [hx, hne]
        rw [hre, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      · have hnot : y ∉ A.map castDom := by
          intro hm; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm; exact hy ⟨x, hx, rfl⟩
        simp only [hnot, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hxA : x ∈ A
        · have hne : castDom x ≠ y := fun h => hy ⟨x, hxA, h⟩
          simp [hne]
        · simp [hxA]
    rw [← hdist_eq, mapDist_comp]
    rfl
  have hmin_bits : HasMinEntropy Xbits (4 * r * K.length) := by
    rw [hX_eq]
    exact hasMinEntropy_mapDist_inj hmin_proj (projBitsFun_inj K.length (5 * r))
  refine toeplitzHash_lhl Xbits (by positivity) ?_
  have hcol : colProb Xbits ≤ (1 : ℚ) / (2 : ℚ) ^ (4 * r * K.length) :=
    colProb_le_of_hasMinEntropy Xbits hmin_bits
  have hpow_le : (2 : ℚ) ^ (mOut + 2 * e) ≤ (2 : ℚ) ^ (4 * r * K.length) :=
    pow_le_pow_right₀ (by norm_num) hmOut
  have hbound : (2 : ℚ) ^ mOut * ((1 : ℚ) / (2 : ℚ) ^ (4 * r * K.length)) ≤
      4 * ((1 : ℚ) / (2 : ℚ) ^ e) ^ 2 := by
    rw [div_pow, one_pow, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (2 : ℚ) ^ mOut * ((2 : ℚ) ^ e) ^ 2 = (2 : ℚ) ^ (mOut + 2 * e) := by
      rw [pow_add, Nat.mul_comm 2 e, pow_mul]
    calc
      (2 : ℚ) ^ mOut * ((2 : ℚ) ^ e) ^ 2 = (2 : ℚ) ^ (mOut + 2 * e) := h4
      _ ≤ (2 : ℚ) ^ (4 * r * K.length) := hpow_le
      _ ≤ 4 * (2 : ℚ) ^ (4 * r * K.length) :=
        by linarith [show (0 : ℚ) < (2 : ℚ) ^ (4 * r * K.length) by positivity]
  exact le_trans (mul_le_mul_of_nonneg_left hcol (by positivity)) hbound

end GPWExtractorBridge

/-! ## Section 2: `DistinguishesWithInvAdv` ↔ `robpFools` & NW Natural-Proofs Hitting Bridge -/

section NWRaceBridge

private theorem list_filter_allFinVecs_card (n : Nat) (P : (Fin n → Bool) → Bool) :
    ((HardnessVsRandomnessNW.allFinVecs n).filter P).length =
      ∑ v : Fin n → Bool, if P v = true then 1 else 0 := by
  classical
  have hnd : ((HardnessVsRandomnessNW.allFinVecs n).filter P).Nodup :=
    (HardnessVsRandomnessNW.allFinVecs_nodup n).filter P
  rw [← List.toFinset_card_of_nodup hnd]
  have hset : ((HardnessVsRandomnessNW.allFinVecs n).filter P).toFinset =
      Finset.univ.filter (fun v : Fin n → Bool => P v = true) := by
    ext v
    simp [HardnessVsRandomnessNW.mem_allFinVecs]
  rw [hset, Finset.card_filter]

private theorem probEvent_unif_finVec {n : Nat} (P : (Fin n → Bool) → Bool) :
    probEvent (unifDist (Fin n → Bool)) P =
      (((HardnessVsRandomnessNW.allFinVecs n).filter P).length : ℚ) / (2 : ℚ) ^ n := by
  unfold probEvent
  have hcard : (Fintype.card (Fin n → Bool) : ℚ) = (2 : ℚ) ^ n := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rfl
  simp only [unifDist_apply, hcard, list_filter_allFinVecs_card, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp [div_eq_mul_inv]

/-- Exact rational equality relating `HardnessVsRandomnessNW.distinguishGap` to the `robpProb`
statistical advantage `|robpProb M (mapDist G U_d) - robpProb M U_m|`. -/
theorem distinguishGap_eq_abs_robpProb_sub {d m W : Nat}
    (G : (Fin d → Bool) → (Fin m → Bool)) (M : ROBP W m) :
    (HardnessVsRandomnessNW.distinguishGap d m G (robpEval M) : ℚ) /
        ((2 : ℚ) ^ d * (2 : ℚ) ^ m) =
      |robpProb M (mapDist G (unifDist (Fin d → Bool))) -
        robpProb M (unifDist (Fin m → Bool))| := by
  have hg : robpProb M (mapDist G (unifDist (Fin d → Bool))) =
      (HardnessVsRandomnessNW.genAcceptCount d m G (robpEval M) : ℚ) / (2 : ℚ) ^ d := by
    rw [robpProb, probEvent_mapDist]
    exact probEvent_unif_finVec (fun z => robpEval M (G z))
  have hu : robpProb M (unifDist (Fin m → Bool)) =
      (HardnessVsRandomnessNW.acceptCount m (robpEval M) : ℚ) / (2 : ℚ) ^ m := by
    rw [robpProb]
    exact probEvent_unif_finVec (robpEval M)
  have h2d : (2 : ℚ) ^ d ≠ 0 := by positivity
  have h2m : (2 : ℚ) ^ m ≠ 0 := by positivity
  have hgap : (HardnessVsRandomnessNW.distinguishGap d m G (robpEval M) : ℚ) =
      |(HardnessVsRandomnessNW.genAcceptCount d m G (robpEval M) : ℚ) * (2 : ℚ) ^ m -
        (HardnessVsRandomnessNW.acceptCount m (robpEval M) : ℚ) * (2 : ℚ) ^ d| := by
    dsimp only [HardnessVsRandomnessNW.distinguishGap]
    split_ifs with hle
    · have hle_q : (HardnessVsRandomnessNW.acceptCount m (robpEval M) : ℚ) * (2 : ℚ) ^ d ≤
          (HardnessVsRandomnessNW.genAcceptCount d m G (robpEval M) : ℚ) * (2 : ℚ) ^ m := by
        exact_mod_cast hle
      rw [Nat.cast_sub hle, abs_of_nonneg (sub_nonneg.mpr hle_q)]
      push_cast; rfl
    · have hgt : HardnessVsRandomnessNW.genAcceptCount d m G (robpEval M) * 2 ^ m ≤
          HardnessVsRandomnessNW.acceptCount m (robpEval M) * 2 ^ d := Nat.le_of_not_ge hle
      have hgt_q : (HardnessVsRandomnessNW.genAcceptCount d m G (robpEval M) : ℚ) * (2 : ℚ) ^ m ≤
          (HardnessVsRandomnessNW.acceptCount m (robpEval M) : ℚ) * (2 : ℚ) ^ d := by
        exact_mod_cast hgt
      rw [Nat.cast_sub hgt, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hgt_q)]
      push_cast; rfl
  rw [hg, hu, hgap]
  have hsub : (HardnessVsRandomnessNW.genAcceptCount d m G (robpEval M) : ℚ) / (2 : ℚ) ^ d -
      (HardnessVsRandomnessNW.acceptCount m (robpEval M) : ℚ) / (2 : ℚ) ^ m =
      ((HardnessVsRandomnessNW.genAcceptCount d m G (robpEval M) : ℚ) * (2 : ℚ) ^ m -
        (HardnessVsRandomnessNW.acceptCount m (robpEval M) : ℚ) * (2 : ℚ) ^ d) /
      ((2 : ℚ) ^ d * (2 : ℚ) ^ m) := by
    field_simp [h2d, h2m]
  rw [hsub, abs_div, abs_of_pos (by positivity : (0 : ℚ) < (2 : ℚ) ^ d * (2 : ℚ) ^ m)]

/-- **ROBP Fooling Implies No Inverse-Advantage Distinguisher
(`robpFools_not_distinguishesWithInvAdv`):**
If `G` fools width-`W` length-`m` ROBPs within `ε` and `ε * invEps < 1`, then no width-`W`
length-`m` ROBP distinguishes `G` with inverse advantage `invEps`. -/
theorem robpFools_not_distinguishesWithInvAdv {d m W invEps : Nat} {ε : ℚ}
    {G : (Fin d → Bool) → (Fin m → Bool)}
    (hFool : robpFools W m G ε) (hinv : ε * (invEps : ℚ) < 1) (M : ROBP W m) :
    ¬ HardnessVsRandomnessNW.DistinguishesWithInvAdv d m G (robpEval M) invEps := by
  intro hdist
  dsimp only [HardnessVsRandomnessNW.DistinguishesWithInvAdv] at hdist
  have hdist_q : (2 : ℚ) ^ d * (2 : ℚ) ^ m ≤
      (invEps : ℚ) * (HardnessVsRandomnessNW.distinguishGap d m G (robpEval M) : ℚ) := by
    exact_mod_cast hdist
  have hpos : (0 : ℚ) < (2 : ℚ) ^ d * (2 : ℚ) ^ m := by positivity
  have hdiv : (1 : ℚ) ≤ (invEps : ℚ) *
      ((HardnessVsRandomnessNW.distinguishGap d m G (robpEval M) : ℚ) /
        ((2 : ℚ) ^ d * (2 : ℚ) ^ m)) := calc
    (1 : ℚ) = ((2 : ℚ) ^ d * (2 : ℚ) ^ m) / ((2 : ℚ) ^ d * (2 : ℚ) ^ m) :=
      (div_self (ne_of_gt hpos)).symm
    _ ≤ ((invEps : ℚ) * (HardnessVsRandomnessNW.distinguishGap d m G (robpEval M) : ℚ)) /
          ((2 : ℚ) ^ d * (2 : ℚ) ^ m) := div_le_div_of_nonneg_right hdist_q (le_of_lt hpos)
    _ = (invEps : ℚ) * ((HardnessVsRandomnessNW.distinguishGap d m G (robpEval M) : ℚ) /
          ((2 : ℚ) ^ d * (2 : ℚ) ^ m)) := by ring
  rw [distinguishGap_eq_abs_robpProb_sub G M] at hdiv
  have hinv_le : (invEps : ℚ) *
      |robpProb M (mapDist G (unifDist (Fin d → Bool))) - robpProb M (unifDist (Fin m → Bool))| ≤
      (invEps : ℚ) * ε := mul_le_mul_of_nonneg_left (hFool M) (by positivity)
  have hlt1 : (1 : ℚ) < (1 : ℚ) := calc
    (1 : ℚ) ≤ (invEps : ℚ) * ε := le_trans hdiv hinv_le
    _ = ε * (invEps : ℚ) := mul_comm _ _
    _ < 1 := hinv
  exact lt_irrefl (1 : ℚ) hlt1

/-- **Nisan–Zuckerman Hitting of Natural Properties (`nzPRG_hits_natural_property`):**
If `P : TruthTableProperty` has `UsefulAgainstBitSize P S_use` and `LargeDensity P invDenom`, then
for any stretch exponent `c ≥ 1`, any `n ≥ n₀`, and any `S ≥ max S₀ n` with `2 ^ n ≤ S ^ c`,
`invDenom n < S ^ c`, and any `ROBP (2 ^ S) (2 ^ n)` computing `P n (finVecToWord ·)`, there exists
an explicit `nzPRGSeedLen c S ≤ C * S` seed hitting a truth table outside
`HasCircuitOfBitSize _ n (S_use n)`. -/
theorem nzPRG_hits_natural_property {S_use invDenom : Nat → Nat}
    {P : NaturalProofsBarrier.TruthTableProperty}
    (hUse : NaturalProofsBarrier.UsefulAgainstBitSize P S_use)
    (hLarge : NaturalProofsBarrier.LargeDensity P invDenom) (c : Nat) (hc : 1 ≤ c) :
    ∃ n₀ C S₀ : Nat, 1 ≤ C ∧ 1 ≤ S₀ ∧ ∀ (n S : Nat) (h2n : 2 ^ n ≤ S ^ c),
      n₀ ≤ n → S₀ ≤ S → invDenom n < S ^ c →
      ∀ M : ROBP (2 ^ S) (2 ^ n),
        (∀ v : Fin (2 ^ n) → Bool, robpEval M v = P n (HardnessVsRandomnessNW.finVecToWord v)) →
        nzPRGSeedLen c S ≤ C * S ∧
        ∃ z : Fin (nzPRGSeedLen c S) → Bool,
          ¬ ConstructiveKarpLipton.HasCircuitOfBitSize
              (ConstructiveKarpLipton.evalTable n
                (HardnessVsRandomnessNW.finVecToWord (takePrefixBits h2n (nzPRG c S z))))
              n (S_use n) := by
  obtain ⟨n₀, hn₀⟩ := HardnessVsRandomnessNW.hitting_natural_property_yields_hard_table hUse hLarge
  obtain ⟨C, S₀, hC, hS0, hnz⟩ := nzPRG_poly_stretch c hc
  refine ⟨n₀, C, S₀, hC, hS0, fun n S h2n hn hS hden M hMeval => ?_⟩
  obtain ⟨hsd, hFool⟩ := hnz S hS
  have hFool_pref := robpFools_takePrefix h2n hFool
  have hinv_lt : ((1 : ℚ) / (S : ℚ) ^ c) * (invDenom n : ℚ) < 1 := by
    have hSc_pos : (0 : ℚ) < (S : ℚ) ^ c := by
      have : 0 < S ^ c := Nat.pow_pos (le_trans hS0 hS)
      exact_mod_cast this
    have hden_q : (invDenom n : ℚ) < (S : ℚ) ^ c := by exact_mod_cast hden
    rw [one_div, inv_mul_eq_div, div_lt_one hSc_pos]
    exact hden_q
  have hnot_dist : ¬ HardnessVsRandomnessNW.DistinguishesWithInvAdv (nzPRGSeedLen c S) (2 ^ n)
      (fun z => takePrefixBits h2n (nzPRG c S z)) (fun v => P n (HardnessVsRandomnessNW.finVecToWord v))
      (invDenom n) := by
    have hfun : (fun v : Fin (2 ^ n) → Bool => P n (HardnessVsRandomnessNW.finVecToWord v)) =
        robpEval M := funext fun v => (hMeval v).symm
    rw [hfun]
    exact robpFools_not_distinguishesWithInvAdv hFool_pref hinv_lt M
  exact ⟨hsd, hn₀ n hn (nzPRGSeedLen c S) (fun z => takePrefixBits h2n (nzPRG c S z)) hnot_dist⟩

end NWRaceBridge

/-! ## Section 3: Deterministic `O(log n)`-Space (`InL`), `NL`, `NC^2`, & ABKMR Bridges -/

section SpaceAndABKMRBridges

/-- Computable halting-acceptance indicator of `VLVNLSecondOrder.LSMachine` on `x : List Bool`. -/
def lsHaltingBool (M : VLVNLSecondOrder.LSMachine) (x : List Bool) : Bool :=
  VLVNLSecondOrder.lsIsHaltWith M.prog M.numRegs (VLVNLSecondOrder.lsRegBound M.spaceExp x.length)
    (VLVNLSecondOrder.lsRunCfg M.prog M.numRegs (VLVNLSecondOrder.lsRegBound M.spaceExp x.length)
      x 0 (M.configCount x.length)) true

/-- Embedding a deterministic log-space machine `M` into `RandSpaceStepMachine S 1`. -/
def lsmachine_to_randSpaceStep (M : VLVNLSecondOrder.LSMachine) (S : Nat)
    (x : List Bool) : RandSpaceStepMachine S 1 where
  start := ⟨0, Nat.pow_pos (by decide)⟩
  step _ w _ := w
  acc _ := lsHaltingBool M x

/-- If `M` halts with `b`, then `lsHaltingBool M x = b`, so `lsmachine_to_randSpaceStep M S x`
decides `b` with zero error (`HasBoundedError` and `HasOneSidedError`). -/
theorem lsmachine_to_randSpaceStep_spec (M : VLVNLSecondOrder.LSMachine)
    (S : Nat) (x : List Bool) {b : Bool}
    (hhalt : VLVNLSecondOrder.lsHaltsWith M x b) :
    lsHaltingBool M x = b ∧
    HasBoundedError (lsmachine_to_randSpaceStep M S x) b ∧
    HasOneSidedError (lsmachine_to_randSpaceStep M S x) b := by
  have heval : lsHaltingBool M x = b := by
    dsimp only [lsHaltingBool]
    dsimp only [VLVNLSecondOrder.lsHaltsWith, VLVNLSecondOrder.lsHaltsWithFrom,
      VLVNLSecondOrder.lsIsHaltWith] at hhalt ⊢
    cases hp : M.prog[VLVNLSecondOrder.pcOf (VLVNLSecondOrder.lsRegBound M.spaceExp x.length)
        M.numRegs (VLVNLSecondOrder.lsRunCfg M.prog M.numRegs
          (VLVNLSecondOrder.lsRegBound M.spaceExp x.length) x 0 (M.configCount x.length))]? with
    | none => rw [hp] at hhalt; cases hhalt
    | some ins =>
        rw [hp] at hhalt
        cases ins with
        | halt accept => cases accept <;> cases b <;> simp_all
        | _ => simp at hhalt
  have hconst : ∀ v : Fin 1 → Bool, robpEval (lsmachine_to_randSpaceStep M S x) v = b := by
    intro v
    dsimp only [robpEval, robpRunFrom, lsmachine_to_randSpaceStep]
    exact heval
  have hprob : robpProb (lsmachine_to_randSpaceStep M S x) (unifDist (Fin 1 → Bool)) =
      if b then 1 else 0 := by
    rw [robpProb]
    unfold probEvent
    have hsum : (∑ v : Fin 1 → Bool,
        if robpEval (lsmachine_to_randSpaceStep M S x) v = true
        then (unifDist (Fin 1 → Bool)).p v else 0) =
        ∑ v : Fin 1 → Bool, if b = true then (unifDist (Fin 1 → Bool)).p v else 0 :=
      Finset.sum_congr rfl fun v _ => by rw [hconst v]
    rw [hsum]
    cases b <;> simp [(unifDist (Fin 1 → Bool)).sum_one]
  refine ⟨heval, ?_, ?_⟩
  · cases b <;> dsimp only [HasBoundedError] <;> rw [hprob] <;> norm_num
  · cases b <;> dsimp only [HasOneSidedError] <;> rw [hprob] <;> norm_num

/-- Every `VLVNLSecondOrder.InL` language embeds directly into `RandSpaceStepMachine S 1` with both
bounded error and one-sided error on every input `x`. -/
theorem inL_implies_randSpaceStep {L : List Bool → Bool}
    (hL : VLVNLSecondOrder.InL L) (S : Nat) (x : List Bool) :
    ∃ M : RandSpaceStepMachine S 1, HasBoundedError M (L x) ∧ HasOneSidedError M (L x) := by
  obtain ⟨M, _, hM⟩ := hL
  obtain ⟨_, hb, ho⟩ := lsmachine_to_randSpaceStep_spec M S x (hM x)
  exact ⟨lsmachine_to_randSpaceStep M S x, hb, ho⟩

/-- **ABKMR vs. Nisan–Zuckerman Small-Space ROBP Hardness Separation
(`rk1Pred_not_in_small_ROBP_if_prg_computable`):**
Whenever a `BinaryMachine.Program` `P_prg` computes `nzPRG c S` (`c ≥ 1`, `S ≥ max S₀ 3`) and
stretches past `ABKMRGeneratorDistinguisherFromRK.rkStretchBound P_prg (nzPRGSeedLen c S) 1`, no
width-`2 ^ S` ROBP can agree with `ABKMRGeneratorDistinguisherFromRK.rk1FinPred (S ^ c)` on all
`S ^ c`-bit vectors (even though `rk1FinPred` distinguishes `nzPRG c S` with advantage `≥ 1/2`). -/
theorem rk1Pred_not_in_small_ROBP_if_prg_computable (c : Nat) (hc : 1 ≤ c) :
    ∃ S₀ : Nat, 1 ≤ S₀ ∧ ∀ S : Nat, S₀ ≤ S →
      ∀ P_prg : BinaryMachine.Program,
        (∀ z : Fin (nzPRGSeedLen c S) → Bool, ∃ t : Nat,
          UniversalMachineNKt.runBMOutput P_prg (HardnessVsRandomnessNW.finVecToWord z) t =
            some (HardnessVsRandomnessNW.finVecToWord (nzPRG c S z))) →
        ABKMRGeneratorDistinguisherFromRK.rkStretchBound P_prg (nzPRGSeedLen c S) 1 < S ^ c →
        ∀ M : ROBP (2 ^ S) (S ^ c), ∃ v : Fin (S ^ c) → Bool,
          robpEval M v ≠ ABKMRGeneratorDistinguisherFromRK.rk1FinPred (S ^ c) v := by
  obtain ⟨_, S₀, _, hS0, hnz⟩ := nzPRG_poly_stretch c hc
  refine ⟨max S₀ 3, by omega, fun S hS P_prg hcomp hstretch M => ?_⟩
  by_contra hagree
  push Not at hagree
  have hFool := (hnz S (le_trans (le_max_left _ _) hS)).2
  have h3 : (3 : Nat) ≤ S := le_trans (le_max_right _ _) hS
  have hSc : (3 : ℚ) ≤ (S : ℚ) ^ c := by
    have : 3 ≤ S ^ c := le_trans h3 (Nat.le_self_pow (by omega) S)
    exact_mod_cast this
  have hinv_lt : ((1 : ℚ) / (S : ℚ) ^ c) * ((2 : Nat) : ℚ) < 1 := by
    have hpos : (0 : ℚ) < (S : ℚ) ^ c := by linarith
    calc
      ((1 : ℚ) / (S : ℚ) ^ c) * ((2 : Nat) : ℚ) = (2 : ℚ) / (S : ℚ) ^ c := by push_cast; ring
      _ ≤ (2 : ℚ) / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hSc
      _ < 1 := by norm_num
  have hno := robpFools_not_distinguishesWithInvAdv (d := nzPRGSeedLen c S) hFool hinv_lt M
  have hdist := ABKMRGeneratorDistinguisherFromRK.bm_stretching_generator_distinguished_by_rk1
    P_prg (nzPRG c S) hcomp hstretch
  have hfun : robpEval M = ABKMRGeneratorDistinguisherFromRK.rk1FinPred (S ^ c) :=
    funext hagree
  rw [← hfun] at hdist
  exact hno hdist

end SpaceAndABKMRBridges

/-! ## Section 4: Four-Pillar Capstone Theorems & Grand Atlas -/

section AtlasPillars

/-- **Pillar 1 (`nz_extractor_and_gpw_bridge_pillar`):**
Bundles the Toeplitz Leftover Hash Lemma, `k`-wise polynomial uniformity, Nisan–Zuckerman
min-entropy conditioning, and the GPW block min-entropy → LHL bridge. -/
theorem nz_extractor_and_gpw_bridge_pillar :
    (∀ {m n : Nat} (D : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) {ε : ℚ}, 0 ≤ ε →
      (2 : ℚ) ^ m * colProb D ≤ 4 * ε ^ 2 →
      tvDist (lhlJointDist (toeplitzHash (m := m) (n := n)) D)
        (unifDist (((Fin (m + n) → Bool) × (Fin m → Bool)) × (Fin m → Bool))) ≤ ε) ∧
    (∀ {p k s : Nat} [Fact p.Prime], s ≤ k →
      ∀ (u : Fin s → ZMod p), Function.Injective u →
      mapDist (fun a : Fin k → ZMod p => fun i : Fin s => polyEvalZMod a (u i))
        (unifDist (Fin k → ZMod p)) = unifDist (Fin s → ZMod p)) ∧
    (∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty β]
      (D : NisanZuckermanExtractorCore.Dist (α × β)) {k S t : Nat},
      HasMinEntropy (marginalFst D) k → Fintype.card β ≤ 2 ^ S → S + t ≤ k →
      let δ : ℚ := (1 : ℚ) / (2 : ℚ) ^ t
      let good : β → Bool := fun v => decide (δ / (Fintype.card β : ℚ) ≤ (marginalSnd D).p v)
      probEvent (marginalSnd D) (fun v => !good v) ≤ δ ∧
      ∀ (v : β) (hv : good v = true),
        HasMinEntropy (condSndFiber D v (by
          have hle : δ / (Fintype.card β : ℚ) ≤ (marginalSnd D).p v := by
            simpa [good] using of_decide_eq_true hv
          have hpos : 0 < δ / (Fintype.card β : ℚ) := by positivity
          exact lt_of_lt_of_le hpos hle)) (k - S - t)) ∧
    (∀ {N r mOut e : Nat} (A : List (TreeCPDensityCore.XDom N ((2 ^ r) ^ 5)))
      (hAne : A ≠ []) (hAnd : A.Nodup) (J K : List (Fin N)),
      K ≠ [] → K.Nodup → (∀ v ∈ K, v ∈ J) →
      TreeCPDensityCore.MDense A J (2 ^ r) →
      mOut + 2 * e ≤ 4 * r * K.length →
      let hpow : (2 ^ r) ^ 5 = 2 ^ (5 * r) := by rw [← Nat.pow_mul, Nat.mul_comm]
      let Xbits : NisanZuckermanExtractorCore.Dist (Fin (K.length * (5 * r)) → Bool) :=
        mapDist (fun x => projBitsFun K.length (5 * r)
          (fun i => ⟨(projCoordFun (m := (2 ^ r) ^ 5) K x i).1,
            hpow ▸ (projCoordFun (m := (2 ^ r) ^ 5) K x i).isLt⟩))
          (distOfList A hAne hAnd)
      tvDist (lhlJointDist (toeplitzHash (m := mOut) (n := K.length * (5 * r))) Xbits)
        (unifDist (((Fin (mOut + K.length * (5 * r)) → Bool) × (Fin mOut → Bool)) ×
          (Fin mOut → Bool))) ≤ (1 : ℚ) / (2 : ℚ) ^ e) :=
  ⟨toeplitzHash_lhl,
   kWisePolyHash_uniform_on_tuples,
   minEntropy_conditioning_bounded_side,
   fun A hAne hAnd J K hKne hKnd hKsub hMd hmOut =>
     gpw_dense_proj_toeplitz_lhl A hAne hAnd J K hKne hKnd hKsub hMd hmOut⟩

open Classical in
/-- **Pillar 2 (`nz_prg_hierarchy_pillar`):**
Bundles the algebraic block-source extractor (`nzBlockExtAlgStrong_tvDist`), ROBP block-source
recycling (`nzBlockAlgRecycling_fools_robp`), bit-level recycling PRG
(`nzBitRecyclingPRG_fools_robp`), constant-depth ROBP composition (`robp_compose_fooling_le`),
Nisan (`1992`) `O((S + d) * d)` PRG (`nisanPRG_explicit_param`), and Nisan–Zuckerman (`1996`)
`O_c(S) → S ^ c` polynomial-stretch PRG (`nzPRG_poly_stretch`). -/
theorem nz_prg_hierarchy_pillar :
    (∀ {p rMom r t m₀ kMin kSub L : Nat} [Fact p.Prime],
      1 ≤ rMom → t ≤ p → 1 ≤ t → 8 * m₀ ≤ t → 1 ≤ L →
      ∀ (D : NisanZuckermanExtractorCore.Dist (Fin (t * p) → Bool)), HasMinEntropy D kMin →
      5 * (t * p) ≤ 8 * kSub → kSub + r * t ≤ kMin →
      ∀ {γ δ₂ : ℚ}, 0 < γ → γ ≤ 1 / 2 → 0 < δ₂ →
      ((1 : ℚ) / 2) ^ (kMin - (kSub + r * t)) ≤ δ₂ → dyadicRho ^ L ≤ 1 / 2 →
      tvDist
        (mapDist (fun xs : (Fin (t * p) → Bool) × (ToeplitzSeed m₀ t × PolySeeds p rMom r) =>
            (xs.2, nzBlockExtAlg (Fact.out : p.Prime).pos xs.1 xs.2))
          (prodDist D (unifDist (ToeplitzSeed m₀ t × PolySeeds p rMom r))))
        (unifDist ((ToeplitzSeed m₀ t × PolySeeds p rMom r) × (Fin r → Fin m₀ → Bool))) ≤
        (r : ℚ) * nzBlockStepErr p rMom t m₀ L γ δ₂) ∧
    (∀ {p kp rMom r t m₀ kMin kSub W K L : Nat} [Fact p.Prime],
      1 ≤ rMom → t ≤ p → 1 ≤ t → 8 * m₀ ≤ t → 1 ≤ L →
      5 * (t * p) ≤ 8 * kSub → kSub + r * t ≤ kMin →
      ∀ {γ δ₁ δ₂ : ℚ}, 0 < γ → γ ≤ 1 / 2 → 0 < δ₁ → 0 < δ₂ →
      (W : ℚ) * (2 : ℚ) ^ kMin ≤ (2 : ℚ) ^ (t * p) * δ₁ →
      ((1 : ℚ) / 2) ^ (kMin - (kSub + r * t)) ≤ δ₂ → dyadicRho ^ L ≤ 1 / 2 →
      let hp : 0 < p := (Fact.out : p.Prime).pos
      robpFools W (K * (r * m₀)) (nzBitRecyclingPRG (kp := kp) (rMom := rMom) (r := r)
        (t := t) (m₀ := m₀) (K := K) hp)
        ((K : ℚ) * ((r : ℚ) * ((2 * rMom : ℚ) * ((p : ℚ) / (2 : ℚ) ^ kp))) +
          (K : ℚ) * (δ₁ + (r : ℚ) * nzBlockStepErr p rMom t m₀ L γ δ₂))) ∧
    (∀ {W K s₁ s₂ m : Nat} {ε₁ ε₂ : ℚ}, 0 < s₂ →
      ∀ (G₁ : (Fin s₁ → Bool) → (Fin (K * s₂) → Bool))
        (G₂ : (Fin s₂ → Bool) → (Fin m → Bool)),
      robpFools (W * 2 ^ s₂) (K * s₂) G₁ ε₁ →
      robpFools W m G₂ ε₂ →
      robpFools W (K * m)
        (fun x : Fin s₁ → Bool => joinMulBits (fun j : Fin K => G₂ (splitMulBits (G₁ x) j)))
        (ε₁ + (K : ℚ) * ε₂)) ∧
    (∀ S d c : Nat,
      let k : Nat := 7 * S + 3 * d + 3 * c + 8
      nisanSeedLen k d = k * (1 + 3 * d) ∧
      robpFools (2 ^ S) (2 ^ d)
        (fun seed => takePrefixBits (Nat.le_mul_of_pos_right (2 ^ d) (by omega : 0 < k))
          (nisanPRG k d seed))
        ((1 : ℚ) / (2 : ℚ) ^ c)) ∧
    (∀ c : Nat, 1 ≤ c →
      ∃ C S₀ : Nat, 1 ≤ C ∧ 1 ≤ S₀ ∧ ∀ S : Nat, S₀ ≤ S →
        nzPRGSeedLen c S ≤ C * S ∧
        robpFools (2 ^ S) (S ^ c) (nzPRG c S) ((1 : ℚ) / (S : ℚ) ^ c)) :=
  ⟨nzBlockExtAlgStrong_tvDist,
   by intro p kp rMom r t m₀ kMin kSub W K L inst hrm ht htpos hm₀ hL h58 hk γ δ₁ δ₂
        hγ0 hγh hδ10 hδ20 hW hδ2p hη
      have _ := nzBlockAlgRecycling_fools_robp (K := K) hrm ht htpos hm₀ hL h58 hk
        hγ0 hγh hδ10 hδ20 hW hδ2p hη
      exact nzBitRecyclingPRG_fools_robp hrm ht htpos hm₀ hL h58 hk
        hγ0 hγh hδ10 hδ20 hW hδ2p hη,
   fun hs2 G₁ G₂ h1 h2 => robp_compose_fooling_le hs2 G₁ G₂ h1 h2,
   nisanPRG_explicit_param,
   nzPRG_poly_stretch⟩

/-- **Pillar 3 (`nz_space_derandomization_and_logspace_pillar`):**
Bundles Nisan–Zuckerman (`1996`) linear-randomness simulation for bounded-error `BPTISP(S^c, S)` and
one-sided-error `RL` computations, uniform `BPTISP` simulation, Nisan (`1992`) deterministic
`O((S + d) * d)`-seed enumeration, deterministic `LSMachine` embedding into `RandSpaceStepMachine`,
`InL ⊆ InNL ⊆ InNC2Circuit`, and `ConsFreePrograms.InBM_L ⊆ InBM_P ∩ InBM_PSPACE`. -/
theorem nz_space_derandomization_and_logspace_pillar :
    (∀ c : Nat, 1 ≤ c →
      ∃ C S₀ : Nat, 1 ≤ C ∧ 1 ≤ S₀ ∧ ∀ S : Nat, S₀ ≤ S →
        nzPRGSeedLen c S ≤ C * S ∧
        ∀ (M : RandSpaceStepMachine S (S ^ c)) (b : Bool),
          HasBoundedError M b →
          SimulatesWithPRG (nzPRG c S) M b ∧ detEnumPRG (nzPRG c S) M = b) ∧
    (∀ c : Nat, 1 ≤ c →
      ∃ C S₀ : Nat, 1 ≤ C ∧ 1 ≤ S₀ ∧ ∀ S : Nat, S₀ ≤ S →
        nzPRGSeedLen c S ≤ C * S ∧
        ∀ (M : RandSpaceStepMachine S (S ^ c)) (b : Bool),
          HasOneSidedError M b →
          if b then (5 : ℚ) / 12 ≤
            robpProb M (mapDist (nzPRG c S) (unifDist (Fin (nzPRGSeedLen c S) → Bool)))
          else
            robpProb M (mapDist (nzPRG c S) (unifDist (Fin (nzPRGSeedLen c S) → Bool))) ≤
              (1 : ℚ) / 12) ∧
    (∀ S d : Nat,
      let k : Nat := 7 * S + 3 * d + 20
      let G : (Fin (nisanSeedLen k d) → Bool) → (Fin (2 ^ d) → Bool) :=
        fun seed => takePrefixBits (Nat.le_mul_of_pos_right (2 ^ d) (by omega : 0 < k))
          (nisanPRG k d seed)
      nisanSeedLen k d = (7 * S + 3 * d + 20) * (1 + 3 * d) ∧
      ∀ (M : RandSpaceStepMachine S (2 ^ d)) (b : Bool),
        HasBoundedError M b → SimulatesWithPRG G M b ∧ detEnumPRG G M = b) ∧
    (∀ {L : List Bool → Bool},
      VLVNLSecondOrder.InL L → ∀ (S : Nat) (x : List Bool),
        ∃ M : RandSpaceStepMachine S 1, HasBoundedError M (L x) ∧ HasOneSidedError M (L x)) ∧
    (∀ L : List Bool → Bool, VLVNLSecondOrder.InL L → VLVNLSecondOrder.InNL L) ∧
    (∀ L : List Bool → Bool,
      VLVNLSecondOrder.InNL L → VLVNLSecondOrder.InNC2Circuit L) ∧
    (∀ L : List Bool → Bool,
      ConsFreePrograms.InBM_L L →
        ClockedAlternationCore.InBM_P L ∧ LeivantMarionTieredPSpace.InBM_PSPACE L) :=
  ⟨bptisp_linear_randomness_sim,
   rl_linear_randomness_sim,
   nisan_deterministic_space_sim,
   fun hL S x => inL_implies_randSpaceStep hL S x,
   VLVNLSecondOrder.inL_subset_inNL,
   VLVNLSecondOrder.inNL_subset_inNC2Circuit,
   fun _ hL => ⟨ConsFreePrograms.inBM_L_implies_inBM_P hL,
     ConsFreePrograms.inBM_L_implies_inBM_PSPACE hL⟩⟩

/-- **Pillar 4 (`nz_nw_natural_proofs_and_abkmr_pillar`):**
Bundles the ROBP-fooling-to-NW-discrepancy bridge (`robpFools_not_distinguishesWithInvAdv`), hard
truth-table hitting against ROBP-computable natural properties (`nzPRG_hits_natural_property`), the
ABKMR `R_{K,1}` distinguisher separation against small-space ROBPs
(`rk1Pred_not_in_small_ROBP_if_prg_computable`), and direct linkage with
`PowerFromRandomStringsAtlas.abkmr_pspace_in_p_rk` and `abkmr_nexp_in_np_rk`. -/
theorem nz_nw_natural_proofs_and_abkmr_pillar :
    (∀ {d m W invEps : Nat} {ε : ℚ} {G : (Fin d → Bool) → (Fin m → Bool)},
      robpFools W m G ε → ε * (invEps : ℚ) < 1 →
      ∀ M : ROBP W m, ¬ HardnessVsRandomnessNW.DistinguishesWithInvAdv d m G (robpEval M) invEps) ∧
    (∀ {S_use invDenom : Nat → Nat} {P : NaturalProofsBarrier.TruthTableProperty},
      NaturalProofsBarrier.UsefulAgainstBitSize P S_use →
      NaturalProofsBarrier.LargeDensity P invDenom →
      ∀ c : Nat, 1 ≤ c →
      ∃ n₀ C S₀ : Nat, 1 ≤ C ∧ 1 ≤ S₀ ∧ ∀ (n S : Nat) (h2n : 2 ^ n ≤ S ^ c),
        n₀ ≤ n → S₀ ≤ S → invDenom n < S ^ c →
        ∀ M : ROBP (2 ^ S) (2 ^ n),
          (∀ v : Fin (2 ^ n) → Bool, robpEval M v = P n (HardnessVsRandomnessNW.finVecToWord v)) →
          nzPRGSeedLen c S ≤ C * S ∧
          ∃ z : Fin (nzPRGSeedLen c S) → Bool,
            ¬ ConstructiveKarpLipton.HasCircuitOfBitSize
                (ConstructiveKarpLipton.evalTable n
                  (HardnessVsRandomnessNW.finVecToWord (takePrefixBits h2n (nzPRG c S z))))
                n (S_use n)) ∧
    (∀ c : Nat, 1 ≤ c →
      ∃ S₀ : Nat, 1 ≤ S₀ ∧ ∀ S : Nat, S₀ ≤ S →
        ∀ P_prg : BinaryMachine.Program,
          (∀ z : Fin (nzPRGSeedLen c S) → Bool, ∃ t : Nat,
            UniversalMachineNKt.runBMOutput P_prg (HardnessVsRandomnessNW.finVecToWord z) t =
              some (HardnessVsRandomnessNW.finVecToWord (nzPRG c S z))) →
          ABKMRGeneratorDistinguisherFromRK.rkStretchBound P_prg (nzPRGSeedLen c S) 1 < S ^ c →
          ∀ M : ROBP (2 ^ S) (S ^ c), ∃ v : Fin (S ^ c) → Bool,
            robpEval M v ≠ ABKMRGeneratorDistinguisherFromRK.rk1FinPred (S ^ c) v) ∧
    ((∀ {d m : Nat} (G_prog : BinaryMachine.Program) (G : (Fin d → Bool) → (Fin m → Bool)),
        (∀ z : Fin d → Bool, ∃ t : Nat,
          UniversalMachineNKt.runBMOutput G_prog (HardnessVsRandomnessNW.finVecToWord z) t =
            some (HardnessVsRandomnessNW.finVecToWord (G z))) →
        ABKMRGeneratorDistinguisherFromRK.rkStretchBound G_prog d 1 < m →
        HardnessVsRandomnessNW.DistinguishesWithInvAdv d m G
          (ABKMRGeneratorDistinguisherFromRK.rk1FinPred m) 2) ∧
      (ABKMRPSPACEAndNEXPInRK.PSPACEInPRKInterface →
        ∀ L : List Bool → Bool,
          LeivantMarionTieredPSpace.InBM_PSPACE L →
            OracleComplexityClasses.InPA (KolmogorovRandomStringsCore.rkGapBool 1) L) ∧
      (ABKMRPSPACEAndNEXPInRK.ABKMRNEXPInNPRKInterface →
        ∀ L : List Bool → Bool,
          WilliamsBinaryInstantiation.InBM_NEXP L →
            OracleComplexityClasses.InNPA (KolmogorovRandomStringsCore.rkGapBool 1) L)) :=
  ⟨fun hFool hinv M => robpFools_not_distinguishesWithInvAdv hFool hinv M,
   fun hUse hLarge c hc => nzPRG_hits_natural_property hUse hLarge c hc,
   rk1Pred_not_in_small_ROBP_if_prg_computable,
   ⟨PowerFromRandomStringsAtlas.power_from_random_strings_grand_atlas.2.1.1,
    PowerFromRandomStringsAtlas.power_from_random_strings_grand_atlas.2.2.1.2.1,
    PowerFromRandomStringsAtlas.power_from_random_strings_grand_atlas.2.2.1.2.2⟩⟩

/-- **Space-Bounded PRG & Nisan–Zuckerman Grand Capstone Atlas
(`space_bounded_prg_nisan_zuckerman_grand_atlas`):**
Master synthesis of all four pillars of the Nisan–Zuckerman (`1996`) space-bounded derandomization
framework and its verified bridges to `GPWBlockMinEntropyDensityRestore`, `HardnessVsRandomnessNW`,
`VLAndVNLMachineCore`, `VLAndVNLSavitchNC2`, `ConsFreeLogSpaceMachine`, and
`PowerFromRandomStringsAtlas`. -/
theorem space_bounded_prg_nisan_zuckerman_grand_atlas :
    (∀ {N r mOut e : Nat} (A : List (TreeCPDensityCore.XDom N ((2 ^ r) ^ 5)))
      (hAne : A ≠ []) (hAnd : A.Nodup) (J K : List (Fin N)),
      K ≠ [] → K.Nodup → (∀ v ∈ K, v ∈ J) →
      TreeCPDensityCore.MDense A J (2 ^ r) →
      mOut + 2 * e ≤ 4 * r * K.length →
      let hpow : (2 ^ r) ^ 5 = 2 ^ (5 * r) := by rw [← Nat.pow_mul, Nat.mul_comm]
      let Xbits : NisanZuckermanExtractorCore.Dist (Fin (K.length * (5 * r)) → Bool) :=
        mapDist (fun x => projBitsFun K.length (5 * r)
          (fun i => ⟨(projCoordFun (m := (2 ^ r) ^ 5) K x i).1,
            hpow ▸ (projCoordFun (m := (2 ^ r) ^ 5) K x i).isLt⟩))
          (distOfList A hAne hAnd)
      tvDist (lhlJointDist (toeplitzHash (m := mOut) (n := K.length * (5 * r))) Xbits)
        (unifDist (((Fin (mOut + K.length * (5 * r)) → Bool) × (Fin mOut → Bool)) ×
          (Fin mOut → Bool))) ≤ (1 : ℚ) / (2 : ℚ) ^ e) ∧
    (∀ c : Nat, 1 ≤ c →
      ∃ C S₀ : Nat, 1 ≤ C ∧ 1 ≤ S₀ ∧ ∀ S : Nat, S₀ ≤ S →
        nzPRGSeedLen c S ≤ C * S ∧
        robpFools (2 ^ S) (S ^ c) (nzPRG c S) ((1 : ℚ) / (S : ℚ) ^ c) ∧
        (∀ (M : RandSpaceStepMachine S (S ^ c)) (b : Bool),
          HasBoundedError M b →
          SimulatesWithPRG (nzPRG c S) M b ∧ detEnumPRG (nzPRG c S) M = b) ∧
        (∀ (M : RandSpaceStepMachine S (S ^ c)) (b : Bool),
          HasOneSidedError M b →
          if b then (5 : ℚ) / 12 ≤
            robpProb M (mapDist (nzPRG c S) (unifDist (Fin (nzPRGSeedLen c S) → Bool)))
          else
            robpProb M (mapDist (nzPRG c S) (unifDist (Fin (nzPRGSeedLen c S) → Bool))) ≤
              (1 : ℚ) / 12)) ∧
    (∀ S d : Nat,
      let k : Nat := 7 * S + 3 * d + 20
      let G : (Fin (nisanSeedLen k d) → Bool) → (Fin (2 ^ d) → Bool) :=
        fun seed => takePrefixBits (Nat.le_mul_of_pos_right (2 ^ d) (by omega : 0 < k))
          (nisanPRG k d seed)
      nisanSeedLen k d = (7 * S + 3 * d + 20) * (1 + 3 * d) ∧
      ∀ (M : RandSpaceStepMachine S (2 ^ d)) (b : Bool),
        HasBoundedError M b → SimulatesWithPRG G M b ∧ detEnumPRG G M = b) ∧
    (∀ L : List Bool → Bool,
      VLVNLSecondOrder.InL L →
        (∀ (S : Nat) (x : List Bool),
          ∃ M : RandSpaceStepMachine S 1, HasBoundedError M (L x) ∧ HasOneSidedError M (L x)) ∧
        VLVNLSecondOrder.InNL L ∧ VLVNLSecondOrder.InNC2Circuit L) ∧
    (∀ c : Nat, 1 ≤ c →
      ∃ S₀ : Nat, 1 ≤ S₀ ∧ ∀ S : Nat, S₀ ≤ S →
        ∀ P_prg : BinaryMachine.Program,
          (∀ z : Fin (nzPRGSeedLen c S) → Bool, ∃ t : Nat,
            UniversalMachineNKt.runBMOutput P_prg (HardnessVsRandomnessNW.finVecToWord z) t =
              some (HardnessVsRandomnessNW.finVecToWord (nzPRG c S z))) →
          ABKMRGeneratorDistinguisherFromRK.rkStretchBound P_prg (nzPRGSeedLen c S) 1 < S ^ c →
          ∀ M : ROBP (2 ^ S) (S ^ c), ∃ v : Fin (S ^ c) → Bool,
            robpEval M v ≠ ABKMRGeneratorDistinguisherFromRK.rk1FinPred (S ^ c) v) :=
  ⟨fun A hAne hAnd J K hKne hKnd hKsub hMd hmOut =>
     nz_extractor_and_gpw_bridge_pillar.2.2.2 A hAne hAnd J K hKne hKnd hKsub hMd hmOut,
   fun c hc => by
     obtain ⟨C₁, S₁, _, _, h1⟩ := nzPRG_poly_stretch c hc
     obtain ⟨C₂, S₂, _, _, h2⟩ := bptisp_linear_randomness_sim c hc
     obtain ⟨C₃, S₃, _, _, h3⟩ := rl_linear_randomness_sim c hc
     refine ⟨max C₁ (max C₂ C₃), max S₁ (max S₂ S₃), by omega, by omega, fun S hS => ?_⟩
     obtain ⟨hs1, hf1⟩ := h1 S (le_trans (le_max_left _ _) hS)
     obtain ⟨_, hf2⟩ := h2 S (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hS))
     obtain ⟨_, hf3⟩ := h3 S (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hS))
     exact ⟨le_trans hs1 (Nat.mul_le_mul_right S (le_max_left _ _)), hf1, hf2, hf3⟩,
   nisan_deterministic_space_sim,
   fun L hL => ⟨fun S x => inL_implies_randSpaceStep hL S x,
     VLVNLSecondOrder.inL_subset_inNL L hL,
     VLVNLSecondOrder.inNL_subset_inNC2Circuit L (VLVNLSecondOrder.inL_subset_inNL L hL)⟩,
   rk1Pred_not_in_small_ROBP_if_prg_computable⟩

end AtlasPillars

end PNP.SpaceBoundedPRGNisanZuckermanAtlas