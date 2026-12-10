/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AFS24ParityDecisionTreeCore
import PNP.ABKRT21ApproxDegQuarticAndReadOnceCore
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp

/-!
# `OR`-Gadget Parity-Certificate Lifting, `PDT` Trichotomy, & Log-Rank for `(f ⋄ OR) ∘ ⊕`

This module completes Section 5 of Yaroslav Alekseev, Yuval Filmus, and Alexander Smal,
*"Lifting Dichotomies"*, *CCC 2024* (`https://doi.org/10.4230/LIPIcs.CCC.2024.9`), *ECCC TR24-037*,
and *computational complexity* (2025, `https://doi.org/10.1007/s00037-025-00276-5`):

1. **`OR` Quadratic Separation & Conditional Tightness (Theorem 5.4, Proposition 5.5):**
   - `noWeightOneRowFn m`: accepts an `m × m` Boolean matrix iff no row has Hamming weight `1`.
   - `afs24_thm5_4_or_cert_separation`: `cert (noWeightOneRowFn m) = m * m` while
     `parityCert (noWeightOneRowFn m ⋄ OR) ≤ 2 * m` (with explicit `2 * m - 1 ≤ 2 * m` count on
     `0`-inputs, tightening the paper's remark that a weight-`1` row takes `m` constraints).
   - `afs24_prop5_5_conditional_tightness`: conditional on `DT_⊕(f ⋄ OR) = Ω(DT(f))`,
     `C(f) = O(C_⊕(f ⋄ OR)²)`.
2. **Cubic Parity-Certificate Lifting for `OR` (Lemmas 5.7–5.9, Theorem 5.6):**
   - `afs24_lemma5_7_or_high_minweight_all_ones`: any parity system of rank `r` and minimum weight
     `≥ r` realizes every `x` with `x_{i_1} = ··· = x_{i_r} = 1` (in particular, all-`1`) via
     repaired pivot elimination (zeroing only the `t - 1` prior pivots, setting twins to `1`, and
     solving via `triSolve`).
   - `afs24_lemma5_8_or_minWeight_ub`: repaired minimum-weight upper bound
     `minWeight(C') ≤ k' + 2 * (k'')²`, fixing the base/induction arithmetic when `k'' = 1`
     (`HasMinWeightGE C'' 1` holds automatically) and fixing at most `2 * (k'' - 1)` variables per
     step (`2 * (k'' - 1)² + 2 * (k'' - 1) ≤ 2 * (k'')²`).
   - `afs24_lemma5_9_or_min_weight` & `afs24_thm5_6_or_cert_cubic_lifting`:
     `C(f) ≤ k * (k + 2 * k² + 1)` where `k = C_⊕(f ⋄ OR)` (and dual `AND` version).
3. **Gadget Classification & Parity Decision Tree Trichotomy (Lemma 5.13, Theorem 5.14):**
   - `afs24_lemma5_13_not_andOr_conj_or_disj_affine`: every non-`AND/OR` gadget is a conjunction
     or disjunction of affine forms.
   - `afs24_thm5_14_pdt_trichotomy`: complete 3-way trichotomy (constant/affine gadgets collapse
     `XOR_n` to `DTSize_⊕ ≤ 2`; non-affine non-`AND/OR` gadgets lift `DT_⊕` polynomially while
     admitting linear `DTSize_⊕(f_n ⋄ g) ≤ O_g(DT(f_n))`; `AND/OR` gadgets lift both
     `log₂ DTSize_⊕` and `C_⊕`).
4. **Alternative Proof & Log-Rank Conjecture for `(f ⋄ OR)_⊕` (Section 5.6, Theorems 5.15–5.16):**
   - Proves the exact `{±1}` `OR` identity `walshSignF ℚ (or2Gadget w) = (y₁ y₂ + y₁ + y₂ - 1) / 2`
     under `0 ↦ +1, 1 ↦ -1`, alongside an explicit counterexample (`afs24_e1_paper_or_sign_bug`)
     to the paper's printed `(y₁ y₂ - y₁ - y₂ - 1) / 2`.
   - `afs24_lemma5_17_chain`: complete 5-step inequality chain from `DT(f)` through `deg(f)⁴`,
     `log₂ spar(f ⋄ OR)`, `log₂ rank((f ⋄ OR)_⊕)`, `D^{cc}((f ⋄ OR)_⊕)`, to `DT_⊕(f ⋄ OR)`.
   - `afs24_thm5_15_or_pdt_quartic_lifting`: `detDepth f ≤ (2 * pdtDepth (f ⋄ OR)) ^ 4`.
   - `afs24_thm5_16_log_rank_or_xor`: proves the Log-Rank Conjecture for `(f ⋄ OR)_⊕` in both
     `{±1}` and `{0, 1}` matrix-rank formulations.
-/

set_option autoImplicit false

namespace PNP.AFS24ParityDTLiftingAndLogRankTheorem

open scoped BigOperators
open Matrix
open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore
  (QueryDT dtDepth dtLeaves HasDTDepth HasCCCost)
open PNP.BBCMWQuantumQueryPolyCore (bitVal mono DegLe ExactDegLe exactDeg exactDegLe_exactDeg exactDeg_le)
open PNP.BBCMWBlockSensitivityDegreeCore (weight)
open PNP.BBCMWQuantumVsDetQueryTheorem
  (detDepth detDepth_le hasDTDepth_detDepth hasDTDepth_exactDeg_four IsCertificate cert cert_le)
open PNP.BunThalerDualCompositionCore (boolPM fourierChar HasDegreeLe)
open PNP.HadamardSchurGamma2ApproxDegCore (hasDegreeLe_iff_degLe)
open PNP.AFS24TreeAndConjunctionDichotomyCore
  (blockIdx blockOf offsetOf blockEquiv blockIdx_injective extractBlock assembleBlocks
    extractBlock_assembleBlocks assembleBlocks_extractBlock applyGadgetVec blockCompose
    or2Gadget and2Gadget xor2Gadget orN andN xorN IsConst IsNonConst isConst_or_isNonConst
    certAt exists_cert_card_eq_certAt certAt_le_of_isCertificate certAt_le_cert
    exists_certAt_eq_cert detDepth_le_cert_sq cert_le_detDepth detDepth_orN detDepth_andN)
open PNP.XORCommFourierSparsityCore
  (vecZero vecUnit vecXor vecZMod zmodToVec vecZModEquiv vecZMod_zero vecZMod_xor
    f2Dot f2Dot_comm f2Dot_zero_left f2Dot_zero_right f2Dot_xor_left f2Dot_xor_right
    f2Dot_unit_left f2Dot_unit_right walshSignF walshSignF_xor walshCharF walshCharF_zero_left
    walshCharF_mul_left sum_walshCharF fourierCoeff fourierSupport fourierSparsity
    fourier_inversion boolSign boolZeroOne xorLift xorMatrix xorMatrix_rank_eq_fourierSparsity
    fourierSparsity_boolZeroOne_diff_le_one ParityDT ParityDT.eval ParityDT.depth ParityDT.leaves
    ParityDT.ComputesFn HasPDTDepth hasDTDepth_implies_hasPDTDepth
    hasCCCost_xorLift_le_two_mul_pdt log2_fourierSparsity_le_ccCost)
open PNP.AFS24ParityDecisionTreeCore
  (ParityEq ParitySystem ParitySystem.sat IsParityCert HasParityCertAt HasParityCertBound
    parityCertAt exists_parityCert_at parityCertAt_le parityCert parityCertAt_le_parityCert
    parityCert_le_iff exists_parityCertAt_eq_parityCert parityCert_le_cert HasPDTSize
    pdtDepth hasPDTDepth_pdtDepth pdtDepth_le pdtSize hasPDTSize_pdtSize pdtSize_le
    pdtDepth_le_detDepth parityCert_le_pdtDepth f2Bit f2Bit_injective f2Bit_xor f2Dot_eq_iff
    vecZMod_zmodToVec zmodToVec_vecZMod vecZMod_unit rowSpan ParitySystem.rank hammingWeight
    hammingWeight_eq_zero_iff HasMinWeightGE hasMinWeightGE_one mem_rowSpan_of_mem
    ParitySystem.rank_le_length f2_system_sat_iff mem_rowSpan_iff_exists_comb
    dot_eq_of_mem_rowSpan ParitySystem.exists_equiv_basis f2_extend_partial_sat_of_minWeight_gt
    afs24_prop5_12_chen09_affine_subspace afs24_zs10_pdtDepth_le_parityCert_sq
    restrictFn blockExtend restrictVec extractBlock_blockExtend_emb
    extractBlock_blockExtend_not_mem blockCompose_restrictFn blockExtend_restrictVec
    restrictEq restrictSystem restrictSystem_sat_iff afs24_lemma5_3_certAt_gt
    AffineMap AffineMap.eval AffineProjTo IsAndOrGadget parityCert_pullback_affineProj
    TriEq TriEq.sat TriValid triSolve triSolve_nonpiv triSolve_sat
    afs24_thm5_11_andOr_pdtSize_fn finset_sum_dotProduct)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 1: Theorem 5.4 & Proposition 5.5 (`OR` Separation & Conditional Tightness) -/

/-- Row Hamming weight of an `m × m` Boolean matrix `x : Assignment (m * m)` at row `i`. -/
def rowWeight {m : Nat} (x : Assignment (m * m)) (i : Fin m) : Nat :=
  (Finset.univ.filter fun j : Fin m => x (blockIdx m i j) = true).card

/-- Theorem 5.4 separation function `noWeightOneRowFn m`: accepts an `m × m` Boolean matrix iff
no row has Hamming weight `1`. -/
def noWeightOneRowFn (m : Nat) (x : Assignment (m * m)) : Bool :=
  decide (∀ i : Fin m, rowWeight x i ≠ 1)

/-- Mask selecting offset `b : Fin 2` across all `m` columns of row `i` in `Assignment ((m * m) * 2)`. -/
private def rowSliceMask (m : Nat) (i : Fin m) (b : Fin 2) : Assignment ((m * m) * 2) :=
  assembleBlocks fun cell =>
    if ((blockEquiv m m).symm cell).1 = i then vecUnit 2 b else vecZero 2

private theorem f2Dot_rowSliceMask {m : Nat} (i : Fin m) (b : Fin 2)
    (y : Assignment ((m * m) * 2)) :
    vecZMod (rowSliceMask m i b) ⬝ᵥ vecZMod y =
      ∑ j : Fin m, vecZMod y (blockIdx 2 (blockIdx m i j) b) := by
  dsimp only [dotProduct]
  rw [← Equiv.sum_comp (blockEquiv (m * m) 2), Fintype.sum_prod_type]
  have hblk : ∀ cell : Fin (m * m),
      (∑ b' : Fin 2, vecZMod (rowSliceMask m i b) (blockIdx 2 cell b') *
        vecZMod y (blockIdx 2 cell b')) =
      if ((blockEquiv m m).symm cell).1 = i then vecZMod y (blockIdx 2 cell b) else 0 := by
    intro cell
    have hval : ∀ b' : Fin 2, rowSliceMask m i b (blockIdx 2 cell b') =
        if ((blockEquiv m m).symm cell).1 = i then decide (b' = b) else false := fun b' => by
      change extractBlock (rowSliceMask m i b) cell b' = _
      dsimp only [rowSliceMask]; rw [extractBlock_assembleBlocks]
      split_ifs <;> rfl
    split_ifs with h
    · rw [Finset.sum_eq_single b]
      · simp [vecZMod, hval b, h]
      · intro b' _ hne; simp [vecZMod, hval b', h, hne]
      · intro hm; exact absurd (Finset.mem_univ b) hm
    · refine Finset.sum_eq_zero fun b' _ => by simp [vecZMod, hval b', h]
  simp only [blockEquiv, Equiv.coe_fn_mk]
  simp_rw [hblk]
  rw [← Equiv.sum_comp (blockEquiv m m), Fintype.sum_prod_type]
  have hrow : ∀ r : Fin m,
      (∑ j : Fin m, if ((blockEquiv m m).symm ((blockEquiv m m) (r, j))).1 = i then
          vecZMod y (blockIdx 2 ((blockEquiv m m) (r, j)) b) else 0) =
      if r = i then ∑ j : Fin m, vecZMod y (blockIdx 2 (blockIdx m i j) b) else 0 := by
    intro r
    have hsym : ∀ j : Fin m, ((blockEquiv m m).symm ((blockEquiv m m) (r, j))).1 = r := fun j =>
      congrArg Prod.fst ((blockEquiv m m).symm_apply_apply (r, j))
    by_cases hri : r = i
    · subst hri; simp_rw [hsym]; simp [blockEquiv]
    · simp_rw [hsym]; simp [hri]
  simp_rw [hrow]
  rw [Finset.sum_ite_eq']
  simp

private theorem fin2_eq_zero_or_one (j : Fin 2) : j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩ := by
  rcases j with ⟨_ | _ | k, hk⟩
  · left; rfl
  · right; rfl
  · omega

/-- **Theorem 5.4 (`afs24_thm5_4_or_cert_separation`):** For every `m`,
1. `cert (noWeightOneRowFn m) = m * m`, and
2. `parityCert (blockCompose (noWeightOneRowFn m) or2Gadget) ≤ 2 * m`
   (using `2 * m` parity constraints on `1`-inputs and `2 * m - 1 ≤ 2 * m` on `0`-inputs). -/
theorem afs24_thm5_4_or_cert_separation (m : Nat) :
    cert (noWeightOneRowFn m) = m * m ∧
    parityCert (blockCompose (noWeightOneRowFn m) or2Gadget) ≤ 2 * m := by
  classical
  constructor
  · apply le_antisymm
    · exact cert_le fun x =>
        ⟨Finset.univ, fun y hy => by
          have : y = x := funext fun v => hy v (Finset.mem_univ v)
          rw [this], by simp⟩
    · have h0_true : noWeightOneRowFn m (vecZero (m * m)) = true := by
        simp [noWeightOneRowFn, rowWeight, vecZero]
      have hge : m * m ≤ certAt (noWeightOneRowFn m) (vecZero (m * m)) := by
        obtain ⟨I, hIcert, hIcard⟩ := exists_cert_card_eq_certAt (noWeightOneRowFn m) (vecZero (m * m))
        have hall : I = Finset.univ := by
          ext v; simp only [Finset.mem_univ, iff_true]
          by_contra hvI
          let y := vecUnit (m * m) v
          have hy_ag : ∀ u ∈ I, y u = vecZero (m * m) u := fun u hu => by
            have hne : u ≠ v := fun h => hvI (h ▸ hu)
            simp [y, vecUnit, vecZero, hne]
          have hyt : noWeightOneRowFn m y = true := (hIcert y hy_ag).trans h0_true
          let p := (blockEquiv m m).symm v
          have hpv : blockIdx m p.1 p.2 = v := (blockEquiv m m).apply_symm_apply v
          have hrw : rowWeight y p.1 = 1 := by
            dsimp only [rowWeight]
            have hfilt : (Finset.univ.filter fun j : Fin m => y (blockIdx m p.1 j) = true) = {p.2} := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                y, vecUnit, decide_eq_true_eq]
              constructor
              · intro h; exact (blockIdx_injective (h.trans hpv.symm)).2
              · rintro rfl; exact hpv
            rw [hfilt]; simp
          have hne1 := (of_decide_eq_true hyt) p.1
          exact hne1 hrw
        calc m * m = (Finset.univ : Finset (Fin (m * m))).card := by simp
          _ = I.card := by rw [hall]
          _ ≤ certAt (noWeightOneRowFn m) (vecZero (m * m)) := hIcard
      exact hge.trans (certAt_le_cert _ _)
  · rw [parityCert_le_iff]
    intro z
    let x := applyGadgetVec or2Gadget z
    cases hfx : noWeightOneRowFn m x with
    | false =>
        -- Some row `i₀` has Hamming weight `1`: unique column `j₀` with `x (i₀, j₀) = true`.
        have hex : ∃ i₀ : Fin m, rowWeight x i₀ = 1 := by
          by_contra hno; push Not at hno
          have ht : noWeightOneRowFn m x = true := decide_eq_true hno
          rw [ht] at hfx; cases hfx
        obtain ⟨i₀, hi₀⟩ := hex
        obtain ⟨j₀, hj₀eq⟩ := Finset.card_eq_one.mp hi₀
        have hj₀_true : x (blockIdx m i₀ j₀) = true := by
          have hmem : j₀ ∈ Finset.univ.filter (fun j : Fin m => x (blockIdx m i₀ j) = true) := by
            rw [hj₀eq]; exact Finset.mem_singleton_self j₀
          exact (Finset.mem_filter.mp hmem).2
        have hother_false : ∀ j : Fin m, j ≠ j₀ → x (blockIdx m i₀ j) = false := fun j hne => by
          by_contra hnt
          have ht : x (blockIdx m i₀ j) = true := by cases h : x (blockIdx m i₀ j) <;> simp_all
          have hmem : j ∈ Finset.univ.filter (fun j' : Fin m => x (blockIdx m i₀ j') = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
          rw [hj₀eq, Finset.mem_singleton] at hmem; exact hne hmem
        have hex_b : ∃ b₀ : Fin 2, z (blockIdx 2 (blockIdx m i₀ j₀) b₀) = true := by
          have hor : or2Gadget (extractBlock z (blockIdx m i₀ j₀)) = true := hj₀_true
          dsimp only [or2Gadget, extractBlock] at hor
          cases h0 : z (blockIdx 2 (blockIdx m i₀ j₀) ⟨0, by decide⟩)
          · rw [h0] at hor; simp at hor; exact ⟨⟨1, by decide⟩, hor⟩
          · exact ⟨⟨0, by decide⟩, h0⟩
        obtain ⟨b₀, hb₀⟩ := hex_b
        let others : List (Fin m) := (List.finRange m).filter fun j => decide (j ≠ j₀)
        let S : ParitySystem ((m * m) * 2) :=
          (vecUnit _ (blockIdx 2 (blockIdx m i₀ j₀) b₀), true) ::
          others.flatMap fun j =>
            [(vecUnit _ (blockIdx 2 (blockIdx m i₀ j) ⟨0, by decide⟩), false),
             (vecUnit _ (blockIdx 2 (blockIdx m i₀ j) ⟨1, by decide⟩), false)]
        have hoth_len : others.length = m - 1 := by
          have hnd : others.Nodup := (List.nodup_finRange m).filter _
          rw [← List.toFinset_card_of_nodup hnd]
          have hset : others.toFinset = Finset.univ.erase j₀ := by
            ext j; simp [others]
          rw [hset, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
        have hflat_len : ∀ (L : List (Fin m)) (g : Fin m → List (ParityEq ((m * m) * 2))),
            (∀ j ∈ L, (g j).length = 2) → (L.flatMap g).length = 2 * L.length := by
          intro L g hg; induction L with
          | nil => rfl
          | cons a as ih =>
              simp only [List.flatMap_cons, List.length_append, List.length_cons,
                hg a List.mem_cons_self, ih fun j hj => hg j (List.mem_cons_of_mem _ hj)]; omega
        have hSlen : S.length ≤ 2 * m := by
          dsimp only [S]
          rw [List.length_cons, hflat_len others _ (fun _ _ => rfl), hoth_len]
          have hmpos : 1 ≤ m := Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
          omega
        refine ⟨S, hSlen, ?_, ?_⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | hmem
          · simpa [f2Dot_unit_left] using hb₀
          · obtain ⟨j, hj, hej⟩ := List.mem_flatMap.mp hmem
            have hne : j ≠ j₀ := of_decide_eq_true (List.mem_filter.mp hj).2
            have horf : or2Gadget (extractBlock z (blockIdx m i₀ j)) = false := hother_false j hne
            dsimp only [or2Gadget, extractBlock] at horf
            have hboth := Bool.or_eq_false_iff.mp horf
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hej
            rcases hej with rfl | rfl
            · simpa [f2Dot_unit_left] using hboth.1
            · simpa [f2Dot_unit_left] using hboth.2
        · intro y hy
          have hfy : blockCompose (noWeightOneRowFn m) or2Gadget y = false := by
            dsimp only [blockCompose]
            rw [noWeightOneRowFn, decide_eq_false_iff_not]; push Not
            refine ⟨i₀, ?_⟩
            dsimp only [rowWeight]
            have hfilt : (Finset.univ.filter fun j : Fin m =>
                applyGadgetVec or2Gadget y (blockIdx m i₀ j) = true) = {j₀} := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · intro ht
                by_contra hne
                have hj_mem : j ∈ others :=
                  List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hne⟩
                have h0 := hy _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
                  ⟨j, hj_mem, List.mem_cons_self⟩))
                have h1 := hy _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
                  ⟨j, hj_mem, List.mem_cons_of_mem _ List.mem_cons_self⟩))
                rw [f2Dot_unit_left] at h0 h1
                dsimp only [applyGadgetVec, or2Gadget, extractBlock] at ht
                rw [h0, h1] at ht; cases ht
              · rintro rfl
                have h0 := hy _ List.mem_cons_self
                rw [f2Dot_unit_left] at h0
                dsimp only [applyGadgetVec, or2Gadget, extractBlock]
                rcases fin2_eq_zero_or_one b₀ with rfl | rfl
                · rw [h0]; rfl
                · rw [h0]; exact Bool.or_true _
            rw [hfilt]; simp
          dsimp only [blockCompose]; change blockCompose (noWeightOneRowFn m) or2Gadget y = noWeightOneRowFn m x
          rw [hfy, hfx]
    | true =>
        -- Every row `i` has weight `0` or `≥ 2`; build `2` constraints per row.
        have hall : ∀ i : Fin m, rowWeight x i ≠ 1 := of_decide_eq_true hfx
        have hrow_cert : ∀ i : Fin m, ∃ E : ParitySystem ((m * m) * 2),
            E.length = 2 ∧ E.sat z ∧ ∀ y : Assignment ((m * m) * 2),
              E.sat y → rowWeight (applyGadgetVec or2Gadget y) i ≠ 1 := by
          intro i
          by_cases h0 : rowWeight x i = 0
          · -- Weight-0 row: certify via two row-slice parities `⊕_j z_{(i,j),0} = 0` and `⊕_j z_{(i,j),1} = 0`.
            refine ⟨[(rowSliceMask m i ⟨0, by decide⟩, false),
                    (rowSliceMask m i ⟨1, by decide⟩, false)], rfl, ?_, ?_⟩
            · intro e he
              have hz0 : ∀ (j : Fin m) (b : Fin 2), z (blockIdx 2 (blockIdx m i j) b) = false := by
                intro j b
                have hxf : x (blockIdx m i j) = false := by
                  by_contra hnt
                  have ht : x (blockIdx m i j) = true := by cases h : x (blockIdx m i j) <;> simp_all
                  have hpos : 0 < rowWeight x i :=
                    Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
                  omega
                dsimp only [x, applyGadgetVec, or2Gadget, extractBlock] at hxf
                have hboth := Bool.or_eq_false_iff.mp hxf
                rcases fin2_eq_zero_or_one b with rfl | rfl
                · exact hboth.1
                · exact hboth.2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl <;>
                · apply (f2Dot_eq_iff _ _ _).mpr
                  rw [f2Dot_rowSliceMask]
                  refine Finset.sum_eq_zero fun j _ => by simp [vecZMod, hz0 j]
            · intro y hy hw1
              obtain ⟨j₀, hj₀eq⟩ := Finset.card_eq_one.mp hw1
              have hj₀_mem : j₀ ∈ Finset.univ.filter (fun j : Fin m =>
                  applyGadgetVec or2Gadget y (blockIdx m i j) = true) := by
                rw [hj₀eq]; exact Finset.mem_singleton_self j₀
              have hj₀_true : applyGadgetVec or2Gadget y (blockIdx m i j₀) = true :=
                (Finset.mem_filter.mp hj₀_mem).2
              have hother : ∀ j : Fin m, j ≠ j₀ →
                  ∀ b : Fin 2, y (blockIdx 2 (blockIdx m i j) b) = false := by
                intro j hne b
                have hf : applyGadgetVec or2Gadget y (blockIdx m i j) = false := by
                  by_contra hnt
                  have ht : applyGadgetVec or2Gadget y (blockIdx m i j) = true := by
                    cases h : applyGadgetVec or2Gadget y (blockIdx m i j) <;> simp_all
                  have hmem : j ∈ Finset.univ.filter (fun j' : Fin m =>
                      applyGadgetVec or2Gadget y (blockIdx m i j') = true) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
                  rw [hj₀eq, Finset.mem_singleton] at hmem; exact hne hmem
                dsimp only [applyGadgetVec, or2Gadget, extractBlock] at hf
                have hboth := Bool.or_eq_false_iff.mp hf
                rcases fin2_eq_zero_or_one b with rfl | rfl
                · exact hboth.1
                · exact hboth.2
              have hex_b : ∃ b₀ : Fin 2, y (blockIdx 2 (blockIdx m i j₀) b₀) = true := by
                dsimp only [applyGadgetVec, or2Gadget, extractBlock] at hj₀_true
                cases hb : y (blockIdx 2 (blockIdx m i j₀) ⟨0, by decide⟩)
                · rw [hb] at hj₀_true; simp at hj₀_true; exact ⟨⟨1, by decide⟩, hj₀_true⟩
                · exact ⟨⟨0, by decide⟩, hb⟩
              obtain ⟨b₀, hb₀⟩ := hex_b
              have hsat_b : f2Dot (rowSliceMask m i b₀) y = false := by
                rcases fin2_eq_zero_or_one b₀ with rfl | rfl
                · exact hy (rowSliceMask m i ⟨0, by decide⟩, false) List.mem_cons_self
                · exact hy (rowSliceMask m i ⟨1, by decide⟩, false)
                    (List.mem_cons_of_mem _ List.mem_cons_self)
              have hdot := (f2Dot_eq_iff _ _ _).mp hsat_b
              rw [f2Dot_rowSliceMask, Finset.sum_eq_single j₀] at hdot
              · simp [vecZMod, hb₀, f2Bit] at hdot
              · intro j _ hne; simp [vecZMod, hother j hne b₀]
              · intro hm; exact absurd (Finset.mem_univ j₀) hm
          · -- Weight `≥ 2` row: pick two distinct columns `j₁ ≠ j₂` and two true bits.
            have hge2 : 2 ≤ rowWeight x i := by have := hall i; omega
            obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < rowWeight x i)
            have hj₁t := (Finset.mem_filter.mp hj₁).2
            have hj₂t := (Finset.mem_filter.mp hj₂).2
            have hex1 : ∃ b₁ : Fin 2, z (blockIdx 2 (blockIdx m i j₁) b₁) = true := by
              dsimp only [x, applyGadgetVec, or2Gadget, extractBlock] at hj₁t
              cases hb : z (blockIdx 2 (blockIdx m i j₁) ⟨0, by decide⟩)
              · rw [hb] at hj₁t; simp at hj₁t; exact ⟨⟨1, by decide⟩, hj₁t⟩
              · exact ⟨⟨0, by decide⟩, hb⟩
            have hex2 : ∃ b₂ : Fin 2, z (blockIdx 2 (blockIdx m i j₂) b₂) = true := by
              dsimp only [x, applyGadgetVec, or2Gadget, extractBlock] at hj₂t
              cases hb : z (blockIdx 2 (blockIdx m i j₂) ⟨0, by decide⟩)
              · rw [hb] at hj₂t; simp at hj₂t; exact ⟨⟨1, by decide⟩, hj₂t⟩
              · exact ⟨⟨0, by decide⟩, hb⟩
            obtain ⟨b₁, hb₁⟩ := hex1; obtain ⟨b₂, hb₂⟩ := hex2
            refine ⟨[(vecUnit _ (blockIdx 2 (blockIdx m i j₁) b₁), true),
                    (vecUnit _ (blockIdx 2 (blockIdx m i j₂) b₂), true)], rfl, ?_, ?_⟩
            · intro e he
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl
              · simpa [f2Dot_unit_left] using hb₁
              · simpa [f2Dot_unit_left] using hb₂
            · intro y hy hw1
              have hy1 := hy _ List.mem_cons_self; rw [f2Dot_unit_left] at hy1
              have hy2 := hy _ (List.mem_cons_of_mem _ List.mem_cons_self); rw [f2Dot_unit_left] at hy2
              have h1 : applyGadgetVec or2Gadget y (blockIdx m i j₁) = true := by
                dsimp only [applyGadgetVec, or2Gadget, extractBlock]
                rcases fin2_eq_zero_or_one b₁ with rfl | rfl
                · rw [hy1]; rfl
                · rw [hy1]; exact Bool.or_true _
              have h2 : applyGadgetVec or2Gadget y (blockIdx m i j₂) = true := by
                dsimp only [applyGadgetVec, or2Gadget, extractBlock]
                rcases fin2_eq_zero_or_one b₂ with rfl | rfl
                · rw [hy2]; rfl
                · rw [hy2]; exact Bool.or_true _
              have hlt : 1 < rowWeight (applyGadgetVec or2Gadget y) i :=
                Finset.one_lt_card.mpr ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
                  j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, hne⟩
              omega
        choose rowE hrowE_len hrowE_sat hrowE_val using hrow_cert
        let S : ParitySystem ((m * m) * 2) := (List.finRange m).flatMap rowE
        have hflat_len : ∀ (L : List (Fin m)), (L.flatMap rowE).length = 2 * L.length := by
          intro L; induction L with
          | nil => rfl
          | cons a as ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
              hrowE_len a, ih]; omega
        refine ⟨S, by dsimp only [S]; rw [hflat_len, List.length_finRange], ?_, ?_⟩
        · intro e he
          obtain ⟨i, _, hei⟩ := List.mem_flatMap.mp he
          exact hrowE_sat i e hei
        · intro y hy
          have hfy : blockCompose (noWeightOneRowFn m) or2Gadget y = true := by
            dsimp only [blockCompose]
            refine decide_eq_true fun i => hrowE_val i y fun e he =>
              hy e (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, he⟩)
          change blockCompose (noWeightOneRowFn m) or2Gadget y = noWeightOneRowFn m x
          rw [hfy, hfx]

/-- **Proposition 5.5 (`afs24_prop5_5_conditional_tightness`):** If deterministic decision-tree
complexity lifts linearly to `DT_⊕(f ⋄ OR)` (`detDepth f ≤ C * pdtDepth (f ⋄ OR)`), then
`cert f ≤ C * parityCert (f ⋄ OR) ^ 2` (so Theorem 5.4's quadratic separation is tight). -/
theorem afs24_prop5_5_conditional_tightness {C : Nat}
    (hlift : ∀ {n : Nat} (f : Assignment n → Bool),
      detDepth f ≤ C * pdtDepth (blockCompose f or2Gadget))
    {n : Nat} (f : Assignment n → Bool) :
    cert f ≤ C * parityCert (blockCompose f or2Gadget) ^ 2 :=
  calc cert f ≤ detDepth f := cert_le_detDepth f
    _ ≤ C * pdtDepth (blockCompose f or2Gadget) := hlift f
    _ ≤ C * parityCert (blockCompose f or2Gadget) ^ 2 :=
        Nat.mul_le_mul_left C (afs24_zs10_pdtDepth_le_parityCert_sq _)

/-! ## Section 2: Cubic Parity-Certificate Lifting for `OR` (Lemmas 5.7–5.9, Theorem 5.6) -/

private theorem triValid_getElem_lt {N : Nat} :
    ∀ {E : List (TriEq N)}, TriValid E →
      ∀ {a b : Nat} (ha : a < E.length) (hb : b < E.length), a < b →
        E[a].piv ≠ E[b].piv ∧ E[a].rhs E[b].piv = false
  | [], _, _, _, ha, _, _ => by cases ha
  | e :: rest, ⟨hVr, _, hold⟩, 0, b, _, hb, hab => by
      cases b with
      | zero => omega
      | succ b' =>
          have hb' : b' < rest.length := Nat.lt_of_succ_lt_succ hb
          exact hold (rest[b']'hb') (List.getElem_mem hb')
  | _ :: rest, ⟨hVr, _, _⟩, a' + 1, b, ha, hb, hab => by
      cases b with
      | zero => omega
      | succ b' =>
          exact triValid_getElem_lt hVr (Nat.lt_of_succ_lt_succ ha)
            (Nat.lt_of_succ_lt_succ hb) (Nat.lt_of_succ_lt_succ hab)

private theorem triValid_getElem_self {N : Nat} :
    ∀ {E : List (TriEq N)}, TriValid E →
      ∀ (a : Nat) (ha : a < E.length), E[a].rhs E[a].piv = false
  | [], _, _, ha => by cases ha
  | _ :: _, ⟨_, hself, _⟩, 0, _ => hself
  | _ :: rest, ⟨hVr, _, _⟩, a' + 1, ha =>
      triValid_getElem_self hVr a' (Nat.lt_of_succ_lt_succ ha)

/-- **Lemma 5.7 (`afs24_lemma5_7_or_high_minweight_all_ones`):** If a satisfiable parity system
`S : ParitySystem (n * 2)` has `HasMinWeightGE S S.rank`, then there exists a block subset `I`
of size `S.rank` such that EVERY `x : Assignment n` equal to `true` on `I` has a witness `z`
satisfying `S.sat z` and `applyGadgetVec or2Gadget z = x`. In particular, some `z` satisfies `S`
and realizes the all-`true` vector `(1, …, 1)`. -/
theorem afs24_lemma5_7_or_high_minweight_all_ones {n : Nat} {S : ParitySystem (n * 2)}
    {z₀ : Assignment (n * 2)} (hz₀ : S.sat z₀) (hmin : HasMinWeightGE S S.rank) :
    ∃ I : Finset (Fin n), I.card = S.rank ∧
      ∀ x : Assignment n, (∀ i ∈ I, x i = true) →
        ∃ z : Assignment (n * 2), S.sat z ∧ applyGadgetVec or2Gadget z = x := by
  classical
  have hblk_idx : ∀ (i : Fin n) (j : Fin 2), blockOf (by decide : 0 < 2) (blockIdx 2 i j) = i :=
    fun i j => by
      apply Fin.ext; dsimp only [blockOf, blockIdx]
      rw [Nat.mul_comm, Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hrecon : ∀ v : Fin (n * 2),
      blockIdx 2 (blockOf (by decide : 0 < 2) v) (offsetOf (by decide : 0 < 2) v) = v := fun v => by
    apply Fin.ext; dsimp only [blockIdx, blockOf, offsetOf]
    rw [Nat.mul_comm]; exact Nat.div_add_mod v.val 2
  -- Inductively build `t ≤ S.rank` triangular equations `E` from `rowSpan S` on distinct blocks.
  suffices hbuild : ∀ t : Nat, t ≤ S.rank →
      ∃ (E : List (TriEq (n * 2))) (I : Finset (Fin n)),
        E.length = t ∧ I.card = t ∧ TriValid E ∧
        (∀ e ∈ E, blockOf (by decide : 0 < 2) e.piv ∈ I) ∧
        (∀ i ∈ I, ∃ e ∈ E, blockOf (by decide : 0 < 2) e.piv = i) ∧
        (∀ e₁ ∈ E, ∀ e₂ ∈ E,
          blockOf (by decide : 0 < 2) e₁.piv = blockOf (by decide : 0 < 2) e₂.piv → e₁ = e₂) ∧
        (∀ e ∈ E, vecZMod (vecXor (vecUnit (n * 2) e.piv) e.rhs) ∈ rowSpan S ∧
          e.sat z₀) by
    obtain ⟨E, I, hElen, hIcard, hV, hEblk, hIcov, hblk_inj, hErow⟩ := hbuild S.rank (Nat.le_refl _)
    -- The `S.rank` vectors `vecZMod (vecXor (vecUnit _ e.piv) e.rhs)` are linearly independent in `rowSpan S`.
    have hspan_E : Submodule.span (ZMod 2)
        (Set.range fun t : Fin E.length =>
          (⟨vecZMod (vecXor (vecUnit (n * 2) E[t.val].piv) E[t.val].rhs),
            (hErow E[t.val] (List.getElem_mem t.isLt)).1⟩ : rowSpan S)) = ⊤ := by
      have hli : LinearIndependent (ZMod 2) (fun t : Fin E.length =>
          (⟨vecZMod (vecXor (vecUnit (n * 2) E[t.val].piv) E[t.val].rhs),
            (hErow E[t.val] (List.getElem_mem t.isLt)).1⟩ : rowSpan S)) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        -- Check from head (`0`, newest) to tail (`E.length - 1`, oldest): in `TriValid (e :: rest)`,
        -- `e.piv` does not appear in `e.rhs`, nor in any newer equation's `rhs`, while `e.rhs`
        -- vanishes on all older pivots; so the oldest nonzero index `t₀` isolates `c t₀ = 0`.
        have htri_get : ∀ {a b : Nat} (ha : a < E.length) (hb : b < E.length), a < b →
            E[a].piv ≠ E[b].piv ∧ E[a].rhs E[b].piv = false :=
          fun ha hb hab => triValid_getElem_lt hV ha hb hab
        have hself_get : ∀ (a : Nat) (ha : a < E.length), E[a].rhs E[a].piv = false :=
          fun a ha => triValid_getElem_self hV a ha
        by_contra hne
        have hex : ∃ t : Fin E.length, c t ≠ 0 := by
          by_contra hno; push Not at hno; exact hne hno
        let nz : Finset (Fin E.length) := Finset.univ.filter fun t => c t ≠ 0
        have hnz : nz.Nonempty := by
          obtain ⟨t, ht⟩ := hex; exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
        obtain ⟨t₀, ht₀mem, ht₀max⟩ := Finset.exists_max_image nz Fin.val hnz
        have hct₀ : c t₀ ≠ 0 := (Finset.mem_filter.mp ht₀mem).2
        have hval0 : (∑ t : Fin E.length,
            c t • vecZMod (vecXor (vecUnit (n * 2) E[t.val].piv) E[t.val].rhs)) E[t₀.val].piv = 0 := by
          have := congrArg (fun x : rowSpan S => x.1 E[t₀.val].piv) hc
          simpa [AddSubmonoidClass.coe_finsetSum] using this
        rw [Finset.sum_apply, Finset.sum_eq_single t₀] at hval0
        · simp [vecZMod, vecUnit, hself_get t₀.val t₀.isLt] at hval0
          exact hct₀ hval0
        · intro t _ hne_t
          by_cases hct : c t = 0
          · simp [hct]
          · have hlt : t.val < t₀.val := by
              have hle := ht₀max t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hct⟩)
              have hne_v : t.val ≠ t₀.val := fun h => hne_t (Fin.ext h)
              omega
            have htr := htri_get t.isLt t₀.isLt hlt
            simp [vecZMod, vecUnit, htr.1.symm, htr.2]
        · intro h; exact absurd (Finset.mem_univ t₀) h
      have hcard : Fintype.card (Fin E.length) = Module.finrank (ZMod 2) (rowSpan S) := by
        rw [Fintype.card_fin, hElen]; rfl
      exact Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card hli, hcard])
    refine ⟨I, hIcard, fun x hx => ?_⟩
    -- Set twins of pivots in `I` to `true`, and both bits of blocks outside `I` to `x i`.
    let free : Assignment (n * 2) := fun v =>
      let i := blockOf (by decide : 0 < 2) v
      if i ∈ I then true else x i
    let z := triSolve E free
    have hz_E : ∀ e ∈ E, e.sat z := triSolve_sat E free hV
    refine ⟨z, ?_, ?_⟩
    · -- Every `e ∈ S` lies in `rowSpan S = span(E)`, so `z` satisfies `S`!
      intro eq heq
      have hmem_top : (⟨vecZMod eq.1, mem_rowSpan_of_mem heq⟩ : rowSpan S) ∈
          Submodule.span (ZMod 2) (Set.range fun t : Fin E.length =>
            (⟨vecZMod (vecXor (vecUnit (n * 2) E[t.val].piv) E[t.val].rhs),
              (hErow E[t.val] (List.getElem_mem t.isLt)).1⟩ : rowSpan S)) := by
        rw [hspan_E]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem_top
      obtain ⟨c, hc⟩ := hmem_top
      have hvec : vecZMod eq.1 = ∑ t : Fin E.length,
          c t • vecZMod (vecXor (vecUnit (n * 2) E[t.val].piv) E[t.val].rhs) := by
        have := congrArg Subtype.val hc
        simpa [AddSubmonoidClass.coe_finsetSum] using this.symm
      have hdot_eq : vecZMod eq.1 ⬝ᵥ vecZMod z = vecZMod eq.1 ⬝ᵥ vecZMod z₀ := by
        rw [hvec, finset_sum_dotProduct, finset_sum_dotProduct]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [smul_dotProduct, smul_dotProduct]
        congr 1
        have hsz := hz_E E[t.val] (List.getElem_mem t.isLt)
        have hsz0 := (hErow E[t.val] (List.getElem_mem t.isLt)).2
        have hdz : f2Dot (vecXor (vecUnit (n * 2) E[t.val].piv) E[t.val].rhs) z = E[t.val].bias := by
          rw [f2Dot_xor_left, f2Dot_unit_left, hsz]
          cases f2Dot E[t.val].rhs z <;> cases E[t.val].bias <;> rfl
        have hdz0 : f2Dot (vecXor (vecUnit (n * 2) E[t.val].piv) E[t.val].rhs) z₀ = E[t.val].bias := by
          rw [f2Dot_xor_left, f2Dot_unit_left, hsz0]
          cases f2Dot E[t.val].rhs z₀ <;> cases E[t.val].bias <;> rfl
        rw [(f2Dot_eq_iff _ _ _).mp hdz, (f2Dot_eq_iff _ _ _).mp hdz0]
      exact (f2Dot_eq_iff _ _ _).mpr (hdot_eq.trans ((f2Dot_eq_iff _ _ _).mp (hz₀ eq heq)))
    · -- `applyGadgetVec or2Gadget z = x`: twins in `I` stay `true`, blocks outside `I` stay `(x i, x i)`.
      funext i
      dsimp only [applyGadgetVec]
      by_cases hi : i ∈ I
      · obtain ⟨e₀, he₀, hblk₀⟩ := hIcov i hi
        let j₀ := offsetOf (by decide : 0 < 2) e₀.piv
        let j₁ : Fin 2 := ⟨1 - j₀.val, by omega⟩
        let v₁ := blockIdx 2 i j₁
        have hv₁_nonpiv : ∀ e ∈ E, v₁ ≠ e.piv := by
          intro e he heq
          have he_eq : e = e₀ := hblk_inj e he e₀ he₀ (by rw [← heq, hblk_idx, hblk₀])
          rw [he_eq] at heq
          have h1 : blockIdx 2 i j₀ = e₀.piv := by rw [← hblk₀]; exact hrecon e₀.piv
          rw [← h1] at heq
          have hj := congrArg Fin.val (blockIdx_injective heq).2
          dsimp only [j₁] at hj; omega
        have hzv₁ : z v₁ = true := by
          dsimp only [z]; rw [triSolve_nonpiv E free v₁ hv₁_nonpiv]
          dsimp only [free]; rw [hblk_idx]; simp [hi]
        rw [hx i hi]
        have hbit : extractBlock z i j₁ = true := hzv₁
        dsimp only [or2Gadget]
        rcases fin2_eq_zero_or_one j₁ with hj0 | hj1
        · rw [hj0] at hbit; rw [hbit]; rfl
        · rw [hj1] at hbit; rw [hbit]; exact Bool.or_true _
      · have hnonpiv : ∀ j : Fin 2, ∀ e ∈ E, blockIdx 2 i j ≠ e.piv := fun j e he heq => by
          have := hEblk e he; rw [← heq, hblk_idx] at this; exact hi this
        have hblk_z : extractBlock z i = fun _ => x i := funext fun j => by
          dsimp only [extractBlock, z]
          rw [triSolve_nonpiv E free (blockIdx 2 i j) (hnonpiv j)]
          dsimp only [free]; rw [hblk_idx]; simp [hi]
        rw [hblk_z]; cases x i <;> decide
  -- Prove `hbuild` by induction on `t`.
  intro t
  induction t with
  | zero =>
      intro _; exact ⟨[], ∅, rfl, rfl, trivial, (fun _ h => by cases h),
        (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | succ t ih =>
      intro ht
      obtain ⟨E, I, hElen, hIcard, hV, hEblk, hIcov, hblk_inj, hErow⟩ := ih (by omega)
      -- Evaluate `rowSpan S` at the `t` existing pivots: `ker` is nontrivial since `t < S.rank`.
      let ev : rowSpan S →ₗ[ZMod 2] (Fin E.length → ZMod 2) :=
        { toFun := fun v s => v.1 E[s.val].piv
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hker_ne : LinearMap.ker ev ≠ ⊥ := by
        intro hbot
        have hrn := LinearMap.finrank_range_add_finrank_ker ev
        have hker0 : Module.finrank (ZMod 2) (LinearMap.ker ev) = 0 := by rw [hbot]; simp
        have hrg_le : Module.finrank (ZMod 2) (LinearMap.range ev) ≤ t := by
          calc Module.finrank (ZMod 2) (LinearMap.range ev)
              ≤ Module.finrank (ZMod 2) (Fin E.length → ZMod 2) := Submodule.finrank_le _
            _ = E.length := Module.finrank_fin_fun (ZMod 2)
            _ = t := hElen
        have hsr : Module.finrank (ZMod 2) (rowSpan S) = S.rank := rfl
        omega
      obtain ⟨⟨v, hv_span⟩, hv_ker, hv_ne_sub⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hv_ne : v ≠ 0 := fun h => hv_ne_sub (Subtype.ext h)
      have hv_piv0 : ∀ e ∈ E, v e.piv = 0 := fun e he => by
        obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp he
        exact congrFun hv_ker ⟨s, hs⟩
      -- Since `hammingWeight v ≥ S.rank > t` and at most `t` coordinates of `I` are non-pivots,
      -- `v` must be nonzero on some coordinate `v₀` outside `I`!
      have hex_fresh : ∃ v₀ : Fin (n * 2), v v₀ ≠ 0 ∧ blockOf (by decide : 0 < 2) v₀ ∉ I := by
        by_contra hno; push Not at hno
        -- Every nonzero coord `u` of `v` has `blockOf u ∈ I` AND `u ≠ pivot_in_block`, so `u` is
        -- uniquely determined by its block `blockOf u ∈ I`!
        let supp := Finset.univ.filter fun u : Fin (n * 2) => v u ≠ 0
        have hinj : Set.InjOn (blockOf (by decide : 0 < 2)) (supp : Set (Fin (n * 2))) := by
          intro u₁ hu₁ u₂ hu₂ hblk
          have h1 : v u₁ ≠ 0 := (Finset.mem_filter.mp hu₁).2
          have h2 : v u₂ ≠ 0 := (Finset.mem_filter.mp hu₂).2
          have hiI : blockOf (by decide : 0 < 2) u₁ ∈ I := hno u₁ h1
          obtain ⟨e, he, heb⟩ := hIcov _ hiI
          have hu₁_ne : u₁ ≠ e.piv := fun h => h1 (h ▸ hv_piv0 e he)
          have hu₂_ne : u₂ ≠ e.piv := fun h => h2 (h ▸ hv_piv0 e he)
          have h_off1 : offsetOf (by decide : 0 < 2) u₁ ≠ offsetOf (by decide : 0 < 2) e.piv := by
            intro h; apply hu₁_ne; rw [← hrecon u₁, ← hrecon e.piv, heb, h]
          have h_off2 : offsetOf (by decide : 0 < 2) u₂ ≠ offsetOf (by decide : 0 < 2) e.piv := by
            intro h; apply hu₂_ne; rw [← hrecon u₂, ← hrecon e.piv, ← hblk, heb, h]
          have hoff_eq : offsetOf (by decide : 0 < 2) u₁ = offsetOf (by decide : 0 < 2) u₂ := by
            have := (offsetOf (by decide : 0 < 2) u₁).isLt
            have := (offsetOf (by decide : 0 < 2) u₂).isLt
            have := (offsetOf (by decide : 0 < 2) e.piv).isLt
            have hne1 : (offsetOf (by decide : 0 < 2) u₁).val ≠ (offsetOf (by decide : 0 < 2) e.piv).val :=
              fun h => h_off1 (Fin.ext h)
            have hne2 : (offsetOf (by decide : 0 < 2) u₂).val ≠ (offsetOf (by decide : 0 < 2) e.piv).val :=
              fun h => h_off2 (Fin.ext h)
            exact Fin.ext (by omega)
          rw [← hrecon u₁, ← hrecon u₂, hblk, hoff_eq]
        have hle_I : hammingWeight v ≤ t := by
          calc hammingWeight v = (supp.image (blockOf (by decide : 0 < 2))).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ I.card := Finset.card_le_card fun i hi => by
                obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
                exact hno u (Finset.mem_filter.mp hu).2
            _ = t := hIcard
        have hge := hmin v hv_span hv_ne
        omega
      obtain ⟨v₀, hv₀_ne, hi₀_not⟩ := hex_fresh
      let a := zmodToVec v
      have hav₀ : a v₀ = true := by
        dsimp only [a, zmodToVec]
        generalize v v₀ = z at hv₀_ne ⊢; fin_cases z
        · exact absurd rfl hv₀_ne
        · rfl
      let eNew : TriEq (n * 2) := ⟨v₀, vecXor a (vecUnit (n * 2) v₀), f2Dot a z₀⟩
      have hv₀_not_E : ∀ e ∈ E, v₀ ≠ e.piv := fun e he heq =>
        hi₀_not (heq ▸ hEblk e he)
      refine ⟨eNew :: E, insert (blockOf (by decide : 0 < 2) v₀) I,
        by simp [hElen], by rw [Finset.card_insert_of_notMem hi₀_not, hIcard], ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨hV, by simp [eNew, vecXor, vecUnit, hav₀], fun e' he' => ⟨hv₀_not_E e' he', ?_⟩⟩
        have h0 : a e'.piv = false := by
          dsimp only [a, zmodToVec]; rw [hv_piv0 e' he']; decide
        simp [eNew, vecXor, vecUnit, h0, (hv₀_not_E e' he').symm]
      · intro e he
        rcases List.mem_cons.mp he with rfl | hmem
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hEblk e hmem)
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hiI
        · exact ⟨eNew, List.mem_cons_self, rfl⟩
        · obtain ⟨e, he, hb⟩ := hIcov i hiI; exact ⟨e, List.mem_cons_of_mem _ he, hb⟩
      · intro e₁ he₁ e₂ he₂ hb
        rcases List.mem_cons.mp he₁ with rfl | h1
        · rcases List.mem_cons.mp he₂ with rfl | h2
          · rfl
          · exact absurd (hb ▸ hEblk e₂ h2) hi₀_not
        · rcases List.mem_cons.mp he₂ with rfl | h2
          · exact absurd (hb.symm ▸ hEblk e₁ h1) hi₀_not
          · exact hblk_inj e₁ h1 e₂ h2 hb
      · intro e he
        rcases List.mem_cons.mp he with rfl | hmem
        · have hcancel : vecXor (vecUnit (n * 2) v₀) (vecXor a (vecUnit (n * 2) v₀)) = a := by
            funext u; dsimp only [vecXor]; cases vecUnit (n * 2) v₀ u <;> cases a u <;> rfl
          refine ⟨by dsimp only [eNew]; rw [hcancel, vecZMod_zmodToVec]; exact hv_span, ?_⟩
          dsimp only [TriEq.sat, eNew]
          rw [f2Dot_xor_left, f2Dot_unit_left]
          cases f2Dot a z₀ <;> cases z₀ v₀ <;> rfl
        · exact hErow e hmem

/-- Arithmetic check for `[AFS24-E2]` in Lemma 5.8: for every `k'' ≥ 1`,
`2 * (k'' - 1)² + 2 * (k'' - 1) ≤ 2 * (k'')²`. -/
theorem afs24_e2_lemma5_8_arith {k'' : Nat} (hk : 1 ≤ k'') :
    2 * (k'' - 1) ^ 2 + 2 * (k'' - 1) ≤ 2 * k'' ^ 2 := by
  cases k'' with
  | zero => omega
  | succ m =>
      have h1 : 2 * m ^ 2 + 2 * m ≤ 2 * (m + 1) ^ 2 := by nlinarith
      simpa using h1

/-- **Repaired Lemma 5.8 (`afs24_lemma5_8_or_minWeight_ub`, `[AFS24-E2]`):**
If `f' ⋄ OR` has a parity certificate `C'` of length `≤ k'` certifying `b` and a parity
certificate `C''` of length `≤ k''` certifying `!b`, then `¬ HasMinWeightGE C' (k' + 2 * k'' ^ 2 + 1)`.
(At `k'' = 1`, `HasMinWeightGE C'' 1` holds unconditionally and Lemma 5.7 yields an immediate
contradiction on `f'(1, …, 1)`; for `k'' ≥ 2`, fixing at most `2 * (k'' - 1)` variables preserves
`C'` and drops `C''` rank by `1`.) -/
theorem afs24_lemma5_8_or_minWeight_ub :
    ∀ (k'' n k' : Nat) (f : Assignment n → Bool) (b : Bool)
      (z' z'' : Assignment (n * 2)) (C' C'' : ParitySystem (n * 2)),
      C'.length ≤ k' → C''.length ≤ k'' →
      IsParityCert (blockCompose f or2Gadget) z' C' →
      IsParityCert (blockCompose f or2Gadget) z'' C'' →
      blockCompose f or2Gadget z' = b →
      blockCompose f or2Gadget z'' = !b →
      ¬ HasMinWeightGE C' (k' + 2 * k'' ^ 2 + 1) := by
  classical
  intro k''
  induction k'' with
  | zero =>
      intro n k' f b z' z'' C' C'' _ hlen'' hcert' hcert'' hval' hval'' _
      have hnil : C'' = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen'')
      have hsat : C''.sat z' := by rw [hnil]; intro _ h; cases h
      have heq := hcert''.2 z' hsat
      rw [hval', hval''] at heq; cases b <;> cases heq
  | succ m ih =>
      intro n k' f b z' z'' C' C'' hlen' hlen'' hcert' hcert'' hval' hval'' hmin'
      -- Step 1: By Lemma 5.7 applied to `C'`, `f (1, …, 1) = b`.
      have hmin'_rk : HasMinWeightGE C' C'.rank := fun v hv hne =>
        (C'.rank_le_length.trans (hlen'.trans (by omega))).trans (hmin' v hv hne)
      obtain ⟨I', _, hI'⟩ := afs24_lemma5_7_or_high_minweight_all_ones hcert'.1 hmin'_rk
      obtain ⟨z1, hz1_sat, hz1_or⟩ := hI' (fun _ => true) (fun _ _ => rfl)
      have hf1_b : f (fun _ => true) = b := by
        have := hcert'.2 z1 hz1_sat
        dsimp only [blockCompose] at this; rw [hz1_or] at this; exact this.trans hval'
      -- Step 2: Check whether `HasMinWeightGE C'' (m + 1)` holds (always true when `m = 0`!).
      by_cases hmin'' : HasMinWeightGE C'' (m + 1)
      · have hmin''_rk : HasMinWeightGE C'' C''.rank := fun v hv hne =>
          (C''.rank_le_length.trans hlen'').trans (hmin'' v hv hne)
        obtain ⟨I'', _, hI''⟩ := afs24_lemma5_7_or_high_minweight_all_ones hcert''.1 hmin''_rk
        obtain ⟨z2, hz2_sat, hz2_or⟩ := hI'' (fun _ => true) (fun _ _ => rfl)
        have hf1_nb : f (fun _ => true) = !b := by
          have := hcert''.2 z2 hz2_sat
          dsimp only [blockCompose] at this; rw [hz2_or] at this; exact this.trans hval''
        rw [hf1_b] at hf1_nb; cases b <;> cases hf1_nb
      · -- `¬ HasMinWeightGE C'' (m + 1)` forces `1 ≤ m` and a nonzero `v ∈ rowSpan C''` with `wt ≤ m`.
        unfold HasMinWeightGE at hmin''; push Not at hmin''
        obtain ⟨v, hv_span, hv_ne, hv_wt⟩ := hmin''
        let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
          ∃ j : Fin 2, v (blockIdx 2 i j) ≠ 0
        have hT_le : T.card ≤ m := by
          have hT_wt : T.card ≤ hammingWeight v := by
            let pick : Fin n → Fin (n * 2) := fun i =>
              if h : ∃ j : Fin 2, v (blockIdx 2 i j) ≠ 0 then blockIdx 2 i (Classical.choose h)
              else ⟨0, by
                have hpos : 0 < hammingWeight v := by
                  have hnz : hammingWeight v ≠ 0 := fun h0 => hv_ne ((hammingWeight_eq_zero_iff v).mp h0)
                  omega
                obtain ⟨u, _⟩ := Finset.card_pos.mp hpos; exact Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt⟩
            have hinj : Set.InjOn pick T := fun i₁ hi₁ i₂ hi₂ heq => by
              have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
              dsimp only [pick] at heq; simp only [h1, h2, ↓reduceDIte] at heq
              exact (blockIdx_injective heq).1
            calc T.card = (T.image pick).card := (Finset.card_image_of_injOn hinj).symm
              _ ≤ hammingWeight v := Finset.card_le_card fun u hu => by
                  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
                  have h1 := (Finset.mem_filter.mp hi).2
                  dsimp only [pick]; simp only [h1, ↓reduceDIte]
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.choose_spec h1⟩
          omega
        let U : Finset (Fin n) := Finset.univ \ T
        let n₁ := U.card
        let eU_eq : Fin n₁ ≃ U := (Fintype.equivFinOfCardEq (by simp [n₁])).symm
        let eU : Fin n₁ ↪ Fin n := ⟨fun i => (eU_eq i).1, fun a b h => eU_eq.injective (Subtype.ext h)⟩
        let fill := extractBlock z''
        let f₁ := restrictFn f or2Gadget eU fill
        -- Extend `C'` to agree with `z''` on all `2 * T.card ≤ 2 * m` coordinates of blocks in `T`.
        let IT : Finset (Fin (n * 2)) := T.biUnion fun i =>
          {blockIdx 2 i ⟨0, by decide⟩, blockIdx 2 i ⟨1, by decide⟩}
        have hIT_card : IT.card ≤ 2 * m := by
          calc IT.card ≤ ∑ i ∈ T, ({blockIdx 2 i ⟨0, by decide⟩, blockIdx 2 i ⟨1, by decide⟩} :
                Finset (Fin (n * 2))).card := Finset.card_biUnion_le
            _ ≤ ∑ _i ∈ T, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
            _ = 2 * T.card := by simp [Nat.mul_comm]
            _ ≤ 2 * m := Nat.mul_le_mul_left 2 hT_le
        have hIT_lt : IT.card < k' + 2 * (m + 1) ^ 2 + 1 := by
          have : 2 * m < 2 * (m + 1) ^ 2 + 1 := by nlinarith
          omega
        obtain ⟨z'₁, hz'₁_sat, hz'₁_ag⟩ :=
          f2_extend_partial_sat_of_minWeight_gt hcert'.1 hmin' IT hIT_lt z''
        have hz'₁_ext : blockExtend eU fill (restrictVec eU z'₁) = z'₁ := by
          funext u
          obtain ⟨⟨i, j⟩, rfl⟩ := (blockEquiv n 2).surjective u
          change extractBlock (blockExtend eU fill (restrictVec eU z'₁)) i j = extractBlock z'₁ i j
          by_cases hex : ∃ i' : Fin n₁, eU i' = i
          · obtain ⟨i', rfl⟩ := hex
            rw [extractBlock_blockExtend_emb]; dsimp only [restrictVec]
            rw [extractBlock_assembleBlocks]
          · rw [extractBlock_blockExtend_not_mem eU fill _ hex]
            have hpT : i ∈ T := by
              by_contra hnotT
              have hpU : i ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotT⟩
              exact hex ⟨eU_eq.symm ⟨i, hpU⟩, by
                change (eU_eq (eU_eq.symm ⟨i, hpU⟩)).1 = i; rw [Equiv.apply_symm_apply]⟩
            have hmemIT : blockIdx 2 i j ∈ IT := by
              refine Finset.mem_biUnion.mpr ⟨i, hpT, ?_⟩
              rcases fin2_eq_zero_or_one j with rfl | rfl <;> simp
            exact (hz'₁_ag (blockIdx 2 i j) hmemIT).symm
        let C'₁ := restrictSystem eU fill C'
        have hC'₁_cert : IsParityCert (blockCompose f₁ or2Gadget) (restrictVec eU z'₁) C'₁ := by
          refine ⟨(restrictSystem_sat_iff eU fill C' _).mpr (by rw [hz'₁_ext]; exact hz'₁_sat),
            fun y hy => ?_⟩
          rw [blockCompose_restrictFn, blockCompose_restrictFn, hz'₁_ext]
          exact (hcert'.2 _ ((restrictSystem_sat_iff eU fill C' y).mp hy)).trans
            (hcert'.2 z'₁ hz'₁_sat).symm
        have hC'₁_val : blockCompose f₁ or2Gadget (restrictVec eU z'₁) = b := by
          rw [blockCompose_restrictFn, hz'₁_ext]; exact (hcert'.2 z'₁ hz'₁_sat).trans hval'
        -- Restrict `C''` along `eU` and extract an equivalent basis `B''₁` of length `≤ m`.
        let C''₁ := restrictSystem eU fill C''
        have hC''₁_cert : IsParityCert (blockCompose f₁ or2Gadget) (restrictVec eU z'') C''₁ := by
          refine ⟨(restrictSystem_sat_iff eU fill C'' _).mpr
              (by rw [blockExtend_restrictVec]; exact hcert''.1), fun y hy => ?_⟩
          rw [blockCompose_restrictFn, blockCompose_restrictFn, blockExtend_restrictVec]
          exact hcert''.2 _ ((restrictSystem_sat_iff eU fill C'' y).mp hy)
        have hC''₁_val : blockCompose f₁ or2Gadget (restrictVec eU z'') = !b := by
          rw [blockCompose_restrictFn, blockExtend_restrictVec]; exact hval''
        -- Show `C''₁.rank ≤ m` via the kernel element `v` of block projection.
        let rLin : (Fin (n * 2) → ZMod 2) →ₗ[ZMod 2] (Fin (n₁ * 2) → ZMod 2) :=
          { toFun := fun w u => w (blockIdx 2 (eU ((blockEquiv n₁ 2).symm u).1) ((blockEquiv n₁ 2).symm u).2)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hrLin_zmod : ∀ a : Assignment (n * 2), rLin (vecZMod a) = vecZMod (restrictVec eU a) :=
          fun _ => rfl
        have hspan_map : ∀ S : ParitySystem (n * 2),
            rowSpan (restrictSystem eU fill S) = (rowSpan S).map rLin := by
          intro S; apply le_antisymm
          · refine Submodule.span_le.mpr ?_
            rintro w ⟨i, rfl⟩
            let Sr := restrictSystem eU fill S
            have hi : i.val < S.length := by simpa [restrictSystem] using i.isLt
            have hget : (Sr[i.val]'(i.isLt)).1 = restrictVec eU (S[i.val]'hi).1 := by
              simp [Sr, restrictSystem, restrictEq]
            dsimp only
            change vecZMod (Sr[i.val]'(i.isLt)).1 ∈ _
            rw [hget, ← hrLin_zmod]
            exact ⟨vecZMod (S[i.val]'hi).1, mem_rowSpan_of_mem (List.getElem_mem hi), rfl⟩
          · rintro _ ⟨w, hw, rfl⟩
            obtain ⟨c, rfl⟩ := (mem_rowSpan_iff_exists_comb S w).mp hw
            rw [map_sum]
            refine Submodule.sum_mem _ fun i _ => ?_
            rw [map_smul, hrLin_zmod]
            exact Submodule.smul_mem _ _ (mem_rowSpan_of_mem
              (List.mem_map.mpr ⟨S[i.val], List.getElem_mem i.isLt, rfl⟩))
        have hv_ker : rLin v = 0 := by
          funext u; dsimp only [rLin]
          have hnotT : eU ((blockEquiv n₁ 2).symm u).1 ∉ T := (Finset.mem_sdiff.mp (eU_eq _).2).2
          by_contra hne
          exact hnotT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hne⟩)
        let φ : rowSpan C'' →ₗ[ZMod 2] (Fin (n₁ * 2) → ZMod 2) := rLin.domRestrict (rowSpan C'')
        have hker_pos : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker φ) := by
          have hne_bot : LinearMap.ker φ ≠ ⊥ := fun hbot => by
            have hmem : (⟨v, hv_span⟩ : rowSpan C'') ∈ LinearMap.ker φ := hv_ker
            rw [hbot, Submodule.mem_bot] at hmem; exact hv_ne (congrArg Subtype.val hmem)
          exact Nat.pos_of_ne_zero fun h0 => hne_bot (Submodule.finrank_eq_zero.mp h0)
        have hC''₁_rank : C''₁.rank ≤ m := by
          have hrn := LinearMap.finrank_range_add_finrank_ker φ
          have hrg : LinearMap.range φ = rowSpan C''₁ := by
            rw [hspan_map C'']; ext w; simp [φ]
          dsimp only [ParitySystem.rank]; rw [← hrg]
          have hle'' := C''.rank_le_length.trans hlen''
          change Module.finrank (ZMod 2) (rowSpan C'') ≤ m + 1 at hle''
          omega
        obtain ⟨B''₁, hB''₁_len, _, hB''₁_sat⟩ := C''₁.exists_equiv_basis hC''₁_cert.1
        have hB''₁_cert : IsParityCert (blockCompose f₁ or2Gadget) (restrictVec eU z'') B''₁ :=
          ⟨(hB''₁_sat _).mpr hC''₁_cert.1, fun y hy => hC''₁_cert.2 y ((hB''₁_sat y).mp hy)⟩
        -- Minimum weight of `C'₁` drops by at most `IT.card ≤ 2 * m`, so still `≥ k' + 2 * m² + 1`.
        have hmin'₁ : HasMinWeightGE C'₁ (k' + 2 * m ^ 2 + 1) := by
          intro w₁ hw₁ hw₁_ne
          rw [hspan_map C'] at hw₁
          obtain ⟨w, hw_span, rfl⟩ := hw₁
          have hw_ne : w ≠ 0 := fun h => hw₁_ne (by rw [h, map_zero])
          have hw_wt := hmin' w hw_span hw_ne
          -- Every nonzero coordinate of `w` outside `IT` appears in `rLin w`.
          let embCoord : Fin (n₁ * 2) → Fin (n * 2) := fun u =>
            blockIdx 2 (eU ((blockEquiv n₁ 2).symm u).1) ((blockEquiv n₁ 2).symm u).2
          have hemb_inj : Function.Injective embCoord := by
            intro u₁ u₂ heq
            have h1 := blockIdx_injective heq
            have hfst : ((blockEquiv n₁ 2).symm u₁).1 = ((blockEquiv n₁ 2).symm u₂).1 :=
              eU.injective h1.1
            exact (blockEquiv n₁ 2).symm.injective (Prod.ext hfst h1.2)
          have hsub_supp : (Finset.univ.filter fun u : Fin (n * 2) => w u ≠ 0) ⊆
              ((Finset.univ.filter fun u' : Fin (n₁ * 2) => rLin w u' ≠ 0).image embCoord) ∪ IT := by
            intro u hu
            have hwu : w u ≠ 0 := (Finset.mem_filter.mp hu).2
            rw [Finset.mem_union]
            let p := (blockEquiv n 2).symm u
            have hpu : blockIdx 2 p.1 p.2 = u := (blockEquiv n 2).apply_symm_apply u
            by_cases hpT : p.1 ∈ T
            · right
              refine Finset.mem_biUnion.mpr ⟨p.1, hpT, ?_⟩
              rw [← hpu]
              rcases fin2_eq_zero_or_one p.2 with hj0 | hj1
              · rw [hj0]; simp
              · rw [hj1]; simp
            · left
              have hpU : p.1 ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpT⟩
              let i₁ : Fin n₁ := eU_eq.symm ⟨p.1, hpU⟩
              have hi₁ : eU i₁ = p.1 := by
                change (eU_eq (eU_eq.symm ⟨p.1, hpU⟩)).1 = p.1; rw [Equiv.apply_symm_apply]
              let u' : Fin (n₁ * 2) := blockIdx 2 i₁ p.2
              refine Finset.mem_image.mpr ⟨u', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · change w (embCoord u') ≠ 0
                have hcu : embCoord u' = u := by
                  dsimp only [embCoord, u']
                  have hsym : (blockEquiv n₁ 2).symm (blockIdx 2 i₁ p.2) = (i₁, p.2) :=
                    (blockEquiv n₁ 2).symm_apply_apply (i₁, p.2)
                  rw [hsym, hi₁, hpu]
                rwa [hcu]
              · dsimp only [embCoord, u']
                have hsym : (blockEquiv n₁ 2).symm (blockIdx 2 i₁ p.2) = (i₁, p.2) :=
                  (blockEquiv n₁ 2).symm_apply_apply (i₁, p.2)
                rw [hsym, hi₁, hpu]
          have hcard_le : hammingWeight w ≤ hammingWeight (rLin w) + IT.card := by
            calc hammingWeight w
                ≤ (((Finset.univ.filter fun u' => rLin w u' ≠ 0).image embCoord) ∪ IT).card :=
                  Finset.card_le_card hsub_supp
              _ ≤ ((Finset.univ.filter fun u' => rLin w u' ≠ 0).image embCoord).card + IT.card :=
                  Finset.card_union_le _ _
              _ = hammingWeight (rLin w) + IT.card := by
                  rw [Finset.card_image_of_injective _ hemb_inj]; rfl
          have harith : 2 * m ^ 2 + 2 * m ≤ 2 * (m + 1) ^ 2 := by nlinarith
          omega
        exact ih n₁ k' f₁ b (restrictVec eU z'₁) (restrictVec eU z'') C'₁ B''₁
          (by simp [C'₁, restrictSystem]; exact hlen') (by omega)
          hC'₁_cert hB''₁_cert hC'₁_val hC''₁_val hmin'₁

/-- **Lemma 5.9 (`afs24_lemma5_9_or_min_weight`):** Specialization of Lemma 5.3 to `g = or2Gadget`. -/
theorem afs24_lemma5_9_or_min_weight {n k K : Nat} {f : Assignment n → Bool}
    {z : Assignment (n * 2)} {S : ParitySystem (n * 2)}
    (hSlen : S.length ≤ k) (hScert : IsParityCert (blockCompose f or2Gadget) z S)
    (hgt : k * K < certAt f (applyGadgetVec or2Gadget z)) :
    ∃ (n' k' : Nat) (emb : Fin n' ↪ Fin n) (S' : ParitySystem (n' * 2)),
      n' ≤ n ∧ k' ≤ k ∧ S'.length = k' ∧
      IsParityCert (blockCompose (restrictFn f or2Gadget emb (extractBlock z)) or2Gadget)
        (restrictVec emb z) S' ∧
      HasMinWeightGE S' K ∧
      k' * K < certAt (restrictFn f or2Gadget emb (extractBlock z))
        (applyGadgetVec or2Gadget (restrictVec emb z)) :=
  afs24_lemma5_3_certAt_gt hSlen hScert hgt

/-- Restriction never increases `parityCert` of `blockCompose f g`. -/
theorem parityCert_restrictFn_le {n n' m : Nat} (f : Assignment n → Bool) (g : Assignment m → Bool)
    (emb : Fin n' ↪ Fin n) (fill : Fin n → Assignment m) :
    parityCert (blockCompose (restrictFn f g emb fill) g) ≤ parityCert (blockCompose f g) := by
  rw [parityCert_le_iff]
  intro z'
  let z := blockExtend emb fill z'
  obtain ⟨S, hSlen, hSsat, hSval⟩ := exists_parityCert_at (blockCompose f g) z
  refine ⟨restrictSystem emb fill S,
    by simp [restrictSystem]; exact hSlen.trans (parityCertAt_le_parityCert _ _),
    (restrictSystem_sat_iff emb fill S z').mpr hSsat, fun y' hy' => ?_⟩
  rw [blockCompose_restrictFn, blockCompose_restrictFn]
  exact hSval _ ((restrictSystem_sat_iff emb fill S y').mp hy')

/-- **Theorem 5.6 (`afs24_thm5_6_or_cert_cubic_lifting`):** For every Boolean function
`f : Assignment n → Bool`, letting `k = parityCert (f ⋄ OR)`, we have
`cert f ≤ k * (k + 2 * k ^ 2 + 1)` (`C(f) = O(C_⊕(f ⋄ OR)³)`). -/
theorem afs24_thm5_6_or_cert_cubic_lifting {n : Nat} (f : Assignment n → Bool) :
    let k := parityCert (blockCompose f or2Gadget)
    cert f ≤ k * (k + 2 * k ^ 2 + 1) := by
  dsimp only
  set k := parityCert (blockCompose f or2Gadget)
  set K := k + 2 * k ^ 2 + 1
  by_contra hlt
  have hgt : k * K < cert f := by omega
  obtain ⟨x, hx⟩ := exists_certAt_eq_cert f
  let z : Assignment (n * 2) := assembleBlocks fun i _ => x i
  have hgx : applyGadgetVec or2Gadget z = x := funext fun i => by
    dsimp only [applyGadgetVec, z, or2Gadget]; rw [extractBlock_assembleBlocks]
    cases x i <;> decide
  obtain ⟨S, hSlen, hScert⟩ := exists_parityCert_at (blockCompose f or2Gadget) z
  have hSlen' : S.length ≤ k := hSlen.trans (parityCertAt_le_parityCert _ _)
  obtain ⟨n', k', emb, S', _, hk'le, hS'len, hS'cert, hS'min, hcert'_gt⟩ :=
    afs24_lemma5_9_or_min_weight hSlen' hScert (by rw [hgx, hx]; exact hgt)
  let f' := restrictFn f or2Gadget emb (extractBlock z)
  let z' := restrictVec emb z
  let b := blockCompose f' or2Gadget z'
  -- `0 < certAt f' (OR(z'))`, so `f'` is non-constant and attains `!b`.
  have hex_opp : ∃ x'' : Assignment n', f' x'' = !b := by
    by_contra hno; push Not at hno
    have hIc : IsCertificate f' (applyGadgetVec or2Gadget z') ∅ := fun y _ => by
      have hne := hno y
      cases hfy : f' y <;> cases hb : b <;> simp_all [b, blockCompose]
    have hcert0 : certAt f' (applyGadgetVec or2Gadget z') ≤ 0 := by
      simpa using certAt_le_of_isCertificate hIc
    dsimp only [f', z'] at hcert0
    omega
  obtain ⟨x'', hx''⟩ := hex_opp
  let z'' : Assignment (n' * 2) := assembleBlocks fun i _ => x'' i
  have hgx'' : applyGadgetVec or2Gadget z'' = x'' := funext fun i => by
    dsimp only [applyGadgetVec, z'', or2Gadget]; rw [extractBlock_assembleBlocks]
    cases x'' i <;> decide
  have hz''_val : blockCompose f' or2Gadget z'' = !b := by
    dsimp only [blockCompose]; rw [hgx'']; exact hx''
  obtain ⟨S'', hS''len, hS''cert⟩ := exists_parityCert_at (blockCompose f' or2Gadget) z''
  have hS''len' : S''.length ≤ k :=
    hS''len.trans ((parityCertAt_le_parityCert _ _).trans (parityCert_restrictFn_le f or2Gadget emb _))
  have hmin'_sub : HasMinWeightGE S' (k' + 2 * k ^ 2 + 1) := fun v hv hne =>
    (by omega : k' + 2 * k ^ 2 + 1 ≤ K).trans (hS'min v hv hne)
  exact afs24_lemma5_8_or_minWeight_ub k n' k' f' b z' z'' S' S''
    (le_of_eq hS'len) hS''len' hS'cert hS''cert rfl hz''_val hmin'_sub

/-- Dual of Theorem 5.6 for `and2Gadget` via De Morgan duality (`f ⋄ AND = f_dual ⋄ OR`). -/
theorem afs24_thm5_6_and_cert_cubic_lifting {n : Nat} (f : Assignment n → Bool) :
    let k := parityCert (blockCompose f and2Gadget)
    cert f ≤ k * (k + 2 * k ^ 2 + 1) := by
  let fDual : Assignment n → Bool := fun x => f fun i => !(x i)
  have hcert_eq : cert f = cert fDual := by
    have hdir : ∀ (g₁ g₂ : Assignment n → Bool), (∀ x, g₁ x = g₂ fun i => !(x i)) → cert g₁ ≤ cert g₂ := by
      intro g₁ g₂ heq
      obtain ⟨x, hx⟩ := exists_certAt_eq_cert g₁
      rw [← hx]
      let x' : Assignment n := fun i => !(x i)
      obtain ⟨I, hIcert, hIcard⟩ := exists_cert_card_eq_certAt g₂ x'
      have hIc : IsCertificate g₁ x I := fun y hy => by
        rw [heq y, heq x]
        exact hIcert (fun i => !(y i)) fun i hi => by simp [x', hy i hi]
      exact (certAt_le_of_isCertificate hIc).trans (hIcard.trans (certAt_le_cert g₂ x'))
    exact le_antisymm (hdir f fDual fun x => by simp [fDual]) (hdir fDual f fun _ => rfl)
  have hpc_eq : parityCert (blockCompose fDual or2Gadget) ≤ parityCert (blockCompose f and2Gadget) := by
    have hA : AffineProjTo and2Gadget (fun w => !(or2Gadget w)) :=
      ⟨⟨fun j => vecUnit 2 j, fun _ => true⟩, fun w => by
        dsimp only [and2Gadget, or2Gadget, AffineMap.eval]
        simp only [f2Dot_unit_left]
        cases w ⟨0, by decide⟩ <;> cases w ⟨1, by decide⟩ <;> decide⟩
    have hcomp : blockCompose fDual or2Gadget = blockCompose f (fun w => !(or2Gadget w)) := by
      funext z; rfl
    rw [hcomp]
    exact parityCert_pullback_affineProj hA
  have hmain := afs24_thm5_6_or_cert_cubic_lifting fDual
  dsimp only at hmain ⊢
  rw [hcert_eq]
  exact hmain.trans (Nat.mul_le_mul hpc_eq (by nlinarith))

/-! ## Section 3: Gadget Classification & `PDT` Trichotomy (Lemma 5.13, Theorem 5.14) -/

/-- A gadget `g` is a conjunction of affine forms iff `g w = true ↔ S.sat w` for some `S`. -/
def IsAffineConj {m : Nat} (g : Assignment m → Bool) : Prop :=
  ∃ S : ParitySystem m, ∀ w : Assignment m, g w = true ↔ S.sat w

/-- A gadget `g` is a disjunction of affine forms iff `g w = false ↔ S.sat w` for some `S`. -/
def IsAffineDisj {m : Nat} (g : Assignment m → Bool) : Prop :=
  ∃ S : ParitySystem m, ∀ w : Assignment m, g w = false ↔ S.sat w

/-- A gadget `g` is an affine linear form `g w = ⟨a, w⟩ ⊕ b`. -/
def IsAffineFn {m : Nat} (g : Assignment m → Bool) : Prop :=
  ∃ (a : Assignment m) (b : Bool), ∀ w : Assignment m, g w = xor (f2Dot a w) b

/-- If `g` does not affine project to `or2Gadget`, then `g` is a conjunction of affine forms. -/
theorem isAffineConj_of_not_proj_or {m : Nat} {g : Assignment m → Bool}
    (hnot : ¬ AffineProjTo g or2Gadget) : IsAffineConj g := by
  have hclosed : ∀ x y z : Assignment m,
      g x = true → g y = true → g z = true → g (vecXor (vecXor x y) z) = true := by
    intro x y z hx hy hz
    by_contra hnf
    have hf : g (vecXor (vecXor x y) z) = false := Bool.eq_false_iff.mpr hnf
    apply hnot
    -- Build `h(a, b) = g((x ⊕ y ⊕ z) ⊕ a(x ⊕ y) ⊕ b(x ⊕ z))`!
    let A : AffineMap 2 m :=
      { lin := fun j => fun i =>
          if i.val = 0 then xor (x j) (y j) else xor (x j) (z j)
        bias := fun j => xor (xor (x j) (y j)) (z j) }
    refine ⟨A, fun w => ?_⟩
    have hdot : ∀ j : Fin m, f2Dot (A.lin j) w =
        xor (w ⟨0, by decide⟩ && xor (x j) (y j)) (w ⟨1, by decide⟩ && xor (x j) (z j)) := by
      intro j
      have hdecomp : A.lin j = vecXor
          (if xor (x j) (y j) then vecUnit 2 ⟨0, by decide⟩ else vecZero 2)
          (if xor (x j) (z j) then vecUnit 2 ⟨1, by decide⟩ else vecZero 2) := by
        funext i
        rcases fin2_eq_zero_or_one i with rfl | rfl <;>
          (dsimp only [A, vecXor, vecUnit, vecZero]; cases xor (x j) (y j) <;> cases xor (x j) (z j) <;> rfl)
      rw [hdecomp, f2Dot_xor_left]
      cases xor (x j) (y j) <;> cases xor (x j) (z j) <;>
        simp [f2Dot_zero_left, f2Dot_unit_left]
    have hev : ∀ (b0 b1 : Bool),
        w ⟨0, by decide⟩ = b0 → w ⟨1, by decide⟩ = b1 →
        A.eval w = if b0 && b1 then x else if b0 then z else if b1 then y else vecXor (vecXor x y) z := by
      intro b0 b1 hb0 hb1; funext j
      dsimp only [AffineMap.eval]; rw [hdot j, hb0, hb1]
      cases b0 <;> cases b1 <;>
        simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, A, vecXor] <;>
        cases x j <;> cases y j <;> cases z j <;> rfl
    dsimp only [or2Gadget]
    cases h0 : w ⟨0, by decide⟩ <;> cases h1 : w ⟨1, by decide⟩ <;>
      (rw [hev _ _ h0 h1]; simp [hx, hy, hz, hf])
  rcases afs24_prop5_12_chen09_affine_subspace g hclosed with hall | ⟨S, hS⟩
  · refine ⟨[(vecZero m, true)], fun w => ?_⟩
    simp only [hall w, Bool.false_eq_true, false_iff]
    intro hsat; have h1 := hsat _ List.mem_cons_self; simp [f2Dot_zero_left] at h1
  · exact ⟨S, hS⟩

/-- If `g` does not affine project to `and2Gadget`, then `g` is a disjunction of affine forms. -/
theorem isAffineDisj_of_not_proj_and {m : Nat} {g : Assignment m → Bool}
    (hnot : ¬ AffineProjTo g and2Gadget) : IsAffineDisj g := by
  have hnot_neg : ¬ AffineProjTo (fun w => !(g w)) or2Gadget := by
    rintro ⟨A, hA⟩
    apply hnot
    -- `!(g (A (¬a, ¬b))) = (¬a) ∨ (¬b) = !(a ∧ b)` → `g (A (¬a, ¬b)) = a ∧ b`!
    let A' : AffineMap 2 m :=
      ⟨A.lin, fun j => xor (A.bias j) (f2Dot (A.lin j) (fun _ => true))⟩
    refine ⟨A', fun w => ?_⟩
    have hshift : ∀ j, xor (f2Dot (A.lin j) w) (xor (A.bias j) (f2Dot (A.lin j) (fun _ => true))) =
        xor (f2Dot (A.lin j) (fun i => !(w i))) (A.bias j) := by
      intro j
      have hneg : (fun i : Fin 2 => !(w i)) = vecXor w (fun _ => true) := by
        funext i; dsimp only [vecXor]; cases w i <;> rfl
      rw [hneg, f2Dot_xor_right]
      cases f2Dot (A.lin j) w <;> cases A.bias j <;> cases f2Dot (A.lin j) (fun _ => true) <;> rfl
    have hev : A'.eval w = A.eval (fun i => !(w i)) := funext hshift
    rw [hev]
    have h1 : (!(g (A.eval fun i => !(w i)))) = or2Gadget (fun i => !(w i)) := hA (fun i => !(w i))
    have h2 := congrArg Bool.not h1
    rw [Bool.not_not] at h2
    rw [h2]
    dsimp only [or2Gadget, and2Gadget]
    cases w ⟨0, by decide⟩ <;> cases w ⟨1, by decide⟩ <;> rfl
  obtain ⟨S, hS⟩ := isAffineConj_of_not_proj_or hnot_neg
  refine ⟨S, fun w => ?_⟩
  have h := hS w; dsimp only at h
  rw [← h]; cases g w <;> decide

/-- **Lemma 5.13 (`afs24_lemma5_13_not_andOr_conj_or_disj_affine`):** Every gadget `g` that is
not `AND/OR` is either a conjunction of affine forms or a disjunction of affine forms. -/
theorem afs24_lemma5_13_not_andOr_conj_or_disj_affine {m : Nat} (g : Assignment m → Bool)
    (hnot : ¬ IsAndOrGadget g) : IsAffineConj g ∨ IsAffineDisj g := by
  by_cases hor : AffineProjTo g or2Gadget
  · right; exact isAffineDisj_of_not_proj_and fun hand => hnot ⟨hand, hor⟩
  · left; exact isAffineConj_of_not_proj_or hor

-- Given a basis `b : Fin r → rowSpan S₁` and a basepoint `w₁`, there exists `y` matching `w₁` on
-- every basis parity except `idx`, where it flips the parity bit.
private theorem basis_flip_sat {m r : Nat} {S₁ : ParitySystem m}
    (b : Module.Basis (Fin r) (ZMod 2) (rowSpan S₁)) (w₁ : Assignment m) (idx : Fin r) :
    ∃ y : Assignment m, ∀ t : Fin r,
      f2Dot (zmodToVec (b t).1) y =
        if t = idx then !(f2Dot (zmodToVec (b t).1) w₁) else f2Dot (zmodToVec (b t).1) w₁ := by
  let fEq : Fin r → ParityEq m := fun t =>
    (zmodToVec (b t).1,
      if t = idx then !(f2Dot (zmodToVec (b t).1) w₁) else f2Dot (zmodToVec (b t).1) w₁)
  let sys : ParitySystem m := (List.finRange r).map fEq
  have hsys_len : sys.length = r := by simp [sys]
  have hsat : ∃ y : Assignment m, sys.sat y := by
    rw [f2_system_sat_iff]
    intro c hc
    let eFin : Fin r ≃ Fin sys.length := finCongr hsys_len.symm
    let c' : Fin r → ZMod 2 := fun t => c (eFin t)
    have hget : ∀ (k : Nat) (hk : k < sys.length) (hkr : k < r),
        sys[k]'hk = fEq ⟨k, hkr⟩ := fun k hk hkr => by
      simp only [sys, List.getElem_map, List.getElem_finRange]; rfl
    have hc0 : ∀ t : Fin r, c' t = 0 := by
      have hli := b.linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      have hcomb : ∑ t : Fin r, c' t • b t = 0 := by
        apply Subtype.ext
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero]
        rw [← hc, ← Equiv.sum_comp eFin fun s => c s • vecZMod sys[s.val].1]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hgt := congrArg Prod.fst (hget (eFin t).val (eFin t).isLt t.isLt)
        have hft : (⟨(eFin t).val, t.isLt⟩ : Fin r) = t := Fin.ext rfl
        rw [hft] at hgt
        change c' t • (b t).1 = c' t • vecZMod (sys[(eFin t).val]'(eFin t).isLt).1
        rw [hgt]; dsimp only [fEq]; rw [vecZMod_zmodToVec]
      exact hli c' hcomb
    rw [← Equiv.sum_comp eFin]
    refine Finset.sum_eq_zero fun t _ => ?_
    change c' t * f2Bit (sys[(eFin t).val]'(eFin t).isLt).2 = 0
    rw [hc0 t, zero_mul]
  obtain ⟨y, hy⟩ := hsat
  exact ⟨y, fun t => hy (fEq t) (List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩)⟩

/-- A gadget that affine-projects to neither `OR` nor `AND` is constant or affine. -/
theorem isConst_or_isAffineFn_of_not_proj_or_and {m : Nat} {g : Assignment m → Bool}
    (hnoOr : ¬ AffineProjTo g or2Gadget) (hnoAnd : ¬ AffineProjTo g and2Gadget) :
    IsConst g ∨ IsAffineFn g := by
  classical
  rcases isConst_or_isNonConst g with hc | ⟨⟨w₀, hw₀⟩, ⟨w₁, hw₁⟩⟩
  · exact Or.inl hc
  · right
    obtain ⟨S₁, hS₁⟩ := isAffineConj_of_not_proj_or hnoOr
    obtain ⟨S₀, hS₀⟩ := isAffineDisj_of_not_proj_and hnoAnd
    generalize hr_def : Module.finrank (ZMod 2) (rowSpan S₁) = r
    have hb_ex : ∃ b : Module.Basis (Fin r) (ZMod 2) (rowSpan S₁), True := by
      subst hr_def; exact ⟨Module.finBasis (ZMod 2) (rowSpan S₁), trivial⟩
    obtain ⟨b, _⟩ := hb_ex
    have hr_pos : 1 ≤ r := by
      by_contra h0
      have hbot : rowSpan S₁ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have hsat : S₁.sat w₀ := fun e he => by
        have hmem : vecZMod e.1 ∈ rowSpan S₁ := mem_rowSpan_of_mem he
        rw [hbot, Submodule.mem_bot] at hmem
        have h1 := (f2Dot_eq_iff e.1 w₁ e.2).mp ((hS₁ w₁).mp hw₁ e he)
        rw [hmem, zero_dotProduct] at h1
        exact (f2Dot_eq_iff e.1 w₀ e.2).mpr (by rw [hmem, zero_dotProduct]; exact h1)
      have hw0t := (hS₁ w₀).mpr hsat
      rw [hw₀] at hw0t; cases hw0t
    have hr_le1 : r ≤ 1 := by
      by_contra hge2
      let i0 : Fin r := ⟨0, by omega⟩
      let i1 : Fin r := ⟨1, by omega⟩
      obtain ⟨y₁, hy₁⟩ := basis_flip_sat b w₁ i0
      obtain ⟨y₂, hy₂⟩ := basis_flip_sat b w₁ i1
      let y₃ := vecXor (vecXor y₁ y₂) w₁
      have hfalse_of_ne : ∀ (y : Assignment m) (t : Fin r),
          f2Dot (zmodToVec (b t).1) y ≠ f2Dot (zmodToVec (b t).1) w₁ → g y = false := by
        intro y t hne
        by_contra hnt
        have ht : g y = true := by cases h : g y <;> simp_all
        have hdot := dot_eq_of_mem_rowSpan ((hS₁ w₁).mp hw₁) ((hS₁ y).mp ht) (b t).2
        apply hne
        apply f2Bit_injective
        rw [← (f2Dot_eq_iff _ _ _).mp rfl, ← (f2Dot_eq_iff _ _ _).mp rfl, vecZMod_zmodToVec]
        exact hdot
      have hg1 : g y₁ = false := hfalse_of_ne y₁ i0 (by rw [hy₁ i0]; simp)
      have hg2 : g y₂ = false := hfalse_of_ne y₂ i1 (by rw [hy₂ i1]; simp)
      have hg3 : g y₃ = false := hfalse_of_ne y₃ i0 (by
        dsimp only [y₃]
        rw [f2Dot_xor_right, f2Dot_xor_right, hy₁ i0, hy₂ i0]
        have hne01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
        simp only [↓reduceIte, hne01]
        cases f2Dot (zmodToVec (b i0).1) w₁ <;> decide)
      have hw1_S0 : S₀.sat w₁ := fun e he => by
        have h1 := (hS₀ y₁).mp hg1 e he
        have h2 := (hS₀ y₂).mp hg2 e he
        have h3 := (hS₀ y₃).mp hg3 e he
        have heq : w₁ = vecXor (vecXor y₁ y₂) y₃ := by
          dsimp only [y₃]; funext j; dsimp only [vecXor]
          cases y₁ j <;> cases y₂ j <;> cases w₁ j <;> decide
        rw [heq, f2Dot_xor_right, f2Dot_xor_right, h1, h2, h3]
        cases e.2 <;> decide
      have hw1f := (hS₀ w₁).mpr hw1_S0
      rw [hw₁] at hw1f; cases hw1f
    -- Now `r = 1`, so `g w = true ↔ f2Dot a w = bit`, i.e., `g w = xor (f2Dot a w) (!bit)`.
    let a := zmodToVec (b ⟨0, by omega⟩).1
    let bit := f2Dot a w₁
    refine ⟨a, !bit, fun w => ?_⟩
    have hiff : g w = true ↔ f2Dot a w = bit := by
      rw [hS₁ w]
      constructor
      · intro hSw
        have hdot := dot_eq_of_mem_rowSpan ((hS₁ w₁).mp hw₁) hSw (b ⟨0, by omega⟩).2
        apply f2Bit_injective
        rw [← (f2Dot_eq_iff _ _ _).mp rfl, ← (f2Dot_eq_iff _ _ _).mp rfl]
        dsimp only [a]; rw [vecZMod_zmodToVec]; exact hdot
      · intro hfa e he
        have hmem : (⟨vecZMod e.1, mem_rowSpan_of_mem he⟩ : rowSpan S₁) ∈
            Submodule.span (ZMod 2) (Set.range b) := by rw [b.span_eq]; trivial
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem
        obtain ⟨c, hc⟩ := hmem
        have hveq : vecZMod e.1 = c ⟨0, by omega⟩ • (b ⟨0, by omega⟩).1 := by
          have hval : ∑ i : Fin r, (c i • b i).1 = vecZMod e.1 := by
            simpa [AddSubmonoidClass.coe_finsetSum] using congrArg Subtype.val hc
          rw [← hval, Finset.sum_eq_single (⟨0, by omega⟩ : Fin r)]
          · rfl
          · intro t _ hne; exact absurd (Fin.ext (by have := t.isLt; omega)) hne
          · intro hm; exact absurd (Finset.mem_univ _) hm
        apply (f2Dot_eq_iff _ _ _).mpr
        rw [hveq, smul_dotProduct]
        have hdot1 : (b ⟨0, by omega⟩).1 ⬝ᵥ vecZMod w = (b ⟨0, by omega⟩).1 ⬝ᵥ vecZMod w₁ := by
          have h1 := (f2Dot_eq_iff a w bit).mp hfa
          have h2 := (f2Dot_eq_iff a w₁ bit).mp rfl
          dsimp only [a] at h1 h2; rw [vecZMod_zmodToVec] at h1 h2; rw [h1, h2]
        rw [hdot1, ← smul_dotProduct, ← hveq]
        exact (f2Dot_eq_iff _ _ _).mp ((hS₁ w₁).mp hw₁ e he)
    cases hgw : g w <;> cases hdw : f2Dot a w <;> cases hbt : bit <;> simp_all

/-- Exact deterministic query complexity of `xorN n`: `detDepth (xorN n) = n`. -/
theorem detDepth_xorN (n : Nat) : detDepth (xorN n) = n := by
  apply le_antisymm (detDepth_le (PNP.DeterministicQueryLiftingCore.hasDTDepth_n _))
  have hcert : n ≤ cert (xorN n) := by
    obtain ⟨I, hIcert, hIcard⟩ := exists_cert_card_eq_certAt (xorN n) (vecZero n)
    have hall : I = Finset.univ := by
      ext v; simp only [Finset.mem_univ, iff_true]
      by_contra hvI
      have hy := hIcert (vecUnit n v) fun u hu => by
        have hne : u ≠ v := fun h => hvI (h ▸ hu)
        simp [vecUnit, vecZero, hne]
      have h0 : xorN n (vecZero n) = false := by
        dsimp only [xorN]
        have : ∀ L : List (Fin n), L.foldl (fun acc _ => xor acc false) false = false := by
          intro L; induction L with | nil => rfl | cons _ _ ih => exact ih
        exact this _
      have h1 : xorN n (vecUnit n v) = true := by
        -- `xorN n x = f2Dot (fun _ => true) x`.
        have haux : ∀ (L : List (Fin n)) (init : Bool), L.Nodup →
            L.foldl (fun acc i => xor acc (vecUnit n v i)) init =
              if v ∈ L then !init else init := by
          intro L
          induction L with
          | nil => intro init _; rfl
          | cons a as ih =>
              intro init hnd
              obtain ⟨ha_not, hnd'⟩ := List.nodup_cons.mp hnd
              dsimp only [List.foldl_cons]
              rw [ih _ hnd']
              by_cases hva : v = a
              · subst hva; simp [vecUnit, ha_not]
              · have hne : a ≠ v := Ne.symm hva
                simp [vecUnit, hne, hva]
        dsimp only [xorN]
        rw [haux (List.finRange n) false (List.nodup_finRange n)]
        simp [List.mem_finRange]
      rw [h0, h1] at hy; cases hy
    calc n = (Finset.univ : Finset (Fin n)).card := by simp
      _ = I.card := by rw [hall]
      _ ≤ certAt (xorN n) (vecZero n) := hIcard
      _ ≤ cert (xorN n) := certAt_le_cert _ _
  exact hcert.trans (cert_le_detDepth (xorN n))

/-- Caterpillar `ParityDT` testing a list of parity equations `(a, target)` with short-circuit
output `shortOut` and default fallback `fallOut`, having exact leaf count `L.length + 1`. -/
def parityChainDT {N : Nat} (shortOut fallOut : Bool) : ParitySystem N → ParityDT N Bool
  | [] => .leaf fallOut
  | (a, target) :: rest =>
      .branch a fun b => if b = target then .leaf shortOut else parityChainDT shortOut fallOut rest

/-- Leaf count of `parityChainDT` is `L.length + 1`. -/
theorem leaves_parityChainDT {N : Nat} (shortOut fallOut : Bool) :
    ∀ L : ParitySystem N, (parityChainDT shortOut fallOut L).leaves = L.length + 1
  | [] => rfl
  | (_, target) :: rest => by
      dsimp only [parityChainDT, ParityDT.leaves]
      have ih := leaves_parityChainDT shortOut fallOut rest
      cases target
      · simp only [ParityDT.leaves, ih, ↓reduceIte, Bool.true_eq_false, List.length_cons]; omega
      · simp only [ParityDT.leaves, ih, ↓reduceIte, Bool.false_eq_true, List.length_cons]

/-- Evaluation semantics of `parityChainDT`. -/
theorem eval_parityChainDT {N : Nat} (shortOut fallOut : Bool) :
    ∀ (L : ParitySystem N) (x : Assignment N),
      (parityChainDT shortOut fallOut L).eval x =
        if ∃ e ∈ L, f2Dot e.1 x = e.2 then shortOut else fallOut
  | [], _ => by simp [parityChainDT, ParityDT.eval]
  | (a, target) :: rest, x => by
      dsimp only [parityChainDT, ParityDT.eval]
      by_cases h : f2Dot a x = target
      · simp [h, ParityDT.eval]
      · simp only [h, ↓reduceIte, eval_parityChainDT shortOut fallOut rest x]
        by_cases hr : ∃ e ∈ rest, f2Dot e.1 x = e.2
        · simp [h, hr]
        · simp [h, hr]

/-- Lift a single-block vector `a : Assignment m` into block `i` of `Assignment (n * m)`. -/
private def embedBlockVec {n m : Nat} (i : Fin n) (a : Assignment m) : Assignment (n * m) :=
  assembleBlocks fun i' => if i' = i then a else vecZero m

private theorem f2Dot_embedBlockVec {n m : Nat} (i : Fin n) (a : Assignment m)
    (z : Assignment (n * m)) :
    f2Dot (embedBlockVec i a) z = f2Dot a (extractBlock z i) := by
  apply f2Bit_injective
  rw [← (f2Dot_eq_iff _ _ _).mp rfl, ← (f2Dot_eq_iff _ _ _).mp rfl]
  dsimp only [dotProduct]
  rw [← Equiv.sum_comp (blockEquiv n m), Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : embedBlockVec i a (blockIdx m i j) = a j := by
      change extractBlock (embedBlockVec i a) i j = a j
      dsimp only [embedBlockVec]; rw [extractBlock_assembleBlocks]; simp
    dsimp only [blockEquiv, Equiv.coe_fn_mk, vecZMod, extractBlock]; rw [h1]; rfl
  · intro i' _ hne
    refine Finset.sum_eq_zero fun j _ => ?_
    have h0 : embedBlockVec i a (blockIdx m i' j) = false := by
      change extractBlock (embedBlockVec i a) i' j = false
      dsimp only [embedBlockVec]; rw [extractBlock_assembleBlocks]; simp [hne, vecZero]
    simp [blockEquiv, vecZMod, h0]
  · intro hm; exact absurd (Finset.mem_univ i) hm

/-- **Theorem 5.14 (`afs24_thm5_14_pdt_trichotomy`, with Repaired Case 2 `DTSize_⊕`):**
For every Boolean gadget `g : Assignment m → Bool`, one of three cases holds:
1. (`IsConst g ∨ IsAffineFn g`): `xorN n` has `detDepth (xorN n) = n` while
   `pdtSize (xorN n ⋄ g) ≤ 2`.
2. (Non-constant, non-affine, non-`AND/OR`):
   - Lifting: for every `f`, `detDepth f ≤ (d * (d + 2 * d^2 + 1)) ^ 2` where `d = pdtDepth (f ⋄ g)`.
   - Linear `DTSize_⊕` separation: there exists `c_g : Nat` and a family `f_n` (`orN n` or `andN n`)
     with `detDepth (f_n) = n` and `pdtSize (f_n ⋄ g) ≤ c_g * n + 1`.
3. (`IsAndOrGadget g`): for every `f`, `2 ^ cert f ≤ pdtSize (f ⋄ g)`,
   `detDepth f ≤ (Nat.log 2 (pdtSize (f ⋄ g))) ^ 2`, and `cert f ≤ parityCert (f ⋄ g) ^ 2`. -/
theorem afs24_thm5_14_pdt_trichotomy {m : Nat} (g : Assignment m → Bool) :
    (∀ n : Nat, detDepth (xorN n) = n ∧ pdtSize (blockCompose (xorN n) g) ≤ 2) ∨
    ((∀ {n : Nat} (f : Assignment n → Bool),
        let d := pdtDepth (blockCompose f g)
        detDepth f ≤ (d * (d + 2 * d ^ 2 + 1)) ^ 2) ∧
     ∃ (c_g : Nat) (fn : ∀ n : Nat, Assignment n → Bool),
        ∀ n : Nat, detDepth (fn n) = n ∧ pdtSize (blockCompose (fn n) g) ≤ c_g * n + 1) ∨
    (∀ {n : Nat} (f : Assignment n → Bool),
      2 ^ cert f ≤ pdtSize (blockCompose f g) ∧
      detDepth f ≤ (Nat.log 2 (pdtSize (blockCompose f g))) ^ 2 ∧
      cert f ≤ parityCert (blockCompose f g) ^ 2) := by
  by_cases hao : IsAndOrGadget g
  · right; right
    intro n f
    have hsz : 2 ^ cert f ≤ pdtSize (blockCompose f g) := afs24_thm5_11_andOr_pdtSize_fn hao
    have hlog : cert f ≤ Nat.log 2 (pdtSize (blockCompose f g)) := by
      have hpos : 0 < pdtSize (blockCompose f g) := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hsz
      exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (Nat.ne_of_gt hpos)).mpr hsz
    have hdt : detDepth f ≤ (Nat.log 2 (pdtSize (blockCompose f g))) ^ 2 :=
      (detDepth_le_cert_sq f).trans (Nat.pow_le_pow_left hlog 2)
    have hpc : cert f ≤ parityCert (blockCompose f g) ^ 2 := by
      have h1 : 2 ^ cert f ≤ 2 ^ (parityCert (blockCompose f g) ^ 2) :=
        calc 2 ^ cert f ≤ pdtSize (blockCompose f g) := hsz
          _ ≤ 2 ^ pdtDepth (blockCompose f g) :=
              PNP.AFS24ParityDecisionTreeCore.pdtSize_le_two_pow_pdtDepth _
          _ ≤ 2 ^ (parityCert (blockCompose f g) ^ 2) :=
              Nat.pow_le_pow_right (by decide) (afs24_zs10_pdtDepth_le_parityCert_sq _)
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h1
    exact ⟨hsz, hdt, hpc⟩
  · by_cases hca : IsConst g ∨ IsAffineFn g
    · left
      intro n
      refine ⟨detDepth_xorN n, ?_⟩
      rcases hca with ⟨c, hc⟩ | ⟨a, b, hab⟩
      · -- Constant gadget: `xorN n ⋄ g` is constant, so `1`-leaf `ParityDT` suffices.
        refine pdtSize_le ⟨.leaf (xorN n (fun _ => c)), by simp [ParityDT.leaves], fun z => ?_⟩
        dsimp only [ParityDT.eval, blockCompose, applyGadgetVec]
        congr 1; funext i; exact (hc _).symm
      · -- Affine gadget `g w = ⟨a, w⟩ ⊕ b`: `xorN n (gⁿ z) = ⟨a^n, z⟩ ⊕ (n mod 2 ? b : false)`.
        let A : Assignment (n * m) := assembleBlocks fun _ => a
        let totalBias : Bool := if n % 2 = 1 then b else false
        have hxor_eval : ∀ z : Assignment (n * m),
            blockCompose (xorN n) g z = xor (f2Dot A z) totalBias := by
          intro z
          have hfold_init : ∀ (L : List (Fin n)) (u : Bool),
              L.foldl (fun acc i => xor acc (f2Dot a (extractBlock z i))) u =
              xor u (L.foldl (fun acc i => xor acc (f2Dot a (extractBlock z i))) false) := by
            intro L; induction L with
            | nil => intro u; simp
            | cons i rest ih =>
                intro u; simp only [List.foldl_cons]
                rw [ih (xor u _), ih (xor false _)]
                cases u <;> cases f2Dot a (extractBlock z i) <;>
                  cases rest.foldl (fun acc j => xor acc (f2Dot a (extractBlock z j))) false <;> rfl
          have hsum_xor : ∀ (L : List (Fin n)) (init : Bool),
              L.foldl (fun acc i => xor acc (xor (f2Dot a (extractBlock z i)) b)) init =
              xor init (xor (L.foldl (fun acc i => xor acc (f2Dot a (extractBlock z i))) false)
                (if L.length % 2 = 1 then b else false)) := by
            intro L; induction L with
            | nil => intro init; simp
            | cons i rest ih =>
                intro init
                simp only [List.foldl_cons, List.length_cons]
                rw [ih, hfold_init rest (xor false (f2Dot a (extractBlock z i)))]
                by_cases hodd : rest.length % 2 = 1
                · have hn : ¬ ((rest.length + 1) % 2 = 1) := by omega
                  simp only [hodd, hn, ↓reduceIte]
                  cases init <;> cases f2Dot a (extractBlock z i) <;> cases b <;>
                    cases rest.foldl (fun acc j => xor acc (f2Dot a (extractBlock z j))) false <;> rfl
                · have ho : (rest.length + 1) % 2 = 1 := by omega
                  simp only [hodd, ho, ↓reduceIte]
                  cases init <;> cases f2Dot a (extractBlock z i) <;> cases b <;>
                    cases rest.foldl (fun acc j => xor acc (f2Dot a (extractBlock z j))) false <;> rfl
          have hdotA : f2Dot A z =
              (List.finRange n).foldl (fun acc i => xor acc (f2Dot a (extractBlock z i))) false := by
            apply f2Bit_injective
            rw [← (f2Dot_eq_iff _ _ _).mp rfl]
            have hfold : ∀ (L : List (Fin n)) (init : Bool),
                f2Bit (L.foldl (fun acc i => xor acc (f2Dot a (extractBlock z i))) init) =
                  f2Bit init + (L.map fun i => vecZMod a ⬝ᵥ vecZMod (extractBlock z i)).sum := by
              intro L; induction L with
              | nil => intro init; simp
              | cons i rest ih =>
                  intro init
                  simp only [List.foldl_cons, List.map_cons, List.sum_cons]
                  rw [ih, f2Bit_xor, ← (f2Dot_eq_iff _ _ _).mp rfl]; ring
            rw [hfold (List.finRange n) false]
            have h0 : f2Bit false = 0 := rfl
            rw [h0, zero_add]
            have hsum_fin : ((List.finRange n).map fun i => vecZMod a ⬝ᵥ vecZMod (extractBlock z i)).sum =
                ∑ i : Fin n, vecZMod a ⬝ᵥ vecZMod (extractBlock z i) := by
              rw [← Fin.sum_univ_def]
            rw [hsum_fin]
            dsimp only [dotProduct]
            rw [← Equiv.sum_comp (blockEquiv n m), Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            have h1 : A (blockIdx m i j) = a j := by
              change extractBlock A i j = a j; dsimp only [A]; rw [extractBlock_assembleBlocks]
            dsimp only [blockEquiv, Equiv.coe_fn_mk, vecZMod, extractBlock]; rw [h1]; rfl
          dsimp only [blockCompose, xorN, applyGadgetVec]
          have heq_fn : (fun acc i => xor acc (g (extractBlock z i))) =
              (fun acc i => xor acc (xor (f2Dot a (extractBlock z i)) b)) := by
            funext acc i; rw [hab]
          rw [heq_fn, hsum_xor, Bool.false_xor, ← hdotA, List.length_finRange]
        refine pdtSize_le ⟨.branch A fun bit => .leaf (xor bit totalBias),
          by simp [ParityDT.leaves], fun z => ?_⟩
        dsimp only [ParityDT.eval]; rw [hxor_eval z]
    · right; left
      -- Neither `AND/OR` nor const/affine: so it affine-projects to exactly one of `OR` or `AND`!
      have hor_or_and : AffineProjTo g or2Gadget ∨ AffineProjTo g and2Gadget := by
        by_contra hneither; push Not at hneither
        exact hca (isConst_or_isAffineFn_of_not_proj_or_and hneither.1 hneither.2)
      refine ⟨?_, ?_⟩
      · intro n f
        have hcert_le : cert f ≤
            pdtDepth (blockCompose f g) *
              (pdtDepth (blockCompose f g) + 2 * pdtDepth (blockCompose f g) ^ 2 + 1) := by
          rcases hor_or_and with hor | hand
          · have h1 := afs24_thm5_6_or_cert_cubic_lifting f
            have h2 := (parityCert_pullback_affineProj hor (f := f)).trans (parityCert_le_pdtDepth _)
            exact h1.trans (Nat.mul_le_mul h2 (by nlinarith))
          · have h1 := afs24_thm5_6_and_cert_cubic_lifting f
            have h2 := (parityCert_pullback_affineProj hand (f := f)).trans (parityCert_le_pdtDepth _)
            exact h1.trans (Nat.mul_le_mul h2 (by nlinarith))
        exact (detDepth_le_cert_sq f).trans (Nat.pow_le_pow_left hcert_le 2)
      · rcases afs24_lemma5_13_not_andOr_conj_or_disj_affine g hao with ⟨S, hS⟩ | ⟨S, hS⟩
        · -- `g` is a conjunction of affine forms `S`: `andN n ⋄ g` fails iff some block violates some `e ∈ S`.
          refine ⟨S.length, andN, fun n => ⟨detDepth_andN n, ?_⟩⟩
          let L : ParitySystem (n * m) :=
            (List.finRange n).flatMap fun i => S.map fun e => (embedBlockVec i e.1, !(e.2))
          have hLlen : L.length = S.length * n := by
            have haux : ∀ (R : List (Fin n)),
                (R.flatMap fun i => S.map fun e => (embedBlockVec i e.1, !(e.2))).length =
                  S.length * R.length := by
              intro R; induction R with
              | nil => simp
              | cons a as ih =>
                  simp only [List.flatMap_cons, List.length_append, List.length_map,
                    List.length_cons, ih]; ring
            dsimp only [L]; rw [haux, List.length_finRange]
          refine pdtSize_le ⟨parityChainDT false true L,
            by rw [leaves_parityChainDT, hLlen], fun z => ?_⟩
          rw [eval_parityChainDT]
          have hiff : (∃ e ∈ L, f2Dot e.1 z = e.2) ↔ blockCompose (andN n) g z = false := by
            dsimp only [blockCompose, andN]
            rw [decide_eq_false_iff_not]; push Not
            dsimp only [applyGadgetVec]
            constructor
            · rintro ⟨e', he', hsat⟩
              obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp he'
              obtain ⟨e, heS, rfl⟩ := List.mem_map.mp hi
              rw [f2Dot_embedBlockVec] at hsat
              refine ⟨i, ?_⟩
              intro hgt
              have heq := (hS (extractBlock z i)).mp hgt e heS
              rw [heq] at hsat; cases he2 : e.2 <;> rw [he2] at hsat <;> cases hsat
            · rintro ⟨i, hgi⟩
              have hnot : ¬ S.sat (extractBlock z i) := fun hs => hgi ((hS _).mpr hs)
              unfold ParitySystem.sat at hnot; push Not at hnot
              obtain ⟨e, heS, hne⟩ := hnot
              refine ⟨(embedBlockVec i e.1, !(e.2)),
                List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨e, heS, rfl⟩⟩, ?_⟩
              rw [f2Dot_embedBlockVec]
              cases h1 : f2Dot e.1 (extractBlock z i) <;> cases h2 : e.2 <;> simp_all
          split_ifs with h
          · exact (hiff.mp h).symm
          · cases hfv : blockCompose (andN n) g z
            · exact absurd (hiff.mpr hfv) h
            · rfl
        · -- `g` is a disjunction of affine forms `S`: `orN n ⋄ g` holds iff some block violates some `e ∈ S`.
          refine ⟨S.length, orN, fun n => ⟨detDepth_orN n, ?_⟩⟩
          let L : ParitySystem (n * m) :=
            (List.finRange n).flatMap fun i => S.map fun e => (embedBlockVec i e.1, !(e.2))
          have hLlen : L.length = S.length * n := by
            have haux : ∀ (R : List (Fin n)),
                (R.flatMap fun i => S.map fun e => (embedBlockVec i e.1, !(e.2))).length =
                  S.length * R.length := by
              intro R; induction R with
              | nil => simp
              | cons a as ih =>
                  simp only [List.flatMap_cons, List.length_append, List.length_map,
                    List.length_cons, ih]; ring
            dsimp only [L]; rw [haux, List.length_finRange]
          refine pdtSize_le ⟨parityChainDT true false L,
            by rw [leaves_parityChainDT, hLlen], fun z => ?_⟩
          rw [eval_parityChainDT]
          have hiff : (∃ e ∈ L, f2Dot e.1 z = e.2) ↔ blockCompose (orN n) g z = true := by
            dsimp only [blockCompose, orN]
            rw [decide_eq_true_eq]
            dsimp only [applyGadgetVec]
            constructor
            · rintro ⟨e', he', hsat⟩
              obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp he'
              obtain ⟨e, heS, rfl⟩ := List.mem_map.mp hi
              rw [f2Dot_embedBlockVec] at hsat
              refine ⟨i, ?_⟩
              by_contra hnt
              have hgf : g (extractBlock z i) = false := Bool.eq_false_iff.mpr hnt
              have heq := (hS (extractBlock z i)).mp hgf e heS
              rw [heq] at hsat; cases he2 : e.2 <;> rw [he2] at hsat <;> cases hsat
            · rintro ⟨i, hgi⟩
              have hnot : ¬ S.sat (extractBlock z i) := fun hs => by
                have := (hS _).mpr hs; rw [hgi] at this; cases this
              unfold ParitySystem.sat at hnot; push Not at hnot
              obtain ⟨e, heS, hne⟩ := hnot
              refine ⟨(embedBlockVec i e.1, !(e.2)),
                List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨e, heS, rfl⟩⟩, ?_⟩
              rw [f2Dot_embedBlockVec]
              cases h1 : f2Dot e.1 (extractBlock z i) <;> cases h2 : e.2 <;> simp_all
          split_ifs with h
          · exact (hiff.mp h).symm
          · cases hfv : blockCompose (orN n) g z
            · rfl
            · exact absurd (hiff.mpr hfv) h

/-! ## Section 4: Section 5.6 — `[AFS24-E1]`, Lemma 5.17, Theorem 5.15, & Log-Rank Theorem 5.16 -/

/-- Exact `{±1}` multilinear formula for `or2Gadget` under `0 ↦ +1, 1 ↦ -1` (`walshSignF`):
`(-1)^{OR(w₀, w₁)} = (y₀ y₁ + y₀ + y₁ - 1) / 2`. -/
theorem walshSignF_or2Gadget_exact (w : Assignment 2) :
    walshSignF ℚ (or2Gadget w) =
      (walshSignF ℚ (w ⟨0, by decide⟩) * walshSignF ℚ (w ⟨1, by decide⟩) +
       walshSignF ℚ (w ⟨0, by decide⟩) + walshSignF ℚ (w ⟨1, by decide⟩) - 1) / 2 := by
  dsimp only [or2Gadget, walshSignF]
  cases w ⟨0, by decide⟩ <;> cases w ⟨1, by decide⟩ <;> norm_num

/-- **Erratum `[AFS24-E1]` Counterexample (`afs24_e1_paper_or_sign_bug`):**
Under the paper's `0 ↦ +1, 1 ↦ -1` sign convention (`walshSignF`), the printed formula
`(y₁ y₂ - y₁ - y₂ - 1) / 2` evaluates to `-1` at `(false, false)` instead of `+1`. -/
theorem afs24_e1_paper_or_sign_bug :
    let w : Assignment 2 := fun _ => false
    let y0 := walshSignF ℚ (w ⟨0, by decide⟩)
    let y1 := walshSignF ℚ (w ⟨1, by decide⟩)
    (y0 * y1 - y0 - y1 - 1) / 2 ≠ walshSignF ℚ (or2Gadget w) := by
  norm_num [or2Gadget, walshSignF]

/-- Support finset of a Boolean vector `S : Assignment n`. -/
private def suppFinset {n : Nat} (S : Assignment n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => S i = true

/-- Product form of `walshCharF`: `χ_S(x) = ∏_{i ∈ supp(S)} walshSignF F (x i)`. -/
private theorem walshCharF_eq_prod {F : Type} [CommRing F] {n : Nat} (S x : Assignment n) :
    walshCharF F S x = ∏ i ∈ suppFinset S, walshSignF F (x i) := by
  have haux : ∀ (L : List (Fin n)), L.Nodup →
      walshSignF F (decide ((∑ i ∈ L.toFinset, vecZMod S i * vecZMod x i) = 1)) =
      ∏ i ∈ L.toFinset.filter (fun i => S i = true), walshSignF F (x i) := by
    intro L; induction L with
    | nil => intro _; simp [walshSignF]
    | cons a as ih =>
        intro hnd
        obtain ⟨ha_not, hnd'⟩ := List.nodup_cons.mp hnd
        have ha_mem : a ∉ as.toFinset := by simpa using ha_not
        rw [List.toFinset_cons, Finset.sum_insert ha_mem, Finset.filter_insert]
        have hxor : ∀ u v : ZMod 2,
            walshSignF F (decide (u + v = 1)) =
              walshSignF F (decide (u = 1)) * walshSignF F (decide (v = 1)) := by
          intro u v
          have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
            fin_cases z
            · left; rfl
            · right; rfl
          have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          rcases h2 u with rfl | rfl <;> rcases h2 v with rfl | rfl <;>
            simp [walshSignF, h11]
        rw [hxor, ih hnd']
        cases hSa : S a
        · simp [vecZMod, hSa, walshSignF]
        · have ha_filt : a ∉ as.toFinset.filter (fun i => S i = true) := fun h =>
            ha_mem (Finset.mem_filter.mp h).1
          simp only [↓reduceIte]
          rw [Finset.prod_insert ha_filt]
          congr 1
          cases hx : x a
          · simp [vecZMod, hSa, hx, walshSignF]
          · simp [vecZMod, hSa, hx, walshSignF]
  have h1 := haux (List.finRange n) (List.nodup_finRange n)
  have hto : (List.finRange n).toFinset = Finset.univ := by ext i; simp
  rw [hto] at h1
  exact h1

/-- Relation between `walshCharF ℝ S x` and `fourierChar ℝ (suppFinset S) x`:
`walshCharF ℝ S x = (-1) ^ weight S * fourierChar ℝ (suppFinset S) x`. -/
private theorem walshCharF_real_eq_fourierChar {n : Nat} (S x : Assignment n) :
    walshCharF ℝ S x = (-1 : ℝ) ^ weight S * fourierChar ℝ (suppFinset S) x := by
  rw [walshCharF_eq_prod, fourierChar]
  have hpt : ∀ i : Fin n, walshSignF ℝ (x i) = (-1 : ℝ) * boolPM ℝ (x i) := fun i => by
    cases x i <;> simp [walshSignF, boolPM]
  calc ∏ i ∈ suppFinset S, walshSignF ℝ (x i)
      = ∏ i ∈ suppFinset S, ((-1 : ℝ) * boolPM ℝ (x i)) :=
          Finset.prod_congr rfl fun i _ => hpt i
    _ = (∏ _i ∈ suppFinset S, (-1 : ℝ)) * ∏ i ∈ suppFinset S, boolPM ℝ (x i) :=
          Finset.prod_mul_distrib
    _ = (-1 : ℝ) ^ weight S * ∏ i ∈ suppFinset S, boolPM ℝ (x i) := by
          rw [Finset.prod_const]; rfl

/-- Exact-degree equivalence: `fourierCoeff ℚ (boolSign ℚ f)` vanishes above `exactDeg f` and
attains a nonzero coefficient at weight `exactDeg f`. -/
theorem exists_max_fourier_of_exactDeg {n : Nat} (f : Assignment n → Bool) :
    (∀ S : Assignment n, exactDeg f < weight S → fourierCoeff ℚ (boolSign ℚ f) S = 0) ∧
    ∃ S₀ : Assignment n, weight S₀ = exactDeg f ∧ fourierCoeff ℚ (boolSign ℚ f) S₀ ≠ 0 := by
  classical
  have hcast_char : ∀ (S x : Assignment n), ((walshCharF ℚ S x : ℚ) : ℝ) = walshCharF ℝ S x :=
    fun S x => by dsimp only [walshCharF, walshSignF]; split_ifs <;> norm_num
  have hcast_sign : ∀ (x : Assignment n), ((boolSign ℚ f x : ℚ) : ℝ) = 1 - 2 * bitVal ℝ (f x) :=
    fun x => by dsimp only [boolSign, walshSignF, bitVal]; cases f x <;> norm_num
  have hvanish : ∀ S : Assignment n, exactDeg f < weight S → fourierCoeff ℚ (boolSign ℚ f) S = 0 := by
    intro S hS
    -- `boolSign ℝ f = 1 - 2 * bitVal ℝ (f ·)` has `DegLe ℝ _ (exactDeg f)`, hence `HasDegreeLe`.
    have hdeg_pm : DegLe ℝ (fun x => ((boolSign ℚ f x : ℚ) : ℝ)) (exactDeg f) := by
      have h1 : DegLe ℝ (fun x => (1 : ℝ) - 2 * bitVal ℝ (f x)) (exactDeg f) :=
        ((PNP.BBCMWQuantumQueryPolyCore.degLe_const 1).mono_deg (Nat.zero_le _)).sub
          ((exactDegLe_exactDeg f).const_mul 2)
      exact h1.congr fun x => hcast_sign x
    obtain ⟨c, hc⟩ := (hasDegreeLe_iff_degLe _).mpr hdeg_pm
    dsimp only at hc
    -- Compute `((fourierCoeff ℚ (boolSign ℚ f) S : ℚ) : ℝ) = 0` by character orthogonality!
    have hreal0 : ((fourierCoeff ℚ (boolSign ℚ f) S : ℚ) : ℝ) = 0 := by
      dsimp only [fourierCoeff]
      push_cast
      have hsum0 : ∑ x : Assignment n, ((boolSign ℚ f x : ℚ) : ℝ) * walshCharF ℝ S x = 0 := by
        have hcongr : ∀ x : Assignment n,
            ((boolSign ℚ f x : ℚ) : ℝ) * walshCharF ℝ S x =
            ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ exactDeg f),
              c T * (fourierChar ℝ T x * walshCharF ℝ S x) := fun x => by
          rw [hc x, Finset.sum_mul]
          refine Finset.sum_congr rfl fun T _ => by ring
        simp_rw [hcongr]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun T hT => ?_
        have hTcard : T.card ≤ exactDeg f := (Finset.mem_filter.mp hT).2
        rw [← Finset.mul_sum]
        have hortho : ∑ x : Assignment n, fourierChar ℝ T x * walshCharF ℝ S x = 0 := by
          let vT : Assignment n := fun i => decide (i ∈ T)
          have hsuppT : suppFinset vT = T := by ext i; simp [suppFinset, vT]
          have hwtT : weight vT = T.card := by dsimp only [weight]; rw [← hsuppT]; rfl
          have hne : vecXor vT S ≠ vecZero n := by
            intro heq
            have hveq : vT = S := (PNP.XORCommFourierSparsityCore.vecXor_eq_zero_iff vT S).mp heq
            have : weight vT = weight S := congrArg weight hveq
            omega
          have hconv : ∀ x : Assignment n,
              fourierChar ℝ T x * walshCharF ℝ S x =
                (-1 : ℝ) ^ T.card * walshCharF ℝ (vecXor vT S) x := fun x => by
            have h1 := walshCharF_real_eq_fourierChar vT x
            rw [hsuppT, hwtT] at h1
            have hsq : (-1 : ℝ) ^ T.card * (-1 : ℝ) ^ T.card = 1 := by
              rw [← mul_pow]; norm_num
            have h2 : fourierChar ℝ T x = (-1 : ℝ) ^ T.card * walshCharF ℝ vT x := by
              rw [h1, ← mul_assoc, hsq, one_mul]
            rw [h2, mul_assoc, walshCharF_mul_left]
          simp_rw [hconv, ← Finset.mul_sum]
          rw [sum_walshCharF (by norm_num : (2 : ℝ) ≠ 0) n (vecXor vT S)]
          simp [hne]
        rw [hortho, mul_zero]
      have hcast_sum : (∑ x : Assignment n, ((boolSign ℚ f x : ℚ) : ℝ) * ((walshCharF ℚ S x : ℚ) : ℝ)) = 0 := by
        simpa [hcast_char] using hsum0
      rw [hcast_sum, mul_zero]
    exact_mod_cast hreal0
  refine ⟨hvanish, ?_⟩
  by_contra hno; push Not at hno
  cases hd : exactDeg f with
  | zero =>
      -- Every `S` has `fourierCoeff = 0`, contradicting `boolSign ℚ f (vecZero n) ≠ 0` via inversion!
      have hall0 : ∀ S : Assignment n, fourierCoeff ℚ (boolSign ℚ f) S = 0 := fun S => by
        by_cases h0 : weight S = 0
        · exact hno S (by rw [hd]; exact h0)
        · exact hvanish S (by rw [hd]; omega)
      have hinv := fourier_inversion (by norm_num : (2 : ℚ) ≠ 0) (boolSign ℚ f) (vecZero n)
      have hsum0 : (∑ S : Assignment n, fourierCoeff ℚ (boolSign ℚ f) S * walshCharF ℚ S (vecZero n)) = 0 :=
        Finset.sum_eq_zero fun S _ => by rw [hall0 S, zero_mul]
      rw [hsum0] at hinv
      dsimp only [boolSign, walshSignF] at hinv
      cases h0 : f (vecZero n) <;> simp [h0] at hinv
  | succ d =>
      -- All coefficients of weight `> d` vanish, so `ExactDegLe f d`, contradicting `exactDeg f = d + 1`!
      have hall_gt : ∀ S : Assignment n, d < weight S → fourierCoeff ℚ (boolSign ℚ f) S = 0 := fun S hS => by
        by_cases heq : weight S = d + 1
        · exact hno S (by rw [hd]; exact heq)
        · exact hvanish S (by rw [hd]; omega)
      have hdeg_bit : HasDegreeLe ℝ d (fun x => bitVal ℝ (f x)) := by
        let coeff : Finset (Fin n) → ℝ := fun T =>
          let S : Assignment n := fun i => decide (i ∈ T)
          (if T = ∅ then (1 / 2 : ℝ) else 0) -
            (1 / 2 : ℝ) * ((fourierCoeff ℚ (boolSign ℚ f) S : ℚ) : ℝ) * (-1 : ℝ) ^ T.card
        refine ⟨coeff, fun x => ?_⟩
        have hinv := congrArg (fun q : ℚ => (q : ℝ))
          (fourier_inversion (by norm_num : (2 : ℚ) ≠ 0) (boolSign ℚ f) x)
        rw [hcast_sign x] at hinv
        have hbit : bitVal ℝ (f x) = (1 / 2 : ℝ) - (1 / 2 : ℝ) *
            ∑ S : Assignment n, ((fourierCoeff ℚ (boolSign ℚ f) S : ℚ) : ℝ) * walshCharF ℝ S x := by
          push_cast at hinv
          have hch : (∑ S : Assignment n, ((fourierCoeff ℚ (boolSign ℚ f) S : ℚ) : ℝ) *
              ((walshCharF ℚ S x : ℚ) : ℝ)) =
              ∑ S : Assignment n, ((fourierCoeff ℚ (boolSign ℚ f) S : ℚ) : ℝ) * walshCharF ℝ S x :=
            Finset.sum_congr rfl fun S _ => by rw [hcast_char]
          rw [hch] at hinv; linarith
        dsimp only
        rw [hbit]
        let eSet : Finset (Fin n) ≃ Assignment n :=
          { toFun := fun T i => decide (i ∈ T)
            invFun := suppFinset
            left_inv := fun T => by ext i; simp [suppFinset]
            right_inv := fun S => by funext i; simp [suppFinset] }
        have hsum_split :
            ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ d),
              coeff T * fourierChar ℝ T x =
            (1 / 2 : ℝ) - (1 / 2 : ℝ) *
              ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card ≤ d),
                ((fourierCoeff ℚ (boolSign ℚ f) (eSet T) : ℚ) : ℝ) * walshCharF ℝ (eSet T) x := by
          have h1 : ∀ T : Finset (Fin n),
              coeff T * fourierChar ℝ T x =
                (if T = ∅ then (1 / 2 : ℝ) else 0) -
                (1 / 2 : ℝ) * (((fourierCoeff ℚ (boolSign ℚ f) (eSet T) : ℚ) : ℝ) *
                  walshCharF ℝ (eSet T) x) := by
            intro T
            have hwt : weight (eSet T) = T.card := by
              dsimp only [weight, eSet]; congr 1; ext i; simp
            have hsupp : suppFinset (eSet T) = T := eSet.left_inv T
            have hch := walshCharF_real_eq_fourierChar (eSet T) x
            rw [hsupp, hwt] at hch
            rw [hch]
            dsimp only [coeff, eSet]
            by_cases hT0 : T = ∅
            · subst hT0; simp
            · simp [hT0]; ring
          simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_ite_eq']
          simp [Finset.mem_filter]
        rw [hsum_split]
        congr 2
        rw [← Equiv.sum_comp eSet]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun T _ hTnot => ?_
        have hgt : d < weight (eSet T) := by
          have hwt : weight (eSet T) = T.card := by dsimp only [weight, eSet]; congr 1; ext i; simp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hTnot
          omega
        rw [hall_gt (eSet T) hgt]; simp
      have hle : exactDeg f ≤ d := exactDeg_le ((hasDegreeLe_iff_degLe _).mp hdeg_bit)
      omega

/-- **Lemma 5.17 Step (2) (`afs24_lemma5_17_deg_le_log_spar`):**
For every Boolean function `f : Assignment n → Bool`,
`2 ^ exactDeg f ≤ fourierSparsity ℚ (boolSign ℚ (f ⋄ OR))`, and hence
`exactDeg f ≤ Nat.log 2 (fourierSparsity ℚ (boolSign ℚ (f ⋄ OR)))`. -/
theorem afs24_lemma5_17_deg_le_log_spar {n : Nat} (f : Assignment n → Bool) :
    2 ^ exactDeg f ≤ fourierSparsity ℚ (boolSign ℚ (blockCompose f or2Gadget)) ∧
    exactDeg f ≤ Nat.log 2 (fourierSparsity ℚ (boolSign ℚ (blockCompose f or2Gadget))) := by
  classical
  obtain ⟨hvanish, S₀, hS₀_wt, hS₀_ne⟩ := exists_max_fourier_of_exactDeg f
  -- For every choice `τ : suppFinset S₀ → Fin 2`, define `freq τ : Assignment (n * 2)`.
  let freq : (suppFinset S₀ → Fin 2) → Assignment (n * 2) := fun τ =>
    assembleBlocks fun i =>
      if hi : i ∈ suppFinset S₀ then vecUnit 2 (τ ⟨i, hi⟩) else vecZero 2
  have hfreq_inj : Function.Injective freq := by
    intro τ₁ τ₂ heq
    funext ⟨i, hi⟩
    have hblk : extractBlock (freq τ₁) i = extractBlock (freq τ₂) i := by rw [heq]
    dsimp only [freq] at hblk
    rw [extractBlock_assembleBlocks, extractBlock_assembleBlocks] at hblk
    simp only [hi, ↓reduceDIte] at hblk
    have hval := congrFun hblk (τ₁ ⟨i, hi⟩)
    simp only [vecUnit, decide_true] at hval
    exact of_decide_eq_true hval.symm
  -- Single-block expectation helper over `Assignment 2`.
  let blkExp : Bool → Assignment 2 → ℚ := fun s t =>
    (1 / 4 : ℚ) * ∑ w : Assignment 2,
      (if s then walshSignF ℚ (or2Gadget w) else 1) * walshCharF ℚ t w
  have hblk_ff : blkExp false (vecZero 2) = 1 := by
    dsimp only [blkExp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hsum : (∑ w : Assignment 2, (1 : ℚ) * walshCharF ℚ (vecZero 2) w) = 4 := by
      simp only [one_mul, walshCharF_zero_left, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_num
    rw [hsum]; norm_num
  have hblk_f_unit : ∀ j : Fin 2, blkExp false (vecUnit 2 j) = 0 := fun j => by
    dsimp only [blkExp]
    have hne : vecUnit 2 j ≠ vecZero 2 := fun h => by
      have := congrFun h j; simp [vecUnit, vecZero] at this
    have hsum := sum_walshCharF (by norm_num : (2 : ℚ) ≠ 0) 2 (vecUnit 2 j)
    simp only [hne, ↓reduceIte] at hsum
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, hsum, mul_zero]
  have hblk_t_unit : ∀ j : Fin 2, blkExp true (vecUnit 2 j) = (1 / 2 : ℚ) := fun j => by
    dsimp only [blkExp]
    -- Enumerate the 4 inputs of `Assignment 2` via `Bool × Bool`.
    let e2 : Bool × Bool ≃ Assignment 2 :=
      { toFun := fun p k => if k.val = 0 then p.1 else p.2
        invFun := fun w => (w ⟨0, by decide⟩, w ⟨1, by decide⟩)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun w => by funext k; fin_cases k <;> rfl }
    rw [← Equiv.sum_comp e2]
    have hsum_pair : ∀ (g2 : Bool × Bool → ℚ),
        ∑ p : Bool × Bool, g2 p =
          g2 (false, false) + g2 (false, true) + g2 (true, false) + g2 (true, true) := by
      intro g2; rw [Fintype.sum_prod_type]; simp; ring
    rw [hsum_pair]
    fin_cases j <;>
      norm_num [e2, or2Gadget, walshCharF, walshSignF, f2Dot_unit_left]
  -- Every `freq τ` has exact Fourier coefficient `fourierCoeff ℚ (boolSign ℚ f) S₀ * (1/2)^|S₀| ≠ 0`!
  have hfreq_mem : ∀ τ : suppFinset S₀ → Fin 2,
      freq τ ∈ fourierSupport ℚ (boolSign ℚ (blockCompose f or2Gadget)) := by
    intro τ
    rw [fourierSupport, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    -- Express `fourierCoeff` via `fourier_inversion` of `boolSign ℚ f` and block factorization!
    have hcomp_inv : ∀ z : Assignment (n * 2),
        boolSign ℚ (blockCompose f or2Gadget) z =
          ∑ S : Assignment n, fourierCoeff ℚ (boolSign ℚ f) S *
            ∏ i : Fin n, if S i then walshSignF ℚ (or2Gadget (extractBlock z i)) else 1 := by
      intro z
      have hinv := fourier_inversion (by norm_num : (2 : ℚ) ≠ 0) (boolSign ℚ f)
        (applyGadgetVec or2Gadget z)
      change boolSign ℚ f (applyGadgetVec or2Gadget z) = _
      rw [hinv]
      refine Finset.sum_congr rfl fun S _ => ?_
      congr 1
      rw [walshCharF_eq_prod, suppFinset, Finset.prod_filter]
      rfl
    have hchar_prod : ∀ z : Assignment (n * 2),
        walshCharF ℚ (freq τ) z = ∏ i : Fin n, walshCharF ℚ (extractBlock (freq τ) i) (extractBlock z i) := by
      intro z
      rw [walshCharF_eq_prod]
      have hpt : ∀ i : Fin n,
          walshCharF ℚ (extractBlock (freq τ) i) (extractBlock z i) =
            ∏ j ∈ (Finset.univ : Finset (Fin 2)),
              if freq τ (blockIdx 2 i j) = true then walshSignF ℚ (z (blockIdx 2 i j)) else 1 := by
        intro i
        rw [walshCharF_eq_prod, suppFinset, Finset.prod_filter]; rfl
      simp_rw [hpt]
      rw [← Fintype.prod_prod_type']
      change ∏ i ∈ suppFinset (freq τ), walshSignF ℚ (z i) =
        ∏ x : Fin n × Fin 2,
          (fun v => if freq τ v = true then walshSignF ℚ (z v) else 1) (blockEquiv n 2 x)
      rw [Equiv.prod_comp (blockEquiv n 2)
        (fun v => if freq τ v = true then walshSignF ℚ (z v) else 1), suppFinset, Finset.prod_filter]
    have hfactor : ∀ S : Assignment n,
        (1 / (2 : ℚ) ^ (n * 2)) * ∑ z : Assignment (n * 2),
          (∏ i : Fin n, if S i then walshSignF ℚ (or2Gadget (extractBlock z i)) else 1) *
            walshCharF ℚ (freq τ) z =
        ∏ i : Fin n, blkExp (S i) (extractBlock (freq τ) i) := by
      intro S
      have heq_sum :
          ∑ z : Assignment (n * 2),
            (∏ i : Fin n, if S i then walshSignF ℚ (or2Gadget (extractBlock z i)) else 1) *
              walshCharF ℚ (freq τ) z =
          ∑ blks : Fin n → Assignment 2,
            ∏ i : Fin n, (if S i then walshSignF ℚ (or2Gadget (blks i)) else 1) *
              walshCharF ℚ (extractBlock (freq τ) i) (blks i) := by
        let eBlk : (Fin n → Assignment 2) ≃ Assignment (n * 2) :=
          { toFun := assembleBlocks
            invFun := extractBlock
            left_inv := fun b => funext fun i => extractBlock_assembleBlocks b i
            right_inv := assembleBlocks_extractBlock }
        rw [← Equiv.sum_comp eBlk]
        refine Finset.sum_congr rfl fun b _ => ?_
        change (∏ i : Fin n, if S i then walshSignF ℚ (or2Gadget (extractBlock (assembleBlocks b) i))
            else 1) * walshCharF ℚ (freq τ) (assembleBlocks b) = _
        rw [hchar_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => by rw [extractBlock_assembleBlocks]
      have hps :
          (∑ blks : Fin n → Assignment 2,
            ∏ i : Fin n, (if S i then walshSignF ℚ (or2Gadget (blks i)) else 1) *
              walshCharF ℚ (extractBlock (freq τ) i) (blks i)) =
          ∏ i : Fin n, ∑ w : Assignment 2,
            (if S i then walshSignF ℚ (or2Gadget w) else 1) *
              walshCharF ℚ (extractBlock (freq τ) i) w :=
        (Fintype.prod_sum fun (i : Fin n) (w : Assignment 2) =>
          (if S i then walshSignF ℚ (or2Gadget w) else 1) *
            walshCharF ℚ (extractBlock (freq τ) i) w).symm
      rw [heq_sum, hps]
      have hpow : (1 / (2 : ℚ) ^ (n * 2)) = ∏ _i : Fin n, (1 / 4 : ℚ) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, _root_.one_div_pow,
          show (4 : ℚ) ^ n = (2 : ℚ) ^ (n * 2) by rw [mul_comm, pow_mul]; norm_num]
      rw [hpow, ← Finset.prod_mul_distrib]
    have hcoeff_eq : fourierCoeff ℚ (boolSign ℚ (blockCompose f or2Gadget)) (freq τ) =
        fourierCoeff ℚ (boolSign ℚ f) S₀ * (1 / 2 : ℚ) ^ exactDeg f := by
      dsimp only [fourierCoeff]
      rw [inv_eq_one_div]
      simp_rw [hcomp_inv, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      have hterm : ∀ S : Assignment n,
          (1 / (2 : ℚ) ^ (n * 2)) * ∑ z : Assignment (n * 2),
            fourierCoeff ℚ (boolSign ℚ f) S *
              (∏ i : Fin n, if S i then walshSignF ℚ (or2Gadget (extractBlock z i)) else 1) *
              walshCharF ℚ (freq τ) z =
          fourierCoeff ℚ (boolSign ℚ f) S *
            ∏ i : Fin n, blkExp (S i) (extractBlock (freq τ) i) := fun S => by
        have hpull : (∑ z : Assignment (n * 2),
            fourierCoeff ℚ (boolSign ℚ f) S *
              (∏ i : Fin n, if S i then walshSignF ℚ (or2Gadget (extractBlock z i)) else 1) *
              walshCharF ℚ (freq τ) z) =
            fourierCoeff ℚ (boolSign ℚ f) S *
              ∑ z : Assignment (n * 2),
                (∏ i : Fin n, if S i then walshSignF ℚ (or2Gadget (extractBlock z i)) else 1) *
                  walshCharF ℚ (freq τ) z := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
        rw [hpull, ← mul_assoc, mul_comm (1 / (2 : ℚ) ^ (n * 2)), mul_assoc, hfactor S]
      simp_rw [hterm]
      rw [Finset.sum_eq_single S₀]
      · congr 1
        have hblk_S₀ : ∀ i : Fin n, blkExp (S₀ i) (extractBlock (freq τ) i) =
            if i ∈ suppFinset S₀ then (1 / 2 : ℚ) else 1 := fun i => by
          dsimp only [freq]; rw [extractBlock_assembleBlocks]
          by_cases hi : i ∈ suppFinset S₀
          · have hSt : S₀ i = true := (Finset.mem_filter.mp hi).2
            simp only [hi, ↓reduceDIte, ↓reduceIte, hSt, hblk_t_unit]
          · have hSf : S₀ i = false := by
              by_contra hnt
              exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases h : S₀ i <;> simp_all⟩)
            simp only [hi, ↓reduceDIte, ↓reduceIte, hSf, hblk_ff]
        simp_rw [hblk_S₀, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        have hcard : (Finset.univ.filter fun i : Fin n => i ∈ suppFinset S₀).card = exactDeg f := by
          rw [← hS₀_wt]; dsimp only [weight, suppFinset]; congr 1; ext i; simp
        rw [hcard]
      · intro S _ hne
        by_cases hsub : suppFinset S₀ ⊆ suppFinset S
        · -- `S₀ ⊂ S` strictly, so `exactDeg f < weight S`, hence `fourierCoeff = 0`!
          have hne_set : suppFinset S₀ ≠ suppFinset S := fun heq => hne (funext fun i => by
            have hmem := Finset.ext_iff.mp heq i
            simp only [suppFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            cases h1 : S i <;> cases h2 : S₀ i <;> simp_all)
          have hlt : (suppFinset S₀).card < (suppFinset S).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne_set⟩)
          have hwt_lt : exactDeg f < weight S := by
            rw [← hS₀_wt]; exact hlt
          rw [hvanish S hwt_lt, zero_mul]
        · -- Some `i ∈ suppFinset S₀` has `S i = false`, so its block factor is `0`!
          rw [Finset.not_subset] at hsub
          obtain ⟨i, hiS₀, hiNotS⟩ := hsub
          have hSf : S i = false := by
            by_contra hnt
            exact hiNotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases h : S i <;> simp_all⟩)
          have h0 : blkExp (S i) (extractBlock (freq τ) i) = 0 := by
            dsimp only [freq]; rw [extractBlock_assembleBlocks]
            simp only [hiS₀, ↓reduceDIte, hSf, hblk_f_unit]
          rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ S₀) hm
    rw [hcoeff_eq]
    exact mul_ne_zero hS₀_ne (pow_ne_zero _ (by norm_num))
  have hpow : 2 ^ exactDeg f ≤ fourierSparsity ℚ (boolSign ℚ (blockCompose f or2Gadget)) := by
    calc 2 ^ exactDeg f = Fintype.card (suppFinset S₀ → Fin 2) := by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]; exact congrArg (2 ^ ·) hS₀_wt.symm
      _ = (Finset.univ.image freq).card := (Finset.card_image_of_injective _ hfreq_inj).symm
      _ ≤ fourierSparsity ℚ (boolSign ℚ (blockCompose f or2Gadget)) :=
          Finset.card_le_card fun T hT => by
            obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hT; exact hfreq_mem τ
  have hpos : 0 < fourierSparsity ℚ (boolSign ℚ (blockCompose f or2Gadget)) :=
    Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hpow
  exact ⟨hpow, (Nat.le_log_iff_pow_le (by decide : 1 < 2) (Nat.ne_of_gt hpos)).mpr hpow⟩

/-- **Lemma 5.17 (`afs24_lemma5_17_chain`):** Complete 5-step inequality chain for every
`f : Assignment n → Bool` and any deterministic communication protocol of cost `c` computing
`(f ⋄ OR)_⊕`:
1. `detDepth f ≤ exactDeg f ^ 4`,
2. `exactDeg f ≤ Nat.log 2 (fourierSparsity ℚ (boolSign ℚ (f ⋄ OR)))`,
3. `(xorMatrix (boolSign ℚ (f ⋄ OR))).rank = fourierSparsity ℚ (boolSign ℚ (f ⋄ OR))`,
4. `Nat.log 2 (fourierSparsity ℚ (boolSign ℚ (f ⋄ OR))) ≤ c` for any `HasCCCost ((f ⋄ OR)_⊕) c`,
5. `HasCCCost ((f ⋄ OR)_⊕) (2 * pdtDepth (f ⋄ OR))`. -/
theorem afs24_lemma5_17_chain {n : Nat} (f : Assignment n → Bool) :
    detDepth f ≤ exactDeg f ^ 4 ∧
    exactDeg f ≤ Nat.log 2 (fourierSparsity ℚ (boolSign ℚ (blockCompose f or2Gadget))) ∧
    (xorMatrix (boolSign ℚ (blockCompose f or2Gadget))).rank =
      fourierSparsity ℚ (boolSign ℚ (blockCompose f or2Gadget)) ∧
    (∀ c : Nat, HasCCCost (xorLift (blockCompose f or2Gadget)) c →
      Nat.log 2 (fourierSparsity ℚ (boolSign ℚ (blockCompose f or2Gadget))) ≤ c) ∧
    HasCCCost (xorLift (blockCompose f or2Gadget)) (2 * pdtDepth (blockCompose f or2Gadget)) :=
  ⟨detDepth_le (hasDTDepth_exactDeg_four f),
   (afs24_lemma5_17_deg_le_log_spar f).2,
   xorMatrix_rank_eq_fourierSparsity (by norm_num : (2 : ℚ) ≠ 0) _,
   fun _ hcc => (log2_fourierSparsity_le_ccCost hcc).1,
   hasCCCost_xorLift_le_two_mul_pdt (hasPDTDepth_pdtDepth _)⟩

/-- **Theorem 5.15 (`afs24_thm5_15_or_pdt_quartic_lifting`):** For every Boolean function
`f : Assignment n → Bool`, `detDepth f ≤ (2 * pdtDepth (f ⋄ OR)) ^ 4`. -/
theorem afs24_thm5_15_or_pdt_quartic_lifting {n : Nat} (f : Assignment n → Bool) :
    detDepth f ≤ (2 * pdtDepth (blockCompose f or2Gadget)) ^ 4 := by
  obtain ⟨h1, h2, _, h4, h5⟩ := afs24_lemma5_17_chain f
  have hdeg : exactDeg f ≤ 2 * pdtDepth (blockCompose f or2Gadget) := h2.trans (h4 _ h5)
  exact h1.trans (Nat.pow_le_pow_left hdeg 4)

/-- Expand a query decision tree `Q : QueryDT n Bool` into a `QueryDT (n * 2) Bool` computing
`blockCompose f or2Gadget` at depth at most `2 * dtDepth Q`. -/
def expandOrQueryDT {n : Nat} : QueryDT n Bool → QueryDT (n * 2) Bool
  | .leaf out => .leaf out
  | .branch i k =>
      .branch (blockIdx 2 i ⟨0, by decide⟩) fun b0 =>
        if b0 then expandOrQueryDT (k true)
        else .branch (blockIdx 2 i ⟨1, by decide⟩) fun b1 => expandOrQueryDT (k b1)

private theorem expandOrQueryDT_spec {n : Nat} :
    ∀ (Q : QueryDT n Bool),
      dtDepth (expandOrQueryDT Q) ≤ 2 * dtDepth Q ∧
      ∀ z : Assignment (n * 2), (expandOrQueryDT Q).eval z = Q.eval (applyGadgetVec or2Gadget z)
  | .leaf _ => ⟨Nat.le_refl 0, fun _ => rfl⟩
  | .branch i k => by
      have ihF := expandOrQueryDT_spec (k false)
      have ihT := expandOrQueryDT_spec (k true)
      refine ⟨?_, fun z => ?_⟩
      · dsimp only [expandOrQueryDT, dtDepth]
        simp only [Bool.false_eq_true, ↓reduceIte, dtDepth]
        omega
      · dsimp only [expandOrQueryDT, PNP.QueryTFNP.QueryDT.eval, applyGadgetVec, or2Gadget, extractBlock]
        cases z (blockIdx 2 i ⟨0, by decide⟩)
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, PNP.QueryTFNP.QueryDT.eval]
          cases z (blockIdx 2 i ⟨1, by decide⟩)
          · exact ihF.2 z
          · exact ihT.2 z
        · simp only [↓reduceIte, Bool.true_or]
          exact ihT.2 z

/-- **Theorem 5.16 (`afs24_thm5_16_log_rank_or_xor`):** The Log-Rank Conjecture holds for every
XOR function of the form `(f ⋄ OR)_⊕`, in both `{±1}` and `{0, 1}` matrix-rank formulations:
- `D^{cc}((f ⋄ OR)_⊕) ≤ 4 * (log₂ rank_±((f ⋄ OR)_⊕))⁴`, and
- `D^{cc}((f ⋄ OR)_⊕) ≤ 4 * (log₂ rank₀₁((f ⋄ OR)_⊕) + 1)⁴`. -/
theorem afs24_thm5_16_log_rank_or_xor {n : Nat} (f : Assignment n → Bool) :
    HasCCCost (xorLift (blockCompose f or2Gadget))
      (4 * (Nat.log 2 (xorMatrix (boolSign ℚ (blockCompose f or2Gadget))).rank) ^ 4) ∧
    HasCCCost (xorLift (blockCompose f or2Gadget))
      (4 * (Nat.log 2 (xorMatrix (boolZeroOne ℚ (blockCompose f or2Gadget))).rank + 1) ^ 4) := by
  obtain ⟨h1, h2, h3, _, _⟩ := afs24_lemma5_17_chain f
  obtain ⟨Q, hQdep, hQcomp⟩ := hasDTDepth_detDepth f
  have hexp := expandOrQueryDT_spec Q
  have hdt_or : HasDTDepth (blockCompose f or2Gadget) (2 * detDepth f) :=
    ⟨expandOrQueryDT Q, hexp.1.trans (Nat.mul_le_mul_left 2 hQdep),
      fun z => (hexp.2 z).trans (hQcomp _)⟩
  have hcc_4dt : HasCCCost (xorLift (blockCompose f or2Gadget)) (4 * detDepth f) := by
    have h := hasCCCost_xorLift_le_two_mul_pdt (hasDTDepth_implies_hasPDTDepth hdt_or)
    have h4 : 2 * (2 * detDepth f) = 4 * detDepth f := by ring
    rwa [h4] at h
  have hcc_mono : ∀ {c₁ c₂ : Nat}, HasCCCost (xorLift (blockCompose f or2Gadget)) c₁ → c₁ ≤ c₂ →
      HasCCCost (xorLift (blockCompose f or2Gadget)) c₂ := fun ⟨π, hc, hcomp⟩ hle =>
    ⟨π, hc.trans hle, hcomp⟩
  have hdeg_log_pm : exactDeg f ≤ Nat.log 2 (xorMatrix (boolSign ℚ (blockCompose f or2Gadget))).rank := by
    rw [h3]; exact h2
  have hpm : HasCCCost (xorLift (blockCompose f or2Gadget))
      (4 * (Nat.log 2 (xorMatrix (boolSign ℚ (blockCompose f or2Gadget))).rank) ^ 4) :=
    hcc_mono hcc_4dt (Nat.mul_le_mul_left 4 (h1.trans (Nat.pow_le_pow_left hdeg_log_pm 4)))
  have hrank01 := xorMatrix_rank_eq_fourierSparsity (by norm_num : (2 : ℚ) ≠ 0)
    (boolZeroOne ℚ (blockCompose f or2Gadget))
  have hdiff := (fourierSparsity_boolZeroOne_diff_le_one (by norm_num : (2 : ℚ) ≠ 0)
    (blockCompose f or2Gadget)).2
  have hlog_le : Nat.log 2 (fourierSparsity ℚ (boolSign ℚ (blockCompose f or2Gadget))) ≤
      Nat.log 2 (fourierSparsity ℚ (boolZeroOne ℚ (blockCompose f or2Gadget))) + 1 := by
    set s0 := fourierSparsity ℚ (boolZeroOne ℚ (blockCompose f or2Gadget))
    set s1 := fourierSparsity ℚ (boolSign ℚ (blockCompose f or2Gadget))
    by_cases hs0 : s0 = 0
    · have hs1 : s1 ≤ 1 := by omega
      have hlog1 : Nat.log 2 s1 = 0 := by
        interval_cases s1 <;> decide
      omega
    · have hle2 : s1 ≤ 2 * s0 := by omega
      have h1 : Nat.log 2 s1 ≤ Nat.log 2 (2 * s0) := Nat.log_mono_right hle2
      have h2' : Nat.log 2 (2 * s0) = Nat.log 2 s0 + 1 := by
        rw [Nat.mul_comm, Nat.log_mul_base (by decide) hs0]
      omega
  have h01 : HasCCCost (xorLift (blockCompose f or2Gadget))
      (4 * (Nat.log 2 (xorMatrix (boolZeroOne ℚ (blockCompose f or2Gadget))).rank + 1) ^ 4) := by
    rw [hrank01]
    exact hcc_mono hpm (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by rw [h3]; exact hlog_le) 4))
  exact ⟨hpm, h01⟩

end PNP.AFS24ParityDTLiftingAndLogRankTheorem

