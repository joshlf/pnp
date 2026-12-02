/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import PNP.GPWQueryToCommLiftingTheorem
import PNP.RandomizedQueryAndCommCore

/-!
# Göös–Pitassi–Watson Randomized Query-to-Communication Lifting (`BPP`)

This module proves the full bounded-error randomized query-to-communication lifting theorem of
Mika Göös, Toniann Pitassi, and Thomas Watson (*FOCS 2017*, pp. 132–143,
`doi:10.1109/focs.2017.21`; *SIAM J. Comput.* 49(4):FOCS17-441–FOCS17-461, 2020,
`doi:10.1137/17m115339x`), 100% unconditionally over finite distributions with zero unproved
hypotheses:

1. **Exact Two-Sided Uniform-Fiber & Subcube Total-Variation Theorems (via
   `PNP.RandomizedQueryAndCommCore.gpw_moment_uniform_deviation_bound`):**
   - Proves `gpw_dense_rect_uniform_fiber`: every `M`-dense rectangle `(A, B)` with Bob deficit
     `≤ 2^S` has fiber count `rectFiberCount A B z` within multiplicative `(1 ± 1/E)` of
     `|A| · |B| / 2^{|J|}` simultaneously across **every** outer Boolean assignment `z` agreeing
     with `ρ` on `I`.
   - Proves `gpw_dense_rect_tv_close_subcube`: the pushforward distribution of `indAssign x y`
     for `(x, y) ~ Unif(A × B)` is supported on the subcube `C(I, ρ)`, satisfies pointwise
     `(1 ± 1/E)` density ratio relative to `Unif(C(I, ρ))`, and has total variation distance at
     most `1 / E` from `Unif(C(I, ρ))`.
2. **Complete Greedy Density-Restoring Partition & Square-Root Potential:**
   - Defines the full greedy density-restoring partition `densityCarveFull` (carving `R` all the
     way to completion using `PNP.TreeCPDensityCore.findMaxViolation`), proves exact disjoint
     covering and the telescoping square-root potential inequality
     `∑_p |A_p| / √(|A_p| · M^{4 |K_p|}) ≤ 2 √|R|` (`densityCarveFull_spec`), and establishes
     the bad-Bob-piece mass bound `gpw_carved_pieces_bad_bob_bound`.
3. **Top-Down Randomized Protocol-to-Decision-Tree Simulation & Main Lifting Theorems:**
   - Constructs `simRandBuild`, compiling any deterministic communication protocol `P` of cost
     `c` into a randomized decision tree `T : RandDT n α` of depth `d` with
     `d · log₂ M ≤ 4 c + 2 ⌈log₂(6 D)⌉` whose output distribution on **every** `z : Assignment n`
     matches `P` on `Unif(Ind_{M^5}^{-1}(z))` within `1 / D` for every event `F : α → Bool`
     (`gpw_det_protocol_to_randDT_sim`), for polynomial gadget `m = M^5` with
     `2^24 * n^2 * D^2 ≤ M` (for constant `D = 12`, `M = O(n^2)` and `m = O(n^{10})`, so
     `log₂ m = Θ(log n)`).
   - Derives distributional lifting (`gpw_dist_query_to_comm_lifting`,
     `gpw_dist_rel_query_to_comm_lifting`), general bounded-error randomized lifting for both
     functions and total search relations (`gpw_randomized_query_to_comm_lifting`,
     `gpw_randomized_rel_query_to_comm_lifting`), error-preserving `BPP` lifting via majority
     amplification (`gpw_bpp_lifting_third`: `d · log₂(M^5) ≤ 8748 · c`), and the two-sided
     characterization `R_{1/3}^{cc}(f ∘ Ind_m^n) = Θ(R_{1/3}^{dt}(f) · log m)`
     (`gpw_bpp_lifting_tight`).

## References

- Mika Göös, Toniann Pitassi, and Thomas Watson (2017 / 2020), *Query-to-communication lifting
  for BPP*, 58th IEEE FOCS (2017), pp. 132–143, `doi:10.1109/focs.2017.21`; *SIAM J. Comput.*
  49(4):FOCS17-441–FOCS17-461 (2020), `doi:10.1137/17m115339x`.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2015 / 2018), *Deterministic communication vs.
  partition number*, 56th IEEE FOCS (2015), pp. 1077–1088; *SIAM J. Comput.* 47(6):2435–2459.
-/

set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GPWRandomizedRectSimulationCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.GGKSResolutionLifting (indexGadget indAssign allBoolOn exists_mem_allBoolOn_agree)
open PNP.TreeCPDensityCore (XDom YDom allXDom allYDom allXDom_nodup allYDom_nodup
  allXDom_length allYDom_length mem_allXDom mem_allYDom list_nodup_len_le_of_sub
  card_xFixed_le yFiber yFiber_nodup yFiber_length_mul_pow yFiber_length_pos
  xAgree MDense CarvedPiece
  findMaxViolation findMaxViolation_spec
  natSum natSum_append natSum_le_natSum natSum_const
  iSum iSum_sub iSum_mul_left iSum_congr
  iSum_const iSum_swap iSum_filter_indicator iSum_ofNat
  TaggedX)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth fullQueryDT fullQueryDT_spec
  DetCommProtocol liftedFn liftedRel)
open PNP.RandomizedQueryAndCommCore (FinDist InputDist RandDT HasRandDTDepth HasDistDTDepth
  HasRandRelDTDepth HasDistRelDTDepth RandCommProtocol HasRandCCCost HasDistCCCost
  HasRandRelCCCost HasDistRelCCCost dtDistErr dtRelDistErr detCommDistErr detCommRelDistErr
  randDT_amplify_to_third randCC_lifting_upper_bound patchY indAssign_patchY
  liftedInputDist unifFiberExpect liftedInputDist_expect_eq unifFiberExpect_eq_patchY_avg
  oneStep_exp_overlap_gen sum_pow_coll_le_gen int_sum_pow_even_le
  gpw_moment_uniform_deviation_bound)

private theorem natSum_congr_gen {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : natSum l f = natSum l g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      simp only [natSum, List.foldr_cons] at ih ⊢
      rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-! ## Section 2: Uniform-Fiber & Subcube Total-Variation Theorems -/

/-- Number of pairs `(x, y) ∈ A × B` satisfying `indAssign x y = z`. -/
def rectFiberCount {N m : Nat} (A : List (XDom N m)) (B : List (YDom N m))
    (z : Assignment N) : Nat :=
  natSum A fun x => (B.filter fun y => decide (indAssign x y = z)).length

private theorem filter_indAssign_eq_free {N m : Nat} (I J : List (Fin N))
    (α : XDom N m) (ρ : Fin N → Bool) (B : List (YDom N m))
    (hJcov : ∀ v : Fin N, v ∉ I → v ∈ J)
    (hBsub : ∀ y ∈ B, y ∈ yFiber I α ρ)
    (x : XDom N m) (hxI : ∀ v ∈ I, x v = α v)
    (z : Assignment N) (hzI : ∀ v ∈ I, z v = ρ v) :
    (B.filter fun y => decide (indAssign x y = z)) =
      (B.filter fun y => J.all fun v => y v (x v) == z v) := by
  refine List.filter_congr fun y hyB => ?_
  have hyF := hBsub y hyB
  have hyI := List.all_eq_true.mp (List.mem_filter.mp hyF).2
  by_cases heq : indAssign x y = z
  · rw [decide_eq_true heq]
    symm
    refine List.all_eq_true.mpr fun v _ => ?_
    have hv := congrFun heq v
    dsimp only [indAssign, indexGadget] at hv
    rw [hv]; exact beq_self_eq_true _
  · rw [decide_eq_false heq]
    symm
    by_contra hnt
    have ht : (J.all fun v => y v (x v) == z v) = true := Bool.eq_true_of_not_eq_false hnt
    apply heq
    funext v
    dsimp only [indAssign, indexGadget]
    by_cases hvI : v ∈ I
    · rw [hxI v hvI, eq_of_beq (hyI v hvI), hzI v hvI]
    · exact eq_of_beq (List.all_eq_true.mp ht v (hJcov v hvI))

/-- **Two-Sided Uniform-Fiber Theorem (`gpw_dense_rect_uniform_fiber`):**
On any `M`-dense rectangle `(A, B)` with free coordinates `J = [n] \ I`, Bob deficit `≤ 2 ^ S`,
and `2 * r * 2 * (r * N) * (32 * E ^ 2) ≤ M ^ 4` (`r = 2 * (S / 2 + 2)`), every outer
assignment `z` agreeing with `ρ` on `I` satisfies
`|2^{|J|} · rectFiberCount A B z - |A| · |B|| ≤ |A| · |B| / E`. -/
theorem gpw_dense_rect_uniform_fiber {N m : Nat} (I J : List (Fin N)) (M S E : Nat)
    (α : XDom N m) (ρ : Fin N → Bool)
    (A : List (XDom N m)) (B : List (YDom N m))
    (hM1 : 1 ≤ M) (hE1 : 1 ≤ E)
    (hInd : I.Nodup) (hJnd : J.Nodup)
    (hJdisj : ∀ v ∈ J, v ∉ I) (hJcov : ∀ v : Fin N, v ∉ I → v ∈ J)
    (hAnd : A.Nodup) (hAne : A ≠ []) (hAfix : ∀ x ∈ A, ∀ v ∈ I, x v = α v)
    (hAdense : MDense A J M)
    (hBnd : B.Nodup) (hBsub : ∀ y ∈ B, y ∈ yFiber I α ρ)
    (hBbig : (yFiber I α ρ).length ≤ B.length * 2 ^ S)
    (hMbound : let r := 2 * (S / 2 + 2); 2 * r * 2 * (r * N) * (32 * E ^ 2) ≤ M ^ 4)
    (z : Assignment N) (hzI : ∀ v ∈ I, z v = ρ v) :
    |(2 : ℝ) ^ J.length * (rectFiberCount A B z : ℝ) - (A.length : ℝ) * (B.length : ℝ)| ≤
      ((A.length : ℝ) * (B.length : ℝ)) / (E : ℝ) := by
  have hEpos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr hE1
  rw [le_div_iff₀ hEpos]
  by_cases hJnil : J = []
  · subst hJnil
    have hcnt : rectFiberCount A B z = A.length * B.length := by
      dsimp only [rectFiberCount]
      have hcongr : natSum A (fun x => (B.filter fun y => decide (indAssign x y = z)).length) =
          natSum A (fun _ => B.length) := by
        refine natSum_congr_gen fun x hxA => ?_
        rw [filter_indAssign_eq_free I [] α ρ B hJcov hBsub x (hAfix x hxA) z hzI]
        simp
      rw [hcongr, natSum_const]
    rw [hcnt]
    simp only [List.length_nil, pow_zero, one_mul, Nat.cast_mul, sub_self, abs_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · let U : List (TaggedX N m) := A.map fun x => ⟨x, J, z⟩
    have hUx_eq : U.map TaggedX.x = A := by
      dsimp only [U]; rw [List.map_map]; exact List.map_id A
    have hUlen : U.length = A.length := List.length_map _
    have hdev := gpw_moment_uniform_deviation_bound I J M S 1 E α ρ A B U
      hInd hJdisj hM1 (Nat.le_refl 1) hE1 hAdense hAne hBnd hBsub hBbig
      (hUx_eq ▸ hAnd)
      (fun u hu => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu; exact hx)
      (by omega)
      (fun u hu => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu; exact ⟨hJnil, hJnd, fun _ hv => hv⟩)
      hMbound
    have htot_eq : iSum B (fun y => iSum U (fun u => u.W y)) =
        ((2 ^ J.length : Nat) : Int) * (rectFiberCount A B z : Int) -
          ((A.length * B.length : Nat) : Int) := by
      rw [iSum_swap]
      have hmap : ∀ L : List (XDom N m),
          iSum (L.map fun x => (⟨x, J, z⟩ : TaggedX N m)) (fun u => iSum B fun y => u.W y) =
          iSum L (fun x => ((2 ^ J.length : Nat) : Int) *
            ((B.filter fun y => J.all fun v => y v (x v) == z v).length : Int) -
            (B.length : Int)) := by
        intro L
        induction L with
        | nil => rfl
        | cons x xs ih =>
            have hstep : iSum B (fun y => ({ x := x, K := J, ρK := z } : TaggedX N m).W y) =
                ((2 ^ J.length : Nat) : Int) *
                  ((B.filter fun y => J.all fun v => y v (x v) == z v).length : Int) -
                  (B.length : Int) := by
              dsimp only [TaggedX.W]
              rw [iSum_sub, iSum_mul_left, iSum_filter_indicator, iSum_const, Int.mul_one]
            simp only [List.map_cons]
            change iSum B (fun y => ({ x := x, K := J, ρK := z } : TaggedX N m).W y) +
                iSum (xs.map fun x => (⟨x, J, z⟩ : TaggedX N m)) (fun u => iSum B fun y => u.W y) =
                (((2 ^ J.length : Nat) : Int) *
                  ((B.filter fun y => J.all fun v => y v (x v) == z v).length : Int) -
                  (B.length : Int)) + _
            rw [hstep, ih]; rfl
      dsimp only [U]
      rw [hmap A, iSum_sub, iSum_mul_left, iSum_const, Int.natCast_mul]
      congr 1
      congr 1
      dsimp only [rectFiberCount]
      rw [← iSum_ofNat]
      refine iSum_congr fun x hxA => ?_
      rw [filter_indAssign_eq_free I J α ρ B hJcov hBsub x (hAfix x hxA) z hzI]
    dsimp only at hdev
    rw [htot_eq, hUlen] at hdev
    have hcast1 : -((A.length : ℝ) * (B.length : ℝ)) ≤
        ((2 : ℝ) ^ J.length * (rectFiberCount A B z : ℝ) -
          (A.length : ℝ) * (B.length : ℝ)) * (E : ℝ) := by
      have h := Int.cast_le (R := ℝ).mpr hdev.1
      push_cast at h
      linarith
    have hcast2 : ((2 : ℝ) ^ J.length * (rectFiberCount A B z : ℝ) -
          (A.length : ℝ) * (B.length : ℝ)) * (E : ℝ) ≤ (A.length : ℝ) * (B.length : ℝ) := by
      have h := Int.cast_le (R := ℝ).mpr hdev.2
      push_cast at h
      linarith
    rw [← abs_of_pos hEpos, ← abs_mul]
    exact abs_le.mpr ⟨hcast1, hcast2⟩

private theorem rectFiberCount_eq_zero_of_disagree {N m : Nat} (I : List (Fin N))
    (α : XDom N m) (ρ : Fin N → Bool) (A : List (XDom N m)) (B : List (YDom N m))
    (hAfix : ∀ x ∈ A, ∀ v ∈ I, x v = α v)
    (hBsub : ∀ y ∈ B, y ∈ yFiber I α ρ)
    (z : Assignment N) (hdis : ¬ ∀ v ∈ I, z v = ρ v) :
    rectFiberCount A B z = 0 := by
  dsimp only [rectFiberCount]
  have hzero : ∀ x ∈ A, (B.filter fun y => decide (indAssign x y = z)).length = 0 := by
    intro x hxA
    apply List.eq_nil_iff_length_eq_zero.mp
    rw [List.filter_eq_nil_iff]
    intro y hyB
    rw [decide_eq_true_eq]
    intro heq
    apply hdis
    intro v hvI
    have hv := congrFun heq v
    dsimp only [indAssign, indexGadget] at hv
    have hyI := List.all_eq_true.mp (List.mem_filter.mp (hBsub y hyB)).2 v hvI
    rw [← hv, hAfix x hxA v hvI, eq_of_beq hyI]
  have hcongr := natSum_congr_gen hzero
  rw [hcongr, natSum_const, Nat.mul_zero]

/-- **Dense Rectangle-to-Subcube Total Variation Theorem (`gpw_dense_rect_tv_close_subcube`):**
For any `M`-dense rectangle `(A, B)` with free coordinates `J = [n] \ I` and Bob deficit `≤ 2 ^ S`,
the induced distribution `p(z) = rectFiberCount A B z / (|A| · |B|)` of `indAssign x y` on
`Unif(A × B)` is supported on the subcube `C(I, ρ)`, agrees pointwise with `Unif(C(I, ρ))` up to
relative error `1 / E`, and has total variation distance at most `1 / E` from `Unif(C(I, ρ))`. -/
theorem gpw_dense_rect_tv_close_subcube {N m : Nat} (I J : List (Fin N)) (M S E : Nat)
    (α : XDom N m) (ρ : Fin N → Bool)
    (A : List (XDom N m)) (B : List (YDom N m))
    (hM1 : 1 ≤ M) (hE1 : 1 ≤ E)
    (hInd : I.Nodup) (hJnd : J.Nodup)
    (hJdisj : ∀ v ∈ J, v ∉ I) (hJcov : ∀ v : Fin N, v ∉ I → v ∈ J)
    (hAnd : A.Nodup) (hAne : A ≠ []) (hAfix : ∀ x ∈ A, ∀ v ∈ I, x v = α v)
    (hAdense : MDense A J M)
    (hBnd : B.Nodup) (hBsub : ∀ y ∈ B, y ∈ yFiber I α ρ)
    (hBbig : (yFiber I α ρ).length ≤ B.length * 2 ^ S)
    (hMbound : let r := 2 * (S / 2 + 2); 2 * r * 2 * (r * N) * (32 * E ^ 2) ≤ M ^ 4) :
    let induced : Assignment N → ℝ := fun z =>
      (rectFiberCount A B z : ℝ) / ((A.length : ℝ) * (B.length : ℝ))
    let subcubeUnif : Assignment N → ℝ := fun z =>
      if ∀ v ∈ I, z v = ρ v then ((2 : ℝ) ^ J.length)⁻¹ else 0
    (∀ z : Assignment N, |induced z - subcubeUnif z| ≤ subcubeUnif z / (E : ℝ)) ∧
    (1 / 2 : ℝ) * ∑ z : Assignment N, |induced z - subcubeUnif z| ≤ 1 / (E : ℝ) := by
  classical
  intro induced subcubeUnif
  have hYI_pos : 0 < (yFiber I α ρ).length := yFiber_length_pos I hInd α ρ
  have hBpos : 0 < B.length := by
    by_contra h0
    have heq0 : B.length = 0 := by omega
    rw [heq0, Nat.zero_mul] at hBbig; omega
  have hApos : 0 < A.length := List.length_pos_of_ne_nil hAne
  have hABpos : (0 : ℝ) < (A.length : ℝ) * (B.length : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hApos) (Nat.cast_pos.mpr hBpos)
  have h2Jpos : (0 : ℝ) < (2 : ℝ) ^ J.length := pow_pos (by norm_num) _
  have hpt : ∀ z : Assignment N, |induced z - subcubeUnif z| ≤ subcubeUnif z / (E : ℝ) := by
    intro z
    by_cases hzI : ∀ v ∈ I, z v = ρ v
    · dsimp only [induced, subcubeUnif]
      split_ifs
      have huf := gpw_dense_rect_uniform_fiber I J M S E α ρ A B hM1 hE1 hInd hJnd hJdisj hJcov
        hAnd hAne hAfix hAdense hBnd hBsub hBbig hMbound z hzI
      have hden : (0 : ℝ) < (2 : ℝ) ^ J.length * ((A.length : ℝ) * (B.length : ℝ)) :=
        mul_pos h2Jpos hABpos
      have hrew : (rectFiberCount A B z : ℝ) / ((A.length : ℝ) * (B.length : ℝ)) -
          ((2 : ℝ) ^ J.length)⁻¹ =
          ((2 : ℝ) ^ J.length * (rectFiberCount A B z : ℝ) - (A.length : ℝ) * (B.length : ℝ)) /
            ((2 : ℝ) ^ J.length * ((A.length : ℝ) * (B.length : ℝ))) := by
        field_simp [ne_of_gt h2Jpos, ne_of_gt hABpos]
      rw [hrew, abs_div, abs_of_pos hden, div_le_iff₀ hden]
      have hrhs : ((2 : ℝ) ^ J.length)⁻¹ / (E : ℝ) *
          ((2 : ℝ) ^ J.length * ((A.length : ℝ) * (B.length : ℝ))) =
          ((A.length : ℝ) * (B.length : ℝ)) / (E : ℝ) := by
        field_simp [ne_of_gt h2Jpos]
      rwa [hrhs]
    · dsimp only [induced, subcubeUnif]
      split_ifs
      rw [rectFiberCount_eq_zero_of_disagree I α ρ A B hAfix hBsub z hzI]
      simp
  refine ⟨hpt, ?_⟩
  have hcard_sub : (Finset.univ.filter fun z : Assignment N => ∀ v ∈ I, z v = ρ v).card =
      2 ^ J.length := by
    let e : {z : Assignment N // ∀ v ∈ I, z v = ρ v} ≃ (Fin J.length → Bool) :=
      { toFun := fun z i => z.val (J[i.val]'i.isLt)
        invFun := fun g =>
          ⟨fun v => if hv : v ∈ I then ρ v else
            match (List.finRange J.length).find? (fun i => decide (J[i.val]'i.isLt = v)) with
            | some i => g i
            | none => false,
           fun v hv => by simp [hv]⟩
        left_inv := fun z => by
          apply Subtype.ext
          funext v
          by_cases hv : v ∈ I
          · simp [hv, z.property v hv]
          · simp only [hv, ↓reduceDIte]
            have hvJ : v ∈ J := hJcov v hv
            obtain ⟨k, hk, hJk⟩ := List.mem_iff_getElem.mp hvJ
            have hex : ∃ i ∈ List.finRange J.length, decide (J[i.val]'i.isLt = v) = true :=
              ⟨⟨k, hk⟩, List.mem_finRange _, decide_eq_true hJk⟩
            cases hopt : (List.finRange J.length).find? (fun i => decide (J[i.val]'i.isLt = v)) with
            | none =>
                exfalso
                obtain ⟨i, hi, hit⟩ := hex
                have := List.find?_eq_none.mp hopt i hi
                rw [hit] at this; exact this rfl
            | some i =>
                have hfs := List.find?_some hopt
                have hiEq : J[i.val]'i.isLt = v := of_decide_eq_true hfs
                simp [hiEq]
        right_inv := fun g => by
          funext i
          have hvNI : J[i.val]'i.isLt ∉ I := hJdisj _ (List.getElem_mem _)
          simp only [hvNI, ↓reduceDIte]
          cases hopt : (List.finRange J.length).find?
              (fun j => decide (J[j.val]'j.isLt = J[i.val]'i.isLt)) with
          | none =>
              exfalso
              have := List.find?_eq_none.mp hopt i (List.mem_finRange i)
              simp at this
          | some j =>
              have hfs := List.find?_some hopt
              have hjEq : J[j.val]'j.isLt = J[i.val]'i.isLt := of_decide_eq_true hfs
              have hvalEq : j.val = i.val := (List.Nodup.getElem_inj_iff hJnd).mp hjEq
              have hji : j = i := Fin.ext hvalEq
              rw [hji] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hsum_unif : ∑ z : Assignment N, subcubeUnif z = 1 := by
    dsimp only [subcubeUnif]
    rw [← Finset.sum_filter, Finset.sum_const, hcard_sub, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (ne_of_gt h2Jpos)
  calc (1 / 2 : ℝ) * ∑ z : Assignment N, |induced z - subcubeUnif z|
      ≤ (1 / 2 : ℝ) * ∑ z : Assignment N, subcubeUnif z / (E : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hpt z) (by norm_num)
    _ = (1 / 2 : ℝ) * ((∑ z : Assignment N, subcubeUnif z) / (E : ℝ)) := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    _ = (1 / 2 : ℝ) * (1 / (E : ℝ)) := by rw [hsum_unif]
    _ ≤ 1 / (E : ℝ) := by
        have hnn : (0 : ℝ) ≤ 1 / (E : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg E)
        linarith

/-! ## Section 3: Complete Greedy Density-Restoring Partition & Bob Uniformity -/

private theorem sqrt_telescope_step {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a) :
    (a - b) / Real.sqrt a ≤ 2 * (Real.sqrt a - Real.sqrt b) := by
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsqb : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
  have hle : Real.sqrt b ≤ Real.sqrt a := Real.sqrt_le_sqrt hba
  have hdiff : a - b = (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := by
    have ha' : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt (le_of_lt ha)
    have hb' : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb
    nlinarith
  rw [div_le_iff₀ hsqa, hdiff]
  nlinarith

private def densityCarveFullAux {N m : Nat} (J : List (Fin N)) (M : Nat) (defX : XDom N m) :
    Nat → List (XDom N m) → List (CarvedPiece N m)
  | 0, _ => []
  | fuel + 1, R =>
      if R = [] then []
      else
        match findMaxViolation R J M with
        | none => [⟨[], defX, R⟩]
        | some (K, β) =>
            let P := R.filter (xAgree K β)
            let R' := R.filter fun x => !xAgree K β x
            ⟨K, β, P⟩ :: densityCarveFullAux J M defX fuel R'

/-- Complete greedy density-restoring partition: repeatedly carves maximal `M`-density violating
blocks from `R` until the remainder is `M`-dense (which is emitted with `K = []`), producing an
exact disjoint partition of `R` into `M`-dense pieces. -/
def densityCarveFull {N m : Nat} (J : List (Fin N)) (M : Nat) (defX : XDom N m)
    (R : List (XDom N m)) : List (CarvedPiece N m) :=
  densityCarveFullAux J M defX R.length R

private theorem densityCarveFullAux_spec {N m : Nat} (J : List (Fin N)) (M : Nat)
    (hJnd : J.Nodup) (hM1 : 1 ≤ M) (defX : XDom N m) :
    ∀ (fuel : Nat) (R : List (XDom N m)),
      R.length ≤ fuel → R.Nodup →
      let ps := densityCarveFullAux J M defX fuel R
      (ps.flatMap CarvedPiece.elems).Perm R ∧
      (ps.map fun p => p.elems.length).sum = R.length ∧
      (∀ p ∈ ps,
        p.K.Nodup ∧ (∀ v ∈ p.K, v ∈ J) ∧
        p.elems.Nodup ∧ p.elems ≠ [] ∧ (∀ x ∈ p.elems, x ∈ R) ∧
        (∀ x ∈ p.elems, ∀ v ∈ p.K, x v = p.β v) ∧
        MDense p.elems (J.filter fun v => decide (v ∉ p.K)) M) ∧
      (ps.map fun p =>
        (p.elems.length : ℝ) / Real.sqrt ((p.elems.length : ℝ) * (M : ℝ) ^ (4 * p.K.length))).sum ≤
        2 * Real.sqrt (R.length : ℝ)
  | 0, R, hfuel, _ => by
      have hRnil : R = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hRnil
      simp [densityCarveFullAux]
  | fuel + 1, R, hfuel, hRnd => by
      dsimp only [densityCarveFullAux]
      by_cases hRnil : R = []
      · subst hRnil
        simp
      · simp only [hRnil, ↓reduceIte]
        have hfm := findMaxViolation_spec R J M hJnd
        cases hopt : findMaxViolation R J M with
        | none =>
            rw [hopt] at hfm
            have hRpos : 0 < R.length := List.length_pos_of_ne_nil hRnil
            have hRposR : (0 : ℝ) < (R.length : ℝ) := Nat.cast_pos.mpr hRpos
            refine ⟨by simp, by simp, fun p hp => ?_, ?_⟩
            · rcases List.mem_singleton.mp hp with rfl
              refine ⟨List.nodup_nil, fun _ h => False.elim (List.not_mem_nil h), hRnd, hRnil,
                fun _ h => h, fun _ _ _ h => False.elim (List.not_mem_nil h), ?_⟩
              have hfeq : (J.filter fun v => decide (v ∉ ([] : List (Fin N)))) = J := by simp
              rwa [hfeq]
            · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                List.length_nil, Nat.mul_zero, pow_zero, mul_one]
              rw [div_le_iff₀ (Real.sqrt_pos.mpr hRposR)]
              have hsq : Real.sqrt (R.length : ℝ) * Real.sqrt (R.length : ℝ) = (R.length : ℝ) :=
                Real.mul_self_sqrt (le_of_lt hRposR)
              nlinarith
        | some kb =>
            obtain ⟨K, β⟩ := kb
            rw [hopt] at hfm
            obtain ⟨hKne, hKnd, hKsub, hviol, hPdense⟩ := hfm
            let P := R.filter (xAgree K β)
            let R' := R.filter fun x => !xAgree K β x
            have hperm_split : (P ++ R').Perm R := by
              dsimp only [P, R']
              clear * -
              induction R with
              | nil => simp
              | cons x xs ih =>
                  simp only [List.filter_cons]
                  cases xAgree K β x with
                  | true =>
                      simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
                      exact ih.cons x
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
                      exact (List.perm_middle.trans (ih.cons x))
            have hlen_split : P.length + R'.length = R.length := by
              have h := hperm_split.length_eq
              rwa [List.length_append] at h
            have hPpos : 0 < P.length := by
              by_contra h0
              have heq0 : P.length = 0 := by omega
              rw [heq0, Nat.zero_mul] at hviol; omega
            have hPne : P ≠ [] := List.ne_nil_of_length_pos hPpos
            have hR'le : R'.length ≤ fuel := by omega
            have hrec := densityCarveFullAux_spec J M hJnd hM1 defX fuel R' hR'le (hRnd.filter _)
            obtain ⟨hrec_perm, hrec_sum, hrec_all, hrec_sqrt⟩ := hrec
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [List.flatMap_cons]
              exact (List.Perm.append_left P hrec_perm).trans hperm_split
            · simp only [List.map_cons, List.sum_cons]
              rw [hrec_sum, hlen_split]
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · refine ⟨hKnd, hKsub, hRnd.filter _, hPne, fun x hx => (List.mem_filter.mp hx).1,
                  fun x hx v hv => eq_of_beq (List.all_eq_true.mp (List.mem_filter.mp hx).2 v hv),
                  hPdense⟩
              · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hrec_all p hp'
                exact ⟨a1, a2, a3, a4, fun x hx => (List.mem_filter.mp (a5 x hx)).1, a6, a7⟩
            · simp only [List.map_cons, List.sum_cons]
              have hRposR : (0 : ℝ) < (R.length : ℝ) :=
                Nat.cast_pos.mpr (List.length_pos_of_ne_nil hRnil)
              have hviolR : (R.length : ℝ) ≤ (P.length : ℝ) * (M : ℝ) ^ (4 * K.length) := by
                have hnat := Nat.le_of_lt hviol
                have hcast := Nat.cast_le (α := ℝ).mpr hnat
                simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
              have hsqrt_le : Real.sqrt (R.length : ℝ) ≤
                  Real.sqrt ((P.length : ℝ) * (M : ℝ) ^ (4 * K.length)) :=
                Real.sqrt_le_sqrt hviolR
              have hterm : (P.length : ℝ) / Real.sqrt ((P.length : ℝ) * (M : ℝ) ^ (4 * K.length)) ≤
                  (P.length : ℝ) / Real.sqrt (R.length : ℝ) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg P.length) (Real.sqrt_pos.mpr hRposR) hsqrt_le
              have hP_sub : (P.length : ℝ) = (R.length : ℝ) - (R'.length : ℝ) := by
                have hcast : (P.length : ℝ) + (R'.length : ℝ) = (R.length : ℝ) := by
                  exact_mod_cast hlen_split
                linarith
              have htel := sqrt_telescope_step hRposR (Nat.cast_nonneg R'.length)
                (Nat.cast_le.mpr (by omega : R'.length ≤ R.length))
              rw [← hP_sub] at htel
              linarith

/-- Complete specification of `densityCarveFull`: exact disjoint partition of `R` into nonempty
`M`-dense pieces together with the telescoping square-root potential bound `≤ 2 √|R|`. -/
theorem densityCarveFull_spec {N m : Nat} (J : List (Fin N)) (M : Nat)
    (hJnd : J.Nodup) (hM1 : 1 ≤ M) (defX : XDom N m)
    (R : List (XDom N m)) (hRnd : R.Nodup) :
    let ps := densityCarveFull J M defX R
    (ps.flatMap CarvedPiece.elems).Perm R ∧
    (ps.map fun p => p.elems.length).sum = R.length ∧
    (∀ p ∈ ps,
      p.K.Nodup ∧ (∀ v ∈ p.K, v ∈ J) ∧
      p.elems.Nodup ∧ p.elems ≠ [] ∧ (∀ x ∈ p.elems, x ∈ R) ∧
      (∀ x ∈ p.elems, ∀ v ∈ p.K, x v = p.β v) ∧
      MDense p.elems (J.filter fun v => decide (v ∉ p.K)) M) ∧
    (ps.map fun p =>
      (p.elems.length : ℝ) / Real.sqrt ((p.elems.length : ℝ) * (M : ℝ) ^ (4 * p.K.length))).sum ≤
      2 * Real.sqrt (R.length : ℝ) :=
  densityCarveFullAux_spec J M hJnd hM1 defX R.length R (Nat.le_refl _) hRnd

/-- Computable Bob-uniformity check for a carved piece `p` at precision `1 / E`: verifies that for
every Boolean pattern `ρK ∈ allBoolOn p.K`, the Bob slice `B_p(ρK)` has size within `(1 ± 1/E)`
of `|B| / 2^{|p.K|}`. -/
def pieceBobUniformB {N m : Nat} (E : Nat) (B : List (YDom N m)) (p : CarvedPiece N m) : Bool :=
  (allBoolOn p.K).all fun ρK =>
    let cnt := (B.filter fun y => p.K.all fun v => y v (p.β v) == ρK v).length
    let lhs := 2 ^ p.K.length * cnt
    decide (E * B.length ≤ E * lhs + B.length ∧ E * lhs ≤ E * B.length + B.length)

private theorem list_all_eq_of_mem {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.all_cons, h a List.mem_cons_self,
        ih fun x hx => h x (List.mem_cons_of_mem a hx)]

private theorem pieceBobUniformB_true_iff_all_rho {N m : Nat} (E : Nat) (B : List (YDom N m))
    (p : CarvedPiece N m) (hpKnd : p.K.Nodup)
    (ht : pieceBobUniformB E B p = true) (ρ' : Fin N → Bool) :
    let cnt := (B.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v).length
    let lhs := 2 ^ p.K.length * cnt
    E * B.length ≤ E * lhs + B.length ∧ E * lhs ≤ E * B.length + B.length := by
  obtain ⟨ρK, hρKmem, hρKag⟩ := exists_mem_allBoolOn_agree p.K hpKnd ρ'
  dsimp only [pieceBobUniformB] at ht
  have hdec := of_decide_eq_true (List.all_eq_true.mp ht ρK hρKmem)
  have hfilt : (B.filter fun y => p.K.all fun v => y v (p.β v) == ρK v) =
      (B.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v) :=
    List.filter_congr fun y _ => list_all_eq_of_mem fun v hv => by rw [hρKag v hv]
  simpa only [hfilt] using hdec

private def pieceLowBadB {N m : Nat} (E : Nat) (B : List (YDom N m)) (p : CarvedPiece N m) : Bool :=
  (allBoolOn p.K).any fun ρK =>
    let cnt := (B.filter fun y => p.K.all fun v => y v (p.β v) == ρK v).length
    decide (E * (2 ^ p.K.length * cnt) + B.length < E * B.length)

private def pieceHighBadB {N m : Nat} (E : Nat) (B : List (YDom N m)) (p : CarvedPiece N m) : Bool :=
  (allBoolOn p.K).any fun ρK =>
    let cnt := (B.filter fun y => p.K.all fun v => y v (p.β v) == ρK v).length
    decide (E * B.length + B.length < E * (2 ^ p.K.length * cnt))

private def pickLowBadRho {N m : Nat} (E : Nat) (B : List (YDom N m)) (p : CarvedPiece N m) :
    Fin N → Bool :=
  ((allBoolOn p.K).find? fun ρK =>
    let cnt := (B.filter fun y => p.K.all fun v => y v (p.β v) == ρK v).length
    decide (E * (2 ^ p.K.length * cnt) + B.length < E * B.length)).getD (fun _ => false)

private def pickHighBadRho {N m : Nat} (E : Nat) (B : List (YDom N m)) (p : CarvedPiece N m) :
    Fin N → Bool :=
  ((allBoolOn p.K).find? fun ρK =>
    let cnt := (B.filter fun y => p.K.all fun v => y v (p.β v) == ρK v).length
    decide (E * B.length + B.length < E * (2 ^ p.K.length * cnt))).getD (fun _ => false)

private theorem pieceBobUniformB_false_or {N m : Nat} (E : Nat) (B : List (YDom N m))
    (p : CarvedPiece N m) (hf : pieceBobUniformB E B p = false) :
    pieceLowBadB E B p = true ∨ pieceHighBadB E B p = true := by
  dsimp only [pieceBobUniformB] at hf
  have hex : ∃ ρK ∈ allBoolOn p.K,
      let cnt := (B.filter fun y => p.K.all fun v => y v (p.β v) == ρK v).length
      let lhs := 2 ^ p.K.length * cnt
      ¬ (E * B.length ≤ E * lhs + B.length ∧ E * lhs ≤ E * B.length + B.length) := by
    by_contra hnone
    push Not at hnone
    have ht : ((allBoolOn p.K).all fun ρK =>
        let cnt := (B.filter fun y => p.K.all fun v => y v (p.β v) == ρK v).length
        let lhs := 2 ^ p.K.length * cnt
        decide (E * B.length ≤ E * lhs + B.length ∧ E * lhs ≤ E * B.length + B.length)) = true :=
      List.all_eq_true.mpr fun ρK hmem => decide_eq_true (hnone ρK hmem)
    rw [ht] at hf; cases hf
  obtain ⟨ρK, hmem, hnot⟩ := hex
  by_cases h1 : E * (2 ^ p.K.length * (B.filter fun y => p.K.all fun v => y v (p.β v) == ρK v).length) +
      B.length < E * B.length
  · left; exact List.any_eq_true.mpr ⟨ρK, hmem, decide_eq_true h1⟩
  · right
    have h2 : E * B.length + B.length <
        E * (2 ^ p.K.length * (B.filter fun y => p.K.all fun v => y v (p.β v) == ρK v).length) := by
      omega
    exact List.any_eq_true.mpr ⟨ρK, hmem, decide_eq_true h2⟩

private theorem pieceBobUniformB_nil {N m : Nat} (E : Nat) (B : List (YDom N m))
    (p : CarvedPiece N m) (hK : p.K = []) : pieceBobUniformB E B p = true := by
  dsimp only [pieceBobUniformB]
  rw [hK]
  simp [allBoolOn]

private theorem pickLowBadRho_spec {N m : Nat} (E : Nat) (B : List (YDom N m))
    (p : CarvedPiece N m) (ht : pieceLowBadB E B p = true) :
    E * (2 ^ p.K.length *
      (B.filter fun y => p.K.all fun v => y v (p.β v) == pickLowBadRho E B p v).length) +
      B.length < E * B.length := by
  obtain ⟨ρ0, hρ0mem, hρ0⟩ := List.any_eq_true.mp ht
  dsimp only [pickLowBadRho]
  cases hopt : (allBoolOn p.K).find? fun ρK =>
      decide (E * (2 ^ p.K.length *
        (B.filter fun y => p.K.all fun v => y v (p.β v) == ρK v).length) +
        B.length < E * B.length) with
  | none =>
      have := List.find?_eq_none.mp hopt ρ0 hρ0mem
      rw [hρ0] at this; exact False.elim (this rfl)
  | some ρ =>
      have hfs := List.find?_some hopt
      exact of_decide_eq_true hfs

private theorem pickHighBadRho_spec {N m : Nat} (E : Nat) (B : List (YDom N m))
    (p : CarvedPiece N m) (ht : pieceHighBadB E B p = true) :
    E * B.length + B.length <
      E * (2 ^ p.K.length *
        (B.filter fun y => p.K.all fun v => y v (p.β v) == pickHighBadRho E B p v).length) := by
  obtain ⟨ρ0, hρ0mem, hρ0⟩ := List.any_eq_true.mp ht
  dsimp only [pickHighBadRho]
  cases hopt : (allBoolOn p.K).find? fun ρK =>
      decide (E * B.length + B.length < E * (2 ^ p.K.length *
        (B.filter fun y => p.K.all fun v => y v (p.β v) == ρK v).length)) with
  | none =>
      have := List.find?_eq_none.mp hopt ρ0 hρ0mem
      rw [hρ0] at this; exact False.elim (this rfl)
  | some ρ =>
      have hfs := List.find?_some hopt
      exact of_decide_eq_true hfs

private theorem iSum_strict_lt_of_all_lt_gen {α : Type} (L : List α) (hL : L ≠ []) (f g : α → Int)
    (h : ∀ x ∈ L, f x < g x) : iSum L f < iSum L g := by
  revert hL h
  induction L with
  | nil => intro hL _; exact False.elim (hL rfl)
  | cons x xs ih =>
      intro _ h
      have h1 := h x List.mem_cons_self
      cases xs with
      | nil => simp only [iSum, List.foldr_cons, List.foldr_nil, Int.add_zero]; exact h1
      | cons y ys =>
          have h2 := ih (by simp) (fun z hz => h z (List.mem_cons_of_mem x hz))
          change f x + iSum (y :: ys) f < g x + iSum (y :: ys) g; omega

private theorem flatMap_map_taggedX_eq {N m : Nat} (ps : List (CarvedPiece N m))
    (rhoFn : CarvedPiece N m → Fin N → Bool) :
    (ps.flatMap fun p => p.elems.map fun x => (⟨x, p.K, rhoFn p⟩ : TaggedX N m)).map TaggedX.x =
      ps.flatMap CarvedPiece.elems := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.map_append, ih, List.map_map]
      congr 1
      exact List.map_id _

private theorem flatMap_length_eq_sum_map {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map fun a => (f a).length).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [List.flatMap_cons, List.length_append, ih]

private theorem bad_bob_side_bound {N m : Nat} (I J : List (Fin N)) (M S C_U E : Nat)
    (α : XDom N m) (ρ : Fin N → Bool)
    (A : List (XDom N m)) (B : List (YDom N m)) (ps : List (CarvedPiece N m))
    (isBad : CarvedPiece N m → Bool) (pickRho : CarvedPiece N m → Fin N → Bool) (hiSide : Bool)
    (hInd : I.Nodup) (hJdisj : ∀ v ∈ J, v ∉ I)
    (hM1 : 1 ≤ M) (hCU1 : 1 ≤ C_U) (hE1 : 1 ≤ E)
    (hMd : MDense A J M) (hAne : A ≠ [])
    (hBnd : B.Nodup) (hBsub : ∀ y ∈ B, y ∈ yFiber I α ρ)
    (hBbig : (yFiber I α ρ).length ≤ B.length * 2 ^ S)
    (hpall : ∀ p ∈ ps,
      p.K.Nodup ∧ (∀ v ∈ p.K, v ∈ J) ∧
      (∀ x ∈ p.elems, x ∈ A) ∧ (∀ x ∈ p.elems, ∀ v ∈ p.K, x v = p.β v))
    (hflat_nd : (ps.flatMap CarvedPiece.elems).Nodup)
    (hMbound : let r := 2 * (S / 2 + 2); 2 * r * (2 * C_U) * (r * N) * (32 * E ^ 2) ≤ M ^ 4)
    (hside : ∀ p ∈ ps, isBad p = true →
      p.K ≠ [] ∧
      let cnt := (B.filter fun y => p.K.all fun v => y v (p.β v) == pickRho p v).length
      if hiSide then (B.length : Int) < (E : Int) * (((2 ^ p.K.length : Nat) : Int) * (cnt : Int) - (B.length : Int))
      else (E : Int) * (((2 ^ p.K.length : Nat) : Int) * (cnt : Int) - (B.length : Int)) < -(B.length : Int)) :
    ((ps.filter isBad).map fun p => p.elems.length).sum * C_U < A.length := by
  let psBad := ps.filter isBad
  by_contra hge
  have hbig : A.length ≤ C_U * (psBad.map fun p => p.elems.length).sum := by
    dsimp only [psBad]; rw [Nat.mul_comm]; omega
  let U : List (TaggedX N m) := psBad.flatMap fun p => p.elems.map fun x => ⟨x, p.K, pickRho p⟩
  have hUx_eq : U.map TaggedX.x = psBad.flatMap CarvedPiece.elems :=
    flatMap_map_taggedX_eq psBad pickRho
  have hUlen : U.length = (psBad.map fun p => p.elems.length).sum := by
    rw [← List.length_map (f := TaggedX.x), hUx_eq, flatMap_length_eq_sum_map]
  have hUx_nd : (U.map TaggedX.x).Nodup := by
    rw [hUx_eq]
    exact hflat_nd.sublist (List.Sublist.flatMap List.filter_sublist CarvedPiece.elems)
  have hUx_sub : ∀ u ∈ U, u.x ∈ A := fun u hu => by
    obtain ⟨p, hp, hup⟩ := List.mem_flatMap.mp hu
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hup
    exact (hpall p (List.mem_filter.mp hp).1).2.2.1 x hx
  have hUK : ∀ u ∈ U, u.K ≠ [] ∧ u.K.Nodup ∧ ∀ v ∈ u.K, v ∈ J := fun u hu => by
    obtain ⟨p, hp, hup⟩ := List.mem_flatMap.mp hu
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hup
    obtain ⟨hpIn, hpBad⟩ := List.mem_filter.mp hp
    exact ⟨(hside p hpIn hpBad).1, (hpall p hpIn).1, (hpall p hpIn).2.1⟩
  have hdev := gpw_moment_uniform_deviation_bound I J M S C_U E α ρ A B U
    hInd hJdisj hM1 hCU1 hE1 hMd hAne hBnd hBsub hBbig hUx_nd hUx_sub
    (hUlen ▸ hbig) hUK hMbound
  have hUpos : 0 < U.length := by
    have hApos := List.length_pos_of_ne_nil hAne
    by_contra h0; have : U.length = 0 := by omega
    rw [this] at hUlen; rw [← hUlen, Nat.mul_zero] at hbig; omega
  have hUne : U ≠ [] := List.ne_nil_of_length_pos hUpos
  have hWrew : ∀ p ∈ ps, ∀ x ∈ p.elems,
      iSum B (fun y => ({ x := x, K := p.K, ρK := pickRho p } : TaggedX N m).W y) =
        ((2 ^ p.K.length : Nat) : Int) *
          ((B.filter fun y => p.K.all fun v => y v (p.β v) == pickRho p v).length : Int) -
          (B.length : Int) := fun p hp x hx => by
    have hfix := (hpall p hp).2.2.2 x hx
    have hfilt : (B.filter fun y => p.K.all fun v => y v (x v) == pickRho p v) =
        (B.filter fun y => p.K.all fun v => y v (p.β v) == pickRho p v) :=
      List.filter_congr fun y _ => list_all_eq_of_mem fun v hv => by rw [hfix v hv]
    dsimp only [TaggedX.W]
    rw [iSum_sub, iSum_mul_left, iSum_filter_indicator, hfilt, iSum_const, Int.mul_one]
  cases hiSide with
  | false =>
      have hWlt : ∀ u ∈ U, (E : Int) * iSum B (fun y => u.W y) < -(B.length : Int) := fun u hu => by
        obtain ⟨p, hp, hup⟩ := List.mem_flatMap.mp hu
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hup
        obtain ⟨hpIn, hpBad⟩ := List.mem_filter.mp hp
        rw [hWrew p hpIn x hx]
        simpa using (hside p hpIn hpBad).2
      have htot_lt : (E : Int) * iSum B (fun y => iSum U fun u => u.W y) <
          -(((U.length * B.length : Nat) : Int)) := by
        rw [iSum_swap, ← iSum_mul_left]
        have hlt := iSum_strict_lt_of_all_lt_gen U hUne
          (fun u => (E : Int) * iSum B (fun y => u.W y)) (fun _ => -(B.length : Int)) hWlt
        rw [iSum_const, Int.mul_neg] at hlt
        simpa only [Int.natCast_mul] using hlt
      exact absurd hdev.1 (not_le_of_gt htot_lt)
  | true =>
      have hWgt : ∀ u ∈ U, (B.length : Int) < (E : Int) * iSum B (fun y => u.W y) := fun u hu => by
        obtain ⟨p, hp, hup⟩ := List.mem_flatMap.mp hu
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hup
        obtain ⟨hpIn, hpBad⟩ := List.mem_filter.mp hp
        rw [hWrew p hpIn x hx]
        simpa using (hside p hpIn hpBad).2
      have htot_gt : ((U.length * B.length : Nat) : Int) <
          (E : Int) * iSum B (fun y => iSum U fun u => u.W y) := by
        rw [iSum_swap, ← iSum_mul_left]
        have hlt := iSum_strict_lt_of_all_lt_gen U hUne
          (fun _ => (B.length : Int)) (fun u => (E : Int) * iSum B (fun y => u.W y)) hWgt
        rw [iSum_const] at hlt
        simpa only [Int.natCast_mul] using hlt
      exact absurd hdev.2 (not_le_of_gt htot_gt)

/-- **Carved-Piece Bad-Bob-Fraction Bound (`gpw_carved_pieces_bad_bob_bound`):**
For any `M`-dense set `A` on `J`, large `B ⊆ yFiber I α ρ` (`|Y_I| ≤ |B| · 2 ^ S`), and disjoint
carved partition `ps` of `A` (`2 * r * (2 * C_U) * (r * N) * (32 * E ^ 2) ≤ M ^ 4`), the total
Alice mass of pieces failing `pieceBobUniformB E B` is strictly less than `2 * A.length / C_U`. -/
theorem gpw_carved_pieces_bad_bob_bound {N m : Nat} (I J : List (Fin N)) (M S C_U E : Nat)
    (α : XDom N m) (ρ : Fin N → Bool)
    (A : List (XDom N m)) (B : List (YDom N m)) (ps : List (CarvedPiece N m))
    (hInd : I.Nodup) (hJdisj : ∀ v ∈ J, v ∉ I)
    (hM1 : 1 ≤ M) (hCU1 : 1 ≤ C_U) (hE1 : 1 ≤ E)
    (hMd : MDense A J M) (hAne : A ≠ [])
    (hBnd : B.Nodup) (hBsub : ∀ y ∈ B, y ∈ yFiber I α ρ)
    (hBbig : (yFiber I α ρ).length ≤ B.length * 2 ^ S)
    (hpall : ∀ p ∈ ps,
      p.K.Nodup ∧ (∀ v ∈ p.K, v ∈ J) ∧
      (∀ x ∈ p.elems, x ∈ A) ∧ (∀ x ∈ p.elems, ∀ v ∈ p.K, x v = p.β v))
    (hflat_nd : (ps.flatMap CarvedPiece.elems).Nodup)
    (hMbound : let r := 2 * (S / 2 + 2); 2 * r * (2 * C_U) * (r * N) * (32 * E ^ 2) ≤ M ^ 4) :
    ((ps.filter fun p => !pieceBobUniformB E B p).map fun p => p.elems.length).sum * C_U <
      2 * A.length := by
  have hlow_lt := bad_bob_side_bound I J M S C_U E α ρ A B ps (pieceLowBadB E B) (pickLowBadRho E B)
    false hInd hJdisj hM1 hCU1 hE1 hMd hAne hBnd hBsub hBbig hpall hflat_nd hMbound fun p _ hpLow => by
      have hspec := pickLowBadRho_spec E B p hpLow
      refine ⟨fun hnil => by rw [hnil] at hspec; simp at hspec, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcast := Int.ofNat_lt.mpr hspec
      simp only [Int.natCast_add, Int.natCast_mul] at hcast
      linarith
  have hhigh_lt := bad_bob_side_bound I J M S C_U E α ρ A B ps (pieceHighBadB E B) (pickHighBadRho E B)
    true hInd hJdisj hM1 hCU1 hE1 hMd hAne hBnd hBsub hBbig hpall hflat_nd hMbound fun p _ hpHigh => by
      have hspec := pickHighBadRho_spec E B p hpHigh
      refine ⟨fun hnil => by rw [hnil] at hspec; simp at hspec, ?_⟩
      simp only [↓reduceIte]
      have hcast := Int.ofNat_lt.mpr hspec
      simp only [Int.natCast_add, Int.natCast_mul] at hcast
      linarith
  have hcov : ((ps.filter fun p => !pieceBobUniformB E B p).map fun p => p.elems.length).sum ≤
      ((ps.filter (pieceLowBadB E B)).map fun p => p.elems.length).sum +
      ((ps.filter (pieceHighBadB E B)).map fun p => p.elems.length).sum := by
    clear hlow_lt hhigh_lt hpall hflat_nd
    induction ps with
    | nil => simp
    | cons p rest ih =>
        simp only [List.filter_cons]
        cases hpu : pieceBobUniformB E B p with
        | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases pieceLowBadB E B p <;> cases pieceHighBadB E B p <;> simp <;> omega
        | false =>
            simp only [Bool.not_false, ↓reduceIte, List.map_cons, List.sum_cons]
            rcases pieceBobUniformB_false_or E B p hpu with hL | hH
            · rw [hL]; cases pieceHighBadB E B p <;> simp <;> omega
            · rw [hH]; cases pieceLowBadB E B p <;> simp <;> omega
  have hmul := Nat.mul_le_mul_right C_U hcov
  rw [Nat.add_mul] at hmul
  omega

/-! ## Section 4: Top-Down Randomized Simulation & Main GPW 2020 Lifting Theorems -/

/-- Exact event count `|{(x, y) ∈ A × B : indAssign x y = z ∧ F (P.eval x y) = true}|`. -/
def rectEventCount {N m : Nat} {α : Type} (P : DetCommProtocol (XDom N m) (YDom N m) α)
    (A : List (XDom N m)) (B : List (YDom N m)) (z : Assignment N) (F : α → Bool) : Nat :=
  natSum A fun x => (B.filter fun y => decide (indAssign x y = z) && F (P.eval x y)).length

/-- Conditional probability that `F (P.eval x y) = true` when `(x, y)` is drawn uniformly from
`(A × B) ∩ Ind^{-1}(z)` (defined as `0` if the fiber is empty). -/
noncomputable def rectTrueProb {N m : Nat} {α : Type}
    (P : DetCommProtocol (XDom N m) (YDom N m) α)
    (A : List (XDom N m)) (B : List (YDom N m)) (z : Assignment N) (F : α → Bool) : ℝ :=
  (rectEventCount P A B z F : ℝ) / (rectFiberCount A B z : ℝ)

private theorem rectEventCount_le_fiber {N m : Nat} {α : Type}
    (P : DetCommProtocol (XDom N m) (YDom N m) α)
    (A : List (XDom N m)) (B : List (YDom N m)) (z : Assignment N) (F : α → Bool) :
    rectEventCount P A B z F ≤ rectFiberCount A B z := by
  dsimp only [rectEventCount, rectFiberCount]
  refine natSum_le_natSum fun x _ => ?_
  have hsub : (B.filter fun y => decide (indAssign x y = z) && F (P.eval x y)).length ≤
      (B.filter fun y => decide (indAssign x y = z)).length := by
    clear * -
    induction B with
    | nil => simp
    | cons y ys ih =>
        simp only [List.filter_cons]
        cases decide (indAssign x y = z) <;> cases F (P.eval x y) <;> simp <;> omega
  exact hsub

private theorem rectTrueProb_bounds {N m : Nat} {α : Type}
    (P : DetCommProtocol (XDom N m) (YDom N m) α)
    (A : List (XDom N m)) (B : List (YDom N m)) (z : Assignment N) (F : α → Bool) :
    0 ≤ rectTrueProb P A B z F ∧ rectTrueProb P A B z F ≤ 1 := by
  dsimp only [rectTrueProb]
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · by_cases h0 : rectFiberCount A B z = 0
    · rw [h0, Nat.cast_zero, div_zero]; norm_num
    · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
      exact Nat.cast_le.mpr (rectEventCount_le_fiber P A B z F)

private theorem mixture_event_diff_le {ι : Type} (L : List ι) (p q P Q : ι → ℝ)
    (_hp_nn : ∀ i ∈ L, 0 ≤ p i) (hq_nn : ∀ i ∈ L, 0 ≤ q i)
    (hp_sum : (L.map p).sum = 1) (hq_sum : (L.map q).sum = 1)
    (hP_b : ∀ i ∈ L, 0 ≤ P i ∧ P i ≤ 1) :
    |(L.map fun i => p i * P i).sum - (L.map fun i => q i * Q i).sum| ≤
      (1 / 2 : ℝ) * (L.map fun i => |p i - q i|).sum +
        (L.map fun i => q i * |P i - Q i|).sum := by
  have hsplit : (L.map fun i => p i * P i).sum - (L.map fun i => q i * Q i).sum =
      (L.map fun i => (p i - q i) * P i).sum + (L.map fun i => q i * (P i - Q i)).sum := by
    clear _hp_nn hq_nn hp_sum hq_sum hP_b
    induction L with
    | nil => simp
    | cons i rest ih => simp only [List.map_cons, List.sum_cons] at ih ⊢; linarith
  have hterm2 : |(L.map fun i => q i * (P i - Q i)).sum| ≤
      (L.map fun i => q i * |P i - Q i|).sum := by
    clear hsplit _hp_nn hp_sum hq_sum hP_b
    induction L with
    | nil => simp
    | cons i rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 : |q i * (P i - Q i)| = q i * |P i - Q i| := by
          rw [abs_mul, abs_of_nonneg (hq_nn i List.mem_cons_self)]
        have h2 := ih fun j hj => hq_nn j (List.mem_cons_of_mem i hj)
        linarith [abs_add_le (q i * (P i - Q i)) (rest.map fun j => q j * (P j - Q j)).sum]
  have hzero_diff : (L.map fun i => p i - q i).sum = 0 := by
    have hsub : (L.map fun i => p i - q i).sum = (L.map p).sum - (L.map q).sum := by
      clear * -
      induction L with
      | nil => simp
      | cons i rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [hsub, hp_sum, hq_sum, sub_self]
  have hhi : (L.map fun i => (p i - q i) * P i).sum ≤
      (1 / 2 : ℝ) * (L.map fun i => |p i - q i|).sum := by
    have hpt : (L.map fun i => (p i - q i) * P i).sum ≤
        (L.map fun i => (1 / 2 : ℝ) * |p i - q i| + (1 / 2 : ℝ) * (p i - q i)).sum := by
      clear hsplit hterm2 hzero_diff _hp_nn hq_nn hp_sum hq_sum
      induction L with
      | nil => simp
      | cons i rest ih =>
          simp only [List.map_cons, List.sum_cons]
          have ⟨hP0, hP1⟩ := hP_b i List.mem_cons_self
          have h1 : (p i - q i) * P i ≤ (1 / 2 : ℝ) * |p i - q i| + (1 / 2 : ℝ) * (p i - q i) := by
            rcases le_total 0 (p i - q i) with hpos | hneg
            · rw [abs_of_nonneg hpos]; nlinarith
            · rw [abs_of_nonpos hneg]; nlinarith
          linarith [ih fun j hj => hP_b j (List.mem_cons_of_mem i hj)]
    have hlin : (L.map fun i => (1 / 2 : ℝ) * |p i - q i| + (1 / 2 : ℝ) * (p i - q i)).sum =
        (1 / 2 : ℝ) * (L.map fun i => |p i - q i|).sum +
        (1 / 2 : ℝ) * (L.map fun i => p i - q i).sum := by
      clear * -
      induction L with
      | nil => simp
      | cons i rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    linarith [hpt, hlin, hzero_diff]
  have hlo : -((1 / 2 : ℝ) * (L.map fun i => |p i - q i|).sum) ≤
      (L.map fun i => (p i - q i) * P i).sum := by
    have hpt : (L.map fun i => (q i - p i) * P i).sum ≤
        (L.map fun i => (1 / 2 : ℝ) * |p i - q i| - (1 / 2 : ℝ) * (p i - q i)).sum := by
      clear hsplit hterm2 hzero_diff hhi _hp_nn hq_nn hp_sum hq_sum
      induction L with
      | nil => simp
      | cons i rest ih =>
          simp only [List.map_cons, List.sum_cons]
          have ⟨hP0, hP1⟩ := hP_b i List.mem_cons_self
          have h1 : (q i - p i) * P i ≤ (1 / 2 : ℝ) * |p i - q i| - (1 / 2 : ℝ) * (p i - q i) := by
            rcases le_total 0 (p i - q i) with hpos | hneg
            · rw [abs_of_nonneg hpos]; nlinarith
            · rw [abs_of_nonpos hneg]; nlinarith
          linarith [ih fun j hj => hP_b j (List.mem_cons_of_mem i hj)]
    have hneg : (L.map fun i => (q i - p i) * P i).sum =
        -(L.map fun i => (p i - q i) * P i).sum := by
      clear * -
      induction L with
      | nil => simp
      | cons i rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have hlin : (L.map fun i => (1 / 2 : ℝ) * |p i - q i| - (1 / 2 : ℝ) * (p i - q i)).sum =
        (1 / 2 : ℝ) * (L.map fun i => |p i - q i|).sum -
        (1 / 2 : ℝ) * (L.map fun i => p i - q i).sum := by
      clear * -
      induction L with
      | nil => simp
      | cons i rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    linarith [hpt, hneg, hlin, hzero_diff]
  have hterm1 : |(L.map fun i => (p i - q i) * P i).sum| ≤
      (1 / 2 : ℝ) * (L.map fun i => |p i - q i|).sum := abs_le.mpr ⟨hlo, hhi⟩
  rw [hsplit]
  linarith [abs_add_le (L.map fun i => (p i - q i) * P i).sum
    (L.map fun i => q i * (P i - Q i)).sum]

private theorem ratio_approx_bob {a b a' b' E : ℝ}
    (hE : 4 ≤ E) (hb : 0 < b) (hb' : 0 ≤ b')
    (ha : |a - b| ≤ b / E) (ha' : |a' - b'| ≤ b' / E) :
    |a' / a - b' / b| ≤ (3 / E) * (b' / b) := by
  have hEpos : 0 < E := by linarith
  have ha_lo : (3 / 4 : ℝ) * b ≤ a := by
    have h := (abs_le.mp ha).1
    have hdiv : b / E ≤ b / 4 := div_le_div_of_nonneg_left (le_of_lt hb) (by norm_num) hE
    linarith
  have ha_pos : 0 < a := by linarith
  have hnum : |a' * b - b' * a| ≤ (2 / E) * (b' * b) := by
    have hrew : a' * b - b' * a = b * (a' - b') + b' * (b - a) := by ring
    rw [hrew]
    have h1 : |b * (a' - b')| ≤ b * (b' / E) := by
      rw [abs_mul, abs_of_pos hb]; exact mul_le_mul_of_nonneg_left ha' (le_of_lt hb)
    have h2 : |b' * (b - a)| ≤ b' * (b / E) := by
      rw [abs_mul, abs_of_nonneg hb', abs_sub_comm]
      exact mul_le_mul_of_nonneg_left ha hb'
    have h3 : b * (b' / E) + b' * (b / E) = (2 / E) * (b' * b) := by ring
    linarith [abs_add_le (b * (a' - b')) (b' * (b - a))]
  have heq : a' / a - b' / b = (a' * b - b' * a) / (a * b) := by
    field_simp [ne_of_gt ha_pos, ne_of_gt hb]
  rw [heq, abs_div, abs_of_pos (mul_pos ha_pos hb), div_le_iff₀ (mul_pos ha_pos hb)]
  have hscale : (2 / E) * (b' * b) ≤ (3 / E) * (b' / b) * ((3 / 4 : ℝ) * b * b) := by
    have hrhs : (3 / E) * (b' / b) * ((3 / 4 : ℝ) * b * b) = (9 / 4 / E) * (b' * b) := by
      field_simp [ne_of_gt hb, ne_of_gt hEpos]; ring
    rw [hrhs]
    have hnn : 0 ≤ (b' * b) / E := div_nonneg (mul_nonneg hb' (le_of_lt hb)) (le_of_lt hEpos)
    have h1 : (2 / E) * (b' * b) = 2 * ((b' * b) / E) := by ring
    have h2 : (9 / 4 / E) * (b' * b) = (9 / 4) * ((b' * b) / E) := by ring
    linarith
  have hmono : (3 / E) * (b' / b) * ((3 / 4 : ℝ) * b * b) ≤ (3 / E) * (b' / b) * (a * b) := by
    apply mul_le_mul_of_nonneg_left
    · exact mul_le_mul_of_nonneg_right ha_lo (le_of_lt hb)
    · exact mul_nonneg (div_nonneg (by norm_num) (le_of_lt hEpos))
        (div_nonneg hb' (le_of_lt hb))
  linarith

private theorem ratio_approx_alice {a bA c ap bp cp E : ℝ}
    (hE : 4 ≤ E) (hbA : 0 < bA) (hc : 0 < c) (hbp : 0 ≤ bp)
    (ha : |a - bA * c| ≤ (bA * c) / E)
    (hap : |ap - bp * cp| ≤ (bp * cp) / E)
    (hcp : |cp - c| ≤ c / E) :
    |ap / a - bp / bA| ≤ (5 / E) * (bp / bA) := by
  have hEpos : 0 < E := by linarith
  have hbc_pos : 0 < bA * c := mul_pos hbA hc
  have ha_lo : (3 / 4 : ℝ) * (bA * c) ≤ a := by
    have h := (abs_le.mp ha).1
    have hdiv : (bA * c) / E ≤ (bA * c) / 4 :=
      div_le_div_of_nonneg_left (le_of_lt hbc_pos) (by norm_num) hE
    linarith
  have ha_pos : 0 < a := by linarith
  have hcp_hi : cp ≤ (5 / 4 : ℝ) * c := by
    have h := (abs_le.mp hcp).2
    have hdiv : c / E ≤ c / 4 := div_le_div_of_nonneg_left (le_of_lt hc) (by norm_num) hE
    linarith
  have hap_c : |ap - bp * c| ≤ (9 / 4 / E) * (bp * c) := by
    have hrew : ap - bp * c = (ap - bp * cp) + bp * (cp - c) := by ring
    rw [hrew]
    have h1 : |ap - bp * cp| ≤ (bp * ((5 / 4 : ℝ) * c)) / E :=
      le_trans hap (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcp_hi hbp) (le_of_lt hEpos))
    have h2 : |bp * (cp - c)| ≤ bp * (c / E) := by
      rw [abs_mul, abs_of_nonneg hbp]
      exact mul_le_mul_of_nonneg_left hcp hbp
    have h3 : (bp * ((5 / 4 : ℝ) * c)) / E + bp * (c / E) = (9 / 4 / E) * (bp * c) := by ring
    linarith [abs_add_le (ap - bp * cp) (bp * (cp - c))]
  have hnum : |ap * bA - bp * a| ≤ (13 / 4 / E) * (bp * (bA * c)) := by
    have hrew : (ap * bA - bp * a) * c = bA * c * (ap - bp * c) + bp * (bA * c - a) * c := by ring
    have hc_eq : |ap * bA - bp * a| * c = |(ap * bA - bp * a) * c| := by
      rw [abs_mul, abs_of_pos hc]
    have h1 : |bA * c * (ap - bp * c)| ≤ (bA * c) * ((9 / 4 / E) * (bp * c)) := by
      rw [abs_mul, abs_of_pos hbc_pos]
      exact mul_le_mul_of_nonneg_left hap_c (le_of_lt hbc_pos)
    have h2 : |bp * (bA * c - a) * c| ≤ bp * ((bA * c) / E) * c := by
      rw [abs_mul, abs_mul, abs_of_nonneg hbp, abs_of_pos hc, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hbp) (le_of_lt hc)
    have h3 : (bA * c) * ((9 / 4 / E) * (bp * c)) + bp * ((bA * c) / E) * c =
        ((13 / 4 / E) * (bp * (bA * c))) * c := by ring
    have hcomb : |ap * bA - bp * a| * c ≤ ((13 / 4 / E) * (bp * (bA * c))) * c := by
      rw [hc_eq, hrew]
      linarith [abs_add_le (bA * c * (ap - bp * c)) (bp * (bA * c - a) * c)]
    exact le_of_mul_le_mul_right hcomb hc
  have heq : ap / a - bp / bA = (ap * bA - bp * a) / (a * bA) := by
    field_simp [ne_of_gt ha_pos, ne_of_gt hbA]
  rw [heq, abs_div, abs_of_pos (mul_pos ha_pos hbA), div_le_iff₀ (mul_pos ha_pos hbA)]
  have hscale : (13 / 4 / E) * (bp * (bA * c)) ≤ (5 / E) * (bp / bA) * ((3 / 4 : ℝ) * (bA * c) * bA) := by
    have hrhs : (5 / E) * (bp / bA) * ((3 / 4 : ℝ) * (bA * c) * bA) =
        (15 / 4 / E) * (bp * (bA * c)) := by
      field_simp [ne_of_gt hbA, ne_of_gt hEpos]; ring
    rw [hrhs]
    have hnn : 0 ≤ (bp * (bA * c)) / E :=
      div_nonneg (mul_nonneg hbp (le_of_lt hbc_pos)) (le_of_lt hEpos)
    have h1 : (13 / 4 / E) * (bp * (bA * c)) = (13 / 4) * ((bp * (bA * c)) / E) := by ring
    have h2 : (15 / 4 / E) * (bp * (bA * c)) = (15 / 4) * ((bp * (bA * c)) / E) := by ring
    linarith
  have hmono : (5 / E) * (bp / bA) * ((3 / 4 : ℝ) * (bA * c) * bA) ≤ (5 / E) * (bp / bA) * (a * bA) := by
    apply mul_le_mul_of_nonneg_left
    · exact mul_le_mul_of_nonneg_right ha_lo (le_of_lt hbA)
    · exact mul_nonneg (div_nonneg (by norm_num) (le_of_lt hEpos))
        (div_nonneg hbp (le_of_lt hbA))
  linarith

/-- Extract the leftmost leaf output of a deterministic protocol as a fallback output on aborted
branches (requiring no `Nonempty α` hypothesis). -/
def protocolFirstLeaf {X Y α : Type} : DetCommProtocol X Y α → α
  | .leaf o => o
  | .alice _ l _ => protocolFirstLeaf l
  | .bob _ l _ => protocolFirstLeaf l

private structure RandSimState (n M S_A S_B : Nat)
    (I : List (Fin n)) (αx : XDom n (M ^ 5)) (ρ : Fin n → Bool)
    (A : List (XDom n (M ^ 5))) (B : List (YDom n (M ^ 5))) : Prop where
  ind_nodup : I.Nodup
  a_nodup : A.Nodup
  a_ne : A ≠ []
  a_fixed : ∀ x ∈ A, ∀ v ∈ I, x v = αx v
  a_dense : MDense A ((List.finRange n).filter fun v => decide (v ∉ I)) M
  a_large : M ^ (5 * n - 4 * I.length) ≤ A.length * 2 ^ S_A
  b_nodup : B.Nodup
  b_sub : ∀ y ∈ B, y ∈ yFiber I αx ρ
  b_large : (yFiber I αx ρ).length ≤ B.length * 2 ^ S_B

private noncomputable def psiA (n M S_A : Nat) (I : List (Fin n)) (A : List (XDom n (M ^ 5))) : ℝ :=
  Real.sqrt (((M ^ (5 * n - 4 * I.length) : Nat) : ℝ) / ((A.length * 2 ^ S_A : Nat) : ℝ))

private noncomputable def psiB (n M S_B : Nat) (I : List (Fin n)) (αx : XDom n (M ^ 5))
    (ρ : Fin n → Bool) (B : List (YDom n (M ^ 5))) : ℝ :=
  Real.sqrt (((yFiber I αx ρ).length : ℝ) / ((B.length * 2 ^ S_B : Nat) : ℝ))

private theorem psiA_nonneg (n M S_A : Nat) (I : List (Fin n)) (A : List (XDom n (M ^ 5))) :
    0 ≤ psiA n M S_A I A := Real.sqrt_nonneg _

private theorem psiB_nonneg (n M S_B : Nat) (I : List (Fin n)) (αx : XDom n (M ^ 5))
    (ρ : Fin n → Bool) (B : List (YDom n (M ^ 5))) :
    0 ≤ psiB n M S_B I αx ρ B := Real.sqrt_nonneg _

private theorem depth_bound_of_a_large {n M S_A : Nat} {I : List (Fin n)} {αx : XDom n (M ^ 5)}
    {A : List (XDom n (M ^ 5))} (hM1 : 1 ≤ M) (hInd : I.Nodup) (hAnd : A.Nodup)
    (hfix : ∀ x ∈ A, ∀ v ∈ I, x v = αx v)
    (hbig : M ^ (5 * n - 4 * I.length) ≤ A.length * 2 ^ S_A) :
    I.length * Nat.log 2 M ≤ S_A := by
  have hIlen : I.length ≤ n := by
    have h := list_nodup_len_le_of_sub I (List.finRange n) hInd (fun v _ => List.mem_finRange v)
    rwa [List.length_finRange] at h
  have hcard := card_xFixed_le A I αx hAnd hInd hfix
  have hcardM : A.length ≤ M ^ (5 * n - 5 * I.length) := by
    have hm_pow : (M ^ 5) ^ (n - I.length) = M ^ (5 * n - 5 * I.length) := by
      rw [← Nat.pow_mul]; congr 1; omega
    rwa [hm_pow] at hcard
  have hsplit : M ^ (5 * n - 4 * I.length) = M ^ I.length * M ^ (5 * n - 5 * I.length) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hmul : M ^ I.length * M ^ (5 * n - 5 * I.length) ≤
      2 ^ S_A * M ^ (5 * n - 5 * I.length) := by
    calc M ^ I.length * M ^ (5 * n - 5 * I.length)
        = M ^ (5 * n - 4 * I.length) := hsplit.symm
      _ ≤ A.length * 2 ^ S_A := hbig
      _ ≤ M ^ (5 * n - 5 * I.length) * 2 ^ S_A := Nat.mul_le_mul_right _ hcardM
      _ = 2 ^ S_A * M ^ (5 * n - 5 * I.length) := Nat.mul_comm _ _
  have hMI : M ^ I.length ≤ 2 ^ S_A := Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos hM1)
  have hlogM : 2 ^ (I.length * Nat.log 2 M) ≤ M ^ I.length := by
    rw [Nat.mul_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) I.length
  have hpow2 : 2 ^ (I.length * Nat.log 2 M) ≤ 2 ^ S_A := Nat.le_trans hlogM hMI
  by_contra hgt
  have hstrict : 2 ^ S_A < 2 ^ (I.length * Nat.log 2 M) :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  omega

private theorem natSum_perm_gen {α : Type} {l₁ l₂ : List α} (hp : l₁.Perm l₂) (f : α → Nat) :
    natSum l₁ f = natSum l₂ f := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [natSum, List.foldr_cons] at ih ⊢; omega
  | swap x y l => simp only [natSum, List.foldr_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem rectFiberCount_perm_A {N m : Nat} {A₁ A₂ : List (XDom N m)} (hp : A₁.Perm A₂)
    (B : List (YDom N m)) (z : Assignment N) :
    rectFiberCount A₁ B z = rectFiberCount A₂ B z := natSum_perm_gen hp _

private theorem rectEventCount_perm_A {N m : Nat} {α : Type}
    (P : DetCommProtocol (XDom N m) (YDom N m) α) {A₁ A₂ : List (XDom N m)} (hp : A₁.Perm A₂)
    (B : List (YDom N m)) (z : Assignment N) (F : α → Bool) :
    rectEventCount P A₁ B z F = rectEventCount P A₂ B z F := natSum_perm_gen hp _

private theorem rectFiberCount_append_A {N m : Nat} (A₁ A₂ : List (XDom N m))
    (B : List (YDom N m)) (z : Assignment N) :
    rectFiberCount (A₁ ++ A₂) B z = rectFiberCount A₁ B z + rectFiberCount A₂ B z :=
  natSum_append A₁ A₂ _

private theorem rectEventCount_append_A {N m : Nat} {α : Type}
    (P : DetCommProtocol (XDom N m) (YDom N m) α) (A₁ A₂ : List (XDom N m))
    (B : List (YDom N m)) (z : Assignment N) (F : α → Bool) :
    rectEventCount P (A₁ ++ A₂) B z F =
      rectEventCount P A₁ B z F + rectEventCount P A₂ B z F := natSum_append A₁ A₂ _

private theorem rectFiberCount_flatMap_A {N m : Nat} {ι : Type} (L : List ι)
    (g : ι → List (XDom N m)) (B : List (YDom N m)) (z : Assignment N) :
    rectFiberCount (L.flatMap g) B z = (L.map fun i => rectFiberCount (g i) B z).sum := by
  induction L with
  | nil => rfl
  | cons i rest ih =>
      rw [List.flatMap_cons, rectFiberCount_append_A, List.map_cons, List.sum_cons, ih]

private theorem rectEventCount_flatMap_A {N m : Nat} {α ι : Type}
    (P : DetCommProtocol (XDom N m) (YDom N m) α) (L : List ι)
    (g : ι → List (XDom N m)) (B : List (YDom N m)) (z : Assignment N) (F : α → Bool) :
    rectEventCount P (L.flatMap g) B z F =
      (L.map fun i => rectEventCount P (g i) B z F).sum := by
  induction L with
  | nil => rfl
  | cons i rest ih =>
      rw [List.flatMap_cons, rectEventCount_append_A, List.map_cons, List.sum_cons, ih]

private theorem filter_length_split_bool {α : Type} (L : List α) (g p0 p1 pAll : α → Bool)
    (h0 : ∀ y ∈ L, g y = false → p0 y = pAll y)
    (h1 : ∀ y ∈ L, g y = true → p1 y = pAll y) :
    ((L.filter fun y => !g y).filter p0).length + ((L.filter g).filter p1).length =
      (L.filter pAll).length := by
  induction L with
  | nil => simp
  | cons y ys ih =>
      have ihr := ih (fun w hw => h0 w (List.mem_cons_of_mem y hw))
        (fun w hw => h1 w (List.mem_cons_of_mem y hw))
      simp only [List.filter_cons]
      cases hgy : g y with
      | false =>
          have hp := h0 y List.mem_cons_self hgy
          simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.filter_cons, hp]
          cases pAll y <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
      | true =>
          have hp := h1 y List.mem_cons_self hgy
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.filter_cons, hp]
          cases pAll y <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega

private theorem rectFiberCount_filter_B_split {N m : Nat} (A : List (XDom N m))
    (B : List (YDom N m)) (g : YDom N m → Bool) (z : Assignment N) :
    rectFiberCount A (B.filter fun y => !g y) z + rectFiberCount A (B.filter g) z =
      rectFiberCount A B z := by
  dsimp only [rectFiberCount]
  induction A with
  | nil => simp [natSum]
  | cons x xs ih =>
      have hB := filter_length_split_bool B g
        (fun y => decide (indAssign x y = z)) (fun y => decide (indAssign x y = z))
        (fun y => decide (indAssign x y = z)) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      simp only [natSum, List.foldr_cons] at ih ⊢; omega

private theorem rectEventCount_filter_B_bob {N m : Nat} {α : Type}
    (g : YDom N m → Bool) (l r : DetCommProtocol (XDom N m) (YDom N m) α)
    (A : List (XDom N m)) (B : List (YDom N m)) (z : Assignment N) (F : α → Bool) :
    rectEventCount l A (B.filter fun y => !g y) z F +
      rectEventCount r A (B.filter g) z F =
      rectEventCount (.bob g l r) A B z F := by
  dsimp only [rectEventCount]
  induction A with
  | nil => simp [natSum]
  | cons x xs ih =>
      have hB := filter_length_split_bool B g
        (fun y => decide (indAssign x y = z) && F (l.eval x y))
        (fun y => decide (indAssign x y = z) && F (r.eval x y))
        (fun y => decide (indAssign x y = z) && F ((DetCommProtocol.bob g l r).eval x y))
        (fun y _ hgy => by simp [DetCommProtocol.eval, hgy])
        (fun y _ hgy => by simp [DetCommProtocol.eval, hgy])
      simp only [natSum, List.foldr_cons] at ih ⊢; omega

private theorem rectFiberCount_piece_filter_B {N m : Nat} (p : CarvedPiece N m)
    (B : List (YDom N m)) (z : Assignment N)
    (hfix : ∀ x ∈ p.elems, ∀ v ∈ p.K, x v = p.β v) :
    rectFiberCount p.elems (B.filter fun y => p.K.all fun v => y v (p.β v) == z v) z =
      rectFiberCount p.elems B z := by
  dsimp only [rectFiberCount]
  refine natSum_congr_gen fun x hx => ?_
  rw [List.filter_filter]
  congr 1
  refine List.filter_congr fun y _ => ?_
  by_cases h : indAssign x y = z
  · rw [decide_eq_true h, Bool.true_and]
    refine List.all_eq_true.mpr fun v hv => ?_
    have hxv := congrFun h v
    dsimp only [indAssign, indexGadget] at hxv
    rw [← hfix x hx v hv, hxv]; exact beq_self_eq_true _
  · rw [decide_eq_false h, Bool.false_and]

private theorem rectEventCount_piece_filter_B {N m : Nat} {α : Type}
    (P : DetCommProtocol (XDom N m) (YDom N m) α) (p : CarvedPiece N m)
    (B : List (YDom N m)) (z : Assignment N) (F : α → Bool)
    (hfix : ∀ x ∈ p.elems, ∀ v ∈ p.K, x v = p.β v) :
    rectEventCount P p.elems (B.filter fun y => p.K.all fun v => y v (p.β v) == z v) z F =
      rectEventCount P p.elems B z F := by
  dsimp only [rectEventCount]
  refine natSum_congr_gen fun x hx => ?_
  rw [List.filter_filter]
  congr 1
  refine List.filter_congr fun y _ => ?_
  by_cases h : indAssign x y = z
  · rw [decide_eq_true h, Bool.true_and]
    have hall : (p.K.all fun v => y v (p.β v) == z v) = true :=
      List.all_eq_true.mpr fun v hv => by
        have hxv := congrFun h v
        dsimp only [indAssign, indexGadget] at hxv
        rw [← hfix x hx v hv, hxv]; exact beq_self_eq_true _
    rw [hall, Bool.and_true]
  · rw [decide_eq_false h, Bool.false_and, Bool.false_and]

private theorem list_sum_const_mul_real {ι : Type} (L : List ι) (c : ℝ) (f : ι → ℝ) :
    (L.map fun i => c * f i).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

private theorem list_sum_add_real {ι : Type} (L : List ι) (f g : ι → ℝ) :
    (L.map fun i => f i + g i).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem list_sum_le_real {ι : Type} (L : List ι) (f g : ι → ℝ)
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      linarith [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem x hy)]

private theorem list_sum_filter_split_real {ι : Type} (L : List ι) (p : ι → Bool) (f : ι → ℝ) :
    ((L.filter p).map f).sum + ((L.filter fun x => !p x).map f).sum = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases p x <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons] <;> linarith

private theorem list_sum_nat_cast_real {ι : Type} (L : List ι) (f : ι → Nat) :
    ((L.map f).sum : ℝ) = (L.map fun x => (f x : ℝ)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]

private theorem list_sum_div_const_real {ι : Type} (L : List ι) (f : ι → Nat) (c : ℝ) :
    (L.map fun x => (f x : ℝ) / c).sum = ((L.map f).sum : ℝ) / c := by
  rw [list_sum_nat_cast_real]
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, add_div]

private theorem list_sum_nonneg_real {ι : Type} (L : List ι) (f : ι → ℝ)
    (h : ∀ x ∈ L, 0 ≤ f x) : 0 ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      linarith [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem x hy)]

private theorem sqrt_sum_two_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y = 1) :
    Real.sqrt x + Real.sqrt y ≤ Real.sqrt 2 := by
  have hnn : 0 ≤ Real.sqrt x + Real.sqrt y := add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)
  have hsq : (Real.sqrt x + Real.sqrt y) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
    have h1 : (Real.sqrt x + Real.sqrt y) ^ 2 = x + y + 2 * (Real.sqrt x * Real.sqrt y) := by
      rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]; ring
    have h2 : 2 * (Real.sqrt x * Real.sqrt y) ≤ x + y := by
      have : 0 ≤ (Real.sqrt x - Real.sqrt y) ^ 2 := sq_nonneg _
      rw [sub_sq, Real.sq_sqrt hx, Real.sq_sqrt hy] at this; linarith
    rw [h1, Real.sq_sqrt (by norm_num)]; linarith
  nlinarith [Real.sqrt_nonneg 2]

private theorem mbound_c1 {n M S_B C_U E : Nat} (hCU1 : 1 ≤ C_U)
    (hMbound : let r := 2 * ((S_B + 1) / 2 + 2);
      2 * r * (2 * C_U) * (r * n) * (32 * E ^ 2) ≤ M ^ 4) :
    let r := 2 * ((S_B + 1) / 2 + 2); 2 * r * 2 * (r * n) * (32 * E ^ 2) ≤ M ^ 4 := by
  dsimp only at hMbound ⊢
  have h2 : 2 ≤ 2 * C_U := by omega
  calc 2 * (2 * ((S_B + 1) / 2 + 2)) * 2 * (2 * ((S_B + 1) / 2 + 2) * n) * (32 * E ^ 2)
      = 2 * (2 * (2 * ((S_B + 1) / 2 + 2)) * (2 * ((S_B + 1) / 2 + 2) * n) * (32 * E ^ 2)) := by ac_rfl
    _ ≤ (2 * C_U) * (2 * (2 * ((S_B + 1) / 2 + 2)) * (2 * ((S_B + 1) / 2 + 2) * n) *
          (32 * E ^ 2)) := Nat.mul_le_mul_right _ h2
    _ = _ := by ac_rfl
    _ ≤ M ^ 4 := hMbound

private theorem fib_pos_of_uf {N m : Nat} {A : List (XDom N m)} {B : List (YDom N m)}
    {J : List (Fin N)} {E : Nat} {z : Assignment N} (hApos : 0 < A.length) (hBpos : 0 < B.length)
    (hE4 : 4 ≤ E)
    (huf : |(2 : ℝ) ^ J.length * (rectFiberCount A B z : ℝ) - (A.length : ℝ) * (B.length : ℝ)| ≤
      ((A.length : ℝ) * (B.length : ℝ)) / (E : ℝ)) :
    0 < rectFiberCount A B z := by
  have hABpos : (0 : ℝ) < (A.length : ℝ) * (B.length : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hApos) (Nat.cast_pos.mpr hBpos)
  have hE4R : (4 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE4
  have hlo := (abs_le.mp huf).1
  have hdiv : ((A.length : ℝ) * (B.length : ℝ)) / (E : ℝ) ≤
      ((A.length : ℝ) * (B.length : ℝ)) / 4 :=
    div_le_div_of_nonneg_left (le_of_lt hABpos) (by norm_num) hE4R
  by_contra h0
  have heq0 : rectFiberCount A B z = 0 := by omega
  rw [heq0, Nat.cast_zero, mul_zero, zero_sub] at hlo; linarith

private theorem psiB_scale_sub {n M S_B : Nat} {I : List (Fin n)} {αx : XDom n (M ^ 5)}
    {ρ : Fin n → Bool} {B B' : List (YDom n (M ^ 5))}
    (hBpos : 0 < B.length) (hB'pos : 0 < B'.length) :
    ((B'.length : ℝ) / (B.length : ℝ)) * psiB n M S_B I αx ρ B' =
      Real.sqrt ((B'.length : ℝ) / (B.length : ℝ)) * psiB n M S_B I αx ρ B := by
  dsimp only [psiB]
  have hq_pos : 0 < (B'.length : ℝ) / (B.length : ℝ) :=
    div_pos (Nat.cast_pos.mpr hB'pos) (Nat.cast_pos.mpr hBpos)
  have h1 : ((yFiber I αx ρ).length : ℝ) / ((B'.length * 2 ^ S_B : Nat) : ℝ) =
      (((yFiber I αx ρ).length : ℝ) / ((B.length * 2 ^ S_B : Nat) : ℝ)) /
        ((B'.length : ℝ) / (B.length : ℝ)) := by
    simp only [Nat.cast_mul, Nat.cast_pow]
    field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hBpos),
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB'pos)]
  rw [h1, Real.sqrt_div (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  have hdiv_sq : ((B'.length : ℝ) / (B.length : ℝ)) / Real.sqrt ((B'.length : ℝ) / (B.length : ℝ)) =
      Real.sqrt ((B'.length : ℝ) / (B.length : ℝ)) := by
    rw [div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr hq_pos)), Real.mul_self_sqrt (le_of_lt hq_pos)]
  rw [mul_div_left_comm, hdiv_sq, mul_comm]

private theorem bob_ratio_one_side {n M S_A S_B C_U E : Nat}
    {I : List (Fin n)} {αx : XDom n (M ^ 5)} {ρ : Fin n → Bool}
    {A : List (XDom n (M ^ 5))} {B Bb : List (YDom n (M ^ 5))}
    (hM1 : 1 ≤ M) (hCU1 : 1 ≤ C_U) (hE4 : 4 ≤ E)
    (hMbound : let r := 2 * ((S_B + 1) / 2 + 2);
      2 * r * (2 * C_U) * (r * n) * (32 * E ^ 2) ≤ M ^ 4)
    (hstate : RandSimState n M S_A S_B I αx ρ A B)
    (hBb_nd : Bb.Nodup) (hBb_sub : ∀ y ∈ Bb, y ∈ B) (hBb_le : Bb.length ≤ B.length)
    (hBb_big : (yFiber I αx ρ).length ≤ Bb.length * 2 ^ S_B)
    (z : Assignment n) (hzI : ∀ v ∈ I, z v = ρ v) :
    |(rectFiberCount A Bb z : ℝ) / (rectFiberCount A B z : ℝ) -
      (Bb.length : ℝ) / (B.length : ℝ)| ≤ 3 / (E : ℝ) := by
  let J := (List.finRange n).filter fun v => decide (v ∉ I)
  have hJnd : J.Nodup := (List.nodup_finRange n).filter _
  have hJdisj : ∀ v ∈ J, v ∉ I := fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2
  have hJcov : ∀ v : Fin n, v ∉ I → v ∈ J :=
    fun v hv => List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩
  have hM1b := mbound_c1 hCU1 hMbound
  have hBbig' : (yFiber I αx ρ).length ≤ B.length * 2 ^ (S_B + 1) :=
    Nat.le_trans hstate.b_large
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have hBbbig' : (yFiber I αx ρ).length ≤ Bb.length * 2 ^ (S_B + 1) :=
    Nat.le_trans hBb_big (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have hufB := gpw_dense_rect_uniform_fiber I J M (S_B + 1) E αx ρ A B hM1 (by omega)
    hstate.ind_nodup hJnd hJdisj hJcov hstate.a_nodup hstate.a_ne hstate.a_fixed
    hstate.a_dense hstate.b_nodup hstate.b_sub hBbig' hM1b z hzI
  have hufBb := gpw_dense_rect_uniform_fiber I J M (S_B + 1) E αx ρ A Bb hM1 (by omega)
    hstate.ind_nodup hJnd hJdisj hJcov hstate.a_nodup hstate.a_ne hstate.a_fixed
    hstate.a_dense hBb_nd (fun y hy => hstate.b_sub y (hBb_sub y hy)) hBbbig' hM1b z hzI
  have hYI_pos : 0 < (yFiber I αx ρ).length := yFiber_length_pos I hstate.ind_nodup αx ρ
  have hBpos : 0 < B.length := by
    by_contra h0; have : B.length = 0 := by omega
    have hb := hstate.b_large; rw [this, Nat.zero_mul] at hb; omega
  have hApos : 0 < A.length := List.length_pos_of_ne_nil hstate.a_ne
  have hABpos : (0 : ℝ) < (A.length : ℝ) * (B.length : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hApos) (Nat.cast_pos.mpr hBpos)
  have h2Jpos : (0 : ℝ) < (2 : ℝ) ^ J.length := pow_pos (by norm_num) _
  have hE4R : (4 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE4
  have hrat := ratio_approx_bob hE4R hABpos
    (mul_nonneg (Nat.cast_nonneg A.length) (Nat.cast_nonneg Bb.length)) hufB hufBb
  rw [mul_div_mul_left _ _ (ne_of_gt h2Jpos),
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hApos))] at hrat
  have hq_le1 : (Bb.length : ℝ) / (B.length : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hBpos)]; exact Nat.cast_le.mpr hBb_le
  exact le_trans hrat (by nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 3) (Nat.cast_nonneg E)])

private theorem bob_branch_err_le {n M S_A S_B C_U E k : Nat} {α : Type}
    {I : List (Fin n)} {αx : XDom n (M ^ 5)} {ρ : Fin n → Bool}
    {A : List (XDom n (M ^ 5))} {B Bb : List (YDom n (M ^ 5))}
    {sub : DetCommProtocol (XDom n (M ^ 5)) (YDom n (M ^ 5)) α} {Tb : RandDT n α}
    {z : Assignment n} {F : α → Bool}
    (hYI_pos : 0 < (yFiber I αx ρ).length) (hBpos : 0 < B.length) (hsub_le : sub.ccCost ≤ k)
    (hacc : (yFiber I αx ρ).length ≤ Bb.length * 2 ^ S_B →
      |Tb.eventProb F z - rectTrueProb sub A Bb z F| ≤
        2 * (3 : ℝ) ^ sub.ccCost * psiA n M S_A I A +
        2 * (2 : ℝ) ^ sub.ccCost * psiB n M S_B I αx ρ Bb +
        (sub.ccCost : ℝ) * (5 / (E : ℝ) + 4 / (C_U : ℝ))) :
    let qb : ℝ := (Bb.length : ℝ) / (B.length : ℝ);
    qb * |rectTrueProb sub A Bb z F - Tb.eventProb F z| ≤
      qb * (2 * (3 : ℝ) ^ k * psiA n M S_A I A + (k : ℝ) * (5 / (E : ℝ) + 4 / (C_U : ℝ))) +
      2 * (2 : ℝ) ^ k * Real.sqrt qb * psiB n M S_B I αx ρ B := by
  intro qb
  have hq_nn : 0 ≤ qb := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hpa := psiA_nonneg n M S_A I A
  by_cases hBb : (yFiber I αx ρ).length ≤ Bb.length * 2 ^ S_B
  · have ih := hacc hBb; rw [abs_sub_comm] at ih
    have h3le : (3 : ℝ) ^ sub.ccCost ≤ (3 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hsub_le
    have h2le : (2 : ℝ) ^ sub.ccCost ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hsub_le
    have hkle : (sub.ccCost : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hsub_le
    have hBbpos : 0 < Bb.length :=
      Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.zero_mul] at hBb; omega
    have hpb := psiB_nonneg n M S_B I αx ρ Bb
    have hγ_nn : 0 ≤ 5 / (E : ℝ) + 4 / (C_U : ℝ) := by positivity
    have hstep : |rectTrueProb sub A Bb z F - Tb.eventProb F z| ≤
        2 * (3 : ℝ) ^ k * psiA n M S_A I A + 2 * (2 : ℝ) ^ k * psiB n M S_B I αx ρ Bb +
        (k : ℝ) * (5 / (E : ℝ) + 4 / (C_U : ℝ)) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hstep hq_nn
    have hrel := psiB_scale_sub (n := n) (M := M) (S_B := S_B) (I := I) (αx := αx) (ρ := ρ) hBpos hBbpos
    calc qb * |rectTrueProb sub A Bb z F - Tb.eventProb F z|
        ≤ qb * (2 * (3 : ℝ) ^ k * psiA n M S_A I A + (k : ℝ) * (5 / (E : ℝ) + 4 / (C_U : ℝ))) +
            2 * (2 : ℝ) ^ k * (qb * psiB n M S_B I αx ρ Bb) := by linarith
      _ = _ := by rw [hrel]; ring
  · by_cases hBb0 : Bb.length = 0
    · have hq0 : qb = 0 := by simp [qb, hBb0]
      rw [hq0, zero_mul, zero_mul, Real.sqrt_zero, mul_zero, zero_mul, add_zero]
    · have hBbpos : 0 < Bb.length := Nat.pos_of_ne_zero hBb0
      have h1lt : 1 ≤ psiB n M S_B I αx ρ Bb := by
        dsimp only [psiB]
        rw [Real.le_sqrt zero_le_one (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
          one_pow, one_le_div (Nat.cast_pos.mpr (Nat.mul_pos hBbpos (Nat.pow_pos (by decide))))]
        exact Nat.cast_le.mpr (by omega)
      have hdiff1 : |rectTrueProb sub A Bb z F - Tb.eventProb F z| ≤ 1 := by
        have hb1 := rectTrueProb_bounds sub A Bb z F
        have hb2 : 0 ≤ Tb.eventProb F z ∧ Tb.eventProb F z ≤ 1 := Tb.prob_bounds (fun t => F (t.eval z))
        rw [abs_le]; constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]
      have h2k : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num); linarith
      have hrel := psiB_scale_sub (n := n) (M := M) (S_B := S_B) (I := I) (αx := αx) (ρ := ρ) hBpos hBbpos
      have hnn_extra : 0 ≤ qb * (2 * (3 : ℝ) ^ k * psiA n M S_A I A +
          (k : ℝ) * (5 / (E : ℝ) + 4 / (C_U : ℝ))) := by positivity
      have hpb := psiB_nonneg n M S_B I αx ρ Bb
      calc qb * |rectTrueProb sub A Bb z F - Tb.eventProb F z|
          ≤ qb * (2 * (2 : ℝ) ^ k * psiB n M S_B I αx ρ Bb) :=
              mul_le_mul_of_nonneg_left (by nlinarith) hq_nn
        _ = 2 * (2 : ℝ) ^ k * (qb * psiB n M S_B I αx ρ Bb) := by ring
        _ = 2 * (2 : ℝ) ^ k * Real.sqrt qb * psiB n M S_B I αx ρ B := by rw [hrel]; ring
        _ ≤ _ := by linarith

private theorem alice_piece_yFiber_eq {n m : Nat} {I K : List (Fin n)} (hInd : I.Nodup)
    (hIK_nd : (I ++ K).Nodup) (αx α' : XDom n m) (ρ ρ'' : Fin n → Bool) :
    2 ^ K.length * (yFiber (I ++ K) α' ρ'').length = (yFiber I αx ρ).length := by
  have heq := (yFiber_length_mul_pow (I ++ K) hIK_nd α' ρ'').trans
    (yFiber_length_mul_pow I hInd αx ρ).symm
  rw [List.length_append, Nat.pow_add, Nat.mul_assoc] at heq
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) heq

private theorem alice_piece_b_half {n m E : Nat} {B : List (YDom n m)} {p : CarvedPiece n m}
    (hE4 : 4 ≤ E) (hpKnd : p.K.Nodup) (hgood : pieceBobUniformB E B p = true) (ρ' : Fin n → Bool) :
    B.length ≤ 2 * (2 ^ p.K.length *
      (B.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v).length) := by
  have hlo := (pieceBobUniformB_true_iff_all_rho E B p hpKnd hgood ρ').1
  have h1 : (E - 1) * B.length ≤
      E * (2 ^ p.K.length * (B.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v).length) := by
    rw [Nat.sub_mul, Nat.one_mul]; omega
  have h2 : E ≤ 2 * (E - 1) := by omega
  have h3 : E * B.length ≤ 2 * (E - 1) * B.length := Nat.mul_le_mul_right _ h2
  rw [Nat.mul_assoc] at h3
  have h4 : E * B.length ≤
      E * (2 * (2 ^ p.K.length * (B.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v).length)) := by
    have := Nat.mul_le_mul_left 2 h1; nlinarith
  exact Nat.le_of_mul_le_mul_left h4 (by omega)

private theorem alice_good_ratio_le {n M S_A S_B C_U E : Nat}
    {I J : List (Fin n)} {αx : XDom n (M ^ 5)} {ρ : Fin n → Bool}
    {A : List (XDom n (M ^ 5))} {B : List (YDom n (M ^ 5))} {p : CarvedPiece n (M ^ 5)}
    (hM1 : 1 ≤ M) (hCU1 : 1 ≤ C_U) (hE4 : 4 ≤ E)
    (hMbound : let r := 2 * ((S_B + 1) / 2 + 2);
      2 * r * (2 * C_U) * (r * n) * (32 * E ^ 2) ≤ M ^ 4)
    (hstate : RandSimState n M S_A S_B I αx ρ A B)
    (hJnd : J.Nodup) (hJdisj : ∀ v ∈ J, v ∉ I) (hJcov : ∀ v : Fin n, v ∉ I → v ∈ J)
    (hKnd : p.K.Nodup) (hKsub : ∀ v ∈ p.K, v ∈ J) (hp_nd : p.elems.Nodup) (hp_ne : p.elems ≠ [])
    (hp_subA : ∀ x ∈ p.elems, x ∈ A) (hp_fix : ∀ x ∈ p.elems, ∀ v ∈ p.K, x v = p.β v)
    (hp_dense : MDense p.elems (J.filter fun v => decide (v ∉ p.K)) M)
    (hgood : pieceBobUniformB E B p = true)
    (z : Assignment n) (hzI : ∀ v ∈ I, z v = ρ v)
    (hufA : |(2 : ℝ) ^ J.length * (rectFiberCount A B z : ℝ) - (A.length : ℝ) * (B.length : ℝ)| ≤
      ((A.length : ℝ) * (B.length : ℝ)) / (E : ℝ)) :
    |(rectFiberCount p.elems B z : ℝ) / (rectFiberCount A B z : ℝ) -
      (p.elems.length : ℝ) / (A.length : ℝ)| ≤
      (5 / (E : ℝ)) * ((p.elems.length : ℝ) / (A.length : ℝ)) := by
  have hdisjK : ∀ v ∈ p.K, v ∉ I := fun v hv => hJdisj v (hKsub v hv)
  have hIK_nd : (I ++ p.K).Nodup := List.nodup_append.mpr
    ⟨hstate.ind_nodup, hKnd, fun a ha b hb hab => by subst hab; exact hdisjK a hb ha⟩
  let α' : XDom n (M ^ 5) := fun v => if v ∈ I then αx v else p.β v
  let ρ'' : Fin n → Bool := fun v => if v ∈ I then ρ v else z v
  let J' := J.filter fun v => decide (v ∉ p.K)
  let Bsl := B.filter fun y => p.K.all fun v => y v (p.β v) == z v
  have hJ'nd : J'.Nodup := hJnd.filter _
  have hJ'disj : ∀ v ∈ J', v ∉ I ++ p.K := fun v hv => by
    obtain ⟨hvJ, hvNK⟩ := List.mem_filter.mp hv
    rw [List.mem_append]; push Not; exact ⟨hJdisj v hvJ, of_decide_eq_true hvNK⟩
  have hJ'cov : ∀ v : Fin n, v ∉ I ++ p.K → v ∈ J' := fun v hv => by
    rw [List.mem_append] at hv; push Not at hv
    exact List.mem_filter.mpr ⟨hJcov v hv.1, decide_eq_true hv.2⟩
  have hAfix' : ∀ a ∈ p.elems, ∀ v ∈ I ++ p.K, a v = α' v := fun a ha v hv => by
    rcases List.mem_append.mp hv with hvI | hvK
    · simp only [α', hvI, ↓reduceIte]; exact hstate.a_fixed a (hp_subA a ha) v hvI
    · have hvNI := hdisjK v hvK; simp only [α', hvNI, ↓reduceIte]; exact hp_fix a ha v hvK
  have hBsub' : ∀ y ∈ Bsl, y ∈ yFiber (I ++ p.K) α' ρ'' := fun y hy => by
    obtain ⟨hyB, hyK⟩ := List.mem_filter.mp hy
    obtain ⟨hyY, hyI⟩ := List.mem_filter.mp (hstate.b_sub y hyB)
    refine List.mem_filter.mpr ⟨hyY, List.all_eq_true.mpr fun v hv => ?_⟩
    rcases List.mem_append.mp hv with hvI | hvK
    · simp only [α', ρ'', hvI, ↓reduceIte]; exact List.all_eq_true.mp hyI v hvI
    · have hvNI := hdisjK v hvK; simp only [α', ρ'', hvNI, ↓reduceIte]; exact List.all_eq_true.mp hyK v hvK
  have hYF_eq := alice_piece_yFiber_eq hstate.ind_nodup hIK_nd αx α' ρ ρ''
  have hB_half := alice_piece_b_half hE4 hKnd hgood z
  have hBbig_p : (yFiber (I ++ p.K) α' ρ'').length ≤ Bsl.length * 2 ^ (S_B + 1) := by
    have hstep : 2 ^ p.K.length * (yFiber (I ++ p.K) α' ρ'').length ≤
        2 ^ p.K.length * (Bsl.length * 2 ^ (S_B + 1)) := by
      calc 2 ^ p.K.length * (yFiber (I ++ p.K) α' ρ'').length
          = (yFiber I αx ρ).length := hYF_eq
        _ ≤ B.length * 2 ^ S_B := hstate.b_large
        _ ≤ (2 * (2 ^ p.K.length * Bsl.length)) * 2 ^ S_B := Nat.mul_le_mul_right _ hB_half
        _ = 2 ^ p.K.length * (Bsl.length * (2 ^ S_B * 2)) := by ac_rfl
        _ = 2 ^ p.K.length * (Bsl.length * 2 ^ (S_B + 1)) := by rw [Nat.pow_succ 2 S_B]
    exact Nat.le_of_mul_le_mul_left hstep (Nat.pow_pos (by decide))
  have huf_p := gpw_dense_rect_uniform_fiber (I ++ p.K) J' M (S_B + 1) E α' ρ'' p.elems Bsl
    hM1 (by omega) hIK_nd hJ'nd hJ'disj hJ'cov hp_nd hp_ne hAfix' hp_dense
    (hstate.b_nodup.filter _) hBsub' hBbig_p (mbound_c1 hCU1 hMbound) z fun v hv => by
      rcases List.mem_append.mp hv with hvI | hvK
      · simp only [ρ'', hvI, ↓reduceIte]; exact hzI v hvI
      · have hvNI := hdisjK v hvK; simp only [ρ'', hvNI, ↓reduceIte]
  have hJ_len : J'.length + p.K.length = J.length := by
    have hperm : (J' ++ p.K).Perm J := (List.perm_ext_iff_of_nodup
      (List.nodup_append.mpr ⟨hJ'nd, hKnd, fun a ha b hb hab => by
        subst hab; exact of_decide_eq_true (List.mem_filter.mp ha).2 hb⟩) hJnd).mpr fun v => by
      rw [List.mem_append]; constructor
      · rintro (h1 | h2); exact (List.mem_filter.mp h1).1; exact hKsub v h2
      · intro hvJ; by_cases hvK : v ∈ p.K
        · exact Or.inr hvK
        · exact Or.inl (List.mem_filter.mpr ⟨hvJ, decide_eq_true hvK⟩)
    have h := hperm.length_eq; rwa [List.length_append] at h
  have h2J_eq : (2 : ℝ) ^ J.length = (2 : ℝ) ^ p.K.length * (2 : ℝ) ^ J'.length := by
    rw [← pow_add, Nat.add_comm, hJ_len]
  have hE4R : (4 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE4
  have hEpos : (0 : ℝ) < (E : ℝ) := by linarith
  have hunif := pieceBobUniformB_true_iff_all_rho E B p hKnd hgood z
  have hcp : |(2 : ℝ) ^ p.K.length * (Bsl.length : ℝ) - (B.length : ℝ)| ≤ (B.length : ℝ) / (E : ℝ) := by
    rw [le_div_iff₀ hEpos, ← abs_of_pos hEpos, ← abs_mul, abs_le]
    have h1 : (E : ℝ) * (B.length : ℝ) ≤
        (E : ℝ) * ((2 : ℝ) ^ p.K.length * (Bsl.length : ℝ)) + (B.length : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        Nat.cast_le (α := ℝ).mpr hunif.1
    have h2 : (E : ℝ) * ((2 : ℝ) ^ p.K.length * (Bsl.length : ℝ)) ≤
        (E : ℝ) * (B.length : ℝ) + (B.length : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        Nat.cast_le (α := ℝ).mpr hunif.2
    constructor <;> linarith
  have hap : |(2 : ℝ) ^ J.length * (rectFiberCount p.elems B z : ℝ) -
      (p.elems.length : ℝ) * ((2 : ℝ) ^ p.K.length * (Bsl.length : ℝ))| ≤
      ((p.elems.length : ℝ) * ((2 : ℝ) ^ p.K.length * (Bsl.length : ℝ))) / (E : ℝ) := by
    rw [← rectFiberCount_piece_filter_B p B z hp_fix, h2J_eq]
    have h2K_nn : (0 : ℝ) ≤ (2 : ℝ) ^ p.K.length := pow_nonneg (by norm_num) _
    have hscale := mul_le_mul_of_nonneg_left huf_p h2K_nn
    conv_lhs at hscale => rw [← abs_of_nonneg h2K_nn, ← abs_mul]
    have h1 : (2 : ℝ) ^ p.K.length * ((2 : ℝ) ^ J'.length * (rectFiberCount p.elems Bsl z : ℝ) -
        (p.elems.length : ℝ) * (Bsl.length : ℝ)) =
        (2 : ℝ) ^ p.K.length * (2 : ℝ) ^ J'.length * (rectFiberCount p.elems Bsl z : ℝ) -
        (p.elems.length : ℝ) * ((2 : ℝ) ^ p.K.length * (Bsl.length : ℝ)) := by ring
    have h2 : (2 : ℝ) ^ p.K.length * (((p.elems.length : ℝ) * (Bsl.length : ℝ)) / (E : ℝ)) =
        ((p.elems.length : ℝ) * ((2 : ℝ) ^ p.K.length * (Bsl.length : ℝ))) / (E : ℝ) := by ring
    rwa [h1, h2] at hscale
  have hYI_pos : 0 < (yFiber I αx ρ).length := yFiber_length_pos I hstate.ind_nodup αx ρ
  have hBpos : 0 < B.length := by
    by_contra h0; have : B.length = 0 := by omega
    have hb := hstate.b_large; rw [this, Nat.zero_mul] at hb; omega
  have hrat := ratio_approx_alice hE4R (Nat.cast_pos.mpr (List.length_pos_of_ne_nil hstate.a_ne))
    (Nat.cast_pos.mpr hBpos) (Nat.cast_nonneg p.elems.length) hufA hap hcp
  rwa [mul_div_mul_left _ _ (ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) J.length))] at hrat

private theorem alice_psiB_good_le {n M S_B E : Nat} {I : List (Fin n)} {αx : XDom n (M ^ 5)}
    {ρ : Fin n → Bool} {B : List (YDom n (M ^ 5))} {p : CarvedPiece n (M ^ 5)}
    (hE4 : 4 ≤ E) (hInd : I.Nodup) (hKnd : p.K.Nodup) (hIK_nd : (I ++ p.K).Nodup)
    (hBpos : 0 < B.length) (hgood : pieceBobUniformB E B p = true) (z : Assignment n) :
    psiB n M S_B (I ++ p.K) (fun v => if v ∈ I then αx v else p.β v)
      (fun v => if v ∈ I then ρ v else z v)
      (B.filter fun y => p.K.all fun v => y v (p.β v) == z v) ≤
      2 * psiB n M S_B I αx ρ B := by
  let α' : XDom n (M ^ 5) := fun v => if v ∈ I then αx v else p.β v
  let ρ'' : Fin n → Bool := fun v => if v ∈ I then ρ v else z v
  let Bsl := B.filter fun y => p.K.all fun v => y v (p.β v) == z v
  have hYF_eq := alice_piece_yFiber_eq hInd hIK_nd αx α' ρ ρ''
  have hB_half := alice_piece_b_half hE4 hKnd hgood z
  have hBsl_pos : 0 < Bsl.length := by
    by_contra h0; have : Bsl.length = 0 := by omega
    dsimp only [Bsl] at this; rw [this, Nat.mul_zero, Nat.mul_zero] at hB_half; omega
  dsimp only [psiB]
  have h4 : (2 : ℝ) * Real.sqrt (((yFiber I αx ρ).length : ℝ) / ((B.length * 2 ^ S_B : Nat) : ℝ)) =
      Real.sqrt (4 * (((yFiber I αx ρ).length : ℝ) / ((B.length * 2 ^ S_B : Nat) : ℝ))) := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]
  apply Real.sqrt_le_sqrt
  have hden1 : (0 : ℝ) < ((Bsl.length * 2 ^ S_B : Nat) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hBsl_pos (Nat.pow_pos (by decide)))
  have hden2 : (0 : ℝ) < ((B.length * 2 ^ S_B : Nat) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hBpos (Nat.pow_pos (by decide)))
  rw [mul_div_assoc', div_le_div_iff₀ hden1 hden2]
  have hnat : (yFiber (I ++ p.K) α' ρ'').length * (B.length * 2 ^ S_B) ≤
      4 * (yFiber I αx ρ).length * (Bsl.length * 2 ^ S_B) := by
    have hmul2K : 2 ^ p.K.length * ((yFiber (I ++ p.K) α' ρ'').length * (B.length * 2 ^ S_B)) ≤
        2 ^ p.K.length * (4 * (yFiber I αx ρ).length * (Bsl.length * 2 ^ S_B)) := by
      calc 2 ^ p.K.length * ((yFiber (I ++ p.K) α' ρ'').length * (B.length * 2 ^ S_B))
          = (2 ^ p.K.length * (yFiber (I ++ p.K) α' ρ'').length) * (B.length * 2 ^ S_B) := by ac_rfl
        _ = (yFiber I αx ρ).length * (B.length * 2 ^ S_B) := by rw [hYF_eq]
        _ ≤ (yFiber I αx ρ).length * ((2 * (2 ^ p.K.length * Bsl.length)) * 2 ^ S_B) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hB_half)
        _ = 2 ^ p.K.length * (2 * (yFiber I αx ρ).length * (Bsl.length * 2 ^ S_B)) := by ac_rfl
        _ ≤ 2 ^ p.K.length * (4 * (yFiber I αx ρ).length * (Bsl.length * 2 ^ S_B)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
    exact Nat.le_of_mul_le_mul_left hmul2K (Nat.pow_pos (by decide))
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using Nat.cast_le (α := ℝ).mpr hnat

private theorem alice_psiA_sum_le {n M S_A : Nat} {I : List (Fin n)}
    {A A0 A1 : List (XDom n (M ^ 5))} {ps0 ps1 : List (CarvedPiece n (M ^ 5))}
    (hM1 : 1 ≤ M) (hApos : 0 < A.length) (hAsum : A0.length + A1.length = A.length)
    (hInd : I.Nodup)
    (htel0 : (ps0.map fun p => (p.elems.length : ℝ) /
      Real.sqrt ((p.elems.length : ℝ) * (M : ℝ) ^ (4 * p.K.length))).sum ≤ 2 * Real.sqrt (A0.length : ℝ))
    (htel1 : (ps1.map fun p => (p.elems.length : ℝ) /
      Real.sqrt ((p.elems.length : ℝ) * (M : ℝ) ^ (4 * p.K.length))).sum ≤ 2 * Real.sqrt (A1.length : ℝ))
    (hall : ∀ bp ∈ ps0.map (fun p => (false, p)) ++ ps1.map (fun p => (true, p)),
      bp.2.K.Nodup ∧ (∀ v ∈ bp.2.K, v ∉ I) ∧ bp.2.elems ≠ []) :
    let ps := ps0.map (fun p => (false, p)) ++ ps1.map (fun p => (true, p));
    (ps.attach.map fun x =>
      ((x.1.2.elems.length : ℝ) / (A.length : ℝ)) * psiA n M S_A (I ++ x.1.2.K) x.1.2.elems).sum ≤
      3 * psiA n M S_A I A := by
  intro ps
  have hAposR : (0 : ℝ) < (A.length : ℝ) := Nat.cast_pos.mpr hApos
  have hsqA_ne : Real.sqrt (A.length : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hAposR)
  have hpt : ∀ x : {bp // bp ∈ ps},
      ((x.1.2.elems.length : ℝ) / (A.length : ℝ)) * psiA n M S_A (I ++ x.1.2.K) x.1.2.elems =
        (psiA n M S_A I A / Real.sqrt (A.length : ℝ)) *
          ((x.1.2.elems.length : ℝ) /
            Real.sqrt ((x.1.2.elems.length : ℝ) * (M : ℝ) ^ (4 * x.1.2.K.length))) := fun x => by
    obtain ⟨hKnd, hdisjK, hPne⟩ := hall x.1 x.2
    have hIK_nd : (I ++ x.1.2.K).Nodup := List.nodup_append.mpr
      ⟨hInd, hKnd, fun a ha b hb hab => by subst hab; exact hdisjK a hb ha⟩
    have hIK_le : I.length + x.1.2.K.length ≤ n := by
      have h := list_nodup_len_le_of_sub (I ++ x.1.2.K) (List.finRange n) hIK_nd
        (fun v _ => List.mem_finRange v)
      rwa [List.length_append, List.length_finRange] at h
    have hMsplit : (M : ℝ) ^ (5 * n - 4 * (I ++ x.1.2.K).length) *
        (M : ℝ) ^ (4 * x.1.2.K.length) = (M : ℝ) ^ (5 * n - 4 * I.length) := by
      have hnat : M ^ (5 * n - 4 * (I ++ x.1.2.K).length) * M ^ (4 * x.1.2.K.length) =
          M ^ (5 * n - 4 * I.length) := by rw [← Nat.pow_add, List.length_append]; congr 1; omega
      simpa only [Nat.cast_mul, Nat.cast_pow] using congrArg (fun t : Nat => (t : ℝ)) hnat
    have hMpos : (0 : ℝ) < (M : ℝ) ^ (4 * x.1.2.K.length) := pow_pos (Nat.cast_pos.mpr hM1) _
    have hPpos : (0 : ℝ) < (x.1.2.elems.length : ℝ) :=
      Nat.cast_pos.mpr (List.length_pos_of_ne_nil hPne)
    have h2SApos : (0 : ℝ) < (2 : ℝ) ^ S_A := pow_pos (by norm_num) _
    dsimp only [psiA]
    have hrad : ((M ^ (5 * n - 4 * (I ++ x.1.2.K).length) : Nat) : ℝ) /
          ((x.1.2.elems.length * 2 ^ S_A : Nat) : ℝ) =
        (((M ^ (5 * n - 4 * I.length) : Nat) : ℝ) / ((A.length * 2 ^ S_A : Nat) : ℝ)) *
          ((A.length : ℝ) / ((x.1.2.elems.length : ℝ) * (M : ℝ) ^ (4 * x.1.2.K.length))) := by
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [ne_of_gt hPpos, ne_of_gt hAposR, ne_of_gt h2SApos, ne_of_gt hMpos]
      linarith [hMsplit]
    rw [hrad, Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
      Real.sqrt_div (le_of_lt hAposR)]
    have hsqA : Real.sqrt (A.length : ℝ) / (A.length : ℝ) = (Real.sqrt (A.length : ℝ))⁻¹ := by
      rw [div_eq_iff (ne_of_gt hAposR), eq_comm, inv_mul_eq_iff_eq_mul₀ hsqA_ne,
        Real.mul_self_sqrt (le_of_lt hAposR)]
    have hrew : (x.1.2.elems.length : ℝ) / (A.length : ℝ) *
        (Real.sqrt (((M ^ (5 * n - 4 * I.length) : Nat) : ℝ) / ((A.length * 2 ^ S_A : Nat) : ℝ)) *
          (Real.sqrt (A.length : ℝ) /
            Real.sqrt ((x.1.2.elems.length : ℝ) * (M : ℝ) ^ (4 * x.1.2.K.length)))) =
        (Real.sqrt (((M ^ (5 * n - 4 * I.length) : Nat) : ℝ) / ((A.length * 2 ^ S_A : Nat) : ℝ)) *
          (Real.sqrt (A.length : ℝ) / (A.length : ℝ))) *
        ((x.1.2.elems.length : ℝ) /
          Real.sqrt ((x.1.2.elems.length : ℝ) * (M : ℝ) ^ (4 * x.1.2.K.length))) := by ring
    rw [hrew, hsqA]; ring
  rw [List.map_congr_left fun x _ => hpt x, list_sum_const_mul_real]
  have h1 : (ps.attach.map fun x => (x.1.2.elems.length : ℝ) /
      Real.sqrt ((x.1.2.elems.length : ℝ) * (M : ℝ) ^ (4 * x.1.2.K.length))) =
      ps.map fun bp => (bp.2.elems.length : ℝ) /
        Real.sqrt ((bp.2.elems.length : ℝ) * (M : ℝ) ^ (4 * bp.2.K.length)) :=
    List.attach_map_val (l := ps) (f := fun bp => (bp.2.elems.length : ℝ) /
      Real.sqrt ((bp.2.elems.length : ℝ) * (M : ℝ) ^ (4 * bp.2.K.length)))
  rw [h1]; dsimp only [ps]
  rw [List.map_append, List.sum_append, List.map_map, List.map_map]
  have hsqrt_sum : Real.sqrt (A0.length : ℝ) + Real.sqrt (A1.length : ℝ) ≤
      Real.sqrt 2 * Real.sqrt (A.length : ℝ) := by
    have hq01 : (A0.length : ℝ) / (A.length : ℝ) + (A1.length : ℝ) / (A.length : ℝ) = 1 := by
      rw [← add_div]
      have hcast : (A0.length : ℝ) + (A1.length : ℝ) = (A.length : ℝ) := by exact_mod_cast hAsum
      rw [hcast, div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hApos))]
    have hs2 := sqrt_sum_two_le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hq01
    rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _)] at hs2
    have hmul := mul_le_mul_of_nonneg_right hs2 (Real.sqrt_nonneg (A.length : ℝ))
    rwa [add_mul, div_mul_cancel₀ _ hsqA_ne, div_mul_cancel₀ _ hsqA_ne] at hmul
  have h2sqrt2 : 2 * Real.sqrt 2 ≤ 3 := by
    have : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hcomb : ((ps0.map fun p => (p.elems.length : ℝ) /
        Real.sqrt ((p.elems.length : ℝ) * (M : ℝ) ^ (4 * p.K.length))).sum +
      (ps1.map fun p => (p.elems.length : ℝ) /
        Real.sqrt ((p.elems.length : ℝ) * (M : ℝ) ^ (4 * p.K.length))).sum) ≤
      3 * Real.sqrt (A.length : ℝ) := by nlinarith [Real.sqrt_nonneg (A.length : ℝ)]
  have hfac_nn : 0 ≤ psiA n M S_A I A / Real.sqrt (A.length : ℝ) :=
    div_nonneg (psiA_nonneg _ _ _ _ _) (Real.sqrt_nonneg _)
  change (psiA n M S_A I A / Real.sqrt (A.length : ℝ)) *
      ((ps0.map fun p => (p.elems.length : ℝ) /
        Real.sqrt ((p.elems.length : ℝ) * (M : ℝ) ^ (4 * p.K.length))).sum +
      (ps1.map fun p => (p.elems.length : ℝ) /
        Real.sqrt ((p.elems.length : ℝ) * (M : ℝ) ^ (4 * p.K.length))).sum) ≤ _
  calc _ ≤ (psiA n M S_A I A / Real.sqrt (A.length : ℝ)) * (3 * Real.sqrt (A.length : ℝ)) :=
        mul_le_mul_of_nonneg_left hcomb hfac_nn
    _ = 3 * psiA n M S_A I A := by field_simp [hsqA_ne]

-- Core recursive top-down GPW 2020 randomized simulation: transforms any deterministic
-- communication protocol `P` into a randomized decision tree `T` with hard-bounded query depth
-- `(T.depth + |I|) · log₂ M ≤ S_A` and exact potential-controlled event-probability accuracy across
-- all outer inputs `z` consistent with `(I, ρ)`.
private noncomputable def simRandBuild {n M S_A S_B C_U E : Nat} {α : Type}
    (hM1 : 1 ≤ M) (hCU1 : 1 ≤ C_U) (hE4 : 4 ≤ E)
    (hMbound : let r := 2 * ((S_B + 1) / 2 + 2);
      2 * r * (2 * C_U) * (r * n) * (32 * E ^ 2) ≤ M ^ 4)
    (defOut : α) :
    ∀ (P : DetCommProtocol (XDom n (M ^ 5)) (YDom n (M ^ 5)) α)
      (I : List (Fin n)) (αx : XDom n (M ^ 5)) (ρ : Fin n → Bool)
      (A : List (XDom n (M ^ 5))) (B : List (YDom n (M ^ 5))),
      RandSimState n M S_A S_B I αx ρ A B →
      { T : RandDT n α //
        (T.depth + I.length) * Nat.log 2 M ≤ S_A ∧
        ∀ (z : Assignment n), (∀ v ∈ I, z v = ρ v) → ∀ (F : α → Bool),
          |T.eventProb F z - rectTrueProb P A B z F| ≤
            2 * (3 : ℝ) ^ P.ccCost * psiA n M S_A I A +
            2 * (2 : ℝ) ^ P.ccCost * psiB n M S_B I αx ρ B +
            (P.ccCost : ℝ) * (5 / (E : ℝ) + 4 / (C_U : ℝ)) }
  | .leaf out, I, αx, ρ, A, B, hstate =>
      ⟨FinDist.pure (.leaf out),
        by
          have hdep0 : RandDT.depth (FinDist.pure (.leaf out) : RandDT n α) = 0 := rfl
          rw [hdep0, Nat.zero_add]
          exact depth_bound_of_a_large hM1 hstate.ind_nodup hstate.a_nodup hstate.a_fixed
            hstate.a_large,
        fun z hzI F => by
          let J := (List.finRange n).filter fun v => decide (v ∉ I)
          have hBbig' : (yFiber I αx ρ).length ≤ B.length * 2 ^ (S_B + 1) :=
            Nat.le_trans hstate.b_large
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
          have huf := gpw_dense_rect_uniform_fiber I J M (S_B + 1) E αx ρ A B hM1 (by omega)
            hstate.ind_nodup ((List.nodup_finRange n).filter _)
            (fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2)
            (fun v hv => List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩)
            hstate.a_nodup hstate.a_ne hstate.a_fixed hstate.a_dense
            hstate.b_nodup hstate.b_sub hBbig' (mbound_c1 hCU1 hMbound) z hzI
          have hYI_pos : 0 < (yFiber I αx ρ).length := yFiber_length_pos I hstate.ind_nodup αx ρ
          have hBpos : 0 < B.length := by
            by_contra h0; have : B.length = 0 := by omega
            have hb := hstate.b_large; rw [this, Nat.zero_mul] at hb; omega
          have hfib_pos := fib_pos_of_uf (List.length_pos_of_ne_nil hstate.a_ne) hBpos hE4 huf
          have hfib_ne : (rectFiberCount A B z : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt hfib_pos)
          have hsame : RandDT.eventProb (FinDist.pure (.leaf out) : RandDT n α) F z =
              rectTrueProb (.leaf out) A B z F := by
            dsimp only [RandDT.eventProb, FinDist.prob, rectTrueProb, rectEventCount, rectFiberCount,
              DetCommProtocol.eval]
            rw [FinDist.expect_pure]
            simp only [PNP.QueryTFNP.QueryDT.eval]
            by_cases hFo : F out = true
            · simp only [hFo, ↓reduceIte, Bool.and_true]
              exact (div_self hfib_ne).symm
            · have hFoF : F out = false := Bool.eq_false_iff.mpr hFo
              simp only [hFoF, Bool.false_eq_true, ↓reduceIte, Bool.and_false, List.filter_false,
                List.length_nil, natSum_const, Nat.mul_zero, Nat.cast_zero, zero_div]
          rw [hsame, sub_self, abs_zero]
          have h1 := psiA_nonneg n M S_A I A; have h2 := psiB_nonneg n M S_B I αx ρ B
          simp only [DetCommProtocol.ccCost, Nat.cast_zero, zero_mul, add_zero]; positivity⟩
  | .bob g l r, I, αx, ρ, A, B, hstate => by
      have hYI_pos : 0 < (yFiber I αx ρ).length := yFiber_length_pos I hstate.ind_nodup αx ρ
      have hBpos : 0 < B.length := by
        by_contra h0; have : B.length = 0 := by omega
        have hb := hstate.b_large; rw [this, Nat.zero_mul] at hb; omega
      let B0 := B.filter fun y => !g y
      let B1 := B.filter g
      have hBsum : B0.length + B1.length = B.length := by
        dsimp only [B0, B1]; clear * -
        induction B with
        | nil => simp
        | cons y ys ih => simp only [List.filter_cons, List.length_cons]; cases g y <;> simp <;> omega
      have hId_le : I.length * Nat.log 2 M ≤ S_A :=
        depth_bound_of_a_large hM1 hstate.ind_nodup hstate.a_nodup hstate.a_fixed hstate.a_large
      have hPureDep : (RandDT.depth (FinDist.pure (.leaf defOut) : RandDT n α) + I.length) *
          Nat.log 2 M ≤ S_A := by
        have h0 : RandDT.depth (FinDist.pure (.leaf defOut) : RandDT n α) = 0 := rfl
        rwa [h0, Nat.zero_add]
      let sub0 : { T : RandDT n α //
          (T.depth + I.length) * Nat.log 2 M ≤ S_A ∧
          ((yFiber I αx ρ).length ≤ B0.length * 2 ^ S_B →
            ∀ (z : Assignment n), (∀ v ∈ I, z v = ρ v) → ∀ (F : α → Bool),
              |T.eventProb F z - rectTrueProb l A B0 z F| ≤
                2 * (3 : ℝ) ^ l.ccCost * psiA n M S_A I A +
                2 * (2 : ℝ) ^ l.ccCost * psiB n M S_B I αx ρ B0 +
                (l.ccCost : ℝ) * (5 / (E : ℝ) + 4 / (C_U : ℝ))) } :=
        if hB0 : (yFiber I αx ρ).length ≤ B0.length * 2 ^ S_B then
          let hst0 : RandSimState n M S_A S_B I αx ρ A B0 :=
            ⟨hstate.ind_nodup, hstate.a_nodup, hstate.a_ne, hstate.a_fixed, hstate.a_dense,
              hstate.a_large, hstate.b_nodup.filter _,
              fun y hy => hstate.b_sub y (List.mem_filter.mp hy).1, hB0⟩
          let rc := simRandBuild hM1 hCU1 hE4 hMbound defOut l I αx ρ A B0 hst0
          ⟨rc.val, rc.property.1, fun _ => rc.property.2⟩
        else ⟨FinDist.pure (.leaf defOut), hPureDep, fun h => False.elim (hB0 h)⟩
      let sub1 : { T : RandDT n α //
          (T.depth + I.length) * Nat.log 2 M ≤ S_A ∧
          ((yFiber I αx ρ).length ≤ B1.length * 2 ^ S_B →
            ∀ (z : Assignment n), (∀ v ∈ I, z v = ρ v) → ∀ (F : α → Bool),
              |T.eventProb F z - rectTrueProb r A B1 z F| ≤
                2 * (3 : ℝ) ^ r.ccCost * psiA n M S_A I A +
                2 * (2 : ℝ) ^ r.ccCost * psiB n M S_B I αx ρ B1 +
                (r.ccCost : ℝ) * (5 / (E : ℝ) + 4 / (C_U : ℝ))) } :=
        if hB1 : (yFiber I αx ρ).length ≤ B1.length * 2 ^ S_B then
          let hst1 : RandSimState n M S_A S_B I αx ρ A B1 :=
            ⟨hstate.ind_nodup, hstate.a_nodup, hstate.a_ne, hstate.a_fixed, hstate.a_dense,
              hstate.a_large, hstate.b_nodup.filter _,
              fun y hy => hstate.b_sub y (List.mem_filter.mp hy).1, hB1⟩
          let rc := simRandBuild hM1 hCU1 hE4 hMbound defOut r I αx ρ A B1 hst1
          ⟨rc.val, rc.property.1, fun _ => rc.property.2⟩
        else ⟨FinDist.pure (.leaf defOut), hPureDep, fun h => False.elim (hB1 h)⟩
      let q0 : ℝ := (B0.length : ℝ) / (B.length : ℝ)
      let q1 : ℝ := (B1.length : ℝ) / (B.length : ℝ)
      have hq_nn : ∀ e ∈ [(q0, sub0.val), (q1, sub1.val)], 0 ≤ e.1 := fun e he => by
        rcases List.mem_cons.mp he with rfl | he'
        · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        · rcases List.mem_singleton.mp he' with rfl
          exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hq_sum : (([(q0, sub0.val), (q1, sub1.val)]).map Prod.fst).sum = 1 := by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, q0, q1]
        rw [← add_div, show (B0.length : ℝ) + (B1.length : ℝ) = (B.length : ℝ) by exact_mod_cast hBsum,
          div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hBpos))]
      let T : RandDT n α := FinDist.mix [(q0, sub0.val), (q1, sub1.val)] hq_nn hq_sum
      refine ⟨T, ?_, fun z hzI F => ?_⟩
      · have hTdep : T.depth ≤ max sub0.val.depth sub1.val.depth :=
          RandDT.depth_le_of_all T _ fun e he => by
            dsimp only [T, FinDist.mix] at he
            obtain ⟨w, hw, hmap⟩ := List.mem_flatMap.mp he
            obtain ⟨e', he', rfl⟩ := List.mem_map.mp hmap
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact Nat.le_trans (sub0.val.dtDepth_le_depth e' he') (Nat.le_max_left _ _)
            · rcases List.mem_singleton.mp hw' with rfl
              exact Nat.le_trans (sub1.val.dtDepth_le_depth e' he') (Nat.le_max_right _ _)
        have hmax_le : (max sub0.val.depth sub1.val.depth + I.length) * Nat.log 2 M ≤ S_A := by
          by_cases hcmp : sub0.val.depth ≤ sub1.val.depth
          · rw [max_eq_right hcmp]; exact sub1.property.1
          · rw [max_eq_left (by omega)]; exact sub0.property.1
        exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hTdep _)) hmax_le
      · let k := max l.ccCost r.ccCost
        have hcc_eq : (DetCommProtocol.bob g l r).ccCost = k + 1 := rfl
        rw [hcc_eq]
        by_cases hboth : ¬ ((yFiber I αx ρ).length ≤ B0.length * 2 ^ S_B) ∧
            ¬ ((yFiber I αx ρ).length ≤ B1.length * 2 ^ S_B)
        · have hBsplit : B.length * 2 ^ S_B = B0.length * 2 ^ S_B + B1.length * 2 ^ S_B := by
            rw [← hBsum, Nat.add_mul]
          have hBsmall : B.length * 2 ^ S_B < 2 * (yFiber I αx ρ).length := by omega
          have hpsi_ge : 1 / Real.sqrt 2 ≤ psiB n M S_B I αx ρ B := by
            dsimp only [psiB]
            rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
            have h1 : (1 / 2 : ℝ) ≤ ((yFiber I αx ρ).length : ℝ) / ((B.length * 2 ^ S_B : Nat) : ℝ) := by
              rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2)
                (Nat.cast_pos.mpr (Nat.mul_pos hBpos (Nat.pow_pos (by decide))))]
              have hcast : ((B.length * 2 ^ S_B : Nat) : ℝ) < 2 * ((yFiber I αx ρ).length : ℝ) := by
                exact_mod_cast hBsmall
              linarith
            have hsq := Real.sqrt_le_sqrt h1
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one] at hsq
            have hmul := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg 2)
            rwa [div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))] at hmul
          have hT_b : 0 ≤ T.eventProb F z ∧ T.eventProb F z ≤ 1 := T.prob_bounds (fun t => F (t.eval z))
          have hR_b := rectTrueProb_bounds (.bob g l r) A B z F
          have hdiff1 : |T.eventProb F z - rectTrueProb (.bob g l r) A B z F| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [hT_b.1, hT_b.2, hR_b.1, hR_b.2]
          have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
            calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
              _ ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          have h1le : 1 ≤ 2 * (1 / Real.sqrt 2) := by
            rw [mul_one_div, one_le_div (Real.sqrt_pos.mpr (by norm_num))]; exact hsqrt2
          have hpa := psiA_nonneg n M S_A I A; have hpb := psiB_nonneg n M S_B I αx ρ B
          have htail : 0 ≤ ((k + 1 : Nat) : ℝ) * (5 / (E : ℝ) + 4 / (C_U : ℝ)) := by positivity
          have htermA : 0 ≤ 2 * (3 : ℝ) ^ (k + 1) * psiA n M S_A I A := by positivity
          nlinarith
        · let J := (List.finRange n).filter fun v => decide (v ∉ I)
          have hBbig' : (yFiber I αx ρ).length ≤ B.length * 2 ^ (S_B + 1) :=
            Nat.le_trans hstate.b_large
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
          have hufB := gpw_dense_rect_uniform_fiber I J M (S_B + 1) E αx ρ A B hM1 (by omega)
            hstate.ind_nodup ((List.nodup_finRange n).filter _)
            (fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2)
            (fun v hv => List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩)
            hstate.a_nodup hstate.a_ne hstate.a_fixed hstate.a_dense
            hstate.b_nodup hstate.b_sub hBbig' (mbound_c1 hCU1 hMbound) z hzI
          have hfib_pos := fib_pos_of_uf (List.length_pos_of_ne_nil hstate.a_ne) hBpos hE4 hufB
          have hfib_ne : (rectFiberCount A B z : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt hfib_pos)
          let p0 : ℝ := (rectFiberCount A B0 z : ℝ) / (rectFiberCount A B z : ℝ)
          let p1 : ℝ := (rectFiberCount A B1 z : ℝ) / (rectFiberCount A B z : ℝ)
          have hqsum' : q0 + q1 = 1 := by
            simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using hq_sum
          have hp_sum : p0 + p1 = 1 := by
            dsimp only [p0, p1]
            rw [← add_div, show (rectFiberCount A B0 z : ℝ) + (rectFiberCount A B1 z : ℝ) =
                (rectFiberCount A B z : ℝ) by exact_mod_cast rectFiberCount_filter_B_split A B g z,
              div_self hfib_ne]
          have hpq_diff : |p0 - q0| ≤ 3 / (E : ℝ) ∧ |p1 - q1| ≤ 3 / (E : ℝ) := by
            by_cases hB0 : (yFiber I αx ρ).length ≤ B0.length * 2 ^ S_B
            · have hd0 := bob_ratio_one_side hM1 hCU1 hE4 hMbound hstate (hstate.b_nodup.filter _)
                (fun y hy => (List.mem_filter.mp hy).1) (List.length_filter_le _ _) hB0 z hzI
              have hd1 : |p1 - q1| = |p0 - q0| := by
                rw [show p1 - q1 = -(p0 - q0) by linarith, abs_neg]
              exact ⟨hd0, hd1 ▸ hd0⟩
            · have hB1 : (yFiber I αx ρ).length ≤ B1.length * 2 ^ S_B := by
                by_contra h1; exact hboth ⟨hB0, h1⟩
              have hd1 := bob_ratio_one_side hM1 hCU1 hE4 hMbound hstate (hstate.b_nodup.filter _)
                (fun y hy => (List.mem_filter.mp hy).1) (List.length_filter_le _ _) hB1 z hzI
              have hd0 : |p0 - q0| = |p1 - q1| := by
                rw [show p0 - q0 = -(p1 - q1) by linarith, abs_neg]
              exact ⟨hd0 ▸ hd1, hd1⟩
          have hT_decomp : T.eventProb F z = q0 * sub0.val.eventProb F z + q1 * sub1.val.eventProb F z := by
            dsimp only [RandDT.eventProb, FinDist.prob, T]; rw [FinDist.expect_mix]; simp
          have hR_decomp : rectTrueProb (.bob g l r) A B z F =
              p0 * rectTrueProb l A B0 z F + p1 * rectTrueProb r A B1 z F := by
            have hmul_b : ∀ (sub : DetCommProtocol (XDom n (M ^ 5)) (YDom n (M ^ 5)) α)
                (Bb : List (YDom n (M ^ 5))),
                (rectFiberCount A Bb z : ℝ) / (rectFiberCount A B z : ℝ) * rectTrueProb sub A Bb z F =
                (rectEventCount sub A Bb z F : ℝ) / (rectFiberCount A B z : ℝ) := fun sub Bb => by
              dsimp only [rectTrueProb]
              by_cases hf : rectFiberCount A Bb z = 0
              · have he0 := Nat.eq_zero_of_le_zero (hf ▸ rectEventCount_le_fiber sub A Bb z F)
                simp [hf, he0]
              · field_simp [Nat.cast_ne_zero.mpr hf, hfib_ne]
            dsimp only [p0, p1]
            rw [hmul_b l B0, hmul_b r B1, ← add_div]
            dsimp only [rectTrueProb]; congr 1
            exact_mod_cast (rectEventCount_filter_B_bob g l r A B z F).symm
          have hmix := mixture_event_diff_le [false, true]
            (fun b => if b then p1 else p0) (fun b => if b then q1 else q0)
            (fun b => if b then rectTrueProb r A B1 z F else rectTrueProb l A B0 z F)
            (fun b => if b then sub1.val.eventProb F z else sub0.val.eventProb F z)
            (fun b _ => by cases b <;> exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (fun b _ => by cases b <;> exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (by simpa [add_comm] using hp_sum) (by simpa using hq_sum)
            (fun b _ => by cases b; exact rectTrueProb_bounds l A B0 z F; exact rectTrueProb_bounds r A B1 z F)
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            Bool.false_eq_true, ↓reduceIte] at hmix
          have hbr0 := bob_branch_err_le (E := E) (C_U := C_U) (k := k) hYI_pos hBpos
            (Nat.le_max_left _ _) (fun h => sub0.property.2 h z hzI F)
          have hbr1 := bob_branch_err_le (E := E) (C_U := C_U) (k := k) hYI_pos hBpos
            (Nat.le_max_right _ _) (fun h => sub1.property.2 h z hzI F)
          have hsq2 := sqrt_sum_two_le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hqsum'
          have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          have h3pow : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          have h2pow : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := pow_succ 2 k
          have hpa := psiA_nonneg n M S_A I A; have hpb := psiB_nonneg n M S_B I αx ρ B
          have hEpos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr (by omega)
          have hCUpos : (0 : ℝ) < (C_U : ℝ) := Nat.cast_pos.mpr hCU1
          have hsum_q : q0 * (2 * (3 : ℝ) ^ k * psiA n M S_A I A + (k : ℝ) * (5 / (E : ℝ) + 4 / (C_U : ℝ))) +
              q1 * (2 * (3 : ℝ) ^ k * psiA n M S_A I A + (k : ℝ) * (5 / (E : ℝ) + 4 / (C_U : ℝ))) =
              2 * (3 : ℝ) ^ k * psiA n M S_A I A + (k : ℝ) * (5 / (E : ℝ) + 4 / (C_U : ℝ)) := by
            rw [← add_mul, hqsum', one_mul]
          have hsum_B : 2 * (2 : ℝ) ^ k * Real.sqrt q0 * psiB n M S_B I αx ρ B +
              2 * (2 : ℝ) ^ k * Real.sqrt q1 * psiB n M S_B I αx ρ B ≤
              2 * (2 : ℝ) ^ (k + 1) * psiB n M S_B I αx ρ B := by
            rw [h2pow]
            have hfac : 2 * (2 : ℝ) ^ k * Real.sqrt q0 * psiB n M S_B I αx ρ B +
                2 * (2 : ℝ) ^ k * Real.sqrt q1 * psiB n M S_B I αx ρ B =
                2 * (2 : ℝ) ^ k * (Real.sqrt q0 + Real.sqrt q1) * psiB n M S_B I αx ρ B := by ring
            rw [hfac]
            have hnnB : 0 ≤ 2 * (2 : ℝ) ^ k * psiB n M S_B I αx ρ B := by positivity
            nlinarith
          have htv : (1 / 2 : ℝ) * (|p0 - q0| + |p1 - q1|) ≤ 5 / (E : ℝ) + 4 / (C_U : ℝ) := by
            have hCU0 : (0 : ℝ) ≤ 4 / (C_U : ℝ) := by positivity
            have hE0 : (0 : ℝ) ≤ 2 / (E : ℝ) := by positivity
            have hdiffE : (5 : ℝ) / (E : ℝ) - 3 / (E : ℝ) = 2 / (E : ℝ) := by ring
            linarith [hpq_diff.1, hpq_diff.2, hCU0, hE0, hdiffE]
          rw [abs_sub_comm (T.eventProb F z), hT_decomp, hR_decomp,
            show ((k + 1 : Nat) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
          nlinarith [hmix, hbr0, hbr1, hsum_q, hsum_B, htv, h3pow]
  | .alice f l r, I, αx, ρ, A, B, hstate => by
      have hYI_pos : 0 < (yFiber I αx ρ).length := yFiber_length_pos I hstate.ind_nodup αx ρ
      have hBpos : 0 < B.length := by
        by_contra h0; have : B.length = 0 := by omega
        have hb := hstate.b_large; rw [this, Nat.zero_mul] at hb; omega
      have hApos : 0 < A.length := List.length_pos_of_ne_nil hstate.a_ne
      let J := (List.finRange n).filter fun v => decide (v ∉ I)
      have hJnd : J.Nodup := (List.nodup_finRange n).filter _
      have hJdisj : ∀ v ∈ J, v ∉ I := fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2
      have hJcov : ∀ v : Fin n, v ∉ I → v ∈ J :=
        fun v hv => List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩
      let A0 := A.filter fun x => !f x
      let A1 := A.filter f
      have hAperm : (A0 ++ A1).Perm A := by
        dsimp only [A0, A1]; clear * -
        induction A with
        | nil => simp
        | cons x xs ih =>
            simp only [List.filter_cons]
            cases f x with
            | false =>
                simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.cons_append]
                exact ih.cons x
            | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                exact List.perm_middle.trans (ih.cons x)
      have hAsum : A0.length + A1.length = A.length := by
        have h := hAperm.length_eq; rwa [List.length_append] at h
      let ps0 := densityCarveFull J M αx A0
      let ps1 := densityCarveFull J M αx A1
      have hsp0 := densityCarveFull_spec J M hJnd hM1 αx A0 (hstate.a_nodup.filter _)
      have hsp1 := densityCarveFull_spec J M hJnd hM1 αx A1 (hstate.a_nodup.filter _)
      let ps : List (Bool × CarvedPiece n (M ^ 5)) :=
        ps0.map (fun p => (false, p)) ++ ps1.map (fun p => (true, p))
      have hps_perm : (ps.flatMap fun bp => bp.2.elems).Perm A := by
        dsimp only [ps]; rw [List.flatMap_append, List.flatMap_map, List.flatMap_map]
        exact (hsp0.1.append hsp1.1).trans hAperm
      have hps_len_sum : (ps.map fun bp => bp.2.elems.length).sum = A.length := by
        have h := hps_perm.length_eq; rwa [flatMap_length_eq_sum_map] at h
      have hps_all : ∀ bp ∈ ps,
          bp.2.K.Nodup ∧ (∀ v ∈ bp.2.K, v ∈ J) ∧
          bp.2.elems.Nodup ∧ bp.2.elems ≠ [] ∧
          (∀ x ∈ bp.2.elems, x ∈ A) ∧ (∀ x ∈ bp.2.elems, f x = bp.1) ∧
          (∀ x ∈ bp.2.elems, ∀ v ∈ bp.2.K, x v = bp.2.β v) ∧
          MDense bp.2.elems (J.filter fun v => decide (v ∉ bp.2.K)) M := fun bp hbp => by
        rcases List.mem_append.mp hbp with h0 | h1
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h0
          obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hsp0.2.2.1 p hp
          refine ⟨a1, a2, a3, a4, fun x hx => (List.mem_filter.mp (a5 x hx)).1, fun x hx => ?_, a6, a7⟩
          have hnf := (List.mem_filter.mp (a5 x hx)).2; cases hfx : f x <;> simp [hfx] at hnf ⊢
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
          obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hsp1.2.2.1 p hp
          exact ⟨a1, a2, a3, a4, fun x hx => (List.mem_filter.mp (a5 x hx)).1,
            fun x hx => (List.mem_filter.mp (a5 x hx)).2, a6, a7⟩
      have hId_le : I.length * Nat.log 2 M ≤ S_A :=
        depth_bound_of_a_large hM1 hstate.ind_nodup hstate.a_nodup hstate.a_fixed hstate.a_large
      have hPureDep : (RandDT.depth (FinDist.pure (.leaf defOut) : RandDT n α) + I.length) *
          Nat.log 2 M ≤ S_A := by
        have h0 : RandDT.depth (FinDist.pure (.leaf defOut) : RandDT n α) = 0 := rfl
        rwa [h0, Nat.zero_add]
      let buildPiece : ∀ (bp : Bool × CarvedPiece n (M ^ 5)), bp ∈ ps →
          { T : RandDT n α //
            (T.depth + I.length) * Nat.log 2 M ≤ S_A ∧
            (pieceBobUniformB E B bp.2 = true →
              ∀ (z : Assignment n), (∀ v ∈ I, z v = ρ v) → ∀ (F : α → Bool),
                let B_p := B.filter fun y => bp.2.K.all fun v => y v (bp.2.β v) == z v
                let α' : XDom n (M ^ 5) := fun v => if v ∈ I then αx v else bp.2.β v
                let ρ'' : Fin n → Bool := fun v => if v ∈ I then ρ v else z v
                |T.eventProb F z - rectTrueProb (if bp.1 then r else l) bp.2.elems B_p z F| ≤
                  2 * (3 : ℝ) ^ (max l.ccCost r.ccCost) * psiA n M S_A (I ++ bp.2.K) bp.2.elems +
                  2 * (2 : ℝ) ^ (max l.ccCost r.ccCost) * psiB n M S_B (I ++ bp.2.K) α' ρ'' B_p +
                  ((max l.ccCost r.ccCost : Nat) : ℝ) * (5 / (E : ℝ) + 4 / (C_U : ℝ))) } :=
        fun bp hbp => by
          have hall := hps_all bp hbp; let p := bp.2
          have hdisjK : ∀ v ∈ p.K, v ∉ I := fun v hv => hJdisj v (hall.2.1 v hv)
          have hIK_nd : (I ++ p.K).Nodup := List.nodup_append.mpr
            ⟨hstate.ind_nodup, hall.1, fun a ha b hb hab => by subst hab; exact hdisjK a hb ha⟩
          let α' : XDom n (M ^ 5) := fun v => if v ∈ I then αx v else p.β v
          have hAfix' : ∀ x ∈ p.elems, ∀ v ∈ I ++ p.K, x v = α' v := fun x hx v hv => by
            rcases List.mem_append.mp hv with hvI | hvK
            · simp only [α', hvI, ↓reduceIte]; exact hstate.a_fixed x (hall.2.2.2.2.1 x hx) v hvI
            · have hvNI := hdisjK v hvK; simp only [α', hvNI, ↓reduceIte]
              exact hall.2.2.2.2.2.2.1 x hx v hvK
          have hAdense' : MDense p.elems ((List.finRange n).filter fun v => decide (v ∉ I ++ p.K)) M := by
            have hfeq : ((List.finRange n).filter fun v => decide (v ∉ I ++ p.K)) =
                (J.filter fun v => decide (v ∉ p.K)) := by
              dsimp only [J]; rw [List.filter_filter]; congr 1; funext v
              by_cases hvI : v ∈ I <;> by_cases hvK : v ∈ p.K <;> simp [List.mem_append, hvI, hvK]
            rw [hfeq]; exact hall.2.2.2.2.2.2.2
          by_cases hgood : pieceBobUniformB E B p = true ∧
              M ^ (5 * n - 4 * (I ++ p.K).length) ≤ p.elems.length * 2 ^ S_A
          · have hIK_dep : (I ++ p.K).length * Nat.log 2 M ≤ S_A :=
              depth_bound_of_a_large hM1 hIK_nd hall.2.2.1 hAfix' hgood.2
            have hPureIK : (RandDT.depth (FinDist.pure (.leaf defOut) : RandDT n α) +
                (I ++ p.K).length) * Nat.log 2 M ≤ S_A := by
              have h0 : RandDT.depth (FinDist.pure (.leaf defOut) : RandDT n α) = 0 := rfl
              rwa [h0, Nat.zero_add]
            let cont : ∀ ρ' : Fin n → Bool,
                { T' : RandDT n α //
                  (T'.depth + (I ++ p.K).length) * Nat.log 2 M ≤ S_A ∧
                  ∀ (z : Assignment n), (∀ v ∈ I, z v = ρ v) → (∀ v ∈ p.K, ρ' v = z v) →
                    ∀ (F : α → Bool),
                      let B_p := B.filter fun y => p.K.all fun v => y v (p.β v) == z v
                      let ρ'' : Fin n → Bool := fun v => if v ∈ I then ρ v else z v
                      |T'.eventProb F z - rectTrueProb (if bp.1 then r else l) p.elems B_p z F| ≤
                        2 * (3 : ℝ) ^ (max l.ccCost r.ccCost) * psiA n M S_A (I ++ p.K) p.elems +
                        2 * (2 : ℝ) ^ (max l.ccCost r.ccCost) * psiB n M S_B (I ++ p.K) α' ρ'' B_p +
                        ((max l.ccCost r.ccCost : Nat) : ℝ) * (5 / (E : ℝ) + 4 / (C_U : ℝ)) } :=
              fun ρ' => by
                let B_ρ := B.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v
                let ρ_full : Fin n → Bool := fun v => if v ∈ I then ρ v else ρ' v
                by_cases hBρ : (yFiber (I ++ p.K) α' ρ_full).length ≤ B_ρ.length * 2 ^ S_B
                · have hst' : RandSimState n M S_A S_B (I ++ p.K) α' ρ_full p.elems B_ρ :=
                    { ind_nodup := hIK_nd, a_nodup := hall.2.2.1, a_ne := hall.2.2.2.1,
                      a_fixed := hAfix', a_dense := hAdense', a_large := hgood.2,
                      b_nodup := hstate.b_nodup.filter _, b_large := hBρ,
                      b_sub := fun y hy => by
                        obtain ⟨hyB, hyK⟩ := List.mem_filter.mp hy
                        obtain ⟨hyY, hyI⟩ := List.mem_filter.mp (hstate.b_sub y hyB)
                        refine List.mem_filter.mpr ⟨hyY, List.all_eq_true.mpr fun v hv => ?_⟩
                        rcases List.mem_append.mp hv with hvI | hvK
                        · simp only [α', ρ_full, hvI, ↓reduceIte]; exact List.all_eq_true.mp hyI v hvI
                        · have hvNI := hdisjK v hvK; simp only [α', ρ_full, hvNI, ↓reduceIte]
                          exact List.all_eq_true.mp hyK v hvK }
                  let recP : { T' : RandDT n α //
                      (T'.depth + (I ++ p.K).length) * Nat.log 2 M ≤ S_A ∧
                      ∀ (z : Assignment n), (∀ v ∈ I ++ p.K, z v = ρ_full v) → ∀ (F : α → Bool),
                        |T'.eventProb F z - rectTrueProb (if bp.1 then r else l) p.elems B_ρ z F| ≤
                          2 * (3 : ℝ) ^ (if bp.1 then r else l).ccCost * psiA n M S_A (I ++ p.K) p.elems +
                          2 * (2 : ℝ) ^ (if bp.1 then r else l).ccCost * psiB n M S_B (I ++ p.K) α' ρ_full B_ρ +
                          ((if bp.1 then r else l).ccCost : ℝ) * (5 / (E : ℝ) + 4 / (C_U : ℝ)) } :=
                    match hbit : bp.1 with
                    | false =>
                        let rc := simRandBuild hM1 hCU1 hE4 hMbound defOut l (I ++ p.K) α' ρ_full
                          p.elems B_ρ hst'
                        ⟨rc.val, by simp only [Bool.false_eq_true, ↓reduceIte]; exact rc.property⟩
                    | true =>
                        let rc := simRandBuild hM1 hCU1 hE4 hMbound defOut r (I ++ p.K) α' ρ_full
                          p.elems B_ρ hst'
                        ⟨rc.val, by simp only [↓reduceIte]; exact rc.property⟩
                  exact ⟨recP.val, recP.property.1, fun z hzI hρ'z F => by
                    have hzfull : ∀ v ∈ I ++ p.K, z v = ρ_full v := fun v hv => by
                      rcases List.mem_append.mp hv with hvI | hvK
                      · simp only [ρ_full, hvI, ↓reduceIte]; exact hzI v hvI
                      · have hvNI := hdisjK v hvK; simp only [ρ_full, hvNI, ↓reduceIte]; exact (hρ'z v hvK).symm
                    have hBeq : B_ρ = B.filter fun y => p.K.all fun v => y v (p.β v) == z v :=
                      List.filter_congr fun y _ => list_all_eq_of_mem fun v hv => by rw [hρ'z v hv]
                    have hYFeq : (yFiber (I ++ p.K) α' ρ_full).length =
                        (yFiber (I ++ p.K) α' (fun v => if v ∈ I then ρ v else z v)).length :=
                      Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide))
                        ((yFiber_length_mul_pow (I ++ p.K) hIK_nd α' ρ_full).trans
                          (yFiber_length_mul_pow (I ++ p.K) hIK_nd α' _).symm)
                    have hih := recP.property.2 z hzfull F
                    have hrectEq : rectTrueProb (if bp.1 then r else l) p.elems B_ρ z F =
                        rectTrueProb (if bp.1 then r else l) p.elems
                          (B.filter fun y => p.K.all fun v => y v (p.β v) == z v) z F := by
                      rw [hBeq]
                    have hpsiBeq : psiB n M S_B (I ++ p.K) α' ρ_full B_ρ =
                        psiB n M S_B (I ++ p.K) α' (fun v => if v ∈ I then ρ v else z v)
                          (B.filter fun y => p.K.all fun v => y v (p.β v) == z v) := by
                      dsimp only [psiB]; rw [hYFeq, hBeq]
                    generalize recP.val.eventProb F z = tv at hih ⊢
                    rw [hrectEq, hpsiBeq] at hih
                    have hcle : (if bp.1 then r else l).ccCost ≤ max l.ccCost r.ccCost := by
                      cases bp.1; exact Nat.le_max_left _ _; exact Nat.le_max_right _ _
                    have h3le : (3 : ℝ) ^ (if bp.1 then r else l).ccCost ≤
                        (3 : ℝ) ^ max l.ccCost r.ccCost := pow_le_pow_right₀ (by norm_num) hcle
                    have h2le : (2 : ℝ) ^ (if bp.1 then r else l).ccCost ≤
                        (2 : ℝ) ^ max l.ccCost r.ccCost := pow_le_pow_right₀ (by norm_num) hcle
                    have hkle : ((if bp.1 then r else l).ccCost : ℝ) ≤
                        ((max l.ccCost r.ccCost : Nat) : ℝ) := Nat.cast_le.mpr hcle
                    have hpa := psiA_nonneg n M S_A (I ++ p.K) p.elems
                    have hpb := psiB_nonneg n M S_B (I ++ p.K) α' (fun v => if v ∈ I then ρ v else z v)
                      (B.filter fun y => p.K.all fun v => y v (p.β v) == z v)
                    have hγnn : 0 ≤ 5 / (E : ℝ) + 4 / (C_U : ℝ) := by positivity
                    nlinarith⟩
                · exact ⟨FinDist.pure (.leaf defOut), hPureIK, fun z _ hρ'z F => by
                    have hBeq : B_ρ = B.filter fun y => p.K.all fun v => y v (p.β v) == z v :=
                      List.filter_congr fun y _ => list_all_eq_of_mem fun v hv => by rw [hρ'z v hv]
                    have hYFeq : (yFiber (I ++ p.K) α' ρ_full).length =
                        (yFiber (I ++ p.K) α' (fun v => if v ∈ I then ρ v else z v)).length :=
                      Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide))
                        ((yFiber_length_mul_pow (I ++ p.K) hIK_nd α' ρ_full).trans
                          (yFiber_length_mul_pow (I ++ p.K) hIK_nd α' _).symm)
                    have hBρ_pos : 0 < B_ρ.length := by
                      have hhalf := alice_piece_b_half hE4 hall.1 hgood.1 ρ'
                      by_contra h0; have : B_ρ.length = 0 := by omega
                      dsimp only [B_ρ] at this; rw [this, Nat.mul_zero, Nat.mul_zero] at hhalf; omega
                    have h1le : 1 ≤ psiB n M S_B (I ++ p.K) α' (fun v => if v ∈ I then ρ v else z v)
                        (B.filter fun y => p.K.all fun v => y v (p.β v) == z v) := by
                      dsimp only [psiB]
                      rw [← hBeq, ← hYFeq, Real.le_sqrt zero_le_one
                        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), one_pow,
                        one_le_div (Nat.cast_pos.mpr (Nat.mul_pos hBρ_pos (Nat.pow_pos (by decide))))]
                      exact Nat.cast_le.mpr (by omega)
                    have hdiff1 : |RandDT.eventProb (FinDist.pure (.leaf defOut) : RandDT n α) F z -
                        rectTrueProb (if bp.1 then r else l) p.elems
                          (B.filter fun y => p.K.all fun v => y v (p.β v) == z v) z F| ≤ 1 := by
                      have hb1 : 0 ≤ RandDT.eventProb (FinDist.pure (.leaf defOut) : RandDT n α) F z ∧
                          RandDT.eventProb (FinDist.pure (.leaf defOut) : RandDT n α) F z ≤ 1 :=
                        (FinDist.pure (.leaf defOut) : RandDT n α).prob_bounds (fun t => F (t.eval z))
                      have hb2 := rectTrueProb_bounds (if bp.1 then r else l) p.elems
                        (B.filter fun y => p.K.all fun v => y v (p.β v) == z v) z F
                      rw [abs_le]; constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]
                    have h2k : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ (max l.ccCost r.ccCost) := by
                      have : (1 : ℝ) ≤ (2 : ℝ) ^ (max l.ccCost r.ccCost) := one_le_pow₀ (by norm_num); linarith
                    have hpa := psiA_nonneg n M S_A (I ++ p.K) p.elems
                    have hnn1 : 0 ≤ 2 * (3 : ℝ) ^ (max l.ccCost r.ccCost) *
                        psiA n M S_A (I ++ p.K) p.elems := by positivity
                    have hnn2 : 0 ≤ ((max l.ccCost r.ccCost : Nat) : ℝ) *
                        (5 / (E : ℝ) + 4 / (C_U : ℝ)) := by positivity
                    nlinarith⟩
            exact ⟨RandDT.queryList p.K ρ (fun ρ' => (cont ρ').val),
              RandDT.queryList_depth_add_mul_le (Nat.log 2 M) S_A p.K I.length ρ
                (fun ρ' => (cont ρ').val) (fun ρ' => by
                  simpa only [List.length_append] using (cont ρ').property.1),
              fun _ z hzI F => by
                obtain ⟨ρ', hρ'K, _, hev⟩ :=
                  RandDT.queryList_eventProb p.K hall.1 ρ (fun ρ' => (cont ρ').val) z
                rw [hev F]; exact (cont ρ').property.2 z hzI hρ'K F⟩
          · exact ⟨FinDist.pure (.leaf defOut), hPureDep, fun hbob z _ F => by
              have hAfail : ¬ (M ^ (5 * n - 4 * (I ++ p.K).length) ≤ p.elems.length * 2 ^ S_A) :=
                fun h => hgood ⟨hbob, h⟩
              have hPpos : 0 < p.elems.length := List.length_pos_of_ne_nil hall.2.2.2.1
              have h1le : 1 ≤ psiA n M S_A (I ++ p.K) p.elems := by
                dsimp only [psiA]
                rw [Real.le_sqrt zero_le_one (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
                  one_pow, one_le_div (Nat.cast_pos.mpr (Nat.mul_pos hPpos (Nat.pow_pos (by decide))))]
                exact Nat.cast_le.mpr (by omega)
              have hdiff1 : |RandDT.eventProb (FinDist.pure (.leaf defOut) : RandDT n α) F z -
                  rectTrueProb (if bp.1 then r else l) p.elems
                    (B.filter fun y => p.K.all fun v => y v (p.β v) == z v) z F| ≤ 1 := by
                have hb1 : 0 ≤ RandDT.eventProb (FinDist.pure (.leaf defOut) : RandDT n α) F z ∧
                    RandDT.eventProb (FinDist.pure (.leaf defOut) : RandDT n α) F z ≤ 1 :=
                  (FinDist.pure (.leaf defOut) : RandDT n α).prob_bounds (fun t => F (t.eval z))
                have hb2 := rectTrueProb_bounds (if bp.1 then r else l) p.elems
                  (B.filter fun y => p.K.all fun v => y v (p.β v) == z v) z F
                rw [abs_le]; constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]
              have h3k : (1 : ℝ) ≤ 2 * (3 : ℝ) ^ (max l.ccCost r.ccCost) := by
                have : (1 : ℝ) ≤ (3 : ℝ) ^ (max l.ccCost r.ccCost) := one_le_pow₀ (by norm_num); linarith
              have hpb := psiB_nonneg n M S_B (I ++ p.K) α' (fun v => if v ∈ I then ρ v else z v)
                (B.filter fun y => p.K.all fun v => y v (p.β v) == z v)
              have hnn1 : 0 ≤ 2 * (2 : ℝ) ^ (max l.ccCost r.ccCost) *
                  psiB n M S_B (I ++ p.K) α' (fun v => if v ∈ I then ρ v else z v)
                    (B.filter fun y => p.K.all fun v => y v (p.β v) == z v) := by positivity
              have hnn2 : 0 ≤ ((max l.ccCost r.ccCost : Nat) : ℝ) *
                  (5 / (E : ℝ) + 4 / (C_U : ℝ)) := by positivity
              nlinarith⟩
      let ws : List (ℝ × RandDT n α) :=
        ps.attach.map fun x => ((x.1.2.elems.length : ℝ) / (A.length : ℝ), (buildPiece x.1 x.2).val)
      have hws_nn : ∀ e ∈ ws, 0 ≤ e.1 := fun e he => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp he; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hws_sum : (ws.map Prod.fst).sum = 1 := by
        dsimp only [ws]; rw [List.map_map]
        change (ps.attach.map fun x => (x.1.2.elems.length : ℝ) / (A.length : ℝ)).sum = 1
        rw [List.attach_map_val (l := ps) (f := fun bp => (bp.2.elems.length : ℝ) / (A.length : ℝ)),
          list_sum_div_const_real, hps_len_sum,
          div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hApos))]
      let T : RandDT n α := FinDist.mix ws hws_nn hws_sum
      refine ⟨T, ?_, fun z hzI F => ?_⟩
      · have hall_dep : ∀ e ∈ T.entries, (dtDepth e.2 + I.length) * Nat.log 2 M ≤ S_A := fun e he => by
          dsimp only [T, FinDist.mix, ws] at he
          obtain ⟨w, hw, hmap⟩ := List.mem_flatMap.mp he
          obtain ⟨e', he', rfl⟩ := List.mem_map.mp hmap
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw
          exact Nat.le_trans (Nat.mul_le_mul_right _
            (Nat.add_le_add_right ((buildPiece x.1 x.2).val.dtDepth_le_depth e' he') _))
            (buildPiece x.1 x.2).property.1
        have hfold : ∀ L : List (ℝ × QueryDT n α),
            (∀ e ∈ L, (dtDepth e.2 + I.length) * Nat.log 2 M ≤ S_A) →
            (L.foldr (fun e acc => max (dtDepth e.2) acc) 0 + I.length) * Nat.log 2 M ≤ S_A := fun L => by
          induction L with
          | nil => intro _; simpa using hId_le
          | cons a rest ih =>
              intro hL; simp only [List.foldr_cons]
              have h1 := hL a List.mem_cons_self
              have h2 := ih fun e he => hL e (List.mem_cons_of_mem a he)
              by_cases hcmp : dtDepth a.2 ≤ rest.foldr (fun e acc => max (dtDepth e.2) acc) 0
              · rwa [max_eq_right hcmp]
              · rwa [max_eq_left (by omega)]
        exact hfold T.entries hall_dep
      · let k := max l.ccCost r.ccCost
        have hcc_eq : (DetCommProtocol.alice f l r).ccCost = k + 1 := rfl
        rw [hcc_eq]
        have hBbig' : (yFiber I αx ρ).length ≤ B.length * 2 ^ (S_B + 1) :=
          Nat.le_trans hstate.b_large
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
        have hufA := gpw_dense_rect_uniform_fiber I J M (S_B + 1) E αx ρ A B hM1 (by omega)
          hstate.ind_nodup hJnd hJdisj hJcov hstate.a_nodup hstate.a_ne hstate.a_fixed
          hstate.a_dense hstate.b_nodup hstate.b_sub hBbig' (mbound_c1 hCU1 hMbound) z hzI
        have hEpos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr (by omega)
        have hCUpos : (0 : ℝ) < (C_U : ℝ) := Nat.cast_pos.mpr hCU1
        have hfib_pos := fib_pos_of_uf hApos hBpos hE4 hufA
        have hfib_ne : (rectFiberCount A B z : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt hfib_pos)
        let pTrue : {bp // bp ∈ ps} → ℝ := fun x =>
          (rectFiberCount x.1.2.elems B z : ℝ) / (rectFiberCount A B z : ℝ)
        let qSim : {bp // bp ∈ ps} → ℝ := fun x => (x.1.2.elems.length : ℝ) / (A.length : ℝ)
        let Bslice : {bp // bp ∈ ps} → List (YDom n (M ^ 5)) := fun x =>
          B.filter fun y => x.1.2.K.all fun v => y v (x.1.2.β v) == z v
        let Ptrue : {bp // bp ∈ ps} → ℝ := fun x =>
          rectTrueProb (if x.1.1 then r else l) x.1.2.elems (Bslice x) z F
        let Qsim : {bp // bp ∈ ps} → ℝ := fun x => (buildPiece x.1 x.2).val.eventProb F z
        have hp_sum : (ps.attach.map pTrue).sum = 1 := by
          dsimp only [pTrue]
          rw [List.attach_map_val (l := ps)
              (f := fun bp => (rectFiberCount bp.2.elems B z : ℝ) / (rectFiberCount A B z : ℝ)),
            list_sum_div_const_real,
            ← rectFiberCount_flatMap_A ps (fun bp => bp.2.elems) B z,
            rectFiberCount_perm_A hps_perm B z, div_self hfib_ne]
        have hq_sum : (ps.attach.map qSim).sum = 1 := by
          dsimp only [ws] at hws_sum; rw [List.map_map] at hws_sum; exact hws_sum
        have hT_eq : T.eventProb F z = (ps.attach.map fun x => qSim x * Qsim x).sum := by
          dsimp only [RandDT.eventProb, FinDist.prob, T, ws, qSim, Qsim]
          rw [FinDist.expect_mix, List.map_map]; rfl
        have hR_eq : rectTrueProb (.alice f l r) A B z F =
            (ps.attach.map fun x => pTrue x * Ptrue x).sum := by
          have hterm : ∀ x : {bp // bp ∈ ps}, pTrue x * Ptrue x =
              (rectEventCount (.alice f l r) x.1.2.elems B z F : ℝ) / (rectFiberCount A B z : ℝ) := fun x => by
            dsimp only [pTrue, Ptrue, rectTrueProb, Bslice]
            have hall := hps_all x.1 x.2
            have halice_ev : rectEventCount (if x.1.1 then r else l) x.1.2.elems B z F =
                rectEventCount (.alice f l r) x.1.2.elems B z F :=
              natSum_congr_gen fun a ha => congrArg List.length (List.filter_congr fun y _ => by
                dsimp only [DetCommProtocol.eval]; rw [hall.2.2.2.2.2.1 a ha]; cases x.1.1 <;> rfl)
            rw [rectFiberCount_piece_filter_B x.1.2 B z hall.2.2.2.2.2.2.1,
              rectEventCount_piece_filter_B (if x.1.1 then r else l) x.1.2 B z F hall.2.2.2.2.2.2.1,
              halice_ev]
            by_cases hf0 : rectFiberCount x.1.2.elems B z = 0
            · have he0 := Nat.eq_zero_of_le_zero
                (hf0 ▸ rectEventCount_le_fiber (.alice f l r) x.1.2.elems B z F)
              simp [hf0, he0]
            · field_simp [Nat.cast_ne_zero.mpr hf0, hfib_ne]
          rw [List.map_congr_left fun x _ => hterm x,
            List.attach_map_val (l := ps) (f := fun bp =>
              (rectEventCount (.alice f l r) bp.2.elems B z F : ℝ) / (rectFiberCount A B z : ℝ)),
            list_sum_div_const_real,
            ← rectEventCount_flatMap_A (.alice f l r) ps (fun bp => bp.2.elems) B z F,
            rectEventCount_perm_A (.alice f l r) hps_perm B z F]; rfl
        have hmix := mixture_event_diff_le ps.attach pTrue qSim Ptrue Qsim
          (fun x _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (fun x _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          hp_sum hq_sum (fun x _ => rectTrueProb_bounds _ _ _ _ _)
        let isGood : {bp // bp ∈ ps} → Bool := fun x => pieceBobUniformB E B x.1.2
        have hgood_ratio : ∀ x ∈ ps.attach, isGood x = true →
            |pTrue x - qSim x| ≤ (5 / (E : ℝ)) * qSim x := fun x _ hxg => by
          have hall := hps_all x.1 x.2
          exact alice_good_ratio_le hM1 hCU1 hE4 hMbound hstate hJnd hJdisj hJcov hall.1 hall.2.1
            hall.2.2.1 hall.2.2.2.1 hall.2.2.2.2.1 hall.2.2.2.2.2.2.1 hall.2.2.2.2.2.2.2 hxg z hzI hufA
        have hbad_q : ((ps.attach.filter fun x => !isGood x).map qSim).sum ≤ 2 / (C_U : ℝ) := by
          have hbad_nat := gpw_carved_pieces_bad_bob_bound I J M (S_B + 1) C_U E αx ρ A B
            (ps.map Prod.snd) hstate.ind_nodup hJdisj hM1 hCU1 (by omega) hstate.a_dense
            hstate.a_ne hstate.b_nodup hstate.b_sub hBbig'
            (fun p hp => by
              obtain ⟨bp, hbp, rfl⟩ := List.mem_map.mp hp
              have h := hps_all bp hbp; exact ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1⟩)
            (by rw [List.flatMap_map]; exact (hps_perm.nodup_iff).mpr hstate.a_nodup) hMbound
          have h1 : ((ps.attach.filter fun x => !isGood x).map fun x => x.1.2) =
              (ps.map Prod.snd).filter fun p => !pieceBobUniformB E B p := by
            have h2 : (ps.attach.filter fun x => !pieceBobUniformB E B x.1.2).map (fun x => x.1.2) =
                ((ps.attach.map fun x => x.1.2).filter fun p => !pieceBobUniformB E B p) := by
              rw [List.filter_map]; rfl
            rw [h2]; congr 1; exact List.attach_map_val
          have hsum_eq : ((ps.attach.filter fun x => !isGood x).map qSim).sum =
              (((((ps.map Prod.snd).filter fun p => !pieceBobUniformB E B p).map
                fun p => p.elems.length).sum : Nat) : ℝ) / (A.length : ℝ) := by
            dsimp only [qSim]
            rw [list_sum_div_const_real]
            congr 1; congr 1; rw [← h1, List.map_map]; rfl
          rw [hsum_eq, div_le_div_iff₀ (Nat.cast_pos.mpr hApos) hCUpos]
          have hcast : (((((ps.map Prod.snd).filter fun p => !pieceBobUniformB E B p).map
              fun p => p.elems.length).sum : Nat) : ℝ) * (C_U : ℝ) ≤ 2 * (A.length : ℝ) := by
            simpa only [Nat.cast_mul, Nat.cast_ofNat] using Nat.cast_le (α := ℝ).mpr (Nat.le_of_lt hbad_nat)
          linarith
        have hqg_le1 : ((ps.attach.filter isGood).map qSim).sum ≤ 1 := by
          have hs := list_sum_filter_split_real ps.attach isGood qSim
          have hnn := list_sum_nonneg_real (ps.attach.filter fun x => !isGood x) qSim
            (fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          linarith
        have htv_bound : (1 / 2 : ℝ) * (ps.attach.map fun x => |pTrue x - qSim x|).sum ≤
            5 / (E : ℝ) + 2 / (C_U : ℝ) := by
          have hsplit_abs := list_sum_filter_split_real ps.attach isGood (fun x => |pTrue x - qSim x|)
          have hgood_sum : ((ps.attach.filter isGood).map fun x => |pTrue x - qSim x|).sum ≤ 5 / (E : ℝ) := by
            have h1 := list_sum_le_real (ps.attach.filter isGood) _ _ fun x hx =>
              hgood_ratio x (List.mem_filter.mp hx).1 (List.mem_filter.mp hx).2
            rw [list_sum_const_mul_real] at h1
            nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 5) (le_of_lt hEpos)]
          have hbad_p : ((ps.attach.filter fun x => !isGood x).map pTrue).sum ≤
              5 / (E : ℝ) + 2 / (C_U : ℝ) := by
            have hsp := list_sum_filter_split_real ps.attach isGood pTrue
            have hsq := list_sum_filter_split_real ps.attach isGood qSim
            have hdiff := list_sum_le_real (ps.attach.filter isGood) (fun x => qSim x - pTrue x)
              (fun x => |pTrue x - qSim x|) fun x _ => by rw [abs_sub_comm]; exact le_abs_self _
            have hsub : ((ps.attach.filter isGood).map fun x => qSim x - pTrue x).sum =
                ((ps.attach.filter isGood).map qSim).sum - ((ps.attach.filter isGood).map pTrue).sum := by
              clear * -; induction (ps.attach.filter isGood) with
              | nil => simp
              | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
            linarith
          have hbad_abs : ((ps.attach.filter fun x => !isGood x).map fun x => |pTrue x - qSim x|).sum ≤
              5 / (E : ℝ) + 4 / (C_U : ℝ) := by
            have htri := list_sum_le_real (ps.attach.filter fun x => !isGood x)
              (fun x => |pTrue x - qSim x|) (fun x => pTrue x + qSim x) fun x _ => by
                have hp0 : 0 ≤ pTrue x := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
                have hq0 : 0 ≤ qSim x := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
                rw [abs_le]; constructor <;> linarith
            rw [list_sum_add_real] at htri
            have hcu2 : 2 / (C_U : ℝ) + 2 / (C_U : ℝ) = 4 / (C_U : ℝ) := by ring
            linarith
          have hhalf : (1 / 2 : ℝ) * (5 / (E : ℝ) + (5 / (E : ℝ) + 4 / (C_U : ℝ))) =
              5 / (E : ℝ) + 2 / (C_U : ℝ) := by ring
          linarith
        have hbad_part : ((ps.attach.filter fun x => !isGood x).map
            fun x => qSim x * |Ptrue x - Qsim x|).sum ≤ 2 / (C_U : ℝ) := by
          have h1 := list_sum_le_real (ps.attach.filter fun x => !isGood x)
            (fun x => qSim x * |Ptrue x - Qsim x|) qSim fun x _ => by
              have hq0 : 0 ≤ qSim x := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              have hb1 := rectTrueProb_bounds (if x.1.1 then r else l) x.1.2.elems (Bslice x) z F
              have hb2 : 0 ≤ Qsim x ∧ Qsim x ≤ 1 := (buildPiece x.1 x.2).val.prob_bounds (fun t => F (t.eval z))
              have hd1 : |Ptrue x - Qsim x| ≤ 1 := by
                rw [abs_le]; constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]
              nlinarith
          linarith
        have hpsiA_sum := alice_psiA_sum_le (S_A := S_A) hM1 hApos hAsum hstate.ind_nodup
          hsp0.2.2.2 hsp1.2.2.2 fun bp hbp => by
            have h := hps_all bp hbp; exact ⟨h.1, fun v hv => hJdisj v (h.2.1 v hv), h.2.2.2.1⟩
        have hgood_part : ((ps.attach.filter isGood).map fun x => qSim x * |Ptrue x - Qsim x|).sum ≤
            2 * (3 : ℝ) ^ (k + 1) * psiA n M S_A I A +
            2 * (2 : ℝ) ^ (k + 1) * psiB n M S_B I αx ρ B +
            (k : ℝ) * (5 / (E : ℝ) + 4 / (C_U : ℝ)) := by
          have hpt_g := list_sum_le_real (ps.attach.filter isGood)
            (fun x => qSim x * |Ptrue x - Qsim x|)
            (fun x => (2 * (3 : ℝ) ^ k) * (qSim x * psiA n M S_A (I ++ x.1.2.K) x.1.2.elems) +
              (2 * (2 : ℝ) ^ (k + 1) * psiB n M S_B I αx ρ B +
                (k : ℝ) * (5 / (E : ℝ) + 4 / (C_U : ℝ))) * qSim x) fun x hx => by
            have hxg := (List.mem_filter.mp hx).2
            have hall := hps_all x.1 x.2
            have hIK_nd : (I ++ x.1.2.K).Nodup := List.nodup_append.mpr
              ⟨hstate.ind_nodup, hall.1, fun a ha b hb hab => by subst hab; exact hJdisj a (hall.2.1 a hb) ha⟩
            have hih := (buildPiece x.1 x.2).property.2 hxg z hzI F
            dsimp only at hih; rw [abs_sub_comm] at hih
            have hpb_le := alice_psiB_good_le (M := M) (S_B := S_B) (αx := αx) (ρ := ρ)
              hE4 hstate.ind_nodup hall.1 hIK_nd hBpos hxg z
            have hq0 : 0 ≤ qSim x := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            have h2knn : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ k := by positivity
            have hmulB := mul_le_mul_of_nonneg_left hpb_le h2knn
            have h2k_eq : 2 * (2 : ℝ) ^ k * (2 * psiB n M S_B I αx ρ B) =
                2 * (2 : ℝ) ^ (k + 1) * psiB n M S_B I αx ρ B := by rw [pow_succ]; ring
            have hstep : |Ptrue x - Qsim x| ≤
                2 * (3 : ℝ) ^ k * psiA n M S_A (I ++ x.1.2.K) x.1.2.elems +
                (2 * (2 : ℝ) ^ (k + 1) * psiB n M S_B I αx ρ B +
                  (k : ℝ) * (5 / (E : ℝ) + 4 / (C_U : ℝ))) := by
              dsimp only [Ptrue, Qsim, Bslice, k] at hih hmulB h2k_eq ⊢; linarith
            calc qSim x * |Ptrue x - Qsim x|
                ≤ qSim x * (2 * (3 : ℝ) ^ k * psiA n M S_A (I ++ x.1.2.K) x.1.2.elems +
                    (2 * (2 : ℝ) ^ (k + 1) * psiB n M S_B I αx ρ B +
                      (k : ℝ) * (5 / (E : ℝ) + 4 / (C_U : ℝ)))) :=
                  mul_le_mul_of_nonneg_left hstep hq0
              _ = _ := by ring
          rw [list_sum_add_real, list_sum_const_mul_real, list_sum_const_mul_real] at hpt_g
          have hAfilt_le : ((ps.attach.filter isGood).map fun x =>
              qSim x * psiA n M S_A (I ++ x.1.2.K) x.1.2.elems).sum ≤ 3 * psiA n M S_A I A := by
            have hs := list_sum_filter_split_real ps.attach isGood
              (fun x => qSim x * psiA n M S_A (I ++ x.1.2.K) x.1.2.elems)
            have hnn := list_sum_nonneg_real (ps.attach.filter fun x => !isGood x)
              (fun x => qSim x * psiA n M S_A (I ++ x.1.2.K) x.1.2.elems) fun x _ =>
                mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                  (psiA_nonneg n M S_A (I ++ x.1.2.K) x.1.2.elems)
            linarith [hpsiA_sum]
          have h3k1 : 2 * (3 : ℝ) ^ k * (3 * psiA n M S_A I A) = 2 * (3 : ℝ) ^ (k + 1) * psiA n M S_A I A := by
            rw [pow_succ]; ring
          have hpb_nn := psiB_nonneg n M S_B I αx ρ B
          have hconst_nn : 0 ≤ 2 * (2 : ℝ) ^ (k + 1) * psiB n M S_B I αx ρ B +
              (k : ℝ) * (5 / (E : ℝ) + 4 / (C_U : ℝ)) := by positivity
          have h3k_nn : (0 : ℝ) ≤ 2 * (3 : ℝ) ^ k := by positivity
          nlinarith
        have hsplit_sub := list_sum_filter_split_real ps.attach isGood
          (fun x => qSim x * |Ptrue x - Qsim x|)
        have hcu_sum : 5 / (E : ℝ) + 2 / (C_U : ℝ) + 2 / (C_U : ℝ) = 5 / (E : ℝ) + 4 / (C_U : ℝ) := by ring
        rw [abs_sub_comm (T.eventProb F z), hT_eq, hR_eq,
          show ((k + 1 : Nat) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
        linarith [hmix, htv_bound, hbad_part, hgood_part, hsplit_sub, hcu_sum]

/-! ### Polynomial Gadget Threshold & Main GPW 2020 Lifting Theorems -/

private theorem pow5_le_two_pow : ∀ x : Nat, 23 ≤ x → x ^ 5 ≤ 2 ^ x := by
  intro x hx
  induction x with
  | zero => omega
  | succ y ih =>
      by_cases hy : 23 ≤ y
      · have ihy := ih hy
        have hstep : (y + 1) ^ 5 ≤ 2 * y ^ 5 := by
          have hy4 : y ^ 4 * 23 ≤ y ^ 5 := by
            rw [Nat.pow_succ]; exact Nat.mul_le_mul_left _ hy
          have hy3 : y ^ 3 * 23 ≤ y ^ 4 := by
            rw [Nat.pow_succ]; exact Nat.mul_le_mul_left _ hy
          have hy2 : y ^ 2 * 23 ≤ y ^ 3 := by
            rw [Nat.pow_succ]; exact Nat.mul_le_mul_left _ hy
          have hy1 : y * 23 ≤ y ^ 2 := by
            rw [sq]; exact Nat.mul_le_mul_left _ hy
          have hexp : (y + 1) ^ 5 = y ^ 5 + 5 * y ^ 4 + 10 * y ^ 3 + 10 * y ^ 2 + 5 * y + 1 := by
            ring
          nlinarith
        have h2y : 2 ^ (y + 1) = 2 * 2 ^ y := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [h2y]
        exact Nat.le_trans hstep (Nat.mul_le_mul_left 2 ihy)
      · have hy23 : y + 1 = 23 := by omega
        rw [hy23]; decide

private theorem clog2_le_self (k : Nat) : Nat.clog 2 k ≤ k := by
  have hle : k ≤ 2 ^ k := by
    induction k with
    | zero => simp
    | succ m ih =>
        rw [Nat.pow_succ]
        have hpos : 1 ≤ 2 ^ m := Nat.pow_pos (by decide)
        omega
  exact (Nat.clog_le_iff_le_pow (by decide)).mpr hle

/-- **Polynomial Gadget Moment Threshold (`gpw_rand_mbound_of_poly`):**
For `1 ≤ n`, `1 ≤ D`, `2 ^ 24 * n ^ 2 * D ^ 2 ≤ M`, and `c ≤ n * Nat.log 2 M`, the parameters
`S_B = 2 * c + 2 * Nat.clog 2 (6 * D)`, `r = 2 * ((S_B + 1) / 2 + 2)`,
`E = 30 * D * max c 1`, and `C_U = 24 * D * max c 1` satisfy the exact moment-engine condition
`2 * r * (2 * C_U) * (r * n) * (32 * E ^ 2) ≤ M ^ 4`. -/
theorem gpw_rand_mbound_of_poly {n M c D : Nat} (hn : 1 ≤ n) (hD : 1 ≤ D)
    (hM : 2 ^ 24 * n ^ 2 * D ^ 2 ≤ M) (hc : c ≤ n * Nat.log 2 M) :
    let S_B := 2 * c + 2 * Nat.clog 2 (6 * D)
    let r := 2 * ((S_B + 1) / 2 + 2)
    let c1 := max c 1
    let E := 30 * D * c1
    let C_U := 24 * D * c1
    2 * r * (2 * C_U) * (r * n) * (32 * E ^ 2) ≤ M ^ 4 := by
  intro S_B r c1 E C_U
  have hM24 : 2 ^ 24 ≤ M := by
    have h1 : 1 ≤ n ^ 2 * D ^ 2 := Nat.mul_pos (Nat.pow_pos hn) (Nat.pow_pos hD)
    calc 2 ^ 24 = 2 ^ 24 * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ 24 * (n ^ 2 * D ^ 2) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ 24 * n ^ 2 * D ^ 2 := by ring
      _ ≤ M := hM
  have hlog24 : 24 ≤ Nat.log 2 M := by
    by_contra hlt
    have hle : Nat.log 2 M + 1 ≤ 24 := by omega
    have hpow := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).trans_le
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle)
    omega
  have hlog5 : (Nat.log 2 M) ^ 5 ≤ M :=
    Nat.le_trans (pow5_le_two_pow (Nat.log 2 M) (by omega))
      (Nat.pow_log_le_self 2 (by omega))
  have hc1_le : c1 ≤ n * Nat.log 2 M := by
    dsimp only [c1]
    have h1 : 1 ≤ n * Nat.log 2 M := by nlinarith
    exact max_le hc h1
  have hr_le : r ≤ 3 * n * D * Nat.log 2 M := by
    have hcl : Nat.clog 2 (6 * D) ≤ 6 * D := clog2_le_self (6 * D)
    have hr1 : r ≤ 2 * c + 2 * Nat.clog 2 (6 * D) + 5 := by dsimp only [r, S_B]; omega
    have h2c : 2 * c ≤ 2 * n * D * Nat.log 2 M := by
      calc 2 * c ≤ 2 * (n * Nat.log 2 M) := Nat.mul_le_mul_left 2 hc
        _ = 2 * n * 1 * Nat.log 2 M := by ring
        _ ≤ 2 * n * D * Nat.log 2 M := by
            have := Nat.mul_le_mul_left (2 * n) hD
            exact Nat.mul_le_mul_right _ this
    have htail : 2 * Nat.clog 2 (6 * D) + 5 ≤ n * D * Nat.log 2 M := by
      have h1 : 2 * Nat.clog 2 (6 * D) + 5 ≤ 17 * D := by omega
      have h2 : 17 * D ≤ 24 * D := by omega
      have h3 : 24 * D ≤ n * D * Nat.log 2 M := by
        calc 24 * D = 1 * D * 24 := by ring
          _ ≤ n * D * Nat.log 2 M :=
              Nat.mul_le_mul (Nat.mul_le_mul_right D hn) hlog24
      omega
    calc r ≤ 2 * c + (2 * Nat.clog 2 (6 * D) + 5) := by omega
      _ ≤ 2 * n * D * Nat.log 2 M + n * D * Nat.log 2 M := Nat.add_le_add h2c htail
      _ = 3 * n * D * Nat.log 2 M := by ring
  have hM3 : (2 ^ 24 * n ^ 2 * D ^ 2) ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left hM 3
  have hlhs_le : 2 * r * (2 * C_U) * (r * n) * (32 * E ^ 2) ≤
      24883200 * n ^ 6 * D ^ 5 * (Nat.log 2 M) ^ 5 := by
    have hE_le : E ≤ 30 * D * (n * Nat.log 2 M) := Nat.mul_le_mul_left _ hc1_le
    have hCU_le : C_U ≤ 24 * D * (n * Nat.log 2 M) := Nat.mul_le_mul_left _ hc1_le
    have hE2_le : E ^ 2 ≤ (30 * D * (n * Nat.log 2 M)) ^ 2 := Nat.pow_le_pow_left hE_le 2
    have hr2_le : r ^ 2 ≤ (3 * n * D * Nat.log 2 M) ^ 2 := Nat.pow_le_pow_left hr_le 2
    have hrew : 2 * r * (2 * C_U) * (r * n) * (32 * E ^ 2) =
        128 * n * r ^ 2 * C_U * E ^ 2 := by ring
    rw [hrew]
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (128 * n) hr2_le) hCU_le) hE2_le
    have h2 : 128 * n * (3 * n * D * Nat.log 2 M) ^ 2 * (24 * D * (n * Nat.log 2 M)) *
        (30 * D * (n * Nat.log 2 M)) ^ 2 =
        24883200 * n ^ 6 * D ^ 5 * (Nat.log 2 M) ^ 5 := by ring
    rwa [h2] at h1
  have hconst : 24883200 ≤ (2 ^ 24) ^ 3 := by decide
  have hD5 : D ^ 5 ≤ D ^ 6 := Nat.pow_le_pow_right hD (by decide)
  have hmid : 24883200 * n ^ 6 * D ^ 5 * (Nat.log 2 M) ^ 5 ≤
      (2 ^ 24 * n ^ 2 * D ^ 2) ^ 3 * M := by
    have h3 : (2 ^ 24 * n ^ 2 * D ^ 2) ^ 3 = (2 ^ 24) ^ 3 * n ^ 6 * D ^ 6 := by ring
    rw [h3]
    calc 24883200 * n ^ 6 * D ^ 5 * (Nat.log 2 M) ^ 5
        ≤ (2 ^ 24) ^ 3 * n ^ 6 * D ^ 5 * (Nat.log 2 M) ^ 5 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hconst))
      _ ≤ (2 ^ 24) ^ 3 * n ^ 6 * D ^ 6 * (Nat.log 2 M) ^ 5 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD5)
      _ ≤ (2 ^ 24) ^ 3 * n ^ 6 * D ^ 6 * M := Nat.mul_le_mul_left _ hlog5
  have hM4 : (2 ^ 24 * n ^ 2 * D ^ 2) ^ 3 * M ≤ M ^ 4 := by
    have h4 : M ^ 4 = M ^ 3 * M := by ring
    rw [h4]
    exact Nat.mul_le_mul_right M hM3
  exact Nat.le_trans hlhs_le (Nat.le_trans hmid hM4)

private theorem allXDom_mDense_rand {n M : Nat} (hm : 0 < M ^ 5) :
    MDense (allXDom n (M ^ 5)) ((List.finRange n).filter fun v => decide (v ∉ ([] : List (Fin n)))) M := by
  intro K hKne hKnd _ β
  have hKle : K.length ≤ n := by
    have h := list_nodup_len_le_of_sub K (List.finRange n) hKnd (fun v _ => List.mem_finRange v)
    rwa [List.length_finRange] at h
  have hcard : ((allXDom n (M ^ 5)).filter (xAgree K β)).length ≤ (M ^ 5) ^ (n - K.length) := by
    refine card_xFixed_le _ K β ((allXDom_nodup n (M ^ 5)).filter _) hKnd fun x hx v hv => ?_
    exact eq_of_beq (List.all_eq_true.mp (List.mem_filter.mp hx).2 v hv)
  have hM1 : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    rw [hM0] at hm; simp at hm
  have hMle : M ^ (4 * K.length) ≤ (M ^ 5) ^ K.length := by
    rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right hM1 (by omega)
  have hprod : ((allXDom n (M ^ 5)).filter (xAgree K β)).length * M ^ (4 * K.length) ≤
      (M ^ 5) ^ (n - K.length) * (M ^ 5) ^ K.length := Nat.mul_le_mul hcard hMle
  have hexp : (M ^ 5) ^ (n - K.length) * (M ^ 5) ^ K.length = (M ^ 5) ^ n := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hexp] at hprod
  rwa [allXDom_length n (M ^ 5)]

private theorem rectTrueProb_all_eq_unifFiber {n m : Nat} {α : Type} (hm : 0 < m)
    (P : DetCommProtocol (XDom n m) (YDom n m) α) (z : Assignment n) (F : α → Bool) :
    rectTrueProb P (allXDom n m) (allYDom n m) z F =
      unifFiberExpect (fun x y => if F (P.eval x y) then (1 : ℝ) else 0) z := by
  classical
  have hsum_natSum : ∀ {β : Type} [Fintype β] (L : List β), L.Nodup → (∀ b, b ∈ L) →
      ∀ g : β → Nat, natSum L g = ∑ b : β, g b := by
    intro β _ L hnd hall g
    have hperm : L.Perm (Finset.univ : Finset β).toList := by
      refine (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).mpr fun b => ?_
      simp [hall b]
    have hns : natSum L g = (L.map g).sum := by
      clear hnd hall hperm
      induction L with
      | nil => rfl
      | cons a as ih => simp only [natSum, List.foldr_cons, List.map_cons, List.sum_cons]; rw [← ih]; rfl
    rw [hns, hperm.map g |>.sum_eq]
    change ((Finset.univ : Finset β).toList.map g).sum = ∑ b : β, g b
    have h1 : ∑ b : β, g b = ((Finset.univ : Finset β).val.map g).sum := rfl
    rw [h1, ← Finset.coe_toList (Finset.univ : Finset β), Multiset.map_coe, Multiset.sum_coe]
  have hfib_eq : rectFiberCount (allXDom n m) (allYDom n m) z = m ^ n * 2 ^ (n * (m - 1)) := by
    dsimp only [rectFiberCount]
    rw [hsum_natSum (allXDom n m) (allXDom_nodup n m) mem_allXDom]
    have hinner : ∀ x : XDom n m,
        ((allYDom n m).filter fun y => decide (indAssign x y = z)).length =
          (Finset.univ.filter fun y : YDom n m => indAssign x y = z).card := by
      intro x
      have hnd := (allYDom_nodup n m).filter (fun y => decide (indAssign x y = z))
      have hperm : ((allYDom n m).filter fun y => decide (indAssign x y = z)).Perm
          (Finset.univ.filter fun y : YDom n m => indAssign x y = z).toList := by
        refine (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).mpr fun y => ?_
        simp [mem_allYDom]
      rw [hperm.length_eq, Finset.length_toList]
    simp_rw [hinner]
    have hprod : ∑ x : XDom n m, (Finset.univ.filter fun y : YDom n m => indAssign x y = z).card =
        (Finset.univ.filter fun p : XDom n m × YDom n m => indAssign p.1 p.2 = z).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.card_filter _ _
    rw [hprod, PNP.RandomizedQueryAndCommCore.card_indAssign_fiber hm z]
  have hev_eq : (rectEventCount P (allXDom n m) (allYDom n m) z F : ℝ) =
      ∑ p ∈ Finset.univ.filter (fun p : XDom n m × YDom n m => indAssign p.1 p.2 = z),
        if F (P.eval p.1 p.2) then (1 : ℝ) else 0 := by
    dsimp only [rectEventCount]
    rw [hsum_natSum (allXDom n m) (allXDom_nodup n m) mem_allXDom]
    rw [Nat.cast_sum]
    have hinner : ∀ x : XDom n m,
        (((allYDom n m).filter fun y => decide (indAssign x y = z) && F (P.eval x y)).length : ℝ) =
          ∑ y ∈ Finset.univ.filter (fun y : YDom n m => indAssign x y = z),
            if F (P.eval x y) then (1 : ℝ) else 0 := by
      intro x
      have hnd := (allYDom_nodup n m).filter (fun y => decide (indAssign x y = z) && F (P.eval x y))
      have hperm : ((allYDom n m).filter fun y => decide (indAssign x y = z) && F (P.eval x y)).Perm
          (Finset.univ.filter fun y : YDom n m => indAssign x y = z ∧ F (P.eval x y) = true).toList := by
        refine (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).mpr fun y => ?_
        simp [mem_allYDom]
      rw [hperm.length_eq, Finset.length_toList, Finset.card_filter, Nat.cast_sum,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h1 : indAssign x y = z <;> cases h2 : F (P.eval x y) <;> simp [h1, h2]
    simp_rw [hinner]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_filter _ _
  dsimp only [rectTrueProb, unifFiberExpect]
  rw [hfib_eq, hev_eq]

/-- **GPW 2020 Deterministic-Protocol-to-Randomized-Decision-Tree Simulation Theorem
(`gpw_det_protocol_to_randDT_sim`):**
For any `1 ≤ n`, `1 ≤ D`, polynomial gadget parameter `2 ^ 24 * n ^ 2 * D ^ 2 ≤ M` (`m = M^5`),
and ANY deterministic communication protocol `P` of cost `c = P.ccCost`, there exists a
randomized decision tree `T : RandDT n α` of worst-case depth `d` satisfying:
1. `d * Nat.log 2 M ≤ 4 * P.ccCost + 2 * Nat.clog 2 (6 * D)` (and `d = 0` when `P.ccCost = 0`);
2. For EVERY outer Boolean assignment `z : Assignment n` and EVERY event `F : α → Bool`,
   `|T.eventProb F z - unifFiberExpect (fun x y => if F (P.eval x y) then 1 else 0) z| ≤ 1 / D`. -/
theorem gpw_det_protocol_to_randDT_sim {n M D : Nat} {α : Type}
    (hn : 1 ≤ n) (hD : 1 ≤ D) (hM : 2 ^ 24 * n ^ 2 * D ^ 2 ≤ M)
    (P : DetCommProtocol (XDom n (M ^ 5)) (YDom n (M ^ 5)) α) :
    ∃ T : RandDT n α,
      (P.ccCost = 0 → T.depth = 0) ∧
      T.depth * Nat.log 2 M ≤ 4 * P.ccCost + 2 * Nat.clog 2 (6 * D) ∧
      ∀ (z : Assignment n) (F : α → Bool),
        |T.eventProb F z -
          unifFiberExpect (fun x y => if F (P.eval x y) then (1 : ℝ) else 0) z| ≤
          1 / (D : ℝ) := by
  classical
  have hM1 : 1 ≤ M := by
    have : 1 ≤ 2 ^ 24 * n ^ 2 * D ^ 2 :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hn)) (Nat.pow_pos hD)
    omega
  have hm : 0 < M ^ 5 := Nat.pow_pos hM1
  by_cases hc0 : P.ccCost = 0
  · cases P with
    | leaf out =>
        refine ⟨FinDist.pure (.leaf out), fun _ => rfl, by simp [RandDT.depth, FinDist.pure, dtDepth],
          fun z F => ?_⟩
        have heq : RandDT.eventProb (FinDist.pure (.leaf out) : RandDT n α) F z =
            unifFiberExpect (m := M ^ 5)
              (fun x y => if F ((DetCommProtocol.leaf out : DetCommProtocol (XDom n (M ^ 5))
                (YDom n (M ^ 5)) α).eval x y) then 1 else 0) z := by
          rw [← rectTrueProb_all_eq_unifFiber hm (.leaf out) z F]
          dsimp only [RandDT.eventProb, FinDist.prob, rectTrueProb, rectEventCount, rectFiberCount,
            DetCommProtocol.eval]
          rw [FinDist.expect_pure]
          simp only [PNP.QueryTFNP.QueryDT.eval]
          have hfib_pos : 0 < natSum (allXDom n (M ^ 5)) (fun x =>
              ((allYDom n (M ^ 5)).filter fun y => decide (indAssign x y = z)).length) := by
            have hA := List.length_pos_of_ne_nil (List.ne_nil_of_length_pos
              (by rw [allXDom_length]; exact Nat.pow_pos hm : 0 < (allXDom n (M ^ 5)).length))
            obtain ⟨x0, hx0⟩ := List.exists_mem_of_length_pos hA
            have hy0 : patchY x0 (fun _ _ => false) z ∈
                (allYDom n (M ^ 5)).filter fun y => decide (indAssign x0 y = z) :=
              List.mem_filter.mpr ⟨mem_allYDom _, decide_eq_true (indAssign_patchY x0 _ z)⟩
            have hpos_x0 : 0 < ((allYDom n (M ^ 5)).filter fun y => decide (indAssign x0 y = z)).length :=
              List.length_pos_of_mem hy0
            have hmem_le : ∀ (L : List (XDom n (M ^ 5))) (g : XDom n (M ^ 5) → Nat) (x : XDom n (M ^ 5)),
                x ∈ L → g x ≤ natSum L g := by
              intro L g x hx
              induction L with
              | nil => cases hx
              | cons a rest ih =>
                  simp only [natSum, List.foldr_cons]
                  rcases List.mem_cons.mp hx with rfl | hr
                  · omega
                  · have := ih hr; simp only [natSum] at this; omega
            exact Nat.lt_of_lt_of_le hpos_x0 (hmem_le (allXDom n (M ^ 5))
              (fun x => ((allYDom n (M ^ 5)).filter fun y => decide (indAssign x y = z)).length) x0 hx0)
          by_cases hFo : F out = true
          · simp only [hFo, ↓reduceIte, Bool.and_true]
            exact (div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hfib_pos))).symm
          · have hFoF : F out = false := Bool.eq_false_iff.mpr hFo
            simp only [hFoF, Bool.false_eq_true, ↓reduceIte, Bool.and_false, List.filter_false,
              List.length_nil, natSum_const, Nat.mul_zero, Nat.cast_zero, zero_div]
        rw [heq, sub_self, abs_zero]
        exact div_nonneg zero_le_one (Nat.cast_nonneg D)
    | alice _ _ _ => simp [DetCommProtocol.ccCost] at hc0
    | bob _ _ _ => simp [DetCommProtocol.ccCost] at hc0
  · by_cases hbud : P.ccCost ≤ n * Nat.log 2 M
    · let c := P.ccCost
      let S_A := 4 * c + 2 * Nat.clog 2 (6 * D)
      let S_B := 2 * c + 2 * Nat.clog 2 (6 * D)
      let c1 := max c 1
      let E := 30 * D * c1
      let C_U := 24 * D * c1
      have hMbound := gpw_rand_mbound_of_poly hn hD hM hbud
      have hCU1 : 1 ≤ C_U := by dsimp only [C_U, c1]; have : 1 ≤ max c 1 := Nat.le_max_right _ _; nlinarith
      have hE4 : 4 ≤ E := by dsimp only [E, c1]; have : 1 ≤ max c 1 := Nat.le_max_right _ _; nlinarith
      let α0 : XDom n (M ^ 5) := fun _ => ⟨0, hm⟩
      let ρ0 : Fin n → Bool := fun _ => false
      have hinit : RandSimState n M S_A S_B [] α0 ρ0 (allXDom n (M ^ 5)) (allYDom n (M ^ 5)) :=
        { ind_nodup := List.nodup_nil
          a_nodup := allXDom_nodup n (M ^ 5)
          a_ne := List.ne_nil_of_length_pos (by rw [allXDom_length]; exact Nat.pow_pos hm)
          a_fixed := fun _ _ _ hv => False.elim (List.not_mem_nil hv)
          a_dense := allXDom_mDense_rand hm
          a_large := by
            simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, allXDom_length, Nat.pow_mul]
            exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
          b_nodup := allYDom_nodup n (M ^ 5)
          b_sub := fun y hy => List.mem_filter.mpr ⟨hy, by simp⟩
          b_large := by
            simp only [yFiber, List.all_nil, List.filter_true]
            exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)) }
      let res := simRandBuild hM1 hCU1 hE4 hMbound (protocolFirstLeaf P) P [] α0 ρ0
        (allXDom n (M ^ 5)) (allYDom n (M ^ 5)) hinit
      refine ⟨res.val, fun h => False.elim (hc0 h),
        by simpa only [List.length_nil, Nat.add_zero] using res.property.1,
        fun z F => ?_⟩
      have hacc := res.property.2 z (fun _ hv => False.elim (List.not_mem_nil hv)) F
      rw [rectTrueProb_all_eq_unifFiber hm P z F] at hacc
      refine le_trans hacc ?_
      -- Evaluate `psiA` and `psiB` at the root `([], allXDom, allYDom)`.
      have hpsiA0 : psiA n M S_A [] (allXDom n (M ^ 5)) = 1 / ((2 : ℝ) ^ (2 * c + Nat.clog 2 (6 * D))) := by
        dsimp only [psiA]
        simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, allXDom_length, Nat.cast_mul,
          Nat.cast_pow, Nat.cast_ofNat]
        have hM5eq : ((M : ℝ) ^ 5) ^ n = (M : ℝ) ^ (5 * n) := by rw [← pow_mul]
        have hMne : (M : ℝ) ^ (5 * n) ≠ 0 := ne_of_gt (pow_pos (Nat.cast_pos.mpr hM1) _)
        have hS_A_eq : S_A = 2 * (2 * c + Nat.clog 2 (6 * D)) := by dsimp only [S_A]; omega
        rw [hM5eq, div_mul_eq_div_div, div_self hMne, hS_A_eq, pow_mul', Real.sqrt_div zero_le_one,
          Real.sqrt_one, Real.sqrt_sq (pow_nonneg (by norm_num) _)]
      have hpsiB0 : psiB n M S_B [] α0 ρ0 (allYDom n (M ^ 5)) = 1 / ((2 : ℝ) ^ (c + Nat.clog 2 (6 * D))) := by
        dsimp only [psiB]
        have hYeq : (yFiber ([] : List (Fin n)) α0 ρ0).length = (allYDom n (M ^ 5)).length := by
          simp [yFiber]
        have hYne : ((allYDom n (M ^ 5)).length : ℝ) ≠ 0 := by
          rw [allYDom_length]; exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by decide)))
        have hS_B_eq : S_B = 2 * (c + Nat.clog 2 (6 * D)) := by dsimp only [S_B]; omega
        rw [hYeq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_mul_eq_div_div, div_self hYne,
          hS_B_eq, pow_mul', Real.sqrt_div zero_le_one, Real.sqrt_one,
          Real.sqrt_sq (pow_nonneg (by norm_num) _)]
      have h6D : (6 * D : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (6 * D) := by
        have hnat := Nat.le_pow_clog (by decide : 1 < 2) (6 * D)
        have hcast := Nat.cast_le (α := ℝ).mpr hnat
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
      have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
      have hterm1 : 2 * (3 : ℝ) ^ c * psiA n M S_A [] (allXDom n (M ^ 5)) ≤ 1 / (3 * (D : ℝ)) := by
        rw [hpsiA0, pow_add]
        have h3le4 : (3 : ℝ) ^ c ≤ (2 : ℝ) ^ (2 * c) := by
          rw [pow_mul]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num : (3 : ℝ) ≤ 2 ^ 2) c
        have h2p : (0 : ℝ) < (2 : ℝ) ^ (2 * c) * (2 : ℝ) ^ Nat.clog 2 (6 * D) := by positivity
        rw [mul_one_div, div_le_div_iff₀ h2p (by positivity)]
        have hmul : 2 * (3 : ℝ) ^ c * (3 * (D : ℝ)) ≤ 1 * ((2 : ℝ) ^ (2 * c) * (6 * (D : ℝ))) := by
          nlinarith [h3le4]
        have h2 := mul_le_mul_of_nonneg_left h6D (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * c))
        linarith
      have hterm2 : 2 * (2 : ℝ) ^ c * psiB n M S_B [] α0 ρ0 (allYDom n (M ^ 5)) ≤ 1 / (3 * (D : ℝ)) := by
        rw [hpsiB0, pow_add]
        have h2p : (0 : ℝ) < (2 : ℝ) ^ c * (2 : ℝ) ^ Nat.clog 2 (6 * D) := by positivity
        rw [mul_one_div, div_le_div_iff₀ h2p (by positivity)]
        have h2 := mul_le_mul_of_nonneg_left h6D (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) c)
        nlinarith
      have hterm3 : (c : ℝ) * (5 / (E : ℝ) + 4 / (C_U : ℝ)) ≤ 1 / (3 * (D : ℝ)) := by
        have hc_le_c1 : (c : ℝ) ≤ (c1 : ℝ) := Nat.cast_le.mpr (Nat.le_max_left c 1)
        have hc1_pos : (0 : ℝ) < (c1 : ℝ) :=
          Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right c 1))
        have hE_eq : (E : ℝ) = 30 * (D : ℝ) * (c1 : ℝ) := by dsimp only [E]; push_cast; ring
        have hCU_eq : (C_U : ℝ) = 24 * (D : ℝ) * (c1 : ℝ) := by dsimp only [C_U]; push_cast; ring
        rw [hE_eq, hCU_eq]
        have hsum_eq : 5 / (30 * (D : ℝ) * (c1 : ℝ)) + 4 / (24 * (D : ℝ) * (c1 : ℝ)) =
            1 / (3 * (D : ℝ) * (c1 : ℝ)) := by
          field_simp [ne_of_gt hDpos, ne_of_gt hc1_pos]; ring
        rw [hsum_eq]
        calc (c : ℝ) * (1 / (3 * (D : ℝ) * (c1 : ℝ)))
            ≤ (c1 : ℝ) * (1 / (3 * (D : ℝ) * (c1 : ℝ))) :=
              mul_le_mul_of_nonneg_right hc_le_c1 (by positivity)
          _ = 1 / (3 * (D : ℝ)) := by field_simp [ne_of_gt hDpos, ne_of_gt hc1_pos]
      have hsum3 : 1 / (3 * (D : ℝ)) + 1 / (3 * (D : ℝ)) + 1 / (3 * (D : ℝ)) = 1 / (D : ℝ) := by
        field_simp [ne_of_gt hDpos]; ring
      linarith
    · -- Large-cost branch (`n * Nat.log 2 M < P.ccCost`): exact zero-error `patchY` sampler!
      let pairs : List (XDom n (M ^ 5) × YDom n (M ^ 5)) :=
        (allXDom n (M ^ 5)).flatMap fun x => (allYDom n (M ^ 5)).map (x, ·)
      let Ntot : Nat := Fintype.card (XDom n (M ^ 5)) * Fintype.card (YDom n (M ^ 5))
      have hNtot_pos : 0 < Ntot := by
        dsimp only [Ntot]
        have hX : Fintype.card (XDom n (M ^ 5)) = (M ^ 5) ^ n := by
          simp [XDom, Fintype.card_fun, Fintype.card_fin]
        have hY : Fintype.card (YDom n (M ^ 5)) = 2 ^ (n * M ^ 5) := by
          dsimp only [YDom]
          rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            Fintype.card_fin, ← pow_mul, Nat.mul_comm]
        rw [hX, hY]
        exact Nat.mul_pos (Nat.pow_pos hm) (Nat.pow_pos (by decide))
      have hpairs_len : pairs.length = Ntot := by
        dsimp only [pairs, Ntot]
        rw [flatMap_length_eq_sum_map]
        have h1 : ((allXDom n (M ^ 5)).map fun x => ((allYDom n (M ^ 5)).map (x, ·)).length) =
            (allXDom n (M ^ 5)).map fun _ => (allYDom n (M ^ 5)).length :=
          List.map_congr_left fun _ _ => List.length_map _
        rw [h1, List.map_const', List.sum_replicate, smul_eq_mul, allXDom_length, allYDom_length]
        have hX : Fintype.card (XDom n (M ^ 5)) = (M ^ 5) ^ n := by
          simp [XDom, Fintype.card_fun, Fintype.card_fin]
        have hY : Fintype.card (YDom n (M ^ 5)) = 2 ^ (n * M ^ 5) := by
          dsimp only [YDom]
          rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            Fintype.card_fin, ← pow_mul, Nat.mul_comm]
        rw [hX, hY]
      let T : RandDT n α :=
        { entries := pairs.map fun p => ((Ntot : ℝ)⁻¹, fullQueryDT fun z => P.eval p.1 (patchY p.1 p.2 z))
          nonneg := by
            intro e he
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
            exact inv_nonneg.mpr (Nat.cast_nonneg _)
          sum_one := by
            rw [List.map_map]
            have h1 : (pairs.map fun _ => (Ntot : ℝ)⁻¹) = List.replicate pairs.length ((Ntot : ℝ)⁻¹) := by
              rw [List.map_const']
            change (pairs.map fun _ => (Ntot : ℝ)⁻¹).sum = 1
            rw [h1, List.sum_replicate, nsmul_eq_mul, hpairs_len,
              mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNtot_pos))] }
      have hTdep : T.depth ≤ n := by
        refine RandDT.depth_le_of_all T n fun e he => ?_
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
        exact (fullQueryDT_spec _).1
      refine ⟨T, fun h => False.elim (hc0 h), ?_, fun z F => ?_⟩
      · have h1 : T.depth * Nat.log 2 M ≤ n * Nat.log 2 M := Nat.mul_le_mul_right _ hTdep
        omega
      · have hexact : T.eventProb F z =
            unifFiberExpect (fun x y => if F (P.eval x y) then (1 : ℝ) else 0) z := by
          rw [unifFiberExpect_eq_patchY_avg hm _ z]
          dsimp only [RandDT.eventProb, FinDist.prob, FinDist.expect, T]
          rw [List.map_map]
          have hrew : (pairs.map fun p => (Ntot : ℝ)⁻¹ *
              if F ((fullQueryDT fun w => P.eval p.1 (patchY p.1 p.2 w)).eval z) then (1 : ℝ) else 0) =
              pairs.map fun p => (Ntot : ℝ)⁻¹ * if F (P.eval p.1 (patchY p.1 p.2 z)) then 1 else 0 :=
            List.map_congr_left fun p _ => by rw [(fullQueryDT_spec _).2 z]
          change (pairs.map fun p => (Ntot : ℝ)⁻¹ *
            if F ((fullQueryDT fun w => P.eval p.1 (patchY p.1 p.2 w)).eval z) then (1 : ℝ) else 0).sum = _
          rw [hrew, list_sum_const_mul_real, inv_mul_eq_div]
          congr 1
          dsimp only [pairs]
          have hfl : ∀ (xs : List (XDom n (M ^ 5))) (ys : List (YDom n (M ^ 5)))
              (g : XDom n (M ^ 5) → YDom n (M ^ 5) → ℝ),
              ((xs.flatMap fun x => ys.map (x, ·)).map fun p => g p.1 p.2).sum =
              (xs.map fun x => (ys.map fun y => g x y).sum).sum := by
            intro xs ys g
            induction xs with
            | nil => simp
            | cons x rest ih =>
                rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_map, ih,
                  List.map_cons, List.sum_cons]
                rfl
          rw [hfl (allXDom n (M ^ 5)) (allYDom n (M ^ 5))
            (fun x y => if F (P.eval x (patchY x y z)) then (1 : ℝ) else 0)]
          have hsum_list : ∀ {β : Type} [Fintype β] (L : List β), L.Nodup → (∀ b, b ∈ L) →
              ∀ g : β → ℝ, (L.map g).sum = ∑ b : β, g b := by
            intro β _ L hnd hall g
            have hperm : L.Perm (Finset.univ : Finset β).toList := by
              refine (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).mpr fun b => ?_
              simp [hall b]
            rw [(hperm.map g).sum_eq]
            have h1 : ∑ b : β, g b = ((Finset.univ : Finset β).val.map g).sum := rfl
            rw [h1, ← Finset.coe_toList (Finset.univ : Finset β), Multiset.map_coe, Multiset.sum_coe]
          rw [hsum_list (allXDom n (M ^ 5)) (allXDom_nodup n (M ^ 5)) mem_allXDom]
          refine Finset.sum_congr rfl fun x _ => ?_
          exact hsum_list (allYDom n (M ^ 5)) (allYDom_nodup n (M ^ 5)) mem_allYDom _
        rw [hexact, sub_self, abs_zero]
        exact div_nonneg zero_le_one (Nat.cast_nonneg D)

/-- **GPW 2020 Distributional Query-to-Communication Lifting Theorem (Relations):**
If a deterministic protocol of cost `≤ c` solves `liftedRel R (M^5)` with distributional error
`≤ ε` under the lifted distribution `liftedInputDist hm μ`, then `R` has a deterministic
decision tree of depth `d` with distributional error `≤ ε + 1 / D` under `μ` and
`d * Nat.log 2 M ≤ 4 * c + 2 * Nat.clog 2 (6 * D)`. -/
theorem gpw_dist_rel_query_to_comm_lifting {n M c D : Nat} {α : Type} [Nonempty α]
    {R : Assignment n → α → Prop} {μ : InputDist (Assignment n)} {ε : ℝ}
    (hn : 1 ≤ n) (hD : 1 ≤ D) (hM : 2 ^ 24 * n ^ 2 * D ^ 2 ≤ M)
    (hm : 0 < M ^ 5)
    (hcc : HasDistRelCCCost (liftedRel R (M ^ 5)) (liftedInputDist hm μ) ε c) :
    ∃ d : Nat, HasDistRelDTDepth R μ (ε + 1 / (D : ℝ)) d ∧
      (c = 0 → d = 0) ∧
      d * Nat.log 2 M ≤ 4 * c + 2 * Nat.clog 2 (6 * D) := by
  classical
  obtain ⟨P, hPcc, hPerr⟩ := hcc
  obtain ⟨T, hT0, hTdep, hTsim⟩ := gpw_det_protocol_to_randDT_sim hn hD hM P
  have havg : T.expect (fun t => dtRelDistErr t R μ) ≤ ε + 1 / (D : ℝ) := by
    have hswap : T.expect (fun t => dtRelDistErr t R μ) = μ.expect (fun z => T.relErrProb R z) := by
      dsimp only [dtRelDistErr, RandDT.relErrProb, InputDist.expect]
      rw [T.expect_finset_sum]
      refine Finset.sum_congr rfl fun z _ => T.expect_const_mul (μ.prob z) _
    rw [hswap]
    have hpt : ∀ z : Assignment n,
        T.relErrProb R z ≤
          unifFiberExpect (fun x y => if R z (P.eval x y) then (0 : ℝ) else 1) z + 1 / (D : ℝ) := by
      intro z
      let Fz : α → Bool := fun o => decide (¬ R z o)
      have hTeq : T.relErrProb R z = T.eventProb Fz z := by
        dsimp only [RandDT.relErrProb, RandDT.eventProb, FinDist.prob, Fz]
        refine T.expect_congr fun e _ => ?_
        by_cases h : R z (e.2.eval z) <;> simp [h]
      have hUeq : unifFiberExpect (fun x y => if Fz (P.eval x y) then (1 : ℝ) else 0) z =
          unifFiberExpect (fun x y => if R z (P.eval x y) then (0 : ℝ) else 1) z := by
        dsimp only [unifFiberExpect, Fz]
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h : R z (P.eval p.1 p.2) <;> simp [h]
      have hsim := hTsim z Fz
      rw [← hTeq, hUeq] at hsim
      linarith [(abs_le.mp hsim).2]
    have hP_disint : μ.expect (fun z => unifFiberExpect
        (fun x y => if R z (P.eval x y) then (0 : ℝ) else 1) z) =
        detCommRelDistErr P (liftedRel R (M ^ 5)) (liftedInputDist hm μ) := by
      dsimp only [detCommRelDistErr]
      rw [liftedInputDist_expect_eq hm μ
        (fun x y => if liftedRel R (M ^ 5) x y (P.eval x y) then (0 : ℝ) else 1)]
      refine Finset.sum_congr rfl fun z _ => ?_
      congr 1
      dsimp only [unifFiberExpect, liftedRel]
      congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpz : indAssign p.1 p.2 = z := (Finset.mem_filter.mp hp).2
      by_cases h : R z (P.eval p.1 p.2) <;> simp [hpz, h]
    calc μ.expect (fun z => T.relErrProb R z)
        ≤ ∑ z : Assignment n, μ.prob z *
            (unifFiberExpect (fun x y => if R z (P.eval x y) then (0 : ℝ) else 1) z +
              1 / (D : ℝ)) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) (μ.nonneg z)
      _ = μ.expect (fun z => unifFiberExpect
            (fun x y => if R z (P.eval x y) then (0 : ℝ) else 1) z) +
          (∑ z : Assignment n, μ.prob z) * (1 / (D : ℝ)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
      _ = detCommRelDistErr P (liftedRel R (M ^ 5)) (liftedInputDist hm μ) + 1 / (D : ℝ) := by
          rw [hP_disint, μ.sum_one, one_mul]
      _ ≤ ε + 1 / (D : ℝ) := by linarith
  -- Extract a deterministic tree from `T`'s support achieving `dtRelDistErr ≤ ε + 1 / D`.
  have hex : ∃ e ∈ T.entries, dtRelDistErr e.2 R μ ≤ ε + 1 / (D : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hstrict : ∀ (L : List (ℝ × QueryDT n α)),
        (∀ e ∈ L, e ∈ T.entries) → (∀ e ∈ L, 0 ≤ e.1) → 0 < (L.map Prod.fst).sum →
        (L.map Prod.fst).sum * (ε + 1 / (D : ℝ)) <
          (L.map fun e => e.1 * dtRelDistErr e.2 R μ).sum := by
      intro L
      induction L with
      | nil => intro _ _ hpos; simp at hpos
      | cons e rest ih =>
          intro hsub hnn hpos
          simp only [List.map_cons, List.sum_cons] at hpos ⊢
          have henn := hnn e List.mem_cons_self
          have hrsub : ∀ y ∈ rest, y ∈ T.entries := fun y hy => hsub y (List.mem_cons_of_mem e hy)
          have hrnn : ∀ y ∈ rest, 0 ≤ y.1 := fun y hy => hnn y (List.mem_cons_of_mem e hy)
          have hrle : (rest.map Prod.fst).sum * (ε + 1 / (D : ℝ)) ≤
              (rest.map fun y => y.1 * dtRelDistErr y.2 R μ).sum := by
            clear ih hpos hnn hsub
            induction rest with
            | nil => simp
            | cons y ys ihy =>
                simp only [List.map_cons, List.sum_cons, add_mul]
                have h1 := mul_le_mul_of_nonneg_left
                  (le_of_lt (hnone y (hrsub y List.mem_cons_self))) (hrnn y List.mem_cons_self)
                have h2 := ihy (fun w hw => hrsub w (List.mem_cons_of_mem y hw))
                  (fun w hw => hrnn w (List.mem_cons_of_mem y hw))
                linarith
          rcases lt_or_eq_of_le henn with hepos | he0
          · have h1 := mul_lt_mul_of_pos_left (hnone e (hsub e List.mem_cons_self)) hepos
            rw [add_mul]; linarith
          · rw [← he0, zero_add] at hpos
            rw [← he0, zero_add, zero_mul, zero_add]
            exact ih hrsub hrnn hpos
    exact not_lt_of_ge havg
      (by simpa [FinDist.expect, T.sum_one] using
        hstrict T.entries (fun _ h => h) T.nonneg (by rw [T.sum_one]; norm_num))
  obtain ⟨e, he, herr⟩ := hex
  refine ⟨T.depth, ⟨e.2, T.dtDepth_le_depth e he, herr⟩, fun hc => hT0 (by omega), ?_⟩
  exact Nat.le_trans hTdep (by omega)

/-- **GPW 2020 Distributional Query-to-Communication Lifting Theorem (Functions):**
Distributional lifting specialized to total functions `f : Assignment n → α`. -/
theorem gpw_dist_query_to_comm_lifting {n M c D : Nat} {α : Type} [Nonempty α]
    {f : Assignment n → α} {μ : InputDist (Assignment n)} {ε : ℝ}
    (hn : 1 ≤ n) (hD : 1 ≤ D) (hM : 2 ^ 24 * n ^ 2 * D ^ 2 ≤ M)
    (hm : 0 < M ^ 5)
    (hcc : HasDistCCCost (liftedFn f (M ^ 5)) (liftedInputDist hm μ) ε c) :
    ∃ d : Nat, HasDistDTDepth f μ (ε + 1 / (D : ℝ)) d ∧
      (c = 0 → d = 0) ∧
      d * Nat.log 2 M ≤ 4 * c + 2 * Nat.clog 2 (6 * D) := by
  classical
  let R : Assignment n → α → Prop := fun z o => o = f z
  have hrel : HasDistRelCCCost (liftedRel R (M ^ 5)) (liftedInputDist hm μ) ε c := by
    obtain ⟨P, hPc, hPe⟩ := hcc
    refine ⟨P, hPc, le_trans (le_of_eq ?_) hPe⟩
    dsimp only [detCommDistErr, detCommRelDistErr, InputDist.expect]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [liftedFn, liftedRel, R]
    by_cases h : P.eval p.1 p.2 = f (indAssign p.1 p.2) <;> simp [h]
  obtain ⟨d, hd, h0, hdep⟩ := gpw_dist_rel_query_to_comm_lifting hn hD hM hm hrel
  refine ⟨d, ?_, h0, hdep⟩
  obtain ⟨T, hTd, hTe⟩ := hd
  exact ⟨T, hTd, hTe⟩

/-- **GPW 2020 Randomized Query-to-Communication Lifting Theorem (Total Search Relations):**
For any `1 ≤ n`, `1 ≤ D`, `2 ^ 24 * n ^ 2 * D ^ 2 ≤ M` (`m = M^5`), and any public-coin
randomized communication protocol of cost `≤ c` solving `liftedRel R (M^5)` with worst-case
error `≤ ε`, there exists a randomized decision tree solving `R` with worst-case error
`≤ ε + 1 / D` and query depth `d` satisfying `d * Nat.log 2 M ≤ 4 * c + 2 * Nat.clog 2 (6 * D)`
(and `d = 0` when `c = 0`). -/
theorem gpw_randomized_rel_query_to_comm_lifting {n M c D : Nat} {α : Type}
    {R : Assignment n → α → Prop} {ε : ℝ}
    (hn : 1 ≤ n) (hD : 1 ≤ D) (hM : 2 ^ 24 * n ^ 2 * D ^ 2 ≤ M)
    (hcc : HasRandRelCCCost (liftedRel R (M ^ 5)) ε c) :
    ∃ d : Nat, HasRandRelDTDepth R (ε + 1 / (D : ℝ)) d ∧
      (c = 0 → d = 0) ∧
      d * Nat.log 2 M ≤ 4 * c + 2 * Nat.clog 2 (6 * D) := by
  classical
  have hM1 : 1 ≤ M := by
    have : 1 ≤ 2 ^ 24 * n ^ 2 * D ^ 2 :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hn)) (Nat.pow_pos hD)
    omega
  have hm : 0 < M ^ 5 := Nat.pow_pos hM1
  obtain ⟨P, hPcost, hPerr⟩ := hcc
  have hsim_each : ∀ π : DetCommProtocol (XDom n (M ^ 5)) (YDom n (M ^ 5)) α,
      ∃ T : RandDT n α,
        (π.ccCost = 0 → T.depth = 0) ∧
        T.depth * Nat.log 2 M ≤ 4 * π.ccCost + 2 * Nat.clog 2 (6 * D) ∧
        ∀ (z : Assignment n) (F : α → Bool),
          |T.eventProb F z -
            unifFiberExpect (fun x y => if F (π.eval x y) then (1 : ℝ) else 0) z| ≤
            1 / (D : ℝ) :=
    fun π => gpw_det_protocol_to_randDT_sim hn hD hM π
  choose simT hsimT0 hsimTdep hsimTacc using hsim_each
  let ws : List (ℝ × RandDT n α) := P.entries.map fun e => (e.1, simT e.2)
  have hws_nn : ∀ e ∈ ws, 0 ≤ e.1 := fun e he => by
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he; exact P.nonneg e₀ he₀
  have hws_sum : (ws.map Prod.fst).sum = 1 := by
    dsimp only [ws]; rw [List.map_map]; exact P.sum_one
  let T : RandDT n α := FinDist.mix ws hws_nn hws_sum
  have hTdep_mul : T.depth * Nat.log 2 M ≤ 4 * c + 2 * Nat.clog 2 (6 * D) := by
    have hall : ∀ e ∈ T.entries, dtDepth e.2 * Nat.log 2 M ≤ 4 * c + 2 * Nat.clog 2 (6 * D) := by
      intro e he
      dsimp only [T, FinDist.mix, ws] at he
      obtain ⟨w, hw, hmap⟩ := List.mem_flatMap.mp he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hmap
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp hw
      have h1 := (simT e₀.2).dtDepth_le_depth e' he'
      have h2 := hsimTdep e₀.2
      have h3 := Nat.le_trans (P.ccCost_le_cost e₀ he₀) hPcost
      calc dtDepth e'.2 * Nat.log 2 M
          ≤ (simT e₀.2).depth * Nat.log 2 M := Nat.mul_le_mul_right _ h1
        _ ≤ 4 * e₀.2.ccCost + 2 * Nat.clog 2 (6 * D) := h2
        _ ≤ 4 * c + 2 * Nat.clog 2 (6 * D) := by omega
    have hfold : ∀ L : List (ℝ × QueryDT n α),
        (∀ e ∈ L, dtDepth e.2 * Nat.log 2 M ≤ 4 * c + 2 * Nat.clog 2 (6 * D)) →
        L.foldr (fun e acc => max (dtDepth e.2) acc) 0 * Nat.log 2 M ≤
          4 * c + 2 * Nat.clog 2 (6 * D) := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons a rest ih =>
          intro hL
          simp only [List.foldr_cons]
          have h1 := hL a List.mem_cons_self
          have h2 := ih fun e he => hL e (List.mem_cons_of_mem a he)
          by_cases hcmp : dtDepth a.2 ≤ rest.foldr (fun e acc => max (dtDepth e.2) acc) 0
          · rwa [max_eq_right hcmp]
          · rwa [max_eq_left (by omega)]
    exact hfold T.entries hall
  have hT0 : c = 0 → T.depth = 0 := by
    intro hc0
    have hle0 : T.depth ≤ 0 := RandDT.depth_le_of_all T 0 fun e he => by
      dsimp only [T, FinDist.mix, ws] at he
      obtain ⟨w, hw, hmap⟩ := List.mem_flatMap.mp he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hmap
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp hw
      have h1 := (simT e₀.2).dtDepth_le_depth e' he'
      have h2 := hsimT0 e₀.2 (Nat.eq_zero_of_le_zero (hc0 ▸ Nat.le_trans (P.ccCost_le_cost e₀ he₀) hPcost))
      change dtDepth e'.2 ≤ 0
      omega
    omega
  refine ⟨T.depth, ⟨T, Nat.le_refl _, fun z => ?_⟩, hT0, hTdep_mul⟩
  let Fz : α → Bool := fun o => decide (¬ R z o)
  have hTeq : T.relErrProb R z = P.expect (fun π => (simT π).eventProb Fz z) := by
    have h1 : T.relErrProb R z = T.eventProb Fz z := by
      dsimp only [RandDT.relErrProb, RandDT.eventProb, FinDist.prob, Fz]
      refine T.expect_congr fun e _ => ?_
      by_cases h : R z (e.2.eval z) <;> simp [h]
    rw [h1]
    dsimp only [RandDT.eventProb, FinDist.prob, T, ws]
    rw [FinDist.expect_mix, List.map_map]
    rfl
  rw [hTeq]
  have hpt : ∀ e ∈ P.entries,
      (simT e.2).eventProb Fz z ≤
        unifFiberExpect (fun x y => if Fz (e.2.eval x y) then (1 : ℝ) else 0) z + 1 / (D : ℝ) :=
    fun e _ => by linarith [(abs_le.mp (hsimTacc e.2 z Fz)).2]
  have havg1 := P.expect_le_expect
    (f := fun π => (simT π).eventProb Fz z)
    (g := fun π => unifFiberExpect (fun x y => if Fz (π.eval x y) then (1 : ℝ) else 0) z + 1 / (D : ℝ))
    hpt
  have hadd : P.expect (fun π =>
        unifFiberExpect (fun x y => if Fz (π.eval x y) then (1 : ℝ) else 0) z + 1 / (D : ℝ)) =
      P.expect (fun π => unifFiberExpect (fun x y => if Fz (π.eval x y) then (1 : ℝ) else 0) z) +
        1 / (D : ℝ) := by
    have hlin : ∀ g₁ g₂ : DetCommProtocol (XDom n (M ^ 5)) (YDom n (M ^ 5)) α → ℝ,
        P.expect (fun π => g₁ π + g₂ π) = P.expect g₁ + P.expect g₂ := by
      intro g₁ g₂
      dsimp only [FinDist.expect]
      induction P.entries with
      | nil => simp
      | cons e rest ihr => simp only [List.map_cons, List.sum_cons, ihr]; ring
    rw [hlin, P.expect_const]
  rw [hadd] at havg1
  have hswap : P.expect (fun π => unifFiberExpect
        (fun x y => if Fz (π.eval x y) then (1 : ℝ) else 0) z) =
      unifFiberExpect (fun x y => P.relErrProb (liftedRel R (M ^ 5)) x y) z := by
    dsimp only [unifFiberExpect]
    simp_rw [div_eq_mul_inv]
    rw [mul_comm _ (((M ^ 5) ^ n * 2 ^ (n * (M ^ 5 - 1)) : Nat) : ℝ)⁻¹]
    have hcongr : P.expect (fun π =>
        (((M ^ 5) ^ n * 2 ^ (n * (M ^ 5 - 1)) : Nat) : ℝ)⁻¹ *
          ∑ p ∈ Finset.univ.filter (fun p : XDom n (M ^ 5) × YDom n (M ^ 5) => indAssign p.1 p.2 = z),
            if Fz (π.eval p.1 p.2) then (1 : ℝ) else 0) =
        (((M ^ 5) ^ n * 2 ^ (n * (M ^ 5 - 1)) : Nat) : ℝ)⁻¹ *
          P.expect (fun π =>
            ∑ p ∈ Finset.univ.filter (fun p : XDom n (M ^ 5) × YDom n (M ^ 5) => indAssign p.1 p.2 = z),
              if Fz (π.eval p.1 p.2) then (1 : ℝ) else 0) :=
      P.expect_const_mul _ _
    have hcomm : P.expect (fun π =>
          (∑ p ∈ Finset.univ.filter (fun p : XDom n (M ^ 5) × YDom n (M ^ 5) => indAssign p.1 p.2 = z),
            if Fz (π.eval p.1 p.2) then (1 : ℝ) else 0) *
          (((M ^ 5) ^ n * 2 ^ (n * (M ^ 5 - 1)) : Nat) : ℝ)⁻¹) =
        P.expect (fun π =>
          (((M ^ 5) ^ n * 2 ^ (n * (M ^ 5 - 1)) : Nat) : ℝ)⁻¹ *
          ∑ p ∈ Finset.univ.filter (fun p : XDom n (M ^ 5) × YDom n (M ^ 5) => indAssign p.1 p.2 = z),
            if Fz (π.eval p.1 p.2) then (1 : ℝ) else 0) :=
      P.expect_congr fun _ _ => mul_comm _ _
    rw [hcomm, hcongr, P.expect_finset_sum]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpz : indAssign p.1 p.2 = z := (Finset.mem_filter.mp hp).2
    dsimp only [RandCommProtocol.relErrProb, liftedRel, Fz]
    refine P.expect_congr fun e _ => ?_
    by_cases h : R z (e.2.eval p.1 p.2) <;> simp [hpz, h]
  rw [hswap] at havg1
  have hfib_le : unifFiberExpect (fun x y => P.relErrProb (liftedRel R (M ^ 5)) x y) z ≤ ε := by
    dsimp only [unifFiberExpect]
    have hden_pos : (0 : ℝ) < (((M ^ 5) ^ n * 2 ^ (n * (M ^ 5 - 1)) : Nat) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos hm) (Nat.pow_pos (by decide)))
    rw [div_le_iff₀ hden_pos]
    calc ∑ p ∈ Finset.univ.filter (fun p : XDom n (M ^ 5) × YDom n (M ^ 5) => indAssign p.1 p.2 = z),
            P.relErrProb (liftedRel R (M ^ 5)) p.1 p.2
        ≤ ∑ _p ∈ Finset.univ.filter (fun p : XDom n (M ^ 5) × YDom n (M ^ 5) => indAssign p.1 p.2 = z),
            ε := Finset.sum_le_sum fun p _ => hPerr p.1 p.2
      _ = ε * (((M ^ 5) ^ n * 2 ^ (n * (M ^ 5 - 1)) : Nat) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, PNP.RandomizedQueryAndCommCore.card_indAssign_fiber hm z,
            mul_comm]
  linarith

/-- **GPW 2020 Randomized Query-to-Communication Lifting Theorem (Functions):**
For any `1 ≤ n`, `1 ≤ D`, `2 ^ 24 * n ^ 2 * D ^ 2 ≤ M` (`m = M^5`), and function
`f : Assignment n → α`, any cost-`c` public-coin protocol computing `liftedFn f (M^5)` with error
`≤ ε` compiles to a randomized decision tree computing `f` with error `≤ ε + 1 / D` and depth `d`
satisfying `d * Nat.log 2 M ≤ 4 * c + 2 * Nat.clog 2 (6 * D)` (and `d = 0` when `c = 0`). -/
theorem gpw_randomized_query_to_comm_lifting {n M c D : Nat} {α : Type}
    {f : Assignment n → α} {ε : ℝ}
    (hn : 1 ≤ n) (hD : 1 ≤ D) (hM : 2 ^ 24 * n ^ 2 * D ^ 2 ≤ M)
    (hcc : HasRandCCCost (liftedFn f (M ^ 5)) ε c) :
    ∃ d : Nat, HasRandDTDepth f (ε + 1 / (D : ℝ)) d ∧
      (c = 0 → d = 0) ∧
      d * Nat.log 2 M ≤ 4 * c + 2 * Nat.clog 2 (6 * D) := by
  let R : Assignment n → α → Prop := fun z o => o = f z
  have hrel : HasRandRelCCCost (liftedRel R (M ^ 5)) ε c := by
    obtain ⟨P, hPc, hPe⟩ := hcc
    refine ⟨P, hPc, fun x y => le_trans (le_of_eq ?_) (hPe x y)⟩
    dsimp only [RandCommProtocol.fnErrProb, RandCommProtocol.relErrProb, liftedFn, liftedRel, R]
    refine P.expect_congr fun e _ => ?_
    by_cases h : e.2.eval x y = f (indAssign x y) <;> simp [h]
  obtain ⟨d, hd, h0, hdep⟩ := gpw_randomized_rel_query_to_comm_lifting hn hD hM hrel
  refine ⟨d, ?_, h0, hdep⟩
  obtain ⟨T, hTd, hTe⟩ := hd
  exact ⟨T, hTd, fun z => le_trans (le_of_eq rfl) (hTe z)⟩

private theorem log2_pow5_le_six_log2_rand {M : Nat} (hM : 256 ≤ M) :
    Nat.log 2 (M ^ 5) ≤ 6 * Nat.log 2 M := by
  have hlog8 : 8 ≤ Nat.log 2 M := by
    by_contra hlt
    have hle : Nat.log 2 M + 1 ≤ 8 := by omega
    have hpow := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).trans_le
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle)
    have h256 : 2 ^ 8 = 256 := by decide
    omega
  have hlt : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by decide) M
  have hlt5 : M ^ 5 < (2 ^ (Nat.log 2 M + 1)) ^ 5 := Nat.pow_lt_pow_left hlt (by decide)
  rw [← Nat.pow_mul] at hlt5
  have hlog5 : Nat.log 2 (M ^ 5) < (Nat.log 2 M + 1) * 5 := by
    by_contra hge
    have hle : (Nat.log 2 M + 1) * 5 ≤ Nat.log 2 (M ^ 5) := by omega
    have hm5pos : 0 < M ^ 5 := Nat.pow_pos (by omega)
    have hpow := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle).trans
      (Nat.pow_log_le_self 2 (by omega))
    omega
  omega

/-- **GPW 2020 Error-Preserving `BPP` Lifting Theorem (`gpw_bpp_lifting_third`):**
For any `1 ≤ n`, polynomial gadget `m = M^5` with `2 ^ 24 * 144 * n ^ 2 ≤ M` (`m = O(n^{10})`,
`log₂ m = Θ(log n)`), and ANY Boolean function `f : Assignment n → Bool`: if
`HasRandCCCost (liftedFn f (M^5)) (1 / 3) c`, then there exists `d` with
`HasRandDTDepth f (1 / 3) d` and homogeneous lower bound `d * Nat.log 2 (M ^ 5) ≤ 8748 * c`
(combining `gpw_randomized_query_to_comm_lifting` at `D = 12` with `81`-fold majority
amplification `5/12 → 1/3`). -/
theorem gpw_bpp_lifting_third {n M c : Nat} (hn : 1 ≤ n)
    (hM : 2 ^ 24 * 144 * n ^ 2 ≤ M) {f : Assignment n → Bool}
    (hcc : HasRandCCCost (liftedFn f (M ^ 5)) (1 / 3) c) :
    ∃ d : Nat, HasRandDTDepth f (1 / 3) d ∧
      d * Nat.log 2 M ≤ 1458 * c ∧
      d * Nat.log 2 (M ^ 5) ≤ 8748 * c := by
  have hM12 : 2 ^ 24 * n ^ 2 * 12 ^ 2 ≤ M := by
    have : 2 ^ 24 * n ^ 2 * 12 ^ 2 = 2 ^ 24 * 144 * n ^ 2 := by ring
    omega
  obtain ⟨d0, hdt0, h0, hdep0⟩ :=
    gpw_randomized_query_to_comm_lifting (D := 12) hn (by decide) hM12 hcc
  have hdt512 : HasRandDTDepth f (5 / 12) d0 := by
    have heq : (1 / 3 : ℝ) + 1 / (12 : Nat) = 5 / 12 := by norm_num
    rwa [heq] at hdt0
  have hamp := randDT_amplify_to_third hdt512
  have hclog72 : Nat.clog 2 (6 * 12) = 7 := by decide
  rw [hclog72] at hdep0
  have hM256 : 256 ≤ M := by
    have : 1 ≤ n ^ 2 := Nat.pow_pos hn
    nlinarith
  have hlog5 := log2_pow5_le_six_log2_rand hM256
  by_cases hc0 : c = 0
  · have hd0 : d0 = 0 := h0 hc0
    refine ⟨0, by simpa [hd0] using hamp, by simp, by simp⟩
  · have hmulM : (81 * d0) * Nat.log 2 M ≤ 1458 * c := by
      have h1 : 4 * c + 2 * 7 ≤ 18 * c := by omega
      calc (81 * d0) * Nat.log 2 M = 81 * (d0 * Nat.log 2 M) := by ring
        _ ≤ 81 * (4 * c + 2 * 7) := Nat.mul_le_mul_left 81 hdep0
        _ ≤ 81 * (18 * c) := Nat.mul_le_mul_left 81 h1
        _ = 1458 * c := by ring
    have hmul5 : (81 * d0) * Nat.log 2 (M ^ 5) ≤ 8748 * c := by
      calc (81 * d0) * Nat.log 2 (M ^ 5)
          ≤ (81 * d0) * (6 * Nat.log 2 M) := Nat.mul_le_mul_left _ hlog5
        _ = 6 * ((81 * d0) * Nat.log 2 M) := by ring
        _ ≤ 6 * (1458 * c) := Nat.mul_le_mul_left 6 hmulM
        _ = 8748 * c := by ring
    exact ⟨81 * d0, hamp, hmulM, hmul5⟩

/-- **Two-Sided `BPP` Lifting Tightness `R_{1/3}^{cc}(f ∘ Ind_m^n) = Θ(R_{1/3}^{dt}(f) · log m)`:**
Pairs the lifted lower bound (`gpw_bpp_lifting_third`) with the randomized pointer-transmission
upper bound (`randCC_lifting_upper_bound`) for `m = M^5`, `2 ^ 24 * 144 * n ^ 2 ≤ M`:
1. If `HasRandDTDepth f (1 / 3) d`, then `HasRandCCCost (liftedFn f (M^5)) (1 / 3) (d * (log₂ m + 2))`
   with `d * (log₂ m + 2) ≤ 2 * (d * log₂ m)`.
2. If `HasRandCCCost (liftedFn f (M^5)) (1 / 3) c`, then `∃ d, HasRandDTDepth f (1 / 3) d ∧
   d * log₂ m ≤ 8748 * c`. -/
theorem gpw_bpp_lifting_tight {n M : Nat} (hn : 1 ≤ n)
    (hM : 2 ^ 24 * 144 * n ^ 2 ≤ M) (f : Assignment n → Bool) :
    (∀ d : Nat, HasRandDTDepth f (1 / 3) d →
      HasRandCCCost (liftedFn f (M ^ 5)) (1 / 3) (d * (Nat.log 2 (M ^ 5) + 2)) ∧
      d * (Nat.log 2 (M ^ 5) + 2) ≤ 2 * (d * Nat.log 2 (M ^ 5))) ∧
    (∀ c : Nat, HasRandCCCost (liftedFn f (M ^ 5)) (1 / 3) c →
      ∃ d : Nat, HasRandDTDepth f (1 / 3) d ∧ d * Nat.log 2 (M ^ 5) ≤ 8748 * c) := by
  have hm : 0 < M ^ 5 := Nat.pow_pos (by
    have : 1 ≤ n ^ 2 := Nat.pow_pos hn; nlinarith)
  have hlog_ge2 : 2 ≤ Nat.log 2 (M ^ 5) := by
    by_contra hlt
    have hle : Nat.log 2 (M ^ 5) + 1 ≤ 2 := by omega
    have hpow := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (M ^ 5)).trans_le
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle)
    have hM4 : 4 ≤ M := by have : 1 ≤ n ^ 2 := Nat.pow_pos hn; nlinarith
    have hM5 : 4 ≤ M ^ 5 := Nat.le_trans hM4 (Nat.le_self_pow (by decide) M)
    have h22 : 2 ^ 2 = 4 := by decide
    omega
  refine ⟨fun d hdt => ⟨(randCC_lifting_upper_bound hm hdt).2, ?_⟩,
    fun c hcc => by
      obtain ⟨d, hdt, _, hmul5⟩ := gpw_bpp_lifting_third hn hM hcc
      exact ⟨d, hdt, hmul5⟩⟩
  calc d * (Nat.log 2 (M ^ 5) + 2)
      ≤ d * (Nat.log 2 (M ^ 5) + Nat.log 2 (M ^ 5)) :=
        Nat.mul_le_mul_left d (Nat.add_le_add_left hlog_ge2 _)
    _ = 2 * (d * Nat.log 2 (M ^ 5)) := by ring

end PNP.GPWRandomizedRectSimulationCore
