/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.Bertrand
import PNP.BBCMWQuantumQueryPolyCore
import PNP.CommunicationLandscapeGPWAtlas
import PNP.DeterministicLiftingAndPartitionAtlas
import PNP.GPWRandomizedSeparationsAndBounds
import PNP.QuantumSpanProgramDualityCore
/-!
# Almost-Quadratic Partition, Quantum, and Zero-Error Query Separations (`AKK '16` & `ABBLSS '17`)

Formalizes post-GPW query, partition, and quantum complexity separations of:
- Ambainis, Kokainis, and Kothari (*CCC 2016*, `doi:10.4230/lipics.ccc.2016.4`, `arXiv:1512.01210`):
  `le_subcubeMinDT_iff`, `dtDepth_blockCompose_lb_exact`, `QueryProfile`, cheat-sheet `csLift`
  (`csLift_dt_lb`, `csLiftProfile`), `akk16_query_almost_quadratic_sep`,
  `akk16_partition_almost_quadratic_cc_separation` (`D^{cc}(F) ≥ (log₂ χ(F))^{2-o(1)}`), and
  `akk16_u1_almost_quadratic_cc_separation` (`D^{cc}(F) ≥ (log₂ U¹(F))^{2-o(1)}`).
- Ambainis, Balodis, Belovs, Lee, Santha, and Smotrovs (*J. ACM* 2017, `doi:10.1145/3106234`,
  `arXiv:1506.04719`; *STOC 2016*, `doi:10.1145/2897518.2897524`): `Nat.bertrand` pointer-grid
  `abblssPtrFn`, `abblssPtrFn_dt_lb`, `abblssPtrFn_lasVegas_ub`, **`abblss_poly_separation`**.
- Quantum `ADV^±` (`advCert_le_phaseOracle_Q2`, `advCert_le_xorOracle_Q2`, `orFn_Q2_phase_lb`,
  `orFn_Q2_xor_lb`), `unambigPartition_approxDeg_le`, `subcubePartition_approxDeg_le`, and
  conditional `akk16_quantum_uc_three_halves_sep` / `akk16_quantum_u1_quadratic_sep` under explicit
  `Type 1` bundle `AKKQuantumSeparationAssumptions` (`0` axioms).

## Prior Art Attribution
- `https://github.com/google-deepmind/formal-papers`: independent log-rank and query-adversary
  infra in `LogRank/{Basic,Equivalences,ProtocolBridge}.lean`, `ApproximateRank.lean`, `QueryComplexity/`.
- `https://github.com/quantum-atlas-ai/qatlib`: *STOC '16* `ABK '16` (`arXiv:1511.01937`) in
  `Qatlib/Papers/CheatSheet15/{BornBaseline,MainResults/DeterministicBounds.lean}`, distinct from
  our *CCC '16* `AKK '16` and *J. ACM '17* `ABBLSS '17` separations formalized from scratch here.
-/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PNP.AKKPartitionQuadraticSeparationCore
open scoped BigOperators
open Finset (mem_image mem_insert mem_union filter_mem_eq_inter univ_inter sum_comm mul_sum sum_mul sum_add_distrib
  sum_sub_distrib sum_const sum_const_zero card_univ card_insert_of_notMem card_image_le card_le_univ single_le_sum
  sum_le_sum_of_subset sum_le_sum_of_subset_of_nonneg sum_ite_eq sum_ite_eq' sum_boole sum_add_sum_compl sum_eq_zero
  sum_image sum_insert sum_pair card_le_card subset_univ exists_subset_card_eq card_union_of_disjoint
  disjoint_filter abs_sum_le_sum_abs prod_eq_one prod_eq_zero)
open Nat (clog_le_iff_le_pow div_lt_of_lt_mul div_add_mod' div_add_mod eq_of_mul_eq_mul_right le_self_pow succ_mul
  lt_two_pow_self succ_eq_add_one)
open List (mem_cons mem_cons_self mem_cons_of_mem mem_map mem_flatMap mem_finRange mem_singleton mem_singleton_self
  mem_append mem_append_left mem_append_right mem_filterMap length_append length_map length_finRange length_cons
  length_singleton getElem_mem finRange nodup_finRange nodup_cons filter_cons length_filter_le map_cons sum_cons
  getElem_map getElem_finRange map_map finRange_succ mem_filter all_eq_true all_eq_false map_const' nodup_flatMap
  pairwise_iff_getElem filter_sublist erase_sublist length_erase_of_mem length_erase_le length_pos_iff_ne_nil
  length_pos_of_mem length_pos_iff_exists_mem toFinset_card_of_nodup toFinset_card_le mem_toFinset
  eq_nil_of_length_eq_zero filter_append filter_comm filter_eq_nil_iff flatMap_cons replicate_succ sum_replicate
  map_congr_left mem_iff_getElem getElem?_eq_getElem getElem?_cons_zero getElem?_cons_succ mem_of_getElem?
  length_filterMap_le)
open PNP.FiniteSearch (Assignment)
open PNP.TreeCPDensityCore (XDom YDom)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth dtComputeFn DetCommProtocol MonoRect MonoRectPartition Subcube
  SubcubePartition liftedFn subcubePartition_lift_rectPartition subcubePartition_lift_rectPartition_size_le)
open PNP.GPWQueryToCommLiftingTheorem (gpw_lifting_bool_fn)
open PNP.DeterministicLiftingAndPartitionAtlas (blockIdx blockComposeFn inSubcube subcubePts constVal? subcubeWitness
  unfixedCount subcubeMinDT subcubeMinDT_le_dtDepth dtDepth_blockCompose_lb)
open PNP.CommunicationComplexityClassesCore (BoolRect UnambigRectPartition)
open PNP.GPWQueryToCommClassLiftingCore (SubcubeCover UnambigSubcubePartition)
open PNP.RandomizedQueryAndCommCore (FinDist RandDT)
open PNP.GPWRandomizedSeparationsAndBounds (dtBind queriedVars dtCost queriedVars_length_le_dtDepth
  queriedVars_and_eval_eq_of_agree)
open PNP.BBCMWQuantumQueryPolyCore (DegLe bitVal ExactDegLe approxDeg exactDeg_le QueryAlgorithm phaseOracle
  xorOracle Q2Le)
open PNP.QuantumSpanProgramDualityCore (QuadBound filterMat filterMat_orAdv AdvCert)
open PNP.MonotoneKWAndRazborovBarrier (allAssignments)
open PNP.GPWCommunicationSeparations (exists_poly_lt_two_pow)
open PNP.RandomizedQueryAndCommCore.FinDist (expect_const expect_congr expect_pure expect_map expect_prod
  expect_const_mul expect_le_expect)
private abbrev Asg := Assignment
private abbrev USP := @UnambigSubcubePartition
private abbrev SCC := @SubcubeCover
private abbrev SC := @Subcube
private abbrev ufC := @unfixedCount
private abbrev ltFin {c : Nat} (i : Fin c) (r : Fin i.val) : Fin c := ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩
private theorem dtBLe {n : Nat} {β : Type} (ch : Bool → QueryDT n β) :
    ∀ b : Bool, dtDepth (ch b) ≤ max (dtDepth (ch false)) (dtDepth (ch true))
  | false => Nat.le_max_left _ _ | true => Nat.le_max_right _ _
private theorem mR {n : Nat} {a : Fin n} : a ∈ finRange n := List.mem_finRange a
private theorem mAL {α : Type} {a : α} {l₁ l₂ : List α} (h : a ∈ l₁) : a ∈ l₁ ++ l₂ := mem_append_left l₂ h
private theorem mAR {α : Type} {a : α} {l₁ l₂ : List α} (h : a ∈ l₂) : a ∈ l₁ ++ l₂ := mem_append_right l₁ h
private theorem mlR (k : Nat) {b c : Nat} (h : b ≤ c) : b * k ≤ c * k := Nat.mul_le_mul_right k h
private theorem mlL (k : Nat) {b c : Nat} (h : b ≤ c) : k * b ≤ k * c := Nat.mul_le_mul_left k h
private theorem adL {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := Nat.add_le_add h1 h2
private theorem pwL {a b : Nat} (h : a ≤ b) (k : Nat) : a ^ k ≤ b ^ k := Nat.pow_le_pow_left h k
private theorem pwR {a m n : Nat} (ha : 0 < a) (h : m ≤ n) : a ^ m ≤ a ^ n := Nat.pow_le_pow_right ha h
private theorem mFMi {α β : Type} {f : α → List β} {l : List α} {b : β} :
    (∃ a ∈ l, b ∈ f a) → b ∈ l.flatMap f := mem_flatMap.mpr
private theorem mFMe {α β : Type} {f : α → List β} {l : List α} {b : β} :
    b ∈ l.flatMap f → ∃ a ∈ l, b ∈ f a := mem_flatMap.mp
private theorem mMpi {α β : Type} {f : α → β} {l : List α} {b : β} : (∃ a ∈ l, f a = b) → b ∈ l.map f := mem_map.mpr
private theorem mMpe {α β : Type} {f : α → β} {l : List α} {b : β} : b ∈ l.map f → ∃ a ∈ l, f a = b := mem_map.mp
private theorem mApe {α : Type} {a : α} {s t : List α} : a ∈ s ++ t → a ∈ s ∨ a ∈ t := mem_append.mp
private theorem mFmpe {α β : Type} {f : α → Option β} {l : List α} {b : β} :
    b ∈ l.filterMap f → ∃ a ∈ l, f a = some b := mem_filterMap.mp
private theorem mFmpi {α β : Type} {f : α → Option β} {l : List α} {b : β} :
    (∃ a ∈ l, f a = some b) → b ∈ l.filterMap f := mem_filterMap.mpr
private theorem mCS {α : Type} {a : α} {l : List α} : a ∈ a :: l := mem_cons_self
private theorem mSge {α : Type} {a b : α} : a ∈ [b] → a = b := mem_singleton.mp
private theorem mAlli {α : Type} {l : List α} {p : α → Bool} : (∀ x ∈ l, p x = true) → l.all p = true := all_eq_true.mpr
private theorem mAlle {α : Type} {l : List α} {p : α → Bool} : l.all p = true → ∀ x ∈ l, p x = true := all_eq_true.mp
private theorem mFle {α : Type} {x} {p} {l : List α} : x ∈ l.filter p → x ∈ l ∧ p x = true := mem_filter.mp
private theorem mFli {α : Type} {x} {p} {l : List α} : x ∈ l ∧ p x = true → x ∈ l.filter p := mem_filter.mpr
private theorem fSC {α β : Type*} [AddCommMonoid β] {s : Finset α} {f g : α → β} (h : ∀ x ∈ s, f x = g x) :
    ∑ x ∈ s, f x = ∑ x ∈ s, g x := Finset.sum_congr rfl h
private theorem fSLS {α β : Type*} [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
    {s : Finset α} {f g : α → β} (h : ∀ x ∈ s, f x ≤ g x) : ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x := Finset.sum_le_sum h
private theorem fMU {α : Type*} [Fintype α] {a : α} : a ∈ (Finset.univ : Finset α) := Finset.mem_univ a
private theorem fFMe {α : Type*} {p : α → Prop} [DecidablePred p] {s : Finset α} {a : α} :
    a ∈ s.filter p → a ∈ s ∧ p a := Finset.mem_filter.mp
private theorem fFMi {α : Type*} {p : α → Prop} [DecidablePred p] {s : Finset α} {a : α} :
    a ∈ s ∧ p a → a ∈ s.filter p := Finset.mem_filter.mpr
private theorem mlNnL {a b c : ℝ} (h1 : a ≤ b) (h2 : 0 ≤ c) : c * a ≤ c * b := mul_le_mul_of_nonneg_left h1 h2
private theorem mlNnR {a b c : ℝ} (h1 : a ≤ b) (h2 : 0 ≤ c) : a * c ≤ b * c := mul_le_mul_of_nonneg_right h1 h2
private theorem firstTrueFin {k : Nat} (p : Fin k → Bool) {i0 : Fin k} (hi0 : p i0 = true) :
    ∃ iMin : Fin k, p iMin = true ∧ ∀ r : Fin iMin.val, p (ltFin iMin r) = false := by
  have hne : (Finset.univ.filter fun i : Fin k => p i = true).Nonempty := ⟨i0, fFMi ⟨fMU, hi0⟩⟩
  let iMin := (Finset.univ.filter fun i : Fin k => p i = true).min' hne
  refine ⟨iMin, (fFMe (Finset.min'_mem _ hne)).2, fun r => Bool.eq_false_iff.mpr fun ht =>
    absurd (Finset.min'_le _ (ltFin iMin r) (fFMi ⟨fMU, ht⟩)) (not_le_of_gt (show (ltFin iMin r) < iMin from r.isLt))⟩
private theorem sumIteAdd1 {α : Type} [Fintype α] [DecidableEq α] (f : α → Nat) (a : α) :
    (∑ x : α, if x = a then f x + 1 else f x) = (∑ x : α, f x) + 1 := by
  have hsum : (∑ x ∈ Finset.univ.erase a, if x = a then f x + 1 else f x) = ∑ x ∈ Finset.univ.erase a, f x :=
    fSC fun x hx => by simp [(Finset.mem_erase.mp hx).1]
  rw [← Finset.add_sum_erase Finset.univ (fun x => if x = a then f x + 1 else f x) (@fMU α _ a),
    ← Finset.add_sum_erase Finset.univ f (@fMU α _ a), hsum]; simp; omega
private theorem sumIteAt1 {α : Type} [Fintype α] [DecidableEq α] (f : α → Nat) (a : α) :
    (∑ x : α, if x = a then f a + 1 else f x) = (∑ x : α, f x) + 1 :=
  (fSC fun x _ => by split_ifs with h <;> simp [h]).trans (sumIteAdd1 f a)
private theorem lmCSum {α : Type} (L : List α) (c : ℝ) (f : α → ℝ) :
    (L.map fun x => c * f x).sum = c * (L.map f).sum := by
  induction L with | nil => simp | cons _ _ ih => simp [ih, mul_add]
private theorem nAddM (a b p : Nat) : a * p + b * p = (a + b) * p := (Nat.add_mul a b p).symm
private theorem nAddMA (a b c p : Nat) : a * p + b * p + c * p = (a + b + c) * p := by rw [nAddM, nAddM]
private theorem rOneDivNN (n : Nat) : (0 : ℝ) ≤ 1 / (n : ℝ) := one_div_nonneg.mpr (Nat.cast_nonneg n)
private theorem rNatPos {n : Nat} (hn : 0 < n) : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
private theorem rNatNN (n : Nat) : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
private theorem rP2 : (0 : ℝ) < 2 := by exact_mod_cast (by decide : 0 < 2)
private theorem rP3 : (0 : ℝ) < 3 := by exact_mod_cast (by decide : 0 < 3)
private theorem rP4 : (0 : ℝ) < 4 := by exact_mod_cast (by decide : 0 < 4)
private theorem rInvMulSelf {x : ℝ} (hx : x ≠ 0) : (1 / x) * x = 1 := by rw [one_div, inv_mul_cancel₀ hx]
private theorem rDivSubOne {a b : Nat} (h : a ≤ b) (hb : (b : ℝ) ≠ 0) :
    ((b - a : Nat) : ℝ) / b = 1 - (a : ℝ) / b := by rw [Nat.cast_sub h, sub_div, div_self hb]
/-! ## Section 1: Classical Subcube Min-Depth, `andFn`/`orFn`, & Certificate Composition -/
private theorem mAllAs : ∀ {n : Nat} (x : Asg n), x ∈ allAssignments n
  | 0, x => by rw [show x = fun i => Fin.elim0 i from funext fun i => Fin.elim0 i]; exact mCS
  | n + 1, x => by
      dsimp only [allAssignments]; let f : Asg n := fun j => x j.succ
      have hre : x = fun i => Fin.cases (x 0) f i := funext (Fin.cases rfl fun _ => rfl)
      cases hx0 : x 0 <;> [exact mAL (mMpi ⟨f, mAllAs f, by rw [← hx0]; exact hre.symm⟩);
        exact mAR (mMpi ⟨f, mAllAs f, by rw [← hx0]; exact hre.symm⟩)]
private theorem inSc {n : Nat} (mask val x : Asg n) :
    inSubcube mask val x = true ↔ ∀ j : Fin n, mask j = true → x j = val j := by
  dsimp only [inSubcube]; rw [all_eq_true]; exact ⟨fun h j hj => by
      have hm := h j mR; simp only [hj, Bool.not_true, Bool.false_or, beq_iff_eq] at hm; exact hm,
    fun h j _ => by by_cases hj : mask j = true <;> [simp [hj, h j hj]; simp [Bool.eq_false_iff.mpr hj]]⟩
private theorem constVal?_eq_some_spec_akk {n : Nat} (h : Asg n → Bool) (mask val : Asg n) {b : Bool}
    (hc : constVal? n h mask val = some b) : ∀ x : Asg n, inSubcube mask val x = true → h x = b := fun x hx => by
  have hxmem : x ∈ subcubePts n mask val := mFli ⟨mAllAs x, hx⟩; dsimp only [constVal?] at hc
  split at hc; · cases hc; simp_all [mAlle ‹_› x hxmem]
  · split at hc; · cases hc; exact mAlle ‹_› x hxmem
    · cases hc
private theorem cvWit {n : Nat} (h : Asg n → Bool) (mask val : Asg n) (hnone : constVal? n h mask val = none)
    (b : Bool) : inSubcube mask val (subcubeWitness n h mask val b) = true ∧ h (subcubeWitness n h mask val b) = b := by
  dsimp only [constVal?] at hnone; split at hnone
  · cases hnone
  · next hnf =>
      split at hnone; · cases hnone
      · next hnt =>
          have hex : ∃ x ∈ subcubePts n mask val, (h x == b) = true := by
            cases b <;> by_contra hno <;> [exact hnt (mAlli fun x hx => by
              cases hhx : h x <;> [exact absurd ⟨x, hx, by simp [hhx]⟩ hno; rfl]);
              exact hnf (mAlli fun x hx => by cases hhx : h x <;> [rfl; exact absurd ⟨x, hx, by simp [hhx]⟩ hno])]
          obtain ⟨x0, hx0, hx0b⟩ := hex; cases hopt : (subcubePts n mask val).find? fun x => h x == b with
          | none => exact False.elim (List.find?_eq_none.mp hopt x0 hx0 hx0b)
          | some w =>
            rw [show subcubeWitness n h mask val b = w by dsimp only [subcubeWitness]; rw [hopt]; rfl]
            exact ⟨(mFle (List.mem_of_find?_eq_some hopt)).2, eq_of_beq (by simpa using List.find?_some hopt)⟩
private theorem ufFix {n : Nat} (j : Fin n) (mask : Asg n) (hmj : mask j = false) :
    ∀ (l : List (Fin n)), l.Nodup → j ∈ l →
    (l.filter fun u => !(if u = j then true else mask u)).length + 1 = (l.filter fun u => !mask u).length
  | [], _, h => False.elim (List.not_mem_nil h)
  | u :: us, hnd, hmem => by
      obtain ⟨hu_not, hus_nd⟩ := nodup_cons.mp hnd; rcases mem_cons.mp hmem with rfl | hus
      · have hfilt : (us.filter fun w => !(if w = j then true else mask w)) = us.filter fun w => !mask w :=
          List.filter_congr fun w hw => by have hwj : w ≠ j := fun h => hu_not (h ▸ hw); simp [hwj]
        rw [filter_cons, filter_cons, hfilt]; simp [hmj]
      · have hui : u ≠ j := fun h => hu_not (h ▸ hus); have ih := ufFix j mask hmj us hus_nd hus
        have h1 : (List.filter (fun w => !(if w = j then true else mask w)) (u :: us)).length =
            (if !mask u then 1 else 0) + (List.filter (fun w => !(if w = j then true else mask w)) us).length := by
          rw [filter_cons]; cases hmu : mask u <;> simp [hui, hmu]; omega
        have h2 : (List.filter (fun w => !mask w) (u :: us)).length =
            (if !mask u then 1 else 0) + (List.filter (fun w => !mask w) us).length := by
          rw [filter_cons]; cases hmu : mask u <;> simp [hmu]; omega
        omega
private theorem unfixedCount_fix_akk {n : Nat} (mask : Asg n) (j : Fin n) (hmj : mask j = false) :
    ufC (fun u => if u = j then true else mask u) + 1 = ufC mask :=
  ufFix j mask hmj (finRange n) (nodup_finRange n) mR
private theorem smZ {n : Nat} (h : Asg n → Bool) (fuel : Nat) (mask val : Asg n) {b}
    (hc : constVal? n h mask val = some b) : subcubeMinDT n h fuel mask val = 0 := by
  cases fuel <;> simp [subcubeMinDT, hc]
private theorem fmAcc {α : Type} (f : α → Nat) :
    ∀ (js : List α) (acc : Nat), js.foldl (fun a y => min a (f y)) acc ≤ acc
  | [], _ => Nat.le_refl _ | j :: js, acc => Nat.le_trans (fmAcc f js (min acc (f j))) (min_le_left _ _)
private theorem fmMem {α : Type} (f : α → Nat) :
    ∀ (js : List α) (acc : Nat) (j : α), j ∈ js → js.foldl (fun a y => min a (f y)) acc ≤ f j
  | [], _, _, h => False.elim (List.not_mem_nil h)
  | j0 :: js, acc, j, h =>
      (mem_cons.mp h).elim (fun e => e ▸ Nat.le_trans (fmAcc f js _) (min_le_right _ _)) (fmMem f js (min acc (f j0)) j)
private theorem fmEx {α : Type} (f : α → Nat) : ∀ (js : List α) (acc : Nat),
    js.foldl (fun a y => min a (f y)) acc = acc ∨ ∃ j ∈ js, js.foldl (fun a y => min a (f y)) acc = f j
  | [], _ => Or.inl rfl
  | j0 :: js, acc => by
      dsimp only [List.foldl_cons]; rcases fmEx f js (min acc (f j0)) with hacc | ⟨j, hj, hfeq⟩
      · rw [hacc]; by_cases hcmp : acc ≤ f j0 <;>
          [exact Or.inl (min_eq_left hcmp); exact Or.inr ⟨j0, mCS, min_eq_right (Nat.le_of_not_ge hcmp)⟩]
      · exact Or.inr ⟨j, mem_cons_of_mem j0 hj, hfeq⟩
private theorem smBr {n : Nat} (h : Asg n → Bool) (mask val : Asg n) (hnone : constVal? n h mask val = none)
    (j : Fin n) (hmj : mask j = false) : let mask' := fun u => if u = j then true else mask u
    subcubeMinDT n h (ufC mask) mask val ≤
      1 + max (subcubeMinDT n h (ufC mask') mask' (fun u => if u = j then false else val u))
              (subcubeMinDT n h (ufC mask') mask' (fun u => if u = j then true else val u)) := by
  dsimp only; have hcnt := unfixedCount_fix_akk mask j hmj; set k := ufC (fun u => if u = j then true else mask u)
  rw [show ufC mask = k + 1 by omega]; dsimp only [subcubeMinDT]; rw [show constVal? n h mask val = none from hnone]
  have hjmem : j ∈ (finRange n).filter fun u => !mask u := mFli ⟨mR, by simp [hmj]⟩
  cases hfree : (finRange n).filter fun u => !mask u with
  | nil => rw [hfree] at hjmem; cases hjmem
  | cons j0 js => rw [hfree] at hjmem; exact (mem_cons.mp hjmem).elim (fun e => e ▸ fmAcc _ js _) (fmMem _ js _ j)
private theorem smAch {n : Nat} (h : Asg n → Bool) : ∀ (k : Nat) (mask val : Asg n), ufC mask = k →
    ∃ T : QueryDT n Bool, dtDepth T ≤ subcubeMinDT n h k mask val ∧
    ∀ x : Asg n, inSubcube mask val x = true → T.eval x = h x
  | 0, mask, val, hk => by
      refine ⟨.leaf (h val), Nat.le_refl 0, fun x hx => ?_⟩
      have hnone : ∀ j : Fin n, mask j = true := fun j => by
        by_contra hj; have hlen : 0 < ufC mask :=
          length_pos_of_mem (mFli ⟨@mR n j, by simp [Bool.eq_false_iff.mpr hj]⟩); omega
      rw [funext fun j => (inSc mask val x).mp hx j (hnone j)]; rfl
  | k + 1, mask, val, hk => by
      cases hc : constVal? n h mask val with
      | some b => exact ⟨.leaf b, by rw [smZ h _ mask val hc]; exact Nat.zero_le _,
          fun x hx => (constVal?_eq_some_spec_akk h mask val hc x hx).symm⟩
      | none =>
          let free := (finRange n).filter fun j => !mask j
          cases hfree : free with
          | nil => have : ufC mask = 0 := (by change free.length = 0; rw [hfree]; rfl); exact False.elim (by omega)
          | cons j0 js =>
              let step (j : Fin n) : Nat := let mask' := fun u => if u = j then true else mask u
                1 + max (subcubeMinDT n h k mask' (fun u => if u = j then false else val u))
                        (subcubeMinDT n h k mask' (fun u => if u = j then true else val u))
              have hsub_eq : subcubeMinDT n h (k + 1) mask val =
                  js.foldl (fun acc j => min acc (step j)) (step j0) := by
                dsimp only [subcubeMinDT]; rw [show constVal? n h mask val = none from hc]
                change (match free with | [] => 0 | j0' :: js' => js'.foldl _ (step j0')) = _; rw [hfree]
              obtain ⟨j, hjmem, hj_eq⟩ : ∃ j ∈ j0 :: js, subcubeMinDT n h (k + 1) mask val = step j :=
                (fmEx step js (step j0)).elim (fun hacc => ⟨j0, mCS, hsub_eq.trans hacc⟩)
                  fun ⟨j, hj, hfeq⟩ => ⟨j, mem_cons_of_mem j0 hj, hsub_eq.trans hfeq⟩
              have hmj : mask j = false := by have := (mFle (hfree ▸ hjmem)).2; simp at this; exact this
              let mask' : Asg n := fun u => if u = j then true else mask u
              have hk' : ufC mask' = k := by have hfix := unfixedCount_fix_akk mask j hmj; dsimp only [mask']; omega
              obtain ⟨tF, hFdep, hFev⟩ := smAch h k mask' (fun u => if u = j then false else val u) hk'
              obtain ⟨tT, hTdep, hTev⟩ := smAch h k mask' (fun u => if u = j then true else val u) hk'
              refine ⟨.branch j fun b => if b then tT else tF, by
                  rw [hj_eq]; dsimp only [step, dtDepth]; simp only [Bool.false_eq_true, ↓reduceIte]
                  dsimp only [mask'] at hFdep hTdep; omega, fun x hx => ?_⟩
              dsimp only [QueryTFNP.QueryDT.eval]
              have hsub : inSubcube mask' (fun u => if u = j then x j else val u) x = true :=
                (inSc _ _ _).mpr fun u hu => by
                  by_cases huj : u = j; · subst huj; simp
                  · simp only [mask', huj, ↓reduceIte] at hu ⊢; exact (inSc mask val x).mp hx u hu
              cases hxj : x j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
                [exact hFev x (by simpa [hxj] using hsub); exact hTev x (by simpa [hxj] using hsub)]
/-- Equivalence: `d ≤ subcubeMinDT n h (unfixedCount ...) ...` iff every `QueryDT` computing `h`
has depth at least `d`. -/
theorem le_subcubeMinDT_iff {n : Nat} {h : Assignment n → Bool} (d : Nat) :
    d ≤ subcubeMinDT n h (unfixedCount (fun _ : Fin n => false)) (fun _ => false) (fun _ => false) ↔
    ∀ T : QueryDT n Bool, dtComputeFn T h → d ≤ dtDepth T := ⟨
  fun hd T hT => Nat.le_trans hd (subcubeMinDT_le_dtDepth T (fun _ => false) (fun _ => false) fun x _ => hT x),
  fun hall => let ⟨Topt, hdep, hev⟩ := smAch h _ (fun _ => false) (fun _ => false) rfl
    Nat.le_trans (hall Topt fun x => hev x ((inSc _ _ _).mpr fun _ hc => by cases hc)) hdep⟩
/-- **General Decision-Tree Multiplicativity (`dtDepth_blockCompose_lb_exact`):**
If every tree computing `h` has depth `≥ dh` and every tree computing `g` has depth `≥ dg` (`0 < n`),
then every decision tree computing `blockComposeFn g h` has depth `≥ dg * dh`. -/
theorem dtDepth_blockCompose_lb_exact {k n dg dh : Nat} (hn : 0 < n) (g : Assignment k → Bool)
    (h : Assignment n → Bool) (hdg : ∀ Tg : QueryDT k Bool, dtComputeFn Tg g → dg ≤ dtDepth Tg)
    (hdh : ∀ Th : QueryDT n Bool, dtComputeFn Th h → dh ≤ dtDepth Th)
    (T : QueryDT (k * n) Bool) (hT : dtComputeFn T (blockComposeFn g h)) : dg * dh ≤ dtDepth T := by
  obtain ⟨Tg, hTg_comp, hmul⟩ := dtDepth_blockCompose_lb hn g h ((le_subcubeMinDT_iff dh).mpr hdh) T hT
  exact Nat.le_trans (mlR dh (hdg Tg hTg_comp)) (by simpa [Nat.mul_comm] using hmul)
/-- The `n`-bit Boolean conjunction `AND_n(z) = ⋀_{i < n} z_i`. -/
def andFn (n : Nat) (z : Assignment n) : Bool := (finRange n).all z
/-- The `n`-bit Boolean disjunction `OR_n(z) = ⋁_{i < n} z_i`. -/
def orFn (n : Nat) (z : Assignment n) : Bool := (finRange n).any z
private theorem cfLB (n : Nat) (f : Asg n → Bool) (b : Bool) (hbase : f (fun _ => b) = b)
    (hflip : ∀ j : Fin n, f (fun u => if u = j then !b else b) = !b) (T : QueryDT n Bool) (hT : dtComputeFn T f) :
    n ≤ dtDepth T := by
  let allB : Asg n := fun _ => b; have hv := queriedVars_length_le_dtDepth T allB; by_contra hlt
  have hex : ∃ j : Fin n, j ∉ queriedVars T allB := by
    by_contra hnone; push Not at hnone; have hcard := (card_le_card (s := Finset.univ)
      (t := (queriedVars T allB).toFinset) fun x _ => mem_toFinset.mpr (hnone x)).trans (toFinset_card_le _)
    simp at hcard; omega
  obtain ⟨j, hj⟩ := hex; let flipped : Asg n := fun u => if u = j then !b else b
  have heq := (queriedVars_and_eval_eq_of_agree T allB flipped fun i hi => by
    simp [flipped, allB, show i ≠ j from fun h => hj (h ▸ hi)]).2
  rw [hT allB, hbase, hT flipped, hflip j] at heq; cases b <;> cases heq
/-- Sensitivity lower bound for `andFn n`: every decision tree computing `andFn n` has depth `≥ n`. -/
theorem andFn_dt_lb (n : Nat) (T : QueryDT n Bool) (hT : dtComputeFn T (andFn n)) : n ≤ dtDepth T :=
  cfLB n (andFn n) true (mAlli fun _ _ => rfl) (fun j => all_eq_false.mpr ⟨j, mR, by simp⟩) T hT
/-- Sensitivity lower bound for `orFn n`: every decision tree computing `orFn n` has depth `≥ n`. -/
theorem orFn_dt_lb (n : Nat) (T : QueryDT n Bool) (hT : dtComputeFn T (orFn n)) : n ≤ dtDepth T :=
  cfLB n (orFn n) false (List.any_eq_false.mpr fun _ _ => by simp) (fun j => List.any_eq_true.mpr ⟨j, mR, by simp⟩) T hT
/-- Constructive single-variable `Subcube` fixing only coordinate `i` to `b` with value `val`. -/
def unitSubcube (n : Nat) (i : Fin n) (b val : Bool) : Subcube n Bool :=
  { fixed := [i], fixed_nodup := by simp, assign := fun _ => b, val := val }
/-- Constructive full-coordinate `Subcube` fixing all `n` coordinates to `b` with value `val`. -/
def constAssignSubcube (n : Nat) (b val : Bool) : Subcube n Bool :=
  { fixed := finRange n, fixed_nodup := nodup_finRange n, assign := fun _ => b, val := val }
/-- `unitSubcube n i b val` accepts `z` iff `z i = b`. -/
@[simp] theorem unitSubcube_mem_iff {n : Nat} (i : Fin n) (b val : Bool) (z : Assignment n) :
    (unitSubcube n i b val).mem z = true ↔ z i = b := by simp [Subcube.mem, unitSubcube]
/-- `constAssignSubcube n b val` accepts `z` iff `∀ i, z i = b`. -/
@[simp] theorem constAssignSubcube_mem_iff {n : Nat} (b val : Bool) (z : Assignment n) :
    (constAssignSubcube n b val).mem z = true ↔ ∀ i : Fin n, z i = b := by simp [Subcube.mem, constAssignSubcube]
/-- Prefix-disjoint subcube fixing coordinates `0 .. k` to `prefBit` on `< k` and `hitBit` at `k`. -/
def prefixHitSubcube (n : Nat) (k : Fin n) (prefBit hitBit val : Bool) : Subcube n Bool :=
  { fixed := (finRange n).filter fun i => decide (i.val ≤ k.val), fixed_nodup := (nodup_finRange n).filter _,
    assign := fun i => if i = k then hitBit else prefBit, val := val }
private theorem prefixHitSubcube_mem_iff {n : Nat} (k : Fin n) (prefBit hitBit val : Bool) (z : Asg n) :
    (prefixHitSubcube n k prefBit hitBit val).mem z = true ↔ (∀ i : Fin n,
      i.val < k.val → z i = prefBit) ∧ z k = hitBit := by
  simp only [Subcube.mem, prefixHitSubcube, all_eq_true, mem_filter, mR, true_and, decide_eq_true_eq, beq_iff_eq]
  exact ⟨fun h => ⟨fun i hi => by simpa [show i ≠ k from fun he => by subst he; omega] using h i (Nat.le_of_lt hi),
    by simpa using h k (Nat.le_refl k.val)⟩, fun ⟨hp, hk⟩ i hi => by
      by_cases hik : i = k <;> [subst hik; simp only [hik, ↓reduceIte]] <;> [simp [hk]; exact hp i (by omega)]⟩
private theorem cubes_filter_length_eq_one {N : Nat} (z : Asg N) :
    ∀ (L : List (SC N Bool)) (k : Nat) (hk : k < L.length), (L[k]'hk).mem z = true → (∀ i j (hi : i < L.length)
      (hj : j < L.length), i ≠ j → (L[i]'hi).mem z = true → (L[j]'hj).mem z = false) → (L.filter fun c =>
        c.mem z).length = 1
  | [], _, hk, _, _ => False.elim (Nat.not_lt_zero _ hk)
  | a :: as, k, hk, hm, hdisj => by
      rw [filter_cons]; cases k with
      | zero =>
          have hnil : as.filter (fun c => c.mem z) = [] := filter_eq_nil_iff.mpr fun c hc => by
            obtain ⟨j, hj, rfl⟩ := mem_iff_getElem.mp hc
            simpa using hdisj 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (Nat.zero_ne_add_one j) hm
          change a.mem z = true at hm; rw [hm, hnil]; rfl
      | succ k' =>
          have haf : a.mem z = false := hdisj (k' + 1) 0 (Nat.succ_lt_succ (Nat.lt_of_succ_lt_succ hk))
            (Nat.zero_lt_succ _) (Nat.succ_ne_zero k') hm; simp only [haf, Bool.false_eq_true, ↓reduceIte]
          exact cubes_filter_length_eq_one z as k' (Nat.lt_of_succ_lt_succ hk) hm fun i j hi hj hij =>
            hdisj (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega)
private def scWV {n : Nat} {α : Type} (c : SC n α) (v : α) : SC n α := ⟨c.fixed, c.fixed_nodup, c.assign, v⟩
/-- Merge `0`- and `1`-`UnambigSubcubePartition`s into a two-sided `SubcubePartition`. -/
def SubcubePartition.ofZeroOne {n : Nat} {f : Assignment n → Bool}
    (P0 : UnambigSubcubePartition f false) (P1 : UnambigSubcubePartition f true) : SubcubePartition f where
  cubes := (P0.cubes.map fun c => scWV c false) ++ (P1.cubes.map fun c => scWV c true)
  unique z := by
    rw [filter_append, length_append]
    have hml : ∀ (b : Bool) (L : List (Subcube n Bool)),
        ((L.map fun c => scWV c b).filter fun c => c.mem z).length = (L.filter fun c => c.mem z).length := fun b L => by
      induction L with | nil => rfl | cons a _ ih =>
        rw [map_cons, filter_cons, filter_cons, show (scWV a b).mem z = a.mem z from rfl]
        by_cases ha : a.mem z = true <;> simp [ha, ih]
    have h1 : ∀ b (P : UnambigSubcubePartition f b), f z = b →
        ((P.cubes.map fun c => scWV c b).filter fun c => c.mem z).length = 1 := fun b P hfb => by
      obtain ⟨c0, hc0, hc0m⟩ := P.covers z hfb; obtain ⟨i0, hi0, hget0⟩ := mem_iff_getElem.mp hc0
      rw [hml]; exact cubes_filter_length_eq_one z P.cubes i0 hi0 (by simpa [hget0] using hc0m) (P.disjoint · · · · · z)
    have h0 : ∀ b (P : UnambigSubcubePartition f b), f z = !b →
        ((P.cubes.map fun c => scWV c b).filter fun c => c.mem z).length = 0 := fun b P hne => by
      rw [List.length_eq_zero_iff, filter_eq_nil_iff]; intro c hc hcm; obtain ⟨c0, hc0, rfl⟩ := mMpe hc
      have hfm := P.mono c0 hc0 z hcm; cases b <;> simp [hfm] at hne
    cases hfz : f z <;> [rw [h1 false P0 hfz, h0 true P1 hfz]; rw [h0 false P0 hfz, h1 true P1 hfz]]
  monochromatic c hc z hz := by
    rcases mApe hc with h0 | h1 <;> obtain ⟨c0, hc0, rfl⟩ := mMpe ‹_› <;>
      [exact P0.mono c0 hc0 z hz; exact P1.mono c0 hc0 z hz]
private theorem fmMapLen {α β γ : Type} (L : List α) (B : List β) (g : α → β → γ) :
    (L.flatMap fun x => B.map fun y => g x y).length = L.length * B.length := by
  induction L with | nil => simp | cons _ _ ih =>
    rw [flatMap_cons, length_append, length_map, ih, length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
private def dlp {α : Type} : (k : Nat) → (Fin k → List α) → List (Fin k → α)
  | 0, _ => [fun i => Fin.elim0 i]
  | k + 1, xs => (xs 0).flatMap fun x => (dlp k (fun i => xs i.succ)).map fun f => Fin.cases x f
private theorem mem_dlp {α : Type} : ∀ {k : Nat} (xs : Fin k → List α) (f : Fin k → α),
    f ∈ dlp k xs ↔ ∀ i : Fin k, f i ∈ xs i
  | 0, _, _ => ⟨fun _ i => Fin.elim0 i, fun _ => mem_singleton.mpr (funext fun i => Fin.elim0 i)⟩
  | _ + 1, _, f => by
      dsimp only [dlp]; rw [mem_flatMap]; refine ⟨fun ⟨x, hx, hmap⟩ => by
        obtain ⟨g, hg, rfl⟩ := mMpe hmap; exact Fin.cases (by simpa using hx) ((mem_dlp _ g).mp hg),
        fun hf => ⟨f 0, hf 0, mMpi ⟨fun j => f j.succ, (mem_dlp _ _).mpr fun j =>
          hf j.succ, funext (Fin.cases rfl fun _ => rfl)⟩⟩⟩
private theorem dlpLen {α : Type} : ∀ (k : Nat) (xs : Fin k → List α) (M : Nat),
    (∀ i : Fin k, (xs i).length ≤ M) → (dlp k xs).length ≤ M ^ k
  | 0, _, _, _ => by simp [dlp]
  | k + 1, xs, M, hM => by
      dsimp only [dlp]; rw [fmMapLen, Nat.pow_succ, Nat.mul_comm (M ^ k) M]
      exact Nat.mul_le_mul (hM 0) (dlpLen k (fun i => xs i.succ) M fun i => hM i.succ)
private def sorA {N : Nat} (val : Bool) : List (Fin N × Bool) → (seen : List (Fin N)) → seen.Nodup → Asg N →
    Option (SC N Bool)
  | [], seen, hnd, assign => some ⟨seen, hnd, assign, val⟩
  | (p, b) :: rest, seen, hnd, assign => if hp : p ∈ seen then
      if assign p == b then sorA val rest seen hnd assign else none
    else sorA val rest (p :: seen) (nodup_cons.mpr ⟨hp, hnd⟩) (fun u => if u = p then b else assign u)
/-- Build a deduplicated `Subcube N Bool` from a requirement list `(coord, bit)`. -/
def subcubeOfReqs {N : Nat} (val : Bool) (reqs : List (Fin N × Bool)) : Option (Subcube N Bool) :=
    sorA val reqs [] List.nodup_nil (fun _ => false)
private theorem sorAL {N : Nat} (val : Bool) : ∀ (reqs : List (Fin N × Bool)) (seen : List (Fin N))
    (hnd : seen.Nodup) (assign : Asg N) (c : SC N Bool),
    sorA val reqs seen hnd assign = some c → c.fixed.length ≤ seen.length + reqs.length
  | [], seen, _, _, c, h => by simp only [sorA, Option.some.injEq] at h; subst h; simp
  | (p, b) :: rest, seen, hnd, assign, c, h => by
      dsimp only [sorA] at h; by_cases hp : p ∈ seen
      · simp only [hp, ↓reduceDIte] at h; split at h
        · have := sorAL val rest seen hnd assign c h; simp only [length_cons]; omega
        · cases h
      · simp only [hp, ↓reduceDIte] at h; have := sorAL val rest (p :: seen) (nodup_cons.mpr ⟨hp, hnd⟩) _ c h
        simp only [length_cons] at this ⊢; omega
private theorem sorAM {N : Nat} (val : Bool) (z : Asg N) : ∀ (reqs : List (Fin N × Bool)) (seen : List (Fin N))
    (hnd : seen.Nodup) (assign : Asg N) (c : SC N Bool),
    sorA val reqs seen hnd assign = some c → (c.mem z = true ↔ (∀ u ∈ seen, z u = assign u) ∧ ∀ p ∈ reqs, z p.1 = p.2)
  | [], seen, _, _, c, h => by simp only [sorA, Option.some.injEq] at h; subst h; simp [Subcube.mem]
  | (p, b) :: rest, seen, hnd, assign, c, h => by
      dsimp only [sorA] at h; by_cases hp : p ∈ seen
      · simp only [hp, ↓reduceDIte] at h
        cases heq : assign p == b <;> simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
        · cases h
        · rw [sorAM val z rest seen hnd assign c h]; have hpb := eq_of_beq heq
          exact ⟨fun ⟨hs, hr⟩ => ⟨hs, fun q hq => (mem_cons.mp hq).elim (fun e => e ▸ (hs p hp).trans hpb) (hr q)⟩,
            fun ⟨hs, hr⟩ => ⟨hs, fun q hq => hr q (mem_cons_of_mem _ hq)⟩⟩
      · simp only [hp, ↓reduceDIte] at h
        rw [sorAM val z rest (p :: seen) (nodup_cons.mpr ⟨hp, hnd⟩) (fun u => if u = p then b else assign u) c h]
        have hne : ∀ u ∈ seen, u ≠ p := fun u hu e => hp (e ▸ hu)
        exact ⟨fun ⟨hs, hr⟩ => ⟨fun u hu => by simpa [hne u hu] using hs u (mem_cons_of_mem p hu),
            fun q hq => (mem_cons.mp hq).elim (fun e => e ▸ by simpa using hs p mCS) (hr q)⟩,
          fun ⟨hs, hr⟩ => ⟨fun u hu => (mem_cons.mp hu).elim (fun e => by subst e; simpa using hr _ mCS)
            (fun h' => by simp [hne u h', hs u h']), fun q hq => hr q (mem_cons_of_mem _ hq)⟩⟩
private theorem sorAC {N : Nat} (val : Bool) (z : Asg N) : ∀ (reqs : List (Fin N × Bool)) (seen : List (Fin N))
    (hnd : seen.Nodup) (assign : Asg N), (∀ u ∈ seen, z u = assign u) → (∀ p ∈ reqs, z p.1 = p.2) →
    ∃ c : SC N Bool, sorA val reqs seen hnd assign = some c ∧ c.mem z = true
  | [], seen, hnd, assign, hs, _ => ⟨⟨seen, hnd, assign, val⟩, rfl, mAlli fun u hu => beq_iff_eq.mpr (hs u hu)⟩
  | (p, b) :: rest, seen, hnd, assign, hs, hr => by
      have hpz := hr (p, b) mCS; have hr' : ∀ q ∈ rest, z q.1 = q.2 := fun q hq => hr q (mem_cons_of_mem _ hq)
      dsimp only [sorA]; by_cases hp : p ∈ seen
      · simp only [hp, ↓reduceDIte, beq_iff_eq.mpr ((hs p hp).symm.trans hpz), ↓reduceIte]
        exact sorAC val z rest seen hnd assign hs hr'
      · simp only [hp, ↓reduceDIte]
        exact sorAC val z rest (p :: seen) (nodup_cons.mpr ⟨hp, hnd⟩) (fun u => if u = p then b else assign u)
          (fun u hu => (mem_cons.mp hu).elim (fun e => by subst e; simpa using hpz)
            fun hrest => by simp [show u ≠ p from fun e => hp (e ▸ hrest), hs u hrest]) hr'
private theorem sorLen {N : Nat} {val : Bool} {reqs : List (Fin N × Bool)} {c : SC N Bool}
    (h : subcubeOfReqs val reqs = some c) : c.fixed.length ≤ reqs.length := by
  simpa using sorAL val reqs [] List.nodup_nil (fun _ => false) c h
private theorem sorMem {N : Nat} {val : Bool} {reqs : List (Fin N × Bool)} {c : SC N Bool}
    (h : subcubeOfReqs val reqs = some c) (z : Asg N) : c.mem z = true ↔ ∀ p ∈ reqs, z p.1 = p.2 := by
  rw [sorAM val z reqs [] List.nodup_nil (fun _ => false) c h]; simp
private theorem sorComp {N : Nat} (val : Bool) (reqs : List (Fin N × Bool)) (z : Asg N)
    (hz : ∀ p ∈ reqs, z p.1 = p.2) : ∃ c : SC N Bool, subcubeOfReqs val reqs = some c ∧ c.mem z = true :=
  sorAC val z reqs [] List.nodup_nil (fun _ => false) (fun _ h => False.elim (List.not_mem_nil h)) hz
/-- Asymmetric certificate-complexity and subcube-partition bounds for `f : Assignment N → Bool`:
`0 < N`, `D(f) ≥ dtLB`, `0`/`1`-covers of codimension `≤ c0, c1` and size `≤ 2^w0, 2^w1`, and
`0`/`1`-unambiguous subcube partitions of codimension `≤ u0, u1`. -/
structure QueryProfile {N : Nat} (f : Assignment N → Bool) (dtLB u0 u1 c0 c1 w0 w1 : Nat) where
  npos : 0 < N
  dt_lb : ∀ T : QueryDT N Bool, dtComputeFn T f → dtLB ≤ dtDepth T
  cov0 : SubcubeCover f false
  cov1 : SubcubeCover f true
  cov0_codim : ∀ c ∈ cov0.cubes, c.fixed.length ≤ c0
  cov1_codim : ∀ c ∈ cov1.cubes, c.fixed.length ≤ c1
  cov0_len : cov0.cubes.length ≤ 2 ^ w0
  cov1_len : cov1.cubes.length ≤ 2 ^ w1
  part0 : UnambigSubcubePartition f false
  part1 : UnambigSubcubePartition f true
  part0_codim : ∀ c ∈ part0.cubes, c.fixed.length ≤ u0
  part1_codim : ∀ c ∈ part1.cubes, c.fixed.length ≤ u1
/-- Extract a two-sided `SubcubePartition f` of codimension `≤ max u0 u1` from a `QueryProfile`. -/
def QueryProfile.subcubePartition {N dtLB u0 u1 c0 c1 w0 w1 : Nat} {f : Assignment N → Bool}
    (P : QueryProfile f dtLB u0 u1 c0 c1 w0 w1) :
    { Q : SubcubePartition f // ∀ c ∈ Q.cubes, c.fixed.length ≤ max u0 u1 } :=
  ⟨SubcubePartition.ofZeroOne P.part0 P.part1, fun c hc => by
    rcases mApe hc with h0 | h1 <;> obtain ⟨c', hc', rfl⟩ := mMpe ‹_› <;>
      [exact Nat.le_trans (P.part0_codim c' hc') (Nat.le_max_left _ _);
        exact Nat.le_trans (P.part1_codim c' hc') (Nat.le_max_right _ _)]⟩
private def andFnP0 (n : Nat) : UnambigSubcubePartition (andFn n) false where
  cubes := (finRange n).map fun k => prefixHitSubcube n k true false false
  mono _ hc z hz := by
    obtain ⟨k, _, rfl⟩ := mMpe hc
    exact all_eq_false.mpr ⟨k, mR, by simp [((prefixHitSubcube_mem_iff k true false false z).mp hz).2]⟩
  covers z hz := by
    obtain ⟨k, hk⟩ := all_eq_false.mp hz
    obtain ⟨k0, hk0, hpref⟩ := firstTrueFin (fun k : Fin n => decide (z k = false)) (by simpa using hk.2)
    exact ⟨prefixHitSubcube n k0 true false false, mMpi ⟨k0, mR, rfl⟩,
      (prefixHitSubcube_mem_iff k0 true false false z).mpr ⟨fun i hi => by
        by_contra hf; have := hpref ⟨i.val, hi⟩; simp [ltFin, Bool.eq_false_iff.mpr hf] at this, of_decide_eq_true hk0⟩⟩
  disjoint i j hi hj hij z hm := by
    simp only [length_map, length_finRange] at hi hj; simp only [getElem_map, getElem_finRange] at hm ⊢
    rw [prefixHitSubcube_mem_iff] at hm; by_contra hmt
    have hm2 := (prefixHitSubcube_mem_iff ⟨j, hj⟩ true false false z).mp (Bool.eq_true_of_not_eq_false hmt)
    rcases lt_or_gt_of_ne hij with hlt | hgt <;> [have h1 := hm2.1 ⟨i, hi⟩ hlt; have h1 := hm.1 ⟨j, hj⟩ hgt] <;>
      [have h0 := hm.2; have h0 := hm2.2] <;> simp [h1] at h0
/-- Concrete `QueryProfile` for `andFn n` (`1 ≤ n`): `D ≥ n`, `C₀ = 1`,
`C₁ = n`, `UC₀ = UC₁ = n`, `w₀ = ⌈log₂ n⌉`, `w₁ = 0`. -/
def andFnProfile (n : Nat) (hn : 1 ≤ n) : QueryProfile (andFn n) n n n 1 n (Nat.clog 2 n) 0 :=
  let p1 : UnambigSubcubePartition (andFn n) true :=
    { cubes := [constAssignSubcube n true true], mono := fun _ hc z hz => by
        rcases mSge hc with rfl; exact mAlli fun i _ => (constAssignSubcube_mem_iff true true z).mp hz i
      covers := fun z hz => ⟨constAssignSubcube n true true, mCS,
        (constAssignSubcube_mem_iff true true z).mpr fun i => mAlle hz i mR⟩
      disjoint := fun i j hi hj _ _ _ => by simp at hi hj; omega }
  { npos := hn, dt_lb := andFn_dt_lb n, cov1 := p1.toSubcubeCover, part1 := p1, part0 := andFnP0 n
    cov0 := { cubes := (finRange n).map fun i => unitSubcube n i false false
              mono := fun _ hc z hz => by obtain ⟨i, _, rfl⟩ := mMpe hc; exact all_eq_false.mpr ⟨i, mR, by
                simp [(unitSubcube_mem_iff i false false z).mp hz]⟩
              covers := fun z hz => by obtain ⟨i, _, hzi⟩ := all_eq_false.mp hz; exact ⟨unitSubcube n i false false,
                mMpi ⟨i, mR, rfl⟩, (unitSubcube_mem_iff i false false z).mpr (by simpa using hzi)⟩ }
    cov0_codim := fun _ hc => by obtain ⟨i, _, rfl⟩ := mMpe hc; simp [unitSubcube]
    cov1_codim := fun _ hc => by rcases mSge hc with rfl; simp [constAssignSubcube]
    cov0_len := by simp only [length_map, length_finRange]; exact Nat.le_pow_clog (by decide : 1 < 2) n
    cov1_len := by simp [p1]
    part0_codim := fun _ hc => by obtain ⟨k, _, rfl⟩ := mMpe hc; exact (length_filter_le _ _).trans (by simp)
    part1_codim := fun _ hc => by rcases mSge hc with rfl; simp [constAssignSubcube] }
private theorem fmLenLe {α β : Type} (f : α → List β) (L : List α) (M : Nat) (hM : ∀ x ∈ L, (f x).length ≤ M) :
    (L.flatMap f).length ≤ L.length * M := by
  induction L with | nil => simp | cons x xs ih =>
    rw [flatMap_cons, length_append, length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact adL (ih fun y hy => hM y (mem_cons_of_mem x hy)) (hM x mCS)
private theorem ndSigmaFM {α : Type} {β : α → Type} (A : List α) (hA : A.Nodup) (B : (a : α) → List (β a))
    (hB : ∀ a, (B a).Nodup) : (A.flatMap fun a => (B a).map fun b => (⟨a, b⟩ : Σ a, β a)).Nodup := by
  refine nodup_flatMap.mpr ⟨fun a _ => (hB a).map (fun _ _ h => eq_of_heq (Sigma.ext_iff.mp h).2), ?_⟩
  rw [pairwise_iff_getElem]; intro i j hi hj hij _ h1 h2; obtain ⟨_, _, he1⟩ := mMpe h1; obtain ⟨_, _, he2⟩ := mMpe h2
  exact (pairwise_iff_getElem.mp hA) i j hi hj hij (Sigma.ext_iff.mp (he1.trans he2.symm)).1
private theorem ndProdFM {α β : Type} (A : List α) (hA : A.Nodup) (B : α → List β) (hB : ∀ a, (B a).Nodup) :
    (A.flatMap fun a => (B a).map fun b => (a, b)).Nodup := by
  refine nodup_flatMap.mpr ⟨fun a _ => (hB a).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  rw [pairwise_iff_getElem]; intro i j hi hj hij _ h1 h2; obtain ⟨_, _, he1⟩ := mMpe h1; obtain ⟨_, _, he2⟩ := mMpe h2
  exact (pairwise_iff_getElem.mp hA) i j hi hj hij (Prod.mk.inj (he1.trans he2.symm)).1
private def blkR {k n : Nat} (cs : Fin k → SC n Bool) : List (Fin (k * n) × Bool) :=
  (finRange k).flatMap fun i => (cs i).fixed.map fun j => (blockIdx i j, (cs i).assign j)
private theorem blkLen {k n c : Nat} (cs : Fin k → SC n Bool) (hc : ∀ i : Fin k, (cs i).fixed.length ≤ c) :
    (blkR cs).length ≤ k * c := (fmLenLe (fun i => (cs i).fixed.map fun j => (blockIdx i j, (cs i).assign j))
  (finRange k) c fun i _ => by rw [length_map]; exact hc i).trans (by simp)
private theorem blkMem {k n : Nat} (_hn : 0 < n) (cs : Fin k → SC n Bool) (z : Asg (k * n)) :
    (∀ p ∈ blkR cs, z p.1 = p.2) ↔ ∀ i : Fin k, (cs i).mem (fun j => z (blockIdx i j)) = true := by
  dsimp only [blkR]
  exact ⟨fun h i => (mAlli fun j hj => beq_iff_eq.mpr (h _ (mFMi ⟨i, mR, mMpi ⟨j, hj, rfl⟩⟩))),
    fun h p hp => by obtain ⟨i, _, hm⟩ := mFMe hp; obtain ⟨j, hj, rfl⟩ := mMpe hm; exact eq_of_beq (mAlle (h i) j hj)⟩
private theorem lfmDisjRaw {α : Type} {N : Nat} (f : α → Option (SC N Bool)) :
    ∀ (L : List α) {M : List (SC N Bool)}, M = L.filterMap f → L.Nodup →
      (∀ a ∈ L, ∀ a' ∈ L, a ≠ a' → ∀ c c', f a = some c → f a' = some c' → ∀ z, c.mem z = true → c'.mem z = false) →
      ∀ (i j : Nat) (c₁ c₂ : SC N Bool), M[i]? = some c₁ → M[j]? = some c₂ → i ≠ j → ∀ z,
        c₁.mem z = true → c₂.mem z = false
  | [], _, hM, _, _, _, _, _, _, hi, _, _, _, _ => by subst hM; simp at hi
  | a :: as, M, hM, hnd, hdisj, i, j, c₁, c₂, hi, hj, hij, z, hmz => by
      obtain ⟨ha_not, has_nd⟩ := nodup_cons.mp hnd
      have ih := lfmDisjRaw f as rfl has_nd fun x hx y hy => hdisj x (mem_cons_of_mem a hx) y (mem_cons_of_mem a hy)
      cases hfa : f a with
      | none =>
        rw [show M = as.filterMap f by rw [hM, List.filterMap_cons, hfa]] at hi hj; exact ih i j c₁ c₂ hi hj hij z hmz
      | some c0 =>
          rw [show M = c0 :: as.filterMap f by rw [hM, List.filterMap_cons, hfa]] at hi hj; cases i <;> cases j
          · exact absurd rfl hij
          · next j' =>
            simp only [getElem?_cons_zero, Option.some.injEq] at hi; simp only [getElem?_cons_succ] at hj; subst hi
            obtain ⟨a', ha', hfa'⟩ := mFmpe (mem_of_getElem? hj)
            exact hdisj a mCS a' (mem_cons_of_mem a ha') (fun h => ha_not (h ▸ ha')) c0 c₂ hfa hfa' z hmz
          · next i' =>
            simp only [getElem?_cons_succ] at hi; simp only [getElem?_cons_zero, Option.some.injEq] at hj; subst hj
            obtain ⟨a', ha', hfa'⟩ := mFmpe (mem_of_getElem? hi); by_contra hmt
            have hf := hdisj a mCS a' (mem_cons_of_mem a ha') (fun h => ha_not (h ▸ ha')) c0 c₁ hfa hfa' z
              (Bool.eq_true_of_not_eq_false hmt)
            rw [hmz] at hf; cases hf
          · next i' j' => simp only [getElem?_cons_succ] at hi hj; exact ih i' j' c₁ c₂ hi hj (by omega) z hmz
private theorem lfmDisj {α : Type} {N : Nat} (f : α → Option (SC N Bool))
    (L : List α) (M : List (SC N Bool)) (hM : M = L.filterMap f) (hnd : L.Nodup)
    (hdisj : ∀ a ∈ L, ∀ a' ∈ L, a ≠ a' → ∀ c c',
    f a = some c → f a' = some c' → ∀ z, c.mem z = true → c'.mem z = false) : ∀ (i j : Nat) (hi : i < M.length)
    (hj : j < M.length), i ≠ j → ∀ z, (M[i]'hi).mem z = true → (M[j]'hj).mem z = false :=
  fun i j hi hj => lfmDisjRaw f L hM hnd hdisj i j _ _ (getElem?_eq_getElem hi) (getElem?_eq_getElem hj)
private def lfp {k : Nat} (xs : Fin k → Nat) : List (∀ i : Fin k, Fin (xs i)) := match k with
  | 0 => [fun i => Fin.elim0 i]
  | _ + 1 => (finRange (xs 0)).flatMap fun x => (lfp (fun i => xs i.succ)).map fun g => Fin.cases x g
private theorem mem_lfp : ∀ {k : Nat} (xs : Fin k → Nat) (f : ∀ i : Fin k, Fin (xs i)), f ∈ lfp xs
  | 0, _, _ => mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | _ + 1, _, f => mFMi ⟨f 0, mR, mMpi ⟨fun j => f j.succ, mem_lfp _ _, funext (Fin.cases rfl fun _ => rfl)⟩⟩
private theorem lfpNd : ∀ {k : Nat} (xs : Fin k → Nat), (lfp xs).Nodup
  | 0, _ => by simp [lfp]
  | _ + 1, xs => by
      dsimp only [lfp]; refine nodup_flatMap.mpr ⟨fun _ _ =>
        (lfpNd (fun i => xs i.succ)).map fun f g h => funext fun i => by simpa using congrFun h i.succ, ?_⟩
      rw [pairwise_iff_getElem]; intro a b _ _ hab f hf1 hf2
      obtain ⟨_, _, rfl⟩ := mMpe hf1; obtain ⟨_, _, heq⟩ := mMpe hf2; have h0 := congrArg Fin.val (congrFun heq 0)
      simp only [Fin.cases_zero, getElem_finRange, Fin.val_cast] at h0; omega
private def allCov {k N : Nat} (hn : 0 < N) {f : Asg N → Bool} {tv : Bool} (gate : Asg k → Bool) (hg : ∀ v : Asg k,
    gate v = tv ↔ ∀ i : Fin k, v i = tv) (cov : SCC f tv) : SCC (blockComposeFn gate f) tv where
  cubes := (dlp k fun _ => cov.cubes).filterMap fun cs => subcubeOfReqs tv (blkR cs)
  mono c hc z hz := by
    obtain ⟨cs, hcs, hreq⟩ := mFmpe hc; exact (hg _).mpr fun i =>
      cov.mono (cs i) ((mem_dlp _ cs).mp hcs i) _ ((blkMem hn cs z).mp ((sorMem hreq z).mp hz) i)
  covers z hz := by
    choose cs hcs hcm using fun i => cov.covers _ ((hg _).mp hz i)
    obtain ⟨rc, hreq, hrcm⟩ := sorComp tv (blkR cs) z ((blkMem hn cs z).mpr hcm)
    exact ⟨rc, mFmpi ⟨cs, (mem_dlp _ cs).mpr hcs, hreq⟩, hrcm⟩
private theorem acCod {k N cc : Nat} (hn : 0 < N) {f : Asg N → Bool} {tv : Bool} (gate : Asg k → Bool)
    (hg : ∀ v, gate v = tv ↔ ∀ i, v i = tv) (cov : SCC f tv) (hc : ∀ d ∈ cov.cubes, d.fixed.length ≤ cc) :
    ∀ c ∈ (allCov hn gate hg cov).cubes, c.fixed.length ≤ k * cc := fun c hc' => by
  obtain ⟨cs, hcs, hreq⟩ := mFmpe hc'
  exact (sorLen hreq).trans (blkLen cs fun i => hc (cs i) ((mem_dlp _ cs).mp hcs i))
private theorem acLen {k N w : Nat} (hn : 0 < N) {f : Asg N → Bool} {tv : Bool} (gate : Asg k → Bool)
    (hg : ∀ v, gate v = tv ↔ ∀ i, v i = tv) (cov : SCC f tv) (hl : cov.cubes.length ≤ 2 ^ w) :
    (allCov hn gate hg cov).cubes.length ≤ 2 ^ (k * w) := (length_filterMap_le _ _).trans
  ((dlpLen k _ (2 ^ w) fun _ => hl).trans_eq (by rw [← Nat.pow_mul, Nat.mul_comm]))
private def oneCov {k N : Nat} (_hn : 0 < N) {f : Asg N → Bool} {tv : Bool} (gate : Asg k → Bool)
    (hg : ∀ v : Asg k, gate v = tv ↔ ∃ i : Fin k, v i = tv) (cov : SCC f tv) : SCC (blockComposeFn gate f) tv where
  cubes := (finRange k).flatMap fun i => cov.cubes.filterMap fun d =>
    subcubeOfReqs tv (d.fixed.map fun j => (blockIdx i j, d.assign j))
  mono _ hc z hz := by
    obtain ⟨i, _, hmap⟩ := mFMe hc; obtain ⟨d, hd, hreq⟩ := mFmpe hmap
    exact (hg _).mpr ⟨i, cov.mono d hd _
      (mAlli fun j hj => beq_iff_eq.mpr ((sorMem hreq z).mp hz _ (mMpi ⟨j, hj, rfl⟩)))⟩
  covers z hz := by
    obtain ⟨i, hfi⟩ := (hg _).mp hz; obtain ⟨d, hd, hdm⟩ := cov.covers _ hfi
    obtain ⟨rc, hreq, hrcm⟩ := sorComp tv (d.fixed.map fun j => (blockIdx i j, d.assign j)) z
      fun _ hp => by obtain ⟨j, hj, rfl⟩ := mMpe hp; exact eq_of_beq (mAlle hdm j hj)
    exact ⟨rc, mFMi ⟨i, mR, mFmpi ⟨d, hd, hreq⟩⟩, hrcm⟩
private theorem ocCod {k N cc : Nat} (hn : 0 < N) {f : Asg N → Bool} {tv : Bool} (gate : Asg k → Bool)
    (hg : ∀ v, gate v = tv ↔ ∃ i, v i = tv) (cov : SCC f tv) (hc : ∀ d ∈ cov.cubes, d.fixed.length ≤ cc) :
    ∀ c ∈ (oneCov hn gate hg cov).cubes, c.fixed.length ≤ cc := fun _ hc' => by
  obtain ⟨_, _, hm⟩ := mFMe hc'; obtain ⟨d, hd, hreq⟩ := mFmpe hm
  exact (sorLen hreq).trans (by simpa [length_map] using hc d hd)
private theorem ocLen {k N w : Nat} (hn : 0 < N) {f : Asg N → Bool} {tv : Bool} (gate : Asg k → Bool)
    (hg : ∀ v, gate v = tv ↔ ∃ i, v i = tv) (cov : SCC f tv) (hl : cov.cubes.length ≤ 2 ^ w) :
    (oneCov hn gate hg cov).cubes.length ≤ 2 ^ (Nat.clog 2 k + w) :=
  ((fmLenLe _ (finRange k) cov.cubes.length fun _ _ => length_filterMap_le _ _).trans (by simp)).trans
    ((mlL k hl).trans (by rw [Nat.pow_add]; exact mlR _ (Nat.le_pow_clog (by decide : 1 < 2) k)))
private def allUnamb {k N : Nat} (hn : 0 < N) {f : Asg N → Bool} {tv : Bool} (gate : Asg k → Bool)
    (hg : ∀ v : Asg k, gate v = tv ↔ ∀ i : Fin k, v i = tv) (P : USP f tv) : USP (blockComposeFn gate f) tv :=
  let builder : (Fin k → Fin P.cubes.length) → Option (SC (k * N) Bool) := fun idxs =>
    subcubeOfReqs tv (blkR fun i => P.cubes[(idxs i).val]'(idxs i).isLt)
  { cubes := (lfp fun _ : Fin k => P.cubes.length).filterMap builder
    mono := fun _ hc z hz => by
      obtain ⟨idxs, _, hreq⟩ := mFmpe hc; exact (hg _).mpr fun i =>
        P.mono _ (getElem_mem _) _ ((blkMem hn _ z).mp ((sorMem hreq z).mp hz) i)
    covers := fun z hz => by
      have hfa := (hg _).mp hz
      have hex : ∀ i : Fin k, ∃ idx : Fin P.cubes.length,
          (P.cubes[idx.val]'idx.isLt).mem (fun j => z (blockIdx i j)) = true := fun i => by
        obtain ⟨c, hc, hcm⟩ := P.covers _ (hfa i); obtain ⟨idx, hlt, hget⟩ := mem_iff_getElem.mp hc
        exact ⟨⟨idx, hlt⟩, by simpa [hget] using hcm⟩
      choose idxs hidxs using hex; obtain ⟨rc, hreq, hrcm⟩ := sorComp tv _ z ((blkMem hn _ z).mpr hidxs)
      exact ⟨rc, mFmpi ⟨idxs, mem_lfp _ idxs, hreq⟩, hrcm⟩
    disjoint := lfmDisj builder _ _ rfl (lfpNd _) fun a _ a' _ hne _ _ ha ha' z hz => by
      by_contra hmt; have ha_m := (blkMem hn _ z).mp ((sorMem ha z).mp hz)
      have ha'_m := (blkMem hn _ z).mp ((sorMem ha' z).mp (Bool.eq_true_of_not_eq_false hmt))
      apply hne; funext i; by_contra hidx
      have hbad := P.disjoint (a i).val (a' i).val (a i).isLt (a' i).isLt (fun heq => hidx (Fin.ext heq)) _ (ha_m i)
      rw [ha'_m i] at hbad; cases hbad }
private theorem auCod {k N u : Nat} (hn : 0 < N) {f : Asg N → Bool} {tv : Bool} (gate : Asg k → Bool)
    (hg : ∀ v, gate v = tv ↔ ∀ i, v i = tv) (P : USP f tv) (hu : ∀ c ∈ P.cubes, c.fixed.length ≤ u) :
    ∀ c ∈ (allUnamb hn gate hg P).cubes, c.fixed.length ≤ k * u := fun _ hc => by
  obtain ⟨idxs, _, hreq⟩ := mFmpe hc; exact (sorLen hreq).trans (blkLen _ fun i => hu _ (getElem_mem (idxs i).isLt))
private def prR {k N : Nat} {f : Asg N → Bool} {bHit : Bool} (Q' : USP f (!bHit)) (P' : USP f bHit)
    (i : Fin k) (ps : Fin i.val → Fin Q'.cubes.length) (ph : Fin P'.cubes.length) : List (Fin (k * N) × Bool) :=
  ((finRange i.val).flatMap fun r => let d := Q'.cubes[(ps r).val]'(ps r).isLt
    d.fixed.map fun j => (blockIdx (ltFin i r) j, d.assign j)) ++
  let dh := P'.cubes[ph.val]'ph.isLt; dh.fixed.map fun j => (blockIdx i j, dh.assign j)
private theorem prLen {k N u_pref u_hit : Nat} {f : Asg N → Bool} {bHit : Bool} {Q' : USP f (!bHit)}
    {P' : USP f bHit} (hQ : ∀ c ∈ Q'.cubes, c.fixed.length ≤ u_pref) (hP : ∀ c ∈ P'.cubes, c.fixed.length ≤ u_hit)
    (i : Fin k) (ps : Fin i.val → Fin Q'.cubes.length) (ph : Fin P'.cubes.length) :
    (prR Q' P' i ps ph).length ≤ (k - 1) * u_pref + u_hit := by
  dsimp only [prR]; rw [length_append, length_map]
  have h1 : ((finRange i.val).flatMap fun r => (Q'.cubes[(ps r).val]'(ps r).isLt).fixed.map fun j =>
      (blockIdx (ltFin i r) j, (Q'.cubes[(ps r).val]'(ps r).isLt).assign j)).length ≤ i.val * u_pref :=
    (fmLenLe _ (finRange i.val) u_pref fun r _ => by rw [length_map]; exact hQ _ (getElem_mem _)).trans (by simp)
  have h2 := mlR u_pref (show i.val ≤ k - 1 by omega); have h3 := hP _ (getElem_mem ph.isLt); omega
private theorem prMem {k N : Nat} {f : Asg N → Bool} {bHit : Bool} {Q' : USP f (!bHit)} {P' : USP f bHit}
    (i : Fin k) (ps : Fin i.val → Fin Q'.cubes.length) (ph : Fin P'.cubes.length) (z : Asg (k * N)) :
    (∀ p ∈ prR Q' P' i ps ph, z p.1 = p.2) ↔
      (∀ r : Fin i.val, (Q'.cubes[(ps r).val]'(ps r).isLt).mem (fun j => z (blockIdx (ltFin i r) j)) = true) ∧
      (P'.cubes[ph.val]'ph.isLt).mem (fun j => z (blockIdx i j)) = true := by
  dsimp only [prR]; constructor
  · intro h; exact ⟨fun r => mAlli fun j hj => beq_iff_eq.mpr (h _ (mAL (mFMi ⟨r, mR, mMpi ⟨j, hj, rfl⟩⟩))),
      mAlli fun j hj => beq_iff_eq.mpr (h _ (mAR (mMpi ⟨j, hj, rfl⟩)))⟩
  · rintro ⟨hpref, hhit⟩ p hp; rcases mApe hp with hL | hR
    · obtain ⟨r, _, hmap⟩ := mFMe hL; obtain ⟨j, hj, rfl⟩ := mMpe hmap; exact eq_of_beq (mAlle (hpref r) j hj)
    · obtain ⟨j, hj, rfl⟩ := mMpe hR; exact eq_of_beq (mAlle hhit j hj)
private theorem bNeNot {a b : Bool} (h : a ≠ !b) : a = b := by cases a <;> cases b <;> simp_all
private abbrev HuEl {k N : Nat} {f : Asg N → Bool} {bHit : Bool} (Q' : USP f (!bHit)) (P' : USP f bHit) : Type :=
  (i : Fin k) × ((Fin i.val → Fin Q'.cubes.length) × Fin P'.cubes.length)
private def huSrc {k N : Nat} {f : Asg N → Bool} {bHit : Bool} (Q' : USP f (!bHit)) (P' : USP f bHit) :
    List (HuEl (k := k) Q' P') := (finRange k).flatMap fun i => ((lfp fun _ : Fin i.val => Q'.cubes.length).flatMap
  fun ps => (finRange P'.cubes.length).map fun ph => (ps, ph)).map fun u => (⟨i, u⟩ : HuEl Q' P')
private theorem huMono {k N : Nat} {f : Asg N → Bool} {bHit : Bool} (gate : Asg k → Bool)
    (hgate : ∀ v : Asg k, gate v = bHit ↔ ∃ i : Fin k, v i = bHit) (Q' : USP f (!bHit)) (P' : USP f bHit)
    (c : SC (k * N) Bool) (hc : c ∈ ((huSrc (k := k) Q' P').filterMap fun ⟨i, ps, ph⟩ =>
      subcubeOfReqs bHit (prR Q' P' i ps ph))) (z : Asg (k * N)) (hz : c.mem z = true) :
    blockComposeFn gate f z = bHit := by
  obtain ⟨⟨i, ps, ph⟩, _, hreq⟩ := mFmpe hc
  exact (hgate _).mpr ⟨i, P'.mono _ (getElem_mem ph.isLt) _ ((prMem i ps ph z).mp ((sorMem hreq z).mp hz)).2⟩
private theorem huCov {k N : Nat} {f : Asg N → Bool} {bHit : Bool} (gate : Asg k → Bool)
    (hgate : ∀ v : Asg k, gate v = bHit ↔ ∃ i : Fin k, v i = bHit) (Q' : USP f (!bHit)) (P' : USP f bHit)
    (z : Asg (k * N)) (hz : blockComposeFn gate f z = bHit) :
    ∃ c ∈ ((huSrc (k := k) Q' P').filterMap fun ⟨i, ps, ph⟩ => subcubeOfReqs bHit (prR Q' P' i ps ph)),
      c.mem z = true := by
  obtain ⟨i0, hi0⟩ := (hgate _).mp hz; let p : Fin k → Bool := fun i => decide (f (fun j => z (blockIdx i j)) = bHit)
  obtain ⟨iMin, hiMin, hpref_b⟩ := firstTrueFin p (decide_eq_true hi0)
  have hpref : ∀ r : Fin iMin.val, f (fun j => z (blockIdx (ltFin iMin r) j)) = !bHit :=
    fun r => bNeNot fun h => by have := hpref_b r; simp [p, h] at this
  have hex_pref : ∀ r : Fin iMin.val, ∃ idx : Fin Q'.cubes.length,
      (Q'.cubes[idx.val]'idx.isLt).mem (fun j => z (blockIdx (ltFin iMin r) j)) = true := fun r => by
    obtain ⟨c, hc, hcm⟩ := Q'.covers _ (hpref r)
    obtain ⟨idx, hlt, hget⟩ := mem_iff_getElem.mp hc; exact ⟨⟨idx, hlt⟩, by simpa [hget] using hcm⟩
  choose ps hps using hex_pref
  obtain ⟨ch, hch, hchm⟩ := P'.covers _ (of_decide_eq_true hiMin); obtain ⟨ih, hlth, hgeth⟩ := mem_iff_getElem.mp hch
  let ph : Fin P'.cubes.length := ⟨ih, hlth⟩
  obtain ⟨rc, hreq, hrcm⟩ := sorComp bHit (prR Q' P' iMin ps ph) z
    ((prMem iMin ps ph z).mpr ⟨hps, by simpa [ph, hgeth] using hchm⟩)
  exact ⟨rc, mFmpi ⟨_, mFMi ⟨iMin, mR, mMpi ⟨(ps, ph), mFMi ⟨ps, mem_lfp _ ps, mMpi ⟨ph, mR, rfl⟩⟩, rfl⟩⟩, hreq⟩, hrcm⟩
private theorem huDisj {k N : Nat} {f : Asg N → Bool} {bHit : Bool} (Q' : USP f (!bHit)) (P' : USP f bHit) :
    let cs := (huSrc (k := k) Q' P').filterMap fun ⟨i, ps, ph⟩ => subcubeOfReqs bHit (prR Q' P' i ps ph)
    ∀ i j (hi : i < cs.length) (hj : j < cs.length), i ≠ j → ∀ z : Asg (k * N),
      cs[i].mem z = true → cs[j].mem z = false :=
  lfmDisj _ (huSrc (k := k) Q' P') _ rfl
    (ndSigmaFM _ (nodup_finRange _) _ fun _ => ndProdFM _ (lfpNd _) _ fun _ => nodup_finRange _)
    fun ⟨i1, ps1, ph1⟩ _ ⟨i2, ps2, ph2⟩ _ hne _ _ h1 h2 z hz => by
      by_contra hmt; have hm1 := (prMem i1 ps1 ph1 z).mp ((sorMem h1 z).mp hz)
      have hm2 := (prMem i2 ps2 ph2 z).mp ((sorMem h2 z).mp (Bool.eq_true_of_not_eq_false hmt)); by_cases hi12 : i1 = i2
      · subst hi12; have hps_eq : ps1 = ps2 := funext fun r => by
          by_contra hpne; have hbad := Q'.disjoint (ps1 r).val (ps2 r).val (ps1 r).isLt (ps2 r).isLt
            (fun h => hpne (Fin.ext h)) _ (hm1.1 r); rw [hm2.1 r] at hbad; cases hbad
        subst hps_eq; have hph_eq : ph1 = ph2 := by
          by_contra hpne; have hbad := P'.disjoint ph1.val ph2.val ph1.isLt ph2.isLt
            (fun h => hpne (Fin.ext h)) _ hm1.2; rw [hm2.2] at hbad; cases hbad
        subst hph_eq; exact hne rfl
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi12) with hlt | hgt
        · have f1 := P'.mono _ (getElem_mem ph1.isLt) _ hm1.2
          have f2 := Q'.mono _ (getElem_mem (ps2 ⟨i1.val, hlt⟩).isLt) _ (hm2.1 ⟨i1.val, hlt⟩)
          rw [show (ltFin i2 ⟨i1.val, hlt⟩) = i1 from Fin.ext rfl, f1] at f2; cases bHit <;> simp at f2
        · have f2 := P'.mono _ (getElem_mem ph2.isLt) _ hm2.2
          have f1 := Q'.mono _ (getElem_mem (ps1 ⟨i2.val, hgt⟩).isLt) _ (hm1.1 ⟨i2.val, hgt⟩)
          rw [show (ltFin i1 ⟨i2.val, hgt⟩) = i2 from Fin.ext rfl, f2] at f1; cases bHit <;> simp at f1
private def hitUnamb {k N : Nat} (_hn : 0 < N) {f : Asg N → Bool} {bHit : Bool}
    (gate : Asg k → Bool) (hgate : ∀ v : Asg k, gate v = bHit ↔ ∃ i : Fin k, v i = bHit)
    (Q' : USP f (!bHit)) (P' : USP f bHit) : USP (blockComposeFn gate f) bHit where
  cubes := (huSrc (k := k) Q' P').filterMap fun ⟨i, ps, ph⟩ => subcubeOfReqs bHit (prR Q' P' i ps ph)
  mono := huMono gate hgate Q' P'; covers := huCov gate hgate Q' P'; disjoint := huDisj Q' P'
private theorem huCod {k N u_pref u_hit : Nat} (hn : 0 < N) {f : Asg N → Bool} {bHit : Bool}
    (gate : Asg k → Bool) (hg : ∀ v, gate v = bHit ↔ ∃ i, v i = bHit) (Q' : USP f (!bHit)) (P' : USP f bHit)
    (hQ : ∀ c ∈ Q'.cubes, c.fixed.length ≤ u_pref) (hP : ∀ c ∈ P'.cubes, c.fixed.length ≤ u_hit) :
    ∀ c ∈ (hitUnamb hn gate hg Q' P').cubes, c.fixed.length ≤ (k - 1) * u_pref + u_hit := fun c hc => by
  obtain ⟨⟨i, ps, ph⟩, _, hreq⟩ := mFmpe hc; exact (sorLen hreq).trans (prLen hQ hP i ps ph)
private theorem orF_ff (k : Nat) (v : Asg k) : orFn k v = false ↔ ∀ i : Fin k, v i = false :=
  ⟨fun h i => by have h1 := List.any_eq_false.mp h i mR; cases hvi : v i <;> simp_all,
   fun h => List.any_eq_false.mpr fun i _ => by simp [h i]⟩
private theorem orF_tt (k : Nat) (v : Asg k) : orFn k v = true ↔ ∃ i : Fin k, v i = true := by
  simp only [orFn, List.any_eq_true, mR, true_and]
private theorem andF_tt (k : Nat) (v : Asg k) : andFn k v = true ↔ ∀ i : Fin k, v i = true :=
  ⟨fun h i => mAlle h i mR, fun h => mAlli fun i _ => h i⟩
private theorem andF_ff (k : Nat) (v : Asg k) : andFn k v = false ↔ ∃ i : Fin k, v i = false := by
  simp only [andFn, all_eq_false, mR, true_and]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, by simpa using hi⟩, fun ⟨i, hi⟩ => ⟨i, by simp [hi]⟩⟩
/-- Compose `orFn k` over `F` (`QueryProfile`). -/
def orComposeProfile {k N dtLB u0 u1 c0 c1 w0 w1 : Nat} (hk : 1 ≤ k) {f : Assignment N → Bool}
    (P : QueryProfile f dtLB u0 u1 c0 c1 w0 w1) :
    QueryProfile (blockComposeFn (orFn k) f) (k * dtLB) (k * u0) ((k - 1) * u0 + u1) (k * c0) c1 (k * w0)
      (Nat.clog 2 k + w1) where
  npos := Nat.mul_pos hk P.npos; dt_lb := dtDepth_blockCompose_lb_exact P.npos (orFn k) f (orFn_dt_lb k) P.dt_lb
  cov0 := allCov P.npos (orFn k) (orF_ff k) P.cov0; cov1 := oneCov P.npos (orFn k) (orF_tt k) P.cov1
  cov0_codim := acCod P.npos (orFn k) (orF_ff k) P.cov0 P.cov0_codim
  cov1_codim := ocCod P.npos (orFn k) (orF_tt k) P.cov1 P.cov1_codim
  cov0_len := acLen P.npos (orFn k) (orF_ff k) P.cov0 P.cov0_len
  cov1_len := ocLen P.npos (orFn k) (orF_tt k) P.cov1 P.cov1_len
  part0 := allUnamb P.npos (orFn k) (orF_ff k) P.part0; part1 := hitUnamb P.npos (orFn k) (orF_tt k) P.part0 P.part1
  part0_codim := auCod P.npos (orFn k) (orF_ff k) P.part0 P.part0_codim
  part1_codim := huCod P.npos (orFn k) (orF_tt k) P.part0 P.part1 P.part0_codim P.part1_codim
/-- Compose `andFn k` over `F` (`QueryProfile`). -/
def andComposeProfile {k N dtLB u0 u1 c0 c1 w0 w1 : Nat} (hk : 1 ≤ k) {f : Assignment N → Bool}
    (P : QueryProfile f dtLB u0 u1 c0 c1 w0 w1) :
    QueryProfile (blockComposeFn (andFn k) f) (k * dtLB) ((k - 1) * u1 + u0) (k * u1) c0 (k * c1)
      (Nat.clog 2 k + w0) (k * w1) where
  npos := Nat.mul_pos hk P.npos; dt_lb := dtDepth_blockCompose_lb_exact P.npos (andFn k) f (andFn_dt_lb k) P.dt_lb
  cov0 := oneCov P.npos (andFn k) (andF_ff k) P.cov0; cov1 := allCov P.npos (andFn k) (andF_tt k) P.cov1
  cov0_codim := ocCod P.npos (andFn k) (andF_ff k) P.cov0 P.cov0_codim
  cov1_codim := acCod P.npos (andFn k) (andF_tt k) P.cov1 P.cov1_codim
  cov0_len := ocLen P.npos (andFn k) (andF_ff k) P.cov0 P.cov0_len
  cov1_len := acLen P.npos (andFn k) (andF_tt k) P.cov1 P.cov1_len
  part0 := hitUnamb P.npos (andFn k) (andF_ff k) P.part1 P.part0; part1 := allUnamb P.npos (andFn k) (andF_tt k) P.part1
  part0_codim := huCod P.npos (andFn k) (andF_ff k) P.part1 P.part0 P.part1_codim P.part0_codim
  part1_codim := auCod P.npos (andFn k) (andF_tt k) P.part1 P.part1_codim
/-! ## Section 2: The Cheat-Sheet Lift `csLift`, Ladder `akkFn`, & `D^{cc}(F) ≥ (log₂ χ(F))^{2-o(1)}` -/
/-- Total input bits `c * N + 2 ^ c * (1 + c * w)` of `csLift`. -/
def csBits (N c w : Nat) : Nat := c * N + 2 ^ c * (1 + c * w)
/-- Coordinate of bit `j` of input instance `i` in `csLift`. -/
def csBlockIdx (N c w : Nat) (i : Fin c) (j : Fin N) : Fin (csBits N c w) := ⟨i.val * N + j.val, by
  have := (Nat.add_lt_add_left j.isLt _).trans_le ((succ_mul _ _).symm ▸ mlR N i.isLt); dsimp only [csBits]; omega⟩
/-- Coordinate of the cell validity bit of cheat-sheet cell `ℓ`. -/
def csCellValidIdx (N c w : Nat) (ℓ : Fin (2 ^ c)) : Fin (csBits N c w) := ⟨c * N + ℓ.val * (1 + c * w), by
  have hlt := (Nat.add_lt_add_left (by omega : 0 < 1 + c * w) _).trans_le ((succ_mul _ _).symm ▸ mlR _ ℓ.isLt)
  dsimp only [csBits]; omega⟩
private theorem csCellOff {c w : Nat} (i : Fin c) (k : Fin w) : 1 + i.val * w + k.val < 1 + c * w := by
  have := (Nat.add_lt_add_left k.isLt _).trans_le ((succ_mul _ _).symm ▸ mlR w i.isLt); omega
/-- Coordinate of bit `k` of pointer `i` inside cheat-sheet cell `ℓ`. -/
def csCellBitIdx (N c w : Nat) (ℓ : Fin (2 ^ c)) (i : Fin c) (k : Fin w) : Fin (csBits N c w) :=
  ⟨c * N + ℓ.val * (1 + c * w) + 1 + i.val * w + k.val, by
    have h2 := (Nat.add_lt_add_left (csCellOff i k) (ℓ.val * (1 + c * w))).trans_le ((succ_mul _ _).symm ▸ mlR _ ℓ.isLt)
    dsimp only [csBits]; omega⟩
private theorem nat_mul_add_inj {a b c d M : Nat} (hb : b < M) (hd : d < M) (h : a * M + b = c * M + d) :
    a = c ∧ b = d := by
  have ha : a = c := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> [have := mlR M hlt; have := mlR M hgt] <;>
      (rw [succ_eq_add_one, Nat.add_mul, Nat.one_mul] at this; omega)
  subst ha; exact ⟨rfl, by omega⟩
private theorem cbiInj {N c w : Nat} {i₁ i₂ : Fin c} {j₁ j₂ : Fin N}
    (h : csBlockIdx N c w i₁ j₁ = csBlockIdx N c w i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ :=
  let ⟨hi, hj⟩ := nat_mul_add_inj j₁.isLt j₂.isLt (congrArg Fin.val h); ⟨Fin.ext hi, Fin.ext hj⟩
private theorem cbiNeCv {N c w : Nat} (i : Fin c) (j : Fin N) (ℓ : Fin (2 ^ c)) :
    csBlockIdx N c w i j ≠ csCellValidIdx N c w ℓ := fun h => by
  have hv := congrArg Fin.val h; dsimp only [csBlockIdx, csCellValidIdx] at hv
  have := (Nat.add_lt_add_left j.isLt (i.val * N)).trans_le ((succ_mul _ _).symm ▸ mlR N i.isLt); omega
private theorem cbiNeCb {N c w : Nat} (i : Fin c) (j : Fin N) (ℓ : Fin (2 ^ c)) (i' : Fin c) (k : Fin w) :
    csBlockIdx N c w i j ≠ csCellBitIdx N c w ℓ i' k := fun h => by
  have hv := congrArg Fin.val h; dsimp only [csBlockIdx, csCellBitIdx] at hv
  have := (Nat.add_lt_add_left j.isLt (i.val * N)).trans_le ((succ_mul _ _).symm ▸ mlR N i.isLt); omega
private theorem cvNeCb {N c w : Nat} (ℓ₁ ℓ₂ : Fin (2 ^ c)) (i : Fin c) (k : Fin w) :
    csCellValidIdx N c w ℓ₁ ≠ csCellBitIdx N c w ℓ₂ i k := fun h => by
  have hv := congrArg Fin.val h; dsimp only [csCellValidIdx, csCellBitIdx] at hv
  have ⟨_, he⟩ := nat_mul_add_inj (by omega : 0 < 1 + c * w) (csCellOff i k)
    (by omega : ℓ₁.val * (1 + c * w) + 0 = ℓ₂.val * (1 + c * w) + (1 + i.val * w + k.val)); omega
private theorem cvInj {N c w : Nat} {ℓ₁ ℓ₂ : Fin (2 ^ c)}
    (h : csCellValidIdx N c w ℓ₁ = csCellValidIdx N c w ℓ₂) : ℓ₁ = ℓ₂ :=
  Fin.ext (eq_of_mul_eq_mul_right (by omega : 0 < 1 + c * w)
    (by have hv := congrArg Fin.val h; dsimp only [csCellValidIdx] at hv; omega))
private theorem cbInj {N c w : Nat} {ℓ₁ ℓ₂ : Fin (2 ^ c)} {i₁ i₂ : Fin c} {k₁ k₂ : Fin w}
    (h : csCellBitIdx N c w ℓ₁ i₁ k₁ = csCellBitIdx N c w ℓ₂ i₂ k₂) : ℓ₁ = ℓ₂ ∧ i₁ = i₂ ∧ k₁ = k₂ :=
  let hv := congrArg Fin.val h
  let ⟨hℓ, hrem⟩ := nat_mul_add_inj (csCellOff i₁ k₁) (csCellOff i₂ k₂)
    (by dsimp only [csCellBitIdx] at hv; omega :
      ℓ₁.val * (1 + c * w) + (1 + i₁.val * w + k₁.val) = ℓ₂.val * (1 + c * w) + (1 + i₂.val * w + k₂.val))
  let ⟨hi, hk⟩ := nat_mul_add_inj k₁.isLt k₂.isLt (by omega : i₁.val * w + k₁.val = i₂.val * w + k₂.val)
  ⟨Fin.ext hℓ, Fin.ext hi, Fin.ext hk⟩
private abbrev cBI := @csBlockIdx
private abbrev cVI := @csCellValidIdx
private abbrev cBit := @csCellBitIdx
/-- Little-endian binary decoding of `b : Fin k → Bool` into `Nat` strictly below `2 ^ k`. -/
def bitsToNat : (k : Nat) → (Fin k → Bool) → Nat
  | 0, _ => 0 | k + 1, b => (if b 0 then 1 else 0) + 2 * bitsToNat k fun i => b i.succ
private theorem bitsToNat_lt : ∀ (k : Nat) (b : Fin k → Bool), bitsToNat k b < 2 ^ k
  | 0, _ => by simp [bitsToNat]
  | k + 1, b => by
      have := bitsToNat_lt k fun i => b i.succ; dsimp only [bitsToNat]; rw [Nat.pow_succ]
      cases h0 : b 0 <;> simp [h0] <;> omega
private theorem b2nInj : ∀ {k : Nat} {b₁ b₂ : Fin k → Bool}, bitsToNat k b₁ = bitsToNat k b₂ → b₁ = b₂
  | 0, _, _, _ => funext fun i => Fin.elim0 i
  | _ + 1, b₁, b₂, h => by
      dsimp only [bitsToNat] at h
      have h0 : b₁ 0 = b₂ 0 := by cases h1 : b₁ 0 <;> cases h2 : b₂ 0 <;> simp [h1, h2] at h ⊢ <;> omega
      have htail := b2nInj (by cases h1 : b₁ 0 <;> cases h2 : b₂ 0 <;> simp [h1, h2] at h <;> omega :
        bitsToNat _ (fun i => b₁ i.succ) = bitsToNat _ (fun i => b₂ i.succ))
      exact funext (Fin.cases h0 fun j => congrFun htail j)
private def natToBits (k n : Nat) : Fin k → Bool := fun i => Nat.testBit n i.val
private theorem bitsToNat_natToBits : ∀ (k n : Nat), n < 2 ^ k → bitsToNat k (natToBits k n) = n
  | 0, n, hn => by simp at hn; subst hn; rfl
  | k + 1, n, hn => by
      have ih := bitsToNat_natToBits k (n / 2) (by rw [Nat.pow_succ] at hn; omega)
      have hsucc : (fun i : Fin k => natToBits (k + 1) n i.succ) = natToBits k (n / 2) :=
        funext fun i => by dsimp only [natToBits]; rw [Fin.val_succ, Nat.testBit_succ]
      have hbit0 : (if natToBits (k + 1) n 0 then 1 else 0) = n % 2 := by
        simp only [natToBits, Fin.val_zero, Nat.testBit_zero]
        by_cases hmod : n % 2 = 1 <;> [simp [hmod]; simp [show n % 2 = 0 by omega]]
      dsimp only [bitsToNat]; rw [hsucc, ih, hbit0]; omega
/-- Cheat-sheet target cell index `ℓ ∈ Fin (2 ^ c)` computed from the `c` instances of `g`. -/
def csET {N : Nat} (g : Assignment N → Bool) (c w : Nat) (z : Assignment (csBits N c w)) : Fin (2 ^ c) :=
  ⟨bitsToNat c fun i => g fun j => z (csBlockIdx N c w i j), bitsToNat_lt c _⟩
/-- **Cheat-Sheet Lifting Function `csLift g cov0 cov1 c w` (`AKK '16`):**
`true` iff cell `ℓ = (g(x^{(0)}), ..., g(x^{(c-1)}))` is marked valid and every pointer `m_i` indexes
a certificate cube in `cov_{g(x^{(i)})}` accepting `x^{(i)}`. -/
def csLift {N : Nat} (g : Assignment N → Bool) (cov0 : SubcubeCover g false) (cov1 : SubcubeCover g true)
    (c w : Nat) (z : Assignment (csBits N c w)) : Bool :=
  let ℓ := csET g c w z
  z (csCellValidIdx N c w ℓ) && (finRange c).all fun i =>
    let b := g fun j => z (csBlockIdx N c w i j); let cubes := if b then cov1.cubes else cov0.cubes
    let m := bitsToNat w fun k => z (csCellBitIdx N c w ℓ i k)
    if h : m < cubes.length then (cubes[m]'h).mem fun j => z (csBlockIdx N c w i j) else false
private structure CSAdvState (N c w : Nat) where
  masks : Fin c → Asg N
  vals : Fin c → Asg N
  steps : Fin c → Nat
  cellFixed : Fin (2 ^ c) → Bool
  cellBits : Fin (2 ^ c) → Fin (1 + c * w) → Bool
private abbrev CSA := CSAdvState
private def CSAdvState.touched {N c w : Nat} (S : CSA N c w) : Nat :=
  (Finset.univ.filter fun ℓ : Fin (2 ^ c) => S.cellFixed ℓ = true).card
private def CSAdvState.stepsSum {N c w : Nat} (S : CSA N c w) : Nat := ∑ i : Fin c, S.steps i
private def CSAdvState.inv {N c w : Nat} (dg : Nat) (g : Asg N → Bool) (S : CSA N c w) : Prop :=
  ∀ i : Fin c, constVal? N g (S.masks i) (S.vals i) = none ∧
    dg ≤ S.steps i + subcubeMinDT N g (ufC (S.masks i)) (S.masks i) (S.vals i)
private def CSAdvState.matches {N c w : Nat} (S : CSA N c w) (z : Asg (csBits N c w)) : Prop :=
  (∀ i : Fin c, inSubcube (S.masks i) (S.vals i) (fun j => z (cBI N c w i j)) = true) ∧
  (∀ ℓ : Fin (2 ^ c), S.cellFixed ℓ = true → z (cVI N c w ℓ) = S.cellBits ℓ ⟨0, by omega⟩ ∧
    ∀ (i : Fin c) (k : Fin w), z (cBit N c w ℓ i k) = S.cellBits ℓ ⟨1 + i.val * w + k.val, csCellOff i k⟩)
private theorem csTri {N c w : Nat} (p : Fin (csBits N c w)) :
    (∃ ij : Fin c × Fin N, cBI N c w ij.1 ij.2 = p) ∨ (∃ ℓ : Fin (2 ^ c), cVI N c w ℓ = p) ∨
    (∃ q : Fin (2 ^ c) × Fin c × Fin w, cBit N c w q.1 q.2.1 q.2.2 = p) := by
  by_cases hp : p.val < c * N
  · by_cases hN : N = 0; · subst hN; simp at hp
    · have hNp : 0 < N := Nat.pos_of_ne_zero hN; left
      refine ⟨(⟨p.val / N, div_lt_of_lt_mul (by rw [Nat.mul_comm] at hp; exact hp)⟩, ⟨p.val % N, Nat.mod_lt _ hNp⟩),
        Fin.ext (by dsimp only [cBI, csBlockIdx]; rw [div_add_mod' p.val N])⟩
  · right; have hrem : p.val - c * N < 2 ^ c * (1 + c * w) := by have := p.isLt; dsimp only [csBits] at this; omega
    let ℓ : Fin (2 ^ c) := ⟨(p.val - c * N) / (1 + c * w),
      div_lt_of_lt_mul (by rw [Nat.mul_comm (2 ^ c) (1 + c * w)] at hrem; exact hrem)⟩
    let off := (p.val - c * N) % (1 + c * w); have hoff := Nat.mod_lt (p.val - c * N) (by omega : 0 < 1 + c * w)
    have hdecomp : c * N + ℓ.val * (1 + c * w) + off = p.val := by
      have := div_add_mod' (p.val - c * N) (1 + c * w); dsimp only [ℓ, off]; omega
    by_cases ho : off = 0; · left; exact ⟨ℓ, Fin.ext (by dsimp only [cVI, csCellValidIdx]; omega)⟩
    · right; have ho1 : off - 1 < c * w := by omega
      by_cases hw : w = 0; · subst hw; simp at ho1
      · refine ⟨(ℓ, ⟨(off - 1) / w, div_lt_of_lt_mul (by rw [Nat.mul_comm] at ho1; exact ho1)⟩,
          ⟨(off - 1) % w, Nat.mod_lt _ (Nat.pos_of_ne_zero hw)⟩), Fin.ext ?_⟩
        dsimp only [cBit, csCellBitIdx]; have := div_add_mod' (off - 1) w; omega
private noncomputable def csMkZ {N c w : Nat} (S : CSA N c w) (ℓ : Fin (2 ^ c))
    (xB : Fin c → Asg N) (mIdx : Fin c → Nat) (vE : Bool) : Asg (csBits N c w) := fun p =>
  if h : ∃ ij : Fin c × Fin N, cBI N c w ij.1 ij.2 = p then xB (Classical.choose h).1 (Classical.choose h).2
  else if h : ∃ ℓ' : Fin (2 ^ c), cVI N c w ℓ' = p then
    if Classical.choose h = ℓ then vE else S.cellBits (Classical.choose h) ⟨0, by omega⟩
  else if h : ∃ p' : Fin (2 ^ c) × Fin c × Fin w, cBit N c w p'.1 p'.2.1 p'.2.2 = p then
    let p' := Classical.choose h; if p'.1 = ℓ then Nat.testBit (mIdx p'.2.1) p'.2.2.val
    else S.cellBits p'.1 ⟨1 + p'.2.1.val * w + p'.2.2.val, csCellOff p'.2.1 p'.2.2⟩
  else false
private theorem csMkB {N c w : Nat} (S : CSA N c w) (ℓ : Fin (2 ^ c)) (xB : Fin c → Asg N)
    (mIdx : Fin c → Nat) (vE i j) : csMkZ S ℓ xB mIdx vE (cBI N c w i j) = xB i j := by
  have hex : ∃ ij : Fin c × Fin N, cBI N c w ij.1 ij.2 = cBI N c w i j := ⟨(i, j), rfl⟩
  dsimp only [csMkZ]; simp only [hex, ↓reduceDIte]; have h := cbiInj (Classical.choose_spec hex); rw [h.1, h.2]
private theorem csMkV {N c w : Nat} (S : CSA N c w) (ℓ : Fin (2 ^ c)) (xB : Fin c → Asg N)
    (mIdx : Fin c → Nat) (vE ℓ') :
    csMkZ S ℓ xB mIdx vE (cVI N c w ℓ') = if ℓ' = ℓ then vE else S.cellBits ℓ' ⟨0, by omega⟩ := by
  have hex : ∃ ℓ'' : Fin (2 ^ c), cVI N c w ℓ'' = cVI N c w ℓ' := ⟨ℓ', rfl⟩; dsimp only [csMkZ]
  simp only [show ¬ ∃ ij : Fin c × Fin N, cBI N c w ij.1 ij.2 = cVI N c w ℓ' from fun ⟨⟨i, j⟩, he⟩ =>
    cbiNeCv i j ℓ' he, hex, ↓reduceDIte]; rw [cvInj (Classical.choose_spec hex)]
private theorem csMkC {N c w : Nat} (S : CSA N c w) (ℓ : Fin (2 ^ c)) (xB : Fin c → Asg N)
    (mIdx : Fin c → Nat) (vE ℓ' i k) : csMkZ S ℓ xB mIdx vE (cBit N c w ℓ' i k) =
      if ℓ' = ℓ then Nat.testBit (mIdx i) k.val else S.cellBits ℓ' ⟨1 + i.val * w + k.val, csCellOff i k⟩ := by
  have hex : ∃ p' : Fin (2 ^ c) × Fin c × Fin w, cBit N c w p'.1 p'.2.1 p'.2.2 = cBit N c w ℓ' i k := ⟨(ℓ', i, k), rfl⟩
  dsimp only [csMkZ]
  simp only [show ¬ ∃ ij : Fin c × Fin N, cBI N c w ij.1 ij.2 = cBit N c w ℓ' i k from fun ⟨⟨i0, j0⟩, he⟩ =>
    cbiNeCb i0 j0 ℓ' i k he, show ¬ ∃ ℓ'' : Fin (2 ^ c), cVI N c w ℓ'' = cBit N c w ℓ' i k from fun ⟨ℓ'', he⟩ =>
    cvNeCb ℓ'' ℓ' i k he, hex, ↓reduceDIte]
  obtain ⟨h1, h2, h3⟩ := cbInj (Classical.choose_spec hex)
  have hceq : Classical.choose hex = (ℓ', i, k) := Prod.ext h1 (Prod.ext h2 h3); simp only [hceq]
private theorem csLeaf {N c w dg : Nat} (g : Asg N → Bool) (cov0 : SCC g false)
    (cov1 : SCC g true) (hw0 : cov0.cubes.length ≤ 2 ^ w) (hw1 : cov1.cubes.length ≤ 2 ^ w)
    (h2c : dg ≤ 2 ^ c) (S : CSA N c w) (hinv : S.inv dg g) (hlt : S.stepsSum + S.touched < dg) (out : Bool)
    (hev : ∀ z : Asg (csBits N c w),
    S.matches z → (QueryTFNP.QueryDT.leaf out).eval z = csLift g cov0 cov1 c w z) : False := by
  obtain ⟨ℓ, hℓf⟩ : ∃ ℓ : Fin (2 ^ c), S.cellFixed ℓ = false := by
    by_contra hnone; push Not at hnone
    have hall : Finset.univ.filter (fun ℓ : Fin (2 ^ c) => S.cellFixed ℓ = true) = Finset.univ := Finset.ext fun ℓ =>
      by simp only [Finset.mem_filter, fMU, true_and]; cases hℓ : S.cellFixed ℓ <;> [exact absurd hℓ (hnone ℓ); simp]
    have hcard : S.touched = 2 ^ c := (by simpa [CSAdvState.touched] using congrArg Finset.card hall); omega
  let xB : Fin c → Asg N := fun i => subcubeWitness N g (S.masks i) (S.vals i) (Nat.testBit ℓ.val i.val)
  have hxB : ∀ i : Fin c, inSubcube (S.masks i) (S.vals i) (xB i) = true ∧ g (xB i) = Nat.testBit ℓ.val i.val :=
    fun i => cvWit g (S.masks i) (S.vals i) (hinv i).1 (Nat.testBit ℓ.val i.val)
  have hcov : ∀ i : Fin c, ∃ m : Nat, ∃ (hm : m < (if g (xB i) then cov1.cubes else cov0.cubes).length),
      (let cubes := if g (xB i) then cov1.cubes else cov0.cubes; cubes[m]'hm).mem (xB i) = true := fun i => by
    cases hbi : g (xB i) <;>
      [obtain ⟨d, hd, hdm⟩ := cov0.covers (xB i) hbi; obtain ⟨d, hd, hdm⟩ := cov1.covers (xB i) hbi] <;>
      · obtain ⟨m, hm, hget⟩ := mem_iff_getElem.mp hd
        exact ⟨m, by simpa [hbi] using hm, by simpa [hbi, hget] using hdm⟩
  choose mIdx hm_lt hm_mem using hcov; let mkZ := csMkZ S ℓ xB mIdx
  have hmkM : ∀ vE : Bool, S.matches (mkZ vE) := fun vE => ⟨fun i => by
    rw [show (fun j => mkZ vE (cBI N c w i j)) = xB i from funext fun j => csMkB S ℓ xB mIdx vE i j]; exact (hxB i).1,
    fun ℓ' hℓ' => by
      have hne : ℓ' ≠ ℓ := fun h => by subst h; rw [hℓf] at hℓ'; cases hℓ'
      exact ⟨by simp [mkZ, csMkV, hne], fun i k => by simp [mkZ, csMkC, hne]⟩⟩
  have htgt : ∀ vE : Bool, csET g c w (mkZ vE) = ℓ := fun vE => Fin.ext (by
    dsimp only [csET]; rw [show (fun i => g fun j => mkZ vE (cBI N c w i j)) = natToBits c ℓ.val from funext fun i => by
      rw [show (fun j => mkZ vE (cBI N c w i j)) = xB i from funext fun j => csMkB S ℓ xB mIdx vE i j, (hxB i).2]; rfl]
    exact bitsToNat_natToBits c ℓ.val ℓ.isLt)
  have h1 : csLift g cov0 cov1 c w (mkZ true) = true := by
    dsimp only [csLift]; rw [htgt true, show mkZ true (cVI N c w ℓ) = true from by simp [mkZ, csMkV]]
    simp only [Bool.true_and, all_eq_true]; intro i _
    have hm_lt' : mIdx i < 2 ^ w := by
      have := hm_lt i; cases hbi : g (xB i) <;> simp only [hbi, Bool.false_eq_true, ↓reduceIte] at this <;> omega
    have hm_eq : bitsToNat w (fun k => mkZ true (cBit N c w ℓ i k)) = mIdx i := by
      rw [show (fun k => mkZ true (cBit N c w ℓ i k)) = natToBits w (mIdx i) from funext fun k => by
        simp [mkZ, csMkC, natToBits]]; exact bitsToNat_natToBits w (mIdx i) hm_lt'
    rw [show (fun j => mkZ true (cBI N c w i j)) = xB i from funext fun j => csMkB S ℓ xB mIdx true i j, hm_eq]
    simp only [hm_lt i, ↓reduceDIte]; exact hm_mem i
  have h0 : csLift g cov0 cov1 c w (mkZ false) = false :=
    (by dsimp only [csLift]; rw [htgt false, show mkZ false (cVI N c w ℓ) = false from by simp [mkZ, csMkV]]; simp)
  have he1 := hev (mkZ true) (hmkM true); have he0 := hev (mkZ false) (hmkM false)
  rw [h1] at he1; rw [h0] at he0; exact absurd (he1.symm.trans he0) (by decide)
private theorem csSim {N c w dg : Nat} (g : Asg N → Bool) (cov0 : SCC g false)
    (cov1 : SCC g true) (hw0 : cov0.cubes.length ≤ 2 ^ w) (hw1 : cov1.cubes.length ≤ 2 ^ w) (h2c : dg ≤ 2 ^ c) :
    ∀ (T : QueryDT (csBits N c w) Bool) (S : CSA N c w), S.inv dg g → S.stepsSum + S.touched < dg →
    (∀ z : Asg (csBits N c w), S.matches z → T.eval z = csLift g cov0 cov1 c w z) →
    dg ≤ S.stepsSum + S.touched + dtDepth T
  | .leaf out, S, hinv, hlt, hev => False.elim (csLeaf g cov0 cov1 hw0 hw1 h2c S hinv hlt out hev)
  | .branch p br, S, hinv, hlt, hev => by
      have hbr_le := dtBLe br; by_cases hb : ∃ ij : Fin c × Fin N, cBI N c w ij.1 ij.2 = p
      · obtain ⟨⟨i0, j0⟩, rfl⟩ := hb; by_cases hfix : S.masks i0 j0 = true
        · let b := S.vals i0 j0
          have ih := csSim g cov0 cov1 hw0 hw1 h2c (br b) S hinv hlt fun z hz => by
            have hze := hev z hz; dsimp only [QueryTFNP.QueryDT.eval] at hze
            rwa [(inSc (S.masks i0) (S.vals i0) _).mp (hz.1 i0) j0 hfix] at hze
          have := hbr_le b; dsimp only [dtDepth]; omega
        · have hmf := Bool.eq_false_iff.mpr hfix; let mask' : Asg N := fun u => if u = j0 then true else S.masks i0 u
          let val0 : Asg N := fun u => if u = j0 then false else S.vals i0 u
          let val1 : Asg N := fun u => if u = j0 then true else S.vals i0 u
          let r0 := subcubeMinDT N g (ufC mask') mask' val0; let r1 := subcubeMinDT N g (ufC mask') mask' val1
          have stepHard : ∀ (bBit : Bool) (valB : Asg N), constVal? N g mask' valB = none →
              (∀ u, valB u = if u = j0 then bBit else S.vals i0 u) →
              subcubeMinDT N g (ufC (S.masks i0)) (S.masks i0) (S.vals i0) ≤
                1 + subcubeMinDT N g (ufC mask') mask' valB →
              dg ≤ S.stepsSum + S.touched + dtDepth (.branch (cBI N c w i0 j0) br) :=
                fun bBit valB hcB hvalB hrank => by
            let S' : CSA N c w :=
              ⟨fun i => if i = i0 then mask' else S.masks i, fun i => if i = i0 then valB else S.vals i,
               fun i => if i = i0 then S.steps i + 1 else S.steps i, S.cellFixed, S.cellBits⟩
            have hinv' : S'.inv dg g := fun i => by
              by_cases hii : i = i0
              · subst hii; have hd := (hinv i).2; exact ⟨by simpa [S'] using hcB, by simp only [S', ↓reduceIte]; omega⟩
              · simp only [S', hii, ↓reduceIte]; exact hinv i
            have hsum' : S'.stepsSum = S.stepsSum + 1 := by
              dsimp only [CSAdvState.stepsSum, S']; exact sumIteAdd1 S.steps i0
            have htouch' : S'.touched = S.touched := rfl; have := hbr_le bBit
            by_cases hfull : dg ≤ S'.stepsSum + S'.touched
            · change dg ≤ S.stepsSum + S.touched + (max (dtDepth (br false)) (dtDepth (br true)) + 1)
              rw [hsum', htouch'] at hfull; omega
            · have hval_eq : valB = fun u => if u = j0 then bBit else S.vals i0 u := funext hvalB
              have ih := csSim g cov0 cov1 hw0 hw1 h2c (br bBit) S' hinv' (by omega) fun z hz => by
                have hm' : S.matches z ∧ z (cBI N c w i0 j0) = bBit := ⟨⟨fun i => by
                  by_cases hii : i = i0
                  · subst hii; have hzi := hz.1 i; simp only [S', ↓reduceIte] at hzi; rw [hval_eq] at hzi
                    have hs := (inSc _ _ _).mp hzi; exact (inSc _ _ _).mpr fun u hu => by
                      simpa [mask', show u ≠ j0 from fun h => by subst h; rw [hmf] at hu; cases hu] using
                        hs u (by simp [mask', hu])
                  · have hzi := hz.1 i; simp only [S', hii, ↓reduceIte] at hzi; exact hzi, hz.2⟩,
                  by have hzi := hz.1 i0; simp only [S', ↓reduceIte] at hzi; rw [hval_eq] at hzi
                     simpa [mask'] using (inSc _ _ _).mp hzi j0 (by simp [mask'])⟩
                have hze := hev z hm'.1; dsimp only [QueryTFNP.QueryDT.eval] at hze; rwa [hm'.2] at hze
              rw [hsum', htouch'] at ih
              change dg ≤ S.stepsSum + S.touched + (max (dtDepth (br false)) (dtDepth (br true)) + 1); omega
          have hbr := smBr g (S.masks i0) (S.vals i0) (hinv i0).1 j0 hmf
          change subcubeMinDT N g (ufC (S.masks i0)) (S.masks i0) (S.vals i0) ≤ 1 + max r0 r1 at hbr
          match hc0 : constVal? N g mask' val0, hc1 : constVal? N g mask' val1 with
          | none, some _ =>
              exact stepHard false val0 hc0 (fun _ => rfl)
                (by have := smZ g (ufC mask') mask' val1 hc1; change _ ≤ 1 + r0; omega)
          | some _, none =>
              exact stepHard true val1 hc1 (fun _ => rfl)
                (by have := smZ g (ufC mask') mask' val0 hc0; change _ ≤ 1 + r1; omega)
          | none, none =>
              exact if hcmp : r1 ≤ r0 then stepHard false val0 hc0 (fun _ => rfl) (by change _ ≤ 1 + r0; omega)
              else stepHard true val1 hc1 (fun _ => rfl) (by change _ ≤ 1 + r1; omega)
          | some c0, some c1 =>
              have := smZ g (ufC mask') mask' val0 hc0; have := smZ g (ufC mask') mask' val1 hc1; have := (hinv i0).2
              have := single_le_sum (s := Finset.univ) (f := S.steps) (fun _ _ => Nat.zero_le _) (@fMU _ _ i0)
              change dg ≤ S.stepsSum + S.touched + (max (dtDepth (br false)) (dtDepth (br true)) + 1)
              dsimp only [CSAdvState.stepsSum]; omega
      · have stepCell : ∀ (ℓ0 : Fin (2 ^ c)) (pos0 : Fin (1 + c * w)),
            (∀ (S0 : CSA N c w) (z : Asg (csBits N c w)),
              S0.matches z → S0.cellFixed ℓ0 = true → z p = S0.cellBits ℓ0 pos0) →
            dg ≤ S.stepsSum + S.touched + dtDepth (.branch p br) := fun ℓ0 pos0 hpz => by
          by_cases hcf : S.cellFixed ℓ0 = true
          · let b := S.cellBits ℓ0 pos0; have ih := csSim g cov0 cov1 hw0 hw1 h2c (br b) S hinv hlt fun z hz => by
              have hze := hev z hz; dsimp only [QueryTFNP.QueryDT.eval] at hze; rwa [hpz S z hz hcf] at hze
            have := hbr_le b; dsimp only [dtDepth]; omega
          · have hcff := Bool.eq_false_iff.mpr hcf; let S' : CSA N c w :=
              ⟨S.masks, S.vals, S.steps, fun ℓ => if ℓ = ℓ0 then true else S.cellFixed ℓ, S.cellBits⟩
            have hsum_eq : S'.stepsSum = S.stepsSum := rfl; have htouch : S'.touched = S.touched + 1 := by
              dsimp only [CSAdvState.touched, S']; rw [show (Finset.univ.filter fun ℓ => (if ℓ = ℓ0 then true else
                S.cellFixed ℓ) = true) = insert ℓ0 (Finset.univ.filter fun ℓ => S.cellFixed ℓ = true) from
                  Finset.ext fun ℓ => by
                    simp only [Finset.mem_filter, fMU, true_and, mem_insert]; by_cases hℓ : ℓ = ℓ0 <;> simp [hℓ],
                card_insert_of_notMem (by simp [hcff])]
            by_cases hfull : dg ≤ S'.stepsSum + S'.touched; · dsimp only [dtDepth]; omega
            · let b := S.cellBits ℓ0 pos0
              have ih := csSim g cov0 cov1 hw0 hw1 h2c (br b) S' hinv (by omega) fun z hz => by
                  have hmS : S.matches z := ⟨hz.1, fun ℓ hℓ => if hℓeq : ℓ = ℓ0 then
                    False.elim (by subst hℓeq; rw [hcff] at hℓ; cases hℓ) else hz.2 ℓ (by simp [S', hℓeq, hℓ])⟩
                  have hze := hev z hmS; dsimp only [QueryTFNP.QueryDT.eval] at hze
                  rwa [hpz S' z hz (by dsimp only [S']; simp)] at hze
              have := hbr_le b; dsimp only [dtDepth]; omega
        rcases csTri p with hbad | ⟨ℓ0, rfl⟩ | ⟨⟨ℓ0, i0, k0⟩, rfl⟩ <;>
          [exact (hb hbad).elim; exact stepCell ℓ0 ⟨0, by omega⟩ fun S0 z hz hcf => (hz.2 ℓ0 hcf).1;
           (have := (Nat.add_lt_add_left k0.isLt _).trans_le ((succ_mul _ _).symm ▸ mlR w i0.isLt);
            exact stepCell ℓ0 ⟨1 + i0.val * w + k0.val, by omega⟩ fun S0 z hz hcf => (hz.2 ℓ0 hcf).2 i0 k0)]
/-- **Cheat-Sheet Deterministic Query Lower Bound (`csLift_dt_lb`):** -/
theorem csLift_dt_lb {N c w dg : Nat} (_hc : 1 ≤ c) (g : Assignment N → Bool) (cov0 : SubcubeCover g false)
    (cov1 : SubcubeCover g true) (hw0 : cov0.cubes.length ≤ 2 ^ w) (hw1 : cov1.cubes.length ≤ 2 ^ w)
    (hdg : ∀ Tg : QueryDT N Bool, dtComputeFn Tg g → dg ≤ dtDepth Tg)
    (h2c : dg ≤ 2 ^ c) (T : QueryDT (csBits N c w) Bool)
    (hT : dtComputeFn T (csLift g cov0 cov1 c w)) : dg ≤ dtDepth T := by
  by_cases h0 : dg = 0; · subst h0; exact Nat.zero_le _
  · have hsub := (le_subcubeMinDT_iff dg).mpr hdg
    let S0 : CSAdvState N c w := ⟨fun _ _ => false, fun _ _ => false, fun _ => 0, fun _ => false, fun _ _ => false⟩
    cases hconst : constVal? N g (fun _ => false) (fun _ => false)
    · have hinv0 : S0.inv dg g := fun _ => ⟨hconst, by simpa [S0] using hsub⟩
      have hsum0 : S0.stepsSum + S0.touched = 0 := (by dsimp only [CSAdvState.stepsSum, CSAdvState.touched, S0]; simp)
      have hsim := csSim g cov0 cov1 hw0 hw1 h2c T S0 hinv0 (by omega) fun z _ => hT z; omega
    · rw [smZ g _ _ _ hconst] at hsub; omega
private abbrev csAt {α : Type} (L : List α) (i : Nat) (hi : i < L.length) : α := L[i]'hi
private abbrev cAt {α : Type} (L : List α) (m : Fin L.length) : α := csAt L m.val m.isLt
private theorem lfpLen : ∀ {k : Nat} (xs : Fin k → Nat) (M : Nat), (∀ i : Fin k, xs i ≤ M) → (lfp xs).length ≤ M ^ k
  | 0, _, _, _ => by simp [lfp]
  | k' + 1, xs, M, hM => by
      dsimp only [lfp]; rw [fmMapLen, length_finRange, Nat.pow_succ, Nat.mul_comm (M ^ k') M]
      exact Nat.mul_le_mul (hM 0) (lfpLen (fun i => xs i.succ) M fun i => hM i.succ)
private def cBR {N c w : Nat} (cs : Fin c → SC N Bool) : List (Fin (csBits N c w) × Bool) :=
  (finRange c).flatMap fun i => (cs i).fixed.map fun j => (cBI N c w i j, (cs i).assign j)
private theorem csBLen {N c w C : Nat} (cs : Fin c → SC N Bool) (hC : ∀ i : Fin c, (cs i).fixed.length ≤ C) :
    (cBR (w := w) cs).length ≤ c * C :=
  (fmLenLe _ (finRange c) C fun i _ => by rw [length_map]; exact hC i).trans (by simp)
private theorem cBM {N c w : Nat} (cs : Fin c → SC N Bool) (z : Asg (csBits N c w)) :
    (∀ p ∈ cBR (w := w) cs, z p.1 = p.2) ↔ ∀ i : Fin c, (cs i).mem (fun j => z (cBI N c w i j)) = true := by
  dsimp only [cBR]; exact ⟨fun h i => mAlli fun j hj => beq_iff_eq.mpr (h _ (mFMi ⟨i, mR, mMpi ⟨j, hj, rfl⟩⟩)),
    fun h p hp => by obtain ⟨i, _, hm⟩ := mFMe hp; obtain ⟨j, hj, rfl⟩ := mMpe hm; exact eq_of_beq (mAlle (h i) j hj)⟩
private def cSR {N c w : Nat} (i : Fin c) (d : SC N Bool) : List (Fin (csBits N c w) × Bool) :=
  d.fixed.map fun j => (cBI N c w i j, d.assign j)
private theorem cSM {N c w : Nat} (i : Fin c) (d : SC N Bool) (z : Asg (csBits N c w)) :
    (∀ p ∈ cSR (w := w) i d, z p.1 = p.2) ↔ d.mem (fun j => z (cBI N c w i j)) = true := by
  dsimp only [cSR, Subcube.mem]; rw [all_eq_true]; exact ⟨fun h j hj => beq_iff_eq.mpr (h _ (mMpi ⟨j, hj, rfl⟩)),
    fun h p hp => by obtain ⟨j, hj, rfl⟩ := mMpe hp; exact eq_of_beq (h j hj)⟩
private def cPR {N c w : Nat} (ℓ : Fin (2 ^ c)) (i : Fin c) (m : Nat) : List (Fin (csBits N c w) × Bool) :=
  (finRange w).map fun k => (cBit N c w ℓ i k, Nat.testBit m k.val)
private theorem cPM {N c w : Nat} (ℓ : Fin (2 ^ c)) (i : Fin c) {m : Nat} (hm : m < 2 ^ w) (z : Asg (csBits N c w)) :
    (∀ p ∈ cPR (N := N) ℓ i m, z p.1 = p.2) ↔ bitsToNat w (fun k => z (cBit N c w ℓ i k)) = m := by
  dsimp only [cPR]; exact ⟨fun h => by rw [show (fun k : Fin w => z (cBit N c w ℓ i k)) = natToBits w m from
    funext fun k => h _ (mMpi ⟨k, mR, rfl⟩), bitsToNat_natToBits w m hm], fun h p hp => by
      obtain ⟨k, _, rfl⟩ := mMpe hp; exact congrFun (b2nInj (h.trans (bitsToNat_natToBits w m hm).symm)) k⟩
private def cFR {N c w : Nat} (i : Fin c) (d : SC N Bool) (k : Fin d.fixed.length) : List (Fin (csBits N c w) × Bool) :=
  ((finRange k.val).map fun t => let u := d.fixed[t.val]'(Nat.lt_trans t.isLt k.isLt); (cBI N c w i u, d.assign u)) ++
  [let u := d.fixed[k.val]'k.isLt; (cBI N c w i u, !d.assign u)]
private theorem csFLen {N c w : Nat} (i : Fin c) (d : SC N Bool) (k : Fin d.fixed.length) :
    (cFR (w := w) i d k).length ≤ d.fixed.length := by
  dsimp only [cFR]; simp only [length_append, length_map, length_finRange, length_singleton]; omega
private theorem csFNot {N c w : Nat} (i : Fin c) (d : SC N Bool) (k : Fin d.fixed.length)
    (z : Asg (csBits N c w)) (h : ∀ p ∈ cFR (w := w) i d k, z p.1 = p.2) :
    d.mem (fun j => z (cBI N c w i j)) = false := by
  have hk := h _ (mAR mCS); dsimp only [Subcube.mem]; by_contra hmt
  have hmem := eq_of_beq (mAlle (Bool.eq_true_of_not_eq_false hmt) _ (getElem_mem k.isLt))
  rw [hk] at hmem; cases d.assign (d.fixed[k.val]'k.isLt) <;> simp at hmem
private theorem csFEx {N c w : Nat} (i : Fin c) (d : SC N Bool) (z : Asg (csBits N c w))
    (hf : d.mem (fun j => z (cBI N c w i j)) = false) :
    ∃ k : Fin d.fixed.length, ∀ p ∈ cFR (w := w) i d k, z p.1 = p.2 := by
  have hex : ∃ k : Fin d.fixed.length, z (cBI N c w i (d.fixed[k.val]'k.isLt)) ≠ d.assign (d.fixed[k.val]'k.isLt) := by
    by_contra hno; push Not at hno; have ht : d.mem (fun j => z (cBI N c w i j)) = true := mAlli fun u hu => by
      obtain ⟨idx, hlt, rfl⟩ := mem_iff_getElem.mp hu; exact beq_iff_eq.mpr (hno ⟨idx, hlt⟩)
    rw [ht] at hf; cases hf
  obtain ⟨k0, hk0⟩ := hex
  let S := Finset.univ.filter fun k : Fin d.fixed.length =>
    z (cBI N c w i (d.fixed[k.val]'k.isLt)) ≠ d.assign (d.fixed[k.val]'k.isLt)
  have hne : S.Nonempty := ⟨k0, fFMi ⟨fMU, hk0⟩⟩; let kMin := S.min' hne
  have hkMin_ne := (fFMe (Finset.min'_mem _ hne)).2; refine ⟨kMin, fun p hp => ?_⟩; rcases mApe hp with hL | hR
  · obtain ⟨t, _, rfl⟩ := mMpe hL; by_contra hbad
    let kt : Fin d.fixed.length := ⟨t.val, Nat.lt_trans t.isLt kMin.isLt⟩
    exact absurd (Finset.min'_le _ kt (fFMi ⟨fMU, hbad⟩)) (not_le_of_gt (show kt < kMin from t.isLt))
  · rcases mSge hR with rfl; exact bNeNot (by simpa using hkMin_ne)
private theorem csFDisj {N c w : Nat} (i : Fin c) (d : SC N Bool) {k₁ k₂ : Fin d.fixed.length} (hne : k₁ ≠ k₂)
    (z : Asg (csBits N c w)) (h1 : ∀ p ∈ cFR (w := w) i d k₁, z p.1 = p.2)
    (h2 : ∀ p ∈ cFR (w := w) i d k₂, z p.1 = p.2) : False := by
  have hk1 := h1 _ (mAR mCS); have hk2 := h2 _ (mAR mCS)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt <;>
    [have hm := h2 _ (mAL (mMpi ⟨⟨k₁.val, hlt⟩, mR, rfl⟩)); have hm := h1 _ (mAL (mMpi ⟨⟨k₂.val, hgt⟩, mR, rfl⟩))] <;>
    [rw [hk1] at hm; rw [hk2] at hm] <;> [cases d.assign (d.fixed[k₁.val]'k₁.isLt) <;> simp at hm;
      cases d.assign (d.fixed[k₂.val]'k₂.isLt) <;> simp at hm]
private abbrev cPt {N : Nat} (c w : Nat) (ℓ : Fin (2 ^ c)) (i : Fin c) (z : Assignment (csBits N c w)) : Nat :=
  bitsToNat w fun k => z (cBit N c w ℓ i k)
private abbrev cBk {N : Nat} (c w : Nat) (i : Fin c) (z : Assignment (csBits N c w)) : Assignment N :=
  fun j => z (cBI N c w i j)
private theorem cTO {N : Nat} {g : Asg N → Bool} {c w : Nat} (ℓ : Fin (2 ^ c))
    (z : Asg (csBits N c w)) (hg : ∀ i : Fin c, g (cBk c w i z) = Nat.testBit ℓ.val i.val) : csET g c w z = ℓ := by
  apply Fin.ext; dsimp only [csET]; rw [show (fun i => g (cBk c w i z)) = natToBits c ℓ.val from funext hg]
  exact bitsToNat_natToBits c ℓ.val ℓ.isLt
private theorem cTI {N : Nat} (g : Asg N → Bool) (c w : Nat) (z : Asg (csBits N c w)) (i : Fin c) :
    g (cBk c w i z) = Nat.testBit (csET g c w z).val i.val :=
  congrFun (b2nInj (bitsToNat_natToBits c _ (csET g c w z).isLt).symm) i
section
variable {N dtLB u0 u1 c0 c1 w0 w1 : Nat} {g : Assignment N → Bool} (P : QueryProfile g dtLB u0 u1 c0 c1 w0 w1)
private abbrev csCL (c : Nat) (ℓ : Fin (2 ^ c)) (i : Fin c) : List (Subcube N Bool) :=
  if Nat.testBit ℓ.val i.val then P.cov1.cubes else P.cov0.cubes
private abbrev csPL (c : Nat) (ℓ : Fin (2 ^ c)) (i : Fin c) : List (Subcube N Bool) :=
  if Nat.testBit ℓ.val i.val then P.part1.cubes else P.part0.cubes
private theorem csCLLen {c w : Nat} (hw0 : P.cov0.cubes.length ≤ 2 ^ w) (hw1 : P.cov1.cubes.length ≤ 2 ^ w)
    (ℓ : Fin (2 ^ c)) (i : Fin c) : (csCL P c ℓ i).length ≤ 2 ^ w := by dsimp only [csCL]; split_ifs <;> assumption
private theorem csCLCod {c : Nat} (ℓ : Fin (2 ^ c)) (i : Fin c) (d : SC N Bool) (hd : d ∈ csCL P c ℓ i) :
    d.fixed.length ≤ max c0 c1 := by
  dsimp only [csCL] at hd; split_ifs at hd <;>
    [exact (P.cov1_codim d hd).trans (Nat.le_max_right c0 c1); exact (P.cov0_codim d hd).trans (Nat.le_max_left c0 c1)]
private theorem csCLMono {c : Nat} (ℓ : Fin (2 ^ c)) (i : Fin c) (d : SC N Bool) (hd : d ∈ csCL P c ℓ i)
    (x : Asg N) (hx : d.mem x = true) : g x = Nat.testBit ℓ.val i.val := by
  dsimp only [csCL] at hd; cases hb : Nat.testBit ℓ.val i.val <;>
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hd <;> [exact P.cov0.mono d hd x hx; exact P.cov1.mono d hd x hx]
private theorem csPLCod {c : Nat} (ℓ : Fin (2 ^ c)) (i : Fin c) (d : SC N Bool) (hd : d ∈ csPL P c ℓ i) :
    d.fixed.length ≤ max u0 u1 := by
  dsimp only [csPL] at hd
  split_ifs at hd <;> [exact (P.part1_codim d hd).trans (Nat.le_max_right u0 u1);
    exact (P.part0_codim d hd).trans (Nat.le_max_left u0 u1)]
private theorem csPLMono {c : Nat} (ℓ : Fin (2 ^ c)) (i : Fin c) (d : SC N Bool) (hd : d ∈ csPL P c ℓ i)
    (x : Asg N) (hx : d.mem x = true) : g x = Nat.testBit ℓ.val i.val := by
  dsimp only [csPL] at hd; cases hb : Nat.testBit ℓ.val i.val <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hd
  · exact P.part0.mono d hd x hx
  · exact P.part1.mono d hd x hx
private theorem csPLCov {c : Nat} (ℓ : Fin (2 ^ c)) (i : Fin c) (x : Asg N)
    (hx : g x = Nat.testBit ℓ.val i.val) : ∃ d ∈ csPL P c ℓ i, d.mem x = true := by
  dsimp only [csPL]; cases hb : Nat.testBit ℓ.val i.val <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    [exact P.part0.covers x (hb ▸ hx); exact P.part1.covers x (hb ▸ hx)]
private theorem csPLDisj {c : Nat} (ℓ : Fin (2 ^ c)) (i : Fin c) (a b : Nat) (ha : a < (csPL P c ℓ i).length)
    (hb : b < (csPL P c ℓ i).length) (hab : a ≠ b) (x : Asg N)
    (hx : (csAt (csPL P c ℓ i) a ha).mem x = true) : (csAt (csPL P c ℓ i) b hb).mem x = false := by
  by_cases ht : Nat.testBit ℓ.val i.val = true <;> simp only [csAt, csPL, ht, ↓reduceIte] at ha hb hx ⊢ <;>
    [exact P.part1.disjoint a b ha hb hab x hx; exact P.part0.disjoint a b ha hb hab x hx]
private theorem csCM {c : Nat} {ℓ i x b m L} (hb : b = Nat.testBit ℓ.val i.val)
    (hL : L = if b then P.cov1.cubes else P.cov0.cubes) (_h1 : m < L.length) (h2 : m < (csCL P c ℓ i).length) :
    L[m].mem x = (csAt (csCL P c ℓ i) m h2).mem x := by subst hb hL; rfl
private theorem csFB {c w : Nat} (ℓ : Fin (2 ^ c)) (i : Fin c) (a : Nat) (z : Asg (csBits N c w))
    (htgt : csET g c w z = ℓ) (hgi : g (cBk c w i z) = Nat.testBit ℓ.val i.val)
    (hale : (csCL P c ℓ i).length ≤ a) (hptr : cPt c w ℓ i z = a) : csLift g P.cov0 P.cov1 c w z = false := by
  dsimp only [csLift]; rw [htgt]; cases z (cVI N c w ℓ) <;> [simp; skip]
  simp only [Bool.true_and, all_eq_false]; refine ⟨i, mR, ?_⟩
  have hcub : (if g (cBk c w i z) then P.cov1.cubes else P.cov0.cubes) = csCL P c ℓ i := by dsimp only [csCL]; rw [hgi]
  have hnot : ¬ bitsToNat w (fun k => z (cBit N c w ℓ i k)) <
      (if g (cBk c w i z) then P.cov1.cubes else P.cov0.cubes).length := by
    dsimp only [cPt] at hptr; rw [hptr, hcub]; omega
  simp [hnot]
private theorem csFF {c w : Nat} (ℓ : Fin (2 ^ c)) (i : Fin c) (m : Nat) (z : Asg (csBits N c w))
    (htgt : csET g c w z = ℓ) (hgi : g (cBk c w i z) = Nat.testBit ℓ.val i.val) (hm : m < (csCL P c ℓ i).length)
    (hptr : cPt c w ℓ i z = m) (hfail : (csAt (csCL P c ℓ i) m hm).mem (cBk c w i z) = false) :
    csLift g P.cov0 P.cov1 c w z = false := by
  dsimp only [csLift]; rw [htgt]; cases z (cVI N c w ℓ) <;> [simp; skip]
  simp only [Bool.true_and, all_eq_false]; refine ⟨i, mR, ?_⟩
  have hcub : (if g (cBk c w i z) then P.cov1.cubes else P.cov0.cubes) = csCL P c ℓ i := by dsimp only [csCL]; rw [hgi]
  have hlt : m < (if g (cBk c w i z) then P.cov1.cubes else P.cov0.cubes).length := hcub ▸ hm
  dsimp only [cPt] at hptr; rw [hptr]; simp only [hlt, ↓reduceDIte]
  exact Bool.eq_false_iff.mp ((csCM P hgi rfl hlt hm).trans hfail)
private abbrev csE1 (c : Nat) := (ℓ : Fin (2 ^ c)) × (∀ i : Fin c, Fin (csCL P c ℓ i).length)
private def csS1 (c : Nat) : List (csE1 P c) :=
  (finRange (2 ^ c)).flatMap fun ℓ => (lfp fun i => (csCL P c ℓ i).length).map fun ms => ⟨ℓ, ms⟩
private def csR1 (c w : Nat) : csE1 P c → List (Fin (csBits N c w) × Bool)
  | ⟨ℓ, ms⟩ => cBR (fun i => csAt (csCL P c ℓ i) (ms i).val (ms i).isLt) ++
      (cVI N c w ℓ, true) :: (finRange c).flatMap fun i => cPR ℓ i (ms i).val
private theorem csLP1_mono {c w : Nat} (hw0 : P.cov0.cubes.length ≤ 2 ^ w) (hw1 : P.cov1.cubes.length ≤ 2 ^ w)
    (c' : SC (csBits N c w) Bool) (hc' : c' ∈ (csS1 P c).filterMap fun e => subcubeOfReqs true (csR1 P c w e))
    (z : Asg (csBits N c w)) (hz : c'.mem z = true) : csLift g P.cov0 P.cov1 c w z = true := by
  obtain ⟨⟨ℓ, ms⟩, _, hreq⟩ := mFmpe hc'; have hfa := (sorMem hreq z).mp hz
  have hblk := (cBM _ z).mp fun p hp => hfa p (mAL hp); have hvld : z (cVI N c w ℓ) = true := hfa _ (mAR mCS)
  have hgi : ∀ i, g (cBk c w i z) = Nat.testBit ℓ.val i.val :=
    fun i => csCLMono P ℓ i _ (getElem_mem (ms i).isLt) _ (hblk i)
  dsimp only [csLift]; rw [cTO ℓ z hgi, hvld, Bool.true_and, all_eq_true]; intro i _
  have hptr : cPt c w ℓ i z = (ms i).val := (cPM ℓ i ((ms i).isLt.trans_le (csCLLen P hw0 hw1 ℓ i)) z).mp
    fun p hp => hfa p (mAR (mem_cons_of_mem _ (mFMi ⟨i, mR, hp⟩)))
  have hlt : (ms i).val < (if g (cBk c w i z) then P.cov1.cubes else P.cov0.cubes).length := by
    rw [show (if g (cBk c w i z) then P.cov1.cubes else P.cov0.cubes) = csCL P c ℓ i by dsimp only [csCL]; rw [hgi i]]
    exact (ms i).isLt
  dsimp only [cPt] at hptr; rw [hptr]; simp only [hlt, ↓reduceDIte]
  exact (csCM P (hgi i) rfl hlt (ms i).isLt).trans (hblk i)
private theorem csLP1_cov {c w : Nat} (hw0 : P.cov0.cubes.length ≤ 2 ^ w) (hw1 : P.cov1.cubes.length ≤ 2 ^ w)
    (z : Asg (csBits N c w)) (hz : csLift g P.cov0 P.cov1 c w z = true) :
    ∃ c' ∈ (csS1 P c).filterMap fun e => subcubeOfReqs true (csR1 P c w e), c'.mem z = true := by
  dsimp only [csLift] at hz; obtain ⟨hvld, hall⟩ := Bool.and_eq_true_iff.mp hz; let ℓ := csET g c w z
  have hall' := mAlle hall
  have hex : ∀ i : Fin c, ∃ m : Fin (csCL P c ℓ i).length, cPt c w ℓ i z = m.val ∧
      (cAt (csCL P c ℓ i) m).mem (cBk c w i z) = true := fun i => by
    have hi := hall' i mR; set b := g fun j => z (cBI N c w i j); set mNat := bitsToNat w fun k => z (cBit N c w ℓ i k)
    by_cases hlt : mNat < (if b then P.cov1.cubes else P.cov0.cubes).length
    · simp only [hlt, ↓reduceDIte] at hi
      have hcub : (if b then P.cov1.cubes else P.cov0.cubes) = csCL P c ℓ i :=
        (by dsimp only [csCL]; rw [← cTI g c w z i])
      exact ⟨⟨mNat, hcub ▸ hlt⟩, rfl, (csCM P (cTI g c w z i) rfl hlt (hcub ▸ hlt)).symm.trans hi⟩
    · simp only [hlt, ↓reduceDIte] at hi; cases hi
  choose ms hms_bit hms_mem using hex; have hok : ∀ p ∈ csR1 P c w ⟨ℓ, ms⟩, z p.1 = p.2 := fun p hp =>
    (mApe hp).elim (fun hL => (cBM _ z).mpr hms_mem p hL) fun hR => (mem_cons.mp hR).elim (fun e => e ▸ hvld)
      fun hptr => by
        obtain ⟨i, _, hpi⟩ := mFMe hptr
        exact (cPM ℓ i ((ms i).isLt.trans_le (csCLLen P hw0 hw1 ℓ i)) z).mpr (hms_bit i) p hpi
  obtain ⟨rc, hreq, hrcm⟩ := sorComp true (csR1 P c w ⟨ℓ, ms⟩) z hok
  exact ⟨rc, mFmpi ⟨_, mFMi ⟨ℓ, mR, mMpi ⟨ms, mem_lfp _ ms, rfl⟩⟩, hreq⟩, hrcm⟩
private theorem csLP1_disj {c w : Nat} (hw0 : P.cov0.cubes.length ≤ 2 ^ w) (hw1 : P.cov1.cubes.length ≤ 2 ^ w) :
    let cs := (csS1 P c).filterMap fun e => subcubeOfReqs true (csR1 P c w e)
    ∀ i j (hi : i < cs.length) (hj : j < cs.length), i ≠ j → ∀ z : Asg (csBits N c w),
      cs[i].mem z = true → cs[j].mem z = false :=
  lfmDisj _ (csS1 P c) _ rfl (ndSigmaFM _ (nodup_finRange _) _ fun _ =>
    lfpNd _) fun ⟨ℓ1, ms1⟩ _ ⟨ℓ2, ms2⟩ _ hne _ _ h1 h2 z hz => by
    by_contra hmt; have hf1 := (sorMem h1 z).mp hz; have hf2 := (sorMem h2 z).mp (Bool.eq_true_of_not_eq_false hmt)
    have hb1 := (cBM _ z).mp fun p hp => hf1 p (mAL hp); have hb2 := (cBM _ z).mp fun p hp => hf2 p (mAL hp)
    have hℓ := (cTO ℓ1 z fun i => csCLMono P ℓ1 i _ (getElem_mem (ms1 i).isLt) _ (hb1 i)).symm.trans
      (cTO ℓ2 z fun i => csCLMono P ℓ2 i _ (getElem_mem (ms2 i).isLt) _ (hb2 i))
    subst hℓ; apply hne; congr 1; funext i
    have ptrEq : ∀ (ms : ∀ i : Fin c, Fin (csCL P c ℓ1 i).length),
        (∀ p ∈ csR1 P c w ⟨ℓ1, ms⟩, z p.1 = p.2) → cPt c w ℓ1 i z = (ms i).val := fun ms hf =>
      (cPM ℓ1 i ((ms i).isLt.trans_le (csCLLen P hw0 hw1 ℓ1 i)) z).mp fun p hp =>
        hf p (mAR (mem_cons_of_mem _ (mFMi ⟨i, mR, hp⟩)))
    exact Fin.ext ((ptrEq ms1 hf1).symm.trans (ptrEq ms2 hf2))
private def csLP1 (c w : Nat) (hw0 : P.cov0.cubes.length ≤ 2 ^ w) (hw1 : P.cov1.cubes.length ≤ 2 ^ w) :
    USP (csLift g P.cov0 P.cov1 c w) true where
  cubes := (csS1 P c).filterMap fun e => subcubeOfReqs true (csR1 P c w e)
  mono := csLP1_mono P hw0 hw1; covers := csLP1_cov P hw0 hw1; disjoint := csLP1_disj P hw0 hw1
private theorem csLP1_codim {c w : Nat} (hw0 : P.cov0.cubes.length ≤ 2 ^ w) (hw1 : P.cov1.cubes.length ≤ 2 ^ w)
    (c' : SC (csBits N c w) Bool) (hc' : c' ∈ (csLP1 P c w hw0 hw1).cubes) : c'.fixed.length ≤ c * max c0 c1 + 1 + c *
      w := by
  obtain ⟨⟨ℓ, ms⟩, _, hreq⟩ := mFmpe hc'; refine (sorLen hreq).trans ?_; dsimp only [csR1]
  rw [length_append, length_cons]
  have hb := csBLen (w := w) (fun i => csAt (csCL P c ℓ i) (ms i).val (ms i).isLt) fun i =>
    csCLCod P ℓ i _ (getElem_mem (ms i).isLt)
  have hptr : ((finRange c).flatMap fun i => cPR (N := N) (w := w) ℓ i (ms i).val).length ≤ c * w :=
    (fmLenLe _ (finRange c) w fun _ _ => by simp [cPR]).trans (by simp)
  omega
private theorem csLP1_len {c w : Nat} (hw0 : P.cov0.cubes.length ≤ 2 ^ w) (hw1 : P.cov1.cubes.length ≤ 2 ^ w) :
    (csLP1 P c w hw0 hw1).cubes.length ≤ 2 ^ (c + c * w) := by
  refine (length_filterMap_le _ _).trans ?_
  have hsub : ∀ ℓ ∈ finRange (2 ^ c), ((lfp fun i => (csCL P c ℓ i).length).map fun ms =>
      (⟨ℓ, ms⟩ : csE1 P c)).length ≤ 2 ^ (c * w) := fun ℓ _ => by
    rw [length_map]
    exact (lfpLen _ (2 ^ w) fun i => csCLLen P hw0 hw1 ℓ i).trans_eq (by rw [← Nat.pow_mul, Nat.mul_comm])
  exact (fmLenLe _ (finRange (2 ^ c)) (2 ^ (c * w)) hsub).trans (by simp [Nat.pow_add])
private def csPB0 (c w : Nat) (ℓ : Fin (2 ^ c)) (cs : Fin c → SC N Bool) : List (List (Fin (csBits N c w) × Bool)) :=
  [cBR cs ++ [(cVI N c w ℓ, false)]] ++ ((finRange c).flatMap fun i =>
    ((finRange (2 ^ w)).filter fun a => decide ((csCL P c ℓ i).length ≤ a.val)).map fun a => cBR cs ++ cPR ℓ i a.val) ++
  ((finRange c).flatMap fun i => (finRange (csCL P c ℓ i).length).flatMap fun m => let d := cAt (csCL P c ℓ i) m
    d.fixed.map fun j => cBR cs ++ cPR ℓ i m.val ++ [(cBI N c w i j, !d.assign j)])
private def csS0C (c w : Nat) : List (List (Fin (csBits N c w) × Bool)) :=
    (finRange (2 ^ c)).flatMap fun ℓ => (dlp c (csCL P c ℓ)).flatMap (csPB0 P c w ℓ)
private theorem csLC0_mono {c w : Nat} (hw0 : P.cov0.cubes.length ≤ 2 ^ w) (hw1 : P.cov1.cubes.length ≤ 2 ^ w)
    (c' : SC (csBits N c w) Bool) (hc' : c' ∈ (csS0C P c w).filterMap (subcubeOfReqs false))
    (z : Asg (csBits N c w)) (hz : c'.mem z = true) : csLift g P.cov0 P.cov1 c w z = false := by
  obtain ⟨reqs, hreqs, hreq⟩ := mFmpe hc'; have hfa := (sorMem hreq z).mp hz
  obtain ⟨ℓ, _, hmap1⟩ := mFMe hreqs; obtain ⟨cs, hcs, hp⟩ := mFMe hmap1; have hcs_m := (mem_dlp _ cs).mp hcs
  rcases mApe hp with hp12 | hp3
  · rcases mApe hp12 with hp1 | hp2
    · rcases mSge hp1 with rfl; have hblk := (cBM cs z).mp fun p h => hfa p (mAL h)
      have hvld : z (cVI N c w ℓ) = false := hfa _ (mAR mCS); dsimp only [csLift]
      rw [cTO ℓ z fun i => csCLMono P ℓ i _ (hcs_m i) _ (hblk i), hvld, Bool.false_and]
    · obtain ⟨i, _, hm⟩ := mFMe hp2; obtain ⟨a, ha, rfl⟩ := mMpe hm; have hblk := (cBM cs z).mp fun p h => hfa p (mAL h)
      exact csFB P ℓ i a.val z (cTO ℓ z fun i' => csCLMono P ℓ i' _ (hcs_m i') _ (hblk i'))
        (csCLMono P ℓ i (cs i) (hcs_m i) _ (hblk i)) (by simpa using (mFle ha).2)
        ((cPM ℓ i a.isLt z).mp fun p h => hfa p (mAR h))
  · obtain ⟨i, _, hm1⟩ := mFMe hp3; obtain ⟨m, _, hm2⟩ := mFMe hm1; obtain ⟨j, hj, rfl⟩ := mMpe hm2
    have hblk := (cBM cs z).mp fun p h => hfa p (mAL (mAL h))
    have hbit : z (cBI N c w i j) = !(cAt (csCL P c ℓ i) m).assign j := hfa _ (mAR mCS)
    have hfalse : (cAt (csCL P c ℓ i) m).mem (cBk c w i z) = false := by
      dsimp only [Subcube.mem]; by_contra hmt; have ht := eq_of_beq (mAlle (Bool.eq_true_of_not_eq_false hmt) j hj)
      dsimp only [cBk] at ht; rw [hbit] at ht; cases (cAt (csCL P c ℓ i) m).assign j <;> simp at ht
    exact csFF P ℓ i m.val z (cTO ℓ z fun i' => csCLMono P ℓ i' _ (hcs_m i') _ (hblk i'))
      (csCLMono P ℓ i (cs i) (hcs_m i) _ (hblk i)) m.isLt
      ((cPM ℓ i (m.isLt.trans_le (csCLLen P hw0 hw1 ℓ i)) z).mp fun p h => hfa p (mAL (mAR h))) hfalse
private theorem csLC0_cov {c w : Nat} (_hw0 : P.cov0.cubes.length ≤ 2 ^ w) (_hw1 : P.cov1.cubes.length ≤ 2 ^ w)
    (z : Asg (csBits N c w)) (hz : csLift g P.cov0 P.cov1 c w z = false) :
    ∃ c' ∈ (csS0C P c w).filterMap (subcubeOfReqs false), c'.mem z = true := by
  dsimp only [csLift] at hz; let ℓ := csET g c w z
  have hex_cs : ∀ i : Fin c, ∃ d ∈ csCL P c ℓ i, d.mem (cBk c w i z) = true := fun i => by
    dsimp only [csCL]; cases hb : Nat.testBit ℓ.val i.val <;>
      [exact P.cov0.covers _ (by rw [cTI g c w z i, hb]); exact P.cov1.covers _ (by rw [cTI g c w z i, hb])]
  choose cs hcs_m hcs_ok using hex_cs; have hcs_in := (mem_dlp _ cs).mpr hcs_m
  have hblk_ok := (cBM (w := w) cs z).mpr hcs_ok
  cases hv : z (cVI N c w ℓ) with
  | false =>
      obtain ⟨rc, hreq, hrcm⟩ := sorComp false (cBR (w := w) cs ++ [(cVI N c w ℓ, false)]) z fun p hp =>
        (mApe hp).elim (hblk_ok p) fun hR => by rcases mSge hR with rfl; exact hv
      exact ⟨rc, mFmpi ⟨_, mFMi ⟨ℓ, mR, mFMi ⟨cs, hcs_in, mAL (mAL mCS)⟩⟩, hreq⟩, hrcm⟩
  | true =>
      rw [hv, Bool.true_and, all_eq_false] at hz; obtain ⟨i, _, hi⟩ := hz; let mNat := cPt c w ℓ i z
      have hm_lt := bitsToNat_lt w (fun k => z (cBit N c w ℓ i k))
      let cub := if g (cBk c w i z) then P.cov1.cubes else P.cov0.cubes
      have hcub : cub = csCL P c ℓ i := by dsimp only [cub, csCL]; rw [cTI g c w z i]
      by_cases hlen : (csCL P c ℓ i).length ≤ mNat
      · let a : Fin (2 ^ w) := ⟨mNat, hm_lt⟩; let r := cBR (w := w) cs ++ cPR ℓ i a.val
        obtain ⟨rc, hreq, hrcm⟩ := sorComp false r z fun p hp =>
          (mApe hp).elim (hblk_ok p) fun hR => (cPM ℓ i a.isLt z).mpr rfl p hR
        exact ⟨rc, mFmpi ⟨r, mFMi ⟨ℓ, mR, mFMi ⟨cs, hcs_in,
          mAL (mAR (mFMi ⟨i, mR, mMpi ⟨a, mFli ⟨mR, by simp [a, hlen]⟩, rfl⟩⟩))⟩⟩, hreq⟩, hrcm⟩
      · have hm_in : mNat < (csCL P c ℓ i).length := by omega
        let m : Fin (csCL P c ℓ i).length := ⟨mNat, hm_in⟩; let d := cAt (csCL P c ℓ i) m
        have hdm : d.mem (cBk c w i z) = false := by
          have hlt' : mNat < cub.length := hcub ▸ hm_in
          have hi' : (if h : mNat < cub.length then (cub[mNat]'h).mem (cBk c w i z) else false) = false :=
            Bool.eq_false_iff.mpr hi
          simp only [hlt', ↓reduceDIte] at hi'; exact (csCM P (cTI g c w z i) rfl hlt' m.isLt).symm.trans hi'
        obtain ⟨j, hj, hjb⟩ : ∃ j ∈ d.fixed, z (cBI N c w i j) = !d.assign j := by
          by_contra hno; push Not at hno; dsimp only [Subcube.mem] at hdm
          rw [mAlli fun j hj => beq_iff_eq.mpr (bNeNot (hno j hj))] at hdm; cases hdm
        let r := cBR (w := w) cs ++ cPR ℓ i m.val ++ [(cBI N c w i j, !d.assign j)]
        obtain ⟨rc, hreq, hrcm⟩ := sorComp false r z fun p hp => (mApe hp).elim (fun hL => (mApe hL).elim (hblk_ok p)
          fun h2 => (cPM ℓ i hm_lt z).mpr rfl p h2) fun hR => by rcases mSge hR with rfl; exact hjb
        exact ⟨rc, mFmpi ⟨r, mFMi ⟨ℓ, mR, mFMi ⟨cs, hcs_in,
          mAR (mFMi ⟨i, mR, mFMi ⟨m, mR, mMpi ⟨j, hj, rfl⟩⟩⟩)⟩⟩, hreq⟩, hrcm⟩
private def csLC0 (c w : Nat) (hw0 : P.cov0.cubes.length ≤ 2 ^ w) (hw1 : P.cov1.cubes.length ≤ 2 ^ w) :
    SCC (csLift g P.cov0 P.cov1 c w) false where
  cubes := (csS0C P c w).filterMap (subcubeOfReqs false)
  mono := csLC0_mono P hw0 hw1; covers := csLC0_cov P hw0 hw1
private theorem csLC0_codim {c w : Nat} (hw0 : P.cov0.cubes.length ≤ 2 ^ w) (hw1 : P.cov1.cubes.length ≤ 2 ^ w)
    (c' : SC (csBits N c w) Bool) (hc' : c' ∈ (csLC0 P c w hw0 hw1).cubes) : c'.fixed.length ≤ c * max c0 c1 + w + 1
      := by
  obtain ⟨reqs, hreqs, hreq⟩ := mFmpe hc'; obtain ⟨ℓ, _, hm1⟩ := mFMe hreqs; obtain ⟨cs, hcs, hp⟩ := mFMe hm1
  have hb := csBLen (w := w) cs fun i => csCLCod P ℓ i _ ((mem_dlp _ cs).mp hcs i)
  refine (sorLen hreq).trans ?_; rcases mApe hp with hp12 | hp3
  · rcases mApe hp12 with hp1 | hp2
    · rcases mSge hp1 with rfl; rw [length_append, length_singleton]; omega
    · obtain ⟨i, _, hm⟩ := mFMe hp2; obtain ⟨a, _, rfl⟩ := mMpe hm
      rw [length_append]; simp only [cPR, length_map, length_finRange]; omega
  · obtain ⟨i, _, hm1'⟩ := mFMe hp3; obtain ⟨m, _, hm2'⟩ := mFMe hm1'; obtain ⟨j, _, rfl⟩ := mMpe hm2'
    rw [length_append, length_append, length_singleton]; simp only [cPR, length_map, length_finRange]; omega
private theorem csLC0_len {c w : Nat} (hw0 : P.cov0.cubes.length ≤ 2 ^ w) (hw1 : P.cov1.cubes.length ≤ 2 ^ w) :
    (csLC0 P c w hw0 hw1).cubes.length ≤ 2 ^ (c + c * w + w + Nat.clog 2 (1 + c * (max c0 c1 + 1))) := by
  refine (length_filterMap_le _ _).trans ?_
  have hper : ∀ ℓ cs, (csPB0 P c w ℓ cs).length ≤ 2 ^ w * (1 + c * (max c0 c1 + 1)) := fun ℓ cs => by
    dsimp only [csPB0]; rw [length_append, length_append, length_singleton]
    have h2 : ((finRange c).flatMap fun i => ((finRange (2 ^ w)).filter fun a =>
        decide ((csCL P c ℓ i).length ≤ a.val)).map fun a => cBR (w := w) cs ++ cPR (w := w) ℓ i a.val).length ≤
        c * 2 ^ w := (fmLenLe _ (finRange c) (2 ^ w) fun _ _ => by
      rw [length_map]; exact (length_filter_le _ _).trans (by simp)).trans (by simp)
    have h3 : ((finRange c).flatMap fun i => (finRange (csCL P c ℓ i).length).flatMap fun m =>
        let d := cAt (csCL P c ℓ i) m
        d.fixed.map fun j => cBR (w := w) cs ++ cPR (w := w) ℓ i m.val ++ [(cBI N c w i j, !d.assign j)]).length ≤
        c * (2 ^ w * max c0 c1) := (fmLenLe _ (finRange c) (2 ^ w * max c0 c1) fun i _ =>
      (fmLenLe _ (finRange (csCL P c ℓ i).length) (max c0 c1) fun m _ => by
        rw [length_map]; exact csCLCod P ℓ i _ (getElem_mem m.isLt)).trans
      (by rw [length_finRange]; exact mlR _ (csCLLen P hw0 hw1 ℓ i))).trans (by simp)
    refine (adL (adL (Nat.one_le_two_pow : 1 ≤ 2 ^ w) h2) h3).trans_eq ?_
    rw [Nat.mul_add c (max c0 c1) 1, Nat.mul_one, Nat.mul_add (2 ^ w) 1, Nat.mul_one,
      Nat.mul_add (2 ^ w) (c * max c0 c1) c, ← Nat.mul_assoc (2 ^ w) c (max c0 c1), Nat.mul_comm (2 ^ w) c,
      Nat.add_comm (c * 2 ^ w * max c0 c1) (c * 2 ^ w), ← Nat.add_assoc, Nat.mul_assoc c (2 ^ w) (max c0 c1)]
  have hsum1 : ∀ ℓ, ((dlp c (csCL P c ℓ)).flatMap (csPB0 P c w ℓ)).length ≤
      2 ^ (c * w + w) * (1 + c * (max c0 c1 + 1)) := fun ℓ => (fmLenLe _ _ _ fun cs _ => hper ℓ cs).trans
    ((mlR _ ((dlpLen c (csCL P c ℓ) (2 ^ w) (csCLLen P hw0 hw1 ℓ)).trans_eq
      (by rw [← Nat.pow_mul, Nat.mul_comm]))).trans_eq (by rw [← Nat.mul_assoc, ← Nat.pow_add]))
  have hsum2 : (csS0C P c w).length ≤ 2 ^ (c + c * w + w) * (1 + c * (max c0 c1 + 1)) :=
    (fmLenLe _ (finRange (2 ^ c)) _ fun ℓ _ => hsum1 ℓ).trans_eq
      (by rw [length_finRange, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_assoc])
  exact (hsum2.trans (mlL _ (Nat.le_pow_clog (by decide : 1 < 2) _))).trans_eq (Nat.pow_add _ _ _).symm
private abbrev csTP (c : Nat) (ℓ : Fin (2 ^ c)) (i : Fin c) :=
  (m : Fin (csCL P c ℓ i).length) × Fin (cAt (csCL P c ℓ i) m).fixed.length
private abbrev csTail (c w : Nat) (ℓ : Fin (2 ^ c)) (i : Fin c) := Fin (2 ^ w) ⊕ csTP P c ℓ i
private def cTL (c w : Nat) (ℓ : Fin (2 ^ c)) (i : Fin c) : List (csTail P c w ℓ i) :=
  (((finRange (2 ^ w)).filter fun a => decide ((csCL P c ℓ i).length ≤ a.val)).map Sum.inl) ++
  (((finRange (csCL P c ℓ i).length).flatMap fun m =>
    (finRange (cAt (csCL P c ℓ i) m).fixed.length).map fun k => (⟨m, k⟩ : csTP P c ℓ i)).map Sum.inr)
private abbrev csFT (c w : Nat) (ℓ : Fin (2 ^ c)) :=
  Option ((i : Fin c) × (∀ r : Fin i.val, Fin (csCL P c ℓ (ltFin i r)).length) × csTail P c w ℓ i)
private def cFS (c w : Nat) (ℓ : Fin (2 ^ c)) : List (csFT P c w ℓ) := none :: ((finRange c).flatMap fun i =>
  ((lfp fun r : Fin i.val => (csCL P c ℓ (ltFin i r)).length).flatMap fun ms => (cTL P c w ℓ i).map fun tl =>
    (ms, tl)).map fun u => (⟨i, u⟩ : Σ _ : Fin c, _)).map Option.some
private abbrev cE0 (c w : Nat) := (ℓ : Fin (2 ^ c)) × ((∀ i : Fin c, Fin (csPL P c ℓ i).length) × csFT P c w ℓ)
private def cS0P (c w : Nat) : List (cE0 P c w) := (finRange (2 ^ c)).flatMap fun ℓ =>
  ((lfp fun i => (csPL P c ℓ i).length).flatMap fun ps => (cFS P c w ℓ).map fun ft => (ps, ft)).map fun u =>
    (⟨ℓ, u⟩ : cE0 P c w)
private def csTR (c w : Nat) (ℓ : Fin (2 ^ c)) (i : Fin c) : csTail P c w ℓ i → List (Fin (csBits N c w) × Bool)
  | .inl a => cPR ℓ i a.val | .inr ⟨m, k⟩ => cPR ℓ i m.val ++ cFR i (cAt (csCL P c ℓ i) m) k
private def csR0 (c w : Nat) : cE0 P c w → List (Fin (csBits N c w) × Bool)
  | ⟨ℓ, ps, ft⟩ => cBR (fun i => cAt (csPL P c ℓ i) (ps i)) ++ match ft with
    | none => [(cVI N c w ℓ, false)]
    | some ⟨i, ms, tl⟩ => [(cVI N c w ℓ, true)] ++ ((finRange i.val).flatMap fun r => let r' := ltFin i r
        cPR ℓ r' (ms r).val ++ cSR r' (cAt (csCL P c ℓ r') (ms r))) ++ csTR P c w ℓ i tl
private theorem csS0Nd (c w : Nat) : (cS0P P c w).Nodup := by
  have htail : ∀ ℓ i, (cTL P c w ℓ i).Nodup := fun ℓ i => List.nodup_append.mpr
    ⟨((nodup_finRange _).filter _).map fun _ _ h => Sum.inl.inj h,
     (ndSigmaFM (finRange _) (nodup_finRange _) _ fun _ => nodup_finRange _).map fun _ _ h => Sum.inr.inj h,
     fun _ hx _ hy hxy => by obtain ⟨_, _, rfl⟩ := mMpe hx; obtain ⟨_, _, rfl⟩ := mMpe hy; exact Sum.inl_ne_inr hxy⟩
  have hfail : ∀ ℓ, (cFS P c w ℓ).Nodup := fun ℓ => nodup_cons.mpr ⟨(fun h => by obtain ⟨_, _, hc⟩ := mMpe h; cases hc),
    (ndSigmaFM _ (nodup_finRange _) _ fun i => ndProdFM _ (lfpNd _) _ fun _ => htail ℓ i).map fun _ _ h =>
      Option.some.inj h⟩
  exact ndSigmaFM _ (nodup_finRange _) _ fun ℓ => ndProdFM _ (lfpNd _) _ fun _ => hfail ℓ
private def ftOk {c w ℓ} : csFT P c w ℓ → Prop
  | none => True | some ⟨i, _, .inl a⟩ => (csCL P c ℓ i).length ≤ a.val | some ⟨_, _, .inr _⟩ => True
private theorem cFS_ok {c w ℓ ft} (hft : ft ∈ cFS P c w ℓ) : ftOk P ft := by
  rcases mem_cons.mp hft with rfl | hsome; · trivial
  obtain ⟨u, hu, rfl⟩ := mMpe hsome; obtain ⟨i, _, hi1⟩ := mFMe hu; obtain ⟨u', hu', rfl⟩ := mMpe hi1
  obtain ⟨_, _, hm3⟩ := mFMe hu'; obtain ⟨tl, htl, rfl⟩ := mMpe hm3; cases tl with | inr _ => trivial | inl a =>
    exact (mApe htl).elim (fun hL => by
      obtain ⟨a', ha', he⟩ := mMpe hL; have hd : (csCL P c ℓ i).length ≤ a'.val := of_decide_eq_true (mFle ha').2
      cases Sum.inl.inj he; exact hd) (fun hR => by obtain ⟨_, _, h2⟩ := mMpe hR; cases h2)
private theorem csInlLe {c w : Nat} {ℓ ps i ms a} (hmem : (⟨ℓ, ps, some ⟨i, ms, .inl a⟩⟩ : cE0 P c w) ∈ cS0P P c w) :
    (csCL P c ℓ i).length ≤ a.val := by
  obtain ⟨ℓ', _, hm1⟩ := mFMe hmem; obtain ⟨u, hu, heq⟩ := mMpe hm1; cases (heq : (⟨ℓ', u⟩ : cE0 P c w) = _)
  obtain ⟨_, _, hm2⟩ := mFMe hu; obtain ⟨ft, hft, hfeq⟩ := mMpe hm2; cases (Prod.mk.inj hfeq).2; exact cFS_ok P hft
private theorem csMS0 {c w : Nat} (ℓ ps ft) (hft : ft ∈ cFS P c w ℓ) : (⟨ℓ, ps, ft⟩ : cE0 P c w) ∈ cS0P P c w :=
  mFMi ⟨ℓ, mR, mMpi ⟨_, mFMi ⟨ps, mem_lfp _ ps, mMpi ⟨ft, hft, rfl⟩⟩, rfl⟩⟩
private theorem csMF {c w : Nat} (ℓ i ms tl) (htl : tl ∈ cTL P c w ℓ i) : some ⟨i, ms, tl⟩ ∈ cFS P c w ℓ :=
  mem_cons_of_mem _ (mMpi ⟨_, mFMi ⟨i, mR, mMpi ⟨_, mFMi ⟨ms, mem_lfp _ ms, mMpi ⟨tl, htl, rfl⟩⟩, rfl⟩⟩, rfl⟩)
private theorem csR0_pref {c w : Nat} (hw0 : P.cov0.cubes.length ≤ 2 ^ w) (hw1 : P.cov1.cubes.length ≤ 2 ^ w)
    {ℓ ps i ms tl z} (hf : ∀ p ∈ csR0 P c w ⟨ℓ, ps, some ⟨i, ms, tl⟩⟩, z p.1 = p.2) (r : Fin i.val) :
    cPt c w ℓ (ltFin i r) z = (ms r).val ∧
    (cAt (csCL P c ℓ (ltFin i r)) (ms r)).mem (cBk c w (ltFin i r) z) = true := by
  let r' := ltFin i r; have hr_mem : ∀ p ∈ cPR ℓ r' (ms r).val ++ cSR r' (cAt (csCL P c ℓ r') (ms r)),
    z p.1 = p.2 := fun p hp => hf p (mAR (mAL (mAR (mFMi ⟨r, mR, hp⟩))))
  exact ⟨(cPM ℓ r' ((ms r).isLt.trans_le (csCLLen P hw0 hw1 ℓ r')) z).mp (fun p hp => hr_mem p (mAL hp)),
    (cSM r' _ z).mp fun p hp => hr_mem p (mAR hp)⟩
private theorem csR0_noHit {c w : Nat} (hw0 : P.cov0.cubes.length ≤ 2 ^ w) (hw1 : P.cov1.cubes.length ≤ 2 ^ w)
    {ℓ ps i ms tl z} (hm_s : (⟨ℓ, ps, some ⟨i, ms, tl⟩⟩ : cE0 P c w) ∈ cS0P P c w)
    (hf : ∀ p ∈ csR0 P c w ⟨ℓ, ps, some ⟨i, ms, tl⟩⟩, z p.1 = p.2) (m' : Fin (csCL P c ℓ i).length)
    (hm_ptr : cPt c w ℓ i z = m'.val) (hm_mem : (cAt (csCL P c ℓ i) m').mem (cBk c w i z) = true) : False := by
  rcases tl with a | ⟨m, k⟩
  · have := (cPM ℓ i a.isLt z).mp fun p h => hf p (mAR (mAR h))
    exact absurd (m'.isLt.trans_le (csInlLe P hm_s))
      (by dsimp only [cPt] at hm_ptr; rw [← hm_ptr, this]; exact Nat.lt_irrefl _)
  · have hp2 := (cPM ℓ i (m.isLt.trans_le (csCLLen P hw0 hw1 ℓ i)) z).mp fun p h => hf p (mAR (mAR (mAL h)))
    have hmm : m = m' := Fin.ext (hp2.symm.trans hm_ptr); subst hmm
    have hfl := csFNot i (cAt (csCL P c ℓ i) m) k z fun p h => hf p (mAR (mAR (mAR h))); rw [hm_mem] at hfl; cases hfl
private theorem csR0_inrPtr {c w : Nat} (hw0 : P.cov0.cubes.length ≤ 2 ^ w) (hw1 : P.cov1.cubes.length ≤ 2 ^ w)
    {ℓ ps i ms z} (m0 : Fin (csCL P c ℓ i).length) (k0)
    (hf : ∀ p ∈ csR0 P c w ⟨ℓ, ps, some ⟨i, ms, .inr ⟨m0, k0⟩⟩⟩, z p.1 = p.2) : cPt c w ℓ i z = m0.val :=
  (cPM ℓ i (m0.isLt.trans_le (csCLLen P hw0 hw1 ℓ i)) z).mp fun p h => hf p (mAR (mAR (mAL h)))
private theorem csR0_inlPtr {c w : Nat} {ℓ ps i ms z} (a0 : Fin (2 ^ w))
    (hf : ∀ p ∈ csR0 P c w ⟨ℓ, ps, some ⟨i, ms, .inl a0⟩⟩, z p.1 = p.2) : cPt c w ℓ i z = a0.val :=
  (cPM ℓ i a0.isLt z).mp fun p h => hf p (mAR (mAR h))
private theorem csLP0_mono {c w : Nat} (hw0 : P.cov0.cubes.length ≤ 2 ^ w) (hw1 : P.cov1.cubes.length ≤ 2 ^ w)
    (c' : SC (csBits N c w) Bool) (hc' : c' ∈ (cS0P P c w).filterMap fun e => subcubeOfReqs false (csR0 P c w e))
    (z : Asg (csBits N c w)) (hz : c'.mem z = true) : csLift g P.cov0 P.cov1 c w z = false := by
  obtain ⟨⟨ℓ, ps, ft⟩, hm_s, hreq⟩ := mFmpe hc'; have hfa := (sorMem hreq z).mp hz
  have hblk := (cBM _ z).mp fun p h => hfa p (mAL h); have hgi : ∀ i, g (cBk c w i z) = Nat.testBit ℓ.val i.val :=
    fun i => csPLMono P ℓ i _ (getElem_mem (ps i).isLt) _ (hblk i)
  have htgt := cTO ℓ z hgi; rcases ft with _ | ⟨i, ms, tl⟩
  · have hvld : z (cVI N c w ℓ) = false := hfa _ (mAR mCS); dsimp only [csLift]; rw [htgt, hvld, Bool.false_and]
  · rcases tl with a | ⟨m, k⟩
    · exact csFB P ℓ i a.val z htgt (hgi i) (csInlLe P hm_s)
        ((cPM ℓ i a.isLt z).mp fun p hp => hfa p (mAR (mAR hp)))
    · exact csFF P ℓ i m.val z htgt (hgi i) m.isLt ((cPM ℓ i (m.isLt.trans_le (csCLLen P hw0 hw1 ℓ i)) z).mp
        fun p hp => hfa p (mAR (mAR (mAL hp)))) (csFNot i (cAt (csCL P c ℓ i) m) k z fun p hp =>
          hfa p (mAR (mAR (mAR hp))))
private theorem csLP0_cov {c w : Nat} (hw0 : P.cov0.cubes.length ≤ 2 ^ w) (hw1 : P.cov1.cubes.length ≤ 2 ^ w)
    (z : Asg (csBits N c w)) (hz : csLift g P.cov0 P.cov1 c w z = false) :
    ∃ c' ∈ (cS0P P c w).filterMap fun e => subcubeOfReqs false (csR0 P c w e), c'.mem z = true := by
  let ℓ := csET g c w z; have hex_p : ∀ i : Fin c, ∃ idx : Fin (csPL P c ℓ i).length,
      (cAt (csPL P c ℓ i) idx).mem (cBk c w i z) = true := fun i => by
    obtain ⟨d, hd, hdm⟩ := csPLCov P ℓ i _ (cTI g c w z i); obtain ⟨idx, hlt, hget⟩ := mem_iff_getElem.mp hd
    exact ⟨⟨idx, hlt⟩, by simpa [csAt, hget] using hdm⟩
  choose ps hps using hex_p; have hblk_ok := (cBM (w := w) _ z).mpr hps
  cases hv : z (cVI N c w ℓ) with
  | false =>
      obtain ⟨rc, hreq, hrcm⟩ := sorComp false (csR0 P c w ⟨ℓ, ps, none⟩) z fun p hp =>
        (mApe hp).elim (hblk_ok p) fun hR => by rcases mSge hR with rfl; exact hv
      exact ⟨rc, mFmpi ⟨⟨ℓ, ps, none⟩, csMS0 P ℓ ps none mCS, hreq⟩, hrcm⟩
  | true =>
      dsimp only [csLift] at hz; rw [hv, Bool.true_and, all_eq_false] at hz; obtain ⟨i0, _, hi0⟩ := hz
      let bad (i : Fin c) : Bool := let cub := if g (cBk c w i z) then P.cov1.cubes else P.cov0.cubes
        !(if h : cPt c w ℓ i z < cub.length then (cub[cPt c w ℓ i z]'h).mem (cBk c w i z) else false)
      obtain ⟨iMin, hiMin, hpref_b⟩ := firstTrueFin bad
        (by simp only [bad, Bool.not_eq_true']; exact Bool.eq_false_iff.mpr (by simpa [ℓ] using hi0))
      have hpref : ∀ r : Fin iMin.val, ∃ m : Fin (csCL P c ℓ (ltFin iMin r)).length, cPt c w ℓ (ltFin iMin r) z = m.val
          ∧ (cAt (csCL P c ℓ (ltFin iMin r)) m).mem (cBk c w (ltFin iMin r) z) = true := fun r => by
        let r' := ltFin iMin r; have hr_g := hpref_b r; dsimp only [bad] at hr_g; set mN := cPt c w ℓ r' z
        let cubR := if g (cBk c w r' z) then P.cov1.cubes else P.cov0.cubes
        have hcubR : cubR = csCL P c ℓ r' := by dsimp only [cubR, csCL]; rw [cTI g c w z r']
        have hdt : (if h : mN < cubR.length then (cubR[mN]'h).mem (cBk c w r' z) else false) = true := by
          simpa [cubR] using hr_g
        by_cases hlt : mN < cubR.length
        · simp only [hlt, ↓reduceDIte] at hdt
          exact ⟨⟨mN, hcubR ▸ hlt⟩, rfl, (csCM P (cTI g c w z r') rfl hlt (hcubR ▸ hlt)).symm.trans hdt⟩
        · simp only [hlt, ↓reduceDIte] at hdt; cases hdt
      choose ms hms_b hms_m using hpref; let mNat := cPt c w ℓ iMin z
      have hm_lt := bitsToNat_lt w (fun k => z (cBit N c w ℓ iMin k))
      have hpok : ∀ p ∈ [(cVI N c w ℓ, true)] ++ ((finRange iMin.val).flatMap fun r =>
          cPR ℓ (ltFin iMin r) (ms r).val ++ cSR (ltFin iMin r) (cAt (csCL P c ℓ (ltFin iMin r)) (ms r))),
          z p.1 = p.2 := fun p hp => (mApe hp).elim (fun h1 => by rcases mSge h1 with rfl; exact hv) fun h2 => by
        obtain ⟨r, _, hrp⟩ := mFMe h2; exact (mApe hrp).elim
          (fun hptr => (cPM ℓ _ ((ms r).isLt.trans_le (csCLLen P hw0 hw1 ℓ _)) z).mpr (hms_b r) p hptr)
          fun hblk' => (cSM _ _ z).mpr (hms_m r) p hblk'
      by_cases hm_oob : (csCL P c ℓ iMin).length ≤ mNat
      · let a : Fin (2 ^ w) := ⟨mNat, hm_lt⟩
        obtain ⟨rc, hreq, hrcm⟩ := sorComp false (csR0 P c w ⟨ℓ, ps, some ⟨iMin, ms, .inl a⟩⟩) z fun p hp =>
          (mApe hp).elim (hblk_ok p) fun hR => (mApe hR).elim (hpok p) fun h2 => (cPM ℓ iMin a.isLt z).mpr rfl p h2
        exact ⟨rc, mFmpi ⟨⟨ℓ, ps, some ⟨iMin, ms, .inl a⟩⟩,
          csMS0 P ℓ ps _ (csMF P ℓ iMin ms _ (mAL (mMpi ⟨a, mFli ⟨mR, by simp [a, hm_oob]⟩, rfl⟩))), hreq⟩, hrcm⟩
      · let m : Fin (csCL P c ℓ iMin).length := ⟨mNat, by omega⟩; let d := cAt (csCL P c ℓ iMin) m
        let cubM := if g (cBk c w iMin z) then P.cov1.cubes else P.cov0.cubes
        have hdm : d.mem (cBk c w iMin z) = false := by
          have hcubM : cubM = csCL P c ℓ iMin := by dsimp only [cubM, csCL]; rw [cTI g c w z iMin]
          have hlt' : mNat < cubM.length := hcubM ▸ m.isLt
          have hbf : (if h : mNat < cubM.length then (cubM[mNat]'h).mem (cBk c w iMin z) else false) = false := by
            simpa [bad, Bool.not_eq_true', cubM, mNat] using hiMin
          simp only [hlt', ↓reduceDIte] at hbf; exact (csCM P (cTI g c w z iMin) rfl hlt' m.isLt).symm.trans hbf
        obtain ⟨k, hk⟩ := csFEx iMin d z hdm
        obtain ⟨rc, hreq, hrcm⟩ := sorComp false (csR0 P c w ⟨ℓ, ps, some ⟨iMin, ms, .inr ⟨m, k⟩⟩⟩) z fun p hp =>
          (mApe hp).elim (hblk_ok p) fun hR => (mApe hR).elim (hpok p) fun h2 =>
            (mApe h2).elim (fun hptr => (cPM ℓ iMin hm_lt z).mpr rfl p hptr) (hk p)
        exact ⟨rc, mFmpi ⟨⟨ℓ, ps, some ⟨iMin, ms, .inr ⟨m, k⟩⟩⟩, csMS0 P ℓ ps _ (csMF P ℓ iMin ms _
          (mAR (mMpi ⟨⟨m, k⟩, mFMi ⟨m, mR, mMpi ⟨k, mR, rfl⟩⟩, rfl⟩))), hreq⟩, hrcm⟩
private theorem csLP0_disj_tail {c w : Nat} (hw0 : P.cov0.cubes.length ≤ 2 ^ w) (hw1 : P.cov1.cubes.length ≤ 2 ^ w)
    {ℓ ps i ms tl1 tl2} {z : Asg (csBits N c w)} (h1m : (⟨ℓ, ps, some ⟨i, ms, tl1⟩⟩ : cE0 P c w) ∈ cS0P P c w)
    (h2m : (⟨ℓ, ps, some ⟨i, ms, tl2⟩⟩ : cE0 P c w) ∈ cS0P P c w)
    (hf1 : ∀ p ∈ csR0 P c w ⟨ℓ, ps, some ⟨i, ms, tl1⟩⟩, z p.1 = p.2)
    (hf2 : ∀ p ∈ csR0 P c w ⟨ℓ, ps, some ⟨i, ms, tl2⟩⟩, z p.1 = p.2) (htne : tl1 ≠ tl2) : False := by
  rcases tl1 with a1 | ⟨m1, k1⟩ <;> rcases tl2 with a2 | ⟨m2, k2⟩
  · exact htne (congrArg Sum.inl (Fin.ext ((csR0_inlPtr P a1 hf1).symm.trans (csR0_inlPtr P a2 hf2))))
  · exact absurd (m2.isLt.trans_le (csInlLe P h1m))
      (by rw [← csR0_inlPtr P a1 hf1, csR0_inrPtr P hw0 hw1 m2 k2 hf2]; exact Nat.lt_irrefl _)
  · exact absurd (m1.isLt.trans_le (csInlLe P h2m))
      (by rw [← csR0_inrPtr P hw0 hw1 m1 k1 hf1, csR0_inlPtr P a2 hf2]; exact Nat.lt_irrefl _)
  · have hmm : m1 = m2 := Fin.ext ((csR0_inrPtr P hw0 hw1 m1 k1 hf1).symm.trans (csR0_inrPtr P hw0 hw1 m2 k2 hf2))
    subst hmm; by_cases hke : k1 = k2; · subst hke; exact htne rfl
    · exact csFDisj i _ hke z (fun p h => hf1 p (mAR (mAR (mAR h)))) (fun p h => hf2 p (mAR (mAR (mAR h))))
private theorem csLP0_disj {c w : Nat} (hw0 : P.cov0.cubes.length ≤ 2 ^ w) (hw1 : P.cov1.cubes.length ≤ 2 ^ w) :
    let cs := (cS0P P c w).filterMap fun e => subcubeOfReqs false (csR0 P c w e)
    ∀ i j (hi : i < cs.length) (hj : j < cs.length), i ≠ j → ∀ z : Asg (csBits N c w),
      cs[i].mem z = true → cs[j].mem z = false :=
  lfmDisj _ (cS0P P c w) _ rfl (csS0Nd P c w) fun ⟨ℓ1, ps1, ft1⟩ h1m ⟨ℓ2, ps2, ft2⟩ h2m hne _ _ h1 h2 z hz => by
    by_contra hmt; have hf1 := (sorMem h1 z).mp hz; have hf2 := (sorMem h2 z).mp (Bool.eq_true_of_not_eq_false hmt)
    have hb1 := (cBM _ z).mp fun p hp => hf1 p (mAL hp); have hb2 := (cBM _ z).mp fun p hp => hf2 p (mAL hp)
    have hℓ := (cTO ℓ1 z fun i => csPLMono P ℓ1 i _ (getElem_mem (ps1 i).isLt) _ (hb1 i)).symm.trans
      (cTO ℓ2 z fun i => csPLMono P ℓ2 i _ (getElem_mem (ps2 i).isLt) _ (hb2 i))
    subst hℓ; have hps : ps1 = ps2 := funext fun i => by
      by_contra hpne
      have hbad := csPLDisj P ℓ1 i (ps1 i).val (ps2 i).val (ps1 i).isLt (ps2 i).isLt
        (fun h => hpne (Fin.ext h)) _ (hb1 i)
      rw [hb2 i] at hbad; cases hbad
    subst hps; rcases ft1 with _ | ⟨i1, ms1, tl1⟩ <;> rcases ft2 with _ | ⟨i2, ms2, tl2⟩
    · exact hne rfl
    · have hv1 := hf1 _ (mAR mCS); have hv2 := hf2 _ (mAR (mAL (mAL mCS))); rw [hv1] at hv2; cases hv2
    · have hv1 := hf1 _ (mAR (mAL (mAL mCS))); have hv2 := hf2 _ (mAR mCS); rw [hv1] at hv2; cases hv2
    · by_cases hi12 : i1 = i2
      · subst hi12; have hms : ms1 = ms2 := funext fun r =>
          Fin.ext ((csR0_pref P hw0 hw1 hf1 r).1.symm.trans (csR0_pref P hw0 hw1 hf2 r).1)
        subst hms; exact csLP0_disj_tail P hw0 hw1 h1m h2m hf1 hf2 fun h => by subst h; exact hne rfl
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi12) with hlt | hgt <;>
          [exact (csR0_noHit P hw0 hw1 h1m hf1 (ms2 ⟨i1.val, hlt⟩)
            (csR0_pref P hw0 hw1 hf2 ⟨i1.val, hlt⟩).1 (csR0_pref P hw0 hw1 hf2 ⟨i1.val, hlt⟩).2).elim;
           exact (csR0_noHit P hw0 hw1 h2m hf2 (ms1 ⟨i2.val, hgt⟩)
            (csR0_pref P hw0 hw1 hf1 ⟨i2.val, hgt⟩).1 (csR0_pref P hw0 hw1 hf1 ⟨i2.val, hgt⟩).2).elim]
private def csLP0 (c w : Nat) (hw0 : P.cov0.cubes.length ≤ 2 ^ w) (hw1 : P.cov1.cubes.length ≤ 2 ^ w) :
    USP (csLift g P.cov0 P.cov1 c w) false where
  cubes := (cS0P P c w).filterMap fun e => subcubeOfReqs false (csR0 P c w e)
  mono := csLP0_mono P hw0 hw1; covers := csLP0_cov P hw0 hw1; disjoint := csLP0_disj P hw0 hw1
private theorem csLP0_codim {c w : Nat} (hw0 : P.cov0.cubes.length ≤ 2 ^ w) (hw1 : P.cov1.cubes.length ≤ 2 ^ w)
    (c' : SC (csBits N c w) Bool) (hc' : c' ∈ (csLP0 P c w hw0 hw1).cubes) :
    c'.fixed.length ≤ c * max u0 u1 + c * max c0 c1 + c * w + 1 := by
  obtain ⟨⟨ℓ, ps, ft⟩, _, hreq⟩ := mFmpe hc'; refine (sorLen hreq).trans ?_; dsimp only [csR0]; rw [length_append]
  have hb := csBLen (w := w) (fun i => cAt (csPL P c ℓ i) (ps i)) fun i => csPLCod P ℓ i _ (getElem_mem (ps i).isLt)
  rcases ft with _ | ⟨i, ms, tl⟩; · rw [length_singleton]; omega
  · rw [length_append, length_append, length_singleton]
    have hpref_len : ((finRange i.val).flatMap fun r => cPR (N := N) (w := w) ℓ (ltFin i r) (ms r).val ++
        cSR (w := w) (ltFin i r) (csAt (csCL P c ℓ (ltFin i r)) (ms r).val (ms r).isLt)).length ≤
          i.val * (w + max c0 c1) := (fmLenLe _ (finRange i.val) (w + max c0 c1) fun r _ => by
        rw [length_append]; have hc' := csCLCod P ℓ _ _ (getElem_mem (ms r).isLt)
        simp only [csAt, cPR, cSR, length_map, length_finRange] at hc' ⊢; omega).trans (by simp)
    have htl_len : (csTR P c w ℓ i tl).length ≤ w + max c0 c1 := by
      cases tl with | inl a => simp only [csTR, cPR, length_map, length_finRange]; omega | inr mk =>
          obtain ⟨m, k⟩ := mk; dsimp only [csTR]; rw [length_append]
          have hfl := (csFLen (w := w) i _ k).trans (csCLCod P ℓ i _ (getElem_mem m.isLt))
          simp only [cPR, length_map, length_finRange]; omega
    have h1 : _ ≤ c * (w + max c0 c1) :=
      (adL hpref_len htl_len).trans ((Nat.succ_mul i.val (w + max c0 c1)).symm ▸ mlR _ i.isLt)
    have h2 := adL hb (Nat.add_le_add_left h1 1); rw [← Nat.add_assoc 1] at h2; refine h2.trans_eq ?_
    rw [Nat.mul_add c w (max c0 c1), Nat.add_comm (c * w) (c * max c0 c1), Nat.add_comm 1 (c * max c0 c1 + c * w),
      ← Nat.add_assoc (c * max u0 u1), ← Nat.add_assoc (c * max u0 u1)]
end
/-- **`QueryProfile` for Cheat-Sheet Lift `csLift`:** compresses `UC₁, C₀, C₁` codimensions to
`O(c · C(g) + c · w)` while keeping `D ≥ dtLB` whenever `dtLB ≤ 2 ^ c` (`1 ≤ c`). -/
def csLiftProfile {N dtLB u0 u1 c0 c1 w0 w1 c : Nat} (hc : 1 ≤ c) (h2c : dtLB ≤ 2 ^ c)
    {g : Assignment N → Bool} (P : QueryProfile g dtLB u0 u1 c0 c1 w0 w1) :
    let w := max w0 w1; let cMax := max c0 c1; let uMax := max u0 u1
    QueryProfile (csLift g P.cov0 P.cov1 c w) dtLB (c * uMax + c * cMax + c * w + 1) (c * cMax + 1 + c * w)
      (c * cMax + w + 1) (c * cMax + 1 + c * w) (c + c * w + w + Nat.clog 2 (1 + c * (cMax + 1))) (c + c * w) := by
  intro w cMax uMax; have hw0 := P.cov0_len.trans (pwR (by decide) (Nat.le_max_left w0 w1))
  have hw1 := P.cov1_len.trans (pwR (by decide) (Nat.le_max_right w0 w1))
  refine ⟨?_, csLift_dt_lb hc _ P.cov0 P.cov1 hw0 hw1 P.dt_lb h2c, csLC0 P c w hw0 hw1,
    (csLP1 P c w hw0 hw1).toSubcubeCover, csLC0_codim P hw0 hw1, csLP1_codim P hw0 hw1, csLC0_len P hw0 hw1,
    csLP1_len P hw0 hw1, csLP0 P c w hw0 hw1, csLP1 P c w hw0 hw1, csLP0_codim P hw0 hw1, csLP1_codim P hw0 hw1⟩
  dsimp only [csBits]; exact Nat.add_pos_right _ (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))
private theorem clLeS (x : Nat) : Nat.clog 2 x ≤ x := (clog_le_iff_le_pow (by decide)).mpr lt_two_pow_self.le
private theorem clPw (x k : Nat) : Nat.clog 2 (x ^ k) ≤ k * Nat.clog 2 x := (clog_le_iff_le_pow (by decide)).mpr
  ((pwL (Nat.le_pow_clog (by decide : 1 < 2) x) k).trans_eq (by rw [← Nat.pow_mul, Nat.mul_comm]))
private theorem tpClLt {x : Nat} (hx : 2 ≤ x) : 2 ^ Nat.clog 2 x < 2 * x := by
  have hc : 1 ≤ Nat.clog 2 x := by
    by_contra h0; have h' : Nat.clog 2 x = 0 := by omega
    have := Nat.le_pow_clog (by decide : 1 < 2) x; rw [h'] at this; omega
  have hlt : 2 ^ (Nat.clog 2 x - 1) < x := Nat.lt_of_not_ge fun hge => by
    have := (clog_le_iff_le_pow (by decide)).mpr hge; omega
  have hpow : 2 ^ Nat.clog 2 x = 2 * 2 ^ (Nat.clog 2 x - 1) := (by rw [← Nat.pow_succ']; congr 1; omega); omega
/-- Bundled level-`k` cheat-sheet ladder function with `D ≥ n^{2k+1}` and `UC, C ≤ C · n^{k+1} · (⌈log₂ n⌉)^e`. -/
structure AKKLevel (k n C e CN eN : Nat) where
  N : Nat
  u0 : Nat
  u1 : Nat
  c0 : Nat
  c1 : Nat
  w0 : Nat
  w1 : Nat
  fn : Assignment N → Bool
  profile : QueryProfile fn (n ^ (2 * k + 1)) u0 u1 c0 c1 w0 w1
  hN : N ≤ CN * n ^ eN
  hu0 : u0 ≤ C * n ^ (k + 1) * (Nat.clog 2 n) ^ e
  hu1 : u1 ≤ C * n ^ (k + 1) * (Nat.clog 2 n) ^ e
  hc0 : c0 ≤ C * n ^ k * (Nat.clog 2 n) ^ e
  hc1 : c1 ≤ C * n ^ (k + 1) * (Nat.clog 2 n) ^ e
  hw0 : w0 ≤ C * n ^ k * (Nat.clog 2 n) ^ e
  hw1 : w1 ≤ C * n ^ (k + 1) * (Nat.clog 2 n) ^ e
/-- Uniform family of level-`k` cheat-sheet ladder functions for all `n ≥ 4`. -/
structure AKKScheme (k : Nat) where
  C : Nat
  e : Nat
  CN : Nat
  eN : Nat
  hC : 1 ≤ C
  he : 1 ≤ e
  hCN : 1 ≤ CN
  build : ∀ n, 4 ≤ n → AKKLevel k n C e CN eN
private theorem clGe2 {n : Nat} (hn : 4 ≤ n) : 2 ≤ Nat.clog 2 n := by
  by_contra hlt; have h1 : Nat.clog 2 n ≤ 1 := by omega
  have := (Nat.le_pow_clog (by decide : 1 < 2) n).trans (pwR (by decide : 1 ≤ 2) h1); omega
private def akBas : AKKScheme 0 where
  C := 1; e := 1; CN := 1; eN := 1; hC := le_refl 1; he := le_refl 1; hCN := le_refl 1
  build n hn := let L := Nat.clog 2 n; have hL : 2 ≤ L := clGe2 hn
    have hmul : n ≤ 1 * n ^ (0 + 1) * L ^ 1 := by
      rw [Nat.zero_add, Nat.pow_one, Nat.pow_one, Nat.one_mul]; exact Nat.le_mul_of_pos_right n (by omega)
    { N := n, u0 := n, u1 := n, c0 := 1, c1 := n, w0 := L, w1 := 0, fn := andFn n,
      profile := by rw [show 2 * 0 + 1 = 1 by decide, Nat.pow_one]; exact andFnProfile n (by omega),
      hN := by simp, hu0 := hmul, hu1 := hmul, hc0 := by simp; omega, hc1 := hmul,
      hw0 := by show L ≤ 1 * n ^ 0 * L ^ 1; simp [L], hw1 := Nat.zero_le _ }
private theorem akBnd {k C e CN eN n N u0 u1 c0 c1 w0 w1 : Nat} (hn : 4 ≤ n) (hC : 1 ≤ C) (_he : 1 ≤ e)
    (_hCN : 1 ≤ CN) (hN : N ≤ CN * n ^ eN) (hu0 : u0 ≤ C * n ^ (k + 1) * (Nat.clog 2 n) ^ e)
    (hu1 : u1 ≤ C * n ^ (k + 1) * (Nat.clog 2 n) ^ e) (hc0 : c0 ≤ C * n ^ k * (Nat.clog 2 n) ^ e)
    (hc1 : c1 ≤ C * n ^ (k + 1) * (Nat.clog 2 n) ^ e) (hw0 : w0 ≤ C * n ^ k * (Nat.clog 2 n) ^ e)
    (hw1 : w1 ≤ C * n ^ (k + 1) * (Nat.clog 2 n) ^ e) :
    let L := Nat.clog 2 n; let c := Nat.clog 2 (n ^ (2 * k + 2)); let w := max (n * w0) (L + w1)
    let cMax := max (n * c0) c1; let uMax := max (n * u0) ((n - 1) * u0 + u1)
    let C' := (16 * k + 24) * C + k + e + 8; let CN' := 8 * (k + 2) * (CN + C); let eN' := eN + k + e + 2 * k + 6
    n * csBits (n * N) c w ≤ CN' * n ^ eN' ∧
    (n - 1) * (c * cMax + 1 + c * w) + (c * uMax + c * cMax + c * w + 1) ≤ C' * n ^ (k + 2) * L ^ (e + 1) ∧
    n * (c * cMax + 1 + c * w) ≤ C' * n ^ (k + 2) * L ^ (e + 1) ∧ c * cMax + w + 1 ≤ C' * n ^ (k + 1) * L ^ (e + 1) ∧
    L + (c + c * w + w + Nat.clog 2 (1 + c * (cMax + 1))) ≤ C' * n ^ (k + 1) * L ^ (e + 1) ∧
    n * (c + c * w) ≤ C' * n ^ (k + 2) * L ^ (e + 1) := by
  intro L c w cMax uMax C' CN' eN'
  let P0 := n ^ (k + 1) * L ^ e; let P1 := n ^ (k + 1) * L ^ (e + 1); let P2 := n ^ (k + 2) * L ^ (e + 1)
  have asP0 : ∀ x, x ≤ C * n ^ (k + 1) * L ^ e → x ≤ C * P0 := fun x hx => by dsimp [P0]; rwa [← Nat.mul_assoc]
  have hL : 2 ≤ L := clGe2 hn; have hLn : L ≤ n := clLeS n; have hn2L : n ≤ 2 ^ L := Nat.le_pow_clog (by decide) n
  have hL2L : L ≤ 2 ^ L := lt_two_pow_self.le; have hcle : c ≤ (2 * k + 2) * L := clPw n (2 * k + 2)
  have hpc : 2 ^ c < 2 * n ^ (2 * k + 2) := tpClLt ((by omega : 2 ≤ n).trans (le_self_pow (by omega) n))
  have hk1 : n * n ^ k = n ^ (k + 1) := (Nat.pow_succ' ..).symm
  have hk2 : n * n ^ (k + 1) = n ^ (k + 2) := (Nat.pow_succ' ..).symm
  have hLe1 : L ^ e * L = L ^ (e + 1) := (Nat.pow_succ ..).symm; have hpn1 : 1 ≤ n ^ (k + 1) := Nat.pow_pos (by omega)
  have hP0p : 0 < P0 := Nat.mul_pos hpn1 (Nat.pow_pos (by omega))
  have hP1p : 0 < P1 := Nat.mul_pos hpn1 (Nat.pow_pos (by omega))
  have hP2p : 0 < P2 := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hLP0 : L * P0 = P1 := by dsimp only [P0, P1]; rw [Nat.mul_left_comm, Nat.mul_comm L (L ^ e), hLe1]
  have hnP0 : n * P0 = n ^ (k + 2) * L ^ e := by dsimp only [P0]; rw [← Nat.mul_assoc, hk2]
  have hP01 : P0 ≤ P1 := mlL _ ((Nat.le_mul_of_pos_right _ (by omega : 0 < L)).trans_eq hLe1)
  have hP12 : P1 ≤ P2 := mlR _ (pwR (by omega) (by omega))
  have hmN : ∀ {x}, x ≤ C * n ^ k * L ^ e → n * x ≤ C * P0 := fun {x} hx => (mlL n hx).trans_eq
    (by dsimp only [P0]; rw [Nat.mul_assoc C, Nat.mul_left_comm n C, ← Nat.mul_assoc n, hk1])
  have hcM : cMax ≤ C * P0 := max_le (hmN hc0) (asP0 _ hc1)
  have huM : uMax ≤ 2 * C * (n * P0) := by
    have h1 : n * u0 ≤ C * (n * P0) := (mlL n (asP0 _ hu0)).trans_eq (Nat.mul_left_comm n C P0)
    have h3 : u1 ≤ C * (n * P0) := (asP0 _ hu1).trans (mlL C (Nat.le_mul_of_pos_left P0 (by omega)))
    have h12 : C * (n * P0) ≤ 2 * C * (n * P0) :=
      (Nat.mul_assoc 2 C (n * P0)).symm ▸ Nat.le_mul_of_pos_left _ (by decide)
    exact max_le (h1.trans h12) ((Nat.add_le_add_right (mlR _ (Nat.sub_le n 1)) _).trans
      ((adL h1 h3).trans_eq (by rw [← Nat.two_mul, ← Nat.mul_assoc])))
  have hwQ : w ≤ 2 * C * P0 := by
    have hLL : L ≤ C * P0 :=
      (le_self_pow (by omega : e ≠ 0) L).trans ((Nat.le_mul_of_pos_left _ hpn1).trans (Nat.le_mul_of_pos_left _ hC))
    have hnw2 : C * P0 ≤ 2 * C * P0 := by rw [Nat.mul_assoc 2 C]; exact Nat.le_mul_of_pos_left _ (by decide : 0 < 2)
    exact max_le ((hmN hw0).trans hnw2) ((adL hLL (asP0 _ hw1)).trans_eq (by rw [← Nat.two_mul, ← Nat.mul_assoc]))
  have hclg : Nat.clog 2 (1 + c * (cMax + 1)) ≤ ((8 * k + 8) * C + k + e + 2) * L := by
    have h1 : c * (cMax + 1) ≤ (2 * (2 * k + 2) * C) * (L * P0) := (Nat.mul_le_mul hcle (adL hcM
      (Nat.succ_le_of_lt (Nat.mul_pos hC hP0p)))).trans_eq (by rw [← Nat.two_mul, ← Nat.mul_assoc ((2 * k + 2) * L) 2,
        Nat.mul_comm ((2 * k + 2) * L) 2, ← Nat.mul_assoc 2 (2 * k + 2) L, ← Nat.mul_assoc (2 * (2 * k + 2) * L) C P0,
        Nat.mul_right_comm (2 * (2 * k + 2)) L C, Nat.mul_assoc (2 * (2 * k + 2) * C) L P0])
    have h2 : L * P0 ≤ 2 ^ ((k + e + 2) * L) := hLP0 ▸ (Nat.mul_le_mul (pwL hn2L _) (pwL hL2L _)).trans_eq (by
      rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.mul_add, Nat.mul_comm L]
      rw [show k + 1 + (e + 1) = k + e + 2 by omega])
    have h5 : 1 ≤ (2 * (2 * k + 2) * C) * 2 ^ ((k + e + 2) * L) :=
      Nat.mul_pos (Nat.mul_pos (by omega) hC) (Nat.pow_pos (by decide))
    have hm : 1 + c * (cMax + 1) ≤ 2 ^ (4 * (2 * k + 2) * C + (k + e + 2) * L) := by
      refine (adL h5 (h1.trans (mlL _ h2))).trans ?_
      rw [← Nat.two_mul, ← Nat.mul_assoc, show 2 * (2 * (2 * k + 2) * C) = 4 * (2 * k + 2) * C by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc], Nat.pow_add]; exact mlR _ lt_two_pow_self.le
    have hL1 : 4 * (2 * k + 2) * C ≤ (8 * k + 8) * C * L :=
      (show 4 * (2 * k + 2) = 8 * k + 8 by omega) ▸ Nat.le_mul_of_pos_right _ (by omega : 0 < L)
    exact ((clog_le_iff_le_pow (by decide)).mpr hm).trans ((Nat.add_le_add_right hL1 _).trans_eq
      (by rw [← Nat.add_mul, ← Nat.add_assoc, ← Nat.add_assoc]))
  have hccM : c * cMax ≤ (2 * k + 2) * C * P1 :=
    (Nat.mul_le_mul hcle hcM).trans_eq (by rw [Nat.mul_assoc, Nat.mul_left_comm L, ← Nat.mul_assoc, hLP0])
  have hcw_eq : ∀ X, (2 * k + 2) * L * (2 * C * X) = (4 * k + 4) * C * (L * X) := fun X => by
    rw [← Nat.mul_assoc _ (2 * C) X, Nat.mul_assoc (2 * k + 2) L (2 * C), Nat.mul_comm L (2 * C),
      ← Nat.mul_assoc (2 * k + 2) (2 * C) L, Nat.mul_assoc _ L X, ← Nat.mul_assoc (2 * k + 2) 2 C,
      show (2 * k + 2) * 2 = 4 * k + 4 by omega]
  have hcw : c * w ≤ (4 * k + 4) * C * P1 := (Nat.mul_le_mul hcle hwQ).trans_eq ((hcw_eq P0).trans (by rw [hLP0]))
  have hcuM : c * uMax ≤ (4 * k + 4) * C * P2 := (Nat.mul_le_mul hcle huM).trans_eq (by
    rw [hnP0]; exact (hcw_eq _).trans
      (by dsimp only [P2]; rw [Nat.mul_left_comm L (n ^ (k + 2)) (L ^ e), Nat.mul_comm L (L ^ e), hLe1]))
  have hwL1 : w ≤ 2 * C * P1 := hwQ.trans (mlL _ hP01); have h1L : 1 ≤ C * P1 := Nat.succ_le_of_lt (Nat.mul_pos hC hP1p)
  have hLin : L ≤ P1 := (le_self_pow (by omega : e + 1 ≠ 0) L).trans (Nat.le_mul_of_pos_left _ hpn1)
  have hcL : c ≤ (2 * k + 2) * P1 := hcle.trans (mlL _ hLin); have hclL := hclg.trans (mlL _ hLin)
  have hnu1 : n * (c * cMax + 1 + c * w) ≤ (6 * k + 7) * C * P2 := by
    have hsum : c * cMax + 1 + c * w ≤ (6 * k + 7) * C * P1 := (adL (adL hccM h1L) hcw).trans_eq (by
      rw [← Nat.one_mul (C * P1), Nat.mul_assoc (2 * k + 2) C P1, Nat.mul_assoc (4 * k + 4) C P1, nAddMA,
        Nat.mul_assoc (6 * k + 7) C P1, show 2 * k + 2 + 1 + (4 * k + 4) = 6 * k + 7 by omega])
    exact (mlL n hsum).trans_eq (by
      dsimp only [P1, P2]; rw [Nat.mul_left_comm n, ← Nat.mul_assoc n, hk2, Nat.mul_assoc])
  have hC1 : ∀ m, m ≤ 16 * k + 24 → m * C ≤ C' := fun m hm => by have := mlR C hm; dsimp only [C']; omega
  have hK1 : ∀ a, a ≤ C' → a * P1 ≤ C' * n ^ (k + 1) * L ^ (e + 1) :=
    fun _ ha => (mlR P1 ha).trans_eq (by dsimp only [P1]; rw [Nat.mul_assoc])
  have hK2 : ∀ a, a ≤ C' → a * P2 ≤ C' * n ^ (k + 2) * L ^ (e + 1) :=
    fun _ ha => (mlR P2 ha).trans_eq (by dsimp only [P2]; rw [Nat.mul_assoc])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hP1n : P1 ≤ n ^ (k + e + 2) := (mlL _ (pwL hLn (e + 1))).trans_eq (by rw [← Nat.pow_add]; congr 1; omega)
    have h1cw : 1 + c * w ≤ (4 * k + 5) * C * n ^ (k + e + 2) := ((adL h1L hcw).trans_eq (by
      rw [← Nat.one_mul (C * P1), Nat.mul_assoc (4 * k + 4) C P1, ← Nat.add_mul,
        show 1 + (4 * k + 4) = 4 * k + 5 by omega, Nat.mul_assoc])).trans (mlL ((4 * k + 5) * C) hP1n)
    have hcN : c * (n * N) ≤ (2 * k + 2) * CN * n ^ (eN + 2) := (Nat.mul_le_mul (hcle.trans (mlL _ hLn))
      (mlL n hN)).trans_eq (by rw [Nat.mul_assoc (2 * k + 2) n, Nat.mul_left_comm n CN (n ^ eN),
        Nat.mul_left_comm n CN (n * n ^ eN), ← Nat.mul_assoc (2 * k + 2) CN, ← Nat.mul_assoc n n, ← Nat.pow_two,
        ← Nat.pow_add, Nat.add_comm 2 eN])
    have hpp : 2 ^ c * (1 + c * w) ≤ 2 * (4 * k + 5) * C * n ^ (3 * k + e + 4) := (Nat.mul_le_mul hpc.le h1cw).trans_eq
      (by rw [Nat.mul_left_comm (2 * n ^ (2 * k + 2)) ((4 * k + 5) * C), Nat.mul_assoc 2, ← Nat.pow_add,
        Nat.mul_left_comm ((4 * k + 5) * C) 2, ← Nat.mul_assoc 2, ← Nat.mul_assoc 2 (4 * k + 5) C,
        show 2 * k + 2 + (k + e + 2) = 3 * k + e + 4 by omega])
    have hs2 : c * (n * N) + 2 ^ c * (1 + c * w) ≤
        ((2 * k + 2) * CN + 2 * (4 * k + 5) * C) * n ^ (eN + k + e + 2 * k + 5) :=
      (adL (hcN.trans (mlL _ (pwR (by omega) (by omega)))) (hpp.trans (mlL _ (pwR (by omega) (by omega))))).trans_eq
        (nAddM _ _ _)
    have hco : (2 * k + 2) * CN + 2 * (4 * k + 5) * C ≤ CN' := (adL (mlR CN (by omega : 2 * k + 2 ≤ 8 * (k + 2)))
      (mlR C (show 2 * (4 * k + 5) ≤ 8 * (k + 2) by omega))).trans_eq (by dsimp only [CN']; rw [← Nat.mul_add])
    dsimp only [csBits]; exact ((mlL n hs2).trans (mlL n (mlR _ hco))).trans_eq
      (by rw [Nat.mul_left_comm n CN', Nat.mul_comm n (n ^ (eN + k + e + 2 * k + 5)), ← Nat.pow_succ])
  · exact ((adL ((mlR _ (Nat.sub_le n 1)).trans hnu1) (adL (adL (adL hcuM (hccM.trans (mlL _ hP12)))
      (hcw.trans (mlL _ hP12))) (Nat.succ_le_of_lt (Nat.mul_pos hC hP2p)))).trans_eq (by
        rw [Nat.mul_assoc (6 * k + 7) C P2, Nat.mul_assoc (4 * k + 4) C P2, Nat.mul_assoc (2 * k + 2) C P2,
          nAddMA (4 * k + 4) (2 * k + 2) (4 * k + 4) (C * P2), ← Nat.succ_mul _ (C * P2), Nat.succ_eq_add_one,
          nAddM (6 * k + 7), show 6 * k + 7 + (4 * k + 4 + (2 * k + 2) + (4 * k + 4) + 1) = 16 * k + 18 by omega,
          ← Nat.mul_assoc])).trans (hK2 ((16 * k + 18) * C) (hC1 _ (by omega)))
  · exact hnu1.trans (hK2 ((6 * k + 7) * C) (hC1 _ (by omega)))
  · exact ((adL (adL hccM hwL1) h1L).trans_eq (by rw [Nat.mul_assoc (2 * k + 2) C P1, Nat.mul_assoc 2 C P1, nAddM,
      ← Nat.succ_mul, Nat.succ_eq_add_one, ← Nat.mul_assoc, show 2 * k + 2 + 2 + 1 = 2 * k + 5 by omega])).trans
      (hK1 ((2 * k + 5) * C) (hC1 _ (by omega)))
  · have hcf : (14 * k + 17) * C + (k + e + 2) ≤ C' := by
      have := mlR C (by omega : 14 * k + 17 ≤ 16 * k + 24); dsimp only [C']; omega
    exact ((adL (hLin.trans (Nat.le_mul_of_pos_left _ hC)) (adL (adL (adL
      (hcL.trans (mlR P1 (Nat.le_mul_of_pos_right _ hC))) hcw) hwL1) hclL)).trans_eq (by
      rw [← Nat.one_mul (C * P1), Nat.mul_assoc (2 * k + 2) C P1, Nat.mul_assoc (4 * k + 4) C P1,
        Nat.mul_assoc 2 C P1, nAddM, nAddM, ← Nat.add_assoc (1 * (C * P1)), nAddM, ← Nat.mul_assoc _ C P1,
        ← Nat.add_mul, show (1 + (2 * k + 2 + (4 * k + 4) + 2)) * C + ((8 * k + 8) * C + k + e + 2) =
          (14 * k + 17) * C + (k + e + 2) by
          (rw [Nat.add_assoc ((8 * k + 8) * C) k, Nat.add_assoc ((8 * k + 8) * C) (k + e),
            ← Nat.add_assoc ((1 + (2 * k + 2 + (4 * k + 4) + 2)) * C) ((8 * k + 8) * C), ← Nat.add_mul,
            show 1 + (2 * k + 2 + (4 * k + 4) + 2) + (8 * k + 8) = 14 * k + 17 by omega])])).trans (hK1 _ hcf)
  · have hnc : n * c ≤ (2 * k + 2) * C * P2 := (mlL n (hcL.trans (mlR P1 (Nat.le_mul_of_pos_right _ hC)))).trans_eq
      (by dsimp only [P1, P2]; rw [Nat.mul_left_comm n, ← Nat.mul_assoc n, hk2, Nat.mul_assoc])
    have hncw : n * (c * w) ≤ (4 * k + 4) * C * P2 := (mlL n hcw).trans_eq
      (by dsimp only [P1, P2]; rw [Nat.mul_left_comm n, ← Nat.mul_assoc n, hk2, Nat.mul_assoc])
    exact (Nat.mul_add n c (c * w) ▸ (adL hnc hncw).trans_eq (by rw [Nat.mul_assoc (2 * k + 2) C P2,
      Nat.mul_assoc (4 * k + 4) C P2, nAddM, show 2 * k + 2 + (4 * k + 4) = 6 * k + 6 by omega,
      ← Nat.mul_assoc])).trans (hK2 ((6 * k + 6) * C) (hC1 _ (by omega)))
private def akStp {k : Nat} (B : AKKScheme k) : AKKScheme (k + 1) :=
  { C := (16 * k + 24) * B.C + k + B.e + 8, e := B.e + 1, CN := 8 * (k + 2) * (B.CN + B.C),
    eN := B.eN + k + B.e + 2 * k + 6, hC := by have := B.hC; omega, he := by omega,
    hCN := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by have := B.hCN; have := B.hC; omega),
    build := fun n hn => let S := B.build n hn
      let Q : QueryProfile (blockComposeFn (orFn n) S.fn) (n ^ (2 * k + 2)) (n * S.u0) ((n - 1) * S.u0 + S.u1)
          (n * S.c0) S.c1 (n * S.w0) (Nat.clog 2 n + S.w1) := by
        rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.pow_succ']; exact orComposeProfile (by omega) S.profile
      let c := Nat.clog 2 (n ^ (2 * k + 2))
      have hc1 : 1 ≤ c := by
        by_contra h0; have hc0 : Nat.clog 2 (n ^ (2 * k + 2)) = 0 := by omega
        have h1 := Nat.le_pow_clog (by decide : 1 < 2) (n ^ (2 * k + 2)); rw [hc0] at h1
        have h4 : 4 ≤ n ^ (2 * k + 2) := Nat.le_trans hn (le_self_pow (by omega) n); omega
      have hB := akBnd hn B.hC B.he B.hCN S.hN S.hu0 S.hu1 S.hc0 S.hc1 S.hw0 S.hw1
      { N := n * csBits (n * S.N) c (max (n * S.w0) (Nat.clog 2 n + S.w1)), u0 := _, u1 := _, c0 := _, c1 := _,
        w0 := _, w1 := _, fn := blockComposeFn (andFn n)
          (csLift (blockComposeFn (orFn n) S.fn) Q.cov0 Q.cov1 c (max (n * S.w0) (Nat.clog 2 n + S.w1))),
        profile := by
          rw [show n ^ (2 * (k + 1) + 1) = n * n ^ (2 * k + 2) by
            rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.pow_succ']]
          exact andComposeProfile (by omega) (csLiftProfile hc1 (Nat.le_pow_clog (by decide : 1 < 2) _) Q),
        hN := hB.1, hu0 := hB.2.1, hu1 := hB.2.2.1, hc0 := hB.2.2.2.1, hc1 := hB.2.2.1,
        hw0 := hB.2.2.2.2.1, hw1 := hB.2.2.2.2.2 } }
/-- Constructive uniform level-`k` cheat-sheet ladder scheme for every `k : Nat`. -/
def akkScheme : (k : Nat) → AKKScheme k
  | 0 => akBas
  | k + 1 => akStp (akkScheme k)
private theorem akPowMul (C Ck n t k e a : Nat) :
    (C * (Ck * n ^ (k + 1) * t ^ e)) ^ a = (C * Ck) ^ a * t ^ (e * a) * n ^ ((k + 1) * a) := by
  rw [Nat.mul_assoc Ck, ← Nat.mul_assoc C Ck, Nat.mul_comm (n ^ (k + 1)) (t ^ e),
    ← Nat.mul_assoc (C * Ck), Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
private theorem nl2Le {x k : Nat} (h : x < 2 ^ (k + 1)) : Nat.log 2 x ≤ k := by
  by_contra hlt; have hle : k + 1 ≤ Nat.log 2 x := (by omega)
  have hx : x ≠ 0 := fun h0 => by subst h0; simp at hlt
  have := (pwR (by decide : 1 ≤ 2) hle).trans (Nat.pow_log_le_self 2 hx); omega
private theorem akSepClose {x C Ck n t k e a b d : Nat} (hn : 0 < n) (hx : x ≤ Ck * n ^ (k + 1) * t ^ e)
    (hK : (C * Ck) ^ a * t ^ (e * a) < n) (hexp : (k + 1) * a + 1 ≤ (2 * k + 1) * b)
    (hd : n ^ (2 * k + 1) ≤ d) : (C * x) ^ a < d ^ b :=
  (pwL (mlL C hx) a).trans_lt ((akPowMul C Ck n t k e a ▸ (Nat.mul_lt_mul_of_pos_right hK (Nat.pow_pos hn))).trans_le
    ((@Nat.pow_succ' n ((k + 1) * a)).symm ▸ (pwR hn hexp).trans ((@Nat.pow_mul n (2 * k + 1) b).symm ▸ pwL hd b)))
private theorem akk_hexp {a b : Nat} (hb : 0 < b) (hab : a < 2 * b) : (a + 1) * a + 1 ≤ (2 * a + 1) * b := by
  by_cases ha0 : a = 0; · subst ha0; simpa using Nat.succ_le_of_lt hb
  · have h2 : 2 * ((a + 1) * a + 1) ≤ (2 * a + 1) * (a + 1) := by
      rw [Nat.mul_add 2 ((a + 1) * a) 1, Nat.add_mul a 1 a, Nat.one_mul, Nat.mul_add 2 (a * a) a,
        Nat.add_mul (2 * a) 1 (a + 1), Nat.one_mul, Nat.mul_add (2 * a) a 1, Nat.mul_one, ← Nat.mul_assoc]; omega
    exact Nat.le_of_mul_le_mul_left
      ((h2.trans (mlL _ (by omega : a + 1 ≤ 2 * b))).trans_eq (Nat.mul_left_comm _ 2 b)) (by decide : 0 < 2)
/-- **AKK '16 Query Separation (`D(f) ≥ UC(f)^{2 - o(1)}`):**
For all `0 < b` and `a < 2 * b`, some total `f` has a `SubcubePartition` of codimension `uc`
yet `(C * (uc + 1)) ^ a < (dtDepth T) ^ b` for every tree `T` computing `f`. -/
theorem akk16_query_almost_quadratic_sep (C a b : Nat) (hb : 0 < b) (hab : a < 2 * b) :
    ∃ (N uc : Nat) (f : Assignment N → Bool), (∃ P : SubcubePartition f, ∀ c ∈ P.cubes, c.fixed.length ≤ uc) ∧
    ∀ T : QueryDT N Bool, dtComputeFn T f → (C * (uc + 1)) ^ a < (dtDepth T) ^ b := by
  let k := a; let B := akkScheme k; let Ck := B.C; let e := B.e; let K := max ((C * (Ck + 1)) ^ a) 5
  obtain ⟨t, _, hpoly⟩ := exists_poly_lt_two_pow K 1 0 (e * a); have ht2 : 2 ≤ t := by
    by_contra hlt; have ht_eq : t = 1 := (by omega)
    have hK5 : 5 ≤ K := le_max_right _ _; rw [ht_eq] at hpoly; simp at hpoly; omega
  let n : Nat := 2 ^ t; have hn : 4 ≤ n := (by decide : 4 ≤ 2 ^ 2).trans (pwR (by decide) ht2)
  let S := B.build n hn; let uc := max S.u0 S.u1
  refine ⟨S.N, uc, S.fn, ⟨S.profile.subcubePartition.1, S.profile.subcubePartition.2⟩, fun T hT => ?_⟩
  have hlog : Nat.clog 2 n ≤ t := (clog_le_iff_le_pow (by decide)).mpr (le_refl n)
  have huc : uc + 1 ≤ (Ck + 1) * n ^ (k + 1) * t ^ e := by
    have h1_le : 1 ≤ n ^ (k + 1) * t ^ e := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    have hm : uc ≤ Ck * n ^ (k + 1) * t ^ e :=
      max_le (S.hu0.trans (mlL _ (pwL hlog e))) (S.hu1.trans (mlL _ (pwL hlog e)))
    refine (adL (hm.trans_eq (Nat.mul_assoc Ck _ _)) (h1_le.trans_eq (Nat.one_mul _).symm)).trans_eq ?_
    rw [← Nat.add_mul, ← Nat.mul_assoc]
  exact akSepClose (by omega) huc (Nat.lt_of_le_of_lt (mlR _ (le_max_left _ _)) (by simpa using hpoly))
    (akk_hexp hb hab) (S.profile.dt_lb T hT)
private theorem lfTwo {α : Type} (p : α → Bool) :
    ∀ (l : List α) (i j : Nat) (hi : i < (l.filter p).length) (hj : j < (l.filter p).length), i ≠ j →
    ∃ (i' j' : Nat) (hi' : i' < l.length) (hj' : j' < l.length),
    i' ≠ j' ∧ (l.filter p).get ⟨i, hi⟩ = l[i']'hi' ∧ (l.filter p).get ⟨j, hj⟩ = l[j']'hj'
  | [], _, _, hi, _, _ => by simp at hi
  | hd :: tl, i, j, hi, hj, hne => by
      cases hp : p hd
      · have hfilt : (hd :: tl).filter p = tl.filter p := by simp [filter_cons, hp]
        obtain ⟨a, b, ha, hb, _, heqa, heqb⟩ := lfTwo p tl i j (hfilt ▸ hi) (hfilt ▸ hj) hne
        exact ⟨a + 1, b + 1, Nat.succ_lt_succ ha, Nat.succ_lt_succ hb, by omega,
          by simpa [filter_cons, hp] using heqa, by simpa [filter_cons, hp] using heqb⟩
      · have hfilt : (hd :: tl).filter p = hd :: tl.filter p := by simp [filter_cons, hp]
        have hget : ∀ (k : Nat) (hk : k < (tl.filter p).length), ∃ (k' : Nat) (hk' : k' < tl.length),
            (tl.filter p).get ⟨k, hk⟩ = tl[k']'hk' := fun k hk => by
          obtain ⟨k', hk', hkeq⟩ := List.getElem_of_mem (mFle (List.get_mem _ _)).1; exact ⟨k', hk', hkeq.symm⟩
        cases i <;> cases j
        · exact absurd rfl hne
        · next j0 => obtain ⟨b, hb, heqb⟩ := hget j0 (by simpa [hfilt] using hj); exact ⟨0, b + 1, Nat.succ_pos _,
            Nat.succ_lt_succ hb, by omega, by simp [filter_cons, hp], by simpa [filter_cons, hp] using heqb⟩
        · next i0 => obtain ⟨a, ha, heqa⟩ := hget i0 (by simpa [hfilt] using hi); exact ⟨a + 1, 0, Nat.succ_lt_succ ha,
            Nat.succ_pos _, by omega, by simpa [filter_cons, hp] using heqa, by simp [filter_cons, hp]⟩
        · next i0 j0 =>
          obtain ⟨a, b, ha, hb, _, heqa, heqb⟩ :=
            lfTwo p tl i0 j0 (by simpa [hfilt] using hi) (by simpa [hfilt] using hj) (by omega)
          exact ⟨a + 1, b + 1, Nat.succ_lt_succ ha, Nat.succ_lt_succ hb, by omega,
            by simpa [filter_cons, hp] using heqa, by simpa [filter_cons, hp] using heqb⟩
private def akCSepU {N m : Nat} {f : Asg N → Bool} (R : MonoRectPartition (liftedFn f m)) :
    UnambigRectPartition (liftedFn f m) true where
  rects := (R.parts.filter fun r => r.val == true).map fun r => { A := r.A, B := r.B }
  mono _ hr x y hm := by
    obtain ⟨mr, hf, rfl⟩ := mMpe hr; obtain ⟨hmr, hv⟩ := mFle hf
    have h0 := R.monochromatic mr hmr x y hm; rwa [beq_iff_eq.mp hv] at h0
  covers x y ht := by
    obtain ⟨mr, hmr, hmem⟩ := R.covers x y
    exact ⟨{ A := mr.A, B := mr.B }, mMpi ⟨mr, mFli ⟨hmr, beq_iff_eq.mpr
      (by have := R.monochromatic mr hmr x y hmem; rw [ht] at this; exact this.symm)⟩, rfl⟩, hmem⟩
  disjoint i j hi hj hne x y hi_mem := by
    obtain ⟨a, b, ha, hb, hab, heqa, heqb⟩ := lfTwo (fun r => r.val == true) R.parts i j
      (by simpa only [length_map] using hi) (by simpa only [length_map] using hj) hne
    have him : (R.parts[a]'ha).mem x y = true := by
      rw [← heqa]; simpa [BoolRect.mem, PNP.DeterministicQueryLiftingCore.MonoRect.mem, getElem_map] using hi_mem
    let cs := (R.parts.filter fun r => r.val == true).map
      fun r => ({ A := r.A, B := r.B } : BoolRect (XDom N m) (YDom N m))
    cases hjm : (cs[j]'hj).mem x y with | false => rfl | true =>
      exact absurd ⟨him, by rw [← heqb]; simpa [cs, BoolRect.mem,
        PNP.DeterministicQueryLiftingCore.MonoRect.mem, getElem_map] using hjm⟩ (R.disjoint a b ha hb hab x y)
private theorem akCSepU_size {N m : Nat} {f : Asg N → Bool} (R : MonoRectPartition (liftedFn f m)) :
    (akCSepU R).size ≤ R.size := (length_map ..).trans_le (length_filter_le _ _)
private theorem akCSep (C a b : Nat) (hb : 0 < b) (hab : a < 2 * b) :
    ∃ (N M : Nat), 1 ≤ N ∧ 256 * N ≤ M ∧ ∃ (f : Asg N → Bool), let m := M ^ 5
      ∃ (R : MonoRectPartition (liftedFn f m)) (U : UnambigRectPartition (liftedFn f m) true),
        U.size ≤ R.size ∧ ∀ π : DetCommProtocol (XDom N m) (YDom N m) Bool, π.ComputesFn (liftedFn f m) →
          (C * (Nat.log 2 R.size + 1)) ^ a < π.ccCost ^ b := by
  let k := a; let B := akkScheme k; let Ck := B.C; let e := B.e; let CN := B.CN; let eN := B.eN
  let D_m : Nat := 2 * (256 * CN) ^ 5 + 1; let C_big : Nat := Ck * (D_m + 5 * eN) + 1
  let K := max ((C * C_big) ^ a) 5; obtain ⟨t, _, hpoly⟩ := exists_poly_lt_two_pow K 1 0 ((e + 1) * a)
  have ht2 : 2 ≤ t := by
    by_contra hlt; have ht1 : t = 1 := (by omega)
    have hK5 : 5 ≤ K := le_max_right _ _; rw [ht1] at hpoly; simp at hpoly; omega
  let n := 2 ^ t; have hn : 4 ≤ n := (by decide : 4 ≤ 2 ^ 2).trans (pwR (by decide) ht2)
  let S := B.build n hn; let M := 256 * S.N; let m := M ^ 5; have hN1 := S.profile.npos
  have hm : 0 < m := Nat.pow_pos (by dsimp only [M]; omega)
  let P_sub := S.profile.subcubePartition.1; let R := subcubePartition_lift_rectPartition hm P_sub
  refine ⟨S.N, M, hN1, le_refl _, S.fn, R, akCSepU R, akCSepU_size R, fun π hπ => ?_⟩; let uc := max S.u0 S.u1
  have hR_sz := (subcubePartition_lift_rectPartition_size_le hm P_sub S.profile.subcubePartition.2).2
  have h2m_lt : 2 * m < 2 ^ ((D_m - 1 + 5 * eN * t) + 1) := by
    have hm1 : m ≤ ((256 * CN) * n ^ eN) ^ 5 := pwL ((mlL 256 S.hN).trans_eq (Nat.mul_assoc ..).symm) 5
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm eN 5] at hm1
    have hm_le : 2 * m ≤ (2 * (256 * CN) ^ 5) * n ^ (5 * eN) := (mlL 2 hm1).trans_eq (Nat.mul_assoc ..).symm
    have hcoef : 2 * (256 * CN) ^ 5 < 2 ^ D_m := (by omega : _ < 2 * (256 * CN) ^ 5 + 1).trans_le lt_two_pow_self.le
    have hn_pow : n ^ (5 * eN) = 2 ^ (5 * eN * t) := by dsimp only [n]; rw [← Nat.pow_mul, Nat.mul_comm t (5 * eN)]
    have hpow_sum : 2 ^ D_m * 2 ^ (5 * eN * t) = 2 ^ ((D_m - 1 + 5 * eN * t) + 1) :=
      (by rw [← Nat.pow_add]; congr 1; dsimp only [D_m]; omega)
    exact hm_le.trans_lt (by rw [hn_pow]; exact (Nat.mul_lt_mul_of_pos_right hcoef
      (Nat.pow_pos (by decide))).trans_eq hpow_sum)
  have hlog_2m : Nat.log 2 (2 * m) + 1 ≤ (D_m + 5 * eN) * t := by
    have := nl2Le h2m_lt; have hDm : 1 ≤ D_m := (by dsimp only [D_m]; omega)
    have := Nat.le_mul_of_pos_right D_m (by omega : 0 < t); rw [Nat.add_mul]; omega
  have hR_lt : R.size < 2 ^ (uc * (Nat.log 2 (2 * m) + 1) + 1) := by
    have hpu := pwL (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * m)).le uc
    rw [← Nat.pow_mul, Nat.mul_comm (Nat.log 2 (2 * m) + 1) uc] at hpu
    exact Nat.lt_of_le_of_lt (hR_sz.trans hpu) (Nat.pow_lt_pow_right (by decide) (by omega))
  have huc := max_le (S.hu0.trans (mlL _ (pwL ((clog_le_iff_le_pow (by decide)).mpr (le_refl n)) e)))
    (S.hu1.trans (mlL _ (pwL ((clog_le_iff_le_pow (by decide)).mpr (le_refl n)) e)))
  have hlogR : Nat.log 2 R.size + 1 ≤ C_big * n ^ (k + 1) * t ^ (e + 1) := by
    have h1 := nl2Le hR_lt
    have hpos : 1 ≤ n ^ (k + 1) * t ^ (e + 1) := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    have hmul : uc * (Nat.log 2 (2 * m) + 1) ≤ Ck * (D_m + 5 * eN) * n ^ (k + 1) * t ^ (e + 1) := by
      refine (Nat.mul_le_mul huc hlog_2m).trans_eq ?_; dsimp only [Ck]; rw [Nat.mul_assoc (B.C * n ^ (k + 1)) (t ^ e),
        Nat.mul_left_comm (t ^ e) (D_m + 5 * eN) t, ← Nat.pow_succ, ← Nat.mul_assoc (B.C * n ^ (k + 1)),
        Nat.mul_assoc B.C (n ^ (k + 1)), Nat.mul_comm (n ^ (k + 1)) (D_m + 5 * eN), ← Nat.mul_assoc B.C]
    have h3 : Nat.log 2 R.size + 1 ≤ Ck * (D_m + 5 * eN) * n ^ (k + 1) * t ^ (e + 1) + 1 := by
      dsimp only [uc] at h1 hmul; omega
    refine h3.trans ((adL (Nat.le_refl _) (hpos.trans_eq (Nat.one_mul _).symm)).trans_eq ?_)
    dsimp only [C_big]; rw [Nat.mul_assoc (Ck * (D_m + 5 * eN)), ← Nat.add_mul, ← Nat.mul_assoc]
  obtain ⟨Td_d, ⟨Td, hTd_le, hTd_comp⟩, _, hmul_cc⟩ := gpw_lifting_bool_fn hN1 (le_refl M) ⟨π, le_refl _, hπ⟩
  have hlog_m : 12 ≤ Nat.log 2 m := by
    by_contra hlt
    have hm12 : 2 ^ 12 ≤ m := (by decide : 2 ^ 12 ≤ (2 ^ 3) ^ 5).trans (pwL (by dsimp only [M]; omega) 5)
    have := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).trans_le (pwR (by decide : 1 ≤ 2) (by omega :
      Nat.log 2 m + 1 ≤ 12)); omega
  have hcc_lb : n ^ (2 * k + 1) ≤ π.ccCost := by
    have h1 := (S.profile.dt_lb Td hTd_comp).trans hTd_le
    have h2 : 12 * Td_d ≤ Td_d * Nat.log 2 m := (Nat.mul_comm Td_d 12) ▸ mlL _ hlog_m
    exact Nat.le_of_mul_le_mul_left ((mlL 12 h1).trans (h2.trans hmul_cc)) (by decide : 0 < 12)
  exact akSepClose (by omega) hlogR (Nat.lt_of_le_of_lt (mlR _ (le_max_left _ _)) (by simpa using hpoly))
    (akk_hexp hb hab) hcc_lb
/-- **AKK '16 Communication Partition Separation (`D^{cc}(F) ≥ (log₂ χ(F))^{2 - o(1)}`):**
Strictly sharpens `CommunicationLandscapeGPWAtlas` from exponent `5 / 4` to `2 - o(1)`. -/
theorem akk16_partition_almost_quadratic_cc_separation (C a b : Nat) (hb : 0 < b) (hab : a < 2 * b) :
    ∃ (N M : Nat), 1 ≤ N ∧ 256 * N ≤ M ∧ ∃ f : Assignment N → Bool, let m := M ^ 5
      ∃ R : MonoRectPartition (liftedFn f m), ∀ π : DetCommProtocol (XDom N m)
        (YDom N m) Bool, π.ComputesFn (liftedFn f m) → (C * (Nat.log 2 R.size + 1)) ^ a < π.ccCost ^ b :=
  let ⟨N, M, hN, hM, f, R, _, _, hsep⟩ := akCSep C a b hb hab; ⟨N, M, hN, hM, f, R, hsep⟩
/-- **AKK '16 Unambiguous `1`-Partition Separation (`D^{cc}(F) ≥ (log₂ U¹(F))^{2 - o(1)}`):**
Strict improvement of `GPWCommunicationSeparations.total_det_vs_unambig_poly_sep` from `5 / 4` to `2 - o(1)`. -/
theorem akk16_u1_almost_quadratic_cc_separation (C a b : Nat) (hb : 0 < b) (hab : a < 2 * b) :
    ∃ (N M : Nat), 1 ≤ N ∧ 256 * N ≤ M ∧ ∃ f : Assignment N → Bool, let m := M ^ 5
      ∃ U : UnambigRectPartition (liftedFn f m) true, ∀ π : DetCommProtocol (XDom N m)
        (YDom N m) Bool, π.ComputesFn (liftedFn f m) → (C * (Nat.log 2 U.size + 1)) ^ a < π.ccCost ^ b := by
  obtain ⟨N, M, hN, hM, f, R, U, hU_le, hsep⟩ := akCSep C a b hb hab; refine ⟨N, M, hN, hM, f, U, fun π hπ => ?_⟩
  exact Nat.lt_of_le_of_lt (pwL (mlL C (Nat.add_le_add_right (Nat.log_mono_right (b := 2) hU_le) 1)) a) (hsep π hπ)
section
/-! ## Section 3: Pointer Grid Separation (`ABBLSS '17`: `D(f) = Ω̃(R₀(f)^2)`) -/
/-- Bit-width for column backpointers (`ceil(log_2 m)`). -/
def abblssLm (m : Nat) : Nat := Nat.clog 2 m
/-- Bit-width for row mask values (`ceil(log_2 p)`). -/
def abblssLp (p : Nat) : Nat := Nat.clog 2 p
/-- Bit-width of a single pointer-grid cell `(val, back, mask)`. -/
def abblssCellW (p m : Nat) : Nat := 1 + abblssLm m + abblssLp p
/-- Total input bit-length `p * m * cellWidth` of `abblssPtrFn p m`. -/
def abblssBits (p m : Nat) : Nat := p * m * abblssCellW p m
private abbrev AbBits (p m : Nat) := Assignment (abblssBits p m)
/-- Maps grid coordinates `(r, j, off)` to a flattened input bit index. -/
def abblssCellBit (p m : Nat) (r : Fin p) (j : Fin m) (off : Fin (abblssCellW p m)) : Fin (abblssBits p m) :=
  ⟨(r.val * m + j.val) * abblssCellW p m + off.val, by
    have h1 : r.val * m + j.val < p * m := (Nat.add_lt_add_left j.isLt _).trans_le ((succ_mul _ _).symm ▸ mlR m r.isLt)
    exact (Nat.add_lt_add_left off.isLt _).trans_le ((succ_mul _ _).symm ▸ mlR _ h1)⟩
private theorem abInj {p m : Nat} {r₁ r₂ : Fin p} {j₁ j₂ : Fin m} {o₁ o₂ : Fin (abblssCellW p m)}
    (h : abblssCellBit p m r₁ j₁ o₁ = abblssCellBit p m r₂ j₂ o₂) : r₁ = r₂ ∧ j₁ = j₂ ∧ o₁ = o₂ :=
  let ⟨hq, ho⟩ := nat_mul_add_inj o₁.isLt o₂.isLt (congrArg Fin.val h)
  let ⟨hr, hj⟩ := nat_mul_add_inj j₁.isLt j₂.isLt hq; ⟨Fin.ext hr, Fin.ext hj, Fin.ext ho⟩
private def dCell (p m : Nat) (idx : Fin (abblssBits p m)) : Fin p × Fin m × Fin (abblssCellW p m) :=
  let cw := abblssCellW p m; have hcw : 0 < cw := by dsimp only [cw, abblssCellW]; omega
  let hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by subst h0; exact absurd idx.isLt (by simp [abblssBits])
  let q := idx.val / cw; have hq : q < p * m := div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact idx.isLt)
  (⟨q / m, div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq)⟩,
   ⟨q % m, Nat.mod_lt _ hm⟩, ⟨idx.val % cw, Nat.mod_lt _ hcw⟩)
private theorem abDec {p m : Nat} (idx : Fin (abblssBits p m)) :
    let d := dCell p m idx; abblssCellBit p m d.1 d.2.1 d.2.2 = idx := by
  dsimp only [dCell, abblssCellBit]; apply Fin.ext; simp only [Fin.val_mk]
  rw [div_add_mod' (idx.val / abblssCellW p m) m, div_add_mod' idx.val (abblssCellW p m)]
private theorem decAb {p m : Nat} (r : Fin p) (j : Fin m) (o : Fin (abblssCellW p m)) :
    dCell p m (abblssCellBit p m r j o) = (r, j, o) :=
  let ⟨h1, h2, h3⟩ := abInj (abDec (abblssCellBit p m r j o)); Prod.ext h1 (Prod.ext h2 h3)
private abbrev abBit := @abblssCellBit
private abbrev abLm := @abblssLm
private abbrev abLp := @abblssLp
private theorem cw0 {p m : Nat} : 0 < abblssCellW p m := by dsimp only [abblssCellW]; omega
private theorem cwLm {p m : Nat} (k : Fin (abblssLm m)) : 1 + k.val < abblssCellW p m := by dsimp [abblssCellW]; omega
private theorem cwLp {p m : Nat} (k : Fin (abblssLp p)) :
    1 + abblssLm m + k.val < abblssCellW p m := by dsimp only [abblssCellW]; omega
/-- Boolean validity flag bit stored at cell `(r, j)`. -/
def abblssPtrVal {p m : Nat} (z : Assignment (abblssBits p m)) (r : Fin p) (j : Fin m) : Bool :=
  z (abblssCellBit p m r j ⟨0, by dsimp only [abblssCellW]; omega⟩)
/-- Decoded column backpointer stored at cell `(r, j)`. -/
def abblssPtrBack {p m : Nat} (z : Assignment (abblssBits p m)) (r : Fin p) (j : Fin m) : Nat :=
  bitsToNat (abblssLm m) fun k => z (abblssCellBit p m r j ⟨1 + k.val, by dsimp only [abblssCellW]; omega⟩)
/-- Decoded Vandermonde mask scalar stored at cell `(r, j)`. -/
def abblssPtrMask {p m : Nat} (z : Assignment (abblssBits p m)) (r : Fin p) (j : Fin m) : Nat :=
  bitsToNat (abblssLp p) fun k => z (abblssCellBit p m r j ⟨1 + abblssLm m + k.val, by dsimp only [abblssCellW]; omega⟩)
/-- Vandermonde forward pointer `r_j = sum_r r^j * mask(r, b) mod p`. -/
def abblssPtrFwd (p m : Nat) [NeZero p] (z : Assignment (abblssBits p m)) (j b : Fin m) : Fin p :=
  let s : ZMod p := ∑ r : Fin p, ((r.val : ZMod p) ^ j.val) * ((abblssPtrMask z r b : Nat) : ZMod p)
  ⟨s.val, ZMod.val_lt s⟩
/-- **ABBLSS '17 Pointer-Grid Function:** `true` iff some `b` has an all-`1` column
whose Vandermonde forward pointers `(r_j, j)` are `0`-cells pointing back to `b`. -/
def abblssPtrFn (p m : Nat) [NeZero p] (z : Assignment (abblssBits p m)) : Bool :=
  decide (∃ b : Fin m, (∀ r : Fin p, abblssPtrVal z r b = true) ∧ (∀ j : Fin m, j ≠ b →
    let rj := abblssPtrFwd p m z j b; abblssPtrVal z rj j = false ∧ abblssPtrBack z rj j = b.val))
private abbrev abV := @abblssPtrVal
private abbrev abB := @abblssPtrBack
private abbrev abM := @abblssPtrMask
private abbrev abF := @abblssPtrFwd
private abbrev ABB := abblssBits
private abbrev abW := abblssCellW
private theorem vSurj (p m : Nat) [Fact p.Prime] (I : Finset (Fin p)) (hI : I.card = m) (target : Fin m → ZMod p) :
    ∃ x : Fin p → ZMod p, (∀ r, r ∉ I → x r = 0) ∧ ∀ j : Fin m, ∑ r ∈ I, (r.val : ZMod p) ^ j.val * x r = target j := by
  let e : Fin m ≃ I := (Fintype.equivFinOfCardEq (by simp [hI])).symm
  let rFn : Fin m → ZMod p := fun i => ((e i).1.val : ZMod p)
  let M : Matrix (Fin m) (Fin m) (ZMod p) := (Matrix.vandermonde rFn).transpose
  have hr_inj : Function.Injective rFn := fun a b hab => by
    have hv := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt (e a).1.isLt, ZMod.val_natCast_of_lt (e b).1.isLt] at hv
    exact e.injective (Subtype.ext (Fin.ext hv))
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde, Finset.prod_ne_zero_iff]; intro i _
    rw [Finset.prod_ne_zero_iff]; intro j hj
    exact sub_ne_zero.mpr fun h => absurd (hr_inj h) (ne_of_gt (Finset.mem_Ioi.mp hj))
  let _invM : Invertible M := Matrix.invertibleOfIsUnitDet M (isUnit_iff_ne_zero.mpr hdet)
  let y : Fin m → ZMod p := M⁻¹.mulVec target; have hy : M.mulVec y = target := by
    dsimp only [y]; rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  refine ⟨fun r => if hr : r ∈ I then y (e.symm ⟨r, hr⟩) else 0, fun r hr => by simp [hr], fun j => ?_⟩
  have hsum : ∑ i : Fin m, rFn i ^ j.val * y i = target j := by
    simpa [M, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply] using congrFun hy j
  rw [← hsum, ← Finset.sum_coe_sort I]; exact (Fintype.sum_equiv e (fun a => rFn a ^ j.val * y a)
    (fun r : I => (r.1.val : ZMod p) ^ j.val * (if hr : r.1 ∈ I then y (e.symm ⟨r.1, hr⟩) else 0))
    fun a => by simp [rFn, (e a).2]).symm
private structure PtrAdv (p m k : Nat) where
  comm : Fin p → Fin m → Bool
  val : Fin p → Fin m → Bool
  back : Fin p → Fin m → Nat
  cnt : Fin m → Nat
  cnt_eq : ∀ j, (Finset.univ.filter fun r => comm r j = true).card = cnt j
  true_le : ∀ j, cnt j ≤ k → ∀ r, comm r j = true → val r j = true
  witness_lt : ∀ j t, k ≤ t → t < cnt j → t < 2 * k → ∃ r, comm r j = true ∧ val r j = false ∧ back r j = t - k
private def pRd {p m k : Nat} (S : PtrAdv p m k) (r : Fin p) (j : Fin m) (o : Fin (abW p m)) : Bool :=
  if o.val = 0 then S.val r j else if _ : o.val < 1 + abblssLm m then Nat.testBit (S.back r j) (o.val - 1) else false
private def pStep {p m k : Nat} (S : PtrAdv p m k) (r₀ : Fin p) (j₀ : Fin m) (hunc : S.comm r₀ j₀ = false) :
    PtrAdv p m k where
  comm r j := if r = r₀ ∧ j = j₀ then true else S.comm r j
  val r j := if r = r₀ ∧ j = j₀ then decide (S.cnt j₀ < k) else S.val r j
  back r j := if r = r₀ ∧ j = j₀ then (if k ≤ S.cnt j₀ ∧ S.cnt j₀ < 2 * k then S.cnt j₀ - k else 0) else S.back r j
  cnt j := if j = j₀ then S.cnt j₀ + 1 else S.cnt j
  cnt_eq j := by
    by_cases hj : j = j₀
    · subst hj; have hset : (Finset.univ.filter fun r => (if r = r₀ ∧ j = j then true else S.comm r j) = true) =
          insert r₀ (Finset.univ.filter fun r => S.comm r j = true) := Finset.ext fun r => by
        simp only [Finset.mem_filter, fMU, true_and, mem_insert]; by_cases hr : r = r₀ <;> simp [hr]
      rw [hset, card_insert_of_notMem (by simp [hunc]), S.cnt_eq]; simp
    · simp only [hj, ↓reduceIte, and_false, ↓reduceIte]; exact S.cnt_eq j
  true_le j hle r hr := by
    by_cases hj : j = j₀
    · subst hj; simp only [↓reduceIte] at hle; by_cases hrr : r = r₀
      · subst hrr; simp only [eq_self_iff_true, and_self, ↓reduceIte, decide_eq_true_eq]; omega
      · simp only [hrr, false_and, ↓reduceIte] at hr ⊢; exact S.true_le j (by omega) r hr
    · simp only [hj, and_false, ↓reduceIte] at hr ⊢; exact S.true_le j (by simpa [hj] using hle) r hr
  witness_lt j t hkt ht h2k := by
    by_cases hj : j = j₀
    · subst hj; simp only [↓reduceIte] at ht; by_cases hlast : t = S.cnt j
      · exact ⟨r₀, by simp, by simp [Nat.not_lt.mpr (hlast ▸ hkt)], by simp [hlast ▸ hkt, hlast ▸ h2k, hlast]⟩
      · obtain ⟨r, hrc, hrv, hrb⟩ := S.witness_lt j t hkt (by omega) h2k
        have hne : r ≠ r₀ := fun h => by subst h; rw [hunc] at hrc; cases hrc
        exact ⟨r, by simp [hne, hrc], by simp [hne, hrv], by simp [hne, hrb]⟩
    · obtain ⟨r, hrc, hrv, hrb⟩ := S.witness_lt j t hkt (by simpa [hj] using ht) h2k
      exact ⟨r, by simp [hj, hrc], by simp [hj, hrv], by simp [hj, hrb]⟩
private def pAg {p m k : Nat} (S : PtrAdv p m k) (z : AbBits p m) : Prop :=
  ∀ r j o, S.comm r j = true → z (abBit p m r j o) = pRd S r j o
private theorem pExUnc {p : Nat} {f : Fin p → Bool} {c : Nat}
    (hc : (Finset.univ.filter fun r => f r = true).card = c) (hlt : c < p) : ∃ r : Fin p, f r = false := by
  by_contra hno; push Not at hno
  have hall : (Finset.univ.filter fun r => f r = true) = Finset.univ := Finset.ext fun r => by
    simp only [Finset.mem_filter, fMU, true_and]; cases h : f r <;> [exact absurd h (hno r); simp]
  rw [hall, card_univ, Fintype.card_fin] at hc; omega
private theorem pFin {p m k : Nat} [Fact p.Prime] (hk : 1 ≤ k) (hm : m = 2 * k) (hp : 2 * m ≤ p)
    (S : PtrAdv p m k) (hlt : ∑ j : Fin m, S.cnt j < k * k) :
    ∃ z₀ z₁ : AbBits p m, pAg S z₀ ∧ pAg S z₁ ∧ abblssPtrFn p m z₀ = false ∧ abblssPtrFn p m z₁ = true := by
  have : NeZero p := ⟨by omega⟩
  let z₀ : AbBits p m := fun idx => let d := dCell p m idx; if S.comm d.1 d.2.1 then pRd S d.1 d.2.1 d.2.2 else false
  have hz₀_eq : ∀ r j o, z₀ (abBit p m r j o) = if S.comm r j then pRd S r j o else false :=
    fun r j o => by dsimp only [z₀]; rw [decAb]
  have hz₀_val : ∀ r j, abblssPtrVal z₀ r j = if S.comm r j then S.val r j else false := fun r j => by
    dsimp only [abV, abblssPtrVal]; rw [hz₀_eq]; cases S.comm r j <;> simp [pRd]
  have hf₀ : abblssPtrFn p m z₀ = false := by
    simp only [abblssPtrFn, decide_eq_false_iff_not, not_exists, not_and]; intro b hb _; by_cases hcb : S.cnt b ≤ k
    · obtain ⟨r₀, hr₀⟩ := pExUnc (S.cnt_eq b) (by omega); have := hb r₀; rw [hz₀_val, hr₀] at this; cases this
    · obtain ⟨r₀, hrc, hrv, _⟩ := S.witness_lt b k (le_refl k) (by omega) (by omega)
      have := hb r₀; rw [hz₀_val, hrc, hrv] at this; cases this
  obtain ⟨b₀, hb₀⟩ : ∃ b : Fin k, S.cnt ⟨b.val, by omega⟩ < k := by
    by_contra hno; push Not at hno; let emb : Fin k → Fin m := fun b => ⟨b.val, by omega⟩
    have hsum_k : k * k ≤ ∑ b : Fin k, S.cnt (emb b) :=
      (fSLS fun b _ => hno b).trans_eq' (by simp [sum_const, smul_eq_mul])
    have hle_m : ∑ b : Fin k, S.cnt (emb b) ≤ ∑ j : Fin m, S.cnt j := by
      rw [← sum_image (f := S.cnt) fun a _ b _ h => Fin.ext (by simpa [emb] using congrArg Fin.val h)]
      exact sum_le_sum_of_subset (subset_univ _)
    exact absurd (hsum_k.trans hle_m) (not_le_of_gt hlt)
  let bS : Fin m := ⟨b₀.val, by omega⟩; have hbS_lt : S.cnt bS < k := hb₀
  let uncSet : Finset (Fin p) := Finset.univ.filter fun r => S.comm r bS = false
  have hunc_card : m ≤ uncSet.card := by
    have hpart : (Finset.univ.filter fun r => S.comm r bS = true).card + uncSet.card = p := by
      rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; cases h2),
        show (Finset.univ.filter fun r => S.comm r bS = true) ∪ uncSet = Finset.univ from Finset.ext fun r => by
          simp only [uncSet, mem_union, Finset.mem_filter, fMU, true_and]; cases S.comm r bS <;> simp,
        card_univ, Fintype.card_fin]
    rw [S.cnt_eq] at hpart; omega
  obtain ⟨I, hI_sub, hI_card⟩ := exists_subset_card_eq hunc_card
  have hex_tgt : ∀ j : Fin m, ∃ r : Fin p,
      (S.comm r j = true ∧ S.val r j = false ∧ S.back r j = bS.val) ∨ S.comm r j = false := fun j => by
    by_cases h2k : 2 * k ≤ S.cnt j
    · obtain ⟨r, hrc, hrv, hrb⟩ := S.witness_lt j (k + b₀.val) (by omega) (by omega) (by omega)
      exact ⟨r, Or.inl ⟨hrc, hrv, by simpa [bS] using hrb⟩⟩
    · obtain ⟨r, hr⟩ := pExUnc (S.cnt_eq j) (by omega); exact ⟨r, Or.inr hr⟩
  choose rTgt hrTgt using hex_tgt
  obtain ⟨xMask, hxMask_zero, hxMask_sum⟩ := vSurj p m I hI_card (fun j => ((rTgt j).val : ZMod p))
  let f1 (r : Fin p) (j : Fin m) (o : Fin (abW p m)) : Bool := if S.comm r j then pRd S r j o else if j = bS then
    if o.val = 0 then true else if o.val < 1 + abLm m then false else Nat.testBit (xMask r).val (o.val - (1 + abLm m))
    else if o.val = 0 then false else if o.val < 1 + abLm m then Nat.testBit bS.val (o.val - 1) else false
  let z₁ : AbBits p m := fun idx => let d := dCell p m idx; f1 d.1 d.2.1 d.2.2
  have hz₁_eq : ∀ r j o, z₁ (abBit p m r j o) = f1 r j o := fun r j o => by dsimp only [z₁]; rw [decAb]
  have hz₁_mask : ∀ r : Fin p, abM z₁ r bS = (xMask r).val := fun r => by
    have hbits : ∀ (v : Nat) (_hv : v < 2 ^ abLp p),
        (∀ k' : Fin (abLp p), z₁ (abBit p m r bS ⟨1 + abLm m + k'.val, cwLp k'⟩) = Nat.testBit v k'.val) →
        abM z₁ r bS = v := fun v hv hkb => by
      dsimp only [abM, abblssPtrMask]; rw [show (fun k' : Fin (abLp p) =>
        z₁ (abBit p m r bS ⟨1 + abLm m + k'.val, cwLp k'⟩)) = natToBits (abLp p) v from funext hkb,
        bitsToNat_natToBits (abLp p) v hv]
    by_cases hcr : S.comm r bS = true
    · have hrI : r ∉ I := fun hri => by have := (fFMe (hI_sub hri)).2; rw [hcr] at this; cases this
      rw [hxMask_zero r hrI, ZMod.val_zero]; exact hbits 0 (Nat.pow_pos (by decide)) fun k' => by
        rw [hz₁_eq]; dsimp only [f1]; simp only [hcr, ↓reduceIte, pRd]
        simp [show 1 + abLm m + k'.val ≠ 0 by omega, show ¬ 1 + abLm m + k'.val < 1 + abLm m by omega]
    · have hcf := Bool.eq_false_iff.mpr hcr
      exact hbits (xMask r).val ((ZMod.val_lt (xMask r)).trans_le (Nat.le_pow_clog (by decide : 1 < 2) p)) fun k' => by
        rw [hz₁_eq]; dsimp only [f1]; simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        simp [show 1 + abLm m + k'.val ≠ 0 by omega, show ¬ 1 + abLm m + k'.val < 1 + abLm m by omega]
  have hz₁_fwd : ∀ j : Fin m, abF p m z₁ j bS = rTgt j := fun j => Fin.ext (by dsimp only [abF, abblssPtrFwd]; rw [fSC
    (s := Finset.univ) (f := fun r : Fin p => ((r.val : ZMod p) ^ j.val) * ((abM z₁ r bS : Nat) : ZMod p))
    (fun r _ => by rw [hz₁_mask r, ZMod.natCast_zmod_val]), ← Finset.sum_subset (subset_univ I) fun r _ hri => by
      simp [hxMask_zero r hri], hxMask_sum j, ZMod.val_natCast_of_lt (rTgt j).isLt])
  refine ⟨z₀, z₁, fun r j o hc => by rw [hz₀_eq, hc]; rfl,
    fun r j o hc => by rw [hz₁_eq]; dsimp only [f1]; rw [hc]; rfl, hf₀, ?_⟩
  simp only [abblssPtrFn, decide_eq_true_eq]; refine ⟨bS, fun r => ?_, fun j hjb => ?_⟩
  · dsimp only [abV, abblssPtrVal]; rw [hz₁_eq]; dsimp only [f1]
    cases hc : S.comm r bS <;> [simp; (simp only [↓reduceIte, pRd, ↓reduceIte]; exact S.true_le bS hbS_lt.le r hc)]
  · dsimp only [abF] at hz₁_fwd; rw [hz₁_fwd j]
    refine ⟨by dsimp only [abV, abblssPtrVal]; rw [hz₁_eq]; dsimp only [f1]; rcases hrTgt j with ⟨hrc, hrv, _⟩ | hunc
      <;> [simp [hrc, pRd, hrv]; simp [hunc, hjb]], ?_⟩
    dsimp only [abB, abblssPtrBack]; rw [show (fun k' : Fin (abLm m) =>
      z₁ (abBit p m (rTgt j) j ⟨1 + k'.val, cwLm k'⟩)) = natToBits (abLm m) bS.val from funext fun k' => by
        rw [hz₁_eq]; dsimp only [f1]; rcases hrTgt j with ⟨hrc, _, hrb⟩ | hunc <;> [simp [hrc, pRd,
          show 1 + k'.val ≠ 0 by omega, show 1 + k'.val < 1 + abLm m by omega, hrb, natToBits];
          simp [hunc, hjb, show 1 + k'.val ≠ 0 by omega, show 1 + k'.val < 1 + abLm m by omega, natToBits]],
      bitsToNat_natToBits (abLm m) bS.val (bS.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) m))]
private theorem abSim {p m k : Nat} [Fact p.Prime] (hk : 1 ≤ k) (hm : m = 2 * k) (hp : 2 * m ≤ p) :
    ∀ (T : QueryDT (ABB p m) Bool) (S : PtrAdv p m k),
    (∀ z, pAg S z → T.eval z = abblssPtrFn p m z) → k * k ≤ (∑ j : Fin m, S.cnt j) + dtDepth T
  | .leaf out, S, hev => by
      by_contra hlt; have hdt0 : dtDepth (.leaf out : QueryDT (ABB p m) Bool) = 0 := rfl
      rw [hdt0, Nat.add_zero] at hlt; obtain ⟨z₀, z₁, ha₀, ha₁, hf₀, hf₁⟩ := pFin hk hm hp S (by omega)
      have e₀ := hev z₀ ha₀; have e₁ := hev z₁ ha₁; dsimp only [QueryTFNP.QueryDT.eval] at e₀ e₁
      rw [e₀] at e₁; rw [hf₀, hf₁] at e₁; cases e₁
  | .branch idx ch, S, hev => by
      let d := dCell p m idx; have hid : abBit p m d.1 d.2.1 d.2.2 = idx := abDec idx; have hbr_le := dtBLe ch
      by_cases hc : S.comm d.1 d.2.1 = true
      · let b := pRd S d.1 d.2.1 d.2.2; have ih := abSim hk hm hp (ch b) S fun z hz => by
          have hze := hev z hz; dsimp only [QueryTFNP.QueryDT.eval] at hze; rwa [← hid, hz d.1 d.2.1 d.2.2 hc] at hze
        have := hbr_le b; simp only [dtDepth]; omega
      · have hcf := Bool.eq_false_iff.mpr hc; let S' := pStep S d.1 d.2.1 hcf; let b := pRd S' d.1 d.2.1 d.2.2
        have ih := abSim hk hm hp (ch b) S' fun z hz => by
          have hze := hev z fun r j o hrc => by
            have hne : ¬ (r = d.1 ∧ j = d.2.1) := fun ⟨h1, h2⟩ => by
              have hrc' : S.comm d.1 d.2.1 = true := h1 ▸ h2 ▸ hrc; rw [hcf] at hrc'; cases hrc'
            have hz' := hz r j o (by dsimp only [S', pStep]; simp [hne, hrc])
            dsimp only [S', pRd, pStep] at hz' ⊢; simp only [hne, ↓reduceIte] at hz'; exact hz'
          dsimp only [QueryTFNP.QueryDT.eval] at hze
          rwa [← hid, hz d.1 d.2.1 d.2.2 (by dsimp only [S', pStep]; simp)] at hze
        have hsum : ∑ j : Fin m, S'.cnt j = (∑ j : Fin m, S.cnt j) + 1 := sumIteAt1 S.cnt d.2.1
        have := hbr_le b; simp only [dtDepth]; omega
/-- Unconditional adversary lower bound `D(abblssPtrFn p m) >= k^2` for `m = 2k, 2m <= p`. -/
theorem abblssPtrFn_dt_lb {p m k : Nat} [Fact p.Prime] (hk : 1 ≤ k) (hm : m = 2 * k) (hp : 2 * m ≤ p)
    (T : QueryDT (abblssBits p m) Bool) (hT : dtComputeFn T (abblssPtrFn p m)) : k * k ≤ dtDepth T := by
  let S₀ : PtrAdv p m k :=
    { comm := fun _ _ => false, val := fun _ _ => false, back := fun _ _ => 0, cnt := fun _ => 0
      cnt_eq := fun _ => by simp
      true_le := fun _ _ _ h => by cases h
      witness_lt := fun _ _ _ ht _ => by omega }
  simpa [S₀] using abSim hk hm hp T S₀ fun z _ => hT z
/-- Zero-error (Las Vegas) randomized query complexity upper bound `R₀(f) ≤ B`. -/
def HasZeroErrorRandDT {N : Nat} (f : Assignment N → Bool) (B : ℝ) : Prop :=
  ∃ T : RandDT N Bool, (∀ e ∈ T.entries, ∀ z, e.2.eval z = f z) ∧ ∀ z, T.expect (fun t => (dtCost t z : ℝ)) ≤ B
noncomputable section
private theorem dtBind_spec {m : Nat} {α β : Type} : ∀ (t : QueryDT m α) (k : α → QueryDT m β) (z : Asg m),
    (dtBind t k).eval z = (k (t.eval z)).eval z ∧ dtCost (dtBind t k) z = dtCost t z + dtCost (k (t.eval z)) z
  | .leaf _, _, _ => by simp [dtBind, QueryTFNP.QueryDT.eval, dtCost]
  | .branch i ch, k, z => by
      simp only [dtBind, QueryTFNP.QueryDT.eval, dtCost]
      have h := dtBind_spec (ch (z i)) k z; exact ⟨h.1, by simp [h.2, Nat.add_assoc]⟩
private theorem rSum {α : Type} (L : List α) (hL : L ≠ []) : (L.map fun _ => (1 : ℝ) / L.length).sum = 1 := by
  have hl : (L.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (length_pos_iff_ne_nil.mpr hL).ne'
  have hmap : (L.map fun _ => (1 : ℝ) / L.length) = List.replicate L.length (1 / (L.length : ℝ)) := by
    induction L with | nil => rfl | cons _ _ ih => simp [ih, replicate_succ]
  rw [hmap, sum_replicate, nsmul_eq_mul, mul_one_div_cancel hl]
private theorem lmSumLe {α : Type} (L : List α) {f g : α → ℝ} (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with | nil => simp | cons x xs ih =>
    simp only [map_cons, sum_cons]; exact add_le_add (h x mCS) (ih fun y hy => h y (mem_cons_of_mem _ hy))
private theorem bSpl {α : Type} (L : List α) (P : α → Bool) :
    (L.filter P).length + (L.filter fun x => !P x).length = L.length := by
  induction L with | nil => simp | cons x xs ih => simp only [filter_cons, length_cons]; cases P x <;> simp <;> omega
private theorem rDivLe {a b c : ℝ} (hc : 0 < c) (h : c * a ≤ b) : a ≤ b / c :=
  (le_div_iff₀ hc).mpr ((mul_comm c a).symm ▸ h)
private theorem iSum {α : Type} (L : List α) (P : α → Bool) (a b : ℝ) : (L.map fun x => if P x then a else b).sum =
    ((L.filter P).length : ℝ) * a + ((L.filter fun x => !P x).length : ℝ) * b := by
  induction L with | nil => simp | cons x xs ih =>
    simp only [map_cons, sum_cons, filter_cons, ih]
    cases hpx : P x <;> simp only [hpx, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, length_cons,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul] <;> [rw [add_left_comm, add_comm b]; rw [← add_assoc, add_comm a]]
private def lU {α : Type} (L : List α) (hL : L ≠ []) : FinDist α where
  entries := L.map fun a => (1 / (L.length : ℝ), a)
  nonneg e he := by obtain ⟨_, _, rfl⟩ := mMpe he; exact rOneDivNN L.length
  sum_one := by rw [map_map]; exact rSum L hL
private theorem luExp {α : Type} (L : List α) (hL : L ≠ []) (g : α → ℝ) :
    (lU L hL).expect g = (L.map g).sum / L.length := by
  dsimp only [FinDist.expect, lU]; rw [map_map]; dsimp only [Function.comp_def]
  rw [lmCSum]; simp only [one_div, inv_mul_eq_div]
private theorem expect_add {α : Type} (D : FinDist α) (f g : α → ℝ) :
    D.expect (fun a => f a + g a) = D.expect f + D.expect g := by
  dsimp only [FinDist.expect]; induction D.entries with
  | nil => simp | cons _ _ ih => simp only [map_cons, sum_cons, ih]; rw [mul_add, add_add_add_comm]
private def rBT {N : Nat} {α β : Type} : QueryDT N α → (α → RandDT N β) → RandDT N β
  | .leaf a, k => k a
  | .branch i ch, k => FinDist.map (fun lr : QueryDT N β × QueryDT N β => .branch i fun b => if b then lr.2 else lr.1)
      ((rBT (ch false) k).prod (rBT (ch true) k))
private theorem rBTm {N : Nat} {α β : Type} {z : Asg N} {P : α → β → Prop} (t : QueryDT N α) (k : α → RandDT N β)
    (hk : ∀ e ∈ (k (t.eval z)).entries, P (t.eval z) (e.2.eval z)) :
    ∀ e ∈ (rBT t k).entries, P (t.eval z) (e.2.eval z) := by
  induction t with | leaf _ => exact hk | branch i ch ih =>
    intro e he; dsimp only [rBT, FinDist.map, FinDist.prod] at he; obtain ⟨lr, hlr, rfl⟩ := mMpe he
    obtain ⟨el, hel, hm⟩ := mFMe hlr; obtain ⟨er, her, rfl⟩ := mMpe hm; dsimp only [QueryTFNP.QueryDT.eval] at hk ⊢
    cases hzi : z i <;> simp only [hzi, Bool.false_eq_true, ↓reduceIte] at hk ⊢ <;>
      [exact ih false hk el hel; exact ih true hk er her]
private theorem rBindT_expect_eval {N : Nat} {α β : Type} (t : QueryDT N α) (k : α → RandDT N β)
    (z : Asg N) (obs : β → ℝ) :
    (rBT t k).expect (fun tr => obs (tr.eval z)) = (k (t.eval z)).expect (fun tr => obs (tr.eval z)) := by
  induction t with | leaf _ => rfl | branch i ch ih =>
    dsimp only [rBT]; rw [expect_map, expect_prod]; dsimp only [QueryTFNP.QueryDT.eval]
    cases hzi : z i <;> simp only [hzi, Bool.false_eq_true, ↓reduceIte] <;>
      [rw [← ih false]; rw [← ih true]] <;> [exact expect_congr _ fun _ _ => expect_const _ _; exact expect_const _ _]
private theorem rBTc {N : Nat} {α β : Type} (t : QueryDT N α) (k : α → RandDT N β) (z : Asg N) :
    (rBT t k).expect (fun tr => (dtCost tr z : ℝ)) =
    (dtCost t z : ℝ) + (k (t.eval z)).expect (fun tr => (dtCost tr z : ℝ)) := by
  induction t with | leaf a => simp [rBT, dtCost, QueryTFNP.QueryDT.eval] | branch i ch ih =>
    dsimp only [rBT]; rw [expect_map, expect_prod]; dsimp only [dtCost, QueryTFNP.QueryDT.eval]
    cases hzi : z i <;> simp only [hzi, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    · rw [expect_congr _ (g := fun el => 1 + (dtCost el z : ℝ)) (fun _ _ => expect_const _ _), expect_add,
        expect_const, ih false, add_assoc]
    · rw [expect_congr _ (g := fun _ => 1 + (rBT (ch true) k).expect fun er => (dtCost er z : ℝ)) (fun _ _ => by
        rw [expect_add, expect_const]), expect_const, ih true, add_assoc]
private def rB {N : Nat} {α β : Type} (T : RandDT N α) (k : α → RandDT N β) : RandDT N β :=
  FinDist.mix (T.entries.map fun e => (e.1, rBT e.2 k))
    (fun e he => by obtain ⟨e0, he0, rfl⟩ := mMpe he; exact T.nonneg e0 he0) (by rw [map_map]; exact T.sum_one)
private theorem rBm {N : Nat} {α β : Type} {z : Asg N} {P : α → β → Prop} (T : RandDT N α) (k : α → RandDT N β)
    (hk : ∀ t ∈ T.entries, ∀ e ∈ (k (t.2.eval z)).entries, P (t.2.eval z) (e.2.eval z)) :
    ∀ e ∈ (rB T k).entries, ∃ t ∈ T.entries, P (t.2.eval z) (e.2.eval z) := fun e he => by
  dsimp only [rB, FinDist.mix] at he; obtain ⟨w, hw, hm⟩ := mFMe he; obtain ⟨e', he', rfl⟩ := mMpe hm
  obtain ⟨t, ht, rfl⟩ := mMpe hw; exact ⟨t, ht, rBTm t.2 k (hk t ht) e' he'⟩
private theorem rBe {N : Nat} {α β : Type} (T : RandDT N α) (k : α → RandDT N β) (z : Asg N) (obs : β → ℝ) :
    (rB T k).expect (fun tr => obs (tr.eval z)) =
    T.expect (fun t => (k (t.eval z)).expect (fun tr => obs (tr.eval z))) := by
  dsimp only [rB]; rw [FinDist.expect_mix, map_map]
  change T.expect (fun t => (rBT t k).expect (fun tr => obs (tr.eval z))) = _
  exact expect_congr _ fun e _ => rBindT_expect_eval e.2 k z obs
private theorem rBc {N : Nat} {α β : Type} (T : RandDT N α) (k : α → RandDT N β) (z : Asg N) :
    (rB T k).expect (fun tr => (dtCost tr z : ℝ)) =
    T.expect (fun t => (dtCost t z : ℝ) + (k (t.eval z)).expect (fun tr => (dtCost tr z : ℝ))) := by
  dsimp only [rB]; rw [FinDist.expect_mix, map_map]
  change T.expect (fun t => (rBT t k).expect (fun tr => (dtCost tr z : ℝ))) = _
  exact expect_congr _ fun e _ => rBTc e.2 k z
private def rBitsDT {N : Nat} : List (Fin N) → QueryDT N (List Bool)
  | [] => .leaf [] | i :: is => .branch i fun b => dtBind (rBitsDT is) fun bs => .leaf (b :: bs)
private theorem readBitsDT_spec {N : Nat} (idxs : List (Fin N)) (z : Asg N) :
    (rBitsDT idxs).eval z = idxs.map z ∧ dtCost (rBitsDT idxs) z = idxs.length := by
  induction idxs with
  | nil => simp [rBitsDT, QueryTFNP.QueryDT.eval, dtCost]
  | cons i is ih =>
      simp only [rBitsDT, QueryTFNP.QueryDT.eval, dtCost, map_cons, length_cons]
      have h := dtBind_spec (rBitsDT is) (fun bs => .leaf (z i :: bs)) z; rw [h.1, h.2, ih.1, ih.2]
      exact ⟨rfl, by simp [dtCost]; omega⟩
private def lBB : (k : Nat) → List Bool → Nat
  | 0, _ | _ + 1, [] => 0
  | k + 1, b :: bs => (if b then 1 else 0) + 2 * lBB k bs
private theorem listBoolBits_map : ∀ (k : Nat) (f : Fin k → Bool), lBB k ((finRange k).map f) = bitsToNat k f
  | 0, _ => rfl
  | k + 1, f => by
      rw [finRange_succ, map_cons, map_map]; dsimp only [Function.comp_def, lBB, bitsToNat]
      rw [listBoolBits_map k fun i => f i.succ]
private def readFieldDT (p m : Nat) (r : Fin p) (j : Fin m) (off w : Nat) (hw : off + w ≤ abW p m) :
    QueryDT (ABB p m) Nat := dtBind (rBitsDT ((finRange w).map fun k =>
  abBit p m r j ⟨off + k.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt off) hw⟩)) fun bs => .leaf (lBB w bs)
private theorem readFieldDT_spec {p m : Nat} (r : Fin p) (j : Fin m) (off w : Nat) (hw : off + w ≤ abW p m)
    (z : AbBits p m) : (readFieldDT p m r j off w hw).eval z =
    (bitsToNat w fun k => z (abBit p m r j ⟨off + k.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt off) hw⟩)) ∧
    dtCost (readFieldDT p m r j off w hw) z = w := by
  dsimp only [readFieldDT]; let idxs :=
    (finRange w).map fun k => abBit p m r j ⟨off + k.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt off) hw⟩
  have hb := dtBind_spec (rBitsDT idxs) (fun bs => .leaf (lBB w bs)) z; have hr := readBitsDT_spec idxs z
  rw [hb.1, hb.2, hr.1, hr.2]; dsimp only [idxs]; rw [map_map]
  dsimp only [Function.comp_def, QueryTFNP.QueryDT.eval, dtCost]
  exact ⟨listBoolBits_map w _, by simp [length_map, length_finRange]⟩
private def rBkDT (p m : Nat) (r : Fin p) (j : Fin m) : QueryDT (ABB p m) Nat :=
  readFieldDT p m r j 1 (abLm m) (by dsimp only [abW, abblssCellW, abLm, abLp, abblssLm, abblssLp]; omega)
private theorem rBkSp {p m : Nat} (r : Fin p) (j : Fin m) (z : AbBits p m) :
    (rBkDT p m r j).eval z = abB z r j ∧ dtCost (rBkDT p m r j) z = abLm m :=
  readFieldDT_spec r j 1 (abLm m) (by dsimp only [abW, abblssCellW, abLm, abLp, abblssLm, abblssLp]; omega) z
private def rMkDT (p m : Nat) (r : Fin p) (j : Fin m) : QueryDT (ABB p m) Nat :=
  readFieldDT p m r j (1 + abLm m) (abLp p) (by dsimp only [abW, abblssCellW, abLm, abLp, abblssLm, abblssLp]; omega)
private theorem rMkSp {p m : Nat} (r : Fin p) (j : Fin m) (z : AbBits p m) :
    (rMkDT p m r j).eval z = abM z r j ∧ dtCost (rMkDT p m r j) z = abLp p :=
  readFieldDT_spec r j (1 + abLm m) (abLp p) (by dsimp only [abW, abblssCellW, abLm, abLp, abblssLm, abblssLp]; omega) z
private def scR (p m : Nat) (c : Fin m) : List (Fin p) → QueryDT (ABB p m) (Option (List (Fin m)))
  | [] => .leaf none
  | r :: rs => .branch (abBit p m r c ⟨0, cw0⟩) fun v => if v then scR p m c rs else dtBind (rBkDT p m r c) fun bk =>
      dtBind (scR p m c rs) fun opt => .leaf (some (if h : bk < m then ⟨bk, h⟩ :: opt.getD [] else opt.getD []))
private theorem srSpec (p m : Nat) (c : Fin m) (rs : List (Fin p)) (z : AbBits p m) :
    dtCost (scR p m c rs) z ≤ rs.length * (1 + abLm m) ∧ match (scR p m c rs).eval z with
    | none => ∀ r ∈ rs, abV z r c = true
    | some ts => (∃ r ∈ rs, abV z r c = false) ∧ ts.length ≤ (rs.filter fun r => !abV z r c).length ∧
        ∀ b : Fin m, (∃ r ∈ rs, abV z r c = false ∧ abB z r c = b.val) → b ∈ ts := by
  induction rs with
  | nil => simp [scR, QueryTFNP.QueryDT.eval, dtCost]
  | cons r rs ih =>
    dsimp only [scR, QueryTFNP.QueryDT.eval, dtCost]; have hvr : z (abBit p m r c ⟨0, cw0⟩) = abV z r c := rfl
    rcases ih with ⟨ihc, ihv⟩; cases hv : abV z r c
    · simp only [hvr, hv, Bool.false_eq_true, ↓reduceIte]
      let k2 : Option (List (Fin m)) → QueryDT (ABB p m) (Option (List (Fin m))) := fun opt =>
        .leaf (some (if h : abB z r c < m then ⟨abB z r c, h⟩ :: opt.getD [] else opt.getD []))
      have h1 := dtBind_spec (rBkDT p m r c) (fun bk => dtBind (scR p m c rs) fun opt =>
        .leaf (some (if h : bk < m then ⟨bk, h⟩ :: opt.getD [] else opt.getD []))) z; have hbk := rBkSp r c z
      have h2 := dtBind_spec (scR p m c rs) k2 z
      rw [h1.1, h1.2, hbk.1, hbk.2]; change _ ∧ _; rw [h2.1, h2.2]; dsimp only [k2, QueryTFNP.QueryDT.eval, dtCost]
      have hfilt : ((r :: rs).filter fun r' => !abV z r' c).length = (rs.filter fun r' => !abV z r' c).length + 1 :=
        by rw [filter_cons, hv]; simp [Nat.add_comm]
      cases hs : (scR p m c rs).eval z with
      | none =>
          rw [hs] at ihv; dsimp only [Option.getD]; refine ⟨by rw [length_cons, Nat.succ_mul]; omega,
            ⟨r, mCS, hv⟩, by rw [hfilt]; split_ifs <;> simp, fun b ⟨r', hr', hfv', hfb'⟩ => ?_⟩
          rcases mem_cons.mp hr' with hre | hrs
          · rw [hre] at hfb'; have hb : abB z r c < m := hfb' ▸ b.isLt
            simp only [hb, ↓reduceDIte, mem_singleton]; exact Fin.ext hfb'.symm
          · rw [ihv r' hrs] at hfv'; cases hfv'
      | some ts =>
          rw [hs] at ihv; dsimp only [Option.getD]; obtain ⟨_, hlen, hmem⟩ := ihv
          refine ⟨by rw [length_cons, Nat.succ_mul]; omega, ⟨r, mCS, hv⟩,
            by rw [hfilt]; split_ifs <;> (try simp only [length_cons]) <;> omega, fun b ⟨r', hr', hfv', hfb'⟩ => ?_⟩
          rcases mem_cons.mp hr' with hre | hrs
          · rw [hre] at hfb'; have hb : abB z r c < m := hfb' ▸ b.isLt
            simp only [hb, ↓reduceDIte, mem_cons]; exact Or.inl (Fin.ext hfb'.symm)
          · have hm := hmem b ⟨r', hrs, hfv', hfb'⟩; split_ifs <;> [exact mem_cons_of_mem _ hm; exact hm]
    · simp only [hvr, hv, ↓reduceIte]; refine ⟨by rw [length_cons, Nat.succ_mul]; omega, ?_⟩
      cases hs : (scR p m c rs).eval z with
      | none => rw [hs] at ihv; exact fun r' hr' => (mem_cons.mp hr').elim (fun e => e ▸ hv) (ihv r')
      | some ts =>
          rw [hs] at ihv; obtain ⟨⟨r0, hr0, hf0⟩, hlen, hmem⟩ := ihv
          have hfilt : ((r :: rs).filter fun r' => !abV z r' c).length = (rs.filter fun r' => !abV z r' c).length := by
            rw [filter_cons, hv]; simp
          exact ⟨⟨r0, mem_cons_of_mem _ hr0, hf0⟩, hfilt ▸ hlen, fun b ⟨r', hr', hfv', hfb'⟩ =>
            hmem b ⟨r', (mem_cons.mp hr').elim (fun e => by subst e; rw [hv] at hfv'; cases hfv') id, hfv', hfb'⟩⟩
private def rMks (p m : Nat) (b : Fin m) : List (Fin p) → QueryDT (ABB p m) (Option (Fin p → Nat))
  | [] => .leaf (some fun _ => 0)
  | r :: rs => .branch (abBit p m r b ⟨0, cw0⟩) fun v => if !v then .leaf none else dtBind (rMkDT p m r b) fun mk =>
      dtBind (rMks p m b rs) fun opt =>
        match opt with | none => .leaf none | some fn => .leaf (some fun r' => if r' = r then mk else fn r')
private theorem rcmSpec (p m : Nat) (b : Fin m) (rs : List (Fin p)) (hnd : rs.Nodup) (z : AbBits p m) :
    dtCost (rMks p m b rs) z ≤ rs.length * (1 + abLp p) ∧
    match (rMks p m b rs).eval z with
    | none => ∃ r ∈ rs, abV z r b = false | some fn => ∀ r ∈ rs, abV z r b = true ∧ fn r = abM z r b := by
  induction rs with
  | nil => simp [rMks, QueryTFNP.QueryDT.eval, dtCost]
  | cons r rs ih =>
    obtain ⟨hr_not, hrs_nd⟩ := List.nodup_cons.mp hnd; dsimp only [rMks, QueryTFNP.QueryDT.eval, dtCost]
    have hvr : z (abBit p m r b ⟨0, cw0⟩) = abV z r b := rfl; cases hv : abV z r b
    · simp only [hvr, hv, Bool.not_false, ↓reduceIte, QueryTFNP.QueryDT.eval, dtCost, length_cons]
      exact ⟨Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) (Nat.add_pos_left (by decide : 0 < 1) _)), ⟨r, mCS, hv⟩⟩
    · simp only [hvr, hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      let k2 : Option (Fin p → Nat) → QueryDT (ABB p m) (Option (Fin p → Nat)) := fun opt => match opt with
        | none => .leaf none | some fn => .leaf (some fun r' => if r' = r then abM z r b else fn r')
      have h1 := dtBind_spec (rMkDT p m r b) (fun mk => dtBind (rMks p m b rs) fun opt =>
        match opt with | none => .leaf none | some fn => .leaf (some fun r' => if r' = r then mk else fn r')) z
      have hmk := rMkSp r b z; have h2 := dtBind_spec (rMks p m b rs) k2 z
      obtain ⟨ihc, ihv⟩ := ih hrs_nd; rw [h1.1, h1.2, hmk.1, hmk.2]; change _ ∧ _; rw [h2.1, h2.2]
      cases ho : (rMks p m b rs).eval z with
      | none =>
          rw [ho] at ihv; dsimp only [k2, QueryTFNP.QueryDT.eval, dtCost]; obtain ⟨r0, hr0, hf0⟩ := ihv
          exact ⟨by rw [length_cons, Nat.succ_mul]; omega, ⟨r0, mem_cons_of_mem _ hr0, hf0⟩⟩
      | some fn =>
          rw [ho] at ihv; dsimp only [k2, QueryTFNP.QueryDT.eval, dtCost]
          refine ⟨by rw [length_cons, Nat.succ_mul]; omega, fun r' hr' => (mem_cons.mp hr').elim (fun h => by
            subst h; simp [hv]) fun hrs => by have hne : r' ≠ r := fun h => hr_not (h ▸ hrs); simp [hne, ihv r' hrs]⟩
private def chFwd (p m : Nat) [NeZero p] (b : Fin m) (masks : Fin p → Nat) : List (Fin m) → QueryDT (ABB p m) Bool
  | [] => .leaf true
  | j :: js => if j = b then chFwd p m b masks js else
      let rj : Fin p := ⟨(∑ r : Fin p, ((r.val : ZMod p) ^ j.val) * ((masks r : Nat) : ZMod p)).val, ZMod.val_lt _⟩
      .branch (abBit p m rj j ⟨0, cw0⟩) fun v => if v then .leaf false else dtBind (rBkDT p m rj j) fun bk =>
        if bk == b.val then chFwd p m b masks js else .leaf false
private theorem ccfSpec (p m : Nat) [NeZero p] (b : Fin m) (masks : Fin p → Nat) (js : List (Fin m)) (z : AbBits p m)
    (hm : ∀ r : Fin p, masks r = abM z r b) : dtCost (chFwd p m b masks js) z ≤ js.length * (1 + abLm m) ∧
    ((chFwd p m b masks js).eval z = true ↔ ∀ j ∈ js, j ≠ b →
    let rj := abF p m z j b; abV z rj j = false ∧ abB z rj j = b.val) := by
  induction js with | nil => simp [chFwd, QueryTFNP.QueryDT.eval, dtCost] | cons j js ih =>
    dsimp only [chFwd]; by_cases hjb : j = b
    · simp only [hjb, ↓reduceIte]; exact ⟨ih.1.trans (mlR _ (by simp)), ih.2.trans ⟨fun h j' hj' hne =>
        (mem_cons.mp hj').elim (fun e => absurd e hne) fun hj' => h j' hj' hne,
        fun h _ hj' => h _ (mem_cons_of_mem _ hj')⟩⟩
    · simp only [hjb, ↓reduceIte, QueryTFNP.QueryDT.eval, dtCost]
      have hrj : (⟨(∑ r : Fin p, ((r.val : ZMod p) ^ j.val) * ((masks r : Nat) : ZMod p)).val, ZMod.val_lt _⟩ : Fin p) =
          abF p m z j b := Fin.ext (by dsimp only [abF, abblssPtrFwd]; congr 2; funext r; rw [hm r])
      rw [hrj]; have hv_eq : z (abBit p m (abF p m z j b) j ⟨0, cw0⟩) = abV z (abF p m z j b) j := rfl
      cases hv : abV z (abF p m z j b) j
      · simp only [hv_eq, hv, Bool.false_eq_true, ↓reduceIte]
        have hb := dtBind_spec (rBkDT p m (abF p m z j b) j)
          (fun bk => if bk == b.val then chFwd p m b masks js else .leaf false) z
        have hbk := rBkSp (abF p m z j b) j z; rw [hb.1, hb.2, hbk.1, hbk.2]
        by_cases hbeq : abB z (abF p m z j b) j = b.val
        · simp only [beq_iff_eq.mpr hbeq, ↓reduceIte]; refine ⟨by rw [length_cons, Nat.succ_mul]; omega, ?_⟩; rw [ih.2]
          exact ⟨fun hr j' hj' hne => (mem_cons.mp hj').elim (fun e => e ▸ ⟨hv, hbeq⟩) (fun hj' => hr j' hj' hne),
            fun hall j' hj' hne => hall j' (mem_cons_of_mem _ hj') hne⟩
        · simp only [beq_false_of_ne hbeq, Bool.false_eq_true, ↓reduceIte, QueryTFNP.QueryDT.eval, dtCost]
          exact ⟨by rw [length_cons, Nat.succ_mul]; omega,
            Iff.intro (fun h => by cases h) (fun hall => absurd (hall j mCS hjb).2 hbeq)⟩
      · simp only [hv_eq, hv, ↓reduceIte, QueryTFNP.QueryDT.eval, dtCost]
        exact ⟨by rw [length_cons, Nat.succ_mul]; omega,
          Iff.intro (fun h => by cases h) (fun hall => by have := (hall j mCS hjb).1; rw [hv] at this; cases this)⟩
private def vCl (p m : Nat) [NeZero p] (b : Fin m) : QueryDT (ABB p m) Bool := dtBind (rMks p m b (finRange p))
  fun opt => match opt with | none => .leaf false | some masks => chFwd p m b masks (finRange m)
private theorem vcSpec (p m : Nat) [NeZero p] (b : Fin m) (z : AbBits p m) :
    dtCost (vCl p m b) z ≤ p * (1 + abLp p) + m * (1 + abLm m) ∧
    ((vCl p m b).eval z = true ↔ (∀ r : Fin p, abV z r b = true) ∧ (∀ j : Fin m, j ≠ b → let rj := abF p m z j b;
        abV z rj j = false ∧ abB z rj j = b.val)) := by
  dsimp only [vCl]; let k1 : Option (Fin p → Nat) → QueryDT (ABB p m) Bool := fun opt =>
    match opt with | none => .leaf false | some masks => chFwd p m b masks (finRange m)
  have hb := dtBind_spec (rMks p m b (finRange p)) k1 z; have hrc := rcmSpec p m b (finRange p) (nodup_finRange p) z
  rw [hb.1, hb.2]; cases ho : (rMks p m b (finRange p)).eval z with
  | none =>
      rw [ho] at hrc; obtain ⟨r, _, hr⟩ := hrc.2; dsimp only [k1, QueryTFNP.QueryDT.eval, dtCost]
      simp [length_finRange] at hrc
      exact ⟨by omega, Iff.intro (fun h => by cases h) (fun ⟨hall, _⟩ => by rw [hall r] at hr; cases hr)⟩
  | some masks =>
      rw [ho] at hrc; obtain ⟨hcost, hm⟩ := hrc; have hchk := ccfSpec p m b masks (finRange m) z fun r => (hm r mR).2
      simp only [length_finRange] at hcost hchk; dsimp only [k1]; exact ⟨by omega, hchk.2.trans ⟨fun h =>
        ⟨fun r => (hm r mR).1, fun j hj => h j mR hj⟩, fun ⟨_, h⟩ j _ hj => h j hj⟩⟩
private def cZ {p m : Nat} (z : AbBits p m) (c : Fin m) : Nat := ((finRange p).filter fun r => !abV z r c).length
private abbrev abP {p m : Nat} (z : AbBits p m) (c : Fin m) (q : Nat) : ℝ := (((p - cZ z c : Nat) : ℝ) / p) ^ q
private def pr1 (p m : Nat) (hp : 0 < p) (c : Fin m) : (q : Nat) → RandDT (ABB p m) Bool
  | 0 => FinDist.pure (.leaf true)
  | q + 1 => rB (FinDist.map (fun r : Fin p => PNP.QueryTFNP.QueryDT.branch (abBit p m r c ⟨0, cw0⟩) .leaf)
      (lU (finRange p) (by intro h; have := congrArg List.length h; simp at this; omega))) fun (v : Bool) =>
        if v then pr1 p m hp c q else FinDist.pure (.leaf false)
private theorem pr1Spec (p m : Nat) (hp : 0 < p) (c : Fin m) (q : Nat) (z : AbBits p m) :
    (∀ e ∈ (pr1 p m hp c q).entries, (∀ r : Fin p, abV z r c = true) → e.2.eval z = true) ∧
    (pr1 p m hp c q).expect (fun t => (dtCost t z : ℝ)) ≤ (q : ℝ) ∧
    (pr1 p m hp c q).expect (fun t => if t.eval z then (1 : ℝ) else 0) = abP z c q := by
  induction q with
  | zero => simp [pr1, abP, FinDist.pure, dtCost, QueryTFNP.QueryDT.eval, FinDist.expect]
  | succ q ih =>
    dsimp only [pr1]; have hL : finRange p ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
    let f0 : Fin p → QueryDT (ABB p m) Bool := fun r => PNP.QueryTFNP.QueryDT.branch (abBit p m r c ⟨0, cw0⟩) .leaf
    let T0 := FinDist.map f0 (lU (finRange p) hL)
    let k0 : Bool → RandDT (ABB p m) Bool := fun v => if v then pr1 p m hp c q else FinDist.pure (.leaf false)
    refine ⟨fun e he hall => by
        obtain ⟨_, _, hp'⟩ := rBm (z := z) (P := fun _ b => b = true) T0 k0 (fun t ht e' he' => by
          obtain ⟨r, _, rfl⟩ := mMpe ht; have hfe : (f0 r.2).eval z = true := hall r.2
          have hk0 : k0 ((f0 r.2).eval z) = pr1 p m hp c q := by simp [k0, hfe]
          rw [hk0] at he'; exact ih.1 e' he' hall) e he
        exact hp', ?_, ?_⟩
    · rw [rBc T0 k0 z, expect_map]; refine (by
        rw [← (lU (finRange p) hL).expect_const (q + 1 : ℝ)]; refine expect_le_expect _ fun e _ => ?_
        have hc1 : (k0 ((f0 e.2).eval z)).expect (fun tr => (dtCost tr z : ℝ)) ≤ q := by
          cases (f0 e.2).eval z <;> [simp [k0, dtCost]; exact ih.2.1]
        rw [show dtCost (f0 e.2) z = 1 by simp [f0, dtCost], Nat.cast_one]
        exact (add_le_add_right hc1 1).trans_eq (add_comm (1 : ℝ) q) :
          (lU (finRange p) hL).expect (fun r => (dtCost (f0 r) z : ℝ) +
            (k0 ((f0 r).eval z)).expect fun tr => (dtCost tr z : ℝ)) ≤ (q + 1 : ℝ)).trans_eq (Nat.cast_succ q).symm
    · rw [rBe T0 k0 z (fun b => if b then 1 else 0), expect_map, luExp]
      have hterm : ∀ r : Fin p, (k0 ((f0 r).eval z)).expect (fun tr => if tr.eval z then (1 : ℝ) else 0) =
          if abV z r c then abP z c q else 0 := fun r => by
        change (k0 (abV z r c)).expect _ = _; cases abV z r c <;> [simp [k0, QueryTFNP.QueryDT.eval]; exact ih.2.2]
      have hpart : ((finRange p).filter fun r => abV z r c).length + cZ z c = p := by
        dsimp only [cZ]; rw [bSpl, length_finRange]
      rw [map_congr_left (l := finRange p) fun r _ => hterm r, iSum, mul_zero, add_zero,
        show ((finRange p).filter fun r => abV z r c).length = p - cZ z c by omega, length_finRange]
      dsimp only [abP]; rw [pow_succ', ← div_mul_eq_mul_div]
private def prCs (p m : Nat) (hp : 0 < p) (q : Nat) : List (Fin m) → RandDT (ABB p m) (List (Fin m))
  | [] => FinDist.pure (.leaf [])
  | c :: cs => rB (pr1 p m hp c q) fun ok =>
      rB (prCs p m hp q cs) fun keep => FinDist.pure (.leaf (if ok then c :: keep else keep))
private theorem prCsSpec (p m : Nat) (hp : 0 < p) (q : Nat) (cols : List (Fin m)) (z : AbBits p m) :
    (∀ e ∈ (prCs p m hp q cols).entries, (∀ b ∈ e.2.eval z, b ∈ cols) ∧
    ∀ b ∈ cols, (∀ r : Fin p, abV z r b = true) → b ∈ e.2.eval z) ∧
    (prCs p m hp q cols).expect (fun t => (dtCost t z : ℝ)) ≤ (cols.length : ℝ) * q ∧
    (prCs p m hp q cols).expect (fun t => ((t.eval z).length : ℝ)) = (cols.map fun c => abP z c q).sum := by
  induction cols with
  | nil => simp [prCs, FinDist.pure, FinDist.expect, dtCost, QueryTFNP.QueryDT.eval]
  | cons c cs ih =>
    dsimp only [prCs]
    let k2 (ok : Bool) : List (Fin m) → RandDT (ABB p m) (List (Fin m)) :=
      fun keep => FinDist.pure (.leaf (if ok then c :: keep else keep))
    let k1 : Bool → RandDT (ABB p m) (List (Fin m)) := fun ok => rB (prCs p m hp q cs) (k2 ok)
    have hOne := pr1Spec p m hp c q z; refine ⟨?_, ?_, ?_⟩
    · intro e he; obtain ⟨t1, ht1, ⟨t2, ht2, hm2⟩⟩ :=
        rBm (P := fun ok res => ∃ t2 ∈ (prCs p m hp q cs).entries, res = if ok then c :: t2.2.eval z else t2.2.eval z)
          (pr1 p m hp c q) k1 (fun t1 _ e' he' => rBm (P := fun keep res =>
              res = if t1.2.eval z then c :: keep else keep) (prCs p m hp q cs) (k2 (t1.2.eval z))
            (fun t2 _ e'' he'' => by simp only [k2, FinDist.pure, mem_singleton] at he''; subst he''; rfl) e' he') e he
      rw [hm2]; refine ⟨fun b hb => ?_, fun b hb hall => ?_⟩
      · cases ok : t1.2.eval z <;> simp only [ok, Bool.false_eq_true, ↓reduceIte, mem_cons] at hb <;>
          [exact mem_cons_of_mem _ ((ih.1 t2 ht2).1 b hb);
           exact hb.elim (fun h => h ▸ mCS) fun h => mem_cons_of_mem _ ((ih.1 t2 ht2).1 b h)]
      · rcases mem_cons.mp hb with rfl | hrest; · rw [hOne.1 t1 ht1 hall]; simp
        · cases t1.2.eval z <;>
            [exact (ih.1 t2 ht2).2 b hrest hall; exact mem_cons_of_mem _ ((ih.1 t2 ht2).2 b hrest hall)]
    · rw [rBc (pr1 p m hp c q) k1 z]
      have hk1_cost : ∀ ok : Bool, (k1 ok).expect (fun tr => (dtCost tr z : ℝ)) ≤ (cs.length : ℝ) * q := fun ok => by
        dsimp only [k1]; rw [rBc (prCs p m hp q cs) (k2 ok) z,
          expect_congr _ (g := fun t => (dtCost t z : ℝ)) fun e _ => by dsimp only [k2]; simp [dtCost]]; exact ih.2.1
      have hle : (pr1 p m hp c q).expect (fun t => (dtCost t z : ℝ) +
            (k1 (t.eval z)).expect fun tr => (dtCost tr z : ℝ)) ≤
          (pr1 p m hp c q).expect (fun t => (dtCost t z : ℝ) + (cs.length : ℝ) * q) :=
        expect_le_expect _ fun e _ => add_le_add_right (hk1_cost (e.2.eval z)) _
      rw [expect_add, expect_add, expect_const] at hle; rw [expect_add]
      exact (hle.trans (add_le_add_left hOne.2.1 _)).trans_eq
        (by rw [length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm])
    · rw [rBe (pr1 p m hp c q) k1 z (fun l => (l.length : ℝ))]
      have hk1_len : ∀ ok : Bool, (k1 ok).expect (fun tr => ((tr.eval z).length : ℝ)) =
          (if ok then (1 : ℝ) else 0) + (cs.map fun c' => abP z c' q).sum := fun ok => by
        dsimp only [k1]; rw [rBe (prCs p m hp q cs) (k2 ok) z (fun l => (l.length : ℝ)),
          expect_congr _ (g := fun t => (if ok then (1 : ℝ) else 0) + ((t.eval z).length : ℝ)) fun e _ => by
            simp only [k2, expect_pure, QueryTFNP.QueryDT.eval]; cases ok <;> simp [length_cons, add_comm],
          expect_add, expect_const, ih.2.2]
      rw [expect_congr _ (g := fun t => (if t.eval z then (1 : ℝ) else 0) + (cs.map fun c' => abP z c' q).sum)
        fun e _ => hk1_len (e.2.eval z), expect_add, expect_const, hOne.2.2]; simp [map_cons, sum_cons]
private theorem bernLe (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : ∀ q : Nat, (1 - x) ^ q * (1 + (q : ℝ) * x) ≤ 1
  | 0 => by simp
  | q + 1 => by
      have ih := bernLe x hx0 hx1 q; have hpow := pow_nonneg (sub_nonneg.mpr hx1) q
      have hquad : (1 - x) * (1 + ((q + 1 : Nat) : ℝ) * x) ≤ 1 + (q : ℝ) * x := by
        have hid : (1 - x) * (1 + ((q + 1 : Nat) : ℝ) * x) = 1 + (q : ℝ) * x - ((q : ℝ) + 1) * (x * x) := by
          rw [Nat.cast_add, Nat.cast_one, sub_mul, one_mul, mul_add, mul_one,
            ← mul_assoc x ((q : ℝ) + 1) x, mul_comm x ((q : ℝ) + 1), mul_assoc ((q : ℝ) + 1) x x,
            add_mul (q : ℝ) 1 x, one_mul x, ← add_assoc 1 ((q : ℝ) * x) x, ← sub_sub, add_sub_cancel_right]
        exact hid ▸ sub_le_self _ (mul_nonneg (add_nonneg (rNatNN q) zero_le_one) (mul_self_nonneg x))
      exact ((pow_succ (1 - x) q ▸ mul_assoc ((1 - x) ^ q) (1 - x) _).symm ▸ mlNnL hquad hpow).trans ih
private def bLeaf (p m : Nat) : ℝ := (p * (1 + abLp p) + m * (1 + abLm m) : Nat)
private def bStep (p m : Nat) : ℝ := (p * (1 + abLm m) + (2 * p + m) : Nat)
private def cUnit (p m : Nat) : ℝ := bLeaf p m + bStep p m
private def abPt (n : Nat) : ℝ := if n ≤ 1 then 0 else 1 + Real.log (n : ℝ)
private theorem fdPot {α : Type} (D : FinDist α) (f : α → Nat) (s : Nat) (hs : 2 ≤ s)
    (havg : D.expect (fun a => (f a : ℝ)) ≤ (3 / 4 : ℝ) * s) : D.expect (fun a => abPt (f a)) ≤ abPt s - 1 / 4 := by
  have h34p : (0 : ℝ) < 3 / 4 := div_pos rP3 rP4; let y : ℝ := (3 / 4 : ℝ) * s
  have hy_pos : 0 < y := mul_pos h34p (rNatPos (by omega)); have hs_pos : (0 : ℝ) < s := rNatPos (by omega)
  have h13 : (1 / 3 : ℝ) + 2 / 3 = 1 := by
    rw [← add_div, show (1 : ℝ) + 2 = 3 by exact_mod_cast (rfl : 1 + 2 = 3), div_self rP3.ne']
  have h34 : (3 / 4 : ℝ) + 1 / 4 = 1 := by
    rw [← add_div, show (3 : ℝ) + 1 = 4 by exact_mod_cast (rfl : 3 + 1 = 4), div_self rP4.ne']
  have hlog23 : (1 / 3 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (div_pos rP2 rP3); rw [← inv_div (2 : ℝ) 3, Real.log_inv]
    exact (eq_sub_of_add_eq h13).trans_le (le_neg_of_le_neg (h.trans_eq (neg_sub 1 (2 / 3)).symm))
  have hlog34 : Real.log (3 / 4 : ℝ) ≤ -1 / 4 := (Real.log_le_sub_one_of_pos h34p).trans_eq
    (by (conv_lhs => rw [← h34]); rw [sub_add_eq_sub_sub, sub_self, zero_sub, neg_div])
  have hlog_s : (1 / 3 : ℝ) ≤ Real.log s := hlog23.trans (Real.log_le_log (div_pos rP3 rP2)
    ((by rw [div_le_iff₀ rP2]; exact_mod_cast (by decide : 3 ≤ 2 * 2) : (3 / 2 : ℝ) ≤ 2).trans (by exact_mod_cast hs)))
  have h54m1 : (5 / 4 : ℝ) - 1 = 1 / 4 := by
    (conv_lhs => rw [← div_self rP4.ne']); rw [← sub_div]; congr 1
    exact (eq_sub_of_add_eq (by exact_mod_cast (rfl : 1 + 4 = 5) : (1 : ℝ) + 4 = 5)).symm
  have hpt : ∀ a : α, abPt (f a) ≤ (abPt s - 5 / 4) + (1 / y) * (f a : ℝ) := fun a => by
    have hs1 : ¬ s ≤ 1 := by omega
    have h54 : (5 / 4 : ℝ) = 1 + 1 / 4 := add_comm (1 / 4 : ℝ) 1 ▸ eq_add_of_sub_eq h54m1; by_cases hfx : f a ≤ 1
    · simp only [abPt, hfx, ↓reduceIte, hs1]
      have h0 : 0 ≤ 1 + Real.log (s : ℝ) - 5 / 4 := by
        rw [h54, ← sub_sub, add_sub_cancel_left]
        exact sub_nonneg.mpr ((one_div_le_one_div_of_le rP3 (by exact_mod_cast (by decide : 3 ≤ 4))).trans hlog_s)
      exact h0.trans (le_add_of_nonneg_right (mul_nonneg (one_div_nonneg.mpr hy_pos.le) (rNatNN (f a))))
    · simp only [abPt, hfx, ↓reduceIte, hs1]; have hfxp : (0 : ℝ) < f a := rNatPos (by omega)
      have hdp := div_pos hfxp hy_pos; have hdiv := Real.log_le_sub_one_of_pos hdp
      have hleq : Real.log (f a : ℝ) = Real.log ((f a : ℝ) / y) + Real.log (3 / 4 : ℝ) + Real.log s := by
        (conv_lhs => rw [← div_mul_cancel₀ (f a : ℝ) hy_pos.ne'])
        rw [Real.log_mul hdp.ne' hy_pos.ne', Real.log_mul h34p.ne' hs_pos.ne', add_assoc]
      have h1 := add_le_add_left (add_le_add_right (add_le_add hdiv hlog34) 1) (Real.log s)
      rw [hleq, ← add_assoc 1, one_div_mul_eq_div]; refine h1.trans_eq ?_; rw [h54, neg_div]
      simp only [sub_eq_add_neg, neg_add, add_assoc]; congr 1
      rw [add_left_comm ((f a : ℝ) / y) (-1), add_left_comm ((f a : ℝ) / y) (-(1 / 4)),
        add_comm ((f a : ℝ) / y) (Real.log (s : ℝ)), ← add_left_comm (Real.log (s : ℝ)) (-(1 / 4)),
        ← add_left_comm (Real.log (s : ℝ)) (-1)]
  exact ((D.expect_le_expect (g := fun a => (abPt s - 5 / 4) + (1 / y) * (f a : ℝ)) fun e _ => hpt e.2).trans_eq
    (by rw [expect_add, D.expect_const, expect_const_mul])).trans ((add_le_add_right (mlNnL havg
      (one_div_nonneg.mpr hy_pos.le)) (abPt s - 5 / 4)).trans_eq (by rw [rInvMulSelf hy_pos.ne', sub_add, h54m1]))
private def lvStep (p m : Nat) (hp : 0 < p) [NeZero p] (q : Nat) (S : List (Fin m))
    (next : List (Fin m) → RandDT (ABB p m) Bool) (c : Fin m) : RandDT (ABB p m) Bool :=
  rBT (scR p m c (finRange p)) fun opt => match opt with
    | none => FinDist.pure (vCl p m c)
    | some targets => let S_A := (S.erase c).filter (· ∈ targets)
        rB (prCs p m hp q S_A) fun S_B => next (S_A.filter (· ∈ S_B))
private def bLV (p m : Nat) (hp : 0 < p) [NeZero p] : Nat → List (Fin m) → RandDT (ABB p m) Bool
  | 0, _ | _ + 1, [] => FinDist.pure (.leaf false)
  | _ + 1, [c] => FinDist.pure (vCl p m c)
  | fuel + 1, c1 :: c2 :: cs => let S := c1 :: c2 :: cs; let q := (p + S.length / 2) / (S.length / 2 + 1)
      FinDist.mix (S.map fun c => (1 / (S.length : ℝ), lvStep p m hp q S (bLV p m hp fuel) c))
        (fun _ he => by obtain ⟨_, _, rfl⟩ := mMpe he; exact rOneDivNN S.length)
        (by rw [map_map]; exact rSum S (by simp [S]))
private def AbWit (p m : Nat) [NeZero p] (z : AbBits p m) (b : Fin m) : Prop :=
  (∀ r : Fin p, abV z r b = true) ∧
  ∀ j : Fin m, j ≠ b → let rj := abF p m z j b; abV z rj j = false ∧ abB z rj j = b.val
private theorem abTiff (p m : Nat) [NeZero p] (z : AbBits p m) :
    abblssPtrFn p m z = true ↔ ∃ b : Fin m, AbWit p m z b := by simp [abblssPtrFn, AbWit, decide_eq_true_eq]
private theorem ndEF {α : Type} [DecidableEq α] (L : List α) (hL : L.Nodup) (x : α) (P : α → Bool) :
    ((L.erase x).filter P).Nodup := (hL.erase x).filter P
private theorem efLt {α : Type} [DecidableEq α] (L : List α) (x : α) (hx : x ∈ L) (P : α → Bool) :
    ((L.erase x).filter P).length < L.length := by
  have h1 := length_filter_le P (L.erase x); have h2 := length_erase_of_mem hx
  have hpos : 0 < L.length := length_pos_iff_ne_nil.mpr fun h0 => by subst h0; cases hx
  omega
private theorem lvNil {p m : Nat} [NeZero p] (z : AbBits p m) (S : List (Fin m)) (hS : S = [])
    (hinv : ∀ b, AbWit p m z b → b ∈ S) : ∀ e ∈ (FinDist.pure (.leaf false) : RandDT (ABB p m) Bool).entries,
    e.2.eval z = abblssPtrFn p m z := fun _ he => by
  subst hS; simp only [FinDist.pure, mem_singleton] at he; subst he; dsimp only [QueryTFNP.QueryDT.eval]
  exact (Bool.eq_false_iff.mpr fun ht => let ⟨b, hb⟩ := (abTiff p m z).mp ht; absurd (hinv b hb) (by simp)).symm
private theorem bLV_ok (p m : Nat) (hp : 0 < p) [NeZero p] : ∀ (fuel : Nat) (S : List (Fin m)),
    S.Nodup → S.length ≤ fuel → ∀ z : AbBits p m, (∀ b : Fin m, AbWit p m z b → b ∈ S) →
    ∀ e ∈ (bLV p m hp fuel S).entries, e.2.eval z = abblssPtrFn p m z := by
  intro fuel; induction fuel with
  | zero => intro S _ hlen z hinv; exact lvNil z S (eq_nil_of_length_eq_zero (by omega)) hinv
  | succ fuel ih =>
      intro S hnd hlen z hinv e he
      cases S with
      | nil => exact lvNil z [] rfl hinv e he
      | cons c1 S1 =>
        cases S1 with
        | nil =>
            simp only [bLV, FinDist.pure, mem_singleton] at he; subst he; apply Bool.eq_iff_iff.mpr
            rw [(vcSpec p m c1 z).2, abTiff]; exact ⟨fun h => ⟨c1, h⟩, fun ⟨b, hb⟩ =>
              by have hmem := hinv b hb; simp only [mem_singleton] at hmem; exact hmem ▸ hb⟩
        | cons c2 cs =>
            dsimp only [bLV, FinDist.mix] at he; obtain ⟨w, hw, hmap⟩ := mFMe he
            obtain ⟨c, hc, rfl⟩ := mMpe hw; obtain ⟨e', he', rfl⟩ := mMpe hmap; dsimp only [lvStep] at he'
            let S := c1 :: c2 :: cs; let q := (p + S.length / 2) / (S.length / 2 + 1); let br := scR p m c (finRange p)
            have hsc := (srSpec p m c (finRange p) z).2
            refine rBTm (P := fun _ res => res = abblssPtrFn p m z) br _ (fun tr htr => ?_) e' he'
            cases ho : br.eval z with
            | none =>
                rw [ho] at hsc; dsimp only [br] at ho; rw [ho] at htr; simp only [FinDist.pure, mem_singleton] at htr
                subst htr; apply Bool.eq_iff_iff.mpr
                rw [(vcSpec p m c z).2, abTiff]; exact ⟨fun h => ⟨c, h⟩, fun ⟨b, hb⟩ => by
                  by_cases hbc : b = c; · exact hbc ▸ hb
                  · exfalso; have hval := (hb.2 c (Ne.symm hbc)).1; rw [hsc (abF p m z c b) mR] at hval; cases hval⟩
            | some targets =>
                let S_A := (S.erase c).filter (· ∈ targets); have hSA_nd : S_A.Nodup := ndEF S hnd c _
                dsimp only [br] at ho; rw [ho] at htr hsc; obtain ⟨hex_false, _, hmem_t⟩ := hsc
                obtain ⟨_, _, hfinal⟩ := rBm (P := fun _ res => res = abblssPtrFn p m z) (prCs p m hp q S_A)
                  (fun S_B => bLV p m hp fuel (S_A.filter (· ∈ S_B))) (fun t2 ht2 e'' he'' => by
                    let nextS := S_A.filter (· ∈ t2.2.eval z); have hSA_lt : S_A.length < S.length := efLt S c hc _
                    refine ih nextS (hSA_nd.filter _) (Nat.le_of_lt_succ ((length_filter_le _ S_A).trans_lt
                      (hSA_lt.trans_le hlen))) z (fun b hb => ?_) e'' he''
                    have hbc : b ≠ c := fun ebc => by
                      subst ebc; obtain ⟨r0, _, hf0⟩ := hex_false; rw [hb.1 r0] at hf0; cases hf0
                    have hbSA : b ∈ S_A := mFli ⟨(List.mem_erase_of_ne hbc).mpr (hinv b hb),
                      by simp [hmem_t b ⟨abF p m z c b, mR, hb.2 c (Ne.symm hbc)⟩]⟩
                    exact mFli ⟨hbSA, by simp [((prCsSpec p m hp q S_A z).1 t2 ht2).2 b hbSA hb.1]⟩) tr htr
                exact hfinal
private theorem sSumLe {α : Type} {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) : ∀ {xs ys : List α}, xs.Sublist ys → (xs.map f).sum ≤ (ys.map f).sum
  | _, _, .slnil => le_rfl | _, _ :: _, .cons _ h => (sSumLe hf h).trans (le_add_of_nonneg_left (hf _))
  | _, _ :: _, .cons_cons _ h => add_le_add_right (sSumLe hf h) _
private theorem ndSLen {α : Type} [DecidableEq α] (xs ys : List α) (hnd : xs.Nodup)
    (hsub : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ ys.length := by
  rw [← toFinset_card_of_nodup hnd]
  exact (card_le_card fun a ha => mem_toFinset.mpr (hsub a (mem_toFinset.mp ha))).trans (toFinset_card_le ys)
private def lvN (p m : Nat) (hp : 0 < p) [NeZero p] (q : Nat) (S : List (Fin m)) (z : AbBits p m) (c : Fin m) :
    FinDist Nat := match (scR p m c (finRange p)).eval z with
  | none => FinDist.pure 0
  | some targets => FinDist.map (fun t => (((S.erase c).filter (· ∈ targets)).filter (· ∈ t.eval z)).length)
      (prCs p m hp q ((S.erase c).filter (· ∈ targets)))
private def lvA (p m : Nat) (hp : 0 < p) [NeZero p] (q : Nat) (S : List (Fin m)) (hS : S ≠ []) (z : AbBits p m) :
    FinDist Nat := FinDist.mix (S.map fun c => (1 / (S.length : ℝ), lvN p m hp q S z c))
  (fun _ he => by obtain ⟨_, _, rfl⟩ := mMpe he; exact rOneDivNN S.length) (by rw [map_map]; exact rSum S hS)
private theorem bLV_br (p m : Nat) (hp : 0 < p) [NeZero p] (fuel : Nat) (S : List (Fin m)) (hnd : S.Nodup)
    (hlen : S.length ≤ fuel + 1) (z : AbBits p m) (ih : ∀ S' : List (Fin m), S'.Nodup → S'.length ≤ fuel →
    (bLV p m hp fuel S').expect (fun t => (dtCost t z : ℝ)) ≤ bLeaf p m + 4 * cUnit p m * abPt S'.length)
    (c : Fin m) (hc : c ∈ S) : let q := (p + S.length / 2) / (S.length / 2 + 1)
    (lvStep p m hp q S (bLV p m hp fuel) c).expect (fun t => (dtCost t z : ℝ)) ≤
      cUnit p m + bLeaf p m + 4 * cUnit p m * (lvN p m hp q S z c).expect (fun n => abPt n) := by
  intro q; set br := scR p m c (finRange p); dsimp only [lvStep]; rw [rBTc br _ z]; dsimp only [lvN]
  have hscan : (dtCost br z : ℝ) ≤ p * (1 + abLm m) := by
    have := (srSpec p m c (finRange p) z).1; simp only [length_finRange] at this; exact_mod_cast this
  cases ho : br.eval z with
  | none =>
      simp only [expect_pure, List.length_nil, abPt, Nat.zero_le, ↓reduceIte, mul_zero, add_zero]
      have hv : (dtCost (vCl p m c) z : ℝ) ≤ bLeaf p m := by dsimp only [bLeaf]; exact_mod_cast (vcSpec p m c z).1
      have hstep0 : (p : ℝ) * (1 + abLm m) ≤ bStep p m := by
        dsimp only [bStep, abLm]; exact_mod_cast Nat.le_add_right _ _
      exact add_le_add (hscan.trans (hstep0.trans (le_add_of_nonneg_left (by dsimp only [bLeaf]; exact rNatNN _)))) hv
  | some targets =>
      let S_A := (S.erase c).filter (· ∈ targets); rw [rBc (prCs p m hp q S_A) _ z, expect_map]
      have hprobe_cost : (prCs p m hp q S_A).expect (fun t => (dtCost t z : ℝ)) ≤ 2 * p + m := by
        have hqm : (S.length / 2 + 1) * q ≤ p + S.length / 2 := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
        have hm_le : S.length ≤ m := by
          rw [← toFinset_card_of_nodup hnd]; exact (card_le_univ _).trans_eq (Fintype.card_fin m)
        have hSA_le : S_A.length ≤ 2 * (S.length / 2 + 1) := by
          have hfl : S_A.length ≤ (S.erase c).length := length_filter_le _ _; have hec := length_erase_of_mem hc
          have hpos : 0 < S.length := length_pos_iff_ne_nil.mpr fun h0 => by subst h0; cases hc
          omega
        exact (prCsSpec p m hp q S_A z).2.1.trans (by
          exact_mod_cast (mlR q hSA_le).trans ((Nat.mul_assoc 2 _ q ▸ mlL 2 hqm).trans
            (by rw [Nat.mul_add 2 p (S.length / 2)]; omega)))
      have htot : (prCs p m hp q S_A).expect (fun t => (dtCost t z : ℝ) + (bLV p m hp fuel
          (S_A.filter (· ∈ t.eval z))).expect fun tr => (dtCost tr z : ℝ)) ≤ (prCs p m hp q S_A).expect fun t =>
          (dtCost t z : ℝ) + (bLeaf p m + 4 * cUnit p m * abPt (S_A.filter (· ∈ t.eval z)).length) :=
        expect_le_expect _ fun e _ => add_le_add_right (ih (S_A.filter (· ∈ e.2.eval z)) ((ndEF S hnd c _).filter _)
          (Nat.le_of_lt_succ ((length_filter_le _ S_A).trans_lt ((efLt S c hc _).trans_le hlen)))) _
      rw [expect_add, expect_add, expect_add, expect_const, expect_const_mul] at htot; rw [expect_add]
      have hstep_le : (p : ℝ) * (1 + abLm m) + (2 * p + m) ≤ bStep p m := by
        dsimp only [bStep, abLm]; exact_mod_cast le_rfl
      have hbr_le := add_le_add hscan (htot.trans (add_le_add_left hprobe_cost _))
      rw [← add_assoc ((p : ℝ) * (1 + abLm m)), ← add_assoc ((p : ℝ) * (1 + abLm m) + (2 * p + m))] at hbr_le
      refine (hbr_le.trans (add_le_add_left (add_le_add_left hstep_le _) _)).trans ?_; dsimp only [cUnit]
      rw [add_comm (bStep p m) (bLeaf p m)]
      exact add_le_add_left (le_add_of_nonneg_right (by dsimp only [bLeaf]; exact rNatNN _)) _
private theorem bLV_sl {p m : Nat} (z : AbBits p m) (S : List (Fin m)) (a b : ℝ) : let half := S.length / 2
    let L_small := S.filter fun c => cZ z c ≤ half; let L_large := S.filter fun c => half < cZ z c
    L_small.length + L_large.length = S.length ∧
    (S.map fun c => if cZ z c ≤ half then a else b).sum = (L_small.length : ℝ) * a + (L_large.length : ℝ) * b := by
  intro half L_small L_large
  have hnd : (fun x : Fin m => !decide (cZ z x ≤ half)) = (fun x => decide (half < cZ z x)) :=
    funext fun x => by cases h : decide (cZ z x ≤ half) <;> simp_all [not_le]
  have h0 := bSpl S fun c => decide (cZ z c ≤ half); rw [hnd] at h0
  have h1 := iSum S (fun c => decide (cZ z c ≤ half)) a b; rw [hnd] at h1
  exact ⟨h0, by simpa only [L_small, L_large, decide_eq_true_eq] using h1⟩
private theorem bLV_avg {p m : Nat} (hp : 0 < p) [NeZero p] (q : Nat) (S : List (Fin m)) (hS : S ≠ [])
    (z : AbBits p m) (g : Fin m → ℝ) (hpt : ∀ c ∈ S, ((lvN p m hp q S z c).expect fun n => (n : ℝ)) ≤ g c)
    (hsum : (S.map g).sum ≤ (3 / 4 : ℝ) * (S.length * S.length)) :
    (S.map fun c => (1 / (S.length : ℝ)) * (lvN p m hp q S z c).expect fun n => (n : ℝ)).sum ≤
    (3 / 4 : ℝ) * S.length := by
  have hs_pos : (0 : ℝ) < S.length := rNatPos (length_pos_iff_ne_nil.mpr hS)
  have h1 := (lmSumLe S fun c hc => mlNnL (hpt c hc) (rOneDivNN S.length)).trans_eq (lmCSum S (1 / (S.length : ℝ)) g)
  exact (h1.trans (mlNnL hsum (rOneDivNN S.length))).trans_eq
    (by rw [mul_left_comm (1 / (S.length : ℝ)), ← mul_assoc (1 / (S.length : ℝ)), rInvMulSelf hs_pos.ne', one_mul])
private theorem bLV_c1 (p m : Nat) (hp : 0 < p) [NeZero p] (q : Nat) (S : List (Fin m)) (hnd : S.Nodup)
    (hS : S ≠ []) (z : AbBits p m) (hc1 : S.length ≤ 2 * (S.filter fun c => cZ z c ≤ S.length / 2).length) :
    (S.map fun c => (1 / (S.length : ℝ)) * (lvN p m hp q S z c).expect fun n => (n : ℝ)).sum ≤
      (3 / 4 : ℝ) * S.length := by
  let half := S.length / 2; let Ls := S.filter fun c => cZ z c ≤ half; let Ll := S.filter fun c => half < cZ z c
  obtain ⟨hsplit, hcnt⟩ := bLV_sl z S (half : ℝ) S.length
  refine bLV_avg hp q S hS z (fun c => if cZ z c ≤ half then (half : ℝ) else S.length) (fun c _ => ?_) ?_
  · dsimp only [lvN]; cases ho : (scR p m c (finRange p)).eval z with
    | none => simp only [expect_pure, Nat.cast_zero]; split_ifs <;> exact rNatNN _
    | some targets =>
        rw [expect_map]; let S_A := (S.erase c).filter (· ∈ targets)
        rw [← (prCs p m hp q S_A).expect_const (if cZ z c ≤ half then (half : ℝ) else S.length)]
        refine (prCs p m hp q S_A).expect_le_expect fun e _ => ?_; by_cases hsm : cZ z c ≤ half
        · simp only [hsm, ↓reduceIte]; have h1 := length_filter_le (fun x => decide (x ∈ e.2.eval z)) S_A
          have h2 := ndSLen S_A targets (ndEF S hnd c _) fun a ha => by simpa using (mFle ha).2
          have h3 := (srSpec p m c (finRange p) z).2; rw [ho] at h3
          exact_mod_cast h1.trans (h2.trans ((by simpa [cZ] using h3.2.1 : targets.length ≤ cZ z c).trans hsm))
        · simp only [hsm, ↓reduceIte]
          exact_mod_cast (length_filter_le _ S_A).trans ((length_filter_le _ _).trans length_erase_le)
  · have h4 : 4 * (Ls.length * half + Ll.length * S.length) ≤ 3 * (S.length * S.length) := by
      change S.length ≤ 2 * Ls.length at hc1; have hsp : Ls.length + Ll.length = S.length := hsplit
      have h1 : 4 * (Ls.length * half) ≤ (2 * Ls.length) * S.length := (by rw [show (4 : Nat) = 2 * 2 by rfl,
        Nat.mul_assoc 2 2, Nat.mul_left_comm 2 Ls.length, ← Nat.mul_assoc 2 Ls.length] :
          4 * (Ls.length * half) = (2 * Ls.length) * (2 * half)) ▸ mlL (2 * Ls.length) (by omega)
      exact ((Nat.mul_add 4 _ _).symm ▸ (adL h1 (le_of_eq (Nat.mul_assoc 4 _ _).symm))).trans
        ((nAddM (2 * Ls.length) (4 * Ll.length) S.length).symm ▸ (mlR S.length (by omega)).trans_eq (Nat.mul_assoc ..))
    have h4r : ((4 : Nat) : ℝ) * ((Ls.length : ℝ) * half + (Ll.length : ℝ) * S.length) ≤
        ((3 : Nat) : ℝ) * ((S.length : ℝ) * S.length) := by
      have := (by exact_mod_cast h4 : ((4 * (Ls.length * half + Ll.length * S.length) : Nat) : ℝ) ≤
        ((3 * (S.length * S.length) : Nat) : ℝ)); push_cast at this; exact this
    rw [hcnt, div_mul_eq_mul_div]; exact rDivLe rP4 h4r
private theorem bLV_c2 (p m : Nat) (hp : 0 < p) [NeZero p] (S : List (Fin m)) (hnd : S.Nodup) (hS : S ≠ [])
    (z : AbBits p m) (hc2 : ¬ S.length ≤ 2 * (S.filter fun c => cZ z c ≤ S.length / 2).length) :
    let q := (p + S.length / 2) / (S.length / 2 + 1)
    (S.map fun c => (1 / (S.length : ℝ)) * (lvN p m hp q S z c).expect fun n => (n : ℝ)).sum ≤
      (3 / 4 : ℝ) * S.length := by
  intro q; let half := S.length / 2; let Ls := S.filter fun c => cZ z c ≤ half
  let Ll := S.filter fun c => half < cZ z c; obtain ⟨hsplit, hcnt2⟩ := bLV_sl z S (1 : ℝ) (1 / 2)
  refine bLV_avg hp q S hS z (fun _ => (3 / 4 : ℝ) * S.length) (fun c _ => ?_)
    (by simp [map_const', sum_replicate, nsmul_eq_mul]; rw [mul_left_comm])
  dsimp only [lvN]; cases ho : (scR p m c (finRange p)).eval z with
  | none =>
      simp only [expect_pure, Nat.cast_zero]; exact mul_nonneg (div_nonneg (rNatNN 3) (rNatNN 4)) (rNatNN S.length)
  | some targets =>
      rw [expect_map]; let S_A := (S.erase c).filter (· ∈ targets)
      have hlen_le : (prCs p m hp q S_A).expect (fun t => ((S_A.filter (· ∈ t.eval z)).length : ℝ)) ≤
          (prCs p m hp q S_A).expect (fun t => ((t.eval z).length : ℝ)) :=
        (prCs p m hp q S_A).expect_le_expect fun e _ => by
          exact_mod_cast ndSLen (S_A.filter (· ∈ e.2.eval z)) (e.2.eval z) ((ndEF S hnd c _).filter _)
            fun a ha => by simpa using (mFle ha).2
      rw [(prCsSpec p m hp q S_A z).2.2] at hlen_le
      have hsum_sub := sSumLe (f := fun x : Fin m => abP z x q) (fun x =>
        pow_nonneg (div_nonneg (rNatNN _) (rNatNN _)) q) ((filter_sublist).trans erase_sublist : S_A.Sublist S)
      have hterm_le : ∀ x ∈ S, abP z x q ≤ if cZ z x ≤ half then (1 : ℝ) else 1 / 2 := fun x _ => by
        have hp_r : (0 : ℝ) < p := rNatPos hp; by_cases hsm : cZ z x ≤ half
        · simp only [hsm, ↓reduceIte]; exact pow_le_one₀ (div_nonneg (rNatNN _) hp_r.le)
            (div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le p _) hp_r.le)
        · simp only [hsm, ↓reduceIte]
          have hle_p : cZ z x ≤ p := by dsimp only [cZ]; exact (length_filter_le _ _).trans_eq length_finRange
          dsimp only [abP]; rw [rDivSubOne hle_p hp_r.ne']
          have hc1 : (cZ z x : ℝ) / p ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hle_p) hp_r.le
          have hqb : p ≤ q * cZ z x := (by
            dsimp only [q, half]; have hdiv := div_add_mod (p + S.length / 2) (S.length / 2 + 1)
            have hmod := Nat.mod_lt (p + S.length / 2) (by omega : 0 < S.length / 2 + 1)
            rw [Nat.mul_comm] at hdiv; omega : p ≤ q * (half + 1)).trans (mlL q (by omega))
          have hq_real : (2 : ℝ) ≤ 1 + (q : ℝ) * ((cZ z x : ℝ) / p) := (one_add_one_eq_two (R := ℝ)).symm ▸
            add_le_add_right (by rw [← mul_div_assoc, one_le_div hp_r]; exact_mod_cast hqb) 1
          exact ((le_div_iff₀ rP2).mpr ((mlNnL hq_real (pow_nonneg (sub_nonneg.mpr hc1) q)).trans
            (bernLe ((cZ z x : ℝ) / p) (div_nonneg (rNatNN _) hp_r.le) hc1 q))).trans_eq (by rw [one_div])
      have hls : (Ls.length : ℝ) * 1 + (Ll.length : ℝ) * (1 / 2) ≤ (3 / 4 : ℝ) * S.length := by
        change ¬ S.length ≤ 2 * Ls.length at hc2; have hsp : Ls.length + Ll.length = S.length := hsplit
        rw [div_mul_eq_mul_div]; refine rDivLe rP4 ?_
        rw [mul_add, mul_one, ← mul_assoc 4 (Ll.length : ℝ) (1 / 2), mul_right_comm 4 (Ll.length : ℝ) (1 / 2),
          show (4 : ℝ) * (1 / 2) = 2 by rw [mul_one_div, div_eq_iff rP2.ne']; exact_mod_cast (rfl : 4 = 2 * 2)]
        exact_mod_cast (by omega : 4 * Ls.length + 2 * Ll.length ≤ 3 * S.length)
      exact hlen_le.trans (hsum_sub.trans ((lmSumLe S hterm_le).trans (hcnt2 ▸ hls)))
private theorem bLV_exp (p m : Nat) (hp : 0 < p) [NeZero p] :
    ∀ (fuel : Nat) (S : List (Fin m)), S.Nodup → S.length ≤ fuel → ∀ z : AbBits p m,
    (bLV p m hp fuel S).expect (fun t => (dtCost t z : ℝ)) ≤ bLeaf p m + 4 * cUnit p m * abPt S.length
  | 0, S, _, hlen, _ => by
      have h0 : S = [] := eq_nil_of_length_eq_zero (by omega); subst h0
      simp only [bLV, expect_pure, dtCost, List.length_nil, abPt, Nat.zero_le, ↓reduceIte,
        Nat.cast_zero, mul_zero, add_zero]; exact rNatNN _
  | _ + 1, [], _, _, _ => by
      simp only [bLV, expect_pure, dtCost, List.length_nil, abPt, Nat.zero_le, ↓reduceIte,
        Nat.cast_zero, mul_zero, add_zero]; exact rNatNN _
  | _ + 1, [c1], _, _, z => by
      simp only [bLV, expect_pure, List.length_singleton, abPt, le_refl, ↓reduceIte, mul_zero, add_zero]
      dsimp only [bLeaf]; exact_mod_cast (vcSpec p m c1 z).1
  | fuel + 1, c1 :: c2 :: cs, hnd, hlen, z => by
      let S := c1 :: c2 :: cs; have hs2 : 2 ≤ S.length := (by simp [S]); have hS_ne : S ≠ [] := by simp [S]
      let q := (p + S.length / 2) / (S.length / 2 + 1); let D_all := lvA p m hp q S hS_ne z
      have hsp : ∀ L : List (Fin m), (L.map fun c => (1 / (S.length : ℝ)) * (cUnit p m + bLeaf p m +
            4 * cUnit p m * (lvN p m hp q S z c).expect fun n => abPt n)).sum =
          (cUnit p m + bLeaf p m) * (L.map fun _ => (1 : ℝ) / S.length).sum + 4 * cUnit p m *
            (L.map fun c => (1 / (S.length : ℝ)) * (lvN p m hp q S z c).expect fun n => abPt n).sum := fun L => by
        induction L with | nil => simp | cons _ _ ih' =>
          simp only [map_cons, sum_cons, ih']; rw [mul_add (1 / (S.length : ℝ)),
            mul_comm (1 / (S.length : ℝ)) (cUnit p m + bLeaf p m), mul_left_comm (1 / (S.length : ℝ)) (4 * cUnit p m),
            mul_add (cUnit p m + bLeaf p m), mul_add (4 * cUnit p m), add_add_add_comm]
      have htot : (bLV p m hp (fuel + 1) S).expect (fun t => (dtCost t z : ℝ)) ≤
          cUnit p m + bLeaf p m + 4 * cUnit p m * D_all.expect (fun n => abPt n) := by
        dsimp only [S, bLV]; rw [FinDist.expect_mix, map_map]; dsimp only [Function.comp_def]
        rw [show D_all.expect (fun n => abPt n) = (S.map fun c => (1 / (S.length : ℝ)) * (lvN p m hp q S z c).expect
          fun n => abPt n).sum from by dsimp only [D_all, lvA]; rw [FinDist.expect_mix, map_map]; rfl]
        have hsm := lmSumLe S fun c hc => mlNnL (bLV_br p m hp fuel S hnd hlen z (fun S' hnd' hl' =>
          bLV_exp p m hp fuel S' hnd' hl' z) c hc) (rOneDivNN S.length)
        rw [hsp S, rSum S hS_ne, mul_one] at hsm; exact hsm
      have havg : D_all.expect (fun n => (n : ℝ)) ≤ (3 / 4 : ℝ) * S.length := by
        dsimp only [D_all, lvA]; rw [FinDist.expect_mix, map_map]; dsimp only [Function.comp_def]
        by_cases hc1 : S.length ≤ 2 * (S.filter fun c => cZ z c ≤ S.length / 2).length <;>
          [exact bLV_c1 p m hp q S hnd hS_ne z hc1; exact bLV_c2 p m hp S hnd hS_ne z hc1]
      have hpot := fdPot D_all id S.length hs2 havg; dsimp only [id] at hpot
      have hC0 : 0 ≤ cUnit p m := by dsimp only [cUnit, bLeaf, bStep]; exact add_nonneg (rNatNN _) (rNatNN _)
      refine (htot.trans (add_le_add_right (mlNnL hpot (mul_nonneg rP4.le hC0)) _)).trans_eq ?_
      rw [mul_sub, mul_right_comm 4 (cUnit p m) (1 / 4), mul_one_div_cancel rP4.ne', one_mul,
        add_comm (cUnit p m) (bLeaf p m), add_assoc (bLeaf p m), add_sub_cancel]
end
/-- Explicit zero-error randomized `RandDT` computing `abblssPtrFn p m` in expected cost `O~(p + m)`. -/
theorem abblssPtrFn_lasVegas_ub {p m : Nat} (_hm : 1 ≤ m) (hp : 0 < p) [NeZero p] :
    HasZeroErrorRandDT (abblssPtrFn p m) (bLeaf p m + 4 * cUnit p m * abPt m) :=
  ⟨bLV p m hp m (finRange m),
   fun e he z => bLV_ok p m hp m (finRange m) (List.nodup_finRange m) (by simp) z (fun b _ => mR) e he,
   fun z => by simpa [length_finRange] using bLV_exp p m hp m (finRange m) (List.nodup_finRange m) (by simp) z⟩
/-- **ABBLSS '17 Quadratic Separation (`D(f) = Ω̃(R₀(f)^2)`):**
Constructs a prime-backed explicit pointer-grid family `f` on `N = O((2^t)^2 · t)` bits via
`Nat.bertrand` proving `D(f) ≥ (2^t)^2` while `R₀(f) ≤ Õ(2^t)`. -/
theorem abblss_poly_separation (t : Nat) : ∃ N : Nat, ∃ f : Assignment N → Bool, N ≤ 128 * (2 ^ t) ^ 2 * (t + 5) ∧
    (∀ T : QueryDT N Bool, dtComputeFn T f → (2 ^ t) ^ 2 ≤ dtDepth T) ∧
    HasZeroErrorRandDT f (512 * (2 ^ t : ℝ) * ((t + 5 : Nat) : ℝ) ^ 2) := by
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := Nat.bertrand (2 ^ (t + 2)) (Nat.ne_of_gt (Nat.pow_pos (by decide)))
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_pos : 0 < p := by have : 4 ≤ 2 ^ (t + 2) := (by decide : 4 ≤ 2 ^ 2).trans (pwR (by decide) (by omega)); omega
  have : NeZero p := ⟨Nat.ne_of_gt hp_pos⟩; let k := (p - 1) / 4; let m := 2 * k
  have hk_ge : 2 ^ t ≤ k := by rw [pow_add] at hp_gt; dsimp only [k]; omega
  have hk_pos : 1 ≤ k := (Nat.one_le_pow t 2 (by decide)).trans hk_ge; have hm_pos : 1 ≤ m := by dsimp only [m]; omega
  have hp_le8 : p ≤ 8 * 2 ^ t := by
    rw [pow_add, show (2 ^ 2 : Nat) = 4 by rfl, Nat.mul_left_comm, show 2 * 4 = 8 by rfl] at hp_le
    exact hp_le.trans_eq (Nat.mul_comm _ 8)
  have hm_le4 : m ≤ 4 * 2 ^ t := by dsimp only [m]; omega
  have hLp_le : abblssLp p ≤ t + 3 := (clog_le_iff_le_pow (by decide)).mpr
    (hp_le8.trans_eq (by rw [pow_add, show (2 ^ 3 : Nat) = 8 by rfl, Nat.mul_comm]))
  have hLm_le : abblssLm m ≤ t + 2 := (clog_le_iff_le_pow (by decide)).mpr
    (hm_le4.trans_eq (by rw [pow_add, show (2 ^ 2 : Nat) = 4 by rfl, Nat.mul_comm]))
  refine ⟨abblssBits p m, abblssPtrFn p m, ?_, fun T hT => ((Nat.pow_two (2 ^ t)).symm ▸
      Nat.mul_le_mul hk_ge hk_ge).trans (abblssPtrFn_dt_lb hk_pos rfl (by dsimp only [m, k]; omega) T hT), ?_⟩
  · dsimp only [abblssBits, abblssCellW]
    exact (Nat.mul_le_mul (Nat.mul_le_mul hp_le8 hm_le4) (by omega : 1 + abblssLm m + abblssLp p ≤ 2 * (t + 5))).trans
      (by rw [Nat.mul_assoc 8 (2 ^ t) (4 * 2 ^ t), Nat.mul_left_comm (2 ^ t) 4 (2 ^ t), ← Nat.mul_assoc 8 4,
            show 8 * 4 = 32 by rfl, ← Nat.mul_assoc (32 * (2 ^ t * 2 ^ t)) 2 (t + 5),
            Nat.mul_right_comm 32 (2 ^ t * 2 ^ t) 2, show 32 * 2 = 64 by rfl, ← Nat.pow_two]
          exact mlR _ (mlR _ (by decide : 64 ≤ 128)))
  · obtain ⟨T, hTc, hTe⟩ := abblssPtrFn_lasVegas_ub (p := p) (m := m) hm_pos hp_pos
    refine ⟨T, hTc, fun z => (hTe z).trans ?_⟩
    have hlog_m : abPt m ≤ ((t + 3 : Nat) : ℝ) := by
      by_cases hm1 : m ≤ 1; · simp [abPt, hm1]; exact add_nonneg (rNatNN t) (rNatNN 3)
      · simp only [abPt, hm1, ↓reduceIte]
        have hle := Real.log_le_log (rNatPos hm_pos) (by exact_mod_cast (hm_le4.trans_eq
          (by rw [pow_add, show (2 ^ 2 : Nat) = 4 by rfl, Nat.mul_comm])) : (m : ℝ) ≤ ((2 ^ (t + 2) : Nat) : ℝ))
        have hlog2 : Real.log 2 ≤ 1 :=
          (Real.log_le_sub_one_of_pos rP2).trans_eq (by rw [← one_add_one_eq_two (R := ℝ), add_sub_cancel_right])
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hle; exact (add_le_add_right (hle.trans
          (mlNnL hlog2 (rNatNN (t + 2)))) 1).trans_eq (by rw [mul_one, add_comm 1, ← Nat.cast_one, ← Nat.cast_add])
    have hBL : bLeaf p m ≤ 12 * (2 ^ t : ℝ) * ((t + 5 : Nat) : ℝ) := by
      dsimp only [bLeaf]; exact_mod_cast (adL (Nat.mul_le_mul hp_le8 (by omega : 1 + abblssLp p ≤ t + 4))
        (Nat.mul_le_mul hm_le4 (by omega : 1 + abblssLm m ≤ t + 3))).trans ((adL (mlL _ (by omega : t + 4 ≤ t + 5))
          (mlL _ (by omega : t + 3 ≤ t + 5))).trans_eq (by
            rw [← Nat.add_mul (8 * 2 ^ t) (4 * 2 ^ t) (t + 5), ← Nat.add_mul 8 4 (2 ^ t), show 8 + 4 = 12 by rfl]))
    have hBS : bStep p m ≤ 28 * (2 ^ t : ℝ) * ((t + 5 : Nat) : ℝ) := by
      dsimp only [bStep]; exact_mod_cast (adL ((Nat.mul_le_mul hp_le8 (by omega : 1 + abblssLm m ≤ t + 3)).trans (mlL _
        (by omega : t + 3 ≤ t + 5))) ((by omega : 2 * p + m ≤ 20 * 2 ^ t).trans (Nat.le_mul_of_pos_right _ (by omega :
          0 < t + 5)))).trans_eq (by rw [← Nat.add_mul (8 * 2 ^ t) (20 * 2 ^ t) (t + 5), ← Nat.add_mul 8 20 (2 ^ t),
            show 8 + 20 = 28 by rfl])
    have hCU : cUnit p m ≤ 40 * (2 ^ t : ℝ) * ((t + 5 : Nat) : ℝ) := (add_le_add hBL hBS).trans_eq (by rw [← add_mul,
      show (12 : ℝ) * 2 ^ t + 28 * 2 ^ t = ((12 + 28 : Nat) : ℝ) * 2 ^ t by rw [← add_mul, Nat.cast_add]; rfl]; rfl)
    have hpot_nn : 0 ≤ abPt m := if hm1 : m ≤ 1 then by simp [abPt, hm1] else by
      simp only [abPt, hm1, ↓reduceIte]; exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hm_pos))
    have h4CU : 4 * cUnit p m ≤ 160 * (2 ^ t : ℝ) * ((t + 5 : Nat) : ℝ) := (mlNnL hCU rP4.le).trans_eq
      (by rw [← mul_assoc 4, ← mul_assoc 4, show (4 : ℝ) * 40 = 160 by exact_mod_cast (rfl : 4 * 40 = 160)])
    have hmul := mul_le_mul h4CU hlog_m hpot_nn
      (mul_nonneg (mul_nonneg (rNatNN 160) (pow_nonneg (rNatNN 2) t)) (rNatNN _))
    have hBL2 : bLeaf p m ≤ 12 * (2 ^ t : ℝ) * ((t + 5 : Nat) : ℝ) ^ 2 :=
      hBL.trans (by rw [sq]; exact mlNnL (le_mul_of_one_le_right (rNatNN _)
        (by exact_mod_cast (by omega : 1 ≤ t + 5))) (mul_nonneg (rNatNN 12) (pow_nonneg (rNatNN 2) t)))
    have hmul2 : 4 * cUnit p m * abPt m ≤ 160 * (2 ^ t : ℝ) * ((t + 5 : Nat) : ℝ) ^ 2 := hmul.trans (by
      rw [mul_assoc (160 * (2 ^ t : ℝ)) ((t + 5 : Nat) : ℝ), sq ((t + 5 : Nat) : ℝ)]; exact mlNnL (mlNnL
        (by exact_mod_cast (by omega : t + 3 ≤ t + 5)) (rNatNN _)) (mul_nonneg (rNatNN 160) (pow_nonneg (rNatNN 2) t)))
    refine (add_le_add hBL2 hmul2).trans ?_; rw [← add_mul, ← add_mul]
    exact mlNnR (mlNnR (by exact_mod_cast (by decide : 12 + 160 ≤ 512)) (pow_nonneg (rNatNN 2) t)) (sq_nonneg _)
end
/-! ## Section 4: Quantum Adversary (`ADV^± → Q₂`), `approxDeg ≤ UC`, & `Q` Conditional Bridge -/
section
open scoped BigOperators Matrix
open PNP.BBCMWQuantumQueryPolyCore (approxDeg_le_exactDeg degLe_zero_fun degLe_bit degLe_not_bit phaseSign
  phaseOracle xorOracle queryBit Q2Le)
open PNP.QuantumSpanProgramDualityCore (filterMat orAdv orDelta zeroInput unitInput unitInput_ne_zero)
private abbrev qF {n : Nat} {ι : Type*} [Fintype ι] (q : ι → Option (Fin n)) (i : Fin n) : Finset ι :=
  Finset.univ.filter (fun s => q s = some i)
private theorem sMulRe (a b : ℂ) : (star a * b).re = a.re * b.re + a.im * b.im := by simp [Complex.mul_re]
private abbrev cN2 := @Complex.normSq
private theorem sMulSlf (a : ℂ) : (star a * a).re = cN2 a := by simp [Complex.mul_re, Complex.normSq_apply]
private theorem sOptS {n : Nat} {ι : Type*} [Fintype ι] (q : ι → Option (Fin n)) (g : ι → ℝ) :
    (∑ s : ι, match q s with | none => 0 | some _ => g s) = ∑ i : Fin n, ∑ s ∈ qF q i, g s := by
  have hpt : ∀ s : ι, (match q s with | none => 0 | some _ => g s) = ∑ i : Fin n, if q s = some i then g s else 0 :=
    fun s => by cases q s <;> simp
  simp_rw [hpt]; rw [sum_comm]; exact fSC fun i _ => by rw [Finset.sum_filter]
private theorem nSqDisj {n : Nat} {ι : Type*} [Fintype ι] (q : ι → Option (Fin n)) (v : ι → ℂ) :
    (∑ i : Fin n, ∑ s ∈ qF q i, cN2 (v s)) ≤ ∑ s : ι, cN2 (v s) := by
  rw [← sOptS q (fun s => cN2 (v s))]; exact fSLS fun s _ => by cases q s <;> simp [Complex.normSq_nonneg]
section
variable {n : Nat} {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable section
private def advW (A : QueryAlgorithm n ι) (Γ : Asg n → Asg n → ℝ) (δ : Asg n → ℝ) (t : Nat) : ℝ :=
  ∑ x : Asg n, ∑ y : Asg n, δ x * Γ x y * δ y * ∑ s : ι, (star (A.state x t s) * A.state y t s).re
private theorem uInnEq {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) (u v : ι → ℂ) :
    ∑ s : ι, star (W.mulVec u s) * W.mulVec v s = ∑ s : ι, star (u s) * v s := by
  have h1 : star W * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW; change star (W.mulVec u) ⬝ᵥ (W.mulVec v) = star u ⬝ᵥ v
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.star_eq_conjTranspose, h1,
    Matrix.one_mulVec]
private theorem awZ {f : Asg n → Bool} {Γ : Asg n → Asg n → ℝ} {δ : Asg n → ℝ}
    {μ lam : ℝ} (h : AdvCert f Γ δ μ lam) (A : QueryAlgorithm n ι) : μ * ∑ x, δ x ^ 2 ≤ advW A Γ δ 0 := by
  have hst : ∀ x y : Asg n, ∑ s : ι, (star (A.state x 0 s) * A.state y 0 s).re = 1 := fun x y => by
    rw [show A.state x 0 = A.state y 0 from rfl]
    have hs : (∑ s : ι, (star (A.state y 0 s) * A.state y 0 s).re) = ∑ s : ι, cN2 (A.state y 0 s) :=
      fSC fun _ _ => sMulSlf _
    rw [hs, A.state_norm y 0]
  have hw : advW A Γ δ 0 = ∑ x, ∑ y, δ x * Γ x y * δ y := (by dsimp only [advW]; simp_rw [hst, mul_one])
  rw [hw]; exact h.lower
private theorem rTwoMulLeSqSum (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  have hs : (a - b) ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b := by rw [sub_sq, add_sub_right_comm]
  exact sub_nonneg.mp (hs ▸ sq_nonneg (a - b))
private theorem rSqSubLe (a b : ℝ) : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  have hs : 2 * (a ^ 2 + b ^ 2) - (a - b) ^ 2 = (a + b) ^ 2 := by
    rw [sub_sq, add_sq, add_sub_right_comm (a ^ 2) (b ^ 2) (2 * a * b) |> Eq.symm, two_mul (a ^ 2 + b ^ 2),
      add_sub_assoc, sub_sub_cancel, add_assoc (a ^ 2), add_comm (b ^ 2), ← add_assoc]
  exact sub_nonneg.mp (hs ▸ sq_nonneg (a + b))
private theorem qbCSum {X : Type*} [Fintype X] {M : X → X → ℝ} {b : ℝ} (hb : QuadBound M b) (δ : X → ℝ) (v : X → ℂ) :
    ∑ x : X, ∑ y : X, δ x * M x y * δ y * (star (v x) * v y).re ≤ b * ∑ x : X, δ x ^ 2 * cN2 (v x) := by
  have hs : ∀ x y : X, δ x * M x y * δ y * (star (v x) * v y).re =
      (δ x * (v x).re) * M x y * (δ y * (v y).re) + (δ x * (v x).im) * M x y * (δ y * (v y).im) :=
    fun x y => by
      rw [sMulRe, mul_add]
      congr 1 <;> rw [← mul_assoc (δ x * M x y * δ y), mul_right_comm (δ x * M x y) (δ y),
        mul_assoc (_ * _) (δ y), mul_right_comm (δ x) (M x y)]
  simp_rw [hs, sum_add_distrib]
  have hn : ∀ x : X, (δ x * (v x).re) ^ 2 + (δ x * (v x).im) ^ 2 = δ x ^ 2 * cN2 (v x) := fun x => by
    rw [Complex.normSq_apply, mul_pow, mul_pow, ← mul_add, sq (v x).re, sq (v x).im]
  exact (add_le_add (hb fun x => δ x * (v x).re) (hb fun x => δ x * (v x).im)).trans_eq
    (by rw [← mul_add, ← sum_add_distrib]; simp_rw [hn])
private abbrev sIp (A : QueryAlgorithm n ι) (t : Nat)
    (x y : Asg n) (s : ι) : ℝ := (star (A.state x t s) * A.state y t s).re
private theorem awLinBnd (p q : ℝ) (hpq : p + q = 1) (hp13 : p ≤ 1 / 3) :
    (6 / 5 : ℝ) ^ 2 * p + (5 / 6 : ℝ) ^ 2 * q ≤ 2546 / 2700 := by
  refine le_of_mul_le_mul_left ?_ (by exact_mod_cast (by decide : 0 < 2700) : (0 : ℝ) < 2700)
  have hA : (2700 : ℝ) * (6 / 5 : ℝ) ^ 2 = 3888 := by
    rw [div_pow, mul_div_assoc', div_eq_iff (by exact_mod_cast (by decide : 5 ^ 2 ≠ 0) : (5 : ℝ) ^ 2 ≠ 0)]
    exact_mod_cast (by decide : 2700 * 6 ^ 2 = 3888 * 5 ^ 2)
  have hB : (2700 : ℝ) * (5 / 6 : ℝ) ^ 2 = 1875 := by
    rw [div_pow, mul_div_assoc', div_eq_iff (by exact_mod_cast (by decide : 6 ^ 2 ≠ 0) : (6 : ℝ) ^ 2 ≠ 0)]
    exact_mod_cast (by decide : 2700 * 5 ^ 2 = 1875 * 6 ^ 2)
  have hL : (2700 : ℝ) * ((6 / 5 : ℝ) ^ 2 * p + (5 / 6 : ℝ) ^ 2 * q) = 1875 + 2013 * p := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, hA, hB, eq_sub_of_add_eq' hpq, mul_sub, mul_one, add_comm (3888 * p),
      sub_add_eq_add_sub, add_sub_assoc, ← sub_mul, show (3888 : ℝ) - 1875 = 2013 by
        rw [sub_eq_iff_eq_add]; exact_mod_cast (rfl : 3888 = 2013 + 1875)]
  rw [hL, mul_div_assoc', mul_div_cancel_left₀ _ (by exact_mod_cast (by decide : 2700 ≠ 0) : (2700 : ℝ) ≠ 0)]
  refine (add_le_add le_rfl (mlNnL hp13 (by exact_mod_cast (by decide : 0 ≤ 2013) : (0 : ℝ) ≤ 2013))).trans_eq ?_
  rw [mul_one_div, show (2013 : ℝ) / 3 = 671 by rw [div_eq_iff rP3.ne']; exact_mod_cast (rfl : 2013 = 671 * 3)]
  exact_mod_cast (rfl : 1875 + 671 = 2546)
private theorem awFin {f : Asg n → Bool} {Γ : Asg n → Asg n → ℝ} {δ : Asg n → ℝ}
    {μ lam : ℝ} (h : AdvCert f Γ δ μ lam) (hUpper : QuadBound Γ μ) (A : QueryAlgorithm n ι)
    {acc : Finset ι} (hacc : A.ComputesBoundedError acc f) :
    advW A Γ δ A.T ≤ (2546 / 2700 : ℝ) * (μ * ∑ x, δ x ^ 2) := by
  let α₁ : Asg n → ℝ := fun x => if f x then 5 / 6 else 6 / 5
  let α₀ : Asg n → ℝ := fun x => if f x then 6 / 5 else 5 / 6
  have h56 : (5 / 6 : ℝ) * (6 / 5) = 1 := by
    rw [div_mul_div_cancel₀ (by exact_mod_cast (by decide : 6 ≠ 0) : (6 : ℝ) ≠ 0),
      div_self (by exact_mod_cast (by decide : 5 ≠ 0) : (5 : ℝ) ≠ 0)]
  have hΓα : ∀ (a b : ℝ) (α : Asg n → ℝ), (∀ x, α x = if f x then a else b) → a * b = 1 →
      ∀ x y, Γ x y = α x * Γ x y * α y := fun a b α hα hab x y => by
    by_cases hf : f x = f y; · rw [h.zero_of_eq x y hf, mul_zero, zero_mul]
    · cases hx : f x <;> cases hy : f y <;> simp [hx, hy] at hf <;>
        · simp only [hα x, hα y, hx, hy, Bool.false_eq_true, ↓reduceIte]
          first | rw [mul_assoc b, mul_comm (Γ x y) a, ← mul_assoc b, mul_comm b a, hab, one_mul]
                | rw [mul_right_comm a (Γ x y) b, hab, one_mul]
  have hswap : ∀ (S : Finset ι) (α : Asg n → ℝ), (∀ x y, Γ x y = α x * Γ x y * α y) → (∑ x, ∑ y, δ x * Γ x y * δ y *
      ∑ s ∈ S, sIp A A.T x y s) ≤ μ * ∑ x, α x ^ 2 * δ x ^ 2 * A.prob x S := fun S α hΓ => by
    have heq : (∑ x, ∑ y, δ x * Γ x y * δ y * ∑ s ∈ S, sIp A A.T x y s) = ∑ s ∈ S, ∑ x, ∑ y, (α x * δ x) * Γ x y *
        (α y * δ y) * sIp A A.T x y s := by
      have h1 : (∑ x, ∑ y, δ x * Γ x y * δ y * ∑ s ∈ S, sIp A A.T x y s) = ∑ x, ∑ y, ∑ s ∈ S, (α x * δ x) * Γ x y *
          (α y * δ y) * sIp A A.T x y s := fSC fun x _ => fSC fun y _ => (mul_sum ..).trans (fSC fun s _ => by
        rw [congrArg (fun g => δ x * g * δ y) (hΓ x y)]; congr 1; rw [← mul_assoc (δ x) (α x * Γ x y),
          mul_assoc (δ x * (α x * Γ x y)) (α y), ← mul_assoc (δ x) (α x) (Γ x y), mul_comm (δ x) (α x)])
      rw [h1, fSC (fun _ _ => sum_comm), sum_comm]
    refine (heq ▸ fSLS fun s _ => qbCSum hUpper (fun x => α x * δ x) _).trans_eq ?_; rw [← mul_sum]; congr 1
    rw [sum_comm]
    exact fSC fun x _ => by dsimp only [QueryAlgorithm.prob]; rw [← mul_sum, mul_pow]
  have hpt : ∀ x : Asg n, (α₁ x ^ 2 * A.prob x acc + α₀ x ^ 2 * A.prob x accᶜ) * δ x ^ 2 ≤
      (2546 / 2700 : ℝ) * δ x ^ 2 := fun x => by
    have hcomp : A.prob x acc + A.prob x accᶜ = 1 := by rw [← A.prob_univ x]; exact sum_add_sum_compl acc _
    have herr := hacc x; refine mlNnR ?_ (sq_nonneg _); dsimp only [α₁, α₀]; cases hfx : f x
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hfx, show bitVal ℝ false = 0 by simp [bitVal], sub_zero, abs_le]
        at herr; exact awLinBnd (A.prob x acc) (A.prob x accᶜ) hcomp herr.2
    · simp only [↓reduceIte]; rw [hfx, show bitVal ℝ true = 1 by simp [bitVal], abs_le] at herr
      have hc13 : A.prob x accᶜ ≤ 1 / 3 := by
        rw [eq_sub_of_add_eq' hcomp, ← neg_sub (A.prob x acc) 1, ← neg_neg (1 / 3 : ℝ)]; exact neg_le_neg herr.1
      rw [add_comm]; exact awLinBnd (A.prob x accᶜ) (A.prob x acc) ((add_comm _ _).trans hcomp) hc13
  have hW_eq : advW A Γ δ A.T = (∑ x, ∑ y, δ x * Γ x y * δ y * ∑ s ∈ acc, sIp A A.T x y s) + (∑ x, ∑ y,
      δ x * Γ x y * δ y * ∑ s ∈ accᶜ, sIp A A.T x y s) := by
    dsimp only [advW]; simp_rw [← sum_add_sum_compl acc, mul_add, sum_add_distrib]
  have hμ : 0 ≤ μ := by
    let δ0 : Asg n → ℝ := fun x => if x = (fun _ => false) then 1 else 0; have := hUpper δ0
    simp [δ0, h.zero_of_eq _ _ rfl, ite_pow] at this; exact this
  have hsum_le : advW A Γ δ A.T ≤ μ * ∑ x, (α₁ x ^ 2 * A.prob x acc + α₀ x ^ 2 * A.prob x accᶜ) * δ x ^ 2 := by
    refine (hW_eq ▸ add_le_add (hswap acc α₁ (hΓα (5 / 6) (6 / 5) α₁ (fun _ => rfl) h56))
      (hswap accᶜ α₀ (hΓα (6 / 5) (5 / 6) α₀ (fun _ => rfl) ((mul_comm _ _).trans h56)))).trans_eq ?_
    rw [← mul_add, ← sum_add_distrib]; congr 1; exact fSC fun x _ => by
      rw [mul_right_comm (α₁ x ^ 2) (δ x ^ 2), mul_right_comm (α₀ x ^ 2) (δ x ^ 2), ← add_mul]
  exact (hsum_le.trans (mlNnL (fSLS fun x _ => hpt x) hμ)).trans_eq (by rw [← mul_sum, mul_left_comm])
private theorem stSucc (A : QueryAlgorithm n ι) (x y : Asg n) (t : Nat) : (∑ s : ι, sIp A (t + 1) x y s) =
    ∑ s : ι, (star (((A.oracle x).mulVec (A.state x t)) s) * ((A.oracle y).mulVec (A.state y t)) s).re := by
  simpa [QueryAlgorithm.state, Complex.re_sum] using congrArg Complex.re
    (uInnEq (A.U_unitary (t + 1)) ((A.oracle x).mulVec (A.state x t)) ((A.oracle y).mulVec (A.state y t)))
private theorem awReorg {Γ : Asg n → Asg n → ℝ} {δ : Asg n → ℝ} (A : QueryAlgorithm n ι)
    (q : ι → Option (Fin n)) (c : ℝ) (v : Asg n → ι → ℂ) (t : Nat)
    (hdiff_s : ∀ x y : Asg n, (∑ s : ι, sIp A t x y s) - (∑ s : ι, sIp A (t + 1) x y s) =
    c * ∑ i : Fin n, if x i ≠ y i then ∑ s ∈ qF q i, (star (v x s) * v y s).re else 0) :
    advW A Γ δ t - advW A Γ δ (t + 1) =
    c * ∑ i : Fin n, ∑ s ∈ qF q i, ∑ x, ∑ y, δ x * filterMat Γ i x y * δ y * (star (v x s) * v y s).re := by
  dsimp only [advW]; rw [← sum_sub_distrib]
  have hxy : ∀ x y, δ x * Γ x y * δ y * (∑ s : ι, sIp A t x y s) - δ x * Γ x y * δ y * (∑ s : ι, sIp A (t + 1) x y s) =
      ∑ i : Fin n, c * ∑ s ∈ qF q i, δ x * filterMat Γ i x y * δ y * (star (v x s) * v y s).re := fun x y => by
    rw [← mul_sub, hdiff_s x y, mul_left_comm, mul_sum, mul_sum]
    refine fSC fun i _ => ?_; dsimp only [filterMat]; congr 1; split_ifs <;> [rw [mul_sum]; simp]
  have hx_sub : ∀ x, (∑ y, δ x * Γ x y * δ y * (∑ s : ι, sIp A t x y s)) - (∑ y, δ x * Γ x y * δ y *
      (∑ s : ι, sIp A (t + 1) x y s)) = ∑ i : Fin n, c * ∑ s ∈ qF q i, ∑ y, δ x * filterMat Γ i x y * δ y *
        (star (v x s) * v y s).re := fun x => by
    rw [← sum_sub_distrib, fSC fun y _ => hxy x y, sum_comm]
    exact fSC fun i _ => by rw [← mul_sum]; congr 1; exact sum_comm
  rw [fSC fun x _ => hx_sub x, sum_comm]
  exact (fSC fun i _ => by rw [← mul_sum]; congr 1; exact sum_comm).trans (mul_sum _ _ _).symm
private theorem awFilt {f : Asg n → Bool} {Γ : Asg n → Asg n → ℝ}
    {δ : Asg n → ℝ} {μ lam : ℝ} (h : AdvCert f Γ δ μ lam) (hlam : 0 ≤ lam) (A : QueryAlgorithm n ι)
    (q : ι → Option (Fin n)) (c mult : ℝ) (hc0 : 0 ≤ c) (hm0 : 0 ≤ mult) (hcm : c * mult = 2)
    (v : Asg n → ι → ℂ) (t : Nat)
    (hdiff_s : ∀ x y : Asg n, (∑ s : ι, sIp A t x y s) - (∑ s : ι, sIp A (t + 1) x y s) =
      c * ∑ i : Fin n, if x i ≠ y i then ∑ s ∈ qF q i, (star (v x s) * v y s).re else 0)
    (hnorm_v : ∀ (i : Fin n) (x : Asg n), (∑ s ∈ qF q i, cN2 (v x s)) ≤ mult * ∑ s ∈ qF q i, cN2 (A.state x t s)) :
    advW A Γ δ t - advW A Γ δ (t + 1) ≤ 2 * lam * ∑ x, δ x ^ 2 := by
  rw [awReorg A q c v t hdiff_s]
  have hs1 : (∑ i : Fin n, ∑ s ∈ qF q i, lam * ∑ x, δ x ^ 2 * cN2 (v x s)) =
      lam * ∑ x, δ x ^ 2 * ∑ i : Fin n, ∑ s ∈ qF q i, cN2 (v x s) := by
    simp_rw [← mul_sum]; congr 1; rw [fSC fun _ _ => sum_comm, sum_comm]; exact fSC fun _ _ => by simp_rw [← mul_sum]
  have h1 : c * ∑ i : Fin n, ∑ s ∈ qF q i, ∑ x, ∑ y, δ x * filterMat Γ i x y * δ y * (star (v x s) * v y s).re ≤
      c * ∑ i : Fin n, ∑ s ∈ qF q i, lam * ∑ x, δ x ^ 2 * cN2 (v x s) := mlNnL (fSLS fun i _ => fSLS fun s _ =>
    qbCSum (h.quad i) δ fun x => v x s) hc0
  have h2 : c * lam * ∑ x : Asg n, δ x ^ 2 * ∑ i, ∑ s ∈ qF q i, cN2 (v x s) ≤
      c * lam * ∑ x : Asg n, δ x ^ 2 * (mult * ∑ s, cN2 (A.state x t s)) := mlNnL (fSLS fun x _ =>
    mlNnL ((fSLS fun i _ => hnorm_v i x).trans (by rw [← mul_sum]; exact mlNnL (nSqDisj q _) hm0)) (sq_nonneg _))
      (mul_nonneg hc0 hlam)
  refine (h1.trans_eq (by rw [hs1, ← mul_assoc])).trans (h2.trans_eq ?_)
  simp_rw [cN2, A.state_norm, mul_one]; rw [← sum_mul, mul_comm (∑ x, δ x ^ 2) mult,
    ← mul_assoc (c * lam) mult, mul_right_comm c lam mult, hcm]
private theorem awPh {f : Asg n → Bool} {Γ : Asg n → Asg n → ℝ}
    {δ : Asg n → ℝ} {μ lam : ℝ} (h : AdvCert f Γ δ μ lam) (hlam : 0 ≤ lam) (q : ι → Option (Fin n))
    (A : QueryAlgorithm n ι) (hq : A.oracle = phaseOracle q) (t : Nat) :
    advW A Γ δ t - advW A Γ δ (t + 1) ≤ 2 * lam * ∑ x, δ x ^ 2 := by
  refine awFilt h hlam A q 2 1 (rNatNN 2) zero_le_one (mul_one 2) (fun x s => A.state x t s) t (fun x y => ?_)
    (fun i x => by simp)
  rw [stSucc, ← sum_sub_distrib, mul_sum]
  simp_rw [show ∀ s : ι, sIp A t x y s -
      (star (((A.oracle x).mulVec (A.state x t)) s) * ((A.oracle y).mulVec (A.state y t)) s).re =
      ∑ i : Fin n, if q s = some i then (if x i ≠ y i then 2 * sIp A t x y s else 0) else 0 from fun s => by
    rw [hq]; simp only [phaseOracle, Matrix.mulVec_diagonal, phaseSign]; cases q s with | none => simp | some i =>
      simp only [Option.some.injEq, sum_ite_eq, fMU, ↓reduceIte]; cases x i <;> cases y i <;>
        simp [phaseSign, sIp, star_neg, neg_mul, mul_neg, Complex.neg_re, sub_self, sub_eq_add_neg, neg_add, neg_neg,
          two_mul, ne_eq, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true, not_true_eq_false]]
  rw [sum_comm]; refine fSC fun i _ => ?_; rw [Finset.sum_filter]; split_ifs with hne
  · simp only [mul_sum]; exact fSC fun s _ => by split_ifs <;> simp [mul_zero]
  · simp only [mul_zero]; exact sum_eq_zero fun s _ => by split_ifs <;> rfl
private theorem xMvApp (q : ι → Option (Fin n)) (flip : ι → ι) (hflip : Function.Involutive flip)
    (hq : ∀ s, q (flip s) = q s) (x : Asg n) (v : ι → ℂ) (s : ι) :
    (xorOracle q flip x).mulVec v s = v (if queryBit q x s then flip s else s) := by
  have hqb : ∀ r, queryBit q x (flip r) = queryBit q x r := fun r => by simp [queryBit, hq r]
  dsimp only [Matrix.mulVec, dotProduct, xorOracle]
  simp_rw [show ∀ r : ι, (if queryBit q x r then if s = flip r then (1 : ℂ) else 0 else if s = r then 1 else 0) * v r =
      if r = (if queryBit q x s then flip s else s) then v r else 0 from fun r => by
    by_cases hr : queryBit q x r <;> simp only [hr, ↓reduceIte]
    · by_cases hsr : s = flip r; · subst hsr; simp [hqb r, hr, hflip r]
      · simp [hsr, (by split_ifs with hs <;> [exact fun h => hsr (by rw [h, hflip s]); exact fun h => hs (h ▸ hr)] :
          r ≠ (if queryBit q x s then flip s else s))]
    · by_cases hsr : s = r; · subst hsr; simp [hr]
      · simp [hsr, (by split_ifs with hs <;> [exact fun h => hr (by rw [h, hqb]; exact hs); exact fun h => hsr h.symm] :
          r ≠ (if queryBit q x s then flip s else s))]]
  simp only [sum_ite_eq', fMU, ↓reduceIte]
private theorem awXor {f : Asg n → Bool} {Γ : Asg n → Asg n → ℝ}
    {δ : Asg n → ℝ} {μ lam : ℝ} (h : AdvCert f Γ δ μ lam) (hlam : 0 ≤ lam) (q : ι → Option (Fin n))
    (flip : ι → ι) (hflip : Function.Involutive flip) (hq : ∀ s, q (flip s) = q s)
    (A : QueryAlgorithm n ι) (ho : A.oracle = xorOracle q flip) (t : Nat) :
    advW A Γ δ t - advW A Γ δ (t + 1) ≤ 2 * lam * ∑ x, δ x ^ 2 := by
  let d : Asg n → ι → ℂ := fun x s => A.state x t s - A.state x t (flip s)
  have hflip_sum : ∀ (i : Fin n) (g : ι → ℝ), ∑ s ∈ qF q i, g (flip s) = ∑ s ∈ qF q i, g s := fun i g =>
    Finset.sum_bij (fun s _ => flip s) (fun s hs => fFMi ⟨fMU, by rw [hq s]; exact (fFMe hs).2⟩)
      (fun _ _ _ _ hab => hflip.injective hab)
      (fun s hs => ⟨flip s, fFMi ⟨fMU, by rw [hq s]; exact (fFMe hs).2⟩, hflip s⟩) (fun _ _ => rfl)
  have h12_4 : (1 / 2 : ℝ) * 4 = 2 := by rw [one_div_mul_eq_div, div_eq_iff rP2.ne']; exact_mod_cast (rfl : 4 = 2 * 2)
  refine awFilt h hlam A q (1 / 2) 4 (rOneDivNN 2) (by exact_mod_cast (by decide : 0 ≤ 4)) h12_4 d t (fun x y => ?_)
    (fun i x => ?_)
  · rw [stSucc, ← sum_sub_distrib, ho]
    have hsplit : (∑ s : ι, (sIp A t x y s - (star ((xorOracle q flip x).mulVec (A.state x t) s) *
          (xorOracle q flip y).mulVec (A.state y t) s).re)) = ∑ i : Fin n, ∑ s ∈ qF q i, (sIp A t x y s -
        (star ((xorOracle q flip x).mulVec (A.state x t) s) * (xorOracle q flip y).mulVec (A.state y t) s).re) := by
      rw [← sOptS q]; exact fSC fun s _ => by
        cases hqs : q s <;> [(rw [xMvApp q flip hflip hq, xMvApp q flip hflip hq]; simp [queryBit, hqs]); rfl]
    rw [hsplit, mul_sum]; refine fSC fun i _ => ?_
    have hphi : ∀ z : Asg n, ∀ s ∈ qF q i,
        (xorOracle q flip z).mulVec (A.state z t) s = if z i then A.state z t (flip s) else A.state z t s :=
      fun z s hs => by rw [xMvApp q flip hflip hq]; simp only [queryBit, (fFMe hs).2]; exact apply_ite _ _ _ _
    rw [fSC fun s hs => by rw [hphi x s hs, hphi y s hs]]; have heq1 := hflip_sum i fun s => sIp A t x y s
    have heq2 := hflip_sum i fun s => (star (A.state x t (flip s)) * A.state y t s).re
    rw [show (fun s => (star (A.state x t (flip (flip s))) * A.state y t (flip s)).re) =
      fun s => (star (A.state x t s) * A.state y t (flip s)).re from funext fun s => by rw [hflip s]] at heq2
    have hsub : ∀ s : ι, (star (d x s) * d y s).re = sIp A t x y s + (star (A.state x t (flip s)) *
        A.state y t (flip s)).re - (star (A.state x t (flip s)) * A.state y t s).re - (star (A.state x t s) *
          A.state y t (flip s)).re := fun s => by
      dsimp only [d, sIp]; rw [star_sub, sub_mul, mul_sub, mul_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re]
      simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]; congr 1; rw [add_comm (-(star (A.state x t (flip s)) *
        A.state y t s).re), add_left_comm (-(star (A.state x t s) * A.state y t (flip s)).re)
        (star (A.state x t (flip s)) * A.state y t (flip s)).re, add_comm (-(star (A.state x t s) * _).re)]
    have hd_sum : ∑ s ∈ qF q i, (star (d x s) * d y s).re =
        2 * (∑ s ∈ qF q i, sIp A t x y s - ∑ s ∈ qF q i, (star (A.state x t (flip s)) * A.state y t s).re) := by
      simp_rw [hsub, sum_sub_distrib, sum_add_distrib]; rw [heq1, heq2, ← two_mul, sub_sub, ← two_mul, ← mul_sub]
    have h12_2 : ∀ u : ℝ, (1 / 2 : ℝ) * (2 * u) = u := fun u => by
      rw [← mul_assoc, one_div_mul_eq_div, div_self rP2.ne', one_mul]
    cases x i <;> cases y i <;> simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false,
      not_false_eq_true, mul_zero, sub_self, sum_const_zero, sum_sub_distrib, Bool.true_eq_false] at *
    <;> [(rw [heq2, hd_sum, h12_2]); (rw [hd_sum, h12_2]); rw [heq1, sub_self]]
  · have hpt : ∀ s : ι, cN2 (d x s) ≤ 2 * (cN2 (A.state x t s) + cN2 (A.state x t (flip s))) := fun s => by
      dsimp only [d, cN2]; simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, ← sq]; exact (add_le_add
        (rSqSubLe _ _) (rSqSubLe _ _)).trans_eq (by rw [← mul_add, add_add_add_comm])
    exact ((fSLS fun s _ => hpt s).trans_eq (by rw [← mul_sum, sum_add_distrib])).trans_eq (by
      rw [hflip_sum i fun s => cN2 (A.state x t s), ← two_mul, ← mul_assoc,
        show (2 : ℝ) * 2 = ((2 * 2 : Nat) : ℝ) from (Nat.cast_mul 2 2).symm]; rfl)
private theorem acStep {f : Asg n → Bool} {Γ : Asg n → Asg n → ℝ}
    {δ : Asg n → ℝ} {μ lam : ℝ} (h : AdvCert f Γ δ μ lam) (hUpper : QuadBound Γ μ) (hlam : 0 ≤ lam)
    (A : QueryAlgorithm n ι) (hstep : ∀ t : Nat, advW A Γ δ t - advW A Γ δ (t + 1) ≤ 2 * lam * ∑ x, δ x ^ 2)
    {acc : Finset ι} (hacc : A.ComputesBoundedError acc f) : μ ≤ 36 * lam * A.T := by
  have htel : ∀ t : Nat, advW A Γ δ 0 - advW A Γ δ t ≤ t * (2 * lam * ∑ x, δ x ^ 2) := fun t => by
    induction t with | zero => simp | succ t ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← sub_add_sub_cancel (advW A Γ δ 0) (advW A Γ δ t) (advW A Γ δ (t + 1))]
      exact add_le_add ih (hstep t)
  have h1m : (1 - 2546 / 2700 : ℝ) = 77 / 1350 := by
    have h27 : (2700 : ℝ) ≠ 0 := by exact_mod_cast (by decide : 2700 ≠ 0)
    rw [← div_self h27, ← sub_div, div_eq_div_iff h27 (by exact_mod_cast (by decide : 1350 ≠ 0)), (eq_sub_of_add_eq
      (by exact_mod_cast (rfl : 154 + 2546 = 2700) : (154 : ℝ) + 2546 = 2700)).symm]
    exact_mod_cast (by decide : 154 * 1350 = 77 * 2700)
  have hdiff : (77 / 1350 : ℝ) * (μ * ∑ x, δ x ^ 2) ≤ (A.T : ℝ) * (2 * lam * ∑ x, δ x ^ 2) := by
    rw [← h1m, sub_mul, one_mul]; exact (sub_le_sub (awZ h A) (awFin h hUpper A hacc)).trans (htel A.T)
  have hdiv : (77 / 1350 : ℝ) * μ ≤ (A.T : ℝ) * (2 * lam) := by
    rw [← mul_assoc (77 / 1350 : ℝ) μ, ← mul_assoc (A.T : ℝ) (2 * lam)] at hdiff
    exact le_of_mul_le_mul_right hdiff h.pos
  have hr : (A.T : ℝ) * (2 * lam) ≤ (77 / 1350 : ℝ) * (36 * lam * A.T) := by
    rw [← mul_assoc (A.T : ℝ) 2 lam, mul_comm (A.T : ℝ) 2, mul_assoc 2 (A.T : ℝ) lam,
      mul_assoc (36 : ℝ) lam (A.T : ℝ), ← mul_assoc (77 / 1350 : ℝ) 36 (lam * A.T), mul_comm lam (A.T : ℝ)]
    exact mlNnR (by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast (by decide : 0 < 1350) : (0 : ℝ) < 1350)]
      exact_mod_cast (by decide : 2 * 1350 ≤ 77 * 36)) (mul_nonneg (rNatNN A.T) hlam)
  exact le_of_mul_le_mul_left (hdiv.trans hr)
    (div_pos (by exact_mod_cast (by decide : 0 < 77)) (by exact_mod_cast (by decide : 0 < 1350)))
end
end
/-- Unconditional adversary lower bound for bounded-error quantum query algorithms with a phase oracle
(Ambainis '02 / HLS '07): `μ <= 36 * lam * T` given an `AdvCert` and quadratic norm bound `QuadBound Γ μ`. -/
theorem advCert_le_phaseOracle_Q2 {n : Nat} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Assignment n → Bool} {Γ : Assignment n → Assignment n → ℝ} {δ : Assignment n → ℝ}
    {μ lam : ℝ} (h : AdvCert f Γ δ μ lam) (hUpper : QuadBound Γ μ) (hlam : 0 ≤ lam)
    (q : ι → Option (Fin n)) (A : QueryAlgorithm n ι) (hq : A.oracle = phaseOracle q)
    {acc : Finset ι} (hacc : A.ComputesBoundedError acc f) : μ ≤ 36 * lam * A.T :=
  acStep h hUpper hlam A (awPh h hlam q A hq) hacc
/-- Unconditional adversary lower bound for bounded-error quantum query algorithms with an XOR bit oracle:
`μ <= 36 * lam * T` given an `AdvCert` and quadratic norm bound `QuadBound Γ μ`. -/
theorem advCert_le_xorOracle_Q2 {n : Nat} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Assignment n → Bool} {Γ : Assignment n → Assignment n → ℝ} {δ : Assignment n → ℝ}
    {μ lam : ℝ} (h : AdvCert f Γ δ μ lam) (hUpper : QuadBound Γ μ) (hlam : 0 ≤ lam)
    (q : ι → Option (Fin n)) (flip : ι → ι) (hflip : Function.Involutive flip)
    (hq : ∀ s, q (flip s) = q s) (A : QueryAlgorithm n ι) (ho : A.oracle = xorOracle q flip)
    {acc : Finset ι} (hacc : A.ComputesBoundedError acc f) : μ ≤ 36 * lam * A.T :=
  acStep h hUpper hlam A (awXor h hlam q flip hflip hq A ho) hacc
private abbrev qOr := PNP.QuantumSpanProgramDualityCore.orFn
private abbrev zIn := zeroInput
private abbrev uIn {n : Nat} := @unitInput n
private theorem oaQEq (n : Nat) (z : Asg n → ℝ) :
    (∑ x : Asg n, ∑ y : Asg n, z x * orAdv n x y * z y) = 2 * z (zIn n) * ∑ j : Fin n, z (uIn j) := by
  have hpair : ∀ x y : Asg n, z x * orAdv n x y * z y = ∑ j : Fin n,
      (z x * (if x = zIn n then 1 else 0) * ((if y = uIn j then 1 else 0) * z y) +
       z x * (if x = uIn j then 1 else 0) * ((if y = zIn n then 1 else 0) * z y)) := fun x y => by
    rw [orAdv, mul_sum, sum_mul]; exact fSC fun j _ => by
      rw [mul_add, add_mul]; exact congrArg₂ (· + ·)
        (by dsimp only [zIn, uIn]; rw [← mul_assoc (z x), mul_assoc (z x * _)]; congr)
        (by dsimp only [zIn, uIn]; rw [← mul_assoc (z x), mul_assoc (z x * _)]; congr)
  simp_rw [hpair]; rw [fSC fun x _ => sum_comm, sum_comm]
  simp only [sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, sum_ite_eq', fMU, ↓reduceIte]
  rw [← mul_sum, ← sum_mul, mul_comm (∑ j : Fin n, z (uIn j)), ← two_mul, mul_assoc]
private theorem oaQB (n : Nat) : QuadBound (orAdv n) (Real.sqrt n) := fun z => by
  rw [oaQEq]; let s2 := Real.sqrt (∑ j : Fin n, z (uIn j) ^ 2)
  have hcs : ∑ j : Fin n, |z (uIn j)| ≤ Real.sqrt n * s2 := by
    simpa [s2] using Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n)) (fun _ => (1 : ℝ)) fun j =>
      |z (uIn j)|
  have habs : 2 * z (zIn n) * ∑ j : Fin n, z (uIn j) ≤ 2 * |z (zIn n)| * (Real.sqrt n * s2) :=
    ((mul_assoc 2 (z (zIn n)) _ ▸ mlNnL (le_abs_self _) (rNatNN 2))).trans (by
      rw [abs_mul, ← mul_assoc]
      exact mlNnL ((abs_sum_le_sum_abs _ _).trans hcs) (mul_nonneg (rNatNN 2) (abs_nonneg _)))
  have ham : 2 * |z (zIn n)| * s2 ≤ z (zIn n) ^ 2 + ∑ j : Fin n, z (uIn j) ^ 2 :=
    (rTwoMulLeSqSum |z (zIn n)| s2).trans_eq (by
      rw [sq_abs, Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) fun (j : Fin n) _ => sq_nonneg (z (uIn j)))])
  have hsub : z (zIn n) ^ 2 + ∑ j : Fin n, z (uIn j) ^ 2 ≤ ∑ x : Fin n → Bool, z x ^ 2 := by
    let U := Finset.univ.image (uIn (n := n))
    have h0_not : zIn n ∉ U := (by simp only [U, mem_image, fMU, true_and, not_exists]; exact unitInput_ne_zero)
    have hinj : Function.Injective (uIn (n := n)) := fun a b hab => by
      have := congrFun hab a; simp [uIn, unitInput] at this; by_contra hne; exact absurd this (by simp [hne])
    have hs : z (zIn n) ^ 2 + ∑ j : Fin n, z (uIn j) ^ 2 = ∑ x ∈ insert (zIn n) U, z x ^ 2 := by
      rw [sum_insert h0_not, sum_image fun a _ b _ h => hinj h]
    exact hs.symm ▸ sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  exact (habs.trans_eq (mul_left_comm (2 * |z (zIn n)|) (Real.sqrt n) s2)).trans
    ((mlNnL ham (Real.sqrt_nonneg _)).trans (mlNnL hsub (Real.sqrt_nonneg _)))
private theorem oaCert (n : Nat) (hn : 0 < n) : AdvCert (qOr n) (orAdv n) (orDelta n) (Real.sqrt n) 1 := by
  let U := Finset.univ.image (uIn (n := n)); refine ⟨fun x y _ => sum_eq_zero fun j _ => ?_, ?_, ?_, ?_⟩
  · have h0 : qOr n (zIn n) = false := by simp [qOr, PNP.QuantumSpanProgramDualityCore.orFn, zIn, zeroInput]
    have hu : qOr n (uIn j) = true := by
      simp only [qOr, PNP.QuantumSpanProgramDualityCore.orFn, decide_eq_true_eq]; exact ⟨j, by simp [uIn, unitInput]⟩
    by_cases hx0 : x = zIn n <;> by_cases hy0 : y = zIn n <;> by_cases hyu : y = uIn j <;> by_cases hxu : x = uIn j <;>
      simp_all
  · intro i z; have hne : zIn n ≠ uIn i := (unitInput_ne_zero i).symm
    have hl : (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, z x * filterMat (orAdv n) i x y * z y) =
        2 * z (zIn n) * z (uIn i) := by
      simp only [filterMat_orAdv, mul_add, add_mul, sum_add_distrib, sum_ite_eq', fMU, ↓reduceIte, ite_mul, mul_ite,
        zero_mul, mul_one, mul_zero]; rw [mul_comm (z (uIn i)) (z (zIn n)), ← two_mul, mul_assoc]
    have hpair :=
      sum_le_sum_of_subset_of_nonneg (f := fun x => z x ^ 2) (subset_univ {zIn n, uIn i}) fun _ _ _ => sq_nonneg _
    rw [sum_pair hne] at hpair; rw [hl, one_mul]; exact (rTwoMulLeSqSum (z (zIn n)) (z (uIn i))).trans hpair
  · have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (rNatNN n)
    have h0S : zIn n ∉ U := by simp only [U, mem_image, fMU, true_and, not_exists]; exact unitInput_ne_zero
    have hδsq : ∀ x, orDelta n x ^ 2 = (if x = zIn n then (n : ℝ) else 0) + (if x ∈ U then 1 else 0) := fun x => by
      dsimp only [orDelta]; by_cases hx : x = zIn n; · subst hx; simp [h0S, hsq]
      · by_cases hxi : x ∈ U
        · simp only [hx, ↓reduceIte, zero_add, hxi]; obtain ⟨j, _, rfl⟩ := mem_image.mp hxi; simp
        · simp [hx, hxi]; intro j h; exact hxi (mem_image.mpr ⟨j, fMU, h⟩)
    have hnorm : ∑ x, orDelta n x ^ 2 ≤ 2 * n := by
      simp_rw [hδsq]; rw [sum_add_distrib, sum_ite_eq' Finset.univ (zIn n)]; simp only [fMU, ↓reduceIte, sum_boole]
      have hcard : ((Finset.univ.filter fun x => x ∈ U).card : ℝ) ≤ n := by
        rw [filter_mem_eq_inter, univ_inter]; exact_mod_cast (card_image_le).trans (by simp)
      exact (add_le_add_right hcard _).trans_eq (two_mul (n : ℝ)).symm
    rw [oaQEq n (orDelta n)]; simp_rw [show ∀ j, orDelta n (uIn j) = 1 from fun j => by
      simp [orDelta, zIn, uIn, unitInput_ne_zero], show orDelta n (zIn n) = Real.sqrt n by simp [orDelta, zIn]]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact (mlNnL hnorm (Real.sqrt_nonneg _)).trans_eq (by rw [mul_left_comm (Real.sqrt n) 2 (n : ℝ), ← mul_assoc])
  · exact (rNatPos hn).trans_le ((show orDelta n (zIn n) ^ 2 = n by simp [orDelta, zIn, Real.sq_sqrt (rNatNN n)]) ▸
      single_le_sum (f := fun x => orDelta n x ^ 2) (fun _ _ => sq_nonneg _) fMU)
/-- Unconditional `Omega(sqrt n)` phase-oracle quantum query lower bound for `orFn n`. -/
theorem orFn_Q2_phase_lb {n : Nat} {ι : Type*} [Fintype ι] [DecidableEq ι] (hn : 0 < n)
    (q : ι → Option (Fin n)) (A : QueryAlgorithm n ι) (hq : A.oracle = phaseOracle q)
    {acc : Finset ι} (hacc : A.ComputesBoundedError acc (PNP.QuantumSpanProgramDualityCore.orFn n)) :
    Real.sqrt n ≤ 36 * A.T := by simpa using advCert_le_phaseOracle_Q2 (oaCert n hn) (oaQB n) zero_le_one q A hq hacc
/-- Unconditional `Omega(sqrt n)` XOR-oracle quantum query lower bound for `orFn n`. -/
theorem orFn_Q2_xor_lb {n : Nat} {ι : Type*} [Fintype ι] [DecidableEq ι] (hn : 0 < n)
    (q : ι → Option (Fin n)) (flip : ι → ι) (hflip : Function.Involutive flip) (hq : ∀ s, q (flip s) = q s)
    (A : QueryAlgorithm n ι) (ho : A.oracle = xorOracle q flip) {acc : Finset ι}
    (hacc : A.ComputesBoundedError acc (PNP.QuantumSpanProgramDualityCore.orFn n)) : Real.sqrt n ≤ 36 * A.T := by
  simpa using advCert_le_xorOracle_Q2 (oaCert n hn) (oaQB n) zero_le_one q flip hflip hq A ho hacc
noncomputable section
private def scPoly {N : Nat} (c : SC N Bool) (z : Asg N) : ℝ :=
  ∏ i ∈ c.fixed.toFinset, if c.assign i then bitVal ℝ (z i) else bitVal ℝ (!z i)
private theorem scDeg {N : Nat} (c : SC N Bool) : DegLe ℝ (scPoly c) c.fixed.length := by
  have hd : DegLe ℝ (fun z => ∏ i ∈ c.fixed.toFinset, if c.assign i then bitVal ℝ (z i) else bitVal ℝ (!z i))
      (∑ _i ∈ c.fixed.toFinset, 1) := DegLe.prod c.fixed.toFinset fun i _ => by
    by_cases h : c.assign i = true; · exact (degLe_bit i).congr (fun z => by simp [h])
    · have hf := Bool.eq_false_iff.mpr h; exact (degLe_not_bit i).congr (fun z => by simp [hf])
  rwa [show ∑ _i ∈ c.fixed.toFinset, (1 : Nat) = c.fixed.length by simp [toFinset_card_of_nodup c.fixed_nodup]] at hd
private theorem scEval {N : Nat} (c : SC N Bool) (z : Asg N) : scPoly c z = if c.mem z then 1 else 0 := by
  by_cases hm : c.mem z = true
  · simp only [hm, ↓reduceIte, scPoly]; refine prod_eq_one fun i hi => ?_
    have hzi : z i = c.assign i := by simpa using mAlle hm i (mem_toFinset.mp hi)
    cases hc : c.assign i <;> simp [hzi, hc]
  · simp only [hm, scPoly]; obtain ⟨i, hi, hne⟩ : ∃ i ∈ c.fixed, z i ≠ c.assign i := by
      by_contra hno; push Not at hno; exact hm (mAlli fun i hi => by simp [hno i hi])
    refine prod_eq_zero (mem_toFinset.mpr hi) ?_; cases hc : c.assign i <;> cases hz : z i <;> simp_all
private theorem slDeg {N w : Nat} (L : List (SC N Bool)) (hw : ∀ c ∈ L, c.fixed.length ≤ w) :
    DegLe ℝ (fun z => (L.map fun c => scPoly c z).sum) w := by
  induction L with | nil => exact (degLe_zero_fun w).congr (fun _ => by simp) | cons c cs ih =>
    simp only [map_cons, sum_cons]
    exact ((scDeg c).mono_deg (hw c mCS)).add (ih fun c' hc' => hw c' (mem_cons_of_mem _ hc'))
private theorem slEval {N : Nat} (L : List (SC N Bool)) (z : Asg N) :
    (L.map fun c => scPoly c z).sum = ((L.filter fun c => c.mem z).length : ℝ) := by
  induction L with | nil => simp | cons c cs ih =>
    rw [map_cons, sum_cons, filter_cons, scEval c z, ih]; cases c.mem z <;> simp [length_cons, add_comm]
end
/-- Unconditional `approxDeg f <= w` upper bound for any width-`w` unambiguous `1`-certificate subcube
partition `UnambigSubcubePartition f true` (extending BBCMW '01). -/
theorem unambigPartition_approxDeg_le {N w : Nat} {f : Assignment N → Bool}
    (U : UnambigSubcubePartition f true) (hw : ∀ c ∈ U.cubes, c.fixed.length ≤ w) : approxDeg f ≤ w := by
  refine (approxDeg_le_exactDeg f).trans (exactDeg_le ((slDeg U.cubes hw).congr fun z => by
    rw [slEval]; cases hf : f z
    · have hnil : U.cubes.filter (fun c => c.mem z) = [] := filter_eq_nil_iff.mpr fun c hc => by
        by_contra hm; have := U.mono c hc z (Bool.eq_true_of_not_eq_false (by simpa using hm))
        rw [hf] at this; cases this
      rw [hnil]; simp [bitVal]
    · obtain ⟨c0, hc0, hm0⟩ := U.covers z hf; obtain ⟨i0, hi0, rfl⟩ := mem_iff_getElem.mp hc0
      rw [cubes_filter_length_eq_one z U.cubes i0 hi0 hm0 (U.disjoint · · · · · z)]; simp [bitVal]))
/-- Unconditional `approxDeg f <= w` upper bound for any width-`w` unambiguous two-sided subcube
partition `SubcubePartition f` (`UC <= approxDeg` converse bridge). -/
theorem subcubePartition_approxDeg_le {N w : Nat} {f : Assignment N → Bool}
    (Q : SubcubePartition f) (hw : ∀ c ∈ Q.cubes, c.fixed.length ≤ w) : approxDeg f ≤ w := by
  refine (approxDeg_le_exactDeg f).trans (exactDeg_le
    ((slDeg (Q.cubes.filter fun c => c.val) (fun c hc => hw c (mFle hc).1)).congr fun z => by
      rw [slEval, filter_comm]; have h1 := Q.unique z
      obtain ⟨c0, hmem0⟩ := length_pos_iff_exists_mem.mp (by rw [h1]; decide)
      obtain ⟨hc0_Q, hc0_mem⟩ := mFle hmem0; have hmem_bool : c0.mem z = true := by simpa using hc0_mem
      have huniq_list : Q.cubes.filter (fun c => c.mem z) = [c0] := by
        obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1; rw [ha, mem_singleton] at hmem0; rw [ha, ← hmem0]
      rw [huniq_list]; have hval : c0.val = f z := (Q.monochromatic c0 hc0_Q z hmem_bool).symm
      cases hf : f z <;> simp [hval, hf, bitVal]))
end
/-- Conditional separation bundle encapsulating AKK '16 Theorem 2 (`Q(f) = Omega~(UC(f)^{3/2})`,
`Q(f) = Omega~(U^1(f)^2)`) and its query-to-communication lifted counterparts via cheat-sheets / GKPW. -/
structure AKKQuantumSeparationAssumptions where
  qccCost : ∀ {X Y : Type} [Fintype X] [Fintype Y], (X → Y → Bool) → Nat
  uc_three_halves_sep : ∀ (C a b : Nat), 0 < b → 2 * a < 3 * b →
    ∃ (N : Nat) (f : Assignment N → Bool) (P : SubcubePartition f),
      ∀ (w T : Nat), (∀ c ∈ P.cubes, c.fixed.length ≤ w) → Q2Le f T → (C * (Nat.log 2 P.cubes.length + 1)) ^ a < T ^ b
  u1_quadratic_sep : ∀ (C a b : Nat), 0 < b → a < 2 * b →
    ∃ (N : Nat) (f : Assignment N → Bool) (U : UnambigSubcubePartition f true),
      ∀ (T : Nat), Q2Le f T → (C * (Nat.log 2 U.cubes.length + 1)) ^ a < T ^ b
  uc_three_halves_cc_sep : ∀ (C a b : Nat), 0 < b → 2 * a < 3 * b →
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (F : X → Y → Bool) (R : MonoRectPartition F),
      (C * (Nat.log 2 R.size + 1)) ^ a < qccCost F ^ b
  u1_quadratic_cc_sep : ∀ (C a b : Nat), 0 < b → a < 2 * b →
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (F : X → Y → Bool) (U : UnambigRectPartition F true),
      (C * (Nat.log 2 U.size + 1)) ^ a < qccCost F ^ b
/-- Conditional AKK '16 `Omega~(chi_sub^{3/2})` quantum separation wrapper in both query and communication models. -/
theorem akk16_quantum_uc_three_halves_sep (hAssump : AKKQuantumSeparationAssumptions)
    (C a b : Nat) (hb : 0 < b) (hab : 2 * a < 3 * b) :
    (∃ (N : Nat) (f : Assignment N → Bool) (P : SubcubePartition f), ∀ (w T : Nat),
    (∀ c ∈ P.cubes, c.fixed.length ≤ w) → Q2Le f T → (C * (Nat.log 2 P.cubes.length + 1)) ^ a < T ^ b) ∧
    (∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (F : X → Y → Bool) (R : MonoRectPartition F),
    (C * (Nat.log 2 R.size + 1)) ^ a < hAssump.qccCost F ^ b) :=
  ⟨hAssump.uc_three_halves_sep C a b hb hab, hAssump.uc_three_halves_cc_sep C a b hb hab⟩
/-- Conditional AKK '16 `Omega~((U^1)^2)` quantum separation wrapper in both query and communication models. -/
theorem akk16_quantum_u1_quadratic_sep (hAssump : AKKQuantumSeparationAssumptions)
    (C a b : Nat) (hb : 0 < b) (hab : a < 2 * b) :
    (∃ (N : Nat) (f : Assignment N → Bool) (U : UnambigSubcubePartition f true),
    ∀ (T : Nat), Q2Le f T → (C * (Nat.log 2 U.cubes.length + 1)) ^ a < T ^ b) ∧
    (∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (F : X → Y → Bool) (U : UnambigRectPartition F true),
    (C * (Nat.log 2 U.size + 1)) ^ a < hAssump.qccCost F ^ b) :=
  ⟨hAssump.u1_quadratic_sep C a b hb hab, hAssump.u1_quadratic_cc_sep C a b hb hab⟩
end PNP.AKKPartitionQuadraticSeparationCore
