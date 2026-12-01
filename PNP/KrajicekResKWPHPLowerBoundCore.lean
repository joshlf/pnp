/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license; see LICENSE for details.
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import PNP.WeakPigeonholeCompositionCore
import PNP.ResKSwitchingCore
import PNP.ResKSwitchingAndSeparations
import PNP.AC0FregePHPLowerBound
import PNP.KrajicekResKWPHPExpanderCore

/-!
# Krajíček Fixed-`k` `Res(k)` Exponential Lower Bound on Weak Pigeonhole Principles

This core module proves Krajíček's (*J. Symbolic Logic* 66(3):1022–1030, 2001) exponential
lower bound for fixed-constant `k`-DNF Resolution `Res(k)` refuting the weak pigeonhole principle
`wphpSurplusCNF (2 * n) n` (and monotonically `wphpSurplusCNF m n` for `n + 1 ≤ m ≤ 2 * n`),
yielding `2 ^ (natRoot 2 n) < π.symbolSize` for all sufficiently large `n`.

Constructive attribution to external Lean 4 prior art: we build cleanly alongside
`cslib-community/cslib-frontier` (`CslibFrontier/Logics/Propositional/Pigeonhole/Variants.lean`
and `Algebraic/FunctionalPigeonhole.lean`) and `open-goat/pequalnp-proofs`
(`ProofComplexity/Helpers/WeakPhpBase.lean` and `SmallPhpLin.lean`), which formalize propositional
and algebraic `PHP` variants; our contribution here builds upon `SparseWPHPGraph n` to establish:
1. Hole-product restriction space `(H1), (H2)` expansion and multi-round `k`-DNF switching;
2. Constructive Hall's Marriage Theorem and `MeasurePseudoReductionOp` width lower bound `n / 96`;
3. Injectivity-modulo decision-tree to `DAGRes` width reduction (`wphp_injDt_height_to_dagRes_width`);
4. The unconditional fixed-`k` `Res(k)` exponential lower bound `krajicek_resK_wphp_lower_bound_core`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KrajicekResKWPHPLowerBound

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.ResKCoreAndHierarchy
open PNP.ParallelKtAndWeakProofBarrier
open PNP.ResKSwitchingCore hiding countTrue sumMap
open PNP.WeakPigeonholeComposition
open PNP.BussPudlakLiarGame
open PNP.AC0FregePHPLowerBound
open PNP.KrajicekResKWPHPExpanderCore

/-! ## Section 1: Hole-Product Restriction Space, `(H1)/(H2)` Expansion, & Block-Disjoint Fubini -/

/-- Hole choice cardinality `Q₀ := 8192 * (ceilLog2 n) ^ 2 * krD n`. -/
def krQ0 (n : Nat) : Nat :=
  8192 * (ceilLog2 n) ^ 2 * krD n

/-- List of pigeon neighbors of hole `j : Fin n` in `G : SparseWPHPGraph n`. -/
def holeNbrs {n : Nat} (G : SparseWPHPGraph n) (j : Fin n) : List (Fin (2 * n)) :=
  (List.finRange (2 * n)).filter (fun p => G.adj p j)

/-- Hole neighbor lists are duplicate-free. -/
theorem holeNbrs_nodup {n : Nat} (G : SparseWPHPGraph n) (j : Fin n) :
    (holeNbrs G j).Nodup :=
  List.Nodup.filter _ (List.nodup_finRange (2 * n))

/-- Membership in `holeNbrs G j` characterizes `G.adj p j = true`. -/
theorem mem_holeNbrs_iff {n : Nat} (G : SparseWPHPGraph n) (j : Fin n) (p : Fin (2 * n)) :
    p ∈ holeNbrs G j ↔ G.adj p j = true := by
  dsimp only [holeNbrs]
  simp [List.mem_filter]

/-- Per-hole outcome list of length `krQ0 n`: matched neighbors `some p` padded with `none`. -/
def holeOpts (n : Nat) (G : SparseWPHPGraph n) (j : Fin n) : List (Option (Fin (2 * n))) :=
  (holeNbrs G j).map some ++ List.replicate (krQ0 n - (holeNbrs G j).length) none

/-- Every `holeOpts n G j` list has length `krQ0 n` for `2 ^ 20 ≤ n`. -/
theorem holeOpts_length {n : Nat} (hn : 2 ^ 20 ≤ n) (G : SparseWPHPGraph n) (j : Fin n) :
    (holeOpts n G j).length = krQ0 n := by
  have hR20 : 20 ≤ ceilLog2 n := by
    have h := ceilLog2_mono (2 ^ 20) n hn
    rwa [ceilLog2_two_pow] at h
  have hdeg := G.holeDeg_le j
  have hle : (holeNbrs G j).length ≤ krQ0 n := by
    dsimp only [krQ0, holeNbrs]
    have h400 : 400 ≤ (ceilLog2 n) ^ 2 := by nlinarith
    have h18 : 18 * krD n ≤ 8192 * (ceilLog2 n) ^ 2 * krD n :=
      Nat.mul_le_mul_right (krD n) (by omega)
    exact Nat.le_trans hdeg h18
  dsimp only [holeOpts]
  rw [List.length_append, List.length_map, List.length_replicate]
  omega

/-- Product space of all hole outcomes `u : List (Option (Fin (2 * n)))` of length `n`. -/
def holeSpace (n : Nat) (G : SparseWPHPGraph n) : List (List (Option (Fin (2 * n)))) :=
  prodLists ((List.finRange n).map (holeOpts n G))

/-- Total number of outcomes in `holeSpace n G` equals `(krQ0 n) ^ n`. -/
theorem holeSpace_length {n : Nat} (hn : 2 ^ 20 ≤ n) (G : SparseWPHPGraph n) :
    (holeSpace n G).length = (krQ0 n) ^ n := by
  dsimp only [holeSpace]
  rw [prodLists_length]
  have hlen : ∀ (js : List (Fin n)),
      krProdNat List.length (js.map (holeOpts n G)) = (krQ0 n) ^ js.length := by
    intro js
    induction js with
    | nil => simp [krProdNat]
    | cons j js ih =>
        rw [List.map_cons]
        dsimp only [krProdNat]
        rw [holeOpts_length hn G j, ih, List.length_cons, Nat.pow_succ, Nat.mul_comm]
  rw [hlen, List.length_finRange]

/-- Partial restriction induced on `2 * n * n` variables by graph `G` and hole outcomes `u`. -/
def holeRes (n : Nat) (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (u : List (Option (Fin (2 * n)))) : PartialRes (2 * n * n) :=
  fun v =>
    let p := decodeWphpPigeon hn0 v
    let j := decodeWphpHole hn0 v
    if !G.adj p j then some false
    else match u[j.val]? with
      | some (some p') => if p = p' then some true else some false
      | some none => none
      | none => none

/-- Open (unmatched) holes `H(u)` under hole-product outcome `u`. -/
def openHoles (n : Nat) (u : List (Option (Fin (2 * n)))) : List (Fin n) :=
  (List.finRange n).filter (fun j => u[j.val]? == some none)

/-- Active pigeons `P_active(u)` not matched in any hole under `u`. -/
def activePigeons (n : Nat) (u : List (Option (Fin (2 * n)))) : List (Fin (2 * n)) :=
  (List.finRange (2 * n)).filter (fun p => !(u.any fun o => o == some p))

/-- Non-edge pairs `(p, j)` are fixed to `some false` by `holeRes`. -/
theorem holeRes_of_nadj {n : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (u : List (Option (Fin (2 * n)))) (p : Fin (2 * n)) (j : Fin n) (h : G.adj p j = false) :
    holeRes n hn0 G u (wphpVar (2 * n) n p j) = some false := by
  dsimp only [holeRes]
  rw [decodeWphpPigeon_wphpVar, decodeWphpHole_wphpVar, h]
  rfl

/-- Evaluation formula for `holeRes` on graph edges `G.adj p j = true`. -/
theorem holeRes_of_adj {n : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (u : List (Option (Fin (2 * n)))) (p : Fin (2 * n)) (j : Fin n) (h : G.adj p j = true) :
    holeRes n hn0 G u (wphpVar (2 * n) n p j) =
      match u[j.val]? with
      | some (some p') => if p = p' then some true else some false
      | some none => none
      | none => none := by
  dsimp only [holeRes]
  rw [decodeWphpPigeon_wphpVar, decodeWphpHole_wphpVar, h]
  rfl

/-- Unset variables under `holeRes` are exactly graph edges into open holes `openHoles n u`. -/
theorem holeRes_none_iff_open {n : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n)
    {u : List (Option (Fin (2 * n)))} (hulen : u.length = n)
    {v : Fin (2 * n * n)} :
    holeRes n hn0 G u v = none ↔
      G.adj (decodeWphpPigeon hn0 v) (decodeWphpHole hn0 v) = true ∧
      decodeWphpHole hn0 v ∈ openHoles n u := by
  dsimp only [holeRes, openHoles]
  set p := decodeWphpPigeon hn0 v
  set j := decodeWphpHole hn0 v
  have hj_lt : j.val < u.length := hulen.symm ▸ j.isLt
  cases hadj : G.adj p j with
  | false => simp
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, List.mem_filter,
        List.mem_finRange, true_and]
      cases hu : u[j.val]? with
      | none =>
          have := List.getElem?_eq_none_iff.mp hu
          omega
      | some o =>
          cases o with
          | none => simp
          | some p' =>
              by_cases hp : p = p' <;> simp [hp]

private theorem holeSpace_isSome_count {n : Nat} (_hn : 2 ^ 20 ≤ n) (G : SparseWPHPGraph n)
    (j : Fin n) :
    krCountTrue (fun o : Option (Fin (2 * n)) => o.isSome) (holeOpts n G j) ≤ 18 * krD n := by
  dsimp only [holeOpts]
  rw [krCountTrue_append, krCountTrue_map]
  have h1 : krCountTrue (fun p : Fin (2 * n) => (some p).isSome) (holeNbrs G j) ≤ 18 * krD n :=
    Nat.le_trans (krCountTrue_le_length _ _) (G.holeDeg_le j)
  have h2 : krCountTrue (fun o : Option (Fin (2 * n)) => o.isSome)
      (List.replicate (krQ0 n - (holeNbrs G j).length) none) = 0 :=
    krCountTrue_eq_zero_of_all_false _ fun x hx => by
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx
      rfl
  omega

private theorem holeSpace_subset_count {n : Nat} (hn : 2 ^ 20 ≤ n) (G : SparseWPHPGraph n)
    (idxs : List Nat) (hnd : idxs.Nodup) (hlt : ∀ e ∈ idxs, e < n) :
    krCountTrue (fun u => idxs.all fun e => listIdxPred (fun _ o => o.isSome) u e)
      (holeSpace n G) ≤ (18 * krD n) ^ idxs.length * (krQ0 n) ^ (n - idxs.length) := by
  let Ls := (List.finRange n).map (holeOpts n G)
  have hLs_len : Ls.length = n := by dsimp only [Ls]; rw [List.length_map, List.length_finRange]
  let pFull : Nat → Option (Fin (2 * n)) → Bool := fun e o =>
    if memBool e idxs then o.isSome else true
  let boundFull : Nat → Nat := fun e =>
    if memBool e idxs then 18 * krD n else krQ0 n
  have hpred : ∀ u ∈ holeSpace n G,
      (idxs.all fun e => listIdxPred (fun _ o => o.isSome) u e) = true →
      ((List.range n).all fun e => listIdxPred (fun i o => pFull i o) u e) = true := by
    intro u hu hall
    obtain ⟨hulen, _⟩ := (mem_prodLists_simple (Lss := Ls)).mp hu
    rw [hLs_len] at hulen
    rw [List.all_eq_true] at hall ⊢
    intro e he
    have he_lt : e < n := List.mem_range.mp he
    have heu : e < u.length := hulen.symm ▸ he_lt
    let v := u[e]'heu
    have hv : u[e]? = some v := List.getElem?_eq_some_iff.mpr ⟨heu, rfl⟩
    dsimp only [listIdxPred]
    rw [hv]
    dsimp only [pFull]
    by_cases hm : memBool e idxs = true
    · have ha := hall e (kr_memBool_iff.mp hm)
      dsimp only [listIdxPred] at ha
      rw [hv] at ha
      simp [hm, ha]
    · simp [hm]
  have hcnt_sub := krCountTrue_mono (holeSpace n G) hpred
  have hprod_bound := krCountTrue_prodLists_indices Ls (fun e o => pFull e o) 0 boundFull
    (fun idx L hL => by
      have hidx_lt : idx < n := by
        by_contra hge
        have hnone : Ls[idx]? = none := List.getElem?_eq_none (by omega)
        rw [hnone] at hL; cases hL
      have hLeq : L = holeOpts n G ⟨idx, hidx_lt⟩ := by
        have hsome : Ls[idx]? = some (holeOpts n G ⟨idx, hidx_lt⟩) := by
          dsimp only [Ls]; simp [hidx_lt]
        rw [hsome] at hL; exact (Option.some.inj hL).symm
      subst hLeq
      rw [Nat.zero_add]
      dsimp only [pFull, boundFull]
      by_cases hm : memBool idx idxs = true
      · simpa [hm] using holeSpace_isSome_count hn G ⟨idx, hidx_lt⟩
      · simpa [hm, holeOpts_length hn G ⟨idx, hidx_lt⟩] using
          krCountTrue_le_length (fun _ : Option (Fin (2 * n)) => true)
            (holeOpts n G ⟨idx, hidx_lt⟩))
  simp only [hLs_len, Nat.zero_add] at hprod_bound
  have hprod_eq : ∀ (rs sub : List Nat), sub.Nodup → (∀ e ∈ sub, e ∈ rs) → rs.Nodup →
      krProdNat (fun e => if memBool e sub then 18 * krD n else krQ0 n) rs =
        (18 * krD n) ^ sub.length * (krQ0 n) ^ (rs.length - sub.length) := by
    intro rs
    induction rs with
    | nil =>
        intro sub _ hsub _
        cases sub with
        | nil => simp [krProdNat]
        | cons x _ => exact False.elim (List.not_mem_nil (hsub x List.mem_cons_self))
    | cons r rs ih =>
        intro sub hs_nd hsub hrs_nd
        obtain ⟨hr_nin, hrs_nd'⟩ := List.nodup_cons.mp hrs_nd
        have hperm : ∀ e ∈ rs,
            (if memBool e sub then 18 * krD n else krQ0 n) =
            (if memBool e (sub.erase r) then 18 * krD n else krQ0 n) := by
          intro e he
          have hne : e ≠ r := fun heq => hr_nin (heq ▸ he)
          by_cases hs : e ∈ sub
          · have h1 : memBool e sub = true := kr_memBool_iff.mpr hs
            have h2 : memBool e (sub.erase r) = true :=
              kr_memBool_iff.mpr ((List.mem_erase_of_ne hne).mpr hs)
            simp [h1, h2]
          · have h1 : memBool e sub = false := kr_memBool_false_iff.mpr hs
            have h2 : memBool e (sub.erase r) = false :=
              kr_memBool_false_iff.mpr (fun hm => hs (List.mem_of_mem_erase hm))
            simp [h1, h2]
        have hsub_erase : ∀ e ∈ sub.erase r, e ∈ rs := by
          intro e he
          have he_sub : e ∈ sub := List.mem_of_mem_erase he
          have hnot_mem : ∀ xs : List Nat, xs.Nodup → r ∉ xs.erase r := by
            intro xs hnd_xs hr_er
            induction xs with
            | nil => cases hr_er
            | cons z zs ihz =>
                obtain ⟨hz_nin, hzs_nd⟩ := List.nodup_cons.mp hnd_xs
                by_cases hzr : z = r
                · subst hzr; rw [List.erase_cons_head] at hr_er; exact hz_nin hr_er
                · rw [List.erase_cons_tail (by simp [hzr, Ne.symm hzr])] at hr_er
                  rcases List.mem_cons.mp hr_er with rfl | hzs_er
                  · exact hzr rfl
                  · exact ihz hzs_nd hzs_er
          have hne : e ≠ r := fun heq => hnot_mem sub hs_nd (heq ▸ he)
          rcases List.mem_cons.mp (hsub e he_sub) with rfl | hrs
          · exact False.elim (hne rfl)
          · exact hrs
        have hcongr : ∀ rs' : List Nat, (∀ e ∈ rs',
            (if memBool e sub then 18 * krD n else krQ0 n) =
            (if memBool e (sub.erase r) then 18 * krD n else krQ0 n)) →
            krProdNat (fun e => if memBool e sub then 18 * krD n else krQ0 n) rs' =
              krProdNat (fun e => if memBool e (sub.erase r) then 18 * krD n else krQ0 n) rs' := by
          intro rs' hp'
          induction rs' with
          | nil => rfl
          | cons a as iha =>
              dsimp only [krProdNat]
              rw [hp' a List.mem_cons_self, iha (fun e he => hp' e (List.mem_cons_of_mem _ he))]
        have hcongr_rs := hcongr rs hperm
        have hlen_sub : sub.length ≤ (r :: rs).length := hs_nd.length_le_of_subset hsub
        dsimp only [krProdNat]
        by_cases hr_sub : r ∈ sub
        · have hmr : memBool r sub = true := kr_memBool_iff.mpr hr_sub
          simp only [hmr, ↓reduceIte]
          have hih := ih (sub.erase r) (hs_nd.erase r) hsub_erase hrs_nd'
          have hlen_er : (sub.erase r).length = sub.length - 1 := List.length_erase_of_mem hr_sub
          have hpos : 1 ≤ sub.length := List.length_pos_of_ne_nil (List.ne_nil_of_mem hr_sub)
          rw [hcongr_rs, hih]
          dsimp only [List.length_cons]
          have hsub1 : (18 * krD n) * (18 * krD n) ^ (sub.erase r).length = (18 * krD n) ^ sub.length := by
            rw [hlen_er, ← Nat.pow_succ']
            congr 1; omega
          have hdiff : rs.length - (sub.erase r).length = rs.length + 1 - sub.length := by omega
          calc (18 * krD n) * ((18 * krD n) ^ (sub.erase r).length * (krQ0 n) ^ (rs.length - (sub.erase r).length))
              = ((18 * krD n) * (18 * krD n) ^ (sub.erase r).length) * (krQ0 n) ^ (rs.length + 1 - sub.length) := by
                rw [hdiff]; ring
            _ = (18 * krD n) ^ sub.length * (krQ0 n) ^ (rs.length + 1 - sub.length) := by rw [hsub1]
        · have hmr : memBool r sub = false := kr_memBool_false_iff.mpr hr_sub
          simp only [hmr, Bool.false_eq_true, ↓reduceIte]
          have her : sub.erase r = sub := List.erase_of_not_mem hr_sub
          rw [her] at hsub_erase hcongr_rs
          have hih := ih sub hs_nd hsub_erase hrs_nd'
          have hlen_rs : sub.length ≤ rs.length := hs_nd.length_le_of_subset hsub_erase
          rw [hcongr_rs, hih]
          dsimp only [List.length_cons]
          have hpow : (krQ0 n) * (krQ0 n) ^ (rs.length - sub.length) = (krQ0 n) ^ (rs.length + 1 - sub.length) := by
            have : rs.length + 1 - sub.length = (rs.length - sub.length) + 1 := by omega
            rw [this, Nat.pow_succ, Nat.mul_comm]
          calc (krQ0 n) * ((18 * krD n) ^ sub.length * (krQ0 n) ^ (rs.length - sub.length))
              = (18 * krD n) ^ sub.length * ((krQ0 n) * (krQ0 n) ^ (rs.length - sub.length)) := by ring
            _ = (18 * krD n) ^ sub.length * (krQ0 n) ^ (rs.length + 1 - sub.length) := by rw [hpow]
  have hsub_r : ∀ e ∈ idxs, e ∈ List.range n := fun e he => List.mem_range.mpr (hlt e he)
  have hpe := hprod_eq (List.range n) idxs hnd hsub_r List.nodup_range
  rw [List.length_range] at hpe
  dsimp only [holeSpace] at hcnt_sub ⊢
  dsimp only [pFull, boundFull] at hprod_bound
  rw [hpe] at hprod_bound
  exact Nat.le_trans hcnt_sub (by simpa only [Ls] using hprod_bound)

private theorem kr_choose_bound_mul {N K B : Nat} (hK : 1 ≤ K) (hle : 4 * N ≤ B * K) :
    N.choose K ≤ B ^ K := by
  have h1 : N.choose K * K ^ K ≤ (B * K) ^ K :=
    Nat.le_trans (kr_choose_mul_pow_le N K) (Nat.pow_le_pow_left hle K)
  rw [Nat.mul_pow] at h1
  exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos hK)

private theorem kr_geom_sum_bound_lb (f : Nat → Nat) (B : Nat) :
    ∀ m : Nat, (∀ k < m, 8 * 2 ^ (k + 1) * f k ≤ B) →
      8 * krSumMap f (List.range m) ≤ B
  | 0, _ => by simp [krSumMap]
  | N + 1, hbound => by
      have hstrong : ∀ m ≤ N + 1, 2 ^ m * (8 * krSumMap f (List.range m)) ≤ (2 ^ m - 1) * B := by
        intro m
        induction m with
        | zero => intro _; simp [krSumMap]
        | succ m ih =>
            intro hm
            rw [List.range_succ, krSumMap_append]
            dsimp only [krSumMap]
            have ihm := ih (by omega)
            have hlast := hbound m (by omega)
            have hpow1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
            calc 2 ^ (m + 1) * (8 * (krSumMap f (List.range m) + (f m + 0)))
                = 2 * (2 ^ m * (8 * krSumMap f (List.range m))) + 8 * 2 ^ (m + 1) * f m := by
                    rw [Nat.pow_succ]; ring
              _ ≤ 2 * ((2 ^ m - 1) * B) + B := Nat.add_le_add (Nat.mul_le_mul_left 2 ihm) hlast
              _ = (2 * (2 ^ m - 1) + 1) * B := by ring
              _ = (2 ^ (m + 1) - 1) * B := by congr 1; rw [Nat.pow_succ]; omega
      have hs := hstrong (N + 1) (Nat.le_refl _)
      exact Nat.le_of_mul_le_mul_left
        (Nat.le_trans hs (Nat.mul_le_mul_right B (Nat.sub_le _ 1))) (Nat.one_le_two_pow)

/-- Predicate asserting `(H1)` (at least `n / 2` open holes) and `(H2)` (small- and medium-set
expansion inside `openHoles n u`) for a hole-product outcome `u`. -/
def GoodHoleOutcome {n : Nat} (G : SparseWPHPGraph n) (u : List (Option (Fin (2 * n)))) : Prop :=
  u.length = n ∧
  n / 2 ≤ (openHoles n u).length ∧
  ∀ S : List (Fin (2 * n)),
    S.Nodup → 1 ≤ S.length → S.length ≤ n / 32 →
      2 * S.length ≤ ((openHoles n u).filter (fun j => S.any (fun p => G.adj p j))).length

private theorem openHoles_complement_eq {n : Nat} {u : List (Option (Fin (2 * n)))}
    (hu : u.length = n) :
    (openHoles n u).length +
      krCountTrue (fun j : Fin n => listIdxPred (fun _ o => o.isSome) u j.val) (List.finRange n) = n := by
  have h1 : (openHoles n u).length =
      krCountTrue (fun j : Fin n => !(listIdxPred (fun _ o => o.isSome) u j.val)) (List.finRange n) := by
    dsimp only [openHoles]
    have hcongr : ∀ xs : List (Fin n),
        (∀ j ∈ xs, j.val < u.length) →
        (xs.filter (fun j => u[j.val]? == some none)).length =
          krCountTrue (fun j => !(listIdxPred (fun _ o => o.isSome) u j.val)) xs := by
      intro xs hlt
      induction xs with
      | nil => rfl
      | cons j js ih =>
          have hj_lt : j.val < u.length := hlt j List.mem_cons_self
          have hv : u[j.val]? = some (u[j.val]'hj_lt) := List.getElem?_eq_some_iff.mpr ⟨hj_lt, rfl⟩
          have hih := ih (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
          have hfl : (List.filter (fun j => u[j.val]? == some none) (j :: js)).length =
              (if !(u[j.val]'hj_lt).isSome then 1 else 0) +
                (List.filter (fun j => u[j.val]? == some none) js).length := by
            rw [List.filter_cons, hv]
            cases ho : u[j.val]'hj_lt <;> simp [ho, Nat.add_comm]
          have hrhs : (!listIdxPred (fun _ o => o.isSome) u j.val) = (!(u[j.val]'hj_lt).isSome) := by
            dsimp only [listIdxPred]; rw [hv]
          dsimp only [krCountTrue]
          rw [hfl, hih, ← hrhs]
    exact hcongr (List.finRange n) (fun j _ => hu.symm ▸ j.isLt)
  rw [h1, Nat.add_comm]
  have ha := krCountTrue_add_neg (fun j : Fin n => listIdxPred (fun _ o => o.isSome) u j.val)
    (List.finRange n)
  simpa [List.length_finRange] using ha

private theorem holeSpace_bad_H1_count {n : Nat} (hn : 2 ^ 20 ≤ n) (G : SparseWPHPGraph n) :
    8 * krCountTrue (fun u => decide ((openHoles n u).length < n / 2)) (holeSpace n G) ≤ (krQ0 n) ^ n := by
  have hn0 : 0 < n := by omega
  let P_h1 : List (Option (Fin (2 * n))) → Bool := fun u => decide ((openHoles n u).length < n / 2)
  have hmarkov : ∀ u ∈ holeSpace n G, P_h1 u = true →
      n ≤ 2 * krCountTrue (fun j : Fin n => listIdxPred (fun _ o => o.isSome) u j.val)
        (List.finRange n) := by
    intro u hu hbad
    obtain ⟨hulen, _⟩ := (mem_prodLists_simple (Lss := (List.finRange n).map (holeOpts n G))).mp hu
    rw [List.length_map, List.length_finRange] at hulen
    have hcomp := openHoles_complement_eq hulen
    have hlt : (openHoles n u).length < n / 2 := of_decide_eq_true hbad
    omega
  have hsum_step : ∀ u ∈ holeSpace n G,
      (if P_h1 u then n else 0) ≤
        2 * krCountTrue (fun j : Fin n => listIdxPred (fun _ o => o.isSome) u j.val) (List.finRange n) := by
    intro u hu
    by_cases hp : P_h1 u = true
    · simp [hp]; exact hmarkov u hu hp
    · simp [hp]
  have hlhs : n * krCountTrue P_h1 (holeSpace n G) ≤
      2 * krSumMap (fun j : Fin n =>
        krCountTrue (fun u => listIdxPred (fun _ o => o.isSome) u j.val) (holeSpace n G))
        (List.finRange n) := by
    have hsum1 : n * krCountTrue P_h1 (holeSpace n G) ≤
        krSumMap (fun u =>
          2 * krCountTrue (fun j : Fin n => listIdxPred (fun _ o => o.isSome) u j.val)
            (List.finRange n)) (holeSpace n G) := by
      have hm := krSumMap_le_sumMap (holeSpace n G) hsum_step
      have hconst : krSumMap (fun u => if P_h1 u then n else 0) (holeSpace n G) =
          n * krCountTrue P_h1 (holeSpace n G) := by
        clear * -
        induction holeSpace n G with
        | nil => simp [krSumMap, krCountTrue]
        | cons u us ih =>
            dsimp only [krSumMap, krCountTrue]
            rw [ih]
            by_cases h : P_h1 u = true
            · simp [h]; ring
            · simp [h]
      exact hconst ▸ hm
    have h2 : krSumMap (fun u =>
        2 * krCountTrue (fun j : Fin n => listIdxPred (fun _ o => o.isSome) u j.val)
          (List.finRange n)) (holeSpace n G) =
        2 * krSumMap (fun u => krCountTrue (fun j : Fin n => listIdxPred (fun _ o => o.isSome) u j.val)
          (List.finRange n)) (holeSpace n G) := (kr_mul_sumMap 2 _ _).symm
    have h3 : krSumMap (fun u => krCountTrue (fun j : Fin n => listIdxPred (fun _ o => o.isSome) u j.val)
          (List.finRange n)) (holeSpace n G) =
        krSumMap (fun j : Fin n => krCountTrue (fun u => listIdxPred (fun _ o => o.isSome) u j.val)
          (holeSpace n G)) (List.finRange n) := by
      have hsub_u : ∀ us : List (List (Option (Fin (2 * n)))),
          krSumMap (fun (u : List (Option (Fin (2 * n)))) =>
            krCountTrue (fun j : Fin n => listIdxPred (fun _ o => o.isSome) u j.val)
              (List.finRange n)) us =
          krSumMap (fun (u : List (Option (Fin (2 * n)))) => krSumMap (fun j : Fin n =>
            if listIdxPred (fun _ o => o.isSome) u j.val then 1 else 0) (List.finRange n)) us := by
        intro us
        clear * -
        have hpt : ∀ (u : List (Option (Fin (2 * n)))),
            krCountTrue (fun j : Fin n => listIdxPred (fun _ o => o.isSome) u j.val)
              (List.finRange n) = krSumMap (fun j : Fin n =>
                if listIdxPred (fun _ o => o.isSome) u j.val then 1 else 0) (List.finRange n) := by
          intro u
          induction List.finRange n with
          | nil => rfl
          | cons j js ih => dsimp only [krCountTrue, krSumMap]; rw [ih]
        induction us with
        | nil => rfl
        | cons u us ih => dsimp only [krSumMap]; rw [hpt u, ih]
      have hsub_j : ∀ js : List (Fin n),
          krSumMap (fun j => krSumMap (fun (u : List (Option (Fin (2 * n)))) =>
            if listIdxPred (fun _ o => o.isSome) u j.val then 1 else 0) (holeSpace n G)) js =
          krSumMap (fun j => krCountTrue (fun (u : List (Option (Fin (2 * n)))) =>
            listIdxPred (fun _ o => o.isSome) u j.val)
            (holeSpace n G)) js := by
        intro js
        clear * -
        have hpt : ∀ j : Fin n, krSumMap (fun (u : List (Option (Fin (2 * n)))) =>
            if listIdxPred (fun _ o => o.isSome) u j.val then 1 else 0) (holeSpace n G) =
            krCountTrue (fun (u : List (Option (Fin (2 * n)))) =>
              listIdxPred (fun _ o => o.isSome) u j.val) (holeSpace n G) := by
          intro j
          induction holeSpace n G with
          | nil => rfl
          | cons u us ih => dsimp only [krSumMap, krCountTrue]; rw [ih]
        induction js with
        | nil => rfl
        | cons j js ih => dsimp only [krSumMap]; rw [hpt j, ih]
      rw [hsub_u, krSumMap_comm, hsub_j]
    rw [h2, h3] at hsum1
    exact hsum1
  have hsingle : ∀ j : Fin n,
      krCountTrue (fun u => listIdxPred (fun _ o => o.isSome) u j.val) (holeSpace n G) ≤
        (18 * krD n) * (krQ0 n) ^ (n - 1) := by
    intro j
    have hc := holeSpace_subset_count hn G [j.val] (List.nodup_singleton _)
      (fun e he => (List.mem_singleton.mp he) ▸ j.isLt)
    simpa only [List.length_singleton, Nat.pow_one, List.all_cons, List.all_nil, Bool.and_true] using hc
  have hrhs : 2 * krSumMap (fun j : Fin n =>
      krCountTrue (fun u => listIdxPred (fun _ o => o.isSome) u j.val) (holeSpace n G))
      (List.finRange n) ≤ 2 * (n * ((18 * krD n) * (krQ0 n) ^ (n - 1))) := by
    refine Nat.mul_le_mul_left 2 ?_
    calc krSumMap _ (List.finRange n)
        ≤ krSumMap (fun _ => (18 * krD n) * (krQ0 n) ^ (n - 1)) (List.finRange n) :=
          krSumMap_le_sumMap _ fun j _ => hsingle j
      _ = n * ((18 * krD n) * (krQ0 n) ^ (n - 1)) := by rw [krSumMap_const, List.length_finRange]
  have hR20 : 20 ≤ ceilLog2 n := by
    have h := ceilLog2_mono (2 ^ 20) n hn; rwa [ceilLog2_two_pow] at h
  have hQ0_ge : 8 * (2 * (18 * krD n)) ≤ krQ0 n := by
    dsimp only [krQ0]
    have h400 : 400 ≤ (ceilLog2 n) ^ 2 := by nlinarith
    have hmul : 288 ≤ 8192 * (ceilLog2 n) ^ 2 := by omega
    calc 8 * (2 * (18 * krD n)) = 288 * krD n := by ring
      _ ≤ 8192 * (ceilLog2 n) ^ 2 * krD n := Nat.mul_le_mul_right (krD n) hmul
  have hmul : n * (8 * krCountTrue P_h1 (holeSpace n G)) ≤ n * (krQ0 n) ^ n := by
    calc n * (8 * krCountTrue P_h1 (holeSpace n G))
        = 8 * (n * krCountTrue P_h1 (holeSpace n G)) := by ring
      _ ≤ 8 * (2 * (n * ((18 * krD n) * (krQ0 n) ^ (n - 1)))) :=
          Nat.mul_le_mul_left 8 (Nat.le_trans hlhs hrhs)
      _ = n * ((8 * (2 * (18 * krD n))) * (krQ0 n) ^ (n - 1)) := by ring
      _ ≤ n * (krQ0 n * (krQ0 n) ^ (n - 1)) :=
          Nat.mul_le_mul_left n (Nat.mul_le_mul_right _ hQ0_ge)
      _ = n * (krQ0 n) ^ n := by
          congr 1
          have hpow : krQ0 n * (krQ0 n) ^ (n - 1) = (krQ0 n) ^ ((n - 1) + 1) := by
            rw [Nat.pow_succ, Nat.mul_comm]
          rw [hpow, Nat.sub_add_cancel hn0]
  exact Nat.le_of_mul_le_mul_left hmul hn0

private theorem kr_choose_74_mul {s R : Nat} :
    (128 * R * s).choose (7 * R * s) ≤ 74 ^ (7 * R * s) := by
  by_cases h0 : 7 * R * s = 0
  · rw [h0]; simp
  · exact kr_choose_bound_mul (Nat.pos_of_ne_zero h0) (by nlinarith)

private theorem kr_choose_43_mul {n R s : Nat} (hgt : n / (32 * R) < s) (hR : 1 ≤ R) :
    n.choose (6 * s) ≤ (43 * R) ^ (6 * s) := by
  have hs1 : 1 ≤ s := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
  have hdiv : n / (32 * R) + 1 ≤ s := hgt
  have h1 : n < n / (32 * R) * (32 * R) + 32 * R := Nat.lt_div_mul_add (a := n) (b := 32 * R) (by omega)
  have h1' : n < (n / (32 * R) + 1) * (32 * R) := by rw [Nat.add_mul, Nat.one_mul]; exact h1
  have h2 : (n / (32 * R) + 1) * (32 * R) ≤ s * (32 * R) := Nat.mul_le_mul_right _ hdiv
  have hn_lt : n < 64 * R * s := by nlinarith
  exact kr_choose_bound_mul (by omega) (by nlinarith)

private theorem holeSpace_pair_count_base {n : Nat} (hn : 2 ^ 20 ≤ n) (G : SparseWPHPGraph n)
    (s K : Nat) (U : Fin (2 * n) → List (Fin n)) (hU_len : ∀ p, (U p).length ≤ 2 * krD n)
    (P : List (Fin (2 * n)) → List (Fin n) → List (Option (Fin (2 * n))) → Bool) :
    ∀ (fCand : List (Fin (2 * n)) → List (List (Fin n))),
      (∀ S, (fCand S).length ≤ (2 * krD n * S.length).choose K ∧
        ∀ T ∈ fCand S, T.length = K ∧ (∀ j ∈ T, j ∈ (List.finRange n)) ∧ T.Nodup) →
      (∀ S ∈ krKSublists s (List.finRange (2 * n)), ∀ T ∈ fCand S, ∀ u ∈ holeSpace n G,
        P S T u = true → (T.all fun j => listIdxPred (fun _ o => o.isSome) u j.val) = true) →
      krCountTrue (fun u => (krKSublists s (List.finRange (2 * n))).any fun S =>
        (fCand S).any fun T => P S T u) (holeSpace n G) ≤
        (2 * n).choose s * (2 * krD n * s).choose K * (18 * krD n) ^ K * (krQ0 n) ^ (n - K) := by
  intro fCand hfProps hPimp
  have _ := U
  have _ := hU_len
  have h1 := krCountTrue_any_le_sumMap
    (fun S u => (fCand S).any fun T => P S T u) (krKSublists s (List.finRange (2 * n))) (holeSpace n G)
  have h2 : ∀ S ∈ krKSublists s (List.finRange (2 * n)),
      krCountTrue (fun u => (fCand S).any fun T => P S T u) (holeSpace n G) ≤
        (2 * krD n * s).choose K * (18 * krD n) ^ K * (krQ0 n) ^ (n - K) := by
    intro S hS
    obtain ⟨hSl, _, _⟩ := krKSublists_mem_props s (List.finRange (2 * n)) S hS
    have ha := krCountTrue_any_le_sumMap (fun T u => P S T u) (fCand S) (holeSpace n G)
    have hT_bd : ∀ T ∈ fCand S,
        krCountTrue (P S T) (holeSpace n G) ≤ (18 * krD n) ^ K * (krQ0 n) ^ (n - K) := by
      intro T hT
      obtain ⟨hTl, _, hTnd⟩ := (hfProps S).2 T hT
      let idxs := T.map Fin.val
      have hidxs_len : idxs.length = K := by dsimp only [idxs]; rw [List.length_map, hTl]
      have hidxs_nd : idxs.Nodup := hTnd.map (fun a b hab => Fin.ext hab)
      have hidxs_lt : ∀ e ∈ idxs, e < n := fun e he => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp he; exact j.isLt
      have hmono : krCountTrue (P S T) (holeSpace n G) ≤
          krCountTrue (fun u => idxs.all fun e => listIdxPred (fun _ o => o.isSome) u e)
            (holeSpace n G) := by
        refine krCountTrue_mono (holeSpace n G) fun u hu hp => ?_
        have hall := hPimp S hS T hT u hu hp
        rw [List.all_eq_true] at hall ⊢
        intro e he
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
        exact hall j hj
      have hc := holeSpace_subset_count hn G idxs hidxs_nd hidxs_lt
      rw [hidxs_len] at hc
      exact Nat.le_trans hmono hc
    have hlen_cand : (fCand S).length ≤ (2 * krD n * s).choose K := by
      have := (hfProps S).1; rwa [hSl] at this
    calc krCountTrue (fun u => (fCand S).any fun T => P S T u) (holeSpace n G)
        ≤ krSumMap (fun T => krCountTrue (P S T) (holeSpace n G)) (fCand S) := ha
      _ ≤ krSumMap (fun _ => (18 * krD n) ^ K * (krQ0 n) ^ (n - K)) (fCand S) :=
          krSumMap_le_sumMap _ hT_bd
      _ = (fCand S).length * ((18 * krD n) ^ K * (krQ0 n) ^ (n - K)) := krSumMap_const _ _
      _ ≤ (2 * krD n * s).choose K * ((18 * krD n) ^ K * (krQ0 n) ^ (n - K)) :=
          Nat.mul_le_mul_right _ hlen_cand
      _ = (2 * krD n * s).choose K * (18 * krD n) ^ K * (krQ0 n) ^ (n - K) := by ring
  calc krCountTrue _ _
      ≤ krSumMap _ (krKSublists s (List.finRange (2 * n))) := h1
    _ ≤ krSumMap (fun _ => (2 * krD n * s).choose K * (18 * krD n) ^ K * (krQ0 n) ^ (n - K))
          (krKSublists s (List.finRange (2 * n))) := krSumMap_le_sumMap _ h2
    _ = (2 * n).choose s * (2 * krD n * s).choose K * (18 * krD n) ^ K * (krQ0 n) ^ (n - K) := by
        rw [krSumMap_const, krKSublists_length, List.length_finRange]; ring

/-- Joint hole-product probability bound: if `8 * |{u ∈ holeSpace | P_extra u}| ≤ Q₀^n`,
there exists `u ∈ holeSpace n G` satisfying both `GoodHoleOutcome G u` and `P_extra u = false`. -/
theorem exists_good_hole_and_switch_aux {n : Nat} (hn : 2 ^ 20 ≤ n) (G : SparseWPHPGraph n)
    (P_extra : List (Option (Fin (2 * n))) → Bool)
    (h_extra : 8 * krCountTrue P_extra (holeSpace n G) ≤ (krQ0 n) ^ n) :
    ∃ u ∈ holeSpace n G, GoodHoleOutcome G u ∧ P_extra u = false := by
  let R := ceilLog2 n
  let D := krD n
  let Q₀ := krQ0 n
  have hn0 : 0 < n := by omega
  have hR20 : 20 ≤ R := by
    have h := ceilLog2_mono (2 ^ 20) n hn; rwa [ceilLog2_two_pow] at h
  have hnR : n ≤ 2 ^ R := le_two_pow_ceilLog2 n hn0
  have hDpos : 0 < D := by dsimp only [D, krD]; omega
  let P_h1 : List (Option (Fin (2 * n))) → Bool := fun u => decide ((openHoles n u).length < n / 2)
  let P_small_s : Nat → List (Option (Fin (2 * n))) → Bool := fun sPred u =>
    let s := sPred + 1
    (krKSublists s (List.finRange (2 * n))).any fun S =>
      let NS := (List.finRange n).filter (fun j => S.any (fun p => G.adj p j))
      (krKSublists (7 * R * s) NS).any fun T =>
        T.all fun j => listIdxPred (fun _ o => o.isSome) u j.val
  let P_small : List (Option (Fin (2 * n))) → Bool := fun u =>
    (List.range (n / (32 * R))).any fun sPred => P_small_s sPred u
  let P_large_s : Nat → List (Option (Fin (2 * n))) → Bool := fun s u =>
    decide (n / (32 * R) < s) &&
    (krKSublists s (List.finRange (2 * n))).any fun S =>
      (krKSublists (6 * s) (List.finRange n)).any fun T =>
        T.all fun j => listIdxPred (fun _ o => o.isSome) u j.val
  let P_large : List (Option (Fin (2 * n))) → Bool := fun u =>
    (List.range (n / 32 + 1)).any fun s => P_large_s s u
  have hbad_h1 : 8 * krCountTrue P_h1 (holeSpace n G) ≤ Q₀ ^ n := holeSpace_bad_H1_count hn G
  have hbad_small : 8 * krCountTrue P_small (holeSpace n G) ≤ Q₀ ^ n := by
    have hstep : ∀ sPred < n / (32 * R),
        8 * 2 ^ (sPred + 1) * krCountTrue (P_small_s sPred) (holeSpace n G) ≤ Q₀ ^ n := by
      intro sPred hs_lt
      let s := sPred + 1
      let K := 7 * R * s
      have hK_le_n : K ≤ n := by
        have hs_le : s ≤ n / (32 * R) := Nat.succ_le_of_lt hs_lt
        have h32 := (Nat.le_div_iff_mul_le (by omega)).mp hs_le
        dsimp only [K]; nlinarith
      let fCand : List (Fin (2 * n)) → List (List (Fin n)) := fun S =>
        krKSublists K ((List.finRange n).filter (fun j => S.any (fun p => G.adj p j)))
      have hfProps : ∀ S, (fCand S).length ≤ (2 * D * S.length).choose K ∧
          ∀ T ∈ fCand S, T.length = K ∧ (∀ j ∈ T, j ∈ List.finRange n) ∧ T.Nodup := by
        intro S
        let NS := (List.finRange n).filter (fun j => S.any (fun p => G.adj p j))
        have hNS_nd : NS.Nodup := List.Nodup.filter _ (List.nodup_finRange n)
        have hNS_len : NS.length ≤ 2 * D * S.length := by
          have hsub : ∀ j ∈ NS, j ∈ S.flatMap (fun p => (List.finRange n).filter (fun j => G.adj p j)) := by
            intro j hj
            obtain ⟨_, ha⟩ := List.mem_filter.mp hj
            obtain ⟨p, hp, hadj⟩ := List.any_eq_true.mp ha
            exact List.mem_flatMap.mpr ⟨p, hp, List.mem_filter.mpr ⟨List.mem_finRange j, hadj⟩⟩
          have hflat : ∀ S' : List (Fin (2 * n)),
              (S'.flatMap (fun p => (List.finRange n).filter (fun j => G.adj p j))).length ≤
                2 * D * S'.length := by
            intro S'
            induction S' with
            | nil => simp
            | cons p S'' ih =>
                rw [List.flatMap_cons, List.length_append, List.length_cons]
                have hp := G.pigeonDeg_le p
                calc ((List.finRange n).filter (fun j => G.adj p j)).length +
                      (S''.flatMap (fun p => (List.finRange n).filter (fun j => G.adj p j))).length
                    ≤ 2 * D + 2 * D * S''.length := Nat.add_le_add hp ih
                  _ = 2 * D * (S''.length + 1) := by ring
          exact Nat.le_trans (hNS_nd.length_le_of_subset hsub) (hflat S)
        refine ⟨?_, fun T hT => ?_⟩
        · dsimp only [fCand]
          rw [krKSublists_length]
          exact Nat.choose_le_choose K hNS_len
        · obtain ⟨hTl, hTsub, hTnd⟩ := krKSublists_mem_props K NS T hT
          exact ⟨hTl, fun j hj => (List.mem_filter.mp (hTsub j hj)).1, hTnd hNS_nd⟩
      have houter := holeSpace_pair_count_base hn G s K (fun _ => []) (fun _ => by simp)
        (fun (_ : List (Fin (2 * n))) (T : List (Fin n)) (u : List (Option (Fin (2 * n)))) =>
          T.all fun j => listIdxPred (fun _ o => o.isSome) u j.val)
        fCand hfProps (fun _ _ _ _ _ _ hp => hp)
      have hS_bd : (2 * n).choose s ≤ (8 * n) ^ s :=
        kr_choose_bound_mul (Nat.succ_pos sPred) (by
          calc 4 * (2 * n) = 8 * n := by ring
            _ ≤ 8 * n * s := Nat.le_mul_of_pos_right _ (Nat.succ_pos sPred))
      have hNS_bd : (2 * D * s).choose K ≤ 74 ^ K := by
        have heq : 2 * D * s = 128 * R * s := by dsimp only [D, krD]; ring
        rw [heq]; exact kr_choose_74_mul
      have h8n : (8 * n) ^ s ≤ (2 ^ (R + 3)) ^ s := by
        refine Nat.pow_le_pow_left ?_ s
        rw [Nat.add_comm R 3, Nat.pow_add, show (2 ^ 3 : Nat) = 8 by decide]
        exact Nat.mul_le_mul_left 8 hnR
      have h8_le : 8 * 2 ^ s ≤ 2 ^ (4 * s) := by
        calc 8 * 2 ^ s = 2 ^ 3 * 2 ^ s := by ring
          _ = 2 ^ (3 + s) := (Nat.pow_add 2 3 s).symm
          _ ≤ 2 ^ (4 * s) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have h74_18 : 74 * 18 ≤ 2 ^ 11 := by decide
      have hQ0_ge : 2 ^ 21 * D ≤ Q₀ := by
        dsimp only [Q₀, krQ0]
        have h13 : (8192 : Nat) = 2 ^ 13 := by decide
        have hR2 : 2 ^ 8 ≤ R ^ 2 := by nlinarith
        calc 2 ^ 21 * D = (2 ^ 13 * 2 ^ 8) * krD n := by dsimp only [D]; rw [← Nat.pow_add]
          _ ≤ 8192 * R ^ 2 * krD n := Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_of_eq h13.symm) hR2)
      have hpow_cmp : 8 * 2 ^ s * (2 * n).choose s * (2 * D * s).choose K * (18 * D) ^ K ≤ Q₀ ^ K := by
        have hleft_base : 8 * 2 ^ s * (2 * n).choose s ≤ 2 ^ (2 * R * s) := by
          calc 8 * 2 ^ s * (2 * n).choose s
              ≤ 2 ^ (4 * s) * (2 ^ (R + 3)) ^ s := Nat.mul_le_mul h8_le (Nat.le_trans hS_bd h8n)
            _ = 2 ^ ((R + 7) * s) := by rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring
            _ ≤ 2 ^ (2 * R * s) := Nat.pow_le_pow_right (by decide : 0 < 2) (by nlinarith)
        calc 8 * 2 ^ s * (2 * n).choose s * (2 * D * s).choose K * (18 * D) ^ K
            = (8 * 2 ^ s * (2 * n).choose s) * ((2 * D * s).choose K * (18 * D) ^ K) := by ring
          _ ≤ 2 ^ (2 * R * s) * (74 ^ K * (18 ^ K * D ^ K)) := by
              rw [Nat.mul_pow 18 D K]
              exact Nat.mul_le_mul hleft_base (Nat.mul_le_mul hNS_bd (Nat.le_refl _))
          _ = 2 ^ (2 * R * s) * (74 ^ K * 18 ^ K) * D ^ K := by ring
          _ = 2 ^ (2 * R * s) * (74 * 18) ^ K * D ^ K := by rw [← Nat.mul_pow 74 18 K]
          _ ≤ 2 ^ (2 * R * s) * (2 ^ 11) ^ K * D ^ K :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h74_18 K))
          _ = 2 ^ (79 * R * s) * D ^ K := by
              dsimp only [K]; rw [← Nat.pow_mul, ← Nat.pow_add]; congr 2; ring
          _ ≤ 2 ^ (21 * K) * D ^ K := by
              refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) ?_)
              calc 79 * R * s = 79 * (R * s) := by ring
                _ ≤ 147 * (R * s) := Nat.mul_le_mul_right _ (by omega)
                _ = 21 * K := by dsimp only [K]; ring
          _ = (2 ^ 21 * D) ^ K := by
              rw [Nat.pow_mul 2 21 K, ← Nat.mul_pow (2 ^ 21) D K]
          _ ≤ Q₀ ^ K := Nat.pow_le_pow_left hQ0_ge K
      calc 8 * 2 ^ s * krCountTrue (P_small_s sPred) (holeSpace n G)
          ≤ 8 * 2 ^ s * ((2 * n).choose s * (2 * D * s).choose K * (18 * D) ^ K * Q₀ ^ (n - K)) :=
            Nat.mul_le_mul_left _ houter
        _ = (8 * 2 ^ s * (2 * n).choose s * (2 * D * s).choose K * (18 * D) ^ K) * Q₀ ^ (n - K) := by ring
        _ ≤ Q₀ ^ K * Q₀ ^ (n - K) := Nat.mul_le_mul_right _ hpow_cmp
        _ = Q₀ ^ n := by rw [← Nat.pow_add, Nat.add_sub_of_le hK_le_n]
    exact Nat.le_trans (Nat.mul_le_mul_left 8 (krCountTrue_any_le_sumMap P_small_s _ _))
      (kr_geom_sum_bound_lb (fun sPred => krCountTrue (P_small_s sPred) (holeSpace n G)) (Q₀ ^ n)
        (n / (32 * R)) hstep)
  have hbad_large : 8 * krCountTrue P_large (holeSpace n G) ≤ Q₀ ^ n := by
    have hstep : ∀ s < n / 32 + 1,
        8 * 2 ^ (s + 1) * krCountTrue (P_large_s s) (holeSpace n G) ≤ Q₀ ^ n := by
      intro s hs_lt
      by_cases hgt : n / (32 * R) < s
      · let K := 6 * s
        have hs1 : 1 ≤ s := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
        have hs_le : s ≤ n / 32 := Nat.lt_succ_iff.mp hs_lt
        have hK_le_n : K ≤ n := by
          have h32 := (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mp hs_le
          dsimp only [K]; omega
        have hS_bd : (2 * n).choose s ≤ (512 * R) ^ s := by
          have hdiv : n / (32 * R) + 1 ≤ s := hgt
          have h1 : n < n / (32 * R) * (32 * R) + 32 * R :=
            Nat.lt_div_mul_add (a := n) (b := 32 * R) (by omega)
          have h1' : n < (n / (32 * R) + 1) * (32 * R) := by rw [Nat.add_mul, Nat.one_mul]; exact h1
          have h2 : (n / (32 * R) + 1) * (32 * R) ≤ s * (32 * R) := Nat.mul_le_mul_right _ hdiv
          have hn_lt : n < 64 * R * s := by nlinarith
          exact kr_choose_bound_mul hs1 (by nlinarith)
        have hT_bd : n.choose K ≤ (43 * R) ^ K := kr_choose_43_mul hgt (by omega)
        let fCand : List (Fin (2 * n)) → List (List (Fin n)) := fun _ => krKSublists K (List.finRange n)
        have hsum_s : krCountTrue (P_large_s s) (holeSpace n G) ≤
            (2 * n).choose s * n.choose K * (18 * D) ^ K * Q₀ ^ (n - K) := by
          have hsub : krCountTrue (P_large_s s) (holeSpace n G) ≤
              krCountTrue (fun u => (krKSublists s (List.finRange (2 * n))).any fun _ =>
                (krKSublists K (List.finRange n)).any fun T =>
                  T.all fun j => listIdxPred (fun _ o => o.isSome) u j.val) (holeSpace n G) := by
            refine krCountTrue_mono (holeSpace n G) fun u _ hu => ?_
            exact ((Bool.and_eq_true _ _).mp hu).2
          have ha := krCountTrue_any_le_sumMap
            (fun (S : List (Fin (2 * n))) u => (krKSublists K (List.finRange n)).any fun T =>
              T.all fun j => listIdxPred (fun _ o => o.isSome) u j.val)
            (krKSublists s (List.finRange (2 * n))) (holeSpace n G)
          have hinner : krCountTrue (fun u => (krKSublists K (List.finRange n)).any fun T =>
              T.all fun j => listIdxPred (fun _ o => o.isSome) u j.val) (holeSpace n G) ≤
              n.choose K * (18 * D) ^ K * Q₀ ^ (n - K) := by
            have ha2 := krCountTrue_any_le_sumMap
              (fun (T : List (Fin n)) u => T.all fun j => listIdxPred (fun _ o => o.isSome) u j.val)
              (krKSublists K (List.finRange n)) (holeSpace n G)
            have hT : ∀ T ∈ krKSublists K (List.finRange n),
                krCountTrue (fun u => T.all fun j => listIdxPred (fun _ o => o.isSome) u j.val)
                  (holeSpace n G) ≤ (18 * D) ^ K * Q₀ ^ (n - K) := by
              intro T hT
              obtain ⟨hTl, _, hTnd⟩ := krKSublists_mem_props K (List.finRange n) T hT
              let idxs := T.map Fin.val
              have hidxs_len : idxs.length = K := by dsimp only [idxs]; rw [List.length_map, hTl]
              have hidxs_nd : idxs.Nodup :=
                (hTnd (List.nodup_finRange n)).map (fun a b hab => Fin.ext hab)
              have hidxs_lt : ∀ e ∈ idxs, e < n := fun e he => by
                obtain ⟨j, _, rfl⟩ := List.mem_map.mp he; exact j.isLt
              have hmono : krCountTrue (fun u => T.all fun j => listIdxPred (fun _ o => o.isSome) u j.val)
                  (holeSpace n G) ≤
                  krCountTrue (fun u => idxs.all fun e => listIdxPred (fun _ o => o.isSome) u e)
                    (holeSpace n G) := by
                refine krCountTrue_mono (holeSpace n G) fun u _ hall => ?_
                rw [List.all_eq_true] at hall ⊢
                intro e he
                obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
                exact hall j hj
              have hc := holeSpace_subset_count hn G idxs hidxs_nd hidxs_lt
              rw [hidxs_len] at hc
              exact Nat.le_trans hmono hc
            calc krCountTrue _ (holeSpace n G)
                ≤ krSumMap _ (krKSublists K (List.finRange n)) := ha2
              _ ≤ krSumMap (fun _ => (18 * D) ^ K * Q₀ ^ (n - K)) (krKSublists K (List.finRange n)) :=
                  krSumMap_le_sumMap _ hT
              _ = n.choose K * (18 * D) ^ K * Q₀ ^ (n - K) := by
                  rw [krSumMap_const, krKSublists_length, List.length_finRange]; ring
          calc krCountTrue (P_large_s s) (holeSpace n G)
              ≤ krSumMap (fun _ => krCountTrue (fun u => (krKSublists K (List.finRange n)).any fun T =>
                  T.all fun j => listIdxPred (fun _ o => o.isSome) u j.val) (holeSpace n G))
                  (krKSublists s (List.finRange (2 * n))) := Nat.le_trans hsub ha
            _ = (2 * n).choose s * krCountTrue _ (holeSpace n G) := by
                rw [krSumMap_const, krKSublists_length, List.length_finRange]
            _ ≤ (2 * n).choose s * (n.choose K * (18 * D) ^ K * Q₀ ^ (n - K)) :=
                Nat.mul_le_mul_left _ hinner
            _ = (2 * n).choose s * n.choose K * (18 * D) ^ K * Q₀ ^ (n - K) := by ring
        have h8s : 8 * 2 ^ (s + 1) ≤ 2 ^ (5 * s) := by
          calc 8 * 2 ^ (s + 1) = 2 ^ 3 * 2 ^ (s + 1) := by ring
            _ = 2 ^ (3 + (s + 1)) := (Nat.pow_add 2 3 (s + 1)).symm
            _ ≤ 2 ^ (5 * s) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have h2_774 : 2 * (43 * 18) ^ 6 ≤ 8192 ^ 5 := by decide
        have hpow_cmp : 8 * 2 ^ (s + 1) * (2 * n).choose s * n.choose K * (18 * D) ^ K ≤ Q₀ ^ K := by
          have h1 : 8 * 2 ^ (s + 1) * (2 * n).choose s ≤ (2 * 8192) ^ s * R ^ s := by
            calc 8 * 2 ^ (s + 1) * (2 * n).choose s
                ≤ 2 ^ (5 * s) * (512 * R) ^ s := Nat.mul_le_mul h8s hS_bd
              _ = (2 ^ 5 * 512) ^ s * R ^ s := by
                  rw [Nat.pow_mul 2 5 s, Nat.mul_pow 512 R s, Nat.mul_pow (2 ^ 5) 512 s]; ring
              _ = (2 * 8192) ^ s * R ^ s := rfl
          have h2 : n.choose K * (18 * D) ^ K ≤ (43 * 18) ^ K * R ^ K * D ^ K := by
            rw [Nat.mul_pow 18 D K, Nat.mul_pow 43 18 K]
            calc n.choose K * (18 ^ K * D ^ K)
                ≤ (43 * R) ^ K * (18 ^ K * D ^ K) := Nat.mul_le_mul_right _ hT_bd
              _ = (43 ^ K * 18 ^ K) * R ^ K * D ^ K := by rw [Nat.mul_pow 43 R K]; ring
          have hprod2 : (2 * 8192) ^ s * (43 * 18) ^ (6 * s) ≤ 8192 ^ (6 * s) := by
            calc (2 * 8192) ^ s * (43 * 18) ^ (6 * s)
                = 8192 ^ s * (2 * (43 * 18) ^ 6) ^ s := by
                  rw [Nat.pow_mul (43 * 18) 6 s, Nat.mul_pow 2 8192 s,
                    Nat.mul_pow 2 ((43 * 18) ^ 6) s]; ring
              _ ≤ 8192 ^ s * (8192 ^ 5) ^ s :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2_774 s)
              _ = 8192 ^ (6 * s) := by rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring
          have hR_le : R ^ s * R ^ K ≤ (R ^ 2) ^ K := by
            rw [← Nat.pow_add, ← Nat.pow_mul]
            exact Nat.pow_le_pow_right (by omega) (by dsimp only [K]; omega)
          calc 8 * 2 ^ (s + 1) * (2 * n).choose s * n.choose K * (18 * D) ^ K
              ≤ ((2 * 8192) ^ s * R ^ s) * ((43 * 18) ^ K * R ^ K * D ^ K) := by
                have ha := Nat.mul_le_mul h1 h2; ring_nf at ha ⊢; exact ha
            _ = ((2 * 8192) ^ s * (43 * 18) ^ (6 * s)) * (R ^ s * R ^ K) * D ^ K := by
                dsimp only [K]; ring
            _ ≤ 8192 ^ (6 * s) * (R ^ 2) ^ K * D ^ K :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul hprod2 hR_le)
            _ = Q₀ ^ K := by
                have hQeq : Q₀ = 8192 * R ^ 2 * D := rfl
                rw [hQeq, Nat.mul_pow (8192 * R ^ 2) D K, Nat.mul_pow 8192 (R ^ 2) K]
        calc 8 * 2 ^ (s + 1) * krCountTrue (P_large_s s) (holeSpace n G)
            ≤ 8 * 2 ^ (s + 1) * ((2 * n).choose s * n.choose K * (18 * D) ^ K * Q₀ ^ (n - K)) :=
              Nat.mul_le_mul_left _ hsum_s
          _ = (8 * 2 ^ (s + 1) * (2 * n).choose s * n.choose K * (18 * D) ^ K) * Q₀ ^ (n - K) := by ring
          _ ≤ Q₀ ^ K * Q₀ ^ (n - K) := Nat.mul_le_mul_right _ hpow_cmp
          _ = Q₀ ^ n := by rw [← Nat.pow_add, Nat.add_sub_of_le hK_le_n]
      · have hz : krCountTrue (P_large_s s) (holeSpace n G) = 0 :=
          krCountTrue_eq_zero_of_all_false _ fun u _ => by
            dsimp only [P_large_s]; rw [decide_eq_false hgt, Bool.false_and]
        rw [hz, Nat.mul_zero]; exact Nat.zero_le _
    exact Nat.le_trans (Nat.mul_le_mul_left 8 (krCountTrue_any_le_sumMap P_large_s _ _))
      (kr_geom_sum_bound_lb (fun s => krCountTrue (P_large_s s) (holeSpace n G)) (Q₀ ^ n)
        (n / 32 + 1) hstep)
  let anyBad : List (Option (Fin (2 * n))) → Bool := fun u =>
    P_h1 u || P_small u || P_large u || P_extra u
  have hsplit : krCountTrue anyBad (holeSpace n G) ≤
      krCountTrue P_h1 (holeSpace n G) + krCountTrue P_small (holeSpace n G) +
      krCountTrue P_large (holeSpace n G) + krCountTrue P_extra (holeSpace n G) := by
    have hor4 : ∀ b1 b2 b3 b4 : Bool,
        (if (b1 || b2 || b3 || b4) = true then 1 else 0) ≤
          (if b1 then 1 else 0) + (if b2 then 1 else 0) +
          (if b3 then 1 else 0) + (if b4 then 1 else 0) := by
      intro b1 b2 b3 b4; cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide
    dsimp only [anyBad]
    suffices h : ∀ us : List (List (Option (Fin (2 * n)))),
        krCountTrue (fun u => P_h1 u || P_small u || P_large u || P_extra u) us ≤
          krCountTrue P_h1 us + krCountTrue P_small us +
          krCountTrue P_large us + krCountTrue P_extra us from h _
    intro us
    induction us with
    | nil => simp [krCountTrue]
    | cons u us ih =>
        dsimp only [krCountTrue]
        have h1 := hor4 (P_h1 u) (P_small u) (P_large u) (P_extra u)
        omega
  have hlt_len : krCountTrue anyBad (holeSpace n G) < (holeSpace n G).length := by
    have hbad_ex : 8 * krCountTrue P_extra (holeSpace n G) ≤ Q₀ ^ n := h_extra
    have hbad_h1' : 8 * krCountTrue P_h1 (holeSpace n G) ≤ Q₀ ^ n := hbad_h1
    have h4 : 8 * krCountTrue anyBad (holeSpace n G) ≤ 4 * Q₀ ^ n := by omega
    have hQpos : 0 < Q₀ ^ n := by
      dsimp only [Q₀, krQ0]
      exact Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) (by omega))
    rw [holeSpace_length hn G]
    change krCountTrue anyBad (holeSpace n G) < Q₀ ^ n
    omega
  have hgood_cnt : 0 < krCountTrue (fun u => !(anyBad u)) (holeSpace n G) := by
    have hadd := krCountTrue_add_neg anyBad (holeSpace n G)
    omega
  obtain ⟨u, hu_mem, hu_good⟩ := kr_exists_mem_of_countTrue_pos hgood_cnt
  have hnot1 : P_h1 u = false := by
    cases h : P_h1 u with | false => rfl | true => simp [anyBad, h] at hu_good
  have hnot2 : P_small u = false := by
    cases h : P_small u with | false => rfl | true => simp [anyBad, h] at hu_good
  have hnot3 : P_large u = false := by
    cases h : P_large u with | false => rfl | true => simp [anyBad, h] at hu_good
  have hnot4 : P_extra u = false := by
    cases h : P_extra u with | false => rfl | true => simp [anyBad, h] at hu_good
  have hulen : u.length = n := by
    have := (mem_prodLists_simple (Lss := (List.finRange n).map (holeOpts n G))).mp hu_mem
    simpa [List.length_map, List.length_finRange] using this.1
  have hH1 : n / 2 ≤ (openHoles n u).length := by
    by_contra hlt
    have ht : P_h1 u = true := decide_eq_true (Nat.lt_of_not_le hlt)
    rw [ht] at hnot1; cases hnot1
  have hH2 : ∀ S : List (Fin (2 * n)),
      S.Nodup → 1 ≤ S.length → S.length ≤ n / 32 →
        2 * S.length ≤ ((openHoles n u).filter (fun j => S.any (fun p => G.adj p j))).length := by
    intro S hSnd hS1 hSle
    let NS := (List.finRange n).filter (fun j => S.any (fun p => G.adj p j))
    let hit := (openHoles n u).filter (fun j => S.any (fun p => G.adj p j))
    let miss := NS.filter (fun j => listIdxPred (fun _ o => o.isSome) u j.val)
    have hNS_nd : NS.Nodup := List.Nodup.filter _ (List.nodup_finRange n)
    have hsplit : ∀ j ∈ NS, j ∈ hit ++ miss := by
      intro j hj
      obtain ⟨hjr, hadj⟩ := List.mem_filter.mp hj
      have hj_lt : j.val < u.length := hulen.symm ▸ j.isLt
      have hv : u[j.val]? = some u[j.val] := List.getElem?_eq_some_iff.mpr ⟨hj_lt, rfl⟩
      cases ho : u[j.val] with
      | none =>
          refine List.mem_append_left _ (List.mem_filter.mpr ⟨?_, hadj⟩)
          exact List.mem_filter.mpr ⟨hjr, by simp [hv, ho]⟩
      | some p =>
          refine List.mem_append_right _ (List.mem_filter.mpr ⟨hj, ?_⟩)
          dsimp only [listIdxPred]; rw [hv, ho]; rfl
    have hNS_le : NS.length ≤ hit.length + miss.length := by
      rw [← List.length_append]; exact hNS_nd.length_le_of_subset hsplit
    by_cases hlt_hit : hit.length < 2 * S.length
    · exfalso
      by_cases hsmall : S.length ≤ n / (32 * R)
      · have hexp := G.expand_small S hSnd hS1 hsmall
        have hmiss_ge : 7 * R * S.length ≤ miss.length := by
          have : 8 * R * S.length ≤ NS.length := hexp
          have h2R : 2 * S.length ≤ R * S.length := by nlinarith
          have h871 : 8 * R * S.length = R * S.length + 7 * R * S.length := by ring
          omega
        obtain ⟨T', hT'mem, _, _, hT'm, hTm⟩ :=
          kr_mem_kSublists_of_props NS (miss.take (7 * R * S.length))
            ((List.Nodup.filter _ hNS_nd).sublist (List.take_sublist _ _))
            (List.length_take_of_le hmiss_ge)
            (fun j hj => (List.mem_filter.mp (List.mem_of_mem_take hj)).1) hNS_nd
        obtain ⟨S', hS'mem, _, _, hS'S, hSS'⟩ :=
          kr_mem_kSublists_of_props (List.finRange (2 * n)) S hSnd rfl
            (fun p _ => List.mem_finRange p) (List.nodup_finRange (2 * n))
        have hNS_eq : (List.finRange n).filter (fun j => S'.any (fun p => G.adj p j)) = NS := by
          congr 1; funext j
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true]
          exact ⟨fun ⟨p, hp, ha⟩ => ⟨p, hS'S p hp, ha⟩, fun ⟨p, hp, ha⟩ => ⟨p, hSS' p hp, ha⟩⟩
        have hs_pred_lt : S.length - 1 < n / (32 * R) := by
          change S.length ≤ n / (32 * R) at hsmall
          omega
        have hps : P_small u = true := by
          refine List.any_eq_true.mpr ⟨S.length - 1, List.mem_range.mpr hs_pred_lt, ?_⟩
          dsimp only [P_small_s]
          rw [show S.length - 1 + 1 = S.length by omega]
          refine List.any_eq_true.mpr ⟨S', hS'mem, ?_⟩
          rw [hNS_eq]
          refine List.any_eq_true.mpr ⟨T', hT'mem, List.all_eq_true.mpr fun j hj => ?_⟩
          exact (List.mem_filter.mp (List.mem_of_mem_take (hT'm j hj))).2
        rw [hps] at hnot2; cases hnot2
      · have hgt : n / (32 * R) < S.length := Nat.lt_of_not_le hsmall
        have hexp := G.expand_large S hSnd hgt hSle
        have hmiss_ge : 6 * S.length ≤ miss.length := by
          have : 8 * S.length ≤ NS.length := hexp
          omega
        obtain ⟨T', hT'mem, _, _, hT'm, hTm⟩ :=
          kr_mem_kSublists_of_props (List.finRange n) (miss.take (6 * S.length))
            ((List.Nodup.filter _ hNS_nd).sublist (List.take_sublist _ _))
            (List.length_take_of_le hmiss_ge)
            (fun j hj => (List.mem_filter.mp (List.mem_filter.mp (List.mem_of_mem_take hj)).1).1)
            (List.nodup_finRange n)
        obtain ⟨S', hS'mem, _, _, _, _⟩ :=
          kr_mem_kSublists_of_props (List.finRange (2 * n)) S hSnd rfl
            (fun p _ => List.mem_finRange p) (List.nodup_finRange (2 * n))
        have hpl : P_large u = true := by
          refine List.any_eq_true.mpr ⟨S.length, List.mem_range.mpr (by omega), ?_⟩
          dsimp only [P_large_s]
          refine (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hgt, ?_⟩
          refine List.any_eq_true.mpr ⟨S', hS'mem, List.any_eq_true.mpr ⟨T', hT'mem,
            List.all_eq_true.mpr fun j hj => ?_⟩⟩
          exact (List.mem_filter.mp (List.mem_of_mem_take (hT'm j hj))).2
        rw [hpl] at hnot3; cases hnot3
    · exact Nat.le_of_not_lt hlt_hit
  exact ⟨u, hu_mem, ⟨hulen, hH1, hH2⟩, hnot4⟩

/-! ### Block-Coordinate Fubini & Block-Disjoint Satisfaction Bounds -/

/-- Fix coordinate `e₀` to `x` inside a partial coordinate specification `fixed`. -/
def holeSetFixed {α : Type} (fixed : Nat → Option α) (e₀ : Nat) (x : α) : Nat → Option α :=
  fun j => if j = e₀ then some x else fixed j

/-- Product sub-space conditioned on fixed coordinates `fixed`. -/
def holeSubSpace {α : Type} : List (List α) → (Nat → Option α) → List (List α)
  | [], _ => [[]]
  | L :: Ls, fixed =>
      let rest := holeSubSpace Ls (fun idx => fixed (idx + 1))
      match fixed 0 with
      | some x => rest.map (fun ys => x :: ys)
      | none => L.flatMap (fun x => rest.map (fun ys => x :: ys))

/-- With all coordinates free (`fun _ => none`), `holeSubSpace` equals `prodLists`. -/
theorem holeSubSpace_none {α : Type} :
    ∀ Ls : List (List α), holeSubSpace Ls (fun _ => none) = prodLists Ls
  | [] => rfl
  | L :: Ls => by
      dsimp only [holeSubSpace, prodLists]
      rw [holeSubSpace_none Ls]

/-- Congruence of `holeSubSpace` on coordinate specifications agreeing on `i < Ls.length`. -/
theorem holeSubSpace_congr {α : Type} :
    ∀ (Ls : List (List α)) (f₁ f₂ : Nat → Option α),
      (∀ i < Ls.length, f₁ i = f₂ i) → holeSubSpace Ls f₁ = holeSubSpace Ls f₂
  | [], _, _, _ => rfl
  | L :: Ls, f₁, f₂, heq => by
      dsimp only [holeSubSpace]
      have h0 : f₁ 0 = f₂ 0 := heq 0 (Nat.succ_pos _)
      have hrest : holeSubSpace Ls (fun idx => f₁ (idx + 1)) =
          holeSubSpace Ls (fun idx => f₂ (idx + 1)) :=
        holeSubSpace_congr Ls _ _ fun idx hi => heq (idx + 1) (Nat.succ_lt_succ hi)
      rw [h0, hrest]

/-- Every member of `holeSubSpace Ls fixed` has length `Ls.length` and matches all fixed entries. -/
theorem mem_holeSubSpace_props {α : Type} :
    ∀ (Ls : List (List α)) (fixed : Nat → Option α) (u : List α),
      u ∈ holeSubSpace Ls fixed →
        u.length = Ls.length ∧ ∀ (idx : Nat) (x : α), idx < Ls.length → fixed idx = some x → u[idx]? = some x
  | [], _, u, hu => by
      obtain rfl := List.mem_singleton.mp hu
      exact ⟨rfl, fun _ _ hlt _ => False.elim (Nat.not_lt_zero _ hlt)⟩
  | L :: Ls, fixed, u, hu => by
      dsimp only [holeSubSpace] at hu
      cases hf0 : fixed 0 with
      | some x₀ =>
          rw [hf0] at hu
          obtain ⟨ys, hys, rfl⟩ := List.mem_map.mp hu
          obtain ⟨hylen, hyfix⟩ := mem_holeSubSpace_props Ls (fun idx => fixed (idx + 1)) ys hys
          refine ⟨by simp [hylen], fun idx x hlt hfx => ?_⟩
          cases idx with
          | zero => rw [hf0] at hfx; simpa using hfx
          | succ k => exact hyfix k x (Nat.lt_of_succ_lt_succ hlt) hfx
      | none =>
          rw [hf0] at hu
          obtain ⟨x₀, _, hys_map⟩ := List.mem_flatMap.mp hu
          obtain ⟨ys, hys, rfl⟩ := List.mem_map.mp hys_map
          obtain ⟨hylen, hyfix⟩ := mem_holeSubSpace_props Ls (fun idx => fixed (idx + 1)) ys hys
          refine ⟨by simp [hylen], fun idx x hlt hfx => ?_⟩
          cases idx with
          | zero => rw [hf0] at hfx; cases hfx
          | succ k => exact hyfix k x (Nat.lt_of_succ_lt_succ hlt) hfx

/-- Fubini decomposition of `krCountTrue P (holeSubSpace Ls fixed)` over free coordinate `e₀`. -/
theorem holeSubSpace_fubini {α : Type} :
    ∀ (Ls : List (List α)) (fixed : Nat → Option α) (e₀ : Nat) (he₀ : e₀ < Ls.length),
      fixed e₀ = none → ∀ (P : List α → Bool),
      krCountTrue P (holeSubSpace Ls fixed) =
        krSumMap (fun x => krCountTrue P (holeSubSpace Ls (holeSetFixed fixed e₀ x))) (Ls[e₀]'he₀)
  | [], _, _, he₀, _, _ => False.elim (Nat.not_lt_zero _ he₀)
  | L :: Ls, fixed, 0, _, hfree, P => by
      dsimp only [holeSubSpace]
      rw [hfree]
      rw [krCountTrue_flatMap]
      have hcongr_x : ∀ x ∈ L,
          krCountTrue P (List.map (fun ys => x :: ys) (holeSubSpace Ls (fun idx => fixed (idx + 1)))) =
            krCountTrue P (holeSubSpace (L :: Ls) (holeSetFixed fixed 0 x)) := by
        intro x _
        dsimp only [holeSubSpace]
        have hf0 : holeSetFixed fixed 0 x 0 = some x := by dsimp only [holeSetFixed]; simp
        rw [hf0]
        exact congrArg (krCountTrue P) (congrArg (List.map (fun ys => x :: ys))
          (holeSubSpace_congr Ls (fun idx => holeSetFixed fixed 0 x (idx + 1))
            (fun idx => fixed (idx + 1)) fun idx _ => by
              dsimp only [holeSetFixed]; exact ite_eq_right_iff.mpr (fun hc => absurd hc (Nat.succ_ne_zero idx))))
      have hsum_eq : ∀ xs : List α, (∀ x ∈ xs,
          krCountTrue P (List.map (fun ys => x :: ys) (holeSubSpace Ls (fun idx => fixed (idx + 1)))) =
            krCountTrue P (holeSubSpace (L :: Ls) (holeSetFixed fixed 0 x))) →
          krSumMap (fun x => krCountTrue P (List.map (fun ys => x :: ys)
            (holeSubSpace Ls (fun idx => fixed (idx + 1))))) xs =
            krSumMap (fun x => krCountTrue P (holeSubSpace (L :: Ls) (holeSetFixed fixed 0 x))) xs := by
        intro xs hc
        induction xs with
        | nil => rfl
        | cons x xs ih =>
            dsimp only [krSumMap]
            rw [hc x List.mem_cons_self, ih (fun y hy => hc y (List.mem_cons_of_mem _ hy))]
      exact hsum_eq L hcongr_x
  | L :: Ls, fixed, e' + 1, he₀, hfree, P => by
      have he' : e' < Ls.length := Nat.lt_of_succ_lt_succ he₀
      let xsL := L :: Ls
      have hget : xsL[e' + 1]'he₀ = Ls[e']'he' := rfl
      change krCountTrue P (holeSubSpace (L :: Ls) fixed) =
        krSumMap (fun x => krCountTrue P (holeSubSpace (L :: Ls) (holeSetFixed fixed (e' + 1) x))) (xsL[e' + 1]'he₀)
      rw [hget]
      have hshift : ∀ x : α,
          holeSubSpace Ls (fun idx => holeSetFixed fixed (e' + 1) x (idx + 1)) =
            holeSubSpace Ls (holeSetFixed (fun idx => fixed (idx + 1)) e' x) := by
        intro x
        exact holeSubSpace_congr Ls _ _ fun idx _ => by
          dsimp only [holeSetFixed]
          by_cases h : idx = e'
          · subst h; simp
          · have h1 : idx + 1 ≠ e' + 1 := by omega
            simp [h, h1]
      dsimp only [holeSubSpace]
      cases hf0 : fixed 0 with
      | some x₀ =>
          have hsf0 : ∀ x, holeSetFixed fixed (e' + 1) x 0 = some x₀ := fun x => by
            dsimp only [holeSetFixed]; simp [hf0]
          dsimp only
          rw [krCountTrue_map]
          have hih := holeSubSpace_fubini Ls (fun idx => fixed (idx + 1)) e' he' hfree (fun ys => P (x₀ :: ys))
          rw [hih]
          have hsum_eq : ∀ xs : List α,
              krSumMap (fun x => krCountTrue (fun ys => P (x₀ :: ys))
                (holeSubSpace Ls (holeSetFixed (fun idx => fixed (idx + 1)) e' x))) xs =
              krSumMap (fun x => krCountTrue P (holeSubSpace (L :: Ls) (holeSetFixed fixed (e' + 1) x))) xs := by
            intro xs
            induction xs with
            | nil => rfl
            | cons x xs ihx =>
                dsimp only [krSumMap]
                rw [ihx]
                congr 1
                dsimp only [holeSubSpace]
                rw [hsf0 x, krCountTrue_map, hshift x]
          exact hsum_eq (Ls[e']'he')
      | none =>
          have hsf0 : ∀ x, holeSetFixed fixed (e' + 1) x 0 = none := fun x => by
            dsimp only [holeSetFixed]; simp [hf0]
          dsimp only
          rw [krCountTrue_flatMap]
          have hinner : ∀ x₀ : α,
              krCountTrue P (List.map (fun ys => x₀ :: ys) (holeSubSpace Ls (fun idx => fixed (idx + 1)))) =
                krSumMap (fun x => krCountTrue (fun ys => P (x₀ :: ys))
                  (holeSubSpace Ls (holeSetFixed (fun idx => fixed (idx + 1)) e' x))) (Ls[e']'he') := by
            intro x₀
            rw [krCountTrue_map]
            exact holeSubSpace_fubini Ls (fun idx => fixed (idx + 1)) e' he' hfree (fun ys => P (x₀ :: ys))
          have hsum1 : krSumMap (fun x₀ => krCountTrue P (List.map (fun ys => x₀ :: ys)
                (holeSubSpace Ls (fun idx => fixed (idx + 1))))) L =
              krSumMap (fun x₀ => krSumMap (fun x => krCountTrue (fun ys => P (x₀ :: ys))
                (holeSubSpace Ls (holeSetFixed (fun idx => fixed (idx + 1)) e' x))) (Ls[e']'he')) L := by
            clear * - hinner
            induction L with
            | nil => rfl
            | cons x₀ L ihL => dsimp only [krSumMap]; rw [hinner x₀, ihL]
          rw [hsum1, krSumMap_comm]
          have hsum2 : ∀ xs : List α,
              krSumMap (fun x => krSumMap (fun x₀ => krCountTrue (fun ys => P (x₀ :: ys))
                (holeSubSpace Ls (holeSetFixed (fun idx => fixed (idx + 1)) e' x))) L) xs =
              krSumMap (fun x => krCountTrue P (holeSubSpace (L :: Ls) (holeSetFixed fixed (e' + 1) x))) xs := by
            intro xs
            induction xs with
            | nil => rfl
            | cons x xs ihx =>
                dsimp only [krSumMap]
                rw [ihx]
                congr 1
                symm
                dsimp only [holeSubSpace]
                rw [hsf0 x, krCountTrue_flatMap, hshift x]
                clear * -
                induction L with
                | nil => rfl
                | cons x₀ L ihL => dsimp only [krSumMap]; rw [krCountTrue_map, ihL]
          exact hsum2 (Ls[e']'he')

/-- Conditioning on free coordinate `e₀ := x` divides `holeSubSpace` cardinality by `(Ls[e₀]).length`. -/
theorem holeSubSpace_length_setFixed {α : Type} (Ls : List (List α))
    (fixed : Nat → Option α) {e₀ : Nat} (he₀ : e₀ < Ls.length) (hfree : fixed e₀ = none) (x : α) :
    (holeSubSpace Ls fixed).length =
      (Ls[e₀]'he₀).length * (holeSubSpace Ls (holeSetFixed fixed e₀ x)).length := by
  have h1 := holeSubSpace_fubini Ls fixed e₀ he₀ hfree (fun _ => true)
  rw [krCountTrue_eq_length_of_all_true _ (fun _ _ => rfl)] at h1
  have hlen_congr : ∀ xs : List α,
      krSumMap (fun y => krCountTrue (fun _ => true) (holeSubSpace Ls (holeSetFixed fixed e₀ y))) xs =
        krSumMap (fun _ => (holeSubSpace Ls (holeSetFixed fixed e₀ x)).length) xs := by
    have hconst : ∀ y : α,
        (holeSubSpace Ls (holeSetFixed fixed e₀ y)).length =
          (holeSubSpace Ls (holeSetFixed fixed e₀ x)).length := by
      intro y
      clear * -
      suffices hgen : ∀ (Ls' : List (List α)) (e₀' : Nat) (fixed' : Nat → Option α),
          (holeSubSpace Ls' (holeSetFixed fixed' e₀' y)).length =
            (holeSubSpace Ls' (holeSetFixed fixed' e₀' x)).length from hgen Ls e₀ fixed
      intro Ls'
      induction Ls' with
      | nil => intro _ _; rfl
      | cons L Ls ih =>
          intro e₀ fixed
          dsimp only [holeSubSpace]
          cases e₀ with
          | zero =>
              have h0y : holeSetFixed fixed 0 y 0 = some y := by dsimp only [holeSetFixed]; simp
              have h0x : holeSetFixed fixed 0 x 0 = some x := by dsimp only [holeSetFixed]; simp
              rw [h0y, h0x, List.length_map, List.length_map]
              have hc1 := holeSubSpace_congr Ls (fun idx => holeSetFixed fixed 0 y (idx + 1))
                (fun idx => fixed (idx + 1)) (fun idx _ => by dsimp only [holeSetFixed]; simp)
              have hc2 := holeSubSpace_congr Ls (fun idx => holeSetFixed fixed 0 x (idx + 1))
                (fun idx => fixed (idx + 1)) (fun idx _ => by dsimp only [holeSetFixed]; simp)
              rw [hc1, hc2]
          | succ e' =>
              have h0y : holeSetFixed fixed (e' + 1) y 0 = fixed 0 := by
                dsimp only [holeSetFixed]; exact ite_eq_right_iff.mpr (fun hc => absurd hc (Nat.succ_ne_zero e').symm)
              have h0x : holeSetFixed fixed (e' + 1) x 0 = fixed 0 := by
                dsimp only [holeSetFixed]; exact ite_eq_right_iff.mpr (fun hc => absurd hc (Nat.succ_ne_zero e').symm)
              rw [h0y, h0x]
              have hsh : ∀ z, holeSubSpace Ls (fun idx => holeSetFixed fixed (e' + 1) z (idx + 1)) =
                  holeSubSpace Ls (holeSetFixed (fun idx => fixed (idx + 1)) e' z) := fun z =>
                holeSubSpace_congr Ls _ _ fun idx _ => by
                  dsimp only [holeSetFixed]
                  by_cases h : idx = e'
                  · subst h; simp
                  · have h1 : idx + 1 ≠ e' + 1 := by omega
                    simp [h, h1]
              rw [hsh y, hsh x]
              have hih := ih e' (fun idx => fixed (idx + 1))
              cases fixed 0 with
              | some a => simp only [List.length_map, hih]
              | none =>
                  clear * - hih
                  induction L with
                  | nil => simp
                  | cons a L ihL => simp only [List.flatMap_cons, List.length_append, List.length_map, ihL, hih]
    intro xs
    induction xs with
    | nil => rfl
    | cons y ys ih =>
        dsimp only [krSumMap]
        rw [krCountTrue_eq_length_of_all_true _ (fun _ _ => rfl), hconst y, ih]
  rw [hlen_congr, krSumMap_const] at h1
  exact h1

private theorem krSumMap_one_special_le {α : Type} (xs : List α) {x₀ : α} (hx₀ : x₀ ∈ xs)
    (f : α → Nat) (U₀ U : Nat) (h0 : f x₀ ≤ U₀) (hle : ∀ x ∈ xs, f x ≤ U) :
    krSumMap f xs ≤ U₀ + (xs.length - 1) * U := by
  induction xs with
  | nil => cases hx₀
  | cons y ys ih =>
      dsimp only [krSumMap, List.length_cons]
      rw [Nat.add_sub_cancel]
      rcases List.mem_cons.mp hx₀ with rfl | hys
      · have hys_le : krSumMap f ys ≤ ys.length * U := by
          calc krSumMap f ys ≤ krSumMap (fun _ => U) ys :=
                krSumMap_le_sumMap ys (fun z hz => hle z (List.mem_cons_of_mem _ hz))
            _ = ys.length * U := krSumMap_const U ys
        omega
      · have h1 : 1 ≤ ys.length := List.length_pos_of_ne_nil (List.ne_nil_of_mem hys)
        have hih := ih hys (fun z hz => hle z (List.mem_cons_of_mem _ hz))
        have hfy := hle y List.mem_cons_self
        have hadd : U + (ys.length - 1) * U = ys.length * U := by
          calc U + (ys.length - 1) * U = (1 + (ys.length - 1)) * U := by ring
            _ = ys.length * U := by congr 1; omega
        omega

/-- Elementary exponential bound `2 * (A - 1) ^ A ≤ A ^ A` for `2 ≤ A`. -/
theorem kr_pred_pow_mul_two_le (A : Nat) (hA : 2 ≤ A) :
    2 * (A - 1) ^ A ≤ A ^ A := by
  have hbin : ∀ m x : Nat, x ^ m + m * x ^ (m - 1) ≤ (x + 1) ^ m := by
    intro m x
    induction m with
    | zero => simp
    | succ m ih =>
        cases m with
        | zero => simp
        | succ m' =>
            have hih' : x ^ (m' + 1) + (m' + 1) * x ^ m' ≤ (x + 1) ^ (m' + 1) := by
              simpa only [Nat.add_sub_cancel] using ih
            have hle : x ^ (m' + 2) + (m' + 2) * x ^ (m' + 1) ≤ (x + 1) ^ (m' + 2) := by
              calc x ^ (m' + 2) + (m' + 2) * x ^ (m' + 1)
                  ≤ x ^ (m' + 2) + (m' + 2) * x ^ (m' + 1) + (m' + 1) * x ^ m' := Nat.le_add_right _ _
                _ = (x + 1) * (x ^ (m' + 1) + (m' + 1) * x ^ m') := by
                    rw [Nat.pow_succ x (m' + 1)]; ring
                _ ≤ (x + 1) * (x + 1) ^ (m' + 1) := Nat.mul_le_mul_left (x + 1) hih'
                _ = (x + 1) ^ (m' + 2) := by rw [Nat.pow_succ (x + 1) (m' + 1), Nat.mul_comm]
            simpa only [Nat.add_sub_cancel] using hle
  have h1 := hbin A (A - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ A)] at h1
  have h2 : (A - 1) ^ A ≤ A * (A - 1) ^ (A - 1) := by
    cases A with
    | zero => omega
    | succ a =>
        rw [Nat.succ_sub_one, Nat.pow_succ']
        exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- Count of outcomes in `holeSubSpace` avoiding every hole-disjoint witness block of size `≤ k'`. -/
theorem holeSubSpace_blocks_avoid_count {n k' : Nat} (hn : 2 ^ 20 ≤ n) (G : SparseWPHPGraph n) :
    ∀ (blocks : List (List (Fin n × Fin (2 * n)))) (fixed : Nat → Option (Option (Fin (2 * n)))),
      (blocks.flatMap (fun b => b.map (fun pj => pj.1.val))).Nodup →
      (∀ b ∈ blocks, 1 ≤ b.length ∧ b.length ≤ k' ∧
        ∀ pj ∈ b, fixed pj.1.val = none ∧ some pj.2 ∈ holeOpts n G pj.1) →
      krCountTrue (fun u => !(blocks.any fun b => b.all fun pj => u[pj.1.val]? == some (some pj.2)))
        (holeSubSpace ((List.finRange n).map (holeOpts n G)) fixed) * (krQ0 n ^ k') ^ blocks.length ≤
          (krQ0 n ^ k' - 1) ^ blocks.length *
            (holeSubSpace ((List.finRange n).map (holeOpts n G)) fixed).length := by
  let Ls := (List.finRange n).map (holeOpts n G)
  have hLs_len : Ls.length = n := by dsimp only [Ls]; rw [List.length_map, List.length_finRange]
  have hR20 : 20 ≤ ceilLog2 n := by
    have h := ceilLog2_mono (2 ^ 20) n hn; rwa [ceilLog2_two_pow] at h
  have hQ0_pos : 1 ≤ krQ0 n := by
    dsimp only [krQ0, krD]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (by omega)
  intro blocks
  induction blocks with
  | nil =>
      intro fixed _ _
      simpa using krCountTrue_le_length (fun _ : List (Option (Fin (2 * n))) => true)
        (holeSubSpace Ls fixed)
  | cons b bs ihb =>
      intro fixed hflat_nd hprops
      have hb_props := hprops b List.mem_cons_self
      obtain ⟨hb_pos, hb_le, hb_mem⟩ := hb_props
      have hflat_split : (b.map (fun pj => pj.1.val)).Nodup ∧
          (bs.flatMap (fun b' => b'.map (fun pj => pj.1.val))).Nodup ∧
          (∀ x ∈ b.map (fun pj => pj.1.val), ∀ y ∈ bs.flatMap (fun b' => b'.map (fun pj => pj.1.val)),
            x ≠ y) := by
        rw [List.flatMap_cons] at hflat_nd
        exact List.nodup_append.mp hflat_nd
      have hpeel : ∀ (seg : List (Fin n × Fin (2 * n))) (fix : Nat → Option (Option (Fin (2 * n)))),
          (seg.map (fun pj => pj.1.val)).Nodup →
          (∀ pj ∈ seg, fix pj.1.val = none ∧ some pj.2 ∈ holeOpts n G pj.1) →
          (∀ b' ∈ bs, ∀ q ∈ b', fix q.1.val = none) →
          (∀ j ∈ bs.flatMap (fun b' => b'.map (fun pj => pj.1.val)), ∀ pj ∈ seg, pj.1.val ≠ j) →
          krCountTrue (fun u => !(seg.all (fun pj => u[pj.1.val]? == some (some pj.2)) ||
              bs.any fun b' => b'.all fun pj => u[pj.1.val]? == some (some pj.2)))
            (holeSubSpace Ls fix) * krQ0 n ^ seg.length * (krQ0 n ^ k') ^ bs.length ≤
          (krQ0 n ^ seg.length - 1) * (krQ0 n ^ k' - 1) ^ bs.length * (holeSubSpace Ls fix).length := by
        intro seg fix hseg_nd hseg_mem hbs_fix hseg_disj
        induction seg generalizing fix with
        | nil =>
            simp only [List.all_nil, Bool.true_or, Bool.not_true, List.length_nil, Nat.pow_zero,
              Nat.sub_self, Nat.zero_mul]
            rw [krCountTrue_eq_zero_of_all_false _ (fun _ _ => rfl)]
            simp
        | cons pj seg' ihseg =>
            obtain ⟨hj_free, hp_mem⟩ := hseg_mem pj List.mem_cons_self
            have hseg'_nd : (seg'.map (fun q => q.1.val)).Nodup := (List.nodup_cons.mp hseg_nd).2
            have hj_nin : pj.1.val ∉ seg'.map (fun q => q.1.val) := (List.nodup_cons.mp hseg_nd).1
            have hj_lt : pj.1.val < Ls.length := hLs_len.symm ▸ pj.1.isLt
            have hgetL : Ls[pj.1.val]'hj_lt = holeOpts n G pj.1 := by dsimp only [Ls]; simp
            have hLlen : (Ls[pj.1.val]'hj_lt).length = krQ0 n := by rw [hgetL]; exact holeOpts_length hn G pj.1
            have hfub := holeSubSpace_fubini Ls fix pj.1.val hj_lt hj_free
              (fun u => !((pj :: seg').all (fun q => u[q.1.val]? == some (some q.2)) ||
                bs.any fun b' => b'.all fun q => u[q.1.val]? == some (some q.2)))
            let Qsub := (holeSubSpace Ls (holeSetFixed fix pj.1.val (some pj.2))).length
            have hlen_fix : (holeSubSpace Ls fix).length = krQ0 n * Qsub := by
              have hl := holeSubSpace_length_setFixed Ls fix hj_lt hj_free (some pj.2)
              rwa [hLlen] at hl
            have hlen_eq : ∀ x, (holeSubSpace Ls (holeSetFixed fix pj.1.val x)).length = Qsub := fun x => by
              have hl := holeSubSpace_length_setFixed Ls fix hj_lt hj_free x
              rw [hLlen, hlen_fix] at hl
              exact (Nat.mul_left_cancel hQ0_pos hl).symm
            have hcase_match : krCountTrue (fun u =>
                !((pj :: seg').all (fun q => u[q.1.val]? == some (some q.2)) ||
                  bs.any fun b' => b'.all fun q => u[q.1.val]? == some (some q.2)))
                (holeSubSpace Ls (holeSetFixed fix pj.1.val (some pj.2))) *
                  krQ0 n ^ seg'.length * (krQ0 n ^ k') ^ bs.length ≤
                (krQ0 n ^ seg'.length - 1) * (krQ0 n ^ k' - 1) ^ bs.length * Qsub := by
              have heq_pred : ∀ u ∈ holeSubSpace Ls (holeSetFixed fix pj.1.val (some pj.2)),
                  (!((pj :: seg').all (fun q => u[q.1.val]? == some (some q.2)) ||
                    bs.any fun b' => b'.all fun q => u[q.1.val]? == some (some q.2))) =
                  (!(seg'.all (fun q => u[q.1.val]? == some (some q.2)) ||
                    bs.any fun b' => b'.all fun q => u[q.1.val]? == some (some q.2))) := by
                intro u hu
                have hp_fix := (mem_holeSubSpace_props Ls _ u hu).2 pj.1.val (some pj.2) hj_lt
                  (by dsimp only [holeSetFixed]; simp)
                have hall : (pj :: seg').all (fun q => u[q.1.val]? == some (some q.2)) =
                    seg'.all (fun q => u[q.1.val]? == some (some q.2)) := by
                  rw [List.all_cons, hp_fix, beq_self_eq_true, Bool.true_and]
                rw [hall]
              have hmono : krCountTrue (fun u =>
                  !((pj :: seg').all (fun q => u[q.1.val]? == some (some q.2)) ||
                    bs.any fun b' => b'.all fun q => u[q.1.val]? == some (some q.2)))
                  (holeSubSpace Ls (holeSetFixed fix pj.1.val (some pj.2))) ≤
                  krCountTrue (fun u =>
                    !(seg'.all (fun q => u[q.1.val]? == some (some q.2)) ||
                      bs.any fun b' => b'.all fun q => u[q.1.val]? == some (some q.2)))
                  (holeSubSpace Ls (holeSetFixed fix pj.1.val (some pj.2))) := by
                refine krCountTrue_mono _ fun u hu hp => ?_
                have := heq_pred u hu
                rwa [this] at hp
              have hseg'_mem : ∀ q ∈ seg',
                  holeSetFixed fix pj.1.val (some pj.2) q.1.val = none ∧
                    some q.2 ∈ holeOpts n G q.1 := fun q hq => by
                have hne : q.1.val ≠ pj.1.val := fun heq =>
                  hj_nin (List.mem_map.mpr ⟨q, hq, heq⟩)
                have h0 := hseg_mem q (List.mem_cons_of_mem _ hq)
                exact ⟨by dsimp only [holeSetFixed]; rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne)]; exact h0.1,
                  h0.2⟩
              have hseg'_disj : ∀ j ∈ bs.flatMap (fun b' => b'.map (fun q => q.1.val)),
                  ∀ q ∈ seg', q.1.val ≠ j := fun j hj q hq => hseg_disj j hj q (List.mem_cons_of_mem _ hq)
              have hbs'_fix : ∀ b' ∈ bs, ∀ q ∈ b', holeSetFixed fix pj.1.val (some pj.2) q.1.val = none := by
                intro b' hb' q hq
                have hne : q.1.val ≠ pj.1.val := fun heq =>
                  hseg_disj q.1.val (List.mem_flatMap.mpr ⟨b', hb', List.mem_map.mpr ⟨q, hq, rfl⟩⟩)
                    pj List.mem_cons_self heq.symm
                dsimp only [holeSetFixed]
                rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne)]
                exact hbs_fix b' hb' q hq
              have hih := ihseg (holeSetFixed fix pj.1.val (some pj.2)) hseg'_nd hseg'_mem hbs'_fix hseg'_disj
              calc krCountTrue _ _ * krQ0 n ^ seg'.length * (krQ0 n ^ k') ^ bs.length
                  ≤ krCountTrue _ (holeSubSpace Ls (holeSetFixed fix pj.1.val (some pj.2))) *
                      krQ0 n ^ seg'.length * (krQ0 n ^ k') ^ bs.length :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmono)
                _ ≤ (krQ0 n ^ seg'.length - 1) * (krQ0 n ^ k' - 1) ^ bs.length * Qsub := hih
            have hcase_any : ∀ x : Option (Fin (2 * n)),
                krCountTrue (fun u =>
                  !((pj :: seg').all (fun q => u[q.1.val]? == some (some q.2)) ||
                    bs.any fun b' => b'.all fun q => u[q.1.val]? == some (some q.2)))
                  (holeSubSpace Ls (holeSetFixed fix pj.1.val x)) *
                    krQ0 n ^ seg'.length * (krQ0 n ^ k') ^ bs.length ≤
                  krQ0 n ^ seg'.length * (krQ0 n ^ k' - 1) ^ bs.length * Qsub := by
              intro x
              have hmono : krCountTrue (fun u =>
                  !((pj :: seg').all (fun q => u[q.1.val]? == some (some q.2)) ||
                    bs.any fun b' => b'.all fun q => u[q.1.val]? == some (some q.2)))
                  (holeSubSpace Ls (holeSetFixed fix pj.1.val x)) ≤
                  krCountTrue (fun u =>
                    !(bs.any fun b' => b'.all fun q => u[q.1.val]? == some (some q.2)))
                  (holeSubSpace Ls (holeSetFixed fix pj.1.val x)) := by
                refine krCountTrue_mono _ fun u _ hp => ?_
                cases hb : bs.any fun b' => b'.all fun q => u[q.1.val]? == some (some q.2) with
                | false => rfl
                | true =>
                    have hor : ((pj :: seg').all (fun q => u[q.1.val]? == some (some q.2)) ||
                        bs.any fun b' => b'.all fun q => u[q.1.val]? == some (some q.2)) = true := by
                      rw [hb, Bool.or_true]
                    rw [hor] at hp; cases hp
              have hbs_props : ∀ b' ∈ bs, 1 ≤ b'.length ∧ b'.length ≤ k' ∧
                  ∀ q ∈ b', holeSetFixed fix pj.1.val x q.1.val = none ∧
                    some q.2 ∈ holeOpts n G q.1 := fun b' hb' => by
                obtain ⟨h1, h2, h3⟩ := hprops b' (List.mem_cons_of_mem _ hb')
                refine ⟨h1, h2, fun q hq => ?_⟩
                have hne : q.1.val ≠ pj.1.val := by
                  intro heq
                  exact hseg_disj q.1.val (List.mem_flatMap.mpr ⟨b', hb', List.mem_map.mpr ⟨q, hq, rfl⟩⟩)
                    pj List.mem_cons_self heq.symm
                exact ⟨by
                    dsimp only [holeSetFixed]
                    rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne)]
                    exact hbs_fix b' hb' q hq,
                  (h3 q hq).2⟩
              have hib := ihb (holeSetFixed fix pj.1.val x) hflat_split.2.1 hbs_props
              rw [hlen_eq x] at hib
              calc krCountTrue _ _ * krQ0 n ^ seg'.length * (krQ0 n ^ k') ^ bs.length
                  = (krCountTrue _ _ * (krQ0 n ^ k') ^ bs.length) * krQ0 n ^ seg'.length := by ring
                _ ≤ (krCountTrue (fun u => !(bs.any fun b' => b'.all fun q => u[q.1.val]? == some (some q.2)))
                      (holeSubSpace Ls (holeSetFixed fix pj.1.val x)) * (krQ0 n ^ k') ^ bs.length) *
                    krQ0 n ^ seg'.length :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmono)
                _ ≤ ((krQ0 n ^ k' - 1) ^ bs.length * Qsub) * krQ0 n ^ seg'.length :=
                    Nat.mul_le_mul_right _ hib
                _ = krQ0 n ^ seg'.length * (krQ0 n ^ k' - 1) ^ bs.length * Qsub := by ring
            let f := fun x => krCountTrue (fun u =>
                !((pj :: seg').all (fun q => u[q.1.val]? == some (some q.2)) ||
                  bs.any fun b' => b'.all fun q => u[q.1.val]? == some (some q.2)))
                (holeSubSpace Ls (holeSetFixed fix pj.1.val x)) *
                krQ0 n ^ seg'.length * (krQ0 n ^ k') ^ bs.length
            have hmem_L : some pj.2 ∈ Ls[pj.1.val]'hj_lt := by rw [hgetL]; exact hp_mem
            have hsum := krSumMap_one_special_le (Ls[pj.1.val]'hj_lt) hmem_L f
              ((krQ0 n ^ seg'.length - 1) * (krQ0 n ^ k' - 1) ^ bs.length * Qsub)
              (krQ0 n ^ seg'.length * (krQ0 n ^ k' - 1) ^ bs.length * Qsub)
              hcase_match (fun x _ => hcase_any x)
            have hmul_sum : krSumMap (fun x => krCountTrue (fun u =>
                  !((pj :: seg').all (fun q => u[q.1.val]? == some (some q.2)) ||
                    bs.any fun b' => b'.all fun q => u[q.1.val]? == some (some q.2)))
                  (holeSubSpace Ls (holeSetFixed fix pj.1.val x))) (Ls[pj.1.val]'hj_lt) *
                krQ0 n ^ seg'.length * (krQ0 n ^ k') ^ bs.length =
                krSumMap f (Ls[pj.1.val]'hj_lt) := by
              clear * -
              induction Ls[pj.1.val]'hj_lt with
              | nil => simp [krSumMap]
              | cons x xs ih => dsimp only [krSumMap, f]; rw [Nat.add_mul, Nat.add_mul, ih]
            have hrhs_eq : (krQ0 n ^ seg'.length - 1) * (krQ0 n ^ k' - 1) ^ bs.length * Qsub +
                (krQ0 n - 1) * (krQ0 n ^ seg'.length * (krQ0 n ^ k' - 1) ^ bs.length * Qsub) =
                (krQ0 n ^ (seg'.length + 1) - 1) * (krQ0 n ^ k' - 1) ^ bs.length * Qsub := by
              have hpow1 : 1 ≤ krQ0 n ^ seg'.length := Nat.one_le_pow _ _ hQ0_pos
              have hpow_s : krQ0 n ^ seg'.length + (krQ0 n - 1) * krQ0 n ^ seg'.length =
                  krQ0 n ^ (seg'.length + 1) := by
                calc krQ0 n ^ seg'.length + (krQ0 n - 1) * krQ0 n ^ seg'.length
                    = (1 + (krQ0 n - 1)) * krQ0 n ^ seg'.length := by ring
                  _ = krQ0 n * krQ0 n ^ seg'.length := by congr 1; omega
                  _ = krQ0 n ^ (seg'.length + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
              calc (krQ0 n ^ seg'.length - 1) * (krQ0 n ^ k' - 1) ^ bs.length * Qsub +
                  (krQ0 n - 1) * (krQ0 n ^ seg'.length * (krQ0 n ^ k' - 1) ^ bs.length * Qsub)
                  = ((krQ0 n ^ seg'.length - 1) + (krQ0 n - 1) * krQ0 n ^ seg'.length) *
                    ((krQ0 n ^ k' - 1) ^ bs.length * Qsub) := by ring
                _ = (krQ0 n ^ (seg'.length + 1) - 1) * ((krQ0 n ^ k' - 1) ^ bs.length * Qsub) := by
                    congr 1; omega
                _ = (krQ0 n ^ (seg'.length + 1) - 1) * (krQ0 n ^ k' - 1) ^ bs.length * Qsub := by ring
            have htotal : krSumMap f (Ls[pj.1.val]'hj_lt) ≤
                (krQ0 n ^ (seg'.length + 1) - 1) * (krQ0 n ^ k' - 1) ^ bs.length * Qsub := by
              rw [hLlen] at hsum
              exact Nat.le_trans hsum (Nat.le_of_eq hrhs_eq)
            rw [hfub]
            have hmul_krQ0 := Nat.mul_le_mul_left (krQ0 n) (hmul_sum ▸ htotal)
            calc krSumMap _ (Ls[pj.1.val]'hj_lt) * krQ0 n ^ (seg'.length + 1) * (krQ0 n ^ k') ^ bs.length
                = krQ0 n * (krSumMap _ (Ls[pj.1.val]'hj_lt) * krQ0 n ^ seg'.length * (krQ0 n ^ k') ^ bs.length) := by
                    rw [Nat.pow_succ]; ring
              _ ≤ krQ0 n * ((krQ0 n ^ (seg'.length + 1) - 1) * (krQ0 n ^ k' - 1) ^ bs.length * Qsub) := hmul_krQ0
              _ = (krQ0 n ^ (seg'.length + 1) - 1) * (krQ0 n ^ k' - 1) ^ bs.length * (holeSubSpace Ls fix).length := by
                    rw [hlen_fix]; ring
      have hb_peel := hpeel b fixed hflat_split.1 hb_mem
        (fun b' hb' q hq => ((hprops b' (List.mem_cons_of_mem _ hb')).2.2 q hq).1)
        (fun j hj q hq heq => hflat_split.2.2 q.1.val (List.mem_map.mpr ⟨q, hq, rfl⟩) j hj heq)
      have hb_pred_eq : (fun u : List (Option (Fin (2 * n))) =>
            !(List.any (b :: bs) fun b' => b'.all fun pj => u[pj.1.val]? == some (some pj.2))) =
          (fun u : List (Option (Fin (2 * n))) => !(b.all (fun pj => u[pj.1.val]? == some (some pj.2)) ||
            bs.any fun b' => b'.all fun pj => u[pj.1.val]? == some (some pj.2))) := rfl
      rw [hb_pred_eq]
      have hpow_lift : (krQ0 n ^ b.length - 1) * krQ0 n ^ (k' - b.length) ≤ krQ0 n ^ k' - 1 := by
        have h1 : 1 ≤ krQ0 n ^ b.length := Nat.one_le_pow _ _ hQ0_pos
        have h2 : 1 ≤ krQ0 n ^ (k' - b.length) := Nat.one_le_pow _ _ hQ0_pos
        have hmul : krQ0 n ^ b.length * krQ0 n ^ (k' - b.length) = krQ0 n ^ k' := by
          rw [← Nat.pow_add, Nat.add_sub_of_le hb_le]
        calc (krQ0 n ^ b.length - 1) * krQ0 n ^ (k' - b.length)
            = krQ0 n ^ b.length * krQ0 n ^ (k' - b.length) - krQ0 n ^ (k' - b.length) := by
              rw [Nat.sub_mul, Nat.one_mul]
          _ = krQ0 n ^ k' - krQ0 n ^ (k' - b.length) := by rw [hmul]
          _ ≤ krQ0 n ^ k' - 1 := Nat.sub_le_sub_left h2 _
      calc krCountTrue _ (holeSubSpace Ls fixed) * (krQ0 n ^ k') ^ (bs.length + 1)
          = (krCountTrue _ (holeSubSpace Ls fixed) * krQ0 n ^ b.length * (krQ0 n ^ k') ^ bs.length) *
              krQ0 n ^ (k' - b.length) := by
              rw [Nat.pow_succ (krQ0 n ^ k') bs.length]
              have hk'_eq : krQ0 n ^ b.length * krQ0 n ^ (k' - b.length) = krQ0 n ^ k' := by
                rw [← Nat.pow_add, Nat.add_sub_of_le hb_le]
              rw [← hk'_eq]; ring
        _ ≤ ((krQ0 n ^ b.length - 1) * (krQ0 n ^ k' - 1) ^ bs.length * (holeSubSpace Ls fixed).length) *
              krQ0 n ^ (k' - b.length) := Nat.mul_le_mul_right _ hb_peel
        _ = ((krQ0 n ^ b.length - 1) * krQ0 n ^ (k' - b.length)) *
              ((krQ0 n ^ k' - 1) ^ bs.length * (holeSubSpace Ls fixed).length) := by ring
        _ ≤ (krQ0 n ^ k' - 1) * ((krQ0 n ^ k' - 1) ^ bs.length * (holeSubSpace Ls fixed).length) :=
              Nat.mul_le_mul_right _ hpow_lift
        _ = (krQ0 n ^ k' - 1) ^ (bs.length + 1) * (holeSubSpace Ls fixed).length := by
              rw [Nat.pow_succ]; ring

/-! ## Section 2: Hall-Matching Expansion & Post-Restriction DAG Resolution Width Lower Bound -/

private theorem hall_matching_exists {α β : Type} [DecidableEq α] [DecidableEq β]
    [Inhabited β] (adj : α → β → Bool) :
    ∀ (m : Nat) (S : List α) (H : List β),
      S.length ≤ m → S.Nodup → H.Nodup →
      (∀ T : List α, T.Nodup → (∀ x ∈ T, x ∈ S) →
        T.length ≤ (H.filter (fun y => T.any (fun x => adj x y))).length) →
      ∃ w : α → β,
        (∀ x ∈ S, w x ∈ H ∧ adj x (w x) = true) ∧
        (∀ x₁ ∈ S, ∀ x₂ ∈ S, w x₁ = w x₂ → x₁ = x₂)
  | m, [], _, _, _, _, _ =>
      ⟨fun _ => default, ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩⟩
  | 0, x :: _, _, hle, _, _, _ => False.elim (by simp at hle)
  | m + 1, x₀ :: S', H, hle, hSnd, hHnd, hhall => by
      classical
      let S := x₀ :: S'
      by_cases htight : ∃ T : List α, T.Nodup ∧ 1 ≤ T.length ∧ T.length ≤ S'.length ∧
          (∀ x ∈ T, x ∈ S) ∧ (H.filter (fun y => T.any (fun x => adj x y))).length ≤ T.length
      · rcases htight with ⟨T, hTnd, hT1, hTS', hTsub, hNT_le⟩
        let H_T := H.filter (fun y => T.any (fun x => adj x y))
        have hNT_eq : H_T.length = T.length := Nat.le_antisymm hNT_le (hhall T hTnd hTsub)
        have hT_lt : T.length ≤ m := by simp only [List.length_cons] at hle; omega
        have hHT_nd : H_T.Nodup := List.Nodup.filter _ hHnd
        have hhall_T : ∀ U : List α, U.Nodup → (∀ x ∈ U, x ∈ T) →
            U.length ≤ (H_T.filter (fun y => U.any (fun x => adj x y))).length := by
          intro U hUnd hUsub
          have hU_S : ∀ x ∈ U, x ∈ S := fun x hx => hTsub x (hUsub x hx)
          have hNU_le := hhall U hUnd hU_S
          have hfilt_sub : ∀ y ∈ H.filter (fun y => U.any (fun x => adj x y)),
              y ∈ H_T.filter (fun y => U.any (fun x => adj x y)) := by
            intro y hy
            obtain ⟨hyH, hyU⟩ := List.mem_filter.mp hy
            obtain ⟨x, hxU, hadj⟩ := List.any_eq_true.mp hyU
            exact List.mem_filter.mpr
              ⟨List.mem_filter.mpr ⟨hyH, List.any_eq_true.mpr ⟨x, hUsub x hxU, hadj⟩⟩, hyU⟩
          exact Nat.le_trans hNU_le ((List.Nodup.filter _ hHnd).length_le_of_subset hfilt_sub)
        obtain ⟨w₁, hw₁_mem, hw₁_inj⟩ := hall_matching_exists adj m T H_T hT_lt hTnd hHT_nd hhall_T
        let T_rem := S.filter (fun x => !(memBool x T))
        let H_rem := H.filter (fun y => !(memBool y H_T))
        have hTrem_nd : T_rem.Nodup := List.Nodup.filter _ hSnd
        have hHrem_nd : H_rem.Nodup := List.Nodup.filter _ hHnd
        have hT_sub_split : ∀ x ∈ S, x ∈ T ++ T_rem := fun x hx => by
          by_cases hxT : x ∈ T
          · exact List.mem_append_left _ hxT
          · exact List.mem_append_right _
              (List.mem_filter.mpr ⟨hx, by simp [kr_memBool_false_iff.mpr hxT]⟩)
        have hS_le_split : S.length ≤ T.length + T_rem.length := by
          rw [← List.length_append]; exact hSnd.length_le_of_subset hT_sub_split
        have hTrem_sub_S : ∀ x ∈ T_rem, x ∈ S := fun x hx => (List.mem_filter.mp hx).1
        have hTU_split : ∀ x ∈ T ++ T_rem, x ∈ S := fun x hx => by
          rcases List.mem_append.mp hx with h1 | h2
          · exact hTsub x h1
          · exact hTrem_sub_S x h2
        have hTU_nd : (T ++ T_rem).Nodup := by
          refine List.nodup_append.mpr ⟨hTnd, hTrem_nd, fun x hxT y hxR heq => ?_⟩
          subst heq
          have hf := (List.mem_filter.mp hxR).2
          simp [kr_memBool_iff.mpr hxT] at hf
        have hsplit_eq : T.length + T_rem.length = S.length :=
          Nat.le_antisymm (by rw [← List.length_append]; exact hTU_nd.length_le_of_subset hTU_split)
            hS_le_split
        have hTrem_le : T_rem.length ≤ m := by
          have : S.length ≤ m + 1 := hle
          omega
        have hhall_rem : ∀ U : List α, U.Nodup → (∀ x ∈ U, x ∈ T_rem) →
            U.length ≤ (H_rem.filter (fun y => U.any (fun x => adj x y))).length := by
          intro U hUnd hUsub
          have hTU_sub : ∀ x ∈ T ++ U, x ∈ S := fun x hx => by
            rcases List.mem_append.mp hx with h1 | h2
            · exact hTsub x h1
            · exact hTrem_sub_S x (hUsub x h2)
          have hTU_nd' : (T ++ U).Nodup := by
            refine List.nodup_append.mpr ⟨hTnd, hUnd, fun x hxT y hyU heq => ?_⟩
            subst heq
            have hf := (List.mem_filter.mp (hUsub x hyU)).2
            simp [kr_memBool_iff.mpr hxT] at hf
          have hN_TU := hhall (T ++ U) hTU_nd' hTU_sub
          rw [List.length_append] at hN_TU
          have hN_sub : ∀ y ∈ H.filter (fun y => (T ++ U).any (fun x => adj x y)),
              y ∈ H_T ++ H_rem.filter (fun y => U.any (fun x => adj x y)) := by
            intro y hy
            obtain ⟨hyH, hyTU⟩ := List.mem_filter.mp hy
            by_cases hyHT : y ∈ H_T
            · exact List.mem_append_left _ hyHT
            · obtain ⟨x, hxTU, hadj⟩ := List.any_eq_true.mp hyTU
              rcases List.mem_append.mp hxTU with hxT | hxU
              · exact False.elim (hyHT (List.mem_filter.mpr
                  ⟨hyH, List.any_eq_true.mpr ⟨x, hxT, hadj⟩⟩))
              · exact List.mem_append_right _ (List.mem_filter.mpr
                  ⟨List.mem_filter.mpr ⟨hyH, by simp [kr_memBool_false_iff.mpr hyHT]⟩,
                    List.any_eq_true.mpr ⟨x, hxU, hadj⟩⟩)
          have hN_le : (H.filter (fun y => (T ++ U).any (fun x => adj x y))).length ≤
              H_T.length + (H_rem.filter (fun y => U.any (fun x => adj x y))).length := by
            rw [← List.length_append]
            exact (List.Nodup.filter _ hHnd).length_le_of_subset hN_sub
          omega
        obtain ⟨w₂, hw₂_mem, hw₂_inj⟩ := hall_matching_exists adj m T_rem H_rem hTrem_le hTrem_nd hHrem_nd hhall_rem
        refine ⟨fun x => if memBool x T then w₁ x else w₂ x, ?_, ?_⟩
        · intro x hx
          by_cases hxT : x ∈ T
          · simp only [kr_memBool_iff.mpr hxT, ↓reduceIte]
            have h := hw₁_mem x hxT
            exact ⟨(List.mem_filter.mp h.1).1, h.2⟩
          · simp only [kr_memBool_false_iff.mpr hxT, Bool.false_eq_true, ↓reduceIte]
            have hxR : x ∈ T_rem := List.mem_filter.mpr ⟨hx, by simp [kr_memBool_false_iff.mpr hxT]⟩
            have h := hw₂_mem x hxR
            exact ⟨(List.mem_filter.mp h.1).1, h.2⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          by_cases h1 : x₁ ∈ T <;> by_cases h2 : x₂ ∈ T
          · simp only [kr_memBool_iff.mpr h1, kr_memBool_iff.mpr h2, ↓reduceIte] at heq
            exact hw₁_inj x₁ h1 x₂ h2 heq
          · simp only [kr_memBool_iff.mpr h1, kr_memBool_false_iff.mpr h2, Bool.false_eq_true,
              ↓reduceIte] at heq
            have hm1 := (hw₁_mem x₁ h1).1
            have hx₂R : x₂ ∈ T_rem := List.mem_filter.mpr ⟨hx₂, by simp [kr_memBool_false_iff.mpr h2]⟩
            have hm2 := (hw₂_mem x₂ hx₂R).1
            have hf := (List.mem_filter.mp hm2).2
            rw [← heq] at hf
            simp [kr_memBool_iff.mpr hm1] at hf
          · simp only [kr_memBool_false_iff.mpr h1, kr_memBool_iff.mpr h2, Bool.false_eq_true,
              ↓reduceIte] at heq
            have hm2 := (hw₁_mem x₂ h2).1
            have hx₁R : x₁ ∈ T_rem := List.mem_filter.mpr ⟨hx₁, by simp [kr_memBool_false_iff.mpr h1]⟩
            have hm1 := (hw₂_mem x₁ hx₁R).1
            have hf := (List.mem_filter.mp hm1).2
            rw [heq] at hf
            simp [kr_memBool_iff.mpr hm2] at hf
          · simp only [kr_memBool_false_iff.mpr h1, kr_memBool_false_iff.mpr h2,
              Bool.false_eq_true, ↓reduceIte] at heq
            have hx₁R : x₁ ∈ T_rem := List.mem_filter.mpr ⟨hx₁, by simp [kr_memBool_false_iff.mpr h1]⟩
            have hx₂R : x₂ ∈ T_rem := List.mem_filter.mpr ⟨hx₂, by simp [kr_memBool_false_iff.mpr h2]⟩
            exact hw₂_inj x₁ hx₁R x₂ hx₂R heq
      · have hx₀_hall := hhall [x₀] (List.nodup_singleton x₀) (fun x hx => by
          rw [List.mem_singleton] at hx; subst hx; exact List.mem_cons_self)
        simp only [List.length_singleton, List.any_cons, List.any_nil, Bool.or_false] at hx₀_hall
        have hne_nil : H.filter (fun y => adj x₀ y) ≠ [] :=
          List.ne_nil_of_length_pos (by omega)
        obtain ⟨y₀, hy₀_cons⟩ := List.exists_mem_of_ne_nil _ hne_nil
        obtain ⟨hy₀H, hy₀_adj⟩ := List.mem_filter.mp hy₀_cons
        let H' := H.filter (fun y => decide (y ≠ y₀))
        have hS'nd : S'.Nodup := (List.nodup_cons.mp hSnd).2
        have hx₀_nin : x₀ ∉ S' := (List.nodup_cons.mp hSnd).1
        have hH'nd : H'.Nodup := List.Nodup.filter _ hHnd
        have hS'le : S'.length ≤ m := by simp only [List.length_cons] at hle; omega
        have hhall_S' : ∀ U : List α, U.Nodup → (∀ x ∈ U, x ∈ S') →
            U.length ≤ (H'.filter (fun y => U.any (fun x => adj x y))).length := by
          intro U hUnd hUsub
          by_cases hU0 : U.length = 0
          · rw [hU0]; exact Nat.zero_le _
          · have hU1 : 1 ≤ U.length := Nat.pos_of_ne_zero hU0
            have hUS' : U.length ≤ S'.length := hUnd.length_le_of_subset hUsub
            have hU_S : ∀ x ∈ U, x ∈ S := fun x hx => List.mem_cons_of_mem _ (hUsub x hx)
            have hNU_strict : U.length < (H.filter (fun y => U.any (fun x => adj x y))).length := by
              by_contra hleU
              exact htight ⟨U, hUnd, hU1, hUS', hU_S, Nat.le_of_not_gt hleU⟩
            have hNU_sub : ∀ y ∈ H.filter (fun y => U.any (fun x => adj x y)),
                y ∈ y₀ :: H'.filter (fun y => U.any (fun x => adj x y)) := by
              intro y hy
              obtain ⟨hyH, hyU⟩ := List.mem_filter.mp hy
              by_cases hy0 : y = y₀
              · subst hy0; exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_filter.mpr
                  ⟨List.mem_filter.mpr ⟨hyH, decide_eq_true hy0⟩, hyU⟩)
            have hNU_le := (List.Nodup.filter _ hHnd).length_le_of_subset hNU_sub
            dsimp only [List.length_cons] at hNU_le
            omega
        obtain ⟨w', hw'_mem, hw'_inj⟩ := hall_matching_exists adj m S' H' hS'le hS'nd hH'nd hhall_S'
        refine ⟨fun x => if x = x₀ then y₀ else w' x, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxS'
          · simp only [↓reduceIte]; exact ⟨hy₀H, hy₀_adj⟩
          · have hne : x ≠ x₀ := fun h => hx₀_nin (h ▸ hxS')
            simp only [hne, ↓reduceIte]
            have h := hw'_mem x hxS'
            exact ⟨(List.mem_filter.mp h.1).1, h.2⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          rcases List.mem_cons.mp hx₁ with hx₁0 | hx₁' <;> rcases List.mem_cons.mp hx₂ with hx₂0 | hx₂'
          · exact hx₁0.trans hx₂0.symm
          · have hne : x₂ ≠ x₀ := fun h => hx₀_nin (h ▸ hx₂')
            simp only [hx₁0, ↓reduceIte, hne] at heq
            have hf := (List.mem_filter.mp (hw'_mem x₂ hx₂').1).2
            rw [← heq] at hf; simp at hf
          · have hne : x₁ ≠ x₀ := fun h => hx₀_nin (h ▸ hx₁')
            simp only [hx₂0, hne, ↓reduceIte] at heq
            have hf := (List.mem_filter.mp (hw'_mem x₁ hx₁').1).2
            rw [heq] at hf; simp at hf
          · have hne₁ : x₁ ≠ x₀ := fun h => hx₀_nin (h ▸ hx₁')
            have hne₂ : x₂ ≠ x₀ := fun h => hx₀_nin (h ▸ hx₂')
            simp only [hne₁, hne₂, ↓reduceIte] at heq
            exact hw'_inj x₁ hx₁' x₂ hx₂' heq

private def krGoodForPigeons {n : Nat} (_hn0 : 0 < n) (G : SparseWPHPGraph n)
    (u : List (Option (Fin (2 * n)))) (I : List (Fin (2 * n))) (a : Assignment (2 * n * n)) : Prop :=
  (∀ (p₁ p₂ : Fin (2 * n)) (j : Fin n), p₁.val < p₂.val →
    (!(a (wphpVar (2 * n) n p₁ j) && a (wphpVar (2 * n) n p₂ j))) = true) ∧
  ∀ p ∈ I, ∃ j ∈ openHoles n u, G.adj p j = true ∧ a (wphpVar (2 * n) n p j) = true

private def wphpGraphAtMostCost {n : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (u : List (Option (Fin (2 * n)))) (k : Nat) (C : Clause (2 * n * n)) : Prop :=
  ∃ I : List (Fin (2 * n)), I.Nodup ∧ I.length ≤ k ∧
    ∀ a : Assignment (2 * n * n), krGoodForPigeons hn0 G u I a → Clause.eval C a = true

private theorem nodup_dedupLits_local {α : Type} [DecidableEq α] :
    ∀ xs : List α, (dedupLits xs).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
      dsimp only [dedupLits]
      by_cases hx : memBool x xs = true
      · simp only [hx, ↓reduceIte]; exact nodup_dedupLits_local xs
      · have hxf : memBool x xs = false := Bool.eq_false_iff.mpr hx
        simp only [hxf, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
        exact ⟨fun hm => (kr_memBool_false_iff.mp hxf) (mem_dedupLits.mp hm), nodup_dedupLits_local xs⟩

private theorem length_dedupLits_le_local {α : Type} [DecidableEq α] :
    ∀ xs : List α, (dedupLits xs).length ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
      dsimp only [dedupLits]
      by_cases hx : memBool x xs = true
      · simp only [hx, ↓reduceIte, List.length_cons]
        exact Nat.le_trans (length_dedupLits_le_local xs) (Nat.le_succ _)
      · have hxf : memBool x xs = false := Bool.eq_false_iff.mpr hx
        simp only [hxf, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        exact Nat.succ_le_succ (length_dedupLits_le_local xs)

private theorem clause_eval_dedupLits_local {N : Nat} (c : Clause N) (a : Assignment N) :
    Clause.eval (dedupLits c) a = Clause.eval c a := by
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval, List.any_eq_true]
  exact ⟨fun ⟨l, hl, hla⟩ => ⟨l, mem_dedupLits.mp hl, hla⟩,
    fun ⟨l, hl, hla⟩ => ⟨l, mem_dedupLits.mpr hl, hla⟩⟩

/-- Hole-injectivity of `a` is preserved under patching with `holeRes n hn0 G u`. -/
theorem patchAssign_holeRes_inj {n : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (u : List (Option (Fin (2 * n)))) (a : Assignment (2 * n * n))
    (hinj : ∀ (p₁ p₂ : Fin (2 * n)) (j : Fin n), p₁.val < p₂.val →
      (!(a (wphpVar (2 * n) n p₁ j) && a (wphpVar (2 * n) n p₂ j))) = true)
    (p₁ p₂ : Fin (2 * n)) (j : Fin n) (hlt : p₁.val < p₂.val) :
    (!(patchAssign (holeRes n hn0 G u) a (wphpVar (2 * n) n p₁ j) &&
      patchAssign (holeRes n hn0 G u) a (wphpVar (2 * n) n p₂ j))) = true := by
  have hle_orig : ∀ p : Fin (2 * n), G.adj p j = true → u[j.val]? = some none ∨ u[j.val]? = none →
      patchAssign (holeRes n hn0 G u) a (wphpVar (2 * n) n p j) = a (wphpVar (2 * n) n p j) := by
    intro p hadj hnone
    dsimp only [patchAssign]
    rw [holeRes_of_adj hn0 G u p j hadj]
    rcases hnone with h | h <;> simp [h]
  by_cases h1 : G.adj p₁ j = false
  · dsimp only [patchAssign]
    rw [holeRes_of_nadj hn0 G u p₁ j h1]
    simp
  · have h1t : G.adj p₁ j = true := Bool.eq_true_of_not_eq_false h1
    by_cases h2 : G.adj p₂ j = false
    · dsimp only [patchAssign]
      rw [holeRes_of_nadj hn0 G u p₂ j h2]
      simp
    · have h2t : G.adj p₂ j = true := Bool.eq_true_of_not_eq_false h2
      cases hu : u[j.val]? with
      | none =>
          rw [hle_orig p₁ h1t (Or.inr hu), hle_orig p₂ h2t (Or.inr hu)]
          exact hinj p₁ p₂ j hlt
      | some o =>
          cases o with
          | none =>
              rw [hle_orig p₁ h1t (Or.inl hu), hle_orig p₂ h2t (Or.inl hu)]
              exact hinj p₁ p₂ j hlt
          | some p' =>
              by_cases hp1 : p₁ = p'
              · have hp2 : p₂ ≠ p' := fun h => Nat.ne_of_lt hlt (congrArg Fin.val (hp1.trans h.symm))
                dsimp only [patchAssign]
                rw [holeRes_of_adj hn0 G u p₂ j h2t, hu]
                simp [hp2]
              · dsimp only [patchAssign]
                rw [holeRes_of_adj hn0 G u p₁ j h1t, hu]
                simp [hp1]

private def wphpGraphPseudoReduction {n : Nat} (hn : 2 ^ 20 ≤ n) (G : SparseWPHPGraph n)
    {u : List (Option (Fin (2 * n)))} (hG : GoodHoleOutcome G u) :
    MeasurePseudoReductionOp
      (applyResCNF (holeRes n (by omega) G u) (wphpSurplusCNF (2 * n) n))
      (clauseLineLang (2 * n * n)) (n / 96) 2 where
  AtMostCost := wphpGraphAtMostCost (by omega) G u
  lo := n / 96
  hi := 2 * (n / 96)
  lo_to_hi := fun _ ⟨I, hnd, hlen, ha⟩ => ⟨I, hnd, by omega, ha⟩
  axiom_cost := fun cs hcs_len hcs_mem line hsound => by
    have hn0 : 0 < n := by omega
    cases cs with
    | nil =>
        refine ⟨[], List.nodup_nil, Nat.zero_le _, fun a _ => ?_⟩
        exact hsound a (fun _ h => by cases h)
    | cons c rest =>
        cases rest with
        | nil =>
            have hc_mem : c ∈ applyResCNF (holeRes n hn0 G u) (wphpSurplusCNF (2 * n) n) :=
              hcs_mem c List.mem_cons_self
            dsimp only [applyResCNF] at hc_mem
            obtain ⟨c₀, hc₀_mem, hc₀_res⟩ := List.mem_filterMap.mp hc_mem
            dsimp only [wphpSurplusCNF, weakPhpCNF] at hc₀_mem
            rcases List.mem_append.mp hc₀_mem with htot | hinj_mem
            · obtain ⟨p, _, rfl⟩ := List.mem_map.mp htot
              refine ⟨[p], List.nodup_singleton p, by simp only [List.length_singleton]; omega,
                fun a hgood => ?_⟩
              refine hsound a fun c' hc' => ?_
              rw [List.mem_singleton] at hc'; subst hc'
              have hpa : Clause.eval (weakPhpTotalityClause (2 * n) n p)
                  (patchAssign (holeRes n hn0 G u) a) = true := by
                obtain ⟨j, hj_open, hadj, ha_true⟩ := hgood.2 p List.mem_cons_self
                simp only [weakPhpTotalityClause, Clause.eval, List.any_eq_true, List.mem_map,
                  List.mem_finRange, true_and, Lit.eval, beq_iff_eq]
                refine ⟨⟨wphpVar (2 * n) n p j, true⟩, ⟨j, rfl⟩, ?_⟩
                dsimp only [patchAssign]
                rw [holeRes_of_adj hn0 G u p j hadj]
                have hnone : u[j.val]? = some none := by
                  have hf := (List.mem_filter.mp hj_open).2
                  simpa using hf
                rw [hnone]
                exact ha_true
              have hrc := applyResClause_eval (holeRes n hn0 G u)
                (weakPhpTotalityClause (2 * n) n p) a
              rw [hc₀_res] at hrc
              exact hrc.trans hpa
            · obtain ⟨p₁, _, hp₁_mem⟩ := List.mem_flatMap.mp hinj_mem
              obtain ⟨p₂, hp₂_mem, hp₂_flat⟩ := List.mem_flatMap.mp hp₁_mem
              have hlt : p₁.val < p₂.val := of_decide_eq_true (List.mem_filter.mp hp₂_mem).2
              obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp₂_flat
              refine ⟨[], List.nodup_nil, Nat.zero_le _, fun a hgood => ?_⟩
              refine hsound a fun c' hc' => ?_
              rw [List.mem_singleton] at hc'; subst hc'
              have hpa : Clause.eval (weakPhpInjectivityClause (2 * n) n p₁ p₂ j)
                  (patchAssign (holeRes n hn0 G u) a) = true := by
                have hinj := patchAssign_holeRes_inj hn0 G u a hgood.1 p₁ p₂ j hlt
                simp only [weakPhpInjectivityClause, Clause.eval, List.any_cons, List.any_nil,
                  Bool.or_false, Lit.eval, Bool.bne_false, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq]
                change patchAssign (holeRes n hn0 G u) a (wphpVar (2 * n) n p₁ j) = false ∨
                  patchAssign (holeRes n hn0 G u) a (wphpVar (2 * n) n p₂ j) = false
                cases hv1 : patchAssign (holeRes n hn0 G u) a (wphpVar (2 * n) n p₁ j) with
                | false => exact Or.inl rfl
                | true =>
                    rw [hv1, Bool.true_and] at hinj
                    simp only [Bool.not_eq_true'] at hinj
                    exact Or.inr hinj
              have hrc := applyResClause_eval (holeRes n hn0 G u)
                (weakPhpInjectivityClause (2 * n) n p₁ p₂ j) a
              rw [hc₀_res] at hrc
              exact hrc.trans hpa
        | cons _ _ => simp at hcs_len
  infer_subadditive := fun deps line hlen hcosts hsound => by
    have hn0 : 0 < n := by omega
    cases deps with
    | nil => exact ⟨[], List.nodup_nil, Nat.zero_le _, fun a _ => hsound a (fun _ h => by cases h)⟩
    | cons d₁ ds =>
        cases ds with
        | nil =>
            obtain ⟨I, hnd, hI, ha⟩ := hcosts d₁ List.mem_cons_self
            refine ⟨I, hnd, by omega, fun a hgood => ?_⟩
            exact hsound a fun d hd => by rw [List.mem_singleton] at hd; subst hd; exact ha a hgood
        | cons d₂ ds' =>
            cases ds' with
            | nil =>
                obtain ⟨I₁, _, hI₁, ha₁⟩ := hcosts d₁ List.mem_cons_self
                obtain ⟨I₂, _, hI₂, ha₂⟩ := hcosts d₂ (List.mem_cons_of_mem _ List.mem_cons_self)
                refine ⟨dedupLits (I₁ ++ I₂), nodup_dedupLits_local _,
                  Nat.le_trans (length_dedupLits_le_local _) (by rw [List.length_append]; omega),
                  fun a ⟨hinj, htot⟩ => ?_⟩
                refine hsound a fun d hd => ?_
                rcases List.mem_cons.mp hd with rfl | hd'
                · exact ha₁ a ⟨hinj, fun p hp => htot p (mem_dedupLits.mpr (List.mem_append_left _ hp))⟩
                · rw [List.mem_singleton] at hd'; subst hd'
                  exact ha₂ a ⟨hinj, fun p hp => htot p (mem_dedupLits.mpr (List.mem_append_right _ hp))⟩
            | cons _ _ => simp at hlen
  bot_heavy := fun ⟨I, hnd, hlen, ha⟩ => by
    have hn0 : 0 < n := by omega
    have hHnd : (openHoles n u).Nodup := List.Nodup.filter _ (List.nodup_finRange n)
    have hhall : ∀ T : List (Fin (2 * n)), T.Nodup → (∀ p ∈ T, p ∈ I) →
        T.length ≤ ((openHoles n u).filter (fun j => T.any (fun p => G.adj p j))).length := by
      intro T hTnd hTsub
      by_cases hT0 : T.length = 0
      · rw [hT0]; exact Nat.zero_le _
      · have hT1 : 1 ≤ T.length := Nat.pos_of_ne_zero hT0
        have hTle : T.length ≤ n / 32 := Nat.le_trans (hTnd.length_le_of_subset hTsub) (by omega)
        exact Nat.le_trans (by omega) (hG.2.2 T hTnd hT1 hTle)
    let _ : Inhabited (Fin n) := ⟨⟨0, hn0⟩⟩
    obtain ⟨w, hw_mem, hw_inj⟩ := hall_matching_exists G.adj I.length I (openHoles n u)
      (Nat.le_refl _) hnd hHnd hhall
    let a₀ : Assignment (2 * n * n) := fun v =>
      I.any (fun p => decide (v = wphpVar (2 * n) n p (w p)))
    have hgood : krGoodForPigeons hn0 G u I a₀ := by
      refine ⟨fun p₁ p₂ j hlt => ?_, fun p hp => ?_⟩
      · by_cases ha1 : a₀ (wphpVar (2 * n) n p₁ j) = true
        · have ha2 : a₀ (wphpVar (2 * n) n p₂ j) = false := by
            cases h2 : a₀ (wphpVar (2 * n) n p₂ j) with
            | false => rfl
            | true =>
                exfalso
                obtain ⟨q₁, hq₁I, hq₁⟩ := List.any_eq_true.mp ha1
                obtain ⟨q₂, hq₂I, hq₂⟩ := List.any_eq_true.mp h2
                obtain ⟨hp₁, hw₁⟩ := wphpVar_inj (of_decide_eq_true hq₁)
                obtain ⟨hp₂, hw₂⟩ := wphpVar_inj (of_decide_eq_true hq₂)
                have hweq : w q₁ = w q₂ := hw₁.symm.trans hw₂
                have hqeq : q₁ = q₂ := hw_inj q₁ hq₁I q₂ hq₂I hweq
                have hpeq : p₁ = p₂ := hp₁.trans (hqeq ▸ hp₂.symm)
                exact Nat.ne_of_lt hlt (congrArg Fin.val hpeq)
          rw [ha1, ha2]; rfl
        · have ha1f : a₀ (wphpVar (2 * n) n p₁ j) = false := Bool.eq_false_iff.mpr ha1
          rw [ha1f]; rfl
      · exact ⟨w p, (hw_mem p hp).1, (hw_mem p hp).2,
          List.any_eq_true.mpr ⟨p, hp, decide_eq_true rfl⟩⟩
    have hbot := ha a₀ hgood
    cases hbot
  small_line_gap := fun C hmeas ⟨I, hInd, hIlen, ha⟩ => by
    have hn0 : 0 < n := by omega
    change clauseWidth C ≤ n / 96 at hmeas
    let C' := dedupLits C
    have hC'len : C'.length ≤ n / 96 := hmeas
    let H_avoid := C'.map (fun l => decodeWphpHole hn0 l.var)
    have hHav_len : H_avoid.length ≤ n / 96 := by simpa [H_avoid] using hC'len
    let H := openHoles n u
    have hHnd : H.Nodup := List.Nodup.filter _ (List.nodup_finRange n)
    let P_m (m : Nat) : Prop := ∃ S : List (Fin (2 * n)), S.Nodup ∧ S.length = m ∧
      (∀ p ∈ S, p ∈ I) ∧
      (H.filter (fun j => !(memBool j H_avoid) && S.any (fun p => G.adj p j))).length ≤ S.length
    have hP0 : P_m 0 := ⟨[], List.nodup_nil, rfl, (fun _ h => nomatch h), by simp⟩
    obtain ⟨mStar, hmStar_le, ⟨S, hSnd, hSlen, hSI, hS_tight⟩, hmStar_max⟩ :=
      kr_exists_max_nat P_m I.length hP0
    have hS_le_lo : S.length ≤ n / 96 := by
      by_cases hS0 : S.length = 0
      · rw [hS0]; exact Nat.zero_le _
      · have hS1 : 1 ≤ S.length := Nat.pos_of_ne_zero hS0
        have hSle : S.length ≤ n / 32 := by omega
        have hexp := hG.2.2 S hSnd hS1 hSle
        have hsplit : ∀ j ∈ H.filter (fun j => S.any (fun p => G.adj p j)),
            j ∈ H_avoid ++ H.filter (fun j => !(memBool j H_avoid) && S.any (fun p => G.adj p j)) := by
          intro j hj
          obtain ⟨hjH, hjS⟩ := List.mem_filter.mp hj
          by_cases hja : j ∈ H_avoid
          · exact List.mem_append_left _ hja
          · exact List.mem_append_right _
              (List.mem_filter.mpr ⟨hjH, by simp [kr_memBool_false_iff.mpr hja, hjS]⟩)
        have hle_sum : ((openHoles n u).filter (fun j => S.any (fun p => G.adj p j))).length ≤
            H_avoid.length +
              (H.filter (fun j => !(memBool j H_avoid) && S.any (fun p => G.adj p j))).length := by
          rw [← List.length_append]
          exact (List.Nodup.filter _ hHnd).length_le_of_subset hsplit
        omega
    refine ⟨S, hSnd, hS_le_lo, fun a hgoodS => ?_⟩
    by_contra hc_not_true
    have hc_false : Clause.eval C a = false := Bool.eq_false_iff.mpr hc_not_true
    have hc'_false : Clause.eval C' a = false :=
      (clause_eval_dedupLits_local C a).trans hc_false
    let I_rem := I.filter (fun p => !(memBool p S))
    let H_avail := H.filter (fun j => !(memBool j H_avoid) && !(S.any (fun p => G.adj p j)))
    have hIrem_nd : I_rem.Nodup := List.Nodup.filter _ hInd
    have hHavail_nd : H_avail.Nodup := List.Nodup.filter _ hHnd
    have hhall_rem : ∀ T : List (Fin (2 * n)), T.Nodup → (∀ p ∈ T, p ∈ I_rem) →
        T.length ≤ (H_avail.filter (fun j => T.any (fun p => G.adj p j))).length := by
      intro T hTnd hTsub
      by_cases hT0 : T.length = 0
      · rw [hT0]; exact Nat.zero_le _
      · have hT1 : 1 ≤ T.length := Nat.pos_of_ne_zero hT0
        let U := S ++ T
        have hUnd : U.Nodup := by
          refine List.nodup_append.mpr ⟨hSnd, hTnd, fun p hpS q hqT heq => ?_⟩
          subst heq
          have hf := (List.mem_filter.mp (hTsub p hqT)).2
          simp [kr_memBool_iff.mpr hpS] at hf
        have hUI : ∀ p ∈ U, p ∈ I := fun p hp => by
          rcases List.mem_append.mp hp with hpS | hpT
          · exact hSI p hpS
          · exact (List.mem_filter.mp (hTsub p hpT)).1
        have hUlen_le : U.length ≤ I.length := hUnd.length_le_of_subset hUI
        have hU_gt : U.length <
            (H.filter (fun j => !(memBool j H_avoid) && U.any (fun p => G.adj p j))).length := by
          by_contra hleU
          have hPU : P_m U.length := ⟨U, hUnd, rfl, hUI, Nat.le_of_not_gt hleU⟩
          have hle_max := hmStar_max U.length hUlen_le hPU
          rw [List.length_append, hSlen] at hle_max
          omega
        have hsplitU :
            ∀ j ∈ H.filter (fun j => !(memBool j H_avoid) && U.any (fun p => G.adj p j)),
            j ∈ H.filter (fun j => !(memBool j H_avoid) && S.any (fun p => G.adj p j)) ++
              H_avail.filter (fun j => T.any (fun p => G.adj p j)) := by
          intro j hj
          obtain ⟨hjH, hjcond⟩ := List.mem_filter.mp hj
          simp only [Bool.and_eq_true] at hjcond
          by_cases hjS : S.any (fun p => G.adj p j) = true
          · exact List.mem_append_left _
              (List.mem_filter.mpr ⟨hjH, by simp [hjcond.1, hjS]⟩)
          · have hjSf : S.any (fun p => G.adj p j) = false := Bool.eq_false_iff.mpr hjS
            obtain ⟨p, hpU, hadj⟩ := List.any_eq_true.mp hjcond.2
            have hpT : p ∈ T := by
              rcases List.mem_append.mp hpU with hpS | hpT
              · have ht : S.any (fun p => G.adj p j) = true := List.any_eq_true.mpr ⟨p, hpS, hadj⟩
                rw [ht] at hjSf; cases hjSf
              · exact hpT
            exact List.mem_append_right _ (List.mem_filter.mpr
              ⟨List.mem_filter.mpr ⟨hjH, by simp [hjcond.1, hjSf]⟩,
                List.any_eq_true.mpr ⟨p, hpT, hadj⟩⟩)
        have hNU_le := (List.Nodup.filter _ hHnd).length_le_of_subset hsplitU
        rw [List.length_append] at hNU_le
        rw [List.length_append] at hU_gt
        omega
    let _ : Inhabited (Fin n) := ⟨⟨0, hn0⟩⟩
    obtain ⟨w, hw_mem, hw_inj⟩ := hall_matching_exists G.adj I_rem.length I_rem H_avail
      (Nat.le_refl _) hIrem_nd hHavail_nd hhall_rem
    let a' : Assignment (2 * n * n) := fun v =>
      let j := decodeWphpHole hn0 v
      let p := decodeWphpPigeon hn0 v
      if memBool j H_avail then (memBool p I_rem && decide (w p = j)) else a v
    have hgoodI : krGoodForPigeons hn0 G u I a' := by
      refine ⟨fun p₁ p₂ j hlt => ?_, fun p hp => ?_⟩
      · by_cases hj : j ∈ H_avail
        · have hj_t : memBool j H_avail = true := kr_memBool_iff.mpr hj
          have h12 : ∀ q : Fin (2 * n),
              a' (wphpVar (2 * n) n q j) = (memBool q I_rem && decide (w q = j)) := fun q => by
            dsimp only [a']
            rw [decodeWphpHole_wphpVar, decodeWphpPigeon_wphpVar, hj_t]
            rfl
          rw [h12 p₁, h12 p₂]
          by_cases h1 : a' (wphpVar (2 * n) n p₁ j) = true
          · rw [h12 p₁] at h1
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
            have hp₁_rem : p₁ ∈ I_rem := kr_memBool_iff.mp h1.1
            have h2f : (memBool p₂ I_rem && decide (w p₂ = j)) = false := by
              cases hb : memBool p₂ I_rem && decide (w p₂ = j) with
              | false => rfl
              | true =>
                  exfalso
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
                  have hp₂_rem : p₂ ∈ I_rem := kr_memBool_iff.mp hb.1
                  have heq := hw_inj p₁ hp₁_rem p₂ hp₂_rem (h1.2.trans hb.2.symm)
                  exact Nat.ne_of_lt hlt (congrArg Fin.val heq)
            rw [h2f, Bool.and_false]; rfl
          · have h1f : (memBool p₁ I_rem && decide (w p₁ = j)) = false :=
              Bool.eq_false_iff.mpr (by rw [h12 p₁] at h1; exact h1)
            rw [h1f, Bool.false_and]; rfl
        · have hj_f : memBool j H_avail = false := kr_memBool_false_iff.mpr hj
          have h12 : ∀ q : Fin (2 * n),
              a' (wphpVar (2 * n) n q j) = a (wphpVar (2 * n) n q j) := fun q => by
            dsimp only [a']
            rw [decodeWphpHole_wphpVar, decodeWphpPigeon_wphpVar, hj_f]
            rfl
          rw [h12 p₁, h12 p₂]
          exact hgoodS.1 p₁ p₂ j hlt
      · by_cases hpS : p ∈ S
        · obtain ⟨j, hjH, hadj, ha_t⟩ := hgoodS.2 p hpS
          have hj_nin : j ∉ H_avail := fun hj_mem => by
            have hc := (List.mem_filter.mp hj_mem).2
            have ht : S.any (fun p => G.adj p j) = true := List.any_eq_true.mpr ⟨p, hpS, hadj⟩
            simp [ht] at hc
          have hj_f : memBool j H_avail = false := kr_memBool_false_iff.mpr hj_nin
          refine ⟨j, hjH, hadj, ?_⟩
          dsimp only [a']
          rw [decodeWphpHole_wphpVar, decodeWphpPigeon_wphpVar, hj_f]
          exact ha_t
        · have hpR : p ∈ I_rem := List.mem_filter.mpr ⟨hp, by simp [kr_memBool_false_iff.mpr hpS]⟩
          have hw_m := hw_mem p hpR
          have hjH : w p ∈ H := (List.mem_filter.mp hw_m.1).1
          have hj_t : memBool (w p) H_avail = true := kr_memBool_iff.mpr hw_m.1
          refine ⟨w p, hjH, hw_m.2, ?_⟩
          dsimp only [a']
          rw [decodeWphpHole_wphpVar, decodeWphpPigeon_wphpVar, hj_t]
          simp [kr_memBool_iff.mpr hpR]
    have hc_true : Clause.eval C a' = true := ha a' hgoodI
    have hc'_true : Clause.eval C' a' = true :=
      (clause_eval_dedupLits_local C a').trans hc_true
    have heq : ∀ l ∈ C', Lit.eval l a' = Lit.eval l a := fun l hl => by
      have hja : decodeWphpHole hn0 l.var ∈ H_avoid := List.mem_map.mpr ⟨l, hl, rfl⟩
      have hnin : decodeWphpHole hn0 l.var ∉ H_avail := fun hm => by
        have hc := (List.mem_filter.mp hm).2
        simp [kr_memBool_iff.mpr hja] at hc
      have hf : memBool (decodeWphpHole hn0 l.var) H_avail = false := kr_memBool_false_iff.mpr hnin
      have haeq : a' l.var = a l.var := by dsimp only [a']; rw [hf]; rfl
      dsimp only [Lit.eval]; rw [haeq]
    obtain ⟨l, hlC', hla'⟩ := List.any_eq_true.mp hc'_true
    have hla : Lit.eval l a = true := (heq l hlC').symm.trans hla'
    have hc'_t : Clause.eval C' a = true := List.any_eq_true.mpr ⟨l, hlC', hla⟩
    rw [hc'_t] at hc'_false; cases hc'_false

/-- Any `DAGResProof` of the restricted `wphpSurplusCNF (2 * n) n` under a `GoodHoleOutcome`
restriction requires width strictly exceeding `n / 96`. -/
theorem wphp_goodHole_dagRes_width_lower_bound {n : Nat} (hn : 2 ^ 20 ≤ n) (G : SparseWPHPGraph n)
    {u : List (Option (Fin (2 * n)))} (hG : GoodHoleOutcome G u)
    (δ : DAGResProof (applyResCNF (holeRes n (by omega) G u) (wphpSurplusCNF (2 * n) n))) :
    n / 96 < δ.width :=
  measure_pseudo_reduction_forces_dagRes_width (wphpGraphPseudoReduction hn G hG) δ

end PNP.KrajicekResKWPHPLowerBound
