/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log
import PNP.RandomizedQueryAndCommCore
import PNP.SW86GameTreeLowerBoundTheorem
import PNP.GJ16NandAndMaj3CertsCore
import PNP.GJ16IPBPackingLiftingCore

/-!
# GJ '16 Module 4: Sum-Over-Leaves `IP_b` Lifting, Fixed-Bipartition Embeddings, & `BPP^{cc}` LBs

This module completes the communication-complexity lifting half of Mika Göös and T. S. Jayram,
*"A Composition Theorem for Conical Juntas"*, *31st Conference on Computational Complexity
(CCC 2016)*, LIPIcs Vol. 50, Art. 5, pp. 5:1–5:16, `https://doi.org/10.4230/LIPIcs.CCC.2016.5`,
combining our zero-black-box `TR14-147` §2 `IP_b` Junta Theorem (`tr14_thm1_ip_junta_theorem`,
Module 3) with our LP-dual approximate conical-junta degree lower bounds for `NAND^{∘k}` and
`Maj_3^{∘k}` (`gj16_thm2_1_nand_inv2k` and `gj16_thm2_2_maj3_inv3k`, Module 2):

1. **Zero-Communication Submatrix Pullback & Majority-Vote Amplification (`Section 1`):**
   - Defines local input-projection pullback `DetCommProtocol.pullback` (`ccCost` preserved
     identically) and proves `randCC_pullback`.
   - Defines sequential protocol composition `seqCC`, true-counter `countTrueCC`, majority-vote
     combinator `majorityCC`, and proves **`randCC_majority_amplify`**: `2 * k + 1` independent
     runs of a cost-`≤ c`, error-`≤ ε < 1/2` `RandCommProtocol` achieve worst-case error
     `≤ (4 * ε * (1 - ε)) ^ k` at communication cost `≤ (2 * k + 1) * c`, together with explicit
     `(1 / 3)`-error corollaries reducing error to `2^{-k₁} / 2` in `(12 * k₁ + 13) * c` bits and
     to `3^{-k₁} / 2` in `(20 * k₁ + 13) * c` bits.
2. **Direct Sum-Over-Leaves `IP_b` Communication-to-Conical-Junta Lifting (`Section 2`, `[GJ16-E5]`):**
   - Decomposes every deterministic protocol `π` on `IPInput n (ipBlockLen n)` into its `≤ 2^c`
     accepting leaf rectangles (`oneLeafRects π`), proves the exact fiber-acceptance partition
     identity `accDet_eq_sum_oneLeafRects`, averages over `P : RandCommProtocol`, and sums
     `tr14_thm1_ip_junta_theorem` across all `1`-leaves (`randComm_ip_junta_sandwich`).
   - Deduces **Göös–Jayram Theorem 7.1 (`gj16_thm7_1_ip_comm_lifting`)**: at canonical block length
     `b = ipBlockLen n = 200⌈log₂(n + 2)⌉ + 800`, any `(ε / 2)`-error randomized communication
     protocol of cost `c` for `f ∘ IP_b^n` (`0 < ε`, `64 · 2^{-(b / 100)} ≤ ε`) yields an
     `ε`-approximate conical junta of width `d = ⌈20(c + ⌈log₂⌈8 / ε⌉⌉) / b⌉`, establishing
     `BPP^{cc}_{ε / 2}(f ∘ IP_b^n) ≥ Ω(deg_ε(f) · b)`.
3. **Fixed-Bipartition `IP_b` Embeddings & Theorems 2.3–2.4 (`Section 3`, `[GJ16-E6]`):**
   - Formalizes the fixed even/odd leaf bipartition `nandBipartFn K` of `NAND^{∘K}`, constructs the
     recursive polarity-aware submatrix embedding of `IP_b` (`b ≤ 2 ^ t`) into `NAND^{∘(2t + 2)}`
     and `NAND^{∘k₁} ∘ IP_b^{2^{k₁}}` into `NAND^{∘(k₁ + 2t + 2)}`, and proves **Göös–Jayram
     Theorem 2.3 (`gj16_thm2_3_nand_bpp_cc_lb`)**: for all `k₁ ≥ 4`,
     `(1 / 120) * swAlpha ^ k₁ ≤ BPP^{cc}_{1/3}(NAND^{∘k})` (`= Ω̃(N^{0.753...})` with
     `753 / 1000 < log₂ swAlpha`).
   - Formalizes the fixed mod-`3` leaf bipartition `maj3BipartFn K` (`idx % 3 = 1` for Bob,
     `idx % 3 ≠ 1` for Alice) of `Maj_3^{∘K}`, constructs the recursive polarity-aware submatrix
     embedding of `IP_b` (`b ≤ 2 ^ t`) into `Maj_3^{∘(2t + 1)}` and `Maj_3^{∘k₁} ∘ IP_b^{3^{k₁}}`
     into `Maj_3^{∘(k₁ + 2t + 1)}`, and proves **Göös–Jayram Theorem 2.4
     (`gj16_thm2_4_maj3_bpp_cc_lb`)**: for all `k₁ ≥ 3`,
     `(19 / 500) * (2596 / 1000) ^ k₁ ≤ BPP^{cc}_{1/3}(Maj_3^{∘k})` AND
     `maj3BppConst * (259 / 100) ^ k ≤ BPP^{cc}_{1/3}(Maj_3^{∘k})` (`maj3BppConst > 0`).

## References

- Mika Göös and T. S. Jayram (2016), *A Composition Theorem for Conical Juntas*, CCC 2016,
  LIPIcs Vol. 50, Art. 5, pp. 5:1–5:16, `https://doi.org/10.4230/LIPIcs.CCC.2016.5`.
- Mika Göös, Shachar Lovett, Raghu Meka, Thomas Watson, and David Zuckerman (2014),
  *Rectangles Are Nonnegative Juntas*, ECCC TR14-147, §2,
  `https://eccc.weizmann.ac.il/report/2014/147/`.
-/

set_option autoImplicit false

namespace PNP.GJ16NandMaj3CommLBsCore

open scoped BigOperators
open Finset
open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol MonoRect)
open PNP.LowDiscrepancyGadgetCore (ip liftIP liftedIPFn ite_of_pos ite_of_neg)
open PNP.ConicalJuntaAndNonnegRankCore (listSum listSum_nil listSum_cons listSum_append
  listSum_map listSum_mul_left Cube ConicalTerm ConicalJunta boolInd HasApproxConicalDeg)
open PNP.RandomizedQueryAndCommCore (FinDist RandCommProtocol HasRandCCCost
  detCommLeafRects detCommLeafRects_length)
open PNP.SW86GameTreeDecisionCore (leftIdx rightIdx leftIdx_injective rightIdx_injective
  leftIdx_ne_rightIdx leftHalf rightHalf combineHalves leftHalf_combineHalves
  rightHalf_combineHalves nandEval nandEval_zero nandEval_combineHalves)
open PNP.SW86RandomizedAlphaBetaUBCore (swAlpha swAlpha_pos sqrt_33_gt_57_div_10)
open PNP.GJ16ConicalJuntaCompositionCore (blockFinIdx blockFinEquiv splitBlocks joinBlocks
  splitBlocks_joinBlocks composeFn id1Fn maj3Fn)
open PNP.GJ16NandAndMaj3CertsCore (gj16_thm2_1_nand_inv2k maj3Eval maj3Fn_eq
  gj16_thm2_2_maj3_inv3k)
open PNP.GJ16IPBPackingLiftingCore (IPInput epsPack ipScale ipBlockLen ipScale_bounds
  epsUnif_epsPack_bounds ipGlobalFiber ipGlobalFiber_pos accSet accRect accSet_props
  one_add_nat_mul_le_pow tr14_thm1_ip_junta_theorem)

/-! ## Section 1: Protocol Pullback, Sequential Composition, & Majority-Vote Amplification -/

/-- Pull back a deterministic communication protocol `π : DetCommProtocol X Y α` along local party
input projections `gX : X' → X` and `gY : Y' → Y` with zero extra communication. -/
def DetCommProtocol.pullback {X Y X' Y' α : Type} (gX : X' → X) (gY : Y' → Y) :
    DetCommProtocol X Y α → DetCommProtocol X' Y' α
  | .leaf out => .leaf out
  | .alice f l r =>
      .alice (fun x' => f (gX x')) (DetCommProtocol.pullback gX gY l)
        (DetCommProtocol.pullback gX gY r)
  | .bob g l r =>
      .bob (fun y' => g (gY y')) (DetCommProtocol.pullback gX gY l)
        (DetCommProtocol.pullback gX gY r)

/-- Exact evaluation semantics of `DetCommProtocol.pullback`. -/
@[simp] theorem DetCommProtocol.pullback_eval {X Y X' Y' α : Type}
    (gX : X' → X) (gY : Y' → Y) :
    ∀ (π : DetCommProtocol X Y α) (x' : X') (y' : Y'),
      (DetCommProtocol.pullback gX gY π).eval x' y' = π.eval (gX x') (gY y')
  | .leaf _, _, _ => rfl
  | .alice f l r, x', y' => by
      dsimp only [DetCommProtocol.pullback, DetCommProtocol.eval]
      by_cases h : f (gX x') = true <;>
        simp [h, DetCommProtocol.pullback_eval gX gY l, DetCommProtocol.pullback_eval gX gY r]
  | .bob g l r, x', y' => by
      dsimp only [DetCommProtocol.pullback, DetCommProtocol.eval]
      by_cases h : g (gY y') = true <;>
        simp [h, DetCommProtocol.pullback_eval gX gY l, DetCommProtocol.pullback_eval gX gY r]

/-- `DetCommProtocol.pullback` preserves communication cost identically. -/
@[simp] theorem DetCommProtocol.pullback_ccCost {X Y X' Y' α : Type}
    (gX : X' → X) (gY : Y' → Y) :
    ∀ π : DetCommProtocol X Y α, (DetCommProtocol.pullback gX gY π).ccCost = π.ccCost
  | .leaf _ => rfl
  | .alice _ l r => by
      simp [DetCommProtocol.pullback, DetCommProtocol.ccCost,
        DetCommProtocol.pullback_ccCost gX gY l, DetCommProtocol.pullback_ccCost gX gY r]
  | .bob _ l r => by
      simp [DetCommProtocol.pullback, DetCommProtocol.ccCost,
        DetCommProtocol.pullback_ccCost gX gY l, DetCommProtocol.pullback_ccCost gX gY r]

/-- Zero-communication rectangular reduction (`randCC_pullback`): if `F (gX x') (gY y') = G x' y'`
for all `(x', y')`, any cost-`≤ c`, error-`≤ ε` randomized communication protocol for `F` pulls
back to a cost-`≤ c`, error-`≤ ε` randomized communication protocol for `G`. -/
theorem randCC_pullback {X Y X' Y' α : Type} {F : X → Y → α} {G : X' → Y' → α}
    (gX : X' → X) (gY : Y' → Y) (hred : ∀ x' y', F (gX x') (gY y') = G x' y')
    {ε : ℝ} {c : Nat} (hcc : HasRandCCCost F ε c) :
    HasRandCCCost G ε c := by
  classical
  obtain ⟨P, hcost, herr⟩ := hcc
  let P' : RandCommProtocol X' Y' α := P.map (DetCommProtocol.pullback gX gY)
  refine ⟨P', ?_, fun x' y' => ?_⟩
  · refine RandCommProtocol.cost_le_of_all P' c fun e he => ?_
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    rw [DetCommProtocol.pullback_ccCost]
    exact Nat.le_trans (P.ccCost_le_cost e₀ he₀) hcost
  · dsimp only [RandCommProtocol.fnErrProb, P']
    rw [FinDist.expect_map]
    refine le_trans (le_of_eq ?_) (herr (gX x') (gY y'))
    refine P.expect_congr fun e _ => ?_
    rw [DetCommProtocol.pullback_eval, hred x' y']

/-- Monotonicity of `HasRandCCCost` in the error threshold `ε ≤ ε'` and cost budget `c ≤ c'`. -/
theorem HasRandCCCost.mono {X Y α : Type} {F : X → Y → α} {ε ε' : ℝ} {c c' : Nat}
    (h : HasRandCCCost F ε c) (hε : ε ≤ ε') (hc : c ≤ c') :
    HasRandCCCost F ε' c' := by
  obtain ⟨P, hPcost, hPerr⟩ := h
  exact ⟨P, Nat.le_trans hPcost hc, fun x y => le_trans (hPerr x y) hε⟩

/-- Sequentially compose a deterministic communication protocol `π` with a continuation `cont`
depending on `π`'s leaf output. -/
def seqCC {X Y α β : Type} :
    DetCommProtocol X Y α → (α → DetCommProtocol X Y β) → DetCommProtocol X Y β
  | .leaf out, cont => cont out
  | .alice f l r, cont => .alice f (seqCC l cont) (seqCC r cont)
  | .bob g l r, cont => .bob g (seqCC l cont) (seqCC r cont)

/-- Exact evaluation semantics of `seqCC`. -/
theorem seqCC_eval {X Y α β : Type} :
    ∀ (π : DetCommProtocol X Y α) (cont : α → DetCommProtocol X Y β) (x : X) (y : Y),
      (seqCC π cont).eval x y = (cont (π.eval x y)).eval x y
  | .leaf _, _, _, _ => rfl
  | .alice f l r, cont, x, y => by
      dsimp only [seqCC, DetCommProtocol.eval]
      cases f x <;> simp [seqCC_eval l cont x y, seqCC_eval r cont x y]
  | .bob g l r, cont, x, y => by
      dsimp only [seqCC, DetCommProtocol.eval]
      cases g y <;> simp [seqCC_eval l cont x y, seqCC_eval r cont x y]

/-- Additive communication cost bound for `seqCC`. -/
theorem seqCC_ccCost_le {X Y α β : Type} (c₂ : Nat) :
    ∀ (π : DetCommProtocol X Y α) (cont : α → DetCommProtocol X Y β),
      (∀ a, (cont a).ccCost ≤ c₂) → (seqCC π cont).ccCost ≤ π.ccCost + c₂
  | .leaf a, cont, h => by simpa [seqCC, DetCommProtocol.ccCost] using h a
  | .alice _ l r, cont, h => by
      dsimp only [seqCC, DetCommProtocol.ccCost]
      have hL := seqCC_ccCost_le c₂ l cont h
      have hR := seqCC_ccCost_le c₂ r cont h
      omega
  | .bob _ l r, cont, h => by
      dsimp only [seqCC, DetCommProtocol.ccCost]
      have hL := seqCC_ccCost_le c₂ l cont h
      have hR := seqCC_ccCost_le c₂ r cont h
      omega

/-- Sequentially run a list of Boolean communication protocols, counting how many output `true`. -/
def countTrueCC {X Y : Type} :
    List (DetCommProtocol X Y Bool) → Nat → DetCommProtocol X Y Nat
  | [], acc => .leaf acc
  | π :: πs, acc => seqCC π fun b => countTrueCC πs (if b then acc + 1 else acc)

private theorem countTrueCC_eval {X Y : Type} :
    ∀ (πs : List (DetCommProtocol X Y Bool)) (acc : Nat) (x : X) (y : Y),
      (countTrueCC πs acc).eval x y = acc + (πs.filter fun π => π.eval x y).length
  | [], acc, _, _ => by simp [countTrueCC, DetCommProtocol.eval]
  | π :: πs, acc, x, y => by
      dsimp only [countTrueCC]
      rw [seqCC_eval, countTrueCC_eval πs _ x y, List.filter_cons]
      cases π.eval x y with
      | false => simp
      | true => simp; omega

private theorem countTrueCC_ccCost_le {X Y : Type} (c : Nat) :
    ∀ (πs : List (DetCommProtocol X Y Bool)) (acc : Nat),
      (∀ π ∈ πs, π.ccCost ≤ c) → (countTrueCC πs acc).ccCost ≤ πs.length * c
  | [], _, _ => by simp [countTrueCC, DetCommProtocol.ccCost]
  | π :: πs, acc, h => by
      dsimp only [countTrueCC]
      have hπ := h π List.mem_cons_self
      have hrest := fun b : Bool =>
        countTrueCC_ccCost_le c πs (if b then acc + 1 else acc) fun s hs =>
          h s (List.mem_cons_of_mem π hs)
      have hseq := seqCC_ccCost_le (πs.length * c) π _ hrest
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- Majority-vote deterministic communication protocol over `πs : List (DetCommProtocol X Y Bool)`:
outputs `true` iff `πs.length < 2 * trueCount`. -/
def majorityCC {X Y : Type} (πs : List (DetCommProtocol X Y Bool)) :
    DetCommProtocol X Y Bool :=
  seqCC (countTrueCC πs 0) fun cnt => .leaf (decide (πs.length < 2 * cnt))

/-- Exact evaluation semantics of `majorityCC`. -/
theorem majorityCC_eval {X Y : Type} (πs : List (DetCommProtocol X Y Bool)) (x : X) (y : Y) :
    (majorityCC πs).eval x y =
      decide (πs.length < 2 * (πs.filter fun π => π.eval x y).length) := by
  dsimp only [majorityCC]
  rw [seqCC_eval, countTrueCC_eval, Nat.zero_add]
  rfl

/-- Communication cost bound for `majorityCC`: at most `πs.length * c` when each component protocol
has cost `≤ c`. -/
theorem majorityCC_ccCost_le {X Y : Type} (c : Nat) (πs : List (DetCommProtocol X Y Bool))
    (h : ∀ π ∈ πs, π.ccCost ≤ c) : (majorityCC πs).ccCost ≤ πs.length * c := by
  dsimp only [majorityCC]
  have h1 := seqCC_ccCost_le 0 (countTrueCC πs 0)
    (fun cnt => .leaf (decide (πs.length < 2 * cnt))) (fun _ => Nat.le_refl 0)
  have h2 := countTrueCC_ccCost_le c πs 0 h
  omega

private theorem iidList_len {α : Type} (D : FinDist α) :
    ∀ (m : Nat) (e : ℝ × List α), e ∈ (FinDist.iidList m D).entries → e.2.length = m
  | 0, e, he => by
      simp only [FinDist.iidList, FinDist.pure, List.mem_singleton] at he
      rw [he]; rfl
  | m + 1, e, he => by
      dsimp only [FinDist.iidList, FinDist.map, FinDist.prod] at he
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      obtain ⟨_, _, hmap⟩ := List.mem_flatMap.mp he₀
      obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hmap
      simp only [List.length_cons, iidList_len D m e₂ he₂]

private theorem iidList_support {α : Type} (D : FinDist α) :
    ∀ (m : Nat) (e : ℝ × List α), e ∈ (FinDist.iidList m D).entries →
      ∀ a ∈ e.2, ∃ w, (w, a) ∈ D.entries
  | 0, e, he, a, ha => by
      simp only [FinDist.iidList, FinDist.pure, List.mem_singleton] at he
      rw [he] at ha; cases ha
  | m + 1, e, he, a, ha => by
      dsimp only [FinDist.iidList, FinDist.map, FinDist.prod] at he
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      obtain ⟨e₁, he₁, hmap⟩ := List.mem_flatMap.mp he₀
      obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hmap
      rcases List.mem_cons.mp ha with rfl | hrest
      · exact ⟨e₁.1, he₁⟩
      · exact iidList_support D m e₂ he₂ a hrest

private theorem iidList_mgf {α : Type} (D : FinDist α) (fail : α → Bool) (r : ℝ) :
    ∀ m : Nat,
      (FinDist.iidList m D).expect (fun ls => r ^ (ls.filter fail).length) =
        (1 - D.prob fail + D.prob fail * r) ^ m
  | 0 => by simp [FinDist.iidList]
  | m + 1 => by
      dsimp only [FinDist.iidList]
      rw [FinDist.expect_map, FinDist.expect_prod]
      have hstep : ∀ a : α,
          (FinDist.iidList m D).expect (fun ls => r ^ ((a :: ls).filter fail).length) =
            (if fail a then r else 1) * (1 - D.prob fail + D.prob fail * r) ^ m := by
        intro a
        cases hfa : fail a with
        | false =>
            simp only [List.filter_cons, hfa, Bool.false_eq_true, ↓reduceIte, one_mul]
            exact iidList_mgf D fail r m
        | true =>
            simp only [List.filter_cons, hfa, ↓reduceIte, List.length_cons, pow_succ']
            rw [FinDist.expect_const_mul, iidList_mgf D fail r m]
      have hrew : (D.expect fun a =>
          (FinDist.iidList m D).expect fun b => r ^ ((a :: b).filter fail).length) =
          D.expect fun a =>
            (if fail a then r else 1) * (1 - D.prob fail + D.prob fail * r) ^ m :=
        D.expect_congr fun e _ => hstep e.2
      dsimp only
      rw [hrew]
      have hpull : D.expect (fun a => (if fail a then r else 1) *
            (1 - D.prob fail + D.prob fail * r) ^ m) =
          D.expect (fun a => if fail a then r else 1) *
            (1 - D.prob fail + D.prob fail * r) ^ m := by
        rw [mul_comm (D.expect _), ← D.expect_const_mul]
        exact D.expect_congr fun _ _ => mul_comm _ _
      rw [hpull, pow_succ']
      congr 1
      have hlin : D.expect (fun a => if fail a then r else 1) =
          D.expect (fun a => 1 + (r - 1) * (if fail a then 1 else 0)) :=
        D.expect_congr fun e _ => by
          cases fail e.2 with
          | false => simp
          | true => simp
      rw [hlin]
      have hadd : ∀ (g₁ g₂ : α → ℝ),
          D.expect (fun a => g₁ a + g₂ a) = D.expect g₁ + D.expect g₂ := by
        intro g₁ g₂
        dsimp only [FinDist.expect]
        induction D.entries with
        | nil => simp
        | cons e rest ihr => simp only [List.map_cons, List.sum_cons, ihr]; ring
      rw [hadd, D.expect_const, D.expect_const_mul]
      dsimp only [FinDist.prob]
      ring

private theorem iidList_chernoff_majority {α : Type} (D : FinDist α) (fail : α → Bool)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hεhalf : ε < 1 / 2) (hprob : D.prob fail ≤ ε) (k : Nat) :
    (FinDist.iidList (2 * k + 1) D).expect
        (fun ls => if k + 1 ≤ (ls.filter fail).length then (1 : ℝ) else 0) ≤
      (4 * ε * (1 - ε)) ^ k := by
  have hp0 : 0 ≤ D.prob fail := (D.prob_bounds fail).1
  by_cases hε_zero : ε = 0
  · subst hε_zero
    have hp_zero : D.prob fail = 0 := le_antisymm hprob hp0
    have hmom := iidList_mgf D fail 2 (2 * k + 1)
    rw [hp_zero] at hmom
    simp only [sub_zero, zero_mul, add_zero, one_pow] at hmom
    have hle : (FinDist.iidList (2 * k + 1) D).expect
        (fun ls => if k + 1 ≤ (ls.filter fail).length then (1 : ℝ) else 0) ≤
        (FinDist.iidList (2 * k + 1) D).expect
          (fun ls => (2 : ℝ) ^ (ls.filter fail).length - 1) := by
      refine FinDist.expect_le_expect _ fun e _ => ?_
      by_cases hc : k + 1 ≤ (e.2.filter fail).length
      · simp only [hc, ↓reduceIte]
        have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (e.2.filter fail).length :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at h2; linarith
      · simp only [hc, ↓reduceIte]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (e.2.filter fail).length := one_le_pow₀ (by norm_num)
        linarith
    have hsub : (FinDist.iidList (2 * k + 1) D).expect
          (fun ls => (2 : ℝ) ^ (ls.filter fail).length - 1) =
        (FinDist.iidList (2 * k + 1) D).expect
          (fun ls => (2 : ℝ) ^ (ls.filter fail).length) - 1 := by
      have hadd : ∀ (g₁ g₂ : List α → ℝ),
          (FinDist.iidList (2 * k + 1) D).expect (fun ls => g₁ ls + g₂ ls) =
          (FinDist.iidList (2 * k + 1) D).expect g₁ +
            (FinDist.iidList (2 * k + 1) D).expect g₂ := by
        intro g₁ g₂
        dsimp only [FinDist.expect]
        induction (FinDist.iidList (2 * k + 1) D).entries with
        | nil => simp
        | cons e rest ihr => simp only [List.map_cons, List.sum_cons, ihr]; ring
      have hrew := hadd (fun ls => (2 : ℝ) ^ (ls.filter fail).length) (fun _ => (-1 : ℝ))
      rw [FinDist.expect_const] at hrew
      simpa [sub_eq_add_neg] using hrew
    rw [hsub, hmom, sub_self] at hle
    exact le_trans hle (by positivity)
  · have hεpos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hε_zero)
    have h1mε : 0 < 1 - ε := by linarith
    let r : ℝ := (1 - ε) / ε
    have hr_ge1 : 1 ≤ r := by
      dsimp only [r]; rw [one_le_div hεpos]; linarith
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge1
    have h1 : (FinDist.iidList (2 * k + 1) D).expect
        (fun ls => if k + 1 ≤ (ls.filter fail).length then (1 : ℝ) else 0) ≤
        (r ^ (k + 1))⁻¹ *
          (FinDist.iidList (2 * k + 1) D).expect (fun ls => r ^ (ls.filter fail).length) := by
      rw [← FinDist.expect_const_mul]
      refine FinDist.expect_le_expect _ fun e _ => ?_
      by_cases hc : k + 1 ≤ (e.2.filter fail).length
      · simp only [hc, ↓reduceIte]
        rw [inv_mul_eq_div, one_le_div (pow_pos hr_pos _)]
        exact pow_le_pow_right₀ hr_ge1 hc
      · simp only [hc, ↓reduceIte]
        exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hr_pos) _))
          (pow_nonneg (le_of_lt hr_pos) _)
    rw [iidList_mgf] at h1
    have hbase_le : 1 - D.prob fail + D.prob fail * r ≤ 1 - ε + ε * r := by
      have hdiff : (1 - ε + ε * r) - (1 - D.prob fail + D.prob fail * r) =
          (ε - D.prob fail) * (r - 1) := by ring
      have hnn : 0 ≤ (ε - D.prob fail) * (r - 1) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hbase_nn : 0 ≤ 1 - D.prob fail + D.prob fail * r := by
      have hp1 : D.prob fail ≤ 1 := (D.prob_bounds fail).2
      nlinarith
    have hpow_le := pow_le_pow_left₀ hbase_nn hbase_le (2 * k + 1)
    have hcalc : (r ^ (k + 1))⁻¹ * (1 - ε + ε * r) ^ (2 * k + 1) ≤ (4 * ε * (1 - ε)) ^ k := by
      have hmgf : 1 - ε + ε * r = 2 * (1 - ε) := by
        dsimp only [r]; field_simp [ne_of_gt hεpos]; ring
      rw [hmgf, ← inv_pow]
      have hinv : r⁻¹ = ε / (1 - ε) := by dsimp only [r]; rw [inv_div]
      rw [hinv, pow_succ, pow_succ, pow_mul, mul_pow]
      have hsq : (2 : ℝ) ^ 2 = 4 := by norm_num
      rw [hsq]
      have hstep : (ε / (1 - ε)) ^ k * (4 * (1 - ε) ^ 2) ^ k = (4 * ε * (1 - ε)) ^ k := by
        rw [← mul_pow]; congr 1; field_simp [ne_of_gt h1mε]
      have hhead : (ε / (1 - ε)) * (2 * (1 - ε)) = 2 * ε := by
        field_simp [ne_of_gt h1mε]
      have hprod : ((ε / (1 - ε)) ^ k * (ε / (1 - ε))) *
          ((4 * (1 - ε) ^ 2) ^ k * (2 * (1 - ε))) =
          (2 * ε) * (4 * ε * (1 - ε)) ^ k := by
        calc ((ε / (1 - ε)) ^ k * (ε / (1 - ε))) * ((4 * (1 - ε) ^ 2) ^ k * (2 * (1 - ε)))
            = ((ε / (1 - ε)) * (2 * (1 - ε))) *
                ((ε / (1 - ε)) ^ k * (4 * (1 - ε) ^ 2) ^ k) := by ring
          _ = (2 * ε) * (4 * ε * (1 - ε)) ^ k := by rw [hhead, hstep]
      have hpow_nn : 0 ≤ (4 * ε * (1 - ε)) ^ k := by positivity
      have h2ε : 2 * ε ≤ 1 := by linarith
      calc ((ε / (1 - ε)) ^ k * (ε / (1 - ε))) * ((4 * (1 - ε) ^ 2) ^ k * (2 * (1 - ε)))
          = (2 * ε) * (4 * ε * (1 - ε)) ^ k := hprod
        _ ≤ 1 * (4 * ε * (1 - ε)) ^ k := mul_le_mul_of_nonneg_right h2ε hpow_nn
        _ = (4 * ε * (1 - ε)) ^ k := one_mul _
    exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hpow_le
      (inv_nonneg.mpr (pow_nonneg (le_of_lt hr_pos) _))) hcalc)

/-- **Majority-Vote Communication Error Amplification (`randCC_majority_amplify`):**
Repeating a cost-`≤ c` Boolean public-coin randomized communication protocol with worst-case error
`≤ ε < 1/2` independently `2 * k + 1` times and taking the majority vote achieves worst-case error
`≤ (4 * ε * (1 - ε)) ^ k` at communication cost `≤ (2 * k + 1) * c`. -/
theorem randCC_majority_amplify {X Y : Type} {F : X → Y → Bool} {ε : ℝ} {c : Nat}
    (hε0 : 0 ≤ ε) (hεhalf : ε < 1 / 2) (hcc : HasRandCCCost F ε c) (k : Nat) :
    HasRandCCCost F ((4 * ε * (1 - ε)) ^ k) ((2 * k + 1) * c) := by
  classical
  obtain ⟨P, hPcost, hPerr⟩ := hcc
  let Pmaj : RandCommProtocol X Y Bool := (FinDist.iidList (2 * k + 1) P).map majorityCC
  refine ⟨Pmaj, ?_, fun x y => ?_⟩
  · refine RandCommProtocol.cost_le_of_all Pmaj _ fun e he => ?_
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have hlen := iidList_len P (2 * k + 1) e₀ he₀
    have hmem : ∀ π ∈ e₀.2, π.ccCost ≤ c := fun π hπ => by
      obtain ⟨w, hw⟩ := iidList_support P (2 * k + 1) e₀ he₀ π hπ
      exact Nat.le_trans (P.ccCost_le_cost (w, π) hw) hPcost
    rw [← hlen]
    exact majorityCC_ccCost_le c e₀.2 hmem
  · dsimp only [RandCommProtocol.fnErrProb, Pmaj]
    rw [FinDist.expect_map]
    let fail : DetCommProtocol X Y Bool → Bool := fun π => decide (π.eval x y ≠ F x y)
    have hprob : P.prob fail ≤ ε := by
      have hrew : P.prob fail = P.fnErrProb F x y := by
        dsimp only [FinDist.prob, RandCommProtocol.fnErrProb, fail]
        refine P.expect_congr fun e _ => ?_
        by_cases h : e.2.eval x y = F x y <;> simp [h]
      rw [hrew]
      exact hPerr x y
    have hcomp : ∀ e ∈ (FinDist.iidList (2 * k + 1) P).entries,
        (if (majorityCC e.2).eval x y = F x y then (0 : ℝ) else 1) ≤
          if k + 1 ≤ (e.2.filter fail).length then 1 else 0 := by
      intro e he
      have hlen := iidList_len P (2 * k + 1) e he
      have hpart : (e.2.filter fun π => π.eval x y).length +
          (e.2.filter fun π => !π.eval x y).length = 2 * k + 1 := by
        rw [← hlen]
        clear * -
        induction e.2 with
        | nil => simp
        | cons π πs ih =>
            simp only [List.filter_cons, List.length_cons]
            cases π.eval x y with
            | false => simp; omega
            | true => simp; omega
      by_cases hfail : k + 1 ≤ (e.2.filter fail).length
      · simp only [hfail, ↓reduceIte]
        by_cases hm : (majorityCC e.2).eval x y = F x y <;> simp [hm]
      · simp only [hfail, ↓reduceIte]
        have hok : (majorityCC e.2).eval x y = F x y := by
          rw [majorityCC_eval, hlen]
          cases hF : F x y with
          | true =>
              have hfeq : e.2.filter fail = e.2.filter fun π => !π.eval x y := by
                refine List.filter_congr fun π _ => ?_
                dsimp only [fail]; rw [hF]; cases π.eval x y <;> decide
              rw [hfeq] at hfail
              exact decide_eq_true (by omega)
          | false =>
              have hfeq : e.2.filter fail = e.2.filter fun π => π.eval x y := by
                refine List.filter_congr fun π _ => ?_
                dsimp only [fail]; rw [hF]; cases π.eval x y <;> decide
              rw [hfeq] at hfail
              exact decide_eq_false (by omega)
        simp [hok]
    refine le_trans ?_ (iidList_chernoff_majority P fail hε0 hεhalf hprob k)
    refine FinDist.expect_le_expect _ fun e he => ?_
    have hc := hcomp e he
    by_cases hm : (majorityCC e.2).eval x y = F x y <;> simpa [hm] using hc

/-- Explicit `(1 / 3)`-error amplification to `2^{-k₁} / 2` in `(12 * k₁ + 13) * c` bits and to
`3^{-k₁} / 2` in `(20 * k₁ + 13) * c` bits (`(8 / 9)^6 < 1 / 2` and `(8 / 9)^{10} < 1 / 3`). -/
theorem randCC_amplify_third_exp {X Y : Type} {F : X → Y → Bool} {c : Nat}
    (hcc : HasRandCCCost F (1 / 3) c) (k₁ : Nat) :
    HasRandCCCost F (((2 : ℝ) ^ k₁)⁻¹ / 2) ((12 * k₁ + 13) * c) ∧
    HasRandCCCost F (((3 : ℝ) ^ k₁)⁻¹ / 2) ((20 * k₁ + 13) * c) := by
  have h89 : 4 * (1 / 3 : ℝ) * (1 - 1 / 3) = 8 / 9 := by norm_num
  have hb2 : (8 / 9 : ℝ) ^ 6 ≤ 1 / 2 := by norm_num
  have hb3 : (8 / 9 : ℝ) ^ 10 ≤ 1 / 3 := by norm_num
  constructor
  · have hamp := randCC_majority_amplify (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num : (1 / 3 : ℝ) < 1 / 2) hcc (6 * k₁ + 6)
    refine HasRandCCCost.mono hamp ?_ (le_of_eq (by ring))
    rw [h89, pow_add, pow_mul]
    calc ((8 / 9 : ℝ) ^ 6) ^ k₁ * (8 / 9 : ℝ) ^ 6
        ≤ (1 / 2 : ℝ) ^ k₁ * (1 / 2 : ℝ) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hb2 k₁) hb2 (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ k₁)⁻¹ / 2 := by rw [one_div, inv_pow]; ring
  · have hamp := randCC_majority_amplify (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num : (1 / 3 : ℝ) < 1 / 2) hcc (10 * k₁ + 6)
    refine HasRandCCCost.mono hamp ?_ (le_of_eq (by ring))
    rw [h89, pow_add, pow_mul]
    calc ((8 / 9 : ℝ) ^ 10) ^ k₁ * (8 / 9 : ℝ) ^ 6
        ≤ (1 / 3 : ℝ) ^ k₁ * (1 / 2 : ℝ) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hb3 k₁) hb2 (by positivity) (by positivity)
      _ = ((3 : ℝ) ^ k₁)⁻¹ / 2 := by rw [one_div, inv_pow]; ring

/-! ## Section 2: Direct Sum-Over-Leaves `IP_b` Communication-to-Conical-Junta Lifting (`[GJ16-E5]`) -/

/-- Alice marginal `Finset` of a `MonoRect X Y Bool`. -/
def monoRectX {X Y : Type} [Fintype X] (rc : MonoRect X Y Bool) : Finset X :=
  univ.filter fun x => rc.A x = true

/-- Bob marginal `Finset` of a `MonoRect X Y Bool`. -/
def monoRectY {X Y : Type} [Fintype Y] (rc : MonoRect X Y Bool) : Finset Y :=
  univ.filter fun y => rc.B y = true

/-- Sublist of `1`-labeled leaf rectangles of a deterministic protocol `π`. -/
def oneLeafRects {X Y : Type} (π : DetCommProtocol X Y Bool) : List (MonoRect X Y Bool) :=
  (detCommLeafRects π).filter fun rc => rc.val

/-- Every deterministic protocol `π` of cost `c` has at most `2 ^ π.ccCost` accepting leaf
rectangles (`|oneLeafRects π| ≤ 2 ^ π.ccCost`). -/
theorem oneLeafRects_length_le {X Y : Type} (π : DetCommProtocol X Y Bool) :
    (oneLeafRects π).length ≤ 2 ^ π.ccCost :=
  Nat.le_trans (List.length_filter_le _ _) (detCommLeafRects_length π).2

private theorem detCommLeafRects_one_ind {X Y : Type} (π : DetCommProtocol X Y Bool)
    (x : X) (y : Y) :
    ((detCommLeafRects π).map fun rc =>
      if (rc.val && rc.mem x y) = true then (1 : ℝ) else 0).sum =
      if π.eval x y = true then 1 else 0 := by
  induction π with
  | leaf a =>
      cases a <;> simp [detCommLeafRects, MonoRect.mem, DetCommProtocol.eval]
  | alice f l r ihL ihR =>
      dsimp only [detCommLeafRects, DetCommProtocol.eval]
      rw [List.map_append, List.sum_append, List.map_map, List.map_map]
      by_cases hfx : f x = true
      · have hL : ((detCommLeafRects l).map fun rc =>
            if (rc.val && (⟨fun x' => rc.A x' && !f x', rc.B, rc.val⟩ :
              MonoRect X Y Bool).mem x y) = true then (1 : ℝ) else 0).sum = 0 := by
          clear ihL ihR
          induction detCommLeafRects l with
          | nil => simp
          | cons rc rest _ => simp [MonoRect.mem, hfx]
        have hR : ((detCommLeafRects r).map fun rc =>
            if (rc.val && (⟨fun x' => rc.A x' && f x', rc.B, rc.val⟩ :
              MonoRect X Y Bool).mem x y) = true then (1 : ℝ) else 0) =
            (detCommLeafRects r).map fun rc =>
              if (rc.val && rc.mem x y) = true then (1 : ℝ) else 0 :=
          List.map_congr_left fun rc _ => by simp [MonoRect.mem, hfx]
        change ((detCommLeafRects l).map fun rc =>
            if (rc.val && (⟨fun x' => rc.A x' && !f x', rc.B, rc.val⟩ :
              MonoRect X Y Bool).mem x y) = true then (1 : ℝ) else 0).sum +
          ((detCommLeafRects r).map fun rc =>
            if (rc.val && (⟨fun x' => rc.A x' && f x', rc.B, rc.val⟩ :
              MonoRect X Y Bool).mem x y) = true then (1 : ℝ) else 0).sum = _
        rw [hL, hR, zero_add, ihR]
        simp [hfx]
      · have hfx' : f x = false := Bool.eq_false_iff.mpr hfx
        have hL : ((detCommLeafRects l).map fun rc =>
            if (rc.val && (⟨fun x' => rc.A x' && !f x', rc.B, rc.val⟩ :
              MonoRect X Y Bool).mem x y) = true then (1 : ℝ) else 0) =
            (detCommLeafRects l).map fun rc =>
              if (rc.val && rc.mem x y) = true then (1 : ℝ) else 0 :=
          List.map_congr_left fun rc _ => by simp [MonoRect.mem, hfx']
        have hR : ((detCommLeafRects r).map fun rc =>
            if (rc.val && (⟨fun x' => rc.A x' && f x', rc.B, rc.val⟩ :
              MonoRect X Y Bool).mem x y) = true then (1 : ℝ) else 0).sum = 0 := by
          clear ihL ihR
          induction detCommLeafRects r with
          | nil => simp
          | cons rc rest _ => simp [MonoRect.mem, hfx']
        change ((detCommLeafRects l).map fun rc =>
            if (rc.val && (⟨fun x' => rc.A x' && !f x', rc.B, rc.val⟩ :
              MonoRect X Y Bool).mem x y) = true then (1 : ℝ) else 0).sum +
          ((detCommLeafRects r).map fun rc =>
            if (rc.val && (⟨fun x' => rc.A x' && f x', rc.B, rc.val⟩ :
              MonoRect X Y Bool).mem x y) = true then (1 : ℝ) else 0).sum = _
        rw [hL, hR, add_zero, ihL]
        simp [hfx']
  | bob g l r ihL ihR =>
      dsimp only [detCommLeafRects, DetCommProtocol.eval]
      rw [List.map_append, List.sum_append, List.map_map, List.map_map]
      by_cases hgy : g y = true
      · have hL : ((detCommLeafRects l).map fun rc =>
            if (rc.val && (⟨rc.A, fun y' => rc.B y' && !g y', rc.val⟩ :
              MonoRect X Y Bool).mem x y) = true then (1 : ℝ) else 0).sum = 0 := by
          clear ihL ihR
          induction detCommLeafRects l with
          | nil => simp
          | cons rc rest _ => simp [MonoRect.mem, hgy]
        have hR : ((detCommLeafRects r).map fun rc =>
            if (rc.val && (⟨rc.A, fun y' => rc.B y' && g y', rc.val⟩ :
              MonoRect X Y Bool).mem x y) = true then (1 : ℝ) else 0) =
            (detCommLeafRects r).map fun rc =>
              if (rc.val && rc.mem x y) = true then (1 : ℝ) else 0 :=
          List.map_congr_left fun rc _ => by simp [MonoRect.mem, hgy]
        change ((detCommLeafRects l).map fun rc =>
            if (rc.val && (⟨rc.A, fun y' => rc.B y' && !g y', rc.val⟩ :
              MonoRect X Y Bool).mem x y) = true then (1 : ℝ) else 0).sum +
          ((detCommLeafRects r).map fun rc =>
            if (rc.val && (⟨rc.A, fun y' => rc.B y' && g y', rc.val⟩ :
              MonoRect X Y Bool).mem x y) = true then (1 : ℝ) else 0).sum = _
        rw [hL, hR, zero_add, ihR]
        simp [hgy]
      · have hgy' : g y = false := Bool.eq_false_iff.mpr hgy
        have hL : ((detCommLeafRects l).map fun rc =>
            if (rc.val && (⟨rc.A, fun y' => rc.B y' && !g y', rc.val⟩ :
              MonoRect X Y Bool).mem x y) = true then (1 : ℝ) else 0) =
            (detCommLeafRects l).map fun rc =>
              if (rc.val && rc.mem x y) = true then (1 : ℝ) else 0 :=
          List.map_congr_left fun rc _ => by simp [MonoRect.mem, hgy']
        have hR : ((detCommLeafRects r).map fun rc =>
            if (rc.val && (⟨rc.A, fun y' => rc.B y' && g y', rc.val⟩ :
              MonoRect X Y Bool).mem x y) = true then (1 : ℝ) else 0).sum = 0 := by
          clear ihL ihR
          induction detCommLeafRects r with
          | nil => simp
          | cons rc rest _ => simp [MonoRect.mem, hgy']
        change ((detCommLeafRects l).map fun rc =>
            if (rc.val && (⟨rc.A, fun y' => rc.B y' && !g y', rc.val⟩ :
              MonoRect X Y Bool).mem x y) = true then (1 : ℝ) else 0).sum +
          ((detCommLeafRects r).map fun rc =>
            if (rc.val && (⟨rc.A, fun y' => rc.B y' && g y', rc.val⟩ :
              MonoRect X Y Bool).mem x y) = true then (1 : ℝ) else 0).sum = _
        rw [hL, hR, add_zero, ihL]
        simp [hgy']

/-- Pointwise indicator decomposition of `π.eval x y = true` across `oneLeafRects π`. -/
theorem oneLeafRects_point_ind {X Y : Type} (π : DetCommProtocol X Y Bool) (x : X) (y : Y) :
    ((oneLeafRects π).map fun rc => if rc.mem x y = true then (1 : ℝ) else 0).sum =
      if π.eval x y = true then 1 else 0 := by
  rw [← detCommLeafRects_one_ind π x y]
  dsimp only [oneLeafRects]
  induction detCommLeafRects π with
  | nil => simp
  | cons rc rest ih =>
      cases hval : rc.val <;> simp [hval, ih]

/-- Normalized `IP_b`-fiber acceptance probability `U_z(π⁻¹(true))` of a deterministic protocol `π`
on outer assignment `z : Assignment n`. -/
noncomputable def accDet {n b : Nat} (π : DetCommProtocol (IPInput n b) (IPInput n b) Bool)
    (z : Assignment n) : ℝ :=
  accSet (univ.filter fun p => π.eval p.1 p.2 = true) z

/-- Normalized `IP_b`-fiber acceptance probability `E_{π ~ P}[U_z(π⁻¹(true))]` of a public-coin
randomized communication protocol `P` on outer assignment `z : Assignment n`. -/
noncomputable def accProto {n b : Nat}
    (P : RandCommProtocol (IPInput n b) (IPInput n b) Bool) (z : Assignment n) : ℝ :=
  P.expect fun π => accDet π z

/-- Exact sum-over-leaves fiber identity: `accDet π z` equals the sum of `accRect` over all
accepting leaf rectangles `rc ∈ oneLeafRects π`. -/
theorem accDet_eq_sum_oneLeafRects {n b : Nat}
    (π : DetCommProtocol (IPInput n b) (IPInput n b) Bool) (z : Assignment n) :
    accDet π z =
      ((oneLeafRects π).map fun rc => accRect (monoRectX rc) (monoRectY rc) z).sum := by
  let G := ipGlobalFiber n b z
  have hev : ∀ (E : Finset (IPInput n b × IPInput n b)),
      accSet E z = (∑ p ∈ G, if p ∈ E then (1 : ℝ) else 0) / (G.card : ℝ) := fun E => by
    dsimp only [accSet, G]
    congr 1
    have heq : ipGlobalFiber n b z ∩ E = (ipGlobalFiber n b z).filter (fun p => p ∈ E) := by
      ext p; simp
    rw [heq, Finset.natCast_card_filter]
  dsimp only [accDet, accRect]
  rw [hev]
  have hrc : ∀ rc : MonoRect (IPInput n b) (IPInput n b) Bool,
      accSet (monoRectX rc ×ˢ monoRectY rc) z =
        (∑ p ∈ G, if rc.mem p.1 p.2 = true then (1 : ℝ) else 0) / (G.card : ℝ) := fun rc => by
    rw [hev]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    have hm : p ∈ monoRectX rc ×ˢ monoRectY rc ↔ rc.mem p.1 p.2 = true := by
      simp [monoRectX, monoRectY, MonoRect.mem]
    by_cases h : rc.mem p.1 p.2 = true <;> simp [hm, h]
  have hmap : ((oneLeafRects π).map fun rc => accSet (monoRectX rc ×ˢ monoRectY rc) z) =
      (oneLeafRects π).map fun rc =>
        (∑ p ∈ G, if rc.mem p.1 p.2 = true then (1 : ℝ) else 0) / (G.card : ℝ) :=
    List.map_congr_left fun rc _ => hrc rc
  rw [hmap]
  have hswap : ∀ L : List (MonoRect (IPInput n b) (IPInput n b) Bool),
      (L.map fun rc =>
        (∑ p ∈ G, if rc.mem p.1 p.2 = true then (1 : ℝ) else 0) / (G.card : ℝ)).sum =
      (∑ p ∈ G, (L.map fun rc => if rc.mem p.1 p.2 = true then (1 : ℝ) else 0).sum) /
        (G.card : ℝ) := by
    intro L
    induction L with
    | nil => simp
    | cons rc rest ih =>
        simp only [List.map_cons, List.sum_cons, ih, ← add_div, ← Finset.sum_add_distrib]
  rw [hswap]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [oneLeafRects_point_ind π p.1 p.2]
  simp

/-- Fiber-averaging accuracy lemma: if `P` computes `liftedIPFn f` (`2 ≤ b`) with worst-case error
`≤ δ`, then `0 ≤ accProto P z ≤ 1` and `|accProto P z - boolInd ℝ f z| ≤ δ` for all `z`. -/
theorem accProto_approx_boolInd {n b : Nat} (hb : 2 ≤ b) {f : Assignment n → Bool} {δ : ℝ}
    (P : RandCommProtocol (IPInput n b) (IPInput n b) Bool)
    (herr : ∀ x y, P.fnErrProb (liftedIPFn (b := b) f) x y ≤ δ) (z : Assignment n) :
    0 ≤ accProto P z ∧ accProto P z ≤ 1 ∧ |accProto P z - boolInd ℝ f z| ≤ δ := by
  classical
  have hdet_bnd : ∀ e ∈ P.entries, 0 ≤ accDet e.2 z ∧ accDet e.2 z ≤ 1 :=
    fun e _ => (accSet_props hb z).1 _
  have hnn : 0 ≤ accProto P z := by
    dsimp only [accProto]
    rw [← P.expect_const 0]
    exact FinDist.expect_le_expect P fun e he => (hdet_bnd e he).1
  have hle1 : accProto P z ≤ 1 := by
    dsimp only [accProto]
    rw [← P.expect_const 1]
    exact FinDist.expect_le_expect P fun e he => (hdet_bnd e he).2
  refine ⟨hnn, hle1, ?_⟩
  set G := ipGlobalFiber n b z
  have hGpos : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr (ipGlobalFiber_pos hb z)
  have hGne : (G.card : ℝ) ≠ 0 := ne_of_gt hGpos
  have hacc_sum : accProto P z =
      (∑ p ∈ G, P.expect fun π => if π.eval p.1 p.2 = true then (1 : ℝ) else 0) /
        (G.card : ℝ) := by
    dsimp only [accProto, accDet, accSet]
    have hpt : ∀ π : DetCommProtocol (IPInput n b) (IPInput n b) Bool,
        ((G ∩ univ.filter (fun p => π.eval p.1 p.2 = true)).card : ℝ) / (G.card : ℝ) =
          (∑ p ∈ G, if π.eval p.1 p.2 = true then (1 : ℝ) else 0) / (G.card : ℝ) := fun π => by
      congr 1
      have heq : G ∩ univ.filter (fun p => π.eval p.1 p.2 = true) =
          G.filter (fun p => π.eval p.1 p.2 = true) := by
        ext p; simp
      rw [heq, Finset.natCast_card_filter]
    have hexp_eq : (P.expect fun π =>
          ((G ∩ univ.filter (fun p => π.eval p.1 p.2 = true)).card : ℝ) / (G.card : ℝ)) =
        P.expect fun π =>
          (∑ p ∈ G, if π.eval p.1 p.2 = true then (1 : ℝ) else 0) / (G.card : ℝ) :=
      P.expect_congr fun e _ => hpt e.2
    rw [hexp_eq]
    dsimp only [FinDist.expect]
    have hlist_div : ∀ L : List (ℝ × DetCommProtocol (IPInput n b) (IPInput n b) Bool),
        (L.map fun e => e.1 * ((∑ p ∈ G, if e.2.eval p.1 p.2 = true then (1 : ℝ) else 0) /
          (G.card : ℝ))).sum =
        (∑ p ∈ G, (L.map fun e => e.1 * if e.2.eval p.1 p.2 = true then (1 : ℝ) else 0).sum) /
          (G.card : ℝ) := by
      intro L
      induction L with
      | nil => simp
      | cons e rest ih =>
          rw [List.map_cons, List.sum_cons, ih, ← mul_div_assoc, ← add_div, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          congr 1
    exact hlist_div P.entries
  have havg_err : (∑ p ∈ G, P.fnErrProb (liftedIPFn (b := b) f) p.1 p.2) / (G.card : ℝ) ≤ δ := by
    rw [div_le_iff₀ hGpos]
    calc ∑ p ∈ G, P.fnErrProb (liftedIPFn (b := b) f) p.1 p.2
        ≤ ∑ _p ∈ G, δ := Finset.sum_le_sum fun p _ => herr p.1 p.2
      _ = δ * (G.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hfiber_val : ∀ p ∈ G, liftedIPFn (b := b) f p.1 p.2 = f z := fun p hp => by
    have hl : liftIP p.1 p.2 = z := (Finset.mem_filter.mp hp).2
    dsimp only [liftedIPFn]
    rw [hl]
  cases hfz : f z with
  | false =>
      have heq_err : accProto P z =
          (∑ p ∈ G, P.fnErrProb (liftedIPFn (b := b) f) p.1 p.2) / (G.card : ℝ) := by
        rw [hacc_sum]
        congr 1
        refine Finset.sum_congr rfl fun p hp => ?_
        dsimp only [RandCommProtocol.fnErrProb]
        refine P.expect_congr fun e _ => ?_
        rw [hfiber_val p hp, hfz]
        cases e.2.eval p.1 p.2 <;> simp
      have hδ_nn : 0 ≤ δ := le_trans hnn (heq_err ▸ havg_err)
      simp only [boolInd, hfz, Bool.false_eq_true, ↓reduceIte, sub_zero]
      exact abs_le.mpr ⟨by linarith, heq_err ▸ havg_err⟩
  | true =>
      have hpt_err : ∀ p ∈ G,
          P.fnErrProb (liftedIPFn (b := b) f) p.1 p.2 =
            1 - P.expect (fun π => if π.eval p.1 p.2 = true then (1 : ℝ) else 0) := fun p hp => by
        have h1_exp : (1 : ℝ) -
            P.expect (fun π => if π.eval p.1 p.2 = true then (1 : ℝ) else 0) =
            P.expect (fun _ => (1 : ℝ)) -
              P.expect (fun π => if π.eval p.1 p.2 = true then (1 : ℝ) else 0) := by
          rw [P.expect_const 1]
        rw [h1_exp]
        dsimp only [RandCommProtocol.fnErrProb, FinDist.expect]
        have hsub_list :
            ∀ (inst : ∀ π : DetCommProtocol (IPInput n b) (IPInput n b) Bool,
                Decidable (π.eval p.1 p.2 = liftedIPFn (b := b) f p.1 p.2))
              (L : List (ℝ × DetCommProtocol (IPInput n b) (IPInput n b) Bool)),
            (L.map fun e => e.1 * @ite ℝ _ (inst e.2) 0 1).sum =
            (L.map fun e => e.1 * 1).sum -
              (L.map fun e => e.1 * if e.2.eval p.1 p.2 = true then (1 : ℝ) else 0).sum := by
          intro inst L
          induction L with
          | nil => simp
          | cons e rest ih =>
              rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
                List.map_cons, List.sum_cons, ih]
              by_cases hev : e.2.eval p.1 p.2 = true
              · have heq_f : e.2.eval p.1 p.2 = liftedIPFn (b := b) f p.1 p.2 := by
                  rw [hev, hfiber_val p hp, hfz]
                rw [@ite_of_pos ℝ _ (inst e.2) heq_f, ite_of_pos hev]
                ring
              · have hne_f : ¬ (e.2.eval p.1 p.2 = liftedIPFn (b := b) f p.1 p.2) := by
                  rw [hfiber_val p hp, hfz]; exact hev
                rw [@ite_of_neg ℝ _ (inst e.2) hne_f, ite_of_neg hev]
                ring
        exact hsub_list (fun _ => Classical.propDecidable _) P.entries
      have heq_err : 1 - accProto P z =
          (∑ p ∈ G, P.fnErrProb (liftedIPFn (b := b) f) p.1 p.2) / (G.card : ℝ) := by
        symm
        rw [Finset.sum_congr rfl hpt_err, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_one, sub_div, div_self hGne, hacc_sum]
      have hsub_le : 1 - accProto P z ≤ δ := heq_err ▸ havg_err
      have hδ_nn : 0 ≤ δ := le_trans (by linarith) hsub_le
      simp only [boolInd, hfz, ↓reduceIte]
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Nonnegative scalar rescaling `w · J` of a real `ConicalJunta n ℝ`. -/
def scaleConicalJunta {n : Nat} (w : ℝ) (hw : 0 ≤ w) (J : ConicalJunta n ℝ) :
    ConicalJunta n ℝ where
  terms := J.terms.map fun t => ⟨w * t.weight, t.cube⟩
  nonneg t ht := by
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    exact mul_nonneg hw (J.nonneg t₀ ht₀)

/-- `scaleConicalJunta` preserves width bounds `≤ d` and scales `.eval z` by `w`. -/
theorem scaleConicalJunta_spec {n d : Nat} (w : ℝ) (hw : 0 ≤ w) (J : ConicalJunta n ℝ)
    (hd : J.width ≤ d) :
    (scaleConicalJunta w hw J).width ≤ d ∧
    ∀ z : Assignment n, (scaleConicalJunta w hw J).eval z = w * J.eval z := by
  refine ⟨ConicalJunta.width_le_of_all _ d fun t ht => ?_, fun z => ?_⟩
  · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    dsimp only
    exact Nat.le_trans (J.term_width_le ht₀) hd
  · dsimp only [ConicalJunta.eval, scaleConicalJunta]
    rw [listSum_map, ← listSum_mul_left]
    refine PNP.ConicalJuntaAndNonnegRankCore.listSum_congr fun t _ => ?_
    ring

/-- Sum a finite list of `ConicalJunta n ℝ` parameterized by `a ∈ l` via term concatenation. -/
def sumConicalJuntas {n : Nat} {α : Type} :
    List α → (α → ConicalJunta n ℝ) → ConicalJunta n ℝ
  | [], _ => ⟨[], fun _ h => False.elim (List.not_mem_nil h)⟩
  | a :: as, g =>
      let rest := sumConicalJuntas as g
      { terms := (g a).terms ++ rest.terms
        nonneg := fun t ht => by
          rcases List.mem_append.mp ht with h1 | h2
          · exact (g a).nonneg t h1
          · exact rest.nonneg t h2 }

/-- `sumConicalJuntas l g` preserves common width bound `≤ d` and evaluates to the list sum of
`(g a).eval z`. -/
theorem sumConicalJuntas_spec {n d : Nat} {α : Type} (l : List α) (g : α → ConicalJunta n ℝ)
    (hd : ∀ a ∈ l, (g a).width ≤ d) :
    (sumConicalJuntas l g).width ≤ d ∧
    ∀ z : Assignment n, (sumConicalJuntas l g).eval z = (l.map fun a => (g a).eval z).sum := by
  induction l with
  | nil =>
      refine ⟨ConicalJunta.width_le_of_all _ d fun _ h => False.elim (List.not_mem_nil h),
        fun _ => rfl⟩
  | cons a as ih =>
      obtain ⟨ihw, ihe⟩ := ih fun b hb => hd b (List.mem_cons_of_mem a hb)
      have haw := hd a List.mem_cons_self
      refine ⟨ConicalJunta.width_le_of_all _ d fun t ht => ?_, fun z => ?_⟩
      · dsimp only [sumConicalJuntas] at ht
        rcases List.mem_append.mp ht with h1 | h2
        · exact Nat.le_trans ((g a).term_width_le h1) haw
        · exact Nat.le_trans ((sumConicalJuntas as g).term_width_le h2) ihw
      · dsimp only [ConicalJunta.eval, sumConicalJuntas]
        rw [listSum_append, List.map_cons, List.sum_cons]
        exact congrArg ((g a).eval z + ·) (ihe z)

/-- Direct sum-over-leaves `TR14-147` Theorem 1 conical-junta sandwich (`randComm_ip_junta_sandwich`):
for every cost-`≤ c` randomized communication protocol `P` on `IPInput n (ipBlockLen n)` and any
target width `d`, there is a width-`≤ d` conical junta `J : ConicalJunta n ℝ` sandwiching
`accProto P` within multiplicative error `2^{-(ipBlockLen n / 100)}` and total additive error
`2^c · 2^{-d · (ipBlockLen n / 20)}`. -/
theorem randComm_ip_junta_sandwich (n d c : Nat)
    (P : RandCommProtocol (IPInput n (ipBlockLen n)) (IPInput n (ipBlockLen n)) Bool)
    (hcost : P.cost ≤ c) :
    ∃ J : ConicalJunta n ℝ,
      J.width ≤ d ∧
      ∀ z : Assignment n,
        (1 - ((2 : ℝ) ^ (ipBlockLen n / 100))⁻¹) * J.eval z ≤ accProto P z ∧
        accProto P z ≤
          (1 + 4 * ((2 : ℝ) ^ (ipBlockLen n / 100))⁻¹) * J.eval z +
            (2 : ℝ) ^ c * ((2 : ℝ) ^ (d * (ipBlockLen n / 20)))⁻¹ := by
  classical
  set η : ℝ := ((2 : ℝ) ^ (ipBlockLen n / 100))⁻¹
  set τ : ℝ := ((2 : ℝ) ^ (d * (ipBlockLen n / 20)))⁻¹
  let rectJ : MonoRect (IPInput n (ipBlockLen n)) (IPInput n (ipBlockLen n)) Bool →
      ConicalJunta n ℝ := fun rc =>
    Classical.choose (tr14_thm1_ip_junta_theorem n d (monoRectX rc) (monoRectY rc))
  have hrectJ : ∀ rc, (rectJ rc).width ≤ d ∧ ∀ z : Assignment n,
      (1 - η) * (rectJ rc).eval z ≤ accRect (monoRectX rc) (monoRectY rc) z ∧
      accRect (monoRectX rc) (monoRectY rc) z ≤ (1 + 4 * η) * (rectJ rc).eval z + τ :=
    fun rc => Classical.choose_spec (tr14_thm1_ip_junta_theorem n d (monoRectX rc) (monoRectY rc))
  let detJ : DetCommProtocol (IPInput n (ipBlockLen n)) (IPInput n (ipBlockLen n)) Bool →
      ConicalJunta n ℝ := fun π =>
    sumConicalJuntas (oneLeafRects π) rectJ
  have hdetJ : ∀ π, π.ccCost ≤ c →
      (detJ π).width ≤ d ∧ ∀ z : Assignment n,
        (1 - η) * (detJ π).eval z ≤ accDet π z ∧
        accDet π z ≤ (1 + 4 * η) * (detJ π).eval z + (2 : ℝ) ^ c * τ := by
    intro π hπc
    obtain ⟨hdw, hde⟩ := sumConicalJuntas_spec (d := d) (oneLeafRects π) rectJ
      (fun rc _ => (hrectJ rc).1)
    refine ⟨hdw, fun z => ?_⟩
    rw [accDet_eq_sum_oneLeafRects π z, hde z]
    have hlist : ∀ L : List (MonoRect (IPInput n (ipBlockLen n)) (IPInput n (ipBlockLen n)) Bool),
        (1 - η) * (L.map fun rc => (rectJ rc).eval z).sum ≤
          (L.map fun rc => accRect (monoRectX rc) (monoRectY rc) z).sum ∧
        (L.map fun rc => accRect (monoRectX rc) (monoRectY rc) z).sum ≤
          (1 + 4 * η) * (L.map fun rc => (rectJ rc).eval z).sum + (L.length : ℝ) * τ := by
      intro L
      induction L with
      | nil => simp
      | cons rc rest ih =>
          obtain ⟨h1, h2⟩ := (hrectJ rc).2 z
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          exact ⟨by linarith [ih.1], by linarith [ih.2]⟩
    obtain ⟨hlo, hhi⟩ := hlist (oneLeafRects π)
    have hlen_le : ((oneLeafRects π).length : ℝ) ≤ (2 : ℝ) ^ c := by
      have hnat : (oneLeafRects π).length ≤ 2 ^ c :=
        Nat.le_trans (oneLeafRects_length_le π) (Nat.pow_le_pow_right (by decide) hπc)
      exact_mod_cast hnat
    have hτ_nn : 0 ≤ τ := by dsimp only [τ]; positivity
    exact ⟨hlo, le_trans hhi (by nlinarith)⟩
  let termJ : {e // e ∈ P.entries} → ConicalJunta n ℝ := fun s =>
    scaleConicalJunta s.1.1 (P.nonneg s.1 s.2) (detJ s.1.2)
  let J := sumConicalJuntas P.entries.attach termJ
  have hJw_e : ∀ s ∈ P.entries.attach, (termJ s).width ≤ d := fun s _ => by
    have hc_le : s.1.2.ccCost ≤ c := Nat.le_trans (P.ccCost_le_cost s.1 s.2) hcost
    exact (scaleConicalJunta_spec s.1.1 (P.nonneg s.1 s.2) (detJ s.1.2) (hdetJ s.1.2 hc_le).1).1
  obtain ⟨hJw, hJe⟩ := sumConicalJuntas_spec (d := d) P.entries.attach termJ hJw_e
  refine ⟨J, hJw, fun z => ?_⟩
  have hJe_exp : J.eval z = P.expect (fun π => (detJ π).eval z) := by
    rw [hJe z]
    dsimp only [FinDist.expect]
    have hmap_eq : (P.entries.attach.map fun s => (termJ s).eval z) =
        P.entries.attach.map (fun s => s.1.1 * (detJ s.1.2).eval z) :=
      List.map_congr_left fun s _ => by
        have hc_le : s.1.2.ccCost ≤ c := Nat.le_trans (P.ccCost_le_cost s.1 s.2) hcost
        exact (scaleConicalJunta_spec s.1.1 (P.nonneg s.1 s.2) (detJ s.1.2)
          (hdetJ s.1.2 hc_le).1).2 z
    rw [hmap_eq]
    have hatt : ∀ (L : List (ℝ × DetCommProtocol (IPInput n (ipBlockLen n))
          (IPInput n (ipBlockLen n)) Bool))
        (g : ℝ × DetCommProtocol (IPInput n (ipBlockLen n))
          (IPInput n (ipBlockLen n)) Bool → ℝ),
        (L.attach.map fun s => g s.1) = L.map g := fun _ _ => List.attach_map_val
    rw [hatt P.entries (fun e => e.1 * (detJ e.2).eval z)]
  rw [hJe_exp]
  constructor
  · rw [← FinDist.expect_const_mul]
    dsimp only [accProto]
    refine FinDist.expect_le_expect P fun e he => ?_
    exact ((hdetJ e.2 (Nat.le_trans (P.ccCost_le_cost e he) hcost)).2 z).1
  · dsimp only [accProto]
    have hexp_add : ∀ (g₁ g₂ : DetCommProtocol (IPInput n (ipBlockLen n))
          (IPInput n (ipBlockLen n)) Bool → ℝ),
        P.expect (fun π => g₁ π + g₂ π) = P.expect g₁ + P.expect g₂ := by
      intro g₁ g₂
      dsimp only [FinDist.expect]
      induction P.entries with
      | nil => simp
      | cons e rest ih =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
            List.map_cons, List.sum_cons, ih]
          ring
    have hrhs_eq : (1 + 4 * η) * P.expect (fun π => (detJ π).eval z) + (2 : ℝ) ^ c * τ =
        P.expect (fun π => (1 + 4 * η) * (detJ π).eval z + (2 : ℝ) ^ c * τ) := by
      rw [hexp_add, FinDist.expect_const_mul, P.expect_const]
    rw [hrhs_eq]
    refine FinDist.expect_le_expect P fun e he => ?_
    exact ((hdetJ e.2 (Nat.le_trans (P.ccCost_le_cost e he) hcost)).2 z).2

private theorem ceil_div_bounds (A B : Nat) (hB : 0 < B) :
    let d := (A + B - 1) / B
    A ≤ d * B ∧ d * B ≤ A + B - 1 := by
  intro d
  have hmod := Nat.div_add_mod (A + B - 1) B
  have hlt : (A + B - 1) % B < B := Nat.mod_lt _ hB
  dsimp only [d]
  rw [Nat.mul_comm]
  omega

/-- **Göös–Jayram Theorem 7.1 (`gj16_thm7_1_ip_comm_lifting`, `[GJ16-E5]`):**
At canonical block length `b = ipBlockLen n = 200⌈log₂(n + 2)⌉ + 800`, any randomized
communication protocol of cost `c` computing `f ∘ IP_b^n` with worst-case error `≤ ε / 2`
(`0 < ε`, `64 · 2^{-(b / 100)} ≤ ε`) yields an `ε`-approximate conical junta for `f` of width at
most `d = (c + ⌈log₂⌈8 / ε⌉⌉ + (b / 20) - 1) / (b / 20)`. Consequently, if every `ε`-approximate
conical junta for `f` has width `≥ D`, then
`D · (b / 20) ≤ c + ⌈log₂⌈8 / ε⌉⌉ + (b / 20)`. -/
theorem gj16_thm7_1_ip_comm_lifting {n c : Nat} {f : Assignment n → Bool} {ε : ℝ}
    (hε_pos : 0 < ε)
    (hη_le : 64 * ((2 : ℝ) ^ (ipBlockLen n / 100))⁻¹ ≤ ε)
    (hcc : HasRandCCCost (liftedIPFn (b := ipBlockLen n) f) (ε / 2) c) :
    let B := ipBlockLen n / 20
    let d := (c + Nat.clog 2 (Nat.ceil (8 / ε)) + B - 1) / B
    HasApproxConicalDeg f ε d ∧
    (∀ D : ℝ, (∀ d' : Nat, HasApproxConicalDeg f ε d' → D ≤ (d' : ℝ)) →
      D * (B : ℝ) ≤ (c : ℝ) + (Nat.clog 2 (Nat.ceil (8 / ε)) : ℝ) + (B : ℝ)) := by
  intro B d
  obtain ⟨hL4, _⟩ := ipScale_bounds n
  have hb2 : 2 ≤ ipBlockLen n := by dsimp only [ipBlockLen]; omega
  have hB_eq : B = 10 * ipScale n := by dsimp only [B, ipBlockLen]; omega
  have hB_pos : 0 < B := by omega
  have h100 : ipBlockLen n / 100 = 2 * ipScale n := by dsimp only [ipBlockLen]; omega
  obtain ⟨hA_le_dB, hdB_le⟩ := ceil_div_bounds (c + Nat.clog 2 (Nat.ceil (8 / ε))) B hB_pos
  obtain ⟨P, hPcost, hPerr⟩ := hcc
  obtain ⟨J, hJw, hJ⟩ := randComm_ip_junta_sandwich n d c P hPcost
  have htail_le : (2 : ℝ) ^ c * ((2 : ℝ) ^ (d * B))⁻¹ ≤ ε / 8 := by
    set M := Nat.ceil (8 / ε)
    have h8_le_M : 8 / ε ≤ (M : ℝ) := Nat.le_ceil (8 / ε)
    have hM_le_pow : (M : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 M := by
      have hnat : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog (by decide) M
      exact_mod_cast hnat
    have h8_le_pow : 8 / ε ≤ (2 : ℝ) ^ Nat.clog 2 M := le_trans h8_le_M hM_le_pow
    have hprod_le : (2 : ℝ) ^ c * (8 / ε) ≤ (2 : ℝ) ^ (d * B) := by
      calc (2 : ℝ) ^ c * (8 / ε)
          ≤ (2 : ℝ) ^ c * (2 : ℝ) ^ Nat.clog 2 M :=
            mul_le_mul_of_nonneg_left h8_le_pow (by positivity)
        _ = (2 : ℝ) ^ (c + Nat.clog 2 M) := (pow_add 2 c _).symm
        _ ≤ (2 : ℝ) ^ (d * B) := pow_le_pow_right₀ (by norm_num) hA_le_dB
    have hdB_pos : (0 : ℝ) < (2 : ℝ) ^ (d * B) := by positivity
    rw [← div_eq_mul_inv, div_le_iff₀ hdB_pos]
    have hrew : (2 : ℝ) ^ c = ((2 : ℝ) ^ c * (8 / ε)) * (ε / 8) := by
      field_simp [ne_of_gt hε_pos]
    rw [hrew, mul_comm (ε / 8)]
    exact mul_le_mul_of_nonneg_right hprod_le (by positivity)
  have hη_quarter : ((2 : ℝ) ^ (ipBlockLen n / 100))⁻¹ ≤ 1 / 256 := by
    rw [h100]
    exact (epsUnif_epsPack_bounds hL4).2.2.2
  have hη_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ (ipBlockLen n / 100))⁻¹ := by positivity
  have hdeg : HasApproxConicalDeg f ε d := by
    refine ⟨J, hJw, fun z => ?_⟩
    obtain ⟨hacc0, hacc1, hacc_err⟩ := accProto_approx_boolInd hb2 P hPerr z
    obtain ⟨hJlo, hJhi⟩ := hJ z
    have hJ_nn : 0 ≤ J.eval z := J.eval_nonneg z
    have hJ_le2 : J.eval z ≤ 2 := by nlinarith
    have hdiff1 : J.eval z - accProto P z ≤ ε / 2 := by nlinarith
    have hdiff2 : accProto P z - J.eval z ≤ ε / 2 := by
      have h1 : accProto P z ≤
          (1 + 4 * ((2 : ℝ) ^ (ipBlockLen n / 100))⁻¹) * J.eval z + ε / 8 :=
        le_trans hJhi (by linarith)
      nlinarith
    have hJ_acc : |J.eval z - accProto P z| ≤ ε / 2 :=
      abs_sub_le_iff.mpr ⟨hdiff1, hdiff2⟩
    have htri := abs_sub_le (J.eval z) (accProto P z) (boolInd ℝ f z)
    linarith
  refine ⟨hdeg, fun D hD => ?_⟩
  have hDd : D ≤ (d : ℝ) := hD d hdeg
  have hdB_real : (d : ℝ) * (B : ℝ) ≤
      (c : ℝ) + (Nat.clog 2 (Nat.ceil (8 / ε)) : ℝ) + (B : ℝ) := by
    have hnat : d * B ≤ c + Nat.clog 2 (Nat.ceil (8 / ε)) + B :=
      Nat.le_trans hdB_le (by omega)
    exact_mod_cast hnat
  exact le_trans (mul_le_mul_of_nonneg_right hDd (Nat.cast_nonneg B)) hdB_real

/-! ## Section 3: Fixed-Bipartition Embeddings (`[GJ16-E6]`) & Göös–Jayram Theorems 2.3 and 2.4 -/

/-- Zero-pad a `b`-bit block `w : Fin b → Bool` to length `M`. -/
def padBits (b M : Nat) (w : Fin b → Bool) : Fin M → Bool :=
  fun j => if h : j.val < b then w ⟨j.val, h⟩ else false

/-- Zero-padding from `b` bits to `M ≥ b` bits preserves `ip` identically. -/
theorem ip_padBits {b M : Nat} (hb : b ≤ M) (u v : Fin b → Bool) :
    ip (padBits b M u) (padBits b M v) = ip u v := by
  dsimp only [ip]
  congr 2
  let emb : Fin b ↪ Fin M :=
    ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hb⟩, fun i₁ i₂ h =>
      Fin.ext (by simpa using congrArg (Fin.val (n := M)) h)⟩
  have hmap : ((univ : Finset (Fin b)).filter fun i => (u i && v i) = true).map emb =
      (univ : Finset (Fin M)).filter
        (fun j => (padBits b M u j && padBits b M v j) = true) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hu : padBits b M u (emb i) = u i := by
        dsimp only [padBits]
        split_ifs with h
        · exact congrArg u (Fin.ext rfl)
        · exact absurd i.isLt h
      have hv : padBits b M v (emb i) = v i := by
        dsimp only [padBits]
        split_ifs with h
        · exact congrArg v (Fin.ext rfl)
        · exact absurd i.isLt h
      rw [hu, hv, hi]
    · intro hj
      by_cases hlt : j.val < b
      · refine ⟨⟨j.val, hlt⟩, ?_, Fin.ext rfl⟩
        simpa [padBits, hlt] using hj
      · simp [padBits, hlt] at hj
  rw [← Finset.card_map emb, hmap]

/-- Base identity `ip u v = (u 0 && v 0)` on `1 = 2 ^ 0` bit. -/
theorem ip_pow_zero (u v : Assignment (2 ^ 0)) :
    ip u v = (u ⟨0, by decide⟩ && v ⟨0, by decide⟩) := by
  dsimp only [ip]
  have hu : (univ : Finset (Fin (2 ^ 0))) = {(0 : Fin 1)} := by decide
  have h0 : (⟨0, by decide⟩ : Fin (2 ^ 0)) = (0 : Fin 1) := rfl
  rw [hu, h0]
  cases h1 : u (0 : Fin 1) <;> cases h2 : v (0 : Fin 1) <;> simp [h1, h2]

/-- Recursive halving identity `ip u v = xor (ip (leftHalf u) (leftHalf v))
(ip (rightHalf u) (rightHalf v))` on `2 ^ (t + 1)` bits. -/
theorem ip_pow_succ (t : Nat) (u v : Assignment (2 ^ (t + 1))) :
    ip u v = xor (ip (leftHalf u) (leftHalf v)) (ip (rightHalf u) (rightHalf v)) := by
  dsimp only [ip]
  let eL : Fin (2 ^ t) ↪ Fin (2 ^ (t + 1)) := ⟨leftIdx, leftIdx_injective⟩
  let eR : Fin (2 ^ t) ↪ Fin (2 ^ (t + 1)) := ⟨rightIdx, rightIdx_injective⟩
  let SL := ((univ : Finset (Fin (2 ^ t))).filter
    fun i => (leftHalf u i && leftHalf v i) = true).map eL
  let SR := ((univ : Finset (Fin (2 ^ t))).filter
    fun i => (rightHalf u i && rightHalf v i) = true).map eR
  have hdisj : Disjoint SL SR := Finset.disjoint_iff_ne.mpr fun a ha b hb heq => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hb
    exact leftIdx_ne_rightIdx i j heq
  have hunion : SL ∪ SR =
      (univ : Finset (Fin (2 ^ (t + 1)))).filter (fun k => (u k && v k) = true) := by
    ext k
    simp only [SL, SR, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, eL, eR, Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact hi
      · exact hj
    · intro hk
      by_cases hlt : k.val < 2 ^ t
      · left
        refine ⟨⟨k.val, hlt⟩, ?_, Fin.ext rfl⟩
        simpa [leftHalf, leftIdx] using hk
      · right
        have hklt : k.val - 2 ^ t < 2 ^ t := by
          have hk1 : k.val < 2 ^ t * 2 := by simpa only [Nat.pow_succ] using k.isLt
          omega
        have heq_k : rightIdx ⟨k.val - 2 ^ t, hklt⟩ = k := by
          apply Fin.ext; dsimp only [rightIdx]; omega
        refine ⟨⟨k.val - 2 ^ t, hklt⟩, ?_, heq_k⟩
        simpa [rightHalf, heq_k] using hk
  have hcard : ((univ : Finset (Fin (2 ^ (t + 1)))).filter
        (fun k => (u k && v k) = true)).card =
      ((univ : Finset (Fin (2 ^ t))).filter
        (fun i => (leftHalf u i && leftHalf v i) = true)).card +
      ((univ : Finset (Fin (2 ^ t))).filter
        (fun i => (rightHalf u i && rightHalf v i) = true)).card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  rw [hcard]
  set cL := ((univ : Finset (Fin (2 ^ t))).filter
    (fun i => (leftHalf u i && leftHalf v i) = true)).card
  set cR := ((univ : Finset (Fin (2 ^ t))).filter
    (fun i => (rightHalf u i && rightHalf v i) = true)).card
  by_cases hL : cL % 2 = 1 <;> by_cases hR : cR % 2 = 1
  · have hsum : (cL + cR) % 2 ≠ 1 := by omega
    simp [hL, hR, hsum]
  · have hsum : (cL + cR) % 2 = 1 := by omega
    simp [hL, hR, hsum]
  · have hsum : (cL + cR) % 2 = 1 := by omega
    simp [hL, hR, hsum]
  · have hsum : (cL + cR) % 2 ≠ 1 := by omega
    simp [hL, hR, hsum]

/-! ### Part 3A: Fixed-Bipartition `NAND^{∘k}` Submatrix Embedding & Göös–Jayram Theorem 2.3 -/

/-- Combine Alice (`xA` on even leaf indices `idx % 2 = 0`) and Bob (`yB` on odd leaf indices
`idx % 2 = 1`) into a `2 ^ K`-leaf assignment. -/
def nandJoinAB {K : Nat} (xA yB : Assignment (2 ^ K)) : Assignment (2 ^ K) :=
  fun idx => if idx.val % 2 = 0 then xA idx else yB idx

/-- Two-party `NAND^{∘K}` communication function under the fixed even/odd leaf bipartition
(`nandBipartFn K xA yB = nandEval K (nandJoinAB xA yB)`). -/
def nandBipartFn (K : Nat) (xA yB : Assignment (2 ^ K)) : Bool :=
  nandEval K (nandJoinAB xA yB)

/-- Four-subtree `NAND` depth-`(h + 2)` packer `combineQuads q0 q1 q2 q3`. -/
def combineQuads {h : Nat} (q0 q1 q2 q3 : Assignment (2 ^ h)) : Assignment (2 ^ (h + 2)) :=
  combineHalves (combineHalves q0 q1) (combineHalves q2 q3)

/-- `nandEval (h + 2)` on `combineQuads` computes two layers of `NAND`. -/
@[simp] theorem nandEval_combineQuads {h : Nat} (q0 q1 q2 q3 : Assignment (2 ^ h)) :
    nandEval (h + 2) (combineQuads q0 q1 q2 q3) =
      !(!(nandEval h q0 && nandEval h q1) && !(nandEval h q2 && nandEval h q3)) := by
  simp [combineQuads]

/-- For every `h ≥ 1`, `2 ^ h` is even, so `nandJoinAB` commutes with `combineHalves`. -/
theorem nandJoinAB_combineHalves {h : Nat} (hh : 1 ≤ h)
    (xAL xAR yBL yBR : Assignment (2 ^ h)) :
    nandJoinAB (combineHalves xAL xAR) (combineHalves yBL yBR) =
      combineHalves (nandJoinAB xAL yBL) (nandJoinAB xAR yBR) := by
  have heven : 2 ^ h % 2 = 0 := by
    have hm : h = (h - 1) + 1 := by omega
    rw [hm, Nat.pow_succ]
    omega
  funext idx
  dsimp only [nandJoinAB, combineHalves]
  by_cases hlt : idx.val < 2 ^ h
  · simp [hlt]
  · have hmod : (idx.val - 2 ^ h) % 2 = idx.val % 2 := by omega
    simp [hlt, hmod]

/-- For every `h ≥ 1`, `nandJoinAB` commutes with `combineQuads`. -/
theorem nandJoinAB_combineQuads {h : Nat} (hh : 1 ≤ h)
    (a0 a1 a2 a3 b0 b1 b2 b3 : Assignment (2 ^ h)) :
    nandJoinAB (combineQuads a0 a1 a2 a3) (combineQuads b0 b1 b2 b3) =
      combineQuads (nandJoinAB a0 b0) (nandJoinAB a1 b1)
        (nandJoinAB a2 b2) (nandJoinAB a3 b3) := by
  dsimp only [combineQuads]
  rw [nandJoinAB_combineHalves (by omega), nandJoinAB_combineHalves hh,
    nandJoinAB_combineHalves hh]

/-- Alice's recursive `IP_{2^t}`-into-`NAND^{∘(2t + 2)}` submatrix embedding with polarity `pol`
(`pol = true` computes `ip u v`, `pol = false` computes `!(ip u v)`). -/
def nandEmbedBlockX : ∀ (t : Nat), Bool → Assignment (2 ^ t) → Assignment (2 ^ (2 * t + 2))
  | 0, true, u =>
      let a := u ⟨0, by decide⟩
      combineQuads (fun _ => a) (fun _ => false) (fun _ => false) (fun _ => false)
  | 0, false, u =>
      let a := u ⟨0, by decide⟩
      combineQuads (fun _ => !a) (fun _ => false) (fun _ => true) (fun _ => false)
  | t + 1, true, u =>
      combineQuads
        (nandEmbedBlockX t true (leftHalf u))
        (nandEmbedBlockX t false (rightHalf u))
        (nandEmbedBlockX t false (leftHalf u))
        (nandEmbedBlockX t true (rightHalf u))
  | t + 1, false, u =>
      combineQuads
        (nandEmbedBlockX t true (leftHalf u))
        (nandEmbedBlockX t true (rightHalf u))
        (nandEmbedBlockX t false (leftHalf u))
        (nandEmbedBlockX t false (rightHalf u))

/-- Bob's recursive `IP_{2^t}`-into-`NAND^{∘(2t + 2)}` submatrix embedding with polarity `pol`. -/
def nandEmbedBlockY : ∀ (t : Nat), Bool → Assignment (2 ^ t) → Assignment (2 ^ (2 * t + 2))
  | 0, true, v =>
      let b := v ⟨0, by decide⟩
      combineQuads (fun _ => false) (fun _ => b) (fun _ => false) (fun _ => false)
  | 0, false, v =>
      let b := v ⟨0, by decide⟩
      combineQuads (fun _ => false) (fun _ => true) (fun _ => false) (fun _ => !b)
  | t + 1, true, v =>
      combineQuads
        (nandEmbedBlockY t true (leftHalf v))
        (nandEmbedBlockY t false (rightHalf v))
        (nandEmbedBlockY t false (leftHalf v))
        (nandEmbedBlockY t true (rightHalf v))
  | t + 1, false, v =>
      combineQuads
        (nandEmbedBlockY t true (leftHalf v))
        (nandEmbedBlockY t true (rightHalf v))
        (nandEmbedBlockY t false (leftHalf v))
        (nandEmbedBlockY t false (rightHalf v))

/-- Exact polarity-aware `IP_{2^t}`-into-`NAND^{∘(2t + 2)}` evaluation identity (`[GJ16-E6]`). -/
theorem nandEmbedBlock_eval :
    ∀ (t : Nat) (pol : Bool) (u v : Assignment (2 ^ t)),
      nandBipartFn (2 * t + 2) (nandEmbedBlockX t pol u) (nandEmbedBlockY t pol v) =
        if pol then ip u v else !(ip u v)
  | 0, pol, u, v => by
      rw [ip_pow_zero]
      have h0 : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : Bool),
          nandBipartFn 2
            (combineQuads (h := 0) (fun _ => a0) (fun _ => a1) (fun _ => a2) (fun _ => a3))
            (combineQuads (h := 0) (fun _ => b0) (fun _ => b1) (fun _ => b2) (fun _ => b3)) =
            !(!(a0 && b1) && !(a2 && b3)) := by
        intro a0 a1 a2 a3 b0 b1 b2 b3
        dsimp only [nandBipartFn]
        have hj : nandJoinAB
            (combineQuads (h := 0) (fun _ => a0) (fun _ => a1) (fun _ => a2) (fun _ => a3))
            (combineQuads (h := 0) (fun _ => b0) (fun _ => b1) (fun _ => b2) (fun _ => b3)) =
            combineQuads (h := 0) (fun _ => a0) (fun _ => b1) (fun _ => a2) (fun _ => b3) := by
          funext ⟨idx, hidx⟩
          match idx with
          | 0 => simp [nandJoinAB, combineQuads, combineHalves]
          | 1 => simp [nandJoinAB, combineQuads, combineHalves]
          | 2 => simp [nandJoinAB, combineQuads, combineHalves]
          | 3 => simp [nandJoinAB, combineQuads, combineHalves]
          | idx + 4 => omega
        rw [hj, nandEval_combineQuads]
        rfl
      cases pol <;>
        (dsimp only [nandEmbedBlockX, nandEmbedBlockY]; rw [h0];
         cases u ⟨0, by decide⟩ <;> cases v ⟨0, by decide⟩ <;> rfl)
  | t + 1, true, u, v => by
      change nandEval ((2 * t + 2) + 2)
        (nandJoinAB (nandEmbedBlockX (t + 1) true u) (nandEmbedBlockY (t + 1) true v)) = _
      dsimp only [nandEmbedBlockX, nandEmbedBlockY]
      rw [nandJoinAB_combineQuads (by omega), nandEval_combineQuads, ip_pow_succ]
      have ihLT := nandEmbedBlock_eval t true (leftHalf u) (leftHalf v)
      have ihLF := nandEmbedBlock_eval t false (leftHalf u) (leftHalf v)
      have ihRT := nandEmbedBlock_eval t true (rightHalf u) (rightHalf v)
      have ihRF := nandEmbedBlock_eval t false (rightHalf u) (rightHalf v)
      dsimp only [nandBipartFn] at ihLT ihLF ihRT ihRF
      rw [ihLT, ihRF, ihLF, ihRT]
      cases ip (leftHalf u) (leftHalf v) <;> cases ip (rightHalf u) (rightHalf v) <;> rfl
  | t + 1, false, u, v => by
      change nandEval ((2 * t + 2) + 2)
        (nandJoinAB (nandEmbedBlockX (t + 1) false u) (nandEmbedBlockY (t + 1) false v)) = _
      dsimp only [nandEmbedBlockX, nandEmbedBlockY]
      rw [nandJoinAB_combineQuads (by omega), nandEval_combineQuads, ip_pow_succ]
      have ihLT := nandEmbedBlock_eval t true (leftHalf u) (leftHalf v)
      have ihLF := nandEmbedBlock_eval t false (leftHalf u) (leftHalf v)
      have ihRT := nandEmbedBlock_eval t true (rightHalf u) (rightHalf v)
      have ihRF := nandEmbedBlock_eval t false (rightHalf u) (rightHalf v)
      dsimp only [nandBipartFn] at ihLT ihLF ihRT ihRF
      rw [ihLT, ihRT, ihLF, ihRF]
      cases ip (leftHalf u) (leftHalf v) <;> cases ip (rightHalf u) (rightHalf v) <;> rfl

/-- Pack `2 ^ k₁` subtrees of depth `m` (`Assignment (2 ^ m)`) into a single assignment of depth
`m + k₁` (`Assignment (2 ^ (m + k₁))`) along the binary `NAND` tree. -/
def treePackNand {m : Nat} :
    ∀ k₁ : Nat, (Fin (2 ^ k₁) → Assignment (2 ^ m)) → Assignment (2 ^ (m + k₁))
  | 0, xs => xs ⟨0, by decide⟩
  | k₁ + 1, xs =>
      combineHalves
        (treePackNand k₁ fun i => xs (leftIdx i))
        (treePackNand k₁ fun i => xs (rightIdx i))

/-- Evaluating `nandEval (m + k₁)` on `treePackNand k₁ xs` composes `nandEval k₁` with `nandEval m`
on each subtree `xs i`. -/
theorem nandEval_treePackNand {m : Nat} :
    ∀ (k₁ : Nat) (xs : Fin (2 ^ k₁) → Assignment (2 ^ m)),
      nandEval (m + k₁) (treePackNand k₁ xs) = nandEval k₁ (fun i => nandEval m (xs i))
  | 0, _ => rfl
  | k₁ + 1, xs => by
      change nandEval ((m + k₁) + 1) (combineHalves _ _) = _
      rw [nandEval_combineHalves, nandEval_treePackNand k₁, nandEval_treePackNand k₁]
      rfl

/-- For `1 ≤ m`, `nandJoinAB` commutes with `treePackNand k₁`. -/
theorem nandJoinAB_treePackNand {m : Nat} (hm : 1 ≤ m) :
    ∀ (k₁ : Nat) (xsA ysB : Fin (2 ^ k₁) → Assignment (2 ^ m)),
      nandJoinAB (treePackNand k₁ xsA) (treePackNand k₁ ysB) =
        treePackNand k₁ (fun i => nandJoinAB (xsA i) (ysB i))
  | 0, _, _ => rfl
  | k₁ + 1, xsA, ysB => by
      change nandJoinAB (combineHalves _ _) (combineHalves _ _) = combineHalves _ _
      rw [nandJoinAB_combineHalves (h := m + k₁) (by omega), nandJoinAB_treePackNand hm k₁,
        nandJoinAB_treePackNand hm k₁]

/-- Alice's global `NAND^{∘k₁} ∘ IP_b^{2^{k₁}}`-into-`NAND^{∘(k₁ + (2t + 2))}` projection. -/
def nandEmbedIPX (k₁ b t : Nat) (x : IPInput (2 ^ k₁) b) :
    Assignment (2 ^ (k₁ + (2 * t + 2))) :=
  let hswap : 2 ^ ((2 * t + 2) + k₁) = 2 ^ (k₁ + (2 * t + 2)) := by
    congr 1; omega
  fun idx =>
    treePackNand (m := 2 * t + 2) k₁
      (fun i => nandEmbedBlockX t true (padBits b (2 ^ t) (x i)))
      (finCongr hswap.symm idx)

/-- Bob's global `NAND^{∘k₁} ∘ IP_b^{2^{k₁}}`-into-`NAND^{∘(k₁ + (2t + 2))}` projection. -/
def nandEmbedIPY (k₁ b t : Nat) (y : IPInput (2 ^ k₁) b) :
    Assignment (2 ^ (k₁ + (2 * t + 2))) :=
  let hswap : 2 ^ ((2 * t + 2) + k₁) = 2 ^ (k₁ + (2 * t + 2)) := by
    congr 1; omega
  fun idx =>
    treePackNand (m := 2 * t + 2) k₁
      (fun i => nandEmbedBlockY t true (padBits b (2 ^ t) (y i)))
      (finCongr hswap.symm idx)

private theorem nandEval_cast_eq {K₁ K₂ : Nat} (h : K₁ = K₂) (z : Assignment (2 ^ K₁)) :
    nandEval K₂ (fun idx => z (finCongr (by rw [h]) idx)) = nandEval K₁ z := by
  subst h
  rfl

/-- **Fixed-Bipartition `NAND^{∘k₁} ∘ IP_b^{2^{k₁}}` Submatrix Embedding (`nandEmbedIP_eval`,
`[GJ16-E6]`):** whenever `b ≤ 2 ^ t`, `nandBipartFn (k₁ + (2 * t + 2))` restricted to
`(nandEmbedIPX, nandEmbedIPY)` computes `liftedIPFn (nandEval k₁)` with zero communication. -/
theorem nandEmbedIP_eval (k₁ b t : Nat) (hb : b ≤ 2 ^ t)
    (x y : IPInput (2 ^ k₁) b) :
    nandBipartFn (k₁ + (2 * t + 2)) (nandEmbedIPX k₁ b t x) (nandEmbedIPY k₁ b t y) =
      liftedIPFn (b := b) (nandEval k₁) x y := by
  have hk : (2 * t + 2) + k₁ = k₁ + (2 * t + 2) := by omega
  dsimp only [nandBipartFn, nandEmbedIPX, nandEmbedIPY]
  have hjoin : nandJoinAB
      (fun idx => treePackNand (m := 2 * t + 2) k₁
        (fun i => nandEmbedBlockX t true (padBits b (2 ^ t) (x i)))
        (finCongr (by rw [hk]) idx))
      (fun idx => treePackNand (m := 2 * t + 2) k₁
        (fun i => nandEmbedBlockY t true (padBits b (2 ^ t) (y i)))
        (finCongr (by rw [hk]) idx)) =
      fun idx =>
        (nandJoinAB
          (treePackNand (m := 2 * t + 2) k₁
            (fun i => nandEmbedBlockX t true (padBits b (2 ^ t) (x i))))
          (treePackNand (m := 2 * t + 2) k₁
            (fun i => nandEmbedBlockY t true (padBits b (2 ^ t) (y i)))))
          (finCongr (by rw [hk]) idx) := by
    funext idx
    simp [nandJoinAB]
  rw [hjoin, nandEval_cast_eq hk, nandJoinAB_treePackNand (by omega), nandEval_treePackNand]
  dsimp only [liftedIPFn]
  congr 1
  funext i
  have hblk := nandEmbedBlock_eval t true (padBits b (2 ^ t) (x i)) (padBits b (2 ^ t) (y i))
  dsimp only [nandBipartFn] at hblk
  rw [hblk]
  simp [ip_padBits hb, liftIP]

/-- Sharp rational and binary-exponent bounds `843 / 500 < swAlpha` (`1.686 < (1 + √33)/4`),
`8 < swAlpha ^ 4`, and `753 / 1000 < log₂ swAlpha` witnessing the `Ω̃(N^{0.753...})` exponent of
Theorem 2.3. -/
theorem swAlpha_exponent_gt_753 :
    (843 / 500 : ℝ) < swAlpha ∧
    (8 : ℝ) < swAlpha ^ 4 ∧
    (753 / 1000 : ℝ) < Real.log swAlpha / Real.log 2 := by
  have hsqrt : (2872 / 500 : ℝ) < Real.sqrt 33 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hrat : (843 / 500 : ℝ) < swAlpha := by
    unfold swAlpha; linarith
  have h8 : (8 : ℝ) < swAlpha ^ 4 := by
    have hbase : (8 : ℝ) < (843 / 500 : ℝ) ^ 4 := by norm_num
    exact lt_trans hbase (pow_lt_pow_left₀ hrat (by norm_num) (by decide))
  refine ⟨hrat, h8, ?_⟩
  have hsqrt2 : (11489 / 2000 : ℝ) < Real.sqrt 33 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hrat2 : (13489 / 8000 : ℝ) < swAlpha := by
    unfold swAlpha; linarith
  have hp8 : (6533 / 100 : ℝ) < (13489 / 8000 : ℝ) ^ 8 := by norm_num
  have h69 : (2 : ℝ) ^ 52 < swAlpha ^ 69 := by
    have hstep : (2 : ℝ) ^ 52 < (13489 / 8000 : ℝ) ^ 69 := by
      have h1 : (6533 / 100 : ℝ) ^ 8 * (13489 / 8000 : ℝ) ^ 5 ≤
          ((13489 / 8000 : ℝ) ^ 8) ^ 8 * (13489 / 8000 : ℝ) ^ 5 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hp8.le 8) (by positivity)
      have hlow : (2 : ℝ) ^ 52 < (6533 / 100 : ℝ) ^ 8 * (13489 / 8000 : ℝ) ^ 5 := by norm_num
      have hexp : ((13489 / 8000 : ℝ) ^ 8) ^ 8 * (13489 / 8000 : ℝ) ^ 5 =
          (13489 / 8000 : ℝ) ^ 69 := by
        rw [← pow_mul, ← pow_add]
      linarith
    exact lt_trans hstep (pow_lt_pow_left₀ hrat2 (by norm_num) (by decide))
  have hlog_lt : Real.log ((2 : ℝ) ^ 52) < Real.log (swAlpha ^ 69) :=
    Real.log_lt_log (by positivity) h69
  rw [Real.log_pow, Real.log_pow] at hlog_lt
  push_cast at hlog_lt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [lt_div_iff₀ hlog2_pos]
  linarith

/-- **Göös–Jayram Theorem 2.3 (`gj16_thm2_3_nand_bpp_cc_lb`, `[GJ16-E6]`):**
For every `k₁ ≥ 4`, at `b = ipBlockLen (2 ^ k₁)`, `t = ⌈log₂ b⌉`, and total tree depth
`k = k₁ + (2 * t + 2)` (`N = 2 ^ k = O(2^{k₁} · k₁²)` leaves), every `(1 / 3)`-error public-coin
randomized communication protocol of cost `c` for `nandBipartFn k` satisfies
`(1 / 60) * swAlpha ^ k₁ * (b / 20) ≤ (12 * k₁ + 13) * c` and `(1 / 120) * swAlpha ^ k₁ ≤ c`
(`BPP^{cc}_{1/3}(NAND^{∘k}) = Ω(swAlpha^{k₁}) = Ω̃(N^{0.753...})`). -/
theorem gj16_thm2_3_nand_bpp_cc_lb {k₁ c : Nat} (hk₁ : 4 ≤ k₁) :
    let b := ipBlockLen (2 ^ k₁)
    let t := Nat.clog 2 b
    let k := k₁ + (2 * t + 2)
    HasRandCCCost (nandBipartFn k) (1 / 3) c →
      (1 / 60 : ℝ) * swAlpha ^ k₁ * ((b / 20 : Nat) : ℝ) ≤
        ((12 * k₁ + 13 : Nat) : ℝ) * (c : ℝ) ∧
      (1 / 120 : ℝ) * swAlpha ^ k₁ ≤ (c : ℝ) := by
  intro b t k hcc
  have hb_pow : b ≤ 2 ^ t := Nat.le_pow_clog (by decide) b
  have hpull : HasRandCCCost (liftedIPFn (b := b) (nandEval k₁)) (1 / 3) c :=
    randCC_pullback (nandEmbedIPX k₁ b t) (nandEmbedIPY k₁ b t)
      (nandEmbedIP_eval k₁ b t hb_pow) hcc
  have hamp : HasRandCCCost (liftedIPFn (b := b) (nandEval k₁))
      (((2 : ℝ) ^ k₁)⁻¹ / 2) ((12 * k₁ + 13) * c) :=
    (randCC_amplify_third_exp hpull k₁).1
  have hη : 64 * ((2 : ℝ) ^ (b / 100))⁻¹ ≤ ((2 : ℝ) ^ k₁)⁻¹ := by
    obtain ⟨_, hLpow⟩ := ipScale_bounds (2 ^ k₁)
    have h100 : b / 100 = 2 * ipScale (2 ^ k₁) := by dsimp only [b, ipBlockLen]; omega
    have hnat : 64 * 2 ^ k₁ ≤ 2 ^ (b / 100) := by
      rw [h100, Nat.mul_comm 2 (ipScale (2 ^ k₁)), Nat.pow_mul]
      have h1 : 64 * 2 ^ k₁ ≤ (16 * (2 ^ k₁ + 2)) ^ 2 := by nlinarith [Nat.zero_le (2 ^ k₁)]
      have h2 : (16 * (2 ^ k₁ + 2)) ^ 2 ≤ (2 ^ ipScale (2 ^ k₁)) ^ 2 :=
        Nat.pow_le_pow_left hLpow 2
      exact Nat.le_trans h1 h2
    have hreal : (64 : ℝ) * (2 : ℝ) ^ k₁ ≤ (2 : ℝ) ^ (b / 100) := by exact_mod_cast hnat
    have hp1 : (0 : ℝ) < (2 : ℝ) ^ (b / 100) := by positivity
    have hp2 : (0 : ℝ) < (2 : ℝ) ^ k₁ := by positivity
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hp1 hp2]
    linarith
  have hlift := (gj16_thm7_1_ip_comm_lifting (n := 2 ^ k₁) (c := (12 * k₁ + 13) * c)
    (f := nandEval k₁) (ε := ((2 : ℝ) ^ k₁)⁻¹) (by positivity) hη hamp).2
    ((1 / 6 : ℝ) * swAlpha ^ k₁)
    (fun d' hd' => (gj16_thm2_1_nand_inv2k hk₁ (by positivity)
      (by rw [one_div]) hd').2.1)
  have hceil_clog : Nat.clog 2 (Nat.ceil (8 / ((2 : ℝ) ^ k₁)⁻¹)) ≤ k₁ + 3 := by
    have hval : 8 / ((2 : ℝ) ^ k₁)⁻¹ = ((2 ^ (k₁ + 3) : Nat) : ℝ) := by
      rw [div_inv_eq_mul, pow_add]; push_cast; ring
    rw [hval, Nat.ceil_natCast]
    exact Nat.clog_le_of_le_pow (Nat.le_refl _)
  have hB_ge : 10 * k₁ + 50 ≤ b / 20 := by
    have hBeq : b / 20 = 10 * (Nat.clog 2 (2 ^ k₁ + 2) + 4) := by
      dsimp only [b, ipBlockLen, ipScale]; omega
    have hcl : k₁ + 1 ≤ Nat.clog 2 (2 ^ k₁ + 2) := by
      by_contra hlt
      have hle : Nat.clog 2 (2 ^ k₁ + 2) ≤ k₁ := by omega
      have hpow : 2 ^ k₁ + 2 ≤ 2 ^ Nat.clog 2 (2 ^ k₁ + 2) :=
        Nat.le_pow_clog (by decide) _
      have hpow2 : 2 ^ Nat.clog 2 (2 ^ k₁ + 2) ≤ 2 ^ k₁ :=
        Nat.pow_le_pow_right (by decide) hle
      omega
    omega
  have hsw8 : (8 : ℝ) ≤ swAlpha ^ k₁ := by
    calc (8 : ℝ) ≤ swAlpha ^ 4 := swAlpha_exponent_gt_753.2.1.le
      _ ≤ swAlpha ^ k₁ := pow_le_pow_right₀ (by linarith [swAlpha_exponent_gt_753.1]) hk₁
  let B : ℝ := ((b / 20 : Nat) : ℝ)
  have hB_real : (10 : ℝ) * (k₁ : ℝ) + 50 ≤ B := by
    dsimp only [B]
    have h0 : ((10 * k₁ + 50 : Nat) : ℝ) ≤ ((b / 20 : Nat) : ℝ) := Nat.cast_le.mpr hB_ge
    push_cast at h0
    exact h0
  have hcl_real : (Nat.clog 2 (Nat.ceil (8 / ((2 : ℝ) ^ k₁)⁻¹)) : ℝ) ≤ (k₁ : ℝ) + 3 := by
    have h0 : ((Nat.clog 2 (Nat.ceil (8 / ((2 : ℝ) ^ k₁)⁻¹)) : Nat) : ℝ) ≤
        ((k₁ + 3 : Nat) : ℝ) := Nat.cast_le.mpr hceil_clog
    push_cast at h0
    exact h0
  have hB_pos : 0 < B := by linarith [Nat.cast_nonneg (α := ℝ) k₁]
  have hliftB : (1 / 6 : ℝ) * swAlpha ^ k₁ * B ≤
      (((12 * k₁ + 13) * c : Nat) : ℝ) +
        (Nat.clog 2 (Nat.ceil (8 / ((2 : ℝ) ^ k₁)⁻¹)) : ℝ) + B := hlift
  have h1 : (1 / 60 : ℝ) * swAlpha ^ k₁ * B ≤
      (((12 * k₁ + 13) * c : Nat) : ℝ) := by
    have hkB : (k₁ : ℝ) + 3 ≤ (1 / 5 : ℝ) * B := by linarith [hB_real]
    have h65 : (6 / 5 : ℝ) * B ≤ (9 / 60 : ℝ) * swAlpha ^ k₁ * B := by
      have hmul : (6 / 5 : ℝ) * 1 ≤ (6 / 5 : ℝ) * ((1 / 8 : ℝ) * swAlpha ^ k₁) := by
        linarith [hsw8]
      have hmulB := mul_le_mul_of_nonneg_right hmul hB_pos.le
      linarith [hmulB]
    linarith [hliftB, hcl_real, hkB, h65]
  have hcast_mul : (((12 * k₁ + 13) * c : Nat) : ℝ) =
      ((12 * k₁ + 13 : Nat) : ℝ) * (c : ℝ) := by push_cast; rfl
  rw [hcast_mul] at h1
  refine ⟨h1, ?_⟩
  have hden_le : ((12 * k₁ + 13 : Nat) : ℝ) ≤ 2 * B := by
    have hcast : ((12 * k₁ + 13 : Nat) : ℝ) = 12 * (k₁ : ℝ) + 13 := by push_cast; ring
    linarith [hB_real, hcast, Nat.cast_nonneg (α := ℝ) k₁]
  have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have h2Bc : (2 * B) * ((1 / 120 : ℝ) * swAlpha ^ k₁) ≤ (2 * B) * (c : ℝ) := by
    have hrw : (2 * B) * ((1 / 120 : ℝ) * swAlpha ^ k₁) = (1 / 60 : ℝ) * swAlpha ^ k₁ * B := by
      ring
    rw [hrw]
    exact le_trans h1 (mul_le_mul_of_nonneg_right hden_le hc_nn)
  exact le_of_mul_le_mul_left h2Bc (mul_pos (by norm_num) hB_pos)

/-! ### Part 3B: Fixed-Bipartition `Maj_3^{∘k}` Submatrix Embedding & Göös–Jayram Theorem 2.4 -/

/-- Combine Alice (`xA` on leaf indices `idx % 3 ≠ 1`) and Bob (`yB` on leaf indices
`idx % 3 = 1`) into a `3 ^ K`-leaf assignment. -/
def maj3JoinAB {K : Nat} (xA yB : Assignment (3 ^ K)) : Assignment (3 ^ K) :=
  fun idx => if idx.val % 3 = 1 then yB idx else xA idx

/-- Two-party `Maj_3^{∘K}` communication function under the fixed mod-`3` leaf bipartition
(`maj3BipartFn K xA yB = maj3Eval K (maj3JoinAB xA yB)`). -/
def maj3BipartFn (K : Nat) (xA yB : Assignment (3 ^ K)) : Bool :=
  maj3Eval K (maj3JoinAB xA yB)

/-- Pack three depth-`K` ternary subtrees `t0, t1, t2 : Assignment (3 ^ K)` into a depth-`(K + 1)`
assignment `Assignment (3 ^ (K + 1))`. -/
def combineTernary {K : Nat} (t0 t1 t2 : Assignment (3 ^ K)) : Assignment (3 ^ (K + 1)) :=
  let hpow : 3 * 3 ^ K = 3 ^ (K + 1) := by rw [Nat.pow_succ]; ring
  fun idx =>
    joinBlocks (n := 3) (m := 3 ^ K)
      (fun s => match s.val with | 0 => t0 | 1 => t1 | _ => t2)
      (finCongr hpow.symm idx)

/-- `maj3Eval (K + 1)` on `combineTernary t0 t1 t2` evaluates `Maj_3` of the three subtree values. -/
@[simp] theorem maj3Eval_combineTernary {K : Nat} (t0 t1 t2 : Assignment (3 ^ K)) :
    maj3Eval (K + 1) (combineTernary t0 t1 t2) =
      ((maj3Eval K t0 && maj3Eval K t1) ||
       (maj3Eval K t1 && maj3Eval K t2) ||
       (maj3Eval K t0 && maj3Eval K t2)) := by
  let hpow : 3 * 3 ^ K = 3 ^ (K + 1) := by rw [Nat.pow_succ]; ring
  change composeFn maj3Fn (maj3Eval K)
    (fun idx => (combineTernary t0 t1 t2) (finCongr hpow idx)) = _
  have hcancel : (fun idx => (combineTernary t0 t1 t2) (finCongr hpow idx)) =
      joinBlocks (n := 3) (m := 3 ^ K)
        (fun s => match s.val with | 0 => t0 | 1 => t1 | _ => t2) := by
    funext idx
    simp [combineTernary]
  rw [hcancel]
  dsimp only [composeFn]
  rw [splitBlocks_joinBlocks, maj3Fn_eq]
  rfl

/-- Constant assignments `fun _ => bit` evaluate to `bit` under `maj3Eval K` for all `K`. -/
@[simp] theorem maj3Eval_const :
    ∀ (K : Nat) (bit : Bool), maj3Eval K (fun _ => bit) = bit
  | 0, bit => by dsimp only [maj3Eval, id1Fn]
  | K + 1, bit => by
      have hct : (fun _ : Fin (3 ^ (K + 1)) => bit) =
          combineTernary (K := K) (fun _ => bit) (fun _ => bit) (fun _ => bit) := by
        funext idx
        dsimp only [combineTernary, joinBlocks]
        rcases ((blockFinEquiv 3 (3 ^ K)).symm (finCongr _ idx)).1.val with _ | _ | _ <;> rfl
      rw [hct, maj3Eval_combineTernary, maj3Eval_const K bit]
      cases bit <;> rfl

/-- `maj3JoinAB` of identical constant assignments `(fun _ => bit)` equals `(fun _ => bit)`. -/
@[simp] theorem maj3JoinAB_const {K : Nat} (bit : Bool) :
    maj3JoinAB (K := K) (fun _ => bit) (fun _ => bit) = (fun _ => bit) := by
  funext idx
  dsimp only [maj3JoinAB]
  split <;> rfl

/-- For every `K ≥ 1`, `3 ∣ 3 ^ K`, so `maj3JoinAB` commutes with `combineTernary`. -/
theorem maj3JoinAB_combineTernary {K : Nat} (hK : 1 ≤ K)
    (a0 a1 a2 b0 b1 b2 : Assignment (3 ^ K)) :
    maj3JoinAB (combineTernary a0 a1 a2) (combineTernary b0 b1 b2) =
      combineTernary (maj3JoinAB a0 b0) (maj3JoinAB a1 b1) (maj3JoinAB a2 b2) := by
  let hpow : 3 * 3 ^ K = 3 ^ (K + 1) := by rw [Nat.pow_succ]; ring
  have hdiv3 : 3 ^ K % 3 = 0 := by
    have hm : K = (K - 1) + 1 := by omega
    rw [hm, Nat.pow_succ]
    omega
  funext idx
  dsimp only [maj3JoinAB, combineTernary, joinBlocks]
  set k' := finCongr hpow.symm idx
  set p := (blockFinEquiv 3 (3 ^ K)).symm k'
  have hp_eq : p.1.val * 3 ^ K + p.2.val = idx.val := by
    have hr := (blockFinEquiv 3 (3 ^ K)).right_inv k'
    have hv := congrArg Fin.val hr
    dsimp only [blockFinIdx, p, k', finCongr_apply, Fin.val_cast] at hv
    exact hv
  have hmod : idx.val % 3 = p.2.val % 3 := by
    rw [← hp_eq, Nat.add_mod, Nat.mul_mod, hdiv3, Nat.mul_zero, Nat.zero_mod, Nat.zero_add,
      Nat.mod_mod]
  rw [hmod]
  match p.1.val with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

/-- Alice's recursive `IP_{2^t}`-into-`Maj_3^{∘(2t + 1)}` submatrix embedding with polarity `pol`. -/
def maj3EmbedBlockX : ∀ (t : Nat), Bool → Assignment (2 ^ t) → Assignment (3 ^ (2 * t + 1))
  | 0, true, u =>
      let a := u ⟨0, by decide⟩
      combineTernary (K := 0) (fun _ => a) (fun _ => false) (fun _ => false)
  | 0, false, u =>
      let a := u ⟨0, by decide⟩
      combineTernary (K := 0) (fun _ => !a) (fun _ => false) (fun _ => true)
  | t + 1, true, u =>
      combineTernary
        (combineTernary
          (maj3EmbedBlockX t true (leftHalf u))
          (maj3EmbedBlockX t false (rightHalf u))
          (fun _ => false))
        (combineTernary
          (maj3EmbedBlockX t false (leftHalf u))
          (maj3EmbedBlockX t true (rightHalf u))
          (fun _ => false))
        (fun _ => true)
  | t + 1, false, u =>
      combineTernary
        (combineTernary
          (maj3EmbedBlockX t false (leftHalf u))
          (maj3EmbedBlockX t true (rightHalf u))
          (fun _ => true))
        (combineTernary
          (maj3EmbedBlockX t true (leftHalf u))
          (maj3EmbedBlockX t false (rightHalf u))
          (fun _ => true))
        (fun _ => false)

/-- Bob's recursive `IP_{2^t}`-into-`Maj_3^{∘(2t + 1)}` submatrix embedding with polarity `pol`. -/
def maj3EmbedBlockY : ∀ (t : Nat), Bool → Assignment (2 ^ t) → Assignment (3 ^ (2 * t + 1))
  | 0, true, v =>
      let b := v ⟨0, by decide⟩
      combineTernary (K := 0) (fun _ => false) (fun _ => b) (fun _ => false)
  | 0, false, v =>
      let b := v ⟨0, by decide⟩
      combineTernary (K := 0) (fun _ => false) (fun _ => !b) (fun _ => false)
  | t + 1, true, v =>
      combineTernary
        (combineTernary
          (maj3EmbedBlockY t true (leftHalf v))
          (maj3EmbedBlockY t false (rightHalf v))
          (fun _ => false))
        (combineTernary
          (maj3EmbedBlockY t false (leftHalf v))
          (maj3EmbedBlockY t true (rightHalf v))
          (fun _ => false))
        (fun _ => true)
  | t + 1, false, v =>
      combineTernary
        (combineTernary
          (maj3EmbedBlockY t false (leftHalf v))
          (maj3EmbedBlockY t true (rightHalf v))
          (fun _ => true))
        (combineTernary
          (maj3EmbedBlockY t true (leftHalf v))
          (maj3EmbedBlockY t false (rightHalf v))
          (fun _ => true))
        (fun _ => false)

private theorem maj3Step_eval {K : Nat} (hK : 1 ≤ K)
    (a00 a01 a10 a11 b00 b01 b10 b11 : Assignment (3 ^ K)) (cInner cOuter : Bool) :
    maj3BipartFn ((K + 1) + 1)
      (combineTernary
        (combineTernary a00 a01 (fun _ => cInner))
        (combineTernary a10 a11 (fun _ => cInner))
        (fun _ => cOuter))
      (combineTernary
        (combineTernary b00 b01 (fun _ => cInner))
        (combineTernary b10 b11 (fun _ => cInner))
        (fun _ => cOuter)) =
      let v0 := ((maj3BipartFn K a00 b00 && maj3BipartFn K a01 b01) ||
                 (maj3BipartFn K a01 b01 && cInner) ||
                 (maj3BipartFn K a00 b00 && cInner))
      let v1 := ((maj3BipartFn K a10 b10 && maj3BipartFn K a11 b11) ||
                 (maj3BipartFn K a11 b11 && cInner) ||
                 (maj3BipartFn K a10 b10 && cInner))
      ((v0 && v1) || (v1 && cOuter) || (v0 && cOuter)) := by
  dsimp only [maj3BipartFn]
  rw [maj3JoinAB_combineTernary (K := K + 1) (by omega),
    maj3JoinAB_combineTernary (K := K) hK,
    maj3JoinAB_combineTernary (K := K) hK,
    maj3Eval_combineTernary, maj3Eval_combineTernary, maj3Eval_combineTernary,
    maj3JoinAB_const (K := K + 1) cOuter,
    maj3JoinAB_const (K := K) cInner,
    maj3Eval_const (K + 1) cOuter,
    maj3Eval_const K cInner]

/-- Exact polarity-aware `IP_{2^t}`-into-`Maj_3^{∘(2t + 1)}` evaluation identity (`[GJ16-E6]`). -/
theorem maj3EmbedBlock_eval :
    ∀ (t : Nat) (pol : Bool) (u v : Assignment (2 ^ t)),
      maj3BipartFn (2 * t + 1) (maj3EmbedBlockX t pol u) (maj3EmbedBlockY t pol v) =
        if pol then ip u v else !(ip u v)
  | 0, pol, u, v => by
      rw [ip_pow_zero]
      have h0 : ∀ (a0 a1 a2 b0 b1 b2 : Bool),
          maj3BipartFn 1
            (combineTernary (K := 0) (fun _ => a0) (fun _ => a1) (fun _ => a2))
            (combineTernary (K := 0) (fun _ => b0) (fun _ => b1) (fun _ => b2)) =
            ((a0 && b1) || (b1 && a2) || (a0 && a2)) := by
        intro a0 a1 a2 b0 b1 b2
        dsimp only [maj3BipartFn]
        have hj : maj3JoinAB
            (combineTernary (K := 0) (fun _ => a0) (fun _ => a1) (fun _ => a2))
            (combineTernary (K := 0) (fun _ => b0) (fun _ => b1) (fun _ => b2)) =
            combineTernary (K := 0) (fun _ => a0) (fun _ => b1) (fun _ => a2) := by
          funext ⟨idx, hidx⟩
          match idx with
          | 0 => simp [maj3JoinAB, combineTernary, joinBlocks, blockFinEquiv]
          | 1 => simp [maj3JoinAB, combineTernary, joinBlocks, blockFinEquiv]
          | 2 => simp [maj3JoinAB, combineTernary, joinBlocks, blockFinEquiv]
          | idx + 3 => omega
        rw [hj, maj3Eval_combineTernary]
        rfl
      cases pol <;>
        (dsimp only [maj3EmbedBlockX, maj3EmbedBlockY]; rw [h0];
         cases u ⟨0, by decide⟩ <;> cases v ⟨0, by decide⟩ <;> rfl)
  | t + 1, true, u, v => by
      have hstep := maj3Step_eval (K := 2 * t + 1) (by omega)
        (maj3EmbedBlockX t true (leftHalf u))
        (maj3EmbedBlockX t false (rightHalf u))
        (maj3EmbedBlockX t false (leftHalf u))
        (maj3EmbedBlockX t true (rightHalf u))
        (maj3EmbedBlockY t true (leftHalf v))
        (maj3EmbedBlockY t false (rightHalf v))
        (maj3EmbedBlockY t false (leftHalf v))
        (maj3EmbedBlockY t true (rightHalf v))
        false true
      have ihLT := maj3EmbedBlock_eval t true (leftHalf u) (leftHalf v)
      have ihLF := maj3EmbedBlock_eval t false (leftHalf u) (leftHalf v)
      have ihRT := maj3EmbedBlock_eval t true (rightHalf u) (rightHalf v)
      have ihRF := maj3EmbedBlock_eval t false (rightHalf u) (rightHalf v)
      refine Eq.trans hstep ?_
      dsimp only
      rw [ihLT, ihRF, ihLF, ihRT, ip_pow_succ]
      cases ip (leftHalf u) (leftHalf v) <;> cases ip (rightHalf u) (rightHalf v) <;> rfl
  | t + 1, false, u, v => by
      have hstep := maj3Step_eval (K := 2 * t + 1) (by omega)
        (maj3EmbedBlockX t false (leftHalf u))
        (maj3EmbedBlockX t true (rightHalf u))
        (maj3EmbedBlockX t true (leftHalf u))
        (maj3EmbedBlockX t false (rightHalf u))
        (maj3EmbedBlockY t false (leftHalf v))
        (maj3EmbedBlockY t true (rightHalf v))
        (maj3EmbedBlockY t true (leftHalf v))
        (maj3EmbedBlockY t false (rightHalf v))
        true false
      have ihLT := maj3EmbedBlock_eval t true (leftHalf u) (leftHalf v)
      have ihLF := maj3EmbedBlock_eval t false (leftHalf u) (leftHalf v)
      have ihRT := maj3EmbedBlock_eval t true (rightHalf u) (rightHalf v)
      have ihRF := maj3EmbedBlock_eval t false (rightHalf u) (rightHalf v)
      refine Eq.trans hstep ?_
      dsimp only
      rw [ihLF, ihRT, ihLT, ihRF, ip_pow_succ]
      cases ip (leftHalf u) (leftHalf v) <;> cases ip (rightHalf u) (rightHalf v) <;> rfl

/-- Pack `3 ^ k₁` subtrees of depth `m` (`Assignment (3 ^ m)`) into a single assignment of depth
`m + k₁` (`Assignment (3 ^ (m + k₁))`) along the ternary `Maj_3` tree. -/
def treePackMaj3 {m : Nat} :
    ∀ k₁ : Nat, (Fin (3 ^ k₁) → Assignment (3 ^ m)) → Assignment (3 ^ (m + k₁))
  | 0, xs => xs ⟨0, by decide⟩
  | k₁ + 1, xs =>
      let hpow : 3 * 3 ^ k₁ = 3 ^ (k₁ + 1) := by rw [Nat.pow_succ]; ring
      combineTernary
        (treePackMaj3 k₁ fun r => xs (finCongr hpow (blockFinIdx ⟨0, by decide⟩ r)))
        (treePackMaj3 k₁ fun r => xs (finCongr hpow (blockFinIdx ⟨1, by decide⟩ r)))
        (treePackMaj3 k₁ fun r => xs (finCongr hpow (blockFinIdx ⟨2, by decide⟩ r)))

/-- Evaluating `maj3Eval (m + k₁)` on `treePackMaj3 k₁ xs` composes `maj3Eval k₁` with `maj3Eval m`
on each subtree `xs i`. -/
theorem maj3Eval_treePackMaj3 {m : Nat} :
    ∀ (k₁ : Nat) (xs : Fin (3 ^ k₁) → Assignment (3 ^ m)),
      maj3Eval (m + k₁) (treePackMaj3 k₁ xs) = maj3Eval k₁ (fun i => maj3Eval m (xs i))
  | 0, _ => rfl
  | k₁ + 1, xs => by
      change maj3Eval ((m + k₁) + 1) (combineTernary _ _ _) = _
      rw [maj3Eval_combineTernary, maj3Eval_treePackMaj3 k₁, maj3Eval_treePackMaj3 k₁,
        maj3Eval_treePackMaj3 k₁]
      let hpow : 3 * 3 ^ k₁ = 3 ^ (k₁ + 1) := by rw [Nat.pow_succ]; ring
      change _ = composeFn maj3Fn (maj3Eval k₁)
        (fun idx => (fun i => maj3Eval m (xs i)) (finCongr hpow idx))
      dsimp only [composeFn]
      rw [maj3Fn_eq]
      rfl

/-- For `1 ≤ m`, `maj3JoinAB` commutes with `treePackMaj3 k₁`. -/
theorem maj3JoinAB_treePackMaj3 {m : Nat} (hm : 1 ≤ m) :
    ∀ (k₁ : Nat) (xsA ysB : Fin (3 ^ k₁) → Assignment (3 ^ m)),
      maj3JoinAB (treePackMaj3 k₁ xsA) (treePackMaj3 k₁ ysB) =
        treePackMaj3 k₁ (fun i => maj3JoinAB (xsA i) (ysB i))
  | 0, _, _ => rfl
  | k₁ + 1, xsA, ysB => by
      change maj3JoinAB (combineTernary _ _ _) (combineTernary _ _ _) = combineTernary _ _ _
      rw [maj3JoinAB_combineTernary (K := m + k₁) (by omega), maj3JoinAB_treePackMaj3 hm k₁,
        maj3JoinAB_treePackMaj3 hm k₁, maj3JoinAB_treePackMaj3 hm k₁]

/-- Alice's global `Maj_3^{∘k₁} ∘ IP_b^{3^{k₁}}`-into-`Maj_3^{∘(k₁ + (2t + 1))}` projection. -/
def maj3EmbedIPX (k₁ b t : Nat) (x : IPInput (3 ^ k₁) b) :
    Assignment (3 ^ (k₁ + (2 * t + 1))) :=
  let hswap : 3 ^ ((2 * t + 1) + k₁) = 3 ^ (k₁ + (2 * t + 1)) := by
    congr 1; omega
  fun idx =>
    treePackMaj3 (m := 2 * t + 1) k₁
      (fun i => maj3EmbedBlockX t true (padBits b (2 ^ t) (x i)))
      (finCongr hswap.symm idx)

/-- Bob's global `Maj_3^{∘k₁} ∘ IP_b^{3^{k₁}}`-into-`Maj_3^{∘(k₁ + (2t + 1))}` projection. -/
def maj3EmbedIPY (k₁ b t : Nat) (y : IPInput (3 ^ k₁) b) :
    Assignment (3 ^ (k₁ + (2 * t + 1))) :=
  let hswap : 3 ^ ((2 * t + 1) + k₁) = 3 ^ (k₁ + (2 * t + 1)) := by
    congr 1; omega
  fun idx =>
    treePackMaj3 (m := 2 * t + 1) k₁
      (fun i => maj3EmbedBlockY t true (padBits b (2 ^ t) (y i)))
      (finCongr hswap.symm idx)

private theorem maj3Eval_cast_eq {K₁ K₂ : Nat} (h : K₁ = K₂) (z : Assignment (3 ^ K₁)) :
    maj3Eval K₂ (fun idx => z (finCongr (by rw [h]) idx)) = maj3Eval K₁ z := by
  subst h
  rfl

/-- **Fixed-Bipartition `Maj_3^{∘k₁} ∘ IP_b^{3^{k₁}}` Submatrix Embedding (`maj3EmbedIP_eval`,
`[GJ16-E6]`):** whenever `b ≤ 2 ^ t`, `maj3BipartFn (k₁ + (2 * t + 1))` restricted to
`(maj3EmbedIPX, maj3EmbedIPY)` computes `liftedIPFn (maj3Eval k₁)` with zero communication. -/
theorem maj3EmbedIP_eval (k₁ b t : Nat) (hb : b ≤ 2 ^ t)
    (x y : IPInput (3 ^ k₁) b) :
    maj3BipartFn (k₁ + (2 * t + 1)) (maj3EmbedIPX k₁ b t x) (maj3EmbedIPY k₁ b t y) =
      liftedIPFn (b := b) (maj3Eval k₁) x y := by
  have hk : (2 * t + 1) + k₁ = k₁ + (2 * t + 1) := by omega
  dsimp only [maj3BipartFn, maj3EmbedIPX, maj3EmbedIPY]
  have hjoin : maj3JoinAB
      (fun idx => treePackMaj3 (m := 2 * t + 1) k₁
        (fun i => maj3EmbedBlockX t true (padBits b (2 ^ t) (x i)))
        (finCongr (by rw [hk]) idx))
      (fun idx => treePackMaj3 (m := 2 * t + 1) k₁
        (fun i => maj3EmbedBlockY t true (padBits b (2 ^ t) (y i)))
        (finCongr (by rw [hk]) idx)) =
      fun idx =>
        (maj3JoinAB
          (treePackMaj3 (m := 2 * t + 1) k₁
            (fun i => maj3EmbedBlockX t true (padBits b (2 ^ t) (x i))))
          (treePackMaj3 (m := 2 * t + 1) k₁
            (fun i => maj3EmbedBlockY t true (padBits b (2 ^ t) (y i)))))
          (finCongr (by rw [hk]) idx) := by
    funext idx
    simp [maj3JoinAB]
  rw [hjoin, maj3Eval_cast_eq hk, maj3JoinAB_treePackMaj3 (by omega), maj3Eval_treePackMaj3]
  dsimp only [liftedIPFn]
  congr 1
  funext i
  have hblk := maj3EmbedBlock_eval t true (padBits b (2 ^ t) (x i)) (padBits b (2 ^ t) (y i))
  dsimp only [maj3BipartFn] at hblk
  rw [hblk]
  simp [ip_padBits hb, liftIP]

/-- Explicit positive rational constant `maj3BppConst = (19 / 500) / (259 / 100) ^ 205 > 0`
witnessing `BPP^{cc}_{1/3}(Maj_3^{∘k}) ≥ maj3BppConst · 2.59 ^ k` across all `k₁ ≥ 3`. -/
noncomputable def maj3BppConst : ℝ :=
  (19 / 500 : ℝ) * ((259 / 100 : ℝ) ^ 205)⁻¹

/-- Positivity of `maj3BppConst`. -/
theorem maj3BppConst_pos : 0 < maj3BppConst := by
  dsimp only [maj3BppConst]; positivity

private theorem maj3_depth_overhead_absorb {k₁ : Nat} (hk₁ : 3 ≤ k₁) :
    let t := Nat.clog 2 (ipBlockLen (3 ^ k₁))
    let k := k₁ + (2 * t + 1)
    maj3BppConst * (259 / 100 : ℝ) ^ k ≤ (19 / 500 : ℝ) * (2596 / 1000 : ℝ) ^ k₁ := by
  intro t k
  have hb_ub : ipBlockLen (3 ^ k₁) ≤ 400 * k₁ + 1200 := by
    have hcl : Nat.clog 2 (3 ^ k₁ + 2) ≤ 2 * k₁ + 2 := by
      refine Nat.clog_le_of_le_pow ?_
      have h34 : 3 ^ k₁ + 2 ≤ 4 ^ (k₁ + 1) := by
        have h1 : 3 ^ k₁ ≤ 4 ^ k₁ := Nat.pow_le_pow_left (by decide) k₁
        have h2 : 1 ≤ 4 ^ k₁ := Nat.one_le_pow k₁ 4 (by decide)
        calc 3 ^ k₁ + 2 ≤ 4 ^ k₁ + 3 * 4 ^ k₁ := by omega
          _ = 4 ^ (k₁ + 1) := by rw [Nat.pow_succ]; ring
      have h42 : 4 ^ (k₁ + 1) = 2 ^ (2 * k₁ + 2) := by
        rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]; congr 1
      exact h42 ▸ h34
    dsimp only [ipBlockLen, ipScale]
    omega
  have hfactor : (2596 / 1000 : ℝ) ^ k₁ =
      (259 / 100 : ℝ) ^ k₁ * (1 + 3 / 1295 : ℝ) ^ k₁ := by
    rw [← mul_pow]; congr 1; norm_num
  dsimp only [maj3BppConst, k]
  rw [pow_add, hfactor]
  suffices hmain : (259 / 100 : ℝ) ^ (2 * t + 1) ≤
      (259 / 100 : ℝ) ^ 205 * (1 + 3 / 1295 : ℝ) ^ k₁ by
    have hp1 : (0 : ℝ) < (259 / 100 : ℝ) ^ 205 := by positivity
    have hp2 : (0 : ℝ) ≤ (19 / 500 : ℝ) * (259 / 100 : ℝ) ^ k₁ := by positivity
    have hdiv : ((259 / 100 : ℝ) ^ 205)⁻¹ * (259 / 100 : ℝ) ^ (2 * t + 1) ≤
        (1 + 3 / 1295 : ℝ) ^ k₁ := by
      rw [← div_eq_inv_mul, div_le_iff₀ hp1]
      linarith
    calc (19 / 500 : ℝ) * ((259 / 100 : ℝ) ^ 205)⁻¹ *
            ((259 / 100 : ℝ) ^ k₁ * (259 / 100 : ℝ) ^ (2 * t + 1))
        = ((19 / 500 : ℝ) * (259 / 100 : ℝ) ^ k₁) *
            (((259 / 100 : ℝ) ^ 205)⁻¹ * (259 / 100 : ℝ) ^ (2 * t + 1)) := by ring
      _ ≤ ((19 / 500 : ℝ) * (259 / 100 : ℝ) ^ k₁) * (1 + 3 / 1295 : ℝ) ^ k₁ :=
          mul_le_mul_of_nonneg_left hdiv hp2
      _ = (19 / 500 : ℝ) * ((259 / 100 : ℝ) ^ k₁ * (1 + 3 / 1295 : ℝ) ^ k₁) := by ring
  by_cases hsmall : k₁ < 2 ^ 90
  · have ht_le : t ≤ 99 := by
      refine Nat.clog_le_of_le_pow ?_
      have h99 : 2 ^ 99 = 512 * 2 ^ 90 := by norm_num
      omega
    have hpow_le : (259 / 100 : ℝ) ^ (2 * t + 1) ≤ (259 / 100 : ℝ) ^ 205 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h1_le : (1 : ℝ) ≤ (1 + 3 / 1295 : ℝ) ^ k₁ := one_le_pow₀ (by norm_num)
    exact le_trans hpow_le (le_mul_of_one_le_right (by positivity) h1_le)
  · push Not at hsmall
    -- For `k₁ ≥ 2 ^ 90`, `t ≤ Nat.clog 2 k₁ + 10`, so `(259 / 100)^{2 t + 1} ≤ 24 * 8^{10} * k₁^3`,
    -- while `(1 + 3 / 1295)^{k₁} ≥ ((1 + 3 / 1295)^{k₁ / 4})^4 ≥ (3 * (k₁ / 4) / 1295)^4`.
    have ht_le : t ≤ Nat.clog 2 k₁ + 10 := by
      refine Nat.clog_le_of_le_pow ?_
      have hk_pow : k₁ ≤ 2 ^ Nat.clog 2 k₁ := Nat.le_pow_clog (by decide) k₁
      have hpow_add : 2 ^ (Nat.clog 2 k₁ + 10) = 1024 * 2 ^ Nat.clog 2 k₁ := by
        rw [Nat.pow_add]; ring
      omega
    have h2clog : 2 ^ Nat.clog 2 k₁ ≤ 2 * k₁ := by
      by_cases h0 : Nat.clog 2 k₁ = 0
      · rw [h0]; omega
      · have hlt : 2 ^ (Nat.clog 2 k₁ - 1) < k₁ :=
          (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
        have hm : 2 ^ Nat.clog 2 k₁ = 2 * 2 ^ (Nat.clog 2 k₁ - 1) := by
          conv_lhs => rw [show Nat.clog 2 k₁ = (Nat.clog 2 k₁ - 1) + 1 by omega, Nat.pow_succ]
          ring
        omega
    have hlhs_poly : (259 / 100 : ℝ) ^ (2 * t + 1) ≤ 24 * (8 : ℝ) ^ 10 * (k₁ : ℝ) ^ 3 := by
      have hsq8 : (259 / 100 : ℝ) ^ 2 ≤ 8 := by norm_num
      have h1 : (259 / 100 : ℝ) ^ (2 * t + 1) ≤ 3 * (8 : ℝ) ^ t := by
        rw [pow_add, pow_one, pow_mul]
        calc ((259 / 100 : ℝ) ^ 2) ^ t * (259 / 100 : ℝ)
            ≤ (8 : ℝ) ^ t * 3 :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hsq8 t) (by norm_num)
                (by positivity) (by positivity)
          _ = 3 * (8 : ℝ) ^ t := by ring
      have h2 : (8 : ℝ) ^ t ≤ (8 : ℝ) ^ 10 * (2 * (k₁ : ℝ)) ^ 3 := by
        have ht8 : (8 : ℝ) ^ t ≤ (8 : ℝ) ^ (Nat.clog 2 k₁ + 10) :=
          pow_le_pow_right₀ (by norm_num) ht_le
        have h8eq : (8 : ℝ) ^ (Nat.clog 2 k₁ + 10) =
            (8 : ℝ) ^ 10 * ((2 : ℝ) ^ Nat.clog 2 k₁) ^ 3 := by
          rw [pow_add, show (8 : ℝ) ^ Nat.clog 2 k₁ = ((2 : ℝ) ^ 3) ^ Nat.clog 2 k₁ by norm_num,
            ← pow_mul, mul_comm 3, pow_mul]
          ring
        have h2cR : ((2 : ℝ) ^ Nat.clog 2 k₁) ≤ 2 * (k₁ : ℝ) := by exact_mod_cast h2clog
        calc (8 : ℝ) ^ t
            ≤ (8 : ℝ) ^ 10 * ((2 : ℝ) ^ Nat.clog 2 k₁) ^ 3 := by linarith
          _ ≤ (8 : ℝ) ^ 10 * (2 * (k₁ : ℝ)) ^ 3 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2cR 3) (by positivity)
      calc (259 / 100 : ℝ) ^ (2 * t + 1)
          ≤ 3 * ((8 : ℝ) ^ 10 * (2 * (k₁ : ℝ)) ^ 3) := by linarith
        _ = 24 * (8 : ℝ) ^ 10 * (k₁ : ℝ) ^ 3 := by ring
    set q := k₁ / 4
    have hq_ge : 2 ^ 88 ≤ q := by omega
    have hk_le_5q : k₁ ≤ 5 * q := by omega
    have hbern4 : (3 * (q : ℝ) / 1295) ^ 4 ≤ (1 + 3 / 1295 : ℝ) ^ k₁ := by
      have hq4 : 4 * q ≤ k₁ := by omega
      have hb1 := one_add_nat_mul_le_pow (t := (3 / 1295 : ℝ)) (by norm_num) q
      have hsub : 3 * (q : ℝ) / 1295 ≤ (1 + 3 / 1295 : ℝ) ^ q := by linarith
      calc (3 * (q : ℝ) / 1295) ^ 4
          ≤ ((1 + 3 / 1295 : ℝ) ^ q) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hsub 4
        _ = (1 + 3 / 1295 : ℝ) ^ (4 * q) := by rw [← pow_mul, Nat.mul_comm]
        _ ≤ (1 + 3 / 1295 : ℝ) ^ k₁ := pow_le_pow_right₀ (by norm_num) hq4
    have hqR : (2 : ℝ) ^ 88 ≤ (q : ℝ) := by exact_mod_cast hq_ge
    have hk5qR : (k₁ : ℝ) ≤ 5 * (q : ℝ) := by exact_mod_cast hk_le_5q
    have hcube : (k₁ : ℝ) ^ 3 ≤ 125 * (q : ℝ) ^ 3 := by
      calc (k₁ : ℝ) ^ 3 ≤ (5 * (q : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk5qR 3
        _ = 125 * (q : ℝ) ^ 3 := by ring
    have hdom : 24 * (8 : ℝ) ^ 10 * (125 * (q : ℝ) ^ 3) ≤ (3 * (q : ℝ) / 1295) ^ 4 := by
      have hnum : 24 * (8 : ℝ) ^ 10 * 125 * (1295 : ℝ) ^ 4 ≤ 81 * (2 : ℝ) ^ 88 := by norm_num
      have hnum_q : 24 * (8 : ℝ) ^ 10 * 125 * (1295 : ℝ) ^ 4 ≤ 81 * (q : ℝ) := by linarith
      have hq3_nn : (0 : ℝ) ≤ (q : ℝ) ^ 3 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hnum_q hq3_nn
      have hrw : (3 * (q : ℝ) / 1295) ^ 4 = (81 * (q : ℝ) * (q : ℝ) ^ 3) / (1295 : ℝ) ^ 4 := by
        ring
      rw [hrw, le_div_iff₀ (by positivity)]
      linarith
    have hle_exp : (259 / 100 : ℝ) ^ (2 * t + 1) ≤ (1 + 3 / 1295 : ℝ) ^ k₁ := by
      have h0 : 24 * (8 : ℝ) ^ 10 * (k₁ : ℝ) ^ 3 ≤ 24 * (8 : ℝ) ^ 10 * (125 * (q : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hcube (by positivity)
      exact le_trans hlhs_poly (le_trans h0 (le_trans hdom hbern4))
    have h205 : (1 : ℝ) ≤ (259 / 100 : ℝ) ^ 205 := one_le_pow₀ (by norm_num)
    exact le_trans hle_exp (le_mul_of_one_le_left (by positivity) h205)

/-- **Göös–Jayram Theorem 2.4 (`gj16_thm2_4_maj3_bpp_cc_lb`, `[GJ16-E6]`):**
For every `k₁ ≥ 3`, at `b = ipBlockLen (3 ^ k₁)`, `t = ⌈log₂ b⌉`, and total tree depth
`k = k₁ + (2 * t + 1)` (`N = 3 ^ k` leaves), every `(1 / 3)`-error public-coin randomized
communication protocol of cost `c` for `maj3BipartFn k` satisfies:
1. `(19 / 250) * (2596 / 1000) ^ k₁ * (b / 20) ≤ (20 * k₁ + 13) * c`,
2. `(19 / 500) * (2596 / 1000) ^ k₁ ≤ c`, and
3. `maj3BppConst * (259 / 100) ^ k ≤ c` (`BPP^{cc}_{1/3}(Maj_3^{∘k}) = Ω(2.59 ^ k)`). -/
theorem gj16_thm2_4_maj3_bpp_cc_lb {k₁ c : Nat} (hk₁ : 3 ≤ k₁) :
    let b := ipBlockLen (3 ^ k₁)
    let t := Nat.clog 2 b
    let k := k₁ + (2 * t + 1)
    HasRandCCCost (maj3BipartFn k) (1 / 3) c →
      (19 / 250 : ℝ) * (2596 / 1000 : ℝ) ^ k₁ * ((b / 20 : Nat) : ℝ) ≤
        ((20 * k₁ + 13 : Nat) : ℝ) * (c : ℝ) ∧
      (19 / 500 : ℝ) * (2596 / 1000 : ℝ) ^ k₁ ≤ (c : ℝ) ∧
      maj3BppConst * (259 / 100 : ℝ) ^ k ≤ (c : ℝ) := by
  intro b t k hcc
  have hb_pow : b ≤ 2 ^ t := Nat.le_pow_clog (by decide) b
  have hpull : HasRandCCCost (liftedIPFn (b := b) (maj3Eval k₁)) (1 / 3) c :=
    randCC_pullback (maj3EmbedIPX k₁ b t) (maj3EmbedIPY k₁ b t)
      (maj3EmbedIP_eval k₁ b t hb_pow) hcc
  have hamp : HasRandCCCost (liftedIPFn (b := b) (maj3Eval k₁))
      (((3 : ℝ) ^ k₁)⁻¹ / 2) ((20 * k₁ + 13) * c) :=
    (randCC_amplify_third_exp hpull k₁).2
  have hη : 64 * ((2 : ℝ) ^ (b / 100))⁻¹ ≤ ((3 : ℝ) ^ k₁)⁻¹ := by
    obtain ⟨_, hLpow⟩ := ipScale_bounds (3 ^ k₁)
    have h100 : b / 100 = 2 * ipScale (3 ^ k₁) := by dsimp only [b, ipBlockLen]; omega
    have hnat : 64 * 3 ^ k₁ ≤ 2 ^ (b / 100) := by
      rw [h100, Nat.mul_comm 2 (ipScale (3 ^ k₁)), Nat.pow_mul]
      have h1 : 64 * 3 ^ k₁ ≤ (16 * (3 ^ k₁ + 2)) ^ 2 := by nlinarith [Nat.zero_le (3 ^ k₁)]
      have h2 : (16 * (3 ^ k₁ + 2)) ^ 2 ≤ (2 ^ ipScale (3 ^ k₁)) ^ 2 :=
        Nat.pow_le_pow_left hLpow 2
      exact Nat.le_trans h1 h2
    have hreal : (64 : ℝ) * (3 : ℝ) ^ k₁ ≤ (2 : ℝ) ^ (b / 100) := by exact_mod_cast hnat
    have hp1 : (0 : ℝ) < (2 : ℝ) ^ (b / 100) := by positivity
    have hp2 : (0 : ℝ) < (3 : ℝ) ^ k₁ := by positivity
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hp1 hp2]
    linarith
  have hlift := (gj16_thm7_1_ip_comm_lifting (n := 3 ^ k₁) (c := (20 * k₁ + 13) * c)
    (f := maj3Eval k₁) (ε := ((3 : ℝ) ^ k₁)⁻¹) (by positivity) hη hamp).2
    ((19 / 100 : ℝ) * (2596 / 1000 : ℝ) ^ k₁)
    (fun d' hd' => (gj16_thm2_2_maj3_inv3k (by omega) (by positivity)
      (by rw [one_div]) hd').2)
  have hceil_clog : Nat.clog 2 (Nat.ceil (8 / ((3 : ℝ) ^ k₁)⁻¹)) ≤ 2 * k₁ + 3 := by
    have hval : 8 / ((3 : ℝ) ^ k₁)⁻¹ = ((8 * 3 ^ k₁ : Nat) : ℝ) := by
      rw [div_inv_eq_mul]; push_cast; ring
    rw [hval, Nat.ceil_natCast]
    refine Nat.clog_le_of_le_pow ?_
    have h34 : 3 ^ k₁ ≤ 2 ^ (2 * k₁) := by
      rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) k₁
    calc 8 * 3 ^ k₁ ≤ 8 * 2 ^ (2 * k₁) := Nat.mul_le_mul_left 8 h34
      _ = 2 ^ (2 * k₁ + 3) := by rw [Nat.pow_add]; ring
  have hB_ge : 10 * k₁ + 50 ≤ b / 20 := by
    have hBeq : b / 20 = 10 * (Nat.clog 2 (3 ^ k₁ + 2) + 4) := by
      dsimp only [b, ipBlockLen, ipScale]; omega
    have hcl : k₁ + 1 ≤ Nat.clog 2 (3 ^ k₁ + 2) := by
      by_contra hlt
      have hle : Nat.clog 2 (3 ^ k₁ + 2) ≤ k₁ := by omega
      have hpow : 3 ^ k₁ + 2 ≤ 2 ^ Nat.clog 2 (3 ^ k₁ + 2) :=
        Nat.le_pow_clog (by decide) _
      have hpow2 : 2 ^ Nat.clog 2 (3 ^ k₁ + 2) ≤ 2 ^ k₁ :=
        Nat.pow_le_pow_right (by decide) hle
      have h23 : 2 ^ k₁ ≤ 3 ^ k₁ := Nat.pow_le_pow_left (by decide) k₁
      omega
    omega
  have hbase_ge : (5 / 2 : ℝ) ≤ (19 / 100 : ℝ) * (2596 / 1000 : ℝ) ^ k₁ := by
    calc (5 / 2 : ℝ) ≤ (19 / 100 : ℝ) * (2596 / 1000 : ℝ) ^ 3 := by norm_num
      _ ≤ (19 / 100 : ℝ) * (2596 / 1000 : ℝ) ^ k₁ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk₁) (by norm_num)
  let B : ℝ := ((b / 20 : Nat) : ℝ)
  have hB_real : (10 : ℝ) * (k₁ : ℝ) + 50 ≤ B := by
    dsimp only [B]
    have h0 : ((10 * k₁ + 50 : Nat) : ℝ) ≤ ((b / 20 : Nat) : ℝ) := Nat.cast_le.mpr hB_ge
    push_cast at h0
    exact h0
  have hcl_real : (Nat.clog 2 (Nat.ceil (8 / ((3 : ℝ) ^ k₁)⁻¹)) : ℝ) ≤ 2 * (k₁ : ℝ) + 3 := by
    have h0 : ((Nat.clog 2 (Nat.ceil (8 / ((3 : ℝ) ^ k₁)⁻¹)) : Nat) : ℝ) ≤
        ((2 * k₁ + 3 : Nat) : ℝ) := Nat.cast_le.mpr hceil_clog
    push_cast at h0
    exact h0
  have hB_pos : 0 < B := by linarith [Nat.cast_nonneg (α := ℝ) k₁]
  have hliftB : (19 / 100 : ℝ) * (2596 / 1000 : ℝ) ^ k₁ * B ≤
      (((20 * k₁ + 13) * c : Nat) : ℝ) +
        (Nat.clog 2 (Nat.ceil (8 / ((3 : ℝ) ^ k₁)⁻¹)) : ℝ) + B := hlift
  have h1 : (19 / 250 : ℝ) * (2596 / 1000 : ℝ) ^ k₁ * B ≤
      (((20 * k₁ + 13) * c : Nat) : ℝ) := by
    have hkB : 2 * (k₁ : ℝ) + 3 ≤ (1 / 2 : ℝ) * B := by linarith [hB_real]
    have h32 : (3 / 2 : ℝ) * B ≤
        (3 / 5 : ℝ) * ((19 / 100 : ℝ) * (2596 / 1000 : ℝ) ^ k₁) * B := by
      have hmul : (3 / 2 : ℝ) ≤ (3 / 5 : ℝ) * ((19 / 100 : ℝ) * (2596 / 1000 : ℝ) ^ k₁) := by
        linarith [hbase_ge]
      have hmulB := mul_le_mul_of_nonneg_right hmul hB_pos.le
      linarith [hmulB]
    linarith [hliftB, hcl_real, hkB, h32]
  have hcast_mul : (((20 * k₁ + 13) * c : Nat) : ℝ) =
      ((20 * k₁ + 13 : Nat) : ℝ) * (c : ℝ) := by push_cast; rfl
  rw [hcast_mul] at h1
  have h2 : (19 / 500 : ℝ) * (2596 / 1000 : ℝ) ^ k₁ ≤ (c : ℝ) := by
    have hden_le : ((20 * k₁ + 13 : Nat) : ℝ) ≤ 2 * B := by
      have hcast : ((20 * k₁ + 13 : Nat) : ℝ) = 20 * (k₁ : ℝ) + 13 := by push_cast; ring
      linarith [hB_real, hcast, Nat.cast_nonneg (α := ℝ) k₁]
    have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    have h2Bc : (2 * B) * ((19 / 500 : ℝ) * (2596 / 1000 : ℝ) ^ k₁) ≤ (2 * B) * (c : ℝ) := by
      have hrw : (2 * B) * ((19 / 500 : ℝ) * (2596 / 1000 : ℝ) ^ k₁) =
          (19 / 250 : ℝ) * (2596 / 1000 : ℝ) ^ k₁ * B := by ring
      rw [hrw]
      exact le_trans h1 (mul_le_mul_of_nonneg_right hden_le hc_nn)
    exact le_of_mul_le_mul_left h2Bc (mul_pos (by norm_num) hB_pos)
  exact ⟨h1, h2, le_trans (maj3_depth_overhead_absorb hk₁) h2⟩

end PNP.GJ16NandMaj3CommLBsCore
