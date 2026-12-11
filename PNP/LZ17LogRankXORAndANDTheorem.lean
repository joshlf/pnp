/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.CommunicationComplexityClassesCore
import PNP.DeterministicQueryLiftingCore
import PNP.HHLXORProtocolToPDTReduction
import PNP.HHLAffineSubspaceFourierCore
import PNP.KLMY21ANDLogRankAndLiftingTheorem
import PNP.KLMY21MonomialHittingSetLPAndMBS
import PNP.LovettDiscrepancyAndRankCore
import PNP.LZ17AlternatingBlockSensTheorem
import PNP.LZ17AlternatingDegreeAndSensCore
import PNP.XORCommFourierSparsityCore

/-!
# XOR & AND Log-Rank Theorems for Small Alternating Numbers (Lin–Zhang '17)

This module formalizes all deterministic decision-tree and two-party communication log-rank
theorems from Chengyu Lin and Shengyu Zhang (*ICALP 2017*, LIPIcs Vol. 80, pp. 51:1–51:15,
`https://doi.org/10.4230/LIPIcs.ICALP.2017.51`; full preprint `arXiv:1602.06627v2`,
`https://doi.org/10.48550/arXiv.1602.06627`), together with unconditional comparisons strictly
dominating live `HHL '18` (`https://doi.org/10.1137/17m1136869`) and `KLMY '21`
(`https://doi.org/10.1145/3406325.3450999`):

1. **Lovász '90 Cover-to-Communication Theorem (`Theorem 11 ([36])`) & `[LZ17-E2]` Refutations:**
   - Constructs an explicit deterministic protocol from any single-color cover `C : MonoRectCover M b`
     using `LovettDiscrepancyAndRankCore.{mono_rect_halves_rank, detComm_of_subMatRank_le_one}`,
     proving `HasCCCost M ((Nat.clog 2 C.size + 2) * (Nat.clog 2 (matRank M) + 1))`.
   - Exhibits concrete refutations (`AND_1`, `EQ_1`) showing why literal `log₂ Cover · log₂ r`
     fails when `rank ≤ 2` or `Cover = 1`.
2. **`Theorem 14`, `Corollary 15`, Repaired `Theorem 2` (`[LZ17-E1]`), & `MAJ_3^{∘ k}` Witness:**
   - Derives `DT(f) ≤ alt(f) · deg₂(f)²` (`Theorem 14`), `DT(f) ≤ alt(f) · s(f) · deg₂(f)`
     (`Corollary 15`), and `CC(f ∘ ⊕) ≤ 2 · alt(f) · (log₂ rank(M_{f ∘ ⊕}))²` (`Theorem 2`).
   - Formalizes `MAJ_3^{∘ k}` (`alt = 1`, `deg₂ = 2^k`, `3^k ≤ DT`) proving `[LZ17-E1]`'s quadratic
     degree exponent is unavoidable, and proves unconditional exponential dominance over `HHL '18`
     (`ccCost_xorLift_le_uncond_sqrt_rank`) on `OR_n` (`n ≥ 10`).
3. **AND-Function `Bound 1–3`, Repaired `Theorem 3` (`[LZ17-E3]`), & `KLMY '21` Dominance:**
   - Proves exact Möbius sparsity bounds (`spar(f|_{≼ u}) ≤ spar(f)`, `spar(f|_{≽ d}) ≤ spar(f)`,
     and `spar(¬f_d) = spar(f_d) - 1` eliminating rank bloat), `Bound 1` (via `(n + 1)^ℓ · 3^ℓ`
     repairing `\binom{n}{ℓ}` and `3(n+1) ≤ n⁴` for `n ≥ 2`), `Bound 2`, and `Bound 3`.
   - Refutes `\binom{n}{ℓ}` on `n = 4` (`6 > 4`, `6 > 1`) and `3 ℓ log₂ n` at `n = 1, 2` (`[LZ17-E3]`),
     proves both `log n`-free `(L + 2)^{a + 1}` and `(L + 2)^{⌈a/2⌉ + 1} · (4 ⌈log₂ n⌉ + 1)`
     bounds rooted at `a = 1`, and proves dominance over `KLMY '21` for `alt(f) ≤ 6`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PNP.LZ17LogRankXORAndANDTheorem

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth dtComputeFn HasDTDepth DetCommProtocol
  HasCCCost)
open PNP.CommunicationComplexityClassesCore (BoolRect MonoRectCover HasN1Cost HasN0Cost
  sendFinAlice sendFinBob sendFinAlice_eval sendFinAlice_ccCost_le sendFinBob_eval
  sendFinBob_ccCost_le protMapOut protMapOut_eval protMapOut_ccCost
  detComm_to_unambigRectPartition)
open PNP.LovettDiscrepancyAndRankCore (boolMatrix matRank subMatRank subMatRank_univ
  mono_rect_halves_rank detComm_of_subMatRank_le_one)
open PNP.XORCommFourierSparsityCore (vecZero vecXor xorLift xorMatrix
  xorMatrix_rank_eq_fourierSparsity boolZeroOne boolSign fourierCoeff fourierSupport
  fourierSparsity walshCharF HasPDTDepth hasDTDepth_implies_hasPDTDepth
  hasCCCost_xorLift_le_two_mul_pdt)
open PNP.HHLAffineSubspaceFourierCore (bitSubset bitSubset_eq_true hammingWeight anfCoeff
  anfSupport f2Deg f2Deg_le_log2_fourierSparsity_zeroOne)
open PNP.HHLXORProtocolToPDTReduction (ccCost_xorLift_le_uncond_sqrt_rank)
open PNP.BBCMWQuantumQueryPolyCore (bitVal mono)
open PNP.BBCMWBlockSensitivityDegreeCore (orFn)
open PNP.KLMY21MonomialHittingSetLPAndMBS (mlCoeff mlSupport spar setToAssign assignToSet
  assignAnd assignToSet_setToAssign setToAssign_assignToSet mlCoeff_eval mlCoeff_mono mlCoeff_unique
  mono_eq_ite_subset mono_setToAssign)
open PNP.KLMY21ANDLogRankAndLiftingTheorem (andLift klmy21_claim_4_1_rank_eq_spar
  klmy21_theorem_1_2_log_rank_and_functions)
open PNP.LZ17AlternatingDegreeAndSensCore
open PNP.LZ17AlternatingBlockSensTheorem

/-! ## Section 1: Lovász '90 Cover-to-CC Theorem (`Theorem 11`) & `[LZ17-E2]` Refutations -/

section Theorem11AndE2

private theorem hasCCCost_mono {X Y α : Type} {F : X → Y → α} {c₁ c₂ : ℕ}
    (h : HasCCCost F c₁) (hle : c₁ ≤ c₂) : HasCCCost F c₂ :=
  let ⟨π, hc, hcomp⟩ := h
  ⟨π, hc.trans hle, hcomp⟩

private theorem hasCCCost_to_monoRectCover {X Y : Type} {f : X → Y → Bool} {c : ℕ}
    (b : Bool) (hcc : HasCCCost f c) : ∃ C : MonoRectCover f b, C.size ≤ 2 ^ c := by
  obtain ⟨P, hP⟩ := detComm_to_unambigRectPartition b hcc
  exact ⟨P.toMonoRectCover, hP⟩

private theorem clog2_half_add_one_le {r : ℕ} (hr : 2 ≤ r) :
    Nat.clog 2 ((r + 1) / 2) + 1 ≤ Nat.clog 2 r := by
  have hk_pos : 1 ≤ Nat.clog 2 r := by
    by_contra h0
    have hcz : Nat.clog 2 r = 0 := by omega
    have hle := Nat.le_pow_clog (by decide : 1 < 2) r
    rw [hcz, pow_zero] at hle
    omega
  have hpow : r ≤ 2 * 2 ^ (Nat.clog 2 r - 1) := by
    have hle := Nat.le_pow_clog (by decide : 1 < 2) r
    have hsplit : Nat.clog 2 r = (Nat.clog 2 r - 1) + 1 := by omega
    rw [hsplit, pow_succ'] at hle
    exact hle
  have hdiv : (r + 1) / 2 ≤ 2 ^ (Nat.clog 2 r - 1) := by omega
  have hcl := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hdiv
  omega

private theorem log2_succ_le_clog2_add_one (r : ℕ) :
    Nat.log 2 (r + 1) ≤ Nat.clog 2 r + 1 := by
  by_contra hgt
  have hle : Nat.clog 2 r + 2 ≤ Nat.log 2 (r + 1) := by omega
  have hp1 : 2 ^ (Nat.clog 2 r + 2) ≤ 2 ^ Nat.log 2 (r + 1) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle
  have hp2 : 2 ^ Nat.log 2 (r + 1) ≤ r + 1 := Nat.pow_log_le_self 2 (by omega)
  have hcr : r ≤ 2 ^ Nat.clog 2 r := Nat.le_pow_clog (by decide : 1 < 2) r
  have hpos : 1 ≤ 2 ^ Nat.clog 2 r := Nat.one_le_pow _ _ (by decide)
  have hpow2 : 2 ^ (Nat.clog 2 r + 2) = 4 * 2 ^ Nat.clog 2 r := by rw [pow_add]; ring
  omega

private def findMatchingIdx {α : Type} (p : α → Bool) : List α → Option ℕ
  | [] => none
  | a :: as => if p a then some 0 else (findMatchingIdx p as).map Nat.succ

private theorem findMatchingIdx_some {α : Type} (p : α → Bool) :
    ∀ (L : List α) {i : ℕ}, findMatchingIdx p L = some i →
      ∃ hi : i < L.length, p (L[i]'hi) = true
  | [], _, h => by simp [findMatchingIdx] at h
  | a :: as, i, h => by
      dsimp only [findMatchingIdx] at h
      by_cases hpa : p a = true
      · simp only [hpa, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨Nat.zero_lt_succ _, hpa⟩
      · have hpf : p a = false := Bool.eq_false_iff.mpr hpa
        simp only [hpf, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨j, hj, rfl⟩ := h
        obtain ⟨hjlt, hjp⟩ := findMatchingIdx_some p as hj
        exact ⟨Nat.succ_lt_succ hjlt, hjp⟩

private theorem findMatchingIdx_none {α : Type} (p : α → Bool) :
    ∀ (L : List α), findMatchingIdx p L = none → ∀ a ∈ L, p a = false
  | [], _, _, ha => by cases ha
  | a :: as, h, z, hz => by
      dsimp only [findMatchingIdx] at h
      by_cases hpa : p a = true
      · simp [hpa] at h
      · have hpf : p a = false := Bool.eq_false_iff.mpr hpa
        simp only [hpf, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff] at h
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact hpf
        · exact findMatchingIdx_none p as h z hmem

private theorem thm11Sub_exists {X Y : Type} (M : X → Y → Bool) (b : Bool)
    (C : MonoRectCover M b) :
    ∀ (r : ℕ) (A : Finset X) (B : Finset Y), subMatRank M A B ≤ r →
      ∃ π : DetCommProtocol X Y Bool,
        π.ccCost ≤ (Nat.clog 2 C.size + 2) * (Nat.clog 2 r + 1) ∧
        ∀ x ∈ A, ∀ y ∈ B, π.eval x y = M x y := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
      intro A B hr
      by_cases hr1 : r ≤ 1
      · obtain ⟨π, hcost, hcomp⟩ := detComm_of_subMatRank_le_one M A B (hr.trans hr1)
        have hmul : 2 ≤ (Nat.clog 2 C.size + 2) * (Nat.clog 2 r + 1) := by
          have h1 : 2 ≤ Nat.clog 2 C.size + 2 := by omega
          have h2 : 1 ≤ Nat.clog 2 r + 1 := by omega
          exact Nat.le_trans (by omega : 2 ≤ 2 * 1) (Nat.mul_le_mul h1 h2)
        exact ⟨π, hcost.trans hmul, hcomp⟩
      · have hr2 : 2 ≤ r := by omega
        let k := Nat.clog 2 C.size
        let rHalf := (r + 1) / 2
        have hrHalf_lt : rHalf < r := by dsimp only [rHalf]; omega
        let isGoodA : BoolRect X Y → Bool := fun R =>
          decide (subMatRank M (A.filter fun x => R.A x) B ≤ rHalf)
        let isGoodB : BoolRect X Y → Bool := fun R =>
          decide (subMatRank M A (B.filter fun y => R.B y) ≤ rHalf)
        let CA := C.rects.filter isGoodA
        let CB := C.rects.filter isGoodB
        have hCA_pow : CA.length ≤ 2 ^ k :=
          (List.length_filter_le _ _).trans (Nat.le_pow_clog (by decide : 1 < 2) C.size)
        have hCB_pow : CB.length ≤ 2 ^ k :=
          (List.length_filter_le _ _).trans (Nat.le_pow_clog (by decide : 1 < 2) C.size)
        let subA : ℕ → DetCommProtocol X Y Bool := fun idx =>
          if h : idx < CA.length then
            Classical.choose (ih rHalf hrHalf_lt (A.filter fun x => (CA[idx]'h).A x) B
              (of_decide_eq_true (List.mem_filter.mp (List.getElem_mem h)).2))
          else .leaf (!b)
        let subB : ℕ → DetCommProtocol X Y Bool := fun idx =>
          if h : idx < CB.length then
            Classical.choose (ih rHalf hrHalf_lt A (B.filter fun y => (CB[idx]'h).B y)
              (of_decide_eq_true (List.mem_filter.mp (List.getElem_mem h)).2))
          else .leaf (!b)
        have hsubA_spec : ∀ (idx : ℕ) (h : idx < CA.length),
            (subA idx).ccCost ≤ (k + 2) * (Nat.clog 2 rHalf + 1) ∧
            ∀ x ∈ A.filter (fun x => (CA[idx]'h).A x), ∀ y ∈ B, (subA idx).eval x y = M x y := by
          intro idx h
          dsimp only [subA]
          simp only [h, ↓reduceDIte]
          exact Classical.choose_spec (ih rHalf hrHalf_lt (A.filter fun x => (CA[idx]'h).A x) B
            (of_decide_eq_true (List.mem_filter.mp (List.getElem_mem h)).2))
        have hsubB_spec : ∀ (idx : ℕ) (h : idx < CB.length),
            (subB idx).ccCost ≤ (k + 2) * (Nat.clog 2 rHalf + 1) ∧
            ∀ x ∈ A, ∀ y ∈ B.filter (fun y => (CB[idx]'h).B y), (subB idx).eval x y = M x y := by
          intro idx h
          dsimp only [subB]
          simp only [h, ↓reduceDIte]
          exact Classical.choose_spec (ih rHalf hrHalf_lt A (B.filter fun y => (CB[idx]'h).B y)
            (of_decide_eq_true (List.mem_filter.mp (List.getElem_mem h)).2))
        let restCost := (k + 2) * (Nat.clog 2 rHalf + 1)
        have hsubA_cost : ∀ v : Fin (2 ^ k), (subA v.val).ccCost ≤ restCost := by
          intro v
          by_cases hv : v.val < CA.length
          · exact (hsubA_spec v.val hv).1
          · dsimp only [subA]; simp [hv, DetCommProtocol.ccCost]
        have hsubB_cost : ∀ v : Fin (2 ^ k), (subB v.val).ccCost ≤ restCost := by
          intro v
          by_cases hv : v.val < CB.length
          · exact (hsubB_spec v.val hv).1
          · dsimp only [subB]; simp [hv, DetCommProtocol.ccCost]
        let idxA : X → Fin (2 ^ k) := fun x =>
          match findMatchingIdx (fun R => R.A x) CA with
          | some i => if hi : i < 2 ^ k then ⟨i, hi⟩ else ⟨0, Nat.one_le_two_pow⟩
          | none => ⟨0, Nat.one_le_two_pow⟩
        let idxB : Y → Fin (2 ^ k) := fun y =>
          match findMatchingIdx (fun R => R.B y) CB with
          | some j => if hj : j < 2 ^ k then ⟨j, hj⟩ else ⟨0, Nat.one_le_two_pow⟩
          | none => ⟨0, Nat.one_le_two_pow⟩
        let πA := sendFinAlice k idxA (fun v => subA v.val)
        let πB := sendFinBob k idxB (fun v => subB v.val)
        let π : DetCommProtocol X Y Bool :=
          .alice (fun x => (findMatchingIdx (fun R => R.A x) CA).isSome)
            (.bob (fun y => (findMatchingIdx (fun R => R.B y) CB).isSome) (.leaf (!b)) πB)
            πA
        refine ⟨π, ?_, fun x hx y hy => ?_⟩
        · have hcA : πA.ccCost ≤ k + restCost := sendFinAlice_ccCost_le restCost k idxA _ hsubA_cost
          have hcB : πB.ccCost ≤ k + restCost := sendFinBob_ccCost_le restCost k idxB _ hsubB_cost
          have hclog : Nat.clog 2 rHalf + 1 ≤ Nat.clog 2 r := clog2_half_add_one_le hr2
          have hstep : k + 2 + restCost ≤ (Nat.clog 2 C.size + 2) * (Nat.clog 2 r + 1) := by
            change (Nat.clog 2 C.size + 2) + (Nat.clog 2 C.size + 2) * (Nat.clog 2 rHalf + 1) ≤
              (Nat.clog 2 C.size + 2) * (Nat.clog 2 r + 1)
            calc (Nat.clog 2 C.size + 2) + (Nat.clog 2 C.size + 2) * (Nat.clog 2 rHalf + 1)
                = (Nat.clog 2 C.size + 2) * (Nat.clog 2 rHalf + 2) := by ring
              _ ≤ (Nat.clog 2 C.size + 2) * (Nat.clog 2 r + 1) :=
                  Nat.mul_le_mul_left _ (by omega)
          dsimp only [π, DetCommProtocol.ccCost]
          change max (max 0 πB.ccCost + 1) πA.ccCost + 1 ≤ _
          have hcost : max (max 0 πB.ccCost + 1) πA.ccCost + 1 ≤ k + 2 + restCost := by omega
          exact hcost.trans hstep
        · dsimp only [π, DetCommProtocol.eval]
          rcases Option.eq_none_or_eq_some (findMatchingIdx (fun R => R.A x) CA) with
            hfa | ⟨i, hfa⟩
          · simp only [hfa, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            rcases Option.eq_none_or_eq_some (findMatchingIdx (fun R => R.B y) CB) with
              hfb | ⟨j, hfb⟩
            · simp only [hfb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                DetCommProtocol.eval]
              by_contra hne
              have hMb : M x y = b := by
                cases hb : b <;> cases hM : M x y <;> simp_all
              obtain ⟨R, hRC, hRmem⟩ := C.covers x y hMb
              have hRA : R.A x = true := (Bool.and_eq_true _ _ |>.mp hRmem).1
              have hRB : R.B y = true := (Bool.and_eq_true _ _ |>.mp hRmem).2
              let A' := A.filter fun z => R.A z
              let B' := B.filter fun w => R.B w
              have hA'ne : A'.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, hRA⟩⟩
              have hB'ne : B'.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy, hRB⟩⟩
              have hmono : ∀ u ∈ A', ∀ v ∈ B', M u v = b := fun u hu v hv =>
                C.mono R hRC u v (Bool.and_eq_true _ _ |>.mpr
                  ⟨(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2⟩)
              rcases mono_rect_halves_rank M (Finset.filter_subset _ _)
                  (Finset.filter_subset _ _) hA'ne hB'ne hmono with hL | hR
              · have hle : subMatRank M A' B ≤ rHalf :=
                  hL.trans (Nat.div_le_div_right (Nat.add_le_add_right hr 1))
                have hmem : R ∈ CA := List.mem_filter.mpr ⟨hRC, decide_eq_true hle⟩
                have hno := findMatchingIdx_none _ CA hfa R hmem
                rw [hRA] at hno; exact Bool.noConfusion hno
              · have hle : subMatRank M A B' ≤ rHalf :=
                  hR.trans (Nat.div_le_div_right (Nat.add_le_add_right hr 1))
                have hmem : R ∈ CB := List.mem_filter.mpr ⟨hRC, decide_eq_true hle⟩
                have hno := findMatchingIdx_none _ CB hfb R hmem
                rw [hRB] at hno; exact Bool.noConfusion hno
            · simp only [hfb, Option.isSome_some, ↓reduceIte]
              dsimp only [πB]
              rw [sendFinBob_eval]
              obtain ⟨hjCB, hBy⟩ := findMatchingIdx_some (fun R => R.B y) CB hfb
              have hj2 : j < 2 ^ k := Nat.lt_of_lt_of_le hjCB hCB_pow
              have hidx : (idxB y).val = j := by simp [idxB, hfb, hj2]
              rw [hidx]
              exact (hsubB_spec j hjCB).2 x hx y (Finset.mem_filter.mpr ⟨hy, hBy⟩)
          · simp only [hfa, Option.isSome_some, ↓reduceIte]
            dsimp only [πA]
            rw [sendFinAlice_eval]
            obtain ⟨hiCA, hAx⟩ := findMatchingIdx_some (fun R => R.A x) CA hfa
            have hi2 : i < 2 ^ k := Nat.lt_of_lt_of_le hiCA hCA_pow
            have hidx : (idxA x).val = i := by simp [idxA, hfa, hi2]
            rw [hidx]
            exact (hsubA_spec i hiCA).2 x (Finset.mem_filter.mpr ⟨hx, hAx⟩) y hy

/-- **Lin–Zhang '17 Theorem 11 ([36], Lovász 1990) (`lz17_theorem11_cc_le_clog_cover_mul_clog_rank`):**
Every two-party Boolean matrix `M` with a `b`-monochromatic rectangle cover `C : MonoRectCover M b`
has deterministic communication complexity at most `(⌈log₂ |C|⌉ + 2) · (⌈log₂ rank(M)⌉ + 1)`. -/
theorem lz17_theorem11_cc_le_clog_cover_mul_clog_rank {X Y : Type} [Fintype X] [Fintype Y]
    (M : X → Y → Bool) (b : Bool) (C : MonoRectCover M b) :
    HasCCCost M ((Nat.clog 2 C.size + 2) * (Nat.clog 2 (matRank M) + 1)) := by
  have hr : subMatRank M Finset.univ Finset.univ ≤ matRank M := (subMatRank_univ M).le
  obtain ⟨π, hcost, hcomp⟩ := thm11Sub_exists M b C (matRank M) Finset.univ Finset.univ hr
  exact ⟨π, hcost, fun x y => hcomp x (Finset.mem_univ x) y (Finset.mem_univ y)⟩

/-- `N¹` corollary of `Theorem 11`: `N¹(M) ≤ c₁ → D^{cc}(M) ≤ (c₁ + 2) · (⌈log₂ rank(M)⌉ + 1)`. -/
theorem lz17_theorem11_of_hasN1Cost {X Y : Type} [Fintype X] [Fintype Y]
    {M : X → Y → Bool} {c₁ : ℕ} (h : HasN1Cost M c₁) :
    HasCCCost M ((c₁ + 2) * (Nat.clog 2 (matRank M) + 1)) := by
  obtain ⟨C, hsz⟩ := h
  have hcl : Nat.clog 2 C.size ≤ c₁ := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hsz
  exact hasCCCost_mono (lz17_theorem11_cc_le_clog_cover_mul_clog_rank M true C)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right hcl 2))

/-- `N⁰` corollary of `Theorem 11`: `N⁰(M) ≤ c₀ → D^{cc}(M) ≤ (c₀ + 2) · (⌈log₂ rank(M)⌉ + 1)`. -/
theorem lz17_theorem11_of_hasN0Cost {X Y : Type} [Fintype X] [Fintype Y]
    {M : X → Y → Bool} {c₀ : ℕ} (h : HasN0Cost M c₀) :
    HasCCCost M ((c₀ + 2) * (Nat.clog 2 (matRank M) + 1)) := by
  obtain ⟨C, hsz⟩ := h
  have hcl : Nat.clog 2 C.size ≤ c₀ := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hsz
  exact hasCCCost_mono (lz17_theorem11_cc_le_clog_cover_mul_clog_rank M false C)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right hcl 2))

/-- `[LZ17-E2]` witness matrix 1: two-party 1-bit AND `AND_1(x, y) = x₀ ∧ y₀`. -/
def and1Mat (x y : Assignment 1) : Bool := x 0 && y 0

/-- `[LZ17-E2]` witness matrix 2: two-party 1-bit equality `EQ_1(x, y) = (x == y)`. -/
def eq1Mat (x y : Bool) : Bool := x == y

private theorem detComm_cost_zero_const {X Y : Type} :
    ∀ p : DetCommProtocol X Y Bool, p.ccCost = 0 → ∃ c : Bool, ∀ x y, p.eval x y = c
  | .leaf out, _ => ⟨out, fun _ _ => rfl⟩
  | .alice _ l r, hp => by simp [DetCommProtocol.ccCost] at hp
  | .bob _ l r, hp => by simp [DetCommProtocol.ccCost] at hp

private theorem protocol_ccCost_ge_two_of_mixed {X Y : Type} (M : X → Y → Bool)
    {x₀ x₁ : X} {y₀ y₁ : Y} (h00 : M x₀ y₀ = false) (h01 : M x₀ y₁ = false)
    (h10 : M x₁ y₀ = false) (h11 : M x₁ y₁ = true) :
    ¬ HasCCCost M 1 := by
  rintro ⟨π, hcost, hcomp⟩
  cases π with
  | leaf out =>
      have e0 := hcomp x₀ y₀
      have e1 := hcomp x₁ y₁
      simp [DetCommProtocol.eval, h00, h11] at e0 e1
      rw [e0] at e1; exact Bool.noConfusion e1
  | alice f l r =>
      dsimp only [DetCommProtocol.ccCost] at hcost
      obtain ⟨cL, hcL⟩ := detComm_cost_zero_const l (by omega)
      obtain ⟨cR, hcR⟩ := detComm_cost_zero_const r (by omega)
      by_cases hfx : f x₁ = true
      · have e1 := hcomp x₁ y₀
        have e2 := hcomp x₁ y₁
        simp only [DetCommProtocol.eval, hfx, ↓reduceIte, h10, h11] at e1 e2
        rw [hcR x₁ y₀] at e1; rw [hcR x₁ y₁] at e2
        rw [e1] at e2; exact Bool.noConfusion e2
      · have hfx' : f x₁ = false := Bool.eq_false_iff.mpr hfx
        have e1 := hcomp x₁ y₀
        have e2 := hcomp x₁ y₁
        simp only [DetCommProtocol.eval, hfx', Bool.false_eq_true, ↓reduceIte, h10, h11] at e1 e2
        rw [hcL x₁ y₀] at e1; rw [hcL x₁ y₁] at e2
        rw [e1] at e2; exact Bool.noConfusion e2
  | bob g l r =>
      dsimp only [DetCommProtocol.ccCost] at hcost
      obtain ⟨cL, hcL⟩ := detComm_cost_zero_const l (by omega)
      obtain ⟨cR, hcR⟩ := detComm_cost_zero_const r (by omega)
      by_cases hgy : g y₁ = true
      · have e1 := hcomp x₀ y₁
        have e2 := hcomp x₁ y₁
        simp only [DetCommProtocol.eval, hgy, ↓reduceIte, h01, h11] at e1 e2
        rw [hcR x₀ y₁] at e1; rw [hcR x₁ y₁] at e2
        rw [e1] at e2; exact Bool.noConfusion e2
      · have hgy' : g y₁ = false := Bool.eq_false_iff.mpr hgy
        have e1 := hcomp x₀ y₁
        have e2 := hcomp x₁ y₁
        simp only [DetCommProtocol.eval, hgy', Bool.false_eq_true, ↓reduceIte, h01, h11] at e1 e2
        rw [hcL x₀ y₁] at e1; rw [hcL x₁ y₁] at e2
        rw [e1] at e2; exact Bool.noConfusion e2

private theorem not_hasCCCost_eq1Mat_one : ¬ HasCCCost eq1Mat 1 := by
  rintro ⟨π, hcost, hcomp⟩
  cases π with
  | leaf out =>
      have e0 := hcomp false false
      have e1 := hcomp false true
      simp [DetCommProtocol.eval, eq1Mat] at e0 e1
      rw [e0] at e1; exact Bool.noConfusion e1
  | alice f l r =>
      dsimp only [DetCommProtocol.ccCost] at hcost
      obtain ⟨cL, hcL⟩ := detComm_cost_zero_const l (by omega)
      obtain ⟨cR, hcR⟩ := detComm_cost_zero_const r (by omega)
      cases hf : f false
      · have e0 := hcomp false false
        have e1 := hcomp false true
        simp only [DetCommProtocol.eval, hf, Bool.false_eq_true, ↓reduceIte, eq1Mat] at e0 e1
        rw [hcL false false] at e0; rw [hcL false true] at e1
        simp only [beq_self_eq_true] at e0
        have heq : cL = true ∧ cL = false := ⟨e0, by simpa using e1⟩
        rw [heq.1] at heq; exact Bool.noConfusion heq.2
      · have e0 := hcomp false false
        have e1 := hcomp false true
        simp only [DetCommProtocol.eval, hf, ↓reduceIte, eq1Mat] at e0 e1
        rw [hcR false false] at e0; rw [hcR false true] at e1
        simp only [beq_self_eq_true] at e0
        have heq : cR = true ∧ cR = false := ⟨e0, by simpa using e1⟩
        rw [heq.1] at heq; exact Bool.noConfusion heq.2
  | bob g l r =>
      dsimp only [DetCommProtocol.ccCost] at hcost
      obtain ⟨cL, hcL⟩ := detComm_cost_zero_const l (by omega)
      obtain ⟨cR, hcR⟩ := detComm_cost_zero_const r (by omega)
      cases hg : g false
      · have e0 := hcomp false false
        have e1 := hcomp true false
        simp only [DetCommProtocol.eval, hg, Bool.false_eq_true, ↓reduceIte, eq1Mat] at e0 e1
        rw [hcL false false] at e0; rw [hcL true false] at e1
        simp only [beq_self_eq_true] at e0
        have heq : cL = true ∧ cL = false := ⟨e0, by simpa using e1⟩
        rw [heq.1] at heq; exact Bool.noConfusion heq.2
      · have e0 := hcomp false false
        have e1 := hcomp true false
        simp only [DetCommProtocol.eval, hg, ↓reduceIte, eq1Mat] at e0 e1
        rw [hcR false false] at e0; rw [hcR true false] at e1
        simp only [beq_self_eq_true] at e0
        have heq : cR = true ∧ cR = false := ⟨e0, by simpa using e1⟩
        rw [heq.1] at heq; exact Bool.noConfusion heq.2

/-- **`[LZ17-E2]` Concrete Refutations (`AND_1`, `EQ_1`):**
Shows why the unguarded literal bound `log₂ Cover₁(M) · log₂ rank(M)` fails (`0 < 2` on `AND_1`
with `rank = 1, Cover₁ = 1`, and `1 < 2` on `EQ_1` with `rank = 2, Cover₁ = 2`), whereas our
repaired `Theorem 11` gives `(Nat.clog 2 C.size + 2) * (Nat.clog 2 r + 1) ≥ 2` in both cases. -/
theorem lz17_e2_and1_and_eq1_refutations :
    (∃ C1 : MonoRectCover and1Mat true,
      C1.size = 1 ∧ matRank and1Mat = 1 ∧
      Nat.log 2 C1.size * Nat.log 2 (matRank and1Mat) = 0 ∧ ¬ HasCCCost and1Mat 1) ∧
    (∃ C2 : MonoRectCover eq1Mat true,
      C2.size = 2 ∧ matRank eq1Mat = 2 ∧
      Nat.log 2 C2.size * Nat.log 2 (matRank eq1Mat) = 1 ∧ ¬ HasCCCost eq1Mat 1) := by
  let C1 : MonoRectCover and1Mat true :=
    { rects := [{ A := fun x => x 0, B := fun y => y 0 }]
      mono := fun R hR x y hm => by
        simp only [List.mem_singleton] at hR; subst hR
        simpa [BoolRect.mem, and1Mat] using hm
      covers := fun x y hf =>
        ⟨{ A := fun x => x 0, B := fun y => y 0 }, List.mem_singleton_self _,
         by simpa [BoolRect.mem, and1Mat] using hf⟩ }
  have hr1 : matRank and1Mat = 1 := by
    have hrk : and1Mat = andLift (fun z : Assignment 1 => z 0) := rfl
    rw [hrk, klmy21_claim_4_1_rank_eq_spar]
    have hrep : ∀ x : Assignment 1, bitVal ℝ (x 0) =
        ∑ S : Finset (Fin 1), (if S = {0} then (1 : ℝ) else 0) * mono ℝ S x := by
      intro x
      rw [Finset.sum_eq_single ({0} : Finset (Fin 1))]
      · cases h : x 0 <;> simp [mono, bitVal, h]
      · intro S _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hc : mlCoeff (fun x : Assignment 1 => bitVal ℝ (x 0)) =
        fun S => if S = {0} then (1 : ℝ) else 0 := (mlCoeff_unique hrep).symm
    have hsupp : mlSupport (fun x : Assignment 1 => bitVal ℝ (x 0)) = {{0}} := by
      ext S
      rw [KLMY21MonomialHittingSetLPAndMBS.mem_mlSupport, hc, Finset.mem_singleton]
      by_cases hS : S = {0} <;> simp [hS]
    dsimp only [spar]; rw [hsupp, Finset.card_singleton]
  have hn1 : ¬ HasCCCost and1Mat 1 := by
    refine protocol_ccCost_ge_two_of_mixed and1Mat (x₀ := fun _ => false) (x₁ := fun _ => true)
      (y₀ := fun _ => false) (y₁ := fun _ => true) rfl rfl rfl rfl
  let C2 : MonoRectCover eq1Mat true :=
    { rects :=
        [{ A := fun x => x, B := fun y => y },
         { A := fun x => !x, B := fun y => !y }]
      mono := fun R hR x y hm => by
        rcases List.mem_cons.mp hR with rfl | hR'
        · dsimp only [BoolRect.mem] at hm
          rcases Bool.and_eq_true _ _ |>.mp hm with ⟨hx, hy⟩
          simp [eq1Mat, hx, hy]
        · rw [List.mem_singleton] at hR'; subst hR'
          dsimp only [BoolRect.mem] at hm
          rcases Bool.and_eq_true _ _ |>.mp hm with ⟨hx, hy⟩
          cases x <;> cases y <;> simp_all [eq1Mat]
      covers := fun x y hf => by
        cases hx : x <;> cases hy : y <;> simp [eq1Mat, hx, hy] at hf
        · exact ⟨{ A := fun x => !x, B := fun y => !y },
            by simp, by simp [BoolRect.mem, hx, hy]⟩
        · exact ⟨{ A := fun x => x, B := fun y => y },
            by simp, by simp [BoolRect.mem, hx, hy]⟩ }
  have hr2 : matRank eq1Mat = 2 := by
    have hI : boolMatrix eq1Mat = (1 : Matrix Bool Bool ℝ) := by
      ext x y; cases x <;> cases y <;> simp [boolMatrix, eq1Mat]
    dsimp only [matRank]
    rw [hI, Matrix.rank, Matrix.mulVecLin_one, LinearMap.range_id, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_bool]
  exact ⟨⟨C1, rfl, hr1, by simp [C1, MonoRectCover.size, hr1], hn1⟩,
    ⟨C2, rfl, hr2, by simp [C2, MonoRectCover.size, hr2]; decide, not_hasCCCost_eq1Mat_one⟩⟩

end Theorem11AndE2

/-! ## Section 2: `Theorem 14`, `Corollary 15`, Repaired `Theorem 2`, & `MAJ_3^{∘ k}` -/

section XORLogRankAndMaj3

private theorem minCertClo_le_altNum_mul_min (n : ℕ) (f : Assignment n → Bool) :
    minCertClo f ≤ altNum f * min (sens f) (f2Deg f) := by
  refine Finset.sup_le fun p _ => ?_
  let g := restrictSubcube f p.1 p.2
  have h1 : minCert g ≤ certAt g (vecZero n) := minCert_le_certAt g (vecZero n)
  have h2 := lz17_lemma12_cert_zero_le_altNum_mul_min g
  have h3 : altNum g ≤ altNum f := altNum_restrictSubcube_le f p.1 p.2
  have h4 : min (sens g) (f2Deg g) ≤ min (sens f) (f2Deg f) :=
    le_min ((min_le_left _ _).trans (sens_restrictSubcube_le f p.1 p.2))
      ((min_le_right _ _).trans (f2Deg_restrictSubcube_le f p.1 p.2))
  exact h1.trans (h2.trans (Nat.mul_le_mul h3 h4))

/-- **Lin–Zhang '17 Theorem 14 (`lz17_theorem14_dt_le_alt_mul_f2Deg_sq`):**
For every Boolean function `f : {0, 1}^n → Bool`, `DT(f) ≤ alt(f) · deg₂(f)²`. -/
theorem lz17_theorem14_dt_le_alt_mul_f2Deg_sq {n : ℕ} (f : Assignment n → Bool) :
    HasDTDepth f (altNum f * (f2Deg f) ^ 2) := by
  obtain ⟨t, hdep, hcomp⟩ := lz17_theorem6_dtDepth_le_minCertClo_mul_f2Deg f
  have hclo : minCertClo f ≤ altNum f * f2Deg f :=
    (minCertClo_le_altNum_mul_min n f).trans (Nat.mul_le_mul_left _ (min_le_right _ _))
  refine ⟨t, hdep.trans ?_, hcomp⟩
  calc minCertClo f * f2Deg f
      ≤ (altNum f * f2Deg f) * f2Deg f := Nat.mul_le_mul_right _ hclo
    _ = altNum f * (f2Deg f) ^ 2 := by ring

/-- **Lin–Zhang '17 Corollary 15 (`lz17_corollary15_dt_le_alt_mul_sens_mul_f2Deg`):**
For every Boolean function `f : {0, 1}^n → Bool`, `DT(f) ≤ alt(f) · s(f) · deg₂(f)`. -/
theorem lz17_corollary15_dt_le_alt_mul_sens_mul_f2Deg {n : ℕ} (f : Assignment n → Bool) :
    HasDTDepth f (altNum f * sens f * f2Deg f) := by
  obtain ⟨t, hdep, hcomp⟩ := lz17_theorem6_dtDepth_le_minCertClo_mul_f2Deg f
  have hclo : minCertClo f ≤ altNum f * sens f :=
    (minCertClo_le_altNum_mul_min n f).trans (Nat.mul_le_mul_left _ (min_le_left _ _))
  exact ⟨t, hdep.trans (Nat.mul_le_mul_right _ hclo), hcomp⟩

private theorem fourierCoeff_boolZeroOne_real_eq_ratCast {n : ℕ} (f : Assignment n → Bool)
    (S : Assignment n) :
    fourierCoeff ℝ (boolZeroOne ℝ f) S = ((fourierCoeff ℚ (boolZeroOne ℚ f) S : ℚ) : ℝ) := by
  dsimp only [fourierCoeff, boolZeroOne, walshCharF]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  cases f x <;> cases PNP.XORCommFourierSparsityCore.f2Dot S x <;>
    norm_num [PNP.XORCommFourierSparsityCore.walshSignF]

/-- Exact equality `matRank (xorLift f) = fourierSparsity ℚ (boolZeroOne ℚ f)`. -/
theorem matRank_xorLift_eq_fourierSparsity_zeroOne {n : ℕ} (f : Assignment n → Bool) :
    matRank (xorLift f) = fourierSparsity ℚ (boolZeroOne ℚ f) := by
  have hmat : boolMatrix (xorLift f) = xorMatrix (boolZeroOne ℝ f) := by
    ext x y; rfl
  have h1 : matRank (xorLift f) = fourierSparsity ℝ (boolZeroOne ℝ f) := by
    dsimp only [matRank]
    rw [hmat]
    exact xorMatrix_rank_eq_fourierSparsity (by norm_num : (2 : ℝ) ≠ 0) (boolZeroOne ℝ f)
  have h2 : fourierSparsity ℝ (boolZeroOne ℝ f) = fourierSparsity ℚ (boolZeroOne ℚ f) := by
    dsimp only [fourierSparsity, fourierSupport]
    congr 1
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [fourierCoeff_boolZeroOne_real_eq_ratCast]
    exact Rat.cast_ne_zero
  exact h1.trans h2

/-- **Repaired Lin–Zhang '17 Theorem 2 (`[LZ17-E1]`, `lz17_theorem2_xor_log_rank`):**
For every Boolean function `f : {0, 1}^n → Bool`, deterministic communication complexity of
`f ∘ ⊕` satisfies `D^{cc}(f ∘ ⊕) ≤ 2 · alt(f) · (log₂ rank(M_{f ∘ ⊕}))²` unconditionally. -/
theorem lz17_theorem2_xor_log_rank {n : ℕ} (f : Assignment n → Bool) :
    HasCCCost (xorLift f) (2 * altNum f * (Nat.log 2 (matRank (xorLift f))) ^ 2) := by
  have hpdt : HasPDTDepth f (altNum f * (f2Deg f) ^ 2) :=
    hasDTDepth_implies_hasPDTDepth (lz17_theorem14_dt_le_alt_mul_f2Deg_sq f)
  have hcc : HasCCCost (xorLift f) (2 * (altNum f * (f2Deg f) ^ 2)) :=
    hasCCCost_xorLift_le_two_mul_pdt hpdt
  have hdeg : f2Deg f ≤ Nat.log 2 (matRank (xorLift f)) := by
    rw [matRank_xorLift_eq_fourierSparsity_zeroOne]
    exact f2Deg_le_log2_fourierSparsity_zeroOne f
  exact hasCCCost_mono hcc (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (altNum f) (Nat.pow_le_pow_left hdeg 2)))

/-- Three-bit majority `MAJ_3(a, b, c)`. -/
def maj3 (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

private def subBlock3 (k : ℕ) (m : Fin 3) (x : Assignment (3 ^ (k + 1))) : Assignment (3 ^ k) :=
  fun i => x ⟨m.val * 3 ^ k + i.val, by
    have hm := m.isLt; have hi := i.isLt
    rw [Nat.pow_succ']; nlinarith⟩

/-- Iterated 3-bit majority `MAJ_3^{∘ k}` on `3^k` variables (`[LZ17-E1]` witness). -/
def iterMaj3 : (k : ℕ) → Assignment (3 ^ k) → Bool
  | 0, x => x ⟨0, by decide⟩
  | k + 1, x => maj3 (iterMaj3 k (subBlock3 k 0 x)) (iterMaj3 k (subBlock3 k 1 x))
      (iterMaj3 k (subBlock3 k 2 x))

private def pack3 (k : ℕ) (x₀ x₁ x₂ : Assignment (3 ^ k)) : Assignment (3 ^ (k + 1)) :=
  fun idx =>
    let q := idx.val / 3 ^ k
    let r : Fin (3 ^ k) := ⟨idx.val % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    if q = 0 then x₀ r else if q = 1 then x₁ r else x₂ r

private theorem mul_pow3_div_mod (k m : ℕ) (i : Fin (3 ^ k)) :
    (m * 3 ^ k + i.val) / 3 ^ k = m ∧ (m * 3 ^ k + i.val) % 3 ^ k = i.val := by
  have hp : 0 < 3 ^ k := Nat.pow_pos (by decide)
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_comm, Nat.mul_add_div hp m i.val, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]

private theorem subBlock3_pack3 (k : ℕ) (x₀ x₁ x₂ : Assignment (3 ^ k)) :
    subBlock3 k 0 (pack3 k x₀ x₁ x₂) = x₀ ∧
    subBlock3 k 1 (pack3 k x₀ x₁ x₂) = x₁ ∧
    subBlock3 k 2 (pack3 k x₀ x₁ x₂) = x₂ := by
  refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩
  · have hm := mul_pow3_div_mod k 0 i
    dsimp only [subBlock3, pack3]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hm.1, ↓reduceIte]
    exact congrArg x₀ (Fin.ext hm.2)
  · have hm := mul_pow3_div_mod k 1 i
    dsimp only [subBlock3, pack3]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hm.1, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide]
    exact congrArg x₁ (Fin.ext hm.2)
  · have hm := mul_pow3_div_mod k 2 i
    dsimp only [subBlock3, pack3]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hm.1, ↓reduceIte,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
    exact congrArg x₂ (Fin.ext hm.2)

private theorem pack3_subBlock3 (k : ℕ) (x : Assignment (3 ^ (k + 1))) :
    pack3 k (subBlock3 k 0 x) (subBlock3 k 1 x) (subBlock3 k 2 x) = x := by
  funext idx
  have hp : 0 < 3 ^ k := Nat.pow_pos (by decide)
  have hlt : idx.val < 3 * 3 ^ k := by rw [← Nat.pow_succ']; exact idx.isLt
  have hq : idx.val / 3 ^ k < 3 :=
    (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_comm] using hlt)
  dsimp only [pack3, subBlock3]
  have hdm : idx.val / 3 ^ k * 3 ^ k + idx.val % 3 ^ k = idx.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod idx.val (3 ^ k)
  interval_cases hdiv : idx.val / 3 ^ k
  · simp only [↓reduceIte]; congr 1; exact Fin.ext hdm
  · simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide]; congr 1; exact Fin.ext hdm
  · simp only [↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
    congr 1; exact Fin.ext hdm

private def assignPackEquiv (k : ℕ) :
    (Assignment (3 ^ k) × Assignment (3 ^ k) × Assignment (3 ^ k)) ≃ Assignment (3 ^ (k + 1)) where
  toFun p := pack3 k p.1 p.2.1 p.2.2
  invFun x := (subBlock3 k 0 x, subBlock3 k 1 x, subBlock3 k 2 x)
  left_inv p := by
    rcases p with ⟨x₀, x₁, x₂⟩
    simp [subBlock3_pack3]
  right_inv x := pack3_subBlock3 k x

private theorem bitSubset_pack3 (k : ℕ) (x₀ x₁ x₂ T₀ T₁ T₂ : Assignment (3 ^ k)) :
    bitSubset (pack3 k x₀ x₁ x₂) (pack3 k T₀ T₁ T₂) = true ↔
      (bitSubset x₀ T₀ = true ∧ bitSubset x₁ T₁ = true ∧ bitSubset x₂ T₂ = true) := by
  rw [bitSubset_eq_true, bitSubset_eq_true, bitSubset_eq_true, bitSubset_eq_true]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · have hm := mul_pow3_div_mod k 0 i
      have h' := h ⟨0 * 3 ^ k + i.val, by have := i.isLt; rw [Nat.pow_succ']; nlinarith⟩
      simp only [pack3, hm.1, hm.2, ↓reduceIte] at h'
      exact h' hi
    · have hm := mul_pow3_div_mod k 1 i
      have h' := h ⟨1 * 3 ^ k + i.val, by have := i.isLt; rw [Nat.pow_succ']; nlinarith⟩
      simp only [pack3, hm.1, hm.2, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] at h'
      exact h' hi
    · have hm := mul_pow3_div_mod k 2 i
      have h' := h ⟨2 * 3 ^ k + i.val, by have := i.isLt; rw [Nat.pow_succ']; nlinarith⟩
      simp only [pack3, hm.1, hm.2, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide] at h'
      exact h' hi
  · rintro ⟨h0, h1, h2⟩ idx hidx
    have hp : 0 < 3 ^ k := Nat.pow_pos (by decide)
    have hlt : idx.val < 3 * 3 ^ k := by rw [← Nat.pow_succ']; exact idx.isLt
    have hq : idx.val / 3 ^ k < 3 :=
      (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_comm] using hlt)
    dsimp only [pack3] at hidx ⊢
    interval_cases hdiv : idx.val / 3 ^ k
    · exact h0 _ hidx
    · exact h1 _ hidx
    · exact h2 _ hidx

private theorem hammingWeight_pack3 (k : ℕ) (T₀ T₁ T₂ : Assignment (3 ^ k)) :
    hammingWeight (pack3 k T₀ T₁ T₂) = hammingWeight T₀ + hammingWeight T₁ + hammingWeight T₂ := by
  classical
  have hmod_lt : ∀ idx : Fin (3 ^ (k + 1)), idx.val % 3 ^ k < 3 ^ k := fun idx =>
    Nat.mod_lt _ (Nat.pow_pos (by decide))
  let e : { idx : Fin (3 ^ (k + 1)) // pack3 k T₀ T₁ T₂ idx = true } ≃
      ({ i : Fin (3 ^ k) // T₀ i = true } ⊕
       ({ i : Fin (3 ^ k) // T₁ i = true } ⊕ { i : Fin (3 ^ k) // T₂ i = true })) :=
    { toFun := fun ⟨idx, hidx⟩ =>
        let q := idx.val / 3 ^ k
        let r : Fin (3 ^ k) := ⟨idx.val % 3 ^ k, hmod_lt idx⟩
        if h0 : q = 0 then Sum.inl ⟨r, by simpa [pack3, q, r, h0] using hidx⟩
        else if h1 : q = 1 then Sum.inr (Sum.inl ⟨r, by simpa [pack3, q, r, h0, h1] using hidx⟩)
        else Sum.inr (Sum.inr ⟨r, by simpa [pack3, q, r, h0, h1] using hidx⟩)
      invFun := fun s => match s with
        | Sum.inl ⟨i, hi⟩ =>
            ⟨⟨0 * 3 ^ k + i.val, by have := i.isLt; rw [Nat.pow_succ']; nlinarith⟩, by
              have hm := mul_pow3_div_mod k 0 i
              dsimp only [pack3]; rw [hm.1]; simp only [↓reduceIte]
              exact (congrArg T₀ (Fin.ext hm.2)).trans hi⟩
        | Sum.inr (Sum.inl ⟨i, hi⟩) =>
            ⟨⟨1 * 3 ^ k + i.val, by have := i.isLt; rw [Nat.pow_succ']; nlinarith⟩, by
              have hm := mul_pow3_div_mod k 1 i
              dsimp only [pack3]; rw [hm.1]; simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
              exact (congrArg T₁ (Fin.ext hm.2)).trans hi⟩
        | Sum.inr (Sum.inr ⟨i, hi⟩) =>
            ⟨⟨2 * 3 ^ k + i.val, by have := i.isLt; rw [Nat.pow_succ']; nlinarith⟩, by
              have hm := mul_pow3_div_mod k 2 i
              dsimp only [pack3]; rw [hm.1]
              simp only [↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
              exact (congrArg T₂ (Fin.ext hm.2)).trans hi⟩
      left_inv := fun ⟨idx, hidx⟩ => by
        have hp : 0 < 3 ^ k := Nat.pow_pos (by decide)
        have hlt : idx.val < 3 * 3 ^ k := by rw [← Nat.pow_succ']; exact idx.isLt
        have hq : idx.val / 3 ^ k ≤ 2 := Nat.lt_succ_iff.mp
          ((Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_comm] using hlt))
        have hdm : idx.val / 3 ^ k * 3 ^ k + idx.val % 3 ^ k = idx.val := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod idx.val (3 ^ k)
        apply Subtype.ext
        apply Fin.ext
        dsimp only
        by_cases h0 : idx.val / 3 ^ k = 0
        · simp only [h0, ↓reduceDIte]
          calc 0 * 3 ^ k + idx.val % 3 ^ k
              = idx.val / 3 ^ k * 3 ^ k + idx.val % 3 ^ k := by rw [h0]
            _ = idx.val := hdm
        · by_cases h1 : idx.val / 3 ^ k = 1
          · simp only [h0, h1, ↓reduceDIte]
            calc 1 * 3 ^ k + idx.val % 3 ^ k
                = idx.val / 3 ^ k * 3 ^ k + idx.val % 3 ^ k := by rw [h1]
              _ = idx.val := hdm
          · have h2 : idx.val / 3 ^ k = 2 := by
              rcases Nat.eq_or_lt_of_le hq with h2 | hlt2
              · exact h2
              · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt2) with h1' | h0'
                · exact absurd h1' h1
                · exact absurd (Nat.lt_one_iff.mp h0') h0
            simp only [h0, h1, ↓reduceDIte]
            calc 2 * 3 ^ k + idx.val % 3 ^ k
                = idx.val / 3 ^ k * 3 ^ k + idx.val % 3 ^ k := by rw [h2]
              _ = idx.val := hdm
      right_inv := fun s => by
        rcases s with ⟨i, hi⟩ | (⟨i, hi⟩ | ⟨i, hi⟩)
        · have hm := mul_pow3_div_mod k 0 i
          dsimp only; simp only [hm.1, ↓reduceDIte]
          exact congrArg Sum.inl (Subtype.ext (Fin.ext (by dsimp; exact hm.2)))
        · have hm := mul_pow3_div_mod k 1 i
          dsimp only; simp only [hm.1, ↓reduceDIte, show (1 : ℕ) ≠ 0 by decide]
          exact congrArg (fun x => Sum.inr (Sum.inl x)) (Subtype.ext (Fin.ext (by dsimp; exact hm.2)))
        · have hm := mul_pow3_div_mod k 2 i
          dsimp only; simp only [hm.1, ↓reduceDIte, show (2 : ℕ) ≠ 0 by decide,
            show (2 : ℕ) ≠ 1 by decide]
          exact congrArg (fun x => Sum.inr (Sum.inr x)) (Subtype.ext (Fin.ext (by dsimp; exact hm.2))) }
  have hc := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_subtype] at hc
  dsimp only [hammingWeight]
  omega

private theorem iterMaj3_zero_false (k : ℕ) : iterMaj3 k (vecZero (3 ^ k)) = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hs : ∀ m : Fin 3, subBlock3 k m (vecZero (3 ^ (k + 1))) = vecZero (3 ^ k) :=
        fun _ => rfl
      simp [iterMaj3, hs, ih, maj3]

private theorem iterMaj3_ones_true (k : ℕ) : iterMaj3 k (allOnes (3 ^ k)) = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hs : ∀ m : Fin 3, subBlock3 k m (allOnes (3 ^ (k + 1))) = allOnes (3 ^ k) :=
        fun _ => rfl
      simp [iterMaj3, hs, ih, maj3]

private theorem iterMaj3_monotone (k : ℕ) : IsMonotone (iterMaj3 k) := by
  induction k with
  | zero => intro x y hle hx; exact hle ⟨0, by decide⟩ hx
  | succ k ih =>
      intro x y hle hx
      have hs : ∀ m : Fin 3, leAssign (subBlock3 k m x) (subBlock3 k m y) :=
        fun m i hi => hle _ hi
      dsimp only [iterMaj3] at hx ⊢
      have h0 := fun h => ih _ _ (hs 0) h
      have h1 := fun h => ih _ _ (hs 1) h
      have h2 := fun h => ih _ _ (hs 2) h
      cases hx0 : iterMaj3 k (subBlock3 k 0 x) <;>
        cases hx1 : iterMaj3 k (subBlock3 k 1 x) <;>
        cases hx2 : iterMaj3 k (subBlock3 k 2 x) <;>
        simp [maj3, hx0, hx1, hx2] at hx
      · rw [h1 hx1, h2 hx2]; cases iterMaj3 k (subBlock3 k 0 y) <;> rfl
      · rw [h0 hx0, h2 hx2]; cases iterMaj3 k (subBlock3 k 1 y) <;> rfl
      · rw [h0 hx0, h1 hx1]; cases iterMaj3 k (subBlock3 k 2 y) <;> rfl
      · rw [h0 hx0, h1 hx1, h2 hx2]; rfl

private theorem altNum_eq_one_of_monotone_nonconst {n : ℕ} {f : Assignment n → Bool}
    (hm : IsMonotone f) (h0 : f (vecZero n) = false) (h1 : f (allOnes n) = true) :
    altNum f = 1 := by
  apply Nat.le_antisymm
  · by_contra hgt
    have h2 : 2 ≤ altNum f := by omega
    obtain ⟨c, hs, _⟩ := hasAltChainTo_altNum f
    have h01 := hs ⟨0, by omega⟩
    have h12 := hs ⟨1, by omega⟩
    rw [Fin.castSucc_mk, Fin.succ_mk] at h01 h12
    cases hc0 : f (c ⟨0, by omega⟩)
    · have hc1 : f (c ⟨1, by omega⟩) = true := by
        cases h : f (c ⟨1, by omega⟩)
        · exact absurd (hc0.trans h.symm) h01.2
        · rfl
      exact h12.2 (hc1.trans (hm _ _ h12.1 hc1).symm)
    · have := hm _ _ h01.1 hc0
      exact h01.2 (hc0.trans this.symm)
  · exact le_altNum ⟨![vecZero n, allOnes n], fun i => by
      fin_cases i; exact ⟨vecZero_leAssign _, by simp [h0, h1]⟩, leAssign_allOnes _⟩

private theorem sum_bitSubset_one_zmod2 {m : ℕ} (T : Assignment m) :
    (∑ x : Assignment m, if bitSubset x T then (1 : ZMod 2) else 0) =
      if T = vecZero m then 1 else 0 := by
  by_cases hT0 : T = vecZero m
  · subst hT0
    rw [Finset.sum_eq_single (vecZero m)]
    · simp [bitSubset, vecZero]
    · intro x _ hx0
      have hex : ∃ i, x i = true := by
        by_contra hnone; push Not at hnone
        exact hx0 (funext fun i => Bool.eq_false_iff.mpr (hnone i))
      obtain ⟨i, hi⟩ := hex
      have hnot : bitSubset x (vecZero m) = false := by
        by_contra hc
        have := (bitSubset_eq_true x (vecZero m)).mp (Bool.eq_true_of_not_eq_false hc) i hi
        simp [vecZero] at this
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, T i₀ = true := by
      by_contra hnone; push Not at hnone
      exact hT0 (funext fun i => Bool.eq_false_iff.mpr (hnone i))
    let A := Finset.univ.filter fun x : Assignment m => bitSubset x T = true
    let A0 := A.filter fun x => x i₀ = false
    let A1 := A.filter fun x => x i₀ = true
    have hdisj : Disjoint A0 A1 := Finset.disjoint_filter.mpr fun x _ h0 h1 => by
      rw [h0] at h1; exact Bool.noConfusion h1
    have hunion : A = A0 ∪ A1 := by
      ext x; simp only [A0, A1, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx
        rcases Bool.dichotomy (x i₀) with hxi | hxi
        · exact Or.inl ⟨hx, hxi⟩
        · exact Or.inr ⟨hx, hxi⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hbij : A0.card = A1.card := by
      refine Finset.card_bij (fun x _ => flipBit x i₀) ?_ ?_ ?_
      · intro x hx
        have hxf : x i₀ = false := (Finset.mem_filter.mp hx).2
        have hxA : bitSubset x T = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [bitSubset_eq_true] at hxA ⊢
          intro j hj
          by_cases hji : j = i₀
          · subst hji; exact hi₀
          · exact hxA j (by simpa [flipBit, hji] using hj)
        · simp [flipBit, hxf]
      · intro x₁ _ x₂ _ heq; have := congrArg (fun z => flipBit z i₀) heq; simpa using this
      · intro y hy
        have hyt : y i₀ = true := (Finset.mem_filter.mp hy).2
        have hyA : bitSubset y T = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
        refine ⟨flipBit y i₀, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          ?_⟩, by simp⟩
        · rw [bitSubset_eq_true] at hyA ⊢
          intro j hj
          by_cases hji : j = i₀
          · subst hji; exact hi₀
          · exact hyA j (by simpa [flipBit, hji] using hj)
        · simp [flipBit, hyt]
    have hsum : (∑ x : Assignment m, if bitSubset x T then (1 : ZMod 2) else 0) =
        (A.card : ZMod 2) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum, hunion, Finset.card_union_of_disjoint hdisj, hbij, ← two_mul, Nat.cast_mul]
    have h20 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [h20, zero_mul, ite_eq_right hT0]

private theorem sum_triple_factor_zmod2 {m : ℕ} (A B C : Assignment m → ZMod 2) :
    (∑ x₀ : Assignment m, ∑ x₁ : Assignment m, ∑ x₂ : Assignment m, A x₀ * B x₁ * C x₂) =
      (∑ x₀, A x₀) * (∑ x₁, B x₁) * (∑ x₂, C x₂) := by
  have h1 : ∀ x₀ x₁, (∑ x₂ : Assignment m, A x₀ * B x₁ * C x₂) =
      (A x₀ * B x₁) * ∑ x₂, C x₂ := fun x₀ x₁ => (Finset.mul_sum _ _ _).symm
  simp_rw [h1, ← Finset.sum_mul]
  congr 1
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]

private theorem anfCoeff_iterMaj3_step (k : ℕ) (T₀ T₁ T₂ : Assignment (3 ^ k)) :
    anfCoeff (iterMaj3 (k + 1)) (pack3 k T₀ T₁ T₂) =
      anfCoeff (iterMaj3 k) T₀ * anfCoeff (iterMaj3 k) T₁ * (if T₂ = vecZero (3 ^ k) then 1 else 0) +
      anfCoeff (iterMaj3 k) T₀ * (if T₁ = vecZero (3 ^ k) then 1 else 0) * anfCoeff (iterMaj3 k) T₂ +
      (if T₀ = vecZero (3 ^ k) then 1 else 0) * anfCoeff (iterMaj3 k) T₁ * anfCoeff (iterMaj3 k) T₂ := by
  let g := iterMaj3 k
  let bZ2 : Bool → ZMod 2 := fun b => if b then 1 else 0
  have hmaj : ∀ a b c : Bool, bZ2 (maj3 a b c) = bZ2 a * bZ2 b + bZ2 a * bZ2 c + bZ2 b * bZ2 c := by
    intro a b c; cases a <;> cases b <;> cases c <;> decide
  dsimp only [anfCoeff]
  rw [← Equiv.sum_comp (assignPackEquiv k)]
  have hterm : ∀ p : Assignment (3 ^ k) × Assignment (3 ^ k) × Assignment (3 ^ k),
      (if bitSubset ((assignPackEquiv k) p) (pack3 k T₀ T₁ T₂) then
        (if iterMaj3 (k + 1) ((assignPackEquiv k) p) then (1 : ZMod 2) else 0) else 0) =
      (if bitSubset p.1 T₀ then bZ2 (g p.1) else 0) *
        (if bitSubset p.2.1 T₁ then bZ2 (g p.2.1) else 0) *
        (if bitSubset p.2.2 T₂ then (1 : ZMod 2) else 0) +
      (if bitSubset p.1 T₀ then bZ2 (g p.1) else 0) *
        (if bitSubset p.2.1 T₁ then (1 : ZMod 2) else 0) *
        (if bitSubset p.2.2 T₂ then bZ2 (g p.2.2) else 0) +
      (if bitSubset p.1 T₀ then (1 : ZMod 2) else 0) *
        (if bitSubset p.2.1 T₁ then bZ2 (g p.2.1) else 0) *
        (if bitSubset p.2.2 T₂ then bZ2 (g p.2.2) else 0) := by
    rintro ⟨x₀, x₁, x₂⟩
    have hbs := bitSubset_pack3 k x₀ x₁ x₂ T₀ T₁ T₂
    have hev : iterMaj3 (k + 1) (pack3 k x₀ x₁ x₂) = maj3 (g x₀) (g x₁) (g x₂) := by
      dsimp only [iterMaj3, g]; rw [(subBlock3_pack3 k x₀ x₁ x₂).1,
        (subBlock3_pack3 k x₀ x₁ x₂).2.1, (subBlock3_pack3 k x₀ x₁ x₂).2.2]
    dsimp only [assignPackEquiv, Equiv.coe_fn_mk]
    by_cases h0 : bitSubset x₀ T₀ = true <;>
      by_cases h1 : bitSubset x₁ T₁ = true <;>
      by_cases h2 : bitSubset x₂ T₂ = true
    · have hpk : bitSubset (pack3 k x₀ x₁ x₂) (pack3 k T₀ T₁ T₂) = true := hbs.mpr ⟨h0, h1, h2⟩
      simp only [h0, h1, h2, hpk, ↓reduceIte, mul_one, one_mul, hev]
      exact hmaj (g x₀) (g x₁) (g x₂)
    · have h2f : bitSubset x₂ T₂ = false := Bool.eq_false_iff.mpr h2
      have hpk : bitSubset (pack3 k x₀ x₁ x₂) (pack3 k T₀ T₁ T₂) = false := by
        by_contra hc; exact h2 (hbs.mp (Bool.eq_true_of_not_eq_false hc)).2.2
      simp [h0, h1, h2f, hpk]
    · have h1f : bitSubset x₁ T₁ = false := Bool.eq_false_iff.mpr h1
      have hpk : bitSubset (pack3 k x₀ x₁ x₂) (pack3 k T₀ T₁ T₂) = false := by
        by_contra hc; exact h1 (hbs.mp (Bool.eq_true_of_not_eq_false hc)).2.1
      simp [h0, h1f, h2, hpk]
    · have h1f : bitSubset x₁ T₁ = false := Bool.eq_false_iff.mpr h1
      have h2f : bitSubset x₂ T₂ = false := Bool.eq_false_iff.mpr h2
      have hpk : bitSubset (pack3 k x₀ x₁ x₂) (pack3 k T₀ T₁ T₂) = false := by
        by_contra hc; exact h1 (hbs.mp (Bool.eq_true_of_not_eq_false hc)).2.1
      simp [h0, h1f, h2f, hpk]
    · have h0f : bitSubset x₀ T₀ = false := Bool.eq_false_iff.mpr h0
      have hpk : bitSubset (pack3 k x₀ x₁ x₂) (pack3 k T₀ T₁ T₂) = false := by
        by_contra hc; exact h0 (hbs.mp (Bool.eq_true_of_not_eq_false hc)).1
      simp [h0f, h1, h2, hpk]
    · have h0f : bitSubset x₀ T₀ = false := Bool.eq_false_iff.mpr h0
      have h2f : bitSubset x₂ T₂ = false := Bool.eq_false_iff.mpr h2
      have hpk : bitSubset (pack3 k x₀ x₁ x₂) (pack3 k T₀ T₁ T₂) = false := by
        by_contra hc; exact h0 (hbs.mp (Bool.eq_true_of_not_eq_false hc)).1
      simp [h0f, h1, h2f, hpk]
    · have h0f : bitSubset x₀ T₀ = false := Bool.eq_false_iff.mpr h0
      have h1f : bitSubset x₁ T₁ = false := Bool.eq_false_iff.mpr h1
      have hpk : bitSubset (pack3 k x₀ x₁ x₂) (pack3 k T₀ T₁ T₂) = false := by
        by_contra hc; exact h0 (hbs.mp (Bool.eq_true_of_not_eq_false hc)).1
      simp [h0f, h1f, h2, hpk]
    · have h0f : bitSubset x₀ T₀ = false := Bool.eq_false_iff.mpr h0
      have h1f : bitSubset x₁ T₁ = false := Bool.eq_false_iff.mpr h1
      have h2f : bitSubset x₂ T₂ = false := Bool.eq_false_iff.mpr h2
      have hpk : bitSubset (pack3 k x₀ x₁ x₂) (pack3 k T₀ T₁ T₂) = false := by
        by_contra hc; exact h0 (hbs.mp (Bool.eq_true_of_not_eq_false hc)).1
      simp [h0f, h1f, h2f, hpk]
  simp_rw [hterm, Finset.sum_add_distrib, Fintype.sum_prod_type]
  have hs1 := sum_triple_factor_zmod2
    (fun x : Assignment (3 ^ k) => if bitSubset x T₀ then bZ2 (g x) else 0)
    (fun x : Assignment (3 ^ k) => if bitSubset x T₁ then bZ2 (g x) else 0)
    (fun x : Assignment (3 ^ k) => if bitSubset x T₂ then (1 : ZMod 2) else 0)
  have hs2 := sum_triple_factor_zmod2
    (fun x : Assignment (3 ^ k) => if bitSubset x T₀ then bZ2 (g x) else 0)
    (fun x : Assignment (3 ^ k) => if bitSubset x T₁ then (1 : ZMod 2) else 0)
    (fun x : Assignment (3 ^ k) => if bitSubset x T₂ then bZ2 (g x) else 0)
  have hs3 := sum_triple_factor_zmod2
    (fun x : Assignment (3 ^ k) => if bitSubset x T₀ then (1 : ZMod 2) else 0)
    (fun x : Assignment (3 ^ k) => if bitSubset x T₁ then bZ2 (g x) else 0)
    (fun x : Assignment (3 ^ k) => if bitSubset x T₂ then bZ2 (g x) else 0)
  rw [hs1, hs2, hs3]
  simp_rw [sum_bitSubset_one_zmod2]
  rfl

private theorem iterMaj3_f2Deg_eq (k : ℕ) : f2Deg (iterMaj3 k) = 2 ^ k := by
  have hanf0 : ∀ k, anfCoeff (iterMaj3 k) (vecZero (3 ^ k)) = 0 := by
    intro k
    dsimp only [anfCoeff]
    rw [Finset.sum_eq_single (vecZero (3 ^ k))]
    · simp [iterMaj3_zero_false]
    · intro x _ hx0
      have hex : ∃ i, x i = true := by
        by_contra hnone; push Not at hnone
        exact hx0 (funext fun i => Bool.eq_false_iff.mpr (hnone i))
      obtain ⟨i, hi⟩ := hex
      have hnot : bitSubset x (vecZero (3 ^ k)) = false := by
        by_contra hc
        have := (bitSubset_eq_true x (vecZero (3 ^ k))).mp (Bool.eq_true_of_not_eq_false hc) i hi
        simp [vecZero] at this
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hall : ∀ k, (∀ T : Assignment (3 ^ k), anfCoeff (iterMaj3 k) T ≠ 0 → hammingWeight T = 2 ^ k) ∧
      (∃ T : Assignment (3 ^ k), anfCoeff (iterMaj3 k) T ≠ 0) := by
    intro k
    induction k with
    | zero =>
        refine ⟨fun T hT => ?_, ⟨allOnes 1, ?_⟩⟩
        · by_cases hT0 : T = vecZero 1
          · exact absurd (hT0 ▸ hanf0 0) hT
          · have h1 : T ⟨0, by decide⟩ = true := by
              by_contra hf; apply hT0; funext i; fin_cases i; exact Bool.eq_false_iff.mpr hf
            have heq : T = allOnes 1 := by funext i; fin_cases i; exact h1
            subst heq; decide
        · have hval : anfCoeff (iterMaj3 0) (allOnes 1) = 1 := by
            dsimp only [anfCoeff]
            have h1 : (Finset.univ : Finset (Assignment 1)) = {vecZero 1, allOnes 1} := by
              ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
              cases hx : x ⟨0, by decide⟩
              · left; funext i; fin_cases i; exact hx
              · right; funext i; fin_cases i; exact hx
            rw [h1, Finset.sum_pair (fun h => by
              have := congrFun h ⟨0, by decide⟩; simp [vecZero, allOnes] at this)]
            simp [iterMaj3, vecZero, allOnes, bitSubset]
          rw [hval]; decide
    | succ k ih =>
        obtain ⟨ih_hw, T₀, hT₀⟩ := ih
        constructor
        · intro T hT
          rw [← pack3_subBlock3 k T] at hT ⊢
          rw [anfCoeff_iterMaj3_step] at hT
          rw [hammingWeight_pack3]
          by_cases hs1 : anfCoeff (iterMaj3 k) (subBlock3 k 0 T) *
              anfCoeff (iterMaj3 k) (subBlock3 k 1 T) *
              (if subBlock3 k 2 T = vecZero (3 ^ k) then (1 : ZMod 2) else 0) ≠ 0
          · have ha0 : anfCoeff (iterMaj3 k) (subBlock3 k 0 T) ≠ 0 := fun h => by simp [h] at hs1
            have ha1 : anfCoeff (iterMaj3 k) (subBlock3 k 1 T) ≠ 0 := fun h => by simp [h] at hs1
            have ha2 : subBlock3 k 2 T = vecZero (3 ^ k) := by
              by_contra hne; simp [hne] at hs1
            have hw2 : hammingWeight (vecZero (3 ^ k)) = 0 := by
              simp [hammingWeight, vecZero]
            rw [ih_hw _ ha0, ih_hw _ ha1, ha2, hw2, Nat.pow_succ']; ring
          · by_cases hs2 : anfCoeff (iterMaj3 k) (subBlock3 k 0 T) *
                (if subBlock3 k 1 T = vecZero (3 ^ k) then (1 : ZMod 2) else 0) *
                anfCoeff (iterMaj3 k) (subBlock3 k 2 T) ≠ 0
            · have ha0 : anfCoeff (iterMaj3 k) (subBlock3 k 0 T) ≠ 0 := fun h => by simp [h] at hs2
              have ha2 : anfCoeff (iterMaj3 k) (subBlock3 k 2 T) ≠ 0 := fun h => by simp [h] at hs2
              have ha1 : subBlock3 k 1 T = vecZero (3 ^ k) := by
                by_contra hne; simp [hne] at hs2
              have hw1 : hammingWeight (vecZero (3 ^ k)) = 0 := by
                simp [hammingWeight, vecZero]
              rw [ih_hw _ ha0, ih_hw _ ha2, ha1, hw1, Nat.pow_succ']; ring
            · have hs3 : (if subBlock3 k 0 T = vecZero (3 ^ k) then (1 : ZMod 2) else 0) *
                  anfCoeff (iterMaj3 k) (subBlock3 k 1 T) *
                  anfCoeff (iterMaj3 k) (subBlock3 k 2 T) ≠ 0 := by
                have h1z := not_not.mp hs1
                have h2z := not_not.mp hs2
                rw [h1z, h2z, zero_add, zero_add] at hT
                exact hT
              have ha1 : anfCoeff (iterMaj3 k) (subBlock3 k 1 T) ≠ 0 := fun h => by simp [h] at hs3
              have ha2 : anfCoeff (iterMaj3 k) (subBlock3 k 2 T) ≠ 0 := fun h => by simp [h] at hs3
              have ha0 : subBlock3 k 0 T = vecZero (3 ^ k) := by
                by_contra hne; simp [hne] at hs3
              have hw0 : hammingWeight (vecZero (3 ^ k)) = 0 := by
                simp [hammingWeight, vecZero]
              rw [ih_hw _ ha1, ih_hw _ ha2, ha0, hw0, Nat.pow_succ']; ring
        · refine ⟨pack3 k T₀ T₀ (vecZero (3 ^ k)), ?_⟩
          rw [anfCoeff_iterMaj3_step]
          have hT₀_ne0 : T₀ ≠ vecZero (3 ^ k) := fun h => hT₀ (h ▸ hanf0 k)
          have hT₀_one : anfCoeff (iterMaj3 k) T₀ = 1 := by
            rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (anfCoeff (iterMaj3 k) T₀) with h | h
            · exact absurd h hT₀
            · exact h
          simp [hT₀_ne0, hT₀_one]
  obtain ⟨h_hw, T, hT⟩ := hall k
  apply Nat.le_antisymm
  · refine Finset.sup_le fun S hS => ?_
    exact (h_hw S (Finset.mem_filter.mp hS).2).le
  · have hmem : T ∈ anfSupport (iterMaj3 k) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩
    exact (h_hw T hT) ▸ Finset.le_sup hmem

private theorem mlCoeff_const_eq {n : ℕ} (c : ℝ) (S : Finset (Fin n)) :
    mlCoeff (fun _ => c) S = if S = ∅ then c else 0 := by
  have hrep : ∀ x : Assignment n, c = ∑ T : Finset (Fin n), (if T = ∅ then c else 0) * mono ℝ T x := by
    intro x
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro T _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact (mlCoeff_unique hrep).symm ▸ rfl

private theorem mlCoeff_branch_eq {n : ℕ} (v : Fin n) (f₀ f₁ : Assignment n → ℝ)
    (S : Finset (Fin n)) :
    mlCoeff (fun x => if x v then f₁ x else f₀ x) S =
      mlCoeff f₀ S +
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => insert v T = S),
        (mlCoeff f₁ T - mlCoeff f₀ T) := by
  let h := fun x : Assignment n => if x v then f₁ x else f₀ x
  let d := fun x : Assignment n => f₁ x - f₀ x
  let c : Finset (Fin n) → ℝ := fun U =>
    mlCoeff f₀ U + ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => insert v T = U), mlCoeff d T
  have hrep : ∀ x : Assignment n, h x = ∑ U : Finset (Fin n), c U * mono ℝ U x := by
    intro x
    have hh : h x = f₀ x + mono ℝ ({v} : Finset (Fin n)) x * d x := by
      dsimp only [h, d]; cases hx : x v <;> simp [mono, hx]
    rw [hh, mlCoeff_eval f₀ x, mlCoeff_eval d x, Finset.mul_sum]
    have hmul : ∑ T : Finset (Fin n), mono ℝ {v} x * (mlCoeff d T * mono ℝ T x) =
        ∑ T : Finset (Fin n), mlCoeff d T * mono ℝ (insert v T) x := by
      refine Finset.sum_congr rfl fun T _ => ?_
      have hmo : mono ℝ ({v} ∪ T) x = mono ℝ {v} x * mono ℝ T x :=
        (PNP.BBCMWQuantumQueryPolyCore.mono_mul ℝ {v} T x).symm
      rw [Finset.singleton_union] at hmo
      rw [hmo]; ring
    rw [hmul]
    have hgroup : ∑ U : Finset (Fin n),
        (∑ T ∈ Finset.univ.filter (fun T => insert v T = U), mlCoeff d T) * mono ℝ U x =
        ∑ T : Finset (Fin n), mlCoeff d T * mono ℝ (insert v T) x := by
      have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Finset (Fin n)))
        (fun T : Finset (Fin n) => insert v T) (fun T => mlCoeff d T * mono ℝ (insert v T) x)
      rw [← hfib]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.mp hT).2]
    rw [← hgroup, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun U _ => by dsimp only [c]; ring
  have hc : mlCoeff h = c := (mlCoeff_unique hrep).symm
  rw [show (fun x => if x v then f₁ x else f₀ x) = h from rfl, hc]
  dsimp only [c]
  congr 1
  refine Finset.sum_congr rfl fun T _ => ?_
  dsimp only [mlCoeff, d]
  simp_rw [mul_sub, Finset.sum_sub_distrib]

private theorem mlCoeff_eq_zero_of_dtDepth_lt {n : ℕ} :
    ∀ (t : QueryDT n Bool) (S : Finset (Fin n)), dtDepth t < S.card →
      mlCoeff (fun x => bitVal ℝ (t.eval x)) S = 0
  | .leaf b, S, hlt => by
      have hne : S ≠ ∅ := by intro h; simp [h, dtDepth] at hlt
      dsimp only [PNP.QueryTFNP.QueryDT.eval]
      rw [mlCoeff_const_eq, ite_eq_right hne]
  | .branch v k, S, hlt => by
      have hrew : (fun x => bitVal ℝ ((PNP.QueryTFNP.QueryDT.branch v k).eval x)) =
          fun x => if x v then bitVal ℝ ((k true).eval x) else bitVal ℝ ((k false).eval x) := by
        funext x; dsimp only [PNP.QueryTFNP.QueryDT.eval]; cases x v <;> simp
      rw [hrew, mlCoeff_branch_eq]
      have hltF : dtDepth (k false) < S.card := by
        dsimp only [dtDepth] at hlt; omega
      have hF0 := mlCoeff_eq_zero_of_dtDepth_lt (k false) S hltF
      have hsum0 : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => insert v T = S),
          (mlCoeff (fun x => bitVal ℝ ((k true).eval x)) T -
            mlCoeff (fun x => bitVal ℝ ((k false).eval x)) T) = 0 := by
        refine Finset.sum_eq_zero fun T hT => ?_
        have hTS : insert v T = S := (Finset.mem_filter.mp hT).2
        have hScard : S.card ≤ T.card + 1 := by
          rw [← hTS]; exact Finset.card_insert_le v T
        have hT_F : dtDepth (k false) < T.card := by
          dsimp only [dtDepth] at hlt; omega
        have hT_T : dtDepth (k true) < T.card := by
          dsimp only [dtDepth] at hlt; omega
        rw [mlCoeff_eq_zero_of_dtDepth_lt (k true) T hT_T,
          mlCoeff_eq_zero_of_dtDepth_lt (k false) T hT_F, sub_zero]
      rw [hF0, hsum0, add_zero]

private theorem mlCoeff_univ_eq_sum_assign {n : ℕ} (g : Assignment n → ℝ) :
    mlCoeff g Finset.univ = ∑ x : Assignment n, (-1 : ℝ) ^ (n - hammingWeight x) * g x := by
  dsimp only [mlCoeff]
  refine Finset.sum_bij (fun T _ => setToAssign T)
    (fun _ _ => Finset.mem_univ _)
    (fun T₁ _ T₂ _ heq => by have := congrArg assignToSet heq; simpa using this)
    (fun x _ => ⟨assignToSet x, Finset.mem_powerset.mpr (Finset.subset_univ _),
      setToAssign_assignToSet x⟩)
    (fun T _ => by
      have hcard : hammingWeight (setToAssign T) = T.card := by
        dsimp only [hammingWeight]; congr 1; ext i; simp [setToAssign]
      rw [Finset.card_univ, Fintype.card_fin, hcard])

private theorem sum_triple_factor_real {m : ℕ} (A B C : Assignment m → ℝ) :
    (∑ x₀ : Assignment m, ∑ x₁ : Assignment m, ∑ x₂ : Assignment m, A x₀ * B x₁ * C x₂) =
      (∑ x₀, A x₀) * (∑ x₁, B x₁) * (∑ x₂, C x₂) := by
  have h1 : ∀ x₀ x₁, (∑ x₂ : Assignment m, A x₀ * B x₁ * C x₂) =
      (A x₀ * B x₁) * ∑ x₂, C x₂ := fun x₀ x₁ => (Finset.mul_sum _ _ _).symm
  simp_rw [h1, ← Finset.sum_mul]
  congr 1
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]

private theorem iterMaj3_mlCoeff_univ_ne_zero (k : ℕ) :
    mlCoeff (fun x => bitVal ℝ (iterMaj3 k x)) Finset.univ ≠ 0 := by
  induction k with
  | zero =>
      rw [mlCoeff_univ_eq_sum_assign]
      have h1 : (Finset.univ : Finset (Assignment 1)) = {vecZero 1, allOnes 1} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases hx : x ⟨0, by decide⟩
        · left; funext i; fin_cases i; exact hx
        · right; funext i; fin_cases i; exact hx
      rw [h1, Finset.sum_pair (fun h => by
        have := congrFun h ⟨0, by decide⟩; simp [vecZero, allOnes] at this)]
      have h0 : iterMaj3 0 (vecZero 1) = false := rfl
      have h1' : iterMaj3 0 (allOnes 1) = true := rfl
      simp [h0, h1', bitVal]
  | succ k ih =>
      rw [mlCoeff_univ_eq_sum_assign]
      let g := fun x => bitVal ℝ (iterMaj3 k x)
      let M := 3 ^ k
      have hmajR : ∀ a b c : Bool,
          bitVal ℝ (maj3 a b c) = bitVal ℝ a * bitVal ℝ b + bitVal ℝ a * bitVal ℝ c +
            bitVal ℝ b * bitVal ℝ c - 2 * bitVal ℝ a * bitVal ℝ b * bitVal ℝ c := by
        intro a b c; cases a <;> cases b <;> cases c <;> (simp [maj3, bitVal]; try norm_num)
      rw [← Equiv.sum_comp (assignPackEquiv k)]
      have hterm : ∀ p : Assignment M × Assignment M × Assignment M,
          (-1 : ℝ) ^ (3 ^ (k + 1) - hammingWeight ((assignPackEquiv k) p)) *
            bitVal ℝ (iterMaj3 (k + 1) ((assignPackEquiv k) p)) =
          ((-1 : ℝ) ^ (M - hammingWeight p.1) * g p.1) *
            ((-1 : ℝ) ^ (M - hammingWeight p.2.1) * g p.2.1) *
            ((-1 : ℝ) ^ (M - hammingWeight p.2.2)) +
          ((-1 : ℝ) ^ (M - hammingWeight p.1) * g p.1) *
            ((-1 : ℝ) ^ (M - hammingWeight p.2.1)) *
            ((-1 : ℝ) ^ (M - hammingWeight p.2.2) * g p.2.2) +
          ((-1 : ℝ) ^ (M - hammingWeight p.1)) *
            ((-1 : ℝ) ^ (M - hammingWeight p.2.1) * g p.2.1) *
            ((-1 : ℝ) ^ (M - hammingWeight p.2.2) * g p.2.2) -
          2 * (((-1 : ℝ) ^ (M - hammingWeight p.1) * g p.1) *
            ((-1 : ℝ) ^ (M - hammingWeight p.2.1) * g p.2.1) *
            ((-1 : ℝ) ^ (M - hammingWeight p.2.2) * g p.2.2)) := by
        rintro ⟨x₀, x₁, x₂⟩
        have hw0 : hammingWeight x₀ ≤ M := by
          simpa [hammingWeight] using Finset.card_le_univ (Finset.univ.filter fun i => x₀ i = true)
        have hw1 : hammingWeight x₁ ≤ M := by
          simpa [hammingWeight] using Finset.card_le_univ (Finset.univ.filter fun i => x₁ i = true)
        have hw2 : hammingWeight x₂ ≤ M := by
          simpa [hammingWeight] using Finset.card_le_univ (Finset.univ.filter fun i => x₂ i = true)
        have h3pow : 3 ^ (k + 1) = M + M + M := by dsimp only [M]; rw [Nat.pow_succ']; ring
        have hsub_eq : 3 ^ (k + 1) - hammingWeight (pack3 k x₀ x₁ x₂) =
            (M - hammingWeight x₀) + (M - hammingWeight x₁) + (M - hammingWeight x₂) := by
          rw [hammingWeight_pack3, h3pow]; omega
        have hev : iterMaj3 (k + 1) (pack3 k x₀ x₁ x₂) =
            maj3 (iterMaj3 k x₀) (iterMaj3 k x₁) (iterMaj3 k x₂) := by
          dsimp only [iterMaj3]
          rw [(subBlock3_pack3 k x₀ x₁ x₂).1, (subBlock3_pack3 k x₀ x₁ x₂).2.1,
            (subBlock3_pack3 k x₀ x₁ x₂).2.2]
        dsimp only [assignPackEquiv, Equiv.coe_fn_mk, g]
        rw [hsub_eq, pow_add, pow_add, hev, hmajR]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Fintype.sum_prod_type]
      have hfac2 : ∀ (A B C : Assignment M → ℝ),
          (∑ x₀, ∑ x₁, ∑ x₂, 2 * (A x₀ * B x₁ * C x₂)) =
            2 * ((∑ x₀, A x₀) * (∑ x₁, B x₁) * (∑ x₂, C x₂)) := by
        intro A B C
        calc (∑ x₀, ∑ x₁, ∑ x₂, 2 * (A x₀ * B x₁ * C x₂))
            = ∑ x₀, ∑ x₁, ∑ x₂, (2 * A x₀) * B x₁ * C x₂ := by
                refine Finset.sum_congr rfl fun x₀ _ => Finset.sum_congr rfl fun x₁ _ =>
                  Finset.sum_congr rfl fun x₂ _ => by ring
          _ = (∑ x₀, 2 * A x₀) * (∑ x₁, B x₁) * (∑ x₂, C x₂) :=
                sum_triple_factor_real (fun x₀ => 2 * A x₀) B C
          _ = 2 * ((∑ x₀, A x₀) * (∑ x₁, B x₁) * (∑ x₂, C x₂)) := by
                rw [← Finset.mul_sum]; ring
      have hs1 := sum_triple_factor_real
        (fun x : Assignment M => (-1 : ℝ) ^ (M - hammingWeight x) * g x)
        (fun x : Assignment M => (-1 : ℝ) ^ (M - hammingWeight x) * g x)
        (fun x : Assignment M => (-1 : ℝ) ^ (M - hammingWeight x))
      have hs2 := sum_triple_factor_real
        (fun x : Assignment M => (-1 : ℝ) ^ (M - hammingWeight x) * g x)
        (fun x : Assignment M => (-1 : ℝ) ^ (M - hammingWeight x))
        (fun x : Assignment M => (-1 : ℝ) ^ (M - hammingWeight x) * g x)
      have hs3 := sum_triple_factor_real
        (fun x : Assignment M => (-1 : ℝ) ^ (M - hammingWeight x))
        (fun x : Assignment M => (-1 : ℝ) ^ (M - hammingWeight x) * g x)
        (fun x : Assignment M => (-1 : ℝ) ^ (M - hammingWeight x) * g x)
      have hs4 := hfac2
        (fun x : Assignment M => (-1 : ℝ) ^ (M - hammingWeight x) * g x)
        (fun x : Assignment M => (-1 : ℝ) ^ (M - hammingWeight x) * g x)
        (fun x : Assignment M => (-1 : ℝ) ^ (M - hammingWeight x) * g x)
      rw [hs1, hs2, hs3, hs4]
      have hzero : (∑ x : Assignment M, (-1 : ℝ) ^ (M - hammingWeight x)) = 0 := by
        have h1 : (∑ x : Assignment M, (-1 : ℝ) ^ (M - hammingWeight x)) =
            ∑ x : Assignment M, (-1 : ℝ) ^ (M - hammingWeight x) * (1 : ℝ) := by
          refine Finset.sum_congr rfl fun x _ => (mul_one _).symm
        rw [h1, ← mlCoeff_univ_eq_sum_assign, mlCoeff_const_eq]
        have hne : (Finset.univ : Finset (Fin M)) ≠ ∅ := by
          intro h
          have hc := congrArg Finset.card h
          have hp : 0 < M := Nat.pow_pos (by decide)
          simp [Fintype.card_fin] at hc
          omega
        simp [hne]
      simp only [hzero, mul_zero, zero_mul, add_zero, zero_add, zero_sub]
      rw [← mlCoeff_univ_eq_sum_assign]
      exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero ih ih) ih))

/-- **`[LZ17-E1]` Exponential Exponent Witness (`MAJ_3^{∘ k}`):**
For every `k ≥ 1`, `iterMaj3 k` satisfies:
1. `alt(MAJ_3^{∘ k}) = 1` and `deg₂(MAJ_3^{∘ k}) = 2 ^ k`;
2. `HasDTDepth (MAJ_3^{∘ k}) (3 ^ k)` and every decision tree computing `MAJ_3^{∘ k}` has depth `≥ 3 ^ k`;
3. `¬ HasDTDepth (MAJ_3^{∘ k}) (alt(MAJ_3^{∘ k}) · deg₂(MAJ_3^{∘ k}))` (`3^k > 2^k`), proving
   the quadratic `deg₂(f)^2` exponent in `Theorem 14` (and hence `Theorem 2`) is strictly necessary. -/
theorem lz17_e1_iterMaj3_spec (k : ℕ) (hk : 1 ≤ k) :
    altNum (iterMaj3 k) = 1 ∧
    f2Deg (iterMaj3 k) = 2 ^ k ∧
    HasDTDepth (iterMaj3 k) (3 ^ k) ∧
    (∀ d : ℕ, HasDTDepth (iterMaj3 k) d → 3 ^ k ≤ d) ∧
    ¬ HasDTDepth (iterMaj3 k) (altNum (iterMaj3 k) * f2Deg (iterMaj3 k)) := by
  have halt : altNum (iterMaj3 k) = 1 :=
    altNum_eq_one_of_monotone_nonconst (iterMaj3_monotone k)
      (iterMaj3_zero_false k) (iterMaj3_ones_true k)
  have hdeg : f2Deg (iterMaj3 k) = 2 ^ k := iterMaj3_f2Deg_eq k
  have hdt_ub : HasDTDepth (iterMaj3 k) (3 ^ k) :=
    PNP.DeterministicQueryLiftingCore.hasDTDepth_n (iterMaj3 k)
  have hdt_lb : ∀ d : ℕ, HasDTDepth (iterMaj3 k) d → 3 ^ k ≤ d := by
    rintro d ⟨t, hdep, hcomp⟩
    by_contra hlt
    have hlt' : dtDepth t < (Finset.univ : Finset (Fin (3 ^ k))).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    have h0 := mlCoeff_eq_zero_of_dtDepth_lt t Finset.univ hlt'
    have heq : (fun x => bitVal ℝ (t.eval x)) = fun x => bitVal ℝ (iterMaj3 k x) := by
      funext x; rw [hcomp x]
    rw [heq] at h0
    exact iterMaj3_mlCoeff_univ_ne_zero k h0
  have hpow_lt : 2 ^ k < 3 ^ k := by
    clear * - hk
    induction k with
    | zero => omega
    | succ k' ih =>
        by_cases hk0 : k' = 0
        · subst hk0; decide
        · have ih' := ih (by omega)
          rw [pow_succ', pow_succ']; omega
  refine ⟨halt, hdeg, hdt_ub, hdt_lb, fun hbad => ?_⟩
  have := hdt_lb _ hbad
  rw [halt, hdeg, one_mul] at this
  omega

private theorem orFn_monotone (n : ℕ) : IsMonotone (orFn n) := by
  intro x y hle hx
  simp only [orFn, decide_eq_true_eq] at hx ⊢
  obtain ⟨i, hi⟩ := hx
  exact ⟨i, hle i hi⟩

private theorem orFn_zero_false (n : ℕ) : orFn n (vecZero n) = false := by
  simp [orFn, vecZero]

private theorem orFn_ones_true {n : ℕ} (hn : 1 ≤ n) : orFn n (allOnes n) = true := by
  simp only [orFn, decide_eq_true_eq]
  exact ⟨⟨0, hn⟩, rfl⟩

private theorem orFn_fourierSparsity_boolSign {n : ℕ} (hn : 2 ≤ n) :
    fourierSparsity ℚ (boolSign ℚ (orFn n)) = 2 ^ n ∧
    fourierSparsity ℚ (boolZeroOne ℚ (orFn n)) = 2 ^ n := by
  have h2pos : (0 : ℚ) < 2 ^ n := by positivity
  have hsign : ∀ x : Assignment n,
      boolSign ℚ (orFn n) x = -1 + if x = vecZero n then (2 : ℚ) else 0 := by
    intro x
    by_cases hx0 : x = vecZero n
    · subst hx0; simp [boolSign, orFn_zero_false, PNP.XORCommFourierSparsityCore.walshSignF]
      norm_num
    · have hex : ∃ i, x i = true := by
        by_contra hnone; push Not at hnone
        exact hx0 (funext fun i => Bool.eq_false_iff.mpr (hnone i))
      have hor : orFn n x = true := by simp [orFn, hex]
      simp [boolSign, hor, hx0, PNP.XORCommFourierSparsityCore.walshSignF]
  have h01 : ∀ x : Assignment n,
      boolZeroOne ℚ (orFn n) x = 1 - if x = vecZero n then (1 : ℚ) else 0 := by
    intro x
    by_cases hx0 : x = vecZero n
    · subst hx0; simp [boolZeroOne, orFn_zero_false]
    · have hex : ∃ i, x i = true := by
        by_contra hnone; push Not at hnone
        exact hx0 (funext fun i => Bool.eq_false_iff.mpr (hnone i))
      have hor : orFn n x = true := by simp [orFn, hex]
      simp [boolZeroOne, hor, hx0]
  have hall_pm : ∀ S : Assignment n, fourierCoeff ℚ (boolSign ℚ (orFn n)) S ≠ 0 := by
    intro S
    have hc : fourierCoeff ℚ (boolSign ℚ (orFn n)) S =
        (if S = vecZero n then (-1 : ℚ) else 0) + (2 : ℚ) / (2 ^ n : ℚ) := by
      dsimp only [fourierCoeff]
      have hterm : ∑ x : Assignment n, boolSign ℚ (orFn n) x * walshCharF ℚ S x =
          (∑ x : Assignment n, (-1 : ℚ) * walshCharF ℚ S x) + (2 : ℚ) := by
        have h1 : ∀ x : Assignment n, boolSign ℚ (orFn n) x * walshCharF ℚ S x =
            (-1 : ℚ) * walshCharF ℚ S x + if x = vecZero n then (2 : ℚ) else 0 := by
          intro x
          rw [hsign x]
          by_cases hx0 : x = vecZero n
          · subst hx0; simp [PNP.XORCommFourierSparsityCore.walshCharF_zero_right]
          · simp [hx0]
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      rw [hterm, mul_add]
      have hsum_wal : (2 ^ n : ℚ)⁻¹ * ∑ x : Assignment n, (-1 : ℚ) * walshCharF ℚ S x =
          if S = vecZero n then (-1 : ℚ) else 0 := by
        have hfc := PNP.XORCommFourierSparsityCore.fourierCoeff_const
          (by norm_num : (2 : ℚ) ≠ 0) (-1 : ℚ) S
        simpa [fourierCoeff] using hfc
      rw [hsum_wal]
      ring
    rw [hc]
    by_cases hS0 : S = vecZero n
    · simp only [hS0, ↓reduceIte]
      have h4 : (4 : ℚ) ≤ (2 ^ n : ℚ) := by
        have hpow : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
        exact_mod_cast hpow
      intro heq
      have hlt : (2 : ℚ) / (2 ^ n : ℚ) < 1 := by
        rw [div_lt_one h2pos]; linarith
      linarith
    · simp only [hS0, ↓reduceIte, zero_add]
      exact div_ne_zero (by norm_num) h2pos.ne'
  have hall_01 : ∀ S : Assignment n, fourierCoeff ℚ (boolZeroOne ℚ (orFn n)) S ≠ 0 := by
    intro S
    have hc : fourierCoeff ℚ (boolZeroOne ℚ (orFn n)) S =
        (if S = vecZero n then (1 : ℚ) else 0) - (1 : ℚ) / (2 ^ n : ℚ) := by
      dsimp only [fourierCoeff]
      have hterm : ∑ x : Assignment n, boolZeroOne ℚ (orFn n) x * walshCharF ℚ S x =
          (∑ x : Assignment n, (1 : ℚ) * walshCharF ℚ S x) - (1 : ℚ) := by
        have h1 : ∀ x : Assignment n, boolZeroOne ℚ (orFn n) x * walshCharF ℚ S x =
            (1 : ℚ) * walshCharF ℚ S x - if x = vecZero n then (1 : ℚ) else 0 := by
          intro x
          rw [h01 x]
          by_cases hx0 : x = vecZero n
          · subst hx0; simp [PNP.XORCommFourierSparsityCore.walshCharF_zero_right]
          · simp [hx0]
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp
      rw [hterm, mul_sub]
      have hsum_wal : (2 ^ n : ℚ)⁻¹ * ∑ x : Assignment n, (1 : ℚ) * walshCharF ℚ S x =
          if S = vecZero n then (1 : ℚ) else 0 := by
        have hfc := PNP.XORCommFourierSparsityCore.fourierCoeff_const
          (by norm_num : (2 : ℚ) ≠ 0) (1 : ℚ) S
        simpa [fourierCoeff] using hfc
      rw [hsum_wal]
      ring
    rw [hc]
    by_cases hS0 : S = vecZero n
    · simp only [hS0, ↓reduceIte]
      have h4 : (4 : ℚ) ≤ (2 ^ n : ℚ) := by
        have hpow : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
        exact_mod_cast hpow
      intro heq
      have hlt : (1 : ℚ) / (2 ^ n : ℚ) < 1 := by
        rw [div_lt_one h2pos]; linarith
      linarith
    · simp only [hS0, ↓reduceIte, zero_sub, neg_ne_zero]
      exact div_ne_zero (by norm_num) h2pos.ne'
  have hcard : (Finset.univ : Finset (Assignment n)).card = 2 ^ n := by
    simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  constructor
  · dsimp only [fourierSparsity, fourierSupport]
    have hu : (Finset.univ.filter fun S : Assignment n =>
        fourierCoeff ℚ (boolSign ℚ (orFn n)) S ≠ 0) = Finset.univ := by
      ext S; simp [hall_pm S]
    rw [hu, hcard]
  · dsimp only [fourierSparsity, fourierSupport]
    have hu : (Finset.univ.filter fun S : Assignment n =>
        fourierCoeff ℚ (boolZeroOne ℚ (orFn n)) S ≠ 0) = Finset.univ := by
      ext S; simp [hall_01 S]
    rw [hu, hcard]

/-- **Unconditional Dominance Over `HHL '18` (`lz17_beats_hhl18_xor_uncond`):**
For every `n ≥ 10`, `OR_n` satisfies `alt(OR_n) = 1` and `rank(M_{OR_n ∘ ⊕}) = 2^n`, so
`Theorem 2` delivers `D^{cc}(OR_n ∘ ⊕) ≤ 2 · n² = 2 · (log₂ rank)²`, strictly beating `HHL '18`'s
unconditional `ccCost_xorLift_le_uncond_sqrt_rank` `Ω(√rank · log rank)` bound exponentially. -/
theorem lz17_beats_hhl18_xor_uncond (n : ℕ) (hn : 10 ≤ n) :
    let f := orFn n
    let r01 := matRank (xorLift f)
    let rSign := (xorMatrix (boolSign ℚ f)).rank
    let lzBound := 2 * altNum f * (Nat.log 2 r01) ^ 2
    let hhlBound := 2 * (5 * (Nat.sqrt rSign + 1) * (Nat.log 2 (rSign + 1) + 1) +
      (Nat.log 2 rSign + 1) * (Nat.log 2 (rSign + 1) + 2) + 1)
    altNum f = 1 ∧
    r01 = 2 ^ n ∧
    rSign = 2 ^ n ∧
    HasCCCost (xorLift f) lzBound ∧
    HasCCCost (xorLift f) hhlBound ∧
    lzBound < hhlBound := by
  intro f r01 rSign lzB hhlB
  have halt : altNum f = 1 :=
    altNum_eq_one_of_monotone_nonconst (orFn_monotone n) (orFn_zero_false n)
      (orFn_ones_true (by omega))
  have hsp := orFn_fourierSparsity_boolSign (by omega : 2 ≤ n)
  have hr01 : r01 = 2 ^ n := by
    dsimp only [r01]
    rw [matRank_xorLift_eq_fourierSparsity_zeroOne, hsp.2]
  have hrSign : rSign = 2 ^ n := by
    dsimp only [rSign]
    rw [xorMatrix_rank_eq_fourierSparsity (by norm_num : (2 : ℚ) ≠ 0) (boolSign ℚ f), hsp.1]
  have hlz : HasCCCost (xorLift f) lzB := lz17_theorem2_xor_log_rank f
  have hhhl : HasCCCost (xorLift f) hhlB := ccCost_xorLift_le_uncond_sqrt_rank f
  have hpow_n : n < 2 ^ (n / 2) := by
    have haux : ∀ k : ℕ, 5 ≤ k → 2 * k + 1 < 2 ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k' ih =>
          by_cases hk0 : k' = 4
          · subst hk0; decide
          · have ih' := ih (by omega)
            rw [pow_succ']
            omega
    have hk : 5 ≤ n / 2 := by omega
    have h1 := haux (n / 2) hk
    omega
  have hsqrt : 2 ^ (n / 2) ≤ Nat.sqrt (2 ^ n) := by
    rw [Nat.le_sqrt, ← pow_add]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  have hlog : n ≤ Nat.log 2 (2 ^ n + 1) := by
    calc n = Nat.log 2 (2 ^ n) := (Nat.log_pow (by decide : 1 < 2) n).symm
      _ ≤ Nat.log 2 (2 ^ n + 1) := Nat.log_mono_right (Nat.le_succ _)
  have hcmp : lzB < hhlB := by
    dsimp only [lzB, hhlB]
    rw [halt, hr01, hrSign, Nat.log_pow (by decide : 1 < 2) n]
    have hnsq : n ^ 2 < 5 * (Nat.sqrt (2 ^ n) + 1) * (Nat.log 2 (2 ^ n + 1) + 1) := by
      have h1 : n < Nat.sqrt (2 ^ n) + 1 := by omega
      have h2 : n < Nat.log 2 (2 ^ n + 1) + 1 := by omega
      nlinarith
    omega
  exact ⟨halt, hr01, hrSign, hlz, hhhl, hcmp⟩

end XORLogRankAndMaj3

/-! ## Section 3: Möbius Rank Lemmas, `Bound 1`, `Bound 2`, & `Bound 3` -/

section ANDBounds

private theorem andLift_negFn1 {n : ℕ} (f : Assignment n → Bool) (x y : Assignment n) :
    andLift (negFn1 f) x y = !andLift f x y := rfl

private theorem hasCCCost_andLift_of_negFn1 {n c : ℕ} {f : Assignment n → Bool}
    (h : HasCCCost (andLift (negFn1 f)) c) : HasCCCost (andLift f) c := by
  obtain ⟨π, hc, hcomp⟩ := h
  refine ⟨protMapOut Bool.not π, (protMapOut_ccCost Bool.not π).symm ▸ hc, fun x y => ?_⟩
  rw [protMapOut_eval, hcomp x y]
  simp [andLift, negFn1]

private theorem matRank_andLift_restrictBelow_le {n : ℕ} (f : Assignment n → Bool)
    (u : Assignment n) : matRank (andLift (restrictBelow f u)) ≤ matRank (andLift f) := by
  classical
  rw [klmy21_claim_4_1_rank_eq_spar, klmy21_claim_4_1_rank_eq_spar]
  let fR : Assignment n → ℝ := fun x => bitVal ℝ (f x)
  have hrep : ∀ x : Assignment n, bitVal ℝ (restrictBelow f u x) =
      ∑ S : Finset (Fin n),
        (if S ⊆ oneCoords u then mlCoeff fR S else 0) * mono ℝ S x := by
    intro x
    have hxu : restrictBelow f u x = f (fun i => x i && u i) := rfl
    change fR (fun i => x i && u i) = _
    rw [mlCoeff_eval fR]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hm : mono ℝ S (fun i => x i && u i) =
        if S ⊆ oneCoords u then mono ℝ S x else 0 := by
      rw [mono_eq_ite_subset, mono_eq_ite_subset]
      have hsub : (S ⊆ assignToSet fun i => x i && u i) ↔
          (S ⊆ oneCoords u ∧ S ⊆ assignToSet x) := by
        simp only [Finset.subset_iff, KLMY21MonomialHittingSetLPAndMBS.mem_assignToSet,
          oneCoords, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
        exact ⟨fun h => ⟨fun _ hi => (h hi).2, fun _ hi => (h hi).1⟩,
          fun ⟨h2, h1⟩ _ hi => ⟨h1 hi, h2 hi⟩⟩
      by_cases hU : S ⊆ oneCoords u <;> by_cases hX : S ⊆ assignToSet x
      · simp [hU, hX, hsub.mpr ⟨hU, hX⟩]
      · have hnot : ¬ S ⊆ assignToSet (fun i => x i && u i) := fun h => hX (hsub.mp h).2
        simp [hU, hX, hnot]
      · have hnot : ¬ S ⊆ assignToSet (fun i => x i && u i) := fun h => hU (hsub.mp h).1
        simp [hU, hnot]
      · have hnot : ¬ S ⊆ assignToSet (fun i => x i && u i) := fun h => hU (hsub.mp h).1
        simp [hU, hnot]
    rw [hm]
    by_cases hU : S ⊆ oneCoords u <;> simp [hU]
  have hc : mlCoeff (fun x => bitVal ℝ (restrictBelow f u x)) =
      fun S => if S ⊆ oneCoords u then mlCoeff fR S else 0 := (mlCoeff_unique hrep).symm
  have hsub : mlSupport (fun x => bitVal ℝ (restrictBelow f u x)) ⊆ mlSupport fR := by
    intro S hS
    rw [KLMY21MonomialHittingSetLPAndMBS.mem_mlSupport, hc] at hS
    rw [KLMY21MonomialHittingSetLPAndMBS.mem_mlSupport]
    by_cases hU : S ⊆ oneCoords u
    · simpa [hU] using hS
    · simp [hU] at hS
  exact Finset.card_le_card hsub

private theorem matRank_andLift_restrictAbove_le {n : ℕ} (f : Assignment n → Bool)
    (d : Assignment n) : matRank (andLift (restrictAbove f d)) ≤ matRank (andLift f) := by
  classical
  rw [klmy21_claim_4_1_rank_eq_spar, klmy21_claim_4_1_rank_eq_spar]
  let fR : Assignment n → ℝ := fun x => bitVal ℝ (f x)
  let c : Finset (Fin n) → ℝ := fun T =>
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S \ oneCoords d = T), mlCoeff fR S
  have hrep : ∀ x : Assignment n, bitVal ℝ (restrictAbove f d x) =
      ∑ T : Finset (Fin n), c T * mono ℝ T x := by
    intro x
    change fR (fun i => x i || d i) = _
    rw [mlCoeff_eval fR]
    have hm : ∀ S : Finset (Fin n), mono ℝ S (fun i => x i || d i) = mono ℝ (S \ oneCoords d) x := by
      intro S
      rw [mono_eq_ite_subset, mono_eq_ite_subset]
      have hiff : S ⊆ assignToSet (fun i => x i || d i) ↔ S \ oneCoords d ⊆ assignToSet x := by
        simp only [Finset.subset_iff, KLMY21MonomialHittingSetLPAndMBS.mem_assignToSet,
          oneCoords, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true]
        constructor
        · intro h i ⟨hiS, hid⟩
          rcases h hiS with hx | hd
          · exact hx
          · exact absurd hd hid
        · intro h i hiS
          by_cases hd : d i = true
          · exact Or.inr hd
          · exact Or.inl (h ⟨hiS, hd⟩)
      by_cases h : S ⊆ assignToSet (fun i => x i || d i)
      · simp [h, hiff.mp h]
      · have hnot : ¬ S \ oneCoords d ⊆ assignToSet x := fun h' => h (hiff.mpr h')
        simp [h, hnot]
    simp_rw [hm]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin n) => S \ oneCoords d)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun T _ => ?_
    dsimp only [c]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]
  have hc : mlCoeff (fun x => bitVal ℝ (restrictAbove f d x)) = c := (mlCoeff_unique hrep).symm
  have hsub : mlSupport (fun x => bitVal ℝ (restrictAbove f d x)) ⊆
      (mlSupport fR).image (fun S => S \ oneCoords d) := by
    intro T hT
    rw [KLMY21MonomialHittingSetLPAndMBS.mem_mlSupport, hc] at hT
    have hex : ∃ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S \ oneCoords d = T),
        mlCoeff fR S ≠ 0 := by
      by_contra hnone; push Not at hnone
      exact hT (Finset.sum_eq_zero hnone)
    obtain ⟨S, hSf, hSnz⟩ := hex
    exact Finset.mem_image.mpr ⟨S, (KLMY21MonomialHittingSetLPAndMBS.mem_mlSupport _ _).mpr hSnz,
      (Finset.mem_filter.mp hSf).2⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private theorem mlCoeff_empty_eq {n : ℕ} (fR : Assignment n → ℝ) :
    mlCoeff fR ∅ = fR (vecZero n) := by
  dsimp only [mlCoeff]
  rw [Finset.powerset_empty, Finset.sum_singleton]
  simp only [Finset.card_empty, Nat.sub_self, pow_zero, one_mul]
  exact congrArg fR (by funext i; simp [setToAssign, vecZero])

private theorem matRank_andLift_negFn1_of_true_at_zero {n : ℕ} (f : Assignment n → Bool)
    (hf0 : f (vecZero n) = true) :
    matRank (andLift (negFn1 f)) = matRank (andLift f) - 1 ∧
    matRank (andLift (negFn1 f)) ≤ matRank (andLift f) := by
  classical
  rw [klmy21_claim_4_1_rank_eq_spar, klmy21_claim_4_1_rank_eq_spar]
  let fR : Assignment n → ℝ := fun x => bitVal ℝ (f x)
  have hfR0 : mlCoeff fR ∅ = 1 := by rw [mlCoeff_empty_eq]; simp [fR, hf0, bitVal]
  have hrep : ∀ x : Assignment n, bitVal ℝ (negFn1 f x) =
      ∑ S : Finset (Fin n), (if S = ∅ then (0 : ℝ) else -mlCoeff fR S) * mono ℝ S x := by
    intro x
    have hneg : bitVal ℝ (negFn1 f x) = 1 - fR x := by
      dsimp only [fR, negFn1]; cases f x <;> norm_num [bitVal]
    rw [hneg, mlCoeff_eval fR x, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
    have hm0 : mono ℝ (∅ : Finset (Fin n)) x = 1 := by simp [mono]
    simp only [↓reduceIte, zero_mul, zero_add, hfR0, hm0, mul_one]
    have hsum_neg : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
        (if S = ∅ then (0 : ℝ) else -mlCoeff fR S) * mono ℝ S x =
        - ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), mlCoeff fR S * mono ℝ S x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
      simp [hne]
    rw [hsum_neg]
    ring
  have hc : mlCoeff (fun x => bitVal ℝ (negFn1 f x)) =
      fun S => if S = ∅ then (0 : ℝ) else -mlCoeff fR S := (mlCoeff_unique hrep).symm
  have hsupp : mlSupport (fun x => bitVal ℝ (negFn1 f x)) = (mlSupport fR).erase ∅ := by
    ext S
    rw [Finset.mem_erase, KLMY21MonomialHittingSetLPAndMBS.mem_mlSupport,
      KLMY21MonomialHittingSetLPAndMBS.mem_mlSupport, hc]
    by_cases hS : S = ∅
    · simp [hS]
    · simp [hS]
  have hem : ∅ ∈ mlSupport fR := by
    rw [KLMY21MonomialHittingSetLPAndMBS.mem_mlSupport, hfR0]; norm_num
  dsimp only [spar]
  rw [hsupp, Finset.card_erase_of_mem hem]
  exact ⟨rfl, Nat.sub_le _ 1⟩

private theorem zeroCoords_card_le_log2_rank_add_one {n : ℕ} {f : Assignment n → Bool}
    {u : Assignment n} (hu : IsMaxTerm f u) :
    (zeroCoords u).card ≤ Nat.log 2 (matRank (andLift f) + 1) := by
  classical
  let g := restrictAbove f u
  let gR : Assignment n → ℝ := fun x => bitVal ℝ (g x)
  have hmono_mem : ∀ T ∈ (zeroCoords u).powerset.erase ∅, T ∈ mlSupport gR := by
    intro T hT
    obtain ⟨hTne, hTsub⟩ := Finset.mem_erase.mp hT
    have hTzu : T ⊆ zeroCoords u := Finset.mem_powerset.mp hTsub
    have hg0 : g (setToAssign ∅) = f u := by
      have heq : (fun i => setToAssign (∅ : Finset (Fin n)) i || u i) = u := by
        funext i; simp [setToAssign]
      dsimp only [g, restrictAbove]; rw [heq]
    have hg_nonempty : ∀ R ∈ T.powerset, R ≠ ∅ → g (setToAssign R) = f (allOnes n) := by
      intro R hR hRne
      have hRT : R ⊆ T := Finset.mem_powerset.mp hR
      obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hRne
      have hi₀u : u i₀ = false := (Finset.mem_filter.mp (hTzu (hRT hi₀))).2
      have hlt : ltAssign u (fun i => setToAssign R i || u i) := by
        refine ⟨fun i hi => by simp [hi], fun heq => ?_⟩
        have := congrFun heq i₀
        simp [setToAssign, hi₀, hi₀u] at this
      exact hu.2.2 _ hlt
    rw [KLMY21MonomialHittingSetLPAndMBS.mem_mlSupport]
    dsimp only [mlCoeff]
    have h0mem : (∅ : Finset (Fin n)) ∈ T.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
    rw [← Finset.add_sum_erase T.powerset _ h0mem]
    simp only [Finset.card_empty, Nat.sub_zero, hg0]
    cases hfu : f u
    · have hf1 : f (allOnes n) = true := by
        cases h : f (allOnes n)
        · exact absurd (hfu.trans h.symm) hu.2.1
        · rfl
      have hsum_eq : ∑ R ∈ T.powerset.erase ∅, (-1 : ℝ) ^ (T.card - R.card) * gR (setToAssign R) =
          ∑ R ∈ T.powerset.erase ∅, (-1 : ℝ) ^ (T.card - R.card) := by
        refine Finset.sum_congr rfl fun R hR => ?_
        have hRne := (Finset.mem_erase.mp hR).1
        have hRm := (Finset.mem_erase.mp hR).2
        dsimp only [gR]
        rw [hg_nonempty R hRm hRne, hf1]
        simp [bitVal]
      have hsum_all : (∑ R ∈ T.powerset, (-1 : ℝ) ^ (T.card - R.card)) = 0 := by
        have hc : mlCoeff (fun _ : Assignment n => (1 : ℝ)) T = 0 := by
          rw [mlCoeff_const_eq, ite_eq_right hTne]
        dsimp only [mlCoeff] at hc
        simpa using hc
      rw [← Finset.add_sum_erase T.powerset _ h0mem] at hsum_all
      simp only [Finset.card_empty, Nat.sub_zero] at hsum_all
      rw [hsum_eq, show gR (setToAssign ∅) = 0 by dsimp only [gR]; rw [hg0, hfu]; simp [bitVal]]
      simp only [mul_zero, zero_add]
      intro hzero
      rw [hzero, add_zero] at hsum_all
      have := pow_ne_zero T.card (by norm_num : (-1 : ℝ) ≠ 0)
      exact this hsum_all
    · have hf1 : f (allOnes n) = false := by
        cases h : f (allOnes n)
        · rfl
        · exact absurd (hfu.trans h.symm) hu.2.1
      have hsum0 : ∑ R ∈ T.powerset.erase ∅, (-1 : ℝ) ^ (T.card - R.card) * gR (setToAssign R) = 0 := by
        refine Finset.sum_eq_zero fun R hR => ?_
        have hRne := (Finset.mem_erase.mp hR).1
        have hRm := (Finset.mem_erase.mp hR).2
        dsimp only [gR]
        rw [hg_nonempty R hRm hRne, hf1]
        simp [bitVal]
      rw [hsum0, add_zero, show gR (setToAssign ∅) = 1 by dsimp only [gR]; rw [hg0, hfu]; simp [bitVal]]
      simp [pow_ne_zero]
  have hcard_le : 2 ^ (zeroCoords u).card - 1 ≤ matRank (andLift f) := by
    have h0 : (zeroCoords u).powerset.erase ∅ ⊆ mlSupport gR := hmono_mem
    have hcard := Finset.card_le_card h0
    have hpow : ((zeroCoords u).powerset.erase ∅).card = 2 ^ (zeroCoords u).card - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.empty_subset _)),
        Finset.card_powerset]
    rw [hpow] at hcard
    have hrank_g : spar gR ≤ matRank (andLift f) := by
      have h1 : spar gR = matRank (andLift g) := (klmy21_claim_4_1_rank_eq_spar g).symm
      rw [h1]
      exact matRank_andLift_restrictAbove_le f u
    exact hcard.trans hrank_g
  have hpow_le : 2 ^ (zeroCoords u).card ≤ matRank (andLift f) + 1 := by
    have hpos : 1 ≤ 2 ^ (zeroCoords u).card := Nat.one_le_two_pow
    omega
  exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hpow_le

private theorem card_subsets_card_le (n ℓ : ℕ) :
    (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ ℓ).card ≤ (n + 1) ^ ℓ := by
  classical
  let A := Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ ℓ
  let enc : A → (Fin ℓ → Option (Fin n)) := fun ⟨S, hS⟩ i =>
    if hi : i.val < S.card then
      some (S.orderEmbOfFin rfl ⟨i.val, Nat.lt_of_lt_of_le hi (le_refl _)⟩)
    else none
  have hinj : Function.Injective enc := by
    rintro ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ heq
    have hS₁le : S₁.card ≤ ℓ := (Finset.mem_filter.mp hS₁).2
    have hS₂le : S₂.card ≤ ℓ := (Finset.mem_filter.mp hS₂).2
    have hmem : ∀ x : Fin n, x ∈ S₁ ↔ x ∈ S₂ := by
      intro x
      have himg : ∀ (S : Finset (Fin n)) (hSle : S.card ≤ ℓ) (y : Fin n),
          y ∈ S ↔ ∃ i : Fin ℓ, enc ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSle⟩⟩ i = some y := by
        intro S hSle y
        have hSimg : Finset.univ.image (S.orderEmbOfFin rfl) = S := by
          apply Finset.eq_of_subset_of_card_le
          · intro z hz
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
            exact Finset.orderEmbOfFin_mem S rfl k
          · rw [Finset.card_image_of_injective _ (S.orderEmbOfFin rfl).injective,
              Finset.card_univ, Fintype.card_fin]
        constructor
        · intro hy
          rw [← hSimg] at hy
          obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hy
          refine ⟨⟨k.val, Nat.lt_of_lt_of_le k.isLt hSle⟩, ?_⟩
          dsimp only [enc]
          simp only [k.isLt, ↓reduceDIte]
          exact congrArg some hk
        · rintro ⟨i, hi⟩
          dsimp only [enc] at hi
          by_cases hic : i.val < S.card
          · simp only [hic, ↓reduceDIte, Option.some.injEq] at hi
            rw [← hi]
            exact Finset.orderEmbOfFin_mem S rfl ⟨i.val, hic⟩
          · simp [hic] at hi
      rw [himg S₁ hS₁le x, himg S₂ hS₂le x, heq]
    exact Subtype.ext (Finset.ext hmem)
  have hle := Fintype.card_le_of_injective enc hinj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin] at hle
  exact hle

private theorem zeroCoords_injective (n : ℕ) : Function.Injective (@zeroCoords n) := by
  intro u₁ u₂ heq
  funext i
  have hiff : u₁ i = false ↔ u₂ i = false := by
    have hm := congrArg (fun S => i ∈ S) heq
    simpa [zeroCoords] using hm
  cases h1 : u₁ i <;> cases h2 : u₂ i
  · rfl
  · exact absurd (hiff.mp h1) (by simp [h2])
  · exact absurd (hiff.mpr h2) (by simp [h1])
  · rfl

private theorem oneCoords_injective (n : ℕ) : Function.Injective (@oneCoords n) := by
  intro d₁ d₂ heq
  funext i
  have hiff : d₁ i = true ↔ d₂ i = true := by
    have hm := congrArg (fun S => i ∈ S) heq
    simpa [oneCoords] using hm
  cases h1 : d₁ i <;> cases h2 : d₂ i
  · rfl
  · exact absurd (hiff.mpr h2) (by simp [h1])
  · exact absurd (hiff.mp h1) (by simp [h2])
  · rfl

private theorem oneCoords_mem_mlSupport_of_isMinTerm {n : ℕ} {f : Assignment n → Bool}
    (hf0 : f (vecZero n) = false) {d : Assignment n} (hd : IsMinTerm f d) :
    oneCoords d ∈ mlSupport (fun x => bitVal ℝ (f x)) := by
  rw [KLMY21MonomialHittingSetLPAndMBS.mem_mlSupport]
  dsimp only [mlCoeff]
  have hself : oneCoords d ∈ (oneCoords d).powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
  rw [Finset.sum_eq_single (oneCoords d)]
  · have hsd : setToAssign (oneCoords d) = d := by
      funext i; cases hdi : d i <;> simp [setToAssign, oneCoords, hdi]
    have hfd : f d = true := by
      cases h : f d
      · exact absurd (h.trans hf0.symm) hd.2.1
      · rfl
    simp [hsd, hfd, bitVal]
  · intro T hTm hTne
    have hTsub : T ⊆ oneCoords d := Finset.mem_powerset.mp hTm
    have hlt : ltAssign (setToAssign T) d := by
      refine ⟨fun i hi => by
        have := hTsub (by simpa [setToAssign, oneCoords] using hi)
        exact (Finset.mem_filter.mp this).2, fun heq => hTne ?_⟩
      ext i
      rw [← heq]
      simp [oneCoords, setToAssign]
    rw [hd.2.2 _ hlt, hf0]
    simp [bitVal]
  · intro h; exact absurd hself h

/-- **Lin–Zhang '17 Bound 1 (`lz17_and_bound1_maxTerm`, repaired `[LZ17-E3]`):**
Whenever `f (allOnes n) = !b`, covering every max term `u` of `f` (`f|_{≼ u}`) by a `b`-cover
of size `≤ M` lifts via `(n + 1)^ℓ · 3^ℓ` (with `ℓ = Nat.log 2 (r + 1)`) to a `b`-cover of
`andLift f` of size `≤ (3 * (n + 1)) ^ ℓ * M`. -/
theorem lz17_and_bound1_maxTerm {n : ℕ} (f : Assignment n → Bool) (b : Bool)
    (htop : f (allOnes n) = !b) (M : ℕ)
    (hsub : ∀ u : Assignment n, IsMaxTerm f u →
      ∃ C : MonoRectCover (andLift (restrictBelow f u)) b, C.size ≤ M) :
    let ℓ := Nat.log 2 (matRank (andLift f) + 1)
    ∃ C : MonoRectCover (andLift f) b, C.size ≤ (3 * (n + 1)) ^ ℓ * M := by
  classical
  intro ℓ
  let maxT := Finset.univ.filter fun u : Assignment n => IsMaxTerm f u
  have hmaxT_card : maxT.card ≤ (n + 1) ^ ℓ := by
    have himg := Finset.card_image_of_injective maxT (zeroCoords_injective n)
    have hsubA : maxT.image zeroCoords ⊆ Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ ℓ := by
      intro S hS
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hS
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        zeroCoords_card_le_log2_rank_add_one (Finset.mem_filter.mp hu).2⟩
    rw [← himg]
    exact (Finset.card_le_card hsubA).trans (card_subsets_card_le n ℓ)
  let liftPatRect (u : Assignment n) (p : zeroCoords u → Fin 3)
      (R : BoolRect (Assignment n) (Assignment n)) : BoolRect (Assignment n) (Assignment n) :=
    { A := fun x => R.A x && decide (∀ i : zeroCoords u, x i.1 = decide (p i == 2))
      B := fun y => R.B y && decide (∀ i : zeroCoords u, y i.1 = decide (p i == 1)) }
  let liftU (u : Assignment n) (Cu : MonoRectCover (andLift (restrictBelow f u)) b) :
      List (BoolRect (Assignment n) (Assignment n)) :=
    (Finset.univ : Finset (zeroCoords u → Fin 3)).toList.flatMap fun p =>
      Cu.rects.map (liftPatRect u p)
  have hliftU_len : ∀ u, IsMaxTerm f u → ∀ Cu : MonoRectCover (andLift (restrictBelow f u)) b,
      (liftU u Cu).length ≤ 3 ^ ℓ * Cu.size := by
    intro u hu Cu
    dsimp only [liftU]
    have hpat_len : (Finset.univ : Finset (zeroCoords u → Fin 3)).toList.length =
        3 ^ (zeroCoords u).card := by
      rw [Finset.length_toList, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    have hmap_len : ∀ p : zeroCoords u → Fin 3, (Cu.rects.map (liftPatRect u p)).length ≤ Cu.size :=
      fun p => by simp [MonoRectCover.size]
    have hflat_le : ∀ (L : List (zeroCoords u → Fin 3)),
        (L.flatMap fun p => Cu.rects.map (liftPatRect u p)).length ≤ L.length * Cu.size := by
      intro L
      induction L with
      | nil => simp
      | cons p ps ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons]
          have h1 := hmap_len p
          calc (Cu.rects.map (liftPatRect u p)).length +
              (ps.flatMap fun p => Cu.rects.map (liftPatRect u p)).length
              ≤ Cu.size + ps.length * Cu.size := Nat.add_le_add h1 ih
            _ = (ps.length + 1) * Cu.size := by ring
    have h3_le : 3 ^ (zeroCoords u).card ≤ 3 ^ ℓ :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 3) (zeroCoords_card_le_log2_rank_add_one hu)
    exact (hflat_le _).trans (by rw [hpat_len]; exact Nat.mul_le_mul_right _ h3_le)
  let rectListOfU (u : Assignment n) : List (BoolRect (Assignment n) (Assignment n)) :=
    if hu : IsMaxTerm f u then liftU u (Classical.choose (hsub u hu)) else []
  have hrectListOfU_len : ∀ u ∈ maxT, (rectListOfU u).length ≤ 3 ^ ℓ * M := by
    intro u huM
    have hu : IsMaxTerm f u := (Finset.mem_filter.mp huM).2
    dsimp only [rectListOfU]
    split_ifs
    have hCu := Classical.choose_spec (hsub u hu)
    exact (hliftU_len u hu _).trans (Nat.mul_le_mul_left _ hCu)
  let rects := maxT.toList.flatMap rectListOfU
  have hrects_len : rects.length ≤ (3 * (n + 1)) ^ ℓ * M := by
    have hflat : ∀ (L : List (Assignment n)), (∀ u ∈ L, (rectListOfU u).length ≤ 3 ^ ℓ * M) →
        (L.flatMap rectListOfU).length ≤ L.length * (3 ^ ℓ * M) := by
      intro L hL
      induction L with
      | nil => simp
      | cons u us ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons]
          have h1 := hL u (List.mem_cons_self ..)
          have h2 := ih fun v hv => hL v (List.mem_cons_of_mem _ hv)
          calc (rectListOfU u).length + (us.flatMap rectListOfU).length
              ≤ 3 ^ ℓ * M + us.length * (3 ^ ℓ * M) := Nat.add_le_add h1 h2
            _ = (us.length + 1) * (3 ^ ℓ * M) := by ring
    have hflat_maxT := hflat maxT.toList fun u hu => hrectListOfU_len u (Finset.mem_toList.mp hu)
    rw [Finset.length_toList] at hflat_maxT
    calc rects.length ≤ maxT.card * (3 ^ ℓ * M) := hflat_maxT
      _ ≤ (n + 1) ^ ℓ * (3 ^ ℓ * M) := Nat.mul_le_mul_right _ hmaxT_card
      _ = (3 * (n + 1)) ^ ℓ * M := by rw [← mul_assoc, ← mul_pow, mul_comm (n + 1) 3]
  have hmono : ∀ R ∈ rects, ∀ x y : Assignment n, (R.A x && R.B y) = true → andLift f x y = b := by
    intro R hR x y hxy
    rw [List.mem_flatMap] at hR
    obtain ⟨u, huL, hRu⟩ := hR
    have hu : IsMaxTerm f u := (Finset.mem_filter.mp (Finset.mem_toList.mp huL)).2
    dsimp only [rectListOfU] at hRu
    split_ifs at hRu
    dsimp only [liftU] at hRu
    rw [List.mem_flatMap] at hRu
    obtain ⟨p, _, hRp⟩ := hRu
    rw [List.mem_map] at hRp
    obtain ⟨R₀, hR₀, rfl⟩ := hRp
    have hxA : R₀.A x = true := by
      have h1 := (Bool.and_eq_true _ _ |>.mp hxy).1
      exact (Bool.and_eq_true _ _ |>.mp h1).1
    have hyB : R₀.B y = true := by
      have h2 := (Bool.and_eq_true _ _ |>.mp hxy).2
      exact (Bool.and_eq_true _ _ |>.mp h2).1
    have hxP : ∀ i : zeroCoords u, x i.1 = decide (p i == 2) := by
      have h1 := (Bool.and_eq_true _ _ |>.mp hxy).1
      exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h1).2
    have hyP : ∀ i : zeroCoords u, y i.1 = decide (p i == 1) := by
      have h2 := (Bool.and_eq_true _ _ |>.mp hxy).2
      exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h2).2
    have hR₀val : andLift (restrictBelow f u) x y = b :=
      (Classical.choose (hsub u hu)).mono R₀ hR₀ x y (Bool.and_eq_true _ _ |>.mpr ⟨hxA, hyB⟩)
    have hassign : assignAnd x y = (fun j => assignAnd x y j && u j) := by
      funext j
      cases huj : u j
      · have hjz : j ∈ zeroCoords u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huj⟩
        have hx0 := hxP ⟨j, hjz⟩
        have hy0 := hyP ⟨j, hjz⟩
        dsimp only [assignAnd]
        rw [hx0, hy0]
        match hp : p ⟨j, hjz⟩ with
        | ⟨0, _⟩ => simp [hp]
        | ⟨1, _⟩ => simp [hp]
        | ⟨2, _⟩ => simp [hp]
      · simp [assignAnd, huj]
    dsimp only [andLift]
    rw [hassign]
    exact hR₀val
  have hcov : ∀ x y : Assignment n, andLift f x y = b → ∃ R ∈ rects, (R.A x && R.B y) = true := by
    intro x y hxyb
    have hxyn : f (assignAnd x y) ≠ f (allOnes n) := by
      change andLift f x y ≠ f (allOnes n)
      rw [hxyb, htop]
      cases b <;> decide
    obtain ⟨u, hle, hu⟩ := exists_isMaxTerm_ge hxyn
    have huL : u ∈ maxT.toList :=
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
    let Cu := Classical.choose (hsub u hu)
    have hsubEq : (fun j => assignAnd x y j && u j) = assignAnd x y := by
      funext j
      cases hxj : assignAnd x y j
      · simp
      · simp [hle j hxj]
    have hCub : andLift (restrictBelow f u) x y = b := by
      dsimp only [andLift, restrictBelow]
      rw [hsubEq]
      exact hxyb
    obtain ⟨R₀, hR₀, hR₀mem⟩ := Cu.covers x y hCub
    let p : zeroCoords u → Fin 3 := fun i =>
      if x i.1 then 2 else if y i.1 then 1 else 0
    have hnot_both : ∀ i : zeroCoords u, ¬ (x i.1 = true ∧ y i.1 = true) := by
      rintro ⟨j, hj⟩ ⟨hxj, hyj⟩
      have huj : u j = false := (Finset.mem_filter.mp hj).2
      have hand : assignAnd x y j = true := by simp [assignAnd, hxj, hyj]
      have hut := hle j hand
      rw [huj] at hut
      exact Bool.noConfusion hut
    refine ⟨liftPatRect u p R₀, List.mem_flatMap.mpr ⟨u, huL, ?_⟩, ?_⟩
    · dsimp only [rectListOfU]
      split_ifs
      dsimp only [liftU]
      exact List.mem_flatMap.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_univ _),
        List.mem_map.mpr ⟨R₀, hR₀, rfl⟩⟩
    · have hAx : R₀.A x = true := (Bool.and_eq_true _ _ |>.mp hR₀mem).1
      have hBy : R₀.B y = true := (Bool.and_eq_true _ _ |>.mp hR₀mem).2
      have hx_ok : decide (∀ i : zeroCoords u, x i.1 = decide (p i == 2)) = true := by
        apply decide_eq_true
        intro i
        dsimp only [p]
        by_cases hxi : x i.1 = true <;> by_cases hyi : y i.1 = true
        · exact absurd ⟨hxi, hyi⟩ (hnot_both i)
        · simp [hxi]
        · have hxf : x i.1 = false := Bool.eq_false_iff.mpr hxi
          simp [hxf, hyi]
        · have hxf : x i.1 = false := Bool.eq_false_iff.mpr hxi
          have hyf : y i.1 = false := Bool.eq_false_iff.mpr hyi
          simp [hxf, hyf]
      have hy_ok : decide (∀ i : zeroCoords u, y i.1 = decide (p i == 1)) = true := by
        apply decide_eq_true
        intro i
        dsimp only [p]
        by_cases hxi : x i.1 = true <;> by_cases hyi : y i.1 = true
        · exact absurd ⟨hxi, hyi⟩ (hnot_both i)
        · have hyf : y i.1 = false := Bool.eq_false_iff.mpr hyi
          simp [hxi, hyf]
        · simp [hxi, hyi]
        · have hxf : x i.1 = false := Bool.eq_false_iff.mpr hxi
          have hyf : y i.1 = false := Bool.eq_false_iff.mpr hyi
          simp [hxf, hyf]
      dsimp only [liftPatRect]
      exact Bool.and_eq_true _ _ |>.mpr
        ⟨Bool.and_eq_true _ _ |>.mpr ⟨hAx, hx_ok⟩, Bool.and_eq_true _ _ |>.mpr ⟨hBy, hy_ok⟩⟩
  exact ⟨{ rects := rects, mono := hmono, covers := hcov }, hrects_len⟩

/-- **Lin–Zhang '17 Bound 2 (`lz17_and_bound2_minTerm`):**
If `f(0^n) = false` and every min term `d` of `f` admits a `false`-cover of
`andLift (negFn1 (restrictAbove f d))` of size `≤ M`, then `andLift f` admits a `true`-cover of
size `≤ matRank (andLift f) * M`. -/
theorem lz17_and_bound2_minTerm {n : ℕ} (f : Assignment n → Bool) (hf0 : f (vecZero n) = false)
    (M : ℕ)
    (hsub : ∀ d : Assignment n, IsMinTerm f d →
      ∃ C : MonoRectCover (andLift (negFn1 (restrictAbove f d))) false, C.size ≤ M) :
    ∃ C : MonoRectCover (andLift f) true, C.size ≤ matRank (andLift f) * M := by
  classical
  let minT := Finset.univ.filter fun d : Assignment n => IsMinTerm f d
  have hminT_card : minT.card ≤ matRank (andLift f) := by
    rw [klmy21_claim_4_1_rank_eq_spar]
    have himg := Finset.card_image_of_injective minT (oneCoords_injective n)
    have hsubM : minT.image oneCoords ⊆ mlSupport (fun x => bitVal ℝ (f x)) := by
      intro S hS
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hS
      exact oneCoords_mem_mlSupport_of_isMinTerm hf0 (Finset.mem_filter.mp hd).2
    rw [← himg]
    exact Finset.card_le_card hsubM
  let liftMinRect (d : Assignment n) (R : BoolRect (Assignment n) (Assignment n)) :
      BoolRect (Assignment n) (Assignment n) :=
    { A := fun x => R.A x && decide (∀ i : Fin n, d i = true → x i = true)
      B := fun y => R.B y && decide (∀ i : Fin n, d i = true → y i = true) }
  let rectListOfD (d : Assignment n) : List (BoolRect (Assignment n) (Assignment n)) :=
    if hd : IsMinTerm f d then (Classical.choose (hsub d hd)).rects.map (liftMinRect d) else []
  have hrectListOfD_len : ∀ d ∈ minT, (rectListOfD d).length ≤ M := by
    intro d hdM
    have hd : IsMinTerm f d := (Finset.mem_filter.mp hdM).2
    dsimp only [rectListOfD]
    split_ifs
    rw [List.length_map]
    exact Classical.choose_spec (hsub d hd)
  let rects := minT.toList.flatMap rectListOfD
  have hrects_len : rects.length ≤ matRank (andLift f) * M := by
    have hflat : ∀ (L : List (Assignment n)), (∀ d ∈ L, (rectListOfD d).length ≤ M) →
        (L.flatMap rectListOfD).length ≤ L.length * M := by
      intro L hL
      induction L with
      | nil => simp
      | cons d ds ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons]
          have h1 := hL d (List.mem_cons_self ..)
          have h2 := ih fun e he => hL e (List.mem_cons_of_mem _ he)
          calc (rectListOfD d).length + (ds.flatMap rectListOfD).length
              ≤ M + ds.length * M := Nat.add_le_add h1 h2
            _ = (ds.length + 1) * M := by ring
    have hflat_minT := hflat minT.toList fun d hd => hrectListOfD_len d (Finset.mem_toList.mp hd)
    rw [Finset.length_toList] at hflat_minT
    exact hflat_minT.trans (Nat.mul_le_mul_right _ hminT_card)
  have hmono : ∀ R ∈ rects, ∀ x y : Assignment n, (R.A x && R.B y) = true → andLift f x y = true := by
    intro R hR x y hxy
    rw [List.mem_flatMap] at hR
    obtain ⟨d, hdL, hRd⟩ := hR
    have hd : IsMinTerm f d := (Finset.mem_filter.mp (Finset.mem_toList.mp hdL)).2
    dsimp only [rectListOfD] at hRd
    split_ifs at hRd
    rw [List.mem_map] at hRd
    obtain ⟨R₀, hR₀, rfl⟩ := hRd
    have hAx : R₀.A x = true := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hxy).1).1
    have hx_d : ∀ i : Fin n, d i = true → x i = true :=
      of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hxy).1).2
    have hBy : R₀.B y = true := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hxy).2).1
    have hy_d : ∀ i : Fin n, d i = true → y i = true :=
      of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hxy).2).2
    have hR₀f : andLift (negFn1 (restrictAbove f d)) x y = false :=
      (Classical.choose (hsub d hd)).mono R₀ hR₀ x y (Bool.and_eq_true _ _ |>.mpr ⟨hAx, hBy⟩)
    have hsubEq : (fun i => assignAnd x y i || d i) = assignAnd x y := by
      funext i
      cases hdi : d i
      · simp
      · simp [assignAnd, hx_d i hdi, hy_d i hdi]
    dsimp only [andLift, negFn1, restrictAbove] at hR₀f
    rw [hsubEq] at hR₀f
    dsimp only [andLift]
    cases hfxy : f (assignAnd x y)
    · simp [hfxy] at hR₀f
    · rfl
  have hcov : ∀ x y : Assignment n, andLift f x y = true → ∃ R ∈ rects, (R.A x && R.B y) = true := by
    intro x y hfxy
    have hne : f (assignAnd x y) ≠ f (vecZero n) := by
      change andLift f x y ≠ f (vecZero n)
      rw [hfxy, hf0]; decide
    obtain ⟨d, hle, hd⟩ := exists_isMinTerm_le hne
    have hdL : d ∈ minT.toList :=
      Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
    let Cd := Classical.choose (hsub d hd)
    have hsubEq : (fun i => assignAnd x y i || d i) = assignAnd x y := by
      funext i
      cases hdi : d i
      · simp
      · have hand : assignAnd x y i = true := hle i hdi
        simp [hand]
    have hCd0 : andLift (negFn1 (restrictAbove f d)) x y = false := by
      dsimp only [andLift, negFn1, restrictAbove]
      rw [hsubEq]
      have hfx : f (assignAnd x y) = true := hfxy
      rw [hfx]; rfl
    obtain ⟨R₀, hR₀, hR₀mem⟩ := Cd.covers x y hCd0
    have hx_d : ∀ i : Fin n, d i = true → x i = true := fun i hdi =>
      (Bool.and_eq_true _ _ |>.mp (hle i hdi)).1
    have hy_d : ∀ i : Fin n, d i = true → y i = true := fun i hdi =>
      (Bool.and_eq_true _ _ |>.mp (hle i hdi)).2
    refine ⟨liftMinRect d R₀, List.mem_flatMap.mpr ⟨d, hdL, ?_⟩, ?_⟩
    · dsimp only [rectListOfD]
      split_ifs
      exact List.mem_map.mpr ⟨R₀, hR₀, rfl⟩
    · dsimp only [liftMinRect]
      have hAx : R₀.A x = true := (Bool.and_eq_true _ _ |>.mp hR₀mem).1
      have hBy : R₀.B y = true := (Bool.and_eq_true _ _ |>.mp hR₀mem).2
      exact Bool.and_eq_true _ _ |>.mpr
        ⟨Bool.and_eq_true _ _ |>.mpr ⟨hAx, decide_eq_true hx_d⟩,
         Bool.and_eq_true _ _ |>.mpr ⟨hBy, decide_eq_true hy_d⟩⟩
  exact ⟨{ rects := rects, mono := hmono, covers := hcov }, hrects_len⟩

/-- **Lin–Zhang '17 Bound 3 (`lz17_and_bound3_cc`):**
Converting a `b`-monochromatic cover of `andLift f` of size `≤ 2 ^ c` via `Theorem 11` bounds
deterministic communication complexity by `(c + 2) * (Nat.clog 2 (matRank (andLift f)) + 1)` and
produces a complementary `(!b)`-cover of exponent at most that cost. -/
theorem lz17_and_bound3_cc {n : ℕ} (f : Assignment n → Bool) (b : Bool) (c : ℕ)
    (hcov : ∃ C : MonoRectCover (andLift f) b, C.size ≤ 2 ^ c) :
    let cost := (c + 2) * (Nat.clog 2 (matRank (andLift f)) + 1)
    HasCCCost (andLift f) cost ∧
    ∃ C' : MonoRectCover (andLift f) (!b), C'.size ≤ 2 ^ cost := by
  intro cost
  obtain ⟨C, hC⟩ := hcov
  have hclog : Nat.clog 2 C.size ≤ c := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hC
  have h11 := lz17_theorem11_cc_le_clog_cover_mul_clog_rank (andLift f) b C
  have hcc : HasCCCost (andLift f) cost :=
    hasCCCost_mono h11 (Nat.mul_le_mul_right _ (by omega))
  exact ⟨hcc, hasCCCost_to_monoRectCover (!b) hcc⟩

end ANDBounds

/-! ## Section 4: Repaired `Theorem 3` (`[LZ17-E3]`) & Unconditional `KLMY '21` Dominance -/

section Theorem3AndKLMY

private theorem clog2_mono {a b : ℕ} (h : a ≤ b) : Nat.clog 2 a ≤ Nat.clog 2 b :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (h.trans (Nat.le_pow_clog (by decide : 1 < 2) b))

private theorem hasCCCost_const_andLift {n : ℕ} (f : Assignment n → Bool) (b : Bool)
    (hconst : ∀ x : Assignment n, f x = b) : HasCCCost (andLift f) 0 :=
  ⟨.leaf b, Nat.le_refl 0, fun x y => by simp [DetCommProtocol.eval, andLift, hconst]⟩

private theorem monoRectCover_false_of_const_false {n : ℕ} (f : Assignment n → Bool)
    (hconst : ∀ x : Assignment n, f x = false) :
    ∃ C : MonoRectCover (andLift f) false, C.size ≤ 1 :=
  ⟨{ rects := [{ A := fun _ => true, B := fun _ => true }]
     mono := fun _ _ _ _ _ => by dsimp only [andLift]; exact hconst _
     covers := fun _ _ _ => ⟨{ A := fun _ => true, B := fun _ => true },
       List.mem_singleton_self _, rfl⟩ },
   by simp [MonoRectCover.size]⟩

private theorem altNum_eq_zero_of_isMinTerm_alt_le_one {n : ℕ} {f : Assignment n → Bool}
    (_hf0 : f (vecZero n) = false) (halt : altNum f ≤ 1) {d : Assignment n}
    (hd : IsMinTerm f d) : altNum (negFn1 (restrictAbove f d)) = 0 := by
  have h1 : altNum (negFn1 (restrictAbove f d)) ≤ altNumFrom f d := by
    rw [altNum_negFn1]; exact altNum_restrictAbove_le_altNumFrom f d
  have h2 := altNumFrom_add_one_le_altNum_of_isMinTerm hd
  omega

private theorem matRank_negFn1_restrictAbove_le {n : ℕ} (f : Assignment n → Bool)
    (hf0 : f (vecZero n) = false) {d : Assignment n} (hd : IsMinTerm f d) :
    matRank (andLift (negFn1 (restrictAbove f d))) ≤ matRank (andLift f) := by
  have hdz : restrictAbove f d (vecZero n) = true := by
    have heq : (fun i => vecZero n i || d i) = d := by funext i; simp [vecZero]
    dsimp only [restrictAbove]; rw [heq]
    cases h : f d
    · exact absurd (h.trans hf0.symm) hd.2.1
    · rfl
  exact (matRank_andLift_negFn1_of_true_at_zero _ hdz).2.trans (matRank_andLift_restrictAbove_le f d)

private theorem noLogNRec (n R : ℕ) :
    ∀ a : ℕ, ∀ f : Assignment n → Bool,
      f (vecZero n) = false → altNum f ≤ a → matRank (andLift f) ≤ R →
      HasCCCost (andLift f) (if a = 0 then 0 else (Nat.clog 2 R + 3) ^ (a + 1)) := by
  let L := Nat.clog 2 R + 1
  have hL1 : 1 ≤ L := by omega
  intro a
  induction a with
  | zero =>
      intro f hf0 halt _
      have h0 : altNum f = 0 := Nat.le_zero.mp halt
      obtain ⟨b, hb⟩ := (altNum_eq_zero_iff f).mp h0
      exact hasCCCost_const_andLift f b hb
  | succ a ih =>
      intro f hf0 halt hrank
      by_cases ha0 : a = 0
      · subst ha0
        have hb2 : ∃ C : MonoRectCover (andLift f) true, C.size ≤ matRank (andLift f) * 1 := by
          refine lz17_and_bound2_minTerm f hf0 1 fun d hd => ?_
          have hg0 := altNum_eq_zero_of_isMinTerm_alt_le_one hf0 halt hd
          have hgz : negFn1 (restrictAbove f d) (vecZero n) = false := by
            have heq : (fun i => vecZero n i || d i) = d := by funext i; simp [vecZero]
            dsimp only [negFn1, restrictAbove]; rw [heq]
            cases h : f d
            · exact absurd (h.trans hf0.symm) hd.2.1
            · rfl
          obtain ⟨b, hb⟩ := (altNum_eq_zero_iff _).mp hg0
          have hb_false : b = false := by rw [← hb (vecZero n), hgz]
          subst hb_false
          exact monoRectCover_false_of_const_false _ hb
        obtain ⟨C1, hC1⟩ := hb2
        have hC1_pow : C1.size ≤ 2 ^ Nat.clog 2 R := by
          have hr_le : matRank (andLift f) * 1 ≤ R := by simpa using hrank
          exact (hC1.trans hr_le).trans (Nat.le_pow_clog (by decide : 1 < 2) R)
        have hb3 := (lz17_and_bound3_cc f true (Nat.clog 2 R) ⟨C1, hC1_pow⟩).1
        have hL_le : Nat.clog 2 (matRank (andLift f)) + 1 ≤ L := by
          exact Nat.add_le_add_right (clog2_mono hrank) 1
        have hcost_le : (Nat.clog 2 R + 2) * (Nat.clog 2 (matRank (andLift f)) + 1) ≤
            (L + 2) ^ (1 + 1) := by
          rw [show (1 + 1 : ℕ) = 2 by rfl]
          calc (Nat.clog 2 R + 2) * (Nat.clog 2 (matRank (andLift f)) + 1)
              ≤ (L + 1) * L := Nat.mul_le_mul (by omega) hL_le
            _ ≤ (L + 2) ^ 2 := by nlinarith
        exact hasCCCost_mono hb3 (by simpa [L] using hcost_le)
      · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
        let cPrev := (L + 2) ^ (a + 1)
        have hsub : ∀ d : Assignment n, IsMinTerm f d →
            ∃ C : MonoRectCover (andLift (negFn1 (restrictAbove f d))) false, C.size ≤ 2 ^ cPrev := by
          intro d hd
          let g := negFn1 (restrictAbove f d)
          have hgz : g (vecZero n) = false := by
            have heq : (fun i => vecZero n i || d i) = d := by funext i; simp [vecZero]
            dsimp only [g, negFn1, restrictAbove]; rw [heq]
            cases h : f d
            · exact absurd (h.trans hf0.symm) hd.2.1
            · rfl
          have hgalt : altNum g ≤ a := by
            have h1 : altNum g ≤ altNumFrom f d := by
              rw [altNum_negFn1]; exact altNum_restrictAbove_le_altNumFrom f d
            have h2 := altNumFrom_add_one_le_altNum_of_isMinTerm hd
            omega
          have hgrank : matRank (andLift g) ≤ R :=
            (matRank_negFn1_restrictAbove_le f hf0 hd).trans hrank
          have hcc := ih g hgz hgalt hgrank
          simp only [ha0, ↓reduceIte] at hcc
          exact hasCCCost_to_monoRectCover false (by simpa [L, cPrev] using hcc)
        obtain ⟨C1, hC1⟩ := lz17_and_bound2_minTerm f hf0 (2 ^ cPrev) hsub
        have hC1_pow : C1.size ≤ 2 ^ (Nat.clog 2 R + cPrev) := by
          calc C1.size ≤ matRank (andLift f) * 2 ^ cPrev := hC1
            _ ≤ R * 2 ^ cPrev := Nat.mul_le_mul_right _ hrank
            _ ≤ 2 ^ Nat.clog 2 R * 2 ^ cPrev :=
                Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) R)
            _ = 2 ^ (Nat.clog 2 R + cPrev) := (pow_add 2 _ _).symm
        have hb3 := (lz17_and_bound3_cc f true (Nat.clog 2 R + cPrev) ⟨C1, hC1_pow⟩).1
        have hL_le : Nat.clog 2 (matRank (andLift f)) + 1 ≤ L :=
          Nat.add_le_add_right (clog2_mono hrank) 1
        have hpow_sq : (L + 2) ^ 2 ≤ (L + 2) ^ (a + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hcost_le : (Nat.clog 2 R + cPrev + 2) * (Nat.clog 2 (matRank (andLift f)) + 1) ≤
            (L + 2) ^ (a + 1 + 1) := by
          calc (Nat.clog 2 R + cPrev + 2) * (Nat.clog 2 (matRank (andLift f)) + 1)
              ≤ (cPrev + (L + 1)) * L := Nat.mul_le_mul (by omega) hL_le
            _ = (L + 2) ^ (a + 1) * L + (L + 1) * L := by dsimp only [cPrev]; ring
            _ ≤ (L + 2) ^ (a + 1) * L + 2 * (L + 2) ^ 2 := by nlinarith
            _ ≤ (L + 2) ^ (a + 1) * L + 2 * (L + 2) ^ (a + 1) :=
                Nat.add_le_add_left (Nat.mul_le_mul_left 2 hpow_sq) _
            _ = (L + 2) ^ (a + 1 + 1) := by rw [pow_succ]; ring
        have hpos : a + 1 ≠ 0 := Nat.succ_ne_zero a
        exact hasCCCost_mono hb3 (by simpa [L, hpos] using hcost_le)

/-- **Repaired Lin–Zhang '17 `Theorem 3` (`n`-free form, `lz17_theorem3_and_log_rank_n_free`):**
For every Boolean function `f : {0, 1}^n → Bool` with `r = matRank (andLift f)` and alternating
number `a = alt(f)`:
- if `a = 0`, `CC(f_∧) = 0`;
- for all `a`, `CC(f_∧) ≤ (⌈log₂ r⌉ + 3) ^ (a + 1)` unconditionally without any `log n` factor. -/
theorem lz17_theorem3_and_log_rank_n_free {n : ℕ} (f : Assignment n → Bool) :
    let r := matRank (andLift f)
    HasCCCost (andLift f) (if altNum f = 0 then 0 else (Nat.clog 2 r + 3) ^ (altNum f + 1)) := by
  intro r
  cases hf0 : f (vecZero n)
  · exact noLogNRec n r (altNum f) f hf0 (le_refl _) (le_refl _)
  · have hneg0 : negFn1 f (vecZero n) = false := by simp [negFn1, hf0]
    have hnegr : matRank (andLift (negFn1 f)) ≤ r :=
      (matRank_andLift_negFn1_of_true_at_zero f hf0).2
    have hcc := noLogNRec n r (altNum f) (negFn1 f) hneg0
      (by rw [altNum_negFn1]) hnegr
    exact hasCCCost_andLift_of_negFn1 hcc

private theorem withLogNRec (n R : ℕ) :
    ∀ a : ℕ, ∀ f : Assignment n → Bool,
      f (vecZero n) = false → altNum f ≤ a → matRank (andLift f) ≤ R →
      HasCCCost (andLift f)
        (if a = 0 then 0 else (Nat.clog 2 R + 3) ^ ((a + 1) / 2 + 1) * (Nat.clog 2 (3 * (n + 1)) + 1)) := by
  let L := Nat.clog 2 R + 1
  let M := Nat.clog 2 (3 * (n + 1))
  have hL1 : 1 ≤ L := by omega
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
      intro f hf0 halt hrank
      rcases eq_or_ne a 0 with rfl | ha0
      · have h0 : altNum f = 0 := Nat.le_zero.mp halt
        obtain ⟨b, hb⟩ := (altNum_eq_zero_iff f).mp h0
        exact hasCCCost_const_andLift f b hb
      · simp only [ha0, ↓reduceIte]
        rcases eq_or_ne a 1 with rfl | ha1
        · have hno := noLogNRec n R 1 f hf0 halt hrank
          simp only [one_ne_zero, ↓reduceIte] at hno
          have hmul : (Nat.clog 2 R + 3) ^ (1 + 1) ≤
              (Nat.clog 2 R + 3) ^ ((1 + 1) / 2 + 1) * (M + 1) :=
            Nat.le_mul_of_pos_right _ (Nat.succ_pos M)
          exact hasCCCost_mono hno hmul
        · have ha2 : 2 ≤ a := by omega
          have hpar : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
          rcases hpar with heven | hodd
          · let k := a / 2
            have ha_eq : a = 2 * k := by omega
            have hk1 : 1 ≤ k := by omega
            let cPrev := if 2 * k - 2 = 0 then 0 else (L + 2) ^ (((2 * k - 2) + 1) / 2 + 1) * (M + 1)
            have hsub_d : ∀ d : Assignment n, IsMinTerm f d →
                ∃ C : MonoRectCover (andLift (negFn1 (restrictAbove f d))) false,
                  C.size ≤ 2 ^ (L * M + cPrev) := by
              intro d hd
              let g := negFn1 (restrictAbove f d)
              have hgz : g (vecZero n) = false := by
                have heq : (fun i => vecZero n i || d i) = d := by funext i; simp [vecZero]
                dsimp only [g, negFn1, restrictAbove]; rw [heq]
                cases h : f d
                · exact absurd (h.trans hf0.symm) hd.2.1
                · rfl
              have hgalt : altNum g ≤ 2 * k - 1 := by
                have h1 : altNum g ≤ altNumFrom f d := by
                  rw [altNum_negFn1]; exact altNum_restrictAbove_le_altNumFrom f d
                have h2 := altNumFrom_add_one_le_altNum_of_isMinTerm hd
                omega
              have hgrank : matRank (andLift g) ≤ R :=
                (matRank_negFn1_restrictAbove_le f hf0 hd).trans hrank
              by_cases hg_even : altNum g ≤ 2 * k - 2
              · have h2k2_lt : 2 * k - 2 < a := by omega
                have hcc := ih (2 * k - 2) h2k2_lt g hgz hg_even hgrank
                obtain ⟨C0, hC0⟩ := hasCCCost_to_monoRectCover false hcc
                have hpow : C0.size ≤ 2 ^ (L * M + cPrev) := by
                  have hc_eq : (if 2 * k - 2 = 0 then 0 else
                      (Nat.clog 2 R + 3) ^ (((2 * k - 2) + 1) / 2 + 1) *
                        (Nat.clog 2 (3 * (n + 1)) + 1)) = cPrev := rfl
                  rw [hc_eq] at hC0
                  exact hC0.trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_add_left _ _))
                exact ⟨C0, hpow⟩
              · have hg_odd : altNum g = 2 * k - 1 := by omega
                have hg_top : g (allOnes n) = !false := by
                  have hm := altNum_mod_two_eq_endpoints g
                  cases hga : g (allOnes n)
                  · have hpar_g : altNum g % 2 = 0 := hm.mpr (hgz.trans hga.symm)
                    omega
                  · rfl
                have hb1 := lz17_and_bound1_maxTerm g false hg_top (2 ^ cPrev) fun u hu => by
                  let h := restrictBelow g u
                  have hhz : h (vecZero n) = false := by
                    have heq : (fun i => vecZero n i && u i) = vecZero n := by
                      funext i; simp [vecZero]
                    dsimp only [h, restrictBelow]; rw [heq]; exact hgz
                  have hhalt : altNum h ≤ 2 * k - 2 := by
                    have h1 : altNum h ≤ altNumAt g u := altNum_restrictBelow_le_altNumAt g u
                    have h2 := altNumAt_add_one_le_altNum_of_isMaxTerm hu
                    have h2' : altNumAt g u + 1 ≤ 2 * k - 1 := h2.trans_eq hg_odd
                    omega
                  have hhrank : matRank (andLift h) ≤ R :=
                    (matRank_andLift_restrictBelow_le g u).trans hgrank
                  have hcc := ih (2 * k - 2) (by omega) h hhz hhalt hhrank
                  obtain ⟨C0, hC0⟩ := hasCCCost_to_monoRectCover false hcc
                  exact ⟨C0, hC0⟩
                obtain ⟨C0, hC0⟩ := hb1
                have hℓ_le : Nat.log 2 (matRank (andLift g) + 1) ≤ L := by
                  calc Nat.log 2 (matRank (andLift g) + 1)
                      ≤ Nat.log 2 (R + 1) := Nat.log_mono_right (Nat.add_le_add_right hgrank 1)
                    _ ≤ Nat.clog 2 R + 1 := log2_succ_le_clog2_add_one R
                have h3n_pow : 3 * (n + 1) ≤ 2 ^ M := Nat.le_pow_clog (by decide : 1 < 2) _
                have hpow_le : (3 * (n + 1)) ^ Nat.log 2 (matRank (andLift g) + 1) ≤ 2 ^ (L * M) := by
                  calc (3 * (n + 1)) ^ Nat.log 2 (matRank (andLift g) + 1)
                      ≤ (2 ^ M) ^ Nat.log 2 (matRank (andLift g) + 1) := Nat.pow_le_pow_left h3n_pow _
                    _ ≤ (2 ^ M) ^ L := Nat.pow_le_pow_right Nat.one_le_two_pow hℓ_le
                    _ = 2 ^ (M * L) := (pow_mul 2 M L).symm
                    _ = 2 ^ (L * M) := by rw [mul_comm]
                have hC0_pow : C0.size ≤ 2 ^ (L * M + cPrev) := by
                  calc C0.size ≤ (3 * (n + 1)) ^ Nat.log 2 (matRank (andLift g) + 1) * 2 ^ cPrev := hC0
                    _ ≤ 2 ^ (L * M) * 2 ^ cPrev := Nat.mul_le_mul_right _ hpow_le
                    _ = 2 ^ (L * M + cPrev) := (pow_add 2 _ _).symm
                exact ⟨C0, hC0_pow⟩
            obtain ⟨C1, hC1⟩ := lz17_and_bound2_minTerm f hf0 (2 ^ (L * M + cPrev)) hsub_d
            have hC1_pow : C1.size ≤ 2 ^ (Nat.clog 2 R + L * M + cPrev) := by
              calc C1.size ≤ matRank (andLift f) * 2 ^ (L * M + cPrev) := hC1
                _ ≤ R * 2 ^ (L * M + cPrev) := Nat.mul_le_mul_right _ hrank
                _ ≤ 2 ^ Nat.clog 2 R * 2 ^ (L * M + cPrev) :=
                    Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) R)
                _ = 2 ^ (Nat.clog 2 R + L * M + cPrev) := by rw [← pow_add]; ring_nf
            have hb3 := (lz17_and_bound3_cc f true (Nat.clog 2 R + L * M + cPrev) ⟨C1, hC1_pow⟩).1
            have hL_le : Nat.clog 2 (matRank (andLift f)) + 1 ≤ L :=
              Nat.add_le_add_right (clog2_mono hrank) 1
            have ha_div : (a + 1) / 2 + 1 = k + 1 := by omega
            have hcost_le : (Nat.clog 2 R + L * M + cPrev + 2) * (Nat.clog 2 (matRank (andLift f)) + 1) ≤
                (L + 2) ^ (k + 1) * (M + 1) := by
              by_cases hk_eq : k = 1
              · have hc0 : cPrev = 0 := by simp [cPrev, hk_eq]
                have hk1_eq : (L + 2) ^ (k + 1) = (L + 2) ^ 2 := by rw [hk_eq]
                rw [hk1_eq]
                calc (Nat.clog 2 R + L * M + cPrev + 2) * (Nat.clog 2 (matRank (andLift f)) + 1)
                    ≤ (L * M + (L + 1)) * L := by rw [hc0]; exact Nat.mul_le_mul (by omega) hL_le
                  _ = L ^ 2 * M + L * (L + 1) := by ring
                  _ ≤ (L + 2) ^ 2 * (M + 1) := by nlinarith
              · have hk2 : 2 ≤ k := by omega
                have h2k2_ne : 2 * k - 2 ≠ 0 := by omega
                have hdiv2 : (2 * k - 2 + 1) / 2 + 1 = k := by omega
                have hc_eq : cPrev = (L + 2) ^ k * (M + 1) := by
                  dsimp only [cPrev]; split_ifs
                  · contradiction
                  · rw [hdiv2]
                have hpow_sq : (L + 2) ^ 2 ≤ (L + 2) ^ k :=
                  Nat.pow_le_pow_right (by omega) hk2
                have hquad : L ^ 2 * M + L * (L + 1) ≤ (L + 2) ^ 2 * (M + 1) := by nlinarith
                have hrem : L ^ 2 * M + L * (L + 1) ≤ 2 * (L + 2) ^ k * (M + 1) := by
                  calc L ^ 2 * M + L * (L + 1) ≤ (L + 2) ^ 2 * (M + 1) := hquad
                    _ ≤ (L + 2) ^ k * (M + 1) := Nat.mul_le_mul_right _ hpow_sq
                    _ ≤ 2 * (L + 2) ^ k * (M + 1) := by nlinarith
                calc (Nat.clog 2 R + L * M + cPrev + 2) * (Nat.clog 2 (matRank (andLift f)) + 1)
                    ≤ (cPrev + L * M + L + 1) * L := Nat.mul_le_mul (by omega) hL_le
                  _ = (L + 2) ^ k * L * (M + 1) + (L ^ 2 * M + L * (L + 1)) := by rw [hc_eq]; ring
                  _ ≤ (L + 2) ^ k * L * (M + 1) + 2 * (L + 2) ^ k * (M + 1) :=
                      Nat.add_le_add_left hrem _
                  _ = (L + 2) ^ (k + 1) * (M + 1) := by rw [pow_succ]; ring
            exact hasCCCost_mono hb3 (by simpa [L, M, ha_div] using hcost_le)
          · let k := a / 2
            have hk1 : 1 ≤ k := by omega
            have ha_eq : a = 2 * k + 1 := by omega
            have ha_div : (a + 1) / 2 + 1 = k + 2 := by omega
            let cPrev := (L + 2) ^ (k + 1) * (M + 1)
            have hsub_d : ∀ d : Assignment n, IsMinTerm f d →
                ∃ C : MonoRectCover (andLift (negFn1 (restrictAbove f d))) false,
                  C.size ≤ 2 ^ cPrev := by
              intro d hd
              let g := negFn1 (restrictAbove f d)
              have hgz : g (vecZero n) = false := by
                have heq : (fun i => vecZero n i || d i) = d := by funext i; simp [vecZero]
                dsimp only [g, negFn1, restrictAbove]; rw [heq]
                cases h : f d
                · exact absurd (h.trans hf0.symm) hd.2.1
                · rfl
              have hgalt : altNum g ≤ 2 * k := by
                have h1 : altNum g ≤ altNumFrom f d := by
                  rw [altNum_negFn1]; exact altNum_restrictAbove_le_altNumFrom f d
                have h2 := altNumFrom_add_one_le_altNum_of_isMinTerm hd
                omega
              have hgrank : matRank (andLift g) ≤ R :=
                (matRank_negFn1_restrictAbove_le f hf0 hd).trans hrank
              have hcc := ih (2 * k) (by omega) g hgz hgalt hgrank
              have h2k_ne : 2 * k ≠ 0 := by omega
              have h2k_div : (2 * k + 1) / 2 + 1 = k + 1 := by omega
              simp only [h2k_ne, ↓reduceIte, h2k_div] at hcc
              exact hasCCCost_to_monoRectCover false (by simpa [L, M, cPrev] using hcc)
            obtain ⟨C1, hC1⟩ := lz17_and_bound2_minTerm f hf0 (2 ^ cPrev) hsub_d
            have hC1_pow : C1.size ≤ 2 ^ (Nat.clog 2 R + cPrev) := by
              calc C1.size ≤ matRank (andLift f) * 2 ^ cPrev := hC1
                _ ≤ R * 2 ^ cPrev := Nat.mul_le_mul_right _ hrank
                _ ≤ 2 ^ Nat.clog 2 R * 2 ^ cPrev :=
                    Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) R)
                _ = 2 ^ (Nat.clog 2 R + cPrev) := (pow_add 2 _ _).symm
            have hb3 := (lz17_and_bound3_cc f true (Nat.clog 2 R + cPrev) ⟨C1, hC1_pow⟩).1
            have hL_le : Nat.clog 2 (matRank (andLift f)) + 1 ≤ L :=
              Nat.add_le_add_right (clog2_mono hrank) 1
            have hpow_sq : (L + 2) ^ 2 ≤ (L + 2) ^ (k + 1) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            have hrem : L * (L + 1) ≤ 2 * (L + 2) ^ (k + 1) * (M + 1) := by
              calc L * (L + 1) ≤ (L + 2) ^ 2 := by nlinarith
                _ ≤ (L + 2) ^ (k + 1) := hpow_sq
                _ ≤ (L + 2) ^ (k + 1) * (M + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos M)
                _ ≤ 2 * (L + 2) ^ (k + 1) * (M + 1) := by nlinarith
            have hcost_le : (Nat.clog 2 R + cPrev + 2) * (Nat.clog 2 (matRank (andLift f)) + 1) ≤
                (L + 2) ^ (k + 2) * (M + 1) := by
              calc (Nat.clog 2 R + cPrev + 2) * (Nat.clog 2 (matRank (andLift f)) + 1)
                  ≤ (cPrev + (L + 1)) * L := Nat.mul_le_mul (by omega) hL_le
                _ = (L + 2) ^ (k + 1) * L * (M + 1) + L * (L + 1) := by dsimp only [cPrev]; ring
                _ ≤ (L + 2) ^ (k + 1) * L * (M + 1) + 2 * (L + 2) ^ (k + 1) * (M + 1) :=
                    Nat.add_le_add_left hrem _
                _ = (L + 2) ^ (k + 2) * (M + 1) := by rw [pow_succ]; ring
            exact hasCCCost_mono hb3 (by simpa [L, M, ha_div] using hcost_le)

/-- **Repaired Lin–Zhang '17 `Theorem 3` (`with-log-n` form, `lz17_theorem3_and_log_rank_with_log_n`):**
For every Boolean function `f : {0, 1}^n → Bool` with `r = matRank (andLift f)` and alternating
number `a = alt(f)`:
- `CC(f_∧) ≤ (⌈log₂ r⌉ + 3) ^ (⌈a/2⌉ + 1) * (⌈log₂(3(n + 1))⌉ + 1)` unconditionally;
- for all `n ≥ 2`, `3 * (n + 1) ≤ n ^ 4` yields `CC(f_∧) ≤ (⌈log₂ r⌉ + 3) ^ (⌈a/2⌉ + 1) * (4 ⌈log₂ n⌉ + 1)`. -/
theorem lz17_theorem3_and_log_rank_with_log_n {n : ℕ} (f : Assignment n → Bool) :
    let r := matRank (andLift f)
    HasCCCost (andLift f)
      (if altNum f = 0 then 0 else (Nat.clog 2 r + 3) ^ ((altNum f + 1) / 2 + 1) * (Nat.clog 2 (3 * (n + 1)) + 1)) ∧
    (2 ≤ n →
      HasCCCost (andLift f)
        (if altNum f = 0 then 0 else (Nat.clog 2 r + 3) ^ ((altNum f + 1) / 2 + 1) * (4 * Nat.clog 2 n + 1))) := by
  intro r
  have hraw : HasCCCost (andLift f)
      (if altNum f = 0 then 0 else (Nat.clog 2 r + 3) ^ ((altNum f + 1) / 2 + 1) * (Nat.clog 2 (3 * (n + 1)) + 1)) := by
    cases hf0 : f (vecZero n)
    · exact withLogNRec n r (altNum f) f hf0 (le_refl _) (le_refl _)
    · have hneg0 : negFn1 f (vecZero n) = false := by simp [negFn1, hf0]
      have hnegr : matRank (andLift (negFn1 f)) ≤ r :=
        (matRank_andLift_negFn1_of_true_at_zero f hf0).2
      have hcc := withLogNRec n r (altNum f) (negFn1 f) hneg0
        (by rw [altNum_negFn1]) hnegr
      exact hasCCCost_andLift_of_negFn1 hcc
  refine ⟨hraw, fun hn2 => ?_⟩
  by_cases ha0 : altNum f = 0
  · simp [ha0] at hraw ⊢; exact hraw
  · simp only [ha0, ↓reduceIte] at hraw ⊢
    have hpow4 : 3 * (n + 1) ≤ 2 ^ (4 * Nat.clog 2 n) := by
      have h3n : 3 * (n + 1) ≤ n ^ 4 := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        have hm2 : 0 ≤ m ^ 2 := Nat.zero_le _
        have hm3 : 0 ≤ m ^ 3 := Nat.zero_le _
        have hm4 : 0 ≤ m ^ 4 := Nat.zero_le _
        calc 3 * (m + 2 + 1) ≤ 32 * m + 16 := by omega
          _ ≤ m ^ 4 + 8 * m ^ 3 + 24 * m ^ 2 + 32 * m + 16 := by omega
          _ = (m + 2) ^ 4 := by ring
      have hn_pow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide : 1 < 2) n
      calc 3 * (n + 1) ≤ n ^ 4 := h3n
        _ ≤ (2 ^ Nat.clog 2 n) ^ 4 := Nat.pow_le_pow_left hn_pow 4
        _ = 2 ^ (4 * Nat.clog 2 n) := by rw [← pow_mul, mul_comm]
    have hclog_le : Nat.clog 2 (3 * (n + 1)) ≤ 4 * Nat.clog 2 n :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hpow4
    exact hasCCCost_mono hraw (Nat.mul_le_mul_left _ (Nat.add_le_add_right hclog_le 1))

/-- **Unified `Theorem 3` (`lz17_theorem3_unified`):**
Combines the `n`-free bound `(⌈log₂ r⌉ + 3) ^ (a + 1)` and the halving `with-log-n` bound in a
single `min` formulation (valid for all `n`, plus sharpened `4 ⌈log₂ n⌉ + 1` for `n ≥ 2`). -/
theorem lz17_theorem3_unified {n : ℕ} (f : Assignment n → Bool) :
    let r := matRank (andLift f)
    let a := altNum f
    HasCCCost (andLift f)
      (if a = 0 then 0 else
        min ((Nat.clog 2 r + 3) ^ (a + 1))
            ((Nat.clog 2 r + 3) ^ ((a + 1) / 2 + 1) * (Nat.clog 2 (3 * (n + 1)) + 1))) := by
  intro r a
  by_cases ha0 : a = 0
  · simp only [ha0, ↓reduceIte]
    have hno := lz17_theorem3_and_log_rank_n_free f
    simpa [a, ha0] using hno
  · simp only [ha0, ↓reduceIte]
    have ha0' : altNum f ≠ 0 := ha0
    have hno := lz17_theorem3_and_log_rank_n_free f
    have hwi := (lz17_theorem3_and_log_rank_with_log_n f).1
    simp only [ha0', ↓reduceIte] at hno hwi
    by_cases hle : (Nat.clog 2 r + 3) ^ (a + 1) ≤
        (Nat.clog 2 r + 3) ^ ((a + 1) / 2 + 1) * (Nat.clog 2 (3 * (n + 1)) + 1)
    · rw [Nat.min_eq_left hle]; exact hno
    · rw [Nat.min_eq_right (Nat.le_of_not_ge hle)]; exact hwi

/-- Concrete `4`-bit band witness (`1 ≤ |x| ≤ 2`) demonstrating `[LZ17-E3]` refutations against both
`\binom{n}{ℓ}` and small-`n` `3 ℓ log₂ n` bounds. -/
def band12Fn : Assignment 4 → Bool :=
  fun x => decide (1 ≤ hammingWeight x ∧ hammingWeight x ≤ 2)

open Classical in
/-- **`[LZ17-E3]` Concrete Refutation Witnesses:**
1. On `band12Fn : Assignment 4 → Bool`, `alt(f) = 2`, `matRank(f_∧) = 11`, and the `6` max terms
   refute both `\binom{4}{⌊log₂ 12⌋} = 4` and `\binom{4}{⌈log₂ 11⌉} = 1`, while `6 ≤ (4 + 1)^3`;
2. `3 * (n + 1) > n ^ 3` at `n = 1` (`6 > 1`) and `3 * (n + 1) > 2 ^ (3 * 1 * 1)` at `n = 2` (`9 > 8`),
   whereas `∀ n ≥ 2, 3 * (n + 1) ≤ n ^ 4`. -/
theorem lz17_e3_binomial_and_small_n_refutations :
    let maxT := Finset.univ.filter fun u : Assignment 4 => IsMaxTerm band12Fn u
    band12Fn (vecZero 4) = false ∧
    band12Fn (allOnes 4) = false ∧
    altNum band12Fn = 2 ∧
    matRank (andLift band12Fn) = 11 ∧
    maxT.card = 6 ∧
    Nat.choose 4 (Nat.log 2 (matRank (andLift band12Fn) + 1)) < maxT.card ∧
    Nat.choose 4 (Nat.clog 2 (matRank (andLift band12Fn))) < maxT.card ∧
    maxT.card ≤ (4 + 1) ^ (Nat.log 2 (matRank (andLift band12Fn) + 1)) ∧
    (3 * (1 + 1) > 1 ^ 3 ∧ 3 * (2 + 1) > 2 ^ (3 * 1 * 1)) ∧
    (∀ n : ℕ, 2 ≤ n → 3 * (n + 1) ≤ n ^ 4) := by
  intro maxT
  have hf0 : band12Fn (vecZero 4) = false := by decide
  have hf1 : band12Fn (allOnes 4) = false := by decide
  have halt : altNum band12Fn = 2 := by
    apply Nat.le_antisymm
    · have hchain : ∀ k, HasAltChainTo band12Fn (allOnes 4) k → k ≤ 2 := by
        intro k ⟨c, hstep, _⟩
        by_contra hk3
        have h3 : 3 ≤ k := by omega
        have h01 := hstep ⟨0, by omega⟩
        have h12 := hstep ⟨1, by omega⟩
        have h23 := hstep ⟨2, by omega⟩
        rw [Fin.castSucc_mk, Fin.succ_mk] at h01 h12 h23
        have hlt01 : ltAssign (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) :=
          ⟨h01.1, fun h => h01.2 (congrArg band12Fn h)⟩
        have hlt12 : ltAssign (c ⟨1, by omega⟩) (c ⟨2, by omega⟩) :=
          ⟨h12.1, fun h => h12.2 (congrArg band12Fn h)⟩
        have hlt23 : ltAssign (c ⟨2, by omega⟩) (c ⟨3, by omega⟩) :=
          ⟨h23.1, fun h => h23.2 (congrArg band12Fn h)⟩
        have hw01 := hammingWeight_lt_of_ltAssign hlt01
        have hw12 := hammingWeight_lt_of_ltAssign hlt12
        have hw23 := hammingWeight_lt_of_ltAssign hlt23
        cases hfc0 : band12Fn (c ⟨0, by omega⟩)
        · have hfc1 : band12Fn (c ⟨1, by omega⟩) = true := by
            cases h : band12Fn (c ⟨1, by omega⟩)
            · exact absurd (hfc0.trans h.symm) h01.2
            · rfl
          have hfc2 : band12Fn (c ⟨2, by omega⟩) = false := by
            cases h : band12Fn (c ⟨2, by omega⟩)
            · rfl
            · exact absurd (hfc1.trans h.symm) h12.2
          have hfc3 : band12Fn (c ⟨3, by omega⟩) = true := by
            cases h : band12Fn (c ⟨3, by omega⟩)
            · exact absurd (hfc2.trans h.symm) h23.2
            · rfl
          dsimp only [band12Fn] at hfc1 hfc2 hfc3
          have hw1 : 1 ≤ hammingWeight (c ⟨1, by omega⟩) ∧ hammingWeight (c ⟨1, by omega⟩) ≤ 2 :=
            of_decide_eq_true hfc1
          have hw2 : ¬ (1 ≤ hammingWeight (c ⟨2, by omega⟩) ∧ hammingWeight (c ⟨2, by omega⟩) ≤ 2) := by
            intro hc; rw [decide_eq_true hc] at hfc2; cases hfc2
          have hw3 : 1 ≤ hammingWeight (c ⟨3, by omega⟩) ∧ hammingWeight (c ⟨3, by omega⟩) ≤ 2 :=
            of_decide_eq_true hfc3
          omega
        · have hfc1 : band12Fn (c ⟨1, by omega⟩) = false := by
            cases h : band12Fn (c ⟨1, by omega⟩)
            · rfl
            · exact absurd (hfc0.trans h.symm) h01.2
          have hfc2 : band12Fn (c ⟨2, by omega⟩) = true := by
            cases h : band12Fn (c ⟨2, by omega⟩)
            · exact absurd (hfc1.trans h.symm) h12.2
            · rfl
          dsimp only [band12Fn] at hfc0 hfc1 hfc2
          have hw0 : 1 ≤ hammingWeight (c ⟨0, by omega⟩) ∧ hammingWeight (c ⟨0, by omega⟩) ≤ 2 :=
            of_decide_eq_true hfc0
          have hw1 : ¬ (1 ≤ hammingWeight (c ⟨1, by omega⟩) ∧ hammingWeight (c ⟨1, by omega⟩) ≤ 2) := by
            intro hc; rw [decide_eq_true hc] at hfc1; cases hfc1
          have hw2 : 1 ≤ hammingWeight (c ⟨2, by omega⟩) ∧ hammingWeight (c ⟨2, by omega⟩) ≤ 2 :=
            of_decide_eq_true hfc2
          omega
      exact hchain _ (hasAltChainTo_altNum band12Fn)
    · let e0 : Assignment 4 := fun i => i == 0
      let ch : Fin 3 → Assignment 4 := ![vecZero 4, e0, allOnes 4]
      refine le_altNum ⟨ch, fun i => ?_, leAssign_allOnes _⟩
      fin_cases i
      · exact ⟨vecZero_leAssign _, by decide⟩
      · exact ⟨leAssign_allOnes _, by decide⟩
  have hrank : matRank (andLift band12Fn) = 11 := by
    rw [klmy21_claim_4_1_rank_eq_spar]
    let c : Finset (Fin 4) → ℝ := fun S =>
      if S.card = 1 then 1 else if S.card = 2 then -1 else if S.card = 4 then 2 else 0
    have hrep : ∀ x : Assignment 4, bitVal ℝ (band12Fn x) =
        ∑ S : Finset (Fin 4), c S * mono ℝ S x := by
      intro x
      let A := assignToSet x
      have hA_card : A.card = hammingWeight x := rfl
      have hA_le : A.card ≤ 4 := (Finset.card_le_univ A).trans_eq (Fintype.card_fin 4)
      have hsum_split : ∑ S : Finset (Fin 4), c S * mono ℝ S x =
          ∑ S ∈ A.powerset, c S := by
        have hzero : ∀ S : Finset (Fin 4), c S * mono ℝ S x =
            if S ∈ A.powerset then c S else 0 := by
          intro S
          rw [mono_eq_ite_subset]
          dsimp only [A]
          by_cases hS : S ⊆ assignToSet x
          · have hSm : S ∈ (assignToSet x).powerset := Finset.mem_powerset.mpr hS
            simp only [hS, hSm, ↓reduceIte, mul_one]
          · have hSm : S ∉ (assignToSet x).powerset := fun h => hS (Finset.mem_powerset.mp h)
            simp only [hS, hSm, ↓reduceIte, mul_zero]
        simp_rw [hzero]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [hsum_split]
      have hpow_card : ∑ S ∈ A.powerset, c S =
          (A.card.choose 1 : ℝ) * 1 + (A.card.choose 2 : ℝ) * (-1) +
            (A.card.choose 4 : ℝ) * 2 := by
        let fPart : ℕ → ℝ := fun k =>
          if k = 1 then 1 else if k = 2 then -1 else if k = 4 then 2 else 0
        have hc_eq : ∀ S : Finset (Fin 4), c S = fPart S.card := fun _ => rfl
        simp_rw [hc_eq]
        rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (A.card + 1)) (g := Finset.card)
          (fun S hS => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hS))))]
        have hfib : ∀ k ∈ Finset.range (A.card + 1),
            ∑ S ∈ A.powerset with S.card = k, fPart S.card = (A.card.choose k : ℝ) * fPart k := by
          intro k _
          have hset : A.powerset.filter (fun S => S.card = k) = A.powersetCard k := by
            ext S; simp [Finset.mem_powersetCard, Finset.mem_powerset]
          rw [hset]
          have hcon : ∑ S ∈ A.powersetCard k, fPart S.card = ∑ _ ∈ A.powersetCard k, fPart k :=
            Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
          rw [hcon, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
        rw [Finset.sum_congr rfl hfib]
        have hsum_range : ∑ k ∈ Finset.range (A.card + 1), (A.card.choose k : ℝ) * fPart k =
            ∑ k ∈ Finset.range 5, (A.card.choose k : ℝ) * fPart k := by
          apply Finset.sum_subset_zero_on_sdiff
          · intro k hk
            exact Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Finset.mem_range.mp hk) (by omega))
          · intro k hk
            have hk_ge : A.card < k := by
              have hnot := (Finset.mem_sdiff.mp hk).2
              rw [Finset.mem_range] at hnot; omega
            rw [Nat.choose_eq_zero_of_lt hk_ge]; simp
          · intro _ _; rfl
        rw [hsum_range]
        simp [Finset.sum_range_succ, fPart]
      rw [hpow_card, hA_card]
      dsimp only [band12Fn, bitVal]
      have hwc := hA_card ▸ hA_le
      interval_cases hw : hammingWeight x <;> norm_num [Nat.choose]
    have hc : mlCoeff (fun x => bitVal ℝ (band12Fn x)) = c := (mlCoeff_unique hrep).symm
    have hsupp : mlSupport (fun x => bitVal ℝ (band12Fn x)) =
        (Finset.univ.powersetCard 1 ∪ Finset.univ.powersetCard 2 ∪ Finset.univ.powersetCard 4 :
          Finset (Finset (Fin 4))) := by
      ext S
      rw [KLMY21MonomialHittingSetLPAndMBS.mem_mlSupport, hc]
      simp only [Finset.mem_union, Finset.mem_powersetCard, Finset.subset_univ, true_and, c]
      by_cases h1 : S.card = 1
      · simp [h1]
      · by_cases h2 : S.card = 2
        · simp [h1, h2]
        · by_cases h4 : S.card = 4
          · simp [h1, h2, h4]
          · simp [h1, h2, h4]
    dsimp only [spar]
    rw [hsupp]
    have hd12 : Disjoint (Finset.univ.powersetCard 1 : Finset (Finset (Fin 4)))
        (Finset.univ.powersetCard 2) := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      have c1 := (Finset.mem_powersetCard.mp h1).2
      have c2 := (Finset.mem_powersetCard.mp h2).2
      omega
    have hd124 : Disjoint ((Finset.univ.powersetCard 1 : Finset (Finset (Fin 4))) ∪
        Finset.univ.powersetCard 2) (Finset.univ.powersetCard 4) := by
      rw [Finset.disjoint_left]
      intro S h12 h4
      have c4 := (Finset.mem_powersetCard.mp h4).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have c1 := (Finset.mem_powersetCard.mp h1).2; omega
      · have c2 := (Finset.mem_powersetCard.mp h2).2; omega
    rw [Finset.card_union_of_disjoint hd124, Finset.card_union_of_disjoint hd12,
      Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
    decide
  have hmaxT : maxT.card = 6 := by
    have hhw2 : maxT = Finset.univ.filter fun u : Assignment 4 => hammingWeight u = 2 := by
      ext u
      simp only [maxT, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, hval, hall⟩
        rw [hf1] at hval
        dsimp only [band12Fn] at hval
        have h12 : 1 ≤ hammingWeight u ∧ hammingWeight u ≤ 2 := by
          cases hdec : decide (1 ≤ hammingWeight u ∧ hammingWeight u ≤ 2)
          · simp [hdec] at hval
          · exact of_decide_eq_true hdec
        by_contra hne2
        have hw1 : hammingWeight u = 1 := by omega
        have hzero : ∃ i : Fin 4, u i = false := by
          by_contra hall_true; push Not at hall_true
          have hu_ones : u = allOnes 4 := by
            funext i; cases hui : u i
            · exact absurd hui (hall_true i)
            · rfl
          exact hne hu_ones
        obtain ⟨i, hi⟩ := hzero
        have hlt := ltAssign_flipBit_of_false hi
        have hhw_flip : hammingWeight (flipBit u i) = 2 := by
          have := hammingWeight_lt_of_ltAssign hlt
          have hle_sum : hammingWeight (flipBit u i) ≤ hammingWeight u + 1 := by
            dsimp only [hammingWeight, flipBit]
            have hsub : (Finset.univ.filter fun j => (if j = i then !u j else u j) = true) ⊆
                insert i (Finset.univ.filter fun j => u j = true) := by
              intro j hj
              rw [Finset.mem_filter] at hj
              by_cases hji : j = i
              · rw [hji]; exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hji] using hj.2⟩)
            exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          omega
        have hf_flip : band12Fn (flipBit u i) = true := decide_eq_true (by omega)
        have hf_eq := hall _ hlt
        rw [hf_flip, hf1] at hf_eq
        cases hf_eq
      · intro hw2
        refine ⟨fun heq => by
            have heqw := congrArg hammingWeight heq
            exact absurd (hw2.symm.trans heqw) (by decide),
          by rw [hf1]; simp [band12Fn, hw2], fun v hv => ?_⟩
        have hhw := hammingWeight_lt_of_ltAssign hv
        rw [hf1]
        dsimp only [band12Fn]
        exact decide_eq_false (by omega)
    have hhw2_card : (Finset.univ.filter fun u : Assignment 4 => hammingWeight u = 2).card = 6 := by
      have hinj : Function.Injective (assignToSet (n := 4)) := fun u₁ u₂ h => by
        funext i
        have hiff := congrArg (fun S => i ∈ S) h
        simp only [KLMY21MonomialHittingSetLPAndMBS.mem_assignToSet] at hiff
        cases h1 : u₁ i <;> cases h2 : u₂ i <;> simp_all
      rw [← Finset.card_image_of_injective _ hinj]
      have himg : (Finset.univ.filter fun u : Assignment 4 => hammingWeight u = 2).image assignToSet =
          (Finset.univ : Finset (Fin 4)).powersetCard 2 := by
        ext S
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_powersetCard, Finset.subset_univ]
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact hu
        · intro hSc
          refine ⟨setToAssign S, ?_, assignToSet_setToAssign S⟩
          change (assignToSet (setToAssign S)).card = 2
          rw [assignToSet_setToAssign]
          exact hSc
      rw [himg, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      decide
    rw [hhw2, hhw2_card]
  refine ⟨hf0, hf1, halt, hrank, hmaxT, ?_, ?_, ?_, ⟨by decide, by decide⟩, fun n hn => ?_⟩
  · rw [hrank, hmaxT]; decide
  · rw [hrank, hmaxT]; decide
  · rw [hrank, hmaxT]; decide
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hm2 : 0 ≤ m ^ 2 := Nat.zero_le _
    have hm3 : 0 ≤ m ^ 3 := Nat.zero_le _
    have hm4 : 0 ≤ m ^ 4 := Nat.zero_le _
    calc 3 * (m + 2 + 1) ≤ 32 * m + 16 := by omega
      _ ≤ m ^ 4 + 8 * m ^ 3 + 24 * m ^ 2 + 32 * m + 16 := by omega
      _ = (m + 2) ^ 4 := by ring

private def orPrefixFn (k n : ℕ) (hk : k ≤ n) : Assignment n → Bool :=
  fun x => decide (∃ i : Fin k, x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ = true)

private theorem altNum_orPrefixFn_le_one {k n : ℕ} (hk : k ≤ n) : altNum (orPrefixFn k n hk) ≤ 1 := by
  have hmono : IsMonotone (orPrefixFn k n hk) := by
    intro x y hle hx
    dsimp only [orPrefixFn] at hx ⊢
    obtain ⟨i, hi⟩ := of_decide_eq_true hx
    exact decide_eq_true ⟨i, hle _ hi⟩
  exact altNum_le_one_of_monotone_or_anti (Or.inl hmono)

private theorem matRank_andLift_orPrefixFn_le {k n : ℕ} (hk : k ≤ n) :
    matRank (andLift (orPrefixFn k n hk)) ≤ 2 ^ k := by
  classical
  rw [klmy21_claim_4_1_rank_eq_spar]
  let f0R : Assignment k → ℝ := fun x => bitVal ℝ (orFn k x)
  let emb : Fin k ↪ Fin n := ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩,
    fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  let c : Finset (Fin n) → ℝ := fun T =>
    if h : ∃ S : Finset (Fin k), S.map emb = T then
      mlCoeff f0R (Classical.choose h)
    else 0
  have hemb_inj : Function.Injective (fun S : Finset (Fin k) => S.map emb) := Finset.map_injective emb
  have hrep : ∀ x : Assignment n, bitVal ℝ (orPrefixFn k n hk x) =
      ∑ T : Finset (Fin n), c T * mono ℝ T x := by
    intro x
    let x0 : Assignment k := fun i => x (emb i)
    have hval : bitVal ℝ (orPrefixFn k n hk x) = f0R x0 := rfl
    rw [hval, mlCoeff_eval f0R x0]
    have hmono_emb : ∀ S : Finset (Fin k), mono ℝ S x0 = mono ℝ (S.map emb) x := by
      intro S
      rw [mono_eq_ite_subset, mono_eq_ite_subset]
      have hsub : S ⊆ assignToSet x0 ↔ S.map emb ⊆ assignToSet x := by
        simp only [Finset.subset_iff, Finset.mem_map, KLMY21MonomialHittingSetLPAndMBS.mem_assignToSet,
          x0]
        constructor
        · rintro h j ⟨i, hiS, rfl⟩; exact h hiS
        · intro h i hiS; exact h ⟨i, hiS, rfl⟩
      by_cases hS : S ⊆ assignToSet x0
      · simp [hS, hsub.mp hS]
      · have hnot : ¬ S.map emb ⊆ assignToSet x := fun h => hS (hsub.mpr h)
        simp [hS, hnot]
    simp_rw [hmono_emb]
    have hc_emb : ∀ S : Finset (Fin k), mlCoeff f0R S = c (S.map emb) := by
      intro S
      dsimp only [c]
      have hex : ∃ S' : Finset (Fin k), S'.map emb = S.map emb := ⟨S, rfl⟩
      simp only [hex, ↓reduceDIte]
      exact congrArg (mlCoeff f0R) (hemb_inj (Classical.choose_spec hex).symm)
    have hcon : ∑ S : Finset (Fin k), mlCoeff f0R S * mono ℝ (S.map emb) x =
        ∑ S : Finset (Fin k), c (S.map emb) * mono ℝ (S.map emb) x :=
      Finset.sum_congr rfl fun S _ => by rw [hc_emb S]
    rw [hcon]
    have hsum_img : ∑ T ∈ (Finset.univ : Finset (Finset (Fin k))).image (fun S => S.map emb),
        c T * mono ℝ T x =
        ∑ S : Finset (Fin k), c (S.map emb) * mono ℝ (S.map emb) x :=
      Finset.sum_image (fun a _ b _ h => hemb_inj h)
    rw [← hsum_img]
    refine Finset.sum_subset_zero_on_sdiff
      (Finset.subset_univ ((Finset.univ : Finset (Finset (Fin k))).image fun S => S.map emb))
      (fun T hT => ?_) (fun _ _ => rfl)
    have hnot : ¬ ∃ S : Finset (Fin k), S.map emb = T := by
      rintro ⟨S, rfl⟩
      exact (Finset.mem_sdiff.mp hT).2 (Finset.mem_image.mpr ⟨S, Finset.mem_univ _, rfl⟩)
    dsimp only [c]
    simp only [hnot, ↓reduceDIte, zero_mul]
  have hc : mlCoeff (fun x => bitVal ℝ (orPrefixFn k n hk x)) = c := (mlCoeff_unique hrep).symm
  have hsub : mlSupport (fun x => bitVal ℝ (orPrefixFn k n hk x)) ⊆
      (Finset.univ : Finset (Finset (Fin k))).image (fun S => S.map emb) := by
    intro T hT
    rw [KLMY21MonomialHittingSetLPAndMBS.mem_mlSupport, hc] at hT
    by_cases hex : ∃ S : Finset (Fin k), S.map emb = T
    · obtain ⟨S, rfl⟩ := hex
      exact Finset.mem_image.mpr ⟨S, Finset.mem_univ _, rfl⟩
    · dsimp only [c] at hT
      simp only [hex, ↓reduceDIte] at hT
      exact absurd rfl hT
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (by simp [Fintype.card_finset, Fintype.card_fin]))

private theorem two_lt_three_mul_log_two : (2 : ℝ) < 3 * Real.log 2 := by
  have hexp1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2 : Real.exp 2 < (2 : ℝ) ^ 3 := by
    calc Real.exp 2 = Real.exp (1 + 1) := by norm_num
      _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
      _ < 2.72 * 2.72 := mul_lt_mul' hexp1.le hexp1 (Real.exp_pos 1).le (by norm_num)
      _ < (2 : ℝ) ^ 3 := by norm_num
  have hlog : (2 : ℝ) < Real.log ((2 : ℝ) ^ 3) := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp2
  rw [Real.log_pow] at hlog
  simpa using hlog

private theorem two_mul_log2_le_floor_three_log {r : ℕ} (hr : 2 ≤ r) :
    2 * Nat.log 2 r ≤ Nat.floor (3 * Real.log r) := by
  let k := Nat.log 2 r
  have hpow : (2 : ℝ) ^ k ≤ (r : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog_pow : (k : ℝ) * Real.log 2 ≤ Real.log r := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow
  have hk_lt : ((2 * k : ℕ) : ℝ) ≤ 3 * Real.log r := by
    push_cast
    nlinarith [two_lt_three_mul_log_two]
  exact Nat.le_floor hk_lt

/-- **Unconditional Dominance Over `KLMY '21` (`lz17_beats_klmy21_for_small_alt`):**
For functions of small alternating number (`alt(f) ≤ 6`), Lin–Zhang '17 unconditionally dominates
`KLMY '21`'s `O((log r)^5 log n)` bound (`klmy21_theorem_1_2_log_rank_and_functions`):
1. **Constant-rank `log n`-free separation:** On `orPrefixFn k n` (`alt ≤ 1`, `rank ≤ 2^k`),
   `LZ17` gives a constant bound `(k + 3)^2` independent of `n`, strictly smaller than `KLMY '21`'s
   `⌈log₂(n + 1)⌉` factor once `n ≥ 2 ^ ((k + 3)^2)`;
2. **Global small-alternation dominance (`alt ≤ 6`, all `r ≥ 2, n ≥ 2`):**
   `(⌈log₂ r⌉ + 3)^4 * (4 ⌈log₂ n⌉ + 1) < 2 * (8 * (⌊3 ln r⌋ + 1)^5 + 1) * ⌈log₂(n + 1)⌉`. -/
theorem lz17_beats_klmy21_for_small_alt :
    (∀ k n : ℕ, (hk : k ≤ n) → 2 ^ ((k + 3) ^ 2) ≤ n →
      let f := orPrefixFn k n hk
      let r := matRank (andLift f)
      let L_klmy := Nat.floor (3 * Real.log (max 1 r)) + 1
      altNum f ≤ 1 ∧ r ≤ 2 ^ k ∧
      HasCCCost (andLift f) ((k + 3) ^ 2) ∧
      ((k + 3) ^ 2 < 2 * (8 * L_klmy ^ 5 + 1) * Nat.clog 2 (n + 1) ∧
        HasCCCost (andLift f) (2 * (8 * L_klmy ^ 5 + 1) * Nat.clog 2 (n + 1)))) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ f : Assignment n → Bool,
      altNum f ≤ 6 → 2 ≤ matRank (andLift f) →
      let r := matRank (andLift f)
      let L_lz := Nat.clog 2 r + 1
      let L_klmy := Nat.floor (3 * Real.log (max 1 r)) + 1
      HasCCCost (andLift f) ((L_lz + 2) ^ 4 * (4 * Nat.clog 2 n + 1)) ∧
      HasCCCost (andLift f) (2 * (8 * L_klmy ^ 5 + 1) * Nat.clog 2 (n + 1)) ∧
      (L_lz + 2) ^ 4 * (4 * Nat.clog 2 n + 1) < 2 * (8 * L_klmy ^ 5 + 1) * Nat.clog 2 (n + 1)) := by
  constructor
  · intro k n hk hn f r L_klmy
    have halt : altNum f ≤ 1 := altNum_orPrefixFn_le_one hk
    have hrk : r ≤ 2 ^ k := matRank_andLift_orPrefixFn_le hk
    have hclog_r : Nat.clog 2 r ≤ k := by
      have := clog2_mono hrk
      rwa [Nat.clog_pow _ _ (by decide : 1 < 2)] at this
    have hno := lz17_theorem3_and_log_rank_n_free f
    have hcc_lz : HasCCCost (andLift f) ((k + 3) ^ 2) := by
      by_cases ha0 : altNum f = 0
      · simp only [ha0, ↓reduceIte] at hno
        exact hasCCCost_mono hno (Nat.zero_le _)
      · simp only [ha0, ↓reduceIte] at hno
        have hlexp : Nat.clog 2 r + 3 ≤ k + 3 := Nat.add_le_add_right hclog_r 3
        have halt2 : altNum f + 1 ≤ 2 := by omega
        have h1 : (Nat.clog 2 r + 3) ^ (altNum f + 1) ≤ (k + 3) ^ (altNum f + 1) :=
          Nat.pow_le_pow_left hlexp _
        have h2 : (k + 3) ^ (altNum f + 1) ≤ (k + 3) ^ 2 :=
          Nat.pow_le_pow_right (by omega) halt2
        exact hasCCCost_mono hno (h1.trans h2)
    have hklmy : HasCCCost (andLift f) (2 * (8 * L_klmy ^ 5 + 1) * Nat.clog 2 (n + 1)) := by
      rw [mul_assoc]
      exact (klmy21_theorem_1_2_log_rank_and_functions f).2.2.2
    have hL1 : 1 ≤ L_klmy := by omega
    have hclog_n : (k + 3) ^ 2 ≤ Nat.clog 2 (n + 1) := by
      have hlt : 2 ^ ((k + 3) ^ 2) ≤ n + 1 := hn.trans (Nat.le_succ n)
      calc (k + 3) ^ 2 = Nat.clog 2 (2 ^ ((k + 3) ^ 2)) := (Nat.clog_pow _ _ (by decide : 1 < 2)).symm
        _ ≤ Nat.clog 2 (n + 1) := clog2_mono hlt
    have hcmp : (k + 3) ^ 2 < 2 * (8 * L_klmy ^ 5 + 1) * Nat.clog 2 (n + 1) := by
      have hcoef : 2 ≤ 2 * (8 * L_klmy ^ 5 + 1) := by
        have : 1 ≤ L_klmy ^ 5 := Nat.one_le_pow 5 L_klmy hL1
        omega
      have hcn : 1 ≤ Nat.clog 2 (n + 1) := by
        have hpos : 1 ≤ (k + 3) ^ 2 := Nat.one_le_pow 2 (k + 3) (by omega)
        omega
      calc (k + 3) ^ 2 ≤ Nat.clog 2 (n + 1) := hclog_n
        _ < 2 * (8 * L_klmy ^ 5 + 1) * Nat.clog 2 (n + 1) := by nlinarith
    exact ⟨halt, hrk, hcc_lz, hcmp, hklmy⟩
  · intro n hn f halt hr2 r L_lz L_klmy
    have hwi := (lz17_theorem3_and_log_rank_with_log_n f).2 hn
    have hcc_lz : HasCCCost (andLift f) ((L_lz + 2) ^ 4 * (4 * Nat.clog 2 n + 1)) := by
      by_cases ha0 : altNum f = 0
      · simp only [ha0, ↓reduceIte] at hwi
        exact hasCCCost_mono hwi (Nat.zero_le _)
      · simp only [ha0, ↓reduceIte] at hwi
        have hexp : (altNum f + 1) / 2 + 1 ≤ 4 := by omega
        have hpow_le : (Nat.clog 2 r + 3) ^ ((altNum f + 1) / 2 + 1) ≤ (L_lz + 2) ^ 4 := by
          have hL_eq : Nat.clog 2 r + 3 = L_lz + 2 := by dsimp only [L_lz]
          rw [hL_eq]
          exact Nat.pow_le_pow_right (by omega) hexp
        exact hasCCCost_mono hwi (Nat.mul_le_mul_right _ hpow_le)
    have hklmy : HasCCCost (andLift f) (2 * (8 * L_klmy ^ 5 + 1) * Nat.clog 2 (n + 1)) := by
      rw [mul_assoc]
      exact (klmy21_theorem_1_2_log_rank_and_functions f).2.2.2
    let k := Nat.log 2 r
    have hk1 : 1 ≤ k := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hr2
    have hLz_le : L_lz + 2 ≤ k + 4 := by
      have hc2 : Nat.clog 2 r ≤ Nat.log 2 r + 1 :=
        (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
          (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).le
      dsimp only [L_lz, k]; omega
    have hLklmy_ge : 2 * k + 1 ≤ L_klmy := by
      have hmax : max (1 : ℝ) (r : ℝ) = (r : ℝ) := max_eq_right (by exact_mod_cast (by omega : 1 ≤ r))
      dsimp only [L_klmy]
      rw [hmax]
      exact Nat.add_le_add_right (two_mul_log2_le_floor_three_log hr2) 1
    have hcl_n : 1 ≤ Nat.clog 2 n := by
      by_contra h0
      have hcz : Nat.clog 2 n = 0 := by omega
      have hle := Nat.le_pow_clog (by decide : 1 < 2) n
      rw [hcz, pow_zero] at hle; omega
    have hcl_n1 : Nat.clog 2 n ≤ Nat.clog 2 (n + 1) := clog2_mono (Nat.le_succ n)
    have hn_factor : 4 * Nat.clog 2 n + 1 ≤ 5 * Nat.clog 2 (n + 1) := by omega
    have hpoly : 5 * (k + 4) ^ 4 < 16 * (2 * k + 1) ^ 5 := by
      obtain ⟨t, ht⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
      have h1 : 5 * (t + 1 + 4) ^ 4 =
          5 * t ^ 4 + 100 * t ^ 3 + 750 * t ^ 2 + 2500 * t + 3125 := by ring
      have h2 : 16 * (2 * (t + 1) + 1) ^ 5 =
          512 * t ^ 5 + 3840 * t ^ 4 + 11520 * t ^ 3 + 17280 * t ^ 2 + 12960 * t + 3888 := by ring
      have ht2 := Nat.zero_le (t ^ 2)
      have ht3 := Nat.zero_le (t ^ 3)
      have ht4 := Nat.zero_le (t ^ 4)
      have ht5 := Nat.zero_le (t ^ 5)
      dsimp only [k] at ht ⊢
      rw [ht, h1, h2]
      omega
    have h16 : 16 * (2 * k + 1) ^ 5 ≤ 2 * (8 * L_klmy ^ 5 + 1) := by
      have hpow5 : (2 * k + 1) ^ 5 ≤ L_klmy ^ 5 := Nat.pow_le_pow_left hLklmy_ge 5
      nlinarith
    have hcmp : (L_lz + 2) ^ 4 * (4 * Nat.clog 2 n + 1) <
        2 * (8 * L_klmy ^ 5 + 1) * Nat.clog 2 (n + 1) := by
      have hpow4 : (L_lz + 2) ^ 4 ≤ (k + 4) ^ 4 := Nat.pow_le_pow_left hLz_le 4
      calc (L_lz + 2) ^ 4 * (4 * Nat.clog 2 n + 1)
          ≤ (k + 4) ^ 4 * (5 * Nat.clog 2 (n + 1)) := Nat.mul_le_mul hpow4 hn_factor
        _ = (5 * (k + 4) ^ 4) * Nat.clog 2 (n + 1) := by ring
        _ < (16 * (2 * k + 1) ^ 5) * Nat.clog 2 (n + 1) :=
            Nat.mul_lt_mul_of_pos_right hpoly (by omega)
        _ ≤ (2 * (8 * L_klmy ^ 5 + 1)) * Nat.clog 2 (n + 1) :=
            Nat.mul_le_mul_right _ h16
    exact ⟨hcc_lz, hklmy, hcmp⟩

end Theorem3AndKLMY

end PNP.LZ17LogRankXORAndANDTheorem
