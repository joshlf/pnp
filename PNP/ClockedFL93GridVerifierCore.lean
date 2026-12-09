/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ClockedFL93PublicCoinIPTheorem

/-!
# Clocked Fortnow-Lund (1993) Univariate Grid-Arithmetization `IP` Compiler

This module compiles any uniform `m = 1` alternating grid specification (`UniformGridSpec`) into a
strictly `Type 0`, `Countable` `ClockedPublicCoinIPVerifier` backed by a physical
`SHL65OfflineSpaceTMCore.OfflineSpaceTM`, executing the Fortnow-Lund (1993) layer-by-layer
sum-check and Shamir line-linearization protocol in `O(log p)` work space with exact completeness
(`= 1`) and unconditional Schwartz-Zippel soundness (`≤ 1 / 3`).

Primary archival reference:
- Lance Fortnow and Carsten Lund, *"Interactive proof systems and alternating time-space
  complexity"*, *Theoret. Comput. Sci.* **113**(1):55-73 (1993),
  `doi:10.1016/0304-3975(93)90210-k`.

## Main Results

1. **Radix-`p` Polynomial Equivalence (`Section 1`):**
   Bridges `encIPTranscript` radix-`p` digit chunks (`radixFinEquiv`) to
   `FL93IPToAlternatingSimCore.polyMsgEquiv` and `decodePoly`, proving exact coefficient/evaluation
   and degree-check equivalence alongside Fermat inversion `a⁻¹ = a ^ (p - 2)` in `ZMod p`.
2. **Log-Space Field & Transcript Subroutines (`Section 2`):**
   - `wLagrange1U`: computes `((lagrange1 p B a).eval x).val` in `wForLoopU` slot `0` with one
     Fermat inversion (`NoHighScratch 10`).
   - `wReadChunkAtU`: random-access `encBitsBE` chunk reader maintaining `rCurIp = inPos`
     (`NoHighScratch 9`).
   - `wEvalPolyAtU` and `wCheckDegPolyU`: streaming polynomial evaluation and degree check directly
     from the read-only transcript tape without buffering `2 * B` coefficients (`NoHighScratch 10`).
3. **`UniformGridSpec` and Univariate Layer/Base Subroutines (`Section 4`):**
   Defines `UniformGridSpec` (`startProg`, `leafProg`, `stepProg`), `embedGridReg`, and the log-space
   sum-check (`gridSumCheckRoundProg`), line-reduction (`gridLineRoundProg`), and base-layer
   (`gridBaseCheckProg`) subroutines with full `WRuns` and `NoHighScratch 11` specifications.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.ClockedFL93GridVerifierCore

open scoped BigOperators
open PNP.HeytingRefutationLattice (Word)
open PNP.FL93PublicCoinInteractiveCore
  (PublicCoinVerifier optProverProb bellmanVal AltMode AltGridMachine)
open PNP.FL93IPToAlternatingSimCore
  (lagrange1 lagrangeGrid lde linePoint layerValBool layerLDE wiringAnd wiringOr gateComb
    fl93MsgDeg fl93LineCont fl93LayerPred fl93ArithVerifier fl93ArithVerifier_completeness
    fl93ArithVerifier_soundness_le_third polyMsgEquiv decodePoly coinToZMod coinEquivZMod
    sumCheckPred gridEmbed fstHalf sndHalf)
open PNP.ClockedFL93InteractiveAndATISPRepair
  (WProg WRes maxRegVal regs_le_maxRegVal maxRegVal_le_iff WProg.mapReg)
open PNP.ClockedFL93LogSpaceArithCore
  (uL sL WRuns WRuns.mono WRuns.seq_true WRuns.seq_true_k WRuns.seq_step WRuns.seq_sub WRuns.seq_cut
    WRuns.seq_false WRuns.seq_bool
    NoHighScratch UserUpd UserPreserved
    wConstU wConstU_wf wConstU_nhs wConstU_runs
    wCopyU wCopyU_wf wCopyU_nhs wCopyU_runs
    wAddU wAddU_wf wAddU_nhs wAddU_runs
    wSubU wSubU_wf wSubU_nhs wSubU_runs
    wIfZeroU wIfZeroU_wf wIfZeroU_nhs wIfZeroU_runs
    wIfLtU wIfLtU_wf wIfLtU_nhs wIfLtU_runs
    wIfEqU wIfEqU_wf wIfEqU_nhs wIfEqU_runs
    wMulU wMulU_wf wMulU_nhs wMulU_runs
    wAddModU wAddModU_wf wAddModU_nhs wAddModU_runs
    wMulModU wMulModU_wf wMulModU_nhs wMulModU_runs
    wSubModU wSubModU_wf wSubModU_nhs wSubModU_runs
    wPowModU wPowModU_wf wPowModU_nhs wPowModU_runs
    wClog2U wClog2U_wf wClog2U_nhs wClog2U_runs
    firstPrimeGe firstPrimeGe_spec
    wForLoopU wForLoopU_wf wForLoopU_nhs
    encInputPrefix encInputPrefix_length encBitsBE encBitsBE_length
    wReadBitsU wReadBitsU_wf wReadBitsU_nhs wReadBitsU_runs
    wSkipRightU wSkipRightU_wf wSkipRightU_nhs wSkipRightU_runs
    wRewindLeftU wRewindLeftU_wf wRewindLeftU_nhs wRewindLeftU_runs)
open PNP.ClockedFL93PublicCoinIPTheorem
  (uL_ne_sL sL_ne_uL sL_ne_sL uL_injective userUpd_self userUpd_ne userUpd_val_ne
    ParamExpr ParamExpr.eval ParamExpr.regNeed ParamExpr.regNeed_ge_two
    ParamExpr.peakBound ParamExpr.stepBound
    chunkBits lt_two_pow_chunkBits digitAt digitAt_lt radixFinEquiv
    encIPTranscript encIPTranscript_length encIPTranscript_getElem?_msg encIPTranscript_getElem?_coin
    initABIRegs initABIRegs_0 initABIRegs_1 initABIRegs_2 initABIRegs_3
    extractCopyFin digitAt_extractCopyFin extractCopyFin_one
    ClockedPublicCoinIPVerifier InClockedPublicCoinIP InClockedPublicCoinIP_Standard
    bellmanVal_equiv WProg.mapReg_writes WProg.mapReg_wf WProg.mapReg_eval
    wForLoopU_runs_pres wEvalParamExprU wEvalParamExprU_wf wEvalParamExprU_runs)

/-! ## Section 1: Radix-`p` Polynomial Equivalence and Prime Field Helpers -/

section RadixPolyBridge

/-- Bijection between radix-`p` `(D + 1)`-digit integers and coefficient vectors
`Fin (D + 1) → ZMod p`. -/
def radixPolyEquiv (p D : ℕ) [NeZero p] : Fin (p ^ (D + 1)) ≃ (Fin (D + 1) → ZMod p) :=
  (radixFinEquiv p (D + 1) (NeZero.pos p)).trans (Equiv.piCongrRight fun _ => coinEquivZMod p)

/-- Bijection translating radix-`p` prover messages into `FL93IPToAlternatingSimCore.polyMsgEquiv`
message indices. -/
noncomputable def radixToFL93Msg (p D : ℕ) [NeZero p] : Fin (p ^ (D + 1)) ≃ Fin (p ^ (D + 1)) :=
  (radixPolyEquiv p D).trans (polyMsgEquiv p D).symm

/-- Decoding a radix-`p` message through `radixToFL93Msg` yields the polynomial whose `j`-th
coefficient is `(digitAt p m.val j : ZMod p)`. -/
theorem decodePoly_radixToFL93Msg (p D : ℕ) [NeZero p] (m : Fin (p ^ (D + 1))) :
    decodePoly p D (radixToFL93Msg p D m) =
      ∑ j : Fin (D + 1), Polynomial.C ((digitAt p m.val j.val : ℕ) : ZMod p) * Polynomial.X ^ j.val := by
  unfold decodePoly radixToFL93Msg radixPolyEquiv
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.piCongrRight_apply,
    Pi.map_apply, radixFinEquiv, Equiv.coe_fn_mk, coinEquivZMod, coinToZMod]

/-- Point evaluation of `decodePoly p D (radixToFL93Msg p D m)` at `z : ZMod p`. -/
theorem decodePoly_radixToFL93Msg_eval (p D : ℕ) [NeZero p] (m : Fin (p ^ (D + 1))) (z : ZMod p) :
    (decodePoly p D (radixToFL93Msg p D m)).eval z =
      ∑ j : Fin (D + 1), ((digitAt p m.val j.val : ℕ) : ZMod p) * z ^ j.val := by
  rw [decodePoly_radixToFL93Msg, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- Coefficient extraction for `decodePoly p D (radixToFL93Msg p D m)`. -/
theorem decodePoly_radixToFL93Msg_coeff (p D : ℕ) [NeZero p] (m : Fin (p ^ (D + 1))) (k : ℕ) :
    (decodePoly p D (radixToFL93Msg p D m)).coeff k =
      if k < D + 1 then ((digitAt p m.val k : ℕ) : ZMod p) else 0 := by
  rw [decodePoly_radixToFL93Msg, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k < D + 1
  · simp only [hk, ↓reduceIte]
    have hterm : ∀ j : Fin (D + 1),
        ((digitAt p m.val j.val : ℕ) : ZMod p) * (if k = j.val then (1 : ZMod p) else 0) =
          if j = ⟨k, hk⟩ then ((digitAt p m.val k : ℕ) : ZMod p) else 0 := by
      intro j
      by_cases hj : j = ⟨k, hk⟩
      · subst hj; simp
      · have hne : k ≠ j.val := fun h => hj (Fin.ext h.symm)
        simp [hj, hne]
    simp_rw [hterm]; simp
  · simp only [hk, ↓reduceIte]
    apply Finset.sum_eq_zero; intro j _
    have hne : k ≠ j.val := by have := j.isLt; omega
    simp [hne]

/-- Exact characterization of `(decodePoly p D (radixToFL93Msg p D m)).natDegree ≤ d` in terms of
radix-`p` digits. -/
theorem decodePoly_radixToFL93Msg_natDegree_le_iff (p D d : ℕ) [NeZero p]
    (m : Fin (p ^ (D + 1))) :
    (decodePoly p D (radixToFL93Msg p D m)).natDegree ≤ d ↔
      ∀ j : Fin (D + 1), d < j.val → digitAt p m.val j.val = 0 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h j hj
    have hc := h j.val hj
    rw [decodePoly_radixToFL93Msg_coeff] at hc
    simp only [j.isLt, ↓reduceIte] at hc
    have hv := congrArg ZMod.val hc
    rw [ZMod.val_natCast_of_lt (digitAt_lt (NeZero.pos p) m.val j.val), ZMod.val_zero] at hv
    exact hv
  · intro h k hk
    rw [decodePoly_radixToFL93Msg_coeff]
    split_ifs with hlt
    · rw [h ⟨k, hlt⟩ hk, Nat.cast_zero]
    · rfl

/-- Fermat's Little Theorem inverse identity in `ZMod p` for every prime `p` and nonzero `a`. -/
theorem zmod_inv_eq_pow_sub_two {p : ℕ} [Fact (Nat.Prime p)] {a : ZMod p} (ha : a ≠ 0) :
    a⁻¹ = a ^ (p - 2) := by
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hferm : a ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha
  have hmul : a * a ^ (p - 2) = 1 := by
    rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]; exact hferm
  exact inv_eq_of_mul_eq_one_right hmul

/-- Quotient identity for `(lagrange1 p B a).eval x` over `ZMod p` when `p` is prime and `B ≤ p`. -/
theorem lagrange1_eval_eq_num_mul_den_inv {p B : ℕ} [Fact (Nat.Prime p)] (hBp : B ≤ p)
    (a : Fin B) (x : ZMod p) :
    let num : ZMod p := ∏ b : Fin B, if b = a then 1 else x - (b.val : ZMod p)
    let den : ZMod p := ∏ b : Fin B, if b = a then 1 else (a.val : ZMod p) - (b.val : ZMod p)
    den ≠ 0 ∧ (lagrange1 p B a).eval x = num * den ^ (p - 2) := by
  intro num den
  have hden_ne : den ≠ 0 := by
    dsimp only [den]
    rw [Finset.prod_ne_zero_iff]
    intro b _
    by_cases hba : b = a
    · simp [hba]
    · simp only [hba, ↓reduceIte]
      intro h0
      have heq : (a.val : ZMod p) = (b.val : ZMod p) := sub_eq_zero.mp h0
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le a.isLt hBp),
        ZMod.val_natCast_of_lt (lt_of_lt_of_le b.isLt hBp)] at hv
      exact hba (Fin.ext hv.symm)
  refine ⟨hden_ne, ?_⟩
  rw [← zmod_inv_eq_pow_sub_two hden_ne]
  have hnum_er : num = ∏ b ∈ Finset.univ.erase a, (x - (b.val : ZMod p)) := by
    dsimp only [num]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
    simp only [↓reduceIte, one_mul]
    refine Finset.prod_congr rfl fun b hb => by simp [(Finset.mem_erase.mp hb).1]
  have hden_er : den = ∏ b ∈ Finset.univ.erase a, ((a.val : ZMod p) - (b.val : ZMod p)) := by
    dsimp only [den]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
    simp only [↓reduceIte, one_mul]
    refine Finset.prod_congr rfl fun b hb => by simp [(Finset.mem_erase.mp hb).1]
  rw [hnum_er, hden_er, lagrange1, Polynomial.eval_prod]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [Finset.prod_mul_distrib, ← Finset.prod_inv_distrib, mul_comm]

/-- Canonical `ParamExpr` selecting the Fortnow-Lund prime `p` for grid size `BExpr` and depth
`TExpr` (`p ≥ max 2 (max B (15 * T * (B - 1) + 1))`). -/
def fl93PrimeExpr (BExpr TExpr : ParamExpr) : ParamExpr :=
  .firstPrimeGe (.maxE BExpr (.add (.mul (.const 15) (.mul TExpr (.sub BExpr (.const 1)))) (.const 1)))

/-- Soundness properties of `fl93PrimeExpr BExpr TExpr` on every input length `n`. -/
theorem fl93PrimeExpr_spec (BExpr TExpr : ParamExpr) (n : ℕ) :
    let B := BExpr.eval n
    let T := TExpr.eval n
    let p := (fl93PrimeExpr BExpr TExpr).eval n
    Nat.Prime p ∧ 2 ≤ p ∧ B ≤ p ∧ 15 * T * 1 * (B - 1) < p ∧
      p ≤ 2 * max 2 (max B (15 * T * (B - 1) + 1)) ∧ chunkBits p = Nat.clog 2 p := by
  intro B T p
  have hsp := firstPrimeGe_spec (max B (15 * T * (B - 1) + 1))
  have hpEq : p = firstPrimeGe (max B (15 * T * (B - 1) + 1)) := by
    dsimp only [p, fl93PrimeExpr, ParamExpr.eval, B, T]
    rw [← Nat.mul_assoc]
  rw [← hpEq] at hsp
  have hclog1 : 1 ≤ Nat.clog 2 p := by
    have := Nat.clog_mono_right 2 (show 2 ≤ p by omega)
    have hc2 : Nat.clog 2 2 = 1 := by decide
    omega
  refine ⟨hsp.2.1, hsp.2.1.two_le, ?_, ?_, hsp.2.2.1, by unfold chunkBits; omega⟩
  · have := le_max_left B (15 * T * (B - 1) + 1)
    have := le_max_right 2 (max B (15 * T * (B - 1) + 1))
    omega
  · have := le_max_right B (15 * T * (B - 1) + 1)
    have := le_max_right 2 (max B (15 * T * (B - 1) + 1))
    have hmul : 15 * T * 1 * (B - 1) = 15 * T * (B - 1) := by ring
    omega

/-- `ZMod` modular addition matches `ℕ` `(a + b) % p`. -/
theorem zmod_val_add_mod {p : ℕ} [NeZero p] (a b : ℕ) :
    (((a : ZMod p) + (b : ZMod p))).val = (a + b) % p := by
  rw [← Nat.cast_add, ZMod.val_natCast]

/-- `ZMod` modular multiplication matches `ℕ` `(a * b) % p`. -/
theorem zmod_val_mul_mod {p : ℕ} [NeZero p] (a b : ℕ) :
    (((a : ZMod p) * (b : ZMod p))).val = (a * b) % p := by
  rw [← Nat.cast_mul, ZMod.val_natCast]

/-- `ZMod` modular subtraction matches `ℕ` `((a % p) + p - (b % p)) % p`. -/
theorem zmod_val_sub_mod {p : ℕ} [NeZero p] (a b : ℕ) :
    (((a : ZMod p) - (b : ZMod p))).val = ((a % p) + p - (b % p)) % p := by
  have hp : 0 < p := NeZero.pos p
  have hmb : b % p ≤ p := le_of_lt (Nat.mod_lt b hp)
  have hcast : (((a % p + p - b % p : ℕ) : ZMod p)) = (a : ZMod p) - (b : ZMod p) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod,
      ZMod.natCast_self, add_zero]
  rw [← hcast, ZMod.val_natCast]

/-- `ZMod` modular exponentiation matches `ℕ` `(a ^ e) % p`. -/
theorem zmod_val_pow_mod {p : ℕ} [NeZero p] (a e : ℕ) :
    (((a : ZMod p) ^ e)).val = (a ^ e) % p := by
  rw [← Nat.cast_pow, ZMod.val_natCast]

/-- Natural-number `Fin` product induction helper. -/
private theorem fin_prod_range {α : Type} [CommMonoid α] (n : ℕ) (f : ℕ → α) :
    (∏ i : Fin n, f i.val) = ((List.range n).map f).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, List.range_succ, List.map_append, List.prod_append]
    simp

/-- Natural-number `Fin` sum induction helper. -/
theorem fin_sum_range {α : Type} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    (∑ i : Fin n, f i.val) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, List.range_succ, List.map_append, List.sum_append]
    simp

end RadixPolyBridge

/-! ## Section 2: Log-Space Field, Lagrange, and Streaming Transcript `WProg` Subroutines -/

section FieldAndTapeSubroutines

/-- Compute `((lagrange1 p B a).eval x).val` into `rOut` using `wForLoopU` slot `0` and a single
Fermat inversion `den ^ (p - 2) % p` (`NoHighScratch 10`). Requires all 10 user register parameters
to be pairwise distinct. -/
def wLagrange1U {U : ℕ} (rOut rB rA rX rP rJ rNum rDen rDiff rTmp : Fin U) : WProg (U + 12) :=
  wConstU rNum 1 ;;
  wConstU rDen 1 ;;
  wForLoopU rJ rB 0
    (wIfEqU rJ rA .skip
      (wSubModU rDiff rX rJ rP ;;
       wMulModU rNum rNum rDiff rP ;;
       wSubModU rDiff rA rJ rP ;;
       wMulModU rDen rDen rDiff rP)) ;;
  wConstU rTmp 2 ;;
  wSubU rTmp rP rTmp ;;
  wPowModU rDen rDen rTmp rP ;;
  wMulModU rOut rNum rDen rP

/-- `.skip` satisfies `NoHighScratch k`. -/
theorem nhs_skip {U : ℕ} (k : ℕ) : NoHighScratch (U := U) k .skip :=
  fun _ _ => rfl

private theorem _root_.PNP.ClockedFL93LogSpaceArithCore.WRuns.monoSB {R : ℕ} {p : WProg R}
    {w : List Bool} {ip : ℕ} {regs : Fin R → ℕ} {ok' : Bool} {ip' : ℕ}
    {P : (Fin R → ℕ) → Prop} {S₁ S₂ K₁ K₂ : ℕ}
    (h : WRuns p w ip regs ok' ip' P S₁ K₁) (hS : S₁ ≤ S₂) (hK : K₁ ≤ K₂) :
    WRuns p w ip regs ok' ip' P S₂ K₂ :=
  h.mono (fun _ h => h) hS hK

private theorem clog2_le_self (n : ℕ) : Nat.clog 2 n ≤ n :=
  PNP.FL93InteractiveAlternationTheorem.clog_two_le_self n

/-- `wLagrange1U` is always well-formed. -/
theorem wLagrange1U_wf {U : ℕ} (rOut rB rA rX rP rJ rNum rDen rDiff rTmp : Fin U) :
    (wLagrange1U rOut rB rA rX rP rJ rNum rDen rDiff rTmp).WF = true := by
  unfold wLagrange1U
  have hbody_wf : (wIfEqU rJ rA .skip
      (wSubModU rDiff rX rJ rP ;; wMulModU rNum rNum rDiff rP ;;
       wSubModU rDiff rA rJ rP ;; wMulModU rDen rDen rDiff rP)).WF = true :=
    wIfEqU_wf rJ rA rfl (by simp [WProg.WF, wSubModU_wf, wMulModU_wf])
  have hbody_nhs : NoHighScratch 9 (wIfEqU rJ rA .skip
      (wSubModU rDiff rX rJ rP ;; wMulModU rNum rNum rDiff rP ;;
       wSubModU rDiff rA rJ rP ;; wMulModU rDen rDen rDiff rP)) :=
    wIfEqU_nhs (by decide) rJ rA (nhs_skip 9)
      (NoHighScratch.seq ((wSubModU_nhs _ _ _ _).mono (by decide))
        (NoHighScratch.seq ((wMulModU_nhs _ _ _ _).mono (by decide))
          (NoHighScratch.seq ((wSubModU_nhs _ _ _ _).mono (by decide))
            ((wMulModU_nhs _ _ _ _).mono (by decide)))))
  simp only [WProg.WF, wConstU_wf, wForLoopU_wf rJ rB 0 hbody_wf hbody_nhs,
    wSubU_wf, wPowModU_wf, wMulModU_wf, Bool.and_self]

/-- `wLagrange1U` satisfies `NoHighScratch 10`. -/
theorem wLagrange1U_nhs {U : ℕ} (rOut rB rA rX rP rJ rNum rDen rDiff rTmp : Fin U) :
    NoHighScratch 10 (wLagrange1U rOut rB rA rX rP rJ rNum rDen rDiff rTmp) := by
  have hbody_nhs : NoHighScratch 9 (wIfEqU rJ rA .skip
      (wSubModU rDiff rX rJ rP ;; wMulModU rNum rNum rDiff rP ;;
       wSubModU rDiff rA rJ rP ;; wMulModU rDen rDen rDiff rP)) :=
    wIfEqU_nhs (by decide) rJ rA (nhs_skip 9)
      (NoHighScratch.seq ((wSubModU_nhs _ _ _ _).mono (by decide))
        (NoHighScratch.seq ((wMulModU_nhs _ _ _ _).mono (by decide))
          (NoHighScratch.seq ((wSubModU_nhs _ _ _ _).mono (by decide))
            ((wMulModU_nhs _ _ _ _).mono (by decide)))))
  exact NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
    (NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
      (NoHighScratch.seq (wForLoopU_nhs rJ rB 0 hbody_nhs)
        (NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
          (NoHighScratch.seq ((wSubU_nhs _ _ _).mono (by decide))
            (NoHighScratch.seq ((wPowModU_nhs _ _ _ _).mono (by decide))
              ((wMulModU_nhs _ _ _ _).mono (by decide)))))))

/-- Exact functional and resource specification of `wLagrange1U`. -/
theorem wLagrange1U_runs {U : ℕ} {rOut rB rA rX rP rJ rNum rDen rDiff rTmp : Fin U}
    (hDistinct : ([rOut, rB, rA, rX, rP, rJ, rNum, rDen, rDiff, rTmp] : List (Fin U)).Nodup)
    (w : List Bool) (ip : ℕ) (regs : Fin (U + 12) → ℕ)
    {p B a x : ℕ} [Fact (Nat.Prime p)]
    (hB : regs (uL rB) = B) (hA : regs (uL rA) = a) (hX : regs (uL rX) = x)
    (hP : regs (uL rP) = p) (hBp : B ≤ p) (haB : a < B) (hxp : x < p) :
    let K := max (maxRegVal regs) (p * (p + 1) + 2 * p + 4)
    WRuns (wLagrange1U rOut rB rA rX rP rJ rNum rDen rDiff rTmp) w ip regs true ip
      (fun r' => r' (uL rOut) = ((lagrange1 p B ⟨a, haB⟩).eval (x : ZMod p)).val ∧
        ∀ u : Fin U, u ∉ ([rOut, rJ, rNum, rDen, rDiff, rTmp] : List (Fin U)) →
          r' (uL u) = regs (uL u))
      (200 * (B + 1) * (p + 2) ^ 5 + 400) K := by
  intro K
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq,
    not_false_eq_true, List.nodup_nil, and_true] at hDistinct
  obtain ⟨⟨hOB, hOA, hOX, hOP, hOJ, hON, hOD, hODf, hOT⟩,
    ⟨hBA, hBX, hBP, hBJ, hBN, hBD, hBDf, hBT⟩,
    ⟨hAX, hAP, hAJ, hAN, hAD, hADf, hAT⟩,
    ⟨hXP, hXJ, hXN, hXD, hXDf, hXT⟩,
    ⟨hPJ, hPN, hPD, hPDf, hPT⟩,
    ⟨hJN, hJD, hJDf, hJT⟩,
    ⟨hND, hNDf, hNT⟩,
    ⟨hDDf, hDT⟩,
    hDfT⟩ := hDistinct
  have hK0 : maxRegVal regs ≤ K := le_max_left _ _
  have hpK : p * (p + 1) + 2 * p + 4 ≤ K := le_max_right _ _
  have h1K : 1 ≤ K := by nlinarith only [hpK, hp2]
  have h2K : 2 ≤ K := by nlinarith only [hpK, hp2]
  let Pres (r' : Fin (U + 12) → ℕ) : Prop :=
    ∀ u : Fin U, u ∉ ([rOut, rJ, rNum, rDen, rDiff, rTmp] : List (Fin U)) → r' (uL u) = regs (uL u)
  have hpres_upd : ∀ {r1 r2 : Fin (U + 12) → ℕ} {d : Fin U} {val : ℕ},
      Pres r1 → UserUpd r1 d val r2 →
      d ∈ ([rOut, rJ, rNum, rDen, rDiff, rTmp] : List (Fin U)) → Pres r2 := by
    intro r1 r2 d val hp1 hu hd u hnot
    have hne_d : u ≠ d := fun heq => hnot (heq ▸ hd)
    rw [userUpd_ne hu hne_d, hp1 u hnot]
  have hPres_B : ∀ {r'}, Pres r' → r' (uL rB) = B := fun hp => by
    rw [hp rB (by simp [hOB.symm, hBJ, hBN, hBD, hBDf, hBT]), hB]
  have hPres_A : ∀ {r'}, Pres r' → r' (uL rA) = a := fun hp => by
    rw [hp rA (by simp [hOA.symm, hAJ, hAN, hAD, hADf, hAT]), hA]
  have hPres_X : ∀ {r'}, Pres r' → r' (uL rX) = x := fun hp => by
    rw [hp rX (by simp [hOX.symm, hXJ, hXN, hXD, hXDf, hXT]), hX]
  have hPres_P : ∀ {r'}, Pres r' → r' (uL rP) = p := fun hp => by
    rw [hp rP (by simp [hOP.symm, hPJ, hPN, hPD, hPDf, hPT]), hP]
  let fNum (j : ℕ) : ZMod p := if j = a then 1 else (x : ZMod p) - (j : ZMod p)
  let fDen (j : ℕ) : ZMod p := if j = a then 1 else (a : ZMod p) - (j : ZMod p)
  let UInv (i : ℕ) (u : Fin U → ℕ) : Prop :=
    u rNum = (((List.range i).map fNum).prod).val ∧
    u rDen = (((List.range i).map fDen).prod).val ∧
    ∀ v : Fin U, v ∉ ([rOut, rJ, rNum, rDen, rDiff, rTmp] : List (Fin U)) → u v = regs (uL v)
  have hbody_nhs : NoHighScratch 9 (wIfEqU rJ rA .skip
      (wSubModU rDiff rX rJ rP ;; wMulModU rNum rNum rDiff rP ;;
       wSubModU rDiff rA rJ rP ;; wMulModU rDen rDen rDiff rP)) :=
    wIfEqU_nhs (by decide) rJ rA (nhs_skip 9)
      (NoHighScratch.seq ((wSubModU_nhs _ _ _ _).mono (by decide))
        (NoHighScratch.seq ((wMulModU_nhs _ _ _ _).mono (by decide))
          (NoHighScratch.seq ((wSubModU_nhs _ _ _ _).mono (by decide))
            ((wMulModU_nhs _ _ _ _).mono (by decide)))))
  unfold wLagrange1U
  have s1 := (wConstU_runs rNum 1 w ip regs).monoSB le_rfl (max_le hK0 h1K)
  refine WRuns.seq_sub s1 (by omega) fun r1 hr1 h1K' => ?_
  have hp1 : Pres r1 := hpres_upd (fun _ _ => rfl) hr1 (by simp)
  have s2 := (wConstU_runs rDen 1 w ip r1).monoSB le_rfl (max_le h1K' h1K)
  refine WRuns.seq_sub s2 (by omega) fun r2 hr2 h2K' => ?_
  have hp2' : Pres r2 := hpres_upd hp1 hr2 (by simp)
  have hr2_B : r2 (uL rB) = B := hPres_B hp2'
  have h1val : (1 : ZMod p).val = 1 := ZMod.val_one p
  have hinit : UInv 0 (Function.update (r2 ∘ uL) rJ 0) := by
    refine ⟨?_, ?_, fun v hv => ?_⟩
    · simp [Function.update_of_ne hJN.symm, userUpd_ne hr2 hND, userUpd_self hr1, h1val]
    · simp [Function.update_of_ne hJD.symm, userUpd_self hr2, h1val]
    · have hvJ : v ≠ rJ := fun h => hv (by simp [h])
      simp [Function.update_of_ne hvJ, hp2' v hv]
  have hloop := wForLoopU_runs_pres rJ rB 0 _ hbody_nhs
    (fun _ => true) (fun _ => ip) UInv
    (S_body := 350 * (p + 2) ^ 4 + 300) (K := K) rfl h2K' hinit
    (fun i cur hilt _ hcuri hcurK ⟨hnum_i, hden_i, hpres_i⟩ => by
      dsimp only [Function.comp_apply] at hnum_i hden_i hpres_i
      rw [hr2_B] at hilt
      have hcurP : Pres cur := hpres_i
      have hcA : cur (uL rA) = a := hPres_A hcurP
      have hcX : cur (uL rX) = x := hPres_X hcurP
      have hcP : cur (uL rP) = p := hPres_P hcurP
      have hcNum : cur (uL rNum) < p := by rw [hnum_i]; exact ZMod.val_lt _
      have hcDen : cur (uL rDen) < p := by rw [hden_i]; exact ZMod.val_lt _
      have hip_lt : i < p := lt_of_lt_of_le hilt hBp
      have hStepBr := wIfEqU_runs rJ rA .skip
        (wSubModU rDiff rX rJ rP ;; wMulModU rNum rNum rDiff rP ;;
         wSubModU rDiff rA rJ rP ;; wMulModU rDen rDen rDiff rP)
        w ip cur (ok' := true) (ip' := ip)
        (P := fun nxt => UInv (i + 1) (Function.update (nxt ∘ uL) rJ (i + 1)) ∧ nxt (uL rJ) = i)
        (S_br := 340 * (p + 2) ^ 4 + 250) hcurK
        (fun heq r3 hr3 h3K => by
          have hia : i = a := by rw [hcuri, hcA] at heq; exact heq
          refine ⟨rfl, fun _ => rfl, fun _ => ⟨⟨?_, ?_, ?_⟩, ?_⟩,
            by simp [WProg.eval], by dsimp only [WProg.eval]; exact h3K⟩
          · dsimp only [WProg.eval]
            rw [Function.update_of_ne hJN.symm, Function.comp_apply, hr3, hnum_i,
              List.range_succ, List.map_append, List.prod_append]
            simp [fNum, hia]
          · dsimp only [WProg.eval]
            rw [Function.update_of_ne hJD.symm, Function.comp_apply, hr3, hden_i,
              List.range_succ, List.map_append, List.prod_append]
            simp [fDen, hia]
          · intro v hv
            have hvJ : v ≠ rJ := fun h => hv (by simp [h])
            dsimp only [WProg.eval]
            rw [Function.update_of_ne hvJ, Function.comp_apply, hr3, hcurP v hv]
          · dsimp only [WProg.eval]; rw [hr3, hcuri])
        (fun hne_eq r3 hr3 h3K => by
          have hia : i ≠ a := by rw [hcuri, hcA] at hne_eq; exact hne_eq
          have h3P : Pres r3 := fun u hu => (hr3 u).trans (hcurP u hu)
          have h3X : r3 (uL rX) = x := (hr3 rX).trans hcX
          have h3J : r3 (uL rJ) = i := (hr3 rJ).trans hcuri
          have h3A : r3 (uL rA) = a := (hr3 rA).trans hcA
          have h3p : r3 (uL rP) = p := (hr3 rP).trans hcP
          have h3N : r3 (uL rNum) = cur (uL rNum) := hr3 rNum
          have h3D : r3 (uL rDen) = cur (uL rDen) := hr3 rDen
          have hp4_16 : 16 * (p + 2) ^ 2 ≤ (p + 2) ^ 4 := by
            have h4p : 16 ≤ (p + 2) ^ 2 := by nlinarith only [hp2]
            have hmul := Nat.mul_le_mul_right ((p + 2) ^ 2) h4p
            have h4e : (p + 2) ^ 2 * (p + 2) ^ 2 = (p + 2) ^ 4 := by ring
            omega
          have hSubB1 : 120 * (r3 (uL rX) + r3 (uL rJ) + 2 * r3 (uL rP) + 1) ^ 2 + 80 ≤
              120 * (p + 2) ^ 4 + 80 := by
            rw [h3X, h3J, h3p]
            have h1a : x + i + 2 * p + 1 ≤ 4 * (p + 2) := by omega
            have h1sq : (x + i + 2 * p + 1) ^ 2 ≤ 16 * (p + 2) ^ 2 := by
              have := Nat.pow_le_pow_left h1a 2; nlinarith only [this]
            nlinarith only [h1sq, hp4_16]
          have t1 := (wSubModU_runs rDiff rX rJ rP w ip r3).monoSB hSubB1
            (max_le h3K (by rw [h3X, h3p]; nlinarith only [hpK, hxp]))
          refine WRuns.seq_sub t1 (by omega) fun r4 hr4 h4K => ?_
          have h4Df : r4 (uL rDiff) = ((x : ZMod p) - (i : ZMod p)).val := by
            rw [userUpd_self hr4, h3X, h3J, h3p, zmod_val_sub_mod]
          have h4Df_lt : r4 (uL rDiff) < p := by rw [h4Df]; exact ZMod.val_lt _
          have h4N : r4 (uL rNum) = cur (uL rNum) := by rw [userUpd_ne hr4 hNDf, h3N]
          have h4p : r4 (uL rP) = p := by rw [userUpd_ne hr4 hPDf, h3p]
          have h4A : r4 (uL rA) = a := by rw [userUpd_ne hr4 hADf, h3A]
          have h4J : r4 (uL rJ) = i := by rw [userUpd_ne hr4 hJDf, h3J]
          have h4D : r4 (uL rDen) = cur (uL rDen) := by rw [userUpd_ne hr4 hDDf, h3D]
          have h4P : Pres r4 := hpres_upd h3P hr4 (by simp)
          have hmul1 : r4 (uL rNum) * r4 (uL rDiff) ≤ p * p := by
            rw [h4N]; exact Nat.mul_le_mul (le_of_lt hcNum) (le_of_lt h4Df_lt)
          have hMulB1 : 50 * (r4 (uL rNum) * r4 (uL rDiff) + r4 (uL rNum) + r4 (uL rDiff) +
              r4 (uL rP) + 1) ^ 2 + 25 ≤ 50 * (p + 2) ^ 4 + 25 := by
            rw [h4N, h4p]
            have h3a : cur (uL rNum) * r4 (uL rDiff) + cur (uL rNum) + r4 (uL rDiff) + p + 1 ≤
                (p + 2) ^ 2 := by rw [h4N] at hmul1; nlinarith only [hcNum, h4Df_lt, hmul1]
            have h3sq := Nat.pow_le_pow_left h3a 2
            have h4e : ((p + 2) ^ 2) ^ 2 = (p + 2) ^ 4 := by ring
            omega
          have t2 := (wMulModU_runs rNum rNum rDiff rP w ip r4).monoSB hMulB1
            (max_le h4K (by nlinarith only [hpK, hmul1]))
          refine WRuns.seq_sub t2 (by omega) fun r5 hr5 h5K => ?_
          have h5N : r5 (uL rNum) = (((List.range (i + 1)).map fNum).prod).val := by
            rw [userUpd_self hr5, h4N, h4Df, h4p, hnum_i, List.range_succ,
              List.map_append, List.prod_append]
            simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
              mul_one, fNum, hia, ↓reduceIte]
            rw [← zmod_val_mul_mod (p := p), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          have h5A : r5 (uL rA) = a := by rw [userUpd_ne hr5 hAN, h4A]
          have h5J : r5 (uL rJ) = i := by rw [userUpd_ne hr5 hJN, h4J]
          have h5p : r5 (uL rP) = p := by rw [userUpd_ne hr5 hPN, h4p]
          have h5D : r5 (uL rDen) = cur (uL rDen) := by rw [userUpd_ne hr5 hND.symm, h4D]
          have h5P : Pres r5 := hpres_upd h4P hr5 (by simp)
          have hSubB2 : 120 * (r5 (uL rA) + r5 (uL rJ) + 2 * r5 (uL rP) + 1) ^ 2 + 80 ≤
              120 * (p + 2) ^ 4 + 80 := by
            rw [h5A, h5J, h5p]
            have h2a : a + i + 2 * p + 1 ≤ 4 * (p + 2) := by omega
            have h2sq : (a + i + 2 * p + 1) ^ 2 ≤ 16 * (p + 2) ^ 2 := by
              have := Nat.pow_le_pow_left h2a 2; nlinarith only [this]
            nlinarith only [h2sq, hp4_16]
          have t3 := (wSubModU_runs rDiff rA rJ rP w ip r5).monoSB hSubB2
            (max_le h5K (by rw [h5A, h5p]; nlinarith only [hpK, haB, hBp]))
          refine WRuns.seq_sub t3 (by omega) fun r6 hr6 h6K => ?_
          have h6Df : r6 (uL rDiff) = ((a : ZMod p) - (i : ZMod p)).val := by
            rw [userUpd_self hr6, h5A, h5J, h5p, zmod_val_sub_mod]
          have h6Df_lt : r6 (uL rDiff) < p := by rw [h6Df]; exact ZMod.val_lt _
          have h6D : r6 (uL rDen) = cur (uL rDen) := by rw [userUpd_ne hr6 hDDf, h5D]
          have h6p : r6 (uL rP) = p := by rw [userUpd_ne hr6 hPDf, h5p]
          have h6N : r6 (uL rNum) = (((List.range (i + 1)).map fNum).prod).val := by
            rw [userUpd_ne hr6 hNDf, h5N]
          have h6J : r6 (uL rJ) = i := by rw [userUpd_ne hr6 hJDf, h5J]
          have h6P : Pres r6 := hpres_upd h5P hr6 (by simp)
          have hmul2 : r6 (uL rDen) * r6 (uL rDiff) ≤ p * p := by
            rw [h6D]; exact Nat.mul_le_mul (le_of_lt hcDen) (le_of_lt h6Df_lt)
          have hMulB2 : 50 * (r6 (uL rDen) * r6 (uL rDiff) + r6 (uL rDen) + r6 (uL rDiff) +
              r6 (uL rP) + 1) ^ 2 + 25 ≤ 50 * (p + 2) ^ 4 + 25 := by
            rw [h6D, h6p]
            have h4a : cur (uL rDen) * r6 (uL rDiff) + cur (uL rDen) + r6 (uL rDiff) + p + 1 ≤
                (p + 2) ^ 2 := by rw [h6D] at hmul2; nlinarith only [hcDen, h6Df_lt, hmul2]
            have h4sq := Nat.pow_le_pow_left h4a 2
            have h4e : ((p + 2) ^ 2) ^ 2 = (p + 2) ^ 4 := by ring
            omega
          exact (wMulModU_runs rDen rDen rDiff rP w ip r6).mono
            (fun r7 hr7 => ⟨⟨by
                rw [Function.update_of_ne hJN.symm, Function.comp_apply,
                  userUpd_ne hr7 hND, h6N],
              by rw [Function.update_of_ne hJD.symm, Function.comp_apply,
                  userUpd_self hr7, h6D, h6Df, h6p, hden_i, List.range_succ,
                  List.map_append, List.prod_append]
                 simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
                   mul_one, fDen, hia, ↓reduceIte]
                 rw [← zmod_val_mul_mod (p := p), ZMod.natCast_zmod_val,
                   ZMod.natCast_zmod_val],
              fun v hv => by
                have hvJ : v ≠ rJ := fun h => hv (by simp [h])
                rw [Function.update_of_ne hvJ, Function.comp_apply,
                  hpres_upd h6P hr7 (by simp) v hv]⟩,
              by rw [userUpd_ne hr7 hJD, h6J]⟩)
            (by omega) (max_le h6K (by nlinarith only [hpK, hmul2])))
      exact hStepBr.monoSB (by
        rw [hcuri, hcA]
        have hQ1 : 4 * (p + 2) ≤ (p + 2) ^ 4 := by
          have h3 : 4 ≤ (p + 2) ^ 3 := by
            have h4p : 4 ≤ p + 2 := by omega
            have := Nat.pow_le_pow_left h4p 3; omega
          have := Nat.mul_le_mul_right (p + 2) h3
          have he : (p + 2) ^ 3 * (p + 2) = (p + 2) ^ 4 := by ring
          omega
        nlinarith only [hp_pos, hip_lt, haB, hBp, hQ1]) le_rfl)
  dsimp only at hloop
  rw [hr2_B, show (List.range B).all (fun _ => true) = true by simp] at hloop
  have hBloop : B * (350 * (p + 2) ^ 4 + 300 + 3) + 7 * B + 7 ≤
      B * (200 * (p + 2) ^ 5) + 7 := by
    have h1 : 350 * (p + 2) ^ 4 + 310 ≤ 200 * (p + 2) ^ 5 := by
      have hp4 : 4 * (p + 2) ^ 4 ≤ (p + 2) ^ 5 := by
        rw [show (p + 2) ^ 5 = (p + 2) * (p + 2) ^ 4 by ring]
        exact Nat.mul_le_mul_right _ (by omega)
      have h20 : 310 ≤ 20 * (p + 2) ^ 4 := by
        have : 16 ≤ (p + 2) ^ 4 := by
          have := Nat.pow_le_pow_left (show 4 ≤ p + 2 by omega) 4; omega
        omega
      nlinarith only [hp4, h20]
    have hmul := Nat.mul_le_mul_left B h1
    nlinarith only [hmul]
  have h5_mul : B * (200 * (p + 2) ^ 5) + 200 * (p + 2) ^ 5 = 200 * (B + 1) * (p + 2) ^ 5 := by ring
  have hP5 : (p + 2) ^ 5 ≥ 1024 := by
    have := Nat.pow_le_pow_left (show 4 ≤ p + 2 by omega) 5; omega
  have hQ4 : (p + 2) ^ 4 ≤ (p + 2) ^ 5 := by
    rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have h1le5 : p + 2 ≤ (p + 2) ^ 5 := Nat.le_self_pow (by decide : 5 ≠ 0) (p + 2)
  have hTailBud : (1 + 1) + (1 + 1) + (B * (200 * (p + 2) ^ 5) + 7) + (2 + 1) +
      (20 * (p + 2) + 18) + (75 * (p + 2) ^ 5 + 60) + (50 * (p + 2) ^ 4 + 25) ≤
      200 * (B + 1) * (p + 2) ^ 5 := by
    nlinarith only [h5_mul, hP5, hQ4, h1le5]
  refine WRuns.seq_cut hloop (B * (200 * (p + 2) ^ 5) + 7) hBloop (by omega)
    fun r3 ⟨⟨h3N, h3D, h3P⟩, _⟩ h3K => ?_
  dsimp only [Function.comp_apply] at h3N h3D h3P
  have h3p : r3 (uL rP) = p := hPres_P h3P
  have h3N_lt : r3 (uL rNum) < p := by rw [h3N]; exact ZMod.val_lt _
  have h3D_lt : r3 (uL rDen) < p := by rw [h3D]; exact ZMod.val_lt _
  have sT1 := (wConstU_runs rTmp 2 w ip r3).monoSB le_rfl (max_le h3K h2K)
  refine WRuns.seq_sub sT1 (by omega) fun r4 hr4 h4K => ?_
  have h4P : Pres r4 := hpres_upd h3P hr4 (by simp)
  have h4p : r4 (uL rP) = p := hPres_P h4P
  have h4t : r4 (uL rTmp) = 2 := userUpd_self hr4
  have h4N : r4 (uL rNum) = r3 (uL rNum) := userUpd_ne hr4 hNT
  have h4D : r4 (uL rDen) = r3 (uL rDen) := userUpd_ne hr4 hDT
  have sT2 := (wSubU_runs rTmp rP rTmp w ip r4).monoSB
    (S₂ := 20 * (p + 2) + 18) (by rw [h4p, h4t]; omega) h4K
  refine WRuns.seq_sub sT2 (by omega) fun r5 hr5 h5K => ?_
  have h5P : Pres r5 := hpres_upd h4P hr5 (by simp)
  have h5p : r5 (uL rP) = p := hPres_P h5P
  have h5t : r5 (uL rTmp) = p - 2 := by rw [userUpd_self hr5, h4p, h4t]
  have h5N : r5 (uL rNum) = r3 (uL rNum) := by rw [userUpd_ne hr5 hNT, h4N]
  have h5D : r5 (uL rDen) = r3 (uL rDen) := by rw [userUpd_ne hr5 hDT, h4D]
  have h5K_pow : p * (r3 (uL rDen) + 1) + 1 ≤ K := by
    have hmul := Nat.mul_le_mul_left p (show r3 (uL rDen) + 1 ≤ p + 1 by omega)
    nlinarith only [hpK, hmul]
  have hPowSt : 70 * (r5 (uL rTmp) + 1) *
      (r5 (uL rP) * (r5 (uL rDen) + 1) + r5 (uL rP) + 2) ^ 2 + 60 ≤
      75 * (p + 2) ^ 5 + 60 := by
    rw [h5t, h5p, h5D]
    have h1 : p * (r3 (uL rDen) + 1) + p + 2 ≤ (p + 2) ^ 2 := by
      have := Nat.mul_le_mul_left p (show r3 (uL rDen) + 1 ≤ p + 1 by omega)
      nlinarith only [this]
    have h2 : (p * (r3 (uL rDen) + 1) + p + 2) ^ 2 ≤ (p + 2) ^ 4 := by
      have := Nat.pow_le_pow_left h1 2
      have h4e : ((p + 2) ^ 2) ^ 2 = (p + 2) ^ 4 := by ring
      omega
    have h3 : (p - 2 + 1) * (p * (r3 (uL rDen) + 1) + p + 2) ^ 2 ≤ (p + 2) * (p + 2) ^ 4 :=
      Nat.mul_le_mul (by omega) h2
    have h5e : (p + 2) * (p + 2) ^ 4 = (p + 2) ^ 5 := by ring
    nlinarith only [h3, h5e]
  have sPow := (wPowModU_runs rDen rDen rTmp rP w ip r5 (by rw [h5p]; exact hp_pos)).monoSB
    hPowSt (max_le h5K (by rw [h5D, h5p]; exact h5K_pow))
  refine WRuns.seq_sub sPow (by omega) fun r6 hr6 h6K => ?_
  have h6P : Pres r6 := hpres_upd h5P hr6 (by simp)
  have h6p : r6 (uL rP) = p := hPres_P h6P
  have h6N : r6 (uL rNum) = r3 (uL rNum) := by rw [userUpd_ne hr6 hND, h5N]
  have h6D : r6 (uL rDen) = ((((List.range B).map fDen).prod) ^ (p - 2)).val := by
    rw [userUpd_self hr6, h5D, h5t, h5p, h3D, ← zmod_val_pow_mod (p := p),
      ZMod.natCast_zmod_val]
  have h6D_lt : r6 (uL rDen) < p := by rw [h6D]; exact ZMod.val_lt _
  have h6K_mul : r6 (uL rNum) * r6 (uL rDen) ≤ K := by
    rw [h6N]
    have := Nat.mul_le_mul (le_of_lt h3N_lt) (le_of_lt h6D_lt)
    nlinarith only [hpK, this]
  have hMulSt : 50 * (r6 (uL rNum) * r6 (uL rDen) + r6 (uL rNum) +
      r6 (uL rDen) + r6 (uL rP) + 1) ^ 2 + 25 ≤ 50 * (p + 2) ^ 4 + 25 := by
    rw [h6N, h6p]
    have hm := Nat.mul_le_mul (le_of_lt h3N_lt) (le_of_lt h6D_lt)
    have h1 : r3 (uL rNum) * r6 (uL rDen) + r3 (uL rNum) + r6 (uL rDen) + p + 1 ≤
        (p + 2) ^ 2 := by nlinarith only [hm, h3N_lt, h6D_lt]
    have h2 := Nat.pow_le_pow_left h1 2
    have h4e : ((p + 2) ^ 2) ^ 2 = (p + 2) ^ 4 := by ring
    omega
  exact (wMulModU_runs rOut rNum rDen rP w ip r6).mono
    (fun r7 hr7 => ⟨by
        rw [userUpd_self hr7, h6N, h6D, h6p, h3N, ← zmod_val_mul_mod (p := p),
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        have hlag := lagrange1_eval_eq_num_mul_den_inv hBp ⟨a, haB⟩ (x : ZMod p)
        rw [hlag.2]
        congr 2
        · rw [← fin_prod_range B fNum]
          refine Finset.prod_congr rfl fun b _ => ?_
          dsimp only [fNum]; by_cases hba : b = ⟨a, haB⟩
          · subst hba; simp
          · have hne' : b.val ≠ a := fun h => hba (Fin.ext h)
            simp [hba, hne']
        · congr 1; rw [← fin_prod_range B fDen]
          refine Finset.prod_congr rfl fun b _ => ?_
          dsimp only [fDen]; by_cases hba : b = ⟨a, haB⟩
          · subst hba; simp
          · have hne' : b.val ≠ a := fun h => hba (Fin.ext h)
            simp [hba, hne'],
      hpres_upd h6P hr7 (by simp)⟩)
    (by omega) (max_le h6K h6K_mul)

/-- Random-access chunk reader (`NoHighScratch 9`): rewinds `inPos` (using `curIpReg`), skips to
1-based `posReg`, reads `bReg` big-endian bits into `dst`, and updates `curIpReg := posReg + bReg`. -/
def wReadChunkAtU {U : ℕ} (dst posReg bReg curIpReg : Fin U) : WProg (U + 12) :=
  wRewindLeftU curIpReg ;;
  wSkipRightU posReg ;;
  wReadBitsU dst bReg ;;
  wAddU curIpReg posReg bReg

/-- `wReadChunkAtU` is always well-formed. -/
theorem wReadChunkAtU_wf {U : ℕ} (dst posReg bReg curIpReg : Fin U) :
    (wReadChunkAtU dst posReg bReg curIpReg).WF = true := by
  simp [wReadChunkAtU, WProg.WF, wRewindLeftU_wf, wSkipRightU_wf, wReadBitsU_wf, wAddU_wf]

/-- `wReadChunkAtU` satisfies `NoHighScratch 9`. -/
theorem wReadChunkAtU_nhs {U : ℕ} (dst posReg bReg curIpReg : Fin U) :
    NoHighScratch 9 (wReadChunkAtU dst posReg bReg curIpReg) :=
  NoHighScratch.seq (wRewindLeftU_nhs _)
    (NoHighScratch.seq (wSkipRightU_nhs _)
      (NoHighScratch.seq (wReadBitsU_nhs _ _) ((wAddU_nhs _ _ _).mono (by decide))))

/-- Exact functional and resource specification of `wReadChunkAtU`. -/
theorem wReadChunkAtU_runs {U : ℕ} {dst posReg bReg curIpReg : Fin U}
    (hd_pos : dst ≠ posReg) (hd_b : dst ≠ bReg) (hd_ip : dst ≠ curIpReg)
    (w : List Bool) (ip pos b v : ℕ) (regs : Fin (U + 12) → ℕ)
    (hip : regs (uL curIpReg) = ip) (hpos : regs (uL posReg) = pos) (hb : regs (uL bReg) = b)
    (hpos1 : 1 ≤ pos) (hle : pos + b ≤ w.length + 1) (hbv : v < 2 ^ b)
    (hbits : ∀ j < b, w[pos - 1 + j]? = GetElem?.getElem? (encBitsBE b v) j) :
    let K := max (maxRegVal regs) (max v (pos + b))
    WRuns (wReadChunkAtU dst posReg bReg curIpReg) w ip regs true (pos + b)
      (fun r' => r' (uL dst) = v ∧ r' (uL curIpReg) = pos + b ∧
        ∀ u : Fin U, u ≠ dst → u ≠ curIpReg → r' (uL u) = regs (uL u))
      (40 * (ip + pos + b + 2) * (v + 2) + 50) K := by
  intro K
  have hK0 : maxRegVal regs ≤ K := le_max_left _ _
  have hvK : v ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hpbK : pos + b ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have hRCBud : (10 * ip + 7) + ((10 * pos + 7) + ((20 * (b + 1) * (v + 2) + 12) +
      (14 * (pos + b) + 14))) ≤ 40 * (ip + pos + b + 2) * (v + 2) + 50 := by
    have hb1 : 20 * (b + 1) * (v + 2) ≤ 20 * (ip + pos + b + 2) * (v + 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have hlin : 10 * ip + 10 * pos + 14 * (pos + b) ≤ 24 * (ip + pos + b + 2) := by omega
    have hlin2 : 24 * (ip + pos + b + 2) ≤ 12 * (ip + pos + b + 2) * (v + 2) := by
      nlinarith only [hlin]
    nlinarith only [hb1, hlin, hlin2]
  unfold wReadChunkAtU
  have hfull : WRuns
      (wRewindLeftU curIpReg ;; wSkipRightU posReg ;;
        wReadBitsU dst bReg ;; wAddU curIpReg posReg bReg)
      w ip regs true (pos + b)
      (fun r' => r' (uL dst) = v ∧ r' (uL curIpReg) = pos + b ∧
        ∀ u : Fin U, u ≠ dst → u ≠ curIpReg → r' (uL u) = regs (uL u))
      ((10 * ip + 7) + ((10 * pos + 7) + ((20 * (b + 1) * (v + 2) + 12) +
        (14 * (pos + b) + 14)))) K := by
    have s1 := wRewindLeftU_runs curIpReg w ip regs (by rw [hip])
    rw [hip] at s1
    have s1' : WRuns (wRewindLeftU curIpReg) w ip regs true 0 (UserPreserved regs) (10 * ip + 7) K :=
      s1.mono (fun _ h => h) le_rfl hK0
    refine WRuns.seq_true_k s1' fun r1 hr1 h1K => ?_
    have h1pos : r1 (uL posReg) = pos := (hr1 posReg).trans hpos
    have s2 := wSkipRightU_runs posReg w 0 r1 (by rw [h1pos]; omega)
    dsimp only at s2
    rw [h1pos, Nat.zero_add] at s2
    have s2' : WRuns (wSkipRightU posReg) w 0 r1 true pos (UserPreserved r1) (10 * pos + 7) K :=
      s2.mono (fun _ h => h) le_rfl h1K
    refine WRuns.seq_true_k s2' fun r2 hr2 h2K => ?_
    have h2u : UserPreserved regs r2 := fun u => (hr2 u).trans (hr1 u)
    have h2b : r2 (uL bReg) = b := (h2u bReg).trans hb
    have h2pos : r2 (uL posReg) = pos := (h2u posReg).trans hpos
    have s3 := wReadBitsU_runs dst bReg w pos v r2 hpos1 (by rw [h2b]; exact hbv)
      (by rw [h2b]; exact hbits)
    rw [h2b] at s3
    have s3' : WRuns (wReadBitsU dst bReg) w pos r2 true (pos + b) (UserUpd r2 dst v)
        (20 * (b + 1) * (v + 2) + 12) K :=
      s3.mono (fun _ h => h) le_rfl (max_le h2K hvK)
    refine WRuns.seq_true_k s3' fun r3 hr3 h3K => ?_
    have h3pos : r3 (uL posReg) = pos := by rw [userUpd_ne hr3 hd_pos.symm, h2pos]
    have h3b : r3 (uL bReg) = b := by rw [userUpd_ne hr3 hd_b.symm, h2b]
    exact (wAddU_runs curIpReg posReg bReg w (pos + b) r3).mono
      (fun r4 hr4 => ⟨by rw [userUpd_ne hr4 hd_ip, userUpd_self hr3],
        by rw [userUpd_self hr4, h3pos, h3b],
        fun u hud hui => by
          rw [userUpd_ne hr4 hui, userUpd_ne hr3 hud, h2u u]⟩)
      (by rw [h3pos, h3b]) (max_le h3K (by rw [h3pos, h3b]; exact hpbK))
  exact hfull.mono (fun _ h => h) hRCBud le_rfl

/-- Streaming evaluation of a prover message polynomial `g(z) mod p` directly from `encIPTranscript`
starting at 1-based position `rMsgBase` (`NoHighScratch 10`, uses `wForLoopU` slot `0`). -/
def wEvalPolyAtU {U : ℕ} (rOut rZ rMsgBase rMChunks rBP rP rCurIp rJ rPow rPos rCoeff rTerm : Fin U) :
    WProg (U + 12) :=
  wConstU rOut 0 ;;
  wConstU rPow 1 ;;
  wCopyU rPos rMsgBase ;;
  wForLoopU rJ rMChunks 0
    (wReadChunkAtU rCoeff rPos rBP rCurIp ;;
     wAddU rPos rPos rBP ;;
     wMulModU rTerm rCoeff rPow rP ;;
     wAddModU rOut rOut rTerm rP ;;
     wMulModU rPow rPow rZ rP)

/-- `wEvalPolyAtU` is always well-formed. -/
theorem wEvalPolyAtU_wf {U : ℕ}
    (rOut rZ rMsgBase rMChunks rBP rP rCurIp rJ rPow rPos rCoeff rTerm : Fin U) :
    (wEvalPolyAtU rOut rZ rMsgBase rMChunks rBP rP rCurIp rJ rPow rPos rCoeff rTerm).WF = true := by
  unfold wEvalPolyAtU
  have hbw : (wReadChunkAtU rCoeff rPos rBP rCurIp ;; wAddU rPos rPos rBP ;;
      wMulModU rTerm rCoeff rPow rP ;; wAddModU rOut rOut rTerm rP ;;
      wMulModU rPow rPow rZ rP).WF = true := by
    simp [WProg.WF, wReadChunkAtU_wf, wAddU_wf, wMulModU_wf, wAddModU_wf]
  have hbn : NoHighScratch 9 (wReadChunkAtU rCoeff rPos rBP rCurIp ;; wAddU rPos rPos rBP ;;
      wMulModU rTerm rCoeff rPow rP ;; wAddModU rOut rOut rTerm rP ;;
      wMulModU rPow rPow rZ rP) :=
    NoHighScratch.seq (wReadChunkAtU_nhs _ _ _ _)
      (NoHighScratch.seq ((wAddU_nhs _ _ _).mono (by decide))
        (NoHighScratch.seq ((wMulModU_nhs _ _ _ _).mono (by decide))
          (NoHighScratch.seq ((wAddModU_nhs _ _ _ _).mono (by decide))
            ((wMulModU_nhs _ _ _ _).mono (by decide)))))
  simp only [WProg.WF, wConstU_wf, wCopyU_wf, wForLoopU_wf rJ rMChunks 0 hbw hbn, Bool.and_self]

/-- `wEvalPolyAtU` satisfies `NoHighScratch 10`. -/
theorem wEvalPolyAtU_nhs {U : ℕ}
    (rOut rZ rMsgBase rMChunks rBP rP rCurIp rJ rPow rPos rCoeff rTerm : Fin U) :
    NoHighScratch 10
      (wEvalPolyAtU rOut rZ rMsgBase rMChunks rBP rP rCurIp rJ rPow rPos rCoeff rTerm) := by
  have hbn : NoHighScratch 9 (wReadChunkAtU rCoeff rPos rBP rCurIp ;; wAddU rPos rPos rBP ;;
      wMulModU rTerm rCoeff rPow rP ;; wAddModU rOut rOut rTerm rP ;;
      wMulModU rPow rPow rZ rP) :=
    NoHighScratch.seq (wReadChunkAtU_nhs _ _ _ _)
      (NoHighScratch.seq ((wAddU_nhs _ _ _).mono (by decide))
        (NoHighScratch.seq ((wMulModU_nhs _ _ _ _).mono (by decide))
          (NoHighScratch.seq ((wAddModU_nhs _ _ _ _).mono (by decide))
            ((wMulModU_nhs _ _ _ _).mono (by decide)))))
  exact NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
    (NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
      (NoHighScratch.seq ((wCopyU_nhs _ _).mono (by decide))
        (wForLoopU_nhs rJ rMChunks 0 hbn)))

/-- Exact specification of `wEvalPolyAtU` on a radix-`p` message `m : Fin (p ^ (D + 1))` stored at
1-based tape position `msgBase` in `w`. -/
theorem wEvalPolyAtU_runs {U : ℕ}
    {rOut rZ rMsgBase rMChunks rBP rP rCurIp rJ rPow rPos rCoeff rTerm : Fin U}
    (hDistinct : ([rOut, rZ, rMsgBase, rMChunks, rBP, rP, rCurIp, rJ, rPow, rPos, rCoeff, rTerm] :
      List (Fin U)).Nodup)
    (w : List Bool) (ip msgBase D p z : ℕ) [Fact (Nat.Prime p)]
    (m : Fin (p ^ (D + 1))) (regs : Fin (U + 12) → ℕ)
    (hZ : regs (uL rZ) = z) (hMB : regs (uL rMsgBase) = msgBase)
    (hMC : regs (uL rMChunks) = D + 1) (hBP : regs (uL rBP) = chunkBits p)
    (hP : regs (uL rP) = p) (hIp : regs (uL rCurIp) = ip)
    (hzp : z < p) (hmb1 : 1 ≤ msgBase)
    (hEndLe : msgBase + (D + 1) * chunkBits p ≤ w.length + 1)
    (hIpLe : ip ≤ w.length + 1)
    (hChunk : ∀ (j : Fin (D + 1)) (k : ℕ), k < chunkBits p →
      w[msgBase - 1 + j.val * chunkBits p + k]? =
        GetElem?.getElem? (encBitsBE (chunkBits p) (digitAt p m.val j.val)) k) :
    let K := max (maxRegVal regs) (max (p * p + 2 * p + 4) (w.length + 2))
    let ipEnd := msgBase + (D + 1) * chunkBits p
    WRuns (wEvalPolyAtU rOut rZ rMsgBase rMChunks rBP rP rCurIp rJ rPow rPos rCoeff rTerm)
      w ip regs true ipEnd
      (fun r' => r' (uL rOut) = ((decodePoly p D (radixToFL93Msg p D m)).eval (z : ZMod p)).val ∧
        r' (uL rCurIp) = ipEnd ∧
        ∀ u : Fin U, u ∉ ([rOut, rCurIp, rJ, rPow, rPos, rCoeff, rTerm] : List (Fin U)) →
          r' (uL u) = regs (uL u))
      ((D + 1) * (200 * (p + 2) ^ 4 + 100 * (w.length + p + 4) * (p + 2) + 200) +
        30 * (msgBase + 2)) K := by
  intro K ipEnd
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have hbP_le_p : chunkBits p ≤ p := by
    unfold chunkBits
    have := clog2_le_self p; omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq,
    not_false_eq_true, List.nodup_nil, and_true] at hDistinct
  obtain ⟨⟨hOZ, hOMB, hOMC, hOBP, hOP, hOIp, hOJ, hOPw, hOPs, hOCf, hOTm⟩,
    ⟨hZMB, hZMC, hZBP, hZP, hZIp, hZJ, hZPw, hZPs, hZCf, hZTm⟩,
    ⟨hMBMC, hMBBP, hMBP, hMBIp, hMBJ, hMBPw, hMBPs, hMBCf, hMBTm⟩,
    ⟨hMCBP, hMCP, hMCIp, hMCJ, hMCPw, hMCPs, hMCCf, hMCTm⟩,
    ⟨hBPP, hBPIp, hBPJ, hBPPw, hBPPs, hBPCf, hBPTm⟩,
    ⟨hPIp, hPJ, hPPw, hPPs, hPCf, hPTm⟩,
    ⟨hIpJ, hIpPw, hIpPs, hIpCf, hIpTm⟩,
    ⟨hJPw, hJPs, hJCf, hJTm⟩,
    ⟨hPwPs, hPwCf, hPwTm⟩,
    ⟨hPsCf, hPsTm⟩,
    hCfTm⟩ := hDistinct
  have hK0 : maxRegVal regs ≤ K := le_max_left _ _
  have hpK : p * p + 2 * p + 4 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hwK : w.length + 2 ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  let Pres (r' : Fin (U + 12) → ℕ) : Prop :=
    ∀ u : Fin U, u ∉ ([rOut, rCurIp, rJ, rPow, rPos, rCoeff, rTerm] : List (Fin U)) →
      r' (uL u) = regs (uL u)
  have hpres_upd : ∀ {r1 r2 : Fin (U + 12) → ℕ} {d : Fin U} {val : ℕ},
      Pres r1 → UserUpd r1 d val r2 →
      d ∈ ([rOut, rCurIp, rJ, rPow, rPos, rCoeff, rTerm] : List (Fin U)) → Pres r2 := by
    intro r1 r2 d val hp1 hu hd u hnot
    have hne_d : u ≠ d := fun heq => hnot (heq ▸ hd)
    rw [userUpd_ne hu hne_d, hp1 u hnot]
  have hPres_Z : ∀ {r'}, Pres r' → r' (uL rZ) = z := fun hp => by
    rw [hp rZ (by simp [hOZ.symm, hZIp, hZJ, hZPw, hZPs, hZCf, hZTm]), hZ]
  have hPres_MC : ∀ {r'}, Pres r' → r' (uL rMChunks) = D + 1 := fun hp => by
    rw [hp rMChunks (by simp [hOMC.symm, hMCIp, hMCJ, hMCPw, hMCPs, hMCCf, hMCTm]), hMC]
  have hPres_BP : ∀ {r'}, Pres r' → r' (uL rBP) = chunkBits p := fun hp => by
    rw [hp rBP (by simp [hOBP.symm, hBPIp, hBPJ, hBPPw, hBPPs, hBPCf, hBPTm]), hBP]
  have hPres_P : ∀ {r'}, Pres r' → r' (uL rP) = p := fun hp => by
    rw [hp rP (by simp [hOP.symm, hPIp, hPJ, hPPw, hPPs, hPCf, hPTm]), hP]
  let fTerm (j : ℕ) : ZMod p := ((digitAt p m.val j : ℕ) : ZMod p) * (z : ZMod p) ^ j
  let ipStep (i : ℕ) : ℕ := if i = 0 then ip else msgBase + i * chunkBits p
  let UInv (i : ℕ) (u : Fin U → ℕ) : Prop :=
    u rOut = (((List.range i).map fTerm).sum).val ∧
    u rPow = ((z : ZMod p) ^ i).val ∧
    u rPos = msgBase + i * chunkBits p ∧
    u rCurIp = ipStep i ∧
    ∀ v : Fin U, v ∉ ([rOut, rCurIp, rJ, rPow, rPos, rCoeff, rTerm] : List (Fin U)) →
      u v = regs (uL v)
  have hbn : NoHighScratch 9 (wReadChunkAtU rCoeff rPos rBP rCurIp ;; wAddU rPos rPos rBP ;;
      wMulModU rTerm rCoeff rPow rP ;; wAddModU rOut rOut rTerm rP ;;
      wMulModU rPow rPow rZ rP) :=
    NoHighScratch.seq (wReadChunkAtU_nhs _ _ _ _)
      (NoHighScratch.seq ((wAddU_nhs _ _ _).mono (by decide))
        (NoHighScratch.seq ((wMulModU_nhs _ _ _ _).mono (by decide))
          (NoHighScratch.seq ((wAddModU_nhs _ _ _ _).mono (by decide))
            ((wMulModU_nhs _ _ _ _).mono (by decide)))))
  unfold wEvalPolyAtU
  have s1 := (wConstU_runs rOut 0 w ip regs).monoSB le_rfl (max_le hK0 (by omega))
  refine WRuns.seq_sub s1 (by omega) fun r1 hr1 h1K => ?_
  have hp1 : Pres r1 := hpres_upd (fun _ _ => rfl) hr1 (by simp)
  have s2 := (wConstU_runs rPow 1 w ip r1).monoSB le_rfl
    (max_le h1K (by nlinarith only [hpK, hp2]))
  refine WRuns.seq_sub s2 (by omega) fun r2 hr2 h2K => ?_
  have hp2' : Pres r2 := hpres_upd hp1 hr2 (by simp)
  have h2MB : r2 (uL rMsgBase) = msgBase := by
    rw [hp2' rMsgBase (by simp [hOMB.symm, hMBIp, hMBJ, hMBPw, hMBPs, hMBCf, hMBTm]), hMB]
  have s3 := (wCopyU_runs rPos rMsgBase w ip r2).monoSB (by rw [h2MB]) h2K
  refine WRuns.seq_sub s3 (by omega) fun r3 hr3 h3K => ?_
  have hp3 : Pres r3 := hpres_upd hp2' hr3 (by simp)
  have h3MC : r3 (uL rMChunks) = D + 1 := hPres_MC hp3
  have h1val : (1 : ZMod p).val = 1 := ZMod.val_one p
  have hinit : UInv 0 (Function.update (r3 ∘ uL) rJ 0) := by
    refine ⟨?_, ?_, ?_, ?_, fun v hv => ?_⟩
    · simp [Function.update_of_ne hOJ, userUpd_ne hr3 hOPs, userUpd_ne hr2 hOPw,
        userUpd_self hr1]
    · simp [Function.update_of_ne hJPw.symm, userUpd_ne hr3 hPwPs, userUpd_self hr2, h1val]
    · simp [Function.update_of_ne hJPs.symm, userUpd_self hr3, h2MB]
    · simp [Function.update_of_ne hIpJ, userUpd_ne hr3 hIpPs, userUpd_ne hr2 hIpPw,
        userUpd_ne hr1 hOIp.symm, hIp, ipStep]
    · have hvJ : v ≠ rJ := fun h => hv (by simp [h])
      simp [Function.update_of_ne hvJ, hp3 v hv]
  have hloop := wForLoopU_runs_pres rJ rMChunks 0 _ hbn
    (fun _ => true) ipStep UInv
    (S_body := 200 * (p + 2) ^ 4 + 100 * (w.length + p + 4) * (p + 2) + 180)
    (K := K) rfl h3K hinit
    (fun i cur hilt _ hcuri hcurK ⟨hOut_i, hPow_i, hPos_i, hIp_i, hPres_i⟩ => by
      dsimp only [Function.comp_apply] at hOut_i hPow_i hPos_i hIp_i hPres_i
      rw [h3MC] at hilt
      have hcZ : cur (uL rZ) = z := hPres_Z hPres_i
      have hcBP : cur (uL rBP) = chunkBits p := hPres_BP hPres_i
      have hcP : cur (uL rP) = p := hPres_P hPres_i
      have hcOut_lt : cur (uL rOut) < p := by rw [hOut_i]; exact ZMod.val_lt _
      have hcPow_lt : cur (uL rPow) < p := by rw [hPow_i]; exact ZMod.val_lt _
      have hdig_lt : digitAt p m.val i < p := digitAt_lt hp_pos m.val i
      have hpos_end : msgBase + i * chunkBits p + chunkBits p ≤ w.length + 1 := by
        have hmul : (i + 1) * chunkBits p ≤ (D + 1) * chunkBits p :=
          Nat.mul_le_mul_right _ hilt
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      have hip_cur_le : ipStep i ≤ w.length + 1 := by
        dsimp only [ipStep]; split_ifs
        · exact hIpLe
        · omega
      have hip_next : msgBase + i * chunkBits p + chunkBits p = ipStep (i + 1) := by
        dsimp only [ipStep]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; ring
      have hbits_i : ∀ k < chunkBits p,
          w[msgBase + i * chunkBits p - 1 + k]? =
            GetElem?.getElem? (encBitsBE (chunkBits p) (digitAt p m.val i)) k := by
        intro k hk
        rw [show msgBase + i * chunkBits p - 1 + k =
            msgBase - 1 + i * chunkBits p + k by omega]
        exact hChunk ⟨i, hilt⟩ k hk
      have hR1 : 40 * (ipStep i + (msgBase + i * chunkBits p) + chunkBits p + 2) *
          (digitAt p m.val i + 2) + 50 ≤
          40 * (2 * w.length + p + 4) * (p + 2) + 50 := by
        have h1 : ipStep i + (msgBase + i * chunkBits p) + chunkBits p + 2 ≤
            2 * w.length + p + 4 := by omega
        have h2 : digitAt p m.val i + 2 ≤ p + 2 := by omega
        have := Nat.mul_le_mul h1 h2; nlinarith only [this]
      have hR2 : 14 * (msgBase + i * chunkBits p + chunkBits p) + 14 ≤
          14 * (w.length + 1) + 14 := by omega
      have hR12 : 40 * (2 * w.length + p + 4) * (p + 2) + 14 * (w.length + 1) ≤
          100 * (w.length + p + 4) * (p + 2) := by
        have h1 : 40 * (2 * w.length + p + 4) * (p + 2) =
            80 * w.length * (p + 2) + 40 * (p + 4) * (p + 2) := by ring
        have h2 : 100 * (w.length + p + 4) * (p + 2) =
            100 * w.length * (p + 2) + 100 * (p + 4) * (p + 2) := by ring
        have h3 : 14 * (w.length + 1) ≤
            20 * w.length * (p + 2) + 60 * (p + 4) * (p + 2) := by nlinarith only [hp2]
        nlinarith only [h1, h2, h3]
      have hBodyBud : (40 * (2 * w.length + p + 4) * (p + 2) + 50) +
          (14 * (w.length + 1) + 14) + (50 * (p + 2) ^ 4 + 25) +
          (45 * (p + 2) ^ 4 + 20) + (50 * (p + 2) ^ 4 + 25) ≤
          200 * (p + 2) ^ 4 + 100 * (w.length + p + 4) * (p + 2) + 180 := by
        have h0 : 0 ≤ (p + 2) ^ 4 := Nat.zero_le _
        omega
      have t1 := (wReadChunkAtU_runs hPsCf.symm hBPCf.symm hIpCf.symm w (ipStep i)
        (msgBase + i * chunkBits p) (chunkBits p) (digitAt p m.val i) cur
        hIp_i hPos_i hcBP (by omega) hpos_end (lt_two_pow_chunkBits hdig_lt) hbits_i).monoSB
        hR1 (max_le hcurK (max_le (by omega) (by omega)))
      rw [hip_next] at t1
      refine WRuns.seq_sub t1 (by omega) fun r4 ⟨h4Cf, h4Ip, h4oth⟩ h4K => ?_
      have h4Pos : r4 (uL rPos) = msgBase + i * chunkBits p := by
        rw [h4oth rPos hPsCf hIpPs.symm, hPos_i]
      have h4BP : r4 (uL rBP) = chunkBits p := by
        rw [h4oth rBP hBPCf hBPIp, hcBP]
      have h4Out : r4 (uL rOut) = cur (uL rOut) := h4oth rOut hOCf hOIp
      have h4Pow : r4 (uL rPow) = cur (uL rPow) := h4oth rPow hPwCf hIpPw.symm
      have h4P : r4 (uL rP) = p := by rw [h4oth rP hPCf hPIp, hcP]
      have h4Z : r4 (uL rZ) = z := by rw [h4oth rZ hZCf hZIp, hcZ]
      have h4J : r4 (uL rJ) = i := by rw [h4oth rJ hJCf hIpJ.symm, hcuri]
      have h4Pres : Pres r4 := fun u hu => by
        rw [h4oth u (fun h => hu (by simp [h])) (fun h => hu (by simp [h])), hPres_i u hu]
      have t2 := (wAddU_runs rPos rPos rBP w (ipStep (i + 1)) r4).monoSB
        (S₂ := 14 * (w.length + 1) + 14) (by rw [h4Pos, h4BP]; exact hR2)
        (max_le h4K (by rw [h4Pos, h4BP]; omega))
      refine WRuns.seq_sub t2 (by omega) fun r5 hr5 h5K => ?_
      have h5Pos : r5 (uL rPos) = msgBase + (i + 1) * chunkBits p := by
        rw [userUpd_self hr5, h4Pos, h4BP, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      have h5Cf : r5 (uL rCoeff) = digitAt p m.val i := by
        rw [userUpd_ne hr5 hPsCf.symm, h4Cf]
      have h5Pow : r5 (uL rPow) = cur (uL rPow) := by rw [userUpd_ne hr5 hPwPs, h4Pow]
      have h5P : r5 (uL rP) = p := by rw [userUpd_ne hr5 hPPs, h4P]
      have h5Out : r5 (uL rOut) = cur (uL rOut) := by rw [userUpd_ne hr5 hOPs, h4Out]
      have h5Z : r5 (uL rZ) = z := by rw [userUpd_ne hr5 hZPs, h4Z]
      have h5Ip : r5 (uL rCurIp) = ipStep (i + 1) := by rw [userUpd_ne hr5 hIpPs, h4Ip]
      have h5J : r5 (uL rJ) = i := by rw [userUpd_ne hr5 hJPs, h4J]
      have h5Pres : Pres r5 := hpres_upd h4Pres hr5 (by simp)
      have h5K_m : r5 (uL rCoeff) * r5 (uL rPow) ≤ K := by
        rw [h5Cf, h5Pow]
        have := Nat.mul_le_mul (le_of_lt hdig_lt) (le_of_lt hcPow_lt)
        nlinarith only [hpK, this]
      have hA : 50 * (r5 (uL rCoeff) * r5 (uL rPow) + r5 (uL rCoeff) + r5 (uL rPow) +
          r5 (uL rP) + 1) ^ 2 + 25 ≤ 50 * (p + 2) ^ 4 + 25 := by
        rw [h5Cf, h5Pow, h5P]
        have hm := Nat.mul_le_mul (le_of_lt hdig_lt) (le_of_lt hcPow_lt)
        have h1 : digitAt p m.val i * cur (uL rPow) + digitAt p m.val i + cur (uL rPow) + p + 1 ≤
            (p + 2) ^ 2 := by nlinarith only [hdig_lt, hcPow_lt, hm]
        have h2 := Nat.pow_le_pow_left h1 2
        have h4e : ((p + 2) ^ 2) ^ 2 = (p + 2) ^ 4 := by ring
        omega
      have t3 := (wMulModU_runs rTerm rCoeff rPow rP w (ipStep (i + 1)) r5).monoSB hA
        (max_le h5K h5K_m)
      refine WRuns.seq_sub t3 (by omega) fun r6 hr6 h6K => ?_
      have h6Tm : r6 (uL rTerm) = (fTerm i).val := by
        rw [userUpd_self hr6, h5Cf, h5Pow, h5P, hPow_i, ← zmod_val_mul_mod (p := p),
          ZMod.natCast_zmod_val]
      have h6Tm_lt : r6 (uL rTerm) < p := by rw [h6Tm]; exact ZMod.val_lt _
      have h6Out : r6 (uL rOut) = cur (uL rOut) := by rw [userUpd_ne hr6 hOTm, h5Out]
      have h6P : r6 (uL rP) = p := by rw [userUpd_ne hr6 hPTm, h5P]
      have h6Pow : r6 (uL rPow) = cur (uL rPow) := by rw [userUpd_ne hr6 hPwTm, h5Pow]
      have h6Z : r6 (uL rZ) = z := by rw [userUpd_ne hr6 hZTm, h5Z]
      have h6Pos : r6 (uL rPos) = msgBase + (i + 1) * chunkBits p := by
        rw [userUpd_ne hr6 hPsTm, h5Pos]
      have h6Ip : r6 (uL rCurIp) = ipStep (i + 1) := by rw [userUpd_ne hr6 hIpTm, h5Ip]
      have h6J : r6 (uL rJ) = i := by rw [userUpd_ne hr6 hJTm, h5J]
      have h6Pres : Pres r6 := hpres_upd h5Pres hr6 (by simp)
      have hC : 45 * (r6 (uL rOut) + r6 (uL rTerm) + r6 (uL rP) + 1) ^ 2 + 20 ≤
          45 * (p + 2) ^ 4 + 20 := by
        rw [h6Out, h6Tm, h6P]
        have hf_lt : (fTerm i).val < p := ZMod.val_lt _
        have h1 : cur (uL rOut) + (fTerm i).val + p + 1 ≤ 4 * (p + 2) := by omega
        have h2 : (cur (uL rOut) + (fTerm i).val + p + 1) ^ 2 ≤ 16 * (p + 2) ^ 2 := by
          have := Nat.pow_le_pow_left h1 2; nlinarith only [this]
        have h16 : 16 * (p + 2) ^ 2 ≤ (p + 2) ^ 4 := by
          have h4p : 16 ≤ (p + 2) ^ 2 := by nlinarith only [hp2]
          have := Nat.mul_le_mul_right ((p + 2) ^ 2) h4p
          have h4e : (p + 2) ^ 2 * (p + 2) ^ 2 = (p + 2) ^ 4 := by ring
          omega
        nlinarith only [h2, h16]
      have t4 := (wAddModU_runs rOut rOut rTerm rP w (ipStep (i + 1)) r6).monoSB hC
        (max_le h6K (by rw [h6Out]; nlinarith only [hpK, hcOut_lt, h6Tm_lt]))
      refine WRuns.seq_sub t4 (by omega) fun r7 hr7 h7K => ?_
      have h7Out : r7 (uL rOut) = (((List.range (i + 1)).map fTerm).sum).val := by
        rw [userUpd_self hr7, h6Out, h6Tm, h6P, hOut_i, List.range_succ,
          List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [← zmod_val_add_mod (p := p), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have h7Pow : r7 (uL rPow) = cur (uL rPow) := by rw [userUpd_ne hr7 hOPw.symm, h6Pow]
      have h7Z : r7 (uL rZ) = z := by rw [userUpd_ne hr7 hOZ.symm, h6Z]
      have h7P : r7 (uL rP) = p := by rw [userUpd_ne hr7 hOP.symm, h6P]
      have h7Pos : r7 (uL rPos) = msgBase + (i + 1) * chunkBits p := by
        rw [userUpd_ne hr7 hOPs.symm, h6Pos]
      have h7Ip : r7 (uL rCurIp) = ipStep (i + 1) := by rw [userUpd_ne hr7 hOIp.symm, h6Ip]
      have h7J : r7 (uL rJ) = i := by rw [userUpd_ne hr7 hOJ.symm, h6J]
      have h7Pres : Pres r7 := hpres_upd h6Pres hr7 (by simp)
      have h7K_m : r7 (uL rPow) * r7 (uL rZ) ≤ K := by
        rw [h7Pow, h7Z]
        have := Nat.mul_le_mul (le_of_lt hcPow_lt) (le_of_lt hzp)
        nlinarith only [hpK, this]
      have hB : 50 * (r7 (uL rPow) * r7 (uL rZ) + r7 (uL rPow) + r7 (uL rZ) + r7 (uL rP) + 1) ^ 2 +
          25 ≤ 50 * (p + 2) ^ 4 + 25 := by
        rw [h7Pow, h7Z, h7P]
        have hm := Nat.mul_le_mul (le_of_lt hcPow_lt) (le_of_lt hzp)
        have h1 : cur (uL rPow) * z + cur (uL rPow) + z + p + 1 ≤ (p + 2) ^ 2 := by
          nlinarith only [hcPow_lt, hzp, hm]
        have h2 := Nat.pow_le_pow_left h1 2
        have h4e : ((p + 2) ^ 2) ^ 2 = (p + 2) ^ 4 := by ring
        omega
      exact (wMulModU_runs rPow rPow rZ rP w (ipStep (i + 1)) r7).mono
        (fun r8 hr8 => ⟨⟨by
            rw [Function.update_of_ne hOJ, Function.comp_apply, userUpd_ne hr8 hOPw, h7Out],
          by rw [Function.update_of_ne hJPw.symm, Function.comp_apply,
              userUpd_self hr8, h7Pow, h7Z, h7P, hPow_i,
              ← zmod_val_mul_mod (p := p), ZMod.natCast_zmod_val, pow_succ],
          by rw [Function.update_of_ne hJPs.symm, Function.comp_apply,
              userUpd_ne hr8 hPwPs.symm, h7Pos],
          by rw [Function.update_of_ne hIpJ, Function.comp_apply, userUpd_ne hr8 hIpPw, h7Ip],
          fun v hv => by
            have hvJ : v ≠ rJ := fun h => hv (by simp [h])
            rw [Function.update_of_ne hvJ, Function.comp_apply,
              hpres_upd h7Pres hr8 (by simp) v hv]⟩,
          by rw [userUpd_ne hr8 hJPw, h7J]⟩)
        (by omega) (max_le h7K h7K_m))
  dsimp only at hloop
  rw [h3MC, show (List.range (D + 1)).all (fun _ => true) = true by simp] at hloop
  have h1 : (D + 1) * (200 * (p + 2) ^ 4 + 100 * (w.length + p + 4) * (p + 2) + 180 + 3) +
      7 * (D + 1) + 7 ≤
      (D + 1) * (200 * (p + 2) ^ 4 + 100 * (w.length + p + 4) * (p + 2) + 200) + 7 := by
    have := Nat.mul_le_mul_left (D + 1) (show 200 * (p + 2) ^ 4 +
      100 * (w.length + p + 4) * (p + 2) + 180 + 3 + 7 ≤
      200 * (p + 2) ^ 4 + 100 * (w.length + p + 4) * (p + 2) + 200 by omega)
    nlinarith only [this]
  refine hloop.mono (fun r4 ⟨⟨h4Out, _, _, h4Ip, h4Pres⟩, _⟩ => ⟨?_, ?_, h4Pres⟩) (by omega) le_rfl
  · dsimp only [Function.comp_apply] at h4Out
    rw [h4Out, decodePoly_radixToFL93Msg_eval, fin_sum_range (D + 1) fTerm]
  · dsimp only [Function.comp_apply] at h4Ip
    rw [h4Ip]; dsimp only [ipStep]; simp [ipEnd]

/-- Streaming degree check of a prover message polynomial `g` directly from `encIPTranscript`
starting at 1-based position `rMsgBase`: sets `rOk := 1` iff `g.natDegree ≤ rDeg`, else `0`
(`NoHighScratch 10`, uses `wForLoopU` slot `0`). -/
def wCheckDegPolyU {U : ℕ} (rOk rDeg rMsgBase rMChunks rBP rCurIp rJ rPos rCoeff : Fin U) :
    WProg (U + 12) :=
  wConstU rOk 1 ;;
  wCopyU rPos rMsgBase ;;
  wForLoopU rJ rMChunks 0
    (wReadChunkAtU rCoeff rPos rBP rCurIp ;;
     wAddU rPos rPos rBP ;;
     wIfLtU rDeg rJ (wIfZeroU rCoeff .skip (wConstU rOk 0)) .skip)

/-- `wCheckDegPolyU` is always well-formed. -/
theorem wCheckDegPolyU_wf {U : ℕ} (rOk rDeg rMsgBase rMChunks rBP rCurIp rJ rPos rCoeff : Fin U) :
    (wCheckDegPolyU rOk rDeg rMsgBase rMChunks rBP rCurIp rJ rPos rCoeff).WF = true := by
  unfold wCheckDegPolyU
  have hif_wf : (wIfLtU rDeg rJ (wIfZeroU rCoeff .skip (wConstU rOk 0)) .skip).WF = true :=
    wIfLtU_wf rDeg rJ (wIfZeroU_wf rCoeff rfl (wConstU_wf _ _)) rfl
  have hif_nhs : NoHighScratch 9 (wIfLtU rDeg rJ (wIfZeroU rCoeff .skip (wConstU rOk 0)) .skip) :=
    wIfLtU_nhs (by decide) rDeg rJ
      (wIfZeroU_nhs (by decide) rCoeff (nhs_skip 9) ((wConstU_nhs _ _).mono (by decide)))
      (nhs_skip 9)
  have hbw : (wReadChunkAtU rCoeff rPos rBP rCurIp ;; wAddU rPos rPos rBP ;;
      wIfLtU rDeg rJ (wIfZeroU rCoeff .skip (wConstU rOk 0)) .skip).WF = true := by
    simp [WProg.WF, wReadChunkAtU_wf, wAddU_wf, hif_wf]
  have hbn : NoHighScratch 9 (wReadChunkAtU rCoeff rPos rBP rCurIp ;; wAddU rPos rPos rBP ;;
      wIfLtU rDeg rJ (wIfZeroU rCoeff .skip (wConstU rOk 0)) .skip) :=
    NoHighScratch.seq (wReadChunkAtU_nhs _ _ _ _)
      (NoHighScratch.seq ((wAddU_nhs _ _ _).mono (by decide)) hif_nhs)
  simp only [WProg.WF, wConstU_wf, wCopyU_wf, wForLoopU_wf rJ rMChunks 0 hbw hbn, Bool.and_self]

/-- `wCheckDegPolyU` satisfies `NoHighScratch 10`. -/
theorem wCheckDegPolyU_nhs {U : ℕ} (rOk rDeg rMsgBase rMChunks rBP rCurIp rJ rPos rCoeff : Fin U) :
    NoHighScratch 10 (wCheckDegPolyU rOk rDeg rMsgBase rMChunks rBP rCurIp rJ rPos rCoeff) := by
  have hif_nhs : NoHighScratch 9 (wIfLtU rDeg rJ (wIfZeroU rCoeff .skip (wConstU rOk 0)) .skip) :=
    wIfLtU_nhs (by decide) rDeg rJ
      (wIfZeroU_nhs (by decide) rCoeff (nhs_skip 9) ((wConstU_nhs _ _).mono (by decide)))
      (nhs_skip 9)
  have hbn : NoHighScratch 9 (wReadChunkAtU rCoeff rPos rBP rCurIp ;; wAddU rPos rPos rBP ;;
      wIfLtU rDeg rJ (wIfZeroU rCoeff .skip (wConstU rOk 0)) .skip) :=
    NoHighScratch.seq (wReadChunkAtU_nhs _ _ _ _)
      (NoHighScratch.seq ((wAddU_nhs _ _ _).mono (by decide)) hif_nhs)
  exact NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
    (NoHighScratch.seq ((wCopyU_nhs _ _).mono (by decide)) (wForLoopU_nhs rJ rMChunks 0 hbn))

/-- Exact specification of `wCheckDegPolyU` on a radix-`p` message `m : Fin (p ^ (D + 1))`. -/
theorem wCheckDegPolyU_runs {U : ℕ}
    {rOk rDeg rMsgBase rMChunks rBP rCurIp rJ rPos rCoeff : Fin U}
    (hDistinct : ([rOk, rDeg, rMsgBase, rMChunks, rBP, rCurIp, rJ, rPos, rCoeff] : List (Fin U)).Nodup)
    (w : List Bool) (ip msgBase D d p : ℕ) [Fact (Nat.Prime p)]
    (m : Fin (p ^ (D + 1))) (regs : Fin (U + 12) → ℕ)
    (hDeg : regs (uL rDeg) = d) (hMB : regs (uL rMsgBase) = msgBase)
    (hMC : regs (uL rMChunks) = D + 1) (hBP : regs (uL rBP) = chunkBits p)
    (hIp : regs (uL rCurIp) = ip) (hmb1 : 1 ≤ msgBase)
    (hEndLe : msgBase + (D + 1) * chunkBits p ≤ w.length + 1)
    (hIpLe : ip ≤ w.length + 1)
    (hChunk : ∀ (j : Fin (D + 1)) (k : ℕ), k < chunkBits p →
      w[msgBase - 1 + j.val * chunkBits p + k]? =
        GetElem?.getElem? (encBitsBE (chunkBits p) (digitAt p m.val j.val)) k) :
    let K := max (maxRegVal regs) (max (p + 2) (w.length + 2))
    let ipEnd := msgBase + (D + 1) * chunkBits p
    WRuns (wCheckDegPolyU rOk rDeg rMsgBase rMChunks rBP rCurIp rJ rPos rCoeff)
      w ip regs true ipEnd
      (fun r' => r' (uL rOk) =
          (if (decodePoly p D (radixToFL93Msg p D m)).natDegree ≤ d then 1 else 0) ∧
        r' (uL rCurIp) = ipEnd ∧
        ∀ u : Fin U, u ∉ ([rOk, rCurIp, rJ, rPos, rCoeff] : List (Fin U)) →
          r' (uL u) = regs (uL u))
      ((D + 1) * (100 * (w.length + p + 4) * (p + 2) + 20 * (d + D + 2) + 120) +
        30 * (msgBase + 2)) K := by
  intro K ipEnd
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have hbP_le_p : chunkBits p ≤ p := by
    unfold chunkBits; have := clog2_le_self p; omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq,
    not_false_eq_true, List.nodup_nil, and_true] at hDistinct
  obtain ⟨⟨hOkD, hOkMB, hOkMC, hOkBP, hOkIp, hOkJ, hOkPs, hOkCf⟩,
    ⟨hDMB, hDMC, hDBP, hDIp, hDJ, hDPs, hDCf⟩,
    ⟨hMBMC, hMBBP, hMBIp, hMBJ, hMBPs, hMBCf⟩,
    ⟨hMCBP, hMCIp, hMCJ, hMCPs, hMCCf⟩,
    ⟨hBPIp, hBPJ, hBPPs, hBPCf⟩,
    ⟨hIpJ, hIpPs, hIpCf⟩,
    ⟨hJPs, hJCf⟩,
    hPsCf⟩ := hDistinct
  have hK0 : maxRegVal regs ≤ K := le_max_left _ _
  have hpK : p + 2 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hwK : w.length + 2 ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  let Pres (r' : Fin (U + 12) → ℕ) : Prop :=
    ∀ u : Fin U, u ∉ ([rOk, rCurIp, rJ, rPos, rCoeff] : List (Fin U)) → r' (uL u) = regs (uL u)
  have hpres_upd : ∀ {r1 r2 : Fin (U + 12) → ℕ} {reg : Fin U} {val : ℕ},
      Pres r1 → UserUpd r1 reg val r2 →
      reg ∈ ([rOk, rCurIp, rJ, rPos, rCoeff] : List (Fin U)) → Pres r2 := by
    intro r1 r2 reg val hp1 hu hd u hnot
    have hne_d : u ≠ reg := fun heq => hnot (heq ▸ hd)
    rw [userUpd_ne hu hne_d, hp1 u hnot]
  let ipStep (i : ℕ) : ℕ := if i = 0 then ip else msgBase + i * chunkBits p
  let okPrefix (i : ℕ) : Bool :=
    (List.range i).all fun j => decide (d < j → digitAt p m.val j = 0)
  let UInv (i : ℕ) (u : Fin U → ℕ) : Prop :=
    u rOk = (if okPrefix i then 1 else 0) ∧
    u rPos = msgBase + i * chunkBits p ∧
    u rCurIp = ipStep i ∧
    ∀ v : Fin U, v ∉ ([rOk, rCurIp, rJ, rPos, rCoeff] : List (Fin U)) → u v = regs (uL v)
  have hif_nhs : NoHighScratch 9 (wIfLtU rDeg rJ (wIfZeroU rCoeff .skip (wConstU rOk 0)) .skip) :=
    wIfLtU_nhs (by decide) rDeg rJ
      (wIfZeroU_nhs (by decide) rCoeff (nhs_skip 9) ((wConstU_nhs _ _).mono (by decide)))
      (nhs_skip 9)
  have hbn : NoHighScratch 9 (wReadChunkAtU rCoeff rPos rBP rCurIp ;; wAddU rPos rPos rBP ;;
      wIfLtU rDeg rJ (wIfZeroU rCoeff .skip (wConstU rOk 0)) .skip) :=
    NoHighScratch.seq (wReadChunkAtU_nhs _ _ _ _)
      (NoHighScratch.seq ((wAddU_nhs _ _ _).mono (by decide)) hif_nhs)
  unfold wCheckDegPolyU
  have s1 := (wConstU_runs rOk 1 w ip regs).monoSB le_rfl (max_le hK0 (by omega))
  refine WRuns.seq_sub s1 (by omega) fun r1 hr1 h1K => ?_
  have hp1 : Pres r1 := hpres_upd (fun _ _ => rfl) hr1 (by simp)
  have h1MB : r1 (uL rMsgBase) = msgBase := by
    rw [hp1 rMsgBase (by simp [hOkMB.symm, hMBIp, hMBJ, hMBPs, hMBCf]), hMB]
  have s2 := (wCopyU_runs rPos rMsgBase w ip r1).monoSB (by rw [h1MB]) h1K
  refine WRuns.seq_sub s2 (by omega) fun r2 hr2 h2K => ?_
  have hp2' : Pres r2 := hpres_upd hp1 hr2 (by simp)
  have h2MC : r2 (uL rMChunks) = D + 1 := by
    rw [hp2' rMChunks (by simp [hOkMC.symm, hMCIp, hMCJ, hMCPs, hMCCf]), hMC]
  have hinit : UInv 0 (Function.update (r2 ∘ uL) rJ 0) := by
    refine ⟨?_, ?_, ?_, fun v hv => ?_⟩
    · simp [Function.update_of_ne hOkJ, userUpd_ne hr2 hOkPs, userUpd_self hr1, okPrefix]
    · simp [Function.update_of_ne hJPs.symm, userUpd_self hr2, h1MB]
    · simp [Function.update_of_ne hIpJ, userUpd_ne hr2 hIpPs, userUpd_ne hr1 hOkIp.symm,
        hIp, ipStep]
    · have hvJ : v ≠ rJ := fun h => hv (by simp [h])
      simp [Function.update_of_ne hvJ, hp2' v hv]
  have hloop := wForLoopU_runs_pres rJ rMChunks 0 _ hbn
    (fun _ => true) ipStep UInv
    (S_body := 100 * (w.length + p + 4) * (p + 2) + 20 * (d + D + 2) + 100)
    (K := K) rfl h2K hinit
    (fun i cur hilt _ hcuri hcurK ⟨hOk_i, hPos_i, hIp_i, hPres_i⟩ => by
      dsimp only [Function.comp_apply] at hOk_i hPos_i hIp_i hPres_i
      rw [h2MC] at hilt
      have hcDeg : cur (uL rDeg) = d := by
        rw [hPres_i rDeg (by simp [hOkD.symm, hDIp, hDJ, hDPs, hDCf]), hDeg]
      have hcBP : cur (uL rBP) = chunkBits p := by
        rw [hPres_i rBP (by simp [hOkBP.symm, hBPIp, hBPJ, hBPPs, hBPCf]), hBP]
      have hdig_lt : digitAt p m.val i < p := digitAt_lt hp_pos m.val i
      have hpos_end : msgBase + i * chunkBits p + chunkBits p ≤ w.length + 1 := by
        have hmul : (i + 1) * chunkBits p ≤ (D + 1) * chunkBits p := Nat.mul_le_mul_right _ hilt
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      have hip_cur_le : ipStep i ≤ w.length + 1 := by
        dsimp only [ipStep]; split_ifs
        · exact hIpLe
        · omega
      have hip_next : msgBase + i * chunkBits p + chunkBits p = ipStep (i + 1) := by
        dsimp only [ipStep]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; ring
      have hbits_i : ∀ k < chunkBits p,
          w[msgBase + i * chunkBits p - 1 + k]? =
            GetElem?.getElem? (encBitsBE (chunkBits p) (digitAt p m.val i)) k := by
        intro k hk
        rw [show msgBase + i * chunkBits p - 1 + k = msgBase - 1 + i * chunkBits p + k by omega]
        exact hChunk ⟨i, hilt⟩ k hk
      have hR1 : 40 * (ipStep i + (msgBase + i * chunkBits p) + chunkBits p + 2) *
          (digitAt p m.val i + 2) + 50 ≤ 40 * (2 * w.length + p + 4) * (p + 2) + 50 := by
        have h1 : ipStep i + (msgBase + i * chunkBits p) + chunkBits p + 2 ≤
            2 * w.length + p + 4 := by omega
        have h2 : digitAt p m.val i + 2 ≤ p + 2 := by omega
        have := Nat.mul_le_mul h1 h2; nlinarith only [this]
      have hR2 : 14 * (msgBase + i * chunkBits p + chunkBits p) + 14 ≤
          14 * (w.length + 1) + 14 := by omega
      have hR12 : 40 * (2 * w.length + p + 4) * (p + 2) + 14 * (w.length + 1) + 7 * p ≤
          100 * (w.length + p + 4) * (p + 2) := by
        have h1 : 40 * (2 * w.length + p + 4) * (p + 2) =
            80 * w.length * (p + 2) + 40 * (p + 4) * (p + 2) := by ring
        have h2 : 100 * (w.length + p + 4) * (p + 2) =
            100 * w.length * (p + 2) + 100 * (p + 4) * (p + 2) := by ring
        have h3 : 14 * (w.length + 1) + 7 * p ≤
            20 * w.length * (p + 2) + 60 * (p + 4) * (p + 2) := by nlinarith only [hp2]
        nlinarith only [h1, h2, h3]
      have hChkBud : (40 * (2 * w.length + p + 4) * (p + 2) + 50) +
          (14 * (w.length + 1) + 14) + (16 * (d + i) + (7 * p + 10) + 22) ≤
          100 * (w.length + p + 4) * (p + 2) + 20 * (d + D + 2) + 100 := by
        nlinarith only [hR12, hilt]
      have t1 := (wReadChunkAtU_runs hPsCf.symm hBPCf.symm hIpCf.symm w (ipStep i)
        (msgBase + i * chunkBits p) (chunkBits p) (digitAt p m.val i) cur
        hIp_i hPos_i hcBP (by omega) hpos_end (lt_two_pow_chunkBits hdig_lt) hbits_i).monoSB
        hR1 (max_le hcurK (max_le (by omega) (by omega)))
      rw [hip_next] at t1
      refine WRuns.seq_sub t1 (by omega) fun r3 ⟨h3Cf, h3Ip, h3oth⟩ h3K => ?_
      have h3Pos : r3 (uL rPos) = msgBase + i * chunkBits p := by
        rw [h3oth rPos hPsCf hIpPs.symm, hPos_i]
      have h3BP : r3 (uL rBP) = chunkBits p := by rw [h3oth rBP hBPCf hBPIp, hcBP]
      have h3Deg : r3 (uL rDeg) = d := by rw [h3oth rDeg hDCf hDIp, hcDeg]
      have h3Ok : r3 (uL rOk) = cur (uL rOk) := h3oth rOk hOkCf hOkIp
      have h3J : r3 (uL rJ) = i := by rw [h3oth rJ hJCf hIpJ.symm, hcuri]
      have h3Pres : Pres r3 := fun u hu => by
        rw [h3oth u (fun h => hu (by simp [h])) (fun h => hu (by simp [h])), hPres_i u hu]
      have t2 := (wAddU_runs rPos rPos rBP w (ipStep (i + 1)) r3).monoSB
        (S₂ := 14 * (w.length + 1) + 14) (by rw [h3Pos, h3BP]; exact hR2)
        (max_le h3K (by rw [h3Pos, h3BP]; omega))
      refine WRuns.seq_sub t2 (by omega) fun r4 hr4 h4K => ?_
      have h4Pos : r4 (uL rPos) = msgBase + (i + 1) * chunkBits p := by
        rw [userUpd_self hr4, h3Pos, h3BP, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      have h4Cf : r4 (uL rCoeff) = digitAt p m.val i := by rw [userUpd_ne hr4 hPsCf.symm, h3Cf]
      have h4Deg : r4 (uL rDeg) = d := by rw [userUpd_ne hr4 hDPs, h3Deg]
      have h4Ok : r4 (uL rOk) = cur (uL rOk) := by rw [userUpd_ne hr4 hOkPs, h3Ok]
      have h4Ip : r4 (uL rCurIp) = ipStep (i + 1) := by
        rw [userUpd_ne hr4 hIpPs, h3Ip]
      have h4J : r4 (uL rJ) = i := by rw [userUpd_ne hr4 hJPs, h3J]
      have h4Pres : Pres r4 := hpres_upd h3Pres hr4 (by simp)
      have hok_succ : okPrefix (i + 1) =
          (okPrefix i && decide (d < i → digitAt p m.val i = 0)) := by
        simp [okPrefix, List.range_succ]
      refine (wIfLtU_runs rDeg rJ (wIfZeroU rCoeff .skip (wConstU rOk 0)) .skip w
        (ipStep (i + 1)) r4
        (ok' := true) (ip' := ipStep (i + 1))
        (P := fun nxt => UInv (i + 1) (Function.update (nxt ∘ uL) rJ (i + 1)) ∧
          nxt (uL rJ) = i)
        (S_br := 7 * p + 10) h4K
        (fun hlt r5 hr5 h5K => by
          have hdi : d < i := by rw [h4Deg, h4J] at hlt; exact hlt
          have h5Cf : r5 (uL rCoeff) = digitAt p m.val i := (hr5 rCoeff).trans h4Cf
          refine (wIfZeroU_runs rCoeff .skip (wConstU rOk 0) w _ r5
            (ok' := true) (ip' := ipStep (i + 1))
            (S_br := 2) h5K
            (fun hcf0 r6 hr6 h6K => by
              have hd0 : digitAt p m.val i = 0 := by rw [h5Cf] at hcf0; exact hcf0
              refine ⟨rfl, fun _ => rfl, fun _ => ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩,
                by simp [WProg.eval], by dsimp only [WProg.eval]; exact h6K⟩
              · dsimp only [WProg.eval]
                rw [Function.update_of_ne hOkJ, Function.comp_apply, hr6, hr5, h4Ok, hOk_i,
                  hok_succ]
                simp [hd0]
              · dsimp only [WProg.eval]
                rw [Function.update_of_ne hJPs.symm, Function.comp_apply, hr6, hr5, h4Pos]
              · dsimp only [WProg.eval]
                rw [Function.update_of_ne hIpJ, Function.comp_apply, hr6, hr5, h4Ip]
              · intro v hv
                have hvJ : v ≠ rJ := fun h => hv (by simp [h])
                dsimp only [WProg.eval]
                rw [Function.update_of_ne hvJ, Function.comp_apply, hr6, hr5, h4Pres v hv]
              · dsimp only [WProg.eval]; rw [hr6, hr5, h4J])
            (fun hcfne r6 hr6 h6K => by
              have hdne : digitAt p m.val i ≠ 0 := by rw [h5Cf] at hcfne; exact hcfne
              exact (wConstU_runs rOk 0 w _ r6).mono
                (fun r7 hr7 => ⟨⟨by
                    rw [Function.update_of_ne hOkJ, Function.comp_apply, userUpd_self hr7,
                      hok_succ]
                    have hf : decide (d < i → digitAt p m.val i = 0) = false := by
                      simp [hdi, hdne]
                    simp [hf],
                  by rw [Function.update_of_ne hJPs.symm, Function.comp_apply,
                      userUpd_ne hr7 hOkPs.symm, hr6, hr5, h4Pos],
                  by rw [Function.update_of_ne hIpJ, Function.comp_apply,
                      userUpd_ne hr7 hOkIp.symm, hr6, hr5, h4Ip],
                  fun v hv => by
                    have hvJ : v ≠ rJ := fun h => hv (by simp [h])
                    rw [Function.update_of_ne hvJ, Function.comp_apply,
                      userUpd_ne hr7 (fun h => hv (by simp [h])), hr6, hr5, h4Pres v hv]⟩,
                  by rw [userUpd_ne hr7 hOkJ.symm, hr6, hr5, h4J]⟩)
                (by omega) (max_le h6K (by omega)))).monoSB
            (by rw [h5Cf]; omega) le_rfl)
        (fun hge r5 hr5 h5K => by
          have hndi : ¬ (d < i) := by rw [h4Deg, h4J] at hge; omega
          refine ⟨rfl, fun _ => rfl, fun _ => ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩,
            by simp [WProg.eval], by dsimp only [WProg.eval]; exact h5K⟩
          · dsimp only [WProg.eval]
            rw [Function.update_of_ne hOkJ, Function.comp_apply, hr5, h4Ok, hOk_i, hok_succ]
            simp [hndi]
          · dsimp only [WProg.eval]
            rw [Function.update_of_ne hJPs.symm, Function.comp_apply, hr5, h4Pos]
          · dsimp only [WProg.eval]
            rw [Function.update_of_ne hIpJ, Function.comp_apply, hr5, h4Ip]
          · intro v hv
            have hvJ : v ≠ rJ := fun h => hv (by simp [h])
            dsimp only [WProg.eval]
            rw [Function.update_of_ne hvJ, Function.comp_apply, hr5, h4Pres v hv]
          · dsimp only [WProg.eval]; rw [hr5, h4J])).monoSB
        (by rw [h4Deg, h4J]; omega) le_rfl)
  dsimp only at hloop
  rw [h2MC, show (List.range (D + 1)).all (fun _ => true) = true by simp] at hloop
  refine hloop.mono (fun r3 ⟨⟨h3Ok, _, h3Ip, h3Pres⟩, _⟩ => ⟨?_, ?_, h3Pres⟩) (by
    have h1 : (D + 1) * (100 * (w.length + p + 4) * (p + 2) + 20 * (d + D + 2) + 100 + 3) +
        7 * (D + 1) + 7 ≤
        (D + 1) * (100 * (w.length + p + 4) * (p + 2) + 20 * (d + D + 2) + 120) + 7 := by
      have := Nat.mul_le_mul_left (D + 1) (show
        100 * (w.length + p + 4) * (p + 2) + 20 * (d + D + 2) + 100 + 3 + 7 ≤
        100 * (w.length + p + 4) * (p + 2) + 20 * (d + D + 2) + 120 by omega)
      nlinarith only [this]
    omega) le_rfl
  · dsimp only [Function.comp_apply] at h3Ok
    rw [h3Ok]
    have hiff : okPrefix (D + 1) = true ↔
        (decodePoly p D (radixToFL93Msg p D m)).natDegree ≤ d := by
      rw [decodePoly_radixToFL93Msg_natDegree_le_iff]
      simp only [okPrefix, List.all_eq_true, List.mem_range, decide_eq_true_eq]
      exact ⟨fun h j hj => h j.val j.isLt hj, fun h j hlt hj => h ⟨j, hlt⟩ hj⟩
    by_cases hdeg : (decodePoly p D (radixToFL93Msg p D m)).natDegree ≤ d
    · simp only [hdeg, hiff.mpr hdeg, ↓reduceIte]
    · have hne : okPrefix (D + 1) ≠ true := fun ht => hdeg (hiff.mp ht)
      simp only [hdeg, hne, Bool.false_eq_true, ↓reduceIte]
  · dsimp only [Function.comp_apply] at h3Ip
    rw [h3Ip]; dsimp only [ipStep]; simp [ipEnd]

end FieldAndTapeSubroutines

/-! ## Section 3: Algebraic `m = 1` Iterative Equivalence for `fl93LayerPred` -/

section UnivariateFL93Bridge

/-- Every polynomial decoded by `decodePoly p D` has `natDegree ≤ D`. -/
theorem decodePoly_natDegree_le (p D : ℕ) [NeZero p] (m : Fin (p ^ (D + 1))) :
    (decodePoly p D m).natDegree ≤ D := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  have h : m = radixToFL93Msg p D ((radixToFL93Msg p D).symm m) := by simp
  rw [h, decodePoly_radixToFL93Msg_coeff]
  simp [show ¬ (k < D + 1) by omega]

/-- For `m = 1`, `fl93MsgDeg 1 B = 2 * (B - 1)`. -/
theorem fl93MsgDeg_m1 (B : ℕ) : fl93MsgDeg 1 B = 2 * (B - 1) := by
  unfold fl93MsgDeg; omega

/-- Univariate (`m = 1`) specialization of `lagrangeGrid`. -/
theorem lagrangeGrid_m1 (p B : ℕ) (x : ZMod p) (u : Fin B) :
    lagrangeGrid p B (fun _ : Fin 1 => x) (fun _ : Fin 1 => u) = (lagrange1 p B u).eval x := by
  unfold lagrangeGrid
  simp [Fin.prod_univ_one]

/-- Univariate (`m = 1`) sum reduction over `Fin 1 → Fin B`. -/
private theorem sum_fin1_eq {α : Type} [AddCommMonoid α] (B : ℕ) (f : (Fin 1 → Fin B) → α) :
    (∑ u : Fin 1 → Fin B, f u) = ∑ a : Fin B, f (fun _ => a) := by
  let e : Fin B ≃ (Fin 1 → Fin B) :=
    { toFun := fun a _ => a
      invFun := fun g => g 0
      left_inv := fun _ => rfl
      right_inv := fun g => funext fun i => by rw [Fin.eq_zero i] }
  rw [← Equiv.sum_comp e f]; rfl

/-- Univariate (`m = 1`) specialization of `wiringAnd`. -/
theorem wiringAnd_m1 {B : ℕ} (p : ℕ) (G : AltGridMachine 1 B) (t : ℕ) (r v w : ZMod p) :
    wiringAnd p G t (fun _ => r) (fun _ => v) (fun _ => w) =
      ∑ u : Fin B,
        (lagrange1 p B u).eval r *
          (if G.mode t (fun _ => u) = .forallMode then
            (lagrange1 p B (G.leftNext t (fun _ => u) 0)).eval v *
              (lagrange1 p B (G.rightNext t (fun _ => u) 0)).eval w
          else 0) := by
  unfold wiringAnd
  rw [sum_fin1_eq]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [lagrangeGrid_m1]
  congr 1
  split_ifs
  · have hl : G.leftNext t (fun _ => u) = fun _ => G.leftNext t (fun _ => u) 0 :=
      funext fun i => by rw [Fin.eq_zero i]
    have hr : G.rightNext t (fun _ => u) = fun _ => G.rightNext t (fun _ => u) 0 :=
      funext fun i => by rw [Fin.eq_zero i]
    rw [hl, hr, lagrangeGrid_m1, lagrangeGrid_m1]
  · rfl

/-- Univariate (`m = 1`) specialization of `wiringOr`. -/
theorem wiringOr_m1 {B : ℕ} (p : ℕ) (G : AltGridMachine 1 B) (t : ℕ) (r v w : ZMod p) :
    wiringOr p G t (fun _ => r) (fun _ => v) (fun _ => w) =
      ∑ u : Fin B,
        (lagrange1 p B u).eval r *
          (if G.mode t (fun _ => u) = .existsMode then
            (lagrange1 p B (G.leftNext t (fun _ => u) 0)).eval v *
              (lagrange1 p B (G.rightNext t (fun _ => u) 0)).eval w
          else 0) := by
  unfold wiringOr
  rw [sum_fin1_eq]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [lagrangeGrid_m1]
  congr 1
  split_ifs
  · have hl : G.leftNext t (fun _ => u) = fun _ => G.leftNext t (fun _ => u) 0 :=
      funext fun i => by rw [Fin.eq_zero i]
    have hr : G.rightNext t (fun _ => u) = fun _ => G.rightNext t (fun _ => u) 0 :=
      funext fun i => by rw [Fin.eq_zero i]
    rw [hl, hr, lagrangeGrid_m1, lagrangeGrid_m1]
  · rfl

/-- Univariate (`m = 1`) specialization of `layerLDE` at layer `0`. -/
theorem layerLDE_m1_zero {B : ℕ} (p : ℕ) (G : AltGridMachine 1 B) (r : ZMod p) :
    layerLDE p G 0 (fun _ => r) =
      ∑ u : Fin B, (lagrange1 p B u).eval r * (if G.leafVal (fun _ => u) then 1 else 0) := by
  unfold layerLDE lde layerValBool
  rw [sum_fin1_eq]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [lagrangeGrid_m1]; rfl

/-- One iterative 3-round layer step (2 sum-check rounds + 1 line-reduction round) of the
univariate (`m = 1`) Fortnow-Lund protocol. -/
noncomputable def fl93LayerStep {B : ℕ} (p : ℕ) [NeZero p] (G : AltGridMachine 1 B)
    (t : ℕ) (acc : Bool) (r claim : ZMod p)
    (m0 m1 m2 : Fin (p ^ (fl93MsgDeg 1 B + 1))) (c0 c1 c2 : Fin p) :
    Bool × ZMod p × ZMod p :=
  let D := fl93MsgDeg 1 B
  let g0 := decodePoly p D m0
  let v := coinToZMod c0
  let ok0 := decide ((∑ a : Fin B, g0.eval (a.val : ZMod p)) = claim)
  let claim1 := g0.eval v
  let g1 := decodePoly p D m1
  let w := coinToZMod c1
  let ok1 := decide ((∑ a : Fin B, g1.eval (a.val : ZMod p)) = claim1)
  let claim2 := g1.eval w
  let q := decodePoly p D m2
  let τ := coinToZMod c2
  let wand := wiringAnd p G t (fun _ => r) (fun _ => v) (fun _ => w)
  let wor := wiringOr p G t (fun _ => r) (fun _ => v) (fun _ => w)
  let ok2 := decide (q.natDegree ≤ B - 1 ∧ gateComb wand wor (q.eval 0) (q.eval 1) = claim2)
  (((acc && ok0) && ok1) && ok2, v + τ * (w - v), q.eval τ)

/-- Iterative execution of the first `k ≤ T` layers of the univariate (`m = 1`) Fortnow-Lund
protocol starting from acceptance flag `acc`, evaluation point `r0`, and claim `claim0`. -/
noncomputable def fl93RunLayersFrom {B : ℕ} (p : ℕ) [NeZero p] (G : AltGridMachine 1 B)
    (T : ℕ) (acc : Bool) (r0 claim0 : ZMod p)
    (ms : Fin (T * 3) → Fin (p ^ (fl93MsgDeg 1 B + 1)))
    (cs : Fin (T * 3) → Fin p) : (k : ℕ) → k ≤ T → Bool × ZMod p × ZMod p
  | 0, _ => (acc, r0, claim0)
  | k + 1, hk =>
      let st := fl93RunLayersFrom p G T acc r0 claim0 ms cs k (by omega)
      fl93LayerStep p G (T - 1 - k) st.1 st.2.1 st.2.2
        (ms ⟨3 * k, by omega⟩) (ms ⟨3 * k + 1, by omega⟩) (ms ⟨3 * k + 2, by omega⟩)
        (cs ⟨3 * k, by omega⟩) (cs ⟨3 * k + 1, by omega⟩) (cs ⟨3 * k + 2, by omega⟩)

/-- Once the acceptance flag becomes `false`, `fl93RunLayersFrom` keeps it `false`. -/
private theorem fl93RunLayersFrom_false {B : ℕ} (p : ℕ) [NeZero p] (G : AltGridMachine 1 B)
    (T : ℕ) (r0 claim0 : ZMod p)
    (ms : Fin (T * 3) → Fin (p ^ (fl93MsgDeg 1 B + 1)))
    (cs : Fin (T * 3) → Fin p) :
    ∀ (k : ℕ) (hk : k ≤ T), (fl93RunLayersFrom p G T false r0 claim0 ms cs k hk).1 = false
  | 0, _ => rfl
  | k + 1, hk => by
      dsimp only [fl93RunLayersFrom, fl93LayerStep]
      rw [fl93RunLayersFrom_false p G T r0 claim0 ms cs k (by omega)]
      rfl

/-- Peeling off the first layer (`k = 0`) from `fl93RunLayersFrom` on `T + 1` layers. -/
private theorem fl93RunLayersFrom_peel {B : ℕ} (p : ℕ) [NeZero p] (G : AltGridMachine 1 B)
    (T : ℕ) (acc : Bool) (r0 claim0 : ZMod p)
    (ms : Fin ((T + 1) * 3) → Fin (p ^ (fl93MsgDeg 1 B + 1)))
    (cs : Fin ((T + 1) * 3) → Fin p) :
    ∀ (k : ℕ) (hk : k ≤ T),
      let st1 := fl93LayerStep p G T acc r0 claim0
        (ms ⟨0, by omega⟩) (ms ⟨1, by omega⟩) (ms ⟨2, by omega⟩)
        (cs ⟨0, by omega⟩) (cs ⟨1, by omega⟩) (cs ⟨2, by omega⟩)
      fl93RunLayersFrom p G (T + 1) acc r0 claim0 ms cs (k + 1) (by omega) =
        fl93RunLayersFrom p G T st1.1 st1.2.1 st1.2.2
          (fun i => ms ⟨i.val + 3, by have := i.isLt; omega⟩)
          (fun i => cs ⟨i.val + 3, by have := i.isLt; omega⟩) k hk
  | 0, _ => by
      dsimp only [fl93RunLayersFrom]
      have hsub : T + 1 - 1 - 0 = T := by omega
      rw [hsub]
  | k + 1, hk => by
      dsimp only
      conv_lhs => unfold fl93RunLayersFrom
      conv_rhs => unfold fl93RunLayersFrom
      rw [fl93RunLayersFrom_peel p G T acc r0 claim0 ms cs k (by omega)]
      have hsub : T + 1 - 1 - (k + 1) = T - 1 - k := by omega
      rw [hsub]
      have hm0 : (⟨3 * (k + 1), by omega⟩ : Fin ((T + 1) * 3)) = ⟨3 * k + 3, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hm1 : (⟨3 * (k + 1) + 1, by omega⟩ : Fin ((T + 1) * 3)) = ⟨3 * k + 1 + 3, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hm2 : (⟨3 * (k + 1) + 2, by omega⟩ : Fin ((T + 1) * 3)) = ⟨3 * k + 2 + 3, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hm0, hm1, hm2]

/-- Exact equivalence between recursive `fl93LayerPred` (`m = 1`) and the non-short-circuiting
iterative loop `fl93RunLayersFrom ... true`. -/
theorem fl93LayerPred_m1_eq_runLayers {B p : ℕ} [NeZero p] (G : AltGridMachine 1 B) :
    ∀ (T : ℕ) (r0 claim0 : ZMod p)
      (ms : Fin (T * 3) → Fin (p ^ (fl93MsgDeg 1 B + 1)))
      (cs : Fin (T * 3) → Fin p),
      fl93LayerPred p G T (fun _ => r0) claim0 ms cs =
        let st := fl93RunLayersFrom p G T true r0 claim0 ms cs T le_rfl
        st.1 && decide (layerLDE p G 0 (fun _ => st.2.1) = st.2.2)
  | 0, r0, claim0, ms, cs => by
      simp only [fl93LayerPred, fl93RunLayersFrom, Bool.true_and]
      exact decide_eq_decide.mpr Iff.rfl
  | T + 1, r0, claim0, ms, cs => by
      dsimp only
      rw [fl93RunLayersFrom_peel p G T true r0 claim0 ms cs T le_rfl]
      dsimp only [fl93LayerPred, sumCheckPred, fl93LineCont]
      have hD : fl93MsgDeg 1 B = 2 * (B - 1) := fl93MsgDeg_m1 B
      have hd0 : (decodePoly p (fl93MsgDeg 1 B) (ms ⟨0, by omega⟩)).natDegree ≤ 2 * (B - 1) := by
        rw [← hD]; exact decodePoly_natDegree_le p _ _
      have hd1 : (decodePoly p (fl93MsgDeg 1 B) (ms ⟨1, by omega⟩)).natDegree ≤ 2 * (B - 1) := by
        rw [← hD]; exact decodePoly_natDegree_le p _ _
      have hidx0 : (ms ∘ Fin.cast (by ring : 2 + (T * 3 + 1) = (T + 1) * 3)) ⟨0, by omega⟩ =
          ms ⟨0, by omega⟩ := rfl
      have hidx1 : (ms ∘ Fin.cast (by ring : 2 + (T * 3 + 1) = (T + 1) * 3)) ⟨1, by omega⟩ =
          ms ⟨1, by omega⟩ := rfl
      have hidx2 : (ms ∘ Fin.cast (by ring : 2 + (T * 3 + 1) = (T + 1) * 3)) ⟨2, by omega⟩ =
          ms ⟨2, by omega⟩ := rfl
      have hc0 : (cs ∘ Fin.cast (by ring : 2 + (T * 3 + 1) = (T + 1) * 3)) ⟨0, by omega⟩ =
          cs ⟨0, by omega⟩ := rfl
      have hc1 : (cs ∘ Fin.cast (by ring : 2 + (T * 3 + 1) = (T + 1) * 3)) ⟨1, by omega⟩ =
          cs ⟨1, by omega⟩ := rfl
      have hc2 : (cs ∘ Fin.cast (by ring : 2 + (T * 3 + 1) = (T + 1) * 3)) ⟨2, by omega⟩ =
          cs ⟨2, by omega⟩ := rfl
      have hfst : fstHalf (Fin.cons (coinToZMod (cs ⟨0, by omega⟩))
          (Fin.cons (coinToZMod (cs ⟨1, by omega⟩)) Fin.elim0)) =
          fun _ : Fin 1 => coinToZMod (cs ⟨0, by omega⟩) := by
        funext i; rw [Fin.eq_zero i]; rfl
      have hsnd : sndHalf (Fin.cons (coinToZMod (cs ⟨0, by omega⟩))
          (Fin.cons (coinToZMod (cs ⟨1, by omega⟩)) Fin.elim0)) =
          fun _ : Fin 1 => coinToZMod (cs ⟨1, by omega⟩) := by
        funext i; rw [Fin.eq_zero i]; rfl
      have hline : linePoint (fun _ : Fin 1 => coinToZMod (cs ⟨0, by omega⟩))
          (fun _ : Fin 1 => coinToZMod (cs ⟨1, by omega⟩)) (coinToZMod (cs ⟨2, by omega⟩)) =
          fun _ : Fin 1 => coinToZMod (cs ⟨0, by omega⟩) +
            coinToZMod (cs ⟨2, by omega⟩) *
              (coinToZMod (cs ⟨1, by omega⟩) - coinToZMod (cs ⟨0, by omega⟩)) := by
        funext i; rfl
      dsimp only [Function.comp_apply, Fin.cast, Fin.succ, Nat.zero_add]
      have hidx1' : (⟨0 + 1, by omega⟩ : Fin ((T + 1) * 3)) = ⟨1, by omega⟩ := rfl
      have hidx2' : (⟨0 + 1 + 1, by omega⟩ : Fin ((T + 1) * 3)) = ⟨2, by omega⟩ := rfl
      simp only [Fin.val_zero, hidx1', hidx2']
      simp only [hd0, hd1, true_and, one_mul, hfst, hsnd, hline]
      set g0 := decodePoly p (fl93MsgDeg 1 B) (ms ⟨0, by omega⟩)
      set v := coinToZMod (cs ⟨0, by omega⟩)
      set g1 := decodePoly p (fl93MsgDeg 1 B) (ms ⟨1, by omega⟩)
      set w := coinToZMod (cs ⟨1, by omega⟩)
      set q := decodePoly p (fl93MsgDeg 1 B) (ms ⟨2, by omega⟩)
      set τ := coinToZMod (cs ⟨2, by omega⟩)
      set wand := wiringAnd p G T (fun _ => r0) (fun _ => v) (fun _ => w)
      set wor := wiringOr p G T (fun _ => r0) (fun _ => v) (fun _ => w)
      have hst1_def : fl93LayerStep p G T true r0 claim0
          (ms ⟨0, by omega⟩) (ms ⟨1, by omega⟩) (ms ⟨2, by omega⟩)
          (cs ⟨0, by omega⟩) (cs ⟨1, by omega⟩) (cs ⟨2, by omega⟩) =
          (((true && decide ((∑ a : Fin B, g0.eval (a.val : ZMod p)) = claim0)) &&
            decide ((∑ a : Fin B, g1.eval (a.val : ZMod p)) = g0.eval v)) &&
            decide (q.natDegree ≤ B - 1 ∧ gateComb wand wor (q.eval 0) (q.eval 1) = g1.eval w),
           v + τ * (w - v), q.eval τ) := rfl
      by_cases h0 : (∑ a : Fin B, g0.eval (a.val : ZMod p)) = claim0
      · simp only [h0, ↓reduceIte]
        by_cases h1 : (∑ a : Fin B, g1.eval (a.val : ZMod p)) = g0.eval v
        · simp only [h1, ↓reduceIte]
          by_cases h2 : q.natDegree ≤ B - 1 ∧ gateComb wand wor (q.eval 0) (q.eval 1) = g1.eval w
          · simp only [h2, ↓reduceIte]
            have hst1 : fl93LayerStep p G T true r0 claim0
                (ms ⟨0, by omega⟩) (ms ⟨1, by omega⟩) (ms ⟨2, by omega⟩)
                (cs ⟨0, by omega⟩) (cs ⟨1, by omega⟩) (cs ⟨2, by omega⟩) =
                (true, v + τ * (w - v), q.eval τ) := by
              rw [hst1_def, decide_eq_true h0, decide_eq_true h1, decide_eq_true h2]; rfl
            rw [hst1]
            exact fl93LayerPred_m1_eq_runLayers G T (v + τ * (w - v)) (q.eval τ)
              (fun i => ms ⟨i.val + 3, by have := i.isLt; omega⟩)
              (fun i => cs ⟨i.val + 3, by have := i.isLt; omega⟩)
          · simp only [h2, ↓reduceIte]
            have hst1_f : (fl93LayerStep p G T true r0 claim0
                (ms ⟨0, by omega⟩) (ms ⟨1, by omega⟩) (ms ⟨2, by omega⟩)
                (cs ⟨0, by omega⟩) (cs ⟨1, by omega⟩) (cs ⟨2, by omega⟩)).1 = false := by
              rw [hst1_def, decide_eq_true h0, decide_eq_true h1, decide_eq_false h2]; rfl
            rw [hst1_f, fl93RunLayersFrom_false]; rfl
        · simp only [h1, ↓reduceIte]
          have hst1_f : (fl93LayerStep p G T true r0 claim0
              (ms ⟨0, by omega⟩) (ms ⟨1, by omega⟩) (ms ⟨2, by omega⟩)
              (cs ⟨0, by omega⟩) (cs ⟨1, by omega⟩) (cs ⟨2, by omega⟩)).1 = false := by
            rw [hst1_def, decide_eq_true h0, decide_eq_false h1]; rfl
          rw [hst1_f, fl93RunLayersFrom_false]; rfl
      · simp only [h0, ↓reduceIte]
        have hst1_f : (fl93LayerStep p G T true r0 claim0
            (ms ⟨0, by omega⟩) (ms ⟨1, by omega⟩) (ms ⟨2, by omega⟩)
            (cs ⟨0, by omega⟩) (cs ⟨1, by omega⟩) (cs ⟨2, by omega⟩)).1 = false := by
          rw [hst1_def, decide_eq_false h0]; rfl
        rw [hst1_f, fl93RunLayersFrom_false]; rfl

end UnivariateFL93Bridge

/-! ## Section 4: `UniformGridSpec` and Log-Space `IP` Compiler `compileGridToClockedIP` -/

section UniformGridCompiler

/-- Uniform `m = 1` alternating grid specification compiled into a strictly `Type 0`, `Countable`
`ClockedPublicCoinIPVerifier`. Its three `WProg` hooks obey the 7-register ABI
`(0: n, 1: curIp, 2: u, 3: out0, 4: out1, 5: out2, 6: B)` plus `auxRegs` auxiliary registers. -/
structure UniformGridSpec : Type where
  -- Grid size schedule `B(n)` (`1 ≤ B(n)` for every `n`).
  sizeExpr : ParamExpr
  -- Depth / alternating-time schedule `T(n)`.
  depthExpr : ParamExpr
  -- Number of auxiliary user registers used by `startProg`, `leafProg`, `stepProg`.
  auxRegs : ℕ
  -- Computes initial configuration `startCfg(x)` into `uL 3`, preserving `inPos` and `(0, 1, 6)`.
  startProg : WProg (7 + auxRegs + 12)
  -- Computes base-layer bit `leafVal(x, u) ∈ {0, 1}` into `uL 3`, preserving `inPos`, `(0, 1, 2, 6)`.
  leafProg : WProg (7 + auxRegs + 12)
  -- Computes `(modeCode, leftNext, rightNext)` into `(uL 3, uL 4, uL 5)`, preserving `inPos`, `(0, 1, 2, 6)`.
  stepProg : WProg (7 + auxRegs + 12)

/-- Semantic and resource validity certificate for a `UniformGridSpec` deciding `L` via an
`AltGridMachine 1 (spec.sizeExpr.eval |x|)` family `gridOf`. -/
structure UniformGridSpec.Valid (spec : UniformGridSpec) (L : Word → Bool)
    (gridOf : (x : Word) → AltGridMachine 1 (spec.sizeExpr.eval x.length))
    (subSteps subPeak : ℕ → ℕ) : Prop where
  -- `startProg` is well-formed.
  start_wf : spec.startProg.WF = true
  -- `leafProg` is well-formed.
  leaf_wf : spec.leafProg.WF = true
  -- `stepProg` is well-formed.
  step_wf : spec.stepProg.WF = true
  -- `startProg` does not touch scratch registers `sL 10, sL 11`.
  start_nhs : NoHighScratch 10 spec.startProg
  -- `leafProg` does not touch scratch registers `sL 10, sL 11`.
  leaf_nhs : NoHighScratch 10 spec.leafProg
  -- `stepProg` does not touch scratch registers `sL 10, sL 11`.
  step_nhs : NoHighScratch 10 spec.stepProg
  -- Grid size is strictly positive at every input length.
  size_pos : ∀ n, 1 ≤ spec.sizeExpr.eval n
  -- Alternating time bound matches `depthExpr`.
  time_eq : ∀ x : Word, (gridOf x).timeBound = spec.depthExpr.eval x.length
  -- Alternating grid acceptance equals `L x`.
  accepts_eq : ∀ x : Word, (gridOf x).accepts = L x
  -- Operational semantics and resource bounds of `startProg`.
  start_runs : ∀ (x : Word) (tail : List Bool) (ip : ℕ) (rg : Fin (7 + spec.auxRegs + 12) → ℕ),
    let w := encInputPrefix x ++ tail
    ip ≤ w.length + 1 →
    rg (uL ⟨0, by omega⟩) = x.length →
    rg (uL ⟨1, by omega⟩) = ip →
    rg (uL ⟨6, by omega⟩) = spec.sizeExpr.eval x.length →
    WRuns spec.startProg w ip rg true ip
      (fun r' =>
        r' (uL ⟨3, by omega⟩) = ((gridOf x).startCfg 0).val ∧
        r' (uL ⟨0, by omega⟩) = x.length ∧
        r' (uL ⟨1, by omega⟩) = ip ∧
        r' (uL ⟨6, by omega⟩) = spec.sizeExpr.eval x.length)
      (subSteps x.length * (w.length + 2))
      (max (maxRegVal rg) (subPeak x.length + 2 * x.length + 2))
  -- Operational semantics and resource bounds of `leafProg`.
  leaf_runs : ∀ (x : Word) (tail : List Bool) (ip u : ℕ)
      (hu : u < spec.sizeExpr.eval x.length) (rg : Fin (7 + spec.auxRegs + 12) → ℕ),
    let w := encInputPrefix x ++ tail
    ip ≤ w.length + 1 →
    rg (uL ⟨0, by omega⟩) = x.length →
    rg (uL ⟨1, by omega⟩) = ip →
    rg (uL ⟨2, by omega⟩) = u →
    rg (uL ⟨6, by omega⟩) = spec.sizeExpr.eval x.length →
    WRuns spec.leafProg w ip rg true ip
      (fun r' =>
        r' (uL ⟨3, by omega⟩) = (if (gridOf x).leafVal (fun _ => ⟨u, hu⟩) then 1 else 0) ∧
        r' (uL ⟨0, by omega⟩) = x.length ∧
        r' (uL ⟨1, by omega⟩) = ip ∧
        r' (uL ⟨2, by omega⟩) = u ∧
        r' (uL ⟨6, by omega⟩) = spec.sizeExpr.eval x.length)
      (subSteps x.length * (w.length + 2))
      (max (maxRegVal rg) (subPeak x.length + 2 * x.length + 2))
  -- Operational semantics and resource bounds of `stepProg`.
  step_runs : ∀ (x : Word) (tail : List Bool) (ip u : ℕ)
      (hu : u < spec.sizeExpr.eval x.length) (rg : Fin (7 + spec.auxRegs + 12) → ℕ),
    let w := encInputPrefix x ++ tail
    ip ≤ w.length + 1 →
    rg (uL ⟨0, by omega⟩) = x.length →
    rg (uL ⟨1, by omega⟩) = ip →
    rg (uL ⟨2, by omega⟩) = u →
    rg (uL ⟨6, by omega⟩) = spec.sizeExpr.eval x.length →
    WRuns spec.stepProg w ip rg true ip
      (fun r' =>
        (∀ t : ℕ,
          (r' (uL ⟨3, by omega⟩) = 0 ↔ (gridOf x).mode t (fun _ => ⟨u, hu⟩) = .forallMode) ∧
          r' (uL ⟨4, by omega⟩) = ((gridOf x).leftNext t (fun _ => ⟨u, hu⟩) 0).val ∧
          r' (uL ⟨5, by omega⟩) = ((gridOf x).rightNext t (fun _ => ⟨u, hu⟩) 0).val) ∧
        r' (uL ⟨0, by omega⟩) = x.length ∧
        r' (uL ⟨1, by omega⟩) = ip ∧
        r' (uL ⟨2, by omega⟩) = u ∧
        r' (uL ⟨6, by omega⟩) = spec.sizeExpr.eval x.length)
      (subSteps x.length * (w.length + 2))
      (max (maxRegVal rg) (subPeak x.length + 2 * x.length + 2))

/-- Helper producing a protocol register index `⟨k, _⟩ : Fin U` when `39 ≤ U`. -/
@[inline] def gReg {U : ℕ} (hU : 39 ≤ U) (k : ℕ) (hk : k < 39 := by decide) : Fin U :=
  ⟨k, lt_of_lt_of_le hk hU⟩

/-- Value projection of `gReg`. -/
@[simp] theorem gReg_val {U : ℕ} (hU : 39 ≤ U) (k : ℕ) (hk : k < 39) :
    (gReg hU k hk).val = k := rfl

/-- ABI register map for the 7 fixed grid-hook registers `(0, 1, 2, 3, 4, 5, 6)`. -/
private def embedLow : Fin 7 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 11
  | ⟨2, _⟩ => 23
  | ⟨3, _⟩ => 25
  | ⟨4, _⟩ => 26
  | ⟨5, _⟩ => 27
  | ⟨6, _⟩ => 4

private theorem embedLow_inj : Function.Injective embedLow := by decide
private theorem embedLow_lt : ∀ i : Fin 7, embedLow i < 39 := by decide
private theorem embedLow_mem : ∀ i : Fin 7, embedLow i ∈ ([0, 11, 23, 25, 26, 27, 4] : List ℕ) := by decide

/-- Injective register embedding from a `UniformGridSpec`'s `7 + auxRegs + 12` registers into the
outer `U + 12` verifier registers (`39 + auxRegs ≤ U`), mapping ABI registers
`(0, 1, 2, 3, 4, 5, 6) ↦ (0, 11, 23, 25, 26, 27, 4)`, auxiliary registers `7 + k ↦ 39 + k`,
and scratch registers `sL s ↦ sL s`. -/
def embedGridReg (spec : UniformGridSpec) {U : ℕ} (hU : 39 + spec.auxRegs ≤ U)
    (r : Fin (7 + spec.auxRegs + 12)) : Fin (U + 12) :=
  if h7 : r.val < 7 then
    ⟨embedLow ⟨r.val, h7⟩, lt_of_lt_of_le (embedLow_lt _) (by omega)⟩
  else if ha : r.val < 7 + spec.auxRegs then
    ⟨39 + (r.val - 7), by omega⟩
  else
    ⟨U + (r.val - (7 + spec.auxRegs)), by have := r.isLt; omega⟩

/-- `embedGridReg` is injective. -/
theorem embedGridReg_injective (spec : UniformGridSpec) {U : ℕ} (hU : 39 + spec.auxRegs ≤ U) :
    Function.Injective (embedGridReg spec hU) := by
  intro a b hab
  have hval : (embedGridReg spec hU a).val = (embedGridReg spec hU b).val := congrArg Fin.val hab
  unfold embedGridReg at hval
  by_cases ha7 : a.val < 7 <;> by_cases hb7 : b.val < 7
  · simp only [ha7, hb7, ↓reduceDIte] at hval
    have heq : (⟨a.val, ha7⟩ : Fin 7) = ⟨b.val, hb7⟩ := embedLow_inj hval
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  · simp only [ha7, hb7, ↓reduceDIte] at hval
    have hlt := embedLow_lt ⟨a.val, ha7⟩
    split_ifs at hval <;> (dsimp only at hval; omega)
  · simp only [ha7, hb7, ↓reduceDIte] at hval
    have hlt := embedLow_lt ⟨b.val, hb7⟩
    split_ifs at hval <;> (dsimp only at hval; omega)
  · simp only [ha7, hb7, ↓reduceDIte] at hval
    by_cases haa : a.val < 7 + spec.auxRegs <;> by_cases hba : b.val < 7 + spec.auxRegs <;>
      simp only [haa, hba, ↓reduceDIte] at hval
    · exact Fin.ext (by omega)
    · omega
    · omega
    · exact Fin.ext (by omega)

/-- `embedGridReg` maps scratch registers identically (`sL s ↦ sL s`). -/
theorem embedGridReg_sL (spec : UniformGridSpec) {U : ℕ} (hU : 39 + spec.auxRegs ≤ U) (s : Fin 12) :
    embedGridReg spec hU (sL s) = sL s := by
  apply Fin.ext
  unfold embedGridReg
  have h1 : ¬ (7 + spec.auxRegs + s.val < 7) := by omega
  have h2 : ¬ (7 + spec.auxRegs + s.val < 7 + spec.auxRegs) := by omega
  simp only [sL, Fin.val_natAdd, h1, h2, ↓reduceDIte, Fin.val_mk]
  omega

/-- Grid ABI mapping for input length register `0 ↦ 0`. -/
theorem embedGridReg_abi0 (spec : UniformGridSpec) {U : ℕ} (hU : 39 + spec.auxRegs ≤ U) :
    embedGridReg spec hU (uL ⟨0, by omega⟩) = uL (gReg (by omega : 39 ≤ U) 0) := by
  apply Fin.ext; simp [embedGridReg, embedLow, uL, gReg]

/-- Grid ABI mapping for instruction-pointer register `1 ↦ 11`. -/
theorem embedGridReg_abi1 (spec : UniformGridSpec) {U : ℕ} (hU : 39 + spec.auxRegs ≤ U) :
    embedGridReg spec hU (uL ⟨1, by omega⟩) = uL (gReg (by omega : 39 ≤ U) 11) := by
  apply Fin.ext; simp [embedGridReg, embedLow, uL, gReg]

/-- Grid ABI mapping for grid-point index register `2 ↦ 23`. -/
theorem embedGridReg_abi2 (spec : UniformGridSpec) {U : ℕ} (hU : 39 + spec.auxRegs ≤ U) :
    embedGridReg spec hU (uL ⟨2, by omega⟩) = uL (gReg (by omega : 39 ≤ U) 23) := by
  apply Fin.ext; simp [embedGridReg, embedLow, uL, gReg]

/-- Grid ABI mapping for primary output register `3 ↦ 25`. -/
theorem embedGridReg_abi3 (spec : UniformGridSpec) {U : ℕ} (hU : 39 + spec.auxRegs ≤ U) :
    embedGridReg spec hU (uL ⟨3, by omega⟩) = uL (gReg (by omega : 39 ≤ U) 25) := by
  apply Fin.ext; simp [embedGridReg, embedLow, uL, gReg]

/-- Grid ABI mapping for left-child output register `4 ↦ 26`. -/
theorem embedGridReg_abi4 (spec : UniformGridSpec) {U : ℕ} (hU : 39 + spec.auxRegs ≤ U) :
    embedGridReg spec hU (uL ⟨4, by omega⟩) = uL (gReg (by omega : 39 ≤ U) 26) := by
  apply Fin.ext; simp [embedGridReg, embedLow, uL, gReg]

/-- Grid ABI mapping for right-child output register `5 ↦ 27`. -/
theorem embedGridReg_abi5 (spec : UniformGridSpec) {U : ℕ} (hU : 39 + spec.auxRegs ≤ U) :
    embedGridReg spec hU (uL ⟨5, by omega⟩) = uL (gReg (by omega : 39 ≤ U) 27) := by
  apply Fin.ext; simp [embedGridReg, embedLow, uL, gReg]

/-- Grid ABI mapping for grid-size bound register `6 ↦ 4`. -/
theorem embedGridReg_abi6 (spec : UniformGridSpec) {U : ℕ} (hU : 39 + spec.auxRegs ≤ U) :
    embedGridReg spec hU (uL ⟨6, by omega⟩) = uL (gReg (by omega : 39 ≤ U) 4) := by
  apply Fin.ext; simp [embedGridReg, embedLow, uL, gReg]

/-- `embedGridReg` preserves `NoHighScratch k`. -/
theorem embedGridReg_nhs (spec : UniformGridSpec) {U k : ℕ} (hU : 39 + spec.auxRegs ≤ U)
    {p : WProg (7 + spec.auxRegs + 12)} (h : NoHighScratch k p) :
    NoHighScratch k (p.mapReg (embedGridReg spec hU)) := by
  intro s hs
  rw [← embedGridReg_sL spec hU s, WProg.mapReg_writes (embedGridReg_injective spec hU)]
  exact h s hs

/-- Lifting any `WRuns` specification across `embedGridReg`. -/
theorem embedGridReg_runs (spec : UniformGridSpec) {U : ℕ} (hU : 39 + spec.auxRegs ≤ U)
    {prog : WProg (7 + spec.auxRegs + 12)} {w : List Bool} {ip : ℕ}
    {rg : Fin (U + 12) → ℕ} {P : (Fin (7 + spec.auxRegs + 12) → ℕ) → Prop} {S K : ℕ}
    (hruns : WRuns prog w ip (rg ∘ embedGridReg spec hU) true ip P S K) :
    WRuns (prog.mapReg (embedGridReg spec hU)) w ip rg true ip
      (fun r' => P (r' ∘ embedGridReg spec hU) ∧
        ∀ j : Fin U, j.val < 39 → j.val ∉ ([0, 11, 23, 25, 26, 27, 4] : List ℕ) →
          r' (uL j) = rg (uL j))
      S (max (maxRegVal rg) K) := by
  have hmap := WProg.mapReg_eval (embedGridReg_injective spec hU) w prog ip rg
  obtain ⟨hok, hip, hP, hst, hpk⟩ := hruns
  refine ⟨hmap.1.trans hok, fun _ => hmap.2.1.trans (hip rfl), fun _ => ⟨?_, fun j hj hnot => ?_⟩,
    by rw [hmap.2.2.1]; exact hst, le_trans hmap.2.2.2.2.2 (max_le_max le_rfl hpk)⟩
  · have hcomp : ((prog.mapReg (embedGridReg spec hU)).eval w ip rg).regs ∘ embedGridReg spec hU =
        (prog.eval w ip (rg ∘ embedGridReg spec hU)).regs := funext hmap.2.2.2.1
    rw [hcomp]; exact hP rfl
  · apply hmap.2.2.2.2.1
    intro i hi
    have hval : (embedGridReg spec hU i).val = j.val := by
      have := congrArg Fin.val hi; simpa [uL] using this
    unfold embedGridReg at hval
    by_cases hi7 : i.val < 7
    · simp only [hi7, ↓reduceDIte] at hval
      exact hnot (hval ▸ embedLow_mem ⟨i.val, hi7⟩)
    · simp only [hi7, ↓reduceDIte] at hval
      split_ifs at hval <;> (dsimp only at hval; omega)

/-- Read-only protocol-constant invariant on registers `0..10, 12..14`. -/
structure GridConsts {U : ℕ} (hU : 39 ≤ U) (n c C off B T p : ℕ)
    (r : Fin (U + 12) → ℕ) : Prop where
  -- Input length register `r0 = n`.
  rN_eq : r (uL (gReg hU 0)) = n
  -- Copy index register `r1 = c`.
  rCopy_eq : r (uL (gReg hU 1)) = c
  -- Total copies register `r2 = C`.
  rCopies_eq : r (uL (gReg hU 2)) = C
  -- Round offset register `r3 = off`.
  rOff_eq : r (uL (gReg hU 3)) = off
  -- Grid size register `r4 = B`.
  rB_eq : r (uL (gReg hU 4)) = B
  -- Alternating time bound register `r5 = T`.
  rT_eq : r (uL (gReg hU 5)) = T
  -- Prime modulus register `r6 = p`.
  rP_eq : r (uL (gReg hU 6)) = p
  -- Chunk bit-width register `r7 = chunkBits p`.
  rBP_eq : r (uL (gReg hU 7)) = chunkBits p
  -- Message chunk count register `r8 = 2 * (B - 1) + 1`.
  rMC_eq : r (uL (gReg hU 8)) = 2 * (B - 1) + 1
  -- Degree bound register `r9 = B - 1`.
  rDeg_eq : r (uL (gReg hU 9)) = B - 1
  -- Transcript base input position `r10 = 2 * n + 3`.
  rStartIp_eq : r (uL (gReg hU 10)) = 2 * n + 3
  -- Round bit stride `r12 = C * (2 * (B - 1) + 2) * chunkBits p`.
  rStride_eq : r (uL (gReg hU 12)) = C * (2 * (B - 1) + 2) * chunkBits p
  -- Copy message offset `r13 = c * (2 * (B - 1) + 1) * chunkBits p`.
  rMsgOff_eq : r (uL (gReg hU 13)) = c * (2 * (B - 1) + 1) * chunkBits p
  -- Copy coin offset `r14 = (C * (2 * (B - 1) + 1) + c) * chunkBits p`.
  rCoinOff_eq : r (uL (gReg hU 14)) = (C * (2 * (B - 1) + 1) + c) * chunkBits p

/-- Congruence lemma preserving `GridConsts` when registers `0..10, 12..14` agree. -/
theorem GridConsts.of_agree {U : ℕ} {hU : 39 ≤ U} {n c C off B T p : ℕ}
    {r1 r2 : Fin (U + 12) → ℕ} (hc : GridConsts hU n c C off B T p r1)
    (hagree : ∀ k : Fin U, k.val ≤ 14 → k.val ≠ 11 → r2 (uL k) = r1 (uL k)) :
    GridConsts hU n c C off B T p r2 where
  rN_eq := (hagree _ (by dsimp only [gReg]; omega) (by dsimp only [gReg]; omega)).trans hc.rN_eq
  rCopy_eq := (hagree _ (by dsimp only [gReg]; omega) (by dsimp only [gReg]; omega)).trans hc.rCopy_eq
  rCopies_eq := (hagree _ (by dsimp only [gReg]; omega) (by dsimp only [gReg]; omega)).trans hc.rCopies_eq
  rOff_eq := (hagree _ (by dsimp only [gReg]; omega) (by dsimp only [gReg]; omega)).trans hc.rOff_eq
  rB_eq := (hagree _ (by dsimp only [gReg]; omega) (by dsimp only [gReg]; omega)).trans hc.rB_eq
  rT_eq := (hagree _ (by dsimp only [gReg]; omega) (by dsimp only [gReg]; omega)).trans hc.rT_eq
  rP_eq := (hagree _ (by dsimp only [gReg]; omega) (by dsimp only [gReg]; omega)).trans hc.rP_eq
  rBP_eq := (hagree _ (by dsimp only [gReg]; omega) (by dsimp only [gReg]; omega)).trans hc.rBP_eq
  rMC_eq := (hagree _ (by dsimp only [gReg]; omega) (by dsimp only [gReg]; omega)).trans hc.rMC_eq
  rDeg_eq := (hagree _ (by dsimp only [gReg]; omega) (by dsimp only [gReg]; omega)).trans hc.rDeg_eq
  rStartIp_eq := (hagree _ (by dsimp only [gReg]; omega) (by dsimp only [gReg]; omega)).trans hc.rStartIp_eq
  rStride_eq := (hagree _ (by dsimp only [gReg]; omega) (by dsimp only [gReg]; omega)).trans hc.rStride_eq
  rMsgOff_eq := (hagree _ (by dsimp only [gReg]; omega) (by dsimp only [gReg]; omega)).trans hc.rMsgOff_eq
  rCoinOff_eq := (hagree _ (by dsimp only [gReg]; omega) (by dsimp only [gReg]; omega)).trans hc.rCoinOff_eq

/-- `GridConsts` is preserved under updates to registers `d ≥ 15`. -/
theorem GridConsts.upd {U : ℕ} {hU : 39 ≤ U} {n c C off B T p : ℕ}
    {r1 r2 : Fin (U + 12) → ℕ} {d : Fin U} {val : ℕ}
    (hc : GridConsts hU n c C off B T p r1) (hu : UserUpd r1 d val r2) (hd : 15 ≤ d.val) :
    GridConsts hU n c C off B T p r2 :=
  hc.of_agree fun k hk _ => userUpd_val_ne hu (by omega)

/-- Chunk-extraction helper for copy `c` of `C` inside `encInputPrefix x ++ encIPTranscript ...`. -/
theorem transcript_msg_bits {x : Word} {R_tot p C c mChunks : ℕ}
    (hp : 0 < p) (hc : c < C)
    (MS : Fin R_tot → Fin (p ^ (C * mChunks))) (CS : Fin R_tot → Fin (p ^ (C * 1)))
    (rIdx : Fin R_tot) (j : Fin mChunks) (k : ℕ) (hk : k < chunkBits p) :
    let w := encInputPrefix x ++ encIPTranscript R_tot p (C * mChunks) p (C * 1) MS CS
    let stride := C * (mChunks + 1) * chunkBits p
    let msgBase := (2 * x.length + 3) + rIdx.val * stride + c * mChunks * chunkBits p
    let m := extractCopyFin hp C c hc (MS rIdx)
    w[msgBase - 1 + j.val * chunkBits p + k]? =
      GetElem?.getElem? (encBitsBE (chunkBits p) (digitAt p m.val j.val)) k := by
  intro w stride msgBase m
  have hprefix : (encInputPrefix x).length = 2 * x.length + 2 := encInputPrefix_length x
  have hge : (encInputPrefix x).length ≤ msgBase - 1 + j.val * chunkBits p + k := by
    rw [hprefix]; dsimp only [msgBase]; omega
  rw [show w[msgBase - 1 + j.val * chunkBits p + k]? =
      GetElem?.getElem? (encIPTranscript R_tot p (C * mChunks) p (C * 1) MS CS)
        (msgBase - 1 + j.val * chunkBits p + k - (2 * x.length + 2)) by
      dsimp only [w]; rw [List.getElem?_append_right hge, hprefix]]
  have hcj : c * mChunks + j.val < C * mChunks := by
    have h1 : (c + 1) * mChunks ≤ C * mChunks := Nat.mul_le_mul_right mChunks hc
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hstride : C * mChunks * chunkBits p + C * 1 * chunkBits p = stride := by
    dsimp only [stride]; ring
  have hidx : msgBase - 1 + j.val * chunkBits p + k - (2 * x.length + 2) =
      rIdx.val * (C * mChunks * chunkBits p + C * 1 * chunkBits p) +
        (c * mChunks + j.val) * chunkBits p + k := by
    rw [hstride]; dsimp only [msgBase]; ring_nf; omega
  rw [hidx, encIPTranscript_getElem?_msg R_tot p (C * mChunks) p (C * 1) MS CS rIdx ⟨c * mChunks + j.val, hcj⟩ k hk]
  rw [digitAt_extractCopyFin hp C c hc (MS rIdx) j]

/-- Coin-extraction helper for copy `c` of `C` inside `encInputPrefix x ++ encIPTranscript ...`. -/
theorem transcript_coin_bits {x : Word} {R_tot p C c mChunks : ℕ}
    (hp : 0 < p) (hc : c < C)
    (MS : Fin R_tot → Fin (p ^ (C * mChunks))) (CS : Fin R_tot → Fin (p ^ (C * 1)))
    (rIdx : Fin R_tot) (k : ℕ) (hk : k < chunkBits p) :
    let w := encInputPrefix x ++ encIPTranscript R_tot p (C * mChunks) p (C * 1) MS CS
    let stride := C * (mChunks + 1) * chunkBits p
    let coinPos := (2 * x.length + 3) + rIdx.val * stride + (C * mChunks + c) * chunkBits p
    let cVal := (extractCopyFin hp C c hc (CS rIdx)).val
    w[coinPos - 1 + k]? = GetElem?.getElem? (encBitsBE (chunkBits p) cVal) k := by
  intro w stride coinPos cVal
  have hprefix : (encInputPrefix x).length = 2 * x.length + 2 := encInputPrefix_length x
  have hge : (encInputPrefix x).length ≤ coinPos - 1 + k := by
    rw [hprefix]; dsimp only [coinPos]; omega
  rw [show w[coinPos - 1 + k]? =
      GetElem?.getElem? (encIPTranscript R_tot p (C * mChunks) p (C * 1) MS CS)
        (coinPos - 1 + k - (2 * x.length + 2)) by
      dsimp only [w]; rw [List.getElem?_append_right hge, hprefix]]
  have hstride : C * mChunks * chunkBits p + C * 1 * chunkBits p = stride := by
    dsimp only [stride]; ring
  have hc1 : c < C * 1 := by omega
  have hidx : coinPos - 1 + k - (2 * x.length + 2) =
      rIdx.val * (C * mChunks * chunkBits p + C * 1 * chunkBits p) +
        (C * mChunks) * chunkBits p + c * chunkBits p + k := by
    rw [hstride]; dsimp only [coinPos]; ring_nf; omega
  rw [hidx, encIPTranscript_getElem?_coin R_tot p (C * mChunks) p (C * 1) MS CS rIdx ⟨c, hc1⟩ k hk]
  have hd0 := digitAt_extractCopyFin hp C c hc (CS rIdx) ⟨0, by decide⟩
  simp only [mul_one, add_zero] at hd0
  have hlt : cVal < p := by
    have := (extractCopyFin hp C c hc (CS rIdx)).isLt; simpa [pow_one] using this
  have hmod : digitAt p cVal 0 = cVal := by
    unfold digitAt; simp [Nat.mod_eq_of_lt hlt]
  rw [← hd0, hmod]

/-- Execute one univariate (`m = 1`) sum-check round: sum `g(a)` over `a ∈ 0..B-1`, check against
`rClaim` (clearing `rAcc` on mismatch), read coin into `rCoinOut`, update `rClaim := g(coin)`,
and advance `rRoundPos += rStride` (`NoHighScratch 11`, uses `wForLoopU` slot `1`). -/
def gridSumCheckRoundProg {U : ℕ} (hU : 39 ≤ U) (rCoinOut : Fin U) : WProg (U + 12) :=
  wAddU (gReg hU 24) (gReg hU 15) (gReg hU 13) ;;
  wConstU (gReg hU 30) 0 ;;
  wForLoopU (gReg hU 23) (gReg hU 4) 1
    (wEvalPolyAtU (gReg hU 32) (gReg hU 23) (gReg hU 24) (gReg hU 8) (gReg hU 7) (gReg hU 6)
       (gReg hU 11) (gReg hU 34) (gReg hU 35) (gReg hU 36) (gReg hU 37) (gReg hU 38) ;;
     wAddModU (gReg hU 30) (gReg hU 30) (gReg hU 32) (gReg hU 6)) ;;
  wIfEqU (gReg hU 30) (gReg hU 18) .skip (wConstU (gReg hU 16) 0) ;;
  wAddU (gReg hU 33) (gReg hU 15) (gReg hU 14) ;;
  wReadChunkAtU rCoinOut (gReg hU 33) (gReg hU 7) (gReg hU 11) ;;
  wEvalPolyAtU (gReg hU 18) rCoinOut (gReg hU 24) (gReg hU 8) (gReg hU 7) (gReg hU 6)
    (gReg hU 11) (gReg hU 34) (gReg hU 35) (gReg hU 36) (gReg hU 37) (gReg hU 38) ;;
  wAddU (gReg hU 15) (gReg hU 15) (gReg hU 12)

/-- `gridSumCheckRoundProg` is well-formed. -/
theorem gridSumCheckRoundProg_wf {U : ℕ} (hU : 39 ≤ U) (rCoinOut : Fin U) :
    (gridSumCheckRoundProg hU rCoinOut).WF = true := by
  unfold gridSumCheckRoundProg
  have hbw : (wEvalPolyAtU (gReg hU 32) (gReg hU 23) (gReg hU 24) (gReg hU 8) (gReg hU 7)
      (gReg hU 6) (gReg hU 11) (gReg hU 34) (gReg hU 35) (gReg hU 36) (gReg hU 37) (gReg hU 38) ;;
      wAddModU (gReg hU 30) (gReg hU 30) (gReg hU 32) (gReg hU 6)).WF = true := by
    simp [WProg.WF, wEvalPolyAtU_wf, wAddModU_wf]
  have hbn : NoHighScratch 10
      (wEvalPolyAtU (gReg hU 32) (gReg hU 23) (gReg hU 24) (gReg hU 8) (gReg hU 7)
        (gReg hU 6) (gReg hU 11) (gReg hU 34) (gReg hU 35) (gReg hU 36) (gReg hU 37) (gReg hU 38) ;;
       wAddModU (gReg hU 30) (gReg hU 30) (gReg hU 32) (gReg hU 6)) :=
    NoHighScratch.seq (wEvalPolyAtU_nhs _ _ _ _ _ _ _ _ _ _ _ _)
      ((wAddModU_nhs _ _ _ _).mono (by decide))
  simp only [WProg.WF, wAddU_wf, wConstU_wf, wForLoopU_wf _ _ 1 hbw hbn,
    wIfEqU_wf _ _ (pEq := .skip) rfl (wConstU_wf _ _), wReadChunkAtU_wf, wEvalPolyAtU_wf, Bool.and_self]

/-- `gridSumCheckRoundProg` satisfies `NoHighScratch 11`. -/
theorem gridSumCheckRoundProg_nhs {U : ℕ} (hU : 39 ≤ U) (rCoinOut : Fin U) :
    NoHighScratch 11 (gridSumCheckRoundProg hU rCoinOut) := by
  have hbn : NoHighScratch 10
      (wEvalPolyAtU (gReg hU 32) (gReg hU 23) (gReg hU 24) (gReg hU 8) (gReg hU 7)
        (gReg hU 6) (gReg hU 11) (gReg hU 34) (gReg hU 35) (gReg hU 36) (gReg hU 37) (gReg hU 38) ;;
       wAddModU (gReg hU 30) (gReg hU 30) (gReg hU 32) (gReg hU 6)) :=
    NoHighScratch.seq (wEvalPolyAtU_nhs _ _ _ _ _ _ _ _ _ _ _ _)
      ((wAddModU_nhs _ _ _ _).mono (by decide))
  exact NoHighScratch.seq ((wAddU_nhs _ _ _).mono (by decide))
    (NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
      (NoHighScratch.seq (wForLoopU_nhs _ _ 1 hbn)
        (NoHighScratch.seq (wIfEqU_nhs (by decide) _ _ (nhs_skip 11) ((wConstU_nhs _ _).mono (by decide)))
          (NoHighScratch.seq ((wAddU_nhs _ _ _).mono (by decide))
            (NoHighScratch.seq ((wReadChunkAtU_nhs _ _ _ _).mono (by decide))
              (NoHighScratch.seq ((wEvalPolyAtU_nhs _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide))
                ((wAddU_nhs _ _ _).mono (by decide))))))))

/-- Execute one univariate (`m = 1`) line-reduction round: check `deg(q) ≤ B - 1`, compute
`(wiringAnd, wiringOr)` via `spec.stepProg` and `wLagrange1U`, check `gateComb wand wor q(0) q(1) = claim`,
read coin `τ`, update `rR := v + τ · (w - v)` and `rClaim := q(τ)`, and advance `rRoundPos += rStride`
(`NoHighScratch 11`, uses `wForLoopU` slot `1`). -/
def gridLineRoundProg (spec : UniformGridSpec) {U : ℕ} (hU : 39 + spec.auxRegs ≤ U) :
    WProg (U + 12) :=
  have hU39 : 39 ≤ U := by omega
  wAddU (gReg hU39 24) (gReg hU39 15) (gReg hU39 13) ;;
  wCheckDegPolyU (gReg hU39 32) (gReg hU39 9) (gReg hU39 24) (gReg hU39 8) (gReg hU39 7)
    (gReg hU39 11) (gReg hU39 34) (gReg hU39 36) (gReg hU39 37) ;;
  wIfZeroU (gReg hU39 32) (wConstU (gReg hU39 16) 0) .skip ;;
  wConstU (gReg hU39 28) 0 ;;
  wConstU (gReg hU39 29) 0 ;;
  wForLoopU (gReg hU39 23) (gReg hU39 4) 1
    (spec.stepProg.mapReg (embedGridReg spec hU) ;;
     wLagrange1U (gReg hU39 33) (gReg hU39 4) (gReg hU39 23) (gReg hU39 17) (gReg hU39 6)
       (gReg hU39 34) (gReg hU39 35) (gReg hU39 36) (gReg hU39 37) (gReg hU39 38) ;;
     wLagrange1U (gReg hU39 32) (gReg hU39 4) (gReg hU39 26) (gReg hU39 20) (gReg hU39 6)
       (gReg hU39 34) (gReg hU39 35) (gReg hU39 36) (gReg hU39 37) (gReg hU39 38) ;;
     wMulModU (gReg hU39 33) (gReg hU39 33) (gReg hU39 32) (gReg hU39 6) ;;
     wLagrange1U (gReg hU39 32) (gReg hU39 4) (gReg hU39 27) (gReg hU39 21) (gReg hU39 6)
       (gReg hU39 34) (gReg hU39 35) (gReg hU39 36) (gReg hU39 37) (gReg hU39 38) ;;
     wMulModU (gReg hU39 33) (gReg hU39 33) (gReg hU39 32) (gReg hU39 6) ;;
     wIfZeroU (gReg hU39 25)
       (wAddModU (gReg hU39 28) (gReg hU39 28) (gReg hU39 33) (gReg hU39 6))
       (wAddModU (gReg hU39 29) (gReg hU39 29) (gReg hU39 33) (gReg hU39 6))) ;;
  wConstU (gReg hU39 33) 0 ;;
  wEvalPolyAtU (gReg hU39 30) (gReg hU39 33) (gReg hU39 24) (gReg hU39 8) (gReg hU39 7)
    (gReg hU39 6) (gReg hU39 11) (gReg hU39 34) (gReg hU39 35) (gReg hU39 36) (gReg hU39 37)
    (gReg hU39 38) ;;
  wConstU (gReg hU39 33) 1 ;;
  wEvalPolyAtU (gReg hU39 31) (gReg hU39 33) (gReg hU39 24) (gReg hU39 8) (gReg hU39 7)
    (gReg hU39 6) (gReg hU39 11) (gReg hU39 34) (gReg hU39 35) (gReg hU39 36) (gReg hU39 37)
    (gReg hU39 38) ;;
  wMulModU (gReg hU39 33) (gReg hU39 30) (gReg hU39 31) (gReg hU39 6) ;;
  wAddModU (gReg hU39 34) (gReg hU39 30) (gReg hU39 31) (gReg hU39 6) ;;
  wSubModU (gReg hU39 34) (gReg hU39 34) (gReg hU39 33) (gReg hU39 6) ;;
  wMulModU (gReg hU39 33) (gReg hU39 28) (gReg hU39 33) (gReg hU39 6) ;;
  wMulModU (gReg hU39 34) (gReg hU39 29) (gReg hU39 34) (gReg hU39 6) ;;
  wAddModU (gReg hU39 32) (gReg hU39 33) (gReg hU39 34) (gReg hU39 6) ;;
  wIfEqU (gReg hU39 32) (gReg hU39 18) .skip (wConstU (gReg hU39 16) 0) ;;
  wAddU (gReg hU39 33) (gReg hU39 15) (gReg hU39 14) ;;
  wReadChunkAtU (gReg hU39 22) (gReg hU39 33) (gReg hU39 7) (gReg hU39 11) ;;
  wSubModU (gReg hU39 33) (gReg hU39 21) (gReg hU39 20) (gReg hU39 6) ;;
  wMulModU (gReg hU39 33) (gReg hU39 22) (gReg hU39 33) (gReg hU39 6) ;;
  wAddModU (gReg hU39 17) (gReg hU39 20) (gReg hU39 33) (gReg hU39 6) ;;
  wEvalPolyAtU (gReg hU39 18) (gReg hU39 22) (gReg hU39 24) (gReg hU39 8) (gReg hU39 7)
    (gReg hU39 6) (gReg hU39 11) (gReg hU39 34) (gReg hU39 35) (gReg hU39 36) (gReg hU39 37)
    (gReg hU39 38) ;;
  wAddU (gReg hU39 15) (gReg hU39 15) (gReg hU39 12)

/-- `gridLineRoundProg` is well-formed whenever `spec.stepProg` is well-formed and `NoHighScratch 10`. -/
theorem gridLineRoundProg_wf (spec : UniformGridSpec) {U : ℕ} (hU : 39 + spec.auxRegs ≤ U)
    (hwf : spec.stepProg.WF = true) (hnhs : NoHighScratch 10 spec.stepProg) :
    (gridLineRoundProg spec hU).WF = true := by
  unfold gridLineRoundProg
  dsimp only
  simp only [WProg.WF, wAddU_wf, wCheckDegPolyU_wf,
    wIfZeroU_wf _ (wConstU_wf _ _) (show WProg.skip.WF = true from rfl),
    wConstU_wf, wEvalPolyAtU_wf, wMulModU_wf, wAddModU_wf, wSubModU_wf,
    wIfEqU_wf _ _ (pEq := .skip) rfl (wConstU_wf _ _), wReadChunkAtU_wf, Bool.and_true, Bool.true_and]
  refine wForLoopU_wf _ _ 1 ?_ ?_
  · simp only [WProg.WF, WProg.mapReg_wf (embedGridReg_injective spec hU), hwf,
      wLagrange1U_wf, wMulModU_wf, wIfZeroU_wf _ (wAddModU_wf _ _ _ _) (wAddModU_wf _ _ _ _),
      Bool.and_self]
  · exact NoHighScratch.seq (embedGridReg_nhs spec hU hnhs)
      (NoHighScratch.seq (wLagrange1U_nhs _ _ _ _ _ _ _ _ _ _)
        (NoHighScratch.seq (wLagrange1U_nhs _ _ _ _ _ _ _ _ _ _)
          (NoHighScratch.seq ((wMulModU_nhs _ _ _ _).mono (by decide))
            (NoHighScratch.seq (wLagrange1U_nhs _ _ _ _ _ _ _ _ _ _)
              (NoHighScratch.seq ((wMulModU_nhs _ _ _ _).mono (by decide))
                (wIfZeroU_nhs (by decide) _ ((wAddModU_nhs _ _ _ _).mono (by decide))
                  ((wAddModU_nhs _ _ _ _).mono (by decide))))))))

/-- `gridLineRoundProg` satisfies `NoHighScratch 11` whenever `spec.stepProg` satisfies `NoHighScratch 10`. -/
theorem gridLineRoundProg_nhs (spec : UniformGridSpec) {U : ℕ} (hU : 39 + spec.auxRegs ≤ U)
    (hnhs : NoHighScratch 10 spec.stepProg) :
    NoHighScratch 11 (gridLineRoundProg spec hU) := by
  unfold gridLineRoundProg; dsimp only
  refine NoHighScratch.seq ((wAddU_nhs _ _ _).mono (by decide))
    (NoHighScratch.seq ((wCheckDegPolyU_nhs _ _ _ _ _ _ _ _ _).mono (by decide))
      (NoHighScratch.seq (wIfZeroU_nhs (by decide) _ ((wConstU_nhs _ _).mono (by decide)) (nhs_skip 11))
        (NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
          (NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
            (NoHighScratch.seq (wForLoopU_nhs _ _ 1 ?_)
              (NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
                (NoHighScratch.seq ((wEvalPolyAtU_nhs _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide))
                  (NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
                    (NoHighScratch.seq ((wEvalPolyAtU_nhs _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide))
                      (NoHighScratch.seq ((wMulModU_nhs _ _ _ _).mono (by decide))
                        (NoHighScratch.seq ((wAddModU_nhs _ _ _ _).mono (by decide))
                          (NoHighScratch.seq ((wSubModU_nhs _ _ _ _).mono (by decide))
                            (NoHighScratch.seq ((wMulModU_nhs _ _ _ _).mono (by decide))
                              (NoHighScratch.seq ((wMulModU_nhs _ _ _ _).mono (by decide))
                                (NoHighScratch.seq ((wAddModU_nhs _ _ _ _).mono (by decide))
                                  (NoHighScratch.seq (wIfEqU_nhs (by decide) _ _ (nhs_skip 11)
                                      ((wConstU_nhs _ _).mono (by decide)))
                                    (NoHighScratch.seq ((wAddU_nhs _ _ _).mono (by decide))
                                      (NoHighScratch.seq ((wReadChunkAtU_nhs _ _ _ _).mono (by decide))
                                        (NoHighScratch.seq ((wSubModU_nhs _ _ _ _).mono (by decide))
                                          (NoHighScratch.seq ((wMulModU_nhs _ _ _ _).mono (by decide))
                                            (NoHighScratch.seq ((wAddModU_nhs _ _ _ _).mono (by decide))
                                              (NoHighScratch.seq
                                                ((wEvalPolyAtU_nhs _ _ _ _ _ _ _ _ _ _ _ _).mono (by decide))
                                                ((wAddU_nhs _ _ _).mono (by decide))))))))))))))))))))))))
  exact NoHighScratch.seq (embedGridReg_nhs spec hU hnhs)
    (NoHighScratch.seq (wLagrange1U_nhs _ _ _ _ _ _ _ _ _ _)
      (NoHighScratch.seq (wLagrange1U_nhs _ _ _ _ _ _ _ _ _ _)
        (NoHighScratch.seq ((wMulModU_nhs _ _ _ _).mono (by decide))
          (NoHighScratch.seq (wLagrange1U_nhs _ _ _ _ _ _ _ _ _ _)
            (NoHighScratch.seq ((wMulModU_nhs _ _ _ _).mono (by decide))
              (wIfZeroU_nhs (by decide) _ ((wAddModU_nhs _ _ _ _).mono (by decide))
                ((wAddModU_nhs _ _ _ _).mono (by decide))))))))

/-- Base-layer (`t = 0`) LDE verification: computes `layerLDE p G 0 (fun _ => r)` via
`spec.leafProg` + `wLagrange1U` in `wForLoopU` slot `1`, and clears `rAcc` if it disagrees with
`rClaim`. -/
def gridBaseCheckProg (spec : UniformGridSpec) {U : ℕ} (hU : 39 + spec.auxRegs ≤ U) :
    WProg (U + 12) :=
  have hU39 : 39 ≤ U := by omega
  wConstU (gReg hU39 30) 0 ;;
  wForLoopU (gReg hU39 23) (gReg hU39 4) 1
    (spec.leafProg.mapReg (embedGridReg spec hU) ;;
     wLagrange1U (gReg hU39 32) (gReg hU39 4) (gReg hU39 23) (gReg hU39 17) (gReg hU39 6)
       (gReg hU39 34) (gReg hU39 35) (gReg hU39 36) (gReg hU39 37) (gReg hU39 38) ;;
     wIfZeroU (gReg hU39 25) .skip
       (wAddModU (gReg hU39 30) (gReg hU39 30) (gReg hU39 32) (gReg hU39 6))) ;;
  wIfEqU (gReg hU39 30) (gReg hU39 18) .skip (wConstU (gReg hU39 16) 0)

/-- `gridBaseCheckProg` is well-formed whenever `spec.leafProg` is well-formed and `NoHighScratch 10`. -/
theorem gridBaseCheckProg_wf (spec : UniformGridSpec) {U : ℕ} (hU : 39 + spec.auxRegs ≤ U)
    (hwf : spec.leafProg.WF = true) (hnhs : NoHighScratch 10 spec.leafProg) :
    (gridBaseCheckProg spec hU).WF = true := by
  unfold gridBaseCheckProg; dsimp only
  simp only [WProg.WF, wConstU_wf, wIfEqU_wf _ _ (pEq := .skip) rfl (wConstU_wf _ _),
    Bool.and_true, Bool.true_and]
  refine wForLoopU_wf _ _ 1 ?_ ?_
  · simp only [WProg.WF, WProg.mapReg_wf (embedGridReg_injective spec hU), hwf,
      wLagrange1U_wf, wIfZeroU_wf _ (pZ := .skip) rfl (wAddModU_wf _ _ _ _), Bool.and_self]
  · exact NoHighScratch.seq (embedGridReg_nhs spec hU hnhs)
      (NoHighScratch.seq (wLagrange1U_nhs _ _ _ _ _ _ _ _ _ _)
        (wIfZeroU_nhs (by decide) _ (nhs_skip 10) ((wAddModU_nhs _ _ _ _).mono (by decide))))

/-- `gridBaseCheckProg` satisfies `NoHighScratch 11` whenever `spec.leafProg` satisfies
`NoHighScratch 10`. -/
theorem gridBaseCheckProg_nhs (spec : UniformGridSpec) {U : ℕ} (hU : 39 + spec.auxRegs ≤ U)
    (hnhs : NoHighScratch 10 spec.leafProg) :
    NoHighScratch 11 (gridBaseCheckProg spec hU) := by
  unfold gridBaseCheckProg; dsimp only
  refine NoHighScratch.seq ((wConstU_nhs _ _).mono (by decide))
    (NoHighScratch.seq (wForLoopU_nhs _ _ 1 ?_)
      (wIfEqU_nhs (by decide) _ _ (nhs_skip 11) ((wConstU_nhs _ _).mono (by decide))))
  exact NoHighScratch.seq (embedGridReg_nhs spec hU hnhs)
    (NoHighScratch.seq (wLagrange1U_nhs _ _ _ _ _ _ _ _ _ _)
      (wIfZeroU_nhs (by decide) _ (nhs_skip 10) ((wAddModU_nhs _ _ _ _).mono (by decide))))

/-- Helper bounding `wEvalPolyAtU_runs` steps by `750 * (p + 2) ^ 5 * (w.length + 2)`. -/
theorem evalPoly_steps_le {D p wlen msgBase : ℕ} (hp2 : 2 ≤ p)
    (hD : D + 1 ≤ 2 * p) (hmb : msgBase ≤ wlen + 1) :
    (D + 1) * (200 * (p + 2) ^ 4 + 100 * (wlen + p + 4) * (p + 2) + 200) + 30 * (msgBase + 2) ≤
      750 * (p + 2) ^ 5 * (wlen + 2) := by
  have h1 : wlen + p + 4 ≤ (p + 2) * (wlen + 2) := by nlinarith only [hp2]
  have h2 : (wlen + p + 4) * (p + 2) ≤ (p + 2) ^ 2 * (wlen + 2) := by
    have := Nat.mul_le_mul_right (p + 2) h1; nlinarith only [this]
  have h24 : (p + 2) ^ 2 ≤ (p + 2) ^ 4 := by
    have h16 : 1 ≤ (p + 2) ^ 2 := by nlinarith only [hp2]
    have := Nat.mul_le_mul_left ((p + 2) ^ 2) h16
    have he : (p + 2) ^ 2 * (p + 2) ^ 2 = (p + 2) ^ 4 := by ring
    omega
  have h3 : (p + 2) ^ 2 * (wlen + 2) ≤ (p + 2) ^ 4 * (wlen + 2) := Nat.mul_le_mul_right _ h24
  have h4 : 200 ≤ 50 * (p + 2) ^ 4 * (wlen + 2) := by
    have hp4 : 16 ≤ (p + 2) ^ 4 := by
      have := Nat.pow_le_pow_left (show 4 ≤ p + 2 by omega) 4; omega
    nlinarith only [hp4]
  have h5 : 200 * (p + 2) ^ 4 + 100 * (wlen + p + 4) * (p + 2) + 200 ≤
      350 * (p + 2) ^ 4 * (wlen + 2) := by
    have h200 : 200 * (p + 2) ^ 4 ≤ 200 * (p + 2) ^ 4 * (wlen + 2) := by
      exact Nat.le_mul_of_pos_right _ (by omega)
    nlinarith only [h2, h3, h4, h200]
  have h6 : (D + 1) * (200 * (p + 2) ^ 4 + 100 * (wlen + p + 4) * (p + 2) + 200) ≤
      700 * (p + 2) ^ 5 * (wlen + 2) := by
    have hm := Nat.mul_le_mul (show D + 1 ≤ 2 * (p + 2) by omega) h5
    have he : 2 * (p + 2) * (350 * (p + 2) ^ 4 * (wlen + 2)) = 700 * (p + 2) ^ 5 * (wlen + 2) := by
      ring
    omega
  have h7 : 30 * (msgBase + 2) ≤ 50 * (p + 2) ^ 5 * (wlen + 2) := by
    have hp5 : 1 ≤ (p + 2) ^ 5 := Nat.one_le_pow 5 _ (by omega)
    have hm : wlen + 3 ≤ 2 * (wlen + 2) := by omega
    nlinarith only [hmb, hp5, hm]
  nlinarith only [h6, h7]

/-- Preservation of `GridConsts` under updating register `23` (`rU`). -/
theorem gridConsts_upd23 {U : ℕ} {hU : 39 ≤ U} {n c C off B T p : ℕ}
    {r : Fin (U + 12) → ℕ} (hc : GridConsts hU n c C off B T p r) (v : ℕ) :
    GridConsts hU n c C off B T p
      (fun x => if h : x.val < U then Function.update (r ∘ uL) (gReg hU 23) v ⟨x.val, h⟩ else 0) :=
  hc.of_agree fun k hk _ => by
    have hne : k ≠ gReg hU 23 := Fin.ne_of_val_ne (by dsimp only [gReg]; omega)
    simp [uL, k.isLt, Function.update_of_ne hne]

/-- Preservation of `GridConsts` under `UserUpd` of protocol register `k ≥ 15`. -/
theorem gridConsts_updReg {U : ℕ} {hU : 39 ≤ U} {n c C off B T p : ℕ}
    {r1 r2 : Fin (U + 12) → ℕ} {k : ℕ} {hk : k < 39} {val : ℕ}
    (hc : GridConsts hU n c C off B T p r1) (hu : UserUpd r1 (gReg hU k hk) val r2)
    (h15 : 15 ≤ k := by decide) : GridConsts hU n c C off B T p r2 :=
  hc.upd hu h15

/-- Literal protocol register indices `a ≠ b` have distinct `.val`s. -/
theorem gReg_val_ne {U : ℕ} {hU : 39 ≤ U} {a b : ℕ} {ha : a < 39} {hb : b < 39}
    (h : a ≠ b := by decide) : (gReg hU a ha).val ≠ (gReg hU b hb).val := h

/-- Literal protocol register indices `a ≠ b` give distinct `Fin U` registers. -/
theorem gReg_ne {U : ℕ} {hU : 39 ≤ U} {a b : ℕ} {ha : a < 39} {hb : b < 39}
    (h : a ≠ b := by decide) : gReg hU a ha ≠ gReg hU b hb := Fin.ne_of_val_ne h

/-- Any literal protocol register `a ∉ {20, 21}` is distinct from `rCoinOut ∈ {20, 21}`. -/
theorem gReg_ne_coin {U : ℕ} {hU : 39 ≤ U} {rCoinOut : Fin U}
    (hCoinR : rCoinOut.val = 20 ∨ rCoinOut.val = 21) {a : ℕ} {ha : a < 39}
    (h20 : a ≠ 20 := by decide) (h21 : a ≠ 21 := by decide) : gReg hU a ha ≠ rCoinOut :=
  Fin.ne_of_val_ne (by rcases hCoinR with h | h <;> dsimp only [gReg] <;> omega)

/-- Step 3 helper for `gridSumCheckRoundProg_runs`: accumulates `∑ a < B, g(a)` into `r30`. -/
private theorem gridSumCheck_loop_runs {U : ℕ} (hU : 39 ≤ U)
    {n c C off B T p D msgBase ip rpVal wlen K B6 : ℕ} [Fact (Nat.Prime p)]
    (hB1 : 1 ≤ B) (hBp : B ≤ p) (hDle : D + 1 ≤ 2 * p)
    (w : List Bool) (hwlen : w.length = wlen) (m : Fin (p ^ (D + 1))) (regs : Fin (U + 12) → ℕ)
    (acc : Bool) (claim : ZMod p)
    (hC : GridConsts hU n c C off B T p regs)
    (hD : 2 * (B - 1) = D)
    (hQ0 : regs (uL (gReg hU 30)) = 0)
    (hIp : regs (uL (gReg hU 11)) = ip)
    (hMB : regs (uL (gReg hU 24)) = msgBase)
    (hRP : regs (uL (gReg hU 15)) = rpVal)
    (hAcc : regs (uL (gReg hU 16)) = if acc then 1 else 0)
    (hCl : regs (uL (gReg hU 18)) = claim.val)
    (hmb1 : 1 ≤ msgBase)
    (hmsgEnd : msgBase + (D + 1) * chunkBits p ≤ wlen + 1)
    (hIpLe : ip ≤ wlen + 1)
    (hmsgBits : ∀ (j : Fin (D + 1)) (k : ℕ), k < chunkBits p →
      w[msgBase - 1 + j.val * chunkBits p + k]? =
        GetElem?.getElem? (encBitsBE (chunkBits p) (digitAt p m.val j.val)) k)
    (hK0 : maxRegVal regs ≤ K)
    (hpK : p * (p + 1) + 2 * p + 4 ≤ K)
    (hwK : wlen + 2 ≤ K)
    (hBloop : B * (800 * (p + 2) ^ 5 * (wlen + 2) + 3) + 7 * B + 7 ≤ 900 * B6) :
    let g := decodePoly p D (radixToFL93Msg p D m)
    let ipEnd := msgBase + (D + 1) * chunkBits p
    WRuns
      (wForLoopU (gReg hU 23) (gReg hU 4) 1
        (wEvalPolyAtU (gReg hU 32) (gReg hU 23) (gReg hU 24) (gReg hU 8) (gReg hU 7) (gReg hU 6)
           (gReg hU 11) (gReg hU 34) (gReg hU 35) (gReg hU 36) (gReg hU 37) (gReg hU 38) ;;
         wAddModU (gReg hU 30) (gReg hU 30) (gReg hU 32) (gReg hU 6)))
      w ip regs true ipEnd
      (fun r' =>
        GridConsts hU n c C off B T p r' ∧
        r' (uL (gReg hU 30)) = (∑ a : Fin B, g.eval (a.val : ZMod p)).val ∧
        r' (uL (gReg hU 11)) = ipEnd ∧
        r' (uL (gReg hU 24)) = msgBase ∧
        r' (uL (gReg hU 15)) = rpVal ∧
        r' (uL (gReg hU 16)) = (if acc then 1 else 0) ∧
        r' (uL (gReg hU 18)) = claim.val ∧
        r' (uL (gReg hU 17)) = regs (uL (gReg hU 17)) ∧
        r' (uL (gReg hU 19)) = regs (uL (gReg hU 19)) ∧
        r' (uL (gReg hU 20)) = regs (uL (gReg hU 20)))
      (900 * B6) K := by
  intro g ipEnd
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hbn : NoHighScratch 10
      (wEvalPolyAtU (gReg hU 32) (gReg hU 23) (gReg hU 24) (gReg hU 8) (gReg hU 7) (gReg hU 6)
        (gReg hU 11) (gReg hU 34) (gReg hU 35) (gReg hU 36) (gReg hU 37) (gReg hU 38) ;;
       wAddModU (gReg hU 30) (gReg hU 30) (gReg hU 32) (gReg hU 6)) :=
    NoHighScratch.seq (wEvalPolyAtU_nhs _ _ _ _ _ _ _ _ _ _ _ _)
      ((wAddModU_nhs _ _ _ _).mono (by decide))
  set A5 := (p + 2) ^ 5 * (wlen + 2) with hA5_def
  have hA5_pos : 1 ≤ A5 := by
    have hp5 : 1 ≤ (p + 2) ^ 5 := Nat.one_le_pow 5 _ (by omega)
    nlinarith only [hp5, hA5_def]
  have h800_eq : 800 * (p + 2) ^ 5 * (wlen + 2) = 800 * A5 := by rw [hA5_def]; ring
  have h750_eq : 750 * (p + 2) ^ 5 * (wlen + 2) = 750 * A5 := by rw [hA5_def]; ring
  have h50_eq : 50 * (p + 2) ^ 5 * (wlen + 2) = 50 * A5 := by rw [hA5_def]; ring
  let fSum (a : ℕ) : ZMod p := g.eval (a : ZMod p)
  let ipSt (i : ℕ) : ℕ := if i = 0 then ip else ipEnd
  let UInv (i : ℕ) (u : Fin U → ℕ) : Prop :=
    GridConsts hU n c C off B T p (fun r => if h : r.val < U then u ⟨r.val, h⟩ else 0) ∧
    u (gReg hU 30) = (((List.range i).map fSum).sum).val ∧
    u (gReg hU 11) = ipSt i ∧
    u (gReg hU 24) = msgBase ∧
    u (gReg hU 15) = rpVal ∧
    u (gReg hU 16) = (if acc then 1 else 0) ∧
    u (gReg hU 18) = claim.val ∧
    u (gReg hU 17) = regs (uL (gReg hU 17)) ∧
    u (gReg hU 19) = regs (uL (gReg hU 19)) ∧
    u (gReg hU 20) = regs (uL (gReg hU 20))
  have hGC_lift : ∀ (rg : Fin (U + 12) → ℕ),
      GridConsts hU n c C off B T p (fun r => if h : r.val < U then rg (uL ⟨r.val, h⟩) else 0) ↔
      GridConsts hU n c C off B T p rg := fun rg => by
    have heq : ∀ k : Fin U,
        (fun r : Fin (U + 12) => if h : r.val < U then rg (uL ⟨r.val, h⟩) else 0) (uL k) =
          rg (uL k) := by
      intro k; simp [uL, k.isLt]
    exact ⟨fun h => h.of_agree fun k _ _ => (heq k).symm, fun h => h.of_agree fun k _ _ => heq k⟩
  have hinit : UInv 0 (Function.update (regs ∘ uL) (gReg hU 23) 0) := by
    refine ⟨gridConsts_upd23 hC 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne gReg_ne, Function.comp_apply, hQ0]; simp
    · rw [Function.update_of_ne gReg_ne, Function.comp_apply, hIp]; rfl
    · rw [Function.update_of_ne gReg_ne, Function.comp_apply, hMB]
    · rw [Function.update_of_ne gReg_ne, Function.comp_apply, hRP]
    · rw [Function.update_of_ne gReg_ne, Function.comp_apply, hAcc]
    · rw [Function.update_of_ne gReg_ne, Function.comp_apply, hCl]
    · rw [Function.update_of_ne gReg_ne, Function.comp_apply]
    · rw [Function.update_of_ne gReg_ne, Function.comp_apply]
    · rw [Function.update_of_ne gReg_ne, Function.comp_apply]
  have hloop := wForLoopU_runs_pres (gReg hU 23) (gReg hU 4) 1 _ hbn
    (fun _ => true) ipSt UInv
    (S_body := 800 * A5) (K := K) rfl hK0 hinit
    (fun i cur hilt _ hcuri hcurK ⟨hcC_i, hQ0_i, hIp_i, hMB_i, hRP_i, hAcc_i, hCl_i, hR_i, hL_i, hV_i⟩ => by
      dsimp only [Function.comp_apply] at hQ0_i hIp_i hMB_i hRP_i hAcc_i hCl_i hR_i hL_i hV_i
      have hcurC : GridConsts hU n c C off B T p cur := (hGC_lift cur).mp hcC_i
      rw [hC.rB_eq] at hilt
      have hip_i_le : ipSt i ≤ w.length + 1 := by
        dsimp only [ipSt]; split_ifs <;> omega
      have hNodup1 : ([gReg hU 32, gReg hU 23, gReg hU 24, gReg hU 8, gReg hU 7, gReg hU 6,
          gReg hU 11, gReg hU 34, gReg hU 35, gReg hU 36, gReg hU 37, gReg hU 38] :
          List (Fin U)).Nodup := by
        simp [Fin.ext_iff]
      have hMC_eq : cur (uL (gReg hU 8)) = D + 1 := by rw [hcurC.rMC_eq, hD]
      have tEval := (wEvalPolyAtU_runs hNodup1 w (ipSt i) msgBase D p i m cur
        hcuri hMB_i hMC_eq hcurC.rBP_eq hcurC.rP_eq hIp_i
        (lt_of_lt_of_le hilt hBp) hmb1 (by omega) hip_i_le hmsgBits).monoSB
        (S₂ := 750 * A5)
        (by
          have hstep := evalPoly_steps_le hp2 hDle (wlen := w.length) (msgBase := msgBase) (by omega)
          rw [← h750_eq, ← hwlen]; exact hstep)
        (max_le hcurK (max_le (by nlinarith only [hpK]) (by omega)))
      have hip_next : msgBase + (D + 1) * chunkBits p = ipSt (i + 1) := by
        dsimp only [ipSt, ipEnd]; simp
      rw [hip_next] at tEval
      refine WRuns.seq_sub tEval (by omega) fun r3 ⟨h3Val, h3Ip, h3oth⟩ h3K => ?_
      have h3C : GridConsts hU n c C off B T p r3 :=
        hcurC.of_agree fun k hk hk11 => h3oth k (by simp [Fin.ext_iff]; omega)
      have h3Q0 : r3 (uL (gReg hU 30)) = (((List.range i).map fSum).sum).val := by
        rw [h3oth (gReg hU 30) (by simp [Fin.ext_iff]), hQ0_i]
      have h3Q0_lt : r3 (uL (gReg hU 30)) < p := by rw [h3Q0]; exact ZMod.val_lt _
      have h3Val_lt : r3 (uL (gReg hU 32)) < p := by rw [h3Val]; exact ZMod.val_lt _
      have hAddSt : 45 * (r3 (uL (gReg hU 30)) + r3 (uL (gReg hU 32)) + r3 (uL (gReg hU 6)) + 1) ^ 2 +
          20 ≤ 50 * A5 := by
        rw [← h50_eq, h3C.rP_eq]
        have h1 : r3 (uL (gReg hU 30)) + r3 (uL (gReg hU 32)) + p + 1 ≤ 3 * (p + 2) := by omega
        have h2 : (r3 (uL (gReg hU 30)) + r3 (uL (gReg hU 32)) + p + 1) ^ 2 ≤ 9 * (p + 2) ^ 2 := by
          have := Nat.pow_le_pow_left h1 2; nlinarith only [this]
        have h25 : 9 * (p + 2) ^ 2 ≤ (p + 2) ^ 5 := by
          have h3 : 9 ≤ (p + 2) ^ 3 := by
            have := Nat.pow_le_pow_left (show 4 ≤ p + 2 by omega) 3; omega
          have := Nat.mul_le_mul_right ((p + 2) ^ 2) h3
          have he : (p + 2) ^ 3 * (p + 2) ^ 2 = (p + 2) ^ 5 := by ring
          omega
        have h5p : 45 * (p + 2) ^ 5 + 20 ≤ 50 * (p + 2) ^ 5 := by
          have hp5 : 4 ≤ (p + 2) ^ 5 := by
            have := Nat.pow_le_pow_left (show 4 ≤ p + 2 by omega) 5; omega
          nlinarith only [hp5]
        have hmul := Nat.le_mul_of_pos_right (50 * (p + 2) ^ 5) (show 0 < wlen + 2 by omega)
        nlinarith only [h2, h25, h5p, hmul]
      exact (wAddModU_runs (gReg hU 30) (gReg hU 30) (gReg hU 32) (gReg hU 6) w (ipSt (i + 1)) r3).mono
        (fun r4 hr4 => ⟨⟨gridConsts_upd23 (gridConsts_updReg h3C hr4) (i + 1),
          by
            rw [Function.update_of_ne gReg_ne, Function.comp_apply,
              userUpd_self hr4, h3Q0, h3Val, h3C.rP_eq,
              List.range_succ, List.map_append, List.sum_append]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            rw [← zmod_val_add_mod (p := p), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val],
          by
            rw [Function.update_of_ne gReg_ne, Function.comp_apply,
              userUpd_val_ne (u := gReg hU 11) hr4 gReg_val_ne, h3Ip],
          by
            rw [Function.update_of_ne gReg_ne, Function.comp_apply,
              userUpd_val_ne (u := gReg hU 24) hr4 gReg_val_ne,
              h3oth _ (by simp [Fin.ext_iff]), hMB_i],
          by
            rw [Function.update_of_ne gReg_ne, Function.comp_apply,
              userUpd_val_ne (u := gReg hU 15) hr4 gReg_val_ne,
              h3oth _ (by simp [Fin.ext_iff]), hRP_i],
          by
            rw [Function.update_of_ne gReg_ne, Function.comp_apply,
              userUpd_val_ne (u := gReg hU 16) hr4 gReg_val_ne,
              h3oth _ (by simp [Fin.ext_iff]), hAcc_i],
          by
            rw [Function.update_of_ne gReg_ne, Function.comp_apply,
              userUpd_val_ne (u := gReg hU 18) hr4 gReg_val_ne,
              h3oth _ (by simp [Fin.ext_iff]), hCl_i],
          by
            rw [Function.update_of_ne gReg_ne, Function.comp_apply,
              userUpd_val_ne (u := gReg hU 17) hr4 gReg_val_ne,
              h3oth _ (by simp [Fin.ext_iff]), hR_i],
          by
            rw [Function.update_of_ne gReg_ne, Function.comp_apply,
              userUpd_val_ne (u := gReg hU 19) hr4 gReg_val_ne,
              h3oth _ (by simp [Fin.ext_iff]), hL_i],
          by
            rw [Function.update_of_ne gReg_ne, Function.comp_apply,
              userUpd_val_ne (u := gReg hU 20) hr4 gReg_val_ne,
              h3oth _ (by simp [Fin.ext_iff]), hV_i]⟩,
          by
            rw [userUpd_val_ne (u := gReg hU 23) hr4 gReg_val_ne,
              h3oth _ (by simp [Fin.ext_iff]), hcuri]⟩)
        (by omega) (max_le h3K (by nlinarith only [hpK, h3Q0_lt, h3Val_lt])))
  dsimp only at hloop
  rw [hC.rB_eq, show (List.range B).all (fun _ => true) = true by simp] at hloop
  have hipB : ipSt B = ipEnd := by
    dsimp only [ipSt]; simp only [show B ≠ 0 by omega, ↓reduceIte]
  rw [hipB] at hloop
  refine hloop.mono (fun r3 ⟨⟨hcC3, h3Sum, h3Ip, h3MB, h3RP, h3Acc, h3Cl, h3R, h3L, h3V⟩, _⟩ => ?_)
    (by rw [h800_eq] at hBloop; exact hBloop) le_rfl
  dsimp only [Function.comp_apply] at h3Sum h3Ip h3MB h3RP h3Acc h3Cl h3R h3L h3V
  rw [hipB] at h3Ip
  refine ⟨(hGC_lift r3).mp hcC3, ?_, h3Ip, h3MB, h3RP, h3Acc, h3Cl, h3R, h3L, h3V⟩
  rw [h3Sum, fin_sum_range B fSum]

/-- Steps 4–8 helper for `gridSumCheckRoundProg_runs`: verifies sum vs claim, reads coin, evaluates
`g(coin)` into `rClaim`, and advances `rRoundPos += rStride`. -/
private theorem gridSumCheck_tail_runs {U : ℕ} (hU : 39 ≤ U) {rCoinOut : Fin U}
    (hCoinR : rCoinOut.val = 20 ∨ rCoinOut.val = 21)
    {n c C off B T p D msgBase coinPos rpVal stride wlen K B6 : ℕ} [Fact (Nat.Prime p)]
    (_hBp : B ≤ p) (hDle : D + 1 ≤ 2 * p) (hD : 2 * (B - 1) = D)
    (hStride : C * (2 * (B - 1) + 2) * chunkBits p = stride)
    (w : List Bool) (hwlen : w.length = wlen) (m : Fin (p ^ (D + 1))) (cFin : Fin p)
    (regs : Fin (U + 12) → ℕ) (acc : Bool) (claim : ZMod p)
    (hC : GridConsts hU n c C off B T p regs)
    (hQ0 : regs (uL (gReg hU 30)) =
      (∑ a : Fin B, (decodePoly p D (radixToFL93Msg p D m)).eval (a.val : ZMod p)).val)
    (hIp : regs (uL (gReg hU 11)) = msgBase + (D + 1) * chunkBits p)
    (hMB : regs (uL (gReg hU 24)) = msgBase)
    (hRP : regs (uL (gReg hU 15)) = rpVal)
    (hAcc : regs (uL (gReg hU 16)) = if acc then 1 else 0)
    (hCl : regs (uL (gReg hU 18)) = claim.val)
    (hCoinEq : rpVal + (C * (2 * (B - 1) + 1) + c) * chunkBits p = coinPos)
    (hmb1 : 1 ≤ msgBase) (hcp1 : 1 ≤ coinPos)
    (hmsgEnd : msgBase + (D + 1) * chunkBits p ≤ wlen + 1)
    (hcoinEnd : coinPos + chunkBits p ≤ wlen + 1)
    (hrpNext : rpVal + stride ≤ wlen + 1)
    (hmsgBits : ∀ (j : Fin (D + 1)) (k : ℕ), k < chunkBits p →
      w[msgBase - 1 + j.val * chunkBits p + k]? =
        GetElem?.getElem? (encBitsBE (chunkBits p) (digitAt p m.val j.val)) k)
    (hcoinBits : ∀ k < chunkBits p,
      w[coinPos - 1 + k]? = GetElem?.getElem? (encBitsBE (chunkBits p) cFin.val) k)
    (hK0 : maxRegVal regs ≤ K)
    (hpK : p * (p + 1) + 2 * p + 4 ≤ K)
    (hwK : wlen + 2 ≤ K)
    (hB6_pos : 64 ≤ B6)
    (hS_lin : 14 * (wlen + 1) + 14 ≤ 20 * B6)
    (hS_P56 : 750 * (p + 2) ^ 5 * (wlen + 2) ≤ 200 * B6)
    (hS_eq : 32 * p + 25 ≤ 20 * B6)
    (hS_RC : 40 * (msgBase + (D + 1) * chunkBits p + coinPos + chunkBits p + 2) * (cFin.val + 2) + 50 ≤
      100 * B6) :
    let g := decodePoly p D (radixToFL93Msg p D m)
    let coin := coinToZMod cFin
    let ipEnd := msgBase + (D + 1) * chunkBits p
    WRuns
      (wIfEqU (gReg hU 30) (gReg hU 18) .skip (wConstU (gReg hU 16) 0) ;;
       wAddU (gReg hU 33) (gReg hU 15) (gReg hU 14) ;;
       wReadChunkAtU rCoinOut (gReg hU 33) (gReg hU 7) (gReg hU 11) ;;
       wEvalPolyAtU (gReg hU 18) rCoinOut (gReg hU 24) (gReg hU 8) (gReg hU 7) (gReg hU 6)
         (gReg hU 11) (gReg hU 34) (gReg hU 35) (gReg hU 36) (gReg hU 37) (gReg hU 38) ;;
       wAddU (gReg hU 15) (gReg hU 15) (gReg hU 12))
      w ipEnd regs true ipEnd
      (fun r' =>
        GridConsts hU n c C off B T p r' ∧
        r' (uL (gReg hU 11)) = ipEnd ∧
        r' (uL (gReg hU 15)) = rpVal + stride ∧
        r' (uL (gReg hU 16)) =
          (if acc && decide ((∑ a : Fin B, g.eval (a.val : ZMod p)) = claim) then 1 else 0) ∧
        r' (uL rCoinOut) = coin.val ∧
        r' (uL (gReg hU 18)) = (g.eval coin).val ∧
        r' (uL (gReg hU 17)) = regs (uL (gReg hU 17)) ∧
        r' (uL (gReg hU 19)) = regs (uL (gReg hU 19)) ∧
        (rCoinOut.val = 21 → r' (uL (gReg hU 20)) = regs (uL (gReg hU 20))))
      (400 * B6) K := by
  intro g coin ipEnd
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hcoinVal_lt : cFin.val < p := cFin.isLt
  have hcoin_val : coin.val = cFin.val := by
    dsimp only [coin, coinToZMod]; exact ZMod.val_natCast_of_lt cFin.isLt
  have hMC_eq : regs (uL (gReg hU 8)) = D + 1 := by rw [hC.rMC_eq, hD]
  have s4 := (wIfEqU_runs (gReg hU 30) (gReg hU 18) .skip (wConstU (gReg hU 16) 0) w ipEnd regs
    (ok' := true) (ip' := ipEnd)
    (P := fun r4 =>
      GridConsts hU n c C off B T p r4 ∧
      r4 (uL (gReg hU 11)) = ipEnd ∧
      r4 (uL (gReg hU 24)) = msgBase ∧
      r4 (uL (gReg hU 15)) = rpVal ∧
      r4 (uL (gReg hU 16)) =
        (if acc && decide ((∑ a : Fin B, g.eval (a.val : ZMod p)) = claim) then 1 else 0) ∧
      r4 (uL (gReg hU 17)) = regs (uL (gReg hU 17)) ∧
      r4 (uL (gReg hU 19)) = regs (uL (gReg hU 19)) ∧
      r4 (uL (gReg hU 20)) = regs (uL (gReg hU 20)))
    (S_br := 2) hK0
    (fun heq r4 hr4 h4K => by
      have hsumEq : (∑ a : Fin B, g.eval (a.val : ZMod p)) = claim := by
        rw [hQ0, hCl] at heq; exact ZMod.val_injective p heq
      refine ⟨rfl, fun _ => rfl, fun _ => ⟨hC.of_agree fun k _ _ => hr4 k,
        (hr4 _).trans hIp, (hr4 _).trans hMB, (hr4 _).trans hRP,
        by dsimp only [WProg.eval]; rw [hr4, hAcc, decide_eq_true hsumEq, Bool.and_true],
        hr4 _, hr4 _, hr4 _⟩,
        by simp [WProg.eval], by dsimp only [WProg.eval]; exact h4K⟩)
    (fun hne r4 hr4 h4K => by
      have hsumNe : (∑ a : Fin B, g.eval (a.val : ZMod p)) ≠ claim := by
        intro h; apply hne; rw [hQ0, hCl, h]
      exact (wConstU_runs (gReg hU 16) 0 w ipEnd r4).mono
        (fun r5 hr5 => ⟨gridConsts_updReg (hC.of_agree fun k _ _ => hr4 k) hr5,
          by rw [userUpd_val_ne (u := gReg hU 11) hr5 gReg_val_ne, hr4, hIp],
          by rw [userUpd_val_ne (u := gReg hU 24) hr5 gReg_val_ne, hr4, hMB],
          by rw [userUpd_val_ne (u := gReg hU 15) hr5 gReg_val_ne, hr4, hRP],
          by rw [userUpd_self hr5, decide_eq_false hsumNe, Bool.and_false]; rfl,
          by rw [userUpd_val_ne (u := gReg hU 17) hr5 gReg_val_ne, hr4],
          by rw [userUpd_val_ne (u := gReg hU 19) hr5 gReg_val_ne, hr4],
          by rw [userUpd_val_ne (u := gReg hU 20) hr5 gReg_val_ne, hr4]⟩)
        (by omega) (max_le h4K (by omega)))).monoSB (S₂ := 20 * B6) (by
          have hlt1 : regs (uL (gReg hU 30)) < p := by rw [hQ0]; exact ZMod.val_lt _
          have hlt2 : regs (uL (gReg hU 18)) < p := by rw [hCl]; exact ZMod.val_lt _
          have h1 : 16 * (regs (uL (gReg hU 30)) + regs (uL (gReg hU 18))) + 2 + 22 ≤
              32 * p + 25 := by omega
          exact le_trans h1 hS_eq) le_rfl
  refine WRuns.seq_sub s4 (by omega) fun r4 ⟨h4C, h4Ip, h4MB, h4RP, h4Acc, h4R, h4L, h4V⟩ h4K => ?_
  have hcp_le : coinPos ≤ wlen + 1 := by omega
  have s5 := (wAddU_runs (gReg hU 33) (gReg hU 15) (gReg hU 14) w ipEnd r4).monoSB
    (S₂ := 20 * B6) (by
      rw [h4RP, h4C.rCoinOff_eq, hCoinEq]; nlinarith only [hS_lin, hcp_le])
    (max_le h4K (by rw [h4RP, h4C.rCoinOff_eq, hCoinEq]; omega))
  refine WRuns.seq_sub s5 (by omega) fun r5 hr5 h5K => ?_
  have h5C := gridConsts_updReg h4C hr5
  have h5CP : r5 (uL (gReg hU 33)) = coinPos := by rw [userUpd_self hr5, h4RP, h4C.rCoinOff_eq, hCoinEq]
  have h5Ip : r5 (uL (gReg hU 11)) = ipEnd := by
    rw [userUpd_val_ne (u := gReg hU 11) hr5 gReg_val_ne, h4Ip]
  have s6 := (wReadChunkAtU_runs (gReg_ne_coin hCoinR).symm
    (gReg_ne_coin hCoinR).symm (gReg_ne_coin hCoinR).symm
    w ipEnd coinPos (chunkBits p) cFin.val r5
    h5Ip h5CP h5C.rBP_eq hcp1 (by omega) (lt_two_pow_chunkBits hcoinVal_lt) hcoinBits).monoSB
    (S₂ := 100 * B6) hS_RC (max_le h5K (max_le (by omega) (by omega)))
  refine WRuns.seq_sub s6 (by omega) fun r6 ⟨h6Coin, h6Ip, h6oth⟩ h6K => ?_
  have h6C : GridConsts hU n c C off B T p r6 :=
    h5C.of_agree fun k hk hk11 =>
      h6oth k (Fin.ne_of_val_ne (by rcases hCoinR with h | h <;> omega))
        (Fin.ne_of_val_ne hk11)
  have h6MB : r6 (uL (gReg hU 24)) = msgBase := by
    rw [h6oth _ (gReg_ne_coin hCoinR) gReg_ne, userUpd_val_ne (u := gReg hU 24) hr5 gReg_val_ne, h4MB]
  have h6RP : r6 (uL (gReg hU 15)) = rpVal := by
    rw [h6oth _ (gReg_ne_coin hCoinR) gReg_ne, userUpd_val_ne (u := gReg hU 15) hr5 gReg_val_ne, h4RP]
  have h6Acc : r6 (uL (gReg hU 16)) =
      (if acc && decide ((∑ a : Fin B, g.eval (a.val : ZMod p)) = claim) then 1 else 0) := by
    rw [h6oth _ (gReg_ne_coin hCoinR) gReg_ne, userUpd_val_ne (u := gReg hU 16) hr5 gReg_val_ne, h4Acc]
  have h6R : r6 (uL (gReg hU 17)) = regs (uL (gReg hU 17)) := by
    rw [h6oth _ (gReg_ne_coin hCoinR) gReg_ne, userUpd_val_ne (u := gReg hU 17) hr5 gReg_val_ne, h4R]
  have h6L : r6 (uL (gReg hU 19)) = regs (uL (gReg hU 19)) := by
    rw [h6oth _ (gReg_ne_coin hCoinR) gReg_ne, userUpd_val_ne (u := gReg hU 19) hr5 gReg_val_ne, h4L]
  have h6V : rCoinOut.val = 21 → r6 (uL (gReg hU 20)) = regs (uL (gReg hU 20)) := fun h21 => by
    rw [h6oth _ (Fin.ne_of_val_ne (by dsimp only [gReg]; omega)) gReg_ne,
      userUpd_val_ne (u := gReg hU 20) hr5 gReg_val_ne, h4V]
  have hNodup2 : ([gReg hU 18, rCoinOut, gReg hU 24, gReg hU 8, gReg hU 7, gReg hU 6,
      gReg hU 11, gReg hU 34, gReg hU 35, gReg hU 36, gReg hU 37, gReg hU 38] :
      List (Fin U)).Nodup := by
    rcases hCoinR with h | h <;> simp [Fin.ext_iff, h]
  have h6MC : r6 (uL (gReg hU 8)) = D + 1 := by rw [h6C.rMC_eq, hD]
  have s7 := (wEvalPolyAtU_runs hNodup2 w (coinPos + chunkBits p) msgBase D p cFin.val m r6
    h6Coin h6MB h6MC h6C.rBP_eq h6C.rP_eq h6Ip
    hcoinVal_lt hmb1 (by omega) (by omega) hmsgBits).monoSB
    (S₂ := 200 * B6) (by
      have hstep := evalPoly_steps_le hp2 hDle (wlen := w.length) (msgBase := msgBase) (by omega)
      refine le_trans ?_ hS_P56
      rw [← hwlen]; exact hstep)
    (max_le h6K (max_le (by nlinarith only [hpK]) (by omega)))
  refine WRuns.seq_sub s7 (by omega) fun r7 ⟨h7Cl, h7Ip, h7oth⟩ h7K => ?_
  have h7C : GridConsts hU n c C off B T p r7 :=
    h6C.of_agree fun k hk hk11 => h7oth k (by simp [Fin.ext_iff]; omega)
  have h7RP : r7 (uL (gReg hU 15)) = rpVal := by
    rw [h7oth _ (by simp [Fin.ext_iff]), h6RP]
  have h7Coin : r7 (uL rCoinOut) = coin.val := by
    rw [h7oth rCoinOut (by rcases hCoinR with h | h <;> simp [Fin.ext_iff, h]),
      h6Coin, ← hcoin_val]
  have h7Cl' : r7 (uL (gReg hU 18)) = (g.eval coin).val := by rw [h7Cl]; rfl
  exact (wAddU_runs (gReg hU 15) (gReg hU 15) (gReg hU 12) w ipEnd r7).mono
    (fun r8 hr8 => ⟨gridConsts_updReg h7C hr8,
      by rw [userUpd_val_ne (u := gReg hU 11) hr8 gReg_val_ne, h7Ip],
      by rw [userUpd_self hr8, h7RP, h7C.rStride_eq, hStride],
      by rw [userUpd_val_ne (u := gReg hU 16) hr8 gReg_val_ne, h7oth _ (by simp [Fin.ext_iff]), h6Acc],
      by rw [userUpd_ne hr8 (gReg_ne_coin hCoinR).symm, h7Coin],
      by rw [userUpd_val_ne (u := gReg hU 18) hr8 gReg_val_ne, h7Cl'],
      by rw [userUpd_val_ne (u := gReg hU 17) hr8 gReg_val_ne, h7oth _ (by simp [Fin.ext_iff]), h6R],
      by rw [userUpd_val_ne (u := gReg hU 19) hr8 gReg_val_ne, h7oth _ (by simp [Fin.ext_iff]), h6L],
      fun h21 => by
        rw [userUpd_val_ne (u := gReg hU 20) hr8 gReg_val_ne, h7oth _ (by simp [Fin.ext_iff]), h6V h21]⟩)
    (by rw [h7RP, h7C.rStride_eq, hStride]
        have hstep : 14 * (rpVal + stride) + 14 ≤ 20 * B6 := by nlinarith only [hS_lin, hrpNext]
        omega)
    (max_le h7K (by rw [h7RP, h7C.rStride_eq, hStride]; omega))

/-- Operational semantics and resource specification of `gridSumCheckRoundProg`. -/
theorem gridSumCheckRoundProg_runs {U : ℕ} (hU : 39 ≤ U) {rCoinOut : Fin U}
    (hCoinR : rCoinOut.val = 20 ∨ rCoinOut.val = 21)
    {x : Word} {R_tot C c off B T p : ℕ} [Fact (Nat.Prime p)]
    (hB1 : 1 ≤ B) (hBp : B ≤ p) (hcC : c < C)
    (MS : Fin R_tot → Fin (p ^ (C * (2 * (B - 1) + 1))))
    (CS : Fin R_tot → Fin (p ^ (C * 1)))
    (rIdx : Fin R_tot) (ip : ℕ) (regs : Fin (U + 12) → ℕ)
    (acc : Bool) (claim : ZMod p)
    (hC : GridConsts hU x.length c C off B T p regs)
    (hIp : regs (uL (gReg hU 11)) = ip)
    (hRP : regs (uL (gReg hU 15)) =
      (2 * x.length + 3) + rIdx.val * (C * (2 * (B - 1) + 2) * chunkBits p))
    (hAcc : regs (uL (gReg hU 16)) = if acc then 1 else 0)
    (hClaim : regs (uL (gReg hU 18)) = claim.val) :
    let D := 2 * (B - 1)
    let stride := C * (D + 2) * chunkBits p
    let w := encInputPrefix x ++ encIPTranscript R_tot p (C * (D + 1)) p (C * 1) MS CS
    let msgBase := (2 * x.length + 3) + rIdx.val * stride + c * (D + 1) * chunkBits p
    let m := extractCopyFin (Fact.out : Nat.Prime p).pos C c hcC (MS rIdx)
    let cFin : Fin p := (extractCopyFin (Fact.out : Nat.Prime p).pos C c hcC (CS rIdx)).cast (pow_one p)
    let g := decodePoly p D (radixToFL93Msg p D m)
    let coin := coinToZMod cFin
    let ipEnd := msgBase + (D + 1) * chunkBits p
    ip ≤ w.length + 1 →
    let K := max (maxRegVal regs) (max (p * (p + 1) + 2 * p + 4) (w.length + 2))
    WRuns (gridSumCheckRoundProg hU rCoinOut) w ip regs true ipEnd
      (fun r' =>
        GridConsts hU x.length c C off B T p r' ∧
        r' (uL (gReg hU 11)) = ipEnd ∧
        r' (uL (gReg hU 15)) = (2 * x.length + 3) + (rIdx.val + 1) * stride ∧
        r' (uL (gReg hU 16)) =
          (if acc && decide ((∑ a : Fin B, g.eval (a.val : ZMod p)) = claim) then 1 else 0) ∧
        r' (uL rCoinOut) = coin.val ∧
        r' (uL (gReg hU 18)) = (g.eval coin).val ∧
        r' (uL (gReg hU 17)) = regs (uL (gReg hU 17)) ∧
        r' (uL (gReg hU 19)) = regs (uL (gReg hU 19)) ∧
        (rCoinOut.val = 21 → r' (uL (gReg hU 20)) = regs (uL (gReg hU 20))))
      (2000 * (p + 2) ^ 6 * (w.length + 2)) K := by
  intro D stride w msgBase m cFin g coin ipEnd hIpLe K
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have hbP_le : chunkBits p ≤ p := by unfold chunkBits; have := clog2_le_self p; omega
  have hDle : D + 1 ≤ 2 * p := by dsimp only [D]; omega
  have hwLen : w.length = 2 * x.length + 2 + R_tot * stride := by
    dsimp only [w, stride]
    rw [List.length_append, encInputPrefix_length, encIPTranscript_length]
    have h1 : C * (D + 1) * chunkBits p + C * 1 * chunkBits p = C * (D + 2) * chunkBits p := by ring
    rw [h1]
  have hrNext_le : (2 * x.length + 3) + (rIdx.val + 1) * stride ≤ w.length + 1 := by
    rw [hwLen]
    have hle := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt rIdx.isLt)
    rw [Nat.succ_eq_add_one] at hle; omega
  have hmsgEnd_le : msgBase + (D + 1) * chunkBits p ≤ w.length + 1 := by
    have h1 : (c + 1) * (D + 1) ≤ C * (D + 1) := Nat.mul_le_mul_right _ hcC
    have h2 : (c + 1) * (D + 1) * chunkBits p ≤ stride := by
      dsimp only [stride]
      exact Nat.mul_le_mul_right _ (le_trans h1 (Nat.mul_le_mul_left C (by omega)))
    have h3 : msgBase + (D + 1) * chunkBits p =
        (2 * x.length + 3) + rIdx.val * stride + (c + 1) * (D + 1) * chunkBits p := by
      dsimp only [msgBase]; ring
    have h4 : (2 * x.length + 3) + (rIdx.val + 1) * stride =
        (2 * x.length + 3) + rIdx.val * stride + stride := by ring
    omega
  let coinPos := (2 * x.length + 3) + rIdx.val * stride + (C * (D + 1) + c) * chunkBits p
  have hcoinEnd : coinPos + chunkBits p ≤ w.length + 1 := by
    have h1 : C * (D + 1) + c + 1 ≤ C * (D + 2) := by
      have : C * (D + 2) = C * (D + 1) + C := by ring
      omega
    have h2 : (C * (D + 1) + c + 1) * chunkBits p ≤ stride := by
      dsimp only [stride]; exact Nat.mul_le_mul_right _ h1
    have h3 : coinPos + chunkBits p =
        (2 * x.length + 3) + rIdx.val * stride + (C * (D + 1) + c + 1) * chunkBits p := by
      dsimp only [coinPos]; ring
    have h4 : (2 * x.length + 3) + (rIdx.val + 1) * stride =
        (2 * x.length + 3) + rIdx.val * stride + stride := by ring
    omega
  set wlen := w.length with hwlen_def
  set rpVal := (2 * x.length + 3) + rIdx.val * stride with hrpVal_def
  set B6 := (p + 2) ^ 6 * (wlen + 2) with hB6_def
  have hp6_64 : 64 ≤ (p + 2) ^ 6 := by
    have := Nat.pow_le_pow_left (show 4 ≤ p + 2 by omega) 6; omega
  have hB6_pos : 64 ≤ B6 := by nlinarith only [hp6_64, hB6_def]
  have hS_lin : 14 * (wlen + 1) + 14 ≤ 20 * B6 := by nlinarith only [hp6_64, hB6_def]
  have hS_Bloop : B * (800 * (p + 2) ^ 5 * (wlen + 2) + 3) + 7 * B + 7 ≤ 900 * B6 := by
    have h1 : 800 * (p + 2) ^ 5 * (wlen + 2) + 10 ≤ 850 * (p + 2) ^ 5 * (wlen + 2) := by
      have hp5 : 1 ≤ (p + 2) ^ 5 := Nat.one_le_pow 5 _ (by omega)
      nlinarith only [hp5]
    have h2 := Nat.mul_le_mul (show B ≤ p + 2 by omega) h1
    have he : (p + 2) * (850 * (p + 2) ^ 5 * (wlen + 2)) = 850 * B6 := by rw [hB6_def]; ring
    have h3 : B * (800 * (p + 2) ^ 5 * (wlen + 2) + 3) + 7 * B =
        B * (800 * (p + 2) ^ 5 * (wlen + 2) + 10) := by ring
    nlinarith only [h2, he, h3, hB6_pos]
  have hS_P56 : 750 * (p + 2) ^ 5 * (wlen + 2) ≤ 200 * B6 := by
    have h4 : 4 * (p + 2) ^ 5 ≤ (p + 2) ^ 6 := by
      rw [show (p + 2) ^ 6 = (p + 2) * (p + 2) ^ 5 by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    have h5 := Nat.mul_le_mul_left 200 (Nat.mul_le_mul_right (wlen + 2) h4)
    rw [show 200 * ((p + 2) ^ 6 * (wlen + 2)) = 200 * B6 by rw [hB6_def]] at h5
    have hl : 750 * (p + 2) ^ 5 * (wlen + 2) ≤ 200 * (4 * (p + 2) ^ 5 * (wlen + 2)) := by
      rw [show 200 * (4 * (p + 2) ^ 5 * (wlen + 2)) = 800 * (p + 2) ^ 5 * (wlen + 2) by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    omega
  have hS_eq : 32 * p + 25 ≤ 20 * B6 := by
    have hple : p ≤ (p + 2) ^ 6 := le_trans (by omega) (Nat.le_self_pow (by decide : 6 ≠ 0) (p + 2))
    nlinarith only [hp6_64, hple, hB6_def]
  have hS_RC : 40 * (msgBase + (D + 1) * chunkBits p + coinPos + chunkBits p + 2) * (cFin.val + 2) +
      50 ≤ 100 * B6 := by
    have h1 : msgBase + (D + 1) * chunkBits p + coinPos + chunkBits p + 2 ≤ 2 * (wlen + 2) := by omega
    have h2 : cFin.val + 2 ≤ p + 2 := by omega
    have h3 := Nat.mul_le_mul h1 h2
    have h4 : p + 2 ≤ (p + 2) ^ 6 := Nat.le_self_pow (by decide : 6 ≠ 0) (p + 2)
    have h5 := Nat.mul_le_mul_left (wlen + 2) h4
    rw [hB6_def]; nlinarith only [h3, h5, hp6_64]
  have hK0 : maxRegVal regs ≤ K := le_max_left _ _
  have hpK : p * (p + 1) + 2 * p + 4 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hwK : wlen + 2 ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have hTotEq : 2000 * (p + 2) ^ 6 * (w.length + 2) = 2000 * B6 := by rw [hB6_def, hwlen_def]; ring
  rw [hTotEq]
  unfold gridSumCheckRoundProg
  have s1 := (wAddU_runs (gReg hU 24) (gReg hU 15) (gReg hU 13) w ip regs).monoSB
    (S₂ := 20 * B6) (by
      rw [hRP, hC.rMsgOff_eq]; change 14 * msgBase + 14 ≤ 20 * B6
      have hm : msgBase ≤ wlen + 1 := by omega
      nlinarith only [hS_lin, hm])
    (max_le hK0 (by rw [hRP, hC.rMsgOff_eq]; change msgBase ≤ K; omega))
  refine WRuns.seq_sub s1 (by omega) fun r1 hr1 h1K => ?_
  have h1C := gridConsts_updReg hC hr1
  have h1MB : r1 (uL (gReg hU 24)) = msgBase := by rw [userUpd_self hr1, hRP, hC.rMsgOff_eq]
  have h1Ip : r1 (uL (gReg hU 11)) = ip := by
    rw [userUpd_val_ne (u := gReg hU 11) hr1 gReg_val_ne, hIp]
  have h1RP : r1 (uL (gReg hU 15)) = rpVal := by
    rw [userUpd_val_ne (u := gReg hU 15) hr1 gReg_val_ne, hRP]
  have h1Acc : r1 (uL (gReg hU 16)) = if acc then 1 else 0 := by
    rw [userUpd_val_ne (u := gReg hU 16) hr1 gReg_val_ne, hAcc]
  have h1Cl : r1 (uL (gReg hU 18)) = claim.val := by
    rw [userUpd_val_ne (u := gReg hU 18) hr1 gReg_val_ne, hClaim]
  have h1R : r1 (uL (gReg hU 17)) = regs (uL (gReg hU 17)) :=
    userUpd_val_ne (u := gReg hU 17) hr1 gReg_val_ne
  have h1L : r1 (uL (gReg hU 19)) = regs (uL (gReg hU 19)) :=
    userUpd_val_ne (u := gReg hU 19) hr1 gReg_val_ne
  have h1V : r1 (uL (gReg hU 20)) = regs (uL (gReg hU 20)) :=
    userUpd_val_ne (u := gReg hU 20) hr1 gReg_val_ne
  have s2 := (wConstU_runs (gReg hU 30) 0 w ip r1).monoSB le_rfl (max_le h1K (by omega))
  refine WRuns.seq_sub s2 (by omega) fun r2 hr2 h2K => ?_
  have h2C := gridConsts_updReg h1C hr2
  have h2Q0 : r2 (uL (gReg hU 30)) = 0 := userUpd_self hr2
  have h2Ip : r2 (uL (gReg hU 11)) = ip := by
    rw [userUpd_val_ne (u := gReg hU 11) hr2 gReg_val_ne, h1Ip]
  have h2MB : r2 (uL (gReg hU 24)) = msgBase := by
    rw [userUpd_val_ne (u := gReg hU 24) hr2 gReg_val_ne, h1MB]
  have h2RP : r2 (uL (gReg hU 15)) = rpVal := by
    rw [userUpd_val_ne (u := gReg hU 15) hr2 gReg_val_ne, h1RP]
  have h2Acc : r2 (uL (gReg hU 16)) = if acc then 1 else 0 := by
    rw [userUpd_val_ne (u := gReg hU 16) hr2 gReg_val_ne, h1Acc]
  have h2Cl : r2 (uL (gReg hU 18)) = claim.val := by
    rw [userUpd_val_ne (u := gReg hU 18) hr2 gReg_val_ne, h1Cl]
  have h2R : r2 (uL (gReg hU 17)) = regs (uL (gReg hU 17)) := by
    rw [userUpd_val_ne (u := gReg hU 17) hr2 gReg_val_ne, h1R]
  have h2L : r2 (uL (gReg hU 19)) = regs (uL (gReg hU 19)) := by
    rw [userUpd_val_ne (u := gReg hU 19) hr2 gReg_val_ne, h1L]
  have h2V : r2 (uL (gReg hU 20)) = regs (uL (gReg hU 20)) := by
    rw [userUpd_val_ne (u := gReg hU 20) hr2 gReg_val_ne, h1V]
  have s3 := gridSumCheck_loop_runs hU hB1 hBp hDle w hwlen_def.symm m r2 acc claim h2C rfl
    h2Q0 h2Ip h2MB h2RP h2Acc h2Cl (by omega) hmsgEnd_le hIpLe
    (fun j k hk => transcript_msg_bits hp_pos hcC MS CS rIdx j k hk)
    h2K hpK hwK hS_Bloop
  refine WRuns.seq_sub s3 (by omega) fun r3 ⟨h3C, h3Sum, h3Ip, h3MB, h3RP, h3Acc, h3Cl, h3R, h3L, h3V⟩ h3K => ?_
  have sTail := gridSumCheck_tail_runs hU hCoinR hBp hDle rfl rfl w hwlen_def.symm m cFin r3 acc claim
    h3C h3Sum h3Ip h3MB h3RP h3Acc h3Cl rfl (by omega) (by omega) hmsgEnd_le
    hcoinEnd (by rw [hrpVal_def, show (2 * x.length + 3) + rIdx.val * stride + stride =
      (2 * x.length + 3) + (rIdx.val + 1) * stride by ring]; exact hrNext_le)
    (fun j k hk => transcript_msg_bits hp_pos hcC MS CS rIdx j k hk)
    (fun k hk => transcript_coin_bits hp_pos hcC MS CS rIdx k hk)
    h3K hpK hwK hB6_pos hS_lin hS_P56 hS_eq hS_RC
  refine sTail.mono (fun r' ⟨hc', hip', hrp', hacc', hcn', hcl', hr', hl', hv'⟩ =>
    ⟨hc', hip', by rw [hrp', hrpVal_def]; ring, hacc', hcn', hcl',
     hr'.trans (h3R.trans h2R), hl'.trans (h3L.trans h2L), fun h21 => (hv' h21).trans (h3V.trans h2V)⟩)
    (by omega) le_rfl

/-- Helper extracting agreement on non-ABI grid registers `k ∉ [0, 11, 23, 25, 26, 27, 4]`. -/
theorem embedGridReg_agree {U : ℕ} {hU : 39 ≤ U} {r1 r2 : Fin (U + 12) → ℕ}
    (hoth : ∀ j : Fin U, j.val < 39 → j.val ∉ ([0, 11, 23, 25, 26, 27, 4] : List ℕ) →
      r2 (uL j) = r1 (uL j))
    (k : ℕ) (hk : k < 39 := by decide)
    (hnot : k ∉ ([0, 11, 23, 25, 26, 27, 4] : List ℕ) := by decide) :
    r2 (uL (gReg hU k hk)) = r1 (uL (gReg hU k hk)) :=
  hoth (gReg hU k hk) (by simpa using hk) (by simpa using hnot)

/-- Preservation of `GridConsts` across `embedGridReg` step hooks. -/
theorem GridConsts.of_embedStep {U : ℕ} {hU : 39 ≤ U} {n c C off B T p : ℕ}
    {r1 r2 : Fin (U + 12) → ℕ} (hc : GridConsts hU n c C off B T p r1)
    (hr0 : r2 (uL (gReg hU 0)) = n) (hr4 : r2 (uL (gReg hU 4)) = B)
    (hoth : ∀ j : Fin U, j.val < 39 → j.val ∉ ([0, 11, 23, 25, 26, 27, 4] : List ℕ) →
      r2 (uL j) = r1 (uL j)) : GridConsts hU n c C off B T p r2 where
  rN_eq := hr0
  rCopy_eq := (embedGridReg_agree hoth 1).trans hc.rCopy_eq
  rCopies_eq := (embedGridReg_agree hoth 2).trans hc.rCopies_eq
  rOff_eq := (embedGridReg_agree hoth 3).trans hc.rOff_eq
  rB_eq := hr4
  rT_eq := (embedGridReg_agree hoth 5).trans hc.rT_eq
  rP_eq := (embedGridReg_agree hoth 6).trans hc.rP_eq
  rBP_eq := (embedGridReg_agree hoth 7).trans hc.rBP_eq
  rMC_eq := (embedGridReg_agree hoth 8).trans hc.rMC_eq
  rDeg_eq := (embedGridReg_agree hoth 9).trans hc.rDeg_eq
  rStartIp_eq := (embedGridReg_agree hoth 10).trans hc.rStartIp_eq
  rStride_eq := (embedGridReg_agree hoth 12).trans hc.rStride_eq
  rMsgOff_eq := (embedGridReg_agree hoth 13).trans hc.rMsgOff_eq
  rCoinOff_eq := (embedGridReg_agree hoth 14).trans hc.rCoinOff_eq

/-- Precomposing a register assignment cannot increase `maxRegVal`. -/
theorem maxRegVal_comp_le {A B : ℕ} (f : Fin A → Fin B) (rg : Fin B → ℕ) :
    maxRegVal (rg ∘ f) ≤ maxRegVal rg := by
  rw [maxRegVal_le_iff]; intro r; exact regs_le_maxRegVal rg (f r)

end UniformGridCompiler

end PNP.ClockedFL93GridVerifierCore
