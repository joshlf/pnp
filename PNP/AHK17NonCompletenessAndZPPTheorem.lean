/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AHK17OracleCircuitAndMCSPCore
import PNP.AHK17SuccinctLogspaceLiftingCore

/-!
# Minimum Oracle Circuit Size Problem: Non-Completeness and Randomized Contrast

This module formalizes the flagship meta-complexity theorems of Eric Allender, Dhiraj Holden,
and Valentine Kabanets, *"The Minimum Oracle Circuit Size Problem"*, *Computational Complexity*
**26**(2):469–496 (2017; online 2016), `doi:10.1007/s00037-016-0124-0`.

## Main Results

1. **Space-Bounded Circuit Search and `MCSP^A ∈ PSPACE` (`oracleMCSP_in_pspace_of_oracle_in_pspace`,
   `ahk17_mcsp_qbf_in_pspace`):** For every `A ∈ PSPACE` (in particular `qbfOracle`), `OracleMCSP A`
   lies in `InPSPACE`, proved by compiling the total flat-instruction circuit evaluator into
   `SpaceProg` (`stepInstProg`, `evalInstCodeProg`, `mcspSearchProg`).
2. **Succinct Dichotomy Collapse (`ahk17_succinct_mcsp_any_pspace_oracle_in_pspace`,
   `ahk17_succinct_mcsp_qbf_in_pspace`):** For every `A ∈ PSPACE` satisfying `PolyOracleComplete A`
   and every `SuccinctWordFamily Y`, deciding `OracleMCSP A (Y x)` lies in `InPSPACE`: when the
   size threshold `s` exceeds the polynomial `A`-circuit upper bound for `Y x`, the answer is
   unconditionally `true`; otherwise `s` is polynomially bounded and `mcspSearchProg` decides
   existence of a size-`≤ s` `A`-oracle circuit in polynomial space.
3. **Unconditional Non-Completeness for `PSPACE` (`ahk17_mcsp_qbf_not_logspace_complete_for_pspace`,
   `ahk17_mcsp_any_pspace_oracle_not_logspace_complete`):** `OracleMCSP qbfOracle` (and `OracleMCSP A`
   for any `PolyOracleComplete` `A ∈ PSPACE`) is unconditionally NOT complete for `InPSPACE` under
   logspace many-one reductions `LogspaceManyOneRed`.
4. **Zero-Error Randomized Hard-Table Certification and Single-Oracle-Gate Sharpness
   (`ahk17_zpp_mcsp_oracle_certifies_hard_table`, `ahk17_zpp_mcsp_qbf_certifies_hard_table`,
   `ahk17_single_oracle_gate_strict_separation`):** Single-query zero-error certification of
   `A`-incompressible truth tables with probability `≥ 3/4 > 1/2`, paired with strict separation
   of `OracleMCSP emptyOracle` from `OracleMCSP A` via a single oracle gate.
   (The conditional `NP` collapse to `NEXP ⊆ PSPACE`, non-uniform/truth-table escape, `m = 2`
   witnesses, and public `PNP` bridges live in `PNP.OracleMCSPAllenderHoldenKabanets17Atlas`.)
-/

set_option autoImplicit false

namespace PNP.AHK17NonCompletenessAndZPPTheorem

open PNP.AHK17OracleCircuitAndMCSPCore
open PNP.AHK17SuccinctLogspaceLiftingCore

/-! ## Section 1: Flat-Instruction `SpaceProg` Circuit Search and Succinct Dichotomy Collapse -/

/-- Projection helper for `EvalOk`: extracting `.fst` from any evaluated `Nat.pair`. -/
private theorem evalOk_projFst {B : Nat} {p : SpaceProg} {orc : BitOracle} {a v1 v2 : Nat}
    (ha : Nat.size a ≤ B) (hp : EvalOk B p orc a (Nat.pair v1 v2)) :
    EvalOk B (.comp .fst p) orc a v1 :=
  evalOk_comp ha hp (by
    rcases hp with ⟨t, ht⟩
    simpa [Nat.unpair_pair] using evalOk_fst orc (Nat.pair v1 v2) (evalST_ok_size_le _ _ _ _ _ ht))

/-- Projection helper for `EvalOk`: extracting `.snd` from any evaluated `Nat.pair`. -/
private theorem evalOk_projSnd {B : Nat} {p : SpaceProg} {orc : BitOracle} {a v1 v2 : Nat}
    (ha : Nat.size a ≤ B) (hp : EvalOk B p orc a (Nat.pair v1 v2)) :
    EvalOk B (.comp .snd p) orc a v2 :=
  evalOk_comp ha hp (by
    rcases hp with ⟨t, ht⟩
    simpa [Nat.unpair_pair] using evalOk_snd orc (Nat.pair v1 v2) (evalST_ok_size_le _ _ _ _ _ ht))

/-- Bit-width bound for pairing two Boolean-encoded numbers `a, b ≤ 1`. -/
private theorem size_pair_bit_le {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) :
    Nat.size (Nat.pair a b) ≤ 2 := by
  have h1 : Nat.size a ≤ 1 := le_trans (nat_size_le_self a) ha
  have h2 : Nat.size b ≤ 1 := le_trans (nat_size_le_self b) hb
  have := size_pair_le a b; omega

private theorem size_ite_bit_le {P : Prop} [Decidable P] :
    Nat.size (if P then 1 else 0) ≤ 1 := by
  split_ifs <;> decide

private theorem sz0_le (B : Nat) : Nat.size 0 ≤ B :=
  Nat.size_zero ▸ Nat.zero_le B

private theorem sz_bitsVal (bs : List Bool) : Nat.size (bitsVal bs) ≤ bs.length :=
  Nat.size_le.mpr (bitsVal_lt bs)

private theorem sz1_le_of {B : Nat} (h1 : 1 ≤ B) : Nat.size 1 ≤ B :=
  le_trans (Nat.size_le.mpr (by decide : 1 < 2 ^ 1)) h1

private theorem sz2_eq : Nat.size 2 = 2 := by decide

private theorem sz_pair2 {a b M B : Nat} (ha : Nat.size a ≤ M) (hb : Nat.size b ≤ M)
    (hB : 2 * M ≤ B) : Nat.size (Nat.pair a b) ≤ B :=
  le_trans (size_pair_le a b) (le_trans (Nat.mul_le_mul_left 2 (max_le ha hb)) hB)

private theorem sz_pair_of {a b sa sb B : Nat} (ha : Nat.size a ≤ sa) (hb : Nat.size b ≤ sb)
    (hB : 2 * (sa + sb) ≤ B) : Nat.size (Nat.pair a b) ≤ B :=
  sz_pair2 (le_trans ha (Nat.le_add_right _ _)) (le_trans hb (Nat.le_add_left _ _)) hB

private theorem sz_pair_self {a b B : Nat} (hB : 2 * (a + b) ≤ B) :
    Nat.size (Nat.pair a b) ≤ B :=
  sz_pair_of (nat_size_le_self a) (nat_size_le_self b) hB

private theorem ite_eq_ite_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : Nat) else 0) = (if Q then 1 else 0) := by
  by_cases hp : P
  · simp [hp, h.mp hp]
  · simp [hp, mt h.mpr hp]

private theorem evalOk_fst_pair {B : Nat} {orc : BitOracle} {a b : Nat}
    (h : Nat.size (Nat.pair a b) ≤ B) : EvalOk B .fst orc (Nat.pair a b) a := by
  have hf := evalOk_fst orc (Nat.pair a b) h; rwa [Nat.unpair_pair] at hf

private theorem evalOk_snd_pair {B : Nat} {orc : BitOracle} {a b : Nat}
    (h : Nat.size (Nat.pair a b) ≤ B) : EvalOk B .snd orc (Nat.pair a b) b := by
  have hs := evalOk_snd orc (Nat.pair a b) h; rwa [Nat.unpair_pair] at hs

private theorem evalOk_const0 {B : Nat} (orc : BitOracle) (arg : Nat)
    (ha : Nat.size arg ≤ B) : EvalOk B (.const 0) orc arg 0 :=
  evalOk_const orc arg 0 ha (sz0_le B)

private theorem evalOk_const1 {B : Nat} (orc : BitOracle) (arg : Nat)
    (ha : Nat.size arg ≤ B) (h1 : 1 ≤ B) : EvalOk B (.const 1) orc arg 1 :=
  evalOk_const orc arg 1 ha (sz1_le_of h1)

private theorem evalOk_const_le {B : Nat} (orc : BitOracle) (arg k d : Nat)
    (ha : Nat.size arg ≤ B) (hk : Nat.size k ≤ d) (hd : d ≤ B) :
    EvalOk B (.const k) orc arg k :=
  evalOk_const orc arg k ha (le_trans hk hd)

private theorem evalOk_const_le' {B : Nat} (orc : BitOracle) (arg k : Nat)
    (ha : Nat.size arg ≤ B) (hk : k ≤ B) : EvalOk B (.const k) orc arg k :=
  evalOk_const orc arg k ha (le_trans (nat_size_le_self k) hk)

private theorem evalOk_pair_sz {B a b sa sb : Nat} {p q : SpaceProg} {orc : BitOracle} {arg : Nat}
    (ha : Nat.size arg ≤ B) (hp : EvalOk B p orc arg a) (hq : EvalOk B q orc arg b)
    (hsa : Nat.size a ≤ sa) (hsb : Nat.size b ≤ sb) (hB : 2 * (sa + sb) ≤ B) :
    EvalOk B (.pair p q) orc arg (Nat.pair a b) :=
  evalOk_pair ha hp hq (sz_pair_of hsa hsb hB)

private theorem evalOk_pAdd_sz {B a b sa sb : Nat} {p q : SpaceProg} {orc : BitOracle} {arg : Nat}
    (ha : Nat.size arg ≤ B) (hp : EvalOk B p orc arg a) (hq : EvalOk B q orc arg b)
    (hsa : Nat.size a ≤ sa) (hsb : Nat.size b ≤ sb) (hB : 2 * (sa + sb) + 1 ≤ B) :
    EvalOk B (pAdd p q) orc arg (a + b) :=
  evalOk_pAdd ha hp hq (sz_pair_of hsa hsb (Nat.le_trans (Nat.le_succ _) hB))
    (by have := size_add_le a b; omega)

private theorem evalOk_pSub_sz {B a b sa sb : Nat} {p q : SpaceProg} {orc : BitOracle} {arg : Nat}
    (ha : Nat.size arg ≤ B) (hp : EvalOk B p orc arg a) (hq : EvalOk B q orc arg b)
    (hsa : Nat.size a ≤ sa) (hsb : Nat.size b ≤ sb) (hB : 2 * (sa + sb) ≤ B) :
    EvalOk B (pSub p q) orc arg (a - b) :=
  evalOk_pSub ha hp hq (sz_pair_of hsa hsb hB)
    (le_trans (Nat.size_le_size (Nat.sub_le a b)) (by omega))

private theorem evalOk_pMul_sz {B a b sa sb : Nat} {p q : SpaceProg} {orc : BitOracle} {arg : Nat}
    (ha : Nat.size arg ≤ B) (hp : EvalOk B p orc arg a) (hq : EvalOk B q orc arg b)
    (hsa : Nat.size a ≤ sa) (hsb : Nat.size b ≤ sb) (hB : 2 * (sa + sb) ≤ B) :
    EvalOk B (pMul p q) orc arg (a * b) :=
  evalOk_pMul ha hp hq (sz_pair_of hsa hsb hB) (le_trans (size_mul_le a b) (by omega))

private theorem evalOk_pDiv_sz {B a b sa sb : Nat} {p q : SpaceProg} {orc : BitOracle} {arg : Nat}
    (ha : Nat.size arg ≤ B) (hp : EvalOk B p orc arg a) (hq : EvalOk B q orc arg b)
    (hsa : Nat.size a ≤ sa) (hsb : Nat.size b ≤ sb) (hB : 2 * (sa + sb) ≤ B) :
    EvalOk B (pDiv p q) orc arg (a / b) :=
  evalOk_pDiv ha hp hq (sz_pair_of hsa hsb hB)
    (le_trans (Nat.size_le_size (Nat.div_le_self a b)) (by omega))

private theorem evalOk_pMod_sz {B a b sa sb : Nat} {p q : SpaceProg} {orc : BitOracle} {arg : Nat}
    (ha : Nat.size arg ≤ B) (hp : EvalOk B p orc arg a) (hq : EvalOk B q orc arg b)
    (hsa : Nat.size a ≤ sa) (hsb : Nat.size b ≤ sb) (hB : 2 * (sa + sb) ≤ B) :
    EvalOk B (pMod p q) orc arg (a % b) :=
  evalOk_pMod ha hp hq (sz_pair_of hsa hsb hB)
    (le_trans (Nat.size_le_size (Nat.mod_le a b)) (by omega))

private theorem evalOk_pLt_sz {B a b sa sb : Nat} {p q : SpaceProg} {orc : BitOracle} {arg : Nat}
    (ha : Nat.size arg ≤ B) (hp : EvalOk B p orc arg a) (hq : EvalOk B q orc arg b)
    (hsa : Nat.size a ≤ sa) (hsb : Nat.size b ≤ sb) (hB : 2 * (sa + sb) + 1 ≤ B) :
    EvalOk B (pLt p q) orc arg (if a < b then 1 else 0) :=
  evalOk_pLt ha hp hq (sz_pair_of hsa hsb (Nat.le_trans (Nat.le_succ _) hB))
    (Nat.le_trans (Nat.le_add_left 1 _) hB)

private theorem evalOk_pEq_sz {B a b sa sb : Nat} {p q : SpaceProg} {orc : BitOracle} {arg : Nat}
    (ha : Nat.size arg ≤ B) (hp : EvalOk B p orc arg a) (hq : EvalOk B q orc arg b)
    (hsa : Nat.size a ≤ sa) (hsb : Nat.size b ≤ sb) (hB : 2 * (sa + sb) + 1 ≤ B) :
    EvalOk B (pEq p q) orc arg (if a == b then 1 else 0) :=
  evalOk_pEq ha hp hq (sz_pair_of hsa hsb (Nat.le_trans (Nat.le_succ _) hB))
    (Nat.le_trans (Nat.le_add_left 1 _) hB)

private theorem evalOk_pLe_sz {B a b sa sb : Nat} {p q : SpaceProg} {orc : BitOracle} {arg : Nat}
    (ha : Nat.size arg ≤ B) (hp : EvalOk B p orc arg a) (hq : EvalOk B q orc arg b)
    (hsa : Nat.size a ≤ sa) (hsb : Nat.size b ≤ sb) (hB : 2 * (sa + sb) + 1 ≤ B) :
    EvalOk B (pLe p q) orc arg (if a ≤ b then 1 else 0) :=
  evalOk_pLe ha hp hq (sz_pair_of hsa hsb (Nat.le_trans (Nat.le_succ _) hB))
    (Nat.le_trans (Nat.le_add_left 1 _) hB)

private theorem evalOk_pBitAt_sz {B a b sa sb : Nat} {p q : SpaceProg} {orc : BitOracle} {arg : Nat}
    (ha : Nat.size arg ≤ B) (hp : EvalOk B p orc arg a) (hq : EvalOk B q orc arg b)
    (hsa : Nat.size a ≤ sa) (hsb : Nat.size b ≤ sb) (hB : 2 * (sa + sb) + 1 ≤ B) :
    EvalOk B (pBitAt p q) orc arg ((a / 2 ^ b) % 2) :=
  evalOk_pBitAt ha hp hq (sz_pair_of hsa hsb (Nat.le_trans (Nat.le_succ _) hB))
    (Nat.le_trans (Nat.le_add_left 1 _) hB)

private theorem evalOk_polyExpr {B c k n : Nat} {nP : SpaceProg} {orc : BitOracle} {arg : Nat}
    (ha : Nat.size arg ≤ B) (hn : EvalOk B nP orc arg n)
    (hB : 8 * (Nat.size c + Nat.size k + k * Nat.size (n + 1) +
      Nat.size (c * (n + 1) ^ k + c) + n + 4) ≤ B) :
    EvalOk B (pAdd (pMul (.const c) (pPow (pAdd nP (.const 1)) (.const k))) (.const c))
      orc arg (c * (n + 1) ^ k + c) := by
  have hn1 := evalOk_pAdd_sz ha hn (evalOk_const1 orc arg ha (by omega))
    (nat_size_le_self n) (sz1_le_of (le_refl 1)) (by omega)
  have hpos : 0 < Nat.size (n + 1) := Nat.size_pos.mpr (by omega)
  have hk_le : k ≤ k * Nat.size (n + 1) := Nat.le_mul_of_pos_right k hpos
  have hpow := evalOk_pPow ha hn1 (evalOk_const orc arg k ha (by omega))
    (sz_pair_self (by have := nat_size_le_self k; omega))
    (le_trans (size_pow_le (n + 1) k) (by omega))
  have hmul := evalOk_pMul_sz ha (evalOk_const orc arg c ha (by omega)) hpow
    (le_refl _) (size_pow_le (n + 1) k) (by omega)
  exact evalOk_pAdd ha hmul (evalOk_const orc arg c ha (by omega))
    (sz_pair_of (size_mul_le _ _) (le_refl _) (by have := size_pow_le (n + 1) k; omega))
    (by omega)

private theorem evalOk_cond_t {B : Nat} {c t e : SpaceProg} {orc : BitOracle} {a z : Nat}
    {P : Prop} [Decidable P] (hP : P) (ha : Nat.size a ≤ B)
    (hc : EvalOk B c orc a (if P then 1 else 0)) (ht : EvalOk B t orc a z) :
    EvalOk B (.cond c t e) orc a z :=
  evalOk_cond ha hc (by simp [hP]; exact ht)

private theorem evalOk_cond_f {B : Nat} {c t e : SpaceProg} {orc : BitOracle} {a z : Nat}
    {P : Prop} [Decidable P] (hP : ¬ P) (ha : Nat.size a ≤ B)
    (hc : EvalOk B c orc a (if P then 1 else 0)) (he : EvalOk B e orc a z) :
    EvalOk B (.cond c t e) orc a z :=
  evalOk_cond ha hc (by simp [hP]; exact he)

private theorem evalOk_cond_ite {B : Nat} {c tProg eProg : SpaceProg} {orc : BitOracle}
    {arg z : Nat} (P : Prop) [Decidable P] (ha : Nat.size arg ≤ B)
    (hc : EvalOk B c orc arg (if P then 1 else 0))
    (ht : P → EvalOk B tProg orc arg z) (he : ¬ P → EvalOk B eProg orc arg z) :
    EvalOk B (.cond c tProg eProg) orc arg z := by
  apply evalOk_cond ha hc
  by_cases hP : P
  · simpa [hP] using ht hP
  · simpa [hP] using he hP

private theorem evalOk_cond_beq {B : Nat} {c tProg eProg : SpaceProg} {orc : BitOracle}
    {arg a b z : Nat} (ha : Nat.size arg ≤ B)
    (hc : EvalOk B c orc arg (if a == b then 1 else 0))
    (ht : a = b → EvalOk B tProg orc arg z) (he : a ≠ b → EvalOk B eProg orc arg z) :
    EvalOk B (.cond c tProg eProg) orc arg z :=
  evalOk_cond_ite (a = b) ha (by simpa [beq_iff_eq] using hc) ht he

private theorem evalOk_pAnd_ite {B : Nat} {p q : SpaceProg} {orc : BitOracle} {arg : Nat}
    (P Q : Prop) [Decidable P] [Decidable Q] (ha : Nat.size arg ≤ B) (h1B : 1 ≤ B)
    (hp : EvalOk B p orc arg (if P then 1 else 0))
    (hq : EvalOk B q orc arg (if Q then 1 else 0)) :
    EvalOk B (pAnd p q) orc arg (if P ∧ Q then 1 else 0) := by
  unfold pAnd
  refine evalOk_cond_ite P ha hp (fun hP => ?_) (fun hP => ?_)
  · refine evalOk_cond_ite Q ha hq (fun hQ => ?_) (fun hQ => ?_)
    · simpa [hP, hQ] using evalOk_const1 orc arg ha h1B
    · simpa [hP, hQ] using evalOk_const0 orc arg ha
  · simpa [hP] using evalOk_const0 orc arg ha

private theorem evalOk_pOr_ite {B : Nat} {p q : SpaceProg} {orc : BitOracle} {arg : Nat}
    (a b : Bool) (ha : Nat.size arg ≤ B) (h1B : 1 ≤ B)
    (hp : EvalOk B p orc arg (if a then 1 else 0))
    (hq : EvalOk B q orc arg (if b then 1 else 0)) :
    EvalOk B (pOr p q) orc arg (if a || b then 1 else 0) := by
  unfold pOr
  refine evalOk_cond_ite (a = true) ha (by simpa using hp) (fun ha1 => ?_) (fun ha0 => ?_)
  · simpa [ha1] using evalOk_const1 orc arg ha h1B
  · refine evalOk_cond_ite (b = true) ha (by simpa using hq) (fun hb1 => ?_) (fun hb0 => ?_)
    · simpa [hb1] using evalOk_const1 orc arg ha h1B
    · have ha' : a = false := Bool.eq_false_iff.mpr ha0
      have hb' : b = false := Bool.eq_false_iff.mpr hb0
      simpa [ha', hb'] using evalOk_const0 orc arg ha

private theorem leadingOnesCount_unary_append (x tail : Word) :
    leadingOnesCount (unary x.length ++ tail) = x.length := by
  have hpu : parseUnary (unary x.length ++ tail) = some (x.length, tail) := by
    simp [parseUnary_unary]
  by_cases hlt : leadingOnesCount (unary x.length ++ tail) < (unary x.length ++ tail).length
  · have h1 := (parseUnary_eq_leadingOnesCount (unary x.length ++ tail)).1 hlt
    rw [hpu] at h1; exact (Prod.mk.inj (Option.some.inj h1)).1.symm
  · have h2 := (parseUnary_eq_leadingOnesCount (unary x.length ++ tail)).2 (by omega)
    rw [hpu] at h2; cases h2

/-- Shared field-accessors on `arg = Nat.pair (Nat.pair (Nat.pair m s) xBits) (Nat.pair inst st)`. -/
private def sM : SpaceProg := .comp .fst (.comp .fst .fst)
private def sS : SpaceProg := .comp .snd (.comp .fst .fst)
private def sX : SpaceProg := .comp .snd .fst
private def sInst : SpaceProg := .comp .fst .snd
private def sSt : SpaceProg := .comp .snd .snd
private def sVLen : SpaceProg := .comp .fst (.comp .fst sSt)
private def sVBits : SpaceProg := .comp .snd (.comp .fst sSt)
private def sQLen : SpaceProg := .comp .fst (.comp .snd sSt)
private def sQBits : SpaceProg := .comp .snd (.comp .snd sSt)
private def sW : SpaceProg := pAdd (pAdd sM sS) (.const 1)
private def sOp : SpaceProg := pMod sInst (.const 9)
private def sRest : SpaceProg := pDiv sInst (.const 9)
private def sA : SpaceProg := pMod sRest sW
private def sB : SpaceProg := pDiv sRest sW

/-- Helper `SpaceProg` computing the pushed Boolean bit (`0` or `1`) for flat opcodes `1..6`. -/
private def stepInstBit16Prog : SpaceProg :=
  .cond (pEq sOp (.const 1)) (.const 0)
    (.cond (pEq sOp (.const 2)) (.const 1)
      (.cond (pEq sOp (.const 3)) (.cond (pLt sA sM) (pBitAt sX sA) (.const 0))
        (.cond (pEq sOp (.const 4))
          (.cond (pLt sA sVLen) (pSub (.const 1) (pBitAt sVBits sA)) (.const 0))
          (.cond (pEq sOp (.const 5))
            (.cond (pAnd (pLt sA sVLen) (pLt sB sVLen))
              (pMul (pBitAt sVBits sA) (pBitAt sVBits sB)) (.const 0))
            (.cond (pAnd (pLt sA sVLen) (pLt sB sVLen))
              (pOr (pBitAt sVBits sA) (pBitAt sVBits sB)) (.const 0))))))

/-- Helper `SpaceProg` computing the normalized oracle bit (`0` or `1`) on `st.2` via `subInput`. -/
private def stepInstOracleCallProg (pO : SpaceProg) (cO kO : Nat) : SpaceProg :=
  let boP := pAdd (pMul (.const cO) (pPow (pAdd sS (.const 1)) (.const kO))) (.const cO)
  let qSubBP := pAdd (pMul (.const 8) boP) (pAdd (pMul (.const 16) sS) (.const 64))
  let bitQ := SpaceProg.cond (pLt .snd (.comp .fst .fst)) (pBitAt (.comp .snd .fst) .snd) (.const 0)
  pLt (.const 0) (.comp (.subInput .fst bitQ (.comp pO (.const 0))) (.pair qSubBP (.pair sQLen sQBits)))

/-- `SpaceProg` executing one flat instruction `stepInst` given an oracle decider `(pO, cO, kO)`.
Expects `arg = Nat.pair (Nat.pair (Nat.pair m s) xBits) (Nat.pair inst (packFlatSt st))`. -/
def stepInstProg (pO : SpaceProg) (cO kO : Nat) : SpaceProg :=
  let pushVal := fun (bP : SpaceProg) =>
    SpaceProg.pair (.pair (pAdd sVLen (.const 1)) (pAdd sVBits (pMul bP (pPow2 sVLen))))
      (.comp .snd sSt)
  let pushQ :=
    SpaceProg.pair (.comp .fst sSt)
      (.pair (pAdd sQLen (.const 1)) (pAdd sQBits (pMul (pBitAt sVBits sA) (pPow2 sQLen))))
  let pushO :=
    SpaceProg.pair
      (.pair (pAdd sVLen (.const 1))
        (pAdd sVBits (pMul (stepInstOracleCallProg pO cO kO) (pPow2 sVLen))))
      (.const 0)
  .cond (pEq sOp (.const 0)) sSt
    (.cond (pLe sOp (.const 6)) (pushVal stepInstBit16Prog)
      (.cond (pEq sOp (.const 7)) (.cond (pLt sA sVLen) pushQ sSt) pushO))

private theorem stepInst_pushVal_ok {B s arg : Nat} {orc : BitOracle}
    {vL : List Bool} {qVal : Word} (hv : vL.length < s + 1) (hq : qVal.length < s + 1)
    (hB : 8 * (s + 4) ≤ B) (ha : Nat.size arg ≤ B)
    (hVLen : EvalOk B sVLen orc arg vL.length)
    (hVBits : EvalOk B sVBits orc arg (bitsVal vL))
    (qP : SpaceProg) (hQPair : EvalOk B qP orc arg (Nat.pair qVal.length (bitsVal qVal)))
    (bP : SpaceProg) (bit : Bool) (hbit : EvalOk B bP orc arg (if bit then 1 else 0)) :
    EvalOk B (.pair (.pair (pAdd sVLen (.const 1)) (pAdd sVBits (pMul bP (pPow2 sVLen)))) qP)
      orc arg (packFlatSt (vL ++ [bit], qVal)) := by
  have h1B : 1 ≤ B := by omega
  have hvl1 := evalOk_pAdd_sz ha hVLen (evalOk_const1 orc arg ha h1B)
    (nat_size_le_self _) (sz1_le_of (le_refl 1)) (by omega)
  have hpow := evalOk_pPow2 ha hVLen (by omega)
  have hszb : Nat.size (if bit then 1 else 0) ≤ 1 := size_ite_bit_le
  have hmul := evalOk_pMul_sz ha hbit hpow hszb (by rw [size_two_pow]) (by omega)
  have hbv : EvalOk B (pAdd sVBits (pMul bP (pPow2 sVLen))) orc arg (bitsVal (vL ++ [bit])) := by
    rw [bitsVal_append_singleton]
    have h1 : Nat.size (bitsVal vL) ≤ s := le_trans (sz_bitsVal vL) (by omega)
    have h2 : Nat.size ((if bit then 1 else 0) * 2 ^ vL.length) ≤ s + 2 := by
      have := size_mul_le (if bit then 1 else 0) (2 ^ vL.length); rw [size_two_pow] at this; omega
    exact evalOk_pAdd_sz ha hVBits hmul h1 h2 (by omega)
  have hnl : (vL ++ [bit]).length = vL.length + 1 := by simp
  have hszp1 : Nat.size (Nat.pair (vL.length + 1) (bitsVal (vL ++ [bit]))) ≤ 2 * (s + 1) :=
    sz_pair2 (M := s + 1) (le_trans (nat_size_le_self _) (by omega))
      (le_trans (sz_bitsVal _) (by simp; omega)) (le_refl _)
  have hszf := size_packFlatSt_le (s := s + 1) (vL ++ [bit], qVal) (by simp; omega) (by dsimp; omega)
  simpa [packFlatSt, hnl] using evalOk_pair ha (evalOk_pair ha hvl1 hbv (by omega)) hQPair
    (by simpa [packFlatSt, hnl] using le_trans hszf (by omega))

private theorem stepInstBit16_spec {A : Oracle} {B m s xBits inst arg : Nat} {orc : BitOracle}
    (x : Fin m → Bool) (hx : xBits = bitsVal (List.ofFn x)) (st : List Bool × Word)
    (hv : st.1.length < s + 1) (ha : Nat.size arg ≤ B) (hB : 8 * (m + s + 4) ≤ B)
    (hsz_x : Nat.size xBits ≤ m)
    (hM : EvalOk B sM orc arg m) (hX : EvalOk B sX orc arg xBits)
    (hVLen : EvalOk B sVLen orc arg st.1.length) (hVBits : EvalOk B sVBits orc arg (bitsVal st.1))
    (hOp : EvalOk B sOp orc arg (inst % 9))
    (hA_e : EvalOk B sA orc arg ((inst / 9) % (m + s + 1)))
    (hB_e : EvalOk B sB orc arg ((inst / 9) / (m + s + 1)))
    (hLtAV : EvalOk B (pLt sA sVLen) orc arg (if (inst / 9) % (m + s + 1) < st.1.length then 1 else 0))
    (hBitA : EvalOk B (pBitAt sVBits sA) orc arg (if st.1.getD ((inst / 9) % (m + s + 1)) false then 1 else 0))
    (hop_pos : 1 ≤ inst % 9) (hop16 : inst % 9 ≤ 6)
    (ha_sz : Nat.size ((inst / 9) % (m + s + 1)) ≤ m + s + 1)
    (hb_sz : Nat.size ((inst / 9) / (m + s + 1)) ≤ 2 * (m + s + 1) + 4) :
    ∃ bit : Bool,
      stepInst A m (m + s + 1) x st inst = (st.1 ++ [bit], st.2) ∧
      EvalOk B stepInstBit16Prog orc arg (if bit then 1 else 0) := by
  set W := m + s + 1; set op := inst % 9; set a := (inst / 9) % W; set b := (inst / 9) / W
  have hop_sz : Nat.size op ≤ 4 := Nat.size_le.mpr (by dsimp only [op]; omega : op < 2 ^ 4)
  have h1B : 1 ≤ B := by omega
  have hEqK : ∀ k ≤ 6, EvalOk B (pEq sOp (.const k)) orc arg (if op == k then 1 else 0) :=
    fun k hk => evalOk_pEq_sz ha hOp (evalOk_const_le' orc arg k ha (by omega))
      hop_sz (nat_size_le_self k) (by omega)
  have hLtAM := evalOk_pLt_sz ha hA_e hM ha_sz (nat_size_le_self m) (by omega)
  have hLtBV := evalOk_pLt_sz ha hB_e hVLen hb_sz (nat_size_le_self _) (by omega)
  have hBitB : EvalOk B (pBitAt sVBits sB) orc arg (if st.1.getD b false then 1 else 0) := by
    rw [← bitsVal_bitAt]
    exact evalOk_pBitAt_sz ha hVBits hB_e (sz_bitsVal _) hb_sz (by omega)
  have hAndV := evalOk_pAnd_ite (a < st.1.length) (b < st.1.length) ha h1B hLtAV hLtBV
  have hgoal : EvalOk B stepInstBit16Prog orc arg
      (if (match op with
        | 1 => false | 2 => true | 3 => if h : a < m then x ⟨a, h⟩ else false
        | 4 => if a < st.1.length then !(st.1.getD a false) else false
        | 5 => if a < st.1.length ∧ b < st.1.length then st.1.getD a false && st.1.getD b false else false
        | _ => if a < st.1.length ∧ b < st.1.length then st.1.getD a false || st.1.getD b false else false)
        then 1 else 0) := by
    unfold stepInstBit16Prog
    refine evalOk_cond_beq ha (hEqK 1 (by omega)) (fun h1 => ?_) (fun h1 => ?_)
    · simpa [h1] using evalOk_const0 orc arg ha
    · refine evalOk_cond_beq ha (hEqK 2 (by omega)) (fun h2 => ?_) (fun h2 => ?_)
      · simpa [h2] using evalOk_const1 orc arg ha h1B
      · refine evalOk_cond_beq ha (hEqK 3 (by omega)) (fun h3 => ?_) (fun h3 => ?_)
        · simp only [h3]
          refine evalOk_cond_ite (a < m) ha hLtAM (fun ham => ?_) (fun ham => ?_)
          · have hbx : (xBits / 2 ^ a) % 2 = if x ⟨a, ham⟩ then 1 else 0 := by
              rw [hx, bitsVal_bitAt]; simp [List.getD_eq_getElem?_getD, ham]
            simpa [ham, hbx] using evalOk_pBitAt_sz ha hX hA_e hsz_x ha_sz (by omega)
          · simpa [ham] using evalOk_const0 orc arg ha
        · refine evalOk_cond_beq ha (hEqK 4 (by omega)) (fun h4 => ?_) (fun h4 => ?_)
          · simp only [h4]
            refine evalOk_cond_ite (a < st.1.length) ha hLtAV (fun hav => ?_) (fun hav => ?_)
            · have hsub := evalOk_pSub_sz ha (evalOk_const1 orc arg ha h1B) hBitA
                (sz1_le_of (le_refl 1)) size_ite_bit_le (by omega)
              cases hgv : st.1.getD a false <;> (rw [hgv] at hsub; simpa [hav, hgv] using hsub)
            · simpa [hav] using evalOk_const0 orc arg ha
          · refine evalOk_cond_beq ha (hEqK 5 (by omega)) (fun h5 => ?_) (fun h5 => ?_)
            · simp only [h5]
              refine evalOk_cond_ite (a < st.1.length ∧ b < st.1.length) ha hAndV
                (fun hab => ?_) (fun hab => ?_)
              · have hmul := evalOk_pMul_sz ha hBitA hBitB size_ite_bit_le size_ite_bit_le (by omega)
                cases hga : st.1.getD a false <;> cases hgb : st.1.getD b false <;>
                  (rw [hga, hgb] at hmul; simpa [hab, hga, hgb] using hmul)
              · simpa [hab] using evalOk_const0 orc arg ha
            · have h6 : op = 6 := by omega
              simp only [h6]
              refine evalOk_cond_ite (a < st.1.length ∧ b < st.1.length) ha hAndV
                (fun hab => ?_) (fun hab => ?_)
              · simpa [hab] using evalOk_pOr_ite (st.1.getD a false) (st.1.getD b false) ha h1B hBitA hBitB
              · simpa [hab] using evalOk_const0 orc arg ha
  have hstep : stepInst A m W x st inst = (st.1 ++ [match op with
        | 1 => false | 2 => true | 3 => if h : a < m then x ⟨a, h⟩ else false
        | 4 => if a < st.1.length then !(st.1.getD a false) else false
        | 5 => if a < st.1.length ∧ b < st.1.length then st.1.getD a false && st.1.getD b false else false
        | _ => if a < st.1.length ∧ b < st.1.length then st.1.getD a false || st.1.getD b false else false], st.2) := by
    have hop_cases : op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 := by omega
    rcases hop_cases with h | h | h | h | h | h <;> simp [stepInst, show inst % 9 = op from rfl, W, a, b, h]
  exact ⟨_, hstep, hgoal⟩

private theorem stepInstOracleCall_spec {A : Oracle} {pO : SpaceProg} {cO kO B m s arg : Nat}
    {orc : BitOracle}
    (hA : DecidesInSpace pO (fun n => cO * (n + 1) ^ kO + cO) (fun w => A w = true))
    (st : List Bool × Word) (hq : st.2.length < s + 1)
    (hB : 32 * (cO * (s + 1) ^ kO + cO) +
      64 * (m + s + Nat.size cO + Nat.size kO + kO * Nat.size (s + 1) + 16) ≤ B)
    (ha : Nat.size arg ≤ B)
    (hS : EvalOk B sS orc arg s) (hQLen : EvalOk B sQLen orc arg st.2.length)
    (hQBits : EvalOk B sQBits orc arg (bitsVal st.2)) :
    EvalOk B (stepInstOracleCallProg pO cO kO) orc arg (if A st.2 then 1 else 0) := by
  set BO := cO * (s + 1) ^ kO + cO
  have h1B : 1 ≤ B := by omega
  have hsz_BO : Nat.size BO ≤ Nat.size cO + kO * Nat.size (s + 1) + 4 := by
    have h1 := size_add_le (cO * (s + 1) ^ kO) cO
    have h2 := size_mul_le cO ((s + 1) ^ kO)
    have h3 := size_pow_le (s + 1) kO
    dsimp only [BO]; omega
  have hbo := evalOk_polyExpr (c := cO) (k := kO) ha hS (by dsimp only [BO] at hsz_BO ⊢; omega)
  set qSubB := 8 * BO + (16 * s + 64)
  have h8sz : Nat.size 8 = 4 := by decide
  have h16sz : Nat.size 16 = 5 := by decide
  have h64sz : Nat.size 64 = 7 := by decide
  have hm8 := evalOk_pMul_sz ha (evalOk_const_le' orc arg 8 ha (by omega)) hbo
    (le_of_eq h8sz) hsz_BO (by omega)
  have hm16 := evalOk_pMul_sz ha (evalOk_const_le' orc arg 16 ha (by omega)) hS
    (le_of_eq h16sz) (nat_size_le_self s) (by omega)
  have h16s_sz : Nat.size (16 * s) ≤ s + 5 := by
    have h1 := size_mul_le 16 s; have := nat_size_le_self s; rw [h16sz] at h1; omega
  have ha64 := evalOk_pAdd_sz ha hm16 (evalOk_const_le' orc arg 64 ha (by omega))
    h16s_sz (le_of_eq h64sz) (by omega)
  have h8bo : Nat.size (8 * BO) ≤ Nat.size BO + 4 := by
    have := size_mul_le 8 BO; rw [h8sz] at this; omega
  have h1664 : Nat.size (16 * s + 64) ≤ s + 13 := by
    have h1 := size_add_le (16 * s) 64; have h2 := size_mul_le 16 s; have := nat_size_le_self s
    rw [h16sz, h64sz] at *; omega
  have hqSubBP := evalOk_pAdd_sz ha hm8 ha64 h8bo h1664 (by omega)
  set qArg := Nat.pair st.2.length (bitsVal st.2)
  have hsz_qArg : Nat.size qArg ≤ 2 * s :=
    sz_pair2 (M := s) (le_trans (nat_size_le_self _) (by omega))
      (le_trans (sz_bitsVal _) (by omega)) (le_refl _)
  have hqPair := evalOk_pair ha hQLen hQBits
    (le_trans (by dsimp only [qArg] at hsz_qArg; exact hsz_qArg) (by omega))
  have hsubArg_sz : Nat.size (Nat.pair qSubB qArg) ≤ B :=
    sz_pair_of (nat_size_le_self qSubB) hsz_qArg (by dsimp only [qSubB]; omega)
  have hsubArg := evalOk_pair ha hqSubBP hqPair hsubArg_sz
  rcases hA st.2 with ⟨vO, tO, htO, hiffO⟩
  have hBO_q : cO * (st.2.length + 1) ^ kO + cO ≤ BO := by
    have := Nat.mul_le_mul_left cO (Nat.pow_le_pow_left (show st.2.length + 1 ≤ s + 1 by omega) kO)
    dsimp only [BO]; omega
  set BBodyO := BO + 2 * s + 4
  have hcall_sub : EvalOk B (.subInput .fst
      (.cond (pLt .snd (.comp .fst .fst)) (pBitAt (.comp .snd .fst) .snd) (.const 0))
      (.comp pO (.const 0))) orc (Nat.pair qSubB qArg) vO := by
    apply evalOk_subInput (B_body := BBodyO)
      (by dsimp only [BBodyO, BO]; omega) (by dsimp only [qSubB, BO]; omega)
      .fst (.cond (pLt .snd (.comp .fst .fst)) (pBitAt (.comp .snd .fst) .snd) (.const 0))
      (.comp pO (.const 0)) orc qArg st.2 vO hsubArg_sz
    · exact evalOk_fst_pair (orc := orc) (by dsimp only [qArg, qSubB, BO] at *; omega)
    · intro k hk
      have hk_b : Nat.size k ≤ BBodyO := hk
      have haq : Nat.size (Nat.pair qArg k) ≤ qSubB :=
        sz_pair_of hsz_qArg hk_b (by dsimp only [qSubB, BBodyO, BO] at *; omega)
      have hq1 := evalOk_fst_pair (orc := orc) haq
      have hqlen_e : EvalOk qSubB (.comp .fst .fst) orc (Nat.pair qArg k) st.2.length := evalOk_projFst haq hq1
      have hqbits_e : EvalOk qSubB (.comp .snd .fst) orc (Nat.pair qArg k) (bitsVal st.2) := evalOk_projSnd haq hq1
      have hk_e := evalOk_snd_pair (orc := orc) haq
      have hlt_q := evalOk_pLt_sz haq hk_e hqlen_e hk_b (nat_size_le_self _)
        (by dsimp only [qSubB, BBodyO, BO] at *; omega)
      by_cases hkl : k < st.2.length
      · have hba : EvalOk qSubB (pBitAt (.comp .snd .fst) .snd) orc (Nat.pair qArg k)
            (if st.2.getD k false then 1 else 0) := by
          rw [← bitsVal_bitAt]
          exact evalOk_pBitAt_sz haq hqbits_e hk_e (sz_bitsVal _) hk_b
            (by dsimp only [qSubB, BBodyO, BO] at *; omega)
        rcases evalOk_cond_t hkl haq hlt_q hba with ⟨t, ht⟩
        exact ⟨_, t, ht, by cases st.2.getD k false <;> simp⟩
      · rcases evalOk_cond_f hkl haq hlt_q (evalOk_const0 orc (Nat.pair qArg k) haq) with ⟨t, ht⟩
        have hgf : st.2.getD k false = false := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hkl), Option.getD_none]
        exact ⟨0, t, ht, by rw [hgf]; simp⟩
    · exact evalOk_comp (by omega) (evalOk_const0 _ _ (by omega))
        ⟨tO, evalST_mono_budget (by dsimp only [BBodyO]; omega) pO (wordOracle st.2) 0 htO⟩
  have hvO_sz : Nat.size vO ≤ BO := le_trans (evalST_ok_size_le _ _ _ _ _ htO) hBO_q
  have hlt0 := evalOk_pLt_sz ha (evalOk_const0 orc arg ha) (evalOk_comp ha hsubArg hcall_sub)
    (sz0_le 0) hvO_sz (by omega)
  have hbe : (if 0 < vO then 1 else 0) = (if A st.2 = true then 1 else 0) := by
    by_cases hv0 : vO = 0
    · have hf : A st.2 = false := by cases hA2 : A st.2 <;> [rfl; exact absurd (hiffO.mpr hA2) (by omega)]
      simp [hv0, hf]
    · simp [show 0 < vO by omega, hiffO.mp hv0]
  unfold stepInstOracleCallProg; rwa [← hbe]

/-- Correctness and space bound of `stepInstProg pO cO kO`: faithfully simulates
`stepInst A m (m + s + 1)` whenever `pO` decides `A` in space `cO * (n + 1) ^ kO + cO`. -/
theorem stepInstProg_spec {A : Oracle} {pO : SpaceProg} {cO kO B m s xBits inst : Nat}
    (hA : DecidesInSpace pO (fun n => cO * (n + 1) ^ kO + cO) (fun w => A w = true))
    (orc : BitOracle) (x : Fin m → Bool) (hx : xBits = bitsVal (List.ofFn x))
    (st : List Bool × Word) (hv : st.1.length < s + 1) (hq : st.2.length < s + 1)
    (hinst : inst < instBase m s)
    (hB : 32 * (cO * (s + 1) ^ kO + cO) +
      64 * (m + s + Nat.size cO + Nat.size kO + kO * Nat.size (s + 1) + 16) ≤ B) :
    EvalOk B (stepInstProg pO cO kO) orc
      (Nat.pair (Nat.pair (Nat.pair m s) xBits) (Nat.pair inst (packFlatSt st)))
      (packFlatSt (stepInst A m (m + s + 1) x st inst)) := by
  set W := m + s + 1
  set arg := Nat.pair (Nat.pair (Nat.pair m s) xBits) (Nat.pair inst (packFlatSt st))
  have hsz_x : Nat.size xBits ≤ m := by rw [hx]; simpa using sz_bitsVal (List.ofFn x)
  have hsz_st : Nat.size (packFlatSt st) ≤ 4 * s := size_packFlatSt_le st (by omega) (by omega)
  have hsz_W : Nat.size W ≤ m + s + 1 := nat_size_le_self W
  have hsz_inst : Nat.size inst ≤ 2 * Nat.size W + 4 := by
    have hlt : inst < 9 * W * W := by simpa [instBase, W] using hinst
    have hm1 := size_mul_le (9 * W) W; have hm2 := size_mul_le 9 W
    have h9 : Nat.size 9 = 4 := by decide
    have hs := Nat.size_le_size (le_of_lt hlt); omega
  have hsz_ms : Nat.size (Nat.pair m s) ≤ 2 * (m + s) := sz_pair_self (le_refl _)
  have hsz_msx : Nat.size (Nat.pair (Nat.pair m s) xBits) ≤ 4 * (m + s) :=
    sz_pair2 (M := 2 * (m + s)) hsz_ms (le_trans hsz_x (by omega)) (by omega)
  have hsz_ist : Nat.size (Nat.pair inst (packFlatSt st)) ≤ 8 * (m + s + 4) :=
    sz_pair2 (M := 4 * (m + s + 4)) (by omega) (by omega) (by omega)
  have ha : Nat.size arg ≤ B := by
    have := size_pair_le (Nat.pair (Nat.pair m s) xBits) (Nat.pair inst (packFlatSt st))
    dsimp only [arg]; omega
  have h1B : 1 ≤ B := by omega
  have hfst : EvalOk B .fst orc arg (Nat.pair (Nat.pair m s) xBits) := evalOk_fst_pair ha
  have hsnd : EvalOk B .snd orc arg (Nat.pair inst (packFlatSt st)) := evalOk_snd_pair ha
  have hms : EvalOk B (.comp .fst .fst) orc arg (Nat.pair m s) := evalOk_projFst ha hfst
  have hM : EvalOk B sM orc arg m := evalOk_projFst ha hms
  have hS : EvalOk B sS orc arg s := evalOk_projSnd ha hms
  have hX : EvalOk B sX orc arg xBits := evalOk_projSnd ha hfst
  have hInst : EvalOk B sInst orc arg inst := evalOk_projFst ha hsnd
  have hSt : EvalOk B sSt orc arg (packFlatSt st) := evalOk_projSnd ha hsnd
  have hVPair : EvalOk B (.comp .fst sSt) orc arg (Nat.pair st.1.length (bitsVal st.1)) :=
    evalOk_projFst ha hSt
  have hQPair : EvalOk B (.comp .snd sSt) orc arg (Nat.pair st.2.length (bitsVal st.2)) :=
    evalOk_projSnd ha hSt
  have hVLen : EvalOk B sVLen orc arg st.1.length := evalOk_projFst ha hVPair
  have hVBits : EvalOk B sVBits orc arg (bitsVal st.1) := evalOk_projSnd ha hVPair
  have hQLen : EvalOk B sQLen orc arg st.2.length := evalOk_projFst ha hQPair
  have hQBits : EvalOk B sQBits orc arg (bitsVal st.2) := evalOk_projSnd ha hQPair
  have hW_e : EvalOk B sW orc arg W :=
    evalOk_pAdd_sz ha (evalOk_pAdd_sz ha hM hS (nat_size_le_self m) (nat_size_le_self s) (by omega))
      (evalOk_const1 orc arg ha h1B) (nat_size_le_self (m + s)) (sz1_le_of (le_refl 1)) (by omega)
  set op := inst % 9; set a := (inst / 9) % W; set b := (inst / 9) / W
  have hop_sz : Nat.size op ≤ 4 := Nat.size_le.mpr (by dsimp only [op]; omega : op < 2 ^ 4)
  have hOp : EvalOk B sOp orc arg op :=
    evalOk_pMod_sz ha hInst (evalOk_const_le' orc arg 9 ha (by omega)) hsz_inst (nat_size_le_self 9) (by omega)
  have hRest : EvalOk B sRest orc arg (inst / 9) :=
    evalOk_pDiv_sz ha hInst (evalOk_const_le' orc arg 9 ha (by omega)) hsz_inst (nat_size_le_self 9) (by omega)
  have ha_sz : Nat.size a ≤ Nat.size W :=
    Nat.size_le_size (le_of_lt (Nat.mod_lt _ (by dsimp only [W]; omega)))
  have hb_sz : Nat.size b ≤ Nat.size inst :=
    Nat.size_le_size (le_trans (Nat.div_le_self _ W) (Nat.div_le_self inst 9))
  have hrest_sz : Nat.size (inst / 9) ≤ Nat.size inst := Nat.size_le_size (Nat.div_le_self inst 9)
  have hA_e : EvalOk B sA orc arg a := evalOk_pMod_sz ha hRest hW_e hrest_sz hsz_W (by omega)
  have hB_e : EvalOk B sB orc arg b := evalOk_pDiv_sz ha hRest hW_e hrest_sz hsz_W (by omega)
  have hLtAV := evalOk_pLt_sz ha hA_e hVLen ha_sz (nat_size_le_self _) (by omega)
  have hBitA : EvalOk B (pBitAt sVBits sA) orc arg (if st.1.getD a false then 1 else 0) := by
    rw [← bitsVal_bitAt]; exact evalOk_pBitAt_sz ha hVBits hA_e (sz_bitsVal _) ha_sz (by omega)
  have hcond0 := evalOk_pEq_sz ha hOp (evalOk_const0 orc arg ha) hop_sz (sz0_le 0) (by omega)
  unfold stepInstProg
  refine evalOk_cond_beq ha hcond0 (fun hop0 => ?_) (fun hop0 => ?_)
  · have hs0 : stepInst A m W x st inst = st := by unfold stepInst; simp [show inst % 9 = 0 from hop0]
    rw [hs0]; exact hSt
  · have hcond16 := evalOk_pLe_sz ha hOp (evalOk_const_le' orc arg 6 ha (by omega))
      hop_sz (nat_size_le_self 6) (by omega)
    refine evalOk_cond_ite (op ≤ 6) ha hcond16 (fun hop16 => ?_) (fun hop16 => ?_)
    · rcases stepInstBit16_spec x hx st hv ha (by omega) hsz_x hM hX hVLen hVBits hOp
          hA_e hB_e hLtAV hBitA (by omega) hop16 (le_trans ha_sz hsz_W)
          (le_trans hb_sz (le_trans hsz_inst (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hsz_W) 4)))
        with ⟨bit, hstep_eq, hbit_ok⟩
      rw [hstep_eq]
      exact stepInst_pushVal_ok hv hq (by omega) ha hVLen hVBits _ hQPair stepInstBit16Prog bit hbit_ok
    · have hcond7 := evalOk_pEq_sz ha hOp (evalOk_const_le' orc arg 7 ha (by omega))
        hop_sz (nat_size_le_self 7) (by omega)
      refine evalOk_cond_beq ha hcond7 (fun hop7 => ?_) (fun hop7 => ?_)
      · refine evalOk_cond_ite (a < st.1.length) ha hLtAV (fun hav => ?_) (fun hav => ?_)
        · have hst7 : stepInst A m W x st inst = (st.1, st.2 ++ [st.1.getD a false]) := by
            unfold stepInst; simp [show inst % 9 = 7 from hop7, W, a, hav]
          rw [hst7]
          have hql1 := evalOk_pAdd_sz ha hQLen (evalOk_const1 orc arg ha h1B)
            (nat_size_le_self _) (sz1_le_of (le_refl 1)) (by omega)
          have hpowq := evalOk_pPow2 ha hQLen (by omega)
          have hszb : Nat.size (if st.1.getD a false then 1 else 0) ≤ 1 := size_ite_bit_le
          have hmulq := evalOk_pMul_sz ha hBitA hpowq hszb (by rw [size_two_pow]) (by omega)
          have hqb : EvalOk B (pAdd sQBits (pMul (pBitAt sVBits sA) (pPow2 sQLen))) orc arg
              (bitsVal (st.2 ++ [st.1.getD a false])) := by
            rw [bitsVal_append_singleton]
            have h1 : Nat.size (bitsVal st.2) ≤ s := le_trans (sz_bitsVal _) (by omega)
            have h2 : Nat.size ((if st.1.getD a false then 1 else 0) * 2 ^ st.2.length) ≤ s + 2 := by
              have := size_mul_le (if st.1.getD a false then 1 else 0) (2 ^ st.2.length)
              rw [size_two_pow] at this; omega
            exact evalOk_pAdd_sz ha hQBits hmulq h1 h2 (by omega)
          have hszq : Nat.size (Nat.pair (st.2.length + 1)
              (bitsVal (st.2 ++ [st.1.getD a false]))) ≤ 2 * (s + 1) :=
            sz_pair2 (M := s + 1) (le_trans (nat_size_le_self _) (by omega))
              (le_trans (sz_bitsVal _) (by simp; omega)) (le_refl _)
          have hszf := size_packFlatSt_le (s := s + 1)
            (st.1, st.2 ++ [st.1.getD a false]) (by dsimp; omega) (by simp; omega)
          have hnl : (st.2 ++ [st.1.getD a false]).length = st.2.length + 1 := by simp
          simpa [packFlatSt, hnl] using evalOk_pair ha hVPair (evalOk_pair ha hql1 hqb (by omega))
            (by simpa [packFlatSt, hnl] using le_trans hszf (by omega))
        · have hst7 : stepInst A m W x st inst = st := by
            unfold stepInst; simp [show inst % 9 = 7 from hop7, W, a, hav]
          rw [hst7]; exact hSt
      · have hop8 : op = 8 := by have := Nat.mod_lt inst (by omega : 0 < 9); omega
        have hst8 : stepInst A m W x st inst = (st.1 ++ [A st.2], []) := by
          unfold stepInst; simp [show inst % 9 = 8 from hop8]
        rw [hst8]
        exact stepInst_pushVal_ok (qVal := []) hv (Nat.zero_lt_succ s) (by omega) ha hVLen hVBits (.const 0)
          (by simpa [bitsVal, Nat.pair] using evalOk_const0 orc arg ha) _ (A st.2)
          (stepInstOracleCall_spec hA st hq hB ha hS hQLen hQBits)

/-- Loop step for `evalInstCodeProg`: expects
`Nat.pair idx (Nat.pair (Nat.pair (Nat.pair m s) xBits) (Nat.pair rem stPacked))`. -/
private def evalInstLoopStepProg (pO : SpaceProg) (cO kO : Nat) : SpaceProg :=
  let cfg := SpaceProg.comp .fst .snd
  let mP := SpaceProg.comp .fst (.comp .fst cfg)
  let sP := SpaceProg.comp .snd (.comp .fst cfg)
  let remP := SpaceProg.comp .fst (.comp .snd .snd)
  let stP := SpaceProg.comp .snd (.comp .snd .snd)
  let wP := pAdd (pAdd mP sP) (.const 1)
  let baseP := pMul (pMul (.const 9) wP) wP
  let instP := pMod remP baseP
  let rem' := pDiv remP baseP
  let st' := SpaceProg.comp (stepInstProg pO cO kO) (.pair cfg (.pair instP stP))
  .pair cfg (.pair rem' st')

/-- `SpaceProg` evaluating `evalInstCode A m s code (finToBits m ⟨xBits, _⟩)`: expects
`arg = Nat.pair (Nat.pair m s) (Nat.pair xBits code)` and outputs `0` or `1`. -/
def evalInstCodeProg (pO : SpaceProg) (cO kO : Nat) : SpaceProg :=
  let mP := SpaceProg.comp .fst .fst
  let sP := SpaceProg.comp .snd .fst
  let xP := SpaceProg.comp .fst .snd
  let cP := SpaceProg.comp .snd .snd
  let s1 := pAdd sP (.const 1)
  let initSt := SpaceProg.pair (.pair (.pair mP sP) xP) (.pair (pDiv cP s1) (.const 0))
  let finLoop := SpaceProg.comp (.loop (evalInstLoopStepProg pO cO kO)) (.pair sP initSt)
  let finSt := SpaceProg.comp .snd (.comp .snd finLoop)
  let finVLen := SpaceProg.comp .fst (.comp .fst finSt)
  let finVBits := SpaceProg.comp .snd (.comp .fst finSt)
  let outIdx := pMod cP s1
  .cond (pLt outIdx finVLen) (pBitAt finVBits outIdx) (.const 0)

/-- Arithmetic bit-width bound for `instCodeBound m s`. -/
theorem size_instCodeBound_le (m s : Nat) :
    Nat.size (instCodeBound m s) ≤ (s + 1) * (2 * Nat.size (m + s + 1) + 6) + 2 := by
  unfold instCodeBound instBase
  have h9 : Nat.size 9 = 4 := by decide
  have hb1 := size_mul_le (9 * (m + s + 1)) (m + s + 1)
  have hb2 := size_mul_le 9 (m + s + 1)
  have hbp := size_pow_le (9 * (m + s + 1) * (m + s + 1)) s
  have hmul := size_mul_le (s + 1) ((9 * (m + s + 1) * (m + s + 1)) ^ s)
  have hs1 : Nat.size (s + 1) ≤ Nat.size (m + s + 1) := Nat.size_le_size (by omega)
  have hmul_le : s * Nat.size (9 * (m + s + 1) * (m + s + 1)) ≤
      s * (2 * Nat.size (m + s + 1) + 4) := Nat.mul_le_mul_left s (by omega)
  have hexp : (s + 1) * (2 * Nat.size (m + s + 1) + 6) =
      s * (2 * Nat.size (m + s + 1) + 4) + 2 * s + 2 * Nat.size (m + s + 1) + 6 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add]
    omega
  omega

private theorem evalInstLoopStep_ok {A : Oracle} {pO : SpaceProg} {cO kO B m s xBits Csz BO K0 : Nat}
    (hA : DecidesInSpace pO (fun n => cO * (n + 1) ^ kO + cO) (fun w => A w = true))
    (orc : BitOracle) (x : Fin m → Bool) (hx : xBits = bitsVal (List.ofFn x))
    (hB_step : 32 * (cO * (s + 1) ^ kO + cO) +
      64 * (m + s + Nat.size cO + Nat.size kO + kO * Nat.size (s + 1) + 16) ≤ B)
    (hB_lin : 32 * BO + 64 * (m + Csz + K0 + 14) ≤ B)
    (hs_le_C : s ≤ Csz) (hsz_cfg : Nat.size (Nat.pair (Nat.pair m s) xBits) ≤ 4 * (m + s))
    (recSt : Nat → Nat × (List Bool × Word))
    (hrec_step : ∀ k, recSt (k + 1) =
      ((recSt k).1 / instBase m s, stepInst A m (m + s + 1) x (recSt k).2 ((recSt k).1 % instBase m s)))
    (hrec_inv : ∀ k, Nat.size (recSt k).1 ≤ Csz ∧ (recSt k).2.1.length ≤ k ∧ (recSt k).2.2.length ≤ k)
    (k : Nat) (hk : k < s) :
    let cfgVal := Nat.pair (Nat.pair m s) xBits
    let seq := fun j => Nat.pair cfgVal (Nat.pair (recSt j).1 (packFlatSt (recSt j).2))
    Nat.size (Nat.pair k (seq k)) ≤ B ∧
    EvalOk B (evalInstLoopStepProg pO cO kO) orc (Nat.pair k (seq k)) (seq (k + 1)) := by
  intro cfgVal seq
  have hseq_sz : ∀ j ≤ s, Nat.size (seq j) ≤ 16 * (m + Csz + 4) := by
    intro j hj
    rcases hrec_inv j with ⟨hr, hv, hq⟩
    have h2 : Nat.size (packFlatSt (recSt j).2) ≤ 4 * s := size_packFlatSt_le _ (by omega) (by omega)
    have h3 := size_pair_le (recSt j).1 (packFlatSt (recSt j).2)
    have h4 := size_pair_le cfgVal (Nat.pair (recSt j).1 (packFlatSt (recSt j).2))
    dsimp only [seq, cfgVal] at *; omega
  have hsk := hseq_sz k (le_of_lt hk)
  have hargk : Nat.size (Nat.pair k (seq k)) ≤ B := by
    have := size_pair_le k (seq k); have := nat_size_le_self k; omega
  refine ⟨hargk, ?_⟩
  rcases hrec_inv k with ⟨hr, hv, hq⟩
  set argk := Nat.pair k (seq k)
  have h1B : 1 ≤ B := by omega
  have hsk_e : EvalOk B .snd orc argk (seq k) := evalOk_snd_pair hargk
  have hcfg_e : EvalOk B (.comp .fst .snd) orc argk cfgVal := evalOk_projFst hargk hsk_e
  have hrs_e : EvalOk B (.comp .snd .snd) orc argk
      (Nat.pair (recSt k).1 (packFlatSt (recSt k).2)) := evalOk_projSnd hargk hsk_e
  have hms_k : EvalOk B (.comp .fst (.comp .fst .snd)) orc argk (Nat.pair m s) :=
    evalOk_projFst hargk hcfg_e
  have hM_k : EvalOk B (.comp .fst (.comp .fst (.comp .fst .snd))) orc argk m :=
    evalOk_projFst hargk hms_k
  have hS_k : EvalOk B (.comp .snd (.comp .fst (.comp .fst .snd))) orc argk s :=
    evalOk_projSnd hargk hms_k
  have hrem_e : EvalOk B (.comp .fst (.comp .snd .snd)) orc argk (recSt k).1 :=
    evalOk_projFst hargk hrs_e
  have hst_e : EvalOk B (.comp .snd (.comp .snd .snd)) orc argk (packFlatSt (recSt k).2) :=
    evalOk_projSnd hargk hrs_e
  have hW_sz : Nat.size (m + s + 1) ≤ m + s + 1 := nat_size_le_self _
  have hW_k : EvalOk B (pAdd (pAdd (.comp .fst (.comp .fst (.comp .fst .snd)))
      (.comp .snd (.comp .fst (.comp .fst .snd)))) (.const 1)) orc argk (m + s + 1) :=
    evalOk_pAdd_sz hargk (evalOk_pAdd_sz hargk hM_k hS_k (nat_size_le_self m) (nat_size_le_self s) (by omega))
      (evalOk_const1 orc argk hargk h1B) (nat_size_le_self (m + s)) (sz1_le_of (le_refl 1)) (by omega)
  have h9sz : Nat.size 9 = 4 := by decide
  have h9W_sz : Nat.size (9 * (m + s + 1)) ≤ Nat.size (m + s + 1) + 4 := by
    have := size_mul_le 9 (m + s + 1); omega
  have hB_sz : Nat.size (instBase m s) ≤ 2 * Nat.size (m + s + 1) + 4 := by
    unfold instBase; have := size_mul_le (9 * (m + s + 1)) (m + s + 1); omega
  have h9W_e := evalOk_pMul_sz hargk (evalOk_const_le' orc argk 9 hargk (by omega)) hW_k
    (nat_size_le_self 9) (nat_size_le_self _) (by omega)
  have hBase_e := evalOk_pMul_sz hargk h9W_e hW_k h9W_sz (nat_size_le_self _)
    (by have := nat_size_le_self (m + s + 1); omega)
  have hB_sz' : Nat.size (9 * (m + s + 1) * (m + s + 1)) ≤ 2 * Nat.size (m + s + 1) + 4 := by
    simpa [instBase] using hB_sz
  have hinst_lt : (recSt k).1 % instBase m s < instBase m s :=
    Nat.mod_lt _ (by have := instBase_pos m s; omega)
  have hinst_e := evalOk_pMod_sz hargk hrem_e hBase_e hr hB_sz'
    (by have := nat_size_le_self (m + s + 1); omega)
  have hrem'_e := evalOk_pDiv_sz hargk hrem_e hBase_e hr hB_sz'
    (by have := nat_size_le_self (m + s + 1); omega)
  have hsz_ist : Nat.size (Nat.pair ((recSt k).1 % instBase m s) (packFlatSt (recSt k).2)) ≤
      8 * (m + s + 4) := by
    have h1 : Nat.size ((recSt k).1 % instBase m s) ≤ 2 * (m + s + 1) + 4 :=
      le_trans (Nat.size_le_size (le_of_lt hinst_lt)) (by have := nat_size_le_self (m + s + 1); omega)
    have h2 := size_packFlatSt_le (s := s) (recSt k).2 (by omega) (by omega)
    have := size_pair_le ((recSt k).1 % instBase m s) (packFlatSt (recSt k).2); omega
  have hstep_arg := evalOk_pair hargk hcfg_e (evalOk_pair hargk hinst_e hst_e (by
    simpa [instBase] using (by omega :
      Nat.size (Nat.pair ((recSt k).1 % instBase m s) (packFlatSt (recSt k).2)) ≤ B)))
    (by have := size_pair_le cfgVal (Nat.pair ((recSt k).1 % instBase m s) (packFlatSt (recSt k).2))
        dsimp only [cfgVal] at this ⊢
        simpa [instBase] using (by omega : Nat.size (Nat.pair (Nat.pair (Nat.pair m s) xBits)
          (Nat.pair ((recSt k).1 % instBase m s) (packFlatSt (recSt k).2))) ≤ B))
  have hstep_ok := evalOk_comp hargk hstep_arg
    (stepInstProg_spec hA orc x hx (recSt k).2 (by omega) (by omega) hinst_lt hB_step)
  have hsz_s1 := hseq_sz (k + 1) (by omega)
  have hsz_p1 : Nat.size (Nat.pair (recSt (k + 1)).1 (packFlatSt (recSt (k + 1)).2)) ≤ B := by
    have := (size_unpair_le (seq (k + 1))).2
    dsimp only [seq] at this hsz_s1 ⊢
    rw [Nat.unpair_pair] at this; dsimp only at this; omega
  unfold evalInstLoopStepProg
  dsimp only [seq] at hsz_s1 ⊢
  rw [hrec_step k] at hsz_p1 hsz_s1 ⊢
  exact evalOk_pair hargk hcfg_e (evalOk_pair hargk hrem'_e hstep_ok hsz_p1) (by omega)

/-- Correctness and space bound of `evalInstCodeProg pO cO kO`. -/
theorem evalInstCodeProg_spec {A : Oracle} {pO : SpaceProg} {cO kO B m s xBits code : Nat}
    (hA : DecidesInSpace pO (fun n => cO * (n + 1) ^ kO + cO) (fun w => A w = true))
    (orc : BitOracle) (x : Fin m → Bool) (hx : xBits = bitsVal (List.ofFn x))
    (hcode : code < instCodeBound m s)
    (hB : 32 * (cO * (s + 1) ^ kO + cO) +
      64 * (m + (s + 1) * (2 * Nat.size (m + s + 1) + 6) + Nat.size cO + Nat.size kO +
        kO * Nat.size (s + 1) + 16) ≤ B) :
    EvalOk B (evalInstCodeProg pO cO kO) orc
      (Nat.pair (Nat.pair m s) (Nat.pair xBits code))
      (if evalInstCode A m s code x then 1 else 0) := by
  have hsz_code0 : Nat.size code ≤ (s + 1) * (2 * Nat.size (m + s + 1) + 6) + 2 :=
    le_trans (Nat.size_le_size (le_of_lt hcode)) (size_instCodeBound_le m s)
  have hs_le_C0 : s ≤ (s + 1) * (2 * Nat.size (m + s + 1) + 6) := by
    have h1 := Nat.le_mul_of_pos_right (s + 1) (by omega : 0 < 2 * Nat.size (m + s + 1) + 6); omega
  obtain ⟨C0, hC0_eq⟩ : ∃ C0, C0 = (s + 1) * (2 * Nat.size (m + s + 1) + 6) := ⟨_, rfl⟩
  obtain ⟨BO, hBO_eq⟩ : ∃ BO, BO = cO * (s + 1) ^ kO + cO := ⟨_, rfl⟩
  obtain ⟨K0, hK0_eq⟩ : ∃ K0, K0 = Nat.size cO + Nat.size kO + kO * Nat.size (s + 1) := ⟨_, rfl⟩
  have hB' : 32 * BO + 64 * (m + C0 + K0 + 16) ≤ B := by
    simpa [hC0_eq, hBO_eq, hK0_eq, Nat.add_assoc] using hB
  rw [← hC0_eq] at hsz_code0 hs_le_C0
  have hB_step : 32 * (cO * (s + 1) ^ kO + cO) +
      64 * (m + s + Nat.size cO + Nat.size kO + kO * Nat.size (s + 1) + 16) ≤ B := by
    have h64 := Nat.mul_le_mul_left 64 (show m + s + K0 + 16 ≤ m + C0 + K0 + 16 by omega)
    simpa [hBO_eq, hK0_eq, Nat.add_assoc] using le_trans (Nat.add_le_add_left h64 _) hB'
  clear hB hC0_eq hBO_eq hK0_eq
  let Csz := C0 + 2
  have hsz_code : Nat.size code ≤ Csz := hsz_code0
  have hs_le_C : s ≤ Csz := by dsimp only [Csz]; omega
  have hB_lin : 32 * BO + 64 * (m + Csz + K0 + 14) ≤ B := by
    have hCsz_eq : m + Csz + K0 + 14 = m + C0 + K0 + 16 := by dsimp only [Csz]; omega
    rw [hCsz_eq]; exact hB'
  set arg := Nat.pair (Nat.pair m s) (Nat.pair xBits code)
  have hsz_x : Nat.size xBits ≤ m := by rw [hx]; simpa using sz_bitsVal (List.ofFn x)
  have hsz_ms : Nat.size (Nat.pair m s) ≤ 2 * (m + s) := sz_pair_self (le_refl _)
  have hsz_xc : Nat.size (Nat.pair xBits code) ≤ 2 * (m + Csz) :=
    sz_pair_of (sa := m) (sb := Csz) hsz_x hsz_code (le_refl _)
  have hsz_arg : Nat.size arg ≤ 4 * (m + Csz) :=
    sz_pair2 (M := 2 * (m + Csz)) (le_trans hsz_ms (by omega)) hsz_xc (by omega)
  have ha : Nat.size arg ≤ B := by omega
  have h1B : 1 ≤ B := by omega
  have hfst : EvalOk B .fst orc arg (Nat.pair m s) := evalOk_fst_pair ha
  have hsnd : EvalOk B .snd orc arg (Nat.pair xBits code) := evalOk_snd_pair ha
  have hM : EvalOk B (.comp .fst .fst) orc arg m := evalOk_projFst ha hfst
  have hS : EvalOk B (.comp .snd .fst) orc arg s := evalOk_projSnd ha hfst
  have hC : EvalOk B (.comp .snd .snd) orc arg code := evalOk_projSnd ha hsnd
  have hS1 := evalOk_pAdd_sz ha hS (evalOk_const1 orc arg ha h1B)
    (nat_size_le_self s) (sz1_le_of (le_refl 1)) (by omega)
  set cfgVal := Nat.pair (Nat.pair m s) xBits
  have hsz_cfg : Nat.size cfgVal ≤ 4 * (m + s) :=
    sz_pair2 (M := 2 * (m + s)) hsz_ms (le_trans hsz_x (by omega)) (by omega)
  let recSt : Nat → Nat × (List Bool × Word) := fun k =>
    Nat.rec (code / (s + 1), ([], []))
      (fun _ p => (p.1 / instBase m s, stepInst A m (m + s + 1) x p.2 (p.1 % instBase m s))) k
  have hrec_inv : ∀ k, (recSt k).1 ≤ code ∧
      (recSt k).2.1.length ≤ k ∧ (recSt k).2.2.length ≤ k := by
    intro k; induction k with
    | zero => exact ⟨Nat.div_le_self _ _, by simp [recSt], by simp [recSt]⟩
    | succ k ih =>
        have hlen := stepInst_len_le A m (m + s + 1) x (recSt k).2 ((recSt k).1 % instBase m s)
        exact ⟨le_trans (Nat.div_le_self _ _) ih.1, by dsimp [recSt] at *; omega,
          by dsimp [recSt] at *; omega⟩
  have hrec_eq : ∀ d k, evalInstLoop A m s x d (recSt k).1 (recSt k).2 = (recSt (k + d)).2 := by
    intro d; induction d with
    | zero => intro k; rfl
    | succ d ih =>
        intro k; simp only [evalInstLoop]
        simpa [recSt, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (k + 1)
  let seq : Nat → Nat := fun k => Nat.pair cfgVal (Nat.pair (recSt k).1 (packFlatSt (recSt k).2))
  have hseq_sz : ∀ k ≤ s, Nat.size (seq k) ≤ 16 * (m + Csz + 4) := by
    intro k hk; rcases hrec_inv k with ⟨hr, hv, hq⟩
    have h1 : Nat.size (recSt k).1 ≤ Csz := le_trans (Nat.size_le_size hr) hsz_code
    have h2 : Nat.size (packFlatSt (recSt k).2) ≤ 4 * s := size_packFlatSt_le _ (by omega) (by omega)
    have h3 := size_pair_le (recSt k).1 (packFlatSt (recSt k).2)
    have h4 := size_pair_le cfgVal (Nat.pair (recSt k).1 (packFlatSt (recSt k).2))
    dsimp only [seq]; omega
  have hloop_ok : EvalOk B (.loop (evalInstLoopStepProg pO cO kO)) orc
      (Nat.pair s (seq 0)) (seq s) := by
    apply evalOk_loop s seq
    · have := hseq_sz 0 (Nat.zero_le s); have := size_pair_le s (seq 0); have := nat_size_le_self s; omega
    · intro k hk; have := hseq_sz k hk; omega
    · intro k hk
      exact evalInstLoopStep_ok hA orc x hx hB_step hB_lin hs_le_C hsz_cfg recSt
        (fun _ => rfl) (fun j => ⟨le_trans (Nat.size_le_size (hrec_inv j).1) hsz_code,
          (hrec_inv j).2.1, (hrec_inv j).2.2⟩) k hk
  have hdiv_c := evalOk_pDiv_sz ha hC hS1 hsz_code (nat_size_le_self _) (by omega)
  have h00 : packFlatSt ([], []) = 0 := by simp [packFlatSt, bitsVal, Nat.pair]
  have hinit_ok : EvalOk B (.pair (.pair (.pair (.comp .fst .fst) (.comp .snd .fst)) (.comp .fst .snd))
      (.pair (pDiv (.comp .snd .snd) (pAdd (.comp .snd .fst) (.const 1))) (.const 0)))
      orc arg (seq 0) := by
    have h1 := evalOk_pair ha (evalOk_pair ha hM hS (by omega)) (evalOk_projFst ha hsnd)
      (by dsimp only [cfgVal] at hsz_cfg; omega)
    have h2 := evalOk_pair_sz ha hdiv_c (evalOk_const0 orc arg ha)
      (le_trans (Nat.size_le_size (Nat.div_le_self _ _)) hsz_code) (sz0_le 0) (by omega)
    have hsz0 := hseq_sz 0 (Nat.zero_le s)
    simpa [seq, recSt, h00, cfgVal] using
      evalOk_pair ha h1 h2 (by simpa [seq, recSt, h00, cfgVal] using (by omega : Nat.size (seq 0) ≤ B))
  have hfin_loop : EvalOk B (.comp (.loop (evalInstLoopStepProg pO cO kO))
      (.pair (.comp .snd .fst) _)) orc arg (seq s) :=
    evalOk_comp ha (evalOk_pair_sz ha hS hinit_ok (nat_size_le_self s) (hseq_sz 0 (Nat.zero_le s)) (by omega)) hloop_ok
  have hfin_st : EvalOk B (.comp .snd (.comp .snd _)) orc arg (packFlatSt (recSt s).2) :=
    evalOk_projSnd ha (evalOk_projSnd ha hfin_loop)
  have hfin_eq : evalInstLoop A m s x s (code / (s + 1)) ([], []) = (recSt s).2 := by
    simpa [recSt] using hrec_eq s 0
  have hfin_inv := hrec_inv s
  have hfin_vp := evalOk_projFst ha hfin_st
  have hfin_vlen : EvalOk B _ orc arg (recSt s).2.1.length := evalOk_projFst ha hfin_vp
  have hfin_vbits : EvalOk B _ orc arg (bitsVal (recSt s).2.1) := evalOk_projSnd ha hfin_vp
  have hout_e := evalOk_pMod_sz ha hC hS1 hsz_code (nat_size_le_self _) (by omega)
  have hmod_sz : Nat.size (code % (s + 1)) ≤ s + 1 :=
    le_trans (nat_size_le_self _) (le_of_lt (Nat.mod_lt code (Nat.succ_pos s)))
  have hlt_out := evalOk_pLt_sz ha hout_e hfin_vlen hmod_sz (le_trans (nat_size_le_self _) hfin_inv.2.1) (by omega)
  unfold evalInstCodeProg evalInstCode
  rw [hfin_eq]
  refine evalOk_cond_ite (code % (s + 1) < (recSt s).2.1.length) ha hlt_out (fun hout => ?_) (fun hout => ?_)
  · have hba := evalOk_pBitAt_sz ha hfin_vbits hout_e
      (le_trans (sz_bitsVal _) hfin_inv.2.1) hmod_sz (by omega)
    rw [bitsVal_bitAt] at hba
    simpa [hout] using hba
  · simpa [hout] using evalOk_const0 orc arg ha

/-- Inner loop step for `mcspSearchProg`: verifies bit `j` (`fst`) of `evalInstCode` against
`inBit (off + j)`, expecting `Nat.pair j (Nat.pair (Nat.pair (Nat.pair m s) (Nat.pair off code)) allEq)`. -/
private def mcspVerifyStepProg (pO : SpaceProg) (cO kO : Nat) : SpaceProg :=
  let jP := SpaceProg.fst
  let st := SpaceProg.snd
  let cfg := SpaceProg.comp .fst st
  let allEq := SpaceProg.comp .snd st
  let msP := SpaceProg.comp .fst cfg
  let offP := SpaceProg.comp .fst (.comp .snd cfg)
  let codeP := SpaceProg.comp .snd (.comp .snd cfg)
  let cBit := SpaceProg.comp (evalInstCodeProg pO cO kO) (.pair msP (.pair jP codeP))
  let tBit := SpaceProg.comp .inBit (pAdd offP jP)
  .cond allEq (.pair cfg (pEq cBit tBit)) st

/-- Outer loop step for `mcspSearchProg`: tests candidate circuit `code` (`fst`) across all
`2 ^ m` inputs, expecting `Nat.pair code (Nat.pair (Nat.pair (Nat.pair m s) off) found)`. -/
private def mcspSearchStepProg (pO : SpaceProg) (cO kO : Nat) : SpaceProg :=
  let codeP := SpaceProg.fst
  let st := SpaceProg.snd
  let cfg := SpaceProg.comp .fst st
  let found := SpaceProg.comp .snd st
  let msP := SpaceProg.comp .fst cfg
  let mP := SpaceProg.comp .fst msP
  let offP := SpaceProg.comp .snd cfg
  let innerInit := SpaceProg.pair (.pair msP (.pair offP codeP)) (.const 1)
  let innerRes := SpaceProg.comp .snd
    (.comp (.loop (mcspVerifyStepProg pO cO kO)) (.pair (pPow2 mP) innerInit))
  .cond found st (.pair cfg innerRes)

/-- `SpaceProg` deciding `HasOracleCircuit A m (decodeTT m T) s` on an active input word `w`
whose truth table `T` of length `2 ^ m` begins at offset `off`.
Expects `arg = Nat.pair (Nat.pair m s) off`. -/
def mcspSearchProg (pO : SpaceProg) (cO kO : Nat) : SpaceProg :=
  let msP := SpaceProg.fst
  let mP := SpaceProg.comp .fst msP
  let sP := SpaceProg.comp .snd msP
  let wP := pAdd (pAdd mP sP) (.const 1)
  let baseP := pMul (pMul (.const 9) wP) wP
  let boundP := pMul (pAdd sP (.const 1)) (pPow baseP sP)
  .comp .snd (.comp (.loop (mcspSearchStepProg pO cO kO)) (.pair boundP (.pair .id (.const 0))))

private theorem mcspVerifyStep_ok {A : Oracle} {pO : SpaceProg} {cO kO B m s off code M : Nat}
    (hA : DecidesInSpace pO (fun n => cO * (n + 1) ^ kO + cO) (fun w => A w = true))
    (w : Word) (hcode : code < instCodeBound m s)
    (hB_eval : 32 * (cO * (s + 1) ^ kO + cO) +
      64 * (m + (s + 1) * (2 * Nat.size (m + s + 1) + 6) + Nat.size cO + Nat.size kO +
        kO * Nat.size (s + 1) + 16) ≤ B)
    (hM_def : m + Nat.size off + Nat.size code + s + 6 ≤ M)
    (hMB : 128 * M ≤ B) (hsz_inCfg : Nat.size (Nat.pair (Nat.pair m s) (Nat.pair off code)) ≤ 4 * M)
    (j : Nat) (hj : j < 2 ^ m) :
    let inCfg := Nat.pair (Nat.pair m s) (Nat.pair off code)
    let okUpTo : Nat → Prop := fun k =>
      ∀ i (_ : i < k) (him : i < 2 ^ m),
        evalInstCode A m s code (finToBits m ⟨i, him⟩) = w.getD (off + i) false
    let innerSeq : Nat → Nat := fun k => Nat.pair inCfg (if okUpTo k then 1 else 0)
    Nat.size (Nat.pair j (innerSeq j)) ≤ B ∧
    EvalOk B (mcspVerifyStepProg pO cO kO) (wordOracle w) (Nat.pair j (innerSeq j)) (innerSeq (j + 1)) := by
  classical
  intro inCfg okUpTo innerSeq
  have hinner_sz : ∀ k ≤ 2 ^ m, Nat.size (innerSeq k) ≤ 8 * M := fun k _ =>
    sz_pair2 (M := 4 * M) hsz_inCfg (le_trans size_ite_bit_le (by omega)) (by omega)
  have hargj : Nat.size (Nat.pair j (innerSeq j)) ≤ B :=
    sz_pair2 (M := 8 * M) (le_trans (Nat.size_le.mpr hj) (by omega))
      (hinner_sz j (le_of_lt hj)) (by omega)
  refine ⟨hargj, ?_⟩
  set argj := Nat.pair j (innerSeq j)
  have h1B : 1 ≤ B := by omega
  have hj_e : EvalOk B .fst (wordOracle w) argj j := evalOk_fst_pair hargj
  have hstj_e : EvalOk B .snd (wordOracle w) argj (innerSeq j) := evalOk_snd_pair hargj
  have hic_e : EvalOk B (.comp .fst .snd) (wordOracle w) argj inCfg := evalOk_projFst hargj hstj_e
  have hae_e : EvalOk B (.comp .snd .snd) (wordOracle w) argj
      (if okUpTo j then 1 else 0) := evalOk_projSnd hargj hstj_e
  unfold mcspVerifyStepProg
  refine evalOk_cond_ite (okUpTo j) hargj hae_e (fun hok => ?_) (fun hok => ?_)
  · have hmsj : EvalOk B (.comp .fst (.comp .fst .snd)) (wordOracle w) argj (Nat.pair m s) :=
      evalOk_projFst hargj hic_e
    have hocj : EvalOk B (.comp .snd (.comp .fst .snd)) (wordOracle w) argj (Nat.pair off code) :=
      evalOk_projSnd hargj hic_e
    have hoffj := evalOk_projFst hargj hocj
    have hcodej := evalOk_projSnd hargj hocj
    have hj_bits : j = bitsVal (List.ofFn (finToBits m ⟨j, hj⟩)) := by
      simpa [bitsToFin] using congrArg Fin.val (bitsToFin_finToBits m ⟨j, hj⟩).symm
    have hj_sz : Nat.size j ≤ m := Nat.size_le.mpr hj
    have hsz_ms : Nat.size (Nat.pair m s) ≤ 2 * (m + s) := sz_pair_self (le_refl _)
    have hsz_jc : Nat.size (Nat.pair j code) ≤ 2 * (m + Nat.size code) :=
      sz_pair_of (sa := m) (sb := Nat.size code) hj_sz (le_refl _) (le_refl _)
    have hcBit := evalOk_comp hargj
      (evalOk_pair_sz hargj hmsj (evalOk_pair_sz hargj hj_e hcodej hj_sz (le_refl _) (by omega))
        hsz_ms hsz_jc (by omega))
      (evalInstCodeProg_spec hA (wordOracle w) (finToBits m ⟨j, hj⟩) hj_bits hcode hB_eval)
    have hpos_sz : Nat.size (off + j) ≤ B := by have := size_add_le off j; omega
    have hpos := evalOk_pAdd_sz hargj hoffj hj_e (le_refl _) hj_sz (by omega)
    have htBit := evalOk_comp hargj hpos (evalOk_inBit_word w (off + j) hpos_sz h1B)
    have heq_bit := evalOk_pEq_sz hargj hcBit htBit size_ite_bit_le size_ite_bit_le (by omega)
    have hiff_j : ((if evalInstCode A m s code (finToBits m ⟨j, hj⟩) then 1 else 0) ==
        (if w.getD (off + j) false then 1 else 0)) = true ↔ okUpTo (j + 1) := by
      constructor
      · intro heq i hi him
        by_cases hil : i < j
        · exact hok i hil him
        · have hieq : i = j := by omega
          subst hieq
          cases h1 : evalInstCode A m s code (finToBits m ⟨i, him⟩) <;>
            cases h2 : w.getD (off + i) false
          · rfl
          · rw [h1, h2] at heq; simp at heq
          · rw [h1, h2] at heq; simp at heq
          · rfl
      · intro h1; rw [h1 j (by omega) hj]; simp
    have hval_eq : (if ((if evalInstCode A m s code (finToBits m ⟨j, hj⟩) then 1 else 0) ==
        (if w.getD (off + j) false then 1 else 0)) then 1 else 0) =
        (if okUpTo (j + 1) then 1 else 0) :=
      ite_eq_ite_iff (by simpa [Bool.coe_true_iff_false] using hiff_j)
    rw [hval_eq] at heq_bit
    exact evalOk_pair hargj hic_e heq_bit (by have := hinner_sz (j + 1) (by omega); exact this.trans (by omega))
  · have hnok : ¬ okUpTo (j + 1) := fun h1 => hok fun i hi him => h1 i (by omega) him
    have heq : innerSeq (j + 1) = innerSeq j := by simp [innerSeq, hok, hnok]
    rw [heq]; exact hstj_e

/-- Correctness and space bound of `mcspSearchProg pO cO kO`: returns `1` iff the `2 ^ m`-bit
slice of `w` starting at `off` has an `A`-oracle circuit of size `≤ s`. -/
theorem mcspSearchProg_spec {A : Oracle} {pO : SpaceProg} {cO kO B m s off : Nat}
    (hA : DecidesInSpace pO (fun n => cO * (n + 1) ^ kO + cO) (fun w => A w = true))
    (w : Word)
    (hB : 32 * (cO * (s + 1) ^ kO + cO) +
      128 * (m + Nat.size off + (s + 1) * (2 * Nat.size (m + s + 1) + 6) +
        Nat.size cO + Nat.size kO + kO * Nat.size (s + 1) + 16) ≤ B) :
    EvalOk B (mcspSearchProg pO cO kO) (wordOracle w) (Nat.pair (Nat.pair m s) off)
      (if HasOracleCircuit A m (decodeTT m ((w.drop off).take (2 ^ m))) s then 1 else 0) := by
  classical
  set T := (w.drop off).take (2 ^ m)
  set arg := Nat.pair (Nat.pair m s) off
  have hBnd_sz0 : Nat.size (instCodeBound m s) ≤ (s + 1) * (2 * Nat.size (m + s + 1) + 6) + 2 :=
    size_instCodeBound_le m s
  have hs_le_C0 : s ≤ (s + 1) * (2 * Nat.size (m + s + 1) + 6) + 2 := by
    have := Nat.le_mul_of_pos_right (s + 1) (by omega : 0 < 2 * Nat.size (m + s + 1) + 6); omega
  have hBase_sz : Nat.size (instBase m s) ≤ 2 * Nat.size (m + s + 1) + 4 := by
    unfold instBase; have : Nat.size 9 = 4 := by decide
    have := size_mul_le 9 (m + s + 1); have := size_mul_le (9 * (m + s + 1)) (m + s + 1); omega
  have hPow_sz0 : Nat.size ((instBase m s) ^ s) ≤ (s + 1) * (2 * Nat.size (m + s + 1) + 6) + 2 := by
    have h1 := size_pow_le (instBase m s) s
    have h2 := Nat.mul_le_mul_left s hBase_sz
    have hexp := Nat.mul_le_mul (show s ≤ s + 1 by omega)
      (show 2 * Nat.size (m + s + 1) + 4 ≤ 2 * Nat.size (m + s + 1) + 6 by omega)
    omega
  have hBnd_s_le0 : Nat.size (instCodeBound m s) + s ≤ (s + 1) * (2 * Nat.size (m + s + 1) + 6) := by
    unfold instCodeBound
    have := size_mul_le (s + 1) ((instBase m s) ^ s); have := nat_size_le_self (s + 1)
    have := size_pow_le (instBase m s) s; have := Nat.mul_le_mul_left s hBase_sz
    have hexp : s * (2 * Nat.size (m + s + 1) + 4) + 2 * s + 2 ≤
        (s + 1) * (2 * Nat.size (m + s + 1) + 6) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add s (2 * Nat.size (m + s + 1)) 6,
        Nat.mul_add s (2 * Nat.size (m + s + 1)) 4]; omega
    omega
  obtain ⟨C0, hC0_eq⟩ : ∃ C0, C0 = (s + 1) * (2 * Nat.size (m + s + 1) + 6) := ⟨_, rfl⟩
  obtain ⟨BO, hBO_eq⟩ : ∃ BO, BO = cO * (s + 1) ^ kO + cO := ⟨_, rfl⟩
  obtain ⟨K0, hK0_eq⟩ : ∃ K0, K0 = Nat.size cO + Nat.size kO + kO * Nat.size (s + 1) := ⟨_, rfl⟩
  have hB' : 32 * BO + 128 * (m + Nat.size off + C0 + K0 + 16) ≤ B := by
    simpa [hC0_eq, hBO_eq, hK0_eq, Nat.add_assoc] using hB
  rw [← hC0_eq] at hBnd_sz0 hs_le_C0 hPow_sz0 hBnd_s_le0
  have hB_eval : 32 * (cO * (s + 1) ^ kO + cO) +
      64 * (m + (s + 1) * (2 * Nat.size (m + s + 1) + 6) + Nat.size cO + Nat.size kO +
        kO * Nat.size (s + 1) + 16) ≤ B := by
    have hmul := Nat.mul_le_mul (by decide : 64 ≤ 128)
      (show m + C0 + K0 + 16 ≤ m + Nat.size off + C0 + K0 + 16 by omega)
    simpa [hC0_eq, hBO_eq, hK0_eq, Nat.add_assoc] using le_trans (Nat.add_le_add_left hmul _) hB'
  clear hB hC0_eq hBO_eq hK0_eq
  let Csz := C0 + 2
  let M := m + Nat.size off + Csz + 4
  have hB_lin : 128 * M ≤ B := by
    have h128 : 128 * (m + Nat.size off + (C0 + 2) + 4) ≤ 128 * (m + Nat.size off + C0 + K0 + 16) :=
      Nat.mul_le_mul_left 128 (by omega)
    exact le_trans (le_trans h128 (Nat.le_add_left _ _)) hB'
  have hBnd_sz : Nat.size (instCodeBound m s) ≤ Csz := hBnd_sz0
  have hs_le_C : s ≤ Csz := hs_le_C0
  have hsz_ms : Nat.size (Nat.pair m s) ≤ 2 * (m + s) := sz_pair_self (le_refl _)
  have hsz_arg : Nat.size arg ≤ 4 * M :=
    sz_pair2 (M := 2 * M) (le_trans hsz_ms (by dsimp only [M]; omega)) (by dsimp only [M]; omega) (by omega)
  have ha : Nat.size arg ≤ B := by omega
  have h1B : 1 ≤ B := by omega
  have hT_get : ∀ j (hj : j < 2 ^ m), w.getD (off + j) false = decodeTT m T (finToBits m ⟨j, hj⟩) := by
    intro j hj; unfold decodeTT; rw [bitsToFin_finToBits]
    simp only [T, List.getD_eq_getElem?_getD, List.getElem?_take, hj, ↓reduceIte, List.getElem?_drop]
  have hMatch_iff : ∀ code : Nat,
      (∀ j (hj : j < 2 ^ m),
        evalInstCode A m s code (finToBits m ⟨j, hj⟩) = w.getD (off + j) false) ↔
      (∀ x : Fin m → Bool, evalInstCode A m s code x = decodeTT m T x) := by
    intro code; constructor
    · intro h x
      have hx := h (bitsToFin m x).val (bitsToFin m x).isLt
      rwa [hT_get (bitsToFin m x).val (bitsToFin m x).isLt, finToBits_bitsToFin] at hx
    · intro h j hj; rw [hT_get j hj]; exact h (finToBits m ⟨j, hj⟩)
  let matchesCode : Nat → Prop := fun code =>
    ∀ j (hj : j < 2 ^ m), evalInstCode A m s code (finToBits m ⟨j, hj⟩) = w.getD (off + j) false
  let foundUpTo : Nat → Prop := fun k => ∃ c < k, matchesCode c
  let outerSeq : Nat → Nat := fun k => Nat.pair arg (if foundUpTo k then 1 else 0)
  have houter_sz : ∀ k ≤ instCodeBound m s, Nat.size (outerSeq k) ≤ 8 * M := fun k _ =>
    sz_pair2 (M := 4 * M) hsz_arg (le_trans size_ite_bit_le (by dsimp only [M]; omega)) (by omega)
  have houter_loop : EvalOk B (.loop (mcspSearchStepProg pO cO kO)) (wordOracle w)
      (Nat.pair (instCodeBound m s) (outerSeq 0)) (outerSeq (instCodeBound m s)) := by
    apply evalOk_loop (instCodeBound m s) outerSeq
    · exact sz_pair2 (M := 8 * M) (le_trans hBnd_sz (by dsimp only [M]; omega))
        (houter_sz 0 (Nat.zero_le _)) (by omega)
    · intro k hk; exact (houter_sz k hk).trans (by omega)
    · intro code hcode
      have hsz_code : Nat.size code ≤ Csz := le_trans (Nat.size_le_size (le_of_lt hcode)) hBnd_sz
      have harg_c : Nat.size (Nat.pair code (outerSeq code)) ≤ B :=
        sz_pair2 (M := 8 * M) (le_trans hsz_code (by dsimp only [M]; omega))
          (houter_sz code (le_of_lt hcode)) (by omega)
      refine ⟨harg_c, ?_⟩
      set argc := Nat.pair code (outerSeq code)
      have hcode_e : EvalOk B .fst (wordOracle w) argc code := evalOk_fst_pair harg_c
      have hst_e : EvalOk B .snd (wordOracle w) argc (outerSeq code) := evalOk_snd_pair harg_c
      have hcfg_e : EvalOk B (.comp .fst .snd) (wordOracle w) argc arg := evalOk_projFst harg_c hst_e
      have hfound_e : EvalOk B (.comp .snd .snd) (wordOracle w) argc
          (if foundUpTo code then 1 else 0) := evalOk_projSnd harg_c hst_e
      unfold mcspSearchStepProg
      refine evalOk_cond_ite (foundUpTo code) harg_c hfound_e (fun hf => ?_) (fun hf => ?_)
      · have hf1 : foundUpTo (code + 1) := by rcases hf with ⟨c, hc, hm⟩; exact ⟨c, by omega, hm⟩
        have heq : outerSeq (code + 1) = outerSeq code := by simp [outerSeq, hf, hf1]
        rw [heq]; exact hst_e
      · have hms_e := evalOk_projFst harg_c hcfg_e
        have hM_e := evalOk_projFst harg_c hms_e
        have hoff_e := evalOk_projSnd harg_c hcfg_e
        set inCfg := Nat.pair (Nat.pair m s) (Nat.pair off code)
        have hsz_oc : Nat.size (Nat.pair off code) ≤ 2 * (Nat.size off + Csz) :=
          sz_pair_of (sa := Nat.size off) (sb := Csz) (le_refl _) hsz_code (le_refl _)
        have hsz_inCfg : Nat.size inCfg ≤ 4 * M :=
          sz_pair2 (M := 2 * M) (le_trans hsz_ms (by dsimp only [M]; omega))
            (le_trans hsz_oc (by dsimp only [M]; omega)) (by omega)
        let okUpTo : Nat → Prop := fun k =>
          ∀ j (hj : j < k) (hjm : j < 2 ^ m),
            evalInstCode A m s code (finToBits m ⟨j, hjm⟩) = w.getD (off + j) false
        let innerSeq : Nat → Nat := fun k => Nat.pair inCfg (if okUpTo k then 1 else 0)
        have hinner_sz : ∀ k ≤ 2 ^ m, Nat.size (innerSeq k) ≤ 8 * M := fun k _ =>
          sz_pair2 (M := 4 * M) hsz_inCfg (le_trans size_ite_bit_le (by dsimp only [M]; omega)) (by omega)
        have hinner_loop : EvalOk B (.loop (mcspVerifyStepProg pO cO kO)) (wordOracle w)
            (Nat.pair (2 ^ m) (innerSeq 0)) (innerSeq (2 ^ m)) := by
          apply evalOk_loop (2 ^ m) innerSeq
          · exact sz_pair2 (M := 8 * M) (by rw [size_two_pow]; dsimp only [M]; omega)
              (hinner_sz 0 (Nat.zero_le _)) (by omega)
          · intro k hk; exact (hinner_sz k hk).trans (by omega)
          · intro j hj
            have hcs : Nat.size code + s ≤ C0 :=
              le_trans (Nat.add_le_add_right (Nat.size_le_size (le_of_lt hcode)) s) hBnd_s_le0
            exact mcspVerifyStep_ok hA w hcode hB_eval (by dsimp only [M, Csz]; omega)
              hB_lin hsz_inCfg j hj
        have hok0 : okUpTo 0 := fun _ h _ => absurd h (Nat.not_lt_zero _)
        have hin_init : EvalOk B (.pair (.pair (.comp .fst (.comp .fst .snd))
            (.pair (.comp .snd (.comp .fst .snd)) .fst)) (.const 1))
            (wordOracle w) argc (innerSeq 0) := by
          have hic := evalOk_pair_sz harg_c hms_e
            (evalOk_pair_sz harg_c hoff_e hcode_e (le_refl (Nat.size off)) hsz_code (by omega))
            hsz_ms hsz_oc (by omega)
          have hsz_i0 : Nat.size (Nat.pair inCfg 1) ≤ B := by
            have := hinner_sz 0 (Nat.zero_le _); dsimp only [innerSeq] at this
            simp only [hok0, ↓reduceIte] at this; omega
          simpa [innerSeq, hok0] using evalOk_pair harg_c hic (evalOk_const1 (wordOracle w) argc harg_c h1B) hsz_i0
        have hpow2m := evalOk_pPow2 harg_c hM_e (by dsimp only [M] at *; omega)
        have hinner_res := evalOk_projSnd harg_c (evalOk_comp harg_c (evalOk_pair_sz harg_c hpow2m hin_init
          (by rw [size_two_pow]) (hinner_sz 0 (Nat.zero_le _)) (by dsimp only [M]; omega))
          hinner_loop)
        have hf1_iff : okUpTo (2 ^ m) ↔ foundUpTo (code + 1) := by
          constructor
          · intro hok; exact ⟨code, by omega, fun j hj => hok j hj hj⟩
          · rintro ⟨c, hc, hmc⟩ j hj _
            have hceq : c = code := by by_contra hne; exact hf ⟨c, by omega, hmc⟩
            subst hceq; exact hmc j hj
        rw [ite_eq_ite_iff hf1_iff] at hinner_res
        exact evalOk_pair harg_c hcfg_e hinner_res
          ((houter_sz (code + 1) (by omega)).trans (by omega))
  have hf0 : ¬ foundUpTo 0 := by rintro ⟨c, hc, _⟩; omega
  have hms_top : EvalOk B .fst (wordOracle w) arg (Nat.pair m s) := evalOk_fst_pair ha
  have hM_top := evalOk_projFst ha hms_top
  have hS_top := evalOk_projSnd ha hms_top
  have hW_top := evalOk_pAdd_sz ha
    (evalOk_pAdd_sz ha hM_top hS_top (nat_size_le_self m) (nat_size_le_self s) (by omega))
    (evalOk_const1 (wordOracle w) arg ha h1B) (nat_size_le_self _) (sz1_le_of (le_refl 1)) (by omega)
  have h9W_sz : Nat.size (9 * (m + s + 1)) ≤ Nat.size (m + s + 1) + 4 := by
    have h9 : Nat.size 9 = 4 := by decide
    have := size_mul_le 9 (m + s + 1); omega
  have h9W_top := evalOk_pMul_sz ha (evalOk_const_le' (wordOracle w) arg 9 ha (by omega))
    hW_top (nat_size_le_self 9) (nat_size_le_self _) (by omega)
  have hBase_top := evalOk_pMul_sz ha h9W_top hW_top h9W_sz (nat_size_le_self _)
    (by have := nat_size_le_self (m + s + 1); omega)
  have hS1_top := evalOk_pAdd_sz ha hS_top (evalOk_const1 (wordOracle w) arg ha h1B)
    (nat_size_le_self s) (sz1_le_of (le_refl 1)) (by omega)
  have hPow_sz : Nat.size ((instBase m s) ^ s) ≤ Csz := hPow_sz0
  have hPow_top := evalOk_pPow ha hBase_top hS_top
    (sz_pair_of (sa := 2 * Nat.size (m + s + 1) + 4) (sb := s)
      (by simpa [instBase] using hBase_sz) (nat_size_le_self s)
      (by have := nat_size_le_self (m + s + 1); omega))
    (by simpa [instBase] using hPow_sz.trans (by omega))
  have hBound_top := evalOk_pMul ha hS1_top hPow_top
    (sz_pair_of (sa := s + 1) (sb := Csz) (nat_size_le_self _) (by simpa [instBase] using hPow_sz)
      (by have := nat_size_le_self (s + 1); omega))
    (by simpa [instCodeBound, instBase] using hBnd_sz.trans (by omega))
  have hinit_top : EvalOk B (.pair .id (.const 0)) (wordOracle w) arg (outerSeq 0) := by
    simpa [outerSeq, hf0] using evalOk_pair ha (evalOk_id _ arg ha) (evalOk_const0 (wordOracle w) arg ha)
      (by have := houter_sz 0 (Nat.zero_le _); dsimp only [outerSeq] at *; simp [hf0] at this; omega)
  have hfull := evalOk_comp ha (evalOk_pair ha hBound_top hinit_top (by
    have := houter_sz 0 (Nat.zero_le _)
    have hp := size_pair_le (instCodeBound m s) (outerSeq 0)
    simpa [instCodeBound, instBase] using (by dsimp only [M] at *; omega :
      Nat.size (Nat.pair (instCodeBound m s) (outerSeq 0)) ≤ B))) houter_loop
  have hfin_bit := evalOk_projSnd ha hfull
  have hfound_iff : foundUpTo (instCodeBound m s) ↔ HasOracleCircuit A m (decodeTT m T) s := by
    rw [hasOracleCircuit_iff_exists_instCode]
    exact ⟨fun ⟨c, hc, hmc⟩ => ⟨c, hc, (hMatch_iff c).mp hmc⟩,
      fun ⟨c, hc, hx⟩ => ⟨c, hc, (hMatch_iff c).mpr hx⟩⟩
  rw [ite_eq_ite_iff hfound_iff] at hfin_bit
  exact hfin_bit

/-- Characterization of `decodeMCSP w = some (m, T, s)` via `leadingOnesCount`. -/
private theorem decodeMCSP_eq_some_iff (w : Word) (m s : Nat) (T : Word) :
    decodeMCSP w = some (m, T, s) ↔
      m = leadingOnesCount w ∧ m < w.length ∧
      s = leadingOnesCount (w.drop (m + 1)) ∧ m + s + 2 ≤ w.length ∧
      w.length - (m + s + 2) = 2 ^ m ∧ T = w.drop (m + s + 2) := by
  unfold decodeMCSP
  by_cases hm : leadingOnesCount w < w.length
  · rw [(parseUnary_eq_leadingOnesCount w).1 hm]
    dsimp only
    have hdl : (w.drop (leadingOnesCount w + 1)).length = w.length - (leadingOnesCount w + 1) := by
      simp
    by_cases hs : leadingOnesCount (w.drop (leadingOnesCount w + 1)) <
        (w.drop (leadingOnesCount w + 1)).length
    · rw [(parseUnary_eq_leadingOnesCount (w.drop (leadingOnesCount w + 1))).1 hs]
      dsimp only
      rw [List.drop_drop]
      have hdrop_eq : w.drop (leadingOnesCount w + 1 +
          (leadingOnesCount (w.drop (leadingOnesCount w + 1)) + 1)) =
          w.drop (leadingOnesCount w + leadingOnesCount (w.drop (leadingOnesCount w + 1)) + 2) := by
        congr 1; omega
      rw [hdrop_eq]
      by_cases hpow : (w.drop (leadingOnesCount w +
          leadingOnesCount (w.drop (leadingOnesCount w + 1)) + 2)).length == 2 ^ leadingOnesCount w
      · simp only [hpow, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
        have hp_eq : w.length - (leadingOnesCount w +
            leadingOnesCount (w.drop (leadingOnesCount w + 1)) + 2) = 2 ^ leadingOnesCount w := by
          simpa [List.length_drop] using eq_of_beq hpow
        constructor
        · rintro ⟨rfl, rfl, rfl⟩
          exact ⟨rfl, hm, rfl, by omega, hp_eq, rfl⟩
        · rintro ⟨rfl, _, rfl, _, _, rfl⟩
          exact ⟨rfl, rfl, rfl⟩
      · simp only [hpow, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
        rintro ⟨rfl, _, rfl, _, hp, _⟩
        have : ((w.drop (leadingOnesCount w +
            leadingOnesCount (w.drop (leadingOnesCount w + 1)) + 2)).length ==
            2 ^ leadingOnesCount w) = true := by
          simp [List.length_drop, hp]
        exact hpow this
    · rw [(parseUnary_eq_leadingOnesCount (w.drop (leadingOnesCount w + 1))).2 (by omega)]
      simp only [reduceCtorEq, false_iff]
      rintro ⟨rfl, _, rfl, hle, _, _⟩
      omega
  · rw [(parseUnary_eq_leadingOnesCount w).2 (by omega)]
    simp only [reduceCtorEq, false_iff]
    rintro ⟨rfl, hlt, _⟩
    exact hm hlt

private theorem not_oracleMCSP_of_decode_ne {A : Oracle} {w : Word}
    (hbad : ∀ m' T' s', decodeMCSP w = some (m', T', s') → False) :
    ¬ OracleMCSP A w := by
  unfold OracleMCSP
  cases hd : decodeMCSP w with
  | none => simp
  | some triple =>
      rcases triple with ⟨m', T', s'⟩
      exact fun _ => hbad m' T' s' hd

/-- Reusable `SpaceProg` deciding `OracleMCSP A w` given `arg = Nat.pair maxM threshold` on active
input `w`, short-circuiting to `1` whenever the parsed circuit budget `s ≥ threshold`. -/
def mcspBoundedDeciderProg (pO : SpaceProg) (cO kO : Nat) : SpaceProg :=
  let maxMP := SpaceProg.fst
  let thP := SpaceProg.snd
  let mP := SpaceProg.comp leadingOnesProg (.const 0)
  let sP := SpaceProg.comp leadingOnesFromProg (pAdd mP (.const 1))
  let offP := pAdd (pAdd mP sP) (.const 2)
  .cond (pLt mP .inLen)
    (.cond (pAnd (pLe offP .inLen) (pLt mP maxMP))
      (.cond (pEq (pSub .inLen offP) (pPow2 mP))
        (.cond (pLe thP sP)
          (.const 1)
          (.comp (mcspSearchProg pO cO kO) (.pair (.pair mP sP) offP)))
        (.const 0))
      (.const 0))
    (.const 0)

/-- Correctness and space bound of `mcspBoundedDeciderProg pO cO kO`. -/
theorem mcspBoundedDeciderProg_spec {A : Oracle} {pO : SpaceProg} {cO kO B maxM th : Nat}
    (hA : DecidesInSpace pO (fun n => cO * (n + 1) ^ kO + cO) (fun w => A w = true))
    (w : Word) (hmax : Nat.size w.length ≤ maxM)
    (hth : ∀ m T s, decodeMCSP w = some (m, T, s) → th ≤ s →
      HasOracleCircuit A m (decodeTT m T) s)
    (hB : 32 * (cO * (th + 1) ^ kO + cO) +
      128 * (maxM + Nat.size w.length + (th + 1) * (2 * Nat.size (maxM + th + 1) + 6) +
        Nat.size cO + Nat.size kO + kO * Nat.size (th + 1) + 32) ≤ B) :
    ∃ v : Nat, EvalOk B (mcspBoundedDeciderProg pO cO kO) (wordOracle w) (Nat.pair maxM th) v ∧
      (v ≠ 0 ↔ OracleMCSP A w) := by
  classical
  suffices h : EvalOk B (mcspBoundedDeciderProg pO cO kO) (wordOracle w) (Nat.pair maxM th)
      (if OracleMCSP A w then 1 else 0) by
    exact ⟨_, h, by by_cases ho : OracleMCSP A w <;> simp [ho]⟩
  have hth_le_C0 : th ≤ (th + 1) * (2 * Nat.size (maxM + th + 1) + 6) := by
    have := Nat.le_mul_of_pos_right (th + 1) (by omega : 0 < 2 * Nat.size (maxM + th + 1) + 6); omega
  obtain ⟨C0, hC0_eq⟩ : ∃ C0, C0 = (th + 1) * (2 * Nat.size (maxM + th + 1) + 6) := ⟨_, rfl⟩
  obtain ⟨BO, hBO_eq⟩ : ∃ BO, BO = cO * (th + 1) ^ kO + cO := ⟨_, rfl⟩
  obtain ⟨K0, hK0_eq⟩ : ∃ K0, K0 = Nat.size cO + Nat.size kO + kO * Nat.size (th + 1) := ⟨_, rfl⟩
  have hB' : 32 * BO + 128 * (maxM + Nat.size w.length + C0 + K0 + 32) ≤ B := by
    simpa [hC0_eq, hBO_eq, hK0_eq, Nat.add_assoc] using hB
  rw [← hC0_eq] at hth_le_C0
  have hB_simp : 128 * (maxM + Nat.size w.length + th + 32) ≤ B :=
    le_trans (Nat.mul_le_mul_left 128 (by omega)) (le_trans (Nat.le_add_left _ _) hB')
  clear hB
  set arg := Nat.pair maxM th
  have hsz_arg : Nat.size arg ≤ 2 * (maxM + th) := sz_pair_self (le_refl _)
  have ha : Nat.size arg ≤ B := by omega
  have h1B : 1 ≤ B := by omega
  have hmaxM_e : EvalOk B .fst (wordOracle w) arg maxM := evalOk_fst_pair ha
  have hth_e : EvalOk B .snd (wordOracle w) arg th := evalOk_snd_pair ha
  have hlen_e : EvalOk B .inLen (wordOracle w) arg w.length :=
    evalOk_inLen (wordOracle w) arg ha (by simp [wordOracle]; omega)
  let m := leadingOnesCount w
  have hm_le : m ≤ w.length := leadingOnesCount_le_length w
  have hsz_m : Nat.size m ≤ Nat.size w.length := Nat.size_le_size hm_le
  have hm_e : EvalOk B (.comp leadingOnesProg (.const 0)) (wordOracle w) arg m :=
    evalOk_comp ha (evalOk_const0 (wordOracle w) arg ha) (leadingOnesProg_spec w (by omega))
  have hlt_ml := evalOk_pLt_sz ha hm_e hlen_e hsz_m (le_refl _) (by omega)
  unfold mcspBoundedDeciderProg
  refine evalOk_cond_ite (m < w.length) ha hlt_ml (fun hm => ?_) (fun hm => ?_)
  · have hm1_e := evalOk_pAdd_sz ha hm_e (evalOk_const1 (wordOracle w) arg ha h1B)
      hsz_m (sz1_le_of (le_refl 1)) (by omega)
    let s := leadingOnesCount (w.drop (m + 1))
    have hs_le_drop : s ≤ (w.drop (m + 1)).length := leadingOnesCount_le_length _
    have hms_le : m + 1 + s ≤ w.length := by simp at hs_le_drop; omega
    have hsz_s : Nat.size s ≤ Nat.size w.length := Nat.size_le_size (by omega)
    have hs_e : EvalOk B (.comp leadingOnesFromProg (pAdd (.comp leadingOnesProg (.const 0)) (.const 1)))
        (wordOracle w) arg s :=
      evalOk_comp ha hm1_e (leadingOnesFromProg_spec w (m + 1) (by omega) (by omega))
    have hms_e := evalOk_pAdd_sz ha hm_e hs_e hsz_m hsz_s (by omega)
    let off := m + s + 2
    have hsz_ms : Nat.size (m + s) ≤ Nat.size w.length := Nat.size_le_size (by omega)
    have hsz_off : Nat.size off ≤ Nat.size w.length + 3 := by
      have := size_add_le (m + s) 2; have := sz2_eq; dsimp only [off]; omega
    have hoff_e : EvalOk B (pAdd (pAdd (.comp leadingOnesProg (.const 0))
        (.comp leadingOnesFromProg (pAdd (.comp leadingOnesProg (.const 0)) (.const 1)))) (.const 2))
        (wordOracle w) arg off :=
      evalOk_pAdd_sz ha hms_e (evalOk_const_le' (wordOracle w) arg 2 ha (by omega))
        hsz_ms (nat_size_le_self 2) (by omega)
    have hle_ol := evalOk_pLe_sz ha hoff_e hlen_e hsz_off (le_refl _) (by omega)
    have hlt_mm := evalOk_pLt_sz ha hm_e hmaxM_e hsz_m (nat_size_le_self maxM) (by omega)
    have hand_ok := evalOk_pAnd_ite (off ≤ w.length) (m < maxM) ha h1B hle_ol hlt_mm
    refine evalOk_cond_ite (off ≤ w.length ∧ m < maxM) ha hand_ok (fun hcond2 => ?_) (fun hcond2 => ?_)
    · rcases hcond2 with ⟨hol, hmm⟩
      have hsub_e := evalOk_pSub_sz ha hlen_e hoff_e (le_refl _) hsz_off (by omega)
      have hpow_e := evalOk_pPow2 ha hm_e (by omega)
      have heq_pow := evalOk_pEq_sz ha hsub_e hpow_e
        (Nat.size_le_size (Nat.sub_le w.length off)) (by rw [size_two_pow]) (by omega)
      refine evalOk_cond_beq ha heq_pow (fun hpow => ?_) (fun hpow => ?_)
      · have hdec : decodeMCSP w = some (m, w.drop off, s) :=
          (decodeMCSP_eq_some_iff w m s (w.drop off)).mpr ⟨rfl, hm, rfl, hol, hpow, rfl⟩
        have hmcsp_iff : OracleMCSP A w ↔ HasOracleCircuit A m (decodeTT m (w.drop off)) s := by
          unfold OracleMCSP; rw [hdec]; dsimp only; unfold OracleMCSPPair; simp [hpow]
        have htake_eq : (w.drop off).take (2 ^ m) = w.drop off := by
          rw [List.take_of_length_le]; simp [hpow]
        have hle_ts := evalOk_pLe_sz ha hth_e hs_e (nat_size_le_self th) hsz_s (by omega)
        refine evalOk_cond_ite (th ≤ s) ha hle_ts (fun hts => ?_) (fun hts => ?_)
        · have hyes : OracleMCSP A w := hmcsp_iff.mpr (hth m (w.drop off) s hdec hts)
          simpa [hyes] using evalOk_const1 (wordOracle w) arg ha h1B
        · have hm_lt_maxM : Nat.size m ≤ maxM := le_trans (nat_size_le_self m) (le_of_lt hmm)
          have hs_lt_th : Nat.size s ≤ th := le_trans (nat_size_le_self s) (by omega)
          have hpair_ms := evalOk_pair_sz ha hm_e hs_e hm_lt_maxM hs_lt_th (by omega)
          have hpair_arg := evalOk_pair_sz ha hpair_ms hoff_e
            (sz_pair_of hm_lt_maxM hs_lt_th (le_refl _)) hsz_off (by omega)
          have hB_srch : 32 * (cO * (s + 1) ^ kO + cO) +
              128 * (m + Nat.size off + (s + 1) * (2 * Nat.size (m + s + 1) + 6) +
                Nat.size cO + Nat.size kO + kO * Nat.size (s + 1) + 16) ≤ B := by
            have hbo_le : cO * (s + 1) ^ kO + cO ≤ BO := by
              rw [hBO_eq]; have := Nat.mul_le_mul_left cO (Nat.pow_le_pow_left (show s + 1 ≤ th + 1 by omega) kO); omega
            have hc0_le : (s + 1) * (2 * Nat.size (m + s + 1) + 6) ≤ C0 := by
              rw [hC0_eq]; exact Nat.mul_le_mul (by omega)
                (by have := Nat.size_le_size (show m + s + 1 ≤ maxM + th + 1 by omega); omega)
            have hk0_le : Nat.size cO + Nat.size kO + kO * Nat.size (s + 1) ≤ K0 := by
              rw [hK0_eq]; have := Nat.mul_le_mul_left kO (Nat.size_le_size (show s + 1 ≤ th + 1 by omega)); omega
            have h128 : 128 * (m + Nat.size off + (s + 1) * (2 * Nat.size (m + s + 1) + 6) +
                Nat.size cO + Nat.size kO + kO * Nat.size (s + 1) + 16) ≤
                128 * (maxM + Nat.size w.length + C0 + K0 + 32) := by
              have ho16 : Nat.size off + 16 ≤ Nat.size w.length + 32 := by omega
              have hsum1 : m + Nat.size off + (s + 1) * (2 * Nat.size (m + s + 1) + 6) +
                  Nat.size cO + Nat.size kO + kO * Nat.size (s + 1) + 16 =
                  (m + ((s + 1) * (2 * Nat.size (m + s + 1) + 6) +
                    (Nat.size cO + Nat.size kO + kO * Nat.size (s + 1)))) + (Nat.size off + 16) := by
                simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
              have hsum2 : maxM + Nat.size w.length + C0 + K0 + 32 =
                  (maxM + (C0 + K0)) + (Nat.size w.length + 32) := by
                simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
              rw [hsum1, hsum2]
              exact Nat.mul_le_mul_left 128
                (Nat.add_le_add (Nat.add_le_add (le_of_lt hmm) (Nat.add_le_add hc0_le hk0_le)) ho16)
            exact le_trans (Nat.add_le_add (Nat.mul_le_mul_left 32 hbo_le) h128) hB'
          have hsrch := evalOk_comp ha hpair_arg (mcspSearchProg_spec hA w hB_srch)
          rw [htake_eq] at hsrch
          rwa [ite_eq_ite_iff hmcsp_iff.symm] at hsrch
      · have hno : ¬ OracleMCSP A w := not_oracleMCSP_of_decode_ne fun m' T' s' hd => by
          rcases (decodeMCSP_eq_some_iff w m' s' T').mp hd with ⟨rfl, _, rfl, _, hp', _⟩; exact hpow hp'
        simpa [hno] using evalOk_const0 (wordOracle w) arg ha
    · have hno : ¬ OracleMCSP A w := not_oracleMCSP_of_decode_ne fun m' T' s' hd => by
        rcases (decodeMCSP_eq_some_iff w m' s' T').mp hd with ⟨rfl, _, rfl, hol', hp', _⟩
        have hsz2m : m + 1 ≤ Nat.size w.length := by
          rw [← size_two_pow m, ← hp']; exact Nat.size_le_size (Nat.sub_le _ _)
        exact hcond2 ⟨hol', by omega⟩
      simpa [hno] using evalOk_const0 (wordOracle w) arg ha
  · have hno : ¬ OracleMCSP A w := not_oracleMCSP_of_decode_ne fun m' T' s' hd => by
      have hc := (decodeMCSP_eq_some_iff w m' s' T').mp hd; exact hm (by simpa [hc.1] using hc.2.1)
    simpa [hno] using evalOk_const0 (wordOracle w) arg ha

/-- Polynomial degree for bounding the space budget of `mcspBoundedDeciderProg`. -/
private def mcspBudgetDeg (kO kM kT : Nat) : Nat :=
  max (kT * kO) (kT + max kM kT) + 1

/-- Polynomial constant for bounding the space budget of `mcspBoundedDeciderProg`. -/
private def mcspBudgetConst (cO kO cM cT : Nat) : Nat :=
  32 * (cO * (2 * cT + 1) ^ kO + cO) +
    128 * (4 * cM + (2 * cT + 1) * (4 * cM + 4 * cT + 8) +
      Nat.size cO + Nat.size kO + kO * (2 * cT + 1) + 32)

/-- Uniform polynomial upper bound on the space requirement of `mcspBoundedDeciderProg`. -/
private theorem mcsp_budget_poly_bound (cO kO cM kM cT kT n L : Nat)
    (hL : L ≤ cM * (n + 1) ^ kM + cM) :
    let maxM := cM * (n + 1) ^ kM + cM
    let th := cT * (n + 1) ^ kT + cT
    32 * (cO * (th + 1) ^ kO + cO) +
      128 * (maxM + L + (th + 1) * (2 * Nat.size (maxM + th + 1) + 6) +
        Nat.size cO + Nat.size kO + kO * Nat.size (th + 1) + 32) ≤
      mcspBudgetConst cO kO cM cT * (n + 1) ^ mcspBudgetDeg kO kM kT +
        mcspBudgetConst cO kO cM cT := by
  intro maxM th
  set P := (n + 1) ^ mcspBudgetDeg kO kM kT
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hdeg : ∀ d ≤ mcspBudgetDeg kO kM kT, (n + 1) ^ d ≤ P :=
    fun d hd => Nat.pow_le_pow_right (by omega) hd
  have hM_le : maxM ≤ 2 * cM * (n + 1) ^ kM := by
    have h1 : 1 ≤ (n + 1) ^ kM := Nat.one_le_pow _ _ (by omega)
    have h2 : cM ≤ cM * (n + 1) ^ kM := Nat.le_mul_of_pos_right cM (by omega)
    have : 2 * cM * (n + 1) ^ kM = cM * (n + 1) ^ kM + cM * (n + 1) ^ kM := by
      rw [Nat.two_mul, Nat.add_mul]
    dsimp only [maxM]; omega
  have hT1_le : th + 1 ≤ (2 * cT + 1) * (n + 1) ^ kT := by
    have h1 : 1 ≤ (n + 1) ^ kT := Nat.one_le_pow _ _ (by omega)
    have h2 : cT ≤ cT * (n + 1) ^ kT := Nat.le_mul_of_pos_right cT (by omega)
    have hexp : (2 * cT + 1) * (n + 1) ^ kT =
        cT * (n + 1) ^ kT + cT * (n + 1) ^ kT + (n + 1) ^ kT := by
      rw [Nat.add_mul, Nat.one_mul, Nat.two_mul, Nat.add_mul]
    dsimp only [th]; omega
  have hPowO : (th + 1) ^ kO ≤ (2 * cT + 1) ^ kO * P := by
    have h1 : (th + 1) ^ kO ≤ ((2 * cT + 1) * (n + 1) ^ kT) ^ kO := Nat.pow_le_pow_left hT1_le kO
    rw [Nat.mul_pow, ← Nat.pow_mul] at h1
    have h2 : (n + 1) ^ (kT * kO) ≤ P := hdeg _ (by unfold mcspBudgetDeg; omega)
    exact le_trans h1 (Nat.mul_le_mul_left _ h2)
  have hMT_le : 2 * Nat.size (maxM + th + 1) + 6 ≤
      (4 * cM + 4 * cT + 8) * (n + 1) ^ max kM kT := by
    have hsz : Nat.size (maxM + th + 1) ≤ maxM + th + 1 := nat_size_le_self _
    have h1 : (n + 1) ^ kM ≤ (n + 1) ^ max kM kT := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have h2 : (n + 1) ^ kT ≤ (n + 1) ^ max kM kT := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have h3 : 1 ≤ (n + 1) ^ max kM kT := Nat.one_le_pow _ _ (by omega)
    have hm1 : maxM ≤ 2 * cM * (n + 1) ^ max kM kT := le_trans hM_le (Nat.mul_le_mul_left _ h1)
    have ht1 : th + 1 ≤ (2 * cT + 1) * (n + 1) ^ max kM kT := le_trans hT1_le (Nat.mul_le_mul_left _ h2)
    have hexp : (4 * cM + 4 * cT + 8) * (n + 1) ^ max kM kT =
        2 * (2 * cM * (n + 1) ^ max kM kT + (2 * cT + 1) * (n + 1) ^ max kM kT) +
          6 * (n + 1) ^ max kM kT := by
      rw [show 4 * cM = 2 * (2 * cM) by omega, show 4 * cT = 2 * (2 * cT) by omega]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_assoc]; omega
    omega
  have hProd : (th + 1) * (2 * Nat.size (maxM + th + 1) + 6) ≤
      (2 * cT + 1) * (4 * cM + 4 * cT + 8) * P := by
    have h1 := Nat.mul_le_mul hT1_le hMT_le
    have h2 : (2 * cT + 1) * (n + 1) ^ kT * ((4 * cM + 4 * cT + 8) * (n + 1) ^ max kM kT) =
        (2 * cT + 1) * (4 * cM + 4 * cT + 8) * (n + 1) ^ (kT + max kM kT) := by
      rw [Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm ((n + 1) ^ kT), ← Nat.mul_assoc]
    rw [h2] at h1
    exact le_trans h1 (Nat.mul_le_mul_left _ (hdeg _ (by unfold mcspBudgetDeg; omega)))
  have hML : maxM + L ≤ 4 * cM * P := by
    have h1 : (n + 1) ^ kM ≤ P := hdeg _ (by unfold mcspBudgetDeg; omega)
    have h2 : maxM ≤ 2 * cM * P := le_trans hM_le (Nat.mul_le_mul_left _ h1)
    have h4 : 4 * cM * P = 2 * cM * P + 2 * cM * P := by
      rw [show 4 * cM = 2 * cM + 2 * cM by omega, Nat.add_mul]
    omega
  have hKT : kO * Nat.size (th + 1) ≤ kO * (2 * cT + 1) * P := by
    have h1 : Nat.size (th + 1) ≤ (2 * cT + 1) * (n + 1) ^ kT := le_trans (nat_size_le_self _) hT1_le
    have h2 : (n + 1) ^ kT ≤ P := hdeg _ (by unfold mcspBudgetDeg; omega)
    have h3 : Nat.size (th + 1) ≤ (2 * cT + 1) * P := le_trans h1 (Nat.mul_le_mul_left _ h2)
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left kO h3
  have hcO_le : cO * (th + 1) ^ kO ≤ cO * (2 * cT + 1) ^ kO * P := by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left cO hPowO
  have hconst_le : ∀ a : Nat, a ≤ a * P := fun a => Nat.le_mul_of_pos_right a (by omega)
  have h1c := hconst_le cO
  have h2c := hconst_le (Nat.size cO)
  have h3c := hconst_le (Nat.size kO)
  have h4c := hconst_le 32
  unfold mcspBudgetConst
  refine le_trans ?_ (Nat.le_add_right _ _)
  have hexp : (32 * (cO * (2 * cT + 1) ^ kO + cO) +
      128 * (4 * cM + (2 * cT + 1) * (4 * cM + 4 * cT + 8) +
        Nat.size cO + Nat.size kO + kO * (2 * cT + 1) + 32)) * P =
      32 * (cO * (2 * cT + 1) ^ kO * P + cO * P) +
        128 * (4 * cM * P + (2 * cT + 1) * (4 * cM + 4 * cT + 8) * P +
          Nat.size cO * P + Nat.size kO * P + kO * (2 * cT + 1) * P + 32 * P) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  rw [hexp]
  have h32 : 32 * (cO * (th + 1) ^ kO + cO) ≤ 32 * (cO * (2 * cT + 1) ^ kO * P + cO * P) :=
    Nat.mul_le_mul_left 32 (Nat.add_le_add hcO_le h1c)
  have h128 : 128 * (maxM + L + (th + 1) * (2 * Nat.size (maxM + th + 1) + 6) +
      Nat.size cO + Nat.size kO + kO * Nat.size (th + 1) + 32) ≤
      128 * (4 * cM * P + (2 * cT + 1) * (4 * cM + 4 * cT + 8) * P +
        Nat.size cO * P + Nat.size kO * P + kO * (2 * cT + 1) * P + 32 * P) :=
    Nat.mul_le_mul_left 128 (by omega)
  exact Nat.add_le_add h32 h128

/-- **Upper Bound `MCSP^A ∈ PSPACE` (`oracleMCSP_in_pspace_of_oracle_in_pspace`):**
For every oracle `A` decidable in polynomial space, `OracleMCSP A` belongs to `InPSPACE`. -/
theorem oracleMCSP_in_pspace_of_oracle_in_pspace {A : Oracle}
    (hA : InPSPACE (fun w => A w = true)) : InPSPACE (OracleMCSP A) := by
  rcases hA with ⟨cO, kO, pO, hA⟩
  refine ⟨mcspBudgetConst cO kO 1 1 + 4, mcspBudgetDeg kO 1 1,
    .comp (mcspBoundedDeciderProg pO cO kO)
      (.pair (pAdd .inLen (.const 1)) (pAdd .inLen (.const 1))), ?_⟩
  intro w
  dsimp only
  obtain ⟨B, hB_eq⟩ :
      ∃ B, B = (mcspBudgetConst cO kO 1 1 + 4) * (w.length + 1) ^ mcspBudgetDeg kO 1 1 +
        (mcspBudgetConst cO kO 1 1 + 4) := ⟨_, rfl⟩
  rw [← hB_eq]
  have hB_ge : 32 * (cO * (w.length + 1 + 1) ^ kO + cO) +
      128 * (w.length + 1 + Nat.size w.length +
        (w.length + 1 + 1) * (2 * Nat.size (w.length + 1 + (w.length + 1) + 1) + 6) +
        Nat.size cO + Nat.size kO + kO * Nat.size (w.length + 1 + 1) + 32) ≤ B := by
    have hpoly := mcsp_budget_poly_bound cO kO 1 1 1 1 w.length (Nat.size w.length)
      (by have := nat_size_le_self w.length; simp; omega)
    have h1 : 1 * (w.length + 1) ^ 1 + 1 = w.length + 2 := by rw [Nat.one_mul, Nat.pow_one]
    dsimp only at hpoly; rw [h1] at hpoly
    have hP1 : 1 ≤ (w.length + 1) ^ mcspBudgetDeg kO 1 1 := Nat.one_le_pow _ _ (by omega)
    have h32 := Nat.mul_le_mul_left 32 (Nat.add_le_add_right
      (Nat.mul_le_mul_left cO (Nat.pow_le_pow_left (show w.length + 1 + 1 ≤ w.length + 2 + 1 by omega) kO)) cO)
    have hmono2 : (w.length + 1 + 1) * (2 * Nat.size (w.length + 1 + (w.length + 1) + 1) + 6) ≤
        (w.length + 2 + 1) * (2 * Nat.size (w.length + 2 + (w.length + 2) + 1) + 6) :=
      Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.size_le_size (by omega))) 6)
    have hmono3 := Nat.mul_le_mul_left kO (Nat.size_le_size (show w.length + 1 + 1 ≤ w.length + 2 + 1 by omega))
    have h128 := Nat.mul_le_mul_left 128 (show w.length + 1 + Nat.size w.length +
        (w.length + 1 + 1) * (2 * Nat.size (w.length + 1 + (w.length + 1) + 1) + 6) +
        Nat.size cO + Nat.size kO + kO * Nat.size (w.length + 1 + 1) + 32 ≤
        w.length + 2 + Nat.size w.length +
        (w.length + 2 + 1) * (2 * Nat.size (w.length + 2 + (w.length + 2) + 1) + 6) +
        Nat.size cO + Nat.size kO + kO * Nat.size (w.length + 2 + 1) + 32 by omega)
    have hB_step : mcspBudgetConst cO kO 1 1 * (w.length + 1) ^ mcspBudgetDeg kO 1 1 +
        mcspBudgetConst cO kO 1 1 ≤ B := by rw [hB_eq, Nat.add_mul]; omega
    exact le_trans (Nat.add_le_add h32 h128) (le_trans hpoly hB_step)
  have hB_simp : 128 * (w.length + 1 + Nat.size w.length + 32) ≤ B :=
    le_trans (Nat.mul_le_mul_left 128 (by omega)) (le_trans (Nat.le_add_left _ _) hB_ge)
  have h1B : 1 ≤ B := by omega
  have hlen_sz : Nat.size w.length ≤ B := by omega
  have hw1_sz : Nat.size (w.length + 1) ≤ w.length + 1 := nat_size_le_self _
  have hlen_e : EvalOk B .inLen (wordOracle w) 0 w.length := evalOk_inLen (wordOracle w) 0 (sz0_le _) hlen_sz
  have hw1_e := evalOk_pAdd_sz (sz0_le _) hlen_e (evalOk_const1 (wordOracle w) 0 (sz0_le _) h1B)
    (nat_size_le_self _) (sz1_le_of (le_refl 1)) (by omega)
  have hpair_e := evalOk_pair_sz (sz0_le _) hw1_e hw1_e hw1_sz hw1_sz (by omega)
  have hth_vac : ∀ m T s, decodeMCSP w = some (m, T, s) → w.length + 1 ≤ s →
      HasOracleCircuit A m (decodeTT m T) s := by
    intro m T s hd hge; have hc := (decodeMCSP_eq_some_iff w m s T).mp hd; omega
  rcases mcspBoundedDeciderProg_spec hA w (le_trans (nat_size_le_self _) (by omega)) hth_vac hB_ge
    with ⟨v, hres, hv_iff⟩
  rcases evalOk_comp (sz0_le _) hpair_e hres with ⟨t, ht⟩
  exact ⟨v, t, ht, hv_iff⟩

/-- **`MCSP^{QBF} ∈ PSPACE` (`ahk17_mcsp_qbf_in_pspace`):** `OracleMCSP qbfOracle` belongs to
`InPSPACE`. -/
theorem ahk17_mcsp_qbf_in_pspace : InPSPACE (OracleMCSP qbfOracle) :=
  oracleMCSP_in_pspace_of_oracle_in_pspace qbfOracle_in_pspace

/-- Step program computing `bitsVal` of the suffix of length `inLen - off` starting at `off`.
Expects `Nat.pair i (Nat.pair off acc)` and returns `Nat.pair off (acc + inBit (off + i) * 2 ^ i)`. -/
private def suffixBitsValStepProg : SpaceProg :=
  let iP := SpaceProg.fst
  let offP := SpaceProg.comp .fst .snd
  let accP := SpaceProg.comp .snd .snd
  let bitP := SpaceProg.comp .inBit (pAdd offP iP)
  .pair offP (pAdd accP (pMul bitP (pPow2 iP)))

/-- `SpaceProg` extracting bit `decodeTT m T z` from `encodeInputPair x (List.ofFn z)` for a
succinct word family `fam : SuccinctWordFamily Y`. -/
private def succinctTruthBitProg {Y : Word → Word} (fam : SuccinctWordFamily Y) : SpaceProg :=
  let nP := SpaceProg.comp leadingOnesProg (.const 0)
  let offZP := pAdd (pMul (.const 2) nP) (.const 1)
  let mLenP := pSub .inLen offZP
  let jP := SpaceProg.comp .snd
    (.comp (.loop suffixBitsValStepProg) (.pair mLenP (.pair offZP (.const 0))))
  let byP := pAdd (pMul (.const fam.spaceC) (pPow (pAdd nP (.const 1)) (.const fam.spaceK)))
    (.const fam.spaceC)
  let subBYP := pAdd (pMul (.const 64) byP) (pAdd (pMul (.const 16) .inLen) (.const 1024))
  let subBXP := pAdd (pMul (.const 512) byP) (pAdd (pMul (.const 128) .inLen) (.const 8192))
  let xBitP := SpaceProg.cond (pLt .snd (.comp .fst .fst))
    (.comp .inBit (pAdd (pAdd (.comp .fst .fst) (.const 1)) .snd)) (.const 0)
  let yBitP := SpaceProg.cond (pLt .snd (pPow2 (.comp .fst .fst)))
    (.comp fam.bitProg .snd) (.const 0)
  let yBodyP :=
    let myP := SpaceProg.comp leadingOnesProg (.const 0)
    let syP := SpaceProg.comp leadingOnesFromProg (pAdd myP (.const 1))
    let offYP := pAdd (pAdd myP syP) (.const 2)
    .cond (pLt myP .inLen) (.comp .inBit (pAdd offYP .snd)) (.const 0)
  let xRest := SpaceProg.snd
  let xBySub := SpaceProg.comp .fst xRest
  let xByP := SpaceProg.comp .fst xBySub
  let xSubBYP := SpaceProg.comp .snd xBySub
  let xJP := SpaceProg.comp .snd xRest
  let subYP := SpaceProg.comp (.subInput (.comp fam.lenProg (.const 0)) yBitP yBodyP)
    (.pair xSubBYP (.pair xByP xJP))
  let subXP := SpaceProg.comp (.subInput .fst xBitP subYP)
    (.pair subBXP (.pair nP (.pair (.pair byP subBYP) jP)))
  .cond (pLe offZP .inLen) subXP (.const 0)

/-- Polynomial degree for `succinctTruthBitProg fam` space bound. -/
private def stBitDeg (kY : Nat) : Nat := kY + 2

/-- Polynomial constant for `succinctTruthBitProg fam` space bound. -/
private def stBitConst (cY kY : Nat) : Nat :=
  4096 * (cY + 1) * (Nat.size cY + Nat.size kY + kY + 16) + 32768

private theorem succinct_reqB_ge (cY kY n m : Nat) :
    let L := 2 * n + 1 + m
    let BY := cY * (n + 1) ^ kY + cY
    let reqB := stBitConst cY kY * (L + 1) ^ stBitDeg kY + stBitConst cY kY
    1024 * BY + 256 * L + 64 * (Nat.size cY + Nat.size kY + kY * Nat.size (n + 1)) + 16384 ≤ reqB := by
  intro L BY reqB
  have h1 : n + 1 ≤ L + 1 := by omega
  have h2 : (n + 1) ^ kY ≤ (L + 1) ^ kY := Nat.pow_le_pow_left h1 kY
  have h3 : 1 ≤ (L + 1) ^ kY := Nat.one_le_pow _ _ (by omega)
  have hBY_le : BY ≤ 2 * (cY + 1) * (L + 1) ^ kY := by
    have hm := Nat.mul_le_mul_left cY h2
    have h4 : cY ≤ cY * (L + 1) ^ kY := Nat.le_mul_of_pos_right cY (by omega)
    have hexp : 2 * (cY + 1) * (L + 1) ^ kY =
        cY * (L + 1) ^ kY + cY * (L + 1) ^ kY + 2 * (L + 1) ^ kY := by
      rw [Nat.mul_add, Nat.mul_one, Nat.two_mul, Nat.add_mul, Nat.add_mul]
    dsimp only [BY]; omega
  have hLP : L + 1 ≤ (L + 1) ^ stBitDeg kY := Nat.le_self_pow (by unfold stBitDeg; omega) (L + 1)
  have hPK : (L + 1) ^ kY ≤ (L + 1) ^ stBitDeg kY :=
    Nat.pow_le_pow_right (by omega) (by unfold stBitDeg; omega)
  have hP1 : 1 ≤ (L + 1) ^ stBitDeg kY := Nat.one_le_pow _ _ (by omega)
  have hBY_P : 1024 * BY ≤ 2048 * (cY + 1) * (L + 1) ^ stBitDeg kY := by
    have h1' := Nat.mul_le_mul_left 1024 (le_trans hBY_le (Nat.mul_le_mul_left _ hPK))
    have heq : 1024 * (2 * (cY + 1) * (L + 1) ^ stBitDeg kY) =
        2048 * (cY + 1) * (L + 1) ^ stBitDeg kY := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    omega
  have hkn : kY * Nat.size (n + 1) ≤ kY * (L + 1) ^ stBitDeg kY :=
    Nat.mul_le_mul_left _ (le_trans (nat_size_le_self _) (le_trans (by omega) hLP))
  have hsc : Nat.size cY ≤ Nat.size cY * (L + 1) ^ stBitDeg kY := Nat.le_mul_of_pos_right _ (by omega)
  have hsk : Nat.size kY ≤ Nat.size kY * (L + 1) ^ stBitDeg kY := Nat.le_mul_of_pos_right _ (by omega)
  have h16k : 16384 ≤ 16384 * (L + 1) ^ stBitDeg kY := Nat.le_mul_of_pos_right 16384 (by omega)
  have h256L : L ≤ (L + 1) ^ stBitDeg kY := le_trans (Nat.le_succ L) hLP
  have hsum : 1024 * BY + 256 * L + 64 * (Nat.size cY + Nat.size kY + kY * Nat.size (n + 1)) + 16384 ≤
      (2048 * (cY + 1) + 256 + 64 * (Nat.size cY + Nat.size kY + kY) + 16384) *
        (L + 1) ^ stBitDeg kY := by
    have hexp : (2048 * (cY + 1) + 256 + 64 * (Nat.size cY + Nat.size kY + kY) + 16384) *
        (L + 1) ^ stBitDeg kY =
        2048 * (cY + 1) * (L + 1) ^ stBitDeg kY + 256 * (L + 1) ^ stBitDeg kY +
          64 * (Nat.size cY * (L + 1) ^ stBitDeg kY + Nat.size kY * (L + 1) ^ stBitDeg kY +
            kY * (L + 1) ^ stBitDeg kY) + 16384 * (L + 1) ^ stBitDeg kY := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    have h256m : 256 * L ≤ 256 * (L + 1) ^ stBitDeg kY := Nat.mul_le_mul_left 256 h256L
    have h64m : 64 * (Nat.size cY + Nat.size kY + kY * Nat.size (n + 1)) ≤
        64 * (Nat.size cY * (L + 1) ^ stBitDeg kY + Nat.size kY * (L + 1) ^ stBitDeg kY +
          kY * (L + 1) ^ stBitDeg kY) := Nat.mul_le_mul_left 64 (by omega)
    omega
  have hcoef : 2048 * (cY + 1) + 256 + 64 * (Nat.size cY + Nat.size kY + kY) + 16384 ≤
      stBitConst cY kY := by
    unfold stBitConst
    set K := Nat.size cY + Nat.size kY + kY
    have h1' : 64 * K ≤ 64 * (cY + 1) * (K + 16) := by
      have ha : 64 * K ≤ 64 * ((cY + 1) * K) :=
        Nat.mul_le_mul_left 64 (Nat.le_mul_of_pos_left K (by omega : 0 < cY + 1))
      have hb : 64 * ((cY + 1) * K) ≤ 64 * ((cY + 1) * (K + 16)) :=
        Nat.mul_le_mul_left 64 (Nat.mul_le_mul_left (cY + 1) (by omega))
      simpa [Nat.mul_assoc] using le_trans ha hb
    have h2' : 2048 * (cY + 1) ≤ 2048 * (cY + 1) * (K + 16) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hmul' : 4096 * (cY + 1) * (K + 16) =
        2048 * (cY + 1) * (K + 16) + 2048 * (cY + 1) * (K + 16) := by
      rw [show (4096 : Nat) = 2048 + 2048 by decide, Nat.add_mul, Nat.add_mul]
    have h64le : 64 * (cY + 1) * (K + 16) ≤ 2048 * (cY + 1) * (K + 16) :=
      Nat.mul_le_mul_right (K + 16) (Nat.mul_le_mul_right (cY + 1) (by decide))
    omega
  exact le_trans (le_trans hsum (Nat.mul_le_mul_right _ hcoef)) (Nat.le_add_right _ _)

private theorem evalOk_succinctYSubInput {Y : Word → Word} (fam : SuccinctWordFamily Y)
    (x : Word) (BY rest subB B_body B : Nat)
    (hBY : BY = fam.spaceC * (x.length + 1) ^ fam.spaceK + fam.spaceC)
    (hBY_le_sub : BY ≤ subB) (hB_body : B_body ≤ B) (hsub_B : subB < B)
    (hSub_ge : 2 * B_body + 8 * (BY + Nat.size rest + 4) ≤ subB)
    (harg_B : Nat.size (Nat.pair subB (Nat.pair BY rest)) ≤ B)
    (hY_len_sz : Nat.size (Y x).length ≤ BY)
    (pBody : SpaceProg) (z : Nat)
    (hBody : EvalOk B_body pBody (wordOracle (Y x)) (Nat.pair BY rest) z) :
    EvalOk B (.subInput (.comp fam.lenProg (.const 0))
      (.cond (pLt .snd (pPow2 (.comp .fst .fst))) (.comp fam.bitProg .snd) (.const 0))
      pBody) (wordOracle x) (Nat.pair subB (Nat.pair BY rest)) z := by
  let yArg := Nat.pair BY rest
  have hsz_yArg : Nat.size yArg ≤ 2 * (BY + Nat.size rest) := by
    have := size_pair_le BY rest; have := nat_size_le_self BY; dsimp only [yArg]; omega
  apply evalOk_subInput (B_body := B_body) hB_body hsub_B _ _ _ _ yArg (Y x) _ harg_B
  · exact evalOk_comp (by omega) (evalOk_const0 (wordOracle x) yArg (by omega))
      (by rcases fam.len_ok x with ⟨t, ht⟩
          rw [← hBY] at ht
          exact ⟨t, evalST_mono_budget hBY_le_sub _ _ _ ht⟩)
  · intro k hk
    have hak : Nat.size (Nat.pair yArg k) ≤ subB := by
      have := size_pair_le yArg k; omega
    have h1k : EvalOk subB .fst (wordOracle x) (Nat.pair yArg k) yArg := evalOk_fst_pair hak
    have hby_k := evalOk_projFst hak h1k
    have hk_k : EvalOk subB .snd (wordOracle x) (Nat.pair yArg k) k := evalOk_snd_pair hak
    have hpow_k := evalOk_pPow2 hak hby_k (by omega)
    have hlt_k := evalOk_pLt hak hk_k hpow_k
      (by have := size_pair_le k (2 ^ BY); rw [size_two_pow] at this; omega) (by omega)
    by_cases hkl : k < 2 ^ BY
    · have hsz_k_BY : Nat.size k ≤ BY := Nat.size_le.mpr hkl
      rcases fam.bit_ok x k (by rw [← hBY]; exact hsz_k_BY) with ⟨vb, tb, htb, hiff⟩
      rw [← hBY] at htb
      have hbk : EvalOk subB (.comp fam.bitProg .snd) (wordOracle x) (Nat.pair yArg k) vb :=
        evalOk_comp hak hk_k ⟨tb, evalST_mono_budget hBY_le_sub _ _ _ htb⟩
      rcases evalOk_cond_t hkl hak hlt_k hbk with ⟨t, ht⟩
      exact ⟨vb, t, ht, hiff⟩
    · rcases evalOk_cond_f hkl hak hlt_k (evalOk_const0 (wordOracle x) (Nat.pair yArg k) hak) with ⟨t, ht⟩
      have hge : (Y x).length ≤ k := by have hylt : (Y x).length < 2 ^ BY := Nat.size_le.mp hY_len_sz; omega
      have hgf : (Y x).getD k false = false := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
      exact ⟨0, t, ht, by rw [hgf]; simp⟩
  · exact hBody

private theorem suffixBitsVal_loop_ok {reqB m : Nat} (x : Word) (z : Fin m → Bool)
    (hB : 8 * (2 * x.length + 1 + m) + 32 ≤ reqB) :
    let w := encodeInputPair x (List.ofFn z)
    EvalOk reqB (.loop suffixBitsValStepProg) (wordOracle w)
      (Nat.pair m (Nat.pair (2 * x.length + 1) 0))
      (Nat.pair (2 * x.length + 1) (bitsVal (List.ofFn z))) := by
  intro w
  let L := 2 * x.length + 1 + m
  let zPref : Nat → Nat := fun k => bitsVal ((List.ofFn z).take k)
  let seqJ : Nat → Nat := fun k => Nat.pair (2 * x.length + 1) (zPref k)
  have hzPref_sz : ∀ k ≤ m, Nat.size (zPref k) ≤ m := fun k _ =>
    le_trans (Nat.size_le.mpr (bitsVal_lt _)) (by simp)
  have hseqJ_sz : ∀ k ≤ m, Nat.size (seqJ k) ≤ 2 * L := by
    intro k hk
    have h1 := hzPref_sz k hk
    have h2 : Nat.size (2 * x.length + 1) ≤ 2 * x.length + 1 := nat_size_le_self _
    have := size_pair_le (2 * x.length + 1) (zPref k)
    dsimp only [seqJ, L]; omega
  have hseq0_eq : seqJ 0 = Nat.pair (2 * x.length + 1) 0 := by simp [seqJ, zPref, bitsVal]
  have hseqm_eq : seqJ m = Nat.pair (2 * x.length + 1) (bitsVal (List.ofFn z)) := by
    simp [seqJ, zPref, List.take_of_length_le (show (List.ofFn z).length ≤ m by simp)]
  rw [← hseq0_eq, ← hseqm_eq]
  apply evalOk_loop m seqJ
  · have := hseqJ_sz 0 (Nat.zero_le m); have := size_pair_le m (seqJ 0)
    have := nat_size_le_self m; omega
  · intro k hk; have := hseqJ_sz k hk; omega
  · intro i hi
    have hsi := hseqJ_sz i (le_of_lt hi)
    have hargi : Nat.size (Nat.pair i (seqJ i)) ≤ reqB := by
      have := size_pair_le i (seqJ i); have := nat_size_le_self i; omega
    refine ⟨hargi, ?_⟩
    set argi := Nat.pair i (seqJ i)
    have hi_e : EvalOk reqB .fst (wordOracle w) argi i := evalOk_fst_pair hargi
    have hst_e : EvalOk reqB .snd (wordOracle w) argi (seqJ i) := evalOk_snd_pair hargi
    have hoff_i := evalOk_projFst hargi hst_e
    have hacc_i := evalOk_projSnd hargi hst_e
    have hpos_sz : Nat.size (2 * x.length + 1 + i) ≤ reqB := le_trans (nat_size_le_self _) (by omega)
    have hpos_e := evalOk_pAdd_sz hargi hoff_i hi_e (nat_size_le_self _) (nat_size_le_self i)
      (by dsimp only [L] at *; omega)
    have hbit_e := evalOk_comp hargi hpos_e (evalOk_inBit_word w (2 * x.length + 1 + i) hpos_sz (by omega))
    have hw_get : w.getD (2 * x.length + 1 + i) false = z ⟨i, hi⟩ := by
      have hlen_p : (unary x.length ++ x).length = 2 * x.length + 1 := by simp [unary]; omega
      simp only [w, encodeInputPair, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hlen_p, Nat.add_sub_cancel_left]
      rw [List.getElem?_eq_getElem (by simp; exact hi)]; simp
    have hpow_i := evalOk_pPow2 hargi hi_e (by omega)
    have hszb : Nat.size (if w.getD (2 * x.length + 1 + i) false then 1 else 0) ≤ 1 := size_ite_bit_le
    have hmul_i := evalOk_pMul_sz hargi hbit_e hpow_i hszb (by rw [size_two_pow]) (by dsimp only [L] at *; omega)
    have htake_succ : (List.ofFn z).take (i + 1) = (List.ofFn z).take i ++ [z ⟨i, hi⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; exact hi)]; simp
    have hval_succ : zPref (i + 1) = zPref i +
        (if w.getD (2 * x.length + 1 + i) false then 1 else 0) * 2 ^ i := by
      dsimp only [zPref]; rw [htake_succ, bitsVal_append_singleton, hw_get]
      have htl : ((List.ofFn z).take i).length = i := by simp; omega
      rw [htl]
    have h2_mul : Nat.size ((if w.getD (2 * x.length + 1 + i) false then 1 else 0) * 2 ^ i) ≤ i + 2 := by
      have := size_mul_le (if w.getD (2 * x.length + 1 + i) false then 1 else 0) (2 ^ i)
      rw [size_two_pow] at this; omega
    have hadd_i := evalOk_pAdd_sz hargi hacc_i hmul_i (hzPref_sz i (le_of_lt hi)) h2_mul
      (by dsimp only [L] at *; omega)
    rw [← hval_succ] at hadd_i
    unfold suffixBitsValStepProg
    exact evalOk_pair hargi hoff_i hadd_i (by
      have := hseqJ_sz (i + 1) (by omega); dsimp only [seqJ] at this; omega)

private theorem succinctYBody_ok {Y : Word → Word} (_fam : SuccinctWordFamily Y)
    (x : Word) {m s : Nat} {T : Word} (hdec : decodeMCSP (Y x) = some (m, T, s))
    (z : Fin m → Bool) (BY ByBody : Nat)
    (hY_len_sz : Nat.size (Y x).length ≤ BY) (hBy : 16 * BY + 4 * m + 32 ≤ ByBody) :
    let j := bitsVal (List.ofFn z)
    EvalOk ByBody
      (.cond (pLt (.comp leadingOnesProg (.const 0)) .inLen)
        (.comp .inBit (pAdd (pAdd (pAdd (.comp leadingOnesProg (.const 0))
          (.comp leadingOnesFromProg (pAdd (.comp leadingOnesProg (.const 0)) (.const 1)))) (.const 2)) .snd))
        (.const 0))
      (wordOracle (Y x)) (Nat.pair BY j) (if decodeTT m T z then 1 else 0) := by
  intro j
  have hj_sz : Nat.size j ≤ m := by simpa using sz_bitsVal (List.ofFn z)
  have hy_B : Nat.size (Nat.pair BY j) ≤ ByBody := sz_pair_of (nat_size_le_self BY) hj_sz (by omega)
  have h1By : 1 ≤ ByBody := by omega
  rcases (decodeMCSP_eq_some_iff (Y x) m s T).mp hdec with
    ⟨hm_eq, hm_lt, hs_eq, hms_le, _, hT_eq⟩
  have hmy_sz : Nat.size m ≤ BY := le_trans (Nat.size_le_size (le_of_lt hm_lt)) hY_len_sz
  have hsy_sz : Nat.size s ≤ BY := le_trans (Nat.size_le_size (by omega)) hY_len_sz
  have hms_sz : Nat.size (m + s) ≤ BY := le_trans (Nat.size_le_size (by omega)) hY_len_sz
  have hoff_sz : Nat.size (m + s + 2) ≤ BY := le_trans (Nat.size_le_size hms_le) hY_len_sz
  have hmy_e : EvalOk ByBody (.comp leadingOnesProg (.const 0)) (wordOracle (Y x)) (Nat.pair BY j) m := by
    rw [hm_eq]
    exact evalOk_comp hy_B (evalOk_const0 (wordOracle (Y x)) (Nat.pair BY j) hy_B)
      (leadingOnesProg_spec (Y x) (by omega))
  have hlenY_e : EvalOk ByBody .inLen (wordOracle (Y x)) (Nat.pair BY j) (Y x).length :=
    evalOk_inLen _ (Nat.pair BY j) hy_B (by simp [wordOracle]; omega)
  have hlt_my := evalOk_pLt_sz hy_B hmy_e hlenY_e hmy_sz hY_len_sz (by omega)
  refine evalOk_cond_ite (m < (Y x).length) hy_B hlt_my (fun _ => ?_) (fun hnot => absurd hm_lt hnot)
  have hm1_e := evalOk_pAdd_sz hy_B hmy_e (evalOk_const1 (wordOracle (Y x)) (Nat.pair BY j) hy_B h1By)
    hmy_sz (sz1_le_of (le_refl 1)) (by omega)
  have hsy_e := evalOk_comp hy_B hm1_e (leadingOnesFromProg_spec (Y x) (m + 1) (by omega) (by omega))
  rw [← hs_eq] at hsy_e
  have hms_e := evalOk_pAdd_sz hy_B hmy_e hsy_e hmy_sz hsy_sz (by omega)
  have hoffY_e := evalOk_pAdd_sz hy_B hms_e (evalOk_const_le' (wordOracle (Y x)) (Nat.pair BY j) 2 hy_B (by omega))
    hms_sz (le_of_eq sz2_eq) (by omega)
  have hj_y : EvalOk ByBody .snd (wordOracle (Y x)) (Nat.pair BY j) j := evalOk_snd_pair hy_B
  have hidx_sz : Nat.size (m + s + 2 + j) ≤ ByBody := by
    have := size_add_le (m + s + 2) j; omega
  have hidx_e := evalOk_pAdd_sz hy_B hoffY_e hj_y hoff_sz hj_sz (by omega)
  have hbit_y := evalOk_comp hy_B hidx_e (evalOk_inBit_word (Y x) (m + s + 2 + j) hidx_sz h1By)
  have hget_eq : (Y x).getD (m + s + 2 + j) false = decodeTT m T z := by
    unfold decodeTT; rw [hT_eq]
    simp only [bitsToFin, List.getD_eq_getElem?_getD, List.getElem?_drop, j]
  rw [hget_eq] at hbit_y; exact hbit_y

/-- Arithmetic budget bounds for `succinctTruthBitProg_spec`. -/
private theorem succ_sub_bounds (a b c n k : Nat) (hc : c ≤ b) (hn : 2 * n + 1 ≤ b) (hk : k ≤ n) :
    8 * (a + b + 13) ≤ 128 * a + 32 * b + 2048 ∧
    8 * (a + b + 13) ≤ 512 * a + (128 * b + 8192) ∧
    2 * (8 * (a + b + 13) + (128 * a + 32 * b + 2048)) ≤ 512 * a + (128 * b + 8192) ∧
    2 * (20 * a + 4 * b + 256) + 8 * (a + c + 4) ≤ 64 * a + (16 * b + 1024) ∧
    2 * ((128 * a + 32 * b + 2048) + n) + 1 ≤ 512 * a + (128 * b + 8192) ∧
    2 * (n + 1 + k) + 1 ≤ 512 * a + (128 * b + 8192) := by
  omega

/-- Correctness of `succinctTruthBitProg fam` on `encodeInputPair x (List.ofFn z)` whenever
`decodeMCSP (Y x) = some (m, T, s)`: returns `1` iff `decodeTT m T z = true`. -/
private theorem succinctTruthBitProg_spec {Y : Word → Word} (fam : SuccinctWordFamily Y)
    (x : Word) {m s : Nat} {T : Word} (hdec : decodeMCSP (Y x) = some (m, T, s))
    (z : Fin m → Bool) :
    EvalOk (stBitConst fam.spaceC fam.spaceK *
      (2 * x.length + 1 + m + 1) ^ stBitDeg fam.spaceK + stBitConst fam.spaceC fam.spaceK)
      (succinctTruthBitProg fam) (wordOracle (encodeInputPair x (List.ofFn z))) 0
      (if decodeTT m T z then 1 else 0) := by
  obtain ⟨reqB, hreqB_def⟩ : ∃ reqB, reqB = stBitConst fam.spaceC fam.spaceK *
      (2 * x.length + 1 + m + 1) ^ stBitDeg fam.spaceK + stBitConst fam.spaceC fam.spaceK := ⟨_, rfl⟩
  rw [← hreqB_def]
  obtain ⟨w, hw_def⟩ : ∃ w, w = encodeInputPair x (List.ofFn z) := ⟨_, rfl⟩
  have hw_len : w.length = 2 * x.length + 1 + m := by simp [hw_def]
  obtain ⟨BY, hBY_eq⟩ : ∃ BY, BY = fam.spaceC * (x.length + 1) ^ fam.spaceK + fam.spaceC := ⟨_, rfl⟩
  obtain ⟨L, hL_eq⟩ : ∃ L, L = w.length := ⟨_, rfl⟩
  have hreqB_ge : 1024 * BY + 256 * L + 64 * (Nat.size fam.spaceC + Nat.size fam.spaceK +
      fam.spaceK * Nat.size (x.length + 1)) + 16384 ≤ reqB := by
    rw [hreqB_def, hBY_eq, hL_eq, hw_len]
    exact succinct_reqB_ge fam.spaceC fam.spaceK x.length m
  clear hreqB_def
  have hreqB_simp : 1024 * BY + 256 * L + 16384 ≤ reqB := le_trans (by omega) hreqB_ge
  have h1B : 1 ≤ reqB := by omega
  have hlen_sz : Nat.size w.length ≤ L := by rw [← hL_eq]; exact nat_size_le_self L
  have hlead_w : leadingOnesCount w = x.length := by simp [hw_def, encodeInputPair, List.append_assoc]
  rw [← hw_def]
  have hn_e : EvalOk reqB (.comp leadingOnesProg (.const 0)) (wordOracle w) 0 x.length := by
    rw [← hlead_w]
    exact evalOk_comp (sz0_le _) (evalOk_const0 (wordOracle w) 0 (sz0_le _)) (leadingOnesProg_spec w (by omega))
  have h2n_e := evalOk_pMul_sz (sz0_le _) (evalOk_const_le' (wordOracle w) 0 2 (sz0_le _) (by omega)) hn_e
    (nat_size_le_self 2) (nat_size_le_self _) (by omega)
  have hoffZ_e := evalOk_pAdd_sz (sz0_le _) h2n_e (evalOk_const1 (wordOracle w) 0 (sz0_le _) h1B)
    (nat_size_le_self _) (sz1_le_of (le_refl 1)) (by omega)
  have hxL : 2 * x.length + 1 ≤ L := by rw [hL_eq, hw_len]; omega
  have hm_sub : L - (2 * x.length + 1) = m := by rw [hL_eq, hw_len]; omega
  have hL_sz : Nat.size L ≤ L := nat_size_le_self L
  have hlen_e : EvalOk reqB .inLen (wordOracle w) 0 L := by
    rw [hL_eq]; exact evalOk_inLen (wordOracle w) 0 (sz0_le _) (by simp [wordOracle]; omega)
  have hle_oz := evalOk_pLe_sz (sz0_le _) hoffZ_e hlen_e (nat_size_le_self _) hL_sz (by omega)
  unfold succinctTruthBitProg
  refine evalOk_cond_ite (2 * x.length + 1 ≤ L) (sz0_le _) hle_oz (fun _ => ?_) (fun hnot => absurd hxL hnot)
  have hmLen_e := evalOk_pSub_sz (sz0_le _) hlen_e hoffZ_e hL_sz (nat_size_le_self _) (by omega)
  rw [hm_sub] at hmLen_e
  let j := bitsVal (List.ofFn z)
  have hj_sz : Nat.size j ≤ m := by simpa using sz_bitsVal (List.ofFn z)
  have hloopJ := suffixBitsVal_loop_ok (reqB := reqB) x z (by rw [← hm_sub]; omega)
  rw [← hw_def] at hloopJ
  have hj_init := evalOk_pair_sz (sz0_le _) hoffZ_e (evalOk_const0 (wordOracle w) 0 (sz0_le _))
    (nat_size_le_self _) (sz0_le 0) (by omega)
  have hj_e := evalOk_projSnd (sz0_le _) (evalOk_comp (sz0_le _)
    (evalOk_pair_sz (sz0_le _) hmLen_e hj_init (nat_size_le_self m)
      (sz_pair_of (sa := 2 * x.length + 1) (sb := 0) (nat_size_le_self _) (sz0_le 0) (le_refl _)) (by omega)) hloopJ)
  have hBY_sz : Nat.size BY ≤ BY := nat_size_le_self BY
  have hby_e : EvalOk reqB
      (pAdd (pMul (.const fam.spaceC)
        (pPow (pAdd (.comp leadingOnesProg (.const 0)) (.const 1)) (.const fam.spaceK)))
        (.const fam.spaceC)) (wordOracle w) 0 BY := by
    rw [hBY_eq]
    exact evalOk_polyExpr (sz0_le _) hn_e (by rw [← hBY_eq]; omega)
  clear hreqB_ge
  let subBY := 64 * BY + (16 * L + 1024)
  let subBX := 512 * BY + (128 * L + 8192)
  have h16384_req : 16384 ≤ reqB := le_trans (Nat.le_add_left _ _) hreqB_simp
  have hsubBY_req : subBY ≤ reqB :=
    le_trans (Nat.add_le_add (Nat.mul_le_mul_right BY (by decide : 64 ≤ 1024))
      (Nat.add_le_add (Nat.mul_le_mul_right L (by decide : 16 ≤ 256)) (by decide : 1024 ≤ 16384)))
      (by rw [← Nat.add_assoc (1024 * BY)]; exact hreqB_simp)
  have hsubBX_req : subBX ≤ reqB :=
    le_trans (Nat.add_le_add (Nat.mul_le_mul_right BY (by decide : 512 ≤ 1024))
      (Nat.add_le_add (Nat.mul_le_mul_right L (by decide : 128 ≤ 256)) (by decide : 8192 ≤ 16384)))
      (by rw [← Nat.add_assoc (1024 * BY)]; exact hreqB_simp)
  have hck : ∀ k ≤ 8192, EvalOk reqB (.const k) (wordOracle w) 0 k := fun k hk =>
    evalOk_const_le' (wordOracle w) 0 k (sz0_le _) (le_trans hk (le_trans (by decide) h16384_req))
  have h16sz : Nat.size 16 = 5 := by decide
  have h64sz : Nat.size 64 = 7 := by decide
  have h128sz : Nat.size 128 = 8 := by decide
  have h512sz : Nat.size 512 = 10 := by decide
  have h1024sz : Nat.size 1024 = 11 := by decide
  have h8192sz : Nat.size 8192 = 14 := by decide
  have h16_sz : Nat.size (16 * L) ≤ L + 5 := by have := size_mul_le 16 L; rw [h16sz] at this; omega
  have h64_sz : Nat.size (64 * BY) ≤ BY + 7 := by have := size_mul_le 64 BY; rw [h64sz] at this; omega
  have h128_sz : Nat.size (128 * L) ≤ L + 8 := by have := size_mul_le 128 L; rw [h128sz] at this; omega
  have h512_sz : Nat.size (512 * BY) ≤ BY + 10 := by have := size_mul_le 512 BY; rw [h512sz] at this; omega
  have h1024_sz : Nat.size (16 * L + 1024) ≤ L + 12 := le_trans (size_add_le (16 * L) 1024) (by omega)
  have h8192_sz : Nat.size (128 * L + 8192) ≤ L + 15 := le_trans (size_add_le (128 * L) 8192) (by omega)
  have hle_req : ∀ a b, a ≤ BY + L + 30 → b ≤ BY + L + 30 → 2 * (a + b) + 1 ≤ reqB := fun a b ha hb =>
    le_trans (by omega : 2 * (a + b) + 1 ≤ 1024 * BY + 256 * L + 16384) hreqB_simp
  have hle0 := fun a b ha hb => le_trans (Nat.le_succ _) (hle_req a b ha hb)
  have hm64_e := evalOk_pMul_sz (sz0_le _) (hck 64 (by decide)) hby_e (le_of_eq h64sz) hBY_sz
    (hle0 7 BY (by omega) (by omega))
  have hm16_e := evalOk_pMul_sz (sz0_le _) (hck 16 (by decide)) hlen_e (le_of_eq h16sz) hL_sz
    (hle0 5 L (by omega) (by omega))
  have ha1024_e := evalOk_pAdd_sz (sz0_le _) hm16_e (hck 1024 (by decide)) h16_sz (le_of_eq h1024sz)
    (hle_req (L + 5) 11 (by omega) (by omega))
  have hsubBY_e := evalOk_pAdd (sz0_le _) hm64_e ha1024_e
    (sz_pair_of h64_sz h1024_sz (hle0 (BY + 7) (L + 12) (by omega) (by omega)))
    (le_trans (nat_size_le_self _) hsubBY_req)
  have hm512_e := evalOk_pMul_sz (sz0_le _) (hck 512 (by decide)) hby_e (le_of_eq h512sz) hBY_sz
    (hle0 10 BY (by omega) (by omega))
  have hm128_e := evalOk_pMul_sz (sz0_le _) (hck 128 (by decide)) hlen_e (le_of_eq h128sz) hL_sz
    (hle0 8 L (by omega) (by omega))
  have ha8192_e := evalOk_pAdd_sz (sz0_le _) hm128_e (hck 8192 (le_refl _)) h128_sz (le_of_eq h8192sz)
    (hle_req (L + 8) 14 (by omega) (by omega))
  have hsubBX_e := evalOk_pAdd (sz0_le _) hm512_e ha8192_e
    (sz_pair_of h512_sz h8192_sz (hle0 (BY + 10) (L + 15) (by omega) (by omega)))
    (le_trans (nat_size_le_self _) hsubBX_req)
  have hsubBY_sz2 : Nat.size subBY ≤ BY + L + 13 := le_trans (size_add_le (64 * BY) (16 * L + 1024)) (by omega)
  clear hck hle_req hle0
  let xBySub := Nat.pair BY subBY
  have hsz_xBySub : Nat.size xBySub ≤ 2 * (BY + L + 13) :=
    sz_pair2 (M := BY + L + 13) (le_trans hBY_sz (by omega)) hsubBY_sz2 (le_refl _)
  let xRest := Nat.pair xBySub j
  have hsz_xRest : Nat.size xRest ≤ 4 * (BY + L + 13) :=
    sz_pair2 (M := 2 * (BY + L + 13)) hsz_xBySub (by omega) (by omega)
  let xArg := Nat.pair x.length xRest
  have hx_sz : Nat.size x.length ≤ 4 * (BY + L + 13) :=
    le_trans (nat_size_le_self _) (by rw [hL_eq, hw_len]; omega)
  have hsz_xArg : Nat.size xArg ≤ 8 * (BY + L + 13) :=
    sz_pair2 (M := 4 * (BY + L + 13)) hx_sz hsz_xRest (by omega)
  rcases succ_sub_bounds BY L 0 x.length 0 (Nat.zero_le _) hxL (Nat.zero_le _) with
    ⟨h8_Bx, h8_le, hBx_sub, _, hLt_sub, _⟩
  have h8_req : 8 * (BY + L + 13) ≤ reqB := le_trans h8_le hsubBX_req
  have hsubX_arg_sz : Nat.size (Nat.pair subBX xArg) ≤ reqB := by
    have := size_pair_le subBX xArg; have := nat_size_le_self subBX; dsimp only [subBX] at *; omega
  have hpair_bs := evalOk_pair (sz0_le _) hby_e hsubBY_e (le_trans hsz_xBySub (le_trans (by omega) h8_req))
  have hpair_bsj := evalOk_pair (sz0_le _) hpair_bs hj_e (le_trans hsz_xRest (le_trans (by omega) h8_req))
  have hpair_xArg := evalOk_pair (sz0_le _) hn_e hpair_bsj (le_trans hsz_xArg h8_req)
  have hsubX_arg := evalOk_pair (sz0_le _) hsubBX_e hpair_xArg hsubX_arg_sz
  let BxBody := 128 * BY + 32 * L + 2048
  let ByBody := 20 * BY + 4 * L + 256
  have hBx_req : BxBody ≤ reqB :=
    le_trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right BY (by decide))
      (Nat.mul_le_mul_right L (by decide))) (by decide)) hreqB_simp
  have hsubBX_lt : subBX < reqB := by
    have hlt : 512 * BY + (128 * L + 8192) < 1024 * BY + 256 * L + 16384 := by
      rw [Nat.add_assoc (1024 * BY)]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right BY (by decide))
        (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right L (by decide)) (by decide))
    exact lt_of_lt_of_le hlt hreqB_simp
  apply evalOk_comp (sz0_le _) hsubX_arg
  apply evalOk_subInput (B_body := BxBody) hBx_req hsubBX_lt .fst
    (.cond (pLt .snd (.comp .fst .fst)) (.comp .inBit (pAdd (pAdd (.comp .fst .fst) (.const 1)) .snd)) (.const 0))
    _ (wordOracle w) xArg x _ hsubX_arg_sz
  · exact evalOk_fst_pair (orc := wordOracle w) (le_trans hsz_xArg h8_le)
  · intro k hk
    have hk_b : Nat.size k ≤ BxBody := hk
    have ha_k : Nat.size (Nat.pair xArg k) ≤ subBX := sz_pair_of hsz_xArg hk_b hBx_sub
    have h1_e := evalOk_fst_pair (orc := wordOracle w) ha_k
    have hn_k := evalOk_projFst ha_k h1_e
    have hk_e := evalOk_snd_pair (orc := wordOracle w) ha_k
    have hlt_kn := evalOk_pLt_sz ha_k hk_e hn_k hk_b (nat_size_le_self _) hLt_sub
    by_cases hkn : k < x.length
    · have hpm := (succ_sub_bounds BY L 0 x.length k (Nat.zero_le _) hxL (Nat.le_of_lt hkn)).2.2.2.2.2
      have hpk : x.length + 1 + k ≤ subBX := le_trans (by omega) hpm
      have h1_subBX : 1 ≤ subBX := le_trans (by omega : 1 ≤ 2 * (x.length + 1 + k) + 1) hpm
      have hn1_e := evalOk_pAdd_sz ha_k hn_k (evalOk_const1 (wordOracle w) _ ha_k h1_subBX)
        (nat_size_le_self _) (sz1_le_of (le_refl 1)) (le_trans (by omega) hpm)
      have hpos_sz : Nat.size (x.length + 1 + k) ≤ subBX := le_trans (nat_size_le_self _) hpk
      have hpos_e := evalOk_pAdd_sz ha_k hn1_e hk_e (nat_size_le_self _) (nat_size_le_self k) hpm
      have hbit_k := evalOk_comp ha_k hpos_e (evalOk_inBit_word w (x.length + 1 + k) hpos_sz h1_subBX)
      rcases evalOk_cond_t hkn ha_k hlt_kn hbit_k with ⟨t, ht⟩
      have hwg : w.getD (x.length + 1 + k) false = x.getD k false := by
        simp only [hw_def, encodeInputPair, List.append_assoc, List.getD_eq_getElem?_getD]
        have hul : (unary x.length).length = x.length + 1 := by simp [unary]
        rw [List.getElem?_append_right (by omega), hul, Nat.add_sub_cancel_left, List.getElem?_append_left hkn]
      exact ⟨_, t, ht, by rw [hwg]; cases x.getD k false <;> simp⟩
    · rcases evalOk_cond_f hkn ha_k hlt_kn (evalOk_const0 (wordOracle w) (Nat.pair xArg k) ha_k) with ⟨t, ht⟩
      have hgf : x.getD k false = false := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hkn), Option.getD_none]
      exact ⟨0, t, ht, by rw [hgf]; simp⟩
  · have hxa_B : Nat.size xArg ≤ BxBody := le_trans hsz_xArg h8_Bx
    have hxRest_e : EvalOk BxBody .snd (wordOracle x) xArg xRest := evalOk_snd_pair hxa_B
    have hxBySub_e := evalOk_projFst hxa_B hxRest_e
    have hxBy_e := evalOk_projFst hxa_B hxBySub_e
    have hxSubBY_e := evalOk_projSnd hxa_B hxBySub_e
    have hxJ_e := evalOk_projSnd hxa_B hxRest_e
    have hyArg_sz : Nat.size (Nat.pair BY j) ≤ 2 * (BY + L) :=
      sz_pair_of (sa := BY) (sb := L) hBY_sz (le_trans hj_sz (by rw [← hm_sub]; exact Nat.sub_le _ _)) (le_refl _)
    have hsubY_arg_sz : Nat.size (Nat.pair subBY (Nat.pair BY j)) ≤ BxBody := by
      have h1 := size_pair_le subBY (Nat.pair BY j)
      have h2 : 2 * max (Nat.size subBY) (Nat.size (Nat.pair BY j)) ≤ 128 * BY + 32 * L + 2048 := by omega
      exact le_trans h1 h2
    have hsubY_arg := evalOk_pair hxa_B hxSubBY_e
      (evalOk_pair hxa_B hxBy_e hxJ_e (le_trans hyArg_sz (by dsimp only [BxBody]; omega))) hsubY_arg_sz
    have hY_len_sz : Nat.size (Y x).length ≤ BY := by rw [hBY_eq]; exact fam.size_len_le x
    apply evalOk_comp hxa_B hsubY_arg
    have hBY_sub : BY ≤ subBY :=
      le_trans (Nat.le_mul_of_pos_left BY (by decide)) (Nat.le_add_right _ _)
    have hBy_Bx : ByBody ≤ BxBody :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right BY (by decide))
        (Nat.mul_le_mul_right L (by decide))) (by decide)
    have hsubY_Bx : subBY < BxBody := by
      dsimp only [subBY, BxBody]; rw [Nat.add_assoc (128 * BY)]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right BY (by decide))
        (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right L (by decide)) (by decide))
    have hBy_sub : 2 * ByBody + 8 * (BY + Nat.size j + 4) ≤ subBY :=
      (succ_sub_bounds BY L (Nat.size j) x.length 0
        (le_trans hj_sz (by rw [← hm_sub]; exact Nat.sub_le _ _)) hxL (Nat.zero_le _)).2.2.2.1
    exact evalOk_succinctYSubInput fam x BY j subBY ByBody BxBody hBY_eq
      hBY_sub hBy_Bx hsubY_Bx hBy_sub hsubY_arg_sz hY_len_sz _ _
      (succinctYBody_ok fam x hdec z BY ByBody hY_len_sz (by dsimp only [ByBody]; omega))

/-- Threshold polynomial constant for `ahk17_succinct_mcsp_any_pspace_oracle_in_pspace`. -/
private def succThConst (cA kA cY : Nat) : Nat :=
  cA * (2 * cY + 2) ^ kA + cA

/-- Threshold polynomial degree for `ahk17_succinct_mcsp_any_pspace_oracle_in_pspace`. -/
private def succThDeg (kA kY : Nat) : Nat :=
  kA * (kY + 1)

/-- Sub-input budget polynomial constant for `ahk17_succinct_mcsp_any_pspace_oracle_in_pspace`. -/
private def succCSub (cBody cY cTh : Nat) : Nat :=
  4 * (cBody + cY + cTh + 64)

/-- Sub-input budget polynomial degree for `ahk17_succinct_mcsp_any_pspace_oracle_in_pspace`. -/
private def succKSub (kBody kY kTh : Nat) : Nat :=
  max kBody (max kY kTh) + 1

/-- Top-level polynomial constant for `ahk17_succinct_mcsp_any_pspace_oracle_in_pspace`. -/
private def succCTot (cY kY cTh kTh cSub kSub : Nat) : Nat :=
  4 * cSub + 16 * (kSub + 2) *
    (Nat.size cY + Nat.size kY + Nat.size cTh + Nat.size kTh +
     Nat.size cSub + Nat.size kSub + 16) + 64

private theorem succinct_th_bound (cA kA cY kY n m : Nat) (hm : m ≤ cY * (n + 1) ^ kY + cY) :
    cA * (n + m + 1) ^ kA + cA ≤ succThConst cA kA cY * (n + 1) ^ succThDeg kA kY + succThConst cA kA cY := by
  have h1 : n + m + 1 ≤ (2 * cY + 2) * (n + 1) ^ (kY + 1) := by
    have hp1 : 1 ≤ (n + 1) ^ kY := Nat.one_le_pow _ _ (by omega)
    have hby1 : m ≤ 2 * cY * (n + 1) ^ kY := by
      have hle := Nat.le_mul_of_pos_right cY (by omega : 0 < (n + 1) ^ kY)
      have h2e : 2 * cY * (n + 1) ^ kY = cY * (n + 1) ^ kY + cY * (n + 1) ^ kY := by
        rw [Nat.two_mul, Nat.add_mul]
      omega
    have hpk : (n + 1) ^ kY ≤ (n + 1) ^ (kY + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hn1 : n + 1 ≤ (n + 1) ^ (kY + 1) := Nat.le_self_pow (by omega) (n + 1)
    have hby2 : m ≤ 2 * cY * (n + 1) ^ (kY + 1) := le_trans hby1 (Nat.mul_le_mul_left _ hpk)
    have hexp : (2 * cY + 2) * (n + 1) ^ (kY + 1) =
        2 * cY * (n + 1) ^ (kY + 1) + 2 * (n + 1) ^ (kY + 1) := by
      rw [Nat.add_mul]
    omega
  have h2 : (n + m + 1) ^ kA ≤ (2 * cY + 2) ^ kA * (n + 1) ^ (kA * (kY + 1)) := by
    have := Nat.pow_le_pow_left h1 kA
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (kY + 1) kA] at this
    exact this
  have h3 := Nat.mul_le_mul_left cA h2
  rw [← Nat.mul_assoc] at h3
  dsimp only [succThConst, succThDeg]
  have hP1 : 1 ≤ (n + 1) ^ (kA * (kY + 1)) := Nat.one_le_pow _ _ (by omega)
  have hca : cA * (2 * cY + 2) ^ kA * (n + 1) ^ (kA * (kY + 1)) ≤
      (cA * (2 * cY + 2) ^ kA + cA) * (n + 1) ^ (kA * (kY + 1)) :=
    Nat.mul_le_mul_right _ (by omega)
  exact Nat.add_le_add (le_trans h3 hca) (Nat.le_add_left cA _)

/-- **Succinct `MCSP^A` Collapse for Any `PSPACE` Complete Oracle
(`ahk17_succinct_mcsp_any_pspace_oracle_in_pspace`):**
For every `A ∈ PSPACE` satisfying `PolyOracleComplete A` and every `SuccinctWordFamily Y`, the
succinct composition `x ↦ OracleMCSP A (Y x)` belongs to `InPSPACE`. -/
theorem ahk17_succinct_mcsp_any_pspace_oracle_in_pspace {A : Oracle} {Y : Word → Word}
    (fam : SuccinctWordFamily Y)
    (hA : InPSPACE (fun w => A w = true))
    (hComp : PolyOracleComplete A) :
    InPSPACE (fun x => OracleMCSP A (Y x)) := by
  rcases hA with ⟨cO, kO, pO, hA⟩
  rcases hComp (succinctTruthBitProg fam) (stBitConst fam.spaceC fam.spaceK) (stBitDeg fam.spaceK)
    with ⟨cA, kA, hCirc⟩
  let cTh := succThConst cA kA fam.spaceC
  let kTh := succThDeg kA fam.spaceK
  let cBody := mcspBudgetConst cO kO fam.spaceC cTh
  let kBody := mcspBudgetDeg kO fam.spaceK kTh
  let cSub := succCSub cBody fam.spaceC cTh
  let kSub := succKSub kBody fam.spaceK kTh
  let kTot := kSub + 1
  let cTot := succCTot fam.spaceC fam.spaceK cTh kTh cSub kSub
  let yBitP : SpaceProg :=
    .cond (pLt .snd (pPow2 (.comp .fst .fst))) (.comp fam.bitProg .snd) (.const 0)
  let byP : SpaceProg := polyBoundProg fam.spaceC fam.spaceK
  let thP : SpaceProg := polyBoundProg cTh kTh
  let subBP : SpaceProg := polyBoundProg cSub kSub
  let topP : SpaceProg :=
    .comp (.subInput (.comp fam.lenProg (.const 0)) yBitP (mcspBoundedDeciderProg pO cO kO))
      (.pair subBP (.pair byP thP))
  refine ⟨cTot, kTot, topP, fun x => ?_⟩
  let n := x.length
  let BY := fam.spaceC * (n + 1) ^ fam.spaceK + fam.spaceC
  let TH := cTh * (n + 1) ^ kTh + cTh
  let BBody := cBody * (n + 1) ^ kBody + cBody
  let BSub := cSub * (n + 1) ^ kSub + cSub
  let BTot := cTot * (n + 1) ^ kTot + cTot
  have hkY_sub : fam.spaceK ≤ kSub := by dsimp only [kSub, succKSub]; omega
  have hkTh_sub : kTh ≤ kSub := by dsimp only [kSub, succKSub]; omega
  have hkBody_sub : kBody ≤ kSub := by dsimp only [kSub, succKSub]; omega
  have hkSub_tot : kSub ≤ kTot := by dsimp only [kTot]; omega
  have hkTot_pos : 1 ≤ kTot := by dsimp only [kTot]; omega
  have hcSub_eq : cSub = 4 * (cBody + fam.spaceC + cTh + 64) := rfl
  have hcTot_ge : 4 * cSub + 64 ≤ cTot := by dsimp only [cTot, succCTot]; omega
  have hP_tot : 1 ≤ (n + 1) ^ kTot := Nat.one_le_pow _ _ (by omega)
  have hP_sub : 1 ≤ (n + 1) ^ kSub := Nat.one_le_pow _ _ (by omega)
  have hBY_le_sub : BY ≤ BSub := by
    have := poly_linear_le (n := n) (a := 1) (b := 0) (c₁ := fam.spaceC) (c₂ := cSub)
      (k₁ := fam.spaceK) (k₂ := kSub) (by omega) hkY_sub
    dsimp only [BY, BSub]; omega
  have hTH_le_sub : TH ≤ BSub := by
    have := poly_linear_le (n := n) (a := 1) (b := 0) (c₁ := cTh) (c₂ := cSub)
      (k₁ := kTh) (k₂ := kSub) (by omega) hkTh_sub
    dsimp only [TH, BSub]; omega
  have hBBody_le_sub : 4 * BBody + 4 * BY + 4 * TH + 64 ≤ BSub := by
    have h1 : BBody ≤ cBody * (n + 1) ^ kSub + cBody := by
      have := poly_linear_le (n := n) (a := 1) (b := 0) (c₁ := cBody) (c₂ := cBody)
        (k₁ := kBody) (k₂ := kSub) (by omega) hkBody_sub
      dsimp only [BBody]; omega
    have h2 : BY ≤ fam.spaceC * (n + 1) ^ kSub + fam.spaceC := by
      have := poly_linear_le (n := n) (a := 1) (b := 0) (c₁ := fam.spaceC) (c₂ := fam.spaceC)
        (k₁ := fam.spaceK) (k₂ := kSub) (by omega) hkY_sub
      dsimp only [BY]; omega
    have h3 : TH ≤ cTh * (n + 1) ^ kSub + cTh := by
      have := poly_linear_le (n := n) (a := 1) (b := 0) (c₁ := cTh) (c₂ := cTh)
        (k₁ := kTh) (k₂ := kSub) (by omega) hkTh_sub
      dsimp only [TH]; omega
    have hexp : BSub = 4 * (cBody * (n + 1) ^ kSub + cBody) +
        4 * (fam.spaceC * (n + 1) ^ kSub + fam.spaceC) +
        4 * (cTh * (n + 1) ^ kSub + cTh) + 256 * (n + 1) ^ kSub + 256 := by
      dsimp only [BSub]; rw [hcSub_eq]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
      omega
    have h64 : 64 ≤ 256 * (n + 1) ^ kSub := by
      have := Nat.le_mul_of_pos_right 256 hP_sub; omega
    omega
  have hSub_lt_tot : BSub < BTot := by
    have h1 : BSub ≤ cSub * (n + 1) ^ kTot + cSub := by
      have := poly_linear_le (n := n) (a := 1) (b := 0) (c₁ := cSub) (c₂ := cSub)
        (k₁ := kSub) (k₂ := kTot) (by omega) hkSub_tot
      dsimp only [BSub]; omega
    have h2 : cSub * (n + 1) ^ kTot + cSub < cTot * (n + 1) ^ kTot + cTot := by
      have hmul := Nat.mul_le_mul_right ((n + 1) ^ kTot) (show cSub + 1 ≤ cTot by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    exact lt_of_le_of_lt h1 h2
  have hBBody_le_tot : BBody ≤ BTot := by omega
  have hcTot_poly : ∀ a b : Nat,
      a + b + 8 ≤ Nat.size fam.spaceC + Nat.size fam.spaceK + Nat.size cTh + Nat.size kTh +
        Nat.size cSub + Nat.size kSub + 16 →
      16 * (kTot + 1) * (a + b + 8) ≤ cTot := by
    intro a b hab
    have h1 : 16 * (kSub + 2) * (a + b + 8) ≤
        16 * (kSub + 2) * (Nat.size fam.spaceC + Nat.size fam.spaceK + Nat.size cTh +
          Nat.size kTh + Nat.size cSub + Nat.size kSub + 16) :=
      Nat.mul_le_mul_left _ hab
    have hkt : kTot + 1 = kSub + 2 := rfl
    rw [hkt]; dsimp only [cTot, succCTot]; omega
  have hpoly_BY : 4 * (fam.spaceK * Nat.size (n + 1) + Nat.size fam.spaceC +
      Nat.size fam.spaceK + Nat.size n + 4) ≤ BTot :=
    poly_budget_for_polyBound (le_trans hkY_sub hkSub_tot) hkTot_pos (hcTot_poly _ _ (by omega))
  have hpoly_TH : 4 * (kTh * Nat.size (n + 1) + Nat.size cTh +
      Nat.size kTh + Nat.size n + 4) ≤ BTot :=
    poly_budget_for_polyBound (le_trans hkTh_sub hkSub_tot) hkTot_pos (hcTot_poly _ _ (by omega))
  have hpoly_Sub : 4 * (kSub * Nat.size (n + 1) + Nat.size cSub +
      Nat.size kSub + Nat.size n + 4) ≤ BTot :=
    poly_budget_for_polyBound hkSub_tot hkTot_pos (hcTot_poly _ _ (by omega))
  have hby_e : EvalOk BTot byP (wordOracle x) 0 BY :=
    polyBoundProg_spec fam.spaceC fam.spaceK (wordOracle x) 0 (sz0_le _)
      (by simpa [wordOracle] using hpoly_BY)
  have hth_e : EvalOk BTot thP (wordOracle x) 0 TH :=
    polyBoundProg_spec cTh kTh (wordOracle x) 0 (sz0_le _) (by simpa [wordOracle] using hpoly_TH)
  have hsubB_e : EvalOk BTot subBP (wordOracle x) 0 BSub :=
    polyBoundProg_spec cSub kSub (wordOracle x) 0 (sz0_le _) (by simpa [wordOracle] using hpoly_Sub)
  let innerArg := Nat.pair BY TH
  have hsz_inner : Nat.size innerArg ≤ 2 * (BY + TH) := sz_pair_self (le_refl _)
  have hsz_topArg : Nat.size (Nat.pair BSub innerArg) ≤ BTot := by
    have := size_pair_le BSub innerArg; have := nat_size_le_self BSub
    have h1 : 4 * BSub ≤ BTot := by
      have := poly_linear_le (n := n) (a := 4) (b := 0) (c₁ := cSub) (c₂ := cTot)
        (k₁ := kSub) (k₂ := kTot) (by dsimp only [cTot]; omega) (by dsimp only [kTot]; omega)
      dsimp only [BSub, BTot] at *; omega
    omega
  have htopArg_e := evalOk_pair (sz0_le _) hsubB_e
    (evalOk_pair (sz0_le _) hby_e hth_e (by dsimp only [innerArg] at hsz_inner; omega)) hsz_topArg
  have hY_len_sz : Nat.size (Y x).length ≤ BY := fam.size_len_le x
  have hth_sound : ∀ m T s, decodeMCSP (Y x) = some (m, T, s) → TH ≤ s →
      HasOracleCircuit A m (decodeTT m T) s := by
    intro m T s hdec hTH_le
    have hfun_eq : (fun z : Fin m → Bool =>
        match evalST (stBitConst fam.spaceC fam.spaceK *
            (2 * x.length + 1 + m + 1) ^ stBitDeg fam.spaceK +
            stBitConst fam.spaceC fam.spaceK)
          (succinctTruthBitProg fam) (wordOracle (encodeInputPair x (List.ofFn z))) 0 with
        | some (v, _) => decide (v ≠ 0)
        | none => false) = decodeTT m T := by
      funext z; rcases succinctTruthBitProg_spec fam x hdec z with ⟨t, ht⟩
      rw [ht]; cases decodeTT m T z <;> simp
    have hcirc0 : HasOracleCircuit A m (decodeTT m T) (cA * (x.length + m + 1) ^ kA + cA) := by
      convert hCirc x m using 1; exact hfun_eq.symm
    have hm_le_BY : m ≤ BY := by
      have h1 := (decodeMCSP_eq_some_iff (Y x) m s T).mp hdec
      have hsz : m + 1 ≤ Nat.size (Y x).length := by
        rw [← size_two_pow m]; exact Nat.size_le_size (by omega : 2 ^ m ≤ (Y x).length)
      omega
    exact hasOracleCircuit_mono_size
      (le_trans (succinct_th_bound cA kA fam.spaceC fam.spaceK n m hm_le_BY) hTH_le) hcirc0
  have hBBody_ge : 32 * (cO * (TH + 1) ^ kO + cO) +
      128 * (BY + Nat.size (Y x).length + (TH + 1) * (2 * Nat.size (BY + TH + 1) + 6) +
        Nat.size cO + Nat.size kO + kO * Nat.size (TH + 1) + 32) ≤ BBody :=
    mcsp_budget_poly_bound cO kO fam.spaceC fam.spaceK cTh kTh n (Nat.size (Y x).length) hY_len_sz
  rcases mcspBoundedDeciderProg_spec hA (Y x) hY_len_sz hth_sound hBBody_ge with ⟨v, hbody_ok, hv_iff⟩
  have hsub_ok := evalOk_succinctYSubInput fam x BY TH BSub BBody BTot rfl
    hBY_le_sub hBBody_le_tot hSub_lt_tot
    (by have hTH_le_B : 128 * TH ≤ BBody := by
          have := Nat.le_mul_of_pos_right (TH + 1) (by omega : 0 < 2 * Nat.size (BY + TH + 1) + 6)
          omega
        have := nat_size_le_self TH; omega)
    hsz_topArg hY_len_sz (mcspBoundedDeciderProg pO cO kO) v hbody_ok
  rcases evalOk_comp (sz0_le _) htopArg_e hsub_ok with ⟨t, ht⟩
  exact ⟨v, t, ht, hv_iff⟩

/-- **Succinct `MCSP^{QBF}` Collapse (`ahk17_succinct_mcsp_qbf_in_pspace`):**
For every `SuccinctWordFamily Y`, `x ↦ OracleMCSP qbfOracle (Y x)` belongs to `InPSPACE`. -/
theorem ahk17_succinct_mcsp_qbf_in_pspace {Y : Word → Word} (fam : SuccinctWordFamily Y) :
    InPSPACE (fun x => OracleMCSP qbfOracle (Y x)) :=
  ahk17_succinct_mcsp_any_pspace_oracle_in_pspace fam qbfOracle_in_pspace qbfOracle_polyOracleComplete

/-! ## Section 2: Succinct Padding, Unconditional Non-Completeness, and `NEXP ⊆ PSPACE` Collapse -/

/-- Exponentially padded encoding of `x` with `P` trailing `true` bits:
`unary x.length ++ x ++ List.replicate P true`. -/
def encodePad (x : Word) (P : Nat) : Word :=
  unary x.length ++ x ++ List.replicate P true

/-- Length of `encodePad x P`. -/
@[simp] theorem encodePad_length (x : Word) (P : Nat) :
    (encodePad x P).length = 2 * x.length + 1 + P := by
  simp [encodePad, unary]; omega

/-- Exponentially padded word family `x ↦ encodePad x (2 ^ (c * (|x| + 1) ^ k + c))`. -/
def padFamily (c k : Nat) (x : Word) : Word :=
  encodePad x (2 ^ (c * (x.length + 1) ^ k + c))

/-- Length of `padFamily c k x`. -/
@[simp] theorem padFamily_length (c k : Nat) (x : Word) :
    (padFamily c k x).length = 2 * x.length + 1 + 2 ^ (c * (x.length + 1) ^ k + c) := by
  simp [padFamily]

/-- `encodePad` is injective in `(x, P)` when `P` is a function of `x.length`. -/
theorem padFamily_injective (c k : Nat) : Function.Injective (padFamily c k) := by
  intro x₁ x₂ h
  have hp1 : parseUnary (padFamily c k x₁) =
      some (x₁.length, x₁ ++ List.replicate (2 ^ (c * (x₁.length + 1) ^ k + c)) true) := by
    simp [padFamily, encodePad, List.append_assoc, parseUnary_unary]
  have hp2 : parseUnary (padFamily c k x₂) =
      some (x₂.length, x₂ ++ List.replicate (2 ^ (c * (x₂.length + 1) ^ k + c)) true) := by
    simp [padFamily, encodePad, List.append_assoc, parseUnary_unary]
  rw [h] at hp1
  have heq := Option.some.inj (hp1.symm.trans hp2)
  have hlen : x₁.length = x₂.length := (Prod.mk.inj heq).1
  have htail : x₁ ++ List.replicate (2 ^ (c * (x₁.length + 1) ^ k + c)) true =
      x₂ ++ List.replicate (2 ^ (c * (x₂.length + 1) ^ k + c)) true := (Prod.mk.inj heq).2
  have htake := congrArg (List.take x₁.length) htail
  rw [List.take_left, hlen, List.take_left] at htake
  exact htake

/-- Bit-level specification of `encodePad x P`. -/
private theorem encodePad_getD (x : Word) (P j : Nat) :
    (encodePad x P).getD j false =
      if j < x.length then true
      else if j = x.length then false
      else if j < 2 * x.length + 1 then x.getD (j - (x.length + 1)) false
      else if j < 2 * x.length + 1 + P then true
      else false := by
  unfold encodePad
  simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  have hul : (unary x.length).length = x.length + 1 := by simp [unary]
  by_cases h1 : j < x.length
  · simp only [h1, ↓reduceIte]
    rw [List.getElem?_append_left (by omega)]
    unfold unary
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
    simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : j = x.length
    · subst h2; simp only [↓reduceIte]
      rw [List.getElem?_append_left (by omega)]
      unfold unary; rw [List.getElem?_append_right (by simp)]; simp
    · simp only [h2, ↓reduceIte]
      rw [List.getElem?_append_right (by omega), hul]
      by_cases h3 : j < 2 * x.length + 1
      · simp only [h3, ↓reduceIte]; rw [List.getElem?_append_left (by omega)]
      · simp only [h3, ↓reduceIte]; rw [List.getElem?_append_right (by omega)]
        by_cases h4 : j < 2 * x.length + 1 + P
        · simp only [h4, ↓reduceIte]; rw [List.getElem?_replicate]
          simp [show j - (x.length + 1) - x.length < P by omega]
        · simp only [h4, ↓reduceIte]; rw [List.getElem?_replicate]
          simp [show ¬ (j - (x.length + 1) - x.length < P) by omega]

/-- Explicit polynomial constant for `padFamily_succinct`. -/
private def padSuccC (c k : Nat) : Nat :=
  8 * (c + 1) + 16 * (k + 2) * (Nat.size c + Nat.size k + 8) + 64

/-- Explicit polynomial degree for `padFamily_succinct`. -/
private def padSuccK (k : Nat) : Nat := k + 1

private theorem padSucc_budget_ok (c k n : Nat) :
    let E := c * (n + 1) ^ k + c
    let B := padSuccC c k * (n + 1) ^ padSuccK k + padSuccC c k
    8 * E + 8 * n + 64 ≤ B ∧
    4 * (k * Nat.size (n + 1) + Nat.size c + Nat.size k + Nat.size n + 4) ≤ B := by
  intro E B
  have hP1 : 1 ≤ (n + 1) ^ padSuccK k := Nat.one_le_pow _ _ (by omega)
  have hn1 : n + 1 ≤ (n + 1) ^ padSuccK k := Nat.le_self_pow (by unfold padSuccK; omega) (n + 1)
  have hE_le : E ≤ c * (n + 1) ^ padSuccK k + c := by
    have := poly_linear_le (n := n) (a := 1) (b := 0) (c₁ := c) (c₂ := c)
      (k₁ := k) (k₂ := padSuccK k) (by omega) (by unfold padSuccK; omega)
    dsimp only [E]; omega
  have hB_ge : 8 * E + 8 * n + 64 ≤ B := by
    have hmul : (8 * c + 8 + 64) * (n + 1) ^ padSuccK k ≤ padSuccC c k * (n + 1) ^ padSuccK k :=
      Nat.mul_le_mul_right _ (by unfold padSuccC; omega)
    have h8c : 8 * c + 64 ≤ padSuccC c k := by unfold padSuccC; omega
    have h8e : 8 * E + 8 * n + 64 ≤ (8 * c + 8 + 64) * (n + 1) ^ padSuccK k + (8 * c + 64) := by
      have hexp : (8 * c + 8 + 64) * (n + 1) ^ padSuccK k =
          8 * (c * (n + 1) ^ padSuccK k) + 8 * (n + 1) ^ padSuccK k + 64 * (n + 1) ^ padSuccK k := by
        simp only [Nat.add_mul, Nat.mul_assoc]
      have h64 : 64 ≤ 64 * (n + 1) ^ padSuccK k := Nat.le_mul_of_pos_right 64 hP1
      omega
    dsimp only [B]; omega
  have hpoly : 4 * (k * Nat.size (n + 1) + Nat.size c + Nat.size k + Nat.size n + 4) ≤ B :=
    poly_budget_for_polyBound (by unfold padSuccK; omega) (by unfold padSuccK; omega)
      (by simp only [padSuccC, padSuccK]; rw [show k + 1 + 1 = k + 2 by omega]; omega)
  exact ⟨hB_ge, hpoly⟩

/-- Every exponential padding family `padFamily c k` is a `SuccinctWordFamily`. -/
def padFamily_succinct (c k : Nat) : SuccinctWordFamily (padFamily c k) where
  lenProg := pAdd (pAdd (pMul (.const 2) .inLen) (.const 1)) (pPow2 (polyBoundProg c k))
  bitProg :=
    let limP := pAdd (pAdd (pMul (.const 2) .inLen) (.const 4)) (polyBoundProg c k)
    let lenP := pAdd (pAdd (pMul (.const 2) .inLen) (.const 1)) (pPow2 (polyBoundProg c k))
    .cond (pLe (pNatSize .id) limP)
      (.cond (pLt .id .inLen) (.const 1)
        (.cond (pEq .id .inLen) (.const 0)
          (.cond (pLt .id (pAdd (pMul (.const 2) .inLen) (.const 1)))
            (.comp .inBit (pSub .id (pAdd .inLen (.const 1))))
            (.cond (pLt .id lenP) (.const 1) (.const 0)))))
      (.const 0)
  spaceC := padSuccC c k
  spaceK := padSuccK k
  len_ok := fun x => by
    let n := x.length; let E := c * (n + 1) ^ k + c
    let B := padSuccC c k * (n + 1) ^ padSuccK k + padSuccC c k
    rcases padSucc_budget_ok c k n with ⟨hB_ge, hpoly⟩
    have h1B : 1 ≤ B := by omega
    have hlen_e : EvalOk B .inLen (wordOracle x) 0 n :=
      evalOk_inLen _ 0 (sz0_le _) (le_trans (nat_size_le_self n) (by omega))
    have h2n_e := evalOk_pMul_sz (sz0_le _) (evalOk_const_le' (wordOracle x) 0 2 (sz0_le _) (by omega))
      hlen_e (nat_size_le_self 2) (nat_size_le_self n) (by omega)
    have h2n1_e := evalOk_pAdd_sz (sz0_le _) h2n_e (evalOk_const1 (wordOracle x) 0 (sz0_le _) h1B)
      (nat_size_le_self _) (sz1_le_of (le_refl 1)) (by omega)
    have hE_e : EvalOk B (polyBoundProg c k) (wordOracle x) 0 E :=
      polyBoundProg_spec c k (wordOracle x) 0 (sz0_le _) (by simpa [wordOracle] using hpoly)
    have hpow_e := evalOk_pPow2 (sz0_le _) hE_e (by omega)
    have hres := evalOk_pAdd (sz0_le _) h2n1_e hpow_e
      (sz_pair_of (nat_size_le_self _) (by rw [size_two_pow]) (by omega))
      (by have := size_add_le (2 * n + 1) (2 ^ E); rw [size_two_pow] at this
          have := nat_size_le_self (2 * n + 1); omega)
    simpa [padFamily_length, n, E] using hres
  bit_ok := fun x j hj => by
    let n := x.length; let E := c * (n + 1) ^ k + c
    let B := padSuccC c k * (n + 1) ^ padSuccK k + padSuccC c k
    rcases padSucc_budget_ok c k n with ⟨hB_ge, hpoly⟩
    have h1B : 1 ≤ B := by omega
    have hsz_j : Nat.size j ≤ B := hj
    let c0 := evalOk_const0 (wordOracle x) j hsz_j
    let c1 := evalOk_const1 (wordOracle x) j hsz_j h1B
    have h2szB : 2 * Nat.size B ≤ B := two_mul_size_le_of_ge (by omega)
    have hsz_szj : Nat.size (Nat.size j) ≤ Nat.size B := Nat.size_le_size hsz_j
    have hlen_e : EvalOk B .inLen (wordOracle x) j n :=
      evalOk_inLen _ j hsz_j (le_trans (nat_size_le_self n) (by omega))
    have h2n_e := evalOk_pMul_sz hsz_j (evalOk_const_le' (wordOracle x) j 2 hsz_j (by omega))
      hlen_e (nat_size_le_self 2) (nat_size_le_self n) (by omega)
    have h2n4_e := evalOk_pAdd_sz hsz_j h2n_e (evalOk_const_le' (wordOracle x) j 4 hsz_j (by omega))
      (nat_size_le_self _) (nat_size_le_self 4) (by omega)
    have hE_e : EvalOk B (polyBoundProg c k) (wordOracle x) j E :=
      polyBoundProg_spec c k (wordOracle x) j hsz_j (by simpa [wordOracle] using hpoly)
    have hlim_e := evalOk_pAdd_sz hsz_j h2n4_e hE_e (nat_size_le_self _) (nat_size_le_self E) (by omega)
    have hns_e : EvalOk B (pNatSize .id) (wordOracle x) j (Nat.size j) :=
      evalOk_pUn (op := .natSize) hsz_j (evalOk_id _ j hsz_j) (by simp [evalBinOp]; omega)
    have hguard_e := evalOk_pLe hsz_j hns_e hlim_e
      (by have := size_pair_le (Nat.size j) (2 * n + 4 + E)
          have := nat_size_le_self (2 * n + 4 + E); omega) h1B
    refine (fun h => let ⟨t, ht⟩ := h; ⟨_, t, ht, by cases (padFamily c k x).getD j false <;> simp⟩)
      (?_ : EvalOk B _ (wordOracle x) j (if (padFamily c k x).getD j false then 1 else 0))
    refine evalOk_cond_ite (Nat.size j ≤ 2 * n + 4 + E) hsz_j hguard_e (fun hlim => ?_) (fun hlim => ?_)
    · have hid_e := evalOk_id (wordOracle x) j hsz_j
      have hlt1 := evalOk_pLt_sz hsz_j hid_e hlen_e hlim (nat_size_le_self n) (by omega)
      refine evalOk_cond_ite (j < n) hsz_j hlt1 (fun h1 => ?_) (fun h1 => ?_)
      · have hg : (padFamily c k x).getD j false = true := by
          unfold padFamily; rw [encodePad_getD]; simp [show j < x.length from h1]
        rw [hg]; exact c1
      · have heq1 := evalOk_pEq_sz hsz_j hid_e hlen_e hlim (nat_size_le_self n) (by omega)
        refine evalOk_cond_beq hsz_j heq1 (fun h2 => ?_) (fun h2 => ?_)
        · have hg : (padFamily c k x).getD n false = false := by
            unfold padFamily; rw [encodePad_getD]; simp [n]
          rw [← h2] at hg; rw [hg]; exact c0
        · have h2n1_e := evalOk_pAdd_sz hsz_j h2n_e c1 (nat_size_le_self _) (sz1_le_of (le_refl 1)) (by omega)
          have hlt3 := evalOk_pLt_sz hsz_j hid_e h2n1_e hlim (nat_size_le_self _) (by omega)
          refine evalOk_cond_ite (j < 2 * n + 1) hsz_j hlt3 (fun h3 => ?_) (fun h3 => ?_)
          · have hn1_e := evalOk_pAdd_sz hsz_j hlen_e c1 (nat_size_le_self n) (sz1_le_of (le_refl 1)) (by omega)
            have hsub_sz : Nat.size (j - (n + 1)) ≤ B := le_trans (Nat.size_le_size (Nat.sub_le j (n + 1))) hsz_j
            have hsub_e := evalOk_pSub_sz hsz_j hid_e hn1_e hlim (nat_size_le_self _) (by omega)
            have hbit_e := evalOk_comp hsz_j hsub_e (evalOk_inBit_word x (j - (n + 1)) hsub_sz h1B)
            have hg : (padFamily c k x).getD j false = x.getD (j - (n + 1)) false := by
              unfold padFamily; rw [encodePad_getD]
              simp [show ¬ j < x.length by omega, show j ≠ x.length from h2,
                show j < 2 * x.length + 1 from h3, n]
            rwa [hg]
          · have hpow_e := evalOk_pPow2 hsz_j hE_e (by omega)
            have hlenP_sz : Nat.size (2 * n + 1 + 2 ^ E) ≤ 2 * n + 3 + E := by
              have := size_add_le (2 * n + 1) (2 ^ E); rw [size_two_pow] at this
              have := nat_size_le_self (2 * n + 1); omega
            have hlenP_e := evalOk_pAdd hsz_j h2n1_e hpow_e
              (sz_pair_of (nat_size_le_self _) (by rw [size_two_pow]) (by omega))
              (by omega)
            have hlt4 := evalOk_pLt_sz hsz_j hid_e hlenP_e hlim hlenP_sz (by omega)
            refine evalOk_cond_ite (j < 2 * n + 1 + 2 ^ E) hsz_j hlt4 (fun h4 => ?_) (fun h4 => ?_)
            · have hg : (padFamily c k x).getD j false = true := by
                unfold padFamily; rw [encodePad_getD]
                dsimp only [n, E] at h1 h2 h3 h4; simp [h1, h2, h3, h4]
              rw [hg]; exact c1
            · have hg : (padFamily c k x).getD j false = false := by
                unfold padFamily; rw [encodePad_getD]
                dsimp only [n, E] at h1 h2 h3 h4; simp [h1, h2, h3, h4]
              rw [hg]; exact c0
    · have hlen_lt : (padFamily c k x).length < j := by
        apply lt_of_size_lt
        have h1 : Nat.size (2 * n + 1 + 2 ^ E) ≤ 2 * n + 3 + E := by
          have := size_add_le (2 * n + 1) (2 ^ E); rw [size_two_pow] at this
          have := nat_size_le_self (2 * n + 1); omega
        have h2 : (padFamily c k x).length = 2 * n + 1 + 2 ^ E := padFamily_length c k x
        rw [h2]; omega
      have hg : (padFamily c k x).getD j false = false := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_of_lt hlen_lt), Option.getD_none]
      rw [hg]; exact c0

/-- Exponentially padded version of a language `L`: `{ padFamily c k x | L x }`. -/
def paddedLang (L : Word → Prop) (c k : Nat) (y : Word) : Prop :=
  ∃ x : Word, y = padFamily c k x ∧ L x

/-- Membership of `padFamily c k x` in `paddedLang L c k` is equivalent to `L x`. -/
theorem paddedLang_padFamily_iff (L : Word → Prop) (c k : Nat) (x : Word) :
    paddedLang L c k (padFamily c k x) ↔ L x := by
  constructor
  · rintro ⟨x', hx', hLx'⟩
    have := padFamily_injective c k hx'
    rwa [this]
  · intro hL; exact ⟨x, rfl, hL⟩

/-- Characterization of `y = encodePad x P` via `leadingOnesCount`, length, and suffix bits. -/
theorem eq_encodePad_iff (y : Word) (P : Nat) :
    (∃ x : Word, y = encodePad x P) ↔
      let n := leadingOnesCount y
      2 * n + 1 + P = y.length ∧ ∀ i < P, y.getD (2 * n + 1 + i) false = true := by
  dsimp only
  let n := leadingOnesCount y
  constructor
  · rintro ⟨x, rfl⟩
    have hn_eq : leadingOnesCount (encodePad x P) = x.length := by
      simp [encodePad, List.append_assoc]
    refine ⟨by simp [hn_eq], fun i hi => ?_⟩
    rw [hn_eq, encodePad_getD]
    have h1 : ¬ (2 * x.length + 1 + i < x.length) := by omega
    have h2 : 2 * x.length + 1 + i ≠ x.length := by omega
    have h3 : ¬ (2 * x.length + 1 + i < 2 * x.length + 1) := by omega
    have h4 : 2 * x.length + 1 + i < 2 * x.length + 1 + P := by omega
    simp [h1, h2, h3, h4]
  · rintro ⟨hlen, hall⟩
    let x := (y.drop (n + 1)).take n
    have hx_len : x.length = n := by simp [x]; omega
    refine ⟨x, ?_⟩
    apply List.ext_getElem
    · simp only [encodePad_length, hx_len]; dsimp only [n] at *; omega
    · intro j hj1 hj2
      have hget : y.getD j false = (encodePad x P).getD j false := by
        rw [encodePad_getD, hx_len]
        by_cases h1 : j < n
        · simp only [h1, ↓reduceIte]; exact (getD_leadingOnesCount y).1 j h1
        · simp only [h1, ↓reduceIte]
          by_cases h2 : j = n
          · subst h2; simp only [↓reduceIte]
            exact (getD_leadingOnesCount y).2 (by dsimp only [n] at *; omega)
          · simp only [h2, ↓reduceIte]
            by_cases h3 : j < 2 * n + 1
            · simp only [h3, ↓reduceIte]
              simp only [x, List.getD_eq_getElem?_getD, List.getElem?_take,
                show j - (n + 1) < n by omega, ↓reduceIte, List.getElem?_drop]
              congr 2; omega
            · simp only [h3, ↓reduceIte]
              have h4 : j < 2 * n + 1 + P := by dsimp only [n] at *; omega
              simp only [h4, ↓reduceIte]
              have hcur := hall (j - (2 * n + 1)) (by omega)
              rwa [show 2 * leadingOnesCount y + 1 + (j - (2 * n + 1)) = j by dsimp only [n]; omega] at hcur
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1,
        List.getElem?_eq_getElem hj2] using hget

/-- Loop step checking `inBit (off + i) == 1`: expects `Nat.pair i (Nat.pair off ok)`. -/
def allTrueStepProg : SpaceProg :=
  .cond (.comp .snd .snd)
    (.pair (.comp .fst .snd) (.comp .inBit (pAdd (.comp .fst .snd) .fst)))
    .snd

/-- Space- and time-bounded evaluation predicate: `evalST B p orc arg = some (val, t)` with `t ≤ T`. -/
def EvalTimed (B T : Nat) (p : SpaceProg) (orc : BitOracle) (arg val : Nat) : Prop :=
  ∃ t, evalST B p orc arg = some (val, t) ∧ t ≤ T

/-- Monotonicity of `EvalTimed` in the time bound `T`. -/
theorem evalTimed_mono {B T₁ T₂ : Nat} {p : SpaceProg} {orc : BitOracle} {arg val : Nat}
    (hT : T₁ ≤ T₂) (h : EvalTimed B T₁ p orc arg val) : EvalTimed B T₂ p orc arg val :=
  let ⟨t, ht, hle⟩ := h; ⟨t, ht, le_trans hle hT⟩

/-- Helper proving time-bounded execution of `evalLoopAux`. -/
theorem evalLoopAux_timed {B Cstep : Nat} (step : SpaceProg) (orc : BitOracle)
    (seq : Nat → Nat) :
    ∀ (rem idx acc : Nat),
    (∀ k, idx ≤ k → k < idx + rem →
      Nat.size (Nat.pair k (seq k)) ≤ B ∧
      EvalTimed B Cstep step orc (Nat.pair k (seq k)) (seq (k + 1))) →
    (∀ k, idx ≤ k → k ≤ idx + rem → Nat.size (seq k) ≤ B) →
    ∃ tFin, evalLoopAux B (fun a => evalST B step orc a) rem idx (seq idx) acc =
      some (seq (idx + rem), tFin) ∧ tFin ≤ acc + rem * (Cstep + 1) + 1 := by
  intro rem
  induction rem with
  | zero =>
      intro idx acc _ hsz
      have h0 := hsz idx (le_refl _) (by omega)
      simp only [evalLoopAux, h0, ↓reduceIte, Nat.add_zero, Nat.zero_mul]
      exact ⟨acc + 1, rfl, le_refl _⟩
  | succ rem ih =>
      intro idx acc hstep hsz
      rcases hstep idx (le_refl _) (by omega) with ⟨harg, t1, ht1, ht1_le⟩
      have hsz1 := hsz (idx + 1) (by omega) (by omega)
      simp only [evalLoopAux, harg, ↓reduceIte, ht1, hsz1]
      rcases ih (idx + 1) (acc + t1 + 1)
        (fun k h1 h2 => hstep k (by omega) (by omega))
        (fun k h1 h2 => hsz k (by omega) (by omega)) with ⟨tFin, hfin, hfin_le⟩
      rw [show idx + 1 + rem = idx + (rem + 1) by omega] at hfin
      have hmul : (rem + 1) * (Cstep + 1) = rem * (Cstep + 1) + (Cstep + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      exact ⟨tFin, hfin, by omega⟩

/-- Time-bounded loop combinator for `EvalTimed`. -/
theorem evalTimed_loop {B Cstep : Nat} {step : SpaceProg} {orc : BitOracle}
    (count : Nat) (seq : Nat → Nat)
    (harg : Nat.size (Nat.pair count (seq 0)) ≤ B)
    (hsz : ∀ k ≤ count, Nat.size (seq k) ≤ B)
    (hstep : ∀ k < count, Nat.size (Nat.pair k (seq k)) ≤ B ∧
      EvalTimed B Cstep step orc (Nat.pair k (seq k)) (seq (k + 1))) :
    EvalTimed B (count * (Cstep + 1) + 1) (.loop step) orc (Nat.pair count (seq 0)) (seq count) := by
  rw [EvalTimed, evalST_eq]
  simp only [evalSTInner, harg, ↓reduceIte, Nat.unpair_pair]
  have hfn : evalSTInner B (fun B' _ q orc' arg' => evalST B' q orc' arg') step orc =
      fun a => evalST B step orc a := by
    funext a; rw [← evalST_eq]
  rw [hfn]
  rcases evalLoopAux_timed step orc seq count 0 0
    (fun k _ h2 => hstep k (by omega)) (fun k _ h2 => hsz k (by omega)) with ⟨tFin, hfin, hle⟩
  exact ⟨tFin, by simpa [Nat.zero_add] using hfin, by omega⟩

/-- Constant combinator for `EvalTimed`. -/
theorem evalTimed_const {B : Nat} (orc : BitOracle) (arg k : Nat)
    (ha : Nat.size arg ≤ B) (hk : Nat.size k ≤ B) : EvalTimed B 1 (.const k) orc arg k :=
  ⟨1, by rw [evalST_eq]; simp [evalSTInner, ha, hk], le_refl _⟩

/-- Identity combinator for `EvalTimed`. -/
theorem evalTimed_id {B : Nat} (orc : BitOracle) (arg : Nat) (ha : Nat.size arg ≤ B) :
    EvalTimed B 1 .id orc arg arg :=
  ⟨1, by rw [evalST_eq]; simp [evalSTInner, ha], le_refl _⟩

/-- Input-length combinator for `EvalTimed`. -/
theorem evalTimed_inLen {B : Nat} (orc : BitOracle) (arg : Nat) (ha : Nat.size arg ≤ B)
    (hl : Nat.size orc.len ≤ B) : EvalTimed B 1 .inLen orc arg orc.len :=
  ⟨1, by rw [evalST_eq]; simp [evalSTInner, ha, hl], le_refl _⟩

/-- Word-bit combinator for `EvalTimed`. -/
theorem evalTimed_inBit_word {B : Nat} (w : Word) (j : Nat) (hj : Nat.size j ≤ B)
    (h1 : 1 ≤ B) : EvalTimed B 2 .inBit (wordOracle w) j (if w.getD j false then 1 else 0) :=
  ⟨2, by
    have hsz : Nat.size (if w.getD j false then 1 else 0) ≤ B := by
      cases w.getD j false <;> [simp; exact sz1_le_of h1]
    rw [evalST_eq]; simp only [evalSTInner, wordOracle, hj, ↓reduceIte, hsz], le_refl _⟩

/-- First-projection combinator for `EvalTimed`. -/
theorem evalTimed_fst {B : Nat} (orc : BitOracle) (arg : Nat) (ha : Nat.size arg ≤ B) :
    EvalTimed B 1 .fst orc arg arg.unpair.1 :=
  ⟨1, by rw [evalST_eq]; simp [evalSTInner, ha], le_refl _⟩

/-- Second-projection combinator for `EvalTimed`. -/
theorem evalTimed_snd {B : Nat} (orc : BitOracle) (arg : Nat) (ha : Nat.size arg ≤ B) :
    EvalTimed B 1 .snd orc arg arg.unpair.2 :=
  ⟨1, by rw [evalST_eq]; simp [evalSTInner, ha], le_refl _⟩

/-- Pairing combinator for `EvalTimed`. -/
theorem evalTimed_pair {B T₁ T₂ : Nat} {p q : SpaceProg} {orc : BitOracle} {arg v₁ v₂ : Nat}
    (ha : Nat.size arg ≤ B) (hp : EvalTimed B T₁ p orc arg v₁) (hq : EvalTimed B T₂ q orc arg v₂)
    (hr : Nat.size (Nat.pair v₁ v₂) ≤ B) :
    EvalTimed B (T₁ + T₂ + 1) (.pair p q) orc arg (Nat.pair v₁ v₂) := by
  rcases hp with ⟨t1, ht1, h1⟩; rcases hq with ⟨t2, ht2, h2⟩
  refine ⟨t1 + t2 + 1, ?_, by omega⟩
  rw [evalST_eq]; simp only [evalSTInner, ha, ↓reduceIte]
  rw [← evalST_eq, ht1]; dsimp only; rw [← evalST_eq, ht2]; simp [hr]

/-- Composition combinator for `EvalTimed`. -/
theorem evalTimed_comp {B T₁ T₂ : Nat} {f g : SpaceProg} {orc : BitOracle} {arg y z : Nat}
    (ha : Nat.size arg ≤ B) (hg : EvalTimed B T₁ g orc arg y) (hf : EvalTimed B T₂ f orc y z) :
    EvalTimed B (T₁ + T₂ + 1) (.comp f g) orc arg z := by
  rcases hg with ⟨t1, ht1, h1⟩; rcases hf with ⟨t2, ht2, h2⟩
  refine ⟨t1 + t2 + 1, ?_, by omega⟩
  rw [evalST_eq]; simp only [evalSTInner, ha, ↓reduceIte]
  rw [← evalST_eq, ht1]; dsimp only; rw [← evalST_eq, ht2]

/-- Conditional combinator for `EvalTimed`. -/
theorem evalTimed_cond {B T₁ T₂ : Nat} {c t e : SpaceProg} {orc : BitOracle}
    {arg b z : Nat} (ha : Nat.size arg ≤ B) (hc : EvalTimed B T₁ c orc arg b)
    (hb : if b ≠ 0 then EvalTimed B T₂ t orc arg z else EvalTimed B T₂ e orc arg z) :
    EvalTimed B (T₁ + T₂ + 1) (.cond c t e) orc arg z := by
  rcases hc with ⟨t1, ht1, h1⟩
  split_ifs at hb with hne <;> (
    rcases hb with ⟨t2, ht2, h2⟩
    refine ⟨t1 + t2 + 1, ?_, by omega⟩
    rw [evalST_eq]; simp only [evalSTInner, ha, ↓reduceIte]; rw [← evalST_eq, ht1]; dsimp only
    split_ifs; rw [← evalST_eq, ht2])

/-- Binary-operator combinator for `EvalTimed`. -/
theorem evalTimed_pBin {B T₁ T₂ : Nat} {op : SpaceBinOp} {p q : SpaceProg}
    {orc : BitOracle} {arg a b : Nat} (ha : Nat.size arg ≤ B)
    (hp : EvalTimed B T₁ p orc arg a) (hq : EvalTimed B T₂ q orc arg b)
    (hp_sz : Nat.size (Nat.pair a b) ≤ B)
    (hr_sz : Nat.size (evalBinOp op (Nat.pair a b)) ≤ B) :
    EvalTimed B (T₁ + T₂ + 3) (pBin op p q) orc arg (evalBinOp op (Nat.pair a b)) :=
  evalTimed_mono (by omega) <| evalTimed_comp ha (evalTimed_pair ha hp hq hp_sz)
    ⟨1, by rw [evalST_eq]; simp [evalSTInner, hp_sz, hr_sz], le_refl _⟩

/-- First-projection helper for `EvalTimed`. -/
theorem evalTimed_projFst {B T : Nat} {p : SpaceProg} {orc : BitOracle} {a v1 v2 : Nat}
    (ha : Nat.size a ≤ B) (hp : EvalTimed B T p orc a (Nat.pair v1 v2)) :
    EvalTimed B (T + 2) (.comp .fst p) orc a v1 := by
  rcases hp with ⟨t, ht, hle⟩
  exact evalTimed_comp ha ⟨t, ht, hle⟩
    (by simpa [Nat.unpair_pair] using evalTimed_fst orc (Nat.pair v1 v2) (evalST_ok_size_le _ _ _ _ _ ht))

/-- Second-projection helper for `EvalTimed`. -/
theorem evalTimed_projSnd {B T : Nat} {p : SpaceProg} {orc : BitOracle} {a v1 v2 : Nat}
    (ha : Nat.size a ≤ B) (hp : EvalTimed B T p orc a (Nat.pair v1 v2)) :
    EvalTimed B (T + 2) (.comp .snd p) orc a v2 := by
  rcases hp with ⟨t, ht, hle⟩
  exact evalTimed_comp ha ⟨t, ht, hle⟩
    (by simpa [Nat.unpair_pair] using evalTimed_snd orc (Nat.pair v1 v2) (evalST_ok_size_le _ _ _ _ _ ht))

/-- Timed correctness of `allTrueStepProg` loop checking `∀ i < P, w.getD (off + i) false = true`. -/
theorem allTrueLoop_timed {B : Nat} (w : Word) (off P : Nat)
    (hB : 8 * (Nat.size off + Nat.size P + 4) ≤ B) :
    EvalTimed B (P * 20 + 1) (.loop allTrueStepProg) (wordOracle w)
      (Nat.pair P (Nat.pair off 1))
      (Nat.pair off (if ∀ i < P, w.getD (off + i) false = true then 1 else 0)) := by
  classical
  let seq : Nat → Nat := fun k =>
    Nat.pair off (if ∀ i < k, w.getD (off + i) false = true then 1 else 0)
  have hseq_sz : ∀ k ≤ P, Nat.size (seq k) ≤ 2 * (Nat.size off + 1) := by
    intro k _
    have h1 : Nat.size (if ∀ i < k, w.getD (off + i) false = true then 1 else 0) ≤ 1 := size_ite_bit_le
    have := size_pair_le off (if ∀ i < k, w.getD (off + i) false = true then 1 else 0)
    dsimp only [seq]; omega
  have h0_eq : seq 0 = Nat.pair off 1 := by simp [seq]
  rw [← h0_eq]
  apply evalTimed_loop (Cstep := 19) P seq
  · have := hseq_sz 0 (Nat.zero_le P); have := size_pair_le P (seq 0); omega
  · intro k hk; have := hseq_sz k hk; omega
  · intro k hk
    have hk_sz : Nat.size k ≤ Nat.size P := Nat.size_le_size (le_of_lt hk)
    have hsk := hseq_sz k (le_of_lt hk)
    have harg : Nat.size (Nat.pair k (seq k)) ≤ B := by
      have := size_pair_le k (seq k); omega
    refine ⟨harg, ?_⟩
    let argk := Nat.pair k (seq k)
    have hk_e : EvalTimed B 1 .fst (wordOracle w) argk k := by
      simpa [argk, Nat.unpair_pair] using evalTimed_fst _ argk harg
    have hst_e : EvalTimed B 1 .snd (wordOracle w) argk (seq k) := by
      simpa [argk, Nat.unpair_pair] using evalTimed_snd _ argk harg
    have hoff_e := evalTimed_projFst harg hst_e
    have hok_e := evalTimed_projSnd harg hst_e
    unfold allTrueStepProg
    apply evalTimed_mono (T₁ := 3 + 15 + 1) (by omega)
    apply evalTimed_cond (T₂ := 15) harg hok_e
    by_cases hok : ∀ i < k, w.getD (off + i) false = true
    · rw [show (if ∀ i < k, w.getD (off + i) false = true then 1 else 0) = 1 by split_ifs; rfl]
      simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte]
      have hpos_sz : Nat.size (off + k) ≤ B := by have := size_add_le off k; omega
      have hpos_e := evalTimed_pBin (op := .add) harg hoff_e hk_e
        (by have := size_pair_le off k; omega) (by simpa [evalBinOp, Nat.unpair_pair] using hpos_sz)
      simp only [evalBinOp, Nat.unpair_pair] at hpos_e
      have hbit_e := evalTimed_comp harg hpos_e (evalTimed_inBit_word w (off + k) hpos_sz (by omega))
      have hnext_eq : (if w.getD (off + k) false = true then 1 else 0) =
          (if ∀ i < k + 1, w.getD (off + i) false = true then 1 else 0) := by
        by_cases hc : w.getD (off + k) false = true
        · have hall1 : ∀ i < k + 1, w.getD (off + i) false = true := by
            intro i hi
            by_cases hil : i < k
            · exact hok i hil
            · have hik : i = k := by omega
              rw [hik]; exact hc
          split_ifs; rfl
        · have hnot : ¬ ∀ i < k + 1, w.getD (off + i) false = true := fun h => hc (h k (by omega))
          split_ifs; rfl
      rw [hnext_eq] at hbit_e
      have hp := evalTimed_pair harg hoff_e hbit_e
        (by have := hseq_sz (k + 1) (by omega); dsimp only [seq] at this; omega)
      exact evalTimed_mono (by omega) hp
    · rw [show (if ∀ i < k, w.getD (off + i) false = true then 1 else 0) = 0 by split_ifs; rfl]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      have hnot : ¬ ∀ i < k + 1, w.getD (off + i) false = true := fun h => hok fun i hi => h i (by omega)
      have heq : seq (k + 1) = seq k := by dsimp only [seq]; congr 1; split_ifs; rfl
      rw [heq]; exact evalTimed_mono (by omega) hst_e

/-- **Exponential-Space Padding Translation (`expspace_pad_in_pspace`):**
If `L` is decided in space `2 ^ (c * (n + 1) ^ k + c)`, then `paddedLang L c k` lies in `InPSPACE`. -/
theorem expspace_pad_in_pspace {L : Word → Prop} {p : SpaceProg} {c k : Nat}
    (hL : DecidesInSpace p (fun n => 2 ^ (c * (n + 1) ^ k + c)) L) :
    InPSPACE (paddedLang L c k) := by
  let nP : SpaceProg := .comp leadingOnesProg (.const 0)
  let eP : SpaceProg := pAdd (pMul (.const c) (pPow (pAdd nP (.const 1)) (.const k))) (.const c)
  let pP : SpaceProg := pPow2 eP
  let offP : SpaceProg := pAdd (pMul (.const 2) nP) (.const 1)
  let allOkP : SpaceProg := .comp .snd (.comp (.loop allTrueStepProg) (.pair pP (.pair offP (.const 1))))
  let xBitP : SpaceProg := .cond (pLt .snd nP)
    (.comp .inBit (pAdd (pAdd nP (.const 1)) .snd)) (.const 0)
  let runP : SpaceProg := .comp (.subInput nP xBitP p)
    (.pair (pAdd (pMul (.const 16) .inLen) (.const 128)) (.const 0))
  let topP : SpaceProg :=
    .cond (pLt eP .inLen)
      (.cond (pEq (pAdd offP pP) .inLen)
        (.cond allOkP runP (.const 0))
        (.const 0))
      (.const 0)
  let cPad := 64 * (c + 1) + 64 * (Nat.size c + Nat.size k + k + 16) + 256
  let kPad := k + 1
  refine ⟨cPad, kPad, topP, fun y => ?_⟩
  let Ly := y.length
  let B := cPad * (Ly + 1) ^ kPad + cPad
  let n := leadingOnesCount y
  have hn_le : n ≤ Ly := leadingOnesCount_le_length y
  have hP1 : 1 ≤ (Ly + 1) ^ kPad := Nat.one_le_pow _ _ (by omega)
  have hLy1 : Ly + 1 ≤ (Ly + 1) ^ kPad := Nat.le_self_pow (by dsimp only [kPad]; omega) (Ly + 1)
  have hE_le : c * (n + 1) ^ k + c ≤ 2 * c * (Ly + 1) ^ kPad := by
    have h1 : (n + 1) ^ k ≤ (Ly + 1) ^ k := Nat.pow_le_pow_left (by omega) k
    have h2 : (Ly + 1) ^ k ≤ (Ly + 1) ^ kPad := Nat.pow_le_pow_right (by omega) (by dsimp only [kPad]; omega)
    have h3 : c * (n + 1) ^ k ≤ c * (Ly + 1) ^ kPad := Nat.mul_le_mul_left c (le_trans h1 h2)
    have h4 : c ≤ c * (Ly + 1) ^ kPad := Nat.le_mul_of_pos_right c (by omega)
    have hexp : 2 * c * (Ly + 1) ^ kPad = c * (Ly + 1) ^ kPad + c * (Ly + 1) ^ kPad := by
      rw [Nat.two_mul, Nat.add_mul]
    omega
  let E := c * (n + 1) ^ k + c
  have hB_ge : 32 * E + 32 * Ly + 32 * (Nat.size c + Nat.size k + k * Nat.size (n + 1)) + 256 ≤ B := by
    have hkn : k * Nat.size (n + 1) ≤ k * (Ly + 1) ^ kPad :=
      Nat.mul_le_mul_left k (le_trans (nat_size_le_self _) (le_trans (by omega) hLy1))
    have hsc : Nat.size c ≤ Nat.size c * (Ly + 1) ^ kPad := Nat.le_mul_of_pos_right _ (by omega)
    have hsk : Nat.size k ≤ Nat.size k * (Ly + 1) ^ kPad := Nat.le_mul_of_pos_right _ (by omega)
    have h256 : 256 ≤ 256 * (Ly + 1) ^ kPad := Nat.le_mul_of_pos_right 256 (by omega)
    have hcoef : 64 * c + 32 + 32 * (Nat.size c + Nat.size k + k) + 256 ≤ cPad := by
      dsimp only [cPad]; omega
    have hmul := Nat.mul_le_mul_right ((Ly + 1) ^ kPad) hcoef
    have hexp : (64 * c + 32 + 32 * (Nat.size c + Nat.size k + k) + 256) * (Ly + 1) ^ kPad =
        32 * (2 * c * (Ly + 1) ^ kPad) + 32 * (Ly + 1) ^ kPad +
        32 * (Nat.size c * (Ly + 1) ^ kPad + Nat.size k * (Ly + 1) ^ kPad + k * (Ly + 1) ^ kPad) +
        256 * (Ly + 1) ^ kPad := by
      rw [show 64 * c = 32 * (2 * c) by omega]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    have hB_def : B = cPad * (Ly + 1) ^ kPad + cPad := rfl
    omega
  have h1B : 1 ≤ B := by omega
  have hlen_sz : Nat.size Ly ≤ Ly := nat_size_le_self Ly
  have hn_e : EvalOk B nP (wordOracle y) 0 n :=
    evalOk_comp (sz0_le _) (evalOk_const0 (wordOracle y) 0 (sz0_le _))
      (leadingOnesProg_spec y (by dsimp only [Ly] at hlen_sz hB_ge; omega))
  have hlen_e : EvalOk B .inLen (wordOracle y) 0 Ly :=
    evalOk_inLen _ 0 (sz0_le _) (by simp only [wordOracle]; dsimp only [Ly] at hlen_sz hB_ge; omega)
  have hE_e : EvalOk B eP (wordOracle y) 0 E :=
    evalOk_polyExpr (sz0_le _) hn_e (by have h := nat_size_le_self E; dsimp only [E] at hB_ge h ⊢; omega)
  have hlt_EL := evalOk_pLt_sz (sz0_le _) hE_e hlen_e (nat_size_le_self E) hlen_sz (by omega)
  have hzero : EvalOk B topP (wordOracle y) 0 0 → (∀ x, y ≠ padFamily c k x) →
      ∃ v t, evalST B topP (wordOracle y) 0 = some (v, t) ∧ (v ≠ 0 ↔ paddedLang L c k y) :=
    fun ⟨t, ht⟩ hn => ⟨0, t, ht, ⟨fun h => absurd rfl h, fun ⟨x, hx, _⟩ => (hn x hx).elim⟩⟩
  have hpad_len : ∀ x, y = padFamily c k x → n = x.length := fun x hx => by
    simp [n, hx, padFamily, encodePad, List.append_assoc]
  let c0 := evalOk_const0 (B := B) (wordOracle y) 0 (sz0_le _)
  by_cases hEL : E < Ly
  · have hP_e : EvalOk B pP (wordOracle y) 0 (2 ^ E) := evalOk_pPow2 (sz0_le _) hE_e (by omega)
    have h2n_e := evalOk_pMul_sz (sz0_le _) (evalOk_const_le' (wordOracle y) 0 2 (sz0_le _) (by omega))
      hn_e (nat_size_le_self 2) (nat_size_le_self n) (by omega)
    have hoff_e := evalOk_pAdd_sz (sz0_le _) h2n_e (evalOk_const1 (wordOracle y) 0 (sz0_le _) h1B)
      (nat_size_le_self _) (sz1_le_of (le_refl 1)) (by omega)
    have htot_e := evalOk_pAdd (sz0_le _) hoff_e hP_e
      (sz_pair_of (nat_size_le_self _) (by rw [size_two_pow]) (by omega))
      (by have := size_add_le (2 * n + 1) (2 ^ E); rw [size_two_pow] at this
          have := nat_size_le_self (2 * n + 1); omega)
    have heq_len := evalOk_pEq (sz0_le _) htot_e hlen_e
      (sz_pair_of (sa := 2 * n + 1 + (E + 1) + 1) (sb := Ly)
        (le_trans (size_add_le (2 * n + 1) (2 ^ E))
          (by rw [size_two_pow]; have := nat_size_le_self (2 * n + 1); omega))
        hlen_sz (by omega)) h1B
    by_cases hlen_eq : 2 * n + 1 + 2 ^ E = Ly
    · have hloop := allTrueLoop_timed (B := B) y (2 * n + 1) (2 ^ E)
        (by have := nat_size_le_self (2 * n + 1); rw [size_two_pow]; omega)
      have hall_e : EvalOk B allOkP (wordOracle y) 0
          (if ∀ i < 2 ^ E, y.getD (2 * n + 1 + i) false = true then 1 else 0) := by
        have h1 := evalOk_pair_sz (sz0_le _) hoff_e (evalOk_const1 (wordOracle y) 0 (sz0_le _) h1B)
          (nat_size_le_self _) (sz1_le_of (le_refl 1)) (by omega)
        have h1_sz : Nat.size (Nat.pair (2 * n + 1) 1) ≤ 2 * (2 * n + 2) :=
          sz_pair_of (sa := 2 * n + 1) (sb := 1) (nat_size_le_self _) (sz1_le_of (le_refl 1)) (le_refl _)
        have h2 := evalOk_pair (sz0_le _) hP_e h1
          (sz_pair_of (sa := E + 1) (sb := 2 * (2 * n + 2)) (by rw [size_two_pow]) h1_sz (by omega))
        exact evalOk_projSnd (sz0_le _) (evalOk_comp (sz0_le _) h2 ⟨hloop.choose, hloop.choose_spec.1⟩)
      by_cases hall : ∀ i < 2 ^ E, y.getD (2 * n + 1 + i) false = true
      · rcases (eq_encodePad_iff y (2 ^ E)).mpr ⟨hlen_eq, hall⟩ with ⟨x, hx_eq⟩
        have hx_len : x.length = n := by
          dsimp only [n]
          rw [show y = unary x.length ++ (x ++ List.replicate (2 ^ E) true) by
                simpa [encodePad, List.append_assoc] using hx_eq,
              leadingOnesCount_unary_append]
        have hy_pad : y = padFamily c k x := by unfold padFamily; rw [hx_len]; exact hx_eq
        rcases hL x with ⟨v, tV, htV, hiffV⟩
        let subB := 16 * Ly + 128
        have h16sz : Nat.size 16 = 5 := by decide
        have h128sz : Nat.size 128 = 8 := by decide
        have h16_sz : Nat.size (16 * Ly) ≤ Ly + 5 := le_trans (size_mul_le 16 Ly) (by omega)
        have hsubB_e : EvalOk B (pAdd (pMul (.const 16) .inLen) (.const 128)) (wordOracle y) 0 subB := by
          have h16 := evalOk_pMul_sz (sz0_le _) (evalOk_const_le' (wordOracle y) 0 16 (sz0_le _) (by omega))
            hlen_e (le_of_eq h16sz) hlen_sz (by omega)
          exact evalOk_pAdd_sz (sz0_le _) h16 (evalOk_const_le' (wordOracle y) 0 128 (sz0_le _) (by omega))
            h16_sz (le_of_eq h128sz) (by omega)
        have hsz_subArg : Nat.size (Nat.pair subB 0) ≤ B :=
          sz_pair_of (sa := subB) (sb := 0) (nat_size_le_self subB) (sz0_le 0) (by dsimp only [subB]; omega)
        have hrun_e : EvalOk B runP (wordOracle y) 0 v := by
          apply evalOk_comp (sz0_le _) (evalOk_pair (sz0_le _) hsubB_e c0 hsz_subArg)
          apply evalOk_subInput (B_body := 2 ^ E) (by omega) (by dsimp only [subB]; omega)
            _ _ _ _ 0 x v hsz_subArg
          · rw [hx_len]
            exact evalOk_comp (sz0_le _) (evalOk_const0 (wordOracle y) 0 (sz0_le _))
              (leadingOnesProg_spec y (by dsimp only [subB, Ly] at hlen_sz ⊢; omega))
          · intro j hj
            have hj_sz : Nat.size j ≤ Ly := le_trans hj (by omega)
            have haj : Nat.size (Nat.pair 0 j) ≤ subB :=
              sz_pair_of (sa := 0) (sb := Ly) (sz0_le 0) hj_sz (by dsimp only [subB]; omega)
            have hnj : EvalOk subB nP (wordOracle y) (Nat.pair 0 j) n :=
              evalOk_comp haj (evalOk_const0 (wordOracle y) (Nat.pair 0 j) haj)
                (leadingOnesProg_spec y (by dsimp only [subB, Ly] at hlen_sz ⊢; omega))
            have hjj : EvalOk subB .snd (wordOracle y) (Nat.pair 0 j) j := evalOk_snd_pair haj
            have hlt_j := evalOk_pLt_sz haj hjj hnj hj_sz (nat_size_le_self n)
              (by dsimp only [subB]; omega)
            by_cases hjn : j < n
            · have hn1j := evalOk_pAdd_sz haj hnj (evalOk_const1 (wordOracle y) (Nat.pair 0 j) haj
                  (by dsimp only [subB]; omega)) (nat_size_le_self n) (sz1_le_of (le_refl 1))
                (by dsimp only [subB]; omega)
              have hpos_sz : Nat.size (n + 1 + j) ≤ subB :=
                le_trans (nat_size_le_self _) (by dsimp only [subB]; omega)
              have hpos_e := evalOk_pAdd_sz haj hn1j hjj (nat_size_le_self _) hj_sz
                (by dsimp only [subB]; omega)
              have hbit_j := evalOk_comp haj hpos_e
                (evalOk_inBit_word y (n + 1 + j) hpos_sz (by dsimp only [subB]; omega))
              rcases evalOk_cond_t hjn haj hlt_j hbit_j with ⟨t, ht⟩
              have hyg : y.getD (n + 1 + j) false = x.getD j false := by
                rw [hx_eq, encodePad_getD, hx_len]
                simp [show ¬ (n + 1 + j < n) by omega, show n + 1 + j ≠ n by omega, show n + 1 + j < 2 * n + 1 by omega]
              exact ⟨_, t, ht, by rw [hyg]; cases x.getD j false <;> simp⟩
            · rcases evalOk_cond_f hjn haj hlt_j (evalOk_const0 (wordOracle y) (Nat.pair 0 j) haj) with ⟨t, ht⟩
              have hgf : x.getD j false = false := by
                simp only [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_none (show x.length ≤ j by omega), Option.getD_none]
              exact ⟨0, t, ht, by rw [hgf]; simp⟩
          · exact ⟨tV, by dsimp only at htV; rw [hx_len] at htV; exact htV⟩
        have htop_ok : EvalOk B topP (wordOracle y) 0 v :=
          evalOk_cond_t hEL (sz0_le _) hlt_EL
            (evalOk_cond_t (beq_iff_eq.mpr hlen_eq) (sz0_le _) heq_len
              (evalOk_cond_t hall (sz0_le _) hall_e hrun_e))
        rcases htop_ok with ⟨t, ht⟩
        exact ⟨v, t, ht, hiffV.trans (by rw [hy_pad]; exact (paddedLang_padFamily_iff L c k x).symm)⟩
      · exact hzero (evalOk_cond_t hEL (sz0_le _) hlt_EL
            (evalOk_cond_t (beq_iff_eq.mpr hlen_eq) (sz0_le _) heq_len
              (evalOk_cond_f hall (sz0_le _) hall_e c0)))
          (fun x hx => hall fun i hi => by
            rw [hx]; unfold padFamily; rw [encodePad_getD, ← hpad_len x hx]
            simp [show ¬ (2 * n + 1 + i < n) by omega, show 2 * n + 1 + i ≠ n by omega,
              show ¬ (2 * n + 1 + i < 2 * n + 1) by omega,
              show 2 * n + 1 + i < 2 * n + 1 + 2 ^ (c * (n + 1) ^ k + c) by dsimp only [E] at hi; omega])
    · exact hzero (evalOk_cond_t hEL (sz0_le _) hlt_EL
          (evalOk_cond_f (mt beq_iff_eq.mp hlen_eq) (sz0_le _) heq_len c0))
        (fun x hx => hlen_eq (by simp [Ly, E, hx, hpad_len x hx]))
  · exact hzero (evalOk_cond_f hEL (sz0_le _) hlt_EL c0)
      (fun x hx => by
        have hlen : Ly = 2 * x.length + 1 + 2 ^ E := by simp [Ly, E, hx, hpad_len x hx]
        have hlt2 : E < 2 ^ E := Nat.lt_two_pow_self; omega)

/-- **Flagship Theorem 1 (Generalized, Allender–Holden–Kabanets 2017):
`MCSP^A` Is Not `≤_m^L`-Complete for `PSPACE` for Any `PSPACE` Oracle `A` with `PolyOracleComplete A`.**
If every `InPSPACE` language reduced via `LogspaceManyOneRed` to `OracleMCSP A`, then composing
succinct exponential padding (`padFamily_succinct`) with `ahk17_succinct_logspace_bit_pspace` and
`ahk17_succinct_mcsp_any_pspace_oracle_in_pspace` would collapse `InEXPSPACE ⊆ InPSPACE`,
contradicting the unconditional Space Hierarchy Theorem `pspace_strict_subset_expspace`. -/
theorem ahk17_mcsp_any_pspace_oracle_not_logspace_complete {A : Oracle}
    (hA : InPSPACE (fun w => A w = true))
    (hComp : PolyOracleComplete A) :
    ¬ (∀ L : Word → Prop, InPSPACE L → LogspaceManyOneRed L (OracleMCSP A)) := by
  intro hComplete
  rcases pspace_strict_subset_expspace with ⟨L, ⟨c, k, p, hp⟩, hNotP⟩
  have hPadP : InPSPACE (paddedLang L c k) := expspace_pad_in_pspace hp
  rcases hComplete (paddedLang L c k) hPadP with ⟨f, hf⟩
  let famComp : SuccinctWordFamily (fun x => f.evalWord (padFamily c k x)) :=
    ahk17_succinct_logspace_bit_pspace (padFamily_succinct c k) f
  have hCompP : InPSPACE (fun x => OracleMCSP A (f.evalWord (padFamily c k x))) :=
    ahk17_succinct_mcsp_any_pspace_oracle_in_pspace famComp hA hComp
  have hLP : InPSPACE L := by
    rcases hCompP with ⟨cP, kP, pP, hpP⟩
    refine ⟨cP, kP, pP, fun x => ?_⟩
    rcases hpP x with ⟨v, t, ht, hiff⟩
    exact ⟨v, t, ht, hiff.trans ((hf (padFamily c k x)).symm.trans (paddedLang_padFamily_iff L c k x))⟩
  exact hNotP hLP

/-- **Flagship Theorem 1 (`ahk17_mcsp_qbf_not_logspace_complete_for_pspace`):**
`OracleMCSP qbfOracle` belongs to `InPSPACE`, yet is unconditionally NOT complete for `InPSPACE`
under deterministic logspace many-one reductions `LogspaceManyOneRed`. -/
theorem ahk17_mcsp_qbf_not_logspace_complete_for_pspace :
    InPSPACE (OracleMCSP qbfOracle) ∧
    ¬ (∀ L : Word → Prop, InPSPACE L → LogspaceManyOneRed L (OracleMCSP qbfOracle)) :=
  ⟨ahk17_mcsp_qbf_in_pspace,
   ahk17_mcsp_any_pspace_oracle_not_logspace_complete qbfOracle_in_pspace qbfOracle_polyOracleComplete⟩

/-- Corollary for any `PSPACE` oracle `A` to which `qbfOracle` reduces via `PolyProjRed`:
`OracleMCSP A` is not `≤_m^L`-complete for `InPSPACE`. -/
theorem ahk17_mcsp_polyProj_oracle_not_logspace_complete {A : Oracle}
    (hA : InPSPACE (fun w => A w = true))
    (hred : PolyProjRed qbfOracle A) :
    ¬ (∀ L : Word → Prop, InPSPACE L → LogspaceManyOneRed L (OracleMCSP A)) :=
  ahk17_mcsp_any_pspace_oracle_not_logspace_complete hA (polyOracleComplete_of_polyProjRed hred)

/-! ## Section 3: Zero-Error Hard-Table Certification & Single-Oracle-Gate Sharpness -/

/-- **Zero-Error Randomized Hard-Table Certification (`ahk17_zpp_mcsp_oracle_certifies_hard_table`):**
For EVERY oracle `A`, every `m ≥ 5`, and every threshold `s` with `m * (3 * s + 1) + 2 ≤ 2 ^ m`,
a single `OracleMCSP A` query on a uniformly sampled `m`-bit truth table `f` has zero error
(every `NO` answer certifies `¬ HasOracleCircuit A m f s`) and succeeds on strictly more than
`3/4` (hence `> 1/2`) of all `2 ^ (2 ^ m)` Boolean functions. -/
theorem ahk17_zpp_mcsp_oracle_certifies_hard_table (A : Oracle) {m s : Nat}
    (hm : 5 ≤ m) (hs : m * (3 * s + 1) + 2 ≤ 2 ^ m) :
    (∀ f : (Fin m → Bool) → Bool,
      ¬ OracleMCSP A (encodeMCSP m (encodeTT m f) s) ↔ ¬ HasOracleCircuit A m f s) ∧
    3 * 2 ^ (2 ^ m) ≤
      4 * (Finset.univ.filter (fun f : (Fin m → Bool) → Bool => ¬ HasOracleCircuit A m f s)).card := by
  refine ⟨fun f => by rw [oracleMCSP_encodeMCSP_iff (encodeTT_length m f), decodeTT_encodeTT], ?_⟩
  have hhalf : m + 10 ≤ 2 ^ (m - 1) := add_ten_le_pow_pred hm
  have hpowm : 2 ^ m = 2 * 2 ^ (m - 1) := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, Nat.mul_comm]
  have hs_le : s ≤ 2 ^ (m - 1) := by
    have hm2 : 2 * s ≤ 5 * (3 * s + 1) := by omega
    have hm3 : 5 * (3 * s + 1) ≤ m * (3 * s + 1) := Nat.mul_le_mul_right _ hm
    omega
  have halpha : tokAlpha m s ≤ 2 ^ m := by unfold tokAlpha; omega
  have hcnt : (tokAlpha m s) ^ (tokLen s) ≤ 2 ^ (m * (3 * s + 1)) := by
    unfold tokLen
    calc (tokAlpha m s) ^ (3 * s + 1)
        ≤ (2 ^ m) ^ (3 * s + 1) := Nat.pow_le_pow_left halpha _
      _ = 2 ^ (m * (3 * s + 1)) := by rw [← pow_mul]
  have h4 : 4 * (tokAlpha m s) ^ (tokLen s) ≤ 2 ^ (2 ^ m) := by
    calc 4 * (tokAlpha m s) ^ (tokLen s)
        ≤ 2 ^ 2 * 2 ^ (m * (3 * s + 1)) := by omega
      _ = 2 ^ (m * (3 * s + 1) + 2) := by rw [← pow_add, Nat.add_comm]
      _ ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by omega) hs
  have hhard := ahk17_almost_all_functions_oracle_hard A m s
  omega

/-- Specialization of zero-error hard-table certification to `OracleMCSP qbfOracle`:
sampling a uniform `m`-bit truth table and making one query to `OracleMCSP qbfOracle` certifies a
`qbfOracle`-hard truth table with zero error and success probability `≥ 3/4 > 1/2`. -/
theorem ahk17_zpp_mcsp_qbf_certifies_hard_table {m s : Nat}
    (hm : 5 ≤ m) (hs : m * (3 * s + 1) + 2 ≤ 2 ^ m) :
    (∀ f : (Fin m → Bool) → Bool,
      ¬ OracleMCSP qbfOracle (encodeMCSP m (encodeTT m f) s) ↔ ¬ HasOracleCircuit qbfOracle m f s) ∧
    3 * 2 ^ (2 ^ m) ≤
      4 * (Finset.univ.filter (fun f : (Fin m → Bool) → Bool =>
        ¬ HasOracleCircuit qbfOracle m f s)).card :=
  ahk17_zpp_mcsp_oracle_certifies_hard_table qbfOracle hm hs

/-- **Single-Oracle-Gate Collapse Sharpness (`ahk17_single_oracle_gate_strict_separation`):**
For every `m ≥ 5` and threshold `s` satisfying `2 * m + 1 ≤ s` and `m * (3 * s + 1) < 2 ^ m`
(for example `m = 10, s = 21`), there exist an oracle `A` and an `m`-bit truth table `T` whose
encoding belongs to `OracleMCSP A` via a single oracle gate (`sliceOracleCircuit m` of size
`2 * m + 1 ≤ s`), yet lies outside `OracleMCSP emptyOracle` — proving `OracleMCSP emptyOracle` is
strictly contained in `OracleMCSP A`. -/
theorem ahk17_single_oracle_gate_strict_separation {m s : Nat}
    (hm : 5 ≤ m) (hlo : 2 * m + 1 ≤ s) (hhi : m * (3 * s + 1) < 2 ^ m) :
    ∃ (A : Oracle) (T : Word), T.length = 2 ^ m ∧
      (∀ w, OracleMCSP emptyOracle w → OracleMCSP A w) ∧
      OracleMCSP A (encodeMCSP m T s) ∧
      ¬ OracleMCSP emptyOracle (encodeMCSP m T s) := by
  rcases ahk17_oracle_shannon_lower_bound emptyOracle hm hhi with ⟨T, hTlen, _, hNotEmpty⟩
  let A : Oracle := fun w =>
    if h : w.length = m then decodeTT m T (fun i : Fin m => w[i.val]'(by omega)) else false
  refine ⟨A, T, hTlen, fun w hw => oracleMCSP_empty_subset A hw, ?_, hNotEmpty⟩
  rw [oracleMCSP_encodeMCSP_iff hTlen]
  have heq : (fun x : Fin m → Bool => A (List.ofFn x)) = decodeTT m T := by
    funext x
    simp [A]
  rw [← heq]
  rcases single_oracle_gate_slice_upper_bound A m with ⟨C, hwf, hsz, hev⟩
  exact ⟨C, hwf, le_trans hsz hlo, hev⟩

/-- Concrete instance of `ahk17_single_oracle_gate_strict_separation` at `m = 10, s = 21`. -/
theorem ahk17_single_oracle_gate_strict_separation_m10 :
    ∃ (A : Oracle) (T : Word), T.length = 2 ^ 10 ∧
      (∀ w, OracleMCSP emptyOracle w → OracleMCSP A w) ∧
      OracleMCSP A (encodeMCSP 10 T 21) ∧
      ¬ OracleMCSP emptyOracle (encodeMCSP 10 T 21) :=
  ahk17_single_oracle_gate_strict_separation (by decide) (by decide) (by decide)

end PNP.AHK17NonCompletenessAndZPPTheorem
