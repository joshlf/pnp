/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HKR93OneTTReducibilityCore

/-!
# Homer–Kurtz–Royer (`1993`) Self-Diagonalization Trick and `E`/`EXP` Collapse

This module formalizes Flagship Theorem 1 of Steven Homer, Stuart A. Kurtz, and James S. Royer,
*"On 1-truth-table-hard languages"*, *Theoretical Computer Science* 115(2):383–389 (July 1993),
`doi:10.1016/0304-3975(93)90126-e`:

> Every `≤_{1-tt}^p`-hard language for `E = DTIME(2^{O(n)})` (or `EXP = DTIME(2^{poly(n)})`) is
> automatically `≤_m^p`-hard for `E` (resp. `EXP`). Consequently, polynomial-time `1-tt`-hardness
> and many-one hardness (as well as `1-tt`-completeness and many-one completeness) coincide
> identically on `E` and `EXP`, resolving Osamu Watanabe's 1987 open problem.

## Proof Architecture

1. **Exponential and Higher-Degree Domination Bounds (Section 1):**
   - `exists_pad_poly_le_exp`: for every polynomial bound `c * (m + 1) ^ k`, there exists an
     explicit constant `pad` such that `∀ m ≥ pad, c * (m + 1) ^ k ≤ 2 ^ m`.
   - `exists_pad_poly_le_succ_deg`: for every `c, d`, `∀ m ≥ c, c * (m + 1) ^ d ≤ (m + 1) ^ (d + 1)`.
2. **Concrete Self-Diagonalizing Auxiliary Language `auxDiagLang L` (Section 2):**
   - On tagged input `w = unary e ++ x`, simulates `decodeProg e.unpair.1` on `w` for `2 ^ w.length`
     steps and inspects the resulting `OneTTMode`:
     - `constFalse` ↦ `true` (forces any `constFalse` mode to fail),
     - `constTrue` ↦ `false` (forces any `constTrue` mode to fail),
     - `posId` ↦ `L x`,
     - `negNot` ↦ `!L x` (sets up double-negation cancellation).
   - Realized by an explicit step-counted `WProg` (`auxDiagProg`) proving both
     `auxDiagLang_mem_E` (`InE L → InE (auxDiagLang L)`) and
     `auxDiagLang_mem_EXP` (`InEXP L → InEXP (auxDiagLang L)`).
3. **The HKR 6-Line Mode-Elimination & Double-Negation Cancellation Core (Section 3):**
   - `hkr93_self_diag_cancellation`: any `Red1TT (auxDiagLang L) H` yields a concrete
     polynomial-time many-one reduction `RedM L H` given by `x ↦ queryOfWord (T.fn (unary e* ++ x))`
     at the padded code `e* = Nat.pair (encodeProg T.prog) pad`.
   - Proves `hkr93_general_class_1tt_eq_m`, `hkr93_1tt_hard_iff_m_hard_E`,
     `hkr93_1tt_complete_iff_m_complete_E`, `hkr93_1tt_hard_iff_m_hard_EXP`, and
     `hkr93_1tt_complete_iff_m_complete_EXP`.
4. **Degree-Bounded Self-Diagonalization for Complement-Closed Classes (Section 4):**
   - `auxDiagLangDeg d L`: replaces the `2 ^ |w|` simulation budget by the polynomial budget
     `(|w| + 1) ^ (d + 1)`, so mode inspection runs in `InP`.
   - Proves `hkr93_deg_self_diag_cancellation` and `hkr93_general_complement_closed_deg_collapse`:
     for every complexity class `𝒞` closed under complement and `InP`-guarded dispatch
     (`ClosedUnderPDispatch 𝒞`, covering `E`, `EXP`, `PSPACE`, and `NP` under `NP = co-NP`),
     every degree-`d` `≤_{1-tt}^{O(n^d)}`-hard language is `≤_m^p`-hard for `𝒞`.
-/

set_option autoImplicit false

namespace PNP.HKR93

/-! ## Section 1: Elementary Domination Bounds -/

/-- For every `q ≥ 10`, `2 * q ^ 2 ≤ 2 ^ q`. -/
theorem two_mul_sq_le_two_pow : ∀ q : Nat, 10 ≤ q → 2 * q ^ 2 ≤ 2 ^ q
  | 0, h => by omega
  | q + 1, h => by
      by_cases h10 : q + 1 = 10
      · rw [h10]; decide
      · have hq : 10 ≤ q := by omega
        have ih := two_mul_sq_le_two_pow q hq
        have hstep : 2 * (q + 1) ^ 2 ≤ 2 * (2 * q ^ 2) := by nlinarith
        calc 2 * (q + 1) ^ 2 ≤ 2 * (2 * q ^ 2) := hstep
          _ ≤ 2 * 2 ^ q := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (q + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Exponential dominates every polynomial: for any `c, k : Nat`, there exists a constant `pad`
such that `c * (m + 1) ^ k ≤ 2 ^ m` for every `m ≥ pad`. -/
theorem exists_pad_poly_le_exp (c k : Nat) :
    ∃ pad : Nat, ∀ m : Nat, pad ≤ m → c * (m + 1) ^ k ≤ 2 ^ m := by
  let A := max c (k + 1)
  let Q := max 10 (A + 2)
  refine ⟨(k + 1) * Q, fun m hm => ?_⟩
  set q := m / (k + 1)
  have hQ_le_q : Q ≤ q :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr (by simpa [Nat.mul_comm] using hm)
  have h10 : 10 ≤ q := le_trans (le_max_left 10 (A + 2)) hQ_le_q
  have hAq : A + 2 ≤ q := le_trans (le_max_right 10 (A + 2)) hQ_le_q
  have hAq_pow : A * (q + 2) ≤ 2 ^ q := by
    have h1 : A * (q + 2) ≤ 2 * q ^ 2 := by nlinarith
    exact le_trans h1 (two_mul_sq_le_two_pow q h10)
  have hc_le : c ≤ 2 ^ q := by
    have hcA : c ≤ A := le_max_left c (k + 1)
    have h1 : A ≤ A * (q + 2) := Nat.le_mul_of_pos_right A (by omega)
    exact le_trans hcA (le_trans h1 hAq_pow)
  have hm1_le : m + 1 ≤ 2 ^ q := by
    have hdiv : (k + 1) * q + m % (k + 1) = m := Nat.div_add_mod m (k + 1)
    have hmod : m % (k + 1) < k + 1 := Nat.mod_lt m (Nat.succ_pos k)
    have h1 : m + 1 ≤ (k + 1) * (q + 1) := by
      have : (k + 1) * (q + 1) = (k + 1) * q + (k + 1) := by ring
      omega
    have hkA : k + 1 ≤ A := le_max_right c (k + 1)
    have h2 : (k + 1) * (q + 1) ≤ A * (q + 2) := Nat.mul_le_mul hkA (Nat.le_succ _)
    exact le_trans h1 (le_trans h2 hAq_pow)
  have hmul_le : (k + 1) * q ≤ m := Nat.mul_div_le m (k + 1)
  calc c * (m + 1) ^ k ≤ 2 ^ q * (2 ^ q) ^ k :=
        Nat.mul_le_mul hc_le (Nat.pow_le_pow_left hm1_le k)
    _ = 2 ^ q * 2 ^ (q * k) := by rw [← Nat.pow_mul]
    _ = 2 ^ (q + q * k) := (Nat.pow_add 2 q (q * k)).symm
    _ = 2 ^ ((k + 1) * q) := by ring_nf
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hmul_le

/-- Higher degree dominates any fixed-degree polynomial: `c * (m + 1) ^ d ≤ (m + 1) ^ (d + 1)`
whenever `c ≤ m`. -/
theorem exists_pad_poly_le_succ_deg (c d : Nat) :
    ∃ pad : Nat, ∀ m : Nat, pad ≤ m → c * (m + 1) ^ d ≤ (m + 1) ^ (d + 1) := by
  refine ⟨c, fun m hm => ?_⟩
  calc c * (m + 1) ^ d ≤ (m + 1) * (m + 1) ^ d := Nat.mul_le_mul_right _ (by omega)
    _ = (m + 1) ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-! ## Section 2: Concrete Self-Diagonalizing Auxiliary Language `auxDiagLang L` -/

/-- The Homer–Kurtz–Royer (`1993`) self-diagonalizing auxiliary language `D_L`:
on tagged input `w = unary e ++ x`, simulates the `e.unpair.1`-th transducer `decodeProg e.unpair.1`
on `w` itself for `2 ^ w.length` steps. If it halts with output `out`, inspects `modeOfWord out`:
- `constFalse` ↦ `true` (refutes constant-false mode),
- `constTrue` ↦ `false` (refutes constant-true mode),
- `posId` ↦ `L x`,
- `negNot` ↦ `!L x` (cancels negation under a valid `1-tt` reduction). -/
def auxDiagLang (L : Lang) (w : Word) : Bool :=
  match parseUnary w with
  | none => false
  | some (e, x) =>
      match evalProg (decodeProg e.unpair.1) w (2 ^ w.length) with
      | none => false
      | some (out, _) =>
          match modeOfWord out with
          | .constFalse => true
          | .constTrue => false
          | .posId => L x
          | .negNot => !L x

/-- Universal exponential-clock simulator subprogram used inside `auxDiagProg`. -/
def auxDiagSimProg : WProg :=
  .sim .expLin .unaryTagLeft .id .id

/-- Concrete `WProg` realizing `auxDiagLang L` given any decider `pL` for `L`. -/
def auxDiagProg (pL : WProg) : WProg :=
  .branch .isUnary
    (.branch (.comp .headBit auxDiagSimProg)
      (.branch (.comp .headBit (.comp .tail auxDiagSimProg))
        (.branch (.comp .headBit (.comp .tail (.comp .tail auxDiagSimProg)))
          (.const [false])
          (.comp .notBit (.comp pL .unaryRest)))
        (.branch (.comp .headBit (.comp .tail (.comp .tail auxDiagSimProg)))
          (.comp pL .unaryRest)
          (.const [true])))
      (.const [false]))
    (.const [false])

/-- Exact step count of `auxDiagSimProg` on a valid unary-tagged input `w` with tag `e`. -/
def auxDiagSimSteps (w : Word) (e : Nat) : Nat :=
  1 + (w.length + 1) + 1 + 1 + ((e.unpair.1 + 1) * (2 ^ w.length + 1) + 1)

/-- Elementary exponential upper bound on `auxDiagSimSteps w e` whenever `e ≤ w.length`. -/
theorem auxDiagSimSteps_le (w : Word) (e : Nat) (he : e ≤ w.length) :
    auxDiagSimSteps w e ≤ 2 ^ (3 * (w.length + 1)) := by
  unfold auxDiagSimSteps
  have hu : e.unpair.1 ≤ w.length := le_trans (Nat.unpair_left_le e) he
  have h1 : w.length + 1 ≤ 2 ^ w.length := succ_le_two_pow w.length
  have h2 : 1 ≤ 2 ^ w.length := Nat.one_le_pow w.length 2 (by decide)
  have h3 : (e.unpair.1 + 1) * (2 ^ w.length + 1) ≤ 2 * (2 ^ w.length * 2 ^ w.length) := by
    have hmul : (e.unpair.1 + 1) * (2 ^ w.length + 1) ≤ 2 ^ w.length * (2 * 2 ^ w.length) := by
      apply Nat.mul_le_mul
      · exact le_trans (Nat.add_le_add_right hu 1) h1
      · omega
    have hr : 2 ^ w.length * (2 * 2 ^ w.length) = 2 * (2 ^ w.length * 2 ^ w.length) := by ring
    omega
  have hpow : 2 ^ (3 * (w.length + 1)) = 8 * (2 ^ w.length * (2 ^ w.length * 2 ^ w.length)) := by
    have hmul : 3 * (w.length + 1) = 3 + (w.length + (w.length + w.length)) := by omega
    rw [hmul, Nat.pow_add, Nat.pow_add, Nat.pow_add]
  have hsq : 2 ^ w.length * 2 ^ w.length ≤ 2 ^ w.length * (2 ^ w.length * 2 ^ w.length) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  have hlin : 2 ^ w.length ≤ 2 ^ w.length * 2 ^ w.length :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- Exact evaluation of `auxDiagSimProg` on `w` when `parseUnary w = some (e, x)`. -/
theorem evalProg_auxDiagSimProg {w x : Word} {e : Nat} (hp : parseUnary w = some (e, x)) :
    evalProg auxDiagSimProg w (auxDiagSimSteps w e) =
      match evalProg (decodeProg e.unpair.1) w (2 ^ w.length) with
      | some (out, _) => some (true :: out, auxDiagSimSteps w e)
      | none => some ([false], auxDiagSimSteps w e) := by
  have hc : evalProg .unaryTagLeft w (w.length + 1) = some (unary e.unpair.1, w.length + 1) := by
    unfold evalProg; simp [hp]
  have ht : evalProg .id w 1 = some (w, 1) := by unfold evalProg; simp
  have hb : evalProg .id w 1 = some (w, 1) := by unfold evalProg; simp
  have hsim := evalProg_sim (bk := .expLin) hc ht hb (fuel := auxDiagSimSteps w e) (by
    simp [auxDiagSimSteps, evalBudget])
  rw [unaryLen_unary] at hsim
  cases hrun : evalProg (decodeProg e.unpair.1) w (2 ^ w.length) <;>
    simpa [auxDiagSimProg, auxDiagSimSteps, evalBudget, hrun] using hsim

/-- Exact execution of `WProg.headBit` in 1 step. -/
theorem evalProg_headBit_exact (w : Word) :
    evalProg .headBit w 1 = some (PolyTransducer.headBit.fn w, 1) := by
  unfold evalProg
  simp [PolyTransducer.headBit]

/-- Exact execution theorem for `auxDiagProg pL` whenever `pL` decides `L` within budget `B_L`. -/
theorem evalProg_auxDiagProg {L : Lang} {pL : WProg} {w : Word} {B_L : Nat}
    (hL : ∀ x : Word, x.length ≤ w.length → ∃ s, evalProg pL x B_L = some ([L x], s)) :
    ∃ used, evalProg (auxDiagProg pL) w (6 * 2 ^ (3 * (w.length + 1)) + B_L + 32) =
      some ([auxDiagLang L w], used) := by
  set F := 6 * 2 ^ (3 * (w.length + 1)) + B_L + 32
  have his : evalProg .isUnary w (w.length + 1) =
      some (match parseUnary w with | some _ => [true] | none => [false], w.length + 1) := by
    unfold evalProg; cases parseUnary w <;> simp
  have hw_le : w.length + 1 ≤ 2 ^ (3 * (w.length + 1)) := by
    have h1 : w.length + 1 ≤ 2 ^ w.length := succ_le_two_pow w.length
    have h2 : w.length ≤ 3 * (w.length + 1) := by omega
    exact le_trans h1 (Nat.pow_le_pow_right (by decide) h2)
  cases hp : parseUnary w with
  | none =>
      have hcv : headBool [false] = false := rfl
      have hconst : evalProg (.const [false]) w 2 = some ([false], 2) := by simp [evalProg]
      refine ⟨1 + (w.length + 1) + 2, ?_⟩
      have hev := evalProg_branch_false
        (t := .branch (.comp .headBit auxDiagSimProg)
          (.branch (.comp .headBit (.comp .tail auxDiagSimProg))
            (.branch (.comp .headBit (.comp .tail (.comp .tail auxDiagSimProg)))
              (.const [false]) (.comp .notBit (.comp pL .unaryRest)))
            (.branch (.comp .headBit (.comp .tail (.comp .tail auxDiagSimProg)))
              (.comp pL .unaryRest) (.const [true])))
          (.const [false]))
        (by simpa [hp] using his) hcv hconst (fuel := F) (by omega)
      simpa [auxDiagProg, auxDiagLang, hp] using hev
  | some p =>
      rcases p with ⟨e, x⟩
      have hlen := parseUnary_length hp
      have he_le : e ≤ w.length := by omega
      have hx_le : x.length ≤ w.length := by omega
      have hsim_le := auxDiagSimSteps_le w e he_le
      set S := auxDiagSimSteps w e
      have hsim := evalProg_auxDiagSimProg hp
      have hrest : evalProg .unaryRest w (w.length + 1) = some (x, w.length + 1) := by
        unfold evalProg; simp [hp]
      cases hrun : evalProg (decodeProg e.unpair.1) w (2 ^ w.length) with
      | none =>
          rw [hrun] at hsim
          have hhead : evalProg (.comp .headBit auxDiagSimProg) w (1 + S + 1) =
              some ([false], 1 + S + 1) :=
            evalProg_comp hsim (evalProg_headBit_exact [false]) (Nat.le_refl _)
          have hconst : evalProg (.const [false]) w 2 = some ([false], 2) := by simp [evalProg]
          have hinner := evalProg_branch_false
            (t := .branch (.comp .headBit (.comp .tail auxDiagSimProg))
              (.branch (.comp .headBit (.comp .tail (.comp .tail auxDiagSimProg)))
                (.const [false]) (.comp .notBit (.comp pL .unaryRest)))
              (.branch (.comp .headBit (.comp .tail (.comp .tail auxDiagSimProg)))
                (.comp pL .unaryRest) (.const [true])))
            hhead rfl hconst (Nat.le_refl _)
          refine ⟨1 + (w.length + 1) + (1 + (1 + S + 1) + 2), ?_⟩
          have hev := evalProg_branch_true (f := .const [false])
            (by simpa [hp] using his) rfl hinner (fuel := F) (by omega)
          simpa [auxDiagProg, auxDiagLang, hp, hrun] using hev
      | some r =>
          rcases r with ⟨out, _⟩
          rw [hrun] at hsim
          have hhead : evalProg (.comp .headBit auxDiagSimProg) w (1 + S + 1) =
              some ([true], 1 + S + 1) :=
            evalProg_comp hsim (evalProg_headBit_exact (true :: out)) (Nat.le_refl _)
          have htail : evalProg (.comp .tail auxDiagSimProg) w (1 + S + 1) =
              some (out, 1 + S + 1) :=
            evalProg_comp hsim (by unfold evalProg; simp) (Nat.le_refl _)
          have hb0 : evalProg (.comp .headBit (.comp .tail auxDiagSimProg)) w (1 + (1 + S + 1) + 1) =
              some (PolyTransducer.headBit.fn out, 1 + (1 + S + 1) + 1) :=
            evalProg_comp htail (evalProg_headBit_exact out) (Nat.le_refl _)
          have htail2 : evalProg (.comp .tail (.comp .tail auxDiagSimProg)) w
              (1 + (1 + S + 1) + 1) = some (out.tail, 1 + (1 + S + 1) + 1) :=
            evalProg_comp htail (by unfold evalProg; simp) (Nat.le_refl _)
          have hb1 : evalProg (.comp .headBit (.comp .tail (.comp .tail auxDiagSimProg))) w
              (1 + (1 + (1 + S + 1) + 1) + 1) =
              some (PolyTransducer.headBit.fn out.tail, 1 + (1 + (1 + S + 1) + 1) + 1) :=
            evalProg_comp htail2 (evalProg_headBit_exact out.tail) (Nat.le_refl _)
          rcases hL x hx_le with ⟨sL, hsL⟩
          have hsL_le : sL ≤ B_L := evalProg_steps_le hsL
          have hpLx : evalProg (.comp pL .unaryRest) w (1 + (w.length + 1) + sL) =
              some ([L x], 1 + (w.length + 1) + sL) :=
            evalProg_comp hrest (evalProg_at_used hsL) (Nat.le_refl _)
          have hnotpLx : evalProg (.comp .notBit (.comp pL .unaryRest)) w
              (1 + (1 + (w.length + 1) + sL) + 1) =
              some ([!L x], 1 + (1 + (w.length + 1) + sL) + 1) :=
            evalProg_comp hpLx (by unfold evalProg; simp [headBool]) (Nat.le_refl _)
          cases h0 : headBool out <;> cases h1 : headBool out.tail
          · have hconstT : evalProg (.const [true]) w 2 = some ([true], 2) := by simp [evalProg]
            have hbr2 := evalProg_branch_false (t := .comp pL .unaryRest)
              hb1 (by simp [h1]) hconstT (Nat.le_refl _)
            have hbr1 := evalProg_branch_false
              (t := .branch (.comp .headBit (.comp .tail (.comp .tail auxDiagSimProg)))
                (.const [false]) (.comp .notBit (.comp pL .unaryRest)))
              hb0 (by simp [h0]) hbr2 (Nat.le_refl _)
            have hbr0 := evalProg_branch_true (f := .const [false])
              hhead rfl hbr1 (Nat.le_refl _)
            have hev := evalProg_branch_true (f := .const [false])
              (by simpa [hp] using his) rfl hbr0 (fuel := F) (by omega)
            exact ⟨_, by simpa [auxDiagProg, auxDiagLang, hp, hrun, modeOfWord, h0, h1] using hev⟩
          · have hbr2 := evalProg_branch_true (f := .const [true])
              hb1 (by simp [h1]) hpLx (Nat.le_refl _)
            have hbr1 := evalProg_branch_false
              (t := .branch (.comp .headBit (.comp .tail (.comp .tail auxDiagSimProg)))
                (.const [false]) (.comp .notBit (.comp pL .unaryRest)))
              hb0 (by simp [h0]) hbr2 (Nat.le_refl _)
            have hbr0 := evalProg_branch_true (f := .const [false])
              hhead rfl hbr1 (Nat.le_refl _)
            have hev := evalProg_branch_true (f := .const [false])
              (by simpa [hp] using his) rfl hbr0 (fuel := F) (by omega)
            exact ⟨_, by simpa [auxDiagProg, auxDiagLang, hp, hrun, modeOfWord, h0, h1] using hev⟩
          · have hbr2 := evalProg_branch_false (t := .const [false])
              hb1 (by simp [h1]) hnotpLx (Nat.le_refl _)
            have hbr1 := evalProg_branch_true
              (f := .branch (.comp .headBit (.comp .tail (.comp .tail auxDiagSimProg)))
                (.comp pL .unaryRest) (.const [true]))
              hb0 (by simp [h0]) hbr2 (Nat.le_refl _)
            have hbr0 := evalProg_branch_true (f := .const [false])
              hhead rfl hbr1 (Nat.le_refl _)
            have hev := evalProg_branch_true (f := .const [false])
              (by simpa [hp] using his) rfl hbr0 (fuel := F) (by omega)
            exact ⟨_, by simpa [auxDiagProg, auxDiagLang, hp, hrun, modeOfWord, h0, h1] using hev⟩
          · have hconstF : evalProg (.const [false]) w 2 = some ([false], 2) := by simp [evalProg]
            have hbr2 := evalProg_branch_true (f := .comp .notBit (.comp pL .unaryRest))
              hb1 (by simp [h1]) hconstF (Nat.le_refl _)
            have hbr1 := evalProg_branch_true
              (f := .branch (.comp .headBit (.comp .tail (.comp .tail auxDiagSimProg)))
                (.comp pL .unaryRest) (.const [true]))
              hb0 (by simp [h0]) hbr2 (Nat.le_refl _)
            have hbr0 := evalProg_branch_true (f := .const [false])
              hhead rfl hbr1 (Nat.le_refl _)
            have hev := evalProg_branch_true (f := .const [false])
              (by simpa [hp] using his) rfl hbr0 (fuel := F) (by omega)
            exact ⟨_, by simpa [auxDiagProg, auxDiagLang, hp, hrun, modeOfWord, h0, h1] using hev⟩

/-- **`D_L ∈ E` (`auxDiagLang_mem_E`):** For every language `L ∈ InE`, the Homer–Kurtz–Royer
self-diagonalizing language `auxDiagLang L` belongs to `InE`. -/
theorem auxDiagLang_mem_E {L : Lang} (hL : InE L) : InE (auxDiagLang L) := by
  rcases hL with ⟨pL, d, hpL⟩
  refine ⟨auxDiagProg pL, d + 10, fun w => ?_⟩
  have hsub : ∀ x : Word, x.length ≤ w.length →
      ∃ s, evalProg pL x (2 ^ (d * (w.length + 1))) = some ([L x], s) := by
    intro x hx
    rcases hpL x with ⟨s, hs⟩
    have hpow : 2 ^ (d * (x.length + 1)) ≤ 2 ^ (d * (w.length + 1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left d (Nat.add_le_add_right hx 1))
    exact ⟨s, evalProg_fuel_mono _ _ _ _ _ _ hs hpow⟩
  rcases evalProg_auxDiagProg hsub with ⟨used, hu⟩
  have hbound : 6 * 2 ^ (3 * (w.length + 1)) + 2 ^ (d * (w.length + 1)) + 32 ≤
      2 ^ ((d + 10) * (w.length + 1)) := by
    have h1 : 3 * (w.length + 1) + 5 ≤ (d + 10) * (w.length + 1) := by nlinarith
    have h2 : d * (w.length + 1) + 2 ≤ (d + 10) * (w.length + 1) := by nlinarith
    have ha : 32 * 2 ^ (3 * (w.length + 1)) ≤ 2 ^ ((d + 10) * (w.length + 1)) := by
      have : 32 * 2 ^ (3 * (w.length + 1)) = 2 ^ (3 * (w.length + 1) + 5) := by
        rw [Nat.pow_add]; ring
      rw [this]
      exact Nat.pow_le_pow_right (by decide) h1
    have hb : 4 * 2 ^ (d * (w.length + 1)) ≤ 2 ^ ((d + 10) * (w.length + 1)) := by
      have : 4 * 2 ^ (d * (w.length + 1)) = 2 ^ (d * (w.length + 1) + 2) := by
        rw [Nat.pow_add]; ring
      rw [this]
      exact Nat.pow_le_pow_right (by decide) h2
    have hc : 128 ≤ 2 ^ ((d + 10) * (w.length + 1)) :=
      le_trans (by decide : 128 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by decide) (by nlinarith))
    omega
  exact ⟨used, evalProg_fuel_mono _ _ _ _ _ _ hu hbound⟩

/-- **`D_L ∈ EXP` (`auxDiagLang_mem_EXP`):** For every language `L ∈ InEXP`, the
Homer–Kurtz–Royer self-diagonalizing language `auxDiagLang L` belongs to `InEXP`. -/
theorem auxDiagLang_mem_EXP {L : Lang} (hL : InEXP L) : InEXP (auxDiagLang L) := by
  rcases hL with ⟨pL, c, k, hpL⟩
  let K := max k 1
  refine ⟨auxDiagProg pL, c + 10, K, fun w => ?_⟩
  have hsub : ∀ x : Word, x.length ≤ w.length →
      ∃ s, evalProg pL x (2 ^ (c * (w.length + 1) ^ K)) = some ([L x], s) := by
    intro x hx
    rcases hpL x with ⟨s, hs⟩
    have hpow1 : (x.length + 1) ^ k ≤ (w.length + 1) ^ k :=
      Nat.pow_le_pow_left (Nat.add_le_add_right hx 1) k
    have hpow2 : (w.length + 1) ^ k ≤ (w.length + 1) ^ K :=
      succ_pow_le_succ_pow w.length (le_max_left k 1)
    have hpow : 2 ^ (c * (x.length + 1) ^ k) ≤ 2 ^ (c * (w.length + 1) ^ K) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left c (le_trans hpow1 hpow2))
    exact ⟨s, evalProg_fuel_mono _ _ _ _ _ _ hs hpow⟩
  rcases evalProg_auxDiagProg hsub with ⟨used, hu⟩
  have hlin : w.length + 1 ≤ (w.length + 1) ^ K := by
    have := succ_pow_le_succ_pow w.length (le_max_right k 1)
    simpa using this
  have hbound : 6 * 2 ^ (3 * (w.length + 1)) + 2 ^ (c * (w.length + 1) ^ K) + 32 ≤
      2 ^ ((c + 10) * (w.length + 1) ^ K) := by
    have h1 : 3 * (w.length + 1) + 5 ≤ (c + 10) * (w.length + 1) ^ K := by nlinarith
    have h2 : c * (w.length + 1) ^ K + 2 ≤ (c + 10) * (w.length + 1) ^ K := by nlinarith
    have ha : 32 * 2 ^ (3 * (w.length + 1)) ≤ 2 ^ ((c + 10) * (w.length + 1) ^ K) := by
      have : 32 * 2 ^ (3 * (w.length + 1)) = 2 ^ (3 * (w.length + 1) + 5) := by
        rw [Nat.pow_add]; ring
      rw [this]
      exact Nat.pow_le_pow_right (by decide) h1
    have hb : 4 * 2 ^ (c * (w.length + 1) ^ K) ≤ 2 ^ ((c + 10) * (w.length + 1) ^ K) := by
      have : 4 * 2 ^ (c * (w.length + 1) ^ K) = 2 ^ (c * (w.length + 1) ^ K + 2) := by
        rw [Nat.pow_add]; ring
      rw [this]
      exact Nat.pow_le_pow_right (by decide) h2
    have hc : 128 ≤ 2 ^ ((c + 10) * (w.length + 1) ^ K) :=
      le_trans (by decide : 128 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by decide) (by nlinarith))
    omega
  exact ⟨used, evalProg_fuel_mono _ _ _ _ _ _ hu hbound⟩

/-! ## Section 3: Flagship Theorem 1 — The Homer–Kurtz–Royer (`1993`) Collapse -/

/-- **Core 6-Line Self-Diagonalization Cancellation Lemma (`hkr93_self_diag_cancellation`):**
If `auxDiagLang L ≤_{1-tt}^p H` via a concrete `PolyTransducer` `T`, then at the padded code
`e* = Nat.pair (encodeProg T.prog) pad` every input `x` eliminates `constFalse` and `constTrue`
by contradiction and cancels `negNot` by double negation, making
`f(x) := queryOfWord (T.fn (unary e* ++ x))` a pure polynomial-time many-one reduction
`L ≤_m^p H`. -/
theorem hkr93_self_diag_cancellation {L H : Lang} (hred : Red1TT (auxDiagLang L) H) :
    RedM L H := by
  rcases hred with ⟨T, hT⟩
  rcases exists_pad_poly_le_exp T.c T.k with ⟨pad, hpad⟩
  let eStar : Nat := Nat.pair (encodeProg T.prog) pad
  let Tf : PolyTransducer :=
    PolyTransducer.comp PolyTransducer.drop2
      (PolyTransducer.comp T (PolyTransducer.prependUnary eStar))
  refine ⟨Tf, fun x => ?_⟩
  let w : Word := unary eStar ++ x
  have hTf : Tf.fn x = queryOfWord (T.fn w) := rfl
  rw [hTf]
  have hw_len : pad ≤ w.length := by
    have hp_le : pad ≤ eStar := by
      simpa [eStar] using Nat.unpair_right_le eStar
    simp only [w, List.length_append, unary_length]
    omega
  have hbudget : T.c * (w.length + 1) ^ T.k ≤ 2 ^ w.length := hpad w.length hw_len
  rcases T.halts w with ⟨used, hrun⟩
  have hrun_exp : evalProg T.prog w (2 ^ w.length) = some (T.fn w, used) :=
    evalProg_fuel_mono _ T.prog w (T.fn w) used (2 ^ w.length) hrun hbudget
  have hdiag : auxDiagLang L w =
      match modeOfWord (T.fn w) with
      | .constFalse => true
      | .constTrue => false
      | .posId => L x
      | .negNot => !L x := by
    unfold auxDiagLang
    simp only [w, parseUnary_append]
    have hdec : decodeProg eStar.unpair.1 = T.prog := by
      simp [eStar]
    rw [hdec, hrun_exp]
  have hEq : (match modeOfWord (T.fn w) with
      | .constFalse => true
      | .constTrue => false
      | .posId => L x
      | .negNot => !L x) = evalMode (modeOfWord (T.fn w)) (H (queryOfWord (T.fn w))) := by
    rw [← hdiag]
    exact hT w
  cases hm : modeOfWord (T.fn w) with
  | constFalse =>
      simp [hm, evalMode] at hEq
  | constTrue =>
      simp [hm, evalMode] at hEq
  | posId =>
      simpa [hm, evalMode] using hEq
  | negNot =>
      simp only [hm, evalMode] at hEq
      cases hL : L x <;> cases hH : H (queryOfWord (T.fn w)) <;> simp [hL, hH] at hEq ⊢

/-- **General HKR Class Collapse (`hkr93_general_class_1tt_eq_m`):**
For ANY complexity class `𝒞 : Lang → Prop` closed under the self-diagonalizing operator
`auxDiagLang` (`∀ L, 𝒞 L → 𝒞 (auxDiagLang L)`), polynomial-time `1-tt`-hardness coincides
identically with polynomial-time many-one hardness (and likewise for completeness). -/
theorem hkr93_general_class_1tt_eq_m {𝒞 : Lang → Prop}
    (hclosed : ∀ L : Lang, 𝒞 L → 𝒞 (auxDiagLang L)) (H : Lang) :
    (Is1TTHard 𝒞 H ↔ IsMHard 𝒞 H) ∧ (Is1TTComplete 𝒞 H ↔ IsMComplete 𝒞 H) := by
  have hhard : Is1TTHard 𝒞 H ↔ IsMHard 𝒞 H :=
    ⟨fun h1 L hL => hkr93_self_diag_cancellation (h1 (auxDiagLang L) (hclosed L hL)),
     isMHard_imp_is1TTHard⟩
  exact ⟨hhard, ⟨fun ⟨hH, h1⟩ => ⟨hH, hhard.mp h1⟩, fun ⟨hH, hm⟩ => ⟨hH, hhard.mpr hm⟩⟩⟩

/-- **Flagship Theorem 1a (`hkr93_1tt_hard_iff_m_hard_E`, Homer–Kurtz–Royer 1993 Theorem 1):**
A language `H` is `≤_{1-tt}^p`-hard for `E = DTIME(2^{O(n)})` if and only if `H` is `≤_m^p`-hard
for `E`. -/
theorem hkr93_1tt_hard_iff_m_hard_E (H : Lang) :
    Is1TTHard InE H ↔ IsMHard InE H :=
  (hkr93_general_class_1tt_eq_m (fun _ hL => auxDiagLang_mem_E hL) H).1

/-- **Flagship Theorem 1b (`hkr93_1tt_complete_iff_m_complete_E`):**
`≤_{1-tt}^p`-completeness and `≤_m^p`-completeness coincide identically on `E = DTIME(2^{O(n)})`. -/
theorem hkr93_1tt_complete_iff_m_complete_E (H : Lang) :
    Is1TTComplete InE H ↔ IsMComplete InE H :=
  (hkr93_general_class_1tt_eq_m (fun _ hL => auxDiagLang_mem_E hL) H).2

/-- **Flagship Theorem 1c (`hkr93_1tt_hard_iff_m_hard_EXP`):**
A language `H` is `≤_{1-tt}^p`-hard for `EXP = DTIME(2^{poly(n)})` if and only if `H` is
`≤_m^p`-hard for `EXP`. -/
theorem hkr93_1tt_hard_iff_m_hard_EXP (H : Lang) :
    Is1TTHard InEXP H ↔ IsMHard InEXP H :=
  (hkr93_general_class_1tt_eq_m (fun _ hL => auxDiagLang_mem_EXP hL) H).1

/-- **Flagship Theorem 1d (`hkr93_1tt_complete_iff_m_complete_EXP`):**
`≤_{1-tt}^p`-completeness and `≤_m^p`-completeness coincide identically on
`EXP = DTIME(2^{poly(n)})`. -/
theorem hkr93_1tt_complete_iff_m_complete_EXP (H : Lang) :
    Is1TTComplete InEXP H ↔ IsMComplete InEXP H :=
  (hkr93_general_class_1tt_eq_m (fun _ hL => auxDiagLang_mem_EXP hL) H).2

/-! ## Section 4: Degree-Bounded Self-Diagonalization for Complement-Closed Classes -/

/-- Degree-`d` polynomial-clock variant of the HKR self-diagonalizing language `D_L^{(d)}`:
uses the polynomial step budget `(w.length + 1) ^ (d + 1)` so that inspecting the `1-tt` mode
runs strictly in `InP` (time `O(|w|^{d+2})`). -/
def auxDiagLangDeg (d : Nat) (L : Lang) (w : Word) : Bool :=
  match parseUnary w with
  | none => false
  | some (e, x) =>
      match evalProg (decodeProg e.unpair.1) w ((w.length + 1) ^ (d + 1)) with
      | none => false
      | some (out, _) =>
          match modeOfWord out with
          | .constFalse => true
          | .constTrue => false
          | .posId => L x
          | .negNot => !L x

/-- Polynomial-time mode classifier for `auxDiagLangDeg d`: returns `true` iff `w = unary e ++ x`
and `decodeProg e.unpair.1` halts within `(w.length + 1) ^ (d + 1)` steps in mode `m`. -/
def diagDegHasMode (d : Nat) (m : OneTTMode) (w : Word) : Bool :=
  match parseUnary w with
  | none => false
  | some (e, _) =>
      match evalProg (decodeProg e.unpair.1) w ((w.length + 1) ^ (d + 1)) with
      | none => false
      | some (out, _) => decide (modeOfWord out = m)

/-- Universal polynomial-clock simulator subprogram for degree `d`. -/
def auxDiagDegSimProg (d : Nat) : WProg :=
  .sim (.polyDeg d) .unaryTagLeft .id .id

/-- Concrete `WProg` checking whether `diagDegHasMode d m w = true` in polynomial time. -/
def diagDegHasModeProg (d : Nat) (m : OneTTMode) : WProg :=
  let sim := auxDiagDegSimProg d
  let b0 := WProg.comp .headBit (.comp .tail sim)
  let b1 := WProg.comp .headBit (.comp .tail (.comp .tail sim))
  let body :=
    match m with
    | .constFalse => .branch b0 (.const [false]) (.branch b1 (.const [false]) (.const [true]))
    | .posId => .branch b0 (.const [false]) (.branch b1 (.const [true]) (.const [false]))
    | .negNot => .branch b0 (.branch b1 (.const [false]) (.const [true])) (.const [false])
    | .constTrue => .branch b0 (.branch b1 (.const [true]) (.const [false])) (.const [false])
  .branch .isUnary (.branch (.comp .headBit sim) body (.const [false])) (.const [false])

/-- Exact step count of `auxDiagDegSimProg d` on a unary-tagged word `w` with tag `e`. -/
def auxDiagDegSimSteps (d : Nat) (w : Word) (e : Nat) : Nat :=
  1 + (w.length + 1) + 1 + 1 + ((e.unpair.1 + 1) * ((w.length + 1) ^ (d + 1) + 1) + 1)

/-- Polynomial upper bound on `auxDiagDegSimSteps d w e` whenever `e ≤ w.length`. -/
theorem auxDiagDegSimSteps_le (d : Nat) (w : Word) (e : Nat) (he : e ≤ w.length) :
    auxDiagDegSimSteps d w e ≤ 8 * (w.length + 1) ^ (d + 2) := by
  unfold auxDiagDegSimSteps
  have hu : e.unpair.1 ≤ w.length := le_trans (Nat.unpair_left_le e) he
  have h1 : 1 ≤ (w.length + 1) ^ (d + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hlin : w.length + 1 ≤ (w.length + 1) ^ (d + 2) := by
    simpa using succ_pow_le_succ_pow w.length (show 1 ≤ d + 2 by omega)
  have hmul : (e.unpair.1 + 1) * ((w.length + 1) ^ (d + 1) + 1) ≤
      2 * (w.length + 1) ^ (d + 2) := by
    have ha : e.unpair.1 + 1 ≤ w.length + 1 := Nat.add_le_add_right hu 1
    have hb : (w.length + 1) ^ (d + 1) + 1 ≤ 2 * (w.length + 1) ^ (d + 1) := by omega
    calc (e.unpair.1 + 1) * ((w.length + 1) ^ (d + 1) + 1)
        ≤ (w.length + 1) * (2 * (w.length + 1) ^ (d + 1)) := Nat.mul_le_mul ha hb
      _ = 2 * ((w.length + 1) ^ (d + 1) * (w.length + 1)) := by ring
      _ = 2 * (w.length + 1) ^ (d + 2) := by rw [← Nat.pow_succ]
  have hpow2 : 1 ≤ (w.length + 1) ^ (d + 2) := Nat.one_le_pow _ _ (Nat.succ_pos _)
  omega

/-- Every mode-inspection predicate `diagDegHasMode d m` belongs to `InP`. -/
theorem diagDegHasMode_inP (d : Nat) (m : OneTTMode) : InP (diagDegHasMode d m) := by
  refine ⟨diagDegHasModeProg d m, 40, d + 2, fun w => ?_⟩
  set F := 40 * (w.length + 1) ^ (d + 2)
  have hpow1 : 1 ≤ (w.length + 1) ^ (d + 2) := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hlin : w.length + 1 ≤ (w.length + 1) ^ (d + 2) := by
    simpa using succ_pow_le_succ_pow w.length (show 1 ≤ d + 2 by omega)
  have his : evalProg .isUnary w (w.length + 1) =
      some (match parseUnary w with | some _ => [true] | none => [false], w.length + 1) := by
    unfold evalProg; cases parseUnary w <;> simp
  cases hp : parseUnary w with
  | none =>
      have hconstF : evalProg (.const [false]) w 2 = some ([false], 2) := by simp [evalProg]
      refine ⟨1 + (w.length + 1) + 2, ?_⟩
      have hev := evalProg_branch_false
        (t := .branch (.comp .headBit (auxDiagDegSimProg d))
          (match m with
          | .constFalse => .branch (.comp .headBit (.comp .tail (auxDiagDegSimProg d)))
              (.const [false])
              (.branch (.comp .headBit (.comp .tail (.comp .tail (auxDiagDegSimProg d))))
                (.const [false]) (.const [true]))
          | .posId => .branch (.comp .headBit (.comp .tail (auxDiagDegSimProg d)))
              (.const [false])
              (.branch (.comp .headBit (.comp .tail (.comp .tail (auxDiagDegSimProg d))))
                (.const [true]) (.const [false]))
          | .negNot => .branch (.comp .headBit (.comp .tail (auxDiagDegSimProg d)))
              (.branch (.comp .headBit (.comp .tail (.comp .tail (auxDiagDegSimProg d))))
                (.const [false]) (.const [true]))
              (.const [false])
          | .constTrue => .branch (.comp .headBit (.comp .tail (auxDiagDegSimProg d)))
              (.branch (.comp .headBit (.comp .tail (.comp .tail (auxDiagDegSimProg d))))
                (.const [true]) (.const [false]))
              (.const [false]))
          (.const [false]))
        (by simpa [hp] using his) rfl hconstF (fuel := F) (by omega)
      simpa [diagDegHasModeProg, diagDegHasMode, hp] using hev
  | some p =>
      rcases p with ⟨e, x⟩
      have hlen := parseUnary_length hp
      have he_le : e ≤ w.length := by omega
      have hS_le := auxDiagDegSimSteps_le d w e he_le
      set S := auxDiagDegSimSteps d w e
      have hc : evalProg .unaryTagLeft w (w.length + 1) =
          some (unary e.unpair.1, w.length + 1) := by
        unfold evalProg; simp [hp]
      have ht : evalProg .id w 1 = some (w, 1) := by unfold evalProg; simp
      have hb : evalProg .id w 1 = some (w, 1) := by unfold evalProg; simp
      have hsim : evalProg (auxDiagDegSimProg d) w S =
          match evalProg (decodeProg e.unpair.1) w ((w.length + 1) ^ (d + 1)) with
          | some (out, _) => some (true :: out, S)
          | none => some ([false], S) := by
        have hs := evalProg_sim (bk := .polyDeg d) hc ht hb (fuel := S) (by
          simp [S, auxDiagDegSimSteps, evalBudget])
        rw [unaryLen_unary] at hs
        cases hrun : evalProg (decodeProg e.unpair.1) w ((w.length + 1) ^ (d + 1)) <;>
          simpa [auxDiagDegSimProg, S, auxDiagDegSimSteps, evalBudget, hrun] using hs
      cases hrun : evalProg (decodeProg e.unpair.1) w ((w.length + 1) ^ (d + 1)) with
      | none =>
          rw [hrun] at hsim
          have hhead : evalProg (.comp .headBit (auxDiagDegSimProg d)) w (1 + S + 1) =
              some ([false], 1 + S + 1) :=
            evalProg_comp hsim (evalProg_headBit_exact [false]) (Nat.le_refl _)
          have hconstF : evalProg (.const [false]) w 2 = some ([false], 2) := by simp [evalProg]
          have hbr0 := evalProg_branch_false
            (t := match m with
              | .constFalse => .branch (.comp .headBit (.comp .tail (auxDiagDegSimProg d)))
                  (.const [false])
                  (.branch (.comp .headBit (.comp .tail (.comp .tail (auxDiagDegSimProg d))))
                    (.const [false]) (.const [true]))
              | .posId => .branch (.comp .headBit (.comp .tail (auxDiagDegSimProg d)))
                  (.const [false])
                  (.branch (.comp .headBit (.comp .tail (.comp .tail (auxDiagDegSimProg d))))
                    (.const [true]) (.const [false]))
              | .negNot => .branch (.comp .headBit (.comp .tail (auxDiagDegSimProg d)))
                  (.branch (.comp .headBit (.comp .tail (.comp .tail (auxDiagDegSimProg d))))
                    (.const [false]) (.const [true]))
                  (.const [false])
              | .constTrue => .branch (.comp .headBit (.comp .tail (auxDiagDegSimProg d)))
                  (.branch (.comp .headBit (.comp .tail (.comp .tail (auxDiagDegSimProg d))))
                    (.const [true]) (.const [false]))
                  (.const [false]))
            hhead rfl hconstF (Nat.le_refl _)
          have hev := evalProg_branch_true (f := .const [false])
            (by simpa [hp] using his) rfl hbr0 (fuel := F) (by omega)
          exact ⟨_, by simpa [diagDegHasModeProg, diagDegHasMode, hp, hrun] using hev⟩
      | some r =>
          rcases r with ⟨out, _⟩
          rw [hrun] at hsim
          have hhead : evalProg (.comp .headBit (auxDiagDegSimProg d)) w (1 + S + 1) =
              some ([true], 1 + S + 1) :=
            evalProg_comp hsim (evalProg_headBit_exact (true :: out)) (Nat.le_refl _)
          have htail : evalProg (.comp .tail (auxDiagDegSimProg d)) w (1 + S + 1) =
              some (out, 1 + S + 1) :=
            evalProg_comp hsim (by unfold evalProg; simp) (Nat.le_refl _)
          have hb0 : evalProg (.comp .headBit (.comp .tail (auxDiagDegSimProg d))) w
              (1 + (1 + S + 1) + 1) =
              some (PolyTransducer.headBit.fn out, 1 + (1 + S + 1) + 1) :=
            evalProg_comp htail (evalProg_headBit_exact out) (Nat.le_refl _)
          have htail2 : evalProg (.comp .tail (.comp .tail (auxDiagDegSimProg d))) w
              (1 + (1 + S + 1) + 1) = some (out.tail, 1 + (1 + S + 1) + 1) :=
            evalProg_comp htail (by unfold evalProg; simp) (Nat.le_refl _)
          have hb1 : evalProg (.comp .headBit (.comp .tail (.comp .tail (auxDiagDegSimProg d)))) w
              (1 + (1 + (1 + S + 1) + 1) + 1) =
              some (PolyTransducer.headBit.fn out.tail, 1 + (1 + (1 + S + 1) + 1) + 1) :=
            evalProg_comp htail2 (evalProg_headBit_exact out.tail) (Nat.le_refl _)
          have hT : evalProg (.const [true]) w 2 = some ([true], 2) := by simp [evalProg]
          have hF : evalProg (.const [false]) w 2 = some ([false], 2) := by simp [evalProg]
          cases m with
          | constFalse =>
              cases h0 : headBool out with
              | true =>
                  have hbr1 := evalProg_branch_true
                    (f := .branch (.comp .headBit (.comp .tail (.comp .tail (auxDiagDegSimProg d))))
                      (.const [false]) (.const [true]))
                    hb0 (by simp [h0]) hF (Nat.le_refl _)
                  have hbr0 := evalProg_branch_true (f := .const [false]) hhead rfl hbr1 (Nat.le_refl _)
                  have hev := evalProg_branch_true (f := .const [false])
                    (by simpa [hp] using his) rfl hbr0 (fuel := F) (by omega)
                  exact ⟨_, by cases h1 : headBool out.tail <;>
                    simpa [diagDegHasModeProg, diagDegHasMode, hp, hrun, modeOfWord, h0, h1] using hev⟩
              | false =>
                  cases h1 : headBool out.tail with
                  | true =>
                      have hbr2 := evalProg_branch_true (f := .const [true]) hb1 (by simp [h1]) hF (Nat.le_refl _)
                      have hbr1 := evalProg_branch_false (t := .const [false]) hb0 (by simp [h0]) hbr2 (Nat.le_refl _)
                      have hbr0 := evalProg_branch_true (f := .const [false]) hhead rfl hbr1 (Nat.le_refl _)
                      have hev := evalProg_branch_true (f := .const [false])
                        (by simpa [hp] using his) rfl hbr0 (fuel := F) (by omega)
                      exact ⟨_, by simpa [diagDegHasModeProg, diagDegHasMode, hp, hrun, modeOfWord, h0, h1] using hev⟩
                  | false =>
                      have hbr2 := evalProg_branch_false (t := .const [false]) hb1 (by simp [h1]) hT (Nat.le_refl _)
                      have hbr1 := evalProg_branch_false (t := .const [false]) hb0 (by simp [h0]) hbr2 (Nat.le_refl _)
                      have hbr0 := evalProg_branch_true (f := .const [false]) hhead rfl hbr1 (Nat.le_refl _)
                      have hev := evalProg_branch_true (f := .const [false])
                        (by simpa [hp] using his) rfl hbr0 (fuel := F) (by omega)
                      exact ⟨_, by simpa [diagDegHasModeProg, diagDegHasMode, hp, hrun, modeOfWord, h0, h1] using hev⟩
          | posId =>
              cases h0 : headBool out with
              | true =>
                  have hbr1 := evalProg_branch_true
                    (f := .branch (.comp .headBit (.comp .tail (.comp .tail (auxDiagDegSimProg d))))
                      (.const [true]) (.const [false]))
                    hb0 (by simp [h0]) hF (Nat.le_refl _)
                  have hbr0 := evalProg_branch_true (f := .const [false]) hhead rfl hbr1 (Nat.le_refl _)
                  have hev := evalProg_branch_true (f := .const [false])
                    (by simpa [hp] using his) rfl hbr0 (fuel := F) (by omega)
                  exact ⟨_, by cases h1 : headBool out.tail <;>
                    simpa [diagDegHasModeProg, diagDegHasMode, hp, hrun, modeOfWord, h0, h1] using hev⟩
              | false =>
                  cases h1 : headBool out.tail with
                  | true =>
                      have hbr2 := evalProg_branch_true (f := .const [false]) hb1 (by simp [h1]) hT (Nat.le_refl _)
                      have hbr1 := evalProg_branch_false (t := .const [false]) hb0 (by simp [h0]) hbr2 (Nat.le_refl _)
                      have hbr0 := evalProg_branch_true (f := .const [false]) hhead rfl hbr1 (Nat.le_refl _)
                      have hev := evalProg_branch_true (f := .const [false])
                        (by simpa [hp] using his) rfl hbr0 (fuel := F) (by omega)
                      exact ⟨_, by simpa [diagDegHasModeProg, diagDegHasMode, hp, hrun, modeOfWord, h0, h1] using hev⟩
                  | false =>
                      have hbr2 := evalProg_branch_false (t := .const [true]) hb1 (by simp [h1]) hF (Nat.le_refl _)
                      have hbr1 := evalProg_branch_false (t := .const [false]) hb0 (by simp [h0]) hbr2 (Nat.le_refl _)
                      have hbr0 := evalProg_branch_true (f := .const [false]) hhead rfl hbr1 (Nat.le_refl _)
                      have hev := evalProg_branch_true (f := .const [false])
                        (by simpa [hp] using his) rfl hbr0 (fuel := F) (by omega)
                      exact ⟨_, by simpa [diagDegHasModeProg, diagDegHasMode, hp, hrun, modeOfWord, h0, h1] using hev⟩
          | negNot =>
              cases h0 : headBool out with
              | false =>
                  have hbr1 := evalProg_branch_false
                    (t := .branch (.comp .headBit (.comp .tail (.comp .tail (auxDiagDegSimProg d))))
                      (.const [false]) (.const [true]))
                    hb0 (by simp [h0]) hF (Nat.le_refl _)
                  have hbr0 := evalProg_branch_true (f := .const [false]) hhead rfl hbr1 (Nat.le_refl _)
                  have hev := evalProg_branch_true (f := .const [false])
                    (by simpa [hp] using his) rfl hbr0 (fuel := F) (by omega)
                  exact ⟨_, by cases h1 : headBool out.tail <;>
                    simpa [diagDegHasModeProg, diagDegHasMode, hp, hrun, modeOfWord, h0, h1] using hev⟩
              | true =>
                  cases h1 : headBool out.tail with
                  | true =>
                      have hbr2 := evalProg_branch_true (f := .const [true]) hb1 (by simp [h1]) hF (Nat.le_refl _)
                      have hbr1 := evalProg_branch_true (f := .const [false]) hb0 (by simp [h0]) hbr2 (Nat.le_refl _)
                      have hbr0 := evalProg_branch_true (f := .const [false]) hhead rfl hbr1 (Nat.le_refl _)
                      have hev := evalProg_branch_true (f := .const [false])
                        (by simpa [hp] using his) rfl hbr0 (fuel := F) (by omega)
                      exact ⟨_, by simpa [diagDegHasModeProg, diagDegHasMode, hp, hrun, modeOfWord, h0, h1] using hev⟩
                  | false =>
                      have hbr2 := evalProg_branch_false (t := .const [false]) hb1 (by simp [h1]) hT (Nat.le_refl _)
                      have hbr1 := evalProg_branch_true (f := .const [false]) hb0 (by simp [h0]) hbr2 (Nat.le_refl _)
                      have hbr0 := evalProg_branch_true (f := .const [false]) hhead rfl hbr1 (Nat.le_refl _)
                      have hev := evalProg_branch_true (f := .const [false])
                        (by simpa [hp] using his) rfl hbr0 (fuel := F) (by omega)
                      exact ⟨_, by simpa [diagDegHasModeProg, diagDegHasMode, hp, hrun, modeOfWord, h0, h1] using hev⟩
          | constTrue =>
              cases h0 : headBool out with
              | false =>
                  have hbr1 := evalProg_branch_false
                    (t := .branch (.comp .headBit (.comp .tail (.comp .tail (auxDiagDegSimProg d))))
                      (.const [true]) (.const [false]))
                    hb0 (by simp [h0]) hF (Nat.le_refl _)
                  have hbr0 := evalProg_branch_true (f := .const [false]) hhead rfl hbr1 (Nat.le_refl _)
                  have hev := evalProg_branch_true (f := .const [false])
                    (by simpa [hp] using his) rfl hbr0 (fuel := F) (by omega)
                  exact ⟨_, by cases h1 : headBool out.tail <;>
                    simpa [diagDegHasModeProg, diagDegHasMode, hp, hrun, modeOfWord, h0, h1] using hev⟩
              | true =>
                  cases h1 : headBool out.tail with
                  | true =>
                      have hbr2 := evalProg_branch_true (f := .const [false]) hb1 (by simp [h1]) hT (Nat.le_refl _)
                      have hbr1 := evalProg_branch_true (f := .const [false]) hb0 (by simp [h0]) hbr2 (Nat.le_refl _)
                      have hbr0 := evalProg_branch_true (f := .const [false]) hhead rfl hbr1 (Nat.le_refl _)
                      have hev := evalProg_branch_true (f := .const [false])
                        (by simpa [hp] using his) rfl hbr0 (fuel := F) (by omega)
                      exact ⟨_, by simpa [diagDegHasModeProg, diagDegHasMode, hp, hrun, modeOfWord, h0, h1] using hev⟩
                  | false =>
                      have hbr2 := evalProg_branch_false (t := .const [true]) hb1 (by simp [h1]) hF (Nat.le_refl _)
                      have hbr1 := evalProg_branch_true (f := .const [false]) hb0 (by simp [h0]) hbr2 (Nat.le_refl _)
                      have hbr0 := evalProg_branch_true (f := .const [false]) hhead rfl hbr1 (Nat.le_refl _)
                      have hev := evalProg_branch_true (f := .const [false])
                        (by simpa [hp] using his) rfl hbr0 (fuel := F) (by omega)
                      exact ⟨_, by simpa [diagDegHasModeProg, diagDegHasMode, hp, hrun, modeOfWord, h0, h1] using hev⟩

/-- Extract the payload after a leading unary prefix, defaulting to `[]` if malformed. -/
def unaryPayload (w : Word) : Word :=
  match parseUnary w with
  | some (_, x) => x
  | none => []

/-- `unaryPayload` is computable in linear time by `WProg.unaryRest`. -/
def PolyTransducer.unaryRest : PolyTransducer where
  prog := .unaryRest
  c := 1
  k := 1
  fn := unaryPayload
  halts := fun x => ⟨x.length + 1, by
    unfold evalProg
    cases hp : parseUnary x <;> simp [unaryPayload, hp]⟩

/-- Structural closure bundle for a complexity class `𝒞`: closed under complement,
polynomial-time many-one pullbacks (which includes `unaryPayload`), constants, and
`InP`-guarded conditional branching. Every standard deterministic or complement-closed class
(`E`, `EXP`, `PSPACE`, `Δ_k^P`, and `NP` whenever `NP = co-NP`) satisfies this interface. -/
structure ClosedUnderPDispatch (𝒞 : Lang → Prop) : Prop where
  -- Closure under Boolean complement (`L ∈ 𝒞 → Lᶜ ∈ 𝒞`).
  compl : ∀ {L : Lang}, 𝒞 L → 𝒞 (complLang L)
  -- Closure under constant languages (`fun _ => b`).
  const : ∀ b : Bool, 𝒞 (fun _ => b)
  -- Closure under polynomial-time many-one pullbacks (`RedM A B → 𝒞 B → 𝒞 A`).
  redM : ∀ {A B : Lang}, RedM A B → 𝒞 B → 𝒞 A
  -- Closure under `InP`-guarded branching (`P ∈ InP → A, B ∈ 𝒞 → (if P then A else B) ∈ 𝒞`).
  branchP : ∀ {P A B : Lang}, InP P → 𝒞 A → 𝒞 B →
    𝒞 (fun w => if P w then A w else B w)

/-- Express `auxDiagLangDeg d L` as a 3-stage `InP`-guarded branch tree over `L ∘ unaryPayload`,
`complLang L ∘ unaryPayload`, `fun _ => true`, and `fun _ => false`. -/
theorem auxDiagLangDeg_eq_branch (d : Nat) (L : Lang) :
    auxDiagLangDeg d L =
      fun w =>
        if diagDegHasMode d .constFalse w then true
        else if diagDegHasMode d .posId w then L (unaryPayload w)
        else if diagDegHasMode d .negNot w then (complLang L) (unaryPayload w)
        else false := by
  funext w
  unfold auxDiagLangDeg diagDegHasMode unaryPayload complLang
  cases hp : parseUnary w with
  | none => simp
  | some p =>
      rcases p with ⟨e, x⟩
      cases hrun : evalProg (decodeProg e.unpair.1) w ((w.length + 1) ^ (d + 1)) with
      | none => simp [hrun]
      | some r =>
          rcases r with ⟨out, _⟩
          cases hm : modeOfWord out <;> simp [hrun, hm]

/-- Any complexity class satisfying `ClosedUnderPDispatch` is closed under `auxDiagLangDeg d`. -/
theorem auxDiagLangDeg_mem_of_closed {𝒞 : Lang → Prop} (h𝒞 : ClosedUnderPDispatch 𝒞)
    (d : Nat) {L : Lang} (hL : 𝒞 L) :
    𝒞 (auxDiagLangDeg d L) := by
  rw [auxDiagLangDeg_eq_branch d L]
  have hLpay : 𝒞 (fun w => L (unaryPayload w)) :=
    h𝒞.redM ⟨PolyTransducer.unaryRest, fun _ => rfl⟩ hL
  have hCLpay : 𝒞 (fun w => (complLang L) (unaryPayload w)) :=
    h𝒞.redM ⟨PolyTransducer.unaryRest, fun _ => rfl⟩ (h𝒞.compl hL)
  refine h𝒞.branchP (diagDegHasMode_inP d .constFalse) (h𝒞.const true) ?_
  refine h𝒞.branchP (diagDegHasMode_inP d .posId) hLpay ?_
  exact h𝒞.branchP (diagDegHasMode_inP d .negNot) hCLpay (h𝒞.const false)

/-- **Degree-`d` Self-Diagonalization Cancellation Lemma (`hkr93_deg_self_diag_cancellation`):**
Any degree-`d` `1-tt` reduction from `auxDiagLangDeg d L` to `H` compiles directly to a concrete
many-one reduction `RedM L H`. -/
theorem hkr93_deg_self_diag_cancellation {d : Nat} {L H : Lang}
    (hred : Red1TTDeg d (auxDiagLangDeg d L) H) :
    RedM L H := by
  rcases hred with ⟨T, hdeg, hT⟩
  rcases exists_pad_poly_le_succ_deg T.c d with ⟨pad, hpad⟩
  let eStar : Nat := Nat.pair (encodeProg T.prog) pad
  let Tf : PolyTransducer :=
    PolyTransducer.comp PolyTransducer.drop2
      (PolyTransducer.comp T (PolyTransducer.prependUnary eStar))
  refine ⟨Tf, fun x => ?_⟩
  let w : Word := unary eStar ++ x
  have hTf : Tf.fn x = queryOfWord (T.fn w) := rfl
  rw [hTf]
  have hw_len : pad ≤ w.length := by
    have hp_le : pad ≤ eStar := by
      simpa [eStar] using Nat.unpair_right_le eStar
    simp only [w, List.length_append, unary_length]
    omega
  have hbudget : T.c * (w.length + 1) ^ T.k ≤ (w.length + 1) ^ (d + 1) := by
    have h1 : T.c * (w.length + 1) ^ T.k ≤ T.c * (w.length + 1) ^ d :=
      Nat.mul_le_mul_left T.c (succ_pow_le_succ_pow w.length hdeg)
    exact le_trans h1 (hpad w.length hw_len)
  rcases T.halts w with ⟨used, hrun⟩
  have hrun_deg : evalProg T.prog w ((w.length + 1) ^ (d + 1)) = some (T.fn w, used) :=
    evalProg_fuel_mono _ T.prog w (T.fn w) used ((w.length + 1) ^ (d + 1)) hrun hbudget
  have hdiag : auxDiagLangDeg d L w =
      match modeOfWord (T.fn w) with
      | .constFalse => true
      | .constTrue => false
      | .posId => L x
      | .negNot => !L x := by
    unfold auxDiagLangDeg
    simp only [w, parseUnary_append]
    have hdec : decodeProg eStar.unpair.1 = T.prog := by simp [eStar]
    rw [hdec, hrun_deg]
  have hEq : (match modeOfWord (T.fn w) with
      | .constFalse => true
      | .constTrue => false
      | .posId => L x
      | .negNot => !L x) = evalMode (modeOfWord (T.fn w)) (H (queryOfWord (T.fn w))) := by
    rw [← hdiag]
    exact hT w
  cases hm : modeOfWord (T.fn w) with
  | constFalse => simp [hm, evalMode] at hEq
  | constTrue => simp [hm, evalMode] at hEq
  | posId => simpa [hm, evalMode] using hEq
  | negNot =>
      simp only [hm, evalMode] at hEq
      cases hL : L x <;> cases hH : H (queryOfWord (T.fn w)) <;> simp [hL, hH] at hEq ⊢

/-- **General Complement-Closed Fixed-Degree Collapse
(`hkr93_general_complement_closed_deg_collapse`):**
For EVERY complexity class `𝒞` satisfying `ClosedUnderPDispatch 𝒞` (closed under complement and
`InP`-guarded branching/pullbacks) and every fixed degree `d : Nat`, every `≤_{1-tt}^{O(n^d)}`-hard
language for `𝒞` is `≤_m^p`-hard for `𝒞`. -/
theorem hkr93_general_complement_closed_deg_collapse {𝒞 : Lang → Prop}
    (h𝒞 : ClosedUnderPDispatch 𝒞) (d : Nat) {H : Lang}
    (hH : Is1TTDegHard 𝒞 d H) :
    IsMHard 𝒞 H :=
  fun L hL => hkr93_deg_self_diag_cancellation (hH (auxDiagLangDeg d L)
    (auxDiagLangDeg_mem_of_closed h𝒞 d hL))

end PNP.HKR93
