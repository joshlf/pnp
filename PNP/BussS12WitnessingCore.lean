import PNP.PV1BoundedArithmetic

/-!
# Buss `S¹₂` / `IS¹₂` Bounded Arithmetic Core: Syntax, Sequent Calculi, and `Σ₁ᵇ` Witnessing Primitives

This core module provides the foundational syntax, arithmetic library, sequent calculi, and
witnessing-translation primitives for Samuel Buss's (1986) classical (`S¹₂`) and intuitionistic
(`IS¹₂`) bounded arithmetic over Cook's Cobham function algebra (`PNP.PV1BoundedArithmetic.PV1Func`).
The main witnessing induction, physical clocked `BinaryMachine` `FP` compilation, and syntactic
circuit-lower-bound refuter extraction live in the companion module `PNP.BussS12Witnessing`.

## Architecture

1. **Section 1 — Pure `PV₁` Binary Arithmetic, Pairing, and Fixed-Width Sequence Encodings:**
   - Constructs `succFunc`, `bitLenFunc`, `concatBitsFunc`, `shlBoundedFunc`, `shrBoundedFunc`,
     `shrFunc`, `modPow2Func`, equal-width binary pairing (`pairPV1Func`, `fstPV1Func`, `sndPV1Func`),
     and polynomial-bit-length fixed-width arrays (`padAppendPV1Func`, `seqGetPV1Func`) inside
     `PV1Func false`.
   - Proves exact arithmetic specifications (`fstNat_pairNat`, `sndNat_pairNat`,
     `seqGetNat_padAppend_step`) and linear/polynomial bit-length bounds constructively.
2. **Section 2 — Syntactic `S¹₂` and `IS¹₂` Formula Hierarchy, `BASIC` Axioms, and Sequent Calculi:**
   - Defines `BussForm ctx` over `PV1Term false ctx` with propositional connectives, sharply bounded
     quantifiers (`∀y ≤ |t|`, `∃y ≤ |t|`), and bounded quantifiers (`∀y ≤ t`, `∃y ≤ t`).
   - Classifies sharply bounded formulas (`IsSigma0b`) and `Σ₁ᵇ` formulas (`IsSigma1b`), defines
     standard-model truth `Sat` and decidable evaluation `evalSigma0b`, formalizes `BussBasicAx`,
     and defines the Gentzen sequent calculi `S12Proof` (classical multi-succedent `LKB` with
     `Σ₁ᵇ`-cut and `Σ₁ᵇ`-`PIND`) and `IS12Proof` (intuitionistic single-succedent `LJB` with
     `Σ₁ᵇ`-cut and `Σ₁ᵇ`-`PIND`), proving `is12_to_s12` and `pv1_qf_embeds_into_s12`.
3. **Section 3 — Buss's `Σ₁ᵇ` Witnessing Translation, Synthesis, and Trimming Primitives:**
   - Builds fixed-width `PV₁` sequences (`buildSeqPV1Func`), compiles every sharply bounded formula
     into a `0/1`-valued `PV₁` decider (`sigma0bFunc`) and witness synthesizer (`sigma0bWitnessFunc`),
     defines Buss's witnessing predicate `witnessBool` and its `PV₁` verifier `witnessCheckFunc`,
     and constructs the polynomial witness trimmer `trimWitnessFunc` (`witBoundPoly`) preventing
     exponential witness blowup across `Σ₁ᵇ`-`PIND` recursions.

## Scope Notes

- `S12Proof` and `IS12Proof` formalize free-cut-free (`Σ₁ᵇ`-cut, `Σ₁ᵇ`-`PIND`) derivations directly;
  Gentzen free-cut elimination from arbitrary unbounded-formula cuts to `Σ₁ᵇ`-cuts is assumed as the
  normal-form presentation of the calculus.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BussS12Witnessing

open PNP.PV1BoundedArithmetic

/-! ## Section 1: Pure `PV₁` Binary Arithmetic, Pairing, and Fixed-Width Sequences -/

/-- Pure (oracle-independent) evaluation of a `PV1Term false ctx`. -/
def evalTermPure {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) : Nat :=
  evalTerm defaultOracleFamily ρ t

/-- Compiling a pure `PV1Term false ctx` to `PV1Func false ctx` preserves `evalTermPure`. -/
theorem evalPV1Pure_termToFunc {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    evalPV1Pure t.toFunc ρ = evalTermPure ρ t :=
  evalPV1_termToFunc defaultOracleFamily ρ t

/-- Evaluation of `.zero k` under `evalPV1Pure`. -/
theorem evalPV1Pure_zero {k : Nat} (xs : Fin k → Nat) :
    evalPV1Pure (.zero k) xs = 0 := rfl

/-- Evaluation of `.proj i` under `evalPV1Pure`. -/
theorem evalPV1Pure_proj {k : Nat} (i : Fin k) (xs : Fin k → Nat) :
    evalPV1Pure (.proj i) xs = xs i := rfl

/-- Evaluation of `.s0` under `evalPV1Pure`. -/
theorem evalPV1Pure_s0 (xs : Fin 1 → Nat) : evalPV1Pure .s0 xs = 2 * xs 0 := rfl

/-- Evaluation of `.s1` under `evalPV1Pure`. -/
theorem evalPV1Pure_s1 (xs : Fin 1 → Nat) : evalPV1Pure .s1 xs = 2 * xs 0 + 1 := rfl

/-- Evaluation of `.half` under `evalPV1Pure`. -/
theorem evalPV1Pure_half (xs : Fin 1 → Nat) : evalPV1Pure .half xs = xs 0 / 2 := rfl

/-- Evaluation of `.smash` under `evalPV1Pure`. -/
theorem evalPV1Pure_smash (xs : Fin 2 → Nat) : evalPV1Pure .smash xs = smash (xs 0) (xs 1) := rfl

/-- Evaluation of `.cond` under `evalPV1Pure`. -/
theorem evalPV1Pure_cond (xs : Fin 3 → Nat) :
    evalPV1Pure .cond xs = if xs 0 = 0 then xs 2 else xs 1 := rfl

/-- Evaluation of `.eqB` under `evalPV1Pure`. -/
theorem evalPV1Pure_eqB (xs : Fin 2 → Nat) :
    evalPV1Pure .eqB xs = if xs 0 = xs 1 then 1 else 0 := rfl

/-- Evaluation of `.leB` under `evalPV1Pure`. -/
theorem evalPV1Pure_leB (xs : Fin 2 → Nat) :
    evalPV1Pure .leB xs = if xs 0 ≤ xs 1 then 1 else 0 := rfl

/-- Evaluation of `.comp` under `evalPV1Pure`. -/
theorem evalPV1Pure_comp {m k : Nat} (f : PV1Func false m) (gs : Fin m → PV1Func false k)
    (xs : Fin k → Nat) :
    evalPV1Pure (.comp f gs) xs = evalPV1Pure f (fun j => evalPV1Pure (gs j) xs) := rfl

/-- Evaluation of `.lrn` under `evalPV1Pure`. -/
theorem evalPV1Pure_lrn {k : Nat} (g : PV1Func false k) (h0 h1 : PV1Func false (k + 2))
    (b : PV1Func false (k + 1)) (xs : Fin (k + 1) → Nat) :
    evalPV1Pure (.lrn g h0 h1 b) xs =
      evalLRN (evalPV1Pure g (tailEnv xs))
        (fun cur prev => evalPV1Pure h0 (consEnv cur (consEnv prev (tailEnv xs))))
        (fun cur prev => evalPV1Pure h1 (consEnv cur (consEnv prev (tailEnv xs))))
        (fun cur => evalPV1Pure b (consEnv cur (tailEnv xs)))
        (xs 0) := rfl

/-- Index `0` of `vec2 a b`. -/
@[simp] theorem vec2_zero {α : Type} (a b : α) : vec2 a b 0 = a := rfl

/-- Index `1` of `vec2 a b`. -/
@[simp] theorem vec2_one {α : Type} (a b : α) : vec2 a b 1 = b := rfl

/-- Index `0` of `vec3 a b c`. -/
@[simp] theorem vec3_zero {α : Type} (a b c : α) : vec3 a b c 0 = a := rfl

/-- Index `1` of `vec3 a b c`. -/
@[simp] theorem vec3_one {α : Type} (a b c : α) : vec3 a b c 1 = b := rfl

/-- Index `2` of `vec3 a b c`. -/
@[simp] theorem vec3_two {α : Type} (a b c : α) : vec3 a b c 2 = c := rfl

/-- Evaluation of `max2Func` under `evalPV1Pure`. -/
theorem evalPV1Pure_max2 (xs : Fin 2 → Nat) :
    evalPV1Pure (max2Func (b := false)) xs = max (xs 0) (xs 1) :=
  evalPV1_max2Func defaultOracleFamily xs

/-- Constant-zero `PV1Func false k`. -/
abbrev zeroPV1 (k : Nat) : PV1Func false k := .zero k

/-- Constant-one `PV1Func false k` (`s1 0`). -/
def onePV1 (k : Nat) : PV1Func false k :=
  .comp .s1 (fun _ => .zero k)

/-- `onePV1 k` evaluates to `1` on every input vector. -/
@[simp] theorem evalPV1Pure_onePV1 {k : Nat} (xs : Fin k → Nat) :
    evalPV1Pure (onePV1 k) xs = 1 := rfl

/-- Unary binary-successor function `x ↦ x + 1` in Cobham `PV₁` via `lrn`. -/
def succFunc : PV1Func false 1 :=
  .lrn (onePV1 0)
    (.comp .s1 (fun _ => .comp .half (fun _ => .proj 0)))
    (.comp .s0 (fun _ => .proj 1))
    .s1

/-- `succFunc` evaluates to `xs 0 + 1` on every unary input. -/
theorem evalPV1Pure_succFunc (xs : Fin 1 → Nat) :
    evalPV1Pure succFunc xs = xs 0 + 1 := by
  simp only [succFunc, evalPV1Pure, evalPV1]
  have hgen : ∀ x : Nat,
      evalLRN 1 (fun cur _ => 2 * (cur / 2) + 1) (fun _ prev => 2 * prev)
        (fun cur => 2 * cur + 1) x = x + 1 := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
        cases x with
        | zero => rw [evalLRN]
        | succ m =>
            have hih := ih ((m + 1) / 2) (by omega)
            rw [evalLRN]
            change Nat.min
              (if (m + 1) % 2 = 0 then 2 * ((m + 1) / 2) + 1
               else 2 * evalLRN 1 (fun cur _ => 2 * (cur / 2) + 1)
                 (fun _ prev => 2 * prev) (fun cur => 2 * cur + 1) ((m + 1) / 2))
              (2 * (m + 1) + 1) = m + 1 + 1
            rcases Decidable.em ((m + 1) % 2 = 0) with hmod | hmod
            · simp only [hmod, ↓reduceIte]
              have : 2 * ((m + 1) / 2) + 1 = m + 1 + 1 := by omega
              rw [this]; exact Nat.min_eq_left (by omega)
            · simp only [hmod, ↓reduceIte, hih]
              have : 2 * ((m + 1) / 2 + 1) = m + 1 + 1 := by omega
              rw [this]; exact Nat.min_eq_left (by omega)
  exact hgen (xs 0)

/-- Every natural number satisfies `bitLen x ≤ x`. -/
theorem bitLen_le_self (x : Nat) : bitLen x ≤ x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
      cases x with
      | zero => rw [bitLen_zero]
      | succ m =>
          have hpos : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 :=
            bitLen_pos (Nat.succ_ne_zero m)
          have hsub := ih ((m + 1) / 2) (by omega)
          omega

/-- Unary binary bit-length function `x ↦ |x|` in Cobham `PV₁` via `lrn`. -/
def bitLenFunc : PV1Func false 1 :=
  .lrn (.zero 0)
    (.comp succFunc (fun _ => .proj 1))
    (.comp succFunc (fun _ => .proj 1))
    (.proj 0)

/-- `bitLenFunc` evaluates to `bitLen (xs 0)` on every unary input. -/
theorem evalPV1Pure_bitLenFunc (xs : Fin 1 → Nat) :
    evalPV1Pure bitLenFunc xs = bitLen (xs 0) := by
  rw [bitLenFunc, evalPV1Pure_lrn]
  have hs : (fun cur prev => evalPV1Pure (.comp succFunc (fun _ => .proj 1))
      (consEnv cur (consEnv prev (tailEnv xs)))) = (fun _ prev => prev + 1) := by
    funext cur prev
    rw [evalPV1Pure_comp, evalPV1Pure_succFunc]
    rfl
  rw [hs]
  have hgen : ∀ x : Nat,
      evalLRN 0 (fun _ prev => prev + 1) (fun _ prev => prev + 1) (fun cur => cur) x = bitLen x := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
        cases x with
        | zero => rw [evalLRN, bitLen_zero]
        | succ m =>
            have hih := ih ((m + 1) / 2) (by omega)
            have hpos : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 :=
              bitLen_pos (Nat.succ_ne_zero m)
            rw [evalLRN]
            simp only [ite_self, hih]
            rw [← hpos]
            exact Nat.min_eq_left (bitLen_le_self (m + 1))
  exact hgen (xs 0)

/-- Syntactic `PV₁` term for binary bit-length `bitLen(t)`. -/
def bitLenTerm {ctx : Nat} (t : PV1Term false ctx) : PV1Term false ctx :=
  .app bitLenFunc (fun _ => t)

/-- Evaluating `bitLenTerm t` yields `bitLen (evalTermPure ρ t)`. -/
@[simp] theorem evalTermPure_bitLenTerm {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    evalTermPure ρ (bitLenTerm t) = bitLen (evalTermPure ρ t) :=
  evalPV1Pure_bitLenFunc _

/-- Renaming distributes over `bitLenTerm`. -/
@[simp] theorem bitLenTerm_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (t : PV1Term false ctx₁) :
    (bitLenTerm t).rename r = bitLenTerm (t.rename r) := by
  simp only [bitLenTerm, PV1Term.rename]

/-- Substitution distributes over `bitLenTerm`. -/
@[simp] theorem bitLenTerm_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (t : PV1Term false ctx₁) :
    (bitLenTerm t).subst σ = bitLenTerm (t.subst σ) := by
  simp only [bitLenTerm, PV1Term.subst]

/-- Bitwise concatenation `(lo, hi) ↦ hi * 2 ^ bitLen lo + lo` in Cobham `PV₁`. -/
def concatBitsFunc : PV1Func false 2 :=
  .lrn (.proj 0)
    (.comp .s0 (fun _ => .proj 1))
    (.comp .s1 (fun _ => .proj 1))
    (.comp .smash (vec2 (.comp .s1 (fun _ => .proj 1)) (.comp .s1 (fun _ => .proj 0))))

private theorem concat_bound_le (cur hi : Nat) :
    hi * 2 ^ bitLen cur + cur ≤ smash (2 * hi + 1) (2 * cur + 1) := by
  have hhi : hi < 2 ^ bitLen hi := lt_two_pow_bitLen hi
  have hcur : cur < 2 ^ bitLen cur := lt_two_pow_bitLen cur
  have hlt : hi * 2 ^ bitLen cur + cur < 2 ^ (bitLen hi + bitLen cur) := by
    rw [Nat.pow_add]
    have h1 : (hi + 1) * 2 ^ bitLen cur ≤ 2 ^ bitLen hi * 2 ^ bitLen cur :=
      Nat.mul_le_mul_right _ hhi
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hexp : bitLen hi + bitLen cur ≤ (bitLen hi + 1) * (bitLen cur + 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  have hpow : 2 ^ (bitLen hi + bitLen cur) ≤ smash (2 * hi + 1) (2 * cur + 1) := by
    unfold smash
    rw [bitLen_s1, bitLen_s1]
    exact Nat.pow_le_pow_right (Nat.le_succ 1) hexp
  omega

/-- `concatBitsFunc` computes `xs 1 * 2 ^ bitLen (xs 0) + xs 0`. -/
theorem evalPV1Pure_concatBitsFunc (xs : Fin 2 → Nat) :
    evalPV1Pure concatBitsFunc xs = xs 1 * 2 ^ bitLen (xs 0) + xs 0 := by
  rw [concatBitsFunc, evalPV1Pure_lrn]
  have hbase : evalPV1Pure (.proj 0) (tailEnv xs) = xs 1 := rfl
  have hs0 : (fun cur prev => evalPV1Pure (.comp .s0 (fun _ => .proj 1))
      (consEnv cur (consEnv prev (tailEnv xs)))) = (fun _ prev => 2 * prev) := rfl
  have hs1 : (fun cur prev => evalPV1Pure (.comp .s1 (fun _ => .proj 1))
      (consEnv cur (consEnv prev (tailEnv xs)))) = (fun _ prev => 2 * prev + 1) := rfl
  have hbd : (fun cur => evalPV1Pure
      (.comp .smash (vec2 (.comp .s1 (fun _ => .proj 1)) (.comp .s1 (fun _ => .proj 0))))
      (consEnv cur (tailEnv xs))) = (fun cur => smash (2 * xs 1 + 1) (2 * cur + 1)) := rfl
  rw [hbase, hs0, hs1, hbd]
  have hgen : ∀ lo : Nat,
      evalLRN (xs 1) (fun _ prev => 2 * prev) (fun _ prev => 2 * prev + 1)
        (fun cur => smash (2 * xs 1 + 1) (2 * cur + 1)) lo =
        xs 1 * 2 ^ bitLen lo + lo := by
    intro lo
    induction lo using Nat.strongRecOn with
    | ind lo ih =>
        cases lo with
        | zero => rw [evalLRN, bitLen_zero, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
        | succ m =>
            have hih := ih ((m + 1) / 2) (by omega)
            rw [evalLRN]
            have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
            have hpow : 2 ^ bitLen (m + 1) = 2 ^ bitLen ((m + 1) / 2) * 2 := by rw [hbit, Nat.pow_succ]
            rcases Decidable.em ((m + 1) % 2 = 0) with hmod | hmod
            · simp only [hmod, ↓reduceIte, hih]
              have heq : 2 * (xs 1 * 2 ^ bitLen ((m + 1) / 2) + (m + 1) / 2) =
                  xs 1 * 2 ^ bitLen (m + 1) + (m + 1) := by
                rw [hpow, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 (xs 1), Nat.mul_assoc,
                  Nat.mul_comm 2 (2 ^ bitLen ((m + 1) / 2))]
                omega
              rw [heq]; exact Nat.min_eq_left (concat_bound_le (m + 1) (xs 1))
            · simp only [hmod, ↓reduceIte, hih]
              have heq : 2 * (xs 1 * 2 ^ bitLen ((m + 1) / 2) + (m + 1) / 2) + 1 =
                  xs 1 * 2 ^ bitLen (m + 1) + (m + 1) := by
                rw [hpow, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 (xs 1), Nat.mul_assoc,
                  Nat.mul_comm 2 (2 ^ bitLen ((m + 1) / 2))]
                omega
              rw [heq]; exact Nat.min_eq_left (concat_bound_le (m + 1) (xs 1))
  exact hgen (xs 0)

/-- Bounded left-shift `(m, x, k) ↦ x * 2 ^ (min k |m|)` in Cobham `PV₁`. -/
def shlBoundedFunc : PV1Func false 3 :=
  let step : PV1Func false 4 :=
    .comp .cond (vec3
      (.comp .leB (vec2 (.comp bitLenFunc (fun _ => .proj 0)) (.proj 3)))
      (.comp .s0 (fun _ => .proj 1))
      (.proj 1))
  .lrn (.proj 0) step step
    (.comp .smash (vec2 (.comp .s1 (fun _ => .proj 1)) (.comp .s1 (fun _ => .proj 0))))

/-- `shlBoundedFunc` computes `xs 1 * 2 ^ (min (xs 2) (bitLen (xs 0)))`. -/
theorem evalPV1Pure_shlBoundedFunc (xs : Fin 3 → Nat) :
    evalPV1Pure shlBoundedFunc xs = xs 1 * 2 ^ (min (xs 2) (bitLen (xs 0))) := by
  rw [shlBoundedFunc, evalPV1Pure_lrn]
  have hbase : evalPV1Pure (.proj 0) (tailEnv xs) = xs 1 := rfl
  have hstep : (fun c p => evalPV1Pure
      (.comp .cond (vec3 (.comp .leB (vec2 (.comp bitLenFunc (fun _ => .proj 0)) (.proj 3)))
        (.comp .s0 (fun _ => .proj 1)) (.proj 1)))
      (consEnv c (consEnv p (tailEnv xs)))) =
      (fun c p => if bitLen c ≤ xs 2 then 2 * p else p) := by
    funext c p
    rw [evalPV1Pure_comp, evalPV1Pure_cond]
    simp only [vec3_zero, vec3_one, vec3_two, evalPV1Pure_comp, evalPV1Pure_leB, vec2_zero,
      vec2_one, evalPV1Pure_bitLenFunc, evalPV1Pure_s0, evalPV1Pure_proj]
    change (if (if bitLen c ≤ xs 2 then 1 else 0) = 0 then p else 2 * p) =
      if bitLen c ≤ xs 2 then 2 * p else p
    rcases Decidable.em (bitLen c ≤ xs 2) with h | h <;> simp [h]
  have hbd : (fun c => evalPV1Pure
      (.comp .smash (vec2 (.comp .s1 (fun _ => .proj 1)) (.comp .s1 (fun _ => .proj 0))))
      (consEnv c (tailEnv xs))) = (fun c => smash (2 * xs 1 + 1) (2 * c + 1)) := rfl
  rw [hbase, hstep, hbd]
  have hgen : ∀ cur : Nat,
      evalLRN (xs 1)
        (fun c p => if bitLen c ≤ xs 2 then 2 * p else p)
        (fun c p => if bitLen c ≤ xs 2 then 2 * p else p)
        (fun c => smash (2 * xs 1 + 1) (2 * c + 1)) cur =
        xs 1 * 2 ^ (min (xs 2) (bitLen cur)) := by
    intro cur
    induction cur using Nat.strongRecOn with
    | ind cur ih =>
        cases cur with
        | zero =>
            rw [evalLRN, bitLen_zero, Nat.min_eq_right (Nat.zero_le _), Nat.pow_zero, Nat.mul_one]
        | succ m =>
            have hih := ih ((m + 1) / 2) (by omega)
            rw [evalLRN]
            simp only [ite_self, hih]
            have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
            have hbd_le : ∀ e : Nat, e ≤ bitLen (m + 1) →
                xs 1 * 2 ^ e ≤ smash (2 * xs 1 + 1) (2 * (m + 1) + 1) := fun e he => by
              have hle : xs 1 * 2 ^ e ≤ xs 1 * 2 ^ bitLen (m + 1) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.le_succ 1) he)
              have hc := concat_bound_le (m + 1) (xs 1)
              omega
            rcases Decidable.em (bitLen (m + 1) ≤ xs 2) with hle | hle
            · simp only [hle, ↓reduceIte]
              have hmin1 : min (xs 2) (bitLen ((m + 1) / 2)) = bitLen ((m + 1) / 2) :=
                Nat.min_eq_right (by omega)
              have hmin2 : min (xs 2) (bitLen (m + 1)) = bitLen (m + 1) :=
                Nat.min_eq_right hle
              rw [hmin1, hmin2, hbit, Nat.pow_succ]
              have heq : 2 * (xs 1 * 2 ^ bitLen ((m + 1) / 2)) = xs 1 * (2 ^ bitLen ((m + 1) / 2) * 2) := by
                rw [← Nat.mul_assoc, Nat.mul_comm 2 (xs 1), Nat.mul_assoc,
                  Nat.mul_comm 2 (2 ^ bitLen ((m + 1) / 2))]
              rw [heq]
              exact Nat.min_eq_left (by
                have h := hbd_le (bitLen (m + 1)) (Nat.le_refl _)
                rwa [hbit, Nat.pow_succ] at h)
            · simp only [hle, ↓reduceIte]
              have hmin : min (xs 2) (bitLen ((m + 1) / 2)) = min (xs 2) (bitLen (m + 1)) := by
                rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
              rw [hmin]
              exact Nat.min_eq_left (hbd_le _ (Nat.min_le_right _ _))
  exact hgen (xs 0)

/-- Bounded right-shift `(m, x, k) ↦ x / 2 ^ (min k |m|)` in Cobham `PV₁`. -/
def shrBoundedFunc : PV1Func false 3 :=
  let step : PV1Func false 4 :=
    .comp .cond (vec3
      (.comp .leB (vec2 (.comp bitLenFunc (fun _ => .proj 0)) (.proj 3)))
      (.comp .half (fun _ => .proj 1))
      (.proj 1))
  .lrn (.proj 0) step step (.proj 1)

/-- `shrBoundedFunc` computes `xs 1 / 2 ^ (min (xs 2) (bitLen (xs 0)))`. -/
theorem evalPV1Pure_shrBoundedFunc (xs : Fin 3 → Nat) :
    evalPV1Pure shrBoundedFunc xs = xs 1 / 2 ^ (min (xs 2) (bitLen (xs 0))) := by
  rw [shrBoundedFunc, evalPV1Pure_lrn]
  have hbase : evalPV1Pure (.proj 0) (tailEnv xs) = xs 1 := rfl
  have hbd : (fun c => evalPV1Pure (.proj 1) (consEnv c (tailEnv xs))) = (fun _ => xs 1) := rfl
  have hstep : (fun c p => evalPV1Pure
      (.comp .cond (vec3 (.comp .leB (vec2 (.comp bitLenFunc (fun _ => .proj 0)) (.proj 3)))
        (.comp .half (fun _ => .proj 1)) (.proj 1)))
      (consEnv c (consEnv p (tailEnv xs)))) =
      (fun c p => if bitLen c ≤ xs 2 then p / 2 else p) := by
    funext c p
    rw [evalPV1Pure_comp, evalPV1Pure_cond]
    simp only [vec3_zero, vec3_one, vec3_two, evalPV1Pure_comp, evalPV1Pure_leB, vec2_zero,
      vec2_one, evalPV1Pure_bitLenFunc, evalPV1Pure_half, evalPV1Pure_proj]
    change (if (if bitLen c ≤ xs 2 then 1 else 0) = 0 then p else p / 2) =
      if bitLen c ≤ xs 2 then p / 2 else p
    rcases Decidable.em (bitLen c ≤ xs 2) with h | h <;> simp [h]
  rw [hbase, hstep, hbd]
  have hgen : ∀ cur : Nat,
      evalLRN (xs 1)
        (fun c p => if bitLen c ≤ xs 2 then p / 2 else p)
        (fun c p => if bitLen c ≤ xs 2 then p / 2 else p)
        (fun _ => xs 1) cur =
        xs 1 / 2 ^ (min (xs 2) (bitLen cur)) := by
    intro cur
    induction cur using Nat.strongRecOn with
    | ind cur ih =>
        cases cur with
        | zero =>
            rw [evalLRN, bitLen_zero, Nat.min_eq_right (Nat.zero_le _), Nat.pow_zero, Nat.div_one]
        | succ m =>
            have hih := ih ((m + 1) / 2) (by omega)
            rw [evalLRN]
            simp only [ite_self, hih]
            have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
            rcases Decidable.em (bitLen (m + 1) ≤ xs 2) with hle | hle
            · simp only [hle, ↓reduceIte]
              have hmin1 : min (xs 2) (bitLen ((m + 1) / 2)) = bitLen ((m + 1) / 2) :=
                Nat.min_eq_right (by omega)
              have hmin2 : min (xs 2) (bitLen (m + 1)) = bitLen (m + 1) :=
                Nat.min_eq_right hle
              rw [hmin1, hmin2, hbit, Nat.pow_succ, Nat.div_div_eq_div_mul]
              exact Nat.min_eq_left (Nat.div_le_self _ _)
            · simp only [hle, ↓reduceIte]
              have hmin : min (xs 2) (bitLen ((m + 1) / 2)) = min (xs 2) (bitLen (m + 1)) := by
                rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
              rw [hmin]
              exact Nat.min_eq_left (Nat.div_le_self _ _)
  exact hgen (xs 0)

/-- Division by `2 ^ k` drops bit-length by `k` (clamped at `0`). -/
theorem bitLen_div_two_pow (x k : Nat) : bitLen (x / 2 ^ k) = bitLen x - k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, bitLen_div_two, ih]
      omega

/-- Shifting `x` right by `min k |x|` equals `x / 2 ^ k`. -/
theorem div_two_pow_min_bitLen (x k : Nat) :
    x / 2 ^ (min k (bitLen x)) = x / 2 ^ k := by
  rcases Decidable.em (k ≤ bitLen x) with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega)]
    have h1 : x < 2 ^ bitLen x := lt_two_pow_bitLen x
    have h2 : x < 2 ^ k := Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (Nat.le_succ 1) (by omega))
    rw [Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2]

/-- Binary right-shift `(x, k) ↦ x / 2 ^ k` in Cobham `PV₁`. -/
def shrFunc : PV1Func false 2 :=
  .comp shrBoundedFunc (vec3 (.proj 0) (.proj 0) (.proj 1))

/-- `shrFunc` computes `xs 0 / 2 ^ (xs 1)`. -/
theorem evalPV1Pure_shrFunc (xs : Fin 2 → Nat) :
    evalPV1Pure shrFunc xs = xs 0 / 2 ^ (xs 1) := by
  rw [shrFunc, evalPV1Pure_comp, evalPV1Pure_shrBoundedFunc]
  exact div_two_pow_min_bitLen (xs 0) (xs 1)

/-- Auxiliary `lrn` for `modPow2`: keeps bits strictly below prefix depth `qLen`. -/
def modPow2AuxFunc : PV1Func false 2 :=
  let step0 : PV1Func false 3 :=
    .comp .cond (vec3
      (.comp .leB (vec2 (.comp bitLenFunc (fun _ => .proj 0)) (.proj 2)))
      (.zero 3)
      (.comp .s0 (fun _ => .proj 1)))
  let step1 : PV1Func false 3 :=
    .comp .cond (vec3
      (.comp .leB (vec2 (.comp bitLenFunc (fun _ => .proj 0)) (.proj 2)))
      (.zero 3)
      (.comp .s1 (fun _ => .proj 1)))
  .lrn (.zero 1) step0 step1 (.proj 0)

private theorem evalPV1Pure_modPow2Aux (x qLen : Nat) :
    evalPV1Pure modPow2AuxFunc (vec2 x qLen) = x % 2 ^ (bitLen x - qLen) := by
  rw [modPow2AuxFunc, evalPV1Pure_lrn]
  have h0 : (vec2 x qLen) 0 = x := rfl
  have hbase : evalPV1Pure (.zero 1) (tailEnv (vec2 x qLen)) = 0 := rfl
  have hbd : (fun c => evalPV1Pure (.proj 0) (consEnv c (tailEnv (vec2 x qLen)))) = (fun c => c) := rfl
  have hs0 : (fun c p => evalPV1Pure
      (.comp .cond (vec3 (.comp .leB (vec2 (.comp bitLenFunc (fun _ => .proj 0)) (.proj 2)))
        (.zero 3) (.comp .s0 (fun _ => .proj 1))))
      (consEnv c (consEnv p (tailEnv (vec2 x qLen))))) =
      (fun c p => if bitLen c ≤ qLen then 0 else 2 * p) := by
    funext c p
    rw [evalPV1Pure_comp, evalPV1Pure_cond]
    simp only [vec3_zero, vec3_one, vec3_two, evalPV1Pure_comp, evalPV1Pure_leB, vec2_zero,
      vec2_one, evalPV1Pure_bitLenFunc, evalPV1Pure_zero, evalPV1Pure_s0, evalPV1Pure_proj]
    change (if (if bitLen c ≤ qLen then 1 else 0) = 0 then 2 * p else 0) =
      if bitLen c ≤ qLen then 0 else 2 * p
    rcases Decidable.em (bitLen c ≤ qLen) with h | h <;> simp [h]
  have hs1 : (fun c p => evalPV1Pure
      (.comp .cond (vec3 (.comp .leB (vec2 (.comp bitLenFunc (fun _ => .proj 0)) (.proj 2)))
        (.zero 3) (.comp .s1 (fun _ => .proj 1))))
      (consEnv c (consEnv p (tailEnv (vec2 x qLen))))) =
      (fun c p => if bitLen c ≤ qLen then 0 else 2 * p + 1) := by
    funext c p
    rw [evalPV1Pure_comp, evalPV1Pure_cond]
    simp only [vec3_zero, vec3_one, vec3_two, evalPV1Pure_comp, evalPV1Pure_leB, vec2_zero,
      vec2_one, evalPV1Pure_bitLenFunc, evalPV1Pure_zero, evalPV1Pure_s1, evalPV1Pure_proj]
    change (if (if bitLen c ≤ qLen then 1 else 0) = 0 then 2 * p + 1 else 0) =
      if bitLen c ≤ qLen then 0 else 2 * p + 1
    rcases Decidable.em (bitLen c ≤ qLen) with h | h <;> simp [h]
  rw [hbase, hs0, hs1, hbd, h0]
  have hgen : ∀ cur : Nat,
      evalLRN 0
        (fun c p => if bitLen c ≤ qLen then 0 else 2 * p)
        (fun c p => if bitLen c ≤ qLen then 0 else 2 * p + 1)
        (fun c => c) cur = cur % 2 ^ (bitLen cur - qLen) := by
    intro cur
    induction cur using Nat.strongRecOn with
    | ind cur ih =>
        cases cur with
        | zero => rw [evalLRN, bitLen_zero, Nat.zero_sub, Nat.pow_zero, Nat.mod_one]
        | succ m =>
            have hih := ih ((m + 1) / 2) (by omega)
            rw [evalLRN]
            have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
            rcases Decidable.em (bitLen (m + 1) ≤ qLen) with hle | hle
            · have hsub : bitLen (m + 1) - qLen = 0 := by omega
              rw [hsub, Nat.pow_zero, Nat.mod_one]
              rcases Decidable.em ((m + 1) % 2 = 0) with hm | hm <;>
                simp only [hm, hle, ↓reduceIte, Nat.min_eq_left (Nat.zero_le _)]
            · have hsub : bitLen (m + 1) - qLen = (bitLen ((m + 1) / 2) - qLen) + 1 := by omega
              have hmod_step : (m + 1) % 2 ^ ((bitLen ((m + 1) / 2) - qLen) + 1) =
                  2 * (((m + 1) / 2) % 2 ^ (bitLen ((m + 1) / 2) - qLen)) + (m + 1) % 2 := by
                set d := 2 ^ (bitLen ((m + 1) / 2) - qLen)
                have hd : 0 < d := Nat.two_pow_pos _
                rw [Nat.pow_succ, Nat.mul_comm d 2]
                have hq := Nat.div_add_mod ((m + 1) / 2) d
                have hc2 := Nat.div_add_mod (m + 1) 2
                have hlt : 2 * (((m + 1) / 2) % d) + (m + 1) % 2 < 2 * d := by
                  have := Nat.mod_lt ((m + 1) / 2) hd
                  have := Nat.mod_lt (m + 1) Nat.zero_lt_two
                  omega
                have hdec : m + 1 = (2 * d) * (((m + 1) / 2) / d) +
                    (2 * (((m + 1) / 2) % d) + (m + 1) % 2) := by
                  have h1 : 2 * ((m + 1) / 2) = 2 * (d * (((m + 1) / 2) / d) + ((m + 1) / 2) % d) :=
                    congrArg (2 * ·) hq.symm
                  rw [Nat.mul_add, ← Nat.mul_assoc] at h1
                  omega
                conv_lhs => rw [hdec]
                rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
              rcases Decidable.em ((m + 1) % 2 = 0) with hm | hm
              · simp only [hm, ↓reduceIte, hle, hih]
                have hval : 2 * (((m + 1) / 2) % 2 ^ (bitLen ((m + 1) / 2) - qLen)) =
                    (m + 1) % 2 ^ ((bitLen ((m + 1) / 2) - qLen) + 1) := by
                  rw [hmod_step, hm, Nat.add_zero]
                  rfl
                rw [hsub, hval]
                exact Nat.min_eq_left (Nat.mod_le (m + 1) _)
              · simp only [hm, ↓reduceIte, hle, hih]
                have hm1 : (m + 1) % 2 = 1 := by omega
                have hval : 2 * (((m + 1) / 2) % 2 ^ (bitLen ((m + 1) / 2) - qLen)) + 1 =
                    (m + 1) % 2 ^ ((bitLen ((m + 1) / 2) - qLen) + 1) := by
                  rw [hmod_step, hm1]
                rw [hsub, hval]
                exact Nat.min_eq_left (Nat.mod_le (m + 1) _)
  exact hgen x

/-- Modulo power-of-two `(x, k) ↦ x % 2 ^ k` in Cobham `PV₁`. -/
def modPow2Func : PV1Func false 2 :=
  .comp modPow2AuxFunc (vec2 (.proj 0) (.comp bitLenFunc (fun _ => shrFunc)))

/-- `modPow2Func` computes `xs 0 % 2 ^ (xs 1)`. -/
theorem evalPV1Pure_modPow2Func (xs : Fin 2 → Nat) :
    evalPV1Pure modPow2Func xs = xs 0 % 2 ^ (xs 1) := by
  rw [modPow2Func, evalPV1Pure_comp]
  have harg : (fun j => evalPV1Pure
      (vec2 (.proj 0) (.comp bitLenFunc (fun _ => shrFunc)) j) xs) =
      vec2 (xs 0) (bitLen (xs 0 / 2 ^ xs 1)) := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j' =>
        have hj : j' = 0 := Subsingleton.elim j' 0
        subst hj
        change evalPV1Pure (.comp bitLenFunc (fun _ => shrFunc)) xs = bitLen (xs 0 / 2 ^ xs 1)
        simp only [evalPV1Pure_comp, evalPV1Pure_bitLenFunc, evalPV1Pure_shrFunc]
  rw [harg, evalPV1Pure_modPow2Aux, bitLen_div_two_pow]
  rcases Decidable.em (xs 1 ≤ bitLen (xs 0)) with hle | hle
  · rw [show bitLen (xs 0) - (bitLen (xs 0) - xs 1) = xs 1 by omega]
  · rw [show bitLen (xs 0) - xs 1 = 0 by omega, Nat.sub_zero]
    have hlt1 : xs 0 < 2 ^ bitLen (xs 0) := lt_two_pow_bitLen (xs 0)
    have hlt2 : xs 0 < 2 ^ xs 1 :=
      Nat.lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (Nat.le_succ 1) (by omega))
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]

/-- Pure `Nat` equal-width pairing `pairNat a b = (2 ^ L + a) * 2 ^ L + b` where `L = max |a| |b|`. -/
def pairNat (a b : Nat) : Nat :=
  let L := bitLen (max a b)
  (2 ^ L + a) * 2 ^ L + b

/-- Left unpairing projection `fstNat p = (p / 2 ^ (|p| / 2)) % 2 ^ (|p| / 2)`. -/
def fstNat (p : Nat) : Nat :=
  let L := bitLen p / 2
  (p / 2 ^ L) % 2 ^ L

/-- Right unpairing projection `sndNat p = p % 2 ^ (|p| / 2)`. -/
def sndNat (p : Nat) : Nat :=
  let L := bitLen p / 2
  p % 2 ^ L

/-- Bit-length of `pairNat a b` is exactly `2 * max |a| |b| + 1`. -/
theorem bitLen_pairNat (a b : Nat) :
    bitLen (pairNat a b) = 2 * bitLen (max a b) + 1 := by
  set L := bitLen (max a b)
  have ha : a < 2 ^ L := bitLen_le_iff_lt_two_pow.mp (bitLen_mono (Nat.le_max_left a b))
  have hb : b < 2 ^ L := bitLen_le_iff_lt_two_pow.mp (bitLen_mono (Nat.le_max_right a b))
  have hp_lt : pairNat a b < 2 ^ (2 * L + 1) := by
    unfold pairNat
    change (2 ^ L + a) * 2 ^ L + b < 2 ^ (2 * L + 1)
    have hpow : 2 ^ (2 * L + 1) = (2 ^ L + 2 ^ L) * 2 ^ L := by
      rw [show 2 * L + 1 = (L + 1) + L by omega, Nat.pow_add, Nat.pow_succ, Nat.mul_two]
    rw [hpow]
    have h1 : (2 ^ L + a + 1) * 2 ^ L ≤ (2 ^ L + 2 ^ L) * 2 ^ L :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hp_ge : 2 ^ (2 * L) ≤ pairNat a b := by
    unfold pairNat
    change 2 ^ (2 * L) ≤ (2 ^ L + a) * 2 ^ L + b
    rw [show 2 * L = L + L by omega, Nat.pow_add, Nat.add_mul]
    omega
  have hp_ne : pairNat a b ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hp_ge)
  apply Nat.le_antisymm
  · exact bitLen_le_iff_lt_two_pow.mpr hp_lt
  · by_contra hlt
    have hle : bitLen (pairNat a b) ≤ 2 * L := by omega
    have := bitLen_le_iff_lt_two_pow.mp hle
    omega

/-- Left projection recovers the first component of `pairNat a b`. -/
@[simp] theorem fstNat_pairNat (a b : Nat) : fstNat (pairNat a b) = a := by
  unfold fstNat; dsimp only
  rw [bitLen_pairNat]
  set L := bitLen (max a b)
  have hdivL : (2 * L + 1) / 2 = L := by omega
  rw [hdivL]
  have ha : a < 2 ^ L := bitLen_le_iff_lt_two_pow.mp (bitLen_mono (Nat.le_max_left a b))
  have hb : b < 2 ^ L := bitLen_le_iff_lt_two_pow.mp (bitLen_mono (Nat.le_max_right a b))
  have hpos : 0 < 2 ^ L := Nat.two_pow_pos L
  have hdiv : pairNat a b / 2 ^ L = 2 ^ L + a := by
    unfold pairNat; dsimp only
    rw [Nat.mul_comm (2 ^ L + a) (2 ^ L), Nat.mul_add_div hpos, Nat.div_eq_of_lt hb, Nat.add_zero]
  rw [hdiv, Nat.add_mod_left, Nat.mod_eq_of_lt ha]

/-- Right projection recovers the second component of `pairNat a b`. -/
@[simp] theorem sndNat_pairNat (a b : Nat) : sndNat (pairNat a b) = b := by
  unfold sndNat; dsimp only
  rw [bitLen_pairNat]
  set L := bitLen (max a b)
  have hdivL : (2 * L + 1) / 2 = L := by omega
  rw [hdivL]
  have hb : b < 2 ^ L := bitLen_le_iff_lt_two_pow.mp (bitLen_mono (Nat.le_max_right a b))
  unfold pairNat; dsimp only
  rw [Nat.mul_comm (2 ^ L + a) (2 ^ L), Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

/-- `fstNat p` is bounded by `p`. -/
theorem fstNat_le (p : Nat) : fstNat p ≤ p :=
  Nat.le_trans (Nat.mod_le _ _) (Nat.div_le_self _ _)

/-- `sndNat p` is bounded by `p`. -/
theorem sndNat_le (p : Nat) : sndNat p ≤ p :=
  Nat.mod_le _ _

/-- Bit-length of `pairNat a b` in terms of `bitLen a` and `bitLen b`. -/
theorem bitLen_pairNat_eq_max (a b : Nat) :
    bitLen (pairNat a b) = 2 * max (bitLen a) (bitLen b) + 1 := by
  rw [bitLen_pairNat]
  have hmax : bitLen (max a b) = max (bitLen a) (bitLen b) := by
    apply Nat.le_antisymm
    · rcases Nat.le_total a b with h | h
      · rw [Nat.max_eq_right h]; exact Nat.le_max_right _ _
      · rw [Nat.max_eq_left h]; exact Nat.le_max_left _ _
    · exact Nat.max_le.mpr ⟨bitLen_mono (Nat.le_max_left a b), bitLen_mono (Nat.le_max_right a b)⟩
  rw [hmax]

/-- Equal-width pairing `(a, b) ↦ pairNat a b` in Cobham `PV₁`. -/
def pairPV1Func : PV1Func false 2 :=
  let m : PV1Func false 2 := max2Func
  let padA : PV1Func false 2 :=
    .comp bitLenFunc (fun _ => .comp shrFunc (vec2 m (.comp bitLenFunc (fun _ => .proj 0))))
  let padB : PV1Func false 2 :=
    .comp bitLenFunc (fun _ => .comp shrFunc (vec2 m (.comp bitLenFunc (fun _ => .proj 1))))
  let topOne : PV1Func false 2 := .comp shlBoundedFunc (vec3 m (onePV1 2) padA)
  let withA : PV1Func false 2 := .comp concatBitsFunc (vec2 (.proj 0) topOne)
  let shiftedA : PV1Func false 2 := .comp shlBoundedFunc (vec3 m withA padB)
  .comp concatBitsFunc (vec2 (.proj 1) shiftedA)

/-- `pairPV1Func` computes `pairNat (xs 0) (xs 1)`. -/
theorem evalPV1Pure_pairPV1Func (xs : Fin 2 → Nat) :
    evalPV1Pure pairPV1Func xs = pairNat (xs 0) (xs 1) := by
  have haL : bitLen (xs 0) ≤ bitLen (max (xs 0) (xs 1)) :=
    bitLen_mono (Nat.le_max_left (xs 0) (xs 1))
  have hbL : bitLen (xs 1) ≤ bitLen (max (xs 0) (xs 1)) :=
    bitLen_mono (Nat.le_max_right (xs 0) (xs 1))
  simp only [pairPV1Func, evalPV1Pure_comp, evalPV1Pure_concatBitsFunc, evalPV1Pure_shlBoundedFunc,
    evalPV1Pure_bitLenFunc, evalPV1Pure_shrFunc, evalPV1Pure_max2, evalPV1Pure_onePV1,
    evalPV1Pure_proj, vec2_zero, vec2_one, vec3_zero, vec3_one, vec3_two, bitLen_div_two_pow,
    Nat.one_mul]
  rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega),
    ← Nat.pow_add, Nat.sub_add_cancel haL, Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hbL]
  rfl

/-- Left unpairing `fstNat` in Cobham `PV₁`. -/
def fstPV1Func : PV1Func false 1 :=
  let L : PV1Func false 1 := .comp .half (fun _ => bitLenFunc)
  .comp modPow2Func (vec2 (.comp shrFunc (vec2 (.proj 0) L)) L)

/-- Right unpairing `sndNat` in Cobham `PV₁`. -/
def sndPV1Func : PV1Func false 1 :=
  let L : PV1Func false 1 := .comp .half (fun _ => bitLenFunc)
  .comp modPow2Func (vec2 (.proj 0) L)

/-- `fstPV1Func` computes `fstNat (xs 0)`. -/
theorem evalPV1Pure_fstPV1Func (xs : Fin 1 → Nat) :
    evalPV1Pure fstPV1Func xs = fstNat (xs 0) := by
  simp only [fstPV1Func, evalPV1Pure_comp, evalPV1Pure_modPow2Func, evalPV1Pure_shrFunc,
    evalPV1Pure_half, evalPV1Pure_bitLenFunc, evalPV1Pure_proj, vec2_zero, vec2_one]
  rfl

/-- `sndPV1Func` computes `sndNat (xs 0)`. -/
theorem evalPV1Pure_sndPV1Func (xs : Fin 1 → Nat) :
    evalPV1Pure sndPV1Func xs = sndNat (xs 0) := by
  simp only [sndPV1Func, evalPV1Pure_comp, evalPV1Pure_modPow2Func, evalPV1Pure_half,
    evalPV1Pure_bitLenFunc, evalPV1Pure_proj, vec2_zero, vec2_one]
  rfl

/-- Helper to pair two `PV1Func false k` functions into `pairNat (f xs) (g xs)`. -/
def pairFn {k : Nat} (f g : PV1Func false k) : PV1Func false k :=
  .comp pairPV1Func (vec2 f g)

/-- Helper to take `fstNat` of a `PV1Func false k`. -/
def fstFn {k : Nat} (f : PV1Func false k) : PV1Func false k :=
  .comp fstPV1Func (fun _ => f)

/-- Helper to take `sndNat` of a `PV1Func false k`. -/
def sndFn {k : Nat} (f : PV1Func false k) : PV1Func false k :=
  .comp sndPV1Func (fun _ => f)

/-- `pairFn` evaluates to `pairNat (evalPV1Pure f xs) (evalPV1Pure g xs)`. -/
@[simp] theorem evalPV1Pure_pairFn {k : Nat} (f g : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (pairFn f g) xs = pairNat (evalPV1Pure f xs) (evalPV1Pure g xs) := by
  simp only [pairFn, evalPV1Pure_comp, evalPV1Pure_pairPV1Func, vec2_zero, vec2_one]

/-- `fstFn` evaluates to `fstNat (evalPV1Pure f xs)`. -/
@[simp] theorem evalPV1Pure_fstFn {k : Nat} (f : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (fstFn f) xs = fstNat (evalPV1Pure f xs) := by
  simp only [fstFn, evalPV1Pure_comp, evalPV1Pure_fstPV1Func]

/-- `sndFn` evaluates to `sndNat (evalPV1Pure f xs)`. -/
@[simp] theorem evalPV1Pure_sndFn {k : Nat} (f : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (sndFn f) xs = sndNat (evalPV1Pure f xs) := by
  simp only [sndFn, evalPV1Pure_comp, evalPV1Pure_sndPV1Func]

/-! ### Fixed-Width Polynomial-Size Sequence Encoding (`seqGetNat`, `padAppendNat`) -/

/-- Pad-append `val` (trimmed to `B = bitLen widthMask` bits) at the low end of `arr`:
`padAppendNat widthMask arr val = arr * 2 ^ |widthMask| + val % 2 ^ |widthMask|`. -/
def padAppendNat (widthMask arr val : Nat) : Nat :=
  let B := bitLen widthMask
  arr * 2 ^ B + val % 2 ^ B

/-- Extract entry `y` from a fixed-width sequence `s = pairNat (pairNat widthMask lenMask) arr`
where `B = bitLen widthMask` and `L = bitLen lenMask` (entry `y ≤ L` sits at slot `L - y`). -/
def seqGetNat (s y : Nat) : Nat :=
  let hdr := fstNat s
  let widthMask := fstNat hdr
  let lenMask := sndNat hdr
  let arr := sndNat s
  let B := bitLen widthMask
  let L := bitLen lenMask
  (arr / 2 ^ ((L - y) * B)) % 2 ^ B

/-- Bit-length bound on `padAppendNat`: adding one `B`-bit slot increases bit-length by at most `B`. -/
theorem bitLen_padAppendNat_le (widthMask arr val : Nat) :
    bitLen (padAppendNat widthMask arr val) ≤ bitLen arr + bitLen widthMask := by
  unfold padAppendNat; dsimp only
  set B := bitLen widthMask
  apply bitLen_le_iff_lt_two_pow.mpr
  rw [Nat.pow_add]
  have ha : arr < 2 ^ bitLen arr := lt_two_pow_bitLen arr
  have hv : val % 2 ^ B < 2 ^ B := Nat.mod_lt val (Nat.two_pow_pos B)
  have h1 : (arr + 1) * 2 ^ B ≤ 2 ^ bitLen arr * 2 ^ B := Nat.mul_le_mul_right _ ha
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- Cobham `PV₁` implementation of `padAppendNat (xs 0) (xs 1) (xs 2)`. -/
def padAppendPV1Func : PV1Func false 3 :=
  let widthMask : PV1Func false 3 := .proj 0
  let arr : PV1Func false 3 := .proj 1
  let valMod : PV1Func false 3 :=
    .comp modPow2Func (vec2 (.proj 2) (.comp bitLenFunc (fun _ => widthMask)))
  let pad : PV1Func false 3 :=
    .comp bitLenFunc (fun _ => .comp shrFunc (vec2 widthMask (.comp bitLenFunc (fun _ => valMod))))
  let shiftedArr : PV1Func false 3 := .comp shlBoundedFunc (vec3 widthMask arr pad)
  .comp concatBitsFunc (vec2 valMod shiftedArr)

/-- `padAppendPV1Func` computes `padAppendNat (xs 0) (xs 1) (xs 2)`. -/
theorem evalPV1Pure_padAppendPV1Func (xs : Fin 3 → Nat) :
    evalPV1Pure padAppendPV1Func xs = padAppendNat (xs 0) (xs 1) (xs 2) := by
  have hvm_le : bitLen (xs 2 % 2 ^ bitLen (xs 0)) ≤ bitLen (xs 0) :=
    bitLen_le_iff_lt_two_pow.mpr (Nat.mod_lt (xs 2) (Nat.two_pow_pos _))
  simp only [padAppendPV1Func, evalPV1Pure_comp, evalPV1Pure_concatBitsFunc,
    evalPV1Pure_shlBoundedFunc, evalPV1Pure_bitLenFunc, evalPV1Pure_shrFunc,
    evalPV1Pure_modPow2Func, evalPV1Pure_proj, vec2_zero, vec2_one, vec3_zero, vec3_one, vec3_two,
    bitLen_div_two_pow]
  rw [Nat.min_eq_left (by omega), Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hvm_le]
  rfl

/-- Auxiliary `lrn` for `seqGetPV1Func`: shifts `arr` right by `|widthMask|` for each prefix of
`lenMask` with `bitLen cur > y`. -/
def seqShiftPV1Func : PV1Func false 4 :=
  let step : PV1Func false 5 :=
    .comp .cond (vec3
      (.comp .leB (vec2 (.comp bitLenFunc (fun _ => .proj 0)) (.proj 4)))
      (.proj 1)
      (.comp shrFunc (vec2 (.proj 1) (.comp bitLenFunc (fun _ => .proj 2)))))
  .lrn (.proj 1) step step (.proj 2)

private theorem evalPV1Pure_seqShiftPV1Func (lenMask widthMask arr y : Nat) :
    evalPV1Pure seqShiftPV1Func (consEnv lenMask (vec3 widthMask arr y)) =
      arr / 2 ^ ((bitLen lenMask - y) * bitLen widthMask) := by
  rw [seqShiftPV1Func, evalPV1Pure_lrn]
  have h0 : consEnv lenMask (vec3 widthMask arr y) 0 = lenMask := rfl
  have htail : tailEnv (consEnv lenMask (vec3 widthMask arr y)) = vec3 widthMask arr y :=
    tailEnv_consEnv _ _
  rw [h0, htail]
  have hbase : evalPV1Pure (.proj 1) (vec3 widthMask arr y) = arr := rfl
  have hbd : (fun c => evalPV1Pure (.proj 2) (consEnv c (vec3 widthMask arr y))) = (fun _ => arr) := rfl
  have hst : (fun c p => evalPV1Pure
      (.comp .cond (vec3 (.comp .leB (vec2 (.comp bitLenFunc (fun _ => .proj 0)) (.proj 4)))
        (.proj 1) (.comp shrFunc (vec2 (.proj 1) (.comp bitLenFunc (fun _ => .proj 2))))))
      (consEnv c (consEnv p (vec3 widthMask arr y)))) =
      (fun c p => if bitLen c ≤ y then p else p / 2 ^ bitLen widthMask) := by
    funext c p
    rw [evalPV1Pure_comp, evalPV1Pure_cond]
    simp only [vec3_zero, vec3_one, vec3_two, evalPV1Pure_comp, evalPV1Pure_leB,
      evalPV1Pure_shrFunc, evalPV1Pure_bitLenFunc, evalPV1Pure_proj, vec2_zero, vec2_one]
    change (if (if bitLen c ≤ y then 1 else 0) = 0 then p / 2 ^ bitLen widthMask else p) =
      if bitLen c ≤ y then p else p / 2 ^ bitLen widthMask
    rcases Decidable.em (bitLen c ≤ y) with h | h <;> simp [h]
  rw [hbase, hst, hbd]
  have hgen : ∀ cur : Nat,
      evalLRN arr
        (fun c p => if bitLen c ≤ y then p else p / 2 ^ bitLen widthMask)
        (fun c p => if bitLen c ≤ y then p else p / 2 ^ bitLen widthMask)
        (fun _ => arr) cur =
        arr / 2 ^ ((bitLen cur - y) * bitLen widthMask) := by
    intro cur
    induction cur using Nat.strongRecOn with
    | ind cur ih =>
        cases cur with
        | zero => rw [evalLRN, bitLen_zero]; simp
        | succ m =>
            have hih := ih ((m + 1) / 2) (by omega)
            rw [evalLRN]
            simp only [ite_self, hih]
            have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
            rcases Decidable.em (bitLen (m + 1) ≤ y) with hle | hle
            · simp only [hle, ↓reduceIte]
              have h1 : bitLen ((m + 1) / 2) - y = 0 := by omega
              have h2 : bitLen (m + 1) - y = 0 := by omega
              rw [h1, h2]
              exact Nat.min_eq_left (by simp)
            · simp only [hle, ↓reduceIte]
              have hsub : bitLen (m + 1) - y = (bitLen ((m + 1) / 2) - y) + 1 := by omega
              rw [hsub, Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.div_div_eq_div_mul]
              exact Nat.min_eq_left (Nat.div_le_self _ _)
  exact hgen lenMask

/-- Cobham `PV₁` sequence indexing `(s, y) ↦ seqGetNat s y`. -/
def seqGetPV1Func : PV1Func false 2 :=
  let hdr : PV1Func false 2 := fstFn (.proj 0)
  let widthMask : PV1Func false 2 := fstFn hdr
  let lenMask : PV1Func false 2 := sndFn hdr
  let arr : PV1Func false 2 := sndFn (.proj 0)
  let shifted : PV1Func false 2 :=
    .comp seqShiftPV1Func (Fin.cases lenMask (vec3 widthMask arr (.proj 1)))
  .comp modPow2Func (vec2 shifted (.comp bitLenFunc (fun _ => widthMask)))

/-- `seqGetPV1Func` computes `seqGetNat (xs 0) (xs 1)`. -/
theorem evalPV1Pure_seqGetPV1Func (xs : Fin 2 → Nat) :
    evalPV1Pure seqGetPV1Func xs = seqGetNat (xs 0) (xs 1) := by
  simp only [seqGetPV1Func, evalPV1Pure_comp, evalPV1Pure_modPow2Func, evalPV1Pure_bitLenFunc,
    evalPV1Pure_fstFn, evalPV1Pure_sndFn, evalPV1Pure_proj, vec2_zero, vec2_one]
  have harg : (fun j => evalPV1Pure
      (Fin.cases (sndFn (fstFn (.proj 0)))
        (vec3 (fstFn (fstFn (.proj 0))) (sndFn (.proj 0)) (.proj 1)) j) xs) =
      consEnv (sndNat (fstNat (xs 0))) (vec3 (fstNat (fstNat (xs 0))) (sndNat (xs 0)) (xs 1)) := by
    funext j
    cases j using Fin.cases with
    | zero =>
        change evalPV1Pure (sndFn (fstFn (.proj 0))) xs = sndNat (fstNat (xs 0))
        simp only [evalPV1Pure_sndFn, evalPV1Pure_fstFn, evalPV1Pure_proj]
    | succ j' =>
        cases j' using Fin.cases with
        | zero =>
            change evalPV1Pure (fstFn (fstFn (.proj 0))) xs = fstNat (fstNat (xs 0))
            simp only [evalPV1Pure_fstFn, evalPV1Pure_proj]
        | succ j'' =>
            cases j'' using Fin.cases with
            | zero =>
                change evalPV1Pure (sndFn (.proj 0)) xs = sndNat (xs 0)
                simp only [evalPV1Pure_sndFn, evalPV1Pure_proj]
            | succ j''' =>
                have hj : j''' = 0 := Subsingleton.elim j''' 0
                subst hj
                rfl
  rw [harg, evalPV1Pure_seqShiftPV1Func]
  rfl

/-- Sequence extraction correctness for fixed-width arrays built by `padAppendNat`. -/
theorem seqGetNat_padAppend_step (widthMask arr val : Nat) (hval : bitLen val ≤ bitLen widthMask) :
    (padAppendNat widthMask arr val) % 2 ^ bitLen widthMask = val ∧
    (padAppendNat widthMask arr val) / 2 ^ bitLen widthMask = arr := by
  unfold padAppendNat; dsimp only
  set B := bitLen widthMask
  have hvlt : val < 2 ^ B := bitLen_le_iff_lt_two_pow.mp hval
  have hpos : 0 < 2 ^ B := Nat.two_pow_pos B
  rw [Nat.mod_eq_of_lt hvlt]
  constructor
  · rw [Nat.mul_comm arr (2 ^ B), Nat.mul_add_mod, Nat.mod_eq_of_lt hvlt]
  · rw [Nat.mul_comm arr (2 ^ B), Nat.mul_add_div hpos, Nat.div_eq_of_lt hvlt, Nat.add_zero]

/-! ## Section 2: Syntactic `S¹₂` & `IS¹₂` Formulas, `BASIC` Axioms, and Sequent Calculi -/

/-- First-order bounded-arithmetic formulas over pure Cobham `PV₁` terms (`PV1Term false ctx`),
including propositional connectives, bounded quantifiers (`∃y ≤ t`, `∀y ≤ t`), and sharply bounded
quantifiers (`∃y ≤ |t|`, `∀y ≤ |t|`). -/
inductive BussForm : Nat → Type
  | bot {ctx : Nat} : BussForm ctx
  | top {ctx : Nat} : BussForm ctx
  | eq {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : BussForm ctx
  | le {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : BussForm ctx
  | neg {ctx : Nat} (φ : BussForm ctx) : BussForm ctx
  | conj {ctx : Nat} (φ ψ : BussForm ctx) : BussForm ctx
  | disj {ctx : Nat} (φ ψ : BussForm ctx) : BussForm ctx
  | impl {ctx : Nat} (φ ψ : BussForm ctx) : BussForm ctx
  | exB {ctx : Nat} (t : PV1Term false ctx) (φ : BussForm (ctx + 1)) : BussForm ctx
  | allB {ctx : Nat} (t : PV1Term false ctx) (φ : BussForm (ctx + 1)) : BussForm ctx
  | exSharp {ctx : Nat} (t : PV1Term false ctx) (φ : BussForm (ctx + 1)) : BussForm ctx
  | allSharp {ctx : Nat} (t : PV1Term false ctx) (φ : BussForm (ctx + 1)) : BussForm ctx

/-- Rename free variables in a `BussForm`. -/
def BussForm.rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) : BussForm ctx₁ → BussForm ctx₂
  | .bot => .bot
  | .top => .top
  | .eq t₁ t₂ => .eq (t₁.rename r) (t₂.rename r)
  | .le t₁ t₂ => .le (t₁.rename r) (t₂.rename r)
  | .neg φ => .neg (φ.rename r)
  | .conj φ ψ => .conj (φ.rename r) (ψ.rename r)
  | .disj φ ψ => .disj (φ.rename r) (ψ.rename r)
  | .impl φ ψ => .impl (φ.rename r) (ψ.rename r)
  | .exB t φ => .exB (t.rename r) (φ.rename (liftRen r))
  | .allB t φ => .allB (t.rename r) (φ.rename (liftRen r))
  | .exSharp t φ => .exSharp (t.rename r) (φ.rename (liftRen r))
  | .allSharp t φ => .allSharp (t.rename r) (φ.rename (liftRen r))

/-- Simultaneous term substitution on `BussForm`. -/
def BussForm.subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂) :
    BussForm ctx₁ → BussForm ctx₂
  | .bot => .bot
  | .top => .top
  | .eq t₁ t₂ => .eq (t₁.subst σ) (t₂.subst σ)
  | .le t₁ t₂ => .le (t₁.subst σ) (t₂.subst σ)
  | .neg φ => .neg (φ.subst σ)
  | .conj φ ψ => .conj (φ.subst σ) (ψ.subst σ)
  | .disj φ ψ => .disj (φ.subst σ) (ψ.subst σ)
  | .impl φ ψ => .impl (φ.subst σ) (ψ.subst σ)
  | .exB t φ => .exB (t.subst σ) (φ.subst (liftSubst σ))
  | .allB t φ => .allB (t.subst σ) (φ.subst (liftSubst σ))
  | .exSharp t φ => .exSharp (t.subst σ) (φ.subst (liftSubst σ))
  | .allSharp t φ => .allSharp (t.subst σ) (φ.subst (liftSubst σ))

/-- Standard-model satisfaction of a `BussForm ctx` in environment `ρ : Fin ctx → Nat`. -/
def Sat : ∀ {ctx : Nat}, (Fin ctx → Nat) → BussForm ctx → Prop
  | _, _, .bot => False
  | _, _, .top => True
  | _, ρ, .eq t₁ t₂ => evalTermPure ρ t₁ = evalTermPure ρ t₂
  | _, ρ, .le t₁ t₂ => evalTermPure ρ t₁ ≤ evalTermPure ρ t₂
  | _, ρ, .neg φ => ¬ Sat ρ φ
  | _, ρ, .conj φ ψ => Sat ρ φ ∧ Sat ρ ψ
  | _, ρ, .disj φ ψ => Sat ρ φ ∨ Sat ρ ψ
  | _, ρ, .impl φ ψ => Sat ρ φ → Sat ρ ψ
  | _, ρ, .exB t φ => ∃ y : Nat, y ≤ evalTermPure ρ t ∧ Sat (consEnv y ρ) φ
  | _, ρ, .allB t φ => ∀ y : Nat, y ≤ evalTermPure ρ t → Sat (consEnv y ρ) φ
  | _, ρ, .exSharp t φ => ∃ y : Nat, y ≤ bitLen (evalTermPure ρ t) ∧ Sat (consEnv y ρ) φ
  | _, ρ, .allSharp t φ => ∀ y : Nat, y ≤ bitLen (evalTermPure ρ t) → Sat (consEnv y ρ) φ

/-- Sharply bounded (`Σ₀ᵇ` / `Π₀ᵇ`) formulas: closed under Boolean connectives and sharply bounded
quantifiers (`∃y ≤ |t|`, `∀y ≤ |t|`). -/
def IsSigma0b : ∀ {ctx : Nat}, BussForm ctx → Bool
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ => true
  | _, .neg φ => IsSigma0b φ
  | _, .conj φ ψ | _, .disj φ ψ | _, .impl φ ψ => IsSigma0b φ && IsSigma0b ψ
  | _, .exSharp _ φ | _, .allSharp _ φ => IsSigma0b φ
  | _, .exB _ _ | _, .allB _ _ => false

/-- Buss `Σ₁ᵇ` formulas: closed under `Σ₀ᵇ`, `∧`, `∨`, `Σ₀ᵇ → Σ₁ᵇ`, `∃y ≤ t`, `∃y ≤ |t|`, and
sharply bounded universal quantification `∀y ≤ |t|`. -/
def IsSigma1b : ∀ {ctx : Nat}, BussForm ctx → Bool
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ => true
  | _, .neg φ => IsSigma0b φ
  | _, .conj φ ψ | _, .disj φ ψ => IsSigma1b φ && IsSigma1b ψ
  | _, .impl φ ψ => IsSigma0b φ && IsSigma1b ψ
  | _, .exB _ φ | _, .exSharp _ φ | _, .allSharp _ φ => IsSigma1b φ
  | _, .allB _ _ => false

/-- Every sharply bounded (`Σ₀ᵇ`) formula belongs to `Σ₁ᵇ`. -/
theorem isSigma1b_of_isSigma0b {ctx : Nat} {φ : BussForm ctx} :
    IsSigma0b φ = true → IsSigma1b φ = true := by
  induction φ with
  | bot | top | eq _ _ | le _ _ => intro _; rfl
  | neg _ _ => intro h; exact h
  | conj _ _ ih1 ih2 | disj _ _ ih1 ih2 =>
      intro h
      simp only [IsSigma0b, Bool.and_eq_true] at h
      simp only [IsSigma1b, Bool.and_eq_true]
      exact ⟨ih1 h.1, ih2 h.2⟩
  | impl _ _ _ ih2 =>
      intro h
      simp only [IsSigma0b, Bool.and_eq_true] at h
      simp only [IsSigma1b, Bool.and_eq_true]
      exact ⟨h.1, ih2 h.2⟩
  | exSharp _ _ ih | allSharp _ _ ih => exact ih
  | exB _ _ _ | allB _ _ _ => intro h; cases h

/-- `IsSigma0b` is invariant under variable renaming. -/
@[simp] theorem isSigma0b_rename : ∀ {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (φ : BussForm ctx₁),
    IsSigma0b (φ.rename r) = IsSigma0b φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _
  | _, _, _, .exB _ _ | _, _, _, .allB _ _ => rfl
  | _, _, r, .neg φ => isSigma0b_rename r φ
  | _, _, r, .conj φ ψ | _, _, r, .disj φ ψ | _, _, r, .impl φ ψ =>
      congrArg₂ Bool.and (isSigma0b_rename r φ) (isSigma0b_rename r ψ)
  | _, _, r, .exSharp _ φ | _, _, r, .allSharp _ φ => isSigma0b_rename (liftRen r) φ

/-- `IsSigma1b` is invariant under variable renaming. -/
@[simp] theorem isSigma1b_rename : ∀ {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (φ : BussForm ctx₁),
    IsSigma1b (φ.rename r) = IsSigma1b φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _
  | _, _, _, .allB _ _ => rfl
  | _, _, r, .neg φ => isSigma0b_rename r φ
  | _, _, r, .conj φ ψ | _, _, r, .disj φ ψ =>
      congrArg₂ Bool.and (isSigma1b_rename r φ) (isSigma1b_rename r ψ)
  | _, _, r, .impl φ ψ =>
      congrArg₂ Bool.and (isSigma0b_rename r φ) (isSigma1b_rename r ψ)
  | _, _, r, .exB _ φ | _, _, r, .exSharp _ φ | _, _, r, .allSharp _ φ =>
      isSigma1b_rename (liftRen r) φ

/-- `IsSigma0b` is invariant under term substitution. -/
@[simp] theorem isSigma0b_subst : ∀ {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (φ : BussForm ctx₁), IsSigma0b (φ.subst σ) = IsSigma0b φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _
  | _, _, _, .exB _ _ | _, _, _, .allB _ _ => rfl
  | _, _, σ, .neg φ => isSigma0b_subst σ φ
  | _, _, σ, .conj φ ψ | _, _, σ, .disj φ ψ | _, _, σ, .impl φ ψ =>
      congrArg₂ Bool.and (isSigma0b_subst σ φ) (isSigma0b_subst σ ψ)
  | _, _, σ, .exSharp _ φ | _, _, σ, .allSharp _ φ => isSigma0b_subst (liftSubst σ) φ

/-- `IsSigma1b` is invariant under term substitution. -/
@[simp] theorem isSigma1b_subst : ∀ {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (φ : BussForm ctx₁), IsSigma1b (φ.subst σ) = IsSigma1b φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _
  | _, _, _, .allB _ _ => rfl
  | _, _, σ, .neg φ => isSigma0b_subst σ φ
  | _, _, σ, .conj φ ψ | _, _, σ, .disj φ ψ =>
      congrArg₂ Bool.and (isSigma1b_subst σ φ) (isSigma1b_subst σ ψ)
  | _, _, σ, .impl φ ψ =>
      congrArg₂ Bool.and (isSigma0b_subst σ φ) (isSigma1b_subst σ ψ)
  | _, _, σ, .exB _ φ | _, _, σ, .exSharp _ φ | _, _, σ, .allSharp _ φ =>
      isSigma1b_subst (liftSubst σ) φ

/-- Boolean evaluation of sharply bounded (`Σ₀ᵇ`) formulas in the standard model. -/
def evalSigma0b : ∀ {ctx : Nat}, (Fin ctx → Nat) → BussForm ctx → Bool
  | _, _, .bot => false
  | _, _, .top => true
  | _, ρ, .eq t₁ t₂ => decide (evalTermPure ρ t₁ = evalTermPure ρ t₂)
  | _, ρ, .le t₁ t₂ => decide (evalTermPure ρ t₁ ≤ evalTermPure ρ t₂)
  | _, ρ, .neg φ => !(evalSigma0b ρ φ)
  | _, ρ, .conj φ ψ => evalSigma0b ρ φ && evalSigma0b ρ ψ
  | _, ρ, .disj φ ψ => evalSigma0b ρ φ || evalSigma0b ρ ψ
  | _, ρ, .impl φ ψ => !(evalSigma0b ρ φ) || evalSigma0b ρ ψ
  | _, ρ, .exSharp t φ =>
      (List.range (bitLen (evalTermPure ρ t) + 1)).any (fun y => evalSigma0b (consEnv y ρ) φ)
  | _, ρ, .allSharp t φ =>
      (List.range (bitLen (evalTermPure ρ t) + 1)).all (fun y => evalSigma0b (consEnv y ρ) φ)
  | _, _, .exB _ _ | _, _, .allB _ _ => false

/-- For every sharply bounded formula `φ` (`IsSigma0b φ = true`), `evalSigma0b ρ φ = true ↔ Sat ρ φ`. -/
theorem evalSigma0b_iff_sat {ctx : Nat} (ρ : Fin ctx → Nat) {φ : BussForm ctx} :
    IsSigma0b φ = true → (evalSigma0b ρ φ = true ↔ Sat ρ φ) := by
  induction φ with
  | bot => intro _; simp [evalSigma0b, Sat]
  | top => intro _; simp [evalSigma0b, Sat]
  | eq t₁ t₂ => intro _; simp [evalSigma0b, Sat]
  | le t₁ t₂ => intro _; simp [evalSigma0b, Sat]
  | neg φ ih =>
      intro h
      simp only [evalSigma0b, Sat, Bool.not_eq_true']
      have h1 := ih ρ h
      cases hval : evalSigma0b ρ φ with
      | false =>
          rw [hval] at h1
          exact ⟨fun _ hp => Bool.false_ne_true (h1.mpr hp), fun _ => rfl⟩
      | true =>
          rw [hval] at h1
          exact ⟨fun hne => Bool.noConfusion hne, fun hn => absurd (h1.mp rfl) hn⟩
  | conj φ ψ ih1 ih2 =>
      intro h
      simp only [IsSigma0b, Bool.and_eq_true] at h
      simp only [evalSigma0b, Sat, Bool.and_eq_true, ih1 ρ h.1, ih2 ρ h.2]
  | disj φ ψ ih1 ih2 =>
      intro h
      simp only [IsSigma0b, Bool.and_eq_true] at h
      simp only [evalSigma0b, Sat, Bool.or_eq_true, ih1 ρ h.1, ih2 ρ h.2]
  | impl φ ψ ih1 ih2 =>
      intro h
      simp only [IsSigma0b, Bool.and_eq_true] at h
      simp only [evalSigma0b, Sat, Bool.or_eq_true, Bool.not_eq_true']
      have h1 := ih1 ρ h.1
      have h2 := ih2 ρ h.2
      constructor
      · intro hor hp
        rcases hor with hf | ht
        · rw [hf] at h1; exact absurd (h1.mpr hp) (by decide)
        · exact h2.mp ht
      · intro himp
        cases hv : evalSigma0b ρ φ with
        | false => exact Or.inl rfl
        | true => exact Or.inr (h2.mpr (himp (h1.mp hv)))
  | exSharp t φ ih =>
      intro h
      simp only [evalSigma0b, Sat, List.any_eq_true, List.mem_range]
      constructor
      · rintro ⟨y, hy, hok⟩
        exact ⟨y, by omega, (ih (consEnv y ρ) h).mp hok⟩
      · rintro ⟨y, hy, hok⟩
        exact ⟨y, by omega, (ih (consEnv y ρ) h).mpr hok⟩
  | allSharp t φ ih =>
      intro h
      simp only [evalSigma0b, Sat, List.all_eq_true, List.mem_range]
      constructor
      · intro hall y hy
        exact (ih (consEnv y ρ) h).mp (hall y (by omega))
      · intro hall y hy
        exact (ih (consEnv y ρ) h).mpr (hall y (by omega))
  | exB _ _ _ | allB _ _ _ => intro h; cases h

private theorem consEnv_liftRen {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂)
    (ρ : Fin ctx₂ → Nat) (y : Nat) :
    (fun i => consEnv y ρ (liftRen r i)) = consEnv y (fun i => ρ (r i)) := by
  funext i; cases i using Fin.cases <;> rfl

private theorem consEnv_liftSubst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (ρ : Fin ctx₂ → Nat) (y : Nat) :
    (fun i => evalTermPure (consEnv y ρ) (liftSubst σ i)) =
      consEnv y (fun i => evalTermPure ρ (σ i)) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact evalTerm_weaken defaultOracleFamily y ρ (σ j)

/-- `evalSigma0b` commutes with variable renaming. -/
theorem evalSigma0b_rename : ∀ {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (ρ : Fin ctx₂ → Nat)
    (φ : BussForm ctx₁), evalSigma0b ρ (φ.rename r) = evalSigma0b (fun i => ρ (r i)) φ
  | _, _, _, _, .bot | _, _, _, _, .top | _, _, _, _, .exB _ _ | _, _, _, _, .allB _ _ => rfl
  | _, _, r, ρ, .eq t₁ t₂ => by simp only [BussForm.rename, evalSigma0b, evalTermPure, evalTerm_rename]; rfl
  | _, _, r, ρ, .le t₁ t₂ => by simp only [BussForm.rename, evalSigma0b, evalTermPure, evalTerm_rename]; rfl
  | _, _, r, ρ, .neg φ => congrArg Bool.not (evalSigma0b_rename r ρ φ)
  | _, _, r, ρ, .conj φ ψ => congrArg₂ Bool.and (evalSigma0b_rename r ρ φ) (evalSigma0b_rename r ρ ψ)
  | _, _, r, ρ, .disj φ ψ => congrArg₂ Bool.or (evalSigma0b_rename r ρ φ) (evalSigma0b_rename r ρ ψ)
  | _, _, r, ρ, .impl φ ψ =>
      congrArg₂ (fun a c => !a || c) (evalSigma0b_rename r ρ φ) (evalSigma0b_rename r ρ ψ)
  | _, _, r, ρ, .exSharp t φ => by
      simp only [BussForm.rename, evalSigma0b, evalTermPure, evalTerm_rename]
      congr 1; funext y
      rw [evalSigma0b_rename, consEnv_liftRen]
  | _, _, r, ρ, .allSharp t φ => by
      simp only [BussForm.rename, evalSigma0b, evalTermPure, evalTerm_rename]
      congr 1; funext y
      rw [evalSigma0b_rename, consEnv_liftRen]

/-- `evalSigma0b` commutes with term substitution. -/
theorem evalSigma0b_subst : ∀ {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (ρ : Fin ctx₂ → Nat) (φ : BussForm ctx₁),
    evalSigma0b ρ (φ.subst σ) = evalSigma0b (fun i => evalTermPure ρ (σ i)) φ
  | _, _, _, _, .bot | _, _, _, _, .top | _, _, _, _, .exB _ _ | _, _, _, _, .allB _ _ => rfl
  | _, _, σ, ρ, .eq t₁ t₂ => by simp only [BussForm.subst, evalSigma0b, evalTermPure, evalTerm_subst]; rfl
  | _, _, σ, ρ, .le t₁ t₂ => by simp only [BussForm.subst, evalSigma0b, evalTermPure, evalTerm_subst]; rfl
  | _, _, σ, ρ, .neg φ => congrArg Bool.not (evalSigma0b_subst σ ρ φ)
  | _, _, σ, ρ, .conj φ ψ => congrArg₂ Bool.and (evalSigma0b_subst σ ρ φ) (evalSigma0b_subst σ ρ ψ)
  | _, _, σ, ρ, .disj φ ψ => congrArg₂ Bool.or (evalSigma0b_subst σ ρ φ) (evalSigma0b_subst σ ρ ψ)
  | _, _, σ, ρ, .impl φ ψ =>
      congrArg₂ (fun a c => !a || c) (evalSigma0b_subst σ ρ φ) (evalSigma0b_subst σ ρ ψ)
  | _, _, σ, ρ, .exSharp t φ => by
      simp only [BussForm.subst, evalSigma0b, evalTermPure, evalTerm_subst]
      congr 1; funext y
      rw [evalSigma0b_subst, consEnv_liftSubst]; rfl
  | _, _, σ, ρ, .allSharp t φ => by
      simp only [BussForm.subst, evalSigma0b, evalTermPure, evalTerm_subst]
      congr 1; funext y
      rw [evalSigma0b_subst, consEnv_liftSubst]; rfl

/-- `Sat` commutes with variable renaming. -/
theorem sat_rename : ∀ {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (ρ : Fin ctx₂ → Nat)
    (φ : BussForm ctx₁), Sat ρ (φ.rename r) ↔ Sat (fun i => ρ (r i)) φ
  | _, _, _, _, .bot | _, _, _, _, .top => Iff.rfl
  | _, _, r, ρ, .eq t₁ t₂ => by simp only [BussForm.rename, Sat, evalTermPure, evalTerm_rename]
  | _, _, r, ρ, .le t₁ t₂ => by simp only [BussForm.rename, Sat, evalTermPure, evalTerm_rename]
  | _, _, r, ρ, .neg φ => not_congr (sat_rename r ρ φ)
  | _, _, r, ρ, .conj φ ψ => and_congr (sat_rename r ρ φ) (sat_rename r ρ ψ)
  | _, _, r, ρ, .disj φ ψ => or_congr (sat_rename r ρ φ) (sat_rename r ρ ψ)
  | _, _, r, ρ, .impl φ ψ => imp_congr (sat_rename r ρ φ) (sat_rename r ρ ψ)
  | _, _, r, ρ, .exB t φ => by
      simp only [BussForm.rename, Sat, evalTermPure, evalTerm_rename]
      exact exists_congr fun y => and_congr Iff.rfl (by rw [sat_rename, consEnv_liftRen])
  | _, _, r, ρ, .allB t φ => by
      simp only [BussForm.rename, Sat, evalTermPure, evalTerm_rename]
      exact forall_congr' fun y => imp_congr Iff.rfl (by rw [sat_rename, consEnv_liftRen])
  | _, _, r, ρ, .exSharp t φ => by
      simp only [BussForm.rename, Sat, evalTermPure, evalTerm_rename]
      exact exists_congr fun y => and_congr Iff.rfl (by rw [sat_rename, consEnv_liftRen])
  | _, _, r, ρ, .allSharp t φ => by
      simp only [BussForm.rename, Sat, evalTermPure, evalTerm_rename]
      exact forall_congr' fun y => imp_congr Iff.rfl (by rw [sat_rename, consEnv_liftRen])

/-- `Sat` commutes with term substitution. -/
theorem sat_subst : ∀ {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂) (ρ : Fin ctx₂ → Nat)
    (φ : BussForm ctx₁), Sat ρ (φ.subst σ) ↔ Sat (fun i => evalTermPure ρ (σ i)) φ
  | _, _, _, _, .bot | _, _, _, _, .top => Iff.rfl
  | _, _, σ, ρ, .eq t₁ t₂ => by simp only [BussForm.subst, Sat, evalTermPure, evalTerm_subst]
  | _, _, σ, ρ, .le t₁ t₂ => by simp only [BussForm.subst, Sat, evalTermPure, evalTerm_subst]
  | _, _, σ, ρ, .neg φ => not_congr (sat_subst σ ρ φ)
  | _, _, σ, ρ, .conj φ ψ => and_congr (sat_subst σ ρ φ) (sat_subst σ ρ ψ)
  | _, _, σ, ρ, .disj φ ψ => or_congr (sat_subst σ ρ φ) (sat_subst σ ρ ψ)
  | _, _, σ, ρ, .impl φ ψ => imp_congr (sat_subst σ ρ φ) (sat_subst σ ρ ψ)
  | _, _, σ, ρ, .exB t φ => by
      simp only [BussForm.subst, Sat, evalTermPure, evalTerm_subst]
      exact exists_congr fun y => and_congr Iff.rfl (by rw [sat_subst, consEnv_liftSubst]; rfl)
  | _, _, σ, ρ, .allB t φ => by
      simp only [BussForm.subst, Sat, evalTermPure, evalTerm_subst]
      exact forall_congr' fun y => imp_congr Iff.rfl (by rw [sat_subst, consEnv_liftSubst]; rfl)
  | _, _, σ, ρ, .exSharp t φ => by
      simp only [BussForm.subst, Sat, evalTermPure, evalTerm_subst]
      exact exists_congr fun y => and_congr Iff.rfl (by rw [sat_subst, consEnv_liftSubst]; rfl)
  | _, _, σ, ρ, .allSharp t φ => by
      simp only [BussForm.subst, Sat, evalTermPure, evalTerm_subst]
      exact forall_congr' fun y => imp_congr Iff.rfl (by rw [sat_subst, consEnv_liftSubst]; rfl)

/-- Embed a quantifier-free `PV1QFFormula false ctx` into `BussForm ctx`. -/
def ofPV1QF {ctx : Nat} (φ : PV1QFFormula false ctx) : BussForm ctx :=
  match φ with
  | .bot => .bot
  | .top => .top
  | .eq t₁ t₂ => .eq t₁ t₂
  | .le t₁ t₂ => .le t₁ t₂
  | .neg φ => .neg (ofPV1QF φ)
  | .conj φ ψ => .conj (ofPV1QF φ) (ofPV1QF ψ)
  | .disj φ ψ => .disj (ofPV1QF φ) (ofPV1QF ψ)
  | .impl φ ψ => .impl (ofPV1QF φ) (ofPV1QF ψ)

/-- Every embedded `PV1QFFormula` is sharply bounded (`Σ₀ᵇ`). -/
theorem isSigma0b_ofPV1QF {ctx : Nat} (φ : PV1QFFormula false ctx) :
    IsSigma0b (ofPV1QF φ) = true := by
  induction φ with
  | bot | top | eq _ _ | le _ _ => simp only [ofPV1QF, IsSigma0b]
  | neg _ ih => simp only [ofPV1QF, IsSigma0b, ih]
  | conj _ _ ih1 ih2 | disj _ _ ih1 ih2 | impl _ _ ih1 ih2 =>
      simp only [ofPV1QF, IsSigma0b, ih1, ih2, Bool.and_self]

/-- `evalSigma0b` agrees verbatim with `evalQF` on embedded `PV1QFFormula`s. -/
theorem evalSigma0b_ofPV1QF {ctx : Nat} (ρ : Fin ctx → Nat) (φ : PV1QFFormula false ctx) :
    evalSigma0b ρ (ofPV1QF φ) = evalQF defaultOracleFamily ρ φ := by
  induction φ with
  | bot | top => simp only [ofPV1QF, evalSigma0b, evalQF]
  | eq _ _ | le _ _ => simp only [ofPV1QF, evalSigma0b, evalQF, evalTermPure]; rfl
  | neg _ ih => simp only [ofPV1QF, evalSigma0b, evalQF, ih]
  | conj _ _ ih1 ih2 => simp only [ofPV1QF, evalSigma0b, evalQF, ih1, ih2]
  | disj _ _ ih1 ih2 => simp only [ofPV1QF, evalSigma0b, evalQF, ih1, ih2]
  | impl _ _ ih1 ih2 => simp only [ofPV1QF, evalSigma0b, evalQF, ih1, ih2]

/-- `ofPV1QF` commutes with variable renaming. -/
theorem ofPV1QF_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (φ : PV1QFFormula false ctx₁) :
    ofPV1QF (φ.rename r) = (ofPV1QF φ).rename r := by
  induction φ with
  | bot | top | eq _ _ | le _ _ => simp only [PV1QFFormula.rename, ofPV1QF, BussForm.rename]
  | neg _ ih => simp only [PV1QFFormula.rename, ofPV1QF, BussForm.rename, ih]
  | conj _ _ ih1 ih2 => simp only [PV1QFFormula.rename, ofPV1QF, BussForm.rename, ih1, ih2]
  | disj _ _ ih1 ih2 => simp only [PV1QFFormula.rename, ofPV1QF, BussForm.rename, ih1, ih2]
  | impl _ _ ih1 ih2 => simp only [PV1QFFormula.rename, ofPV1QF, BussForm.rename, ih1, ih2]

/-- `ofPV1QF` commutes with term substitution. -/
theorem ofPV1QF_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (φ : PV1QFFormula false ctx₁) : ofPV1QF (φ.subst σ) = (ofPV1QF φ).subst σ := by
  induction φ with
  | bot | top | eq _ _ | le _ _ => simp only [PV1QFFormula.subst, ofPV1QF, BussForm.subst]
  | neg _ ih => simp only [PV1QFFormula.subst, ofPV1QF, BussForm.subst, ih]
  | conj _ _ ih1 ih2 => simp only [PV1QFFormula.subst, ofPV1QF, BussForm.subst, ih1, ih2]
  | disj _ _ ih1 ih2 => simp only [PV1QFFormula.subst, ofPV1QF, BussForm.subst, ih1, ih2]
  | impl _ _ ih1 ih2 => simp only [PV1QFFormula.subst, ofPV1QF, BussForm.subst, ih1, ih2]

/-- Buss `BASIC` axioms in context `ctx`: Cobham `PV₁` defining equations (`PV1EqAx`), order axioms,
binary-notation decomposition, bit-length axioms, and decidability of atomic predicates. -/
inductive BussBasicAx (ctx : Nat) : BussForm ctx → Prop
  | pv1Eq {φ : PV1QFFormula false ctx} (h : PV1EqAx false ctx φ) : BussBasicAx ctx (ofPV1QF φ)
  | leZero (t : PV1Term false ctx) : BussBasicAx ctx (.le zeroTerm t)
  | leRefl (t : PV1Term false ctx) : BussBasicAx ctx (.le t t)
  | leTrans (t₁ t₂ t₃ : PV1Term false ctx) :
      BussBasicAx ctx (.impl (.conj (.le t₁ t₂) (.le t₂ t₃)) (.le t₁ t₃))
  | leAntisym (t₁ t₂ : PV1Term false ctx) :
      BussBasicAx ctx (.impl (.conj (.le t₁ t₂) (.le t₂ t₁)) (.eq t₁ t₂))
  | leTotal (t₁ t₂ : PV1Term false ctx) :
      BussBasicAx ctx (.disj (.le t₁ t₂) (.le t₂ t₁))
  | eqDec (t₁ t₂ : PV1Term false ctx) :
      BussBasicAx ctx (.disj (.eq t₁ t₂) (.neg (.eq t₁ t₂)))
  | leDec (t₁ t₂ : PV1Term false ctx) :
      BussBasicAx ctx (.disj (.le t₁ t₂) (.neg (.le t₁ t₂)))
  | halfLe (t : PV1Term false ctx) : BussBasicAx ctx (.le (halfTerm t) t)
  | leS0 (t : PV1Term false ctx) : BussBasicAx ctx (.le t (s0Term t))
  | s0LeS1 (t : PV1Term false ctx) : BussBasicAx ctx (.le (s0Term t) (s1Term t))
  | bitLenLeSelf (t : PV1Term false ctx) : BussBasicAx ctx (.le (bitLenTerm t) t)
  | bitLenZero : BussBasicAx ctx (.eq (bitLenTerm zeroTerm) zeroTerm)
  | bitLenMono (t₁ t₂ : PV1Term false ctx) :
      BussBasicAx ctx (.impl (.le t₁ t₂) (.le (bitLenTerm t₁) (bitLenTerm t₂)))
  | binaryCases (t : PV1Term false ctx) :
      BussBasicAx ctx (.disj (.eq t zeroTerm)
        (.disj (.eq t (s0Term (halfTerm t))) (.eq t (s1Term (halfTerm t)))))

/-- Every `BussBasicAx` formula is sharply bounded (`IsSigma0b`). -/
theorem bussBasicAx_isSigma0b {ctx : Nat} {φ : BussForm ctx} (h : BussBasicAx ctx φ) :
    IsSigma0b φ = true := by
  cases h with
  | pv1Eq hq => exact isSigma0b_ofPV1QF _
  | _ => rfl

/-- Standard-model soundness of every `BussBasicAx` axiom (`evalSigma0b = true`). -/
theorem bussBasicAx_sound {ctx : Nat} (ρ : Fin ctx → Nat) {φ : BussForm ctx}
    (h : BussBasicAx ctx φ) : evalSigma0b ρ φ = true := by
  cases h with
  | pv1Eq hq =>
      rw [evalSigma0b_ofPV1QF]
      exact pv1EqAx_sound defaultOracleFamily ρ hq
  | leZero _ => exact decide_eq_true (Nat.zero_le _)
  | leRefl _ => exact decide_eq_true (Nat.le_refl _)
  | leTrans t₁ t₂ t₃ =>
      simp only [evalSigma0b, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq]
      rcases Decidable.em (evalTermPure ρ t₁ ≤ evalTermPure ρ t₂) with h1 | h1
      · rcases Decidable.em (evalTermPure ρ t₂ ≤ evalTermPure ρ t₃) with h2 | h2
        · exact Or.inr (Nat.le_trans h1 h2)
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
  | leAntisym t₁ t₂ =>
      simp only [evalSigma0b, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq]
      rcases Decidable.em (evalTermPure ρ t₁ ≤ evalTermPure ρ t₂) with h1 | h1
      · rcases Decidable.em (evalTermPure ρ t₂ ≤ evalTermPure ρ t₁) with h2 | h2
        · exact Or.inr (Nat.le_antisymm h1 h2)
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
  | leTotal t₁ t₂ =>
      simp only [evalSigma0b, Bool.or_eq_true, decide_eq_true_eq]
      exact Nat.le_total _ _
  | eqDec t₁ t₂ =>
      simp only [evalSigma0b]
      cases decide (evalTermPure ρ t₁ = evalTermPure ρ t₂) <;> rfl
  | leDec t₁ t₂ =>
      simp only [evalSigma0b]
      cases decide (evalTermPure ρ t₁ ≤ evalTermPure ρ t₂) <;> rfl
  | halfLe _ => exact decide_eq_true (Nat.div_le_self _ 2)
  | leS0 t =>
      simp only [evalSigma0b, evalTermPure, evalTerm, evalPV1, s0Term, decide_eq_true_eq]
      omega
  | s0LeS1 t =>
      simp only [evalSigma0b, evalTermPure, evalTerm, evalPV1, s0Term, s1Term, decide_eq_true_eq]
      omega
  | bitLenLeSelf t =>
      simp only [evalSigma0b, evalTermPure_bitLenTerm, decide_eq_true_eq]
      exact bitLen_le_self _
  | bitLenZero =>
      simp only [evalSigma0b, evalTermPure_bitLenTerm]
      have h0 : evalTermPure ρ zeroTerm = 0 := rfl
      rw [h0, bitLen_zero]
      rfl
  | bitLenMono t₁ t₂ =>
      simp only [evalSigma0b, evalTermPure_bitLenTerm, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq]
      rcases Decidable.em (evalTermPure ρ t₁ ≤ evalTermPure ρ t₂) with h1 | h1
      · exact Or.inr (bitLen_mono h1)
      · exact Or.inl h1
  | binaryCases t =>
      simp only [evalSigma0b, evalTermPure, evalTerm, evalPV1, zeroTerm, s0Term, s1Term, halfTerm,
        Bool.or_eq_true, decide_eq_true_eq]
      omega

/-- Every formula in a sequent context list belongs to `Σ₁ᵇ`. -/
def AllSigma1b {ctx : Nat} (Γ : List (BussForm ctx)) : Prop :=
  ∀ φ ∈ Γ, IsSigma1b φ = true

/-- Gentzen sequent calculus for classical Buss `S¹₂` (`LKB` in free-cut-free `Σ₁ᵇ` normal form),
with `BASIC` axioms, equality, sharply bounded and bounded quantifiers, `Σ₁ᵇ`-cut, and `Σ₁ᵇ`-`PIND`. -/
inductive S12Proof : ∀ {ctx : Nat}, List (BussForm ctx) → List (BussForm ctx) → Prop
  | ax {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      φ ∈ Γ → φ ∈ Δ → IsSigma1b φ = true → S12Proof Γ Δ
  | basicAx {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      BussBasicAx ctx φ → φ ∈ Δ → S12Proof Γ Δ
  | botL {ctx : Nat} {Γ Δ : List (BussForm ctx)} :
      .bot ∈ Γ → S12Proof Γ Δ
  | topR {ctx : Nat} {Γ Δ : List (BussForm ctx)} :
      .top ∈ Δ → S12Proof Γ Δ
  | weaken {ctx : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List (BussForm ctx)} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → (∀ δ ∈ Δ₁, δ ∈ Δ₂) →
      AllSigma1b Δ₁ →
      S12Proof Γ₁ Δ₁ → S12Proof Γ₂ Δ₂
  | eqRefl {ctx : Nat} {Γ Δ : List (BussForm ctx)} (t : PV1Term false ctx) :
      .eq t t ∈ Δ → S12Proof Γ Δ
  | eqSubst {ctx : Nat} {Γ Δ : List (BussForm ctx)}
      (t₁ t₂ : PV1Term false ctx) (φ : BussForm (ctx + 1)) :
      IsSigma1b φ = true →
      S12Proof (.eq t₁ t₂ :: φ.subst (substOne t₁) :: Γ) (φ.subst (substOne t₂) :: Δ)
  | negL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      IsSigma0b φ = true → S12Proof Γ (φ :: Δ) → S12Proof (.neg φ :: Γ) Δ
  | negR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      IsSigma0b φ = true → S12Proof (φ :: Γ) Δ → S12Proof Γ (.neg φ :: Δ)
  | conjL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      S12Proof (φ :: ψ :: Γ) Δ → S12Proof (.conj φ ψ :: Γ) Δ
  | conjR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      AllSigma1b Δ →
      S12Proof Γ (φ :: Δ) → S12Proof Γ (ψ :: Δ) → S12Proof Γ (.conj φ ψ :: Δ)
  | disjL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IsSigma1b φ = true → IsSigma1b ψ = true →
      S12Proof (φ :: Γ) Δ → S12Proof (ψ :: Γ) Δ → S12Proof (.disj φ ψ :: Γ) Δ
  | disjR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      S12Proof Γ (φ :: ψ :: Δ) → S12Proof Γ (.disj φ ψ :: Δ)
  | implL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IsSigma0b φ = true →
      S12Proof Γ (φ :: Δ) → S12Proof (ψ :: Γ) Δ → S12Proof (.impl φ ψ :: Γ) Δ
  | implR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IsSigma0b φ = true →
      S12Proof (φ :: Γ) (ψ :: Δ) → S12Proof Γ (.impl φ ψ :: Δ)
  | cut {ctx : Nat} {Γ Δ : List (BussForm ctx)} (A : BussForm ctx) :
      IsSigma1b A = true →
      S12Proof Γ (A :: Δ) → S12Proof (A :: Γ) Δ → S12Proof Γ Δ
  | exBL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      S12Proof (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) →
      S12Proof (.exB t φ :: Γ) Δ
  | exBR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      AllSigma1b Δ →
      S12Proof Γ (.le u t :: Δ) → S12Proof Γ (φ.subst (substOne u) :: Δ) →
      S12Proof Γ (.exB t φ :: Δ)
  | exSharpL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      S12Proof (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) →
      S12Proof (.exSharp t φ :: Γ) Δ
  | exSharpR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      AllSigma1b Δ →
      S12Proof Γ (.le u (bitLenTerm t) :: Δ) → S12Proof Γ (φ.subst (substOne u) :: Δ) →
      S12Proof Γ (.exSharp t φ :: Δ)
  | allSharpL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      AllSigma1b Δ →
      S12Proof Γ (.le u (bitLenTerm t) :: Δ) → S12Proof (φ.subst (substOne u) :: Γ) Δ →
      S12Proof (.allSharp t φ :: Γ) Δ
  | allSharpR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      IsSigma1b φ = true → AllSigma1b Δ →
      S12Proof (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      S12Proof Γ (.allSharp t φ :: Δ)
  | pind {ctx : Nat} {Γ Δ : List (BussForm ctx)} (φ : BussForm (ctx + 1)) (t : PV1Term false ctx) :
      IsSigma1b φ = true → AllSigma1b Δ →
      S12Proof Γ (φ.subst (substOne zeroTerm) :: Δ) →
      S12Proof (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      S12Proof Γ (φ.subst (substOne t) :: Δ)

/-- Gentzen sequent calculus for intuitionistic Buss `IS¹₂` (`LJB` single-succedent in `Σ₁ᵇ`
normal form), with `BASIC` axioms, equality, bounded & sharply bounded quantifiers, `Σ₁ᵇ`-cut,
and `Σ₁ᵇ`-`PIND`. -/
inductive IS12Proof : ∀ {ctx : Nat}, List (BussForm ctx) → BussForm ctx → Prop
  | ax {ctx : Nat} {Γ : List (BussForm ctx)} {φ : BussForm ctx} :
      φ ∈ Γ → IsSigma1b φ = true → IS12Proof Γ φ
  | basicAx {ctx : Nat} {Γ : List (BussForm ctx)} {φ : BussForm ctx} :
      BussBasicAx ctx φ → IS12Proof Γ φ
  | botL {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx} :
      .bot ∈ Γ → IS12Proof Γ C
  | topR {ctx : Nat} {Γ : List (BussForm ctx)} :
      IS12Proof Γ .top
  | weaken {ctx : Nat} {Γ₁ Γ₂ : List (BussForm ctx)} {C : BussForm ctx} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → IsSigma1b C = true → IS12Proof Γ₁ C → IS12Proof Γ₂ C
  | eqRefl {ctx : Nat} {Γ : List (BussForm ctx)} (t : PV1Term false ctx) :
      IS12Proof Γ (.eq t t)
  | eqSubst {ctx : Nat} {Γ : List (BussForm ctx)}
      (t₁ t₂ : PV1Term false ctx) (φ : BussForm (ctx + 1)) :
      IsSigma1b φ = true →
      IS12Proof (.eq t₁ t₂ :: φ.subst (substOne t₁) :: Γ) (φ.subst (substOne t₂))
  | negL {ctx : Nat} {Γ : List (BussForm ctx)} {φ C : BussForm ctx} :
      IsSigma0b φ = true → IsSigma1b C = true →
      IS12Proof Γ φ → IS12Proof (.neg φ :: Γ) C
  | negR {ctx : Nat} {Γ : List (BussForm ctx)} {φ : BussForm ctx} :
      IsSigma0b φ = true → IS12Proof (φ :: Γ) .bot → IS12Proof Γ (.neg φ)
  | conjL {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ C : BussForm ctx} :
      IS12Proof (φ :: ψ :: Γ) C → IS12Proof (.conj φ ψ :: Γ) C
  | conjR {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IS12Proof Γ φ → IS12Proof Γ ψ → IS12Proof Γ (.conj φ ψ)
  | disjL {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ C : BussForm ctx} :
      IsSigma1b φ = true → IsSigma1b ψ = true →
      IS12Proof (φ :: Γ) C → IS12Proof (ψ :: Γ) C → IS12Proof (.disj φ ψ :: Γ) C
  | disjR1 {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IsSigma1b φ = true → IS12Proof Γ φ → IS12Proof Γ (.disj φ ψ)
  | disjR2 {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IsSigma1b ψ = true → IS12Proof Γ ψ → IS12Proof Γ (.disj φ ψ)
  | implL {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ C : BussForm ctx} :
      IsSigma0b φ = true → IsSigma1b C = true →
      IS12Proof Γ φ → IS12Proof (ψ :: Γ) C → IS12Proof (.impl φ ψ :: Γ) C
  | implR {ctx : Nat} {Γ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      IsSigma0b φ = true → IS12Proof (φ :: Γ) ψ → IS12Proof Γ (.impl φ ψ)
  | cut {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx} (A : BussForm ctx) :
      IsSigma1b A = true → IsSigma1b C = true →
      IS12Proof Γ A → IS12Proof (A :: Γ) C → IS12Proof Γ C
  | exBL {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} {C : BussForm ctx} :
      IS12Proof (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ))
        (C.rename Fin.succ) →
      IS12Proof (.exB t φ :: Γ) C
  | exBR {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      IS12Proof Γ (.le u t) → IS12Proof Γ (φ.subst (substOne u)) →
      IS12Proof Γ (.exB t φ)
  | exSharpL {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} {C : BussForm ctx} :
      IS12Proof (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: φ :: Γ.map (·.rename Fin.succ))
        (C.rename Fin.succ) →
      IS12Proof (.exSharp t φ :: Γ) C
  | exSharpR {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      IS12Proof Γ (.le u (bitLenTerm t)) → IS12Proof Γ (φ.subst (substOne u)) →
      IS12Proof Γ (.exSharp t φ)
  | allSharpL {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} {C : BussForm ctx} (u : PV1Term false ctx) :
      IsSigma1b C = true →
      IS12Proof Γ (.le u (bitLenTerm t)) → IS12Proof (φ.subst (substOne u) :: Γ) C →
      IS12Proof (.allSharp t φ :: Γ) C
  | allSharpR {ctx : Nat} {Γ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      IsSigma1b φ = true →
      IS12Proof (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Γ.map (·.rename Fin.succ)) φ →
      IS12Proof Γ (.allSharp t φ)
  | pind {ctx : Nat} {Γ : List (BussForm ctx)} (φ : BussForm (ctx + 1)) (t : PV1Term false ctx) :
      IsSigma1b φ = true →
      IS12Proof Γ (φ.subst (substOne zeroTerm)) →
      IS12Proof (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ)) φ →
      IS12Proof Γ (φ.subst (substOne t))

private theorem allSigma1b_nil {ctx : Nat} : AllSigma1b ([] : List (BussForm ctx)) :=
  fun _ h => nomatch h

private theorem allSigma1b_singleton {ctx : Nat} {φ : BussForm ctx} (h : IsSigma1b φ = true) :
    AllSigma1b [φ] := fun _ hm => (List.mem_singleton.mp hm) ▸ h

/-- Every intuitionistic `IS¹₂` derivation embeds directly into classical `S¹₂` (`IS12Proof Γ C → S12Proof Γ [C]`). -/
theorem is12_to_s12 {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx}
    (π : IS12Proof Γ C) : S12Proof Γ [C] := by
  induction π with
  | ax h1 h2 => exact .ax h1 List.mem_cons_self h2
  | basicAx hax => exact .basicAx hax List.mem_cons_self
  | botL h => exact .botL h
  | topR => exact .topR List.mem_cons_self
  | weaken hΓ hC _ ih => exact .weaken hΓ (fun _ h => h) (allSigma1b_singleton hC) ih
  | eqRefl t => exact .eqRefl t List.mem_cons_self
  | eqSubst t₁ t₂ φ hφ => exact .eqSubst t₁ t₂ φ hφ
  | negL h0 _ _ ih =>
      exact .negL h0 (.weaken (fun _ h => h) (fun δ hδ => by
        obtain rfl := List.mem_singleton.mp hδ; exact List.mem_cons_self)
        (allSigma1b_singleton (isSigma1b_of_isSigma0b h0)) ih)
  | negR h0 _ ih =>
      exact .negR h0 (.cut .bot rfl ih (.botL List.mem_cons_self))
  | conjL _ ih => exact .conjL ih
  | conjR _ _ ih1 ih2 => exact .conjR allSigma1b_nil ih1 ih2
  | disjL h1 h2 _ _ ih1 ih2 => exact .disjL h1 h2 ih1 ih2
  | disjR1 h1 _ ih =>
      exact .disjR (.weaken (fun _ h => h) (fun δ hδ => by
        obtain rfl := List.mem_singleton.mp hδ; exact List.mem_cons_self)
        (allSigma1b_singleton h1) ih)
  | disjR2 h2 _ ih =>
      exact .disjR (.weaken (fun _ h => h) (fun δ hδ => by
        obtain rfl := List.mem_singleton.mp hδ
        exact List.mem_cons_of_mem _ List.mem_cons_self)
        (allSigma1b_singleton h2) ih)
  | implL h0 hC _ _ ih1 ih2 =>
      exact .implL h0 (.weaken (fun _ h => h) (fun δ hδ => by
        obtain rfl := List.mem_singleton.mp hδ; exact List.mem_cons_self)
        (allSigma1b_singleton (isSigma1b_of_isSigma0b h0)) ih1) ih2
  | implR h0 _ ih => exact .implR h0 ih
  | cut A hA hC _ _ ih1 ih2 =>
      exact .cut A hA (.weaken (fun _ h => h) (fun δ hδ => by
        obtain rfl := List.mem_singleton.mp hδ; exact List.mem_cons_self)
        (allSigma1b_singleton hA) ih1) ih2
  | exBL _ ih => exact .exBL (by simpa only [List.map_cons, List.map_nil] using ih)
  | exBR u _ _ ih1 ih2 => exact .exBR u allSigma1b_nil ih1 ih2
  | exSharpL _ ih => exact .exSharpL (by simpa only [List.map_cons, List.map_nil] using ih)
  | exSharpR u _ _ ih1 ih2 => exact .exSharpR u allSigma1b_nil ih1 ih2
  | allSharpL u hC _ _ ih1 ih2 =>
      exact .allSharpL u (allSigma1b_singleton hC) (.weaken (fun _ h => h) (fun δ hδ => by
        obtain rfl := List.mem_singleton.mp hδ; exact List.mem_cons_self)
        (allSigma1b_singleton rfl) ih1) ih2
  | allSharpR hφ _ ih =>
      exact .allSharpR hφ allSigma1b_nil (by simpa only [List.map_nil] using ih)
  | pind φ t hφ _ _ ih1 ih2 =>
      exact .pind φ t hφ allSigma1b_nil ih1 (by simpa only [List.map_nil] using ih2)

private theorem map_ofPV1QF_rename_succ {ctx : Nat} (l : List (PV1QFFormula false ctx)) :
    List.map (ofPV1QF ∘ PV1QFFormula.rename Fin.succ) l =
      List.map (BussForm.rename Fin.succ) (List.map ofPV1QF l) := by
  rw [List.map_map]; apply List.map_congr_left; intro q _; exact ofPV1QF_rename Fin.succ q

private theorem allSigma1b_map_ofPV1QF {ctx : Nat} (l : List (PV1QFFormula false ctx)) :
    AllSigma1b (l.map ofPV1QF) := fun _ hφ => by
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hφ
  exact isSigma1b_of_isSigma0b (isSigma0b_ofPV1QF q)

/-- Every quantifier-free `PV₁` + `PIND` derivation (`PV1SeqProof false Γ Δ .bot` from
`PNP.PV1BoundedArithmetic`) embeds syntactically into `S12Proof`. -/
theorem pv1_qf_embeds_into_s12 {ctx : Nat}
    {Γ Δ : List (PV1QFFormula false ctx)}
    (π : PV1SeqProof false Γ Δ .bot) :
    S12Proof (Γ.map ofPV1QF) (Δ.map ofPV1QF) := by
  generalize ht : (PV1QFFormula.bot : PV1QFFormula false (ctx + 1)) = tgt at π
  induction π with
  | ax h1 h2 =>
      exact .ax (List.mem_map_of_mem h1) (List.mem_map_of_mem h2)
        (isSigma1b_of_isSigma0b (isSigma0b_ofPV1QF _))
  | eqAx hax => exact .basicAx (.pv1Eq hax) List.mem_cons_self
  | botL h => exact .botL (by simpa [ofPV1QF] using List.mem_map_of_mem (f := ofPV1QF) h)
  | topR h => exact .topR (by simpa [ofPV1QF] using List.mem_map_of_mem (f := ofPV1QF) h)
  | negL _ ih =>
      simp only [List.map_cons, ofPV1QF] at ih ⊢
      exact .negL (isSigma0b_ofPV1QF _) (ih ht)
  | negR _ ih =>
      simp only [List.map_cons, ofPV1QF] at ih ⊢
      exact .negR (isSigma0b_ofPV1QF _) (ih ht)
  | conjL _ ih =>
      simp only [List.map_cons, ofPV1QF] at ih ⊢
      exact .conjL (ih ht)
  | conjR _ _ ih1 ih2 =>
      simp only [List.map_cons, ofPV1QF] at ih1 ih2 ⊢
      exact .conjR (allSigma1b_map_ofPV1QF _) (ih1 ht) (ih2 ht)
  | disjL _ _ ih1 ih2 =>
      simp only [List.map_cons, ofPV1QF] at ih1 ih2 ⊢
      exact .disjL (isSigma1b_of_isSigma0b (isSigma0b_ofPV1QF _))
        (isSigma1b_of_isSigma0b (isSigma0b_ofPV1QF _)) (ih1 ht) (ih2 ht)
  | disjR _ ih =>
      simp only [List.map_cons, ofPV1QF] at ih ⊢
      exact .disjR (ih ht)
  | implL _ _ ih1 ih2 =>
      simp only [List.map_cons, ofPV1QF] at ih1 ih2 ⊢
      exact .implL (isSigma0b_ofPV1QF _) (ih1 ht) (ih2 ht)
  | implR _ ih =>
      simp only [List.map_cons, ofPV1QF] at ih ⊢
      exact .implR (isSigma0b_ofPV1QF _) (ih ht)
  | cut A _ _ ih1 ih2 =>
      simp only [List.map_cons] at ih1 ih2
      exact .cut (ofPV1QF A) (isSigma1b_of_isSigma0b (isSigma0b_ofPV1QF A)) (ih1 ht) (ih2 ht)
  | eqRefl t =>
      simp only [List.map_cons, ofPV1QF]
      exact .eqRefl t List.mem_cons_self
  | eqSubst t₁ t₂ φ =>
      simpa only [List.map_cons, ofPV1QF, ofPV1QF_subst] using
        S12Proof.eqSubst t₁ t₂ (ofPV1QF φ) (isSigma1b_of_isSigma0b (isSigma0b_ofPV1QF φ))
  | weaken hΓ hΔ _ ih =>
      exact .weaken
        (fun γ hγ => let ⟨q, hq, heq⟩ := List.mem_map.mp hγ; heq ▸ List.mem_map_of_mem (hΓ q hq))
        (fun δ hδ => let ⟨q, hq, heq⟩ := List.mem_map.mp hδ; heq ▸ List.mem_map_of_mem (hΔ q hq))
        (allSigma1b_map_ofPV1QF _) (ih ht)
  | exR t _ ih =>
      subst ht
      have h := ih rfl
      simp only [List.map_cons, PV1QFFormula.subst, ofPV1QF] at h
      exact .cut .bot rfl h (.botL List.mem_cons_self)
  | pind φ t _ _ ih1 ih2 =>
      have hsub0 : ofPV1QF (φ.subst (substOne zeroTerm)) = (ofPV1QF φ).subst (substOne zeroTerm) :=
        ofPV1QF_subst _ φ
      have hsubt : ofPV1QF (φ.subst (substOne t)) = (ofPV1QF φ).subst (substOne t) :=
        ofPV1QF_subst _ φ
      have hsubh : ofPV1QF (φ.subst (substZeroInPlace (halfTerm (.var 0)))) =
          (ofPV1QF φ).subst (substZeroInPlace (halfTerm (.var 0))) := ofPV1QF_subst _ φ
      have h1 := ih1 ht
      have h2 := ih2 (by subst ht; rfl)
      simp only [List.map_cons, hsub0] at h1
      simp only [List.map_cons, hsubh, List.map_map] at h2
      rw [map_ofPV1QF_rename_succ, map_ofPV1QF_rename_succ] at h2
      simpa only [List.map_cons, hsubt] using
        S12Proof.pind (ofPV1QF φ) t (isSigma1b_of_isSigma0b (isSigma0b_ofPV1QF φ))
          (allSigma1b_map_ofPV1QF _) h1 h2

/-! ## Section 3: Buss's `Σ₁ᵇ` Witnessing Translation and Main Witnessing Theorems -/

/-! ### Boolean Combinators, Fixed-Width Sequence Construction, and `Σ₀ᵇ` Deciders in `PV₁` -/

/-- Conditional combinator `iteFn c t e`: evaluates to `t` when `c ≠ 0` and `e` when `c = 0`. -/
def iteFn {k : Nat} (c t e : PV1Func false k) : PV1Func false k :=
  .comp .cond (vec3 c t e)

/-- Boolean negation combinator in `PV₁` (`0 ↔ 1`). -/
def notBoolFn {k : Nat} (f : PV1Func false k) : PV1Func false k :=
  iteFn f (.zero k) (onePV1 k)

/-- Boolean conjunction combinator in `PV₁`. -/
def andBoolFn {k : Nat} (f g : PV1Func false k) : PV1Func false k :=
  iteFn f g (.zero k)

/-- Boolean disjunction combinator in `PV₁`. -/
def orBoolFn {k : Nat} (f g : PV1Func false k) : PV1Func false k :=
  iteFn f (onePV1 k) g

/-- Pointwise minimum `min f g` in `PV₁`. -/
def minFn {k : Nat} (f g : PV1Func false k) : PV1Func false k :=
  iteFn (.comp .leB (vec2 f g)) f g

/-- Evaluation of `iteFn c t e`. -/
@[simp] theorem evalPV1Pure_iteFn {k : Nat} (c t e : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (iteFn c t e) xs =
      if evalPV1Pure c xs = 0 then evalPV1Pure e xs else evalPV1Pure t xs := rfl

/-- Evaluation of `minFn f g`. -/
@[simp] theorem evalPV1Pure_minFn {k : Nat} (f g : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (minFn f g) xs = min (evalPV1Pure f xs) (evalPV1Pure g xs) := by
  simp only [minFn, evalPV1Pure_iteFn, evalPV1Pure_comp, evalPV1Pure_leB, vec2_zero, vec2_one]
  rcases Decidable.em (evalPV1Pure f xs ≤ evalPV1Pure g xs) with h | h
  · simp [h, Nat.min_eq_left h]
  · simp [h, Nat.min_eq_right (by omega : evalPV1Pure g xs ≤ evalPV1Pure f xs)]

/-- Evaluation of `notBoolFn f` on a `0/1`-valued `PV₁` predicate. -/
theorem evalPV1Pure_notBoolFn {k : Nat} (f : PV1Func false k) (xs : Fin k → Nat)
    (b : Bool) (hb : evalPV1Pure f xs = if b then 1 else 0) :
    evalPV1Pure (notBoolFn f) xs = if !b then 1 else 0 := by
  simp only [notBoolFn, evalPV1Pure_iteFn, evalPV1Pure_zero, evalPV1Pure_onePV1, hb]
  cases b <;> rfl

/-- Evaluation of `andBoolFn f g` on `0/1`-valued `PV₁` predicates. -/
theorem evalPV1Pure_andBoolFn {k : Nat} (f g : PV1Func false k) (xs : Fin k → Nat)
    (b₁ b₂ : Bool) (h₁ : evalPV1Pure f xs = if b₁ then 1 else 0)
    (h₂ : evalPV1Pure g xs = if b₂ then 1 else 0) :
    evalPV1Pure (andBoolFn f g) xs = if (b₁ && b₂) then 1 else 0 := by
  simp only [andBoolFn, evalPV1Pure_iteFn, evalPV1Pure_zero, h₁, h₂]
  cases b₁ <;> cases b₂ <;> rfl

/-- Evaluation of `orBoolFn f g` on `0/1`-valued `PV₁` predicates. -/
theorem evalPV1Pure_orBoolFn {k : Nat} (f g : PV1Func false k) (xs : Fin k → Nat)
    (b₁ b₂ : Bool) (h₁ : evalPV1Pure f xs = if b₁ then 1 else 0)
    (h₂ : evalPV1Pure g xs = if b₂ then 1 else 0) :
    evalPV1Pure (orBoolFn f g) xs = if (b₁ || b₂) then 1 else 0 := by
  simp only [orBoolFn, evalPV1Pure_iteFn, evalPV1Pure_onePV1, h₁, h₂]
  cases b₁ <;> cases b₂ <;> rfl

/-- Evaluation of `.comp f (Fin.cases g0 gs)`. -/
theorem evalPV1Pure_comp_cons {m k : Nat} (f : PV1Func false (m + 1))
    (g0 : PV1Func false k) (gs : Fin m → PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (.comp f (Fin.cases g0 gs)) xs =
      evalPV1Pure f (consEnv (evalPV1Pure g0 xs) (fun i => evalPV1Pure (gs i) xs)) := by
  rw [evalPV1Pure_comp]
  congr 1; funext j
  cases j using Fin.cases <;> rfl

/-- Evaluation of `.comp f (fun j => Fin.cases g0 gs j)` (eta-expanded form). -/
theorem evalPV1Pure_comp_cons' {m k : Nat} (f : PV1Func false (m + 1))
    (g0 : PV1Func false k) (gs : Fin m → PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (.comp f (fun j => Fin.cases g0 gs j)) xs =
      evalPV1Pure f (consEnv (evalPV1Pure g0 xs) (fun i => evalPV1Pure (gs i) xs)) :=
  evalPV1Pure_comp_cons f g0 gs xs

/-- Evaluation of `.comp f (Fin.cases g0 (fun i => .proj i))` prepending `g0 xs` to `xs`. -/
theorem evalPV1Pure_comp_cons_proj {k : Nat} (f : PV1Func false (k + 1))
    (g0 : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (.comp f (fun j => Fin.cases g0 (fun i => .proj i) j)) xs =
      evalPV1Pure f (consEnv (evalPV1Pure g0 xs) xs) :=
  evalPV1Pure_comp_cons f g0 (fun i => .proj i) xs

/-- Evaluation of `.comp f (Fin.cases g0 (fun i => .proj i.succ))` replacing head `w` with `g0 (consEnv w xs)`. -/
theorem evalPV1Pure_comp_cons_succ {k : Nat} (f : PV1Func false (k + 1))
    (g0 : PV1Func false (k + 1)) (w : Nat) (xs : Fin k → Nat) :
    evalPV1Pure (.comp f (fun j => Fin.cases g0 (fun i => .proj i.succ) j)) (consEnv w xs) =
      evalPV1Pure f (consEnv (evalPV1Pure g0 (consEnv w xs)) xs) :=
  evalPV1Pure_comp_cons f g0 (fun i => .proj i.succ) (consEnv w xs)

/-- Auxiliary `lrn` builder packing `[entryFn(0, xs), ..., entryFn(|cur|, xs)]` into a fixed-width
array of slot width `|widthMask xs|`. -/
def buildSeqArrLoop {k : Nat} (widthMask : PV1Func false k) (entryFn : PV1Func false (k + 1)) :
    PV1Func false (k + 1) :=
  let wmLift : PV1Func false (k + 2) := .comp widthMask (fun i => .proj i.succ.succ)
  let entryCur : PV1Func false (k + 2) :=
    .comp entryFn (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ))
  let step : PV1Func false (k + 2) := .comp padAppendPV1Func (vec3 wmLift (.proj 1) entryCur)
  let base : PV1Func false k :=
    .comp modPow2Func
      (vec2 (.comp entryFn (Fin.cases (.zero k) (fun i => .proj i)))
        (.comp bitLenFunc (fun _ => widthMask)))
  let arrPoly : PolyBound :=
    (PolyBound.id.add (PolyBound.const 1)).mul (lenPoly widthMask)
  .lrn base step step (polyBoundFunc (k + 1) arrPoly)

/-- Build a fixed-width `PV₁` sequence `pairNat (pairNat widthMask lenTerm) arr` whose entry `y`
for every `0 ≤ y ≤ |lenTerm xs|` equals `entryFn(y, xs)` whenever every entry fits in
`|widthMask xs|` bits. -/
def buildSeqPV1Func {k : Nat} (lenTerm widthMask : PV1Func false k)
    (entryFn : PV1Func false (k + 1)) : PV1Func false k :=
  let arr := .comp (buildSeqArrLoop widthMask entryFn) (Fin.cases lenTerm (fun i => .proj i))
  pairFn (pairFn widthMask lenTerm) arr

private theorem evalPV1Pure_buildSeqArrLoop_spec {k : Nat}
    (widthMask : PV1Func false k) (entryFn : PV1Func false (k + 1)) (xs : Fin k → Nat) :
    ∀ cur : Nat,
      let wm := evalPV1Pure widthMask xs
      let B := bitLen wm
      let arr := evalPV1Pure (buildSeqArrLoop widthMask entryFn) (consEnv cur xs)
      bitLen arr ≤ (bitLen cur + 1) * B ∧
      (∀ y : Nat, y ≤ bitLen cur →
        bitLen (evalPV1Pure entryFn (consEnv y xs)) ≤ B →
        (arr / 2 ^ ((bitLen cur - y) * B)) % 2 ^ B = evalPV1Pure entryFn (consEnv y xs)) := by
  intro cur
  dsimp only
  set wm := evalPV1Pure widthMask xs
  set B := bitLen wm
  have hwm_bl : B ≤ (lenPoly widthMask).eval (maxBitLen xs) := pv1_poly_bitLen widthMask xs
  have hloop_eq : ∀ c : Nat,
      evalPV1Pure (buildSeqArrLoop widthMask entryFn) (consEnv c xs) =
        evalLRN (evalPV1Pure entryFn (consEnv 0 xs) % 2 ^ B)
          (fun m p => padAppendNat wm p (evalPV1Pure entryFn (consEnv (bitLen m) xs)))
          (fun m p => padAppendNat wm p (evalPV1Pure entryFn (consEnv (bitLen m) xs)))
          (fun m => evalPV1Pure (polyBoundFunc (k + 1)
            ((PolyBound.id.add (PolyBound.const 1)).mul (lenPoly widthMask))) (consEnv m xs)) c := by
    intro c
    rw [buildSeqArrLoop, evalPV1Pure_lrn]
    have h0 : consEnv c xs 0 = c := rfl
    have ht : tailEnv (consEnv c xs) = xs := tailEnv_consEnv c xs
    rw [h0, ht]
    have hbase : evalPV1Pure (.comp modPow2Func
        (vec2 (.comp entryFn (Fin.cases (.zero k) (fun i => .proj i)))
          (.comp bitLenFunc (fun _ => widthMask)))) xs =
        evalPV1Pure entryFn (consEnv 0 xs) % 2 ^ B := by
      simp only [evalPV1Pure_comp, evalPV1Pure_modPow2Func, evalPV1Pure_bitLenFunc,
        vec2_zero, vec2_one]
      have harg : (fun j : Fin (k + 1) => evalPV1Pure (Fin.cases (.zero k) (fun i => .proj i) j) xs) =
          consEnv 0 xs := by funext j; cases j using Fin.cases <;> rfl
      rw [harg]
    have hstep : ∀ m p : Nat,
        evalPV1Pure (.comp padAppendPV1Func
          (vec3 (.comp widthMask (fun i => .proj i.succ.succ)) (.proj 1)
            (.comp entryFn (Fin.cases (.comp bitLenFunc (fun _ => .proj 0))
              (fun i => .proj i.succ.succ)))))
          (consEnv m (consEnv p xs)) =
        padAppendNat wm p (evalPV1Pure entryFn (consEnv (bitLen m) xs)) := by
      intro m p
      simp only [evalPV1Pure_comp, evalPV1Pure_padAppendPV1Func, vec3_zero, vec3_one, vec3_two]
      have h1 : (fun i : Fin k => evalPV1Pure (PV1Func.proj i.succ.succ) (consEnv m (consEnv p xs))) = xs :=
        rfl
      have h2 : (fun j : Fin (k + 1) => evalPV1Pure
          (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ) j)
          (consEnv m (consEnv p xs))) = consEnv (bitLen m) xs := by
        funext j; cases j using Fin.cases with
        | zero => simp [evalPV1Pure_comp, evalPV1Pure_bitLenFunc, evalPV1Pure_proj, consEnv]
        | succ i => rfl
      rw [h1, h2]; rfl
    rw [hbase]
    congr 1 <;> (funext m p; exact hstep m p)
  rw [hloop_eq cur]
  induction cur using Nat.strongRecOn with
  | ind c ih =>
      cases c with
      | zero =>
          rw [evalLRN, bitLen_zero, Nat.zero_add, Nat.one_mul]
          refine ⟨bitLen_le_iff_lt_two_pow.mpr (Nat.mod_lt _ (Nat.two_pow_pos B)), ?_⟩
          intro y hy hfit
          have hy0 : y = 0 := by omega
          subst hy0
          simp only [Nat.sub_zero, Nat.zero_mul, Nat.pow_zero, Nat.div_one]
          have hlt : evalPV1Pure entryFn (consEnv 0 xs) < 2 ^ B :=
            bitLen_le_iff_lt_two_pow.mp hfit
          rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
      | succ m =>
          have hih := ih ((m + 1) / 2) (by omega)
          have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
          set prev := evalLRN (evalPV1Pure entryFn (consEnv 0 xs) % 2 ^ B)
            (fun m p => padAppendNat wm p (evalPV1Pure entryFn (consEnv (bitLen m) xs)))
            (fun m p => padAppendNat wm p (evalPV1Pure entryFn (consEnv (bitLen m) xs)))
            (fun m => evalPV1Pure (polyBoundFunc (k + 1)
              ((PolyBound.id.add (PolyBound.const 1)).mul (lenPoly widthMask))) (consEnv m xs))
            ((m + 1) / 2)
          have hnext_bl :
              bitLen (padAppendNat wm prev (evalPV1Pure entryFn (consEnv (bitLen (m + 1)) xs))) ≤
                (bitLen (m + 1) + 1) * B := by
            have h1 : bitLen (padAppendNat wm prev (evalPV1Pure entryFn (consEnv (bitLen (m + 1)) xs))) ≤
                bitLen prev + B := bitLen_padAppendNat_le wm prev _
            have h2 := hih.1
            have hmul : (bitLen (m + 1) + 1) * B = (bitLen ((m + 1) / 2) + 1) * B + B := by
              rw [hbit, Nat.add_mul, Nat.one_mul]
            omega
          have hbd_le :
              padAppendNat wm prev (evalPV1Pure entryFn (consEnv (bitLen (m + 1)) xs)) ≤
                evalPV1Pure (polyBoundFunc (k + 1)
                  ((PolyBound.id.add (PolyBound.const 1)).mul (lenPoly widthMask)))
                  (consEnv (m + 1) xs) := by
            apply le_evalPV1_polyBoundFunc_of_bitLen
            rw [PolyBound.eval_mul]
            have hm1 : bitLen (m + 1) ≤ maxBitLen (consEnv (m + 1) xs) := by
              rw [maxBitLen_consEnv]; exact Nat.le_max_left _ _
            have hm2 : maxBitLen xs ≤ maxBitLen (consEnv (m + 1) xs) := by
              rw [maxBitLen_consEnv]; exact Nat.le_max_right _ _
            have hleft : bitLen (m + 1) + 1 ≤
                (PolyBound.id.add (PolyBound.const 1)).eval (maxBitLen (consEnv (m + 1) xs)) := by
              have hadd := PolyBound.le_eval_add PolyBound.id (PolyBound.const 1)
                (maxBitLen (consEnv (m + 1) xs))
              simp only [PolyBound.eval_id, PolyBound.eval_const] at hadd
              omega
            have hright : B ≤ (lenPoly widthMask).eval (maxBitLen (consEnv (m + 1) xs)) :=
              Nat.le_trans hwm_bl (PolyBound.eval_mono _ hm2)
            exact Nat.le_trans hnext_bl (Nat.mul_le_mul hleft hright)
          rw [evalLRN]
          simp only [ite_self]
          change bitLen (min (padAppendNat wm prev (evalPV1Pure entryFn (consEnv (bitLen (m + 1)) xs))) _) ≤ _ ∧
            ∀ y, y ≤ bitLen (m + 1) →
              bitLen (evalPV1Pure entryFn (consEnv y xs)) ≤ B →
              min (padAppendNat wm prev (evalPV1Pure entryFn (consEnv (bitLen (m + 1)) xs))) _ /
                2 ^ ((bitLen (m + 1) - y) * B) % 2 ^ B = evalPV1Pure entryFn (consEnv y xs)
          rw [Nat.min_eq_left hbd_le]
          refine ⟨hnext_bl, ?_⟩
          intro y hy hfit
          rcases Decidable.em (y = bitLen (m + 1)) with hyeq | hyeq
          · subst hyeq
            simp only [Nat.sub_self, Nat.zero_mul, Nat.pow_zero, Nat.div_one]
            exact (seqGetNat_padAppend_step wm prev _ hfit).1
          · have hylt : y ≤ bitLen ((m + 1) / 2) := by omega
            have hsub : bitLen (m + 1) - y = (bitLen ((m + 1) / 2) - y) + 1 := by omega
            rw [hsub, Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm _ (2 ^ B),
              ← Nat.div_div_eq_div_mul]
            have hdiv : padAppendNat wm prev
                (evalPV1Pure entryFn (consEnv (bitLen (m + 1)) xs)) / 2 ^ B = prev := by
              unfold padAppendNat; dsimp only
              have hmodlt := Nat.mod_lt (evalPV1Pure entryFn (consEnv (bitLen (m + 1)) xs))
                (Nat.two_pow_pos B)
              rw [Nat.mul_comm prev (2 ^ B), Nat.mul_add_div (Nat.two_pow_pos B),
                Nat.div_eq_of_lt hmodlt, Nat.add_zero]
            rw [hdiv]
            exact hih.2 y hylt hfit

/-- Indexing into `buildSeqPV1Func lenTerm widthMask entryFn` recovers `entryFn (y, xs)` for every
`y ≤ bitLen (lenTerm xs)` whenever `bitLen (entryFn (y, xs)) ≤ bitLen (widthMask xs)`. -/
theorem seqGetNat_buildSeqPV1Func {k : Nat} (lenTerm widthMask : PV1Func false k)
    (entryFn : PV1Func false (k + 1)) (xs : Fin k → Nat) (y : Nat)
    (hy : y ≤ bitLen (evalPV1Pure lenTerm xs))
    (hfit : bitLen (evalPV1Pure entryFn (consEnv y xs)) ≤ bitLen (evalPV1Pure widthMask xs)) :
    seqGetNat (evalPV1Pure (buildSeqPV1Func lenTerm widthMask entryFn) xs) y =
      evalPV1Pure entryFn (consEnv y xs) := by
  simp only [buildSeqPV1Func, evalPV1Pure_pairFn, seqGetNat, fstNat_pairNat, sndNat_pairNat]
  have harg : evalPV1Pure (.comp (buildSeqArrLoop widthMask entryFn)
      (Fin.cases lenTerm (fun i => .proj i))) xs =
      evalPV1Pure (buildSeqArrLoop widthMask entryFn) (consEnv (evalPV1Pure lenTerm xs) xs) := by
    rw [evalPV1Pure_comp_cons]; rfl
  rw [harg]
  exact (evalPV1Pure_buildSeqArrLoop_spec widthMask entryFn xs (evalPV1Pure lenTerm xs)).2 y hy hfit

/-- Explicit bit-length bound for `buildSeqPV1Func` in terms of `widthMask` and `lenTerm` alone
(independent of the internal structure of `entryFn`). -/
theorem bitLen_buildSeqPV1Func_le {k : Nat} (lenTerm widthMask : PV1Func false k)
    (entryFn : PV1Func false (k + 1)) (xs : Fin k → Nat) :
    let B := bitLen (evalPV1Pure widthMask xs)
    let L := bitLen (evalPV1Pure lenTerm xs)
    bitLen (evalPV1Pure (buildSeqPV1Func lenTerm widthMask entryFn) xs) ≤
      2 * max (2 * max B L + 1) ((L + 1) * B) + 1 := by
  simp only [buildSeqPV1Func, evalPV1Pure_pairFn, bitLen_pairNat_eq_max]
  have harg : evalPV1Pure (.comp (buildSeqArrLoop widthMask entryFn)
      (Fin.cases lenTerm (fun i => .proj i))) xs =
      evalPV1Pure (buildSeqArrLoop widthMask entryFn) (consEnv (evalPV1Pure lenTerm xs) xs) := by
    rw [evalPV1Pure_comp_cons]; rfl
  rw [harg]
  have harr := (evalPV1Pure_buildSeqArrLoop_spec widthMask entryFn xs (evalPV1Pure lenTerm xs)).1
  omega

/-- Compile any sharply bounded (`Σ₀ᵇ`) formula `φ` into a `0/1`-valued Cobham `PV₁` decider. -/
def sigma0bFunc : ∀ {ctx : Nat}, BussForm ctx → PV1Func false ctx
  | ctx, .bot => .zero ctx
  | ctx, .top => onePV1 ctx
  | _, .eq t₁ t₂ => .comp .eqB (vec2 t₁.toFunc t₂.toFunc)
  | _, .le t₁ t₂ => .comp .leB (vec2 t₁.toFunc t₂.toFunc)
  | _, .neg φ => notBoolFn (sigma0bFunc φ)
  | _, .conj φ ψ => andBoolFn (sigma0bFunc φ) (sigma0bFunc ψ)
  | _, .disj φ ψ => orBoolFn (sigma0bFunc φ) (sigma0bFunc ψ)
  | _, .impl φ ψ => orBoolFn (notBoolFn (sigma0bFunc φ)) (sigma0bFunc ψ)
  | ctx, .exSharp t φ =>
      let f := sigma0bFunc φ
      let base := .comp f (Fin.cases (.zero ctx) (fun i => .proj i))
      let step := orBoolFn (.proj 1)
        (.comp f (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ)))
      .comp (.lrn base step step (onePV1 (ctx + 1))) (Fin.cases t.toFunc (fun i => .proj i))
  | ctx, .allSharp t φ =>
      let f := sigma0bFunc φ
      let base := .comp f (Fin.cases (.zero ctx) (fun i => .proj i))
      let step := andBoolFn (.proj 1)
        (.comp f (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ)))
      .comp (.lrn base step step (onePV1 (ctx + 1))) (Fin.cases t.toFunc (fun i => .proj i))
  | ctx, .exB _ _ | ctx, .allB _ _ => .zero ctx

private theorem list_range_any_succ (n : Nat) (p : Nat → Bool) :
    (List.range (n + 1)).any p = ((List.range n).any p || p n) := by
  rw [List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false]

private theorem list_range_all_succ (n : Nat) (p : Nat → Bool) :
    (List.range (n + 1)).all p = ((List.range n).all p && p n) := by
  rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]

/-- `sigma0bFunc φ` computes `if evalSigma0b ρ φ then 1 else 0` for every `Σ₀ᵇ` formula `φ`. -/
theorem evalPV1Pure_sigma0bFunc {ctx : Nat} (φ : BussForm ctx) :
    IsSigma0b φ = true → ∀ ρ : Fin ctx → Nat,
      evalPV1Pure (sigma0bFunc φ) ρ = if evalSigma0b ρ φ then 1 else 0 := by
  induction φ with
  | bot => intro _ _; rfl
  | top => intro _ _; rfl
  | eq t₁ t₂ =>
      intro _ ρ
      simp only [sigma0bFunc, evalPV1Pure_comp, evalPV1Pure_eqB, vec2_zero, vec2_one,
        evalPV1Pure_termToFunc, evalSigma0b]
      rcases Decidable.em (evalTermPure ρ t₁ = evalTermPure ρ t₂) with h | h <;> simp [h]
  | le t₁ t₂ =>
      intro _ ρ
      simp only [sigma0bFunc, evalPV1Pure_comp, evalPV1Pure_leB, vec2_zero, vec2_one,
        evalPV1Pure_termToFunc, evalSigma0b]
      rcases Decidable.em (evalTermPure ρ t₁ ≤ evalTermPure ρ t₂) with h | h <;> simp [h]
  | neg φ ih =>
      intro h0 ρ
      exact evalPV1Pure_notBoolFn _ ρ _ (ih h0 ρ)
  | conj φ ψ ih1 ih2 =>
      intro h0 ρ
      simp only [IsSigma0b, Bool.and_eq_true] at h0
      exact evalPV1Pure_andBoolFn _ _ ρ _ _ (ih1 h0.1 ρ) (ih2 h0.2 ρ)
  | disj φ ψ ih1 ih2 =>
      intro h0 ρ
      simp only [IsSigma0b, Bool.and_eq_true] at h0
      exact evalPV1Pure_orBoolFn _ _ ρ _ _ (ih1 h0.1 ρ) (ih2 h0.2 ρ)
  | impl φ ψ ih1 ih2 =>
      intro h0 ρ
      simp only [IsSigma0b, Bool.and_eq_true] at h0
      exact evalPV1Pure_orBoolFn _ _ ρ _ _
        (evalPV1Pure_notBoolFn _ ρ _ (ih1 h0.1 ρ)) (ih2 h0.2 ρ)
  | exSharp t φ ih =>
      intro h0 ρ
      rw [sigma0bFunc, evalPV1Pure_comp_cons_proj, evalPV1Pure_termToFunc, evalPV1Pure_lrn,
        consEnv_zero, tailEnv_consEnv, evalSigma0b]
      have hgen : ∀ cur : Nat,
          evalLRN (evalPV1Pure (.comp (sigma0bFunc φ) (Fin.cases (.zero _) (fun i => .proj i))) ρ)
            (fun c p => evalPV1Pure (orBoolFn (.proj 1) (.comp (sigma0bFunc φ)
              (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ))))
              (consEnv c (consEnv p ρ)))
            (fun c p => evalPV1Pure (orBoolFn (.proj 1) (.comp (sigma0bFunc φ)
              (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ))))
              (consEnv c (consEnv p ρ)))
            (fun c => evalPV1Pure (onePV1 _) (consEnv c ρ)) cur =
            if (List.range (bitLen cur + 1)).any (fun y => evalSigma0b (consEnv y ρ) φ)
            then 1 else 0 := by
        intro cur
        induction cur using Nat.strongRecOn with
        | ind c ihc =>
            cases c with
            | zero =>
                rw [evalLRN, bitLen_zero, Nat.zero_add, evalPV1Pure_comp_cons]
                have harg : consEnv (evalPV1Pure (.zero _) ρ) (fun i => evalPV1Pure (.proj i) ρ) =
                    consEnv 0 ρ := rfl
                rw [harg, ih h0 (consEnv 0 ρ)]
                simp only [List.range_one, List.any_cons, List.any_nil, Bool.or_false]
            | succ m =>
                have hprev := ihc ((m + 1) / 2) (by omega)
                have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
                set prev := evalLRN (evalPV1Pure (.comp (sigma0bFunc φ)
                    (Fin.cases (.zero _) (fun i => .proj i))) ρ)
                  (fun c p => evalPV1Pure (orBoolFn (.proj 1) (.comp (sigma0bFunc φ)
                    (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ))))
                    (consEnv c (consEnv p ρ)))
                  (fun c p => evalPV1Pure (orBoolFn (.proj 1) (.comp (sigma0bFunc φ)
                    (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ))))
                    (consEnv c (consEnv p ρ)))
                  (fun c => evalPV1Pure (onePV1 _) (consEnv c ρ)) ((m + 1) / 2)
                rw [evalLRN]; simp only [ite_self, evalPV1Pure_onePV1]
                have hstep : evalPV1Pure (orBoolFn (.proj 1) (.comp (sigma0bFunc φ)
                    (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ))))
                    (consEnv (m + 1) (consEnv prev ρ)) =
                    if ((List.range (bitLen ((m + 1) / 2) + 1)).any (fun y => evalSigma0b (consEnv y ρ) φ) ||
                        evalSigma0b (consEnv (bitLen (m + 1)) ρ) φ) then 1 else 0 := by
                  apply evalPV1Pure_orBoolFn
                  · exact hprev
                  · rw [evalPV1Pure_comp_cons']
                    have harg : consEnv (evalPV1Pure (.comp bitLenFunc (fun _ => .proj 0))
                        (consEnv (m + 1) (consEnv prev ρ)))
                        (fun i => evalPV1Pure (.proj i.succ.succ) (consEnv (m + 1) (consEnv prev ρ))) =
                        consEnv (bitLen (m + 1)) ρ := by
                      congr 1
                      simp [evalPV1Pure_comp, evalPV1Pure_bitLenFunc, evalPV1Pure_proj, consEnv]
                    rw [harg]; exact ih h0 _
                change Nat.min (evalPV1Pure (orBoolFn (.proj 1) (.comp (sigma0bFunc φ)
                    (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ))))
                    (consEnv (m + 1) (consEnv prev ρ))) 1 = _
                rw [hstep, hbit]
                conv_rhs => rw [list_range_any_succ]
                cases ((List.range (bitLen ((m + 1) / 2) + 1)).any (fun y => evalSigma0b (consEnv y ρ) φ) ||
                    evalSigma0b (consEnv (bitLen ((m + 1) / 2) + 1) ρ) φ) <;> rfl
      exact hgen (evalTermPure ρ t)
  | allSharp t φ ih =>
      intro h0 ρ
      rw [sigma0bFunc, evalPV1Pure_comp_cons_proj, evalPV1Pure_termToFunc, evalPV1Pure_lrn,
        consEnv_zero, tailEnv_consEnv, evalSigma0b]
      have hgen : ∀ cur : Nat,
          evalLRN (evalPV1Pure (.comp (sigma0bFunc φ) (Fin.cases (.zero _) (fun i => .proj i))) ρ)
            (fun c p => evalPV1Pure (andBoolFn (.proj 1) (.comp (sigma0bFunc φ)
              (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ))))
              (consEnv c (consEnv p ρ)))
            (fun c p => evalPV1Pure (andBoolFn (.proj 1) (.comp (sigma0bFunc φ)
              (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ))))
              (consEnv c (consEnv p ρ)))
            (fun c => evalPV1Pure (onePV1 _) (consEnv c ρ)) cur =
            if (List.range (bitLen cur + 1)).all (fun y => evalSigma0b (consEnv y ρ) φ)
            then 1 else 0 := by
        intro cur
        induction cur using Nat.strongRecOn with
        | ind c ihc =>
            cases c with
            | zero =>
                rw [evalLRN, bitLen_zero, Nat.zero_add, evalPV1Pure_comp_cons]
                have harg : consEnv (evalPV1Pure (.zero _) ρ) (fun i => evalPV1Pure (.proj i) ρ) =
                    consEnv 0 ρ := rfl
                rw [harg, ih h0 (consEnv 0 ρ)]
                simp only [List.range_one, List.all_cons, List.all_nil, Bool.and_true]
            | succ m =>
                have hprev := ihc ((m + 1) / 2) (by omega)
                have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
                set prev := evalLRN (evalPV1Pure (.comp (sigma0bFunc φ)
                    (Fin.cases (.zero _) (fun i => .proj i))) ρ)
                  (fun c p => evalPV1Pure (andBoolFn (.proj 1) (.comp (sigma0bFunc φ)
                    (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ))))
                    (consEnv c (consEnv p ρ)))
                  (fun c p => evalPV1Pure (andBoolFn (.proj 1) (.comp (sigma0bFunc φ)
                    (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ))))
                    (consEnv c (consEnv p ρ)))
                  (fun c => evalPV1Pure (onePV1 _) (consEnv c ρ)) ((m + 1) / 2)
                rw [evalLRN]; simp only [ite_self, evalPV1Pure_onePV1]
                have hstep : evalPV1Pure (andBoolFn (.proj 1) (.comp (sigma0bFunc φ)
                    (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ))))
                    (consEnv (m + 1) (consEnv prev ρ)) =
                    if ((List.range (bitLen ((m + 1) / 2) + 1)).all (fun y => evalSigma0b (consEnv y ρ) φ) &&
                        evalSigma0b (consEnv (bitLen (m + 1)) ρ) φ) then 1 else 0 := by
                  apply evalPV1Pure_andBoolFn
                  · exact hprev
                  · rw [evalPV1Pure_comp_cons']
                    have harg : consEnv (evalPV1Pure (.comp bitLenFunc (fun _ => .proj 0))
                        (consEnv (m + 1) (consEnv prev ρ)))
                        (fun i => evalPV1Pure (.proj i.succ.succ) (consEnv (m + 1) (consEnv prev ρ))) =
                        consEnv (bitLen (m + 1)) ρ := by
                      congr 1
                      simp [evalPV1Pure_comp, evalPV1Pure_bitLenFunc, evalPV1Pure_proj, consEnv]
                    rw [harg]; exact ih h0 _
                change Nat.min (evalPV1Pure (andBoolFn (.proj 1) (.comp (sigma0bFunc φ)
                    (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ))))
                    (consEnv (m + 1) (consEnv prev ρ))) 1 = _
                rw [hstep, hbit]
                conv_rhs => rw [list_range_all_succ]
                cases ((List.range (bitLen ((m + 1) / 2) + 1)).all (fun y => evalSigma0b (consEnv y ρ) φ) &&
                    evalSigma0b (consEnv (bitLen ((m + 1) / 2) + 1) ρ) φ) <;> rfl
      exact hgen (evalTermPure ρ t)
  | exB _ _ _ | allB _ _ _ => intro h0; cases h0

/-! ### Buss Witnessing Predicate `witnessBool`, `PV₁` Verifier, Synthesis, and Trimming -/

/-- Buss's (1986) witnessing relation `Witness_φ(w, ρ)` as a Boolean predicate:
`w` encodes concrete witnesses for every bounded and sharply bounded existential quantifier and
fixed-width witness sequences (`seqGetNat`) for every sharply bounded universal quantifier in `φ`. -/
def witnessBool : ∀ {ctx : Nat}, (Fin ctx → Nat) → Nat → BussForm ctx → Bool
  | _, _, _, .bot => false
  | _, _, _, .top => true
  | _, ρ, _, .eq t₁ t₂ => decide (evalTermPure ρ t₁ = evalTermPure ρ t₂)
  | _, ρ, _, .le t₁ t₂ => decide (evalTermPure ρ t₁ ≤ evalTermPure ρ t₂)
  | _, ρ, _, .neg φ => !(evalSigma0b ρ φ)
  | _, ρ, w, .conj φ ψ => witnessBool ρ (fstNat w) φ && witnessBool ρ (sndNat w) ψ
  | _, ρ, w, .disj φ ψ => witnessBool ρ (fstNat w) φ || witnessBool ρ (sndNat w) ψ
  | _, ρ, w, .impl φ ψ => !(evalSigma0b ρ φ) || witnessBool ρ w ψ
  | _, ρ, w, .exB t φ =>
      decide (fstNat w ≤ evalTermPure ρ t) && witnessBool (consEnv (fstNat w) ρ) (sndNat w) φ
  | _, ρ, w, .exSharp t φ =>
      decide (fstNat w ≤ bitLen (evalTermPure ρ t)) &&
        witnessBool (consEnv (fstNat w) ρ) (sndNat w) φ
  | _, ρ, w, .allSharp t φ =>
      (List.range (bitLen (evalTermPure ρ t) + 1)).all
        (fun y => witnessBool (consEnv y ρ) (seqGetNat w y) φ)
  | _, _, _, .allB _ _ => false

/-- Soundness of the Buss witnessing predicate: for every `Σ₁ᵇ` formula `φ`, if `w` witnesses `φ`
under `ρ`, then `Sat ρ φ` holds in the standard model. -/
theorem witnessBool_implies_sat {ctx : Nat} (ρ : Fin ctx → Nat) (w : Nat) {φ : BussForm ctx} :
    IsSigma1b φ = true → witnessBool ρ w φ = true → Sat ρ φ := by
  induction φ generalizing w with
  | bot => intro _ hw; cases hw
  | top => intro _ _; trivial
  | eq t₁ t₂ => intro _ hw; dsimp only [Sat]; exact of_decide_eq_true hw
  | le t₁ t₂ => intro _ hw; dsimp only [Sat]; exact of_decide_eq_true hw
  | neg φ _ =>
      intro h0 hw
      simp only [witnessBool, Bool.not_eq_true'] at hw
      intro hsat
      have ht := (evalSigma0b_iff_sat ρ h0).mpr hsat
      rw [hw] at ht; cases ht
  | conj φ ψ ih1 ih2 =>
      intro h1 hw
      simp only [IsSigma1b, Bool.and_eq_true] at h1
      simp only [witnessBool, Bool.and_eq_true] at hw
      exact ⟨ih1 ρ (fstNat w) h1.1 hw.1, ih2 ρ (sndNat w) h1.2 hw.2⟩
  | disj φ ψ ih1 ih2 =>
      intro h1 hw
      simp only [IsSigma1b, Bool.and_eq_true] at h1
      simp only [witnessBool, Bool.or_eq_true] at hw
      rcases hw with h | h
      · exact Or.inl (ih1 ρ (fstNat w) h1.1 h)
      · exact Or.inr (ih2 ρ (sndNat w) h1.2 h)
  | impl φ ψ _ ih2 =>
      intro h1 hw
      simp only [IsSigma1b, Bool.and_eq_true] at h1
      simp only [witnessBool, Bool.or_eq_true, Bool.not_eq_true'] at hw
      intro hsat
      rcases hw with hf | ht
      · have htrue := (evalSigma0b_iff_sat ρ h1.1).mpr hsat
        rw [hf] at htrue; cases htrue
      · exact ih2 ρ w h1.2 ht
  | exB t φ ih =>
      intro h1 hw
      simp only [witnessBool, Bool.and_eq_true, decide_eq_true_eq] at hw
      exact ⟨fstNat w, hw.1, ih (consEnv (fstNat w) ρ) (sndNat w) h1 hw.2⟩
  | exSharp t φ ih =>
      intro h1 hw
      simp only [witnessBool, Bool.and_eq_true, decide_eq_true_eq] at hw
      exact ⟨fstNat w, hw.1, ih (consEnv (fstNat w) ρ) (sndNat w) h1 hw.2⟩
  | allSharp t φ ih =>
      intro h1 hw
      simp only [witnessBool, List.all_eq_true, List.mem_range] at hw
      intro y hy
      exact ih (consEnv y ρ) (seqGetNat w y) h1 (hw y (by omega))
  | allB _ _ _ => intro h1; cases h1

/-- `witnessBool` commutes with variable renaming. -/
theorem witnessBool_rename : ∀ {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (ρ : Fin ctx₂ → Nat)
    (w : Nat) (φ : BussForm ctx₁),
    witnessBool ρ w (φ.rename r) = witnessBool (fun i => ρ (r i)) w φ
  | _, _, _, _, _, .bot | _, _, _, _, _, .top | _, _, _, _, _, .allB _ _ => rfl
  | _, _, r, ρ, _, .eq t₁ t₂ => by simp only [BussForm.rename, witnessBool, evalTermPure, evalTerm_rename]; rfl
  | _, _, r, ρ, _, .le t₁ t₂ => by simp only [BussForm.rename, witnessBool, evalTermPure, evalTerm_rename]; rfl
  | _, _, r, ρ, _, .neg φ => congrArg Bool.not (evalSigma0b_rename r ρ φ)
  | _, _, r, ρ, w, .conj φ ψ =>
      congrArg₂ Bool.and (witnessBool_rename r ρ (fstNat w) φ) (witnessBool_rename r ρ (sndNat w) ψ)
  | _, _, r, ρ, w, .disj φ ψ =>
      congrArg₂ Bool.or (witnessBool_rename r ρ (fstNat w) φ) (witnessBool_rename r ρ (sndNat w) ψ)
  | _, _, r, ρ, w, .impl φ ψ =>
      congrArg₂ (fun a c => !a || c) (evalSigma0b_rename r ρ φ) (witnessBool_rename r ρ w ψ)
  | _, _, r, ρ, w, .exB t φ => by
      simp only [BussForm.rename, witnessBool, evalTermPure, evalTerm_rename]
      rw [witnessBool_rename, consEnv_liftRen]; rfl
  | _, _, r, ρ, w, .exSharp t φ => by
      simp only [BussForm.rename, witnessBool, evalTermPure, evalTerm_rename]
      rw [witnessBool_rename, consEnv_liftRen]; rfl
  | _, _, r, ρ, w, .allSharp t φ => by
      simp only [BussForm.rename, witnessBool, evalTermPure, evalTerm_rename]
      congr 1; funext y
      rw [witnessBool_rename, consEnv_liftRen]

/-- `witnessBool` commutes with term substitution. -/
theorem witnessBool_subst : ∀ {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (ρ : Fin ctx₂ → Nat) (w : Nat) (φ : BussForm ctx₁),
    witnessBool ρ w (φ.subst σ) = witnessBool (fun i => evalTermPure ρ (σ i)) w φ
  | _, _, _, _, _, .bot | _, _, _, _, _, .top | _, _, _, _, _, .allB _ _ => rfl
  | _, _, σ, ρ, _, .eq t₁ t₂ => by simp only [BussForm.subst, witnessBool, evalTermPure, evalTerm_subst]; rfl
  | _, _, σ, ρ, _, .le t₁ t₂ => by simp only [BussForm.subst, witnessBool, evalTermPure, evalTerm_subst]; rfl
  | _, _, σ, ρ, _, .neg φ => congrArg Bool.not (evalSigma0b_subst σ ρ φ)
  | _, _, σ, ρ, w, .conj φ ψ =>
      congrArg₂ Bool.and (witnessBool_subst σ ρ (fstNat w) φ) (witnessBool_subst σ ρ (sndNat w) ψ)
  | _, _, σ, ρ, w, .disj φ ψ =>
      congrArg₂ Bool.or (witnessBool_subst σ ρ (fstNat w) φ) (witnessBool_subst σ ρ (sndNat w) ψ)
  | _, _, σ, ρ, w, .impl φ ψ =>
      congrArg₂ (fun a c => !a || c) (evalSigma0b_subst σ ρ φ) (witnessBool_subst σ ρ w ψ)
  | _, _, σ, ρ, w, .exB t φ => by
      simp only [BussForm.subst, witnessBool, evalTermPure, evalTerm_subst]
      rw [witnessBool_subst, consEnv_liftSubst]; rfl
  | _, _, σ, ρ, w, .exSharp t φ => by
      simp only [BussForm.subst, witnessBool, evalTermPure, evalTerm_subst]
      rw [witnessBool_subst, consEnv_liftSubst]; rfl
  | _, _, σ, ρ, w, .allSharp t φ => by
      simp only [BussForm.subst, witnessBool, evalTermPure, evalTerm_subst]
      congr 1; funext y
      rw [witnessBool_subst, consEnv_liftSubst]; rfl

/-- Compile `witnessBool ρ w φ` (with witness `w` at index `0` and `ρ` at `Fin.succ`) into a
`0/1`-valued Cobham `PV₁` verifier. -/
def witnessCheckFunc : ∀ {ctx : Nat}, BussForm ctx → PV1Func false (ctx + 1)
  | ctx, .bot => .zero (ctx + 1)
  | ctx, .top => onePV1 (ctx + 1)
  | _, .eq t₁ t₂ =>
      .comp .eqB (vec2 (.comp t₁.toFunc (fun i => .proj i.succ))
        (.comp t₂.toFunc (fun i => .proj i.succ)))
  | _, .le t₁ t₂ =>
      .comp .leB (vec2 (.comp t₁.toFunc (fun i => .proj i.succ))
        (.comp t₂.toFunc (fun i => .proj i.succ)))
  | _, .neg φ => notBoolFn (.comp (sigma0bFunc φ) (fun i => .proj i.succ))
  | _, .conj φ ψ =>
      andBoolFn
        (.comp (witnessCheckFunc φ) (Fin.cases (fstFn (.proj 0)) (fun i => .proj i.succ)))
        (.comp (witnessCheckFunc ψ) (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ)))
  | _, .disj φ ψ =>
      orBoolFn
        (.comp (witnessCheckFunc φ) (Fin.cases (fstFn (.proj 0)) (fun i => .proj i.succ)))
        (.comp (witnessCheckFunc ψ) (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ)))
  | _, .impl φ ψ =>
      orBoolFn (notBoolFn (.comp (sigma0bFunc φ) (fun i => .proj i.succ)))
        (witnessCheckFunc ψ)
  | _, .exB t φ =>
      let yFn := fstFn (.proj 0)
      let vFn := sndFn (.proj 0)
      let tFn := .comp t.toFunc (fun i => .proj i.succ)
      andBoolFn (.comp .leB (vec2 yFn tFn))
        (.comp (witnessCheckFunc φ) (Fin.cases vFn (Fin.cases yFn (fun i => .proj i.succ))))
  | _, .exSharp t φ =>
      let yFn := fstFn (.proj 0)
      let vFn := sndFn (.proj 0)
      let tLenFn := .comp bitLenFunc (fun _ => .comp t.toFunc (fun i => .proj i.succ))
      andBoolFn (.comp .leB (vec2 yFn tLenFn))
        (.comp (witnessCheckFunc φ) (Fin.cases vFn (Fin.cases yFn (fun i => .proj i.succ))))
  | ctx, .allSharp t φ =>
      let chk := witnessCheckFunc φ
      let base := .comp chk
        (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 0) (.zero (ctx + 1))))
          (Fin.cases (.zero (ctx + 1)) (fun i => .proj i.succ)))
      let yCur := .comp bitLenFunc (fun _ => .proj 0)
      let step := andBoolFn (.proj 1)
        (.comp chk
          (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 2) yCur))
            (Fin.cases yCur (fun i => .proj i.succ.succ.succ))))
      .comp (.lrn base step step (onePV1 (ctx + 2)))
        (Fin.cases (.comp t.toFunc (fun i => .proj i.succ)) (fun i => .proj i))
  | ctx, .allB _ _ => .zero (ctx + 1)

/-- `witnessCheckFunc φ` computes `if witnessBool ρ w φ then 1 else 0` for every `Σ₁ᵇ` formula `φ`. -/
theorem evalPV1Pure_witnessCheckFunc {ctx : Nat} (φ : BussForm ctx) :
    IsSigma1b φ = true → ∀ (ρ : Fin ctx → Nat) (w : Nat),
      evalPV1Pure (witnessCheckFunc φ) (consEnv w ρ) = if witnessBool ρ w φ then 1 else 0 := by
  induction φ with
  | bot => intro _ _ _; rfl
  | top => intro _ _ _; rfl
  | eq t₁ t₂ =>
      intro _ ρ w
      simp only [witnessCheckFunc, evalPV1Pure_comp, evalPV1Pure_eqB, vec2_zero, vec2_one]
      change (if evalPV1Pure t₁.toFunc ρ = evalPV1Pure t₂.toFunc ρ then 1 else 0) = _
      rw [evalPV1Pure_termToFunc, evalPV1Pure_termToFunc]
      rcases Decidable.em (evalTermPure ρ t₁ = evalTermPure ρ t₂) with h | h <;> simp [witnessBool, h]
  | le t₁ t₂ =>
      intro _ ρ w
      simp only [witnessCheckFunc, evalPV1Pure_comp, evalPV1Pure_leB, vec2_zero, vec2_one]
      change (if evalPV1Pure t₁.toFunc ρ ≤ evalPV1Pure t₂.toFunc ρ then 1 else 0) = _
      rw [evalPV1Pure_termToFunc, evalPV1Pure_termToFunc]
      rcases Decidable.em (evalTermPure ρ t₁ ≤ evalTermPure ρ t₂) with h | h <;> simp [witnessBool, h]
  | neg φ _ =>
      intro h0 ρ w
      apply evalPV1Pure_notBoolFn
      exact evalPV1Pure_sigma0bFunc φ h0 ρ
  | conj φ ψ ih1 ih2 =>
      intro h1 ρ w
      simp only [IsSigma1b, Bool.and_eq_true] at h1
      apply evalPV1Pure_andBoolFn
      · rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_fstFn]; exact ih1 h1.1 ρ (fstNat w)
      · rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_sndFn]; exact ih2 h1.2 ρ (sndNat w)
  | disj φ ψ ih1 ih2 =>
      intro h1 ρ w
      simp only [IsSigma1b, Bool.and_eq_true] at h1
      apply evalPV1Pure_orBoolFn
      · rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_fstFn]; exact ih1 h1.1 ρ (fstNat w)
      · rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_sndFn]; exact ih2 h1.2 ρ (sndNat w)
  | impl φ ψ _ ih2 =>
      intro h1 ρ w
      simp only [IsSigma1b, Bool.and_eq_true] at h1
      apply evalPV1Pure_orBoolFn
      · apply evalPV1Pure_notBoolFn; exact evalPV1Pure_sigma0bFunc φ h1.1 ρ
      · exact ih2 h1.2 ρ w
  | exB t φ ih =>
      intro h1 ρ w
      apply evalPV1Pure_andBoolFn
      · simp only [evalPV1Pure_comp, evalPV1Pure_leB, vec2_zero, vec2_one, evalPV1Pure_fstFn,
          evalPV1Pure_proj, consEnv_zero]
        change (if fstNat w ≤ evalPV1Pure t.toFunc ρ then 1 else 0) = _
        rw [evalPV1Pure_termToFunc]
        rcases Decidable.em (fstNat w ≤ evalTermPure ρ t) with h | h <;> simp [h]
      · rw [evalPV1Pure_comp_cons']
        have harg : consEnv (evalPV1Pure (sndFn (.proj 0)) (consEnv w ρ))
            (fun i => evalPV1Pure (Fin.cases (fstFn (.proj 0)) (fun j => .proj j.succ) i)
              (consEnv w ρ)) = consEnv (sndNat w) (consEnv (fstNat w) ρ) := by
          congr 1
          · exact evalPV1Pure_sndFn _ _
          · funext i; cases i using Fin.cases with
            | zero => simp [evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv]
            | succ j => rfl
        rw [harg]; exact ih h1 (consEnv (fstNat w) ρ) (sndNat w)
  | exSharp t φ ih =>
      intro h1 ρ w
      apply evalPV1Pure_andBoolFn
      · simp only [evalPV1Pure_comp, evalPV1Pure_leB, vec2_zero, vec2_one, evalPV1Pure_fstFn,
          evalPV1Pure_bitLenFunc, evalPV1Pure_proj, consEnv_zero]
        change (if fstNat w ≤ bitLen (evalPV1Pure t.toFunc ρ) then 1 else 0) = _
        rw [evalPV1Pure_termToFunc]
        rcases Decidable.em (fstNat w ≤ bitLen (evalTermPure ρ t)) with h | h <;> simp [h]
      · rw [evalPV1Pure_comp_cons']
        have harg : consEnv (evalPV1Pure (sndFn (.proj 0)) (consEnv w ρ))
            (fun i => evalPV1Pure (Fin.cases (fstFn (.proj 0)) (fun j => .proj j.succ) i)
              (consEnv w ρ)) = consEnv (sndNat w) (consEnv (fstNat w) ρ) := by
          congr 1
          · exact evalPV1Pure_sndFn _ _
          · funext i; cases i using Fin.cases with
            | zero => simp [evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv]
            | succ j => rfl
        rw [harg]; exact ih h1 (consEnv (fstNat w) ρ) (sndNat w)
  | allSharp t φ ih =>
      intro h1 ρ w
      rw [witnessCheckFunc, evalPV1Pure_comp_cons_proj, evalPV1Pure_lrn,
        consEnv_zero, tailEnv_consEnv, witnessBool]
      have ht : evalPV1Pure (.comp t.toFunc (fun i => .proj i.succ)) (consEnv w ρ) =
          evalTermPure ρ t := evalPV1Pure_termToFunc ρ t
      rw [ht]
      have hgen : ∀ cur : Nat,
          evalLRN
            (evalPV1Pure (.comp (witnessCheckFunc φ)
              (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 0) (.zero _)))
                (Fin.cases (.zero _) (fun i => .proj i.succ)))) (consEnv w ρ))
            (fun c p => evalPV1Pure (andBoolFn (.proj 1) (.comp (witnessCheckFunc φ)
              (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 2) (.comp bitLenFunc (fun _ => .proj 0))))
                (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ.succ)))))
              (consEnv c (consEnv p (consEnv w ρ))))
            (fun c p => evalPV1Pure (andBoolFn (.proj 1) (.comp (witnessCheckFunc φ)
              (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 2) (.comp bitLenFunc (fun _ => .proj 0))))
                (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ.succ)))))
              (consEnv c (consEnv p (consEnv w ρ))))
            (fun c => evalPV1Pure (onePV1 _) (consEnv c (consEnv w ρ))) cur =
            if (List.range (bitLen cur + 1)).all (fun y => witnessBool (consEnv y ρ) (seqGetNat w y) φ)
            then 1 else 0 := by
        intro cur
        induction cur using Nat.strongRecOn with
        | ind c ihc =>
            cases c with
            | zero =>
                rw [evalLRN, bitLen_zero, Nat.zero_add, evalPV1Pure_comp_cons]
                have harg : consEnv
                    (evalPV1Pure (.comp seqGetPV1Func (vec2 (.proj 0) (.zero _))) (consEnv w ρ))
                    (fun i => evalPV1Pure (Fin.cases (.zero _) (fun j => .proj j.succ) i) (consEnv w ρ)) =
                    consEnv (seqGetNat w 0) (consEnv 0 ρ) := by
                  congr 1
                  · simp [evalPV1Pure_comp, evalPV1Pure_seqGetPV1Func, evalPV1Pure_proj,
                      evalPV1Pure_zero, consEnv]
                  · funext i; cases i using Fin.cases <;> rfl
                rw [harg, ih h1 (consEnv 0 ρ) (seqGetNat w 0)]
                simp only [List.range_one, List.all_cons, List.all_nil, Bool.and_true]
            | succ m =>
                have hprev := ihc ((m + 1) / 2) (by omega)
                have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
                set prev := evalLRN
                  (evalPV1Pure (.comp (witnessCheckFunc φ)
                    (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 0) (.zero _)))
                      (Fin.cases (.zero _) (fun i => .proj i.succ)))) (consEnv w ρ))
                  (fun c p => evalPV1Pure (andBoolFn (.proj 1) (.comp (witnessCheckFunc φ)
                    (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 2) (.comp bitLenFunc (fun _ => .proj 0))))
                      (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ.succ)))))
                    (consEnv c (consEnv p (consEnv w ρ))))
                  (fun c p => evalPV1Pure (andBoolFn (.proj 1) (.comp (witnessCheckFunc φ)
                    (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 2) (.comp bitLenFunc (fun _ => .proj 0))))
                      (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ.succ)))))
                    (consEnv c (consEnv p (consEnv w ρ))))
                  (fun c => evalPV1Pure (onePV1 _) (consEnv c (consEnv w ρ))) ((m + 1) / 2)
                rw [evalLRN]; simp only [ite_self, evalPV1Pure_onePV1]
                have hstep : evalPV1Pure (andBoolFn (.proj 1) (.comp (witnessCheckFunc φ)
                    (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 2) (.comp bitLenFunc (fun _ => .proj 0))))
                      (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ.succ)))))
                    (consEnv (m + 1) (consEnv prev (consEnv w ρ))) =
                    if ((List.range (bitLen ((m + 1) / 2) + 1)).all
                          (fun y => witnessBool (consEnv y ρ) (seqGetNat w y) φ) &&
                        witnessBool (consEnv (bitLen (m + 1)) ρ) (seqGetNat w (bitLen (m + 1))) φ)
                    then 1 else 0 := by
                  apply evalPV1Pure_andBoolFn
                  · exact hprev
                  · rw [evalPV1Pure_comp_cons']
                    have harg : consEnv
                        (evalPV1Pure (.comp seqGetPV1Func
                          (vec2 (.proj 2) (.comp bitLenFunc (fun _ => .proj 0))))
                          (consEnv (m + 1) (consEnv prev (consEnv w ρ))))
                        (fun i => evalPV1Pure (Fin.cases (.comp bitLenFunc (fun _ => .proj 0))
                          (fun j => .proj j.succ.succ.succ) i)
                          (consEnv (m + 1) (consEnv prev (consEnv w ρ)))) =
                        consEnv (seqGetNat w (bitLen (m + 1))) (consEnv (bitLen (m + 1)) ρ) := by
                      congr 1
                      · simp [evalPV1Pure_comp, evalPV1Pure_seqGetPV1Func, evalPV1Pure_bitLenFunc,
                          evalPV1Pure_proj, consEnv]; rfl
                      · funext i; cases i using Fin.cases with
                        | zero => simp [evalPV1Pure_comp, evalPV1Pure_bitLenFunc, evalPV1Pure_proj, consEnv]
                        | succ j => rfl
                    rw [harg]; exact ih h1 _ _
                change Nat.min (evalPV1Pure (andBoolFn (.proj 1) (.comp (witnessCheckFunc φ)
                    (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 2) (.comp bitLenFunc (fun _ => .proj 0))))
                      (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ.succ)))))
                    (consEnv (m + 1) (consEnv prev (consEnv w ρ)))) 1 = _
                rw [hstep, hbit]
                conv_rhs => rw [list_range_all_succ]
                cases ((List.range (bitLen ((m + 1) / 2) + 1)).all
                      (fun y => witnessBool (consEnv y ρ) (seqGetNat w y) φ) &&
                    witnessBool (consEnv (bitLen ((m + 1) / 2) + 1) ρ)
                      (seqGetNat w (bitLen ((m + 1) / 2) + 1)) φ) <;> rfl
      exact hgen (evalTermPure ρ t)
  | allB _ _ _ => intro h1; cases h1

/-- Synthesize a canonical `PV₁` witness for any true sharply bounded (`Σ₀ᵇ`) formula `φ`. -/
def sigma0bWitnessFunc : ∀ {ctx : Nat}, BussForm ctx → PV1Func false ctx
  | ctx, .bot | ctx, .top | ctx, .eq _ _ | ctx, .le _ _ | ctx, .neg _ => .zero ctx
  | _, .conj φ ψ | _, .disj φ ψ => pairFn (sigma0bWitnessFunc φ) (sigma0bWitnessFunc ψ)
  | _, .impl _ ψ => sigma0bWitnessFunc ψ
  | ctx, .exSharp t φ =>
      let fChk := sigma0bFunc φ
      let findStep : PV1Func false (ctx + 2) :=
        iteFn (.comp fChk (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ)))
          (.comp bitLenFunc (fun _ => .proj 0))
          (.proj 1)
      let yFn : PV1Func false ctx :=
        .comp (.lrn (.zero ctx) findStep findStep (.proj 0))
          (Fin.cases t.toFunc (fun i => .proj i))
      let vFn : PV1Func false ctx :=
        .comp (sigma0bWitnessFunc φ) (Fin.cases yFn (fun i => .proj i))
      pairFn yFn vFn
  | ctx, .allSharp t φ =>
      let entry := sigma0bWitnessFunc φ
      let wPoly := (lenPoly entry).comp ((lenPoly t.toFunc).max PolyBound.id)
      buildSeqPV1Func t.toFunc (polyBoundFunc ctx wPoly) entry
  | ctx, .exB _ _ | ctx, .allB _ _ => .zero ctx

/-- Whenever a `Σ₀ᵇ` formula `φ` evaluates to `true`, `sigma0bWitnessFunc φ` produces a valid
`witnessBool` witness for `φ`. -/
theorem witnessBool_sigma0bWitnessFunc {ctx : Nat} (φ : BussForm ctx) :
    IsSigma0b φ = true → ∀ ρ : Fin ctx → Nat,
      evalSigma0b ρ φ = true → witnessBool ρ (evalPV1Pure (sigma0bWitnessFunc φ) ρ) φ = true := by
  induction φ with
  | bot => intro _ _ he; cases he
  | top => intro _ _ _; rfl
  | eq t₁ t₂ => intro _ _ he; exact he
  | le t₁ t₂ => intro _ _ he; exact he
  | neg φ _ => intro _ _ he; exact he
  | conj φ ψ ih1 ih2 =>
      intro h0 ρ he
      simp only [IsSigma0b, Bool.and_eq_true] at h0
      simp only [evalSigma0b, Bool.and_eq_true] at he
      simp only [sigma0bWitnessFunc, evalPV1Pure_pairFn, witnessBool, fstNat_pairNat, sndNat_pairNat,
        Bool.and_eq_true]
      exact ⟨ih1 h0.1 ρ he.1, ih2 h0.2 ρ he.2⟩
  | disj φ ψ ih1 ih2 =>
      intro h0 ρ he
      simp only [IsSigma0b, Bool.and_eq_true] at h0
      simp only [evalSigma0b, Bool.or_eq_true] at he
      simp only [sigma0bWitnessFunc, evalPV1Pure_pairFn, witnessBool, fstNat_pairNat, sndNat_pairNat,
        Bool.or_eq_true]
      rcases he with h | h
      · exact Or.inl (ih1 h0.1 ρ h)
      · exact Or.inr (ih2 h0.2 ρ h)
  | impl φ ψ _ ih2 =>
      intro h0 ρ he
      simp only [IsSigma0b, Bool.and_eq_true] at h0
      simp only [evalSigma0b, Bool.or_eq_true] at he
      simp only [sigma0bWitnessFunc, witnessBool, Bool.or_eq_true]
      rcases he with h | h
      · exact Or.inl h
      · exact Or.inr (ih2 h0.2 ρ h)
  | exSharp t φ ih =>
      intro h0 ρ he
      simp only [evalSigma0b, List.any_eq_true, List.mem_range] at he
      have hloop : ∀ cur : Nat,
          let y := evalLRN 0
            (fun c p => evalPV1Pure (iteFn (.comp (sigma0bFunc φ)
              (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ)))
              (.comp bitLenFunc (fun _ => .proj 0)) (.proj 1)) (consEnv c (consEnv p ρ)))
            (fun c p => evalPV1Pure (iteFn (.comp (sigma0bFunc φ)
              (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ)))
              (.comp bitLenFunc (fun _ => .proj 0)) (.proj 1)) (consEnv c (consEnv p ρ)))
            (fun c => evalPV1Pure (.proj 0) (consEnv c ρ)) cur
          y ≤ bitLen cur ∧
          ((∃ z, z ≤ bitLen cur ∧ evalSigma0b (consEnv z ρ) φ = true) →
            evalSigma0b (consEnv y ρ) φ = true) := by
        intro cur
        induction cur using Nat.strongRecOn with
        | ind c ihc =>
            cases c with
            | zero =>
                dsimp only
                rw [evalLRN, bitLen_zero]
                refine ⟨Nat.le_refl 0, ?_⟩
                rintro ⟨z, hz, hok⟩
                have hz0 : z = 0 := by omega
                subst hz0; exact hok
            | succ m =>
                dsimp only
                have hprev := ihc ((m + 1) / 2) (by omega)
                have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
                set prev := evalLRN 0
                  (fun c p => evalPV1Pure (iteFn (.comp (sigma0bFunc φ)
                    (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ)))
                    (.comp bitLenFunc (fun _ => .proj 0)) (.proj 1)) (consEnv c (consEnv p ρ)))
                  (fun c p => evalPV1Pure (iteFn (.comp (sigma0bFunc φ)
                    (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ)))
                    (.comp bitLenFunc (fun _ => .proj 0)) (.proj 1)) (consEnv c (consEnv p ρ)))
                  (fun c => evalPV1Pure (.proj 0) (consEnv c ρ)) ((m + 1) / 2)
                rw [evalLRN]; simp only [ite_self]
                have hchk : evalPV1Pure (.comp (sigma0bFunc φ)
                    (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ)))
                    (consEnv (m + 1) (consEnv prev ρ)) =
                    if evalSigma0b (consEnv (bitLen (m + 1)) ρ) φ then 1 else 0 := by
                  rw [evalPV1Pure_comp_cons']
                  have harg : consEnv (evalPV1Pure (.comp bitLenFunc (fun _ => .proj 0))
                      (consEnv (m + 1) (consEnv prev ρ)))
                      (fun i => evalPV1Pure (.proj i.succ.succ) (consEnv (m + 1) (consEnv prev ρ))) =
                      consEnv (bitLen (m + 1)) ρ := by
                    congr 1
                    simp [evalPV1Pure_comp, evalPV1Pure_bitLenFunc, evalPV1Pure_proj, consEnv]
                  rw [harg]; exact evalPV1Pure_sigma0bFunc φ h0 _
                have hstep : evalPV1Pure (iteFn (.comp (sigma0bFunc φ)
                    (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ)))
                    (.comp bitLenFunc (fun _ => .proj 0)) (.proj 1))
                    (consEnv (m + 1) (consEnv prev ρ)) =
                    if evalSigma0b (consEnv (bitLen (m + 1)) ρ) φ then bitLen (m + 1) else prev := by
                  rw [evalPV1Pure_iteFn, hchk]
                  cases evalSigma0b (consEnv (bitLen (m + 1)) ρ) φ with
                  | true =>
                      simp only [↓reduceIte, Nat.one_ne_zero]
                      exact evalPV1Pure_bitLenFunc (fun _ => m + 1)
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      rfl
                change min (evalPV1Pure (iteFn (.comp (sigma0bFunc φ)
                    (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ)))
                    (.comp bitLenFunc (fun _ => .proj 0)) (.proj 1))
                    (consEnv (m + 1) (consEnv prev ρ))) (m + 1) ≤ bitLen (m + 1) ∧
                  ((∃ z, z ≤ bitLen (m + 1) ∧ evalSigma0b (consEnv z ρ) φ = true) →
                    evalSigma0b (consEnv (min (evalPV1Pure (iteFn (.comp (sigma0bFunc φ)
                      (Fin.cases (.comp bitLenFunc (fun _ => .proj 0)) (fun i => .proj i.succ.succ)))
                      (.comp bitLenFunc (fun _ => .proj 0)) (.proj 1))
                      (consEnv (m + 1) (consEnv prev ρ))) (m + 1)) ρ) φ = true)
                rw [hstep]
                cases hcur : evalSigma0b (consEnv (bitLen (m + 1)) ρ) φ with
                | true =>
                    simp only [↓reduceIte]
                    rw [Nat.min_eq_left (bitLen_le_self (m + 1))]
                    exact ⟨Nat.le_refl _, fun _ => hcur⟩
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    have hle : prev ≤ m + 1 := Nat.le_trans hprev.1
                      (Nat.le_trans (by omega : bitLen ((m + 1) / 2) ≤ bitLen (m + 1))
                        (bitLen_le_self (m + 1)))
                    rw [Nat.min_eq_left hle]
                    refine ⟨by omega, ?_⟩
                    rintro ⟨z, hz, hok⟩
                    rcases Decidable.em (z = bitLen (m + 1)) with hzeq | hzeq
                    · subst hzeq; rw [hcur] at hok; cases hok
                    · exact hprev.2 ⟨z, by omega, hok⟩
      simp only [sigma0bWitnessFunc, evalPV1Pure_pairFn, witnessBool, fstNat_pairNat, sndNat_pairNat,
        Bool.and_eq_true, decide_eq_true_eq]
      have hySpec := hloop (evalTermPure ρ t)
      simp only [evalPV1Pure_comp_cons_proj, evalPV1Pure_termToFunc, evalPV1Pure_lrn,
        consEnv_zero, tailEnv_consEnv, evalPV1Pure_zero]
      have hyOk : evalSigma0b (consEnv _ ρ) φ = true :=
        hySpec.2 (by rcases he with ⟨z, hz, hok⟩; exact ⟨z, by omega, hok⟩)
      refine ⟨hySpec.1, ih h0 _ hyOk⟩
  | allSharp t φ ih =>
      intro h0 ρ he
      simp only [evalSigma0b, List.all_eq_true, List.mem_range] at he
      simp only [sigma0bWitnessFunc, witnessBool, List.all_eq_true, List.mem_range]
      intro y hy
      have hyLe : y ≤ bitLen (evalTermPure ρ t) := by omega
      have hfit : bitLen (evalPV1Pure (sigma0bWitnessFunc φ) (consEnv y ρ)) ≤
          bitLen (evalPV1Pure (polyBoundFunc _ ((lenPoly (sigma0bWitnessFunc φ)).comp
            ((lenPoly t.toFunc).max PolyBound.id))) ρ) := by
        apply bitLen_mono
        apply le_evalPV1_polyBoundFunc_of_bitLen
        refine Nat.le_trans (pv1_poly_bitLen _ (consEnv y ρ)) ?_
        have hmb : maxBitLen (consEnv y ρ) ≤
            ((lenPoly t.toFunc).max PolyBound.id).eval (maxBitLen ρ) := by
          rw [maxBitLen_consEnv]
          apply Nat.max_le.mpr
          constructor
          · have h1 : bitLen y ≤ bitLen (evalTermPure ρ t) :=
              Nat.le_trans (bitLen_le_self y) hyLe
            have h2 : bitLen (evalTermPure ρ t) ≤ (lenPoly t.toFunc).eval (maxBitLen ρ) := by
              rw [← evalPV1Pure_termToFunc]; exact pv1_poly_bitLen t.toFunc ρ
            exact Nat.le_trans (Nat.le_trans h1 h2) (PolyBound.le_eval_max_left _ _ _)
          · have h3 : maxBitLen ρ ≤ PolyBound.id.eval (maxBitLen ρ) := by
              simp only [PolyBound.eval_id]; omega
            exact Nat.le_trans h3 (PolyBound.le_eval_max_right _ _ _)
        exact Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _)
      rw [seqGetNat_buildSeqPV1Func _ _ _ ρ y (by rw [evalPV1Pure_termToFunc]; exact hyLe) hfit]
      exact ih h0 (consEnv y ρ) (he y hy)
  | exB _ _ _ | allB _ _ _ => intro h0; cases h0

/-- Polynomial bit-length envelope `witBoundPoly φ` bounding the canonical trimmed witness size of
any `Σ₁ᵇ` formula `φ` purely as a function of `maxBitLen ρ` (independent of any prior witness `w`). -/
def witBoundPoly : ∀ {ctx : Nat}, BussForm ctx → PolyBound
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ | _, .neg _ | _, .allB _ _ => PolyBound.const 0
  | _, .conj φ ψ | _, .disj φ ψ =>
      ((witBoundPoly φ).max (witBoundPoly ψ)).add ((witBoundPoly φ).max (witBoundPoly ψ))
        |>.add (PolyBound.const 1)
  | _, .impl _ ψ => witBoundPoly ψ
  | _, .exB t φ | _, .exSharp t φ =>
      let envP := (lenPoly t.toFunc).max PolyBound.id
      let inner := (witBoundPoly φ).comp envP
      let m := (lenPoly t.toFunc).max inner
      (m.add m).add (PolyBound.const 1)
  | ctx, .allSharp t φ =>
      let envP := (lenPoly t.toFunc).max PolyBound.id
      let inner := (witBoundPoly φ).comp envP
      let wmPoly := lenPoly (polyBoundFunc (b := false) ctx inner)
      let hdr := ((wmPoly.max (lenPoly t.toFunc)).add (wmPoly.max (lenPoly t.toFunc))).add
        (PolyBound.const 1)
      let arr := ((lenPoly t.toFunc).add (PolyBound.const 1)).mul wmPoly
      let m := hdr.max arr
      (m.add m).add (PolyBound.const 1)

/-- Witness-trimming function `trimWitnessFunc φ : PV1Func false (ctx + 1)` (taking `(w, ρ)`):
preserves `witnessBool ρ · φ` while clamping the witness bit-length to `(witBoundPoly φ).eval
(maxBitLen ρ)` (essential to prevent exponential witness blowup across `Σ₁ᵇ`-`PIND` iterations). -/
def trimWitnessFunc : ∀ {ctx : Nat}, BussForm ctx → PV1Func false (ctx + 1)
  | ctx, .bot | ctx, .top | ctx, .eq _ _ | ctx, .le _ _ | ctx, .neg _ | ctx, .allB _ _ =>
      .zero (ctx + 1)
  | _, .conj φ ψ | _, .disj φ ψ =>
      pairFn
        (.comp (trimWitnessFunc φ) (Fin.cases (fstFn (.proj 0)) (fun i => .proj i.succ)))
        (.comp (trimWitnessFunc ψ) (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ)))
  | _, .impl _ ψ => trimWitnessFunc ψ
  | _, .exB t φ =>
      let yFn := minFn (fstFn (.proj 0)) (.comp t.toFunc (fun i => .proj i.succ))
      let vFn := .comp (trimWitnessFunc φ)
        (Fin.cases (sndFn (.proj 0)) (Fin.cases yFn (fun i => .proj i.succ)))
      pairFn yFn vFn
  | _, .exSharp t φ =>
      let yFn := minFn (fstFn (.proj 0))
        (.comp bitLenFunc (fun _ => .comp t.toFunc (fun i => .proj i.succ)))
      let vFn := .comp (trimWitnessFunc φ)
        (Fin.cases (sndFn (.proj 0)) (Fin.cases yFn (fun i => .proj i.succ)))
      pairFn yFn vFn
  | ctx, .allSharp t φ =>
      let envP := (lenPoly t.toFunc).max PolyBound.id
      let inner := (witBoundPoly φ).comp envP
      let widthMask : PV1Func false (ctx + 1) :=
        .comp (polyBoundFunc ctx inner) (fun i => .proj i.succ)
      let lenTerm : PV1Func false (ctx + 1) := .comp t.toFunc (fun i => .proj i.succ)
      let entryFn : PV1Func false (ctx + 2) :=
        .comp (trimWitnessFunc φ)
          (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 1) (.proj 0)))
            (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
      buildSeqPV1Func lenTerm widthMask entryFn

/-- Polynomial bit-length envelope for equal-width pairing `pairNat a b`. -/
theorem pair_bitLen_poly_bound {a b M : Nat} {pa pb : PolyBound}
    (ha : bitLen a ≤ pa.eval M) (hb : bitLen b ≤ pb.eval M) :
    bitLen (pairNat a b) ≤ (((pa.max pb).add (pa.max pb)).add (PolyBound.const 1)).eval M := by
  rw [bitLen_pairNat_eq_max]
  have hm : max (bitLen a) (bitLen b) ≤ (pa.max pb).eval M :=
    Nat.max_le.mpr ⟨Nat.le_trans ha (PolyBound.le_eval_max_left _ _ _),
      Nat.le_trans hb (PolyBound.le_eval_max_right _ _ _)⟩
  have h1 := PolyBound.le_eval_add ((pa.max pb).add (pa.max pb)) (PolyBound.const 1) M
  have h2 := PolyBound.le_eval_add (pa.max pb) (pa.max pb) M
  simp only [PolyBound.eval_const] at h1
  omega

/-- Trimming preserves witness validity and enforces the `w`-independent polynomial bit-length
envelope `(witBoundPoly φ).eval (maxBitLen ρ)` for every `Σ₁ᵇ` formula `φ`. -/
theorem trimWitnessFunc_spec {ctx : Nat} (φ : BussForm ctx) :
    ∀ (ρ : Fin ctx → Nat) (w : Nat),
      bitLen (evalPV1Pure (trimWitnessFunc φ) (consEnv w ρ)) ≤ (witBoundPoly φ).eval (maxBitLen ρ) ∧
      (witnessBool ρ w φ = true →
        witnessBool ρ (evalPV1Pure (trimWitnessFunc φ) (consEnv w ρ)) φ = true) := by
  induction φ with
  | bot | top | eq _ _ | le _ _ | neg _ | allB _ _ =>
      intro ρ w
      simp only [trimWitnessFunc, evalPV1Pure_zero, bitLen_zero, witBoundPoly, PolyBound.eval_const]
      exact ⟨Nat.zero_le _, fun h => h⟩
  | conj φ ψ ih1 ih2 =>
      intro ρ w
      have heval : evalPV1Pure (trimWitnessFunc (.conj φ ψ)) (consEnv w ρ) =
          pairNat (evalPV1Pure (trimWitnessFunc φ) (consEnv (fstNat w) ρ))
            (evalPV1Pure (trimWitnessFunc ψ) (consEnv (sndNat w) ρ)) := by
        simp only [trimWitnessFunc, evalPV1Pure_pairFn, evalPV1Pure_comp_cons_succ,
          evalPV1Pure_fstFn, evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero]
      rw [heval]
      have h1 := ih1 ρ (fstNat w)
      have h2 := ih2 ρ (sndNat w)
      refine ⟨pair_bitLen_poly_bound h1.1 h2.1, ?_⟩
      intro hw
      simp only [witnessBool, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true] at hw ⊢
      exact ⟨h1.2 hw.1, h2.2 hw.2⟩
  | disj φ ψ ih1 ih2 =>
      intro ρ w
      have heval : evalPV1Pure (trimWitnessFunc (.disj φ ψ)) (consEnv w ρ) =
          pairNat (evalPV1Pure (trimWitnessFunc φ) (consEnv (fstNat w) ρ))
            (evalPV1Pure (trimWitnessFunc ψ) (consEnv (sndNat w) ρ)) := by
        simp only [trimWitnessFunc, evalPV1Pure_pairFn, evalPV1Pure_comp_cons_succ,
          evalPV1Pure_fstFn, evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero]
      rw [heval]
      have h1 := ih1 ρ (fstNat w)
      have h2 := ih2 ρ (sndNat w)
      refine ⟨pair_bitLen_poly_bound h1.1 h2.1, ?_⟩
      intro hw
      simp only [witnessBool, fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true] at hw ⊢
      rcases hw with h | h
      · exact Or.inl (h1.2 h)
      · exact Or.inr (h2.2 h)
  | impl φ ψ _ ih2 =>
      intro ρ w
      have h2 := ih2 ρ w
      refine ⟨h2.1, ?_⟩
      intro hw
      simp only [witnessBool, Bool.or_eq_true] at hw ⊢
      rcases hw with h | h
      · exact Or.inl h
      · exact Or.inr (h2.2 h)
  | exB t φ ih =>
      intro ρ w
      set y := min (fstNat w) (evalTermPure ρ t)
      have ht : evalPV1Pure (.comp t.toFunc (fun i => .proj i.succ)) (consEnv w ρ) =
          evalTermPure ρ t := evalPV1Pure_termToFunc ρ t
      have hy_bl : bitLen y ≤ (lenPoly t.toFunc).eval (maxBitLen ρ) := by
        have hle : y ≤ evalTermPure ρ t := Nat.min_le_right _ _
        have h2 : bitLen (evalTermPure ρ t) ≤ (lenPoly t.toFunc).eval (maxBitLen ρ) := by
          rw [← evalPV1Pure_termToFunc]; exact pv1_poly_bitLen t.toFunc ρ
        exact Nat.le_trans (bitLen_mono hle) h2
      have hmb : maxBitLen (consEnv y ρ) ≤ ((lenPoly t.toFunc).max PolyBound.id).eval (maxBitLen ρ) := by
        rw [maxBitLen_consEnv]
        apply Nat.max_le.mpr
        exact ⟨Nat.le_trans hy_bl (PolyBound.le_eval_max_left _ _ _),
          Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
            (PolyBound.le_eval_max_right _ _ _)⟩
      have hvSpec := ih (consEnv y ρ) (sndNat w)
      have hv_bl : bitLen (evalPV1Pure (trimWitnessFunc φ) (consEnv (sndNat w) (consEnv y ρ))) ≤
          ((witBoundPoly φ).comp ((lenPoly t.toFunc).max PolyBound.id)).eval (maxBitLen ρ) :=
        Nat.le_trans hvSpec.1 (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
      have heval : evalPV1Pure (trimWitnessFunc (.exB t φ)) (consEnv w ρ) =
          pairNat y (evalPV1Pure (trimWitnessFunc φ) (consEnv (sndNat w) (consEnv y ρ))) := by
        simp only [trimWitnessFunc, evalPV1Pure_pairFn, evalPV1Pure_minFn, evalPV1Pure_fstFn,
          evalPV1Pure_proj, consEnv_zero, ht, evalPV1Pure_comp_cons, evalPV1Pure_sndFn]
        congr 1; congr 1; congr 1; funext i; cases i using Fin.cases with
        | zero => simp [evalPV1Pure_minFn, evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv, ht, y]
        | succ j => rfl
      rw [heval]
      refine ⟨pair_bitLen_poly_bound hy_bl hv_bl, ?_⟩
      intro hw
      simp only [witnessBool, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true, decide_eq_true_eq]
        at hw ⊢
      have hyeq : y = fstNat w := Nat.min_eq_left hw.1
      rw [hyeq]
      exact ⟨hw.1, by rw [← hyeq]; exact hvSpec.2 (by rw [hyeq]; exact hw.2)⟩
  | exSharp t φ ih =>
      intro ρ w
      set y := min (fstNat w) (bitLen (evalTermPure ρ t))
      have ht : evalPV1Pure (.comp bitLenFunc (fun _ => .comp t.toFunc (fun i => .proj i.succ)))
          (consEnv w ρ) = bitLen (evalTermPure ρ t) := by
        rw [evalPV1Pure_comp, evalPV1Pure_bitLenFunc]; exact congrArg bitLen (evalPV1Pure_termToFunc ρ t)
      have hy_bl : bitLen y ≤ (lenPoly t.toFunc).eval (maxBitLen ρ) := by
        have hle : bitLen y ≤ bitLen (evalTermPure ρ t) :=
          Nat.le_trans (bitLen_le_self y) (Nat.min_le_right _ _)
        have h2 : bitLen (evalTermPure ρ t) ≤ (lenPoly t.toFunc).eval (maxBitLen ρ) := by
          rw [← evalPV1Pure_termToFunc]; exact pv1_poly_bitLen t.toFunc ρ
        exact Nat.le_trans hle h2
      have hmb : maxBitLen (consEnv y ρ) ≤ ((lenPoly t.toFunc).max PolyBound.id).eval (maxBitLen ρ) := by
        rw [maxBitLen_consEnv]
        apply Nat.max_le.mpr
        exact ⟨Nat.le_trans hy_bl (PolyBound.le_eval_max_left _ _ _),
          Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
            (PolyBound.le_eval_max_right _ _ _)⟩
      have hvSpec := ih (consEnv y ρ) (sndNat w)
      have hv_bl : bitLen (evalPV1Pure (trimWitnessFunc φ) (consEnv (sndNat w) (consEnv y ρ))) ≤
          ((witBoundPoly φ).comp ((lenPoly t.toFunc).max PolyBound.id)).eval (maxBitLen ρ) :=
        Nat.le_trans hvSpec.1 (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
      have heval : evalPV1Pure (trimWitnessFunc (.exSharp t φ)) (consEnv w ρ) =
          pairNat y (evalPV1Pure (trimWitnessFunc φ) (consEnv (sndNat w) (consEnv y ρ))) := by
        simp only [trimWitnessFunc, evalPV1Pure_pairFn, evalPV1Pure_minFn, evalPV1Pure_fstFn,
          evalPV1Pure_proj, consEnv_zero, ht, evalPV1Pure_comp_cons, evalPV1Pure_sndFn]
        congr 1; congr 1; congr 1; funext i; cases i using Fin.cases with
        | zero => simp [evalPV1Pure_minFn, evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv, ht, y]
        | succ j => rfl
      rw [heval]
      refine ⟨pair_bitLen_poly_bound hy_bl hv_bl, ?_⟩
      intro hw
      simp only [witnessBool, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true, decide_eq_true_eq]
        at hw ⊢
      have hyeq : y = fstNat w := Nat.min_eq_left hw.1
      rw [hyeq]
      exact ⟨hw.1, by rw [← hyeq]; exact hvSpec.2 (by rw [hyeq]; exact hw.2)⟩
  | @allSharp ctx' t φ ih =>
      intro ρ w
      let envP := (lenPoly t.toFunc).max PolyBound.id
      let inner := (witBoundPoly φ).comp envP
      let widthMask : PV1Func false (ctx' + 1) :=
        .comp (polyBoundFunc (b := false) ctx' inner) (fun i => .proj i.succ)
      let lenTerm : PV1Func false (ctx' + 1) := .comp t.toFunc (fun i => .proj i.succ)
      let entryFn : PV1Func false (ctx' + 2) :=
        .comp (trimWitnessFunc φ)
          (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 1) (.proj 0)))
            (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
      have hlen : evalPV1Pure lenTerm (consEnv w ρ) = evalTermPure ρ t := evalPV1Pure_termToFunc ρ t
      have hwm : evalPV1Pure widthMask (consEnv w ρ) = evalPV1Pure (polyBoundFunc ctx' inner) ρ := rfl
      have hB : bitLen (evalPV1Pure widthMask (consEnv w ρ)) ≤
          (lenPoly (polyBoundFunc (b := false) ctx' inner)).eval (maxBitLen ρ) := by
        rw [hwm]; exact pv1_poly_bitLen _ ρ
      have hL : bitLen (evalPV1Pure lenTerm (consEnv w ρ)) ≤ (lenPoly t.toFunc).eval (maxBitLen ρ) := by
        rw [hlen, ← evalPV1Pure_termToFunc]; exact pv1_poly_bitLen t.toFunc ρ
      constructor
      · have hseq := bitLen_buildSeqPV1Func_le lenTerm widthMask entryFn (consEnv w ρ)
        dsimp only at hseq
        simp only [trimWitnessFunc, witBoundPoly]
        set B := bitLen (evalPV1Pure widthMask (consEnv w ρ))
        set L := bitLen (evalPV1Pure lenTerm (consEnv w ρ))
        set wmPoly := lenPoly (polyBoundFunc (b := false) ctx' inner)
        have hhdr : 2 * max B L + 1 ≤
            (((wmPoly.max (lenPoly t.toFunc)).add (wmPoly.max (lenPoly t.toFunc))).add
              (PolyBound.const 1)).eval (maxBitLen ρ) := by
          have hm : max B L ≤ (wmPoly.max (lenPoly t.toFunc)).eval (maxBitLen ρ) :=
            Nat.max_le.mpr ⟨Nat.le_trans hB (PolyBound.le_eval_max_left _ _ _),
              Nat.le_trans hL (PolyBound.le_eval_max_right _ _ _)⟩
          have h1 := PolyBound.le_eval_add
            ((wmPoly.max (lenPoly t.toFunc)).add (wmPoly.max (lenPoly t.toFunc)))
            (PolyBound.const 1) (maxBitLen ρ)
          have h2 := PolyBound.le_eval_add (wmPoly.max (lenPoly t.toFunc))
            (wmPoly.max (lenPoly t.toFunc)) (maxBitLen ρ)
          simp only [PolyBound.eval_const] at h1
          omega
        have harr : (L + 1) * B ≤
            (((lenPoly t.toFunc).add (PolyBound.const 1)).mul wmPoly).eval (maxBitLen ρ) := by
          rw [PolyBound.eval_mul]
          have hL1 : L + 1 ≤ ((lenPoly t.toFunc).add (PolyBound.const 1)).eval (maxBitLen ρ) := by
            have h1 := PolyBound.le_eval_add (lenPoly t.toFunc) (PolyBound.const 1) (maxBitLen ρ)
            simp only [PolyBound.eval_const] at h1
            omega
          exact Nat.mul_le_mul hL1 hB
        set hdrP := ((wmPoly.max (lenPoly t.toFunc)).add (wmPoly.max (lenPoly t.toFunc))).add
          (PolyBound.const 1)
        set arrP := ((lenPoly t.toFunc).add (PolyBound.const 1)).mul wmPoly
        have hmax : max (2 * max B L + 1) ((L + 1) * B) ≤ (hdrP.max arrP).eval (maxBitLen ρ) :=
          Nat.max_le.mpr ⟨Nat.le_trans hhdr (PolyBound.le_eval_max_left _ _ _),
            Nat.le_trans harr (PolyBound.le_eval_max_right _ _ _)⟩
        have htop1 := PolyBound.le_eval_add ((hdrP.max arrP).add (hdrP.max arrP))
          (PolyBound.const 1) (maxBitLen ρ)
        have htop2 := PolyBound.le_eval_add (hdrP.max arrP) (hdrP.max arrP) (maxBitLen ρ)
        simp only [PolyBound.eval_const] at htop1
        exact Nat.le_trans hseq (by omega)
      · intro hw
        simp only [witnessBool, List.all_eq_true, List.mem_range] at hw ⊢
        intro y hy
        have hyLe : y ≤ bitLen (evalTermPure ρ t) := by omega
        have hentry : evalPV1Pure entryFn (consEnv y (consEnv w ρ)) =
            evalPV1Pure (trimWitnessFunc φ) (consEnv (seqGetNat w y) (consEnv y ρ)) := by
          dsimp only [entryFn]
          rw [evalPV1Pure_comp_cons']
          congr 1; congr 1
          · simp only [evalPV1Pure_comp, evalPV1Pure_seqGetPV1Func, evalPV1Pure_proj,
              vec2_zero, vec2_one]; rfl
          · funext i; cases i using Fin.cases <;> rfl
        have hfit : bitLen (evalPV1Pure entryFn (consEnv y (consEnv w ρ))) ≤
            bitLen (evalPV1Pure widthMask (consEnv w ρ)) := by
          rw [hentry, hwm]
          apply bitLen_mono
          apply le_evalPV1_polyBoundFunc_of_bitLen
          have hmb : maxBitLen (consEnv y ρ) ≤ envP.eval (maxBitLen ρ) := by
            rw [maxBitLen_consEnv]
            apply Nat.max_le.mpr
            constructor
            · have h1 : bitLen y ≤ bitLen (evalTermPure ρ t) :=
                Nat.le_trans (bitLen_le_self y) hyLe
              have h2 : bitLen (evalTermPure ρ t) ≤ (lenPoly t.toFunc).eval (maxBitLen ρ) := by
                rw [← evalPV1Pure_termToFunc]; exact pv1_poly_bitLen t.toFunc ρ
              exact Nat.le_trans (Nat.le_trans h1 h2) (PolyBound.le_eval_max_left _ _ _)
            · exact Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
                (PolyBound.le_eval_max_right _ _ _)
          exact Nat.le_trans (ih (consEnv y ρ) (seqGetNat w y)).1
            (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
        change witnessBool (consEnv y ρ)
          (seqGetNat (evalPV1Pure (buildSeqPV1Func lenTerm widthMask entryFn) (consEnv w ρ)) y) φ = true
        rw [seqGetNat_buildSeqPV1Func lenTerm widthMask entryFn (consEnv w ρ) y (by rw [hlen]; exact hyLe) hfit,
          hentry]
        exact (ih (consEnv y ρ) (seqGetNat w y)).2 (hw y hy)

end PNP.BussS12Witnessing
