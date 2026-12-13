/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TFNPSubclassesCore
/-!
# Multi-Source `EndOfLine` & `G_l` Reductions (`HG18 §3.1–§3.3`)
Formalizes Sections 3.1–3.3 of Alexandros Hollender and Paul W. Goldberg, *The Complexity of Multi-source Variants of
the End-of-Line Problem, and the Concise Mutilated Chessboard*, ECCC TR18-120
(`https://eccc.weizmann.ac.il/report/2018/120/`):
1. **Pure `PV₁` Sequence Toolkit (`§1`):** self-delimiting `00`-separated `encSeq`/`decSeq`,
   `rangeFoldTerm`/`seqFoldTerm`, `isEncSeqForm`, sorting, filtering, indexing, `swapZeroTerm`.
2. **Normalizer & Variants (`§2`):** idempotent `eolNormalize`, `PV1KSourceEoLInstance` (`1 ≤ k`),
   `PV1MultiSourceEoLInstance` (`MS-EoL`), `PV1KSourceMSinkInstance` (`k ≠ m`), and choice-free totality.
3. **`G_l`, `[HG18-E1]` Repair, & Codec (`§3`):** `G_l` (`i = j = l` fix),
   `hg18_bullet2_omitted_i_eq_j_eq_l_false_source`, `encodeHG18Vertex` (`≤ l*n + l²`), flat `glStackStep`.
4. **Constructive Reductions (`§4`):** **Thm 1** (`kS-EoL ≡_m EoL`),
   **Rem 1** (`MS-EoL ≡_m EoL`), **`§3.3`** (`≡_m EoL`).
-/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace PNP.MultiSourceEndOfLineCore
open PNP.PV1BoundedArithmetic PNP.KPTStudentTeacherAndT12PLS PNP.TFNPBoundedArithLattice
/-! ## Section 1: Pure `PV₁` Sequence Codec & Bounded-Loop Toolkit -/
/-- Prepend `a` onto `rest` via `00`-delimited bit-doubling (`(4 * encBitsNat a) * 2 ^ bitLen rest + rest`). -/
def seqConsNat (a rest : Nat) : Nat := (4 * encBitsNat a) * 2 ^ bitLen rest + rest
/-- Encode a list of natural numbers via right-nested `seqConsNat` (`[] ↦ 0`). -/
def encSeq : List Nat → Nat | [] => 0 | a :: xs => seqConsNat a (encSeq xs)
/-- Fuel-bounded decoder extracting the list encoded by `s` via `fstNat` and `sndEncNat`. -/
def decSeqAux : Nat → Nat → List Nat
  | 0, _ => [] | _ + 1, 0 => [] | fuel + 1, s => fstNat s :: decSeqAux fuel (sndEncNat s)
/-- Canonical decoder for `encSeq`: extracts at most `bitLen s` elements from `s`. -/
def decSeq (s : Nat) : List Nat := decSeqAux (bitLen s) s
/-- `seqConsNat a rest` is always at least `4` (hence strictly positive). -/
theorem four_le_seqConsNat (a rest : Nat) : 4 ≤ seqConsNat a rest := by
  unfold seqConsNat; have h1 : 1 ≤ encBitsNat a := encBitsNat_pos a; have h2 : 1 ≤ 2 ^ bitLen rest := Nat.one_le_two_pow
  have h4 : 4 * encBitsNat a ≤ (4 * encBitsNat a) * 2 ^ bitLen rest := Nat.le_mul_of_pos_right _ h2; omega
/-- `seqConsNat a rest` is strictly larger than `rest`. -/
theorem lt_seqConsNat_right (a rest : Nat) : rest < seqConsNat a rest := by
  unfold seqConsNat; have h1 : 1 ≤ encBitsNat a := encBitsNat_pos a; have hlt := lt_two_pow_bitLen rest
  have h2 : 2 ^ bitLen rest ≤ (4 * encBitsNat a) * 2 ^ bitLen rest := Nat.le_mul_of_pos_left _ (by omega); omega
/-- Helper: reduction equations for `has00Nat`, `fstEncNat`, `sndEncNat` at `m + 1`. -/
theorem has00Nat_succ (m : Nat) : has00Nat (m + 1) = (has00Nat ((m + 1) / 2) || decide ((m + 1) % 4 = 0)) := by
  rw [has00Nat.eq_def]
/-- Helper: reduction equation for `fstEncNat` at successor `m + 1`. -/
theorem fstEncNat_succ (m : Nat) :
    fstEncNat (m + 1) = if has00Nat (m + 1) then fstEncNat ((m + 1) / 2) else m + 1 := by rw [fstEncNat.eq_def]
/-- Helper: reduction equation for `sndEncNat` at successor `m + 1`. -/
theorem sndEncNat_succ (m : Nat) : sndEncNat (m + 1) =
    if has00Nat ((m + 1) / 2) then 2 * sndEncNat ((m + 1) / 2) + (m + 1) % 2 else 0 := by rw [sndEncNat.eq_def]
/-- Helper: `has00Nat` on `2 * encBitsNat a` is `false`. -/
theorem has00Nat_two_mul_encBits (a : Nat) : has00Nat (2 * encBitsNat a) = false := by
  have hpos := encBitsNat_pos a; have hmod2 := encBitsNat_mod_two a
  cases h2 : 2 * encBitsNat a with | zero => omega | succ m =>
    rw [has00Nat_succ, show (m + 1) / 2 = encBitsNat a by omega, has00Nat_encBitsNat, decide_eq_false (by omega),
      Bool.false_or]
/-- Helper: `fstEncNat` on `4 * encBitsNat a` recovers `2 * encBitsNat a`. -/
theorem fstEncNat_four_mul_encBits (a : Nat) : fstEncNat (4 * encBitsNat a) = 2 * encBitsNat a := by
  have hpos := encBitsNat_pos a; have h4 := has00Nat_four_mul hpos
  cases h4eq : 4 * encBitsNat a with | zero => omega | succ m4 =>
    rw [fstEncNat_succ, ← h4eq, h4, show 4 * encBitsNat a / 2 = 2 * encBitsNat a from by omega]; simp only [↓reduceIte]
    cases h2eq : 2 * encBitsNat a with | zero => omega | succ m2 =>
      rw [fstEncNat_succ, ← h2eq, has00Nat_two_mul_encBits a]; simp only [Bool.false_eq_true, ↓reduceIte]
/-- Helper: `sndEncNat` on `4 * encBitsNat a` vanishes. -/
theorem sndEncNat_four_mul_encBits (a : Nat) : sndEncNat (4 * encBitsNat a) = 0 := by
  have hpos := encBitsNat_pos a; cases h4eq : 4 * encBitsNat a with | zero => omega | succ m4 =>
    rw [sndEncNat_succ, ← h4eq, show 4 * encBitsNat a / 2 = 2 * encBitsNat a from by omega,
      has00Nat_two_mul_encBits a]; simp only [Bool.false_eq_true, ↓reduceIte]
/-- Helper: `(4 * encBitsNat a * 2 ^ bitLen (m + 1) + (m + 1)) / 2` shifts cleanly past the `00` delimiter. -/
theorem seqCons_div_two (a m : Nat) : ((4 * encBitsNat a) * 2 ^ bitLen (m + 1) + (m + 1)) / 2 =
    (4 * encBitsNat a) * 2 ^ bitLen ((m + 1) / 2) + (m + 1) / 2 := by
  have h2b : 2 ^ bitLen (m + 1) = 2 * 2 ^ bitLen ((m + 1) / 2) := by
    rw [bitLen_pos (Nat.succ_ne_zero m), Nat.pow_succ, Nat.mul_comm]
  rw [h2b, ← Nat.mul_assoc, Nat.mul_comm (4 * encBitsNat a) 2, Nat.mul_assoc, Nat.mul_add_div Nat.zero_lt_two]
/-- `fstNat (seqConsNat a rest) = a` for all `a, rest : Nat`. -/
@[simp] theorem fstNat_seqConsNat (a rest : Nat) : fstNat (seqConsNat a rest) = a := by
  unfold seqConsNat fstNat; have h4 := has00Nat_four_mul (encBitsNat_pos a)
  have hgen : ∀ v : Nat, fstEncNat ((4 * encBitsNat a) * 2 ^ bitLen v + v) = fstEncNat (4 * encBitsNat a) := by
    intro v; induction v using Nat.strongRecOn with | ind v ih => cases v with
    | zero => simp only [bitLen_zero, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    | succ m =>
        cases hce : (4 * encBitsNat a) * 2 ^ bitLen (m + 1) + (m + 1) with | zero => omega | succ _ =>
          rw [fstEncNat_succ, ← hce, has00Nat_append_of_true h4 (m + 1)]
          simp only [↓reduceIte]; rw [seqCons_div_two]; exact ih ((m + 1) / 2) (by omega)
  rw [hgen rest, fstEncNat_four_mul_encBits, Nat.mul_div_right _ Nat.zero_lt_two, decBitsNat_encBitsNat]
/-- `sndEncNat (seqConsNat a rest) = rest` for all `a, rest : Nat`. -/
@[simp] theorem sndEncNat_seqConsNat (a rest : Nat) : sndEncNat (seqConsNat a rest) = rest := by
  unfold seqConsNat; have h4 := has00Nat_four_mul (encBitsNat_pos a); have hse := sndEncNat_four_mul_encBits a
  have hgen : ∀ v : Nat, sndEncNat ((4 * encBitsNat a) * 2 ^ bitLen v + v) = v := by
    intro v; induction v using Nat.strongRecOn with | ind v ih => cases v with
    | zero => simpa only [bitLen_zero, Nat.pow_zero, Nat.mul_one, Nat.add_zero] using hse
    | succ m =>
        have hmod : ((4 * encBitsNat a) * 2 ^ bitLen (m + 1) + (m + 1)) % 2 = (m + 1) % 2 := by
          rw [bitLen_pos (Nat.succ_ne_zero m), Nat.pow_succ, Nat.mul_comm (2 ^ _), ← Nat.mul_assoc,
            Nat.mul_comm (4 * encBitsNat a) 2, Nat.mul_assoc, Nat.mul_add_mod]
        cases hce : (4 * encBitsNat a) * 2 ^ bitLen (m + 1) + (m + 1) with | zero => omega | succ _ =>
          rw [sndEncNat_succ, ← hce, seqCons_div_two, hmod, has00Nat_append_of_true h4 ((m + 1) / 2)]
          simp only [↓reduceIte]; rw [ih ((m + 1) / 2) (by omega)]; exact Nat.div_add_mod (m + 1) 2
  exact hgen rest
/-- Exact bit-length of `2 ^ k` is `k + 1`. -/
theorem bitLen_two_pow_eq (k : Nat) : bitLen (2 ^ k) = k + 1 := by
  induction k with | zero => rw [Nat.pow_zero, bitLen_one] | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, bitLen_pos (by have := Nat.two_pow_pos k; omega),
      Nat.mul_div_right _ Nat.zero_lt_two, ih]
/-- Helper: modular decomposition `x % (2 * p) = 2 * ((x / 2) % p) + x % 2` for `0 < p`. -/
theorem mod_two_mul_pow {p x : Nat} (hp : 0 < p) : x % (2 * p) = 2 * ((x / 2) % p) + x % 2 := by
  have hm1 := Nat.mod_lt (x / 2) hp; have hm2 := Nat.mod_lt x (by omega : 0 < 2)
  conv_lhs => rw [show x = 2 * p * ((x / 2) / p) + (2 * ((x / 2) % p) + x % 2) by
    conv_lhs => rw [(Nat.div_add_mod x 2).symm, (Nat.div_add_mod (x / 2) p).symm]
    rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc], Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
/-- Lower bound `2 ^ (bitLen x - 1) ≤ x` for every positive natural number `x ≠ 0`. -/
theorem two_pow_bitLen_sub_one_le : ∀ x : Nat, x ≠ 0 → 2 ^ (bitLen x - 1) ≤ x := fun x hx => by
  induction x using Nat.strongRecOn with | ind x ih => cases x with | zero => exact absurd rfl hx | succ m =>
    rw [bitLen_pos (Nat.succ_ne_zero m), Nat.add_sub_cancel]; by_cases hz : (m + 1) / 2 = 0
    · rw [hz, bitLen_zero, Nat.pow_zero]; omega
    · have := ih ((m + 1) / 2) (by omega) hz; have h1 : 1 ≤ bitLen ((m + 1) / 2) := by rw [bitLen_pos hz]; omega
      rw [show bitLen ((m + 1) / 2) = (bitLen ((m + 1) / 2) - 1) + 1 by omega, Nat.pow_succ]; omega
/-- Helper: `bitLen 7 = 3`. -/
theorem bitLen_seven : bitLen 7 = 3 := by
  rw [bitLen_pos (by omega), show (7 : Nat) / 2 = 3 from rfl, bitLen_pos (by omega), show (3 : Nat) / 2 = 1 from rfl,
    bitLen_pos (by omega), show (1 : Nat) / 2 = 0 from rfl, bitLen_zero]
/-- Helper: shift `I` under `rename_succ2` inside double-context folds. -/
theorem evalTermPure_rename_succ2 {ctx : Nat} (a b : Nat) (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    evalTermPure (consEnv a (consEnv b ρ)) (t.rename (fun i => i.succ.succ)) = evalTermPure ρ t := by
  rw [evalTermPure_rename]; rfl
/-- Helper: evaluate `p.rename (Fin.cases 0 (fun i => i.succ.succ))` under `consEnv a (consEnv st ρ)`. -/
theorem evalSharp_rename_var0_succ2 {ctx : Nat} (a st : Nat) (ρ : Fin ctx → Nat) (p : PV1SharpFormula (ctx + 1)) :
    evalSharp (consEnv a (consEnv st ρ)) (p.rename (Fin.cases 0 (fun i => i.succ.succ))) =
      evalSharp (consEnv a ρ) p := by
  simp only [evalSharp_rename]; congr 1; funext i; cases i using Fin.cases <;> rfl
/-- Exact bit-length of `seqConsNat a rest`: `2 * bitLen a + 3 + bitLen rest`. -/
theorem bitLen_seqConsNat (a rest : Nat) : bitLen (seqConsNat a rest) = 2 * bitLen a + 3 + bitLen rest := by
  unfold seqConsNat
  have ha : encBitsNat a < 2 ^ (2 * bitLen a + 1) := by rw [← bitLen_encBitsNat]; exact lt_two_pow_bitLen _
  have h4a_hi : 4 * encBitsNat a + 1 ≤ 2 ^ (2 * bitLen a + 3) := by
    rw [show 2 * bitLen a + 3 = (2 * bitLen a + 1) + 2 by omega, Nat.pow_add]; omega
  have h2a_lo : 2 ^ (2 * bitLen a) ≤ encBitsNat a := by
    simpa only [bitLen_encBitsNat, Nat.add_sub_cancel] using
      two_pow_bitLen_sub_one_le (encBitsNat a) (Nat.ne_of_gt (encBitsNat_pos a))
  have h4a_lo : 2 ^ (2 * bitLen a + 2) ≤ 4 * encBitsNat a := by rw [Nat.pow_add, Nat.mul_comm]; omega
  have hr := lt_two_pow_bitLen rest
  have hm := Nat.mul_le_mul_right (2 ^ bitLen rest) h4a_hi; rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add] at hm
  have hbl_hi := bitLen_le_iff_lt_two_pow.mpr (by omega : (4 * encBitsNat a) * 2 ^ bitLen rest + rest <
    2 ^ (2 * bitLen a + 3 + bitLen rest))
  have hbl_lo : 2 * bitLen a + 2 + bitLen rest + 1 ≤ bitLen ((4 * encBitsNat a) * 2 ^ bitLen rest + rest) := by
    rw [← bitLen_two_pow_eq]; refine bitLen_mono (by
      rw [Nat.pow_add]; have := Nat.mul_le_mul_right (2 ^ bitLen rest) h4a_lo; omega)
  omega
/-- Exact bit-length of `encSeq xs`: `(xs.map (fun x => 2 * bitLen x + 3)).sum`. -/
theorem bitLen_encSeq : ∀ xs : List Nat, bitLen (encSeq xs) = (xs.map (fun x => 2 * bitLen x + 3)).sum
  | [] => by rw [encSeq, bitLen_zero]; rfl
  | a :: xs => by simp only [encSeq, List.map_cons, List.sum_cons, bitLen_seqConsNat, bitLen_encSeq xs]
/-- Every element appends at least `3` bits: `3 * xs.length ≤ bitLen (encSeq xs)`. -/
theorem three_mul_length_le_bitLen_encSeq : ∀ xs : List Nat, 3 * xs.length ≤ bitLen (encSeq xs)
  | [] => by rw [encSeq, bitLen_zero]; exact Nat.le_refl 0
  | a :: xs => by
      simp only [encSeq, List.length_cons, bitLen_seqConsNat]; have := three_mul_length_le_bitLen_encSeq xs; omega
/-- Helper: `sndEncNat p ≤ p` for every natural number `p`. -/
theorem sndEncNat_le_self (p : Nat) : sndEncNat p ≤ p := by
  induction p using Nat.strongRecOn with | ind p ih => cases p with
  | zero => rw [sndEncNat]
  | succ m => have hih := ih ((m + 1) / 2) (by omega); rw [sndEncNat]; split_ifs <;> omega
/-- Sufficient fuel ensures `decSeqAux` decodes `encSeq xs` losslessly. -/
theorem decSeqAux_encSeq : ∀ (xs : List Nat) (fuel : Nat), xs.length ≤ fuel → decSeqAux fuel (encSeq xs) = xs
  | [], 0, _ => rfl | [], _ + 1, _ => rfl
  | a :: xs, fuel + 1, hfuel => by
      have hne : encSeq (a :: xs) ≠ 0 := (by have := four_le_seqConsNat a (encSeq xs); unfold encSeq; omega)
      have hsub : encSeq (a :: xs) = (encSeq (a :: xs) - 1) + 1 := (by omega)
      rw [hsub]; simp only [decSeqAux]; rw [← hsub, encSeq, fstNat_seqConsNat, sndEncNat_seqConsNat,
        decSeqAux_encSeq xs fuel (by simp only [List.length_cons] at hfuel; omega)]
/-- `decSeq (encSeq xs) = xs` for every `xs : List Nat`. -/
@[simp] theorem decSeq_encSeq (xs : List Nat) : decSeq (encSeq xs) = xs :=
  decSeqAux_encSeq xs (bitLen (encSeq xs)) (by have := three_mul_length_le_bitLen_encSeq xs; omega)
/-- `encSeq` is injective on `List Nat`. -/
theorem encSeq_injective {xs ys : List Nat} (h : encSeq xs = encSeq ys) : xs = ys := by
  have := congrArg decSeq h; simpa only [decSeq_encSeq] using this
/-- `encSeq xs = 0 ↔ xs = []`. -/
@[simp] theorem encSeq_eq_zero_iff {xs : List Nat} : encSeq xs = 0 ↔ xs = [] := by
  cases xs with | nil => simp [encSeq] | cons a rest =>
    have := four_le_seqConsNat a (encSeq rest); simp only [encSeq, List.cons_ne_nil, iff_false]; omega
/-- `seqConsNat a b ≤ pairNat a b` (so `pairBoundTerm` dominates `seqConsNat`). -/
theorem seqConsNat_le_pairNat (a b : Nat) : seqConsNat a b ≤ pairNat a b := by
  unfold seqConsNat pairNat; have h1 := decBitsNat_encBitsNat b; have h2 := decBitsNat_le (encBitsNat b)
  have hmul : (4 * encBitsNat a) * 2 ^ bitLen b ≤ (4 * encBitsNat a) * 2 ^ bitLen (encBitsNat b) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.le_succ 1) (bitLen_mono (by omega))); omega
/-- `pairBoundTerm` bounds `seqConsNat a c` whenever `a ≤ eval t₁` and `c ≤ eval t₂`. -/
theorem seqConsNat_le_eval_pairBoundTerm (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat)
    (t₁ t₂ : PV1Term b ctx) {a c : Nat} (ha : a ≤ evalTerm α ρ t₁) (hc : c ≤ evalTerm α ρ t₂) :
    seqConsNat a c ≤ evalTerm α ρ (pairBoundTerm t₁ t₂) :=
  Nat.le_trans (seqConsNat_le_pairNat a c) (pairNat_le_eval_pairBoundTerm α ρ t₁ t₂ ha hc)
/-- Pure `PV₁` term computing `seqConsNat (eval a) (eval rest)`. -/
def seqConsTerm {b : Bool} {ctx : Nat} (a rest : PV1Term b ctx) : PV1Term b ctx :=
  .app appendBitsPV1 (vec2 rest (s0Term (s0Term (.app encBitsPV1 (vec1 a)))))
/-- `seqConsTerm` evaluates to `seqConsNat (evalTermPure ρ a) (evalTermPure ρ rest)`. -/
@[simp] theorem evalTermPure_seqConsTerm {ctx : Nat} (ρ : Fin ctx → Nat) (a rest : PV1Term false ctx) :
    evalTermPure ρ (seqConsTerm a rest) = seqConsNat (evalTermPure ρ a) (evalTermPure ρ rest) := by
  simp only [seqConsTerm, evalTermPure, evalTerm, evalPV1_appendBitsPV1, evalTerm_s0Term, evalPV1_encBitsPV1, vec1,
    vec2, Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero]
  unfold seqConsNat; congr 2; omega
/-- Pure `PV₁` term computing `fstNat (eval s)`. -/
def seqHeadTerm {b : Bool} {ctx : Nat} (s : PV1Term b ctx) : PV1Term b ctx := fstTerm s
/-- `seqHeadTerm` evaluates to `fstNat (evalTermPure ρ s)`. -/
@[simp] theorem evalTermPure_seqHeadTerm {ctx : Nat} (ρ : Fin ctx → Nat) (s : PV1Term false ctx) :
    evalTermPure ρ (seqHeadTerm s) = fstNat (evalTermPure ρ s) := evalTermPure_fstTerm ρ s
/-- Pure `PV₁` term computing `sndEncNat (eval s)`. -/
def seqTailTerm {b : Bool} {ctx : Nat} (s : PV1Term b ctx) : PV1Term b ctx := .app sndEncPV1 (vec1 s)
/-- `seqTailTerm` evaluates to `sndEncNat (evalTermPure ρ s)`. -/
@[simp] theorem evalTermPure_seqTailTerm {ctx : Nat} (ρ : Fin ctx → Nat) (s : PV1Term false ctx) :
    evalTermPure ρ (seqTailTerm s) = sndEncNat (evalTermPure ρ s) := by
  simp only [seqTailTerm, evalTermPure, evalTerm, evalPV1_sndEncPV1, vec1]
/-- Syntactic constant `PV₁` term for any literal `n : Nat`. -/
def constTerm {b : Bool} {ctx : Nat} : Nat → PV1Term b ctx
  | 0 => zeroTerm
  | n + 1 => let p := constTerm ((n + 1) / 2); if (n + 1) % 2 = 0 then s0Term p else s1Term p
termination_by n => n
decreasing_by omega
/-- `constTerm n` evaluates to `n` under every environment and oracle. -/
@[simp] theorem evalTerm_constTerm (α : OracleFamily) {b : Bool} {ctx : Nat} (ρ : Fin ctx → Nat) (n : Nat) :
    evalTerm α ρ (constTerm (b := b) n) = n := by
  induction n using Nat.strongRecOn with | ind n ih => cases n with | zero => rw [constTerm]; rfl | succ m =>
    have hih := ih ((m + 1) / 2) (by omega); rw [constTerm]
    by_cases hm : (m + 1) % 2 = 0 <;> simp only [hm, ↓reduceIte, evalTerm_s0Term, evalTerm_s1Term, hih] <;> omega
/-- Pure-evaluation form of `evalTerm_constTerm`. -/
@[simp] theorem evalTermPure_constTerm {ctx : Nat} (ρ : Fin ctx → Nat) (n : Nat) :
    evalTermPure ρ (constTerm n) = n := evalTerm_constTerm defaultOracleFamily ρ n
/-- Helper: `PV₁` `.lrn` accumulator driver over indices `0, 1, …, bitLen drive - 1`. -/
def rangeFoldAux {ctx : Nat} (init : PV1Term false ctx) (step : PV1Term false (ctx + 2))
    (accBound : PV1Term false (ctx + 1)) : PV1Func false (ctx + 2) :=
  let sigmaStep : Fin (ctx + 2) → PV1Term false (ctx + 3) :=
    Fin.cases (bitLenTerm (halfTerm (.var 0))) (Fin.cases (.var 1) (fun i => .var i.succ.succ.succ))
  let stepTerm : PV1Term false (ctx + 3) :=
    minTerm (step.subst sigmaStep) (accBound.rename (Fin.cases 2 (fun i => i.succ.succ.succ)))
  .lrn (minTerm (init.rename Fin.succ) accBound).toFunc stepTerm.toFunc stepTerm.toFunc
    (accBound.rename Fin.succ).toFunc
/-- Pure `PV₁` bounded loop over `i ∈ {0, …, bitLen (eval drive) - 1}`. -/
def rangeFoldTerm {ctx : Nat} (init : PV1Term false ctx) (step : PV1Term false (ctx + 2))
    (accBound : PV1Term false (ctx + 1)) (drive : PV1Term false ctx) : PV1Term false ctx :=
  .app (rangeFoldAux init step accBound) (Fin.cases drive (Fin.cases drive PV1Term.var))
/-- Exact evaluation specification for `rangeFoldAux` at any `cur`. -/
theorem evalPV1Pure_rangeFoldAux {ctx : Nat} (ρ : Fin ctx → Nat) (init : PV1Term false ctx)
    (step : PV1Term false (ctx + 2)) (accBound : PV1Term false (ctx + 1)) (driveVal : Nat) (cur : Nat) :
    let bd := evalTermPure (consEnv driveVal ρ) accBound; let initC := Nat.min (evalTermPure ρ init) bd
    let fStep := fun acc i => Nat.min (evalTermPure (consEnv i (consEnv acc ρ)) step) bd
    evalPV1Pure (rangeFoldAux init step accBound) (consEnv cur (consEnv driveVal ρ)) =
      (List.range (bitLen cur)).foldl fStep initC := by
  dsimp only; let bd := evalTermPure (consEnv driveVal ρ) accBound; let initC := Nat.min (evalTermPure ρ init) bd
  let fStep := fun acc i => Nat.min (evalTermPure (consEnv i (consEnv acc ρ)) step) bd
  let sigmaStep : Fin (ctx + 2) → PV1Term false (ctx + 3) :=
    Fin.cases (bitLenTerm (halfTerm (.var 0))) (Fin.cases (.var 1) (fun i => .var i.succ.succ.succ))
  let sigmaBd : Fin (ctx + 1) → Fin (ctx + 3) := Fin.cases 2 (fun i => i.succ.succ.succ)
  let stepFn := (minTerm (step.subst sigmaStep) (accBound.rename sigmaBd)).toFunc
  have hbase : evalPV1Pure (minTerm (init.rename Fin.succ) accBound).toFunc (consEnv driveVal ρ) = initC := by
    rw [evalPV1Pure_toFunc, evalTermPure_minTerm, evalTermPure_weaken]
  have hbd : ∀ c, evalPV1Pure (accBound.rename Fin.succ).toFunc (consEnv c (consEnv driveVal ρ)) = bd := fun _ => by
    rw [evalPV1Pure_toFunc, evalTermPure_weaken]
  have hstep : ∀ c p : Nat, evalPV1Pure stepFn (consEnv c (consEnv p (consEnv driveVal ρ))) =
      fStep p (bitLen (c / 2)) := fun c p => by
    rw [evalPV1Pure_toFunc, evalTermPure_minTerm, evalTermPure_subst, evalTermPure_rename]
    have h1 : (fun j => evalTermPure (consEnv c (consEnv p (consEnv driveVal ρ))) (sigmaStep j)) =
        consEnv (bitLen (c / 2)) (consEnv p ρ) := funext fun j => by
      cases j using Fin.cases with
      | zero => simp only [sigmaStep, Fin.cases_zero, evalTermPure, evalTerm_bitLenTerm, evalTerm_halfTerm,
          evalTerm_var]; rfl
      | succ k => cases k using Fin.cases <;> rfl
    rw [h1, show (fun j => consEnv c (consEnv p (consEnv driveVal ρ)) (sigmaBd j)) = consEnv driveVal ρ from
      funext fun j => by cases j using Fin.cases <;> rfl]
  simp only [rangeFoldAux, evalPV1Pure, evalPV1, tailEnv_consEnv]
  let g0 := fun c p => evalPV1 defaultOracleFamily stepFn (consEnv c (consEnv p (consEnv driveVal ρ)))
  have hgen : ∀ x : Nat, evalLRN (evalPV1 defaultOracleFamily (minTerm (init.rename Fin.succ) accBound).toFunc
        (consEnv driveVal ρ)) g0 g0
      (fun c => evalPV1 defaultOracleFamily (accBound.rename Fin.succ).toFunc (consEnv c (consEnv driveVal ρ))) x =
      (List.range (bitLen x)).foldl fStep initC := fun x => by
    induction x using Nat.strongRecOn with
    | ind x ih => cases x with | zero => rw [evalLRN, bitLen_zero]; exact hbase | succ m =>
        rw [evalLRN_succ, ite_self, ih ((m + 1) / 2) (by omega)]
        change Nat.min (evalPV1Pure stepFn _) (evalPV1Pure (accBound.rename Fin.succ).toFunc
          (consEnv (m + 1) (consEnv driveVal ρ))) = _
        rw [hstep, hbd, bitLen_pos (Nat.succ_ne_zero m), List.range_succ, List.foldl_append]
        exact Nat.min_eq_left (Nat.min_le_right _ _)
  exact hgen cur
/-- Raw `List.range (bitLen (eval drive))` fold theorem for `rangeFoldTerm` (keeps explicit `min`). -/
theorem evalTermPure_rangeFoldTerm_raw {ctx : Nat} (ρ : Fin ctx → Nat) (init : PV1Term false ctx)
    (step : PV1Term false (ctx + 2)) (accBound : PV1Term false (ctx + 1)) (drive : PV1Term false ctx) :
    let bd := evalTermPure (consEnv (evalTermPure ρ drive) ρ) accBound
    evalTermPure ρ (rangeFoldTerm init step accBound drive) = (List.range (bitLen (evalTermPure ρ drive))).foldl
        (fun acc i => Nat.min (evalTermPure (consEnv i (consEnv acc ρ)) step) bd)
        (Nat.min (evalTermPure ρ init) bd) := by
  have harg : (fun j : Fin (ctx + 2) => evalTerm defaultOracleFamily ρ
      (Fin.cases drive (Fin.cases drive PV1Term.var) j)) =
      consEnv (evalTermPure ρ drive) (consEnv (evalTermPure ρ drive) ρ) := by
    funext j; cases j using Fin.cases with | zero => rfl | succ k => cases k using Fin.cases <;> rfl
  change evalPV1Pure (rangeFoldAux init step accBound) _ = _; rw [harg, evalPV1Pure_rangeFoldAux]
/-- Evaluation theorem for `rangeFoldTerm`: executes `bitLen (eval drive)` steps cleanly without `min`. -/
theorem evalTermPure_rangeFoldTerm {ctx : Nat} (ρ : Fin ctx → Nat) (init : PV1Term false ctx)
    (step : PV1Term false (ctx + 2)) (accBound : PV1Term false (ctx + 1)) (drive : PV1Term false ctx)
    (bdVal : Nat) (hbd : evalTermPure (consEnv (evalTermPure ρ drive) ρ) accBound = bdVal)
    (hinit : evalTermPure ρ init ≤ bdVal)
    (hstep_bd : ∀ i acc : Nat, acc ≤ bdVal → evalTermPure (consEnv i (consEnv acc ρ)) step ≤ bdVal) :
    evalTermPure ρ (rangeFoldTerm init step accBound drive) = (List.range (bitLen (evalTermPure ρ drive))).foldl
        (fun acc i => evalTermPure (consEnv i (consEnv acc ρ)) step) (evalTermPure ρ init) := by
  rw [evalTermPure_rangeFoldTerm_raw, hbd,
    show Nat.min (evalTermPure ρ init) bdVal = evalTermPure ρ init from Nat.min_eq_left hinit]
  have hfold : ∀ (L : List Nat) (a : Nat), a ≤ bdVal →
      L.foldl (fun acc i => Nat.min (evalTermPure (consEnv i (consEnv acc ρ)) step) bdVal) a =
        L.foldl (fun acc i => evalTermPure (consEnv i (consEnv acc ρ)) step) a ∧
      L.foldl (fun acc i => evalTermPure (consEnv i (consEnv acc ρ)) step) a ≤ bdVal := fun L => by
    induction L with
    | nil => intro a ha; exact ⟨rfl, ha⟩
    | cons i is ih =>
        intro a ha; simp only [List.foldl_cons]; have hs := hstep_bd i a ha
        rw [show Nat.min (evalTermPure (consEnv i (consEnv a ρ)) step) bdVal = _ from Nat.min_eq_left hs]; exact ih _ hs
  exact (hfold _ _ hinit).1
/-- Pure `PV₁` fold over `seqX` (`slot 0 = hd`, `slot 1 = st`, `slots 2.. = ρ`), bounded by `stBound`. -/
def seqFoldTerm {ctx : Nat} (seqX : PV1Term false ctx) (initSt : PV1Term false ctx)
    (stepSt : PV1Term false (ctx + 2)) (stBound : PV1Term false ctx) : PV1Term false ctx :=
  let remRaw := seqHeadTerm (.var 1); let rem := minTerm remRaw (seqX.rename (fun i => i.succ.succ))
  let st := seqTailTerm (.var 1)
  let nextSt := minTerm (stepSt.subst (Fin.cases (seqHeadTerm rem) (Fin.cases st (fun i => .var i.succ.succ))))
    (stBound.rename (fun i => i.succ.succ))
  let loopStep := condSharp (.eq remRaw zeroTerm) (.var 1) (seqConsTerm (seqTailTerm rem) nextSt)
  let packedBound := pairBoundTerm (.var 0) (stBound.rename Fin.succ)
  seqTailTerm (rangeFoldTerm (seqConsTerm seqX (minTerm initSt stBound)) loopStep packedBound seqX)
/-- Helper: index-shifted `List.foldl` matches `List.foldl` on `List.range K` for index-independent steps. -/
theorem list_foldl_range_shift (g : Nat → Nat) (d K p : Nat) :
    ((List.range K).map (d + ·)).foldl (fun acc _ => g acc) p = (List.range K).foldl (fun acc _ => g acc) p := by
  induction K generalizing p with | zero => rfl | succ k ih =>
    (conv_lhs => rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append])
    (conv_rhs => rw [List.range_succ, List.foldl_append]); rw [ih p]; rfl
/-- Helper: `List.foldl` stepping through `rem = encSeq xs` with clamping predicate computes `xs.foldl`. -/
theorem seqFold_step_invariant (xs : List Nat) (seqXVal bdSt : Nat) (f : Nat → Nat → Nat)
    (hf : ∀ a s, s ≤ bdSt → f s a ≤ bdSt) (N st : Nat) (hN : xs.length ≤ N) (hx_le : encSeq xs ≤ seqXVal)
    (hst : st ≤ bdSt) :
    (List.range N).foldl (fun p _ => let remRaw := fstNat p; let rem := Nat.min remRaw seqXVal
      if remRaw = 0 then p else seqConsNat (sndEncNat rem) (Nat.min (f (sndEncNat p) (fstNat rem)) bdSt))
      (seqConsNat (encSeq xs) st) = seqConsNat 0 (xs.foldl f st) := by
  induction xs generalizing N st with
  | nil =>
      simp only [encSeq, List.foldl_nil]; induction N with
      | zero => rfl
      | succ m ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (Nat.zero_le _)]; simp
  | cons a rest ih =>
      simp only [List.length_cons] at hN; obtain ⟨M, hM⟩ : ∃ M, N = 1 + M := ⟨N - 1, by omega⟩
      rw [hM, List.range_add, List.foldl_append]
      have hne : encSeq (a :: rest) ≠ 0 := (by have := four_le_seqConsNat a (encSeq rest); rw [encSeq]; omega)
      have h0 : (List.range 1).foldl (fun p _ => let remRaw := fstNat p; let rem := Nat.min remRaw seqXVal
          if remRaw = 0 then p else seqConsNat (sndEncNat rem) (Nat.min (f (sndEncNat p) (fstNat rem)) bdSt))
          (seqConsNat (encSeq (a :: rest)) st) = seqConsNat (encSeq rest) (f st a) := by
        simp only [List.range_one, List.foldl_cons, List.foldl_nil, fstNat_seqConsNat, sndEncNat_seqConsNat, hne,
          ↓reduceIte, Nat.min_eq_left hx_le]
        rw [encSeq, sndEncNat_seqConsNat, fstNat_seqConsNat,
          show Nat.min (f st a) bdSt = f st a from Nat.min_eq_left (hf a st hst)]
      have hrest_le := Nat.le_trans (Nat.le_of_lt (lt_seqConsNat_right a (encSeq rest))) hx_le
      rw [h0, list_foldl_range_shift, ih M (f st a) (by omega) hrest_le (hf a st hst), List.foldl_cons]
/-- Exact evaluation theorem for `seqFoldTerm` on any encoded list `encSeq xs`. -/
theorem evalTermPure_seqFoldTerm {ctx : Nat} (ρ : Fin ctx → Nat) (seqX : PV1Term false ctx) (xs : List Nat)
    (hxs : evalTermPure ρ seqX = encSeq xs) (initSt : PV1Term false ctx) (stepSt : PV1Term false (ctx + 2))
    (stBound : PV1Term false ctx) (bdSt : Nat) (hbd : evalTermPure ρ stBound = bdSt)
    (hinit : evalTermPure ρ initSt ≤ bdSt)
    (hstep_bd : ∀ a st : Nat, st ≤ bdSt → evalTermPure (consEnv a (consEnv st ρ)) stepSt ≤ bdSt) :
    evalTermPure ρ (seqFoldTerm seqX initSt stepSt stBound) =
      xs.foldl (fun st a => evalTermPure (consEnv a (consEnv st ρ)) stepSt) (evalTermPure ρ initSt) := by
  let f := fun st a => evalTermPure (consEnv a (consEnv st ρ)) stepSt
  let remRaw : PV1Term false (ctx + 2) := seqHeadTerm (.var 1)
  let rem : PV1Term false (ctx + 2) := minTerm remRaw (seqX.rename (·.succ.succ))
  let st : PV1Term false (ctx + 2) := seqTailTerm (.var 1); let nextSt := minTerm
    (stepSt.subst (Fin.cases (seqHeadTerm rem) (Fin.cases st (fun i => .var i.succ.succ))))
    (stBound.rename (·.succ.succ))
  let loopStep := condSharp (.eq remRaw zeroTerm) (.var 1) (seqConsTerm (seqTailTerm rem) nextSt)
  let packedBound := pairBoundTerm (.var 0) (stBound.rename Fin.succ)
  let initPacked := seqConsTerm seqX (minTerm initSt stBound)
  let pb := evalTermPure (consEnv (encSeq xs) ρ) packedBound
  have hstep_eval : ∀ i p : Nat, evalTermPure (consEnv i (consEnv p ρ)) loopStep = if fstNat p = 0 then p
      else seqConsNat (sndEncNat (Nat.min (fstNat p) (encSeq xs)))
        (Nat.min (f (sndEncNat p) (fstNat (Nat.min (fstNat p) (encSeq xs)))) bdSt) := fun i p => by
    have hx_w : evalTermPure (consEnv i (consEnv p ρ)) (seqX.rename (·.succ.succ)) = encSeq xs := by
      rw [evalTermPure_rename, ← hxs]; rfl
    have hbd_w : evalTermPure (consEnv i (consEnv p ρ)) (stBound.rename (·.succ.succ)) = bdSt := by
      rw [evalTermPure_rename, ← hbd]; rfl
    have hst_eval : evalTermPure (consEnv i (consEnv p ρ)) (stepSt.subst (Fin.cases (seqHeadTerm rem)
        (Fin.cases st (fun j => .var j.succ.succ)))) = f (sndEncNat p) (fstNat (Nat.min (fstNat p) (encSeq xs))) := by
      rw [evalTermPure_subst]; congr 1; funext j; cases j using Fin.cases with
      | zero => simp only [Fin.cases_zero, evalTermPure_seqHeadTerm, rem, remRaw, evalTermPure_minTerm,
          evalTermPure_var, hx_w]; rfl
      | succ k => cases k using Fin.cases with
          | zero => simp only [Fin.cases_succ, Fin.cases_zero, st, evalTermPure_seqTailTerm, evalTermPure_var]; rfl
          | succ _ => rfl
    simp only [loopStep, nextSt, rem, remRaw, st, evalTermPure_condSharp, evalSharp, decide_eq_true_eq,
      evalTermPure_seqHeadTerm, evalTermPure_var, evalTermPure_zeroTerm, evalTermPure_seqConsTerm,
      evalTermPure_seqTailTerm, evalTermPure_minTerm, hx_w, hbd_w, hst_eval]; rfl
  have hinit_eval : evalTermPure ρ initPacked = seqConsNat (encSeq xs) (evalTermPure ρ initSt) := by
    simp only [initPacked, evalTermPure_seqConsTerm, evalTermPure_minTerm, hxs, hbd, Nat.min_eq_left hinit]
  have hbd_le : ∀ v ≤ bdSt, v ≤ evalTermPure (consEnv (encSeq xs) ρ) (stBound.rename Fin.succ) := fun v hv => by
    rw [evalTermPure_weaken, hbd]; exact hv
  have hinit_bd : evalTermPure ρ initPacked ≤ pb := hinit_eval ▸ seqConsNat_le_eval_pairBoundTerm
    defaultOracleFamily (consEnv (encSeq xs) ρ) (.var 0) (stBound.rename Fin.succ) (Nat.le_refl _) (hbd_le _ hinit)
  have hstep_bd_all : ∀ i p : Nat, p ≤ pb → evalTermPure (consEnv i (consEnv p ρ)) loopStep ≤ pb := fun i p hp => by
    rw [hstep_eval]; split_ifs; exact hp; exact seqConsNat_le_eval_pairBoundTerm defaultOracleFamily
      (consEnv (encSeq xs) ρ) (.var 0) (stBound.rename Fin.succ)
      (Nat.le_trans (sndEncNat_le_self _) (Nat.min_le_right _ _)) (hbd_le _ (Nat.min_le_right _ _))
  have hrf := evalTermPure_rangeFoldTerm ρ initPacked loopStep packedBound seqX pb (by rw [hxs]) hinit_bd hstep_bd_all
  change evalTermPure ρ (seqTailTerm (rangeFoldTerm initPacked loopStep packedBound seqX)) = _
  rw [evalTermPure_seqTailTerm, hrf, hxs, hinit_eval, show (fun acc i => evalTermPure (consEnv i (consEnv acc ρ))
      loopStep) = (fun p _ => let remRaw := fstNat p; let rem := Nat.min remRaw (encSeq xs)
      if remRaw = 0 then p else seqConsNat (sndEncNat rem) (Nat.min (f (sndEncNat p) (fstNat rem)) bdSt)) from
      funext fun p => funext fun i => hstep_eval i p, seqFold_step_invariant xs (encSeq xs) bdSt f hstep_bd
      (bitLen (encSeq xs)) (evalTermPure ρ initSt) (by have := three_mul_length_le_bitLen_encSeq xs; omega)
      (Nat.le_refl _) hinit, sndEncNat_seqConsNat]
/-- Pure `PV₁` helper testing `s = encSeq xs`: strips `seqConsNat` headers over `bitLen s` steps. -/
def isEncSeqForm {ctx : Nat} (s : PV1Term false ctx) : PV1SharpFormula ctx :=
  let rem := PV1Term.var (ctx := ctx + 2) 1; .eq (rangeFoldTerm s (condSharp (.eq rem zeroTerm) zeroTerm
    (condSharp (.eq (seqConsTerm (seqHeadTerm rem) (seqTailTerm rem)) rem) (seqTailTerm rem) oneTerm)) (.var 0) s)
    zeroTerm
/-- Helper: fixed-point of `f` on `v` iterates to `v`. -/
theorem range_foldl_fixed (f : Nat → Nat) (v : Nat) (hv : f v = v) :
    ∀ k : Nat, (List.range k).foldl (fun acc _ => f acc) v = v
  | 0 => rfl
  | k + 1 => by rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, range_foldl_fixed f v hv k, hv]
/-- Fixed-point property of `isEncSeqForm` step on `1`: `step(1) = 1`. -/
theorem isEncSeq_step_one :
    (if (1 : Nat) = 0 then 0 else if seqConsNat (fstNat 1) (sndEncNat 1) = 1 then sndEncNat 1 else 1) = 1 := by
  have h00_0 : has00Nat 0 = false := by rw [has00Nat.eq_def]
  have h00_1 : has00Nat 1 = false := by rw [has00Nat_succ 0, show (0 + 1) / 2 = 0 from rfl, h00_0]; rfl
  have hf1 : fstEncNat 1 = 1 := by rw [fstEncNat_succ 0, h00_1]; rfl
  have hs1 : sndEncNat 1 = 0 := by rw [sndEncNat_succ 0, show (0 + 1) / 2 = 0 from rfl, h00_0]; rfl
  have hfst1 : fstNat 1 = 0 := by unfold fstNat; rw [hf1, show (1 : Nat) / 2 = 0 from rfl, decBitsNat.eq_def]
  have hsc : seqConsNat (fstNat 1) (sndEncNat 1) = 4 := by
    rw [hfst1, hs1, seqConsNat, encBitsNat.eq_def, bitLen_zero]; rfl
  rw [hsc]; simp only [Nat.one_ne_zero, ↓reduceIte, show (4 : Nat) ≠ 1 from by omega]
/-- Pure `Nat` characterization of `iter n step r = 0` vs `∃ xs, r = encSeq xs`. -/
theorem iter_isEncSeq_eq_zero_iff (n r : Nat) :
    let step := fun rem => if rem = 0 then 0 else if seqConsNat (fstNat rem) (sndEncNat rem) = rem
      then sndEncNat rem else 1
    ((List.range n).foldl (fun acc _ => step acc) r = 0 → ∃ xs, r = encSeq xs) := by
  induction n generalizing r with
  | zero => intro _ h; rw [List.range_zero, List.foldl_nil] at h; exact ⟨[], h⟩
  | succ m ih =>
      intro step h; rw [show m + 1 = 1 + m from Nat.add_comm m 1, List.range_add, List.foldl_append, List.range_one,
        List.foldl_cons, List.foldl_nil, list_foldl_range_shift] at h
      by_cases hr0 : r = 0
      · subst hr0; exact ⟨[], rfl⟩
      · have hs1 : step r = if seqConsNat (fstNat r) (sndEncNat r) = r then sndEncNat r else 1 := by simp [step, hr0]
        by_cases hcan : seqConsNat (fstNat r) (sndEncNat r) = r
        · simp only [hs1, hcan, ↓reduceIte] at h; obtain ⟨ys, hys⟩ := ih (sndEncNat r) h
          exact ⟨fstNat r :: ys, by rw [encSeq, ← hys, hcan]⟩
        · exfalso; simp only [hs1, hcan, ↓reduceIte] at h
          rw [range_foldl_fixed step 1 isEncSeq_step_one m] at h; cases h
/-- `evalSharp ρ (isEncSeqForm s) = true ↔ ∃ xs : List Nat, evalTermPure ρ s = encSeq xs`. -/
theorem evalSharp_isEncSeqForm_iff {ctx : Nat} (ρ : Fin ctx → Nat) (s : PV1Term false ctx) :
    evalSharp ρ (isEncSeqForm s) = true ↔ ∃ xs : List Nat, evalTermPure ρ s = encSeq xs := by
  let rem : PV1Term false (ctx + 2) := .var 1; let sv := evalTermPure ρ s
  let stepF := fun acc => if acc = 0 then 0 else if seqConsNat (fstNat acc) (sndEncNat acc) = acc
    then sndEncNat acc else 1
  let step := condSharp (.eq rem zeroTerm) zeroTerm
    (condSharp (.eq (seqConsTerm (seqHeadTerm rem) (seqTailTerm rem)) rem) (seqTailTerm rem) oneTerm)
  have hstep_eval : ∀ i acc : Nat, evalTermPure (consEnv i (consEnv acc ρ)) step = stepF acc := fun i acc => by
    have h1c : consEnv i (consEnv acc ρ) (1 : Fin (ctx + 2)) = acc := rfl
    simp only [step, rem, stepF, evalTermPure_condSharp, evalSharp, evalTermPure_zeroTerm, evalTermPure_seqTailTerm,
      evalTermPure_oneTerm, evalTermPure_seqConsTerm, evalTermPure_seqHeadTerm, evalTermPure_var, h1c,
      decide_eq_true_eq]
  have hstep_bd : ∀ i acc : Nat, acc ≤ sv → evalTermPure (consEnv i (consEnv acc ρ)) step ≤ sv := fun i acc ha => by
    rw [hstep_eval]; dsimp only [stepF]; split_ifs with h0 _ <;> first
      | exact Nat.zero_le _ | exact Nat.le_trans (sndEncNat_le_self acc) ha
      | exact Nat.le_trans (Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0)) ha
  have hrf := evalTermPure_rangeFoldTerm ρ s step (.var 0) s sv rfl (Nat.le_refl _) hstep_bd
  dsimp only [isEncSeqForm, evalSharp]; rw [evalTermPure_zeroTerm, decide_eq_true_eq]
  change evalTermPure ρ (rangeFoldTerm s step (.var 0) s) = 0 ↔ _
  rw [hrf, show (fun acc i => evalTermPure (consEnv i (consEnv acc ρ)) step) = (fun acc _ => stepF acc) from
    funext fun acc => funext fun i => hstep_eval i acc]
  refine ⟨iter_isEncSeq_eq_zero_iff (bitLen sv) sv, ?_⟩; rintro ⟨xs, hxs⟩
  have hrun : ∀ (ys : List Nat) (K : Nat), ys.length ≤ K →
      (List.range K).foldl (fun acc _ => stepF acc) (encSeq ys) = 0 := fun ys => by
    induction ys with | nil => exact fun _ _ => range_foldl_fixed stepF 0 rfl _ | cons a rest ih =>
      intro K hK; obtain ⟨M, rfl⟩ : ∃ M, K = 1 + M := ⟨K - 1, by simp only [List.length_cons] at hK; omega⟩
      have hne : seqConsNat a (encSeq rest) ≠ 0 := by have := four_le_seqConsNat a (encSeq rest); omega
      rw [List.range_add, List.foldl_append, List.range_one, List.foldl_cons, List.foldl_nil, list_foldl_range_shift,
        show stepF (encSeq (a :: rest)) = encSeq rest from by
          simp only [stepF, encSeq, hne, ↓reduceIte, fstNat_seqConsNat, sndEncNat_seqConsNat]]
      exact ih M (by simp only [List.length_cons] at hK; omega)
  rw [hxs]; exact hrun xs (bitLen (encSeq xs)) (by have := three_mul_length_le_bitLen_encSeq xs; omega)
/-- Pure `PV₁` sequence length term (`xs.length` for `s = encSeq xs`). -/
def seqLenTerm {ctx : Nat} (s : PV1Term false ctx) : PV1Term false ctx :=
  seqFoldTerm s zeroTerm (minTerm (succTerm (.var 1)) (bitLenTerm (s.rename (fun i => i.succ.succ)))) (bitLenTerm s)
/-- `seqLenTerm s` evaluates to `xs.length` when `eval s = encSeq xs`. -/
@[simp] theorem evalTermPure_seqLenTerm {ctx : Nat} (ρ : Fin ctx → Nat) (s : PV1Term false ctx) (xs : List Nat)
    (hxs : evalTermPure ρ s = encSeq xs) : evalTermPure ρ (seqLenTerm s) = xs.length := by
  let bd := bitLen (encSeq xs)
  let stepSt : PV1Term false (ctx + 2) := minTerm (succTerm (.var 1)) (bitLenTerm (s.rename (fun i => i.succ.succ)))
  have hstep : ∀ a st : Nat, evalTermPure (consEnv a (consEnv st ρ)) stepSt = Nat.min (st + 1) bd := fun a st => by
    have hsren : evalTerm defaultOracleFamily (consEnv a (consEnv st ρ)) (s.rename (fun i => i.succ.succ)) =
        encSeq xs := by rw [evalTerm_rename]; exact hxs
    simp only [stepSt, evalTermPure_minTerm, evalTermPure_succTerm, evalTermPure_var]
    rw [evalTermPure, evalTerm_bitLenTerm, hsren]; rfl
  have hfold := evalTermPure_seqFoldTerm ρ s xs hxs zeroTerm stepSt (bitLenTerm s) bd
    (by simp only [evalTermPure, evalTerm_bitLenTerm]; exact congrArg bitLen hxs) (Nat.zero_le _)
    (fun a st _ => by rw [hstep]; exact Nat.min_le_right _ _)
  have hlen : ∀ (ys : List Nat) (st : Nat), st + ys.length ≤ bd →
      ys.foldl (fun acc a => evalTermPure (consEnv a (consEnv acc ρ)) stepSt) st = st + ys.length := fun ys => by
    induction ys with
    | nil => intro st _; rfl
    | cons a rest ih =>
        intro st hst; simp only [List.foldl_cons, List.length_cons] at hst ⊢
        rw [hstep, show Nat.min (st + 1) bd = st + 1 from Nat.min_eq_left (by omega), ih (st + 1) (by omega)]; omega
  change evalTermPure ρ (seqFoldTerm s zeroTerm stepSt (bitLenTerm s)) = _
  rw [hfold, evalTermPure_zeroTerm, hlen xs 0 (by have := three_mul_length_le_bitLen_encSeq xs; simp [bd]; omega),
    Nat.zero_add]
/-- Pure `PV₁` universal quantifier over encoded sequence `s`: returns `1` iff every `a ∈ decSeq s` satisfies `p`. -/
def seqAllTerm {ctx : Nat} (p : PV1SharpFormula (ctx + 1)) (s : PV1Term false ctx) : PV1Term false ctx :=
  seqFoldTerm s oneTerm (condSharp (p.rename (Fin.cases 0 (fun i => i.succ.succ))) (.var 1) zeroTerm) oneTerm
/-- Sharply bounded predicate testing `∀ a ∈ decSeq s, p(a)`. -/
def seqAllForm {ctx : Nat} (p : PV1SharpFormula (ctx + 1)) (s : PV1Term false ctx) : PV1SharpFormula ctx :=
  .eq (seqAllTerm p s) oneTerm
/-- Sharply bounded predicate testing `∃ a ∈ decSeq s, p(a)`. -/
def seqAnyForm {ctx : Nat} (p : PV1SharpFormula (ctx + 1)) (s : PV1Term false ctx) : PV1SharpFormula ctx :=
  .neg (seqAllForm (.neg p) s)
/-- Sharply bounded membership predicate `x ∈ decSeq s`. -/
def seqMemForm {ctx : Nat} (x s : PV1Term false ctx) : PV1SharpFormula ctx :=
  seqAnyForm (.eq (.var 0) (x.rename Fin.succ)) s
/-- Evaluation of `seqAllTerm` on `encSeq xs`. -/
theorem evalTermPure_seqAllTerm {ctx : Nat} (ρ : Fin ctx → Nat) (p : PV1SharpFormula (ctx + 1))
    (s : PV1Term false ctx) (xs : List Nat) (hxs : evalTermPure ρ s = encSeq xs) :
    evalTermPure ρ (seqAllTerm p s) = if xs.all (fun a => evalSharp (consEnv a ρ) p) then 1 else 0 := by
  let step := condSharp (p.rename (Fin.cases 0 (fun i => i.succ.succ))) (.var 1) zeroTerm
  have hstep : ∀ a st : Nat,
      evalTermPure (consEnv a (consEnv st ρ)) step = if evalSharp (consEnv a ρ) p = true then st else 0 :=
    fun a st => by simp only [step, evalTermPure_condSharp, evalSharp_rename_var0_succ2 a st ρ p,
      evalTermPure_var, evalTermPure_zeroTerm]; rfl
  have hfold := evalTermPure_seqFoldTerm ρ s xs hxs oneTerm step oneTerm 1 rfl (Nat.le_refl 1)
    (fun a st _ => by rw [hstep]; split_ifs <;> omega)
  have hspec : ∀ (ys : List Nat) (st : Nat), st ≤ 1 →
      ys.foldl (fun acc a => evalTermPure (consEnv a (consEnv acc ρ)) step) st =
        if st = 1 ∧ ys.all (fun a => evalSharp (consEnv a ρ) p) then 1 else 0 := fun ys => by
    induction ys with
    | nil => intro st hst; simp only [List.foldl_nil, List.all_nil]
             rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hst with rfl | rfl <;> rfl
    | cons a rest ih => intro st hst; simp only [List.foldl_cons, List.all_cons, Bool.and_eq_true]; rw [hstep]
                        cases evalSharp (consEnv a ρ) p <;> simp [ih 0 (Nat.zero_le 1), ih st hst]
  change evalTermPure ρ (seqFoldTerm s oneTerm step oneTerm) = _
  rw [hfold, evalTermPure_oneTerm, hspec xs 1 (Nat.le_refl 1)]; simp only [true_and]
/-- Choice-free evaluation of `seqAllForm` on `encSeq xs`. -/
theorem evalSharp_seqAllForm_iff {ctx : Nat} (ρ : Fin ctx → Nat) (p : PV1SharpFormula (ctx + 1))
    (s : PV1Term false ctx) (xs : List Nat) (hxs : evalTermPure ρ s = encSeq xs) :
    evalSharp ρ (seqAllForm p s) = true ↔ ∀ a ∈ xs, evalSharp (consEnv a ρ) p = true := by
  simp only [seqAllForm, evalSharp, decide_eq_true_eq, evalTermPure_oneTerm, evalTermPure_seqAllTerm ρ p s xs hxs]
  cases hall : xs.all (fun a => evalSharp (consEnv a ρ) p)
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_ne_one, false_iff, not_forall]
    rcases Nat.eq_zero_or_pos (xs.filter (fun a => !evalSharp (consEnv a ρ) p)).length with h0 | hpos
    · exfalso; have hnil := List.eq_nil_of_length_eq_zero h0
      have ht : xs.all (fun a => evalSharp (consEnv a ρ) p) = true := List.all_eq_true.mpr fun a ha => by
        cases hp : evalSharp (consEnv a ρ) p
        · exact absurd (hnil ▸ List.mem_filter.mpr ⟨ha, by simp [hp]⟩) (by simp)
        · rfl
      rw [ht] at hall; cases hall
    · obtain ⟨a, ha, hfa⟩ := exists_mem_of_filter_length_pos hpos; exact ⟨a, ha, fun h => by rw [h] at hfa; cases hfa⟩
  · simpa only [↓reduceIte, true_iff] using List.all_eq_true.mp hall
/-- Choice-free evaluation of `seqAnyForm` on `encSeq xs`. -/
theorem evalSharp_seqAnyForm_iff {ctx : Nat} (ρ : Fin ctx → Nat) (p : PV1SharpFormula (ctx + 1))
    (s : PV1Term false ctx) (xs : List Nat) (hxs : evalTermPure ρ s = encSeq xs) :
    evalSharp ρ (seqAnyForm p s) = true ↔ ∃ a ∈ xs, evalSharp (consEnv a ρ) p = true := by
  dsimp only [seqAnyForm, evalSharp]; rw [Bool.not_eq_true']; constructor
  · intro hf; rcases Nat.eq_zero_or_pos (xs.filter (fun a => evalSharp (consEnv a ρ) p)).length with h0 | hpos
    · exfalso; have hnil := List.eq_nil_of_length_eq_zero h0
      have hall : evalSharp ρ (seqAllForm (.neg p) s) = true :=
        (evalSharp_seqAllForm_iff ρ (.neg p) s xs hxs).mpr fun a ha => by
          dsimp only [evalSharp]; rw [Bool.not_eq_true']; cases hp : evalSharp (consEnv a ρ) p
          · rfl
          · exact absurd (hnil ▸ List.mem_filter.mpr ⟨ha, hp⟩) (by simp)
      rw [hall] at hf; cases hf
    · exact exists_mem_of_filter_length_pos hpos
  · rintro ⟨a, ha, hpa⟩; cases hall : evalSharp ρ (seqAllForm (.neg p) s)
    · rfl
    · have hneg := (evalSharp_seqAllForm_iff ρ (.neg p) s xs hxs).mp hall a ha
      dsimp only [evalSharp] at hneg; rw [hpa] at hneg; cases hneg
/-- Evaluation of `seqMemForm` on `encSeq xs`: `true ↔ eval x ∈ xs`. -/
theorem evalSharp_seqMemForm_iff {ctx : Nat} (ρ : Fin ctx → Nat) (x s : PV1Term false ctx) (xs : List Nat)
    (hxs : evalTermPure ρ s = encSeq xs) : evalSharp ρ (seqMemForm x s) = true ↔ evalTermPure ρ x ∈ xs := by
  rw [seqMemForm, evalSharp_seqAnyForm_iff ρ (.eq (.var 0) (x.rename Fin.succ)) s xs hxs]; constructor
  · rintro ⟨a, ha, hpa⟩; simp only [evalSharp, decide_eq_true_eq, evalTermPure_var, consEnv_zero,
    evalTermPure_weaken] at hpa; exact hpa ▸ ha
  · intro hx; refine ⟨evalTermPure ρ x, hx, ?_⟩
    simp only [evalSharp, decide_eq_true_eq, evalTermPure_var, consEnv_zero, evalTermPure_weaken]
/-- `onesWord (bitLen (encSeq xs))` dominates `encSeq ys` whenever `bitLen (encSeq ys) ≤ B`. -/
theorem encSeq_le_onesWord_of_bitLen_le (ys : List Nat) (B : Nat) (hle : bitLen (encSeq ys) ≤ B) :
    encSeq ys ≤ onesWord B := by
  have hlt := lt_two_pow_bitLen (encSeq ys)
  have hpow : 2 ^ bitLen (encSeq ys) ≤ 2 ^ B := Nat.pow_le_pow_right (Nat.le_succ 1) hle; unfold onesWord; omega
/-- Shared `List.foldl` builder for `seqConsNat` loops in `seqRevAppendTerm` and `seqMapTerm`. -/
theorem foldl_min_seqCons_map_spec (g : Nat → Nat) (expVal : Nat) :
    ∀ (ys acc : List Nat), bitLen (encSeq (ys.map g)) + bitLen (encSeq acc) ≤ expVal →
      ys.foldl (fun st a => Nat.min (seqConsNat (g a) st) (onesWord expVal)) (encSeq acc) =
        encSeq ((ys.map g).reverse ++ acc)
  | [], _, _ => rfl
  | a :: rest, acc, hfit => by
      simp only [List.map_cons, encSeq, bitLen_seqConsNat] at hfit
      have hmin : Nat.min (seqConsNat (g a) (encSeq acc)) (onesWord expVal) = seqConsNat (g a) (encSeq acc) :=
        Nat.min_eq_left (encSeq_le_onesWord_of_bitLen_le (g a :: acc) expVal
          (by simp only [encSeq, bitLen_seqConsNat]; omega))
      simp only [List.foldl_cons, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append, hmin]
      rw [← show encSeq (g a :: acc) = seqConsNat (g a) (encSeq acc) from rfl]
      exact foldl_min_seqCons_map_spec g expVal rest (g a :: acc)
        (by simp only [encSeq, bitLen_seqConsNat]; omega)
/-- Pure `PV₁` reverse-prepend fold `seqRevAppendTerm s init bd`. -/
def seqRevAppendTerm {ctx : Nat} (s init bd : PV1Term false ctx) : PV1Term false ctx :=
  seqFoldTerm s init (minTerm (seqConsTerm (.var 0) (.var 1)) (bd.rename (fun i => i.succ.succ))) bd
/-- Exact bit-length additivity of `encSeq (u ++ v)`. -/
theorem bitLen_encSeq_append (u v : List Nat) : bitLen (encSeq (u ++ v)) = bitLen (encSeq u) + bitLen (encSeq v) := by
  induction u with
  | nil => simp [encSeq, bitLen_zero]
  | cons x us ih => simp only [List.cons_append, encSeq, bitLen_seqConsNat, ih]; omega
/-- Helper: bit-length of `encSeq xs.reverse` equals bit-length of `encSeq xs`. -/
theorem bitLen_encSeq_reverse : ∀ xs : List Nat, bitLen (encSeq xs.reverse) = bitLen (encSeq xs)
  | [] => rfl
  | a :: rest => by simp only [List.reverse_cons, bitLen_encSeq_append, bitLen_encSeq_reverse rest, encSeq,
      bitLen_seqConsNat, bitLen_zero]; omega
/-- Evaluation of `seqRevAppendTerm s init bd` when `bd = onesWord B` bounds `xs.reverse ++ initList`. -/
theorem evalTermPure_seqRevAppendTerm {ctx : Nat} (ρ : Fin ctx → Nat) (s init bd : PV1Term false ctx)
    (xs initList : List Nat) (B : Nat) (hxs : evalTermPure ρ s = encSeq xs)
    (hinit : evalTermPure ρ init = encSeq initList) (hbd : evalTermPure ρ bd = onesWord B)
    (hfit : bitLen (encSeq xs) + bitLen (encSeq initList) ≤ B) :
    evalTermPure ρ (seqRevAppendTerm s init bd) = encSeq (xs.reverse ++ initList) := by
  let step := minTerm (seqConsTerm (.var 0) (.var 1)) (bd.rename (fun i => i.succ.succ))
  have hstep : ∀ a st : Nat,
      evalTermPure (consEnv a (consEnv st ρ)) step = Nat.min (seqConsNat a st) (onesWord B) := fun a st => by
    simp only [step, evalTermPure_minTerm, evalTermPure_seqConsTerm, evalTermPure_var,
      evalTermPure_rename_succ2 a st ρ bd, hbd]; rfl
  have hfold := evalTermPure_seqFoldTerm ρ s xs hxs init step bd (onesWord B) hbd
    (hinit ▸ encSeq_le_onesWord_of_bitLen_le _ _ (by omega)) (fun a st _ => by rw [hstep]; exact Nat.min_le_right _ _)
  have hrun := foldl_min_seqCons_map_spec id B xs initList (by simpa [List.map_id] using hfit)
  change evalTermPure ρ (seqFoldTerm s init step bd) = _; rw [hfold, hinit]
  simpa only [id_eq, List.map_id, hstep] using hrun
/-- Pure `PV₁` sequence reversal (`xs.reverse` on `s = encSeq xs`). -/
def seqRevTerm {ctx : Nat} (s : PV1Term false ctx) : PV1Term false ctx := seqRevAppendTerm s zeroTerm (onesLenTerm s)
/-- `seqRevTerm s` evaluates to `encSeq xs.reverse` when `eval s = encSeq xs`. -/
@[simp] theorem evalTermPure_seqRevTerm {ctx : Nat} (ρ : Fin ctx → Nat) (s : PV1Term false ctx) (xs : List Nat)
    (hxs : evalTermPure ρ s = encSeq xs) : evalTermPure ρ (seqRevTerm s) = encSeq xs.reverse := by
  change evalTermPure ρ (seqRevAppendTerm s zeroTerm (onesLenTerm s)) = _
  simpa only [List.append_nil] using evalTermPure_seqRevAppendTerm ρ s zeroTerm (onesLenTerm s) xs []
    (bitLen (encSeq xs)) hxs rfl (by simp only [evalTermPure_onesLenTerm, hxs])
    (by simp only [encSeq, bitLen_zero, Nat.add_zero, Nat.le_refl])
/-- Pure `PV₁` bound `2 ^ (bitLen s₁ + bitLen s₂) - 1` for sequence concatenation. -/
def seqAppendBoundTerm {ctx : Nat} (s₁ s₂ : PV1Term false ctx) : PV1Term false ctx :=
  predTerm (.app shlPV1 (vec2 s₁ (twoPowTerm s₂)))
/-- `seqAppendBoundTerm s₁ s₂` evaluates to `onesWord (bitLen s₁ + bitLen s₂)`. -/
@[simp] theorem evalTermPure_seqAppendBoundTerm {ctx : Nat} (ρ : Fin ctx → Nat) (s₁ s₂ : PV1Term false ctx) :
    evalTermPure ρ (seqAppendBoundTerm s₁ s₂) = onesWord (bitLen (evalTermPure ρ s₁) + bitLen (evalTermPure ρ s₂)) := by
  simp only [seqAppendBoundTerm, evalTermPure, evalTerm_predTerm, evalTerm, evalPV1_shlPV1, vec2, Fin.val_zero,
    Fin.val_one, ↓reduceIte, Nat.one_ne_zero, evalTerm_twoPowTerm]
  unfold onesWord; rw [← Nat.pow_add, Nat.add_comm]
/-- Pure `PV₁` sequence concatenation (`xs ++ ys` on `s₁ = encSeq xs, s₂ = encSeq ys`). -/
def seqAppendTerm {ctx : Nat} (s₁ s₂ : PV1Term false ctx) : PV1Term false ctx :=
  seqRevAppendTerm (seqRevTerm s₁) s₂ (seqAppendBoundTerm s₁ s₂)
/-- `seqAppendTerm s₁ s₂` evaluates to `encSeq (xs ++ ys)`. -/
@[simp] theorem evalTermPure_seqAppendTerm {ctx : Nat} (ρ : Fin ctx → Nat) (s₁ s₂ : PV1Term false ctx)
    (xs ys : List Nat) (hxs : evalTermPure ρ s₁ = encSeq xs) (hys : evalTermPure ρ s₂ = encSeq ys) :
    evalTermPure ρ (seqAppendTerm s₁ s₂) = encSeq (xs ++ ys) := by
  dsimp only [seqAppendTerm]
  rw [evalTermPure_seqRevAppendTerm ρ (seqRevTerm s₁) s₂ (seqAppendBoundTerm s₁ s₂) xs.reverse ys
    (bitLen (encSeq xs) + bitLen (encSeq ys)) (evalTermPure_seqRevTerm ρ s₁ xs hxs) hys
    (by rw [evalTermPure_seqAppendBoundTerm, hxs, hys]) (by rw [bitLen_encSeq_reverse]), List.reverse_reverse]
/-- Pure `PV₁` sequence filter (`xs.filter p` on `s = encSeq xs`). -/
def seqFilterTerm {ctx : Nat} (p : PV1SharpFormula (ctx + 1)) (s : PV1Term false ctx) : PV1Term false ctx :=
  let push := minTerm (seqConsTerm (.var 0) (.var 1)) (onesLenTerm (s.rename (fun i => i.succ.succ)))
  seqRevTerm (seqFoldTerm s zeroTerm (condSharp (p.rename (Fin.cases 0 (fun i => i.succ.succ))) push (.var 1))
    (onesLenTerm s))
/-- Helper: bit-length of `encSeq (xs.filter f)` never exceeds bit-length of `encSeq xs`. -/
theorem bitLen_encSeq_filter_le (f : Nat → Bool) : ∀ xs : List Nat, bitLen (encSeq (xs.filter f)) ≤ bitLen (encSeq xs)
  | [] => Nat.le_refl _
  | a :: rest => by
      have ih := bitLen_encSeq_filter_le f rest; simp only [List.filter_cons]
      cases f a <;> simp only [encSeq, bitLen_seqConsNat, ↓reduceIte, Bool.false_eq_true] <;> omega
/-- `seqFilterTerm p s` evaluates to `encSeq (xs.filter (fun a => evalSharp (consEnv a ρ) p))`. -/
@[simp] theorem evalTermPure_seqFilterTerm {ctx : Nat} (ρ : Fin ctx → Nat) (p : PV1SharpFormula (ctx + 1))
    (s : PV1Term false ctx) (xs : List Nat) (hxs : evalTermPure ρ s = encSeq xs) :
    evalTermPure ρ (seqFilterTerm p s) = encSeq (xs.filter (fun a => evalSharp (consEnv a ρ) p)) := by
  let bdVal := onesWord (bitLen (encSeq xs))
  let push := minTerm (seqConsTerm (.var 0) (.var 1)) (onesLenTerm (s.rename (fun i => i.succ.succ)))
  let step := condSharp (p.rename (Fin.cases 0 (fun i => i.succ.succ))) push (.var 1)
  have hstep : ∀ a st : Nat, evalTermPure (consEnv a (consEnv st ρ)) step =
      if evalSharp (consEnv a ρ) p = true then Nat.min (seqConsNat a st) bdVal else st := fun a st => by
    have hp := evalSharp_rename_var0_succ2 a st ρ p
    have hsren : evalTermPure (consEnv a (consEnv st ρ)) (onesLenTerm (s.rename (fun i => i.succ.succ))) = bdVal := by
      rw [evalTermPure_onesLenTerm, evalTermPure_rename_succ2, hxs]
    simp only [step, push, evalTermPure_condSharp, hp, evalTermPure_minTerm, evalTermPure_seqConsTerm, evalTermPure_var,
      hsren]; rfl
  have hfold := evalTermPure_seqFoldTerm ρ s xs hxs zeroTerm step (onesLenTerm s) bdVal
    (by rw [evalTermPure_onesLenTerm, hxs]) (Nat.zero_le _)
    (fun a st hst => by rw [hstep]; split_ifs <;> [exact Nat.min_le_right _ _; exact hst])
  let pred : Nat → Bool := fun a => evalSharp (consEnv a ρ) p
  have hrun : ∀ (ys acc : List Nat), bitLen (encSeq ys) + bitLen (encSeq acc) ≤ bitLen (encSeq xs) →
      ys.foldl (fun st a => evalTermPure (consEnv a (consEnv st ρ)) step) (encSeq acc) =
        encSeq ((ys.filter pred).reverse ++ acc) := fun ys => by
    induction ys with
    | nil => intro _ _; rfl | cons a rest ih =>
      intro acc hacc; simp only [List.foldl_cons, List.filter_cons]; rw [hstep]; cases ha : pred a
      · simp only [pred, ha, Bool.false_eq_true, ↓reduceIte]
        exact ih acc (by simp only [encSeq, bitLen_seqConsNat] at hacc ⊢; omega)
      · have hmin : Nat.min (seqConsNat a (encSeq acc)) bdVal = seqConsNat a (encSeq acc) := Nat.min_eq_left
          (encSeq_le_onesWord_of_bitLen_le (a :: acc) _ (by simp only [encSeq, bitLen_seqConsNat] at hacc ⊢; omega))
        simp only [pred, ha, ↓reduceIte, hmin, List.reverse_cons, List.append_assoc, List.singleton_append]
        rw [← show encSeq (a :: acc) = seqConsNat a (encSeq acc) from rfl]
        exact ih (a :: acc) (by simp only [encSeq, bitLen_seqConsNat] at hacc ⊢; omega)
  have heq : evalTermPure ρ (seqFoldTerm s zeroTerm step (onesLenTerm s)) = encSeq (xs.filter pred).reverse := by
    rw [hfold, evalTermPure_zeroTerm, show (0 : Nat) = encSeq [] from rfl,
      hrun xs [] (by simp [encSeq, bitLen_zero]), List.append_nil]
  change evalTermPure ρ (seqRevTerm (seqFoldTerm s zeroTerm step (onesLenTerm s))) = _
  rw [evalTermPure_seqRevTerm ρ _ (xs.filter pred).reverse heq, List.reverse_reverse]
/-- Pure `PV₁` polynomial bound `2 ^ (bitLen s * (3 * bitLen elemBound + 4)) - 1` for `seqMapTerm`. -/
def seqMapBoundTerm {ctx : Nat} (s elemBound : PV1Term false ctx) : PV1Term false ctx :=
  predTerm (.app .smash (vec2 s (.app .smash (vec2 (constTerm 7) (s1Term elemBound)))))
/-- `seqMapBoundTerm` evaluates to `onesWord (bitLen s * (3 * (bitLen elemBound + 1) + 1))`. -/
theorem evalTermPure_seqMapBoundTerm {ctx : Nat} (ρ : Fin ctx → Nat) (s elemBound : PV1Term false ctx) :
    evalTermPure ρ (seqMapBoundTerm s elemBound) =
      onesWord (bitLen (evalTermPure ρ s) * (3 * (bitLen (evalTermPure ρ elemBound) + 1) + 1)) := by
  simp only [seqMapBoundTerm, evalTermPure, evalTerm_predTerm, evalTerm, evalPV1, vec2, Fin.val_zero, Fin.val_one,
    ↓reduceIte, Nat.one_ne_zero, evalTerm_constTerm, evalTerm_s1Term, smash, bitLen_s1, bitLen_seven, bitLen_two_pow_eq,
    onesWord]
/-- Pure `PV₁` sequence map (`xs.map f` on `s = encSeq xs`), bounded by `seqMapBoundTerm s elemBound`. -/
def seqMapTerm {ctx : Nat} (f : PV1Term false (ctx + 1)) (s elemBound : PV1Term false ctx) : PV1Term false ctx :=
  let bd := seqMapBoundTerm s elemBound
  seqRevTerm (seqFoldTerm s zeroTerm (minTerm (seqConsTerm (f.subst (Fin.cases (.var 0) (fun i => .var i.succ.succ)))
    (.var 1)) (bd.rename (fun i => i.succ.succ))) bd)
/-- Helper: bit-length of mapped list `(ys.map g)` bounded by `ys.length * (2 * |B| + 3)`. -/
theorem bitLen_encSeq_map_le (g : Nat → Nat) (B : Nat) : ∀ ys : List Nat,
    (∀ a ∈ ys, g a ≤ B) → bitLen (encSeq (ys.map g)) ≤ ys.length * (2 * bitLen B + 3)
  | [], _ => by simp [encSeq, bitLen_zero]
  | a :: rest, h => by
      have := bitLen_mono (h a List.mem_cons_self)
      have := bitLen_encSeq_map_le g B rest (fun x hx => h x (List.mem_cons_of_mem a hx))
      simp only [List.map_cons, encSeq, bitLen_seqConsNat, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
/-- `seqMapTerm f s elemBound` evaluates to `encSeq (xs.map (fun a => eval (consEnv a ρ) f))`. -/
theorem evalTermPure_seqMapTerm {ctx : Nat} (ρ : Fin ctx → Nat) (f : PV1Term false (ctx + 1))
    (s elemBound : PV1Term false ctx) (xs : List Nat) (hxs : evalTermPure ρ s = encSeq xs)
    (hf : ∀ a ∈ xs, evalTermPure (consEnv a ρ) f ≤ evalTermPure ρ elemBound) :
    evalTermPure ρ (seqMapTerm f s elemBound) = encSeq (xs.map (fun a => evalTermPure (consEnv a ρ) f)) := by
  let B := evalTermPure ρ elemBound; let expVal := bitLen (encSeq xs) * (3 * (bitLen B + 1) + 1)
  let bdVal := onesWord expVal; let bd := seqMapBoundTerm s elemBound; let g := fun a => evalTermPure (consEnv a ρ) f
  let push := minTerm (seqConsTerm (f.subst (Fin.cases (.var 0) (fun i => .var i.succ.succ))) (.var 1))
    (bd.rename (fun i => i.succ.succ))
  have hstep : ∀ a st : Nat, evalTermPure (consEnv a (consEnv st ρ)) push = Nat.min (seqConsNat (g a) st) bdVal :=
    fun a st => by
      have hf' : evalTermPure (consEnv a (consEnv st ρ))
          (f.subst (Fin.cases (.var 0) (fun i => .var i.succ.succ))) = g a := by
        rw [evalTermPure_subst]; congr 1; funext i; cases i using Fin.cases <;> rfl
      have hbd_ren : evalTermPure (consEnv a (consEnv st ρ)) (bd.rename (fun i => i.succ.succ)) = bdVal := by
        rw [evalTermPure_rename]; exact (evalTermPure_seqMapBoundTerm ρ s elemBound).trans (by rw [hxs])
      simp only [push, evalTermPure_minTerm, evalTermPure_seqConsTerm, hf', evalTermPure_var, hbd_ren]; rfl
  have hfold := evalTermPure_seqFoldTerm ρ s xs hxs zeroTerm push bd bdVal (by rw [evalTermPure_seqMapBoundTerm, hxs])
    (Nat.zero_le _) (fun a st _ => by rw [hstep]; exact Nat.min_le_right _ _)
  have hexp_fit : bitLen (encSeq (xs.map g)) + bitLen (encSeq []) ≤ expVal := by
    have hmap := bitLen_encSeq_map_le g B xs hf; have hlen := three_mul_length_le_bitLen_encSeq xs
    have hmul : xs.length * (2 * bitLen B + 3) ≤ expVal := Nat.le_trans (Nat.mul_le_mul_left _
      (by omega : 2 * bitLen B + 3 ≤ 3 * (bitLen B + 1) + 1)) (Nat.mul_le_mul_right _ (by omega))
    simp only [encSeq, bitLen_zero, Nat.add_zero]; exact Nat.le_trans hmap hmul
  have heq : evalTermPure ρ (seqFoldTerm s zeroTerm push bd) = encSeq (xs.map g).reverse := by
    rw [hfold, evalTermPure_zeroTerm, show (0 : Nat) = encSeq [] from rfl,
      show (fun st a => evalTermPure (consEnv a (consEnv st ρ)) push) =
        (fun st a => Nat.min (seqConsNat (g a) st) (onesWord expVal)) from funext fun s => funext fun a => hstep a s,
      foldl_min_seqCons_map_spec g expVal xs [] hexp_fit, List.append_nil]
  dsimp only [seqMapTerm]; rw [evalTermPure_seqRevTerm ρ _ (xs.map g).reverse heq, List.reverse_reverse]
/-- Every element of a list `xs` is bounded by `encSeq xs`. -/
theorem mem_le_encSeq : ∀ (xs : List Nat) {a : Nat}, a ∈ xs → a ≤ encSeq xs
  | [], _, h => nomatch h
  | b :: rest, a, h => by
      rcases List.mem_cons.mp h with rfl | h'
      · unfold encSeq seqConsNat; have hdec := decBitsNat_le (encBitsNat a); rw [decBitsNat_encBitsNat] at hdec
        have hmul : encBitsNat a ≤ (4 * encBitsNat a) * 2 ^ bitLen (encSeq rest) :=
          Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.one_le_two_pow (n := bitLen (encSeq rest)))); omega
      · exact Nat.le_trans (mem_le_encSeq rest h') (Nat.le_of_lt (lt_seqConsNat_right b (encSeq rest)))
/-- Pure `Nat` sorted-deduplicating insertion into a list. -/
def insSortedNat (x : Nat) : List Nat → List Nat
  | [] => [x] | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: insSortedNat x ys
/-- Pure `Nat` sorted deduplication via `insSortedNat`. -/
def sortDedupNat (xs : List Nat) : List Nat := xs.foldl (fun acc x => insSortedNat x acc) []
/-- Membership equivalence for `insSortedNat`. -/
theorem mem_insSortedNat {x z : Nat} : ∀ ys : List Nat, z ∈ insSortedNat x ys ↔ z = x ∨ z ∈ ys
  | [] => by simp [insSortedNat]
  | y :: ys => by
      simp only [insSortedNat]; by_cases hlt : x < y <;> by_cases heq : x = y
      · subst heq; omega
      · simp only [hlt, ↓reduceIte, List.mem_cons]
      · subst heq; simp only [Nat.lt_irrefl, ↓reduceIte, List.mem_cons]; tauto
      · simp only [hlt, heq, ↓reduceIte, List.mem_cons, mem_insSortedNat ys]; tauto
/-- Strict sortedness preservation for `insSortedNat`. -/
theorem pairwise_insSortedNat (x : Nat) : ∀ {ys : List Nat}, ys.Pairwise (· < ·) → (insSortedNat x ys).Pairwise (· < ·)
  | [], _ => by simp [insSortedNat]
  | y :: ys, h => by
      rw [List.pairwise_cons] at h; simp only [insSortedNat]; by_cases hlt : x < y
      · simp only [hlt, ↓reduceIte, List.pairwise_cons]
        exact ⟨fun z hz => by rcases List.mem_cons.mp hz with rfl | hzs; exact hlt; exact Nat.lt_trans hlt (h.1 z hzs),
          h.1, h.2⟩
      · by_cases heq : x = y
        · subst heq; simp only [Nat.lt_irrefl, ↓reduceIte]; exact List.pairwise_cons.mpr h
        · simp only [hlt, heq, ↓reduceIte, List.pairwise_cons]
          exact ⟨fun z hz => by rcases (mem_insSortedNat ys).mp hz with rfl | hzs; omega; exact h.1 z hzs,
            pairwise_insSortedNat x h.2⟩
/-- Two strictly sorted (`Pairwise (· < ·)`) lists with identical membership are equal. -/
theorem strictSorted_eq_of_mem_iff : ∀ {xs ys : List Nat},
    xs.Pairwise (· < ·) → ys.Pairwise (· < ·) → (∀ z, z ∈ xs ↔ z ∈ ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => by have := (h y).mpr List.mem_cons_self; simp at this
  | x :: _, [], _, _, h => by have := (h x).mp List.mem_cons_self; simp at this
  | x :: xs, y :: ys, hx, hy, h => by
      rw [List.pairwise_cons] at hx hy; have hxy : x = y := by
        rcases List.mem_cons.mp ((h x).mp List.mem_cons_self) with rfl | hxs; rfl
        rcases List.mem_cons.mp ((h y).mpr List.mem_cons_self) with rfl | hys; rfl
        have := hx.1 y hys; have := hy.1 x hxs; omega
      subst hxy; congr 1; refine strictSorted_eq_of_mem_iff hx.2 hy.2 fun z => ?_
      have hzm := h z; simp only [List.mem_cons] at hzm
      exact ⟨fun hz => by have := hx.1 z hz; rcases hzm.mp (Or.inr hz) with rfl | h'; omega; exact h',
        fun hz => by have := hy.1 z hz; rcases hzm.mpr (Or.inr hz) with rfl | h'; omega; exact h'⟩
/-- Membership equivalence for `sortDedupNat`. -/
theorem mem_sortDedupNat {xs : List Nat} {z : Nat} : z ∈ sortDedupNat xs ↔ z ∈ xs := by
  unfold sortDedupNat
  have hgen : ∀ (ys acc : List Nat), z ∈ ys.foldl (fun s x => insSortedNat x s) acc ↔ z ∈ ys ∨ z ∈ acc := fun ys => by
    induction ys with
    | nil => intro acc; simp
    | cons a rest ih => intro acc; simp only [List.foldl_cons, ih, mem_insSortedNat, List.mem_cons]; tauto
  simpa using hgen xs []
/-- Strict sortedness of `sortDedupNat xs`. -/
theorem pairwise_sortDedupNat (xs : List Nat) : (sortDedupNat xs).Pairwise (· < ·) := by
  unfold sortDedupNat; have hgen : ∀ (ys acc : List Nat), acc.Pairwise (· < ·) →
      (ys.foldl (fun s x => insSortedNat x s) acc).Pairwise (· < ·) := fun ys => by
    induction ys with
    | nil => intro acc h; exact h
    | cons a rest ih => intro acc h; simp only [List.foldl_cons]; exact ih _ (pairwise_insSortedNat a h)
  exact hgen xs [] List.Pairwise.nil
/-- Idempotence of `sortDedupNat` on strictly sorted lists. -/
theorem sortDedupNat_eq_self_of_pairwise {xs : List Nat} (h : xs.Pairwise (· < ·)) : sortDedupNat xs = xs :=
  strictSorted_eq_of_mem_iff (pairwise_sortDedupNat xs) h (fun _ => mem_sortDedupNat)
/-- Bit-length bound for `insSortedNat`: `bitLen (encSeq (insSortedNat x ys)) ≤ 2 * |x| + 3 + |encSeq ys|`. -/
theorem bitLen_encSeq_insSortedNat_le (x : Nat) : ∀ ys : List Nat,
    bitLen (encSeq (insSortedNat x ys)) ≤ 2 * bitLen x + 3 + bitLen (encSeq ys)
  | [] => by simp [insSortedNat, encSeq, bitLen_seqConsNat, bitLen_zero]
  | y :: ys => by
      have ih := bitLen_encSeq_insSortedNat_le x ys; simp only [insSortedNat]
      split_ifs <;> simp only [encSeq, bitLen_seqConsNat] at ih ⊢ <;> omega
/-- Pure `PV₁` sorted-deduplicating insertion `seqInsertSortedTerm x s`. -/
def seqInsertSortedTerm {ctx : Nat} (x s : PV1Term false ctx) : PV1Term false ctx :=
  let extBd := onesLenTerm (seqConsTerm x s); let packedBd := pairBoundTerm oneTerm extBd
  let ins := seqHeadTerm (.var 1); let revAcc := seqTailTerm (.var 1); let hd := PV1Term.var (ctx := ctx + 2) 0
  let xRen := x.rename (fun i => i.succ.succ); let extRen := extBd.rename (fun i => i.succ.succ)
  let pushHd := minTerm (seqConsTerm hd revAcc) extRen
  let pushXThenHd := minTerm (seqConsTerm hd (minTerm (seqConsTerm xRen revAcc) extRen)) extRen
  let step := condSharp (.eq ins oneTerm) (seqConsTerm oneTerm pushHd)
    (condSharp (.neg (.le hd xRen)) (seqConsTerm oneTerm pushXThenHd)
      (condSharp (.eq xRen hd) (seqConsTerm oneTerm pushHd) (seqConsTerm zeroTerm pushHd)))
  let foldRes := seqFoldTerm s (seqConsTerm zeroTerm zeroTerm) step packedBd
  seqRevTerm (condSharp (.eq (seqHeadTerm foldRes) oneTerm) (seqTailTerm foldRes) (seqConsTerm x (seqTailTerm foldRes)))
/-- Helper: once insertion flag is `true`, remaining `insSortedNat` pass elements simply push onto `acc`. -/
theorem seqInsertSorted_fold_true (x : Nat) : ∀ (zs acc : List Nat), zs.foldl (fun (st : Bool × List Nat) z =>
      if st.1 then (true, z :: st.2) else if x < z then (true, z :: x :: st.2)
      else if x = z then (true, z :: st.2) else (false, z :: st.2)) (true, acc) =
    (true, zs.reverse ++ acc)
  | [], _ => rfl
  | b :: bs, acc => by simp; exact seqInsertSorted_fold_true x bs (b :: acc)
/-- Helper for 1-pass `insSortedNat` fold: splits `ys` into `(ins, revAcc)` and recovers `insSortedNat x ys`. -/
theorem seqInsertSorted_pass_spec (x : Nat) : ∀ (ys pref : List Nat), ys.foldl (fun (st : Bool × List Nat) y =>
      if st.1 then (true, y :: st.2) else if x < y then (true, y :: x :: st.2)
      else if x = y then (true, y :: st.2) else (false, y :: st.2)) (false, pref) =
    (true, (insSortedNat x ys).reverse ++ pref) ∨ (ys.foldl (fun (st : Bool × List Nat) y =>
      if st.1 then (true, y :: st.2) else if x < y then (true, y :: x :: st.2)
      else if x = y then (true, y :: st.2) else (false, y :: st.2)) (false, pref) =
      (false, ys.reverse ++ pref) ∧ insSortedNat x ys = ys ++ [x]) := fun ys => by
  induction ys with
  | nil => intro pref; right; exact ⟨rfl, rfl⟩
  | cons y rest ih =>
      intro pref; simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte, insSortedNat]; by_cases hlt : x < y
      · left; simp only [hlt, ↓reduceIte]; exact (seqInsertSorted_fold_true x rest (y :: x :: pref)).trans (by simp)
      · by_cases heq : x = y
        · left; subst heq; simp [seqInsertSorted_fold_true]
        · simp only [hlt, heq, ↓reduceIte]; rcases ih (y :: pref) with hl | ⟨hr1, hr2⟩
          · left; simpa using hl
          · right; exact ⟨by simpa using hr1, by rw [hr2, List.cons_append]⟩
/-- Evaluation of `seqInsertSortedTerm x s` on `encSeq ys` produces `encSeq (insSortedNat (eval x) ys)`. -/
@[simp] theorem evalTermPure_seqInsertSortedTerm {ctx : Nat} (ρ : Fin ctx → Nat) (x s : PV1Term false ctx)
    (ys : List Nat) (hys : evalTermPure ρ s = encSeq ys) :
    evalTermPure ρ (seqInsertSortedTerm x s) = encSeq (insSortedNat (evalTermPure ρ x) ys) := by
  let xv := evalTermPure ρ x; let B := bitLen (encSeq (xv :: ys)); let extVal := onesWord B
  let extBd := onesLenTerm (seqConsTerm x s); let packedBd := pairBoundTerm oneTerm extBd
  let pb := evalTermPure ρ packedBd; let xr := x.rename (·.succ.succ); let er := extBd.rename (·.succ.succ)
  let pushHd := minTerm (seqConsTerm (.var 0) (seqTailTerm (.var 1))) er
  let pushXThenHd := minTerm (seqConsTerm (.var 0) (minTerm (seqConsTerm xr (seqTailTerm (.var 1))) er)) er
  let step := condSharp (.eq (seqHeadTerm (.var 1)) oneTerm) (seqConsTerm oneTerm pushHd)
    (condSharp (.neg (.le (.var 0) xr)) (seqConsTerm oneTerm pushXThenHd)
      (condSharp (.eq xr (.var 0)) (seqConsTerm oneTerm pushHd) (seqConsTerm zeroTerm pushHd)))
  have hext : evalTermPure ρ extBd = extVal := by
    simp only [extBd, evalTermPure_onesLenTerm, evalTermPure_seqConsTerm, hys, extVal, B]; rfl
  have hstep : ∀ a p : Nat, evalTermPure (consEnv a (consEnv p ρ)) step =
      let pH := Nat.min (seqConsNat a (sndEncNat p)) extVal
      let pXH := Nat.min (seqConsNat a (Nat.min (seqConsNat xv (sndEncNat p)) extVal)) extVal
      if fstNat p = 1 then seqConsNat 1 pH else if xv < a then seqConsNat 1 pXH
      else if xv = a then seqConsNat 1 pH else seqConsNat 0 pH := fun a p => by
    have hxren : evalTermPure (consEnv a (consEnv p ρ)) xr = xv := by rw [evalTermPure_rename]; rfl
    have hext_r : evalTermPure (consEnv a (consEnv p ρ)) er = extVal := by rw [evalTermPure_rename]; exact hext
    have h0c : consEnv a (consEnv p ρ) 0 = a := rfl; have h1c : consEnv a (consEnv p ρ) 1 = p := rfl
    simp only [step, pushHd, pushXThenHd, evalTermPure_condSharp, evalSharp, evalTermPure_seqHeadTerm,
      evalTermPure_seqTailTerm, evalTermPure_oneTerm, evalTermPure_zeroTerm, evalTermPure_seqConsTerm,
      evalTermPure_minTerm, evalTermPure_var, h0c, h1c, hxren, hext_r, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, Nat.not_le]
  have hinit_bd : evalTermPure ρ (seqConsTerm zeroTerm zeroTerm) ≤ pb := by
    rw [evalTermPure_seqConsTerm, evalTermPure_zeroTerm]
    exact seqConsNat_le_eval_pairBoundTerm defaultOracleFamily ρ oneTerm extBd (Nat.zero_le 1) (Nat.zero_le _)
  have hstep_bd : ∀ a p : Nat, p ≤ pb → evalTermPure (consEnv a (consEnv p ρ)) step ≤ pb := fun a p _ => by
    rw [hstep]; dsimp only; split_ifs <;> exact seqConsNat_le_eval_pairBoundTerm defaultOracleFamily ρ oneTerm extBd
      (by rw [show evalTerm defaultOracleFamily ρ oneTerm = 1 from evalTermPure_oneTerm ρ]; try decide)
      (le_trans (Nat.min_le_right _ _) (le_of_eq hext.symm))
  have hfold := evalTermPure_seqFoldTerm ρ s ys hys (seqConsTerm zeroTerm zeroTerm) step packedBd pb rfl
    hinit_bd hstep_bd
  have hmin_cons : ∀ z acc, bitLen (encSeq (z :: acc)) ≤ B →
      Nat.min (seqConsNat z (encSeq acc)) extVal = seqConsNat z (encSeq acc) :=
    fun z acc hz => Nat.min_eq_left (encSeq_le_onesWord_of_bitLen_le (z :: acc) B hz)
  let rstep := fun (st : Bool × List Nat) z => if st.1 then (true, z :: st.2)
    else if xv < z then (true, z :: xv :: st.2) else if xv = z then (true, z :: st.2) else (false, z :: st.2)
  have hrun : ∀ (zs : List Nat) (b : Bool) (acc : List Nat),
      bitLen (encSeq zs) + bitLen (encSeq acc) + (if b then 0 else 2 * bitLen xv + 3) ≤ B →
      zs.foldl (fun p a => evalTermPure (consEnv a (consEnv p ρ)) step)
        (seqConsNat (if b then 1 else 0) (encSeq acc)) =
      let r := zs.foldl rstep (b, acc); seqConsNat (if r.1 then 1 else 0) (encSeq r.2) := fun zs => by
    induction zs with | nil => intro _ _ _; rfl | cons a rest ih =>
      intro b acc hfit; simp only [List.foldl_cons, rstep]; rw [hstep, fstNat_seqConsNat, sndEncNat_seqConsNat]
      simp only [encSeq, bitLen_seqConsNat] at hfit
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, show (0 : Nat) ≠ 1 from by omega] at hfit ⊢
        by_cases hlt : xv < a
        · have hmx := hmin_cons xv acc (by simp only [encSeq, bitLen_seqConsNat]; omega)
          have hmax := hmin_cons a (xv :: acc) (by simp only [encSeq, bitLen_seqConsNat]; omega)
          simp only [encSeq] at hmx hmax; simp only [hlt, ↓reduceIte, hmx, hmax]
          exact ih true (a :: xv :: acc) (by simp only [encSeq, bitLen_seqConsNat, ↓reduceIte]; omega)
        · by_cases heq : xv = a
          · subst heq; simp only [Nat.lt_irrefl, ↓reduceIte,
              hmin_cons xv acc (by simp [encSeq, bitLen_seqConsNat]; omega)]
            exact ih true (xv :: acc) (by simp only [encSeq, bitLen_seqConsNat, ↓reduceIte]; omega)
          · simp only [hlt, heq, ↓reduceIte, hmin_cons a acc (by simp only [encSeq, bitLen_seqConsNat]; omega)]
            exact ih false (a :: acc) (by simp [encSeq, bitLen_seqConsNat]; omega)
      | true =>
        simp only [↓reduceIte, hmin_cons a acc (by simp only [encSeq, bitLen_seqConsNat]; omega)] at hfit ⊢
        exact ih true (a :: acc) (by simp only [encSeq, bitLen_seqConsNat, ↓reduceIte]; omega)
  let fld := seqFoldTerm s (seqConsTerm zeroTerm zeroTerm) step packedBd
  have hfold_res : evalTermPure ρ fld =
      let r := ys.foldl rstep (false, []); seqConsNat (if r.1 then 1 else 0) (encSeq r.2) := by
    rw [hfold, evalTermPure_seqConsTerm, evalTermPure_zeroTerm]
    exact hrun ys false [] (by dsimp only [B]; simp [encSeq, bitLen_seqConsNat]; omega)
  have hrev_eq : evalTermPure ρ (condSharp (.eq (seqHeadTerm fld) oneTerm) (seqTailTerm fld)
      (seqConsTerm x (seqTailTerm fld))) = encSeq (insSortedNat xv ys).reverse := by
    rw [evalTermPure_condSharp]; simp only [fld, evalSharp, decide_eq_true_eq, evalTermPure_seqHeadTerm,
      evalTermPure_oneTerm, evalTermPure_seqTailTerm, evalTermPure_seqConsTerm, hfold_res]
    rcases seqInsertSorted_pass_spec xv ys [] with hl | ⟨hr1, hr2⟩
    · rw [hl]; simp [fstNat_seqConsNat, sndEncNat_seqConsNat]
    · rw [hr1]; simp only [fstNat_seqConsNat, sndEncNat_seqConsNat, Bool.false_eq_true, ↓reduceIte,
        show (0 : Nat) ≠ 1 from by omega, hr2, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.append_nil]; rfl
  exact (evalTermPure_seqRevTerm ρ _ _ hrev_eq).trans (by rw [List.reverse_reverse])
/-- Pure `PV₁` strictly-sorted deduplicating sort `seqSortTerm s` (`sortDedupNat` on `s = encSeq xs`). -/
def seqSortTerm {ctx : Nat} (s : PV1Term false ctx) : PV1Term false ctx :=
  seqFoldTerm s zeroTerm
    (minTerm (seqInsertSortedTerm (.var 0) (.var 1)) (onesLenTerm (s.rename (fun i => i.succ.succ)))) (onesLenTerm s)
/-- `seqSortTerm s` evaluates to `encSeq (sortDedupNat xs)` when `eval s = encSeq xs`. -/
@[simp] theorem evalTermPure_seqSortTerm {ctx : Nat} (ρ : Fin ctx → Nat) (s : PV1Term false ctx) (xs : List Nat)
    (hxs : evalTermPure ρ s = encSeq xs) : evalTermPure ρ (seqSortTerm s) = encSeq (sortDedupNat xs) := by
  let bdVal := onesWord (bitLen (encSeq xs))
  let step := minTerm (seqInsertSortedTerm (.var 0) (.var 1)) (onesLenTerm (s.rename (fun i => i.succ.succ)))
  have hstep : ∀ a acc : Nat, evalTermPure (consEnv a (consEnv acc ρ)) step =
      Nat.min (evalTermPure (consEnv a (consEnv acc ρ)) (seqInsertSortedTerm (.var 0) (.var 1))) bdVal :=
    fun a acc => by
      have hren : evalTermPure (consEnv a (consEnv acc ρ)) (onesLenTerm (s.rename (fun i => i.succ.succ))) = bdVal := by
        rw [evalTermPure_onesLenTerm, evalTermPure_rename_succ2, hxs]
      simp only [step, evalTermPure_minTerm, hren]
  have hfold := evalTermPure_seqFoldTerm ρ s xs hxs zeroTerm step (onesLenTerm s) bdVal
    (by rw [evalTermPure_onesLenTerm, hxs]) (Nat.zero_le _) (fun a st _ => by rw [hstep]; exact Nat.min_le_right _ _)
  have hrun : ∀ (ys acc : List Nat), bitLen (encSeq ys) + bitLen (encSeq acc) ≤ bitLen (encSeq xs) →
      ys.foldl (fun st a => evalTermPure (consEnv a (consEnv st ρ)) step) (encSeq acc) =
        encSeq (ys.foldl (fun s' x => insSortedNat x s') acc) := fun ys => by
    induction ys with | nil => intro _ _; rfl | cons a rest ih =>
      intro acc hfit; simp only [List.foldl_cons]
      rw [hstep, evalTermPure_seqInsertSortedTerm (consEnv a (consEnv (encSeq acc) ρ)) (.var 0) (.var 1) acc rfl]
      have := bitLen_encSeq_insSortedNat_le a acc; simp only [encSeq, bitLen_seqConsNat] at hfit
      have hmin : Nat.min (encSeq (insSortedNat a acc)) bdVal = encSeq (insSortedNat a acc) :=
        Nat.min_eq_left (encSeq_le_onesWord_of_bitLen_le _ _ (by omega))
      rw [show evalTermPure (consEnv a (consEnv (encSeq acc) ρ)) (.var 0) = a from rfl, hmin]
      exact ih (insSortedNat a acc) (by omega)
  change evalTermPure ρ (seqFoldTerm s zeroTerm step (onesLenTerm s)) = _
  rw [hfold, evalTermPure_zeroTerm]; exact hrun xs [] (by simp [encSeq, bitLen_zero])
/-- Pure `PV₁` strictly-sortedness predicate (`xs.Pairwise (· < ·)`) over `encSeq xs`. -/
def seqIsStrictSortedForm {ctx : Nat} (s : PV1Term false ctx) : PV1SharpFormula ctx :=
  .conj (isEncSeqForm s) (.eq (seqSortTerm s) s)
/-- `evalSharp ρ (seqIsStrictSortedForm s) = true ↔ xs.Pairwise (· < ·)` on `eval s = encSeq xs`. -/
theorem evalSharp_seqIsStrictSortedForm_iff {ctx : Nat} (ρ : Fin ctx → Nat) (s : PV1Term false ctx) (xs : List Nat)
    (hxs : evalTermPure ρ s = encSeq xs) : evalSharp ρ (seqIsStrictSortedForm s) = true ↔ xs.Pairwise (· < ·) := by
  have henc := (evalSharp_isEncSeqForm_iff ρ s).mpr ⟨xs, hxs⟩
  simp only [seqIsStrictSortedForm, evalSharp, Bool.and_eq_true, henc, true_and, decide_eq_true_eq]
  change evalTermPure ρ (seqSortTerm s) = evalTermPure ρ s ↔ _; rw [evalTermPure_seqSortTerm ρ s xs hxs, hxs]
  exact ⟨fun heq => encSeq_injective heq ▸ pairwise_sortDedupNat xs,
    fun hpw => by rw [sortDedupNat_eq_self_of_pairwise hpw]⟩
/-- Swap values `0` and `v` in a pure `PV₁` term (`u = 0 ↦ v`, `u = v ↦ 0`, otherwise `u`). -/
def swapZeroTerm {ctx : Nat} (u v : PV1Term false ctx) : PV1Term false ctx :=
  condSharp (.eq u zeroTerm) v (condSharp (.eq u v) zeroTerm u)
/-- Evaluation of `swapZeroTerm u v`. -/
@[simp] theorem evalTermPure_swapZeroTerm {ctx : Nat} (ρ : Fin ctx → Nat) (u v : PV1Term false ctx) :
    evalTermPure ρ (swapZeroTerm u v) = if evalTermPure ρ u = 0 then evalTermPure ρ v
      else if evalTermPure ρ u = evalTermPure ρ v then 0 else evalTermPure ρ u := by
  rw [swapZeroTerm, evalTermPure_condSharp, evalTermPure_condSharp]
  simp only [evalSharp, decide_eq_true_eq, evalTerm_zeroTerm]; rfl
/-- Pure `PV₁` term for Cobham's smash `smash t₁ t₂ = 2 ^ (bitLen t₁ * bitLen t₂)`. -/
def smashTerm {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : PV1Term false ctx := .app .smash (vec2 t₁ t₂)
/-- Evaluation of `smashTerm`. -/
@[simp] theorem evalTermPure_smashTerm {ctx : Nat} (ρ : Fin ctx → Nat) (t₁ t₂ : PV1Term false ctx) :
    evalTermPure ρ (smashTerm t₁ t₂) = smash (evalTermPure ρ t₁) (evalTermPure ρ t₂) := by
  simp only [smashTerm, evalTermPure, evalTerm, evalPV1, vec2, Fin.val_zero, ↓reduceIte]; rfl
/-- Pure `PV₁` `w`-fold halving term (`v ↦ v / 2^w`). -/
def iterHalfTerm : (w : Nat) → {ctx : Nat} → PV1Term false ctx → PV1Term false ctx
  | 0, _, t => t | w + 1, _, t => halfTerm (iterHalfTerm w t)
/-- Evaluation of `iterHalfTerm w t` gives `eval t / 2 ^ w`. -/
@[simp] theorem evalTermPure_iterHalfTerm {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ (w : Nat) (t : PV1Term false ctx), evalTermPure ρ (iterHalfTerm w t) = evalTermPure ρ t / 2 ^ w
  | 0, t => by simp only [iterHalfTerm, Nat.pow_zero, Nat.div_one]
  | w + 1, t => by simp only [iterHalfTerm, evalTermPure_halfTerm, evalTermPure_iterHalfTerm ρ w t, Nat.pow_succ,
      Nat.div_div_eq_div_mul]
/-- Pure `PV₁` low-`w`-bit extraction term (`v ↦ v % 2^w`). -/
def lowBitsTerm : (w : Nat) → {ctx : Nat} → PV1Term false ctx → PV1Term false ctx
  | 0, _, _ => zeroTerm
  | w + 1, _, t =>
      let prev := lowBitsTerm w (halfTerm t); condSharp (.eq (s0Term (halfTerm t)) t) (s0Term prev) (s1Term prev)
/-- Evaluation of `lowBitsTerm w t` gives `eval t % 2 ^ w`. -/
@[simp] theorem evalTermPure_lowBitsTerm {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ (w : Nat) (t : PV1Term false ctx), evalTermPure ρ (lowBitsTerm w t) = evalTermPure ρ t % 2 ^ w
  | 0, _ => by simp only [lowBitsTerm, evalTermPure_zeroTerm, Nat.pow_zero, Nat.mod_one]
  | w + 1, t => by
      simp only [lowBitsTerm, evalTermPure_condSharp, evalSharp, decide_eq_true_eq, evalTermPure_s0Term,
        evalTermPure_s1Term, evalTermPure_halfTerm, evalTermPure_lowBitsTerm ρ w (halfTerm t)]
      rw [Nat.pow_succ', mod_two_mul_pow (Nat.pow_pos (by omega))]; split_ifs <;> omega
/-- Pure `PV₁` bit-packed offset term `shiftAddPow2Term w u c` computing `2^w * u + c` when `c < 2^w`. -/
def shiftAddPow2Term : (w : Nat) → {ctx : Nat} → PV1Term false ctx → PV1Term false ctx → PV1Term false ctx
  | 0, _, u, _ => u
  | w + 1, _, u, c =>
      let sub := shiftAddPow2Term w u (halfTerm c); condSharp (.eq (s0Term (halfTerm c)) c) (s0Term sub) (s1Term sub)
/-- Evaluation of `shiftAddPow2Term w u c` equals `2 ^ w * eval u + eval c` when `eval c < 2 ^ w`. -/
theorem evalTermPure_shiftAddPow2Term {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ (w : Nat) (u c : PV1Term false ctx), evalTermPure ρ c < 2 ^ w →
      evalTermPure ρ (shiftAddPow2Term w u c) = 2 ^ w * evalTermPure ρ u + evalTermPure ρ c
  | 0, _, c, hc => by simp only [shiftAddPow2Term, Nat.pow_zero, Nat.one_mul] at hc ⊢; omega
  | w + 1, u, c, hc => by
      have hhalf : evalTermPure ρ (halfTerm c) < 2 ^ w := by rw [evalTermPure_halfTerm]; rw [Nat.pow_succ'] at hc; omega
      simp only [shiftAddPow2Term, evalTermPure_condSharp, evalSharp, decide_eq_true_eq, evalTermPure_s0Term,
        evalTermPure_s1Term, evalTermPure_halfTerm, evalTermPure_shiftAddPow2Term ρ w u (halfTerm c) hhalf]
      rw [Nat.pow_succ', Nat.mul_assoc]; split_ifs <;> omega
/-- Pure `PV₁` helper computing `encSeq [x]` (`x ↦ seqConsNat x 0`). -/
def seqSingletonTerm {ctx : Nat} (t : PV1Term false ctx) : PV1Term false ctx := seqConsTerm t zeroTerm
/-- Evaluation of `seqSingletonTerm`. -/
@[simp] theorem evalTermPure_seqSingletonTerm {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    evalTermPure ρ (seqSingletonTerm t) = encSeq [evalTermPure ρ t] := by
  simp only [seqSingletonTerm, evalTermPure_seqConsTerm, evalTermPure_zeroTerm]; rfl
/-! ## Section 2: `End-of-Line` Normalization, `kS-EoL`, `MS-EoL`, & `(k, m)-Source-Sink` -/
/-- Mutual consistency on `[0, B]` (`HG18 p. 6`): `succ u ≠ u → pred (succ u) = u`, `pred u ≠ u → succ (pred u) = u`. -/
def MutuallyConsistentGraph {ctx : Nat} (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) : Prop :=
  let B := evalTermPure ρ I.bound; ∀ u ≤ B, (evalTermPure (consEnv u ρ) I.succ ≠ u →
      evalTermPure (consEnv (evalTermPure (consEnv u ρ) I.succ) ρ) I.pred = u) ∧
    (evalTermPure (consEnv u ρ) I.pred ≠ u → evalTermPure (consEnv (evalTermPure (consEnv u ρ) I.pred) ρ) I.succ = u)
/-- Graph normalizer (`HG18 p. 6`): resets dangling `pred u`/`succ u` to `u` when `¬ HasIn u`/`¬ HasOut u`. -/
def eolNormalize {ctx : Nat} (I : PV1EndOfLineInstance ctx) : PV1EndOfLineInstance ctx where
  bound := I.bound; predRaw := condSharp I.hasInForm I.pred (.var 0); succRaw := condSharp I.hasOutForm I.succ (.var 0)
/-- Evaluation of `(eolNormalize I).pred` on `u ≤ bound(ρ)`. -/
theorem eolNormalize_pred_eq {ctx : Nat} (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) (u : Nat)
    (hu : u ≤ evalTermPure ρ I.bound) : evalTermPure (consEnv u ρ) (eolNormalize I).pred =
      if evalSharp (consEnv u ρ) I.hasInForm = true then evalTermPure (consEnv u ρ) I.pred else u := by
  simp only [PV1EndOfLineInstance.pred, eolNormalize, evalTermPure_minTerm, evalTermPure_condSharp, evalTermPure_var,
    consEnv_zero, evalTermPure_weaken]
  cases evalSharp (consEnv u ρ) I.hasInForm <;> simp [Nat.min_eq_left hu, Nat.min_eq_left (Nat.min_le_right _ _)]
/-- Evaluation of `(eolNormalize I).succ` on `u ≤ bound(ρ)`. -/
theorem eolNormalize_succ_eq {ctx : Nat} (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) (u : Nat)
    (hu : u ≤ evalTermPure ρ I.bound) : evalTermPure (consEnv u ρ) (eolNormalize I).succ =
      if evalSharp (consEnv u ρ) I.hasOutForm = true then evalTermPure (consEnv u ρ) I.succ else u := by
  simp only [PV1EndOfLineInstance.succ, eolNormalize, evalTermPure_minTerm, evalTermPure_condSharp, evalTermPure_var,
    consEnv_zero, evalTermPure_weaken]
  cases evalSharp (consEnv u ρ) I.hasOutForm <;> simp [Nat.min_eq_left hu, Nat.min_eq_left (Nat.min_le_right _ _)]
/-- `eolNormalize` preserves `HasOut` on every vertex `u`. -/
theorem eolNormalize_hasOut_iff {ctx : Nat} (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) (u : Nat) :
    (eolNormalize I).HasOut ρ u ↔ I.HasOut ρ u := by
  constructor
  · by_cases hu : u ≤ evalTermPure ρ I.bound
    · intro h; dsimp only [PV1EndOfLineInstance.HasOut] at h; rw [eolNormalize_succ_eq I ρ u hu] at h
      cases hc : evalSharp (consEnv u ρ) I.hasOutForm <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      exact absurd rfl h.1; exact (I.eval_hasOutForm_iff ρ u).mp hc
    · exact fun h => absurd (h.2 ▸ (eolNormalize I).eval_pred_le ρ _) hu
  · intro h; have hu := h.2 ▸ I.eval_pred_le ρ _
    have hi := (I.eval_hasInForm_iff ρ _).mpr ⟨by rw [h.2]; exact h.1.symm, by rw [h.2]⟩
    dsimp only [PV1EndOfLineInstance.HasOut]; rw [eolNormalize_succ_eq I ρ u hu, (I.eval_hasOutForm_iff ρ u).mpr h]
    simp only [↓reduceIte, eolNormalize_pred_eq I ρ _ (I.eval_succ_le ρ u), hi]; exact h
/-- `eolNormalize` preserves `HasIn` on every vertex `u`. -/
theorem eolNormalize_hasIn_iff {ctx : Nat} (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) (u : Nat) :
    (eolNormalize I).HasIn ρ u ↔ I.HasIn ρ u := by
  constructor
  · by_cases hu : u ≤ evalTermPure ρ I.bound
    · intro h; dsimp only [PV1EndOfLineInstance.HasIn] at h; rw [eolNormalize_pred_eq I ρ u hu] at h
      cases hi : evalSharp (consEnv u ρ) I.hasInForm <;> simp only [hi, Bool.false_eq_true, ↓reduceIte] at h
      exact absurd rfl h.1; exact (I.eval_hasInForm_iff ρ u).mp hi
    · exact fun h => absurd (h.2 ▸ (eolNormalize I).eval_succ_le ρ _) hu
  · intro h; have hu := h.2 ▸ I.eval_succ_le ρ _
    have ho := (I.eval_hasOutForm_iff ρ _).mpr ⟨by rw [h.2]; exact h.1.symm, by rw [h.2]⟩
    dsimp only [PV1EndOfLineInstance.HasIn]; rw [eolNormalize_pred_eq I ρ u hu, (I.eval_hasInForm_iff ρ u).mpr h]
    simp only [↓reduceIte, eolNormalize_succ_eq I ρ _ (I.eval_pred_le ρ u), ho]; exact h
/-- `eolNormalize I` is always mutually consistent on `[0, bound(ρ)]`. -/
theorem eolNormalize_mutuallyConsistent {ctx : Nat} (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) :
    MutuallyConsistentGraph (eolNormalize I) ρ := fun u hu => by
  constructor <;> intro hne
  · rw [eolNormalize_succ_eq I ρ u hu] at hne ⊢; cases ho : evalSharp (consEnv u ρ) I.hasOutForm
    · simp only [ho, Bool.false_eq_true, ↓reduceIte] at hne; exact absurd rfl hne
    · have hout := (I.eval_hasOutForm_iff ρ u).mp ho
      have hi := (I.eval_hasInForm_iff ρ _).mpr ⟨by rw [hout.2]; exact hout.1.symm, by rw [hout.2]⟩
      simp only [↓reduceIte, eolNormalize_pred_eq I ρ _ (I.eval_succ_le ρ u), hi]; exact hout.2
  · rw [eolNormalize_pred_eq I ρ u hu] at hne ⊢; cases hi : evalSharp (consEnv u ρ) I.hasInForm
    · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hne; exact absurd rfl hne
    · have hin := (I.eval_hasInForm_iff ρ u).mp hi
      have ho := (I.eval_hasOutForm_iff ρ _).mpr ⟨by rw [hin.2]; exact hin.1.symm, by rw [hin.2]⟩
      simp only [↓reduceIte, eolNormalize_succ_eq I ρ _ (I.eval_pred_le ρ u), ho]; exact hin.2
/-- Normalization is idempotent on `pred` and `succ` for every `u ≤ bound(ρ)`. -/
theorem eolNormalize_idempotent_eval {ctx : Nat} (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) (u : Nat)
    (hu : u ≤ evalTermPure ρ I.bound) :
    evalTermPure (consEnv u ρ) (eolNormalize (eolNormalize I)).pred = evalTermPure (consEnv u ρ) (eolNormalize I).pred ∧
    evalTermPure (consEnv u ρ) (eolNormalize (eolNormalize I)).succ =
      evalTermPure (consEnv u ρ) (eolNormalize I).succ := by
  have hi : evalSharp (consEnv u ρ) (eolNormalize I).hasInForm = evalSharp (consEnv u ρ) I.hasInForm :=
    Bool.eq_iff_iff.mpr
      (by rw [(eolNormalize I).eval_hasInForm_iff, I.eval_hasInForm_iff]; exact eolNormalize_hasIn_iff I ρ u)
  have ho : evalSharp (consEnv u ρ) (eolNormalize I).hasOutForm = evalSharp (consEnv u ρ) I.hasOutForm :=
    Bool.eq_iff_iff.mpr
      (by rw [(eolNormalize I).eval_hasOutForm_iff, I.eval_hasOutForm_iff]; exact eolNormalize_hasOut_iff I ρ u)
  constructor
  · rw [eolNormalize_pred_eq (eolNormalize I) ρ u hu, hi, eolNormalize_pred_eq I ρ u hu]
    cases evalSharp (consEnv u ρ) I.hasInForm <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [eolNormalize_succ_eq (eolNormalize I) ρ u hu, ho, eolNormalize_succ_eq I ρ u hu]
    cases evalSharp (consEnv u ρ) I.hasOutForm <;> simp only [Bool.false_eq_true, ↓reduceIte]
/-- Every vertex solution of `eolNormalize I` is a solution of `I`, and vice versa. -/
theorem eolNormalize_isSolution_iff {ctx : Nat} (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) (u : Nat) :
    (eolNormalize I).IsSolution ρ u ↔ I.IsSolution ρ u := by
  simp only [PV1EndOfLineInstance.IsSolution, eolNormalize_hasOut_iff, eolNormalize_hasIn_iff]; rfl
/-- In a mutually consistent graph, `HasOut u ↔ succ(u) ≠ u` on `[0, B]`. -/
theorem MutuallyConsistentGraph.hasOut_iff_succ_ne {ctx : Nat} {I : PV1EndOfLineInstance ctx} {ρ : Fin ctx → Nat}
    (hmc : MutuallyConsistentGraph I ρ) (u : Nat) (hu : u ≤ evalTermPure ρ I.bound) :
    I.HasOut ρ u ↔ evalTermPure (consEnv u ρ) I.succ ≠ u := ⟨fun h => h.1, fun h => ⟨h, (hmc u hu).1 h⟩⟩
/-- In a mutually consistent graph, `HasIn u ↔ pred(u) ≠ u` on `[0, B]`. -/
theorem MutuallyConsistentGraph.hasIn_iff_pred_ne {ctx : Nat} {I : PV1EndOfLineInstance ctx} {ρ : Fin ctx → Nat}
    (hmc : MutuallyConsistentGraph I ρ) (u : Nat) (hu : u ≤ evalTermPure ρ I.bound) :
    I.HasIn ρ u ↔ evalTermPure (consEnv u ρ) I.pred ≠ u := ⟨fun h => h.1, fun h => ⟨h, (hmc u hu).2 h⟩⟩
/-- Pure `PV₁` source test (`u ≤ bound ∧ ¬HasIn u ∧ HasOut u`, `V^s` in `HG18 p. 6`). -/
def eolIsSourceForm {ctx : Nat} (I : PV1EndOfLineInstance ctx) : PV1SharpFormula (ctx + 1) :=
  .conj (.le (.var 0) (I.bound.rename Fin.succ)) (.conj (.neg I.hasInForm) I.hasOutForm)
/-- Pure `PV₁` sink test (`u ≤ bound ∧ HasIn u ∧ ¬HasOut u`, `V^t` in `HG18 p. 6`). -/
def eolIsSinkForm {ctx : Nat} (I : PV1EndOfLineInstance ctx) : PV1SharpFormula (ctx + 1) :=
  .conj (.le (.var 0) (I.bound.rename Fin.succ)) (.conj I.hasInForm (.neg I.hasOutForm))
/-- Pure `PV₁` path-vertex test (`u ≤ bound ∧ HasIn u ∧ HasOut u`, `V^p` in `HG18 p. 6`). -/
def eolIsPathForm {ctx : Nat} (I : PV1EndOfLineInstance ctx) : PV1SharpFormula (ctx + 1) :=
  .conj (.le (.var 0) (I.bound.rename Fin.succ)) (.conj I.hasInForm I.hasOutForm)
/-- Pure `PV₁` non-isolated vertex test (`V = V^p ∪ V^s ∪ V^t` in `HG18 p. 6`). -/
def eolIsActiveForm {ctx : Nat} (I : PV1EndOfLineInstance ctx) : PV1SharpFormula (ctx + 1) :=
  .conj (.le (.var 0) (I.bound.rename Fin.succ)) (.disj I.hasInForm I.hasOutForm)
/-- Semantic source membership `V^s`. -/
def eolIsSource {ctx : Nat} (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) (u : Nat) : Prop :=
  u ≤ evalTermPure ρ I.bound ∧ ¬ I.HasIn ρ u ∧ I.HasOut ρ u
/-- Semantic sink membership `V^t`. -/
def eolIsSink {ctx : Nat} (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) (u : Nat) : Prop :=
  u ≤ evalTermPure ρ I.bound ∧ I.HasIn ρ u ∧ ¬ I.HasOut ρ u
/-- Semantic path-vertex membership `V^p`. -/
def eolIsPath {ctx : Nat} (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) (u : Nat) : Prop :=
  u ≤ evalTermPure ρ I.bound ∧ I.HasIn ρ u ∧ I.HasOut ρ u
/-- Semantic non-isolated vertex membership `V = V^p ∪ V^s ∪ V^t`. -/
def eolIsActive {ctx : Nat} (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) (u : Nat) : Prop :=
  u ≤ evalTermPure ρ I.bound ∧ (I.HasIn ρ u ∨ I.HasOut ρ u)
/-- `evalSharp` bridge for `eolIsSourceForm`, `eolIsSinkForm`, `eolIsPathForm`, `eolIsActiveForm`. -/
theorem evalSharp_eolClass_iff {ctx : Nat} (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) (u : Nat) :
    (evalSharp (consEnv u ρ) (eolIsSourceForm I) = true ↔ eolIsSource I ρ u) ∧
    (evalSharp (consEnv u ρ) (eolIsSinkForm I) = true ↔ eolIsSink I ρ u) ∧
    (evalSharp (consEnv u ρ) (eolIsPathForm I) = true ↔ eolIsPath I ρ u) ∧
    (evalSharp (consEnv u ρ) (eolIsActiveForm I) = true ↔ eolIsActive I ρ u) := by
  simp only [eolIsSourceForm, eolIsSinkForm, eolIsPathForm, eolIsActiveForm, eolIsSource, eolIsSink, eolIsPath,
    eolIsActive, evalSharp, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, evalTermPure_var, consEnv_zero, evalTermPure_weaken, I.eval_hasInForm_iff,
    I.eval_hasOutForm_iff, Bool.eq_false_iff, Ne]; exact ⟨trivial, trivial, trivial, trivial⟩
/-- Every vertex with an outgoing edge maps via `succ` into `V^p ∪ V^t` (`¬ eolIsSource (succ x)`). -/
theorem eol_succ_mem_pathOrSink {ctx : Nat} (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) {x : Nat}
    (hout : I.HasOut ρ x) :
    eolIsPath I ρ (evalTermPure (consEnv x ρ) I.succ) ∨ eolIsSink I ρ (evalTermPure (consEnv x ρ) I.succ) := by
  have hy_in : I.HasIn ρ (evalTermPure (consEnv x ρ) I.succ) := ⟨by rw [hout.2]; exact hout.1.symm, by rw [hout.2]⟩
  cases ho : evalSharp (consEnv (evalTermPure (consEnv x ρ) I.succ) ρ) I.hasOutForm
  · exact Or.inr ⟨I.eval_succ_le ρ x, hy_in, fun h => by rw [(I.eval_hasOutForm_iff ρ _).mpr h] at ho; cases ho⟩
  · exact Or.inl ⟨I.eval_succ_le ρ x, hy_in, (I.eval_hasOutForm_iff ρ _).mp ho⟩
/-- Every vertex with an incoming edge maps via `pred` into `V^p ∪ V^s`. -/
theorem eol_pred_mem_pathOrSource {ctx : Nat} (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) {x : Nat}
    (hin : I.HasIn ρ x) :
    eolIsPath I ρ (evalTermPure (consEnv x ρ) I.pred) ∨ eolIsSource I ρ (evalTermPure (consEnv x ρ) I.pred) := by
  have hy_out : I.HasOut ρ (evalTermPure (consEnv x ρ) I.pred) := ⟨by rw [hin.2]; exact hin.1.symm, by rw [hin.2]⟩
  cases hi : evalSharp (consEnv (evalTermPure (consEnv x ρ) I.pred) ρ) I.hasInForm
  · exact Or.inr ⟨I.eval_pred_le ρ x, (fun h => by rw [(I.eval_hasInForm_iff ρ _).mpr h] at hi; cases hi), hy_out⟩
  · exact Or.inl ⟨I.eval_pred_le ρ x, (I.eval_hasInForm_iff ρ _).mp hi, hy_out⟩
/-- Helper: 3-way partition of `(L.filter f).length` over two disjoint Boolean predicates `A, B`. -/
theorem length_filter_split3 (f A B : Nat → Bool) (hAB : ∀ x, A x = true → B x = false) : ∀ L : List Nat,
    (L.filter f).length = (L.filter (fun x => f x && A x)).length + (L.filter (fun x => f x && B x)).length +
      (L.filter (fun x => f x && (!(A x) && !(B x)))).length
  | [] => rfl
  | a :: xs => by have ih := length_filter_split3 f A B hAB xs; simp only [List.filter_cons]
                  cases f a <;> cases hA : A a <;> cases hB : B a <;> simp only [Bool.true_and, Bool.false_and,
                    Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;>
                    first | exact absurd hB (by rw [hAB a hA]; decide) | omega
/-- Balance principle (`balanced_eol_witness_of_disjoint_sets`): `|S| ≠ |T|` constructively witnesses a fault. -/
theorem balanced_eol_witness_of_disjoint_sets {B : Nat} (P Q : Nat → Bool)
    (hbij : ((List.range (B + 1)).filter P).length = ((List.range (B + 1)).filter Q).length)
    (S T : List Nat) (hS_nd : S.Nodup) (hT_nd : T.Nodup) (hS_mem : ∀ s ∈ S, s ≤ B) (hT_mem : ∀ t ∈ T, t ≤ B)
    (hdisj : ∀ s ∈ S, s ∉ T) (hne : S.length ≠ T.length) :
    ∃ u ≤ B, (u ∈ S ∧ (P u = false ∨ Q u = true)) ∨ (u ∈ T ∧ (Q u = false ∨ P u = true)) ∨
      (u ∉ S ∧ u ∉ T ∧ P u ≠ Q u) := by
  let L := List.range (B + 1); let badS : Nat → Bool := fun s => !P s || Q s
  let badT : Nat → Bool := fun t => !Q t || P t
  rcases Nat.eq_zero_or_pos (S.filter badS).length with hS0 | hSpos
  · rcases Nat.eq_zero_or_pos (T.filter badT).length with hT0 | hTpos
    · have hok : ∀ (R : List Nat) (f g : Nat → Bool), (R.filter fun x => !f x || g x).length = 0 →
          ∀ x ∈ R, f x = true ∧ g x = false := fun R f g h0 x hx => by
        cases hf : f x <;> cases hg : g x <;> try exact ⟨rfl, rfl⟩
        all_goals exact absurd (List.eq_nil_of_length_eq_zero h0 ▸ List.mem_filter.mpr ⟨hx, by simp [hf, hg]⟩) (by simp)
      have hSok := hok S P Q hS0; have hTok := hok T Q P hT0
      let inS : Nat → Bool := fun u => S.elem u; let inT : Nat → Bool := fun u => T.elem u
      let inMid : Nat → Bool := fun u => !inS u && !inT u
      have hAB : ∀ u, inS u = true → inT u = false := fun u hu => by
        cases hTu : inT u; rfl; exact absurd (by simpa [inT] using hTu) (hdisj u (by simpa [inS] using hu))
      have hcount : ∀ (R : List Nat) (inR f : Nat → Bool), R.Nodup → (∀ r ∈ R, r ≤ B) →
          (∀ r, inR r = true ↔ r ∈ R) → (∀ r ∈ R, f r = true) → (L.filter (fun u => f u && inR u)).length = R.length :=
        fun R inR f hRnd hRm hiR hfR => by
          rw [list_filter_congr_mem (L := L) (Q := inR) fun u _ => by
            cases hu : inR u; simp; simp [hfR u ((hiR u).mp hu)]]
          exact Nat.le_antisymm (nodup_length_le_of_subset (nodup_filter_nat (List.nodup_range (n := B + 1)))
            fun x hx => (hiR x).mp (List.mem_filter.mp hx).2) (nodup_length_le_of_subset hRnd fun x hx =>
              List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le (hRm x hx)), (hiR x).mpr hx⟩)
      have hzero : ∀ (inR f : Nat → Bool), (∀ r, inR r = true → f r = false) →
          (L.filter (fun u => f u && inR u)).length = 0 := fun inR f hfR =>
        by rw [List.filter_eq_nil_iff.mpr fun u _ => by cases hu : inR u <;> simp [hfR u, hu]]; rfl
      have hPS := hcount S inS P hS_nd hS_mem (fun _ => by simp [inS]) fun s hs => (hSok s hs).1
      have hQT := hcount T inT Q hT_nd hT_mem (fun _ => by simp [inT]) fun t ht => (hTok t ht).1
      have hPT := hzero inT P fun t ht => (hTok t (by simpa [inT] using ht)).2
      have hQS := hzero inS Q fun s hs => (hSok s (by simpa [inS] using hs)).2
      rcases Nat.eq_zero_or_pos (L.filter (fun u => inMid u && (P u != Q u))).length with h0 | hpos
      · exfalso
        have hme : L.filter (fun u => P u && inMid u) = L.filter (fun u => Q u && inMid u) :=
          list_filter_congr_mem fun u huL => by
            cases hm : inMid u; simp; cases hPu : P u <;> cases hQu : Q u <;> try simp [hPu, hQu]
            all_goals exact absurd (List.eq_nil_of_length_eq_zero h0 ▸
              List.mem_filter.mpr ⟨huL, by simp [hm, hPu, hQu]⟩) (by simp)
        have hPsp := length_filter_split3 P inS inT hAB L; have hQsp := length_filter_split3 Q inS inT hAB L
        change (L.filter P).length = (L.filter Q).length at hbij; rw [hPsp, hQsp, hPS, hPT, hQS, hQT] at hbij
        change S.length + 0 + (L.filter (fun x => P x && inMid x)).length =
          0 + T.length + (L.filter (fun x => Q x && inMid x)).length at hbij; rw [hme] at hbij; exact hne (by omega)
      · obtain ⟨u, huL, hc⟩ := exists_mem_of_filter_length_pos hpos
        simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, inMid] at hc
        exact ⟨u, Nat.lt_succ_iff.mp (List.mem_range.mp huL), Or.inr (Or.inr
          ⟨(fun hs => by rw [show inS u = true by simpa [inS] using hs] at hc; cases hc.1.1),
           (fun ht => by rw [show inT u = true by simpa [inT] using ht] at hc; cases hc.1.2), hc.2⟩)⟩
    · obtain ⟨t, ht, hb⟩ := exists_mem_of_filter_length_pos hTpos; refine ⟨t, hT_mem t ht, Or.inr (Or.inl ⟨ht, ?_⟩)⟩
      cases hQ : Q t <;> cases hP : P t <;> simp [badT, hQ, hP] at hb ⊢
  · obtain ⟨s, hs, hb⟩ := exists_mem_of_filter_length_pos hSpos; refine ⟨s, hS_mem s hs, Or.inl ⟨hs, ?_⟩⟩
    cases hP : P s <;> cases hQ : Q s <;> simp [badS, hP, hQ] at hb ⊢
/-- Shared `HasOut`/`HasIn` bijection count on `[0, G.bound(ρ)]` for any `PV1EndOfLineInstance`. -/
theorem eol_hasOut_hasIn_bijection {ctx : Nat} (G : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) :
    ((List.range (evalTermPure ρ G.bound + 1)).filter (fun u => evalSharp (consEnv u ρ) G.hasOutForm)).length =
    ((List.range (evalTermPure ρ G.bound + 1)).filter (fun u => evalSharp (consEnv u ρ) G.hasInForm)).length := by
  refine list_filter_bijection_length List.nodup_range _ _
    (fun u => evalTermPure (consEnv u ρ) G.succ) (fun u => evalTermPure (consEnv u ρ) G.pred) ?_ ?_
  · intro x _ hPx; have ho := (G.eval_hasOutForm_iff ρ x).mp hPx
    exact ⟨List.mem_range.mpr (Nat.lt_succ_of_le (G.eval_succ_le ρ x)),
      (G.eval_hasInForm_iff ρ _).mpr ⟨by rw [ho.2]; exact ho.1.symm, by rw [ho.2]⟩, ho.2⟩
  · intro y _ hQy; have hi := (G.eval_hasInForm_iff ρ y).mp hQy
    exact ⟨List.mem_range.mpr (Nat.lt_succ_of_le (G.eval_pred_le ρ y)),
      (G.eval_hasOutForm_iff ρ _).mpr ⟨by rw [hi.2]; exact hi.1.symm, by rw [hi.2]⟩, hi.2⟩
/-- Shared constructive witness extraction on any `PV1EndOfLineInstance` for disjoint known sets `S, T`. -/
theorem balanced_eol_witness_on_graph {ctx : Nat} (G : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat)
    (S T : List Nat) (hS_nd : S.Nodup) (hT_nd : T.Nodup) (hS_mem : ∀ s ∈ S, s ≤ evalTermPure ρ G.bound)
    (hT_mem : ∀ t ∈ T, t ≤ evalTermPure ρ G.bound) (hdisj : ∀ s ∈ S, s ∉ T) (hne : S.length ≠ T.length) :
    ∃ u ≤ evalTermPure ρ G.bound, (u ∈ S ∧ (¬ G.HasOut ρ u ∨ G.HasIn ρ u)) ∨ (u ∈ T ∧ (¬ G.HasIn ρ u ∨ G.HasOut ρ u)) ∨
      (u ∉ S ∧ u ∉ T ∧ ((G.HasIn ρ u ∧ ¬ G.HasOut ρ u) ∨ (G.HasOut ρ u ∧ ¬ G.HasIn ρ u))) := by
  let P : Nat → Bool := fun u => evalSharp (consEnv u ρ) G.hasOutForm
  let Q : Nat → Bool := fun u => evalSharp (consEnv u ρ) G.hasInForm
  have hP_iff : ∀ v, P v = true ↔ G.HasOut ρ v := fun v => G.eval_hasOutForm_iff ρ v
  have hQ_iff : ∀ v, Q v = true ↔ G.HasIn ρ v := fun v => G.eval_hasInForm_iff ρ v
  obtain ⟨u, huB, hcase⟩ := balanced_eol_witness_of_disjoint_sets P Q (eol_hasOut_hasIn_bijection G ρ)
    S T hS_nd hT_nd hS_mem hT_mem hdisj hne
  refine ⟨u, huB, ?_⟩; rcases hcase with ⟨hs, hbad⟩ | ⟨ht, hbad⟩ | ⟨hns, hnt, hneq⟩
  · exact Or.inl ⟨hs, hbad.elim (fun h => Or.inl fun hO => by rw [(hP_iff u).mpr hO] at h; cases h)
      (fun h => Or.inr ((hQ_iff u).mp h))⟩
  · exact Or.inr (Or.inl ⟨ht, hbad.elim (fun h => Or.inl fun hI => by rw [(hQ_iff u).mpr hI] at h; cases h)
      (fun h => Or.inr ((hP_iff u).mp h))⟩)
  · refine Or.inr (Or.inr ⟨hns, hnt, ?_⟩); cases hPu : P u <;> cases hQu : Q u
    · exact absurd (hPu.trans hQu.symm) hneq
    · exact Or.inl ⟨(hQ_iff u).mp hQu, fun h => by rw [(hP_iff u).mpr h] at hPu; cases hPu⟩
    · exact Or.inr ⟨(hP_iff u).mp hPu, fun h => by rw [(hQ_iff u).mpr h] at hQu; cases hQu⟩
    · exact absurd (hPu.trans hQu.symm) hneq
/-- Package a sharply bounded total formula as a uniform `PV1SearchProblem`. -/
def sharpSearchProblem {ctx : Nat} (witBound : PV1Term false ctx) (form : PV1SharpFormula (ctx + 1))
    (tot : ∀ ρ, ∃ u ≤ evalTermPure ρ witBound, evalSharp (consEnv u ρ) form = true) :
    PV1SearchProblem ctx where
  ver := form.toFunc; witBound := witBound
  total ρ := let ⟨u, hu, hf⟩ := tot ρ; ⟨u, hu, by rw [evalPV1_sharpToFunc, hf]; rfl⟩
/-- Shared equivalence helper packaging `isSolutionForm.toFunc` as a `PV1SearchProblem` witness. -/
theorem searchProblem_isSolution_of_sharp {ctx : Nat} (witBound : PV1Term false ctx) (form : PV1SharpFormula (ctx + 1))
    (tot : ∀ ρ, ∃ u ≤ evalTermPure ρ witBound, evalSharp (consEnv u ρ) form = true)
    (Sem : (Fin ctx → Nat) → Nat → Prop) (hiff : ∀ ρ u, evalSharp (consEnv u ρ) form = true ↔ Sem ρ u)
    (ρ : Fin ctx → Nat) (u : Nat) :
    (sharpSearchProblem witBound form tot).IsSolution ρ u ↔ (u ≤ evalTermPure ρ witBound ∧ Sem ρ u) := by
  simp only [sharpSearchProblem, PV1SearchProblem.IsSolution, evalPV1_sharpToFunc, ← hiff]; constructor
  · rintro ⟨hu, hv⟩; cases h : evalSharp (consEnv u ρ) form <;> simp_all [h]
  · rintro ⟨hu, ht⟩; rw [ht]; exact ⟨hu, rfl⟩
/-- Syntactic `PV₁`-encoded `k`-source End-of-Line instance (`kS-EoL`, `HG18` Def. 2, `1 ≤ k`). -/
structure PV1KSourceEoLInstance (k ctx : Nat) where
  -- At least one known source is given (`k ≥ 1`).
  hk : 1 ≤ k
  -- Raw polynomial upper bound term `B₀(ρ)`.
  rawBound : PV1Term false ctx
  -- Raw predecessor circuit term (slot `0` is vertex `u`).
  predRaw : PV1Term false (ctx + 1)
  -- Raw successor circuit term (slot `0` is vertex `u`).
  succRaw : PV1Term false (ctx + 1)
/-- Vertex upper bound `max(rawBound(ρ), k - 1)`, ensuring `{0, ..., k - 1} ⊆ [0, bound(ρ)]`. -/
def PV1KSourceEoLInstance.bound {k ctx : Nat} (I : PV1KSourceEoLInstance k ctx) : PV1Term false ctx :=
  maxTerm I.rawBound (constTerm (k - 1))
/-- Every given source index `< k` satisfies `u ≤ eval bound`. -/
theorem PV1KSourceEoLInstance.lt_k_le_bound {k ctx : Nat} (I : PV1KSourceEoLInstance k ctx) (ρ : Fin ctx → Nat)
    {u : Nat} (hu : u < k) : u ≤ evalTermPure ρ I.bound := by
  simp only [PV1KSourceEoLInstance.bound, evalTermPure, evalTerm_maxTerm, evalTerm_constTerm]
  exact Nat.le_trans (by omega) (Nat.le_max_right _ _)
/-- Underlying syntactic graph pointers (`PV1EndOfLineInstance`) of `kS-EoL`. -/
def PV1KSourceEoLInstance.toGraph {k ctx : Nat} (I : PV1KSourceEoLInstance k ctx) : PV1EndOfLineInstance ctx :=
  ⟨I.bound, I.predRaw, I.succRaw⟩
/-- `PV1KSourceEoLInstance` solution predicate (`HG18` Definition 2). -/
def PV1KSourceEoLInstance.IsSolution {k ctx : Nat} (I : PV1KSourceEoLInstance k ctx)
    (ρ : Fin ctx → Nat) (u : Nat) : Prop :=
  u ≤ evalTermPure ρ I.bound ∧ ((u < k ∧ (¬ I.toGraph.HasOut ρ u ∨ I.toGraph.HasIn ρ u)) ∨
   (k ≤ u ∧ ((I.toGraph.HasIn ρ u ∧ ¬ I.toGraph.HasOut ρ u) ∨ (I.toGraph.HasOut ρ u ∧ ¬ I.toGraph.HasIn ρ u))))
/-- Sharply bounded solution formula for `kS-EoL`. -/
def PV1KSourceEoLInstance.isSolutionForm {k ctx : Nat} (I : PV1KSourceEoLInstance k ctx) : PV1SharpFormula (ctx + 1) :=
  let isK : PV1SharpFormula (ctx + 1) := .neg (.le (constTerm k) (.var 0))
  .disj (.conj isK (.disj (.neg I.toGraph.hasOutForm) I.toGraph.hasInForm))
    (.conj (.neg isK) (.disj (.conj I.toGraph.hasInForm (.neg I.toGraph.hasOutForm))
      (.conj I.toGraph.hasOutForm (.neg I.toGraph.hasInForm))))
/-- Evaluation of `isSolutionForm` matches `PV1KSourceEoLInstance.IsSolution`. -/
theorem PV1KSourceEoLInstance.eval_isSolutionForm_iff {k ctx : Nat} (I : PV1KSourceEoLInstance k ctx)
    (ρ : Fin ctx → Nat) (u : Nat) :
    evalSharp (consEnv u ρ) I.isSolutionForm = true ↔ ((u < k ∧ (¬ I.toGraph.HasOut ρ u ∨ I.toGraph.HasIn ρ u)) ∨
       (k ≤ u ∧ ((I.toGraph.HasIn ρ u ∧ ¬ I.toGraph.HasOut ρ u) ∨
         (I.toGraph.HasOut ρ u ∧ ¬ I.toGraph.HasIn ρ u)))) := by
  simp only [PV1KSourceEoLInstance.isSolutionForm, evalSharp, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, Ne, decide_eq_true_eq, evalTermPure, evalTerm_constTerm, evalTerm_var, consEnv_zero,
    I.toGraph.eval_hasOutForm_iff, I.toGraph.eval_hasInForm_iff, Bool.not_eq_false', Nat.not_le, Nat.not_lt]
/-- **Choice-Free `kS-EoL` Totality (`kSourceEoL_total`, `[propext, Quot.sound]`):** every `kS-EoL` is total. -/
theorem kSourceEoL_total {k ctx : Nat} (I : PV1KSourceEoLInstance k ctx) (ρ : Fin ctx → Nat) :
    ∃ u : Nat, I.IsSolution ρ u := by
  obtain ⟨u, huB, hcase⟩ := balanced_eol_witness_on_graph I.toGraph ρ (List.range k) [] List.nodup_range List.nodup_nil
    (fun s hs => I.lt_k_le_bound ρ (List.mem_range.mp hs)) (fun _ h => nomatch h) (fun _ _ h => nomatch h)
    (by simp [List.length_range]; have := I.hk; omega)
  exact ⟨u, huB, hcase.elim (fun ⟨hs, hbad⟩ => Or.inl ⟨List.mem_range.mp hs, hbad⟩)
    (fun h => h.elim (fun ⟨ht, _⟩ => nomatch ht) fun ⟨hns, _, hs⟩ => Or.inr ⟨by rw [List.mem_range] at hns; omega, hs⟩)⟩
/-- Package any `PV1KSourceEoLInstance` as a uniform `PV1SearchProblem`. -/
def PV1KSourceEoLInstance.toSearchProblem {k ctx : Nat} (I : PV1KSourceEoLInstance k ctx) : PV1SearchProblem ctx :=
  sharpSearchProblem I.bound I.isSolutionForm
    (fun r => let ⟨u, hu, h⟩ := kSourceEoL_total I r; ⟨u, hu, (I.eval_isSolutionForm_iff r u).mpr h⟩)
/-- `I.toSearchProblem.IsSolution ρ u` equals `I.IsSolution ρ u`. -/
theorem PV1KSourceEoLInstance.toSearchProblem_isSolution_iff {k ctx : Nat} (I : PV1KSourceEoLInstance k ctx)
    (ρ : Fin ctx → Nat) (u : Nat) : I.toSearchProblem.IsSolution ρ u ↔ I.IsSolution ρ u :=
  searchProblem_isSolution_of_sharp I.bound I.isSolutionForm _ _ I.eval_isSolutionForm_iff ρ u
/-- Syntactic `PV₁`-encoded Multiple-Source End-of-Line instance (`MS-EoL`, `HG18` Definition 3). -/
structure PV1MultiSourceEoLInstance (ctx : Nat) where
  -- Polynomial vertex upper bound `B(ρ)`.
  bound : PV1Term false ctx
  -- Guaranteed first source term (clamped via `min` to `≤ bound`).
  defaultSourceRaw : PV1Term false ctx
  -- Additional polynomial-size encoded source sequence `encSeq [...]`.
  extraSourcesSeq : PV1Term false ctx
  -- Raw predecessor pointer term.
  predRaw : PV1Term false (ctx + 1)
  -- Raw successor pointer term.
  succRaw : PV1Term false (ctx + 1)
/-- Feasibility-capped first known source `min(defaultSourceRaw, bound) ≤ bound`. -/
def PV1MultiSourceEoLInstance.defaultSource {ctx : Nat} (I : PV1MultiSourceEoLInstance ctx) : PV1Term false ctx :=
  minTerm I.defaultSourceRaw I.bound
/-- Canonical non-empty strictly-sorted `encSeq` of known sources in `[0, bound(ρ)]`. -/
def PV1MultiSourceEoLInstance.sourcesSeq {ctx : Nat} (I : PV1MultiSourceEoLInstance ctx) : PV1Term false ctx :=
  let filt := seqFilterTerm (.le (.var 0) (I.bound.rename Fin.succ)) I.extraSourcesSeq
  condSharp (isEncSeqForm I.extraSourcesSeq) (seqSortTerm (seqConsTerm I.defaultSource filt))
    (seqConsTerm I.defaultSource zeroTerm)
/-- `sourcesSeq` always evaluates to a strictly sorted, non-empty `encSeq` bounded by `bound(ρ)`. -/
theorem PV1MultiSourceEoLInstance.sourcesSeq_spec {ctx : Nat} (I : PV1MultiSourceEoLInstance ctx) (ρ : Fin ctx → Nat) :
    ∃ ss : List Nat, evalTermPure ρ I.sourcesSeq = encSeq ss ∧ ss.Pairwise (· < ·) ∧ ss ≠ [] ∧
      evalTermPure ρ I.defaultSource ∈ ss ∧ ∀ s ∈ ss, s ≤ evalTermPure ρ I.bound := by
  have hdef : evalTermPure ρ I.defaultSource ≤ evalTermPure ρ I.bound := by
    dsimp only [PV1MultiSourceEoLInstance.defaultSource]; rw [evalTermPure_minTerm]; exact Nat.min_le_right _ _
  dsimp only [PV1MultiSourceEoLInstance.sourcesSeq]; rw [evalTermPure_condSharp]
  cases hc : evalSharp ρ (isEncSeqForm I.extraSourcesSeq)
  · refine ⟨[evalTermPure ρ I.defaultSource], ?_, List.pairwise_singleton _ _, by simp, List.mem_cons_self,
      fun s hs => (List.mem_singleton.mp hs) ▸ hdef⟩
    simp only [hc, Bool.false_eq_true, ↓reduceIte, evalTermPure_seqConsTerm, evalTermPure_zeroTerm]; rfl
  · obtain ⟨xs, hxs⟩ := (evalSharp_isEncSeqForm_iff ρ I.extraSourcesSeq).mp hc
    let filtT := seqFilterTerm (.le (.var 0) (I.bound.rename Fin.succ)) I.extraSourcesSeq
    let filtList := xs.filter (fun a => decide (a ≤ evalTermPure ρ I.bound))
    have hfilt : evalTermPure ρ filtT = encSeq filtList := (evalTermPure_seqFilterTerm ρ _ _ xs hxs).trans
      (congrArg encSeq (list_filter_congr_mem fun _ _ =>
        by simp [evalSharp, evalTermPure_var, consEnv_zero, evalTermPure_weaken]))
    have hmem0 := mem_sortDedupNat.mpr (List.mem_cons_self (a := evalTermPure ρ I.defaultSource) (l := filtList))
    refine ⟨sortDedupNat (evalTermPure ρ I.defaultSource :: filtList), by
        simp only [hc, ↓reduceIte]; exact evalTermPure_seqSortTerm ρ _ _ (by rw [evalTermPure_seqConsTerm, hfilt]; rfl),
      pairwise_sortDedupNat _, (fun hnil => by rw [hnil] at hmem0; cases hmem0), hmem0,
      fun s hs => (List.mem_cons.mp (mem_sortDedupNat.mp hs)).elim (fun h => h ▸ hdef)
        fun hf => of_decide_eq_true (List.mem_filter.mp hf).2⟩
/-- Underlying syntactic graph pointers of an `MS-EoL` instance. -/
def PV1MultiSourceEoLInstance.toGraph {ctx : Nat} (I : PV1MultiSourceEoLInstance ctx) : PV1EndOfLineInstance ctx :=
  ⟨I.bound, I.predRaw, I.succRaw⟩
/-- Sharply bounded predicate testing `u ∈ decSeq I.sourcesSeq`. -/
def PV1MultiSourceEoLInstance.isGivenSourceForm {ctx : Nat} (I : PV1MultiSourceEoLInstance ctx) :
    PV1SharpFormula (ctx + 1) :=
  seqMemForm (.var 0) (I.sourcesSeq.rename Fin.succ)
/-- `MS-EoL` solution predicate (`HG18` Definition 3). -/
def PV1MultiSourceEoLInstance.IsSolution {ctx : Nat} (I : PV1MultiSourceEoLInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) : Prop :=
  u ≤ evalTermPure ρ I.bound ∧ ∃ ss : List Nat, evalTermPure ρ I.sourcesSeq = encSeq ss ∧
    ((u ∈ ss ∧ (¬ I.toGraph.HasOut ρ u ∨ I.toGraph.HasIn ρ u)) ∨
     (u ∉ ss ∧ ((I.toGraph.HasIn ρ u ∧ ¬ I.toGraph.HasOut ρ u) ∨ (I.toGraph.HasOut ρ u ∧ ¬ I.toGraph.HasIn ρ u))))
/-- Sharply bounded solution formula for `MS-EoL`. -/
def PV1MultiSourceEoLInstance.isSolutionForm {ctx : Nat} (I : PV1MultiSourceEoLInstance ctx) :
    PV1SharpFormula (ctx + 1) :=
  .disj (.conj I.isGivenSourceForm (.disj (.neg I.toGraph.hasOutForm) I.toGraph.hasInForm))
    (.conj (.neg I.isGivenSourceForm) (.disj (.conj I.toGraph.hasInForm (.neg I.toGraph.hasOutForm))
      (.conj I.toGraph.hasOutForm (.neg I.toGraph.hasInForm))))
/-- Evaluation of `isSolutionForm` matches `PV1MultiSourceEoLInstance.IsSolution`. -/
theorem PV1MultiSourceEoLInstance.eval_isSolutionForm_iff {ctx : Nat} (I : PV1MultiSourceEoLInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) :
    evalSharp (consEnv u ρ) I.isSolutionForm = true ↔ (∃ ss : List Nat, evalTermPure ρ I.sourcesSeq = encSeq ss ∧
        ((u ∈ ss ∧ (¬ I.toGraph.HasOut ρ u ∨ I.toGraph.HasIn ρ u)) ∨
         (u ∉ ss ∧ ((I.toGraph.HasIn ρ u ∧ ¬ I.toGraph.HasOut ρ u) ∨
           (I.toGraph.HasOut ρ u ∧ ¬ I.toGraph.HasIn ρ u))))) := by
  obtain ⟨ss, hss, _, _, _, _⟩ := I.sourcesSeq_spec ρ
  have hmem : evalSharp (consEnv u ρ) I.isGivenSourceForm = true ↔ u ∈ ss := by
    dsimp only [PV1MultiSourceEoLInstance.isGivenSourceForm]
    rw [evalSharp_seqMemForm_iff (consEnv u ρ) _ _ ss (by rw [evalTermPure_weaken]; exact hss)]; rfl
  simp only [PV1MultiSourceEoLInstance.isSolutionForm, evalSharp, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, Ne, hmem, I.toGraph.eval_hasOutForm_iff, I.toGraph.eval_hasInForm_iff]
  exact ⟨fun h => ⟨ss, hss, h⟩, fun ⟨ss', hss', h'⟩ => by rw [encSeq_injective (hss'.symm.trans hss)] at h'; exact h'⟩
/-- **Choice-Free `MS-EoL` Totality (`multiSourceEoL_total`, `[propext, Quot.sound]`):** every `MS-EoL` is total. -/
theorem multiSourceEoL_total {ctx : Nat} (I : PV1MultiSourceEoLInstance ctx) (ρ : Fin ctx → Nat) :
    ∃ u : Nat, I.IsSolution ρ u := by
  obtain ⟨ss, hss, hpw, hne, _, hbd⟩ := I.sourcesSeq_spec ρ
  obtain ⟨u, huB, hcase⟩ := balanced_eol_witness_on_graph I.toGraph ρ ss []
    (List.Pairwise.imp (fun h => Nat.ne_of_lt h) hpw) List.nodup_nil hbd (fun _ h => nomatch h)
    (fun _ _ h => nomatch h) (by cases ss with | nil => exact absurd rfl hne | cons _ _ => simp)
  exact ⟨u, huB, ss, hss, hcase.elim (fun ⟨hs, hb⟩ => Or.inl ⟨hs, hb⟩)
    (fun h => h.elim (fun ⟨ht, _⟩ => nomatch ht) fun ⟨hns, _, hs⟩ => Or.inr ⟨hns, hs⟩)⟩
/-- Package any `PV1MultiSourceEoLInstance` as a uniform `PV1SearchProblem`. -/
def PV1MultiSourceEoLInstance.toSearchProblem {ctx : Nat} (I : PV1MultiSourceEoLInstance ctx) : PV1SearchProblem ctx :=
  sharpSearchProblem I.bound I.isSolutionForm
    (fun r => let ⟨u, hu, h⟩ := multiSourceEoL_total I r; ⟨u, hu, (I.eval_isSolutionForm_iff r u).mpr h⟩)
/-- `I.toSearchProblem.IsSolution ρ u` equals `I.IsSolution ρ u`. -/
theorem PV1MultiSourceEoLInstance.toSearchProblem_isSolution_iff {ctx : Nat} (I : PV1MultiSourceEoLInstance ctx)
    (ρ : Fin ctx → Nat) (u : Nat) : I.toSearchProblem.IsSolution ρ u ↔ I.IsSolution ρ u :=
  searchProblem_isSolution_of_sharp I.bound I.isSolutionForm _ _ I.eval_isSolutionForm_iff ρ u
/-- Syntactic `(k, m)-Source-Sink` instance (`HG18 §3.3`, `k ≠ m`) with sources `[0, k)` and sinks `[k, k+m)`. -/
structure PV1KSourceMSinkInstance (k m ctx : Nat) where
  -- Disparity between numbers of given sources and given sinks (`k ≠ m`).
  hne : k ≠ m
  -- Raw polynomial upper bound term `B₀(ρ)`.
  rawBound : PV1Term false ctx
  -- Raw predecessor pointer term.
  predRaw : PV1Term false (ctx + 1)
  -- Raw successor pointer term.
  succRaw : PV1Term false (ctx + 1)
/-- Vertex upper bound `max(rawBound(ρ), k + m - 1)`, ensuring `{0, ..., k + m - 1} ⊆ [0, bound]`. -/
def PV1KSourceMSinkInstance.bound {k m ctx : Nat} (I : PV1KSourceMSinkInstance k m ctx) : PV1Term false ctx :=
  maxTerm I.rawBound (constTerm (k + m - 1))
/-- Every given index `< k + m` satisfies `u ≤ eval bound`. -/
theorem PV1KSourceMSinkInstance.lt_km_le_bound {k m ctx : Nat} (I : PV1KSourceMSinkInstance k m ctx)
    (ρ : Fin ctx → Nat) {u : Nat} (hu : u < k + m) : u ≤ evalTermPure ρ I.bound := by
  simp only [PV1KSourceMSinkInstance.bound, evalTermPure, evalTerm_maxTerm, evalTerm_constTerm]
  exact Nat.le_trans (by omega) (Nat.le_max_right _ _)
/-- Underlying syntactic graph pointers of `(k, m)-Source-Sink`. -/
def PV1KSourceMSinkInstance.toGraph {k m ctx : Nat} (I : PV1KSourceMSinkInstance k m ctx) : PV1EndOfLineInstance ctx :=
  ⟨I.bound, I.predRaw, I.succRaw⟩
/-- `(k, m)-Source-Sink` solution predicate (`HG18 §3.3`). -/
def PV1KSourceMSinkInstance.IsSolution {k m ctx : Nat} (I : PV1KSourceMSinkInstance k m ctx)
    (ρ : Fin ctx → Nat) (u : Nat) : Prop :=
  u ≤ evalTermPure ρ I.bound ∧ ((u < k ∧ (¬ I.toGraph.HasOut ρ u ∨ I.toGraph.HasIn ρ u)) ∨
   (k ≤ u ∧ u < k + m ∧ (¬ I.toGraph.HasIn ρ u ∨ I.toGraph.HasOut ρ u)) ∨
   (k + m ≤ u ∧ ((I.toGraph.HasIn ρ u ∧ ¬ I.toGraph.HasOut ρ u) ∨ (I.toGraph.HasOut ρ u ∧ ¬ I.toGraph.HasIn ρ u))))
/-- Sharply bounded solution formula for `(k, m)-Source-Sink`. -/
def PV1KSourceMSinkInstance.isSolutionForm {k m ctx : Nat} (I : PV1KSourceMSinkInstance k m ctx) :
    PV1SharpFormula (ctx + 1) :=
  .disj (.conj (.neg (.le (constTerm k) (.var 0))) (.disj (.neg I.toGraph.hasOutForm) I.toGraph.hasInForm))
    (.disj (.conj (.conj (.le (constTerm k) (.var 0)) (.neg (.le (constTerm (k + m)) (.var 0))))
        (.disj (.neg I.toGraph.hasInForm) I.toGraph.hasOutForm))
      (.conj (.le (constTerm (k + m)) (.var 0)) (.disj (.conj I.toGraph.hasInForm (.neg I.toGraph.hasOutForm))
        (.conj I.toGraph.hasOutForm (.neg I.toGraph.hasInForm)))))
/-- Evaluation of `isSolutionForm` matches `PV1KSourceMSinkInstance.IsSolution`. -/
theorem PV1KSourceMSinkInstance.eval_isSolutionForm_iff {k m ctx : Nat} (I : PV1KSourceMSinkInstance k m ctx)
    (ρ : Fin ctx → Nat) (u : Nat) :
    evalSharp (consEnv u ρ) I.isSolutionForm = true ↔ ((u < k ∧ (¬ I.toGraph.HasOut ρ u ∨ I.toGraph.HasIn ρ u)) ∨
       (k ≤ u ∧ u < k + m ∧ (¬ I.toGraph.HasIn ρ u ∨ I.toGraph.HasOut ρ u)) ∨
       (k + m ≤ u ∧ ((I.toGraph.HasIn ρ u ∧ ¬ I.toGraph.HasOut ρ u) ∨
         (I.toGraph.HasOut ρ u ∧ ¬ I.toGraph.HasIn ρ u)))) := by
  simp only [PV1KSourceMSinkInstance.isSolutionForm, evalSharp, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, Ne, decide_eq_true_eq, evalTermPure, evalTerm_constTerm, evalTerm_var, consEnv_zero,
    I.toGraph.eval_hasOutForm_iff, I.toGraph.eval_hasInForm_iff, Bool.not_eq_false', Nat.not_le, and_assoc]
/-- **Choice-Free `(k, m)-Source-Sink` Totality (`kSourceMSink_total`, `[propext, Quot.sound]`):** total for `k ≠ m`. -/
theorem kSourceMSink_total {k m ctx : Nat} (I : PV1KSourceMSinkInstance k m ctx) (ρ : Fin ctx → Nat) :
    ∃ u : Nat, I.IsSolution ρ u := by
  let S := List.range k; let T := (List.range m).map (· + k)
  obtain ⟨u, huB, hcase⟩ := balanced_eol_witness_on_graph I.toGraph ρ S T List.nodup_range
    (nodup_map_of_inj List.nodup_range fun _ _ _ _ h => by omega)
    (fun s hs => I.lt_km_le_bound ρ (by rw [List.mem_range] at hs; omega))
    (fun t ht => by rcases List.mem_map.mp ht with ⟨j, hj, rfl⟩
                    exact I.lt_km_le_bound ρ (by rw [List.mem_range] at hj; omega))
    (fun s hs ht => by rw [List.mem_range] at hs; rcases List.mem_map.mp ht with ⟨j, _, heq⟩; omega)
    (by simp [S, T, List.length_map, List.length_range, I.hne])
  refine ⟨u, huB, ?_⟩; rcases hcase with ⟨hs, hbad⟩ | ⟨ht, hbad⟩ | ⟨hns, hnt, hsol⟩
  · exact Or.inl ⟨List.mem_range.mp hs, hbad⟩
  · rcases List.mem_map.mp ht with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
    exact Or.inr (Or.inl ⟨by omega, by omega, hbad⟩)
  · exact Or.inr (Or.inr ⟨if h2 : k + m ≤ u then h2 else by
      rcases Nat.lt_or_ge u k with h1 | h1; exact absurd (List.mem_range.mpr h1) hns
      exact absurd (List.mem_map.mpr ⟨u - k, List.mem_range.mpr (by omega), by omega⟩) hnt, hsol⟩)
/-- Package any `PV1KSourceMSinkInstance` as a uniform `PV1SearchProblem`. -/
def PV1KSourceMSinkInstance.toSearchProblem {k m ctx : Nat} (I : PV1KSourceMSinkInstance k m ctx) :
    PV1SearchProblem ctx :=
  sharpSearchProblem I.bound I.isSolutionForm
    (fun r => let ⟨u, hu, h⟩ := kSourceMSink_total I r; ⟨u, hu, (I.eval_isSolutionForm_iff r u).mpr h⟩)
/-- `I.toSearchProblem.IsSolution ρ u` equals `I.IsSolution ρ u`. -/
theorem PV1KSourceMSinkInstance.toSearchProblem_isSolution_iff {k m ctx : Nat} (I : PV1KSourceMSinkInstance k m ctx)
    (ρ : Fin ctx → Nat) (u : Nat) : I.toSearchProblem.IsSolution ρ u ↔ I.IsSolution ρ u :=
  searchProblem_isSolution_of_sharp I.bound I.isSolutionForm _ _ I.eval_isSolutionForm_iff ρ u
/-! ## Section 3: Inductive `G_l` Construction, `[HG18-E1]` Repair, `kn + k²` Codec, & Stack Equivalence -/
/-- Vertex type of Hollender–Goldberg graph `G_l` (`HG18 pp. 7–8`): `.subset xs` or `.stack ps z`. -/
inductive HG18Vertex : Type
  | subset (xs : List Nat) : HG18Vertex
  | stack (ps : List Nat) (z : HG18Vertex) : HG18Vertex
  deriving DecidableEq
/-- Total vertex count (level `l`) of an `HG18Vertex`. -/
def HG18Vertex.arity : HG18Vertex → Nat | .subset xs => xs.length | .stack ps z => ps.length + z.arity
/-- Flatten `HG18Vertex` bottom-most subset elements when needed (identical to top `xs` for `.subset`). -/
def HG18Vertex.subsetElems : HG18Vertex → List Nat | .subset xs => xs | .stack _ z => z.subsetElems
/-- Inductive semantic validity invariant for `v ∈ V_l(I, ρ)` (`HG18 p. 7`). -/
def HG18Vertex.Valid {ctx : Nat} (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) : Nat → HG18Vertex → Prop
  | l, .subset xs => xs.length = l ∧ 1 ≤ l ∧ xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, eolIsActive I ρ x
  | l, .stack ps z => 1 ≤ ps.length ∧ ps.length < l ∧ ps.Pairwise (· < ·) ∧
      (∀ p ∈ ps, eolIsPath I ρ p) ∧ z.Valid I ρ (l - ps.length)
/-- Every valid `HG18Vertex` has `v.arity = l` and `1 ≤ v.arity`. -/
theorem HG18Vertex.arity_eq_of_valid {ctx : Nat} {I : PV1EndOfLineInstance ctx} {ρ : Fin ctx → Nat} :
    ∀ {l : Nat} {v : HG18Vertex}, v.Valid I ρ l → v.arity = l ∧ 1 ≤ v.arity
  | _, .subset xs, ⟨hl, h1, _, _⟩ => by rw [HG18Vertex.arity, hl]; exact ⟨rfl, h1⟩
  | _, .stack _ z, ⟨_, hlt, _, _, hz⟩ => by have := HG18Vertex.arity_eq_of_valid hz; simp only [HG18Vertex.arity]; omega
/-- Computable `G_l` step (`useBroken = false` fixes `[HG18-E1]` `i = j`; `true` matches literal `HG18 p. 7`). -/
def glStepRec {ctx : Nat} (useBroken dirSucc : Bool) (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) :
    HG18Vertex → HG18Vertex
  | .subset xs =>
      let ps := xs.filter (fun x => evalSharp (consEnv x ρ) (eolIsPathForm I))
      let ss := xs.filter (fun x => evalSharp (consEnv x ρ) (eolIsSourceForm I))
      let ts := xs.filter (fun x => evalSharp (consEnv x ρ) (eolIsSinkForm I))
      if dirSucc then
        if ts.isEmpty then .subset (sortDedupNat (xs.map (fun x => evalTermPure (consEnv x ρ) I.succ)))
        else if ss.isEmpty && !ps.isEmpty then .stack ps (.subset ts) else .subset xs
      else
        if ss.isEmpty && !(useBroken && ts.isEmpty) then
          .subset (sortDedupNat (xs.map (fun x => evalTermPure (consEnv x ρ) I.pred)))
        else if ts.isEmpty && !ps.isEmpty && !ss.isEmpty then .stack ps (.subset ss) else .subset xs
  | .stack ps z =>
      let pz := glStepRec useBroken false I ρ z; let sz := glStepRec useBroken true I ρ z
      if dirSucc then if pz == z && !(sz == z) then .subset (sortDedupNat (ps ++ z.subsetElems)) else .stack ps pz
      else if sz == z && !(pz == z) then .subset (sortDedupNat (ps ++ z.subsetElems)) else .stack ps sz
/-- Explicit `l = 2` counterexample graph (`0 → 2 → 4`, `1 → 3 → 5`) witnessing `[HG18-E1]`. -/
def hg18CounterexampleGraph : PV1EndOfLineInstance 0 where
  bound := constTerm 5
  predRaw := condSharp (.eq (.var 0) (constTerm 2)) (constTerm 0)
    (condSharp (.eq (.var 0) (constTerm 4)) (constTerm 2)
      (condSharp (.eq (.var 0) (constTerm 3)) (constTerm 1)
        (condSharp (.eq (.var 0) (constTerm 5)) (constTerm 3) (.var 0))))
  succRaw := condSharp (.eq (.var 0) (constTerm 0)) (constTerm 2)
    (condSharp (.eq (.var 0) (constTerm 2)) (constTerm 4)
      (condSharp (.eq (.var 0) (constTerm 1)) (constTerm 3)
        (condSharp (.eq (.var 0) (constTerm 3)) (constTerm 5) (.var 0))))
/-- Closed evaluation table for `hg18CounterexampleGraph` pointers. -/
theorem hg18Cex_eval (u : Nat) : evalTermPure (consEnv u Fin.elim0) hg18CounterexampleGraph.pred =
      (if u = 2 then 0 else if u = 4 then 2 else if u = 3 then 1 else if u = 5 then 3 else Nat.min u 5) ∧
    evalTermPure (consEnv u Fin.elim0) hg18CounterexampleGraph.succ =
      (if u = 0 then 2 else if u = 2 then 4 else if u = 1 then 3 else if u = 3 then 5 else Nat.min u 5) := by
  simp only [hg18CounterexampleGraph, PV1EndOfLineInstance.pred, PV1EndOfLineInstance.succ, evalTermPure_minTerm,
    evalTermPure_condSharp, evalSharp, decide_eq_true_eq, evalTermPure_var, consEnv_zero, evalTermPure_weaken]
  simp only [evalTermPure, evalTerm_constTerm]; constructor <;>
    (rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ 6 ≤ u) with
      rfl | rfl | rfl | rfl | rfl | rfl | hge <;>
     first | decide | (simp only [eq_false (by omega : u ≠ 0), eq_false (by omega : u ≠ 1),
       eq_false (by omega : u ≠ 2), eq_false (by omega : u ≠ 3), eq_false (by omega : u ≠ 4),
       eq_false (by omega : u ≠ 5), ↓reduceIte]; rfl))
/-- `[HG18-E1]` witness (`hg18_bullet2_omitted_i_eq_j_eq_l_false_source`): `useBroken = true` fails on `{2, 3}`. -/
theorem hg18_bullet2_omitted_i_eq_j_eq_l_false_source :
    let v23 := HG18Vertex.subset [2, 3]; let v01 := HG18Vertex.subset [0, 1]; let v45 := HG18Vertex.subset [4, 5]
    let ρ := Fin.elim0; glStepRec true false hg18CounterexampleGraph ρ v23 = v23 ∧
    glStepRec true true hg18CounterexampleGraph ρ v23 = v45 ∧
    glStepRec true false hg18CounterexampleGraph ρ v45 = v23 ∧
    glStepRec false false hg18CounterexampleGraph ρ v23 = v01 ∧
    glStepRec false true hg18CounterexampleGraph ρ v01 = v23 := by
  have hcl : ∀ u, u ≤ 5 →
      (evalSharp (consEnv u Fin.elim0) (eolIsPathForm hg18CounterexampleGraph) = decide (u = 2 ∨ u = 3) ∧
       evalSharp (consEnv u Fin.elim0) (eolIsSourceForm hg18CounterexampleGraph) = decide (u = 0 ∨ u = 1) ∧
       evalSharp (consEnv u Fin.elim0) (eolIsSinkForm hg18CounterexampleGraph) = decide (u = 4 ∨ u = 5)) :=
    fun u hu => by
      have hbd : evalTermPure Fin.elim0 hg18CounterexampleGraph.bound = 5 := by
        simp [hg18CounterexampleGraph, evalTermPure, evalTerm_constTerm]
      refine ⟨Bool.eq_iff_iff.mpr ?_, Bool.eq_iff_iff.mpr ?_, Bool.eq_iff_iff.mpr ?_⟩ <;>
        (simp only [evalSharp_eolClass_iff, eolIsPath, eolIsSource, eolIsSink, PV1EndOfLineInstance.HasIn,
          PV1EndOfLineInstance.HasOut, hbd, decide_eq_true_eq]
         rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
           simp only [(hg18Cex_eval _).1, (hg18Cex_eval _).2, ↓reduceIte] <;> decide)
  dsimp only [glStepRec]
  simp only [List.filter_cons, List.filter_nil, List.map_cons, List.map_nil, hg18Cex_eval 0, hg18Cex_eval 1,
    hg18Cex_eval 2, hg18Cex_eval 3, hg18Cex_eval 4, hg18Cex_eval 5, hcl 0 (by omega), hcl 1 (by omega),
    hcl 2 (by omega), hcl 3 (by omega), hcl 4 (by omega), hcl 5 (by omega), List.isEmpty_cons, List.isEmpty_nil,
    ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
/-- Fixed-width `n`-bit LSB encoder for a natural number (`HG18 p. 7` `n`-bit element encoding). -/
def natToFixedBits : Nat → Nat → List Bool
  | 0, _ => [] | n + 1, x => decide (x % 2 = 1) :: natToFixedBits n (x / 2)
/-- Fixed-width bit-list length equals `n`. -/
theorem length_natToFixedBits : ∀ (n x : Nat), (natToFixedBits n x).length = n
  | 0, _ => rfl | n + 1, x => by simp [natToFixedBits, length_natToFixedBits n (x / 2)]
/-- Decoder inverse for `natToFixedBits`. -/
def fixedBitsToNat : List Bool → Nat | [] => 0 | b :: bs => 2 * fixedBitsToNat bs + if b then 1 else 0
/-- Round-trip of `fixedBitsToNat (natToFixedBits n x) = x % 2 ^ n`. -/
theorem fixedBitsToNat_natToFixedBits : ∀ (n x : Nat), fixedBitsToNat (natToFixedBits n x) = x % 2 ^ n
  | 0, x => by simp [natToFixedBits, fixedBitsToNat, Nat.pow_zero, Nat.mod_one]
  | n + 1, x => by
      simp only [natToFixedBits, fixedBitsToNat, fixedBitsToNat_natToFixedBits n (x / 2)]
      rw [Nat.pow_succ', mod_two_mul_pow (Nat.pow_pos (by omega))]
      by_cases hb : x % 2 = 1 <;> (simp [hb]; try omega)
/-- Flatten a list of `n`-bit fixed-width naturals into `xs.length * n` bits. -/
def encodeNatListBits (n : Nat) (xs : List Nat) : List Bool := xs.flatMap (natToFixedBits n)
/-- Length of `encodeNatListBits n xs` equals `xs.length * n`. -/
theorem length_encodeNatListBits (n : Nat) : ∀ xs : List Nat, (encodeNatListBits n xs).length = xs.length * n
  | [] => by simp [encodeNatListBits]
  | x :: xs => by
      simp [encodeNatListBits, length_natToFixedBits, length_encodeNatListBits n xs, Nat.succ_mul, Nat.add_comm]
/-- Lossless bit-string encoding of `HG18Vertex` (`HG18 p. 7` prefix-free `kn + k²` budget). -/
def encodeHG18Vertex (n : Nat) : HG18Vertex → List Bool
  | .subset xs => if xs.length ≤ 1 then encodeNatListBits n xs else false :: encodeNatListBits n xs
  | .stack ps z =>
      true :: List.replicate (ps.length - 1) false ++ [true] ++ encodeNatListBits n ps ++ encodeHG18Vertex n z
/-- Exact `HG18 p. 7` inductive bit-budget bound: `(encodeHG18Vertex n v).length ≤ l * n + l * l`. -/
theorem length_encodeHG18Vertex_le {ctx : Nat} {I : PV1EndOfLineInstance ctx} {ρ : Fin ctx → Nat} (n : Nat) :
    ∀ {l : Nat} {v : HG18Vertex}, v.Valid I ρ l → (encodeHG18Vertex n v).length ≤ l * n + l * l
  | l, .subset xs, ⟨hl, _, _, _⟩ => by
      dsimp only [encodeHG18Vertex]; split_ifs
      · simp only [length_encodeNatListBits, hl]; exact Nat.le_add_right _ _
      · have : 1 ≤ l * l := Nat.le_trans (by omega) (Nat.mul_le_mul (by omega : 2 ≤ l) (by omega : 2 ≤ l))
        simp only [List.length_cons, length_encodeNatListBits, hl]; omega
  | l, .stack ps z, ⟨h1, hlt, _, _, hz⟩ => by
      have ih := length_encodeHG18Vertex_le n hz
      simp only [encodeHG18Vertex, List.length_cons, List.length_nil, List.length_append, List.length_replicate,
        List.length_singleton, length_encodeNatListBits]
      set i := ps.length; set m := l - i
      have hmul : i * n + m * n = l * n := by rw [← Nat.add_mul, show i + m = l by omega]
      have him : i + m ≤ i * i + 2 * (i * m) := by
        have := Nat.le_mul_of_pos_right i (by omega : 0 < i); have := Nat.le_mul_of_pos_left m (by omega : 0 < i); omega
      have hsq_eq : l * l = i * i + 2 * (i * m) + m * m := by
        rw [show l = i + m by omega, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm m i]; omega
      omega
/-- Prefix `take`/`drop` identity for bit-list decoding. -/
theorem take_drop_append : ∀ (p r : List Bool), (p ++ r).take p.length = p ∧ (p ++ r).drop p.length = r
  | [], _ => ⟨rfl, rfl⟩ | b :: p, r => by simp [List.take, List.drop, take_drop_append p r]
/-- Decode `cnt` fixed-width `n`-bit naturals from a bit-list. -/
def decodeNatListBits (n : Nat) : Nat → List Bool → Option (List Nat × List Bool)
  | 0, bs => some ([], bs)
  | c + 1, bs =>
      if n ≤ bs.length then do
        let (tl, r2) ← decodeNatListBits n c (bs.drop n); some (fixedBitsToNat (bs.take n) :: tl, r2)
      else none
/-- Lossless round-trip of `decodeNatListBits` on `encodeNatListBits n xs ++ suf`. -/
theorem decodeNatListBits_append (n : Nat) : ∀ (xs : List Nat) (suf : List Bool),
    (∀ x ∈ xs, x < 2 ^ n) → decodeNatListBits n xs.length (encodeNatListBits n xs ++ suf) = some (xs, suf)
  | [], _, _ => rfl
  | x :: xs, suf, hx => by
      have hlen := length_natToFixedBits n x
      have htd := hlen ▸ take_drop_append (natToFixedBits n x) (List.flatMap (natToFixedBits n) xs ++ suf)
      have hle : n ≤ (natToFixedBits n x ++ (List.flatMap (natToFixedBits n) xs ++ suf)).length := by simp [hlen]
      simp only [encodeNatListBits, List.flatMap_cons, List.append_assoc, List.length_cons, decodeNatListBits, hle,
        ↓reduceIte, htd.1, htd.2, fixedBitsToNat_natToFixedBits n x, Nat.mod_eq_of_lt (hx x List.mem_cons_self)]
      change (do let r ← decodeNatListBits n xs.length (encodeNatListBits n xs ++ suf); some (x :: r.1, r.2)) = _
      rw [decodeNatListBits_append n xs suf fun y hy => hx y (List.mem_cons_of_mem x hy)]; rfl
/-- Read unary length `t` of leading `false`s terminated by `true`. -/
def readUnaryPrefix : List Bool → Option (Nat × List Bool)
  | [] => none | true :: bs => some (0, bs) | false :: bs => (readUnaryPrefix bs).map fun (t, r) => (t + 1, r)
/-- Unary prefix round-trip. -/
theorem readUnaryPrefix_replicate : ∀ (t : Nat) (r : List Bool),
    readUnaryPrefix (List.replicate t false ++ true :: r) = some (t, r)
  | 0, _ => rfl | t + 1, r => by simp [List.replicate_succ, readUnaryPrefix, readUnaryPrefix_replicate t r]
/-- Lossless decoder inverse for `encodeHG18Vertex` (`HG18 p. 7`), returning `(v, remainingSuffix)`. -/
def decodeHG18Aux (n : Nat) : Nat → List Bool → Option (HG18Vertex × List Bool)
  | 0, _ => none | 1, bs => (decodeNatListBits n 1 bs).map fun (xs, r) => (.subset xs, r)
  | _ + 2, [] => none | l + 2, false :: rest => (decodeNatListBits n (l + 2) rest).map fun (xs, r) => (.subset xs, r)
  | l + 2, true :: rest => do
      let (t, r1) ← readUnaryPrefix rest; if _hlt : t + 1 < l + 2 then do
        let (ps, r2) ← decodeNatListBits n (t + 1) r1; let (z, r3) ← decodeHG18Aux n (l + 2 - (t + 1)) r2
        some (.stack ps z, r3)
      else none
termination_by l => l
/-- Top-level decoder for `encodeHG18Vertex`. -/
def decodeHG18Vertex (n l : Nat) (bs : List Bool) : Option HG18Vertex :=
  match decodeHG18Aux n l bs with | some (v, []) => some v | _ => none
/-- Helper predicate: every vertex element stored inside an `HG18Vertex` is `< 2^n`. -/
def HG18Vertex.Bounded (K : Nat) : HG18Vertex → Prop
  | .subset xs => ∀ x ∈ xs, x < K | .stack ps z => (∀ p ∈ ps, p < K) ∧ z.Bounded K
/-- Prefix-free lossless round-trip `decodeHG18Aux n l (encodeHG18Vertex n v ++ suf) = some (v, suf)`. -/
theorem decodeHG18Aux_encode {ctx : Nat} {I : PV1EndOfLineInstance ctx} {ρ : Fin ctx → Nat} (n : Nat) :
    ∀ {l : Nat} {v : HG18Vertex} (suf : List Bool), v.Valid I ρ l → v.Bounded (2 ^ n) →
      decodeHG18Aux n l (encodeHG18Vertex n v ++ suf) = some (v, suf)
  | 0, .subset _, _, ⟨_, h1, _, _⟩, _ => by omega
  | 1, .subset xs, suf, ⟨hl, _, _, _⟩, hbd => by
      simp only [encodeHG18Vertex, hl, Nat.le_refl, ↓reduceIte, decodeHG18Aux]
      rw [← hl, decodeNatListBits_append n xs suf hbd]; rfl
  | l + 2, .subset xs, suf, ⟨hl, _, _, _⟩, hbd => by
      simp only [encodeHG18Vertex, show ¬ xs.length ≤ 1 by omega, ↓reduceIte, List.cons_append, decodeHG18Aux]
      rw [← hl, decodeNatListBits_append n xs suf hbd]; rfl
  | l, .stack ps z, suf, ⟨_, hlt, _, _, hz⟩, ⟨hps_bd, hz_bd⟩ => by
      obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
      simp only [encodeHG18Vertex, List.cons_append, List.append_assoc, List.singleton_append, decodeHG18Aux]
      rw [readUnaryPrefix_replicate (ps.length - 1)]; dsimp only [Bind.bind, Option.bind]
      rw [show ps.length - 1 + 1 = ps.length by omega]; split_ifs; simp only [List.nil_append]
      rw [decodeNatListBits_append n ps _ hps_bd]; dsimp only; rw [decodeHG18Aux_encode n suf hz hz_bd]
/-- Exact global lossless decoding `decodeHG18Vertex n l (encodeHG18Vertex n v) = some v`. -/
theorem decodeHG18Vertex_encode {ctx : Nat} {I : PV1EndOfLineInstance ctx} {ρ : Fin ctx → Nat}
    (n l : Nat) (v : HG18Vertex) (hv : v.Valid I ρ l) (hbd : v.Bounded (2 ^ n)) :
    decodeHG18Vertex n l (encodeHG18Vertex n v) = some v := by
  unfold decodeHG18Vertex; rw [← List.append_nil (encodeHG18Vertex n v), decodeHG18Aux_encode n [] hv hbd]
/-- Flatten an `HG18Vertex` into a non-empty stack list `[ps_1, ..., ps_r, xs_0]`. -/
def hg18ToStack : HG18Vertex → List (List Nat) | .subset xs => [xs] | .stack ps z => ps :: hg18ToStack z
/-- Reconstruct an `HG18Vertex` from a non-empty stack list `[ps_1, ..., ps_r, xs_0]`. -/
def stackToHg18 : List (List Nat) → Option HG18Vertex
  | [] => none | [xs] => some (.subset xs) | ps :: rest => (stackToHg18 rest).map (.stack ps)
/-- Round-trip `stackToHg18 (hg18ToStack v) = some v`. -/
theorem stackToHg18_hg18ToStack : ∀ v : HG18Vertex, stackToHg18 (hg18ToStack v) = some v
  | .subset _ => rfl
  | .stack ps z => by
      cases hz : hg18ToStack z with
      | nil => cases z <;> simp [hg18ToStack] at hz
      | cons a b =>
          change stackToHg18 (ps :: hg18ToStack z) = _; rw [hz]
          change (stackToHg18 (a :: b)).map (HG18Vertex.stack ps) = _; rw [← hz, stackToHg18_hg18ToStack z]; rfl
/-- `stack` is never a base `subset`: non-recursive bottom equivalence on flat stack `st.reverse`. -/
inductive GLBaseResult : Type | one (ys : List Nat) : GLBaseResult | push (ps zs : List Nat) : GLBaseResult
/-- Single-level step on the bottom frame `xs` for direction `dirSucc` (already fixed for `i = j`). -/
def glBaseStep {ctx : Nat} (dirSucc : Bool) (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat)
    (xs : List Nat) : GLBaseResult :=
  let ps := xs.filter (fun x => evalSharp (consEnv x ρ) (eolIsPathForm I))
  let ss := xs.filter (fun x => evalSharp (consEnv x ρ) (eolIsSourceForm I))
  let ts := xs.filter (fun x => evalSharp (consEnv x ρ) (eolIsSinkForm I))
  if dirSucc then if ts.isEmpty then .one (sortDedupNat (xs.map (fun x => evalTermPure (consEnv x ρ) I.succ)))
    else if ss.isEmpty && !ps.isEmpty then .push ps ts else .one xs
  else if ss.isEmpty then .one (sortDedupNat (xs.map (fun x => evalTermPure (consEnv x ρ) I.pred)))
    else if ts.isEmpty && !ps.isEmpty then .push ps ss else .one xs
/-- Flat non-recursive `O(1)`-pass stack transition matching `glStepRec false dirSucc`. -/
def glStackStep {ctx : Nat} (dirSucc : Bool) (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat)
    (st : List (List Nat)) : List (List Nat) :=
  match st.reverse with
  | [] => []
  | [xs] => match glBaseStep dirSucc I ρ xs with | .one ys => [ys] | .push pn rn => [pn, rn]
  | xs :: ps :: revRest =>
      let effSucc := xor dirSucc ((revRest.length + 1) % 2 == 1)
      let allSink := xs.all (fun x => evalSharp (consEnv x ρ) (eolIsSinkForm I))
      let allSrc := xs.all (fun x => evalSharp (consEnv x ρ) (eolIsSourceForm I))
      if (effSucc && allSink) || (!effSucc && allSrc) then revRest.reverse ++ [sortDedupNat (ps ++ xs)]
      else match glBaseStep effSucc I ρ xs with
        | .one ys => revRest.reverse ++ [ps, ys] | .push pn rn => revRest.reverse ++ [ps, pn, rn]
/-- Helper: in any `G_l`, `glStepRec false dirSucc` on `.subset xs` maps `hg18ToStack` identically to `glBaseStep`. -/
theorem hg18ToStack_glStepRec_subset {ctx : Nat} (dirSucc : Bool) (I : PV1EndOfLineInstance ctx)
    (ρ : Fin ctx → Nat) (xs : List Nat) :
    hg18ToStack (glStepRec false dirSucc I ρ (.subset xs)) =
      match glBaseStep dirSucc I ρ xs with | .one ys => [ys] | .push pn rn => [pn, rn] := by
  cases dirSucc
  · cases hss : (xs.filter (fun x => evalSharp (consEnv x ρ) (eolIsSourceForm I))).isEmpty <;>
      (simp only [glStepRec, glBaseStep, hss, Bool.false_and, Bool.false_eq_true, Bool.not_true, Bool.not_false,
        Bool.and_true, Bool.and_false, ↓reduceIte]; first | (split_ifs <;> rfl) | rfl)
  · simp only [glStepRec, glBaseStep, Bool.false_and, Bool.not_false, Bool.and_true, ↓reduceIte]; split_ifs <;> rfl
/-- Helper: `.stack ps z` in `G_l` can never be a source (`P = self ∧ S ≠ self`) or sink (`S = self ∧ P ≠ self`). -/
theorem glStepRec_stack_not_endpoint {ctx : Nat} (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat)
    (ps : List Nat) (z : HG18Vertex) :
    ¬ (glStepRec false false I ρ (.stack ps z) = .stack ps z ∧ glStepRec false true I ρ (.stack ps z) ≠ .stack ps z) ∧
    ¬ (glStepRec false true I ρ (.stack ps z) = .stack ps z ∧
        glStepRec false false I ρ (.stack ps z) ≠ .stack ps z) := by
  dsimp only [glStepRec]; set pz := glStepRec false false I ρ z; set sz := glStepRec false true I ρ z
  rw [show (glStepRec false false I ρ z == z) = decide (pz = z) from rfl,
    show (glStepRec false true I ρ z == z) = decide (sz = z) from rfl]
  by_cases hpz : pz = z <;> by_cases hsz : sz = z <;>
    simp only [hpz, hsz, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> rintro ⟨ha, hb⟩ <;> first
      | exact absurd rfl hb | exact hb (by rw [hsz]) | exact hb (by rw [hpz]) | cases ha
      | (rw [HG18Vertex.stack.injEq] at ha; first | exact hpz ha.2 | exact hsz ha.2)
/-- Helper: an injective self-map on a `Nodup` list is surjective (`∀ x ∈ L, x ∈ L.map f`). -/
theorem mem_map_self_of_inj_subset : ∀ {L : List Nat} {f : Nat → Nat},
    L.Nodup → (∀ x ∈ L, f x ∈ L) → (∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) → ∀ x ∈ L, x ∈ L.map f := by
  intro L f hnd hsub hinj x hx
  rcases Nat.eq_zero_or_pos ((L.filter (fun z => !((L.map f).elem z))).length) with h0 | hpos
  · by_cases hm : x ∈ L.map f; exact hm
    exact absurd (List.eq_nil_of_length_eq_zero h0 ▸ List.mem_filter.mpr ⟨hx, by simp [hm]⟩) (by simp)
  · obtain ⟨z0, hz0_L, hz0_not⟩ := exists_mem_of_filter_length_pos hpos
    simp only [List.elem_eq_mem, Bool.not_eq_true', decide_eq_false_iff_not] at hz0_not
    have hlen := nodup_length_le_of_subset (nodup_map_of_inj hnd hinj) fun y hy => by
      rcases List.mem_map.mp hy with ⟨w, hw, hw_eq⟩
      exact (List.mem_erase_of_ne fun heq : y = z0 => hz0_not (heq ▸ hy)).mpr (hw_eq ▸ hsub w hw)
    have := List.length_erase_of_mem hz0_L; have := List.length_pos_of_mem hz0_L
    simp only [List.length_map] at hlen; omega
/-- Helper: `filter f xs` is empty iff `∀ x ∈ xs, f x = false`. -/
theorem filter_isEmpty_iff_false (f : Nat → Bool) (xs : List Nat) :
    (xs.filter f).isEmpty = true ↔ ∀ x ∈ xs, f x = false := by
  simp only [List.isEmpty_iff, List.filter_eq_nil_iff, Bool.eq_false_iff, Ne]
/-- Mutual exclusion between `eolIsPathForm`, `eolIsSourceForm`, and `eolIsSinkForm`. -/
theorem eol_class_disjoint {ctx : Nat} (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) (w : Nat) :
    (evalSharp (consEnv w ρ) (eolIsPathForm I) = true →
      evalSharp (consEnv w ρ) (eolIsSourceForm I) = false ∧ evalSharp (consEnv w ρ) (eolIsSinkForm I) = false) ∧
    (evalSharp (consEnv w ρ) (eolIsSourceForm I) = true →
      evalSharp (consEnv w ρ) (eolIsPathForm I) = false ∧ evalSharp (consEnv w ρ) (eolIsSinkForm I) = false) ∧
    (evalSharp (consEnv w ρ) (eolIsSinkForm I) = true →
      evalSharp (consEnv w ρ) (eolIsPathForm I) = false ∧ evalSharp (consEnv w ρ) (eolIsSourceForm I) = false) := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩ <;> first
    | (cases hs : evalSharp (consEnv w ρ) (eolIsSourceForm I); rfl; first
       | exact absurd ((evalSharp_eolClass_iff I ρ w).2.2.1.mp h).2.1 ((evalSharp_eolClass_iff I ρ w).1.mp hs).2.1
       | exact absurd ((evalSharp_eolClass_iff I ρ w).1.mp hs).2.2 ((evalSharp_eolClass_iff I ρ w).2.1.mp h).2.2)
    | (cases ht : evalSharp (consEnv w ρ) (eolIsSinkForm I); rfl; first
       | exact absurd ((evalSharp_eolClass_iff I ρ w).2.2.1.mp h).2.2 ((evalSharp_eolClass_iff I ρ w).2.1.mp ht).2.2
       | exact absurd ((evalSharp_eolClass_iff I ρ w).1.mp h).2.2 ((evalSharp_eolClass_iff I ρ w).2.1.mp ht).2.2)
    | (cases hp : evalSharp (consEnv w ρ) (eolIsPathForm I); rfl; first
       | exact absurd ((evalSharp_eolClass_iff I ρ w).2.2.1.mp hp).2.1 ((evalSharp_eolClass_iff I ρ w).1.mp h).2.1
       | exact absurd ((evalSharp_eolClass_iff I ρ w).2.2.1.mp hp).2.2 ((evalSharp_eolClass_iff I ρ w).2.1.mp h).2.2)
/-- Active vertex whose `eolIsSourceForm` is `false` has an incoming edge `HasIn`. -/
theorem eol_active_hasIn {ctx : Nat} {I : PV1EndOfLineInstance ctx} {ρ : Fin ctx → Nat} {x : Nat}
    (ha : eolIsActive I ρ x) (hns : evalSharp (consEnv x ρ) (eolIsSourceForm I) = false) : I.HasIn ρ x :=
  ha.2.elim id fun hO => by
    cases hi : evalSharp (consEnv x ρ) I.hasInForm
    · exact absurd ((evalSharp_eolClass_iff I ρ x).1.mpr
        ⟨ha.1, (fun h => by rw [(I.eval_hasInForm_iff ρ x).mpr h] at hi; cases hi), hO⟩) (by rw [hns]; decide)
    · exact (I.eval_hasInForm_iff ρ x).mp hi
/-- Active vertex whose `eolIsSinkForm` is `false` has an outgoing edge `HasOut`. -/
theorem eol_active_hasOut {ctx : Nat} {I : PV1EndOfLineInstance ctx} {ρ : Fin ctx → Nat} {x : Nat}
    (ha : eolIsActive I ρ x) (hnt : evalSharp (consEnv x ρ) (eolIsSinkForm I) = false) : I.HasOut ρ x :=
  ha.2.elim (fun hI => by
    cases ho : evalSharp (consEnv x ρ) I.hasOutForm
    · exact absurd ((evalSharp_eolClass_iff I ρ x).2.1.mpr
        ⟨ha.1, hI, (fun h => by rw [(I.eval_hasOutForm_iff ρ x).mpr h] at ho; cases ho)⟩) (by rw [hnt]; decide)
    · exact (I.eval_hasOutForm_iff ρ x).mp ho) id
/-- Characterization of valid subset endpoints in `G_l`: source iff `xs ⊆ V^s`, sink iff `xs ⊆ V^t`. -/
theorem glStepRec_subset_endpoint_iff {ctx : Nat} {I : PV1EndOfLineInstance ctx} {ρ : Fin ctx → Nat}
    (hmc : MutuallyConsistentGraph I ρ) {l : Nat} {xs : List Nat} (hv : (HG18Vertex.subset xs).Valid I ρ l) :
    ((glStepRec false false I ρ (.subset xs) = .subset xs ∧ glStepRec false true I ρ (.subset xs) ≠ .subset xs) ↔
      ∀ x ∈ xs, evalSharp (consEnv x ρ) (eolIsSourceForm I) = true) ∧
    ((glStepRec false true I ρ (.subset xs) = .subset xs ∧ glStepRec false false I ρ (.subset xs) ≠ .subset xs) ↔
      ∀ x ∈ xs, evalSharp (consEnv x ρ) (eolIsSinkForm I) = true) := by
  rcases hv with ⟨hl, _, hpw, hact⟩; have hnd := List.Pairwise.imp (fun h => Nat.ne_of_lt h) hpw
  have hxs_ne : xs ≠ [] := fun h => by simp [h] at hl; omega
  let isP := fun x => evalSharp (consEnv x ρ) (eolIsPathForm I)
  let isS := fun x => evalSharp (consEnv x ρ) (eolIsSourceForm I)
  let isT := fun x => evalSharp (consEnv x ρ) (eolIsSinkForm I)
  have hpart : ∀ x ∈ xs, (isP x = true ∧ isS x = false ∧ isT x = false) ∨
      (isP x = false ∧ isS x = true ∧ isT x = false) ∨ (isP x = false ∧ isS x = false ∧ isT x = true) := fun x hx => by
    have ⟨_, _⟩ := hact x hx; by_cases hI : I.HasIn ρ x <;> by_cases hO : I.HasOut ρ x <;> simp only [isP, isS, isT,
      Bool.eq_false_iff, Ne, evalSharp_eolClass_iff, eolIsPath, eolIsSource, eolIsSink] <;> tauto
  let S := fun x => evalTermPure (consEnv x ρ) I.succ; let P := fun x => evalTermPure (consEnv x ρ) I.pred
  have hS_noSrc : ∀ x ∈ xs, ∀ s ∈ xs, isS s = true → S x ≠ s := fun x hx s _ hSs heq => by
    have hs_ni := ((evalSharp_eolClass_iff I ρ s).1.mp hSs).2.1; by_cases hOx : I.HasOut ρ x
    · exact hs_ni ⟨by rw [← heq, hOx.2]; exact Ne.symm hOx.1, by rw [← heq, hOx.2]⟩
    · have hfx : S x = x := if hne : S x = x then hne else absurd ⟨hne, (hmc x (hact x hx).1).1 hne⟩ hOx
      exact hs_ni (by rw [← heq, hfx]; exact (hact x hx).2.elim id fun h => absurd h hOx)
  have hP_noSink : ∀ x ∈ xs, ∀ t ∈ xs, isT t = true → P x ≠ t := fun x hx t _ hTt heq => by
    have ht_no := ((evalSharp_eolClass_iff I ρ t).2.1.mp hTt).2.2; by_cases hIx : I.HasIn ρ x
    · exact ht_no ⟨by rw [← heq, hIx.2]; exact Ne.symm hIx.1, by rw [← heq, hIx.2]⟩
    · have hfx : P x = x := if hne : P x = x then hne else absurd ⟨hne, (hmc x (hact x hx).1).2 hne⟩ hIx
      exact ht_no (by rw [← heq, hfx]; exact (hact x hx).2.elim (fun h => absurd h hIx) id)
  have hSP_cycle : (∀ x ∈ xs, isP x = true) → (sortDedupNat (xs.map P) = xs ↔ sortDedupNat (xs.map S) = xs) := by
    have hmap : ∀ f g, (∀ x ∈ xs, g (f x) = x) → (∀ x ∈ xs, f (g x) = x) →
        sortDedupNat (xs.map f) = xs → sortDedupNat (xs.map g) = xs := fun f g hgf hfg heqf =>
      have hg_sub : ∀ x ∈ xs, g x ∈ xs := fun x hx => by
        rcases List.mem_map.mp (mem_sortDedupNat.mp (heqf ▸ hx)) with ⟨y, hy, hfy⟩; rw [← hfy, hgf y hy]; exact hy
      strictSorted_eq_of_mem_iff (pairwise_sortDedupNat _) hpw fun z => by
        rw [mem_sortDedupNat]; exact ⟨fun hz => by rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩; exact hg_sub w hw,
          mem_map_self_of_inj_subset hnd hg_sub (fun x hx y hy h => by rw [← hfg x hx, ← hfg y hy, h]) z⟩
    intro hP; have hps := fun x hx => ((evalSharp_eolClass_iff I ρ x).2.2.1.mp (hP x hx)).2
    exact ⟨hmap P S (fun x hx => (hps x hx).1.2) (fun x hx => (hps x hx).2.2),
      hmap S P (fun x hx => (hps x hx).2.2) (fun x hx => (hps x hx).1.2)⟩
  set ps := xs.filter isP
  have hgen : ∀ (isA isB : Nat → Bool) (f g : Nat → Nat),
      (∀ x ∈ xs, (isP x = true ∧ isA x = false ∧ isB x = false) ∨ (isP x = false ∧ isA x = true ∧ isB x = false) ∨
        (isP x = false ∧ isA x = false ∧ isB x = true)) →
      (∀ x ∈ xs, ∀ a ∈ xs, isA a = true → f x ≠ a) → (∀ x ∈ xs, ∀ b ∈ xs, isB b = true → g x ≠ b) →
      ((∀ x ∈ xs, isP x = true) → sortDedupNat (xs.map g) = xs → sortDedupNat (xs.map f) = xs) →
      (((if (xs.filter isA).isEmpty then HG18Vertex.subset (sortDedupNat (xs.map g))
         else if (xs.filter isB).isEmpty && !ps.isEmpty && !(xs.filter isA).isEmpty
         then HG18Vertex.stack ps (.subset (xs.filter isA)) else .subset xs) = .subset xs ∧
        (if (xs.filter isB).isEmpty then HG18Vertex.subset (sortDedupNat (xs.map f))
         else if (xs.filter isA).isEmpty && !ps.isEmpty then HG18Vertex.stack ps (.subset (xs.filter isB))
         else .subset xs) ≠ .subset xs) ↔ ∀ x ∈ xs, isA x = true) := fun isA isB f g hpt hfA hgB hcyc => by
    set aa := xs.filter isA; set bb := xs.filter isB; constructor
    · rintro ⟨ha_eq, hb_ne⟩ x hx; cases hA : aa.isEmpty
      · cases hB : bb.isEmpty <;> cases hPe : ps.isEmpty <;> simp [hA, hB, hPe] at ha_eq hb_ne
        rcases hpt x hx with ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩ <;>
          first | (rw [(filter_isEmpty_iff_false isP xs).mp hPe x hx] at h1; cases h1) | exact h2
                | (rw [(filter_isEmpty_iff_false isB xs).mp hB x hx] at h3; cases h3)
      · exfalso; simp only [hA, ↓reduceIte, HG18Vertex.subset.injEq] at ha_eq
        have hA0 := (filter_isEmpty_iff_false isA xs).mp hA; cases hB : bb.isEmpty
        · obtain ⟨b, hbf⟩ := List.exists_mem_of_ne_nil bb (fun h => by simp [h] at hB)
          have hbm := List.mem_filter.mp hbf
          rcases List.mem_map.mp (mem_sortDedupNat.mp (ha_eq ▸ hbm.1)) with ⟨w, hw, hgw⟩
          exact hgB w hw b hbm.1 hbm.2 hgw
        · have hallP : ∀ y ∈ xs, isP y = true := fun y hy => (hpt y hy).elim (·.1) fun h =>
            h.elim (fun h' => by rw [hA0 y hy] at h'; cases h'.2.1)
              (fun h' => by rw [(filter_isEmpty_iff_false isB xs).mp hB y hy] at h'; cases h'.2.2)
          simp only [hB, ↓reduceIte] at hb_ne; exact hb_ne (congrArg HG18Vertex.subset (hcyc hallP ha_eq))
    · intro hallA; obtain ⟨x0, hx0⟩ := List.exists_mem_of_ne_nil xs hxs_ne
      have hB0 : bb.isEmpty = true := (filter_isEmpty_iff_false isB xs).mpr fun x hx => (hpt x hx).elim
        (fun h => by rw [hallA x hx] at h; cases h.2.1)
        (fun h => h.elim (·.2.2) (fun h' => by rw [hallA x hx] at h'; cases h'.2.1))
      have hP0 : ps.isEmpty = true := (filter_isEmpty_iff_false isP xs).mpr fun x hx => (hpt x hx).elim
        (fun h => by rw [hallA x hx] at h; cases h.2.1)
        (fun h => h.elim (·.1) (fun h' => by rw [hallA x hx] at h'; cases h'.2.1))
      have hAf : aa.isEmpty = false := by
        cases h : aa.isEmpty; rfl
        exact absurd (hallA x0 hx0) (by rw [(filter_isEmpty_iff_false isA xs).mp h x0 hx0]; simp)
      simp only [hAf, hB0, hP0, Bool.false_eq_true, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_false, ↓reduceIte, ne_eq, HG18Vertex.subset.injEq, true_and]
      intro heq; rcases List.mem_map.mp (mem_sortDedupNat.mp (heq ▸ hx0)) with ⟨w, hw, hfw⟩
      exact hfA w hw x0 hx0 (hallA x0 hx0) hfw
  have hdrop : ∀ (a b : List Nat) (v1 v2 : HG18Vertex), (if a.isEmpty then v1
      else if b.isEmpty && !ps.isEmpty && !a.isEmpty then v2 else .subset xs) =
      (if a.isEmpty then v1 else if b.isEmpty && !ps.isEmpty then v2 else .subset xs) := fun a _ _ _ => by
    cases a.isEmpty <;> simp
  simp only [glStepRec, Bool.false_and, Bool.not_false, Bool.and_true]
  refine ⟨hgen isS isT S P hpart hS_noSrc hP_noSink (fun hp => (hSP_cycle hp).mp), ?_⟩
  rw [hdrop (xs.filter isS) (xs.filter isT)]
  have hres := hgen isT isS P S (fun x hx => (hpart x hx).elim (fun ⟨a, b, c⟩ => Or.inl ⟨a, c, b⟩)
    (fun h => h.elim (fun ⟨a, b, c⟩ => Or.inr (Or.inr ⟨a, c, b⟩)) (fun ⟨a, b, c⟩ => Or.inr (Or.inl ⟨a, c, b⟩))))
    hP_noSink hS_noSrc (fun hp => (hSP_cycle hp).mpr)
  rwa [hdrop (xs.filter isT) (xs.filter isS)] at hres
/-- Helper: pushing a frame `ps` onto a stack of length `≥ 2` complements parity in `glStackStep`. -/
theorem glStackStep_cons {ctx : Nat} (dirSucc : Bool) (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat)
    (ps : List Nat) {stZ : List (List Nat)} (hlen : 2 ≤ stZ.length) :
    glStackStep dirSucc I ρ (ps :: stZ) = ps :: glStackStep (!dirSucc) I ρ stZ := by
  have hrev_len : 2 ≤ stZ.reverse.length := by rw [List.length_reverse]; exact hlen
  cases hrev : stZ.reverse with | nil => simp [hrev] at hrev_len | cons xs0 t1 => cases t1 with
    | nil => simp [hrev] at hrev_len
    | cons p1 revRestZ =>
      dsimp only [glStackStep]; rw [hrev, show (ps :: stZ).reverse = xs0 :: p1 :: (revRestZ ++ [ps]) by
        simp [List.reverse_cons, hrev, List.cons_append]]
      have hpar : xor dirSucc (((revRestZ ++ [ps]).length + 1) % 2 == 1) =
          xor (!dirSucc) ((revRestZ.length + 1) % 2 == 1) := by
        simp only [List.length_append, List.length_singleton]
        rcases Nat.mod_two_eq_zero_or_one revRestZ.length with h | h <;> cases dirSucc <;> simp [h, Nat.add_mod]
      simp only [hpar, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      split_ifs; rfl; cases glBaseStep (xor (!dirSucc) ((revRestZ.length + 1) % 2 == 1)) I ρ xs0 <;> rfl
/-- Helper: single-frame `glStackStep_equiv_hg18` base lemma parameterized by `dirSucc`. -/
theorem glStackStep_equiv_stack_subset {ctx : Nat} {I : PV1EndOfLineInstance ctx} {ρ : Fin ctx → Nat}
    (hmc : MutuallyConsistentGraph I ρ) (dirSucc : Bool) {l : Nat} (ps xs0 : List Nat)
    (hz : (HG18Vertex.subset xs0).Valid I ρ l) :
    hg18ToStack (glStepRec false dirSucc I ρ (.stack ps (.subset xs0))) = glStackStep dirSucc I ρ [ps, xs0] := by
  have hsub := glStepRec_subset_endpoint_iff hmc hz
  have hcond : ∀ (b1 b2 : Bool) (P : Prop) [Decidable P], ((glStepRec false b1 I ρ (.subset xs0) = .subset xs0 ∧
          glStepRec false b2 I ρ (.subset xs0) ≠ .subset xs0) ↔ P) →
      (glStepRec false b1 I ρ (.subset xs0) == .subset xs0 &&
        !(glStepRec false b2 I ρ (.subset xs0) == .subset xs0)) = decide P := fun b1 b2 P _ hiff => by
    cases hP : decide P <;> simp only [Bool.eq_false_iff, Ne, decide_eq_true_eq, decide_eq_false_iff_not] at hP
    · cases hA : glStepRec false b1 I ρ (.subset xs0) == .subset xs0 <;>
        cases hB : glStepRec false b2 I ρ (.subset xs0) == .subset xs0 <;> try rfl
      exact absurd (hiff.mp ⟨eq_of_beq hA, fun h => by rw [h, beq_self_eq_true] at hB; cases hB⟩) hP
    · obtain ⟨e1, e2⟩ := hiff.mpr hP
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, e1, beq_false_of_ne e2, and_self]
  dsimp only [glStackStep]; cases dirSucc <;> rw [glStepRec.eq_2] <;>
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.length_nil, Nat.zero_add,
      show (1 % 2 == 1) = true from rfl, Bool.false_xor, Bool.xor_true, Bool.true_and, Bool.false_and, Bool.or_false,
      Bool.false_or, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.all_eq_true,
      hcond true false _ hsub.2, hcond false true _ hsub.1, decide_eq_true_eq] <;>
    (split_ifs <;> simp only [hg18ToStack, List.nil_append, HG18Vertex.subsetElems, hg18ToStack_glStepRec_subset]) <;>
    [cases glBaseStep true I ρ xs0 <;> rfl; cases glBaseStep false I ρ xs0 <;> rfl]
/-- Exact stack equivalence (`glStackStep_equiv_hg18`): `glStackStep` matches `glStepRec false` on valid `v`. -/
theorem glStackStep_equiv_hg18 {ctx : Nat} {I : PV1EndOfLineInstance ctx} {ρ : Fin ctx → Nat}
    (hmc : MutuallyConsistentGraph I ρ) : ∀ (dirSucc : Bool) {l : Nat} {v : HG18Vertex},
    v.Valid I ρ l → hg18ToStack (glStepRec false dirSucc I ρ v) = glStackStep dirSucc I ρ (hg18ToStack v)
  | dirSucc, _, .subset xs, _ => by
      rw [hg18ToStack_glStepRec_subset]; simp [glStackStep, hg18ToStack, List.reverse_singleton]
  | dirSucc, _, .stack ps (.subset xs0), ⟨_, _, _, _, hz⟩ => glStackStep_equiv_stack_subset hmc dirSucc ps xs0 hz
  | dirSucc, _, .stack ps (.stack ps' z'), ⟨_, _, _, _, hz⟩ => by
      have hne := glStepRec_stack_not_endpoint I ρ ps' z'
      have hlen2 : 2 ≤ (hg18ToStack (.stack ps' z')).length := by cases z' <;> simp [hg18ToStack]
      rw [hg18ToStack, glStackStep_cons dirSucc I ρ ps hlen2, ← glStackStep_equiv_hg18 hmc (!dirSucc) hz]
      have hnPop : ∀ (b1 b2 : Bool), ¬ (glStepRec false b1 I ρ (.stack ps' z') = .stack ps' z' ∧
            glStepRec false b2 I ρ (.stack ps' z') ≠ .stack ps' z') →
          ((glStepRec false b1 I ρ (.stack ps' z') == .stack ps' z') &&
            !(glStepRec false b2 I ρ (.stack ps' z') == .stack ps' z')) = false := fun b1 b2 hnot => by
        cases hA : glStepRec false b1 I ρ (.stack ps' z') == .stack ps' z' <;>
          cases hB : glStepRec false b2 I ρ (.stack ps' z') == .stack ps' z' <;> try rfl
        exact absurd ⟨eq_of_beq hA, fun h => by rw [h, beq_self_eq_true] at hB; cases hB⟩ hnot
      cases dirSucc
      · rw [glStepRec.eq_2]; simp only [Bool.false_eq_true, ↓reduceIte, hnPop true false hne.2]; rfl
      · rw [glStepRec.eq_2]; simp only [Bool.false_eq_true, ↓reduceIte, hnPop false true hne.1]; rfl
/-! ## Section 4: `G_l` Stack Machine, `Theorem 1`, `Remark 1`, & `§3.3` Equivalence -/
/-- Constant `encSeq xs` constructor term in pure `PV₁`. -/
def encSeqConstTerm {b : Bool} {ctx : Nat} : List Nat → PV1Term b ctx
  | [] => zeroTerm
  | a :: rest => seqConsTerm (constTerm a) (encSeqConstTerm rest)
/-- Evaluation of `encSeqConstTerm`. -/
@[simp] theorem evalTermPure_encSeqConstTerm {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ xs : List Nat, evalTermPure ρ (encSeqConstTerm xs) = encSeq xs
  | [] => rfl
  | a :: rest => by
      simp only [encSeqConstTerm, evalTermPure_seqConsTerm, evalTermPure_constTerm, evalTermPure_encSeqConstTerm ρ rest,
        encSeq]
/-- Shift a `PV1EndOfLineInstance ctx` up by one free variable (`Fin.succ`) without altering semantics. -/
def eolWeaken {ctx : Nat} (I : PV1EndOfLineInstance ctx) : PV1EndOfLineInstance (ctx + 1) where
  bound := I.bound.rename Fin.succ
  predRaw := I.predRaw.rename (Fin.cases 0 (fun i => i.succ.succ))
  succRaw := I.succRaw.rename (Fin.cases 0 (fun i => i.succ.succ))
/-- Evaluation identities for `eolWeaken`. -/
theorem eolWeaken_eval {ctx : Nat} (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) (v u : Nat) :
    evalTermPure (consEnv v ρ) (eolWeaken I).bound = evalTermPure ρ I.bound ∧
    evalTermPure (consEnv u (consEnv v ρ)) (eolWeaken I).pred = evalTermPure (consEnv u ρ) I.pred ∧
    evalTermPure (consEnv u (consEnv v ρ)) (eolWeaken I).succ = evalTermPure (consEnv u ρ) I.succ := by
  have hρ : ∀ t : PV1Term false (ctx + 1),
      evalTermPure (consEnv u (consEnv v ρ)) (t.rename (Fin.cases 0 (fun i => i.succ.succ))) =
        evalTermPure (consEnv u ρ) t := fun t => by
    rw [evalTermPure_rename]; congr 1; funext i; cases i using Fin.cases <;> rfl
  refine ⟨by dsimp only [eolWeaken]; rw [evalTermPure_rename]; rfl, ?_, ?_⟩ <;>
    simp only [PV1EndOfLineInstance.pred, PV1EndOfLineInstance.succ, eolWeaken, evalTermPure_minTerm,
      evalTermPure_rename, hρ] <;> rfl
/-- `eolWeaken` preserves `HasOut`, `HasIn`, `eolIsSource`, `eolIsSink`, `eolIsPath`, `eolIsActive`. -/
theorem eolWeaken_sem_iff {ctx : Nat} (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) (v u : Nat) :
    ((eolWeaken I).HasOut (consEnv v ρ) u ↔ I.HasOut ρ u) ∧ ((eolWeaken I).HasIn (consEnv v ρ) u ↔ I.HasIn ρ u) ∧
    (evalSharp (consEnv u (consEnv v ρ)) (eolIsSourceForm (eolWeaken I)) =
      evalSharp (consEnv u ρ) (eolIsSourceForm I)) ∧
    (evalSharp (consEnv u (consEnv v ρ)) (eolIsSinkForm (eolWeaken I)) = evalSharp (consEnv u ρ) (eolIsSinkForm I)) ∧
    (evalSharp (consEnv u (consEnv v ρ)) (eolIsPathForm (eolWeaken I)) = evalSharp (consEnv u ρ) (eolIsPathForm I)) ∧
    (evalSharp (consEnv u (consEnv v ρ)) (eolIsActiveForm (eolWeaken I)) =
      evalSharp (consEnv u ρ) (eolIsActiveForm I)) := by
  have hw := eolWeaken_eval I ρ v; have ho : (eolWeaken I).HasOut (consEnv v ρ) u ↔ I.HasOut ρ u := by
    simp only [PV1EndOfLineInstance.HasOut, (hw u).2.2, (hw _).2.1]
  have hi : (eolWeaken I).HasIn (consEnv v ρ) u ↔ I.HasIn ρ u := by
    simp only [PV1EndOfLineInstance.HasIn, (hw u).2.1, (hw _).2.2]
  have hbo : ∀ t, evalSharp (consEnv t (consEnv v ρ)) (eolWeaken I).hasOutForm =
      evalSharp (consEnv t ρ) I.hasOutForm := fun t => Bool.eq_iff_iff.mpr (by
    rw [(eolWeaken I).eval_hasOutForm_iff, I.eval_hasOutForm_iff]
    simp [PV1EndOfLineInstance.HasOut, (hw t).2.2, (hw _).2.1])
  have hbi : ∀ t, evalSharp (consEnv t (consEnv v ρ)) (eolWeaken I).hasInForm =
      evalSharp (consEnv t ρ) I.hasInForm := fun t => Bool.eq_iff_iff.mpr (by
    rw [(eolWeaken I).eval_hasInForm_iff, I.eval_hasInForm_iff]
    simp [PV1EndOfLineInstance.HasIn, (hw t).2.1, (hw _).2.2])
  refine ⟨ho, hi, ?_, ?_, ?_, ?_⟩ <;>
    simp only [eolIsSourceForm, eolIsSinkForm, eolIsPathForm, eolIsActiveForm, evalSharp, evalTermPure_var,
      consEnv_zero, evalTermPure_weaken, (hw u).1, hbo u, hbi u]
/-- Stack domain bound `2 ^ (bitLen ssTerm * (3 * (bitLen rawB + 1) + 1)) - 1` dominating `encSeq (st.map encSeq)`. -/
def glBoundTerm {ctx : Nat} (ssTerm rawB : PV1Term false ctx) : PV1Term false ctx :=
  predTerm (smashTerm ssTerm (smashTerm (s1Term rawB) (constTerm 7)))
/-- Closed evaluation of `glBoundTerm`. -/
theorem evalTermPure_glBoundTerm {ctx : Nat} (ρ : Fin ctx → Nat) (ssTerm rawB : PV1Term false ctx) :
    evalTermPure ρ (glBoundTerm ssTerm rawB) =
      onesWord (bitLen (evalTermPure ρ ssTerm) * (3 * (bitLen (evalTermPure ρ rawB) + 1) + 1)) := by
  simp only [glBoundTerm, evalTermPure_predTerm, evalTermPure_smashTerm, evalTermPure_s1Term, evalTermPure_constTerm,
    smash, bitLen_two_pow_eq, bitLen_s1, bitLen_seven, onesWord]
  congr 2; rw [Nat.mul_comm (bitLen (evalTermPure ρ rawB) + 1) 3]
/-- Bit-length bound for `encSeq xs` when all entries are `≤ B`. -/
theorem bitLen_encSeq_le_of_all_le (B : Nat) : ∀ xs : List Nat,
    (∀ x ∈ xs, x ≤ B) → bitLen (encSeq xs) ≤ xs.length * (2 * bitLen B + 3)
  | [], _ => by simp [encSeq, bitLen_zero]
  | a :: rest, h => by
      have := bitLen_mono (h a List.mem_cons_self)
      have := bitLen_encSeq_le_of_all_le B rest fun x hx => h x (List.mem_cons_of_mem a hx)
      simp only [encSeq, bitLen_seqConsNat, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
/-- Bit-length bound for a nested non-empty frame stack `st.map encSeq` with `x ≤ B`. -/
theorem bitLen_encSeq_map_encSeq_le (B : Nat) : ∀ st : List (List Nat), (∀ ps ∈ st, 1 ≤ ps.length ∧ ∀ x ∈ ps, x ≤ B) →
    bitLen (encSeq (st.map encSeq)) ≤ (st.map List.length).sum * (4 * bitLen B + 9)
  | [], _ => by simp [encSeq, bitLen_zero]
  | ps :: rest, h => by
      have hps := h ps List.mem_cons_self; have := bitLen_encSeq_le_of_all_le B ps hps.2
      have := bitLen_encSeq_map_encSeq_le B rest fun q hq => h q (List.mem_cons_of_mem ps hq)
      have : 3 ≤ 3 * ps.length := by have := hps.1; omega
      have hmul : 2 * (ps.length * (2 * bitLen B + 3)) + 3 ≤ ps.length * (4 * bitLen B + 9) := by
        calc 2 * (ps.length * (2 * bitLen B + 3)) + 3
            = ps.length * (4 * bitLen B + 6) + 3 := by ring_nf
          _ ≤ ps.length * (4 * bitLen B + 6) + 3 * ps.length := by omega
          _ = ps.length * (4 * bitLen B + 9) := by rw [Nat.mul_comm 3 ps.length, ← Nat.mul_add]
      simp only [List.map_cons, encSeq, bitLen_seqConsNat, List.sum_cons, Nat.add_mul]; omega
/-- Every valid bounded stack `st` of total arity `ss.length` satisfies `encSeq (st.map encSeq) ≤ eval glBound`. -/
theorem encSeq_stack_le_glBound {ctx : Nat} (ρ : Fin ctx → Nat)
    (ssTerm rawB : PV1Term false ctx) (ss : List Nat) (hss : evalTermPure ρ ssTerm = encSeq ss)
    (st : List (List Nat)) (hst : ∀ ps ∈ st, 1 ≤ ps.length ∧ ∀ x ∈ ps, x ≤ evalTermPure ρ rawB)
    (har : (st.map List.length).sum = ss.length) :
    encSeq (st.map encSeq) ≤ evalTermPure ρ (glBoundTerm ssTerm rawB) := by
  rw [evalTermPure_glBoundTerm, hss]; apply encSeq_le_onesWord_of_bitLen_le
  have h1 := bitLen_encSeq_map_encSeq_le (evalTermPure ρ rawB) st hst
  have h2 := three_mul_length_le_bitLen_encSeq ss; set b := bitLen (evalTermPure ρ rawB)
  have h3 : ss.length * (4 * b + 9) ≤ (3 * ss.length) * (3 * (b + 1) + 1) := by
    calc ss.length * (4 * b + 9) ≤ ss.length * (9 * b + 12) := Nat.mul_le_mul_left _ (by omega)
      _ = (3 * ss.length) * (3 * (b + 1) + 1) := by rw [Nat.mul_comm 3 ss.length, Nat.mul_assoc]; congr 1; omega
  exact Nat.le_trans (har ▸ h1) (Nat.le_trans h3 (Nat.mul_le_mul_right _ h2))
/-- Exact length preservation of `sortDedupNat` on duplicate-free lists. -/
theorem length_sortDedupNat_of_nodup {xs : List Nat} (hnd : xs.Nodup) : (sortDedupNat xs).length = xs.length := by
  have h1 := nodup_length_le_of_subset (List.Pairwise.imp (fun h => Nat.ne_of_lt h) (pairwise_sortDedupNat xs))
    (fun x hx => mem_sortDedupNat.mp hx)
  have h2 := nodup_length_le_of_subset hnd (fun x hx => mem_sortDedupNat.mpr hx); omega
/-- Helper: if `glStepRec` makes `v` an endpoint (`= self ∧ other ≠ self`), `v` must be a `.subset xs`. -/
theorem glStepRec_endpoint_exists_subset {ctx : Nat} (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat)
    (dirSucc : Bool) : ∀ {v : HG18Vertex},
    glStepRec false dirSucc I ρ v = v → glStepRec false (!dirSucc) I ρ v ≠ v → ∃ xs, v = .subset xs
  | .subset xs, _, _ => ⟨xs, rfl⟩
  | .stack ps z, h1, h2 => by
      have hne := glStepRec_stack_not_endpoint I ρ ps z
      cases dirSucc; exact absurd ⟨h1, h2⟩ hne.1; exact absurd ⟨h1, h2⟩ hne.2
/-- Uniform unfolding of `glStepRec false dirSucc` on `.stack ps z` parameterized by `dirSucc`. -/
theorem glStepRec_stack_eq {ctx : Nat} (dirSucc : Bool) (I : PV1EndOfLineInstance ctx)
    (ρ : Fin ctx → Nat) (ps : List Nat) (z : HG18Vertex) :
    glStepRec false dirSucc I ρ (.stack ps z) =
      if (glStepRec false (!dirSucc) I ρ z == z) && !(glStepRec false dirSucc I ρ z == z)
      then .subset (sortDedupNat (ps ++ z.subsetElems)) else .stack ps (glStepRec false (!dirSucc) I ρ z) := by
  cases dirSucc <;> rfl
/-- Validity preservation (`glStepRec_valid_pres`): `glStepRec false dirSucc` preserves `HG18Vertex.Valid`. -/
theorem glStepRec_valid_pres {ctx : Nat} {I : PV1EndOfLineInstance ctx} {ρ : Fin ctx → Nat}
    (hmc : MutuallyConsistentGraph I ρ) : ∀ (dirSucc : Bool) {l : Nat} {v : HG18Vertex},
    v.Valid I ρ l → (glStepRec false dirSucc I ρ v).Valid I ρ l
  | dirSucc, l, .subset xs, ⟨hl, h1, hpw, hact⟩ => by
      have hnd : xs.Nodup := List.Pairwise.imp (fun h => Nat.ne_of_lt h) hpw
      let ps := xs.filter (fun x => evalSharp (consEnv x ρ) (eolIsPathForm I))
      let ss := xs.filter (fun x => evalSharp (consEnv x ρ) (eolIsSourceForm I))
      let ts := xs.filter (fun x => evalSharp (consEnv x ρ) (eolIsSinkForm I))
      have hlen_sum : ps.length + ss.length + ts.length = l := by
        have hsp := length_filter_split3 (fun _ => true) (fun x => evalSharp (consEnv x ρ) (eolIsPathForm I))
          (fun x => evalSharp (consEnv x ρ) (eolIsSourceForm I)) (fun x hp => (eol_class_disjoint I ρ x).1 hp |>.1) xs
        have hrem : xs.filter (fun x => !(evalSharp (consEnv x ρ) (eolIsPathForm I)) &&
            !(evalSharp (consEnv x ρ) (eolIsSourceForm I))) = ts := list_filter_congr_mem fun x hx => by
          apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, Ne,
            evalSharp_eolClass_iff, eolIsPath, eolIsSource, eolIsSink]; rcases hact x hx with ⟨hxB, hIO⟩
          by_cases hI : I.HasIn ρ x <;> by_cases hO : I.HasOut ρ x <;> tauto
        simp only [Bool.true_and] at hsp; rw [hrem, show xs.filter (fun _ => true) = xs from by simp] at hsp
        dsimp only [ps, ss, ts] at hsp ⊢; omega
      have hne_pos : ∀ {L : List Nat}, L.isEmpty = false → 1 ≤ L.length := fun h =>
        Nat.pos_of_ne_zero fun h0 => by rw [List.isEmpty_iff.mpr (List.length_eq_zero_iff.mp h0)] at h; cases h
      have hstep_sub : ∀ (A B : List Nat) (f g : Nat → Nat),
          ps.length + A.length + B.length = l → A.Pairwise (· < ·) → (∀ a ∈ A, eolIsActive I ρ a) →
          (A.isEmpty = true → (∀ x ∈ xs, g (f x) = x) ∧ (∀ x ∈ xs, eolIsActive I ρ (f x))) →
          (if A.isEmpty then HG18Vertex.subset (sortDedupNat (xs.map f))
           else if B.isEmpty && !ps.isEmpty then .stack ps (.subset A) else .subset xs).Valid I ρ l :=
        fun A B f g hsum hApw hA hA0 => by
          split_ifs with hAe hBp
          · obtain ⟨hgf, hfa⟩ := hA0 hAe
            exact ⟨by rw [length_sortDedupNat_of_nodup (nodup_map_of_inj hnd fun x hx y hy heq => by
                rw [← hgf x hx, ← hgf y hy, heq]), List.length_map, hl], h1, pairwise_sortDedupNat _,
              fun z hz => by rcases List.mem_map.mp (mem_sortDedupNat.mp hz) with ⟨w, hw, rfl⟩; exact hfa w hw⟩
          · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hBp
            have := List.length_eq_zero_iff.mpr (List.isEmpty_iff.mp hBp.1)
            have hpp := hne_pos hBp.2; have hAp := hne_pos (by cases h : A.isEmpty; rfl; exact absurd h hAe)
            exact ⟨hpp, by omega, hpw.filter _, fun x hx =>
              (evalSharp_eolClass_iff I ρ x).2.2.1.mp (List.mem_filter.mp hx).2, ⟨by omega, by omega, hApw, hA⟩⟩
          · exact ⟨hl, h1, hpw, hact⟩
      simp only [glStepRec, Bool.false_and, Bool.not_false, Bool.and_true]; cases dirSucc
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show (if ss.isEmpty then HG18Vertex.subset
            (sortDedupNat (xs.map fun x => evalTermPure (consEnv x ρ) I.pred))
            else if ts.isEmpty && !ps.isEmpty && !ss.isEmpty then .stack ps (.subset ss) else .subset xs) =
            (if ss.isEmpty then .subset (sortDedupNat (xs.map fun x => evalTermPure (consEnv x ρ) I.pred))
            else if ts.isEmpty && !ps.isEmpty then .stack ps (.subset ss) else .subset xs) from
          by cases ss.isEmpty <;> simp]
        exact hstep_sub ss ts _ (fun y => evalTermPure (consEnv y ρ) I.succ)
          (by dsimp only [ps, ss, ts] at hlen_sum ⊢; omega) (hpw.filter _)
          (fun x hx => let h := (evalSharp_eolClass_iff I ρ x).1.mp (List.mem_filter.mp hx).2; ⟨h.1, Or.inr h.2.2⟩)
          fun hss => let h0 := (filter_isEmpty_iff_false _ xs).mp hss
            ⟨fun x hx => (eol_active_hasIn (hact x hx) (h0 x hx)).2,
             fun x hx => (eol_pred_mem_pathOrSource I ρ (eol_active_hasIn (hact x hx) (h0 x hx))).elim
               (fun h => ⟨h.1, Or.inl h.2.1⟩) fun h => ⟨h.1, Or.inr h.2.2⟩⟩
      · simp only [↓reduceIte]; exact hstep_sub ts ss _ (fun y => evalTermPure (consEnv y ρ) I.pred)
          (by dsimp only [ps, ss, ts] at hlen_sum ⊢; omega) (hpw.filter _)
          (fun x hx => let h := (evalSharp_eolClass_iff I ρ x).2.1.mp (List.mem_filter.mp hx).2; ⟨h.1, Or.inl h.2.1⟩)
          fun hts => let h0 := (filter_isEmpty_iff_false _ xs).mp hts
            ⟨fun x hx => (eol_active_hasOut (hact x hx) (h0 x hx)).2,
             fun x hx => (eol_succ_mem_pathOrSink I ρ (eol_active_hasOut (hact x hx) (h0 x hx))).elim
               (fun h => ⟨h.1, Or.inl h.2.1⟩) fun h => ⟨h.1, Or.inl h.2.1⟩⟩
  | dirSucc, l, .stack ps z, ⟨hp1, hplt, hpw, hpp, hz⟩ => by
      have hbeqv : ∀ x y : HG18Vertex, (x == y) = decide (x = y) := fun _ _ => rfl
      rw [glStepRec_stack_eq, hbeqv, hbeqv]; split_ifs with hc
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hc
        obtain ⟨zs, rfl⟩ := glStepRec_endpoint_exists_subset I ρ (!dirSucc) hc.1 (by simpa using hc.2)
        have hsub := glStepRec_subset_endpoint_iff hmc hz; rcases hz with ⟨hzl, _, hzpw, hzact⟩
        have hnd : (ps ++ zs).Nodup := List.nodup_append.mpr ⟨List.Pairwise.imp (fun h => Nat.ne_of_lt h) hpw,
          List.Pairwise.imp (fun h => Nat.ne_of_lt h) hzpw, fun p hp q hq heq => by
            have hpI := (hpp p hp).2; cases dirSucc
            · exact ((evalSharp_eolClass_iff I ρ q).2.1.mp (hsub.2.mp hc q hq)).2.2 (heq ▸ hpI.2)
            · exact ((evalSharp_eolClass_iff I ρ q).1.mp (hsub.1.mp hc q hq)).2.1 (heq ▸ hpI.1)⟩
        refine ⟨by rw [HG18Vertex.subsetElems, length_sortDedupNat_of_nodup hnd, List.length_append, hzl]; omega,
          by omega, pairwise_sortDedupNat _, fun x hx => (List.mem_append.mp (mem_sortDedupNat.mp hx)).elim
            (fun hx' => ⟨(hpp x hx').1, Or.inl (hpp x hx').2.1⟩) (fun hx' => hzact x hx')⟩
      · exact ⟨hp1, hplt, hpw, hpp, glStepRec_valid_pres hmc (!dirSucc) hz⟩
/-- Mutual consistency (`glStepRec_mutuallyConsistent`): non-fixed `glStepRec false dirSucc` steps invert cleanly. -/
theorem glStepRec_mutuallyConsistent {ctx : Nat} {I : PV1EndOfLineInstance ctx} {ρ : Fin ctx → Nat}
    (hmc : MutuallyConsistentGraph I ρ) : ∀ (dirSucc : Bool) {l : Nat} {v : HG18Vertex},
    v.Valid I ρ l → glStepRec false dirSucc I ρ v ≠ v →
    glStepRec false (!dirSucc) I ρ (glStepRec false dirSucc I ρ v) = v
  | dirSucc, l, .subset xs, ⟨hl, h1, hpw, hact⟩ => by
      let ps := xs.filter (fun x => evalSharp (consEnv x ρ) (eolIsPathForm I))
      let ss := xs.filter (fun x => evalSharp (consEnv x ρ) (eolIsSourceForm I))
      let ts := xs.filter (fun x => evalSharp (consEnv x ρ) (eolIsSinkForm I))
      have hbeqv : ∀ x y : HG18Vertex, (x == y) = decide (x = y) := fun _ _ => rfl
      have hpart : ∀ w ∈ xs, evalSharp (consEnv w ρ) (eolIsPathForm I) = true ∨
          evalSharp (consEnv w ρ) (eolIsSourceForm I) = true ∨
          evalSharp (consEnv w ρ) (eolIsSinkForm I) = true := fun w hw => by
        rcases hact w hw with ⟨hwB, hIO⟩; simp only [evalSharp_eolClass_iff, eolIsPath, eolIsSource, eolIsSink]
        by_cases hI : I.HasIn ρ w <;> by_cases hO : I.HasOut ρ w <;> tauto
      have hinv_map : ∀ (f g : Nat → Nat) (isBad : PV1SharpFormula (ctx + 1)),
          (∀ x ∈ xs, g (f x) = x ∧ evalSharp (consEnv (f x) ρ) isBad = false) →
          ((sortDedupNat (xs.map f)).filter (fun z => evalSharp (consEnv z ρ) isBad)).isEmpty = true ∧
          sortDedupNat ((sortDedupNat (xs.map f)).map g) = xs := fun f g isBad hfg =>
        ⟨(filter_isEmpty_iff_false _ _).mpr fun z hz => by
            rcases List.mem_map.mp (mem_sortDedupNat.mp hz) with ⟨x, hx, rfl⟩; exact (hfg x hx).2,
          strictSorted_eq_of_mem_iff (pairwise_sortDedupNat _) hpw fun w => by
            rw [mem_sortDedupNat]; exact ⟨fun hw => by
              rcases List.mem_map.mp hw with ⟨y, hy, rfl⟩
              rcases List.mem_map.mp (mem_sortDedupNat.mp hy) with ⟨x, hx, rfl⟩; rw [(hfg x hx).1]; exact hx,
              fun hw => List.mem_map.mpr ⟨f w, mem_sortDedupNat.mpr (List.mem_map.mpr ⟨w, hw, rfl⟩), (hfg w hw).1⟩⟩⟩
      have hmerge_part : ∀ (isA isB : PV1SharpFormula (ctx + 1)), (∀ w ∈ xs, evalSharp (consEnv w ρ) isB = false →
            evalSharp (consEnv w ρ) (eolIsPathForm I) = true ∨ evalSharp (consEnv w ρ) isA = true) →
          (xs.filter (fun x => evalSharp (consEnv x ρ) isB)).isEmpty = true →
          sortDedupNat (ps ++ xs.filter (fun x => evalSharp (consEnv x ρ) isA)) = xs := fun isA isB hdis hB0 =>
        strictSorted_eq_of_mem_iff (pairwise_sortDedupNat _) hpw fun w => by
          rw [mem_sortDedupNat, List.mem_append, List.mem_filter, List.mem_filter]
          exact ⟨fun h => h.elim (·.1) (·.1), fun hw => (hdis w hw ((filter_isEmpty_iff_false _ xs).mp hB0 w hw)).elim
            (fun hP => Or.inl ⟨hw, hP⟩) (fun hA => Or.inr ⟨hw, hA⟩)⟩
      have hret : ∀ (b : Bool) (aa : List Nat), sortDedupNat (ps ++ aa) = xs →
          (glStepRec false (!b) I ρ (.subset aa) = .subset aa ∧ glStepRec false b I ρ (.subset aa) ≠ .subset aa) →
          (if b then glStepRec false true I ρ (.stack ps (.subset aa))
           else glStepRec false false I ρ (.stack ps (.subset aa))) = .subset xs := fun b aa hEq hsub => by
        cases b <;> [simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hsub ⊢;
          simp only [Bool.not_true, ↓reduceIte] at hsub ⊢] <;>
          (rw [glStepRec.eq_2, hbeqv, hbeqv, decide_eq_true hsub.1, decide_eq_false hsub.2]
           simp [HG18Vertex.subsetElems, hEq])
      simp only [glStepRec, Bool.false_and, Bool.not_false, Bool.and_true]
      cases dirSucc
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]; split_ifs with hss hps
        · intro _; have hmf := hinv_map (fun x => evalTermPure (consEnv x ρ) I.pred)
            (fun y => evalTermPure (consEnv y ρ) I.succ) (eolIsSinkForm I) fun x hx =>
              let hxI := eol_active_hasIn (hact x hx) ((filter_isEmpty_iff_false _ xs).mp hss x hx)
              ⟨hxI.2, (eol_pred_mem_pathOrSource I ρ hxI).elim
                (fun h => (eol_class_disjoint I ρ _).1 ((evalSharp_eolClass_iff I ρ _).2.2.1.mpr h) |>.2)
                (fun h => (eol_class_disjoint I ρ _).2.1 ((evalSharp_eolClass_iff I ρ _).1.mpr h) |>.2)⟩
          dsimp only [glStepRec]; simp only [Bool.false_and, Bool.not_false, Bool.and_true, ↓reduceIte, hmf.1, hmf.2]
        · intro _; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hps
          have hzs : (HG18Vertex.subset ss).Valid I ρ ss.length := ⟨rfl, (Nat.pos_of_ne_zero fun h => by
            rw [List.isEmpty_iff.mpr (List.length_eq_zero_iff.mp h)] at hps; cases hps.2), hpw.filter _, fun x hx =>
              let h := (evalSharp_eolClass_iff I ρ x).1.mp (List.mem_filter.mp hx).2; ⟨h.1, Or.inr h.2.2⟩⟩
          exact hret true ss (hmerge_part (eolIsSourceForm I) (eolIsSinkForm I) (fun w hw hTf =>
            (hpart w hw).elim Or.inl fun h => h.elim Or.inr (fun ht => by rw [ht] at hTf; cases hTf)) hps.1.1)
            ((glStepRec_subset_endpoint_iff hmc hzs).1.mpr fun x hx => (List.mem_filter.mp hx).2)
        · exact fun h => absurd rfl h
      · simp only [↓reduceIte, Bool.not_true]; split_ifs with hts hps
        · intro _; have hmf := hinv_map (fun x => evalTermPure (consEnv x ρ) I.succ)
            (fun y => evalTermPure (consEnv y ρ) I.pred) (eolIsSourceForm I) fun x hx =>
              let hxO := eol_active_hasOut (hact x hx) ((filter_isEmpty_iff_false _ xs).mp hts x hx)
              ⟨hxO.2, (eol_succ_mem_pathOrSink I ρ hxO).elim
                (fun h => (eol_class_disjoint I ρ _).1 ((evalSharp_eolClass_iff I ρ _).2.2.1.mpr h) |>.1)
                (fun h => (eol_class_disjoint I ρ _).2.2 ((evalSharp_eolClass_iff I ρ _).2.1.mpr h) |>.2)⟩
          dsimp only [glStepRec]
          simp only [Bool.false_and, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, hmf.1, hmf.2]
        · intro _; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hps
          have hzs : (HG18Vertex.subset ts).Valid I ρ ts.length := ⟨rfl, Nat.pos_of_ne_zero fun h =>
            absurd (List.isEmpty_iff.mpr (List.length_eq_zero_iff.mp h)) hts, hpw.filter _, fun x hx =>
              let h := (evalSharp_eolClass_iff I ρ x).2.1.mp (List.mem_filter.mp hx).2; ⟨h.1, Or.inl h.2.1⟩⟩
          exact hret false ts (hmerge_part (eolIsSinkForm I) (eolIsSourceForm I) (fun w hw hSf =>
            (hpart w hw).elim Or.inl fun h => h.elim (fun hs => by rw [hs] at hSf; cases hSf) Or.inr) hps.1)
            ((glStepRec_subset_endpoint_iff hmc hzs).2.mpr fun x hx => (List.mem_filter.mp hx).2)
        · exact fun h => absurd rfl h
  | dirSucc, l, .stack ps z, ⟨hp1, hplt, hpw, hpp, hz⟩ => by
      have hbeqv : ∀ x y : HG18Vertex, (x == y) = decide (x = y) := fun _ _ => rfl
      rw [glStepRec_stack_eq, hbeqv, hbeqv]; split_ifs with hc
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hc
        intro _; obtain ⟨zs, rfl⟩ := glStepRec_endpoint_exists_subset I ρ (!dirSucc) hc.1 (by simpa using hc.2)
        have hzs_ne : zs ≠ [] := fun h => by have := hz.1; have := hz.2.1; simp [h] at *; omega
        have hzs_pw := hz.2.2.1; set xs' := sortDedupNat (ps ++ zs)
        have hmem : ∀ w, w ∈ xs' ↔ w ∈ ps ∨ w ∈ zs := fun w => by simp [xs', mem_sortDedupNat]
        have hne_zs : zs.isEmpty = false := by cases zs with | nil => exact absurd rfl hzs_ne | cons _ _ => rfl
        have hne_ps : ps.isEmpty = false := by cases ps with | nil => simp at hp1 | cons _ _ => rfl
        have hpush_back : ∀ (isK isD : PV1SharpFormula (ctx + 1)), (∀ x ∈ zs, evalSharp (consEnv x ρ) isK = true) →
            (∀ w, evalSharp (consEnv w ρ) isK = true →
              evalSharp (consEnv w ρ) (eolIsPathForm I) = false ∧ evalSharp (consEnv w ρ) isD = false) →
            (∀ w, evalSharp (consEnv w ρ) (eolIsPathForm I) = true →
              evalSharp (consEnv w ρ) isD = false ∧ evalSharp (consEnv w ρ) isK = false) →
            xs'.filter (fun x => evalSharp (consEnv x ρ) (eolIsPathForm I)) = ps ∧
            xs'.filter (fun x => evalSharp (consEnv x ρ) isD) = [] ∧
            xs'.filter (fun x => evalSharp (consEnv x ρ) isK) = zs := fun isK isD hzK hK hP =>
          ⟨strictSorted_eq_of_mem_iff ((pairwise_sortDedupNat _).filter _) hpw fun w => by
              rw [List.mem_filter, hmem]; exact ⟨fun ⟨hw, hf⟩ => hw.elim id
                (fun h => by rw [(hK w (hzK w h)).1] at hf; cases hf),
                fun hw => ⟨Or.inl hw, (evalSharp_eolClass_iff I ρ w).2.2.1.mpr (hpp w hw)⟩⟩,
            List.filter_eq_nil_iff.mpr fun w hw => ((hmem w).mp hw).elim
              (fun hp => by simp [(hP w ((evalSharp_eolClass_iff I ρ w).2.2.1.mpr (hpp w hp))).1])
              (fun hz' => by simp [(hK w (hzK w hz')).2]),
            strictSorted_eq_of_mem_iff ((pairwise_sortDedupNat _).filter _) hzs_pw fun w => by
              rw [List.mem_filter, hmem]; exact ⟨fun ⟨hw, hk⟩ => hw.elim
                (fun hp => by rw [(hP w ((evalSharp_eolClass_iff I ρ w).2.2.1.mpr (hpp w hp))).2] at hk; cases hk) id,
                fun hz' => ⟨Or.inr hz', hzK w hz'⟩⟩⟩
        dsimp only [HG18Vertex.subsetElems]
        change glStepRec false (!dirSucc) I ρ (.subset xs') = .stack ps (.subset zs); cases dirSucc
        · obtain ⟨hfp, hfs, hft⟩ := hpush_back (eolIsSinkForm I) (eolIsSourceForm I)
            ((glStepRec_subset_endpoint_iff hmc hz).2.mp hc) (fun w hw => (eol_class_disjoint I ρ w).2.2 hw)
            (fun w hw => (eol_class_disjoint I ρ w).1 hw); simp [glStepRec, hfp, hfs, hft, hne_zs, hne_ps]
        · obtain ⟨hfp, hft, hfs⟩ := hpush_back (eolIsSourceForm I) (eolIsSinkForm I)
            ((glStepRec_subset_endpoint_iff hmc hz).1.mp hc) (fun w hw => (eol_class_disjoint I ρ w).2.1 hw)
            (fun w hw => ⟨(eol_class_disjoint I ρ w).1 hw |>.2, (eol_class_disjoint I ρ w).1 hw |>.1⟩)
          simp [glStepRec, hfp, hfs, hft, hne_zs, hne_ps]
      · intro hne; have hop_ne : glStepRec false (!dirSucc) I ρ z ≠ z := fun h => hne (congrArg (HG18Vertex.stack ps) h)
        have hrec := glStepRec_mutuallyConsistent hmc (!dirSucc) hz hop_ne; rw [Bool.not_not] at hrec
        rw [glStepRec_stack_eq, hbeqv, hbeqv, Bool.not_not]; let z' := glStepRec false (!dirSucc) I ρ z
        have hf : (decide (glStepRec false dirSucc I ρ z' = z') &&
            !decide (glStepRec false (!dirSucc) I ρ z' = z')) = false := by
          cases hA : decide (glStepRec false dirSucc I ρ z' = z'); rfl
          exact absurd (of_decide_eq_true hA) fun h1 => hop_ne (h1.symm.trans hrec)
        dsimp only [z'] at hf; simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact congrArg (HG18Vertex.stack ps) hrec
/-- Helper: folding `min (· + 1) M` over a list yields `min (acc + length) M` when `acc ≤ M`. -/
theorem foldl_min_succ_len (M : Nat) : ∀ (xs : List Nat) (acc : Nat),
    acc ≤ M → xs.foldl (fun a _ => Nat.min (a + 1) M) acc = Nat.min (acc + xs.length) M
  | [], acc, ha => by simp [Nat.min_eq_left ha]
  | _ :: xs, acc, _ => by
      simp only [List.foldl_cons, List.length_cons]
      rw [foldl_min_succ_len M xs (Nat.min (acc + 1) M) (Nat.min_le_right _ _)]
      simp only [Nat.min_def]; split_ifs <;> omega
/-- Helper: folding `min (· + ps.length) M` over a frame list yields `min (acc + sum) M`. -/
theorem foldl_min_sum_len (M : Nat) : ∀ (st : List (List Nat)) (acc : Nat),
    acc ≤ M → st.foldl (fun a ps => Nat.min (a + ps.length) M) acc = Nat.min (acc + (st.map List.length).sum) M
  | [], acc, ha => by simp [Nat.min_eq_left ha]
  | ps :: st, acc, _ => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [foldl_min_sum_len M st (Nat.min (acc + ps.length) M) (Nat.min_le_right _ _)]
      simp only [Nat.min_def]; split_ifs <;> omega
/-- Pure `PV₁` term summing frame lengths in `stTerm`, capped at `seqLenTerm ssTerm + 1`. -/
def seqStackSumLenTerm {ctx : Nat} (stTerm ssTerm : PV1Term false ctx) : PV1Term false ctx :=
  let cap := succTerm (seqLenTerm ssTerm); let cap2 : PV1Term false (ctx + 2) := cap.rename (fun i => i.succ.succ)
  let cap4 : PV1Term false (ctx + 4) := cap.rename (fun i => i.succ.succ.succ.succ)
  seqFoldTerm stTerm zeroTerm
    (minTerm (seqFoldTerm (.var 0) (.var 1) (minTerm (succTerm (.var 1)) cap4) cap2) cap2) cap
/-- Exact evaluation of `seqStackSumLenTerm` on nested stacks `encSeq (st.map encSeq)`. -/
theorem evalTermPure_seqStackSumLenTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (stTerm ssTerm : PV1Term false ctx) (st : List (List Nat)) (ss : List Nat)
    (hst : evalTermPure ρ stTerm = encSeq (st.map encSeq)) (hss : evalTermPure ρ ssTerm = encSeq ss) :
    evalTermPure ρ (seqStackSumLenTerm stTerm ssTerm) = Nat.min (st.map List.length).sum (ss.length + 1) := by
  let M := ss.length + 1; let cap := succTerm (seqLenTerm ssTerm)
  let cap2 : PV1Term false (ctx + 2) := cap.rename (fun i => i.succ.succ)
  let cap4 : PV1Term false (ctx + 4) := cap.rename (fun i => i.succ.succ.succ.succ)
  let innerStep := minTerm (succTerm (.var 1)) cap4
  let step := minTerm (seqFoldTerm (.var 0) (.var 1) innerStep cap2) cap2
  have hcap : evalTermPure ρ cap = M := by simp [cap, evalTermPure_seqLenTerm ρ ssTerm ss hss, M]
  have hcap2 : ∀ a s : Nat, evalTermPure (consEnv a (consEnv s ρ)) cap2 = M := fun _ _ =>
    (evalTermPure_rename _ _ _).trans hcap
  have hstep_eval : ∀ (ps : List Nat) (s : Nat), s ≤ M →
      evalTermPure (consEnv (encSeq ps) (consEnv s ρ)) step = Nat.min (s + ps.length) M := fun ps s hs => by
    have hinner : ∀ a acc : Nat, evalTermPure (consEnv a (consEnv acc (consEnv (encSeq ps) (consEnv s ρ)))) innerStep =
        Nat.min (acc + 1) M := fun _ acc => by
      simp only [innerStep, cap4, evalTermPure_minTerm, evalTermPure_succTerm, evalTermPure_var,
        evalTermPure_rename, consEnv_succ, consEnv_zero, hcap]; rfl
    have hfi := evalTermPure_seqFoldTerm (consEnv (encSeq ps) (consEnv s ρ)) (.var 0) ps rfl (.var 1) innerStep
      cap2 M (hcap2 _ _) hs (fun a _ _ => by rw [hinner]; exact Nat.min_le_right _ _)
    simp only [step, evalTermPure_minTerm, hcap2]; rw [hfi, show evalTermPure (consEnv (encSeq ps) (consEnv s ρ))
        (.var 1) = s from rfl, show (fun acc a => evalTermPure (consEnv a (consEnv acc (consEnv (encSeq ps)
        (consEnv s ρ)))) innerStep) = (fun acc _ => Nat.min (acc + 1) M) from funext fun acc => funext fun a =>
        hinner a acc, foldl_min_succ_len M ps s hs]; exact Nat.min_eq_left (Nat.min_le_right _ _)
  have hfold := evalTermPure_seqFoldTerm ρ stTerm (st.map encSeq) hst zeroTerm step cap M hcap (Nat.zero_le _)
    fun a s _ => by simp only [step, evalTermPure_minTerm]; exact le_trans (Nat.min_le_right _ _) (le_of_eq (hcap2 a s))
  have hrun : ∀ (ssL : List (List Nat)) (acc : Nat), acc ≤ M →
      (ssL.map encSeq).foldl (fun s x => evalTermPure (consEnv x (consEnv s ρ)) step) acc =
        Nat.min (acc + (ssL.map List.length).sum) M := by
    intro ssL; induction ssL with | nil => intro acc ha; simp [Nat.min_eq_left ha] | cons ps rest ih =>
      intro acc ha; simp only [List.map_cons, List.foldl_cons, List.sum_cons, hstep_eval ps acc ha]
      rw [ih _ (Nat.min_le_right _ _)]; simp only [Nat.min_def]; split_ifs <;> omega
  change evalTermPure ρ (seqFoldTerm stTerm zeroTerm step cap) = _
  rw [hfold, evalTermPure_zeroTerm, hrun st 0 (Nat.zero_le _), Nat.zero_add]
/-- Pure `PV₁` stack validity predicate testing `stTerm = encSeq ((hg18ToStack v).map encSeq)` and `v.Valid`. -/
def seqStackValidForm {ctx : Nat} (stTerm ssTerm : PV1Term false ctx) (I : PV1EndOfLineInstance ctx) :
    PV1SharpFormula ctx :=
  let revSt := seqRevTerm stTerm; .conj (isEncSeqForm stTerm)
    (.conj (.neg (.eq stTerm zeroTerm))
      (.conj (seqAllForm (.conj (seqIsStrictSortedForm (.var 0)) (.neg (.eq (.var 0) zeroTerm))) stTerm)
        (.conj (seqAllForm (eolIsActiveForm I) (seqHeadTerm revSt))
          (.conj (seqAllForm (seqAllForm (eolIsPathForm (eolWeaken I)) (.var 0)) (seqTailTerm revSt))
            (.eq (seqStackSumLenTerm stTerm ssTerm) (seqLenTerm ssTerm))))))
/-- Arity of an `HG18Vertex` equals the sum of its flattened `hg18ToStack` frame lengths. -/
theorem hg18ToStack_arity_sum : ∀ v : HG18Vertex, ((hg18ToStack v).map List.length).sum = v.arity
  | .subset xs => by simp [hg18ToStack, HG18Vertex.arity]
  | .stack ps z => by simp [hg18ToStack, HG18Vertex.arity, hg18ToStack_arity_sum z]
/-- Helper: decomposing `reverse` of a non-empty stack `a :: L` preserves `head!` and appends `[a]` to `tail`. -/
theorem reverse_cons_nonempty (a : List Nat) (L : List (List Nat)) (hne : L ≠ []) :
    (a :: L).reverse.head! = L.reverse.head! ∧ (a :: L).reverse.tail = L.reverse.tail ++ [a] := by
  cases h : L.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp h) hne | cons _ _ => simp [List.reverse_cons, h]
/-- Helper: valid `v : HG18Vertex` gives non-empty sorted frames with active bottom and path upper frames. -/
theorem hg18ToStack_props {ctx : Nat} {I : PV1EndOfLineInstance ctx} {ρ : Fin ctx → Nat} :
    ∀ {l : Nat} {v : HG18Vertex}, v.Valid I ρ l →
      let st := hg18ToStack v; st ≠ [] ∧ (∀ ps ∈ st, ps.Pairwise (· < ·) ∧ ps ≠ []) ∧
      (∀ x ∈ st.reverse.head!, eolIsActive I ρ x) ∧ (∀ ps ∈ st.reverse.tail, ∀ p ∈ ps, eolIsPath I ρ p) ∧
      (st.map List.length).sum = l
  | l, .subset xs, ⟨hl, _, hpw, hact⟩ => by
      have hne : xs ≠ [] := fun h => by simp [h] at hl; omega
      exact ⟨by simp [hg18ToStack],
        fun ps h => by simp only [hg18ToStack, List.mem_singleton] at h; subst h; exact ⟨hpw, hne⟩,
        fun x hx => hact x (by simpa [hg18ToStack] using hx),
        fun _ h => by simp [hg18ToStack] at h, by simp [hg18ToStack, hl]⟩
  | l, .stack ps z, ⟨hp1, hplt, hpw, hpp, hz⟩ => by
      obtain ⟨hz_ne, hz_pw, hz_act, hz_path, hz_sum⟩ := hg18ToStack_props hz
      have hrc := reverse_cons_nonempty ps (hg18ToStack z) hz_ne; have hpne : ps ≠ [] := fun h => by simp [h] at hp1
      refine ⟨by simp [hg18ToStack], fun q hq => ?_, fun x hx => ?_, fun q hq p hp => ?_, ?_⟩
      · rcases List.mem_cons.mp (by simpa [hg18ToStack] using hq) with rfl | hq'; exact ⟨hpw, hpne⟩; exact hz_pw q hq'
      · simp only [hg18ToStack, hrc.1] at hx; exact hz_act x hx
      · simp only [hg18ToStack, hrc.2, List.mem_append, List.mem_singleton] at hq
        rcases hq with hq' | rfl; exact hz_path q hq' p hp; exact hpp p hp
      · simp [hg18ToStack, hz_sum]; omega
/-- Converse reconstruction: valid stack list properties build a unique `v : HG18Vertex` with `hg18ToStack v = st`. -/
theorem stack_valid_of_props {ctx : Nat} {I : PV1EndOfLineInstance ctx} {ρ : Fin ctx → Nat} :
    ∀ (st : List (List Nat)), st ≠ [] → (∀ ps ∈ st, ps.Pairwise (· < ·) ∧ ps ≠ []) →
      (∀ x ∈ st.reverse.head!, eolIsActive I ρ x) → (∀ ps ∈ st.reverse.tail, ∀ p ∈ ps, eolIsPath I ρ p) →
      ∃ v : HG18Vertex, hg18ToStack v = st ∧ v.Valid I ρ (st.map List.length).sum
  | [], hne, _, _, _ => absurd rfl hne
  | [xs], _, hpw, hact, _ =>
      have hxs := hpw xs List.mem_cons_self
      ⟨.subset xs, rfl, rfl, Nat.pos_of_ne_zero fun h => hxs.2 (List.length_eq_zero_iff.mp h), hxs.1,
        fun x hx => hact x (by simpa using hx)⟩
  | ps :: ps' :: rest, _, hpw, hact, hpath => by
      have hrc := reverse_cons_nonempty ps (ps' :: rest) (List.cons_ne_nil _ _)
      have hz_pw : ∀ q ∈ (ps' :: rest), q.Pairwise (· < ·) ∧ q ≠ [] := fun q hq => hpw q (List.mem_cons_of_mem _ hq)
      obtain ⟨z, hz_eq, hz_val⟩ := stack_valid_of_props (ps' :: rest) (List.cons_ne_nil _ _) hz_pw
        (fun x hx => hact x (hrc.1 ▸ hx))
        (fun q hq p hp => hpath q (by rw [hrc.2]; exact List.mem_append_left _ hq) p hp)
      have hps := hpw ps List.mem_cons_self
      have hps_pos : 1 ≤ ps.length := Nat.pos_of_ne_zero fun h => hps.2 (List.length_eq_zero_iff.mp h)
      have hsum_pos : 1 ≤ ((ps' :: rest).map List.length).sum := by
        have := (hz_pw ps' List.mem_cons_self).2
        cases ps' with | nil => exact absurd rfl this | cons _ _ => simp; omega
      refine ⟨.stack ps z, by simp [hg18ToStack, hz_eq], hps_pos,
        (by have h1 := hsum_pos; simp only [List.map_cons, List.sum_cons] at h1 ⊢; omega), hps.1,
        fun p hp => hpath ps (by rw [hrc.2]; simp) p hp, by simpa [Nat.add_sub_cancel_left] using hz_val⟩
/-- Choice-free `seqStackValidForm` characterization: `true` iff `stTerm` encodes valid `v` of arity `ss.length`. -/
theorem evalSharp_seqStackValidForm_iff {ctx : Nat} (ρ : Fin ctx → Nat)
    (stTerm ssTerm : PV1Term false ctx) (I : PV1EndOfLineInstance ctx) (ss : List Nat)
    (hss : evalTermPure ρ ssTerm = encSeq ss) :
    evalSharp ρ (seqStackValidForm stTerm ssTerm I) = true ↔
      ∃ v : HG18Vertex, evalTermPure ρ stTerm = encSeq ((hg18ToStack v).map encSeq) ∧ v.Valid I ρ ss.length := by
  have hrev_ht : ∀ (st : List (List Nat)), st ≠ [] → fstNat (encSeq (st.map encSeq).reverse) = encSeq st.reverse.head! ∧
      sndEncNat (encSeq (st.map encSeq).reverse) = encSeq (st.reverse.tail.map encSeq) := fun st hne => by
    cases h : st.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp h) hne
    | cons _ _ => rw [← List.map_reverse, h]; simp [encSeq]
  constructor
  · intro h; simp only [seqStackValidForm, evalSharp, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, evalTermPure_zeroTerm] at h; rcases h with ⟨hEnc, hNe0, hFrames, hBot, hPaths, hSum⟩
    obtain ⟨rawSt, hraw⟩ := (evalSharp_isEncSeqForm_iff ρ stTerm).mp hEnc
    have hraw_ne : rawSt ≠ [] := fun hn => by rw [hraw, hn] at hNe0; cases hNe0
    have hf_all := (evalSharp_seqAllForm_iff ρ _ stTerm rawSt hraw).mp hFrames
    have hdec_eq : ∀ r ∈ rawSt, encSeq (decSeq r) = r ∧ (decSeq r).Pairwise (· < ·) ∧ decSeq r ≠ [] := fun r hr => by
      have hr2 := hf_all r hr; simp only [evalSharp, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        evalTermPure_var, evalTermPure_zeroTerm, consEnv_zero] at hr2
      have hb := hr2.1; simp only [seqIsStrictSortedForm, evalSharp, Bool.and_eq_true] at hb
      obtain ⟨ps, hps_r⟩ := (evalSharp_isEncSeqForm_iff (consEnv r ρ) (.var 0)).mp hb.1; subst hps_r
      rw [decSeq_encSeq]; exact ⟨rfl, (evalSharp_seqIsStrictSortedForm_iff (consEnv (encSeq ps) ρ) (.var 0) ps rfl).mp
        hr2.1, fun hn => by rw [hn] at hr2; cases hr2.2⟩
    let st : List (List Nat) := rawSt.map decSeq; have hmap_eq : st.map encSeq = rawSt := by
      dsimp only [st]; rw [List.map_map]; clear hBot hPaths hSum hf_all hNe0 hEnc hraw hraw_ne
      induction rawSt with | nil => rfl | cons r rs ih =>
        simp only [List.map_cons, Function.comp_apply, (hdec_eq r List.mem_cons_self).1]
        congr 1; exact ih fun x hx => hdec_eq x (List.mem_cons_of_mem r hx)
    have hst_eq : evalTermPure ρ stTerm = encSeq (st.map encSeq) := by rw [hraw, hmap_eq]
    have hst_ne : st ≠ [] := fun hn => hraw_ne (by rw [← hmap_eq, hn]; rfl)
    have hrev_eq := evalTermPure_seqRevTerm ρ stTerm (st.map encSeq) hst_eq; have ⟨hHd, hTl⟩ := hrev_ht st hst_ne
    have hbot_sem := (evalSharp_seqAllForm_iff ρ _ (seqHeadTerm (seqRevTerm stTerm)) st.reverse.head!
      (by rw [evalTermPure_seqHeadTerm, hrev_eq, hHd])).mp hBot
    have hpath_sem := (evalSharp_seqAllForm_iff ρ _ (seqTailTerm (seqRevTerm stTerm)) (st.reverse.tail.map encSeq)
      (by rw [evalTermPure_seqTailTerm, hrev_eq, hTl])).mp hPaths
    have hsum_eq : (st.map List.length).sum = ss.length := by
      rw [evalTermPure_seqStackSumLenTerm ρ stTerm ssTerm st ss hst_eq hss,
        evalTermPure_seqLenTerm ρ ssTerm ss hss] at hSum
      simp only [Nat.min_def] at hSum; split_ifs at hSum <;> omega
    obtain ⟨v, hv_eq, hv_val⟩ := stack_valid_of_props st hst_ne
      (fun ps hps => by rcases List.mem_map.mp hps with ⟨r, hr, rfl⟩; exact (hdec_eq r hr).2)
      (fun x hx => (evalSharp_eolClass_iff I ρ x).2.2.2.mp (hbot_sem x hx))
      (fun ps hps p hp => by
        have hpa := (evalSharp_seqAllForm_iff (consEnv (encSeq ps) ρ) _ (.var 0) ps rfl).mp
          (hpath_sem (encSeq ps) (List.mem_map.mpr ⟨ps, hps, rfl⟩)) p hp
        rw [(eolWeaken_sem_iff _ _ _ _).2.2.2.2.1] at hpa; exact (evalSharp_eolClass_iff I ρ p).2.2.1.mp hpa)
    exact ⟨v, by rw [hst_eq, hv_eq], hsum_eq ▸ hv_val⟩
  · rintro ⟨v, hst_eq, hv_val⟩; obtain ⟨hne, hpw, hbot, hpath, hsum⟩ := hg18ToStack_props hv_val
    have hrev_eq := evalTermPure_seqRevTerm ρ stTerm ((hg18ToStack v).map encSeq) hst_eq
    have ⟨hHd, hTl⟩ := hrev_ht (hg18ToStack v) hne; have hne0 : evalTermPure ρ stTerm ≠ 0 := by
      rw [hst_eq]
      cases h : (hg18ToStack v).map encSeq with
      | nil => exact absurd (List.map_eq_nil_iff.mp h) hne
      | cons a b => simp only [encSeq]; have := four_le_seqConsNat a (encSeq b); omega
    simp only [seqStackValidForm, evalSharp, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, evalTermPure_zeroTerm, evalTermPure_seqStackSumLenTerm ρ stTerm ssTerm _ ss hst_eq hss,
      evalTermPure_seqLenTerm ρ ssTerm ss hss, hsum]
    refine ⟨(evalSharp_isEncSeqForm_iff ρ stTerm).mpr ⟨_, hst_eq⟩, decide_eq_false hne0,
      (evalSharp_seqAllForm_iff ρ _ stTerm _ hst_eq).mpr fun r hr => ?_,
      (evalSharp_seqAllForm_iff ρ _ (seqHeadTerm (seqRevTerm stTerm)) _
        (by rw [evalTermPure_seqHeadTerm, hrev_eq, hHd])).mpr
        fun x hx => (evalSharp_eolClass_iff I ρ x).2.2.2.mpr (hbot x hx),
      (evalSharp_seqAllForm_iff ρ _ (seqTailTerm (seqRevTerm stTerm)) ((hg18ToStack v).reverse.tail.map encSeq)
        (by rw [evalTermPure_seqTailTerm, hrev_eq, hTl])).mpr fun r hr => ?_, Nat.min_eq_left (Nat.le_succ _)⟩
    · rcases List.mem_map.mp hr with ⟨ps, hps, rfl⟩
      simp only [evalSharp, Bool.and_eq_true, Bool.not_eq_true', evalTermPure_var, evalTermPure_zeroTerm, consEnv_zero]
      exact ⟨(evalSharp_seqIsStrictSortedForm_iff (consEnv (encSeq ps) ρ) (.var 0) ps rfl).mpr (hpw ps hps).1,
        decide_eq_false fun h0 => (hpw ps hps).2 (encSeq_eq_zero_iff.mp h0)⟩
    · rcases List.mem_map.mp hr with ⟨ps, hps, rfl⟩
      refine (evalSharp_seqAllForm_iff (consEnv (encSeq ps) ρ) _ (.var 0) ps rfl).mpr fun p hp => ?_
      rw [(eolWeaken_sem_iff _ _ _ _).2.2.2.2.1]; exact (evalSharp_eolClass_iff I ρ p).2.2.1.mpr (hpath ps hps p hp)
/-- Pure `PV₁` base step of `G_l` on frame `xsTerm`, returning encoded frame list `[ys]` or `[ps, end]`. -/
def glBaseStepRawTerm {ctx : Nat} (dirSucc : Bool) (I : PV1EndOfLineInstance ctx) (xsTerm : PV1Term false ctx) :
    PV1Term false ctx :=
  let ps := seqFilterTerm (eolIsPathForm I) xsTerm; let ss := seqFilterTerm (eolIsSourceForm I) xsTerm
  let ts := seqFilterTerm (eolIsSinkForm I) xsTerm; if dirSucc then
    condSharp (.eq ts zeroTerm) (seqSingletonTerm (seqSortTerm (seqMapTerm I.succ xsTerm I.bound)))
      (condSharp (.conj (.eq ss zeroTerm) (.neg (.eq ps zeroTerm)))
        (seqConsTerm ps (seqSingletonTerm ts)) (seqSingletonTerm xsTerm))
  else
    condSharp (.eq ss zeroTerm) (seqSingletonTerm (seqSortTerm (seqMapTerm I.pred xsTerm I.bound)))
      (condSharp (.conj (.eq ts zeroTerm) (.neg (.eq ps zeroTerm)))
        (seqConsTerm ps (seqSingletonTerm ss)) (seqSingletonTerm xsTerm))
/-- `glBaseStepRawTerm` evaluates identically to `glBaseStep`. -/
theorem evalTermPure_glBaseStepRawTerm {ctx : Nat} (dirSucc : Bool) (I : PV1EndOfLineInstance ctx)
    (ρ : Fin ctx → Nat) (xsTerm : PV1Term false ctx) (xs : List Nat) (hxs : evalTermPure ρ xsTerm = encSeq xs) :
    evalTermPure ρ (glBaseStepRawTerm dirSucc I xsTerm) =
      encSeq ((match glBaseStep dirSucc I ρ xs with | .one ys => [ys] | .push pn rn => [pn, rn]).map encSeq) := by
  have hisE : ∀ L : List Nat, (L.isEmpty = true ↔ encSeq L = 0) ∧ (L.isEmpty = false ↔ encSeq L ≠ 0) := fun L => by
    cases L with
    | nil => simp [encSeq]
    | cons a b =>
        have := four_le_seqConsNat a (encSeq b)
        simp only [List.isEmpty_cons, Bool.false_eq_true, false_iff, encSeq, ne_eq, true_iff]; omega
  cases dirSucc <;> simp only [glBaseStepRawTerm, glBaseStep, Bool.false_eq_true, ↓reduceIte, evalTermPure_condSharp,
    evalSharp, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, evalTermPure_zeroTerm,
    evalTermPure_seqFilterTerm ρ _ xsTerm xs hxs, evalTermPure_seqSingletonTerm, evalTermPure_seqConsTerm,
    evalTermPure_seqSortTerm ρ _ _
      (evalTermPure_seqMapTerm ρ I.pred xsTerm I.bound xs hxs fun a _ => I.eval_pred_le ρ a),
    evalTermPure_seqSortTerm ρ _ _
      (evalTermPure_seqMapTerm ρ I.succ xsTerm I.bound xs hxs fun a _ => I.eval_succ_le ρ a),
    hxs] <;>
    cases hS : (xs.filter (fun x => evalSharp (consEnv x ρ) (eolIsSourceForm I))).isEmpty <;>
    cases hT : (xs.filter (fun x => evalSharp (consEnv x ρ) (eolIsSinkForm I))).isEmpty <;>
    cases hP : (xs.filter (fun x => evalSharp (consEnv x ρ) (eolIsPathForm I))).isEmpty <;>
    simp only [hS, hT, hP, Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, ↓reduceIte,
      (hisE _).1.mp, (hisE _).2.mp] <;> simp [encSeq]
/-- Pure `PV₁` non-recursive flat-stack transition term for `G_l` (`useBroken = false`). -/
def glStackStepRawTerm {ctx : Nat} (dirSucc : Bool) (stTerm ssTerm : PV1Term false ctx)
    (I : PV1EndOfLineInstance ctx) : PV1Term false ctx :=
  let allSrc := seqAllForm (eolIsSourceForm I) ssTerm; let validSt := seqStackValidForm stTerm ssTerm I
  let revSt := seqRevTerm stTerm; let xs0 := seqHeadTerm revSt; let rest := seqTailTerm revSt
  let p1 := seqHeadTerm rest; let revRest := seqTailTerm rest
  let parityStep : PV1Term false (ctx + 2) := condSharp (.eq (.var 1) zeroTerm) oneTerm zeroTerm
  let oddForm : PV1SharpFormula ctx := .eq (seqFoldTerm revRest oneTerm parityStep oneTerm) oneTerm
  let effSucc : PV1SharpFormula ctx := if dirSucc then .neg oddForm else oddForm
  let isPop : PV1SharpFormula ctx :=
    .disj (.conj effSucc (seqAllForm (eolIsSinkForm I) xs0)) (.conj (.neg effSucc) (seqAllForm (eolIsSourceForm I) xs0))
  let popRes := seqAppendTerm (seqRevTerm revRest) (seqSingletonTerm (seqSortTerm (seqAppendTerm p1 xs0)))
  let pushT := seqAppendTerm (seqRevTerm revRest) (seqConsTerm p1 (glBaseStepRawTerm true I xs0))
  let pushF := seqAppendTerm (seqRevTerm revRest) (seqConsTerm p1 (glBaseStepRawTerm false I xs0))
  condSharp (.conj allSrc validSt)
    (condSharp (.eq rest zeroTerm) (glBaseStepRawTerm dirSucc I xs0)
      (condSharp isPop popRes (condSharp effSucc pushT pushF))) stTerm
/-- Helper: parity fold over `revRest` returns `(init + revRest.length) % 2`. -/
theorem parityFold_eval {ctx : Nat} (ρ : Fin ctx → Nat) (revRestTerm : PV1Term false ctx) (rs : List (List Nat))
    (hr : evalTermPure ρ revRestTerm = encSeq (rs.map encSeq)) :
    (evalSharp ρ (.eq (seqFoldTerm revRestTerm oneTerm (condSharp (.eq (.var 1) zeroTerm) oneTerm zeroTerm) oneTerm)
      oneTerm) = true) ↔ ((rs.length + 1) % 2 == 1) = true := by
  let pStep : PV1Term false (ctx + 2) := condSharp (.eq (.var 1) zeroTerm) oneTerm zeroTerm
  have hpe : ∀ a s : Nat, evalTermPure (consEnv a (consEnv s ρ)) pStep = if s = 0 then 1 else 0 := fun a s => by
    have h1 : evalTermPure (consEnv a (consEnv s ρ)) (.var 1) = s := rfl
    simp only [pStep, evalTermPure_condSharp, evalSharp, evalTermPure_zeroTerm, evalTermPure_oneTerm, h1]
    by_cases hs : s = 0 <;> simp [hs]
  have hf := evalTermPure_seqFoldTerm ρ revRestTerm (rs.map encSeq) hr oneTerm pStep oneTerm 1 rfl
    (Nat.le_refl 1) (fun a s _ => by rw [hpe]; split_ifs <;> omega)
  have hrun : ∀ (L : List Nat) (acc : Nat), acc ≤ 1 →
      L.foldl (fun s a => evalTermPure (consEnv a (consEnv s ρ)) pStep) acc = (acc + L.length) % 2 := by
    intro L; induction L with
    | nil => intro acc ha; simp; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;> rfl
    | cons a t ih =>
      intro acc ha; rw [List.foldl_cons, hpe a acc, ih _ (by split_ifs <;> omega), List.length_cons]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;> simp <;> omega
  simp only [evalSharp, decide_eq_true_eq]
  rw [hf, evalTermPure_oneTerm, hrun _ 1 (Nat.le_refl 1), List.length_map, Nat.add_comm 1 rs.length, beq_iff_eq]
/-- Exact evaluation of `glStackStepRawTerm` matching `glStackStep` on valid states and self-looping otherwise. -/
theorem evalTermPure_glStackStepRawTerm {ctx : Nat} (dirSucc : Bool) (stTerm ssTerm : PV1Term false ctx)
    (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) (ss : List Nat) (hss : evalTermPure ρ ssTerm = encSeq ss) :
    (evalSharp ρ (.conj (seqAllForm (eolIsSourceForm I) ssTerm) (seqStackValidForm stTerm ssTerm I)) = false →
      evalTermPure ρ (glStackStepRawTerm dirSucc stTerm ssTerm I) = evalTermPure ρ stTerm) ∧
    (∀ v : HG18Vertex, evalSharp ρ (seqAllForm (eolIsSourceForm I) ssTerm) = true →
      evalTermPure ρ stTerm = encSeq ((hg18ToStack v).map encSeq) → v.Valid I ρ ss.length →
      evalTermPure ρ (glStackStepRawTerm dirSucc stTerm ssTerm I) =
        encSeq ((glStackStep dirSucc I ρ (hg18ToStack v)).map encSeq)) := by
  refine ⟨fun hf => by dsimp only [glStackStepRawTerm]; rw [evalTermPure_condSharp, hf]; rfl, ?_⟩
  intro v hsrc hst hv; have hval := (evalSharp_seqStackValidForm_iff ρ stTerm ssTerm I ss hss).mpr ⟨v, hst, hv⟩
  have hboth : evalSharp ρ (.conj (seqAllForm (eolIsSourceForm I) ssTerm)
      (seqStackValidForm stTerm ssTerm I)) = true := by simp [evalSharp, hsrc, hval]
  have hst_ne : hg18ToStack v ≠ [] := (hg18ToStack_props hv).1; dsimp only [glStackStepRawTerm, glStackStep]
  rw [evalTermPure_condSharp, hboth]; simp only [↓reduceIte]
  have hrev_st : evalTermPure ρ (seqRevTerm stTerm) = encSeq (((hg18ToStack v).reverse).map encSeq) := by
    rw [evalTermPure_seqRevTerm ρ stTerm _ hst, List.map_reverse]
  cases hrev : (hg18ToStack v).reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hst_ne
  | cons xs0 t1 =>
      have hxs0 : evalTermPure ρ (seqHeadTerm (seqRevTerm stTerm)) = encSeq xs0 := by
        rw [evalTermPure_seqHeadTerm, hrev_st, hrev]; simp [encSeq]
      have hrest : evalTermPure ρ (seqTailTerm (seqRevTerm stTerm)) = encSeq (t1.map encSeq) := by
        rw [evalTermPure_seqTailTerm, hrev_st, hrev]; simp [encSeq]
      cases t1 with
      | nil =>
          simp only [evalTermPure_condSharp, evalSharp, decide_eq_true_eq, evalTermPure_zeroTerm, hrest, List.map_nil,
            ↓reduceIte, encSeq]
          exact evalTermPure_glBaseStepRawTerm dirSucc I ρ _ xs0 hxs0
      | cons p1 revRest =>
          have hne0 : encSeq ((p1 :: revRest).map encSeq) ≠ 0 := by
            have := four_le_seqConsNat (encSeq p1) (encSeq (revRest.map encSeq)); simp [encSeq]; omega
          have hp1 : evalTermPure ρ (seqHeadTerm (seqTailTerm (seqRevTerm stTerm))) = encSeq p1 := by
            rw [evalTermPure_seqHeadTerm, hrest]; simp [encSeq]
          have hrr : evalTermPure ρ (seqTailTerm (seqTailTerm (seqRevTerm stTerm))) = encSeq (revRest.map encSeq) := by
            rw [evalTermPure_seqTailTerm, hrest]; simp [encSeq]
          let parF : PV1SharpFormula ctx := .eq (seqFoldTerm (seqTailTerm (seqTailTerm (seqRevTerm stTerm))) oneTerm
            (condSharp (.eq (.var 1) zeroTerm) oneTerm zeroTerm) oneTerm) oneTerm
          have hparB : evalSharp ρ parF = ((revRest.length + 1) % 2 == 1) :=
            Bool.eq_iff_iff.mpr (parityFold_eval ρ (seqTailTerm (seqTailTerm (seqRevTerm stTerm))) revRest hrr)
          have heff : evalSharp ρ (if dirSucc then .neg parF else parF) =
              xor dirSucc ((revRest.length + 1) % 2 == 1) := by
            cases dirSucc <;> [simpa using hparB; (simp only [↓reduceIte, Bool.true_xor]; rw [← hparB]; rfl)]
          have hallT : evalSharp ρ (seqAllForm (eolIsSinkForm I) (seqHeadTerm (seqRevTerm stTerm))) =
              xs0.all (fun x => evalSharp (consEnv x ρ) (eolIsSinkForm I)) :=
            Bool.eq_iff_iff.mpr (by rw [evalSharp_seqAllForm_iff ρ _ _ xs0 hxs0, List.all_eq_true])
          have hallS : evalSharp ρ (seqAllForm (eolIsSourceForm I) (seqHeadTerm (seqRevTerm stTerm))) =
              xs0.all (fun x => evalSharp (consEnv x ρ) (eolIsSourceForm I)) :=
            Bool.eq_iff_iff.mpr (by rw [evalSharp_seqAllForm_iff ρ _ _ xs0 hxs0, List.all_eq_true])
          have hrev_rr : evalTermPure ρ (seqRevTerm (seqTailTerm (seqTailTerm (seqRevTerm stTerm)))) =
              encSeq (revRest.reverse.map encSeq) := by rw [evalTermPure_seqRevTerm ρ _ _ hrr, List.map_reverse]
          have hpush : ∀ d : Bool, evalTermPure ρ (seqAppendTerm (seqRevTerm (seqTailTerm (seqTailTerm
              (seqRevTerm stTerm)))) (seqConsTerm (seqHeadTerm (seqTailTerm (seqRevTerm stTerm)))
                (glBaseStepRawTerm d I (seqHeadTerm (seqRevTerm stTerm))))) =
              encSeq (List.map encSeq (match glBaseStep d I ρ xs0 with
                | .one ys => revRest.reverse ++ [p1, ys] | .push pn rn => revRest.reverse ++ [p1, pn, rn])) :=
            fun d => by
              cases hgb : glBaseStep d I ρ xs0 with
              | one ys =>
                  rw [evalTermPure_seqAppendTerm ρ _ _ (revRest.reverse.map encSeq) [encSeq p1, encSeq ys] hrev_rr
                    (by rw [evalTermPure_seqConsTerm, hp1, evalTermPure_glBaseStepRawTerm d I ρ _ xs0 hxs0, hgb]; rfl)]
                  simp [List.map_append, encSeq]
              | push pn rn =>
                  rw [evalTermPure_seqAppendTerm ρ _ _ (revRest.reverse.map encSeq) [encSeq p1, encSeq pn, encSeq rn]
                    hrev_rr
                    (by rw [evalTermPure_seqConsTerm, hp1, evalTermPure_glBaseStepRawTerm d I ρ _ xs0 hxs0, hgb]; rfl)]
                  simp [List.map_append, encSeq]
          dsimp only [parF] at heff
          simp only [evalTermPure_condSharp, evalSharp, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
            evalTermPure_zeroTerm, hrest, decide_eq_false hne0, ↓reduceIte, heff, hallT, hallS, Bool.false_eq_true]
          split_ifs with hpop heffT
          · have hst := evalTermPure_seqSortTerm ρ _ _ (evalTermPure_seqAppendTerm ρ _ _ p1 xs0 hp1 hxs0)
            rw [evalTermPure_seqAppendTerm ρ _ _ (revRest.reverse.map encSeq)
              [encSeq (sortDedupNat (p1 ++ xs0))] hrev_rr (by rw [evalTermPure_seqSingletonTerm, hst])]
            simp [List.map_append, encSeq]
          · simp only [heffT, ↓reduceIte] at hpop ⊢; exact hpush true
          · cases h : xor dirSucc ((revRest.length + 1) % 2 == 1) <;> [exact hpush false; exact absurd h heffT]
/-- Weakening preserves `HG18Vertex.Valid`. -/
theorem hg18Vertex_valid_weaken {ctx : Nat} {I : PV1EndOfLineInstance ctx} {ρ : Fin ctx → Nat} (a : Nat) :
    ∀ {l : Nat} {v : HG18Vertex}, v.Valid (eolWeaken I) (consEnv a ρ) l ↔ v.Valid I ρ l
  | _, .subset _ => by
      have ha : ∀ x, eolIsActive (eolWeaken I) (consEnv a ρ) x ↔ eolIsActive I ρ x := fun x => by
        simp only [eolIsActive, (eolWeaken_eval I ρ a x).1, (eolWeaken_sem_iff I ρ a x).1,
          (eolWeaken_sem_iff I ρ a x).2.1]
      simp only [HG18Vertex.Valid, ha]
  | _, .stack _ _ => by
      have hp : ∀ p, eolIsPath (eolWeaken I) (consEnv a ρ) p ↔ eolIsPath I ρ p := fun p => by
        simp only [eolIsPath, (eolWeaken_eval I ρ a p).1, (eolWeaken_sem_iff I ρ a p).1,
          (eolWeaken_sem_iff I ρ a p).2.1]
      simp only [HG18Vertex.Valid, hp, hg18Vertex_valid_weaken a]
/-- `eolNormalize` preserves `eolIsSourceForm`, `eolIsSinkForm`, and `eolIsPathForm`. -/
theorem evalSharp_eolNormalize_forms {ctx : Nat} (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) (u : Nat) :
    evalSharp (consEnv u ρ) (eolIsSourceForm (eolNormalize I)) = evalSharp (consEnv u ρ) (eolIsSourceForm I) ∧
    evalSharp (consEnv u ρ) (eolIsSinkForm (eolNormalize I)) = evalSharp (consEnv u ρ) (eolIsSinkForm I) ∧
    evalSharp (consEnv u ρ) (eolIsPathForm (eolNormalize I)) = evalSharp (consEnv u ρ) (eolIsPathForm I) := by
  refine ⟨Bool.eq_iff_iff.mpr ?_, Bool.eq_iff_iff.mpr ?_, Bool.eq_iff_iff.mpr ?_⟩ <;>
    simp only [evalSharp_eolClass_iff, eolIsSource, eolIsSink, eolIsPath, eolNormalize_hasIn_iff,
      eolNormalize_hasOut_iff] <;> exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
/-- Weakening preserves `glStackStep`. -/
theorem glStackStep_weaken {ctx : Nat} (dirSucc : Bool) (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) (a : Nat)
    (st : List (List Nat)) : glStackStep dirSucc (eolWeaken I) (consEnv a ρ) st = glStackStep dirSucc I ρ st := by
  have hs := fun x => eolWeaken_sem_iff I ρ a x; have he := fun x => eolWeaken_eval I ρ a x
  have hbase : ∀ d xs, glBaseStep d (eolWeaken I) (consEnv a ρ) xs = glBaseStep d I ρ xs := fun d xs => by
    have hfP := list_filter_congr_mem (L := xs) fun x _ => (hs x).2.2.2.2.1
    have hfS := list_filter_congr_mem (L := xs) fun x _ => (hs x).2.2.1
    have hfT := list_filter_congr_mem (L := xs) fun x _ => (hs x).2.2.2.1
    have hmS := List.map_congr_left (l := xs) fun x _ => (he x).2.2
    have hmP := List.map_congr_left (l := xs) fun x _ => (he x).2.1
    dsimp only [glBaseStep]; rw [hfP, hfS, hfT, hmS, hmP]
  dsimp only [glStackStep]; cases st.reverse with
  | nil => rfl
  | cons xs t1 => cases t1 with
    | nil => dsimp only; rw [hbase]
    | cons ps _ =>
      dsimp only; have hT := congrArg (xs.all ·) (funext fun x => (hs x).2.2.2.1)
      have hS := congrArg (xs.all ·) (funext fun x => (hs x).2.2.1); rw [hT, hS, hbase]
/-- Single-source reduction `glEoL ssTerm I` (`HG18 §3.1–3.2`) on `eolNormalize I` swapping `0` with `[ssTerm]`. -/
def glEoL {ctx : Nat} (ssTerm : PV1Term false ctx) (I : PV1EndOfLineInstance ctx) : PV1EndOfLineInstance ctx :=
  let In := eolNormalize I; let ssRen := ssTerm.rename Fin.succ; let ss1 := seqSingletonTerm ssRen
  let phi := swapZeroTerm (.var 0) ss1; let Iw := eolWeaken In
  { bound := glBoundTerm ssTerm In.bound
    predRaw := swapZeroTerm (glStackStepRawTerm false phi ssRen Iw) ss1
    succRaw := swapZeroTerm (glStackStepRawTerm true phi ssRen Iw) ss1 }
/-- Exact single-step evaluation of `glEoL` without unfolding inner `glStackStepRawTerm` ASTs. -/
theorem evalTermPure_glEoL_step {ctx : Nat} (ssTerm : PV1Term false ctx) (I : PV1EndOfLineInstance ctx)
    (ρ : Fin ctx → Nat) (dirS : Bool) (a : Nat) :
    let In := eolNormalize I; let ssRen := ssTerm.rename Fin.succ; let ss1 := seqSingletonTerm ssRen
    let phiT := swapZeroTerm (.var 0) ss1; let v1 := evalTermPure (consEnv a ρ) ss1
    let raw := evalTermPure (consEnv a ρ) (glStackStepRawTerm dirS phiT ssRen (eolWeaken In))
    evalTermPure (consEnv a ρ) (if dirS then (glEoL ssTerm I).succ else (glEoL ssTerm I).pred) =
      Nat.min (if raw = 0 then v1 else if raw = v1 then 0 else raw) (evalTermPure ρ (glEoL ssTerm I).bound) := by
  cases dirS <;>
    simp only [glEoL, PV1EndOfLineInstance.pred, PV1EndOfLineInstance.succ, ↓reduceIte, Bool.false_eq_true,
      evalTermPure_minTerm, evalTermPure_weaken, evalTermPure_swapZeroTerm]
/-- Pure `PV₁` witness extractor mapping a `glEoL` solution back to an offending vertex of `I`. -/
def glWitExtract {ctx : Nat} (ssTerm : PV1Term false ctx) (I : PV1EndOfLineInstance ctx) : PV1Term false (ctx + 1) :=
  let ssRen := ssTerm.rename Fin.succ; let ssRen2 := ssRen.rename Fin.succ; let Iw := eolWeaken I
  let allSrc := seqAllForm (eolIsSourceForm Iw) ssRen
  let xs := seqHeadTerm (swapZeroTerm (.var 0) (seqSingletonTerm ssRen))
  condSharp allSrc (seqHeadTerm (seqFilterTerm (.neg (seqMemForm (.var 0) ssRen2)) xs))
    (seqHeadTerm (seqFilterTerm (.neg (eolIsSourceForm Iw)) ssRen))
/-- Helper: distinct strictly sorted lists of identical length cannot have `xs ⊆ ss`. -/
theorem exists_mem_not_mem_of_ne_len {xs ss : List Nat} (hxs : xs.Pairwise (· < ·))
    (hss : ss.Pairwise (· < ·)) (hlen : xs.length = ss.length) (hne : xs ≠ ss) : ∃ x ∈ xs, x ∉ ss := by
  rcases Nat.eq_zero_or_pos (xs.filter (fun x => !decide (x ∈ ss))).length with h0 | hpos
  · exfalso; apply hne
    have hsub : ∀ z ∈ xs, z ∈ ss := fun z hz =>
      if hnz : z ∈ ss then hnz else by
        have hm : z ∈ xs.filter (fun x => !decide (x ∈ ss)) := List.mem_filter.mpr ⟨hz, by simp [hnz]⟩
        rw [List.eq_nil_of_length_eq_zero h0] at hm; cases hm
    refine strictSorted_eq_of_mem_iff hxs hss fun w => ⟨hsub w, fun hw =>
      if hnw : w ∈ xs then hnw else by
        have hsub2 : ∀ z ∈ xs, z ∈ ss.erase w := fun z hz =>
          (List.mem_erase_of_ne fun he => by rw [he] at hz; exact hnw hz).mpr (hsub z hz)
        have hlen1 := nodup_length_le_of_subset (List.Pairwise.imp (fun h => Nat.ne_of_lt h) hxs) hsub2
        have hlen2 := List.length_erase_of_mem hw; have hp : 0 < ss.length := List.length_pos_of_mem hw; omega⟩
  · obtain ⟨x, hx, hf⟩ := exists_mem_of_filter_length_pos hpos; exact ⟨x, hx, fun hm => by simp [hm] at hf⟩
/-- Helper: injective flattened stack encoding on `HG18Vertex`. -/
theorem hg18ToStack_enc_inj {v1 v2 : HG18Vertex}
    (h : encSeq ((hg18ToStack v1).map encSeq) = encSeq ((hg18ToStack v2).map encSeq)) : v1 = v2 := by
  have hmap := congrArg (List.map decSeq ∘ decSeq) h
  simp only [Function.comp_apply, decSeq_encSeq, List.map_map] at hmap
  have hid : (decSeq ∘ encSeq) = id := funext decSeq_encSeq; rw [hid, List.map_id, List.map_id] at hmap
  have hs := congrArg stackToHg18 hmap; rw [stackToHg18_hg18ToStack, stackToHg18_hg18ToStack] at hs
  exact Option.some.inj hs
/-- Soundness (`glEoL_extract_witness`): `glEoL ssTerm I` solutions extract violations of `I` via `glWitExtract`. -/
theorem glEoL_extract_witness {ctx : Nat} (ssTerm : PV1Term false ctx) (I : PV1EndOfLineInstance ctx)
    (ρ : Fin ctx → Nat) (ss : List Nat) (hss : evalTermPure ρ ssTerm = encSeq ss)
    (hpw : ss.Pairwise (· < ·)) (hne : ss ≠ []) (hbd : ∀ s ∈ ss, s ≤ evalTermPure ρ I.bound)
    (z : Nat) (hz : (glEoL ssTerm I).IsSolution ρ z) :
    let u := evalTermPure (consEnv z ρ) (glWitExtract ssTerm I)
    u ≤ evalTermPure ρ I.bound ∧ ((u ∈ ss ∧ (¬ I.HasOut ρ u ∨ I.HasIn ρ u)) ∨
       (u ∉ ss ∧ ((I.HasIn ρ u ∧ ¬ I.HasOut ρ u) ∨ (I.HasOut ρ u ∧ ¬ I.HasIn ρ u)))) := by
  let In := eolNormalize I; let G := glEoL ssTerm I; have hmc := eolNormalize_mutuallyConsistent I ρ
  let ss1 := encSeq [encSeq ss]; have hstack_le : ∀ v : HG18Vertex, v.Valid In ρ ss.length →
      encSeq ((hg18ToStack v).map encSeq) ≤ evalTermPure ρ G.bound := fun v hv => by
    obtain ⟨_, hpw_s, hbot, hpath, hsum⟩ := hg18ToStack_props hv
    refine encSeq_stack_le_glBound ρ ssTerm In.bound ss hss _ (fun q hq =>
      ⟨Nat.pos_of_ne_zero fun h => (hpw_s q hq).2 (List.length_eq_zero_iff.mp h), fun x hx => by
        rcases hr : (hg18ToStack v).reverse with _ | ⟨hd, tl⟩
        · have hqr := List.mem_reverse.mpr hq; rw [hr] at hqr; cases hqr
        · rcases List.mem_cons.mp (by rw [← hr]; exact List.mem_reverse.mpr hq) with rfl | htl
          exact (hbot x (by simpa [hr])).1; exact (hpath q (by rw [hr]; exact htl) x hx).1⟩) hsum
  let phi : Nat → Nat := fun a => if a = 0 then ss1 else if a = ss1 then 0 else a
  have hphi_inv : ∀ a, phi (phi a) = a := fun a => by dsimp only [phi]; split_ifs <;> simp_all
  have hphi_inj : ∀ a b, phi a = phi b → a = b := fun a b h => by rw [← hphi_inv a, ← hphi_inv b, h]
  let ssRen := ssTerm.rename Fin.succ; let ssRen2 := ssRen.rename Fin.succ
  let ss1T := seqSingletonTerm ssRen; let phiT := swapZeroTerm (.var 0) ss1T
  have hss_w : ∀ a, evalTermPure (consEnv a ρ) ssRen = encSeq ss := fun a => (evalTermPure_weaken a ρ ssTerm).trans hss
  have hphi_eval : ∀ a, evalTermPure (consEnv a ρ) phiT = phi a := fun a => by simp [phiT, ss1T, hss_w, ss1, phi]
  have hstep_pred_succ : ∀ (dirS : Bool) (a : Nat), evalTermPure (consEnv a ρ) (if dirS then G.succ else G.pred) =
      Nat.min (phi (evalTermPure (consEnv a ρ) (glStackStepRawTerm dirS phiT ssRen (eolWeaken In))))
        (evalTermPure ρ G.bound) := fun dirS a => by
    dsimp only [G]; rw [evalTermPure_glEoL_step ssTerm I ρ dirS a]
    simp only [phi, phiT, ss1T, ssRen, In, ss1, evalTermPure_seqSingletonTerm,
      show evalTermPure (consEnv a ρ) (ssTerm.rename Fin.succ) = encSeq ss from hss_w a]
  have hall_eq : ∀ (J : PV1EndOfLineInstance ctx) (a : Nat),
      (∀ s, evalSharp (consEnv s ρ) (eolIsSourceForm J) = evalSharp (consEnv s ρ) (eolIsSourceForm I)) →
      evalSharp (consEnv a ρ) (seqAllForm (eolIsSourceForm (eolWeaken J)) ssRen) =
        ss.all (fun s => evalSharp (consEnv s ρ) (eolIsSourceForm I)) := fun J a hJI => by
    apply Bool.eq_iff_iff.mpr; rw [evalSharp_seqAllForm_iff _ _ _ ss (hss_w a), List.all_eq_true]
    exact ⟨fun h s hs => by have h' := h s hs; rwa [(eolWeaken_sem_iff _ _ _ _).2.2.1, hJI] at h',
      fun h s hs => by rw [(eolWeaken_sem_iff _ _ _ _).2.2.1, hJI]; exact h s hs⟩
  cases hsrc_ok : ss.all (fun s => evalSharp (consEnv s ρ) (eolIsSourceForm I))
  · let bad := ss.filter (fun s => !(evalSharp (consEnv s ρ) (eolIsSourceForm I)))
    have hbad_ne : bad ≠ [] := fun he => by
      rw [List.all_eq_true.mpr fun s hs => Bool.eq_true_of_not_eq_false fun hc =>
        absurd (List.mem_filter.mpr ⟨hs, by simp [hc]⟩) (he ▸ List.not_mem_nil)] at hsrc_ok; cases hsrc_ok
    have hwit : evalTermPure (consEnv z ρ) (glWitExtract ssTerm I) = bad.head! := by
      dsimp only [glWitExtract]; rw [evalTermPure_condSharp, hall_eq I z (fun _ => rfl), hsrc_ok]
      simp only [Bool.false_eq_true, ↓reduceIte, evalTermPure_seqHeadTerm]
      rw [evalTermPure_seqFilterTerm _ _ _ ss (hss_w z), list_filter_congr_mem
        (Q := fun s => !(evalSharp (consEnv s ρ) (eolIsSourceForm I))) fun s _ => by
          dsimp only [evalSharp]; rw [(eolWeaken_sem_iff I ρ z s).2.2.1]]; change fstNat (encSeq bad) = bad.head!
      cases hL : bad with | nil => exact absurd hL hbad_ne | cons _ _ => simp [encSeq]
    rw [hwit]; obtain ⟨hms, hns⟩ := List.mem_filter.mp (List.head!_mem_self hbad_ne)
    simp only [Bool.not_eq_true'] at hns; refine ⟨hbd _ hms, Or.inl ⟨hms, ?_⟩⟩
    have decI : Decidable (I.HasIn ρ bad.head!) := by dsimp only [PV1EndOfLineInstance.HasIn]; exact inferInstance
    exact decI.byCases Or.inr fun hni => Or.inl fun hO =>
      by rw [(evalSharp_eolClass_iff I ρ _).1.mpr ⟨hbd _ hms, hni, hO⟩] at hns; cases hns
  · have hsrc_all : ∀ s ∈ ss, eolIsSource In ρ s := fun s hs => (evalSharp_eolClass_iff In ρ s).1.mp
      ((evalSharp_eolNormalize_forms I ρ s).1.trans (List.all_eq_true.mp hsrc_ok s hs))
    have hv0_val : (HG18Vertex.subset ss).Valid In ρ ss.length := ⟨rfl, Nat.pos_of_ne_zero fun h =>
      hne (List.length_eq_zero_iff.mp h), hpw, fun s hs => ⟨(hsrc_all s hs).1, Or.inr (hsrc_all s hs).2.2⟩⟩
    have hss1_le : ss1 ≤ evalTermPure ρ G.bound := by simpa [ss1, hg18ToStack] using hstack_le (.subset ss) hv0_val
    have hstep_valid : ∀ (dirS : Bool) (a : Nat) (v : HG18Vertex), phi a = encSeq ((hg18ToStack v).map encSeq) →
        v.Valid In ρ ss.length → evalTermPure (consEnv a ρ) (if dirS then G.succ else G.pred) =
          phi (encSeq ((hg18ToStack (glStepRec false dirS In ρ v)).map encSeq)) := fun dirS a v hpa hv => by
      have hstep := (evalTermPure_glStackStepRawTerm dirS phiT ssRen (eolWeaken In) (consEnv a ρ) ss (hss_w a)).2
        v (hall_eq In a (fun s => (evalSharp_eolNormalize_forms I ρ s).1) ▸ hsrc_ok) (by rw [hphi_eval, hpa])
        ((hg18Vertex_valid_weaken (I := In) (ρ := ρ) a).mpr hv)
      rw [glStackStep_weaken, ← glStackStep_equiv_hg18 hmc dirS hv] at hstep; rw [hstep_pred_succ dirS a, hstep]
      exact Nat.min_eq_left (by have ha := hstack_le _ (glStepRec_valid_pres hmc dirS hv)
                                dsimp only [phi]; split_ifs <;> [exact hss1_le; exact Nat.zero_le _; exact ha])
    have hss1_ne0 : ss1 ≠ 0 := by simp only [ss1, encSeq]; have := four_le_seqConsNat (encSeq ss) 0; omega
    have h0_end := (glStepRec_subset_endpoint_iff hmc hv0_val).1.mpr
      fun s hs => (evalSharp_eolClass_iff In ρ s).1.mpr (hsrc_all s hs)
    have h0_out : G.HasOut ρ 0 := by
      let v1 := glStepRec false true In ρ (.subset ss)
      have hs0 := hstep_valid true 0 (.subset ss) (by simp [phi, ss1, hg18ToStack]) hv0_val
      have hp1 := hstep_valid false (phi (encSeq ((hg18ToStack v1).map encSeq))) v1 (hphi_inv _)
        (glStepRec_valid_pres hmc true hv0_val)
      have hmc1 : glStepRec false false In ρ v1 = .subset ss := by
        simpa using glStepRec_mutuallyConsistent hmc true hv0_val h0_end.2
      simp only [↓reduceIte] at hs0; simp only [Bool.false_eq_true, ↓reduceIte] at hp1
      refine ⟨fun heq => h0_end.2 (hg18ToStack_enc_inj (by
        have he1 : encSeq ((hg18ToStack v1).map encSeq) = ss1 := hphi_inj _ _ (by rw [← hs0, heq]; simp [phi, hss1_ne0])
        simpa [ss1, hg18ToStack] using he1)), by rw [hs0, hp1, hmc1]; simp [hg18ToStack, ss1, phi, hss1_ne0]⟩
    have hz_ne0 : z ≠ 0 := by
      rintro rfl; rcases hz.2 with ⟨_, hno | hi⟩ | ⟨hn, _⟩; exact hno h0_out; swap; exact hn rfl
      exact hi.1 (by have hp0 := hstep_valid false 0 (.subset ss) (by simp [phi, ss1, hg18ToStack]) hv0_val
                     simp only [Bool.false_eq_true, ↓reduceIte] at hp0; rw [hp0, h0_end.1]
                     simp [hg18ToStack, ss1, phi, hss1_ne0])
    have hz_io := hz.2.elim (fun h => absurd h.1 hz_ne0) (·.2)
    have hst_val : evalSharp (consEnv z ρ) (seqStackValidForm phiT ssRen (eolWeaken In)) = true := by
      cases hs : evalSharp (consEnv z ρ) (seqStackValidForm phiT ssRen (eolWeaken In)); swap; rfl
      exfalso; have hf : ∀ d : Bool, evalTermPure (consEnv z ρ) (if d then G.succ else G.pred) = z := fun d => by
        have h1 := (evalTermPure_glStackStepRawTerm d phiT ssRen (eolWeaken In) (consEnv z ρ) ss (hss_w z)).1
          (by simp [evalSharp, hs]); have hps := hstep_pred_succ d z
        rw [h1, hphi_eval, hphi_inv] at hps; exact hps.trans (Nat.min_eq_left hz.1)
      rcases hz_io with ⟨hI, _⟩ | ⟨hO, _⟩; exact hI.1 (hf false); exact hO.1 (hf true)
    obtain ⟨v, hv_enc, hvw⟩ := (evalSharp_seqStackValidForm_iff (consEnv z ρ) phiT ssRen
      (eolWeaken In) ss (hss_w z)).mp hst_val
    have hv : v.Valid In ρ ss.length := (hg18Vertex_valid_weaken z).mp hvw; rw [hphi_eval] at hv_enc
    have hv_ne0 : v ≠ .subset ss := fun heq => hz_ne0 (hphi_inj z 0 (by rw [hv_enc, heq]; simp [phi, ss1, hg18ToStack]))
    have hdir_iff : ∀ dirS : Bool, glStepRec false dirS In ρ v ≠ v ↔ (if dirS then G.HasOut ρ z else G.HasIn ρ z) :=
      fun dirS => ⟨fun hne => by
        let v' := glStepRec false dirS In ρ v; have ha' := hstep_valid dirS z v hv_enc hv
        have hne_z : evalTermPure (consEnv z ρ) (if dirS then G.succ else G.pred) ≠ z := fun heq =>
          hne (hg18ToStack_enc_inj (hphi_inj _ _ (by rw [← ha', heq, ← hv_enc, hphi_inv])))
        have hback := hstep_valid (!dirS) (evalTermPure (consEnv z ρ) (if dirS then G.succ else G.pred)) v'
          (by rw [ha', hphi_inv]) (glStepRec_valid_pres hmc dirS hv)
        rw [glStepRec_mutuallyConsistent hmc dirS hv hne, ← hv_enc, hphi_inv] at hback
        cases dirS <;> exact ⟨hne_z, hback⟩,
      fun hIO heq => by
        have hstep := hstep_valid dirS z v hv_enc hv; rw [heq, ← hv_enc, hphi_inv] at hstep
        cases dirS <;> exact hIO.1 hstep⟩
    have hgl_end : (glStepRec false false In ρ v ≠ v ∧ glStepRec false true In ρ v = v) ∨
        (glStepRec false true In ρ v ≠ v ∧ glStepRec false false In ρ v = v) := hz_io.elim
      (fun ⟨hI, hO⟩ => Or.inl ⟨(hdir_iff false).mpr hI,
        if h : glStepRec false true In ρ v = v then h else absurd ((hdir_iff true).mp h) hO⟩)
      (fun ⟨hO, hI⟩ => Or.inr ⟨(hdir_iff true).mpr hO,
        if h : glStepRec false false In ρ v = v then h else absurd ((hdir_iff false).mp h) hI⟩)
    obtain ⟨xs, rfl⟩ : ∃ xs, v = .subset xs := hgl_end.elim
      (fun h => glStepRec_endpoint_exists_subset In ρ true h.2 (by simpa using h.1))
      (fun h => glStepRec_endpoint_exists_subset In ρ false h.2 (by simpa using h.1))
    obtain ⟨x0, hx0, hx0_n⟩ := exists_mem_not_mem_of_ne_len hv.2.2.1 hpw hv.1 (fun heq => hv_ne0 (by rw [heq]))
    let pred : Nat → Bool := fun a => evalSharp (consEnv a (consEnv z ρ)) (.neg (seqMemForm (.var 0) ssRen2))
    have hpred_iff : ∀ a, pred a = true ↔ a ∉ ss := fun a => by
      have hm := evalSharp_seqMemForm_iff (consEnv a (consEnv z ρ)) (.var 0) ssRen2 ss
        ((evalTermPure_weaken a (consEnv z ρ) ssRen).trans (hss_w z))
      dsimp only [pred, evalSharp]; rw [evalTermPure_var, consEnv_zero] at hm
      simp only [Bool.not_eq_true', Bool.eq_false_iff, Ne, hm]
    have hfilt_ne : xs.filter pred ≠ [] := fun he => by
      have hm : x0 ∈ xs.filter pred := List.mem_filter.mpr ⟨hx0, (hpred_iff x0).mpr hx0_n⟩; rw [he] at hm; cases hm
    have hxs_eval : evalTermPure (consEnv z ρ) (seqHeadTerm (swapZeroTerm (.var 0) (seqSingletonTerm ssRen))) =
        encSeq xs := by
      rw [evalTermPure_seqHeadTerm, (hphi_eval z).trans (by simpa [hg18ToStack] using hv_enc)]; simp [encSeq]
    have hwit : evalTermPure (consEnv z ρ) (glWitExtract ssTerm I) = (xs.filter pred).head! := by
      dsimp only [glWitExtract]; rw [evalTermPure_condSharp, hall_eq I z (fun _ => rfl), hsrc_ok]
      simp only [↓reduceIte]; rw [evalTermPure_seqHeadTerm, evalTermPure_seqFilterTerm _ _ _ xs hxs_eval]
      change fstNat (encSeq (xs.filter pred)) = (xs.filter pred).head!
      cases hL : xs.filter pred with | nil => exact absurd hL hfilt_ne | cons hd _ => simp [encSeq]
    rw [hwit]; obtain ⟨hxm, hxf⟩ := List.mem_filter.mp (List.head!_mem_self hfilt_ne)
    have huns := (hpred_iff _).mp hxf; rcases hgl_end.elim (fun h => Or.inl ((evalSharp_eolClass_iff In ρ _).2.1.mp
        ((glStepRec_subset_endpoint_iff hmc hv).2.mp ⟨h.2, h.1⟩ _ hxm)))
      (fun h => Or.inr ((evalSharp_eolClass_iff In ρ _).1.mp
        ((glStepRec_subset_endpoint_iff hmc hv).1.mp ⟨h.2, h.1⟩ _ hxm))) with ⟨huB, huI, huO⟩ | ⟨huB, huI, huO⟩
    · exact ⟨huB, Or.inr ⟨huns, Or.inl ⟨(eolNormalize_hasIn_iff I ρ _).mp huI,
        fun h => huO ((eolNormalize_hasOut_iff I ρ _).mpr h)⟩⟩⟩
    · exact ⟨huB, Or.inr ⟨huns, Or.inr ⟨(eolNormalize_hasOut_iff I ρ _).mp huO,
        fun h => huI ((eolNormalize_hasIn_iff I ρ _).mpr h)⟩⟩⟩
/-- Helper: `List.range k` is strictly ascending (`Pairwise (· < ·)`). -/
theorem range_pairwise_lt : ∀ k : Nat, (List.range k).Pairwise (· < ·)
  | 0 => List.Pairwise.nil
  | k + 1 => by rw [List.range_succ, List.pairwise_append]; exact ⟨range_pairwise_lt k, List.pairwise_singleton _ _,
      fun x hx y hy => by rw [List.mem_singleton.mp hy]; exact List.mem_range.mp hx⟩
/-- Pure `PV₁` term adding compile-time constant `c` via `c` nested `succTerm` steps. -/
def natAddConstTerm : Nat → {ctx : Nat} → PV1Term false ctx → PV1Term false ctx
  | 0, _, t => t
  | c + 1, _, t => succTerm (natAddConstTerm c t)
/-- Evaluation of `natAddConstTerm`. -/
@[simp] theorem evalTermPure_natAddConstTerm {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    ∀ c : Nat, evalTermPure ρ (natAddConstTerm c t) = evalTermPure ρ t + c
  | 0 => rfl
  | c + 1 => by simp only [natAddConstTerm, evalTermPure_succTerm, evalTermPure_natAddConstTerm ρ t c]; omega
/-- Pure `PV₁` term subtracting compile-time constant `c` via `c` nested `predTerm` steps. -/
def natSubConstTerm : Nat → {ctx : Nat} → PV1Term false ctx → PV1Term false ctx
  | 0, _, t => t
  | c + 1, _, t => predTerm (natSubConstTerm c t)
/-- Evaluation of `natSubConstTerm`. -/
@[simp] theorem evalTermPure_natSubConstTerm {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    ∀ c : Nat, evalTermPure ρ (natSubConstTerm c t) = evalTermPure ρ t - c
  | 0 => rfl
  | c + 1 => by simp only [natSubConstTerm, evalTermPure_predTerm, evalTermPure_natSubConstTerm ρ t c]; omega
/-- Helper: `evalSharp` on `.neg (.le (constTerm c) t)` equals `decide (evalTermPure ρ t < c)`. -/
@[simp] theorem evalSharp_ltConst {ctx : Nat} (ρ : Fin ctx → Nat) (c : Nat) (t : PV1Term false ctx) :
    evalSharp ρ (.neg (.le (constTerm c) t)) = decide (evalTermPure ρ t < c) := by
  apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]; dsimp only [evalSharp]
  rw [Bool.not_eq_true', Bool.eq_false_iff, Ne, decide_eq_true_eq,
    show evalTermPure ρ (constTerm c) = c from evalTermPure_constTerm ρ c]; exact Nat.not_le
/-- Helper: `evalSharp` on `.conj a b` evaluates `evalSharp ρ a && evalSharp ρ b`. -/
@[simp] theorem evalSharp_conj {ctx : Nat} (ρ : Fin ctx → Nat) (a b : PV1SharpFormula ctx) :
    evalSharp ρ (.conj a b) = (evalSharp ρ a && evalSharp ρ b) := rfl
/-- Helper: `evalSharp` evaluates range formula `[a, b)` to `decide (a ≤ evalTermPure ρ t ∧ evalTermPure ρ t < b)`. -/
@[simp] theorem evalSharp_inRange {ctx : Nat} (ρ : Fin ctx → Nat) (a b : Nat) (t : PV1Term false ctx) :
    evalSharp ρ (.conj (.le (constTerm a) t) (.neg (.le (constTerm b) t))) =
      decide (a ≤ evalTermPure ρ t ∧ evalTermPure ρ t < b) := by
  apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq, evalSharp_conj, Bool.and_eq_true, evalSharp_ltConst,
    decide_eq_true_eq]; dsimp only [evalSharp]
  rw [decide_eq_true_eq, show evalTermPure ρ (constTerm a) = a from evalTermPure_constTerm ρ a]
/-- Helper: evaluate `G.pred` on `consEnv u ρ` directly as `min (eval predRaw) (eval bound)`. -/
theorem eolGraph_pred_eval {ctx : Nat} (G : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) (u : Nat) :
    evalTermPure (consEnv u ρ) G.pred = Nat.min (evalTermPure (consEnv u ρ) G.predRaw) (evalTermPure ρ G.bound) := by
  dsimp only [PV1EndOfLineInstance.pred]; rw [evalTermPure_minTerm, evalTermPure_weaken]
/-- Helper: evaluate `G.succ` on `consEnv u ρ` directly as `min (eval succRaw) (eval bound)`. -/
theorem eolGraph_succ_eval {ctx : Nat} (G : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) (u : Nat) :
    evalTermPure (consEnv u ρ) G.succ = Nat.min (evalTermPure (consEnv u ρ) G.succRaw) (evalTermPure ρ G.bound) := by
  dsimp only [PV1EndOfLineInstance.succ]; rw [evalTermPure_minTerm, evalTermPure_weaken]
/-- Helper: quotient bound `z / P ≤ B` when `z ≤ P * B + (P - 1)` and `0 < P`. -/
theorem div_le_of_mul_add_lt {P B z : Nat} (hP : 0 < P) (hz : z ≤ P * B + (P - 1)) : z / P ≤ B := by
  have hdm := Nat.div_add_mod z P; have hmod : z % P < P := Nat.mod_lt z hP; rcases Nat.lt_or_ge B (z / P) with h | h
  · exfalso; have h2 : P * (B + 1) ≤ P * (z / P) := Nat.mul_le_mul_left _ h; rw [Nat.mul_add, Nat.mul_one] at h2; omega
  · exact h
/-- Unfolded `HasOut` characterization (zeta-reduces the internal `let`). -/
theorem eolHasOut_iff_raw {ctx : Nat} (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) (u : Nat) :
    I.HasOut ρ u ↔ evalTermPure (consEnv u ρ) I.succ ≠ u ∧
      evalTermPure (consEnv (evalTermPure (consEnv u ρ) I.succ) ρ) I.pred = u := Iff.rfl
/-- Unfolded `HasIn` characterization (zeta-reduces the internal `let`). -/
theorem eolHasIn_iff_raw {ctx : Nat} (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) (u : Nat) :
    I.HasIn ρ u ↔ evalTermPure (consEnv u ρ) I.pred ≠ u ∧
      evalTermPure (consEnv (evalTermPure (consEnv u ρ) I.pred) ρ) I.succ = u := Iff.rfl
/-- Block-copy correspondence on `u % P < cap`: `J.HasOut/HasIn u ↔ I.HasOut/HasIn (u / P)`. -/
theorem eol_copyBlock_io_iff {ctx : Nat} (I J : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat)
    (P cap : Nat) (hP : 0 < P) (hB : P * evalTermPure ρ I.bound + (cap - 1) ≤ evalTermPure ρ J.bound)
    (hstep : ∀ w ≤ evalTermPure ρ J.bound, w % P < cap →
      evalTermPure (consEnv w ρ) J.pred = P * evalTermPure (consEnv (w / P) ρ) I.pred + w % P ∧
      evalTermPure (consEnv w ρ) J.succ = P * evalTermPure (consEnv (w / P) ρ) I.succ + w % P)
    {u : Nat} (huB : u ≤ evalTermPure ρ J.bound) (hlt : u % P < cap) :
    (J.HasOut ρ u ↔ I.HasOut ρ (u / P)) ∧ (J.HasIn ρ u ↔ I.HasIn ρ (u / P)) := by
  have hnextB : ∀ y ≤ evalTermPure ρ I.bound, P * y + u % P ≤ evalTermPure ρ J.bound := fun y hy =>
    le_trans (Nat.add_le_add (Nat.mul_le_mul_left P hy) (Nat.le_sub_one_of_lt hlt)) hB
  have hdm : ∀ y, (P * y + u % P) / P = y ∧ (P * y + u % P) % P = u % P := fun y =>
    ⟨by rw [Nat.mul_add_div hP, Nat.div_eq_of_lt (Nat.mod_lt u hP), Nat.add_zero],
     by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt u hP)]⟩
  have h_eq : ∀ y, P * y + u % P = u ↔ y = u / P := fun y =>
    ⟨fun h => by rw [← (hdm y).1, h], fun h => by rw [h]; exact Nat.div_add_mod u P⟩
  have hst := hstep u huB hlt; refine ⟨?_, ?_⟩ <;> [rw [eolHasOut_iff_raw, eolHasOut_iff_raw, hst.2, ne_eq, h_eq,
      ← ne_eq]; rw [eolHasIn_iff_raw, eolHasIn_iff_raw, hst.1, ne_eq, h_eq, ← ne_eq]]
  · have hd := hdm (evalTermPure (consEnv (u / P) ρ) I.succ)
    have hp := (hstep _ (hnextB _ (I.eval_succ_le ρ (u / P))) (by rw [hd.2]; exact hlt)).1
    rw [hd.1, hd.2] at hp; rw [hp, h_eq]
  · have hd := hdm (evalTermPure (consEnv (u / P) ρ) I.pred)
    have hs := (hstep _ (hnextB _ (I.eval_pred_le ρ (u / P))) (by rw [hd.2]; exact hlt)).2
    rw [hd.1, hd.2] at hs; rw [hs, h_eq]
/-- **Theorem 1 (`kS-EoL ≤_m EoL`, `kSourceEoL_reduces_to_eol`):** reduces `PV1KSourceEoLInstance` to `glEoL`. -/
def kSourceEoL_reduces_to_eol {k ctx : Nat} (I : PV1KSourceEoLInstance k ctx) :
    ManyOneReduces I.toSearchProblem (glEoL (encSeqConstTerm (List.range k)) I.toGraph).toSearchProblem where
  instMap i := .proj i
  witMap := (glWitExtract (encSeqConstTerm (List.range k)) I.toGraph).toFunc
  sound ρ z hz := by
    rw [show (fun i => evalPV1Pure (.proj i) ρ) = ρ from rfl,
      PV1EndOfLineInstance.toSearchProblem_isSolution_iff] at hz
    rw [PV1KSourceEoLInstance.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc]
    have hne : List.range k ≠ [] := fun h => by
      have := congrArg List.length h; simp [List.length_range] at this; have := I.hk; omega
    obtain ⟨huB, hcase⟩ := glEoL_extract_witness (encSeqConstTerm (List.range k)) I.toGraph ρ (List.range k)
      (evalTermPure_encSeqConstTerm ρ _) (range_pairwise_lt k) hne
      (fun s hs => I.lt_k_le_bound ρ (List.mem_range.mp hs)) z hz
    exact ⟨huB, hcase.elim (fun ⟨hs, hbad⟩ => Or.inl ⟨List.mem_range.mp hs, hbad⟩)
      (fun ⟨hns, hsol⟩ => Or.inr ⟨Nat.le_of_not_lt (List.mem_range.not.mp hns), hsol⟩)⟩
/-- Embed `PV1EndOfLineInstance` into `PV1KSourceEoLInstance k` (`1 ≤ k`) via `k` bit-tagged disjoint copies. -/
def eolToKSource {ctx : Nat} (k : Nat) (hk : 1 ≤ k) (I : PV1EndOfLineInstance ctx) : PV1KSourceEoLInstance k ctx where
  hk := hk
  rawBound := shiftAddPow2Term (bitLen k) I.bound (constTerm (k - 1))
  predRaw := let w := bitLen k; let c := lowBitsTerm w (.var 0); let v := iterHalfTerm w (.var 0)
    condSharp (.neg (.le (constTerm k) c)) (shiftAddPow2Term w (I.pred.subst (substZeroInPlace v)) c) (.var 0)
  succRaw := let w := bitLen k; let c := lowBitsTerm w (.var 0); let v := iterHalfTerm w (.var 0)
    condSharp (.neg (.le (constTerm k) c)) (shiftAddPow2Term w (I.succ.subst (substZeroInPlace v)) c) (.var 0)
/-- Helper: evaluation and `HasOut`/`HasIn` preservation for `eolToKSource`. -/
theorem eolToKSource_sem {ctx : Nat} (k : Nat) (hk : 1 ≤ k) (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) :
    let K := eolToKSource k hk I; let P := 2 ^ bitLen k
    evalTermPure ρ K.bound = P * evalTermPure ρ I.bound + (k - 1) ∧ ∀ u ≤ evalTermPure ρ K.bound,
      (u % P < k → ((K.toGraph.HasOut ρ u ↔ I.HasOut ρ (u / P)) ∧ (K.toGraph.HasIn ρ u ↔ I.HasIn ρ (u / P)))) ∧
      (k ≤ u % P → ¬ K.toGraph.HasOut ρ u ∧ ¬ K.toGraph.HasIn ρ u) := by
  let K := eolToKSource k hk I; let w := bitLen k; let P := 2 ^ w
  have hk_lt : k < P := lt_two_pow_bitLen k; have hP : 0 < P := Nat.pow_pos (by omega)
  have hB : evalTermPure ρ K.bound = P * evalTermPure ρ I.bound + (k - 1) := by
    dsimp only [K, PV1KSourceEoLInstance.bound, eolToKSource, evalTermPure]; rw [evalTerm_maxTerm, evalTerm_constTerm]
    have hs := evalTermPure_shiftAddPow2Term ρ w I.bound (constTerm (k - 1))
      (by dsimp only [evalTermPure]; rw [evalTerm_constTerm]; omega)
    dsimp only [evalTermPure] at hs; rw [evalTerm_constTerm] at hs; rw [hs]; exact Nat.max_eq_left (by omega)
  let baseT (t : PV1Term false (ctx + 1)) := condSharp (.neg (.le (constTerm k) (lowBitsTerm w (.var 0))))
    (shiftAddPow2Term w (t.subst (substZeroInPlace (iterHalfTerm w (.var 0)))) (lowBitsTerm w (.var 0))) (.var 0)
  have hstep_base : ∀ (u : Nat) (t : PV1Term false (ctx + 1)), evalTermPure (consEnv u ρ) (baseT t) =
      if u % P < k then P * evalTermPure (consEnv (u / P) ρ) t + u % P else u := fun u t => by
    simp only [baseT, evalTermPure_condSharp, evalSharp_ltConst, evalTermPure_lowBitsTerm, evalTermPure_var,
      consEnv_zero, decide_eq_true_eq]; split_ifs; swap; rfl
    rw [evalTermPure_shiftAddPow2Term _ w _ _ (by rw [evalTermPure_lowBitsTerm]; exact Nat.mod_lt _ hP),
      evalTermPure_substZeroInPlace, evalTermPure_iterHalfTerm, evalTermPure_lowBitsTerm,
      evalTermPure_var, consEnv_zero]
  have hstep_in : ∀ u ≤ evalTermPure ρ K.bound, u % P < k →
      evalTermPure (consEnv u ρ) K.toGraph.pred = P * evalTermPure (consEnv (u / P) ρ) I.pred + u % P ∧
      evalTermPure (consEnv u ρ) K.toGraph.succ = P * evalTermPure (consEnv (u / P) ρ) I.succ + u % P :=
    fun u _ hlt => ⟨by
        rw [eolGraph_pred_eval]; dsimp only [K, eolToKSource, PV1KSourceEoLInstance.toGraph]
        rw [show _ = evalTermPure (consEnv u ρ) (baseT I.pred) from rfl, hstep_base]; simp only [hlt, ↓reduceIte]
        exact Nat.min_eq_left (hB ▸ Nat.add_le_add (Nat.mul_le_mul_left P (I.eval_pred_le ρ _)) (by omega)),
      by rw [eolGraph_succ_eval]; dsimp only [K, eolToKSource, PV1KSourceEoLInstance.toGraph]
         rw [show _ = evalTermPure (consEnv u ρ) (baseT I.succ) from rfl, hstep_base]; simp only [hlt, ↓reduceIte]
         exact Nat.min_eq_left (hB ▸ Nat.add_le_add (Nat.mul_le_mul_left P (I.eval_succ_le ρ _)) (by omega))⟩
  refine ⟨hB, fun u huB => ⟨fun hlt => eol_copyBlock_io_iff I K.toGraph ρ P k hP (le_of_eq hB.symm) hstep_in huB hlt,
    fun hge => ?_⟩⟩
  have hfix : ∀ t : PV1Term false (ctx + 1),
      Nat.min (evalTermPure (consEnv u ρ) (baseT t)) (evalTermPure ρ K.bound) = u := fun t => by
    rw [hstep_base u t]; simp only [w, P, Nat.not_lt.mpr hge, ↓reduceIte]; exact Nat.min_eq_left huB
  exact ⟨fun h => h.1 (by rw [eolGraph_succ_eval]; exact hfix I.succ),
    fun h => h.1 (by rw [eolGraph_pred_eval]; exact hfix I.pred)⟩
/-- **Hollender–Goldberg Theorem 1 (`EoL ≤_m kS-EoL`, reverse):** for `1 ≤ k`, `EoL` reduces in `PV₁` to `kS-EoL`. -/
def eol_reduces_to_kSourceEoL {ctx : Nat} (k : Nat) (hk : 1 ≤ k) (I : PV1EndOfLineInstance ctx) :
    ManyOneReduces I.toSearchProblem (eolToKSource k hk I).toSearchProblem where
  instMap i := .proj i; witMap := (iterHalfTerm (bitLen k) (.var 0)).toFunc
  sound ρ z hz := by
    rw [show (fun i => evalPV1Pure (.proj i) ρ) = ρ from rfl,
      PV1KSourceEoLInstance.toSearchProblem_isSolution_iff] at hz
    rw [PV1EndOfLineInstance.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc, evalTermPure_iterHalfTerm,
      evalTermPure_var, consEnv_zero]
    obtain ⟨hB, hsem⟩ := eolToKSource_sem k hk I ρ; rcases hz with ⟨hzB, hcase⟩
    have hz_lt : z % 2 ^ bitLen k < k := if h : z % 2 ^ bitLen k < k then h else by
      have hn := (hsem z hzB).2 (Nat.le_of_not_lt h); rcases hcase with ⟨hl, _⟩ | ⟨_, (⟨hi, _⟩ | ⟨ho, _⟩)⟩
      · exact absurd hl (Nat.not_lt.mpr (Nat.le_trans (Nat.le_of_not_lt h) (Nat.mod_le z _)))
      · exact absurd hi hn.2
      · exact absurd ho hn.1
    have hP : 0 < 2 ^ bitLen k := Nat.pow_pos (by omega); have hk_lt := lt_two_pow_bitLen k
    have hvB := div_le_of_mul_add_lt hP
      (le_trans (hB ▸ hzB) (Nat.add_le_add_left (by omega : k - 1 ≤ 2 ^ bitLen k - 1) _))
    have hio := (hsem z hzB).1 hz_lt; refine ⟨hvB, ?_⟩; rcases hcase with ⟨hz_lt_k, hbad⟩ | ⟨_, hsol⟩
    · have hv0 : z / 2 ^ bitLen k = 0 := Nat.div_eq_of_lt (Nat.lt_trans hz_lt_k hk_lt)
      exact Or.inl ⟨hv0, hbad.elim (fun hno => Or.inl fun h => hno (hio.1.mpr (hv0 ▸ h)))
        (fun hi => Or.inr (hv0 ▸ hio.2.mp hi))⟩
    · exact Or.inr ⟨fun h0 => by have := Nat.div_add_mod z (2 ^ bitLen k); rw [h0] at this; omega,
        hsol.elim (fun ⟨hi, ho⟩ => Or.inl ⟨hio.2.mp hi, fun h => ho (hio.1.mpr h)⟩)
          (fun ⟨ho, hi⟩ => Or.inr ⟨hio.1.mp ho, fun h => hi (hio.2.mpr h)⟩)⟩
/-- **Remark 1 (`MS-EoL ≤_m EoL`, forward, `multiSourceEoL_reduces_to_eol`):** reduces `MS-EoL` to `glEoL`. -/
def multiSourceEoL_reduces_to_eol {ctx : Nat} (I : PV1MultiSourceEoLInstance ctx) :
    ManyOneReduces I.toSearchProblem (glEoL I.sourcesSeq I.toGraph).toSearchProblem where
  instMap i := .proj i; witMap := (glWitExtract I.sourcesSeq I.toGraph).toFunc
  sound ρ z hz := by
    have hρ : (fun i => evalPV1Pure (.proj i) ρ) = ρ := rfl
    rw [hρ, PV1EndOfLineInstance.toSearchProblem_isSolution_iff] at hz
    rw [PV1MultiSourceEoLInstance.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc]
    obtain ⟨ss, hss, hpw, hne, _, hbd⟩ := I.sourcesSeq_spec ρ
    obtain ⟨huB, hcase⟩ := glEoL_extract_witness I.sourcesSeq I.toGraph ρ ss hss hpw hne hbd z hz
    exact ⟨huB, ss, hss, hcase⟩
/-- Embed any `PV1EndOfLineInstance` directly into `PV1MultiSourceEoLInstance` with `[0]`. -/
def eolToMultiSource {ctx : Nat} (I : PV1EndOfLineInstance ctx) : PV1MultiSourceEoLInstance ctx where
  bound := I.bound; defaultSourceRaw := zeroTerm; extraSourcesSeq := zeroTerm
  predRaw := I.predRaw; succRaw := I.succRaw
/-- **Remark 1 (`EoL ≤_m MS-EoL`, `eol_reduces_to_multiSourceEoL`):** embeds `EoL` into `[0]`-source `MS-EoL`. -/
def eol_reduces_to_multiSourceEoL {ctx : Nat} (I : PV1EndOfLineInstance ctx) :
    ManyOneReduces I.toSearchProblem (eolToMultiSource I).toSearchProblem where
  instMap i := .proj i; witMap := .proj 0
  sound ρ z hz := by
    rw [show (fun i => evalPV1Pure (.proj i) ρ) = ρ from rfl,
      PV1MultiSourceEoLInstance.toSearchProblem_isSolution_iff] at hz
    rw [PV1EndOfLineInstance.toSearchProblem_isSolution_iff]; change _ ≤ _ ∧ _
    simp only [evalPV1Pure, evalTerm_var, consEnv_zero]; rcases hz with ⟨hzB, ss, hss, hcase⟩
    have hcons : evalTermPure ρ (seqConsTerm (minTerm zeroTerm I.bound)
        (seqFilterTerm (.le (.var 0) (I.bound.rename Fin.succ)) zeroTerm)) = encSeq [0] := by
      rw [evalTermPure_seqConsTerm, evalTermPure_minTerm, evalTermPure_zeroTerm,
        show Nat.min 0 (evalTermPure ρ I.bound) = 0 from by unfold Nat.min; simp,
        evalTermPure_seqFilterTerm ρ _ zeroTerm [] rfl]; rfl
    have hss0 : evalTermPure ρ (eolToMultiSource I).sourcesSeq = encSeq [0] := by
      dsimp only [PV1MultiSourceEoLInstance.sourcesSeq, PV1MultiSourceEoLInstance.defaultSource, eolToMultiSource]
      rw [evalTermPure_condSharp, (evalSharp_isEncSeqForm_iff ρ zeroTerm).mpr ⟨[], rfl⟩]; simp only [↓reduceIte]
      exact evalTermPure_seqSortTerm ρ _ _ hcons
    have heq : ss = [0] := encSeq_injective (hss.symm.trans hss0); subst heq
    exact ⟨hzB, hcase.elim (fun ⟨hz0, hb⟩ => Or.inl ⟨List.mem_singleton.mp hz0, (List.mem_singleton.mp hz0) ▸ hb⟩)
      (fun ⟨hn0, hs⟩ => Or.inr ⟨fun h => hn0 (h ▸ List.mem_singleton.mpr rfl), hs⟩)⟩
/-- Bijection swapping `[0, m) ↔ [k, k+m)` and `[m, k+m) ↔ [0, k)` for edge-reversal of `(k, m)-Source-Sink`. -/
def kSourceMSinkSwapPerm (k m u : Nat) : Nat := if u < m then u + k else if u < k + m then u - m else u
/-- Inverse permutation of `kSourceMSinkSwapPerm k m`. -/
def kSourceMSinkSwapInv (k m u : Nat) : Nat := if u < k then u + m else if u < k + m then u - k else u
/-- Left/right inverse and domain-bound laws for `kSourceMSinkSwapPerm` and `kSourceMSinkSwapInv`. -/
theorem kSourceMSinkSwap_laws (k m : Nat) : (∀ u, kSourceMSinkSwapPerm k m (kSourceMSinkSwapInv k m u) = u) ∧
    (∀ u, kSourceMSinkSwapInv k m (kSourceMSinkSwapPerm k m u) = u) ∧
    (∀ B u, k + m - 1 ≤ B → u ≤ B → kSourceMSinkSwapPerm k m u ≤ B ∧ kSourceMSinkSwapInv k m u ≤ B) :=
  ⟨fun u => by dsimp only [kSourceMSinkSwapPerm, kSourceMSinkSwapInv]; split_ifs <;> omega,
   fun u => by dsimp only [kSourceMSinkSwapPerm, kSourceMSinkSwapInv]; split_ifs <;> omega,
   fun B u hkm hu => by dsimp only [kSourceMSinkSwapPerm, kSourceMSinkSwapInv]; constructor <;> split_ifs <;> omega⟩
/-- Pure `PV₁` term computing `kSourceMSinkSwapPerm k m t`. -/
def kSourceMSinkSwapPermTerm {ctx : Nat} (k m : Nat) (t : PV1Term false ctx) : PV1Term false ctx :=
  condSharp (.neg (.le (constTerm m) t)) (natAddConstTerm k t)
    (condSharp (.neg (.le (constTerm (k + m)) t)) (natSubConstTerm m t) t)
/-- Pure `PV₁` term computing `kSourceMSinkSwapInv k m t`. -/
def kSourceMSinkSwapInvTerm {ctx : Nat} (k m : Nat) (t : PV1Term false ctx) : PV1Term false ctx :=
  condSharp (.neg (.le (constTerm k) t)) (natAddConstTerm m t)
    (condSharp (.neg (.le (constTerm (k + m)) t)) (natSubConstTerm k t) t)
/-- Exact evaluation of `kSourceMSinkSwapPermTerm` and `kSourceMSinkSwapInvTerm`. -/
@[simp] theorem evalTermPure_kSourceMSinkSwapTerms {ctx : Nat} (ρ : Fin ctx → Nat) (k m : Nat) (t : PV1Term false ctx) :
    evalTermPure ρ (kSourceMSinkSwapPermTerm k m t) = kSourceMSinkSwapPerm k m (evalTermPure ρ t) ∧
    evalTermPure ρ (kSourceMSinkSwapInvTerm k m t) = kSourceMSinkSwapInv k m (evalTermPure ρ t) := by
  constructor <;> [dsimp only [kSourceMSinkSwapPermTerm, kSourceMSinkSwapPerm];
    dsimp only [kSourceMSinkSwapInvTerm, kSourceMSinkSwapInv]] <;>
    (simp only [evalTermPure_condSharp, evalSharp_ltConst, decide_eq_true_eq]; split_ifs <;>
      first | exact evalTermPure_natAddConstTerm _ _ _ | exact evalTermPure_natSubConstTerm _ _ _ | rfl)
/-- Edge-reversed & source/sink-swapped `(m, k)-Source-Sink` counterpart of `PV1KSourceMSinkInstance k m ctx`. -/
def PV1KSourceMSinkInstance.swap {k m ctx : Nat} (I : PV1KSourceMSinkInstance k m ctx) :
    PV1KSourceMSinkInstance m k ctx where
  hne := I.hne.symm; rawBound := I.rawBound
  predRaw := kSourceMSinkSwapInvTerm k m
    (I.toGraph.succ.subst (substZeroInPlace (kSourceMSinkSwapPermTerm k m (.var 0))))
  succRaw := kSourceMSinkSwapInvTerm k m
    (I.toGraph.pred.subst (substZeroInPlace (kSourceMSinkSwapPermTerm k m (.var 0))))
/-- **§3.3 Edge-Reversal Equivalence (`kSourceMSink_swap_reduces`):** `(k, m)-Source-Sink ≤_m (m, k)-Source-Sink`. -/
def kSourceMSink_swap_reduces {k m ctx : Nat} (I : PV1KSourceMSinkInstance k m ctx) :
    ManyOneReduces I.toSearchProblem I.swap.toSearchProblem where
  instMap i := .proj i; witMap := (kSourceMSinkSwapPermTerm k m (.var 0)).toFunc
  sound ρ z hz := by
    rw [show (fun i => evalPV1Pure (.proj i) ρ) = ρ from rfl,
      PV1KSourceMSinkInstance.toSearchProblem_isSolution_iff] at hz
    rw [PV1KSourceMSinkInstance.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc,
      (evalTermPure_kSourceMSinkSwapTerms _ k m _).1, evalTermPure_var, consEnv_zero]
    have hlaws := kSourceMSinkSwap_laws k m; have hbd_eq : evalTermPure ρ I.swap.bound = evalTermPure ρ I.bound := by
      simp [PV1KSourceMSinkInstance.bound, PV1KSourceMSinkInstance.swap, evalTerm_maxTerm, evalTerm_constTerm,
        Nat.add_comm m k]
    have hkm_le : k + m - 1 ≤ evalTermPure ρ I.bound := by
      dsimp only [PV1KSourceMSinkInstance.bound, evalTermPure]; rw [evalTerm_maxTerm, evalTerm_constTerm]
      exact Nat.le_max_right _ _
    have hstep_io : ∀ u ≤ evalTermPure ρ I.bound,
        (I.swap.toGraph.HasOut ρ u ↔ I.toGraph.HasIn ρ (kSourceMSinkSwapPerm k m u)) ∧
        (I.swap.toGraph.HasIn ρ u ↔ I.toGraph.HasOut ρ (kSourceMSinkSwapPerm k m u)) := fun u _ => by
      have hps : ∀ w : Nat, evalTermPure (consEnv w ρ) I.swap.toGraph.succ = kSourceMSinkSwapInv k m
            (evalTermPure (consEnv (kSourceMSinkSwapPerm k m w) ρ) I.toGraph.pred) ∧
          evalTermPure (consEnv w ρ) I.swap.toGraph.pred = kSourceMSinkSwapInv k m
            (evalTermPure (consEnv (kSourceMSinkSwapPerm k m w) ρ) I.toGraph.succ) := fun w => by
        constructor <;> [rw [eolGraph_succ_eval]; rw [eolGraph_pred_eval]] <;>
          (simp only [show I.swap.toGraph.bound = I.swap.bound from rfl, hbd_eq]
           dsimp only [PV1KSourceMSinkInstance.toGraph, PV1KSourceMSinkInstance.swap]
           rw [(evalTermPure_kSourceMSinkSwapTerms _ k m _).2, evalTermPure_substZeroInPlace,
             (evalTermPure_kSourceMSinkSwapTerms _ k m _).1, evalTermPure_var, consEnv_zero])
        exact Nat.min_eq_left (hlaws.2.2 _ _ hkm_le (I.toGraph.eval_pred_le ρ _)).2
        exact Nat.min_eq_left (hlaws.2.2 _ _ hkm_le (I.toGraph.eval_succ_le ρ _)).2
      have hinj : ∀ a b, kSourceMSinkSwapInv k m a = b ↔ a = kSourceMSinkSwapPerm k m b := fun a b =>
        ⟨fun h => by rw [← h, hlaws.1], fun h => by rw [h, hlaws.2.1]⟩
      exact ⟨by rw [eolHasOut_iff_raw, eolHasIn_iff_raw, (hps u).1, ne_eq, hinj, ← ne_eq, (hps _).2, hlaws.1, hinj],
        by rw [eolHasIn_iff_raw, eolHasOut_iff_raw, (hps u).2, ne_eq, hinj, ← ne_eq, (hps _).1, hlaws.1, hinj]⟩
    rcases hz with ⟨hzB, hcase⟩; rw [hbd_eq] at hzB; have hio := hstep_io z hzB
    refine ⟨(hlaws.2.2 _ z hkm_le hzB).1, ?_⟩; rcases hcase with ⟨h1, hbad⟩ | ⟨h1, h2, hbad⟩ | ⟨hge, hsol⟩
    · have hmem : k ≤ kSourceMSinkSwapPerm k m z ∧ kSourceMSinkSwapPerm k m z < k + m := by
        dsimp only [kSourceMSinkSwapPerm]; simp only [h1, ↓reduceIte]; omega
      exact Or.inr (Or.inl ⟨hmem.1, hmem.2, hbad.elim (fun h => Or.inl fun h' => h (hio.1.mpr h'))
        (fun h => Or.inr (hio.2.mp h))⟩)
    · have hmem : kSourceMSinkSwapPerm k m z < k := by
        have hnot : ¬ z < m := Nat.not_lt.mpr h1; have hlt : z < k + m := by omega
        dsimp only [kSourceMSinkSwapPerm]; simp only [hnot, hlt, ↓reduceIte]; omega
      exact Or.inl ⟨hmem, hbad.elim (fun h => Or.inl fun h' => h (hio.2.mpr h')) (fun h => Or.inr (hio.1.mp h))⟩
    · have hfix : kSourceMSinkSwapPerm k m z = z := by dsimp only [kSourceMSinkSwapPerm]; split_ifs <;> omega
      rw [hfix] at hio ⊢; exact Or.inr (Or.inr ⟨by omega, hsol.elim
        (fun ⟨hi, ho⟩ => Or.inr ⟨hio.2.mp hi, fun h => ho (hio.1.mpr h)⟩)
        (fun ⟨ho, hi⟩ => Or.inl ⟨hio.1.mp ho, fun h => hi (hio.2.mpr h)⟩)⟩)
/-- Pairing reduction (`HG18 §3.3`, `m < k`) from `(k, m)-Source-Sink` to `(k - m)-Source` by wiring `(u+m) → u`. -/
def PV1KSourceMSinkInstance.toKSourceEoL {k m ctx : Nat} (hm : m < k)
    (I : PV1KSourceMSinkInstance k m ctx) : PV1KSourceEoLInstance (k - m) ctx where
  hk := Nat.sub_pos_of_lt hm
  rawBound := I.bound
  predRaw := let In := eolNormalize I.toGraph
    let inU : PV1SharpFormula (ctx + 1) := .conj (.le (constTerm (k - m)) (.var 0)) (.neg (.le (constTerm k) (.var 0)))
    let pairOk : PV1SharpFormula (ctx + 1) :=
      .conj (eolIsSourceForm In) ((eolIsSinkForm In).subst (substZeroInPlace (natAddConstTerm m (.var 0))))
    condSharp (.conj inU pairOk) (natAddConstTerm m (.var 0)) In.pred
  succRaw := let In := eolNormalize I.toGraph
    let inT : PV1SharpFormula (ctx + 1) := .conj (.le (constTerm k) (.var 0)) (.neg (.le (constTerm (k + m)) (.var 0)))
    let pairOk : PV1SharpFormula (ctx + 1) :=
      .conj (eolIsSourceForm In) ((eolIsSinkForm In).subst (substZeroInPlace (natAddConstTerm m (.var 0))))
    condSharp (.conj inT (pairOk.subst (substZeroInPlace (natSubConstTerm m (.var 0)))))
      (natSubConstTerm m (.var 0)) In.succ
/-- **§3.3 Pairing Reduction (`kSourceMSink_gt_to_kSourceEoL`):** `(k, m)-Source-Sink ≤_m (k - m)S-EoL` for `m < k`. -/
def kSourceMSink_gt_to_kSourceEoL {k m ctx : Nat} (hm : m < k) (I : PV1KSourceMSinkInstance k m ctx) :
    ManyOneReduces I.toSearchProblem (I.toKSourceEoL hm).toSearchProblem where
  instMap i := .proj i
  witMap := (condSharp (.conj (.conj (.le (constTerm (k - m)) (.var 0)) (.neg (.le (constTerm k) (.var 0))))
      (eolIsSourceForm I.toGraph)) (natAddConstTerm m (.var 0))
    (condSharp (.conj (.conj (.le (constTerm k) (.var 0)) (.neg (.le (constTerm (k + m)) (.var 0))))
      (eolIsSinkForm I.toGraph)) (natSubConstTerm m (.var 0)) (.var 0))).toFunc
  sound ρ z hz := by
    rw [show (fun i => evalPV1Pure (.proj i) ρ) = ρ from rfl,
      PV1KSourceEoLInstance.toSearchProblem_isSolution_iff] at hz
    rw [PV1KSourceMSinkInstance.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc]
    let In := eolNormalize I.toGraph; let J := I.toKSourceEoL hm
    have hmc := eolNormalize_mutuallyConsistent I.toGraph ρ
    have hkm_le : k + m - 1 ≤ evalTermPure ρ I.bound := by
      dsimp only [PV1KSourceMSinkInstance.bound, evalTermPure]; rw [evalTerm_maxTerm, evalTerm_constTerm]
      exact Nat.le_max_right _ _
    have hB_eq : evalTermPure ρ J.bound = evalTermPure ρ I.bound := by
      dsimp only [J, PV1KSourceEoLInstance.bound, PV1KSourceMSinkInstance.toKSourceEoL, evalTermPure]
      rw [evalTerm_maxTerm, evalTerm_constTerm]; exact Nat.max_eq_left (Nat.le_trans (by omega) hkm_le)
    let inUF : PV1SharpFormula (ctx + 1) := .conj (.le (constTerm (k - m)) (.var 0)) (.neg (.le (constTerm k) (.var 0)))
    let inTF : PV1SharpFormula (ctx + 1) := .conj (.le (constTerm k) (.var 0)) (.neg (.le (constTerm (k + m)) (.var 0)))
    let pairOkF : PV1SharpFormula (ctx + 1) :=
      .conj (eolIsSourceForm In) ((eolIsSinkForm In).subst (substZeroInPlace (natAddConstTerm m (.var 0))))
    let hpGuard : PV1SharpFormula (ctx + 1) := .conj inUF pairOkF; let hsGuard : PV1SharpFormula (ctx + 1) :=
      .conj inTF (pairOkF.subst (substZeroInPlace (natSubConstTerm m (.var 0))))
    let pairOk : Nat → Prop := fun u => eolIsSource In ρ u ∧ eolIsSink In ρ (u + m)
    have hpair_eval : ∀ x, evalSharp (consEnv x ρ) pairOkF = true ↔ pairOk x := fun x => by
      dsimp only [pairOkF]; simp only [evalSharp, Bool.and_eq_true, evalSharp_substZeroInPlace,
        evalTermPure_natAddConstTerm, evalTermPure_var, consEnv_zero, (evalSharp_eolClass_iff In ρ x).1,
        (evalSharp_eolClass_iff In ρ (x + m)).2.1]; rfl
    have hp_cond : ∀ w, evalSharp (consEnv w ρ) hpGuard = true ↔ (k - m ≤ w ∧ w < k ∧ pairOk w) := fun w => by
      dsimp only [hpGuard, inUF]; rw [evalSharp_conj, Bool.and_eq_true, evalSharp_inRange, evalTermPure_var,
        consEnv_zero, decide_eq_true_eq, hpair_eval w]; exact and_assoc
    have hs_cond : ∀ w, evalSharp (consEnv w ρ) hsGuard = true ↔ (k ≤ w ∧ w < k + m ∧ pairOk (w - m)) := fun w => by
      dsimp only [hsGuard, inTF]; rw [evalSharp_conj, Bool.and_eq_true, evalSharp_inRange, evalTermPure_var,
        consEnv_zero, decide_eq_true_eq, evalSharp_substZeroInPlace, evalTermPure_natSubConstTerm, evalTermPure_var,
        consEnv_zero, hpair_eval]; exact and_assoc
    have hJ_pred : ∀ w, evalTermPure (consEnv w ρ) J.toGraph.pred =
        if evalSharp (consEnv w ρ) hpGuard = true then Nat.min (w + m) (evalTermPure ρ I.bound)
        else evalTermPure (consEnv w ρ) In.pred := fun w => by
      rw [eolGraph_pred_eval, show J.toGraph.bound = J.bound from rfl, hB_eq]; dsimp only [J,
        PV1KSourceMSinkInstance.toKSourceEoL, PV1KSourceEoLInstance.toGraph]; rw [evalTermPure_condSharp]; split_ifs
      rw [evalTermPure_natAddConstTerm, evalTermPure_var, consEnv_zero]; exact Nat.min_eq_left (In.eval_pred_le ρ w)
    have hJ_succ : ∀ w, evalTermPure (consEnv w ρ) J.toGraph.succ =
        if evalSharp (consEnv w ρ) hsGuard = true then Nat.min (w - m) (evalTermPure ρ I.bound)
        else evalTermPure (consEnv w ρ) In.succ := fun w => by
      rw [eolGraph_succ_eval, show J.toGraph.bound = J.bound from rfl, hB_eq]; dsimp only [J,
        PV1KSourceMSinkInstance.toKSourceEoL, PV1KSourceEoLInstance.toGraph]; rw [evalTermPure_condSharp]; split_ifs
      rw [evalTermPure_natSubConstTerm, evalTermPure_var, consEnv_zero]; exact Nat.min_eq_left (In.eval_succ_le ρ w)
    have hIO_pres : ∀ w ≤ evalTermPure ρ I.bound,
        (J.toGraph.HasOut ρ w ↔ (k ≤ w ∧ w < k + m ∧ pairOk (w - m)) ∨ I.toGraph.HasOut ρ w) ∧
        (J.toGraph.HasIn ρ w ↔ (k - m ≤ w ∧ w < k ∧ pairOk w) ∨ I.toGraph.HasIn ρ w) := fun w hwB => by
      have hsucc_no : ∀ y, evalTermPure (consEnv w ρ) In.succ = y → ¬ (k - m ≤ y ∧ y < k ∧ pairOk y) :=
        fun y hy ⟨_, _, hsrc, _⟩ => if hne : y = w then hsrc.2.2.1 (hne ▸ hy) else
          have hr : evalTermPure (consEnv y ρ) In.pred = w := by
            rw [← hy]; exact (hmc w hwB).1 (fun h => hne (hy.symm.trans h))
          hsrc.2.1 ⟨by rw [hr]; exact fun h => hne h.symm, by rw [hr, hy]⟩
      have hpred_no : ∀ y, evalTermPure (consEnv w ρ) In.pred = y → ¬ (k ≤ y ∧ y < k + m ∧ pairOk (y - m)) :=
        fun y hy ⟨h1, h2, _, hsnk⟩ => by
          rw [show y - m + m = y by omega] at hsnk; exact if hne : y = w then hsnk.2.1.1 (hne ▸ hy) else
            have hr : evalTermPure (consEnv y ρ) In.succ = w := by
              rw [← hy]; exact (hmc w hwB).2 (fun h => hne (hy.symm.trans h))
            hsnk.2.2 ⟨by rw [hr]; exact fun h => hne h.symm, by rw [hr, hy]⟩
      have hfalse_io : ∀ {g : Bool} {P : Prop} {a a' b b' : Nat}, g = false → (g = true ↔ P) →
          a = b → a' = b' → ((a ≠ w ∧ a' = w) ↔ P ∨ (b ≠ w ∧ b' = w)) := fun hg hiff hab h' => by
        rw [hab, h']; exact ⟨Or.inr, fun h => h.elim (fun hp => by rw [hiff.mpr hp] at hg; cases hg) id⟩
      constructor
      · cases hcw : evalSharp (consEnv w ρ) hsGuard
        · have hgf : evalSharp (consEnv (evalTermPure (consEnv w ρ) In.succ) ρ) hpGuard = false := by
            cases hg : evalSharp (consEnv _ ρ) hpGuard; rfl; exact absurd ((hp_cond _).mp hg) (hsucc_no _ rfl)
          have hjb : evalTermPure (consEnv w ρ) J.toGraph.succ = evalTermPure (consEnv w ρ) In.succ := by
            rw [hJ_succ, hcw]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [eolHasOut_iff_raw, ← eolNormalize_hasOut_iff I.toGraph ρ w, eolHasOut_iff_raw]
          exact hfalse_io hcw (hs_cond w) hjb
            (by rw [hjb, hJ_pred]; simp only [hgf, Bool.false_eq_true, ↓reduceIte]; dsimp only [In])
        · have hc' := (hs_cond w).mp hcw; have hp' := (hp_cond (w - m)).mpr ⟨by omega, by omega, hc'.2.2⟩
          have hsw : evalTermPure (consEnv w ρ) J.toGraph.succ = w - m := by
            rw [hJ_succ, hcw]; simp only [↓reduceIte]; exact Nat.min_eq_left (by omega)
          have hpw : evalTermPure (consEnv (w - m) ρ) J.toGraph.pred = w := by
            rw [hJ_pred, hp']; simp only [↓reduceIte, show w - m + m = w by omega]; exact Nat.min_eq_left hwB
          exact ⟨fun _ => Or.inl hc',
            fun _ => (eolHasOut_iff_raw J.toGraph ρ w).mpr ⟨by rw [hsw]; omega, by rw [hsw, hpw]⟩⟩
      · cases hcw : evalSharp (consEnv w ρ) hpGuard
        · have hgf : evalSharp (consEnv (evalTermPure (consEnv w ρ) In.pred) ρ) hsGuard = false := by
            cases hg : evalSharp (consEnv _ ρ) hsGuard; rfl; exact absurd ((hs_cond _).mp hg) (hpred_no _ rfl)
          have hjb : evalTermPure (consEnv w ρ) J.toGraph.pred = evalTermPure (consEnv w ρ) In.pred := by
            rw [hJ_pred, hcw]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [eolHasIn_iff_raw, ← eolNormalize_hasIn_iff I.toGraph ρ w, eolHasIn_iff_raw]
          exact hfalse_io hcw (hp_cond w) hjb
            (by rw [hjb, hJ_succ]; simp only [hgf, Bool.false_eq_true, ↓reduceIte]; dsimp only [In])
        · have hc' := (hp_cond w).mp hcw
          have hs' := (hs_cond (w + m)).mpr ⟨by omega, by omega, by rw [Nat.add_sub_cancel]; exact hc'.2.2⟩
          have hpw : evalTermPure (consEnv w ρ) J.toGraph.pred = w + m := by
            rw [hJ_pred, hcw]; simp only [↓reduceIte]; exact Nat.min_eq_left (by omega)
          have hsw : evalTermPure (consEnv (w + m) ρ) J.toGraph.succ = w := by
            rw [hJ_succ, hs']; simp only [↓reduceIte, Nat.add_sub_cancel]; exact Nat.min_eq_left hwB
          exact ⟨fun _ => Or.inl hc',
            fun _ => (eolHasIn_iff_raw J.toGraph ρ w).mpr ⟨by rw [hpw]; omega, by rw [hpw, hsw]⟩⟩
    rcases hz with ⟨hzB, hcase⟩; rw [hB_eq] at hzB; have hIO := hIO_pres z hzB
    have hnot_pair : ¬ (k - m ≤ z ∧ z < k ∧ pairOk z) ∧ ¬ (k ≤ z ∧ z < k + m ∧ pairOk (z - m)) := by
      refine ⟨fun hp => ?_, fun hp => ?_⟩ <;> rcases hcase with ⟨_, _⟩ | ⟨_, ⟨_, hno⟩ | ⟨_, hni⟩⟩ <;> try omega
      · exact hno (hIO.1.mpr (Or.inr ((eolNormalize_hasOut_iff I.toGraph ρ z).mp hp.2.2.1.2.2)))
      · exact hni (hIO.2.mpr (Or.inl hp))
      · exact hno (hIO.1.mpr (Or.inl hp))
      · have hzm : z - m + m = z := by omega
        exact hni (hIO.2.mpr (Or.inr ((eolNormalize_hasIn_iff I.toGraph ρ z).mp (hzm ▸ hp.2.2.2.2.1))))
    have hO_eq : J.toGraph.HasOut ρ z ↔ I.toGraph.HasOut ρ z :=
      ⟨fun h => (hIO.1.mp h).elim (fun hp => absurd hp hnot_pair.2) id, fun h => hIO.1.mpr (Or.inr h)⟩
    have hI_eq : J.toGraph.HasIn ρ z ↔ I.toGraph.HasIn ρ z :=
      ⟨fun h => (hIO.2.mp h).elim (fun hp => absurd hp hnot_pair.1) id, fun h => hIO.2.mpr (Or.inr h)⟩
    have hforms : ∀ v ≤ evalTermPure ρ I.bound,
        ((¬ I.toGraph.HasOut ρ v ∨ I.toGraph.HasIn ρ v) ∨ eolIsSource I.toGraph ρ v) ∧
        ((¬ I.toGraph.HasIn ρ v ∨ I.toGraph.HasOut ρ v) ∨ eolIsSink I.toGraph ρ v) := fun v hvB => by
      have decO : Decidable (I.toGraph.HasOut ρ v) := by rw [eolHasOut_iff_raw]; exact inferInstance
      have decI : Decidable (I.toGraph.HasIn ρ v) := by rw [eolHasIn_iff_raw]; exact inferInstance
      exact ⟨if hO : I.toGraph.HasOut ρ v then if hI : I.toGraph.HasIn ρ v then Or.inl (Or.inr hI)
          else Or.inr ⟨hvB, hI, hO⟩ else Or.inl (Or.inl hO),
       if hI : I.toGraph.HasIn ρ v then if hO : I.toGraph.HasOut ρ v then Or.inl (Or.inr hO)
          else Or.inr ⟨hvB, hI, hO⟩ else Or.inl (Or.inl hI)⟩
    have hmkPair : ∀ u, eolIsSource I.toGraph ρ u → eolIsSink I.toGraph ρ (u + m) → pairOk u := fun u hs ht =>
      ⟨⟨hs.1, fun h => hs.2.1 ((eolNormalize_hasIn_iff I.toGraph ρ _).mp h),
        (eolNormalize_hasOut_iff I.toGraph ρ _).mpr hs.2.2⟩, ⟨ht.1, (eolNormalize_hasIn_iff I.toGraph ρ _).mpr ht.2.1,
        fun h => ht.2.2 ((eolNormalize_hasOut_iff I.toGraph ρ _).mp h)⟩⟩
    have hgd : ∀ (a b : Nat) (isEnd : PV1SharpFormula (ctx + 1)),
        evalSharp (consEnv z ρ) (.conj (.conj (.le (constTerm a) (.var 0)) (.neg (.le (constTerm b) (.var 0))))
          isEnd) = true ↔ (a ≤ z ∧ z < b ∧ evalSharp (consEnv z ρ) isEnd = true) := fun a b isEnd => by
      rw [evalSharp_conj, Bool.and_eq_true, evalSharp_inRange, evalTermPure_var, consEnv_zero, decide_eq_true_eq,
        and_assoc]
    let isU := PV1SharpFormula.conj inUF (eolIsSourceForm I.toGraph)
    let isT := PV1SharpFormula.conj inTF (eolIsSinkForm I.toGraph)
    change I.IsSolution ρ (evalTermPure (consEnv z ρ)
      (condSharp isU (natAddConstTerm m (.var 0)) (condSharp isT (natSubConstTerm m (.var 0)) (.var 0))))
    rw [evalTermPure_condSharp]; cases h1 : evalSharp (consEnv z ρ) isU
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [evalTermPure_condSharp]; cases h2 : evalSharp (consEnv z ρ) isT
      · simp only [Bool.false_eq_true, ↓reduceIte, evalTermPure_var, consEnv_zero]; refine ⟨hzB, ?_⟩
        rcases Nat.lt_or_ge z k with hzk | hkz
        · exact Or.inl ⟨hzk, hcase.elim
            (fun ⟨_, hb⟩ => hb.elim (fun h => Or.inl fun ho => h (hO_eq.mpr ho)) (fun h => Or.inr (hI_eq.mp h)))
            fun ⟨hge, _⟩ => (hforms z hzB).1.elim id fun hs => Bool.noConfusion (h1.symm.trans
              ((hgd (k - m) k _).mpr ⟨hge, hzk, (evalSharp_eolClass_iff I.toGraph ρ z).1.mpr hs⟩))⟩
        · rcases Nat.lt_or_ge z (k + m) with hzkm | hkmz
          · refine Or.inr (Or.inl ⟨hkz, hzkm, by
              rcases hcase with ⟨_, _⟩ | ⟨_, _⟩; omega
              exact (hforms z hzB).2.elim id fun ht => Bool.noConfusion (h2.symm.trans
                ((hgd k (k + m) _).mpr ⟨hkz, hzkm, (evalSharp_eolClass_iff I.toGraph ρ z).2.1.mpr ht⟩))⟩)
          · refine Or.inr (Or.inr ⟨hkmz, by
              rcases hcase with ⟨_, _⟩ | ⟨_, hsol⟩; omega
              exact hsol.elim (fun ⟨hi, ho⟩ => Or.inl ⟨hI_eq.mp hi, fun h => ho (hO_eq.mpr h)⟩)
                (fun ⟨ho, hi⟩ => Or.inr ⟨hO_eq.mp ho, fun h => hi (hI_eq.mpr h)⟩)⟩)
      · obtain ⟨hkz, hzkm, ht⟩ := (hgd k (k + m) _).mp h2
        simp only [↓reduceIte, evalTermPure_natSubConstTerm, evalTermPure_var, consEnv_zero]
        exact ⟨by omega, Or.inl ⟨by omega, (hforms (z - m) (by omega)).1.elim id fun hs => absurd ⟨hkz, hzkm,
          hmkPair (z - m) hs (by rw [Nat.sub_add_cancel (by omega)]
                                 exact (evalSharp_eolClass_iff I.toGraph ρ z).2.1.mp ht)⟩ hnot_pair.2⟩⟩
    · obtain ⟨hkmz, hzk, hs⟩ := (hgd (k - m) k _).mp h1
      simp only [↓reduceIte, evalTermPure_natAddConstTerm, evalTermPure_var, consEnv_zero]
      exact ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, (hforms (z + m) (by omega)).2.elim id fun ht =>
        absurd ⟨hkmz, hzk, hmkPair z ((evalSharp_eolClass_iff I.toGraph ρ z).1.mp hs) ht⟩ hnot_pair.1⟩)⟩
/-- Canonical `EoL` target graph for `PV1KSourceMSinkInstance k m ctx` (`m < k` direct, `k < m` via `I.swap`). -/
def PV1KSourceMSinkInstance.toEolTarget {k m ctx : Nat} (I : PV1KSourceMSinkInstance k m ctx) :
    PV1EndOfLineInstance ctx :=
  if hm : m < k then glEoL (encSeqConstTerm (List.range (k - m))) (I.toKSourceEoL hm).toGraph
  else let hk : k < m := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hm) I.hne
    glEoL (encSeqConstTerm (List.range (m - k))) (I.swap.toKSourceEoL hk).toGraph
/-- Helper: transport `ManyOneReduces` along equality of target `PV1EndOfLineInstance`s without unfolding ASTs. -/
def manyOne_cast_eolTarget {ctxP ctxQ : Nat} {P : PV1SearchProblem ctxP} {J₁ J₂ : PV1EndOfLineInstance ctxQ}
    (h : J₁ = J₂) (r : ManyOneReduces P J₁.toSearchProblem) : ManyOneReduces P J₂.toSearchProblem := h ▸ r
/-- Helper: transport `ManyOneReduces` along equality of `PV1KSourceMSinkInstance`s. -/
def manyOne_cast_ksmTarget {k m ctxP ctxQ : Nat} {P : PV1SearchProblem ctxP} {J₁ J₂ : PV1KSourceMSinkInstance k m ctxQ}
    (h : J₁ = J₂) (r : ManyOneReduces P J₁.toSearchProblem) : ManyOneReduces P J₂.toSearchProblem := h ▸ r
/-- **§3.3 Equivalence (`kSourceMSink_reduces_to_eol`):** `(k, m)-Source-Sink ≤_m EoL` for all `k ≠ m`. -/
def kSourceMSink_reduces_to_eol {k m ctx : Nat} (I : PV1KSourceMSinkInstance k m ctx) :
    ManyOneReduces I.toSearchProblem I.toEolTarget.toSearchProblem :=
  if hm : m < k then
    manyOne_cast_eolTarget (by simp only [PV1KSourceMSinkInstance.toEolTarget, hm, ↓reduceDIte])
      ((kSourceMSink_gt_to_kSourceEoL hm I).trans (kSourceEoL_reduces_to_eol (I.toKSourceEoL hm)))
  else have hk : k < m := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hm) I.hne
    manyOne_cast_eolTarget (by simp only [PV1KSourceMSinkInstance.toEolTarget, hm, ↓reduceDIte])
      ((kSourceMSink_swap_reduces I).trans
        ((kSourceMSink_gt_to_kSourceEoL hk I.swap).trans (kSourceEoL_reduces_to_eol _)))
/-- Embed `EoL` into `(k, m)-Source-Sink` (`m < k`) using `k - m` copies plus `m` matched `u → u + m` pairs. -/
def eolToKSourceMSinkGt {ctx : Nat} (k m : Nat) (hm : m < k) (I : PV1EndOfLineInstance ctx) :
    PV1KSourceMSinkInstance k m ctx where
  hne := Nat.ne_of_gt hm; rawBound := shiftAddPow2Term (bitLen (k + m)) I.bound (constTerm (k + m - 1))
  predRaw := let w := bitLen (k + m); let c := lowBitsTerm w (.var 0); let v := iterHalfTerm w (.var 0)
    condSharp (.conj (.le (constTerm k) (.var 0)) (.neg (.le (constTerm (k + m)) (.var 0))))
      (natSubConstTerm m (.var 0))
      (condSharp (.neg (.le (constTerm (k - m)) c)) (shiftAddPow2Term w (I.pred.subst (substZeroInPlace v)) c) (.var 0))
  succRaw := let w := bitLen (k + m); let c := lowBitsTerm w (.var 0); let v := iterHalfTerm w (.var 0)
    condSharp (.conj (.le (constTerm (k - m)) (.var 0)) (.neg (.le (constTerm k) (.var 0))))
      (natAddConstTerm m (.var 0))
      (condSharp (.neg (.le (constTerm (k - m)) c)) (shiftAddPow2Term w (I.succ.subst (substZeroInPlace v)) c) (.var 0))
/-- **§3.3 Equivalence (`eol_reduces_to_kSourceMSink_gt`):** `EoL ≤_m (k, m)-Source-Sink` for `m < k`. -/
def eol_reduces_to_kSourceMSink_gt {ctx : Nat} (k m : Nat) (hm : m < k) (I : PV1EndOfLineInstance ctx) :
    ManyOneReduces I.toSearchProblem (eolToKSourceMSinkGt k m hm I).toSearchProblem where
  instMap i := .proj i; witMap := (iterHalfTerm (bitLen (k + m)) (.var 0)).toFunc
  sound ρ z hz := by
    rw [show (fun i => evalPV1Pure (.proj i) ρ) = ρ from rfl,
      PV1KSourceMSinkInstance.toSearchProblem_isSolution_iff] at hz
    rw [PV1EndOfLineInstance.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc, evalTermPure_iterHalfTerm,
      evalTermPure_var, consEnv_zero]
    let K := eolToKSourceMSinkGt k m hm I; let w := bitLen (k + m); let P := 2 ^ w
    have hkm_lt : k + m < P := lt_two_pow_bitLen (k + m); have hP : 0 < P := Nat.pow_pos (by omega)
    have hB : evalTermPure ρ K.bound = P * evalTermPure ρ I.bound + (k + m - 1) := by
      dsimp only [K, PV1KSourceMSinkInstance.bound, eolToKSourceMSinkGt, evalTermPure]
      rw [evalTerm_maxTerm, evalTerm_constTerm]
      have hs := evalTermPure_shiftAddPow2Term ρ w I.bound (constTerm (k + m - 1))
        (by dsimp only [evalTermPure]; rw [evalTerm_constTerm]; omega)
      dsimp only [evalTermPure] at hs; rw [evalTerm_constTerm] at hs; rw [hs]; exact Nat.max_eq_left (by omega)
    have hstep_io : ∀ u ≤ evalTermPure ρ K.bound, evalTermPure (consEnv u ρ) K.toGraph.pred =
          (if k ≤ u ∧ u < k + m then u - m
           else if u % P < k - m then P * evalTermPure (consEnv (u / P) ρ) I.pred + u % P else u) ∧
        evalTermPure (consEnv u ρ) K.toGraph.succ = (if k - m ≤ u ∧ u < k then u + m
           else if u % P < k - m then P * evalTermPure (consEnv (u / P) ρ) I.succ + u % P else u) := fun u huB => by
      have hb : ∀ (a b : Nat) (signSub : Bool) (t : PV1Term false (ctx + 1)),
          (if signSub then m ≤ a else b + m ≤ k + m) → (∀ x, evalTermPure (consEnv x ρ) t ≤ evalTermPure ρ I.bound) →
          evalTermPure (consEnv u ρ) (minTerm (condSharp (.conj (.le (constTerm a) (.var 0))
            (.neg (.le (constTerm b) (.var 0)))) (if signSub then natSubConstTerm m (.var 0)
              else natAddConstTerm m (.var 0))
            (condSharp (.neg (.le (constTerm (k - m)) (lowBitsTerm w (.var 0))))
              (shiftAddPow2Term w (t.subst (substZeroInPlace (iterHalfTerm w (.var 0)))) (lowBitsTerm w (.var 0)))
              (.var 0))) (K.bound.rename Fin.succ)) = if a ≤ u ∧ u < b then (if signSub then u - m else u + m)
            else if u % P < k - m then P * evalTermPure (consEnv (u / P) ρ) t + u % P else u :=
        fun a b signSub t hbd htb => by
          rw [evalTermPure_minTerm, evalTermPure_weaken, evalTermPure_condSharp, evalSharp_inRange, evalTermPure_var,
            consEnv_zero]
          by_cases hr : a ≤ u ∧ u < b
          · simp only [hr, decide_true, ↓reduceIte]; cases signSub
            · simp only [Bool.false_eq_true, ↓reduceIte, evalTermPure_natAddConstTerm, evalTermPure_var, consEnv_zero]
              simp only [Bool.false_eq_true, ↓reduceIte] at hbd
              exact Nat.min_eq_left (hB ▸ Nat.le_trans (by omega : u + m ≤ k + m - 1) (Nat.le_add_left _ _))
            · simp only [↓reduceIte, evalTermPure_natSubConstTerm, evalTermPure_var, consEnv_zero]
              exact Nat.min_eq_left (le_trans (Nat.sub_le u m) huB)
          · simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte, evalTermPure_condSharp, evalSharp_ltConst,
              evalTermPure_lowBitsTerm, evalTermPure_var, consEnv_zero]
            by_cases hc : u % P < k - m
            · simp only [show u % 2 ^ w < k - m from hc, hc, decide_true, ↓reduceIte]
              rw [evalTermPure_shiftAddPow2Term _ w _ _ (by rw [evalTermPure_lowBitsTerm]; exact Nat.mod_lt _ hP),
                evalTermPure_substZeroInPlace, evalTermPure_iterHalfTerm, evalTermPure_lowBitsTerm,
                evalTermPure_var, consEnv_zero]
              exact Nat.min_eq_left (hB ▸ Nat.add_le_add (Nat.mul_le_mul_left P (htb _)) (by omega : u % P ≤ k + m - 1))
            · simp only [show ¬ u % 2 ^ w < k - m from hc, hc, decide_false, Bool.false_eq_true, ↓reduceIte,
                evalTermPure_var, consEnv_zero]; exact Nat.min_eq_left huB
      exact ⟨hb k (k + m) true I.pred (by simp; omega) (I.eval_pred_le ρ),
        hb (k - m) k false I.succ (by simp) (I.eval_succ_le ρ)⟩
    have hstep_copy : ∀ u ≤ evalTermPure ρ K.bound, u % P < k - m →
        evalTermPure (consEnv u ρ) K.toGraph.pred = P * evalTermPure (consEnv (u / P) ρ) I.pred + u % P ∧
        evalTermPure (consEnv u ρ) K.toGraph.succ = P * evalTermPure (consEnv (u / P) ρ) I.succ + u % P :=
      fun u huB hc => by
        have hdm := Nat.div_add_mod u P
        have hd : ¬ (k - m ≤ u ∧ u < k) ∧ ¬ (k ≤ u ∧ u < k + m) := by
          rcases Nat.eq_zero_or_pos (u / P) with h0 | hpos; · rw [h0] at hdm; omega
          · have := Nat.le_mul_of_pos_right P hpos; omega
        have hs := hstep_io u huB; simp only [hd.1, hd.2, hc, ↓reduceIte] at hs; exact hs
    rcases hz with ⟨hzB, hcase⟩
    have hpair_edge : ∀ u, k - m ≤ u → u < k → evalTermPure (consEnv u ρ) K.toGraph.succ = u + m ∧
        evalTermPure (consEnv u ρ) K.toGraph.pred = u ∧ evalTermPure (consEnv (u + m) ρ) K.toGraph.pred = u ∧
        evalTermPure (consEnv (u + m) ρ) K.toGraph.succ = u + m := fun u h1 h2 => by
      have ha := hstep_io u (by rw [hB]; omega); have hb' := hstep_io (u + m) (by rw [hB]; omega)
      rw [ha.1, ha.2, Nat.mod_eq_of_lt (by omega : u < P), hb'.1, hb'.2, Nat.mod_eq_of_lt (by omega : u + m < P)]
      exact ⟨by simp [h1, h2], by split_ifs <;> omega,
        by simp [show k ≤ u + m ∧ u + m < k + m by omega], by split_ifs <;> omega⟩
    have hmid_good : ¬ (k - m ≤ z ∧ z < k) := fun ⟨h1, h2⟩ => by
      obtain ⟨hs, hp, hp2, _⟩ := hpair_edge z h1 h2; rcases hcase with ⟨_, hno | hi⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
        first | exact hno ⟨by rw [hs]; omega, by rw [hs, hp2]⟩ | exact hi.1 hp | omega
    have hsuf_good : ¬ (k ≤ z ∧ z < k + m) := fun ⟨h1, h2⟩ => by
      obtain ⟨hs2, _, hp, hs⟩ := hpair_edge (z - m) (by omega) (by omega); rw [Nat.sub_add_cancel (by omega)] at hp hs
      rcases hcase with ⟨_, _⟩ | ⟨_, _, hni | ho⟩ | ⟨_, _⟩ <;>
        first | exact hni ⟨by rw [hp]; omega, by rw [hp, hs2]; omega⟩ | exact ho.1 hs | omega
    have hz_lt : z % P < k - m := if h : z % P < k - m then h else by
      have hs := hstep_io z hzB; simp only [hsuf_good, hmid_good, h, ↓reduceIte] at hs
      rcases hcase with ⟨hz_lt_k, _⟩ | ⟨hkz, hzkm, _⟩ | ⟨_, hsol⟩ <;>
        [exact absurd ⟨Nat.le_of_not_lt (by rwa [Nat.mod_eq_of_lt (by omega)] at h), hz_lt_k⟩ hmid_good;
         exact absurd ⟨hkz, hzkm⟩ hsuf_good;
         exact hsol.elim (fun ⟨hi, _⟩ => absurd hs.1 ((eolHasIn_iff_raw K.toGraph ρ z).mp hi).1)
           (fun ⟨ho, _⟩ => absurd hs.2 ((eolHasOut_iff_raw K.toGraph ρ z).mp ho).1)]
    have hio := eol_copyBlock_io_iff I K.toGraph ρ P (k - m) hP
      (le_trans (Nat.add_le_add_left (by omega : k - m - 1 ≤ k + m - 1) _) (le_of_eq hB.symm)) hstep_copy hzB hz_lt
    refine ⟨div_le_of_mul_add_lt hP (le_trans (hB ▸ hzB) (Nat.add_le_add_left (by omega : k + m - 1 ≤ P - 1) _)), ?_⟩
    rcases hcase with ⟨hz_lt_k, hbad⟩ | ⟨hkz, hzkm, _⟩ | ⟨_, hsol⟩
    · have hv0 : z / P = 0 := Nat.div_eq_of_lt (Nat.lt_trans hz_lt_k (by omega : k < P))
      exact Or.inl ⟨hv0, hbad.elim (fun hno => Or.inl fun h => hno (hio.1.mpr (hv0 ▸ h)))
        (fun hi => Or.inr (hv0 ▸ hio.2.mp hi))⟩
    · exact absurd ⟨hkz, hzkm⟩ hsuf_good
    · exact Or.inr ⟨fun h0 => by have := Nat.div_add_mod z P; rw [h0] at this; omega,
        hsol.elim (fun ⟨hi, ho⟩ => Or.inl ⟨hio.2.mp hi, fun h => ho (hio.1.mpr h)⟩)
          (fun ⟨ho, hi⟩ => Or.inr ⟨hio.1.mp ho, fun h => hi (hio.2.mpr h)⟩)⟩
/-- Uniform `(k, m)-Source-Sink` embedding of `PV1EndOfLineInstance` for all `k ≠ m`. -/
def eolToKSourceMSink {ctx : Nat} (k m : Nat) (hne : k ≠ m) (I : PV1EndOfLineInstance ctx) :
    PV1KSourceMSinkInstance k m ctx :=
  if hm : m < k then eolToKSourceMSinkGt k m hm I
  else let hk : k < m := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hm) hne
    (eolToKSourceMSinkGt m k hk I).swap
/-- **§3.3 Equivalence (`eol_reduces_to_kSourceMSink`):** `EoL ≤_m (k, m)-Source-Sink` for all `k ≠ m`. -/
def eol_reduces_to_kSourceMSink {ctx : Nat} (k m : Nat) (hne : k ≠ m) (I : PV1EndOfLineInstance ctx) :
    ManyOneReduces I.toSearchProblem (eolToKSourceMSink k m hne I).toSearchProblem :=
  if hm : m < k then
    manyOne_cast_ksmTarget (by dsimp only [eolToKSourceMSink]; split_ifs; try rfl)
      (eol_reduces_to_kSourceMSink_gt k m hm I)
  else have hk : k < m := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hm) hne
    manyOne_cast_ksmTarget (by dsimp only [eolToKSourceMSink]; split_ifs; try rfl)
      ((eol_reduces_to_kSourceMSink_gt m k hk I).trans (kSourceMSink_swap_reduces _))
end PNP.MultiSourceEndOfLineCore
