/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AS87PolyReducibilityAndMinimalPairCore

/-!
# Ambos-Spies (1987): Unconditional `E \ P` and Conditional `NP \ P` Turing-Minimal Pairs

This module proves the two flagship minimal-pair existence theorems and structural degree-lattice
corollaries of Klaus Ambos-Spies (1987), *"Minimal pairs for polynomial time reducibilities"*,
in *Computation Theory and Logic*, Lecture Notes in Computer Science **270**, pp. 1–13,
Springer, 1987 (`doi:10.1007/3-540-18170-9_149`).

## Contents

1. **Section 1 (`EvaluatesTo` Algebra, Loop Combinators, and Core Subroutines):**
   - Step-bounded evaluation relation `EvaluatesTo P x y B` with zero-overhead compositional
     laws (`evalTo_comp`, `evalTo_pair`, `evalTo_cond_true`, `evalTo_cond_false`,
     `evalTo_wpBinOp`, `evalTo_wpUnOp`, `evalTo_loop_foldIdx`), plus `pow2Prog` (`2 ^ k`),
     `replicateTrueProg` (`1^k`), and `cappedPolyEvalProg` (`min (cap + 1) (b.eval n)`).
2. **Section 2 (Flagship Theorem 1 — Unconditional `≤_T^p`-Minimal Pairs in `E \ P`):**
   - Super-polynomial tower band sequence `band 0 = 2`, `band (r + 1) = 2 ^ (band r * band r)`,
     polynomial-time band recognizer `bandIndexProg`, alternating diagonal languages
     `diagA`, `diagB` supported on `{1^{band (2i)}}` and `{1^{band (2i+1)}}`, explicit `InE`
     programs `diagProg 0`/`diagProg 1`, diagonalization `diagA_not_inP`/`diagB_not_inP`,
     and `as87_exists_turing_minimal_pair_in_e`.
3. **Section 3 (Concrete CNF-SAT & Linear-Witness `NP` Padding Foundations):**
   - Concrete bit-stream CNF satisfiability `satLang ∈ InNP` with polynomial-time verifier
     `satVerifierProg`, plus polynomial padding `padLang L p` (`L ≤_m^p padLang L p`,
     `padLang L p ∈ InNP`, and `padLang L (PolyBound.add wLen bV) ∈ InE` via `padLang_evalTo_exp`),
     feeding directly into `PNP.AS87NPMinimalPairsCore`.
-/

set_option autoImplicit false

namespace PNP.AS87

/-! ## Section 1: `EvaluatesTo` Algebra, Loop Combinators, and Core Subroutines -/

/-- Step-bounded evaluation judgment: `P` halts on `x` with output `y` in at most `B` steps. -/
def EvaluatesTo (P : WordProg) (x y : Word) (B : Nat) : Prop :=
  ∃ c, c ≤ B ∧ evalWordProg P x c = some (y, c)

/-- Weakens the step upper bound of `EvaluatesTo`. -/
theorem evalTo_weaken {P : WordProg} {x y : Word} {B₁ B₂ : Nat}
    (h : EvaluatesTo P x y B₁) (hle : B₁ ≤ B₂) : EvaluatesTo P x y B₂ := by
  rcases h with ⟨c, hc, hE⟩; exact ⟨c, le_trans hc hle, hE⟩

/-- Converts `EvaluatesTo P x [b] B` to `P.runBool x B = some b`. -/
theorem evalTo_runBool {P : WordProg} {x : Word} {b : Bool} {B : Nat}
    (h : EvaluatesTo P x [b] B) : P.runBool x B = some b := by
  rcases h with ⟨c, hc, hE⟩
  unfold WordProg.runBool
  rw [evalWordProg_mono hE hc]; rfl

/-- Primitive `id` evaluation rule. -/
theorem evalTo_id (x : Word) : EvaluatesTo .id x x (x.length + 1) :=
  ⟨x.length + 1, le_refl _, by simp [evalWordProg, chargeOut]⟩

/-- Primitive `constNil` evaluation rule. -/
theorem evalTo_constNil (x : Word) : EvaluatesTo .constNil x [] 1 :=
  ⟨1, le_refl _, by simp [evalWordProg, chargeOut]⟩

/-- Primitive `constFalse` evaluation rule. -/
theorem evalTo_constFalse (x : Word) : EvaluatesTo .constFalse x [false] 2 :=
  ⟨2, le_refl _, by simp [evalWordProg, chargeOut]⟩

/-- Primitive `constTrue` evaluation rule. -/
theorem evalTo_constTrue (x : Word) : EvaluatesTo .constTrue x [true] 2 :=
  ⟨2, le_refl _, by simp [evalWordProg, chargeOut]⟩

/-- Primitive `fst` evaluation rule. -/
theorem evalTo_fst (a b : Word) : EvaluatesTo .fst (pairWord a b) a ((pairWord a b).length + 1) :=
  ⟨(pairWord a b).length + 1, le_refl _, by simp [evalWordProg, chargeOut]⟩

/-- Primitive `snd` evaluation rule. -/
theorem evalTo_snd (a b : Word) : EvaluatesTo .snd (pairWord a b) b ((pairWord a b).length + 1) :=
  ⟨(pairWord a b).length + 1, le_refl _, by simp [evalWordProg, chargeOut]⟩

/-- Primitive `boolNot` evaluation rule. -/
theorem evalTo_boolNot (x : Word) : EvaluatesTo .boolNot x [!(x.headD false)] 2 :=
  ⟨2, le_refl _, by simp [evalWordProg, chargeOut]⟩

/-- Primitive `boolAnd` evaluation rule. -/
theorem evalTo_boolAnd (a b : Word) :
    EvaluatesTo .boolAnd (pairWord a b) [a.headD false && b.headD false]
      ((pairWord a b).length + 2) :=
  ⟨(pairWord a b).length + 2, le_refl _, by simp [evalWordProg, chargeOut]⟩

/-- Primitive `boolOr` evaluation rule. -/
theorem evalTo_boolOr (a b : Word) :
    EvaluatesTo .boolOr (pairWord a b) [a.headD false || b.headD false]
      ((pairWord a b).length + 2) :=
  ⟨(pairWord a b).length + 2, le_refl _, by simp [evalWordProg, chargeOut]⟩

/-- Primitive `wordEq` evaluation rule. -/
theorem evalTo_wordEq (a b : Word) :
    EvaluatesTo .wordEq (pairWord a b) [decide (a = b)] ((pairWord a b).length + 2) :=
  ⟨(pairWord a b).length + 2, le_refl _, by simp [evalWordProg, chargeOut]⟩

/-- Primitive `allTrue` evaluation rule. -/
theorem evalTo_allTrue (x : Word) :
    EvaluatesTo .allTrue x [x.all (· == true)] (x.length + 1) :=
  ⟨x.length + 1, le_refl _, by simp [evalWordProg, chargeOut]⟩

/-- Primitive `lenBin` evaluation rule. -/
theorem evalTo_lenBin (x : Word) : EvaluatesTo .lenBin x (natToWord x.length) (x.length + 1) :=
  ⟨x.length + 1, le_refl _, by simp [evalWordProg, chargeOut]⟩

/-- Primitive `getBit` evaluation rule. -/
theorem evalTo_getBit (w : Word) (i : Nat) :
    EvaluatesTo .getBit (pairWord w (natToWord i)) [w.getD i false]
      ((pairWord w (natToWord i)).length + 2) :=
  ⟨(pairWord w (natToWord i)).length + 2, le_refl _, by simp [evalWordProg, chargeOut]⟩

/-- Primitive `appendWord` evaluation rule. -/
theorem evalTo_appendWord (a b : Word) :
    EvaluatesTo .appendWord (pairWord a b) (a ++ b) ((pairWord a b).length + 1) :=
  ⟨(pairWord a b).length + 1, le_refl _, by simp [evalWordProg, chargeOut]⟩

/-- Primitive `wordDecNat` evaluation rule on `natToWord n`. -/
theorem evalTo_wordDecNat (n : Nat) :
    EvaluatesTo .wordDecNat (natToWord n) (decodeWordNat n) ((natToWord n).length + 2) :=
  ⟨(natToWord n).length + 2, le_refl _, by simp [evalWordProg, chargeOut]⟩

/-- Primitive `constNat` evaluation rule. -/
theorem evalTo_constNat (n : Nat) (x : Word) :
    EvaluatesTo (.constNat n) x (natToWord n) ((natToWord n).length + 1) :=
  ⟨(natToWord n).length + 1, le_refl _, evalWordProg_constNat n x⟩

/-- Primitive `sim` evaluation rule. -/
theorem evalTo_sim (e t : Nat) (w : Word) :
    EvaluatesTo .sim (pairWord (natToWord e) (pairWord (natToWord t) w))
      (match (decodeWordProg e).runBool w t with | none => [false] | some b => [true, b])
      ((e + 1) * (t + 1) + w.length + 3) := by
  have h := evalWordProg_sim (decodeWordProg e) w t ((e + 1) * (t + 1) + w.length + 3)
    (by simp only [encodeWordProg_decodeWordProg]; exact le_refl _)
  simp only [encodeWordProg_decodeWordProg] at h
  exact ⟨_, le_refl _, h⟩

/-- Composition rule for `EvaluatesTo`. -/
theorem evalTo_comp {f g : WordProg} {x y z : Word} {B₁ B₂ : Nat}
    (hf : EvaluatesTo f x y B₁) (hg : EvaluatesTo g y z B₂) :
    EvaluatesTo (.comp f g) x z (B₁ + B₂ + 1) := by
  rcases hf with ⟨c1, hc1, hE1⟩
  rcases hg with ⟨c2, hc2, hE2⟩
  exact ⟨c1 + c2 + 1, by omega, evalWordProg_comp hE1 hE2 (le_refl _)⟩

/-- Pairing rule for `EvaluatesTo`. -/
theorem evalTo_pair {f g : WordProg} {x y₁ y₂ : Word} {B₁ B₂ : Nat}
    (hf : EvaluatesTo f x y₁ B₁) (hg : EvaluatesTo g x y₂ B₂) :
    EvaluatesTo (.pair f g) x (pairWord y₁ y₂) (B₁ + B₂ + (pairWord y₁ y₂).length + 1) := by
  rcases hf with ⟨c1, hc1, hE1⟩
  rcases hg with ⟨c2, hc2, hE2⟩
  exact ⟨c1 + c2 + (pairWord y₁ y₂).length + 1, by omega, evalWordProg_pair hE1 hE2 (le_refl _)⟩

/-- Conditional rule for the `true` branch. -/
theorem evalTo_cond_true {c : WordProg} (t e : WordProg) {x b z : Word} {B₁ B₂ : Nat}
    (hc : EvaluatesTo c x b B₁) (hb : b.headD false = true) (ht : EvaluatesTo t x z B₂) :
    EvaluatesTo (.cond c t e) x z (B₁ + B₂ + 1) := by
  rcases hc with ⟨c1, hc1, hE1⟩
  rcases ht with ⟨c2, hc2, hE2⟩
  exact ⟨c1 + c2 + 1, by omega, evalWordProg_cond_true t e hE1 hb hE2 (le_refl _)⟩

/-- Conditional rule for the `false` branch. -/
theorem evalTo_cond_false {c : WordProg} (t e : WordProg) {x b z : Word} {B₁ B₂ : Nat}
    (hc : EvaluatesTo c x b B₁) (hb : b.headD false = false) (he : EvaluatesTo e x z B₂) :
    EvaluatesTo (.cond c t e) x z (B₁ + B₂ + 1) := by
  rcases hc with ⟨c1, hc1, hE1⟩
  rcases he with ⟨c2, hc2, hE2⟩
  exact ⟨c1 + c2 + 1, by omega, evalWordProg_cond_false t e hE1 hb hE2 (le_refl _)⟩

/-- Binary natural-number operation applied to two `WordProg` subexpressions. -/
def wpBinOp (op : NatOp) (f g : WordProg) : WordProg :=
  .comp (.pair f g) (.natOp op)

/-- Unary natural-number operation applied to a `WordProg` subexpression. -/
def wpUnOp (op : NatOp) (f : WordProg) : WordProg :=
  .comp (.pair f (.constNat 0)) (.natOp op)

/-- Evaluation rule for `wpBinOp`. -/
theorem evalTo_wpBinOp (op : NatOp) {f g : WordProg} {x : Word} {a b B₁ B₂ : Nat}
    (hf : EvaluatesTo f x (natToWord a) B₁) (hg : EvaluatesTo g x (natToWord b) B₂) :
    let w := pairWord (natToWord a) (natToWord b)
    EvaluatesTo (wpBinOp op f g) x (natToWord (evalNatOp op a b))
      (B₁ + B₂ + w.length + 1 + (w.length + 2) * (w.length + 2) + 1) :=
  evalTo_comp (evalTo_pair hf hg) ⟨_, le_refl _, evalWordProg_natOp_pair op a b⟩

/-- Evaluation rule for `wpUnOp`. -/
theorem evalTo_wpUnOp (op : NatOp) {f : WordProg} {x : Word} {a B₁ : Nat}
    (hf : EvaluatesTo f x (natToWord a) B₁) :
    let w := pairWord (natToWord a) (natToWord 0)
    EvaluatesTo (wpUnOp op f) x (natToWord (evalNatOp op a 0))
      (B₁ + 1 + w.length + 1 + (w.length + 2) * (w.length + 2) + 1) :=
  evalTo_wpBinOp op hf (by simpa using evalTo_constNat 0 x)

/-- Arithmetic bound helper for `wpBinOp` when both operand bit-lengths are at most `L ≥ 1`. -/
theorem evalTo_wpBinOp_le (op : NatOp) {f g : WordProg} {x : Word} {a b B₁ B₂ L : Nat}
    (hf : EvaluatesTo f x (natToWord a) B₁) (hg : EvaluatesTo g x (natToWord b) B₂)
    (hL : 1 ≤ L) (ha : (natToWord a).length ≤ L) (hb : (natToWord b).length ≤ L) :
    EvaluatesTo (wpBinOp op f g) x (natToWord (evalNatOp op a b))
      (B₁ + B₂ + 42 * (L * L)) := by
  apply evalTo_weaken (evalTo_wpBinOp op hf hg)
  have hw : (pairWord (natToWord a) (natToWord b)).length ≤ 3 * L + 1 := by
    simp only [pairWord_length]; omega
  have h1 : (pairWord (natToWord a) (natToWord b)).length + 2 ≤ 6 * L := by omega
  have hsq : ((pairWord (natToWord a) (natToWord b)).length + 2) *
      ((pairWord (natToWord a) (natToWord b)).length + 2) ≤ 36 * (L * L) := by
    calc _ ≤ (6 * L) * (6 * L) := Nat.mul_le_mul h1 h1
      _ = 36 * (L * L) := by ring
  have hLsq : L ≤ L * L := Nat.le_mul_self L
  omega

/-- Arithmetic bound helper for `wpUnOp` when the operand bit-length is at most `L ≥ 1`. -/
theorem evalTo_wpUnOp_le (op : NatOp) {f : WordProg} {x : Word} {a B₁ L : Nat}
    (hf : EvaluatesTo f x (natToWord a) B₁)
    (hL : 1 ≤ L) (ha : (natToWord a).length ≤ L) :
    EvaluatesTo (wpUnOp op f) x (natToWord (evalNatOp op a 0))
      (B₁ + 31 * (L * L)) := by
  apply evalTo_weaken (evalTo_wpUnOp op hf)
  have hw : (pairWord (natToWord a) (natToWord 0)).length ≤ 2 * L + 1 := by
    simp only [pairWord_length, natToWord_zero, List.length_nil]; omega
  have h1 : (pairWord (natToWord a) (natToWord 0)).length + 2 ≤ 5 * L := by omega
  have hsq : ((pairWord (natToWord a) (natToWord 0)).length + 2) *
      ((pairWord (natToWord a) (natToWord 0)).length + 2) ≤ 25 * (L * L) := by
    calc _ ≤ (5 * L) * (5 * L) := Nat.mul_le_mul h1 h1
      _ = 25 * (L * L) := by ring
  have hLsq : L ≤ L * L := Nat.le_mul_self L
  omega

/-- Three-tuple pairing `pairWord a (pairWord b c)`. -/
def wpPair3 (a b c : WordProg) : WordProg := .pair a (.pair b c)

/-- First projection of a 3-tuple. -/
def wpFst3 : WordProg := .fst

/-- Second projection of a 3-tuple. -/
def wpSnd3 : WordProg := .comp .snd .fst

/-- Third projection of a 3-tuple. -/
def wpThd3 : WordProg := .comp .snd .snd

/-- Second projection rule for a 3-tuple. -/
theorem evalTo_snd3 (a b c : Word) :
    EvaluatesTo wpSnd3 (pairWord a (pairWord b c)) b
      ((pairWord a (pairWord b c)).length + 1 + ((pairWord b c).length + 1) + 1) :=
  evalTo_comp (evalTo_snd a (pairWord b c)) (evalTo_fst b c)

/-- Third projection rule for a 3-tuple. -/
theorem evalTo_thd3 (a b c : Word) :
    EvaluatesTo wpThd3 (pairWord a (pairWord b c)) c
      ((pairWord a (pairWord b c)).length + 1 + ((pairWord b c).length + 1) + 1) :=
  evalTo_comp (evalTo_snd a (pairWord b c)) (evalTo_snd b c)

/-- Pure functional fold matching `evalLoop body idx rem init`. -/
def foldIdx (F : Nat → Word → Word) : Nat → Nat → Word → Word
  | _, 0, st => st
  | idx, rem + 1, st => foldIdx F (idx + 1) rem (F idx st)

/-- Right-stepping equation for `foldIdx`. -/
theorem foldIdx_succ_right (F : Nat → Word → Word) :
    ∀ (rem idx : Nat) (st : Word),
      foldIdx F idx (rem + 1) st = F (idx + rem) (foldIdx F idx rem st)
  | 0, idx, st => by simp [foldIdx]
  | rem + 1, idx, st => by
      have h1 : foldIdx F idx (rem + 2) st = foldIdx F (idx + 1) (rem + 1) (F idx st) := rfl
      rw [h1, foldIdx_succ_right F rem (idx + 1) (F idx st)]
      have h2 : idx + 1 + rem = idx + (rem + 1) := by omega
      rw [h2]; rfl

/-- General counted-loop simulation theorem for `evalLoop`. -/
theorem evalLoop_foldIdx (body : WordProg) (F : Nat → Word → Word) (stepCap : Nat) :
    ∀ (rem idx : Nat) (st : Word),
      (∀ (j : Nat) (s : Word), j < rem → s = foldIdx F idx j st →
        EvaluatesTo body (pairWord (natToWord (idx + j)) s) (F (idx + j) s) stepCap) →
      ∃ cTot, cTot ≤ rem * (stepCap + 1) ∧
        evalLoop body idx rem st cTot = some (foldIdx F idx rem st, cTot) := by
  intro rem
  induction rem with
  | zero => intro idx st _; exact ⟨0, Nat.zero_le _, by simp [evalLoop, foldIdx]⟩
  | succ rem ih =>
      intro idx st hStep
      obtain ⟨c1, hc1, hE1⟩ := hStep 0 st (Nat.zero_lt_succ rem) rfl
      rw [Nat.add_zero] at hE1
      obtain ⟨c2, hc2, hE2⟩ := ih (idx + 1) (F idx st) (fun j s hj hs => by
        have hEq : idx + 1 + j = idx + (j + 1) := by omega
        have hFold : foldIdx F (idx + 1) j (F idx st) = foldIdx F idx (j + 1) st := rfl
        rw [hEq]; exact hStep (j + 1) s (by omega) (hs.trans hFold))
      refine ⟨c1 + c2 + 1, ?_, ?_⟩
      · have hm : (rem + 1) * (stepCap + 1) = (stepCap + 1) + rem * (stepCap + 1) := by ring
        omega
      · simp only [evalLoop, foldIdx]
        rw [evalWordProg_of_steps_le hE1 (by omega)]; dsimp only
        have hsub : c1 + c2 - c1 = c2 := by omega
        rw [hsub, hE2]; dsimp only; simp

/-- General `WordProg.loop` evaluation rule in `EvaluatesTo` form. -/
theorem evalTo_loop_foldIdx (body : WordProg) (F : Nat → Word → Word)
    (k stepCap : Nat) (init : Word)
    (hStep : ∀ (j : Nat) (s : Word), j < k → s = foldIdx F 0 j init →
      EvaluatesTo body (pairWord (natToWord j) s) (F j s) stepCap) :
    EvaluatesTo (.loop body) (pairWord (natToWord k) init) (foldIdx F 0 k init)
      (k * (stepCap + 1) + init.length + 2) := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨init.length + 1, by omega, ?_⟩
    simp [evalWordProg, chargeOut, foldIdx, wordToNat]
  · obtain ⟨c, hc, hE⟩ := evalLoop_foldIdx body F stepCap k 0 init (fun j s hj hs => by
      simpa using hStep j s hj hs)
    refine ⟨c + 1, by omega, ?_⟩
    simp only [evalWordProg, unpairWord_pairWord, wordToNat_natToWord, hk, ↓reduceIte]
    rw [hE]; simp

/-- Program computing `natToWord (2 ^ k)` from `natToWord k` via `k` left shifts (`shl1`). -/
def pow2Prog : WordProg :=
  .comp (.pair .id (.constNat 1)) (.loop (wpUnOp .shl1 .snd))

/-- Exact evaluation and polynomial (`O(k^3)`) step bound for `pow2Prog`. -/
theorem pow2Prog_spec (k : Nat) :
    EvaluatesTo pow2Prog (natToWord k) (natToWord (2 ^ k)) (40 * (k + 2) ^ 3) := by
  let F : Nat → Word → Word := fun _ s => natToWord (2 * wordToNat s)
  have hFold : ∀ j, foldIdx F 0 j (natToWord 1) = natToWord (2 ^ j) := by
    intro j
    induction j with
    | zero => simp [foldIdx]
    | succ j ih =>
        rw [foldIdx_succ_right, ih]
        simp only [F, wordToNat_natToWord]
        congr 1; rw [Nat.pow_succ, Nat.mul_comm]
  set K := k + 2
  have hK1 : 1 ≤ K := by omega
  have hKsq : K ≤ K * K := Nat.le_mul_self K
  have hStep : ∀ (j : Nat) (s : Word), j < k → s = foldIdx F 0 j (natToWord 1) →
      EvaluatesTo (wpUnOp .shl1 .snd) (pairWord (natToWord j) s) (F j s) (35 * (K * K)) := by
    intro j s hj hs
    rw [hs, hFold j]
    have hjL : (natToWord j).length ≤ K := le_trans (natToWord_length_le_self j) (by omega)
    have hpL : (natToWord (2 ^ j)).length ≤ K :=
      le_trans (natToWord_length_le_of_lt_two_pow (k + 1) (2 ^ j)
        (Nat.pow_lt_pow_right (by omega) (by omega))) (by omega)
    have hOp := evalTo_wpUnOp_le .shl1 (evalTo_snd (natToWord j) (natToWord (2 ^ j))) hK1 hpL
    apply evalTo_weaken (by simpa [F, evalNatOp] using hOp)
    omega
  have hLoop := evalTo_loop_foldIdx (wpUnOp .shl1 .snd) F k (35 * (K * K)) (natToWord 1) hStep
  rw [hFold k] at hLoop
  have hAll := evalTo_comp (evalTo_pair (evalTo_id (natToWord k)) (evalTo_constNat 1 (natToWord k))) hLoop
  apply evalTo_weaken hAll
  have hkL : (natToWord k).length ≤ K := le_trans (natToWord_length_le_self k) (by omega)
  have hLoopLe : k * (35 * (K * K) + 1) ≤ 36 * (K * (K * K)) := by
    calc k * (35 * (K * K) + 1)
        ≤ K * (36 * (K * K)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 36 * (K * (K * K)) := by ring
  have hK3eq : (k + 2) ^ 3 = K * (K * K) := by dsimp [K]; ring
  have hK2 : 2 ≤ K := by omega
  have h4K : 4 * K ≤ K * (K * K) := by
    have h4 : 4 ≤ K * K := Nat.mul_le_mul hK2 hK2
    calc 4 * K = K * 4 := Nat.mul_comm 4 K
      _ ≤ K * (K * K) := Nat.mul_le_mul_left K h4
  simp only [pairWord_length, natToWord_one, List.length_singleton]
  rw [hK3eq]; omega

/-- Program computing `List.replicate k true` from `natToWord k` in `O(k^2)` steps. -/
def replicateTrueProg : WordProg :=
  .comp (.pair .id .constNil) (.loop (.comp (.pair .snd .constTrue) .appendWord))

/-- Exact evaluation and quadratic step bound for `replicateTrueProg`. -/
theorem replicateTrueProg_spec (k : Nat) :
    EvaluatesTo replicateTrueProg (natToWord k) (List.replicate k true) (25 * (k + 2) * (k + 2)) := by
  let F : Nat → Word → Word := fun _ s => s ++ [true]
  have hRepApp : ∀ j : Nat, List.replicate j true ++ [true] = List.replicate (j + 1) true := by
    intro j
    induction j with
    | zero => rfl
    | succ r ih => simp [List.replicate_succ, ih]
  have hFold : ∀ j, foldIdx F 0 j [] = List.replicate j true := by
    intro j
    induction j with
    | zero => simp [foldIdx]
    | succ j ih =>
        rw [foldIdx_succ_right, ih]
        exact hRepApp j
  let body : WordProg := .comp (.pair .snd .constTrue) .appendWord
  have hStep : ∀ (j : Nat) (s : Word), j < k → s = foldIdx F 0 j [] →
      EvaluatesTo body (pairWord (natToWord j) s) (F j s) (16 * (k + 2)) := by
    intro j s hj hs
    rw [hs, hFold j]
    have hB := evalTo_comp
      (evalTo_pair (evalTo_snd (natToWord j) (List.replicate j true)) (evalTo_constTrue _))
      (evalTo_appendWord (List.replicate j true) [true])
    apply evalTo_weaken hB
    have hjL : (natToWord j).length ≤ k := le_trans (natToWord_length_le_self j) (by omega)
    simp only [pairWord_length, List.length_replicate, List.length_singleton]
    omega
  have hLoop := evalTo_loop_foldIdx body F k (16 * (k + 2)) [] hStep
  rw [hFold k] at hLoop
  have hAll := evalTo_comp (evalTo_pair (evalTo_id (natToWord k)) (evalTo_constNil (natToWord k))) hLoop
  apply evalTo_weaken hAll
  have hkL := natToWord_length_le_self k
  have hLoopLe : k * (16 * (k + 2) + 1) ≤ (k + 2) * (17 * (k + 2)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hKsq : k + 2 ≤ (k + 2) * (k + 2) := Nat.le_mul_self (k + 2)
  have hMul : (k + 2) * (17 * (k + 2)) = 17 * ((k + 2) * (k + 2)) := by ring
  have h25 : 25 * (k + 2) * (k + 2) = 25 * ((k + 2) * (k + 2)) := by ring
  simp only [pairWord_length, List.length_nil]
  omega

/-- Capped polynomial evaluation `min (cap + 1) (b.eval n)`. -/
def cappedPolyEval (b : PolyBound) (n cap : Nat) : Nat :=
  min (cap + 1) (b.eval n)

/-- Loop body of `cappedPolyEvalProg`. -/
private def cappedPolyBody : WordProg :=
  let stCapP1 : WordProg := .comp .snd wpFst3
  let stBase : WordProg := .comp .snd wpSnd3
  let stAcc : WordProg := .comp .snd wpThd3
  let prod : WordProg := wpBinOp .mul stAcc stBase
  let nextAcc : WordProg := .cond (wpBinOp .le prod stCapP1) prod stCapP1
  wpPair3 stCapP1 stBase nextAcc

/-- Syntactic `WordProg` computing `natToWord (min (cap + 1) (b.eval n))` from
`pairWord (natToWord cap) (pairWord (natToWord b.coeff) (pairWord (natToWord b.deg) (natToWord n)))`. -/
def cappedPolyEvalProg : WordProg :=
  let getCap : WordProg := .fst
  let getC : WordProg := .comp .snd .fst
  let getD : WordProg := .comp (.comp .snd .snd) .fst
  let getN : WordProg := .comp (.comp .snd .snd) .snd
  let capP1 : WordProg := wpBinOp .add getCap (.constNat 1)
  let baseRaw : WordProg := wpBinOp .add getN (.constNat 1)
  let baseCap : WordProg := .cond (wpBinOp .le baseRaw capP1) baseRaw capP1
  let accInit : WordProg := .cond (wpBinOp .le getC capP1) getC capP1
  let initSt : WordProg := wpPair3 capP1 baseCap accInit
  .comp (.comp (.pair getD initSt) (.loop cappedPolyBody)) wpThd3

/-- Helper arithmetic lemma for capped multiplication stepping. -/
private theorem cappedMul_step (cap coeff n j : Nat) :
    min (cap + 1) (min (cap + 1) (coeff * (n + 1) ^ j) * min (cap + 1) (n + 1)) =
      min (cap + 1) (coeff * (n + 1) ^ (j + 1)) := by
  rw [Nat.pow_succ, ← Nat.mul_assoc]
  by_cases hA : coeff * (n + 1) ^ j ≤ cap + 1
  · rw [min_eq_right hA]
    by_cases hB : n + 1 ≤ cap + 1
    · rw [min_eq_right hB]
    · rw [min_eq_left (Nat.le_of_not_le hB)]
      cases hc0 : coeff * (n + 1) ^ j with
      | zero => simp
      | succ m =>
          have h1 : cap + 1 ≤ (m + 1) * (cap + 1) := Nat.le_mul_of_pos_left _ (by omega)
          have h2 : cap + 1 ≤ (m + 1) * (n + 1) :=
            le_trans (Nat.le_of_not_le hB) (Nat.le_mul_of_pos_left _ (by omega))
          rw [min_eq_left h1, min_eq_left h2]
  · rw [min_eq_left (Nat.le_of_not_le hA)]
    have hBpos : 1 ≤ min (cap + 1) (n + 1) := Nat.le_min.mpr ⟨by omega, by omega⟩
    have h1 : cap + 1 ≤ (cap + 1) * min (cap + 1) (n + 1) := Nat.le_mul_of_pos_right _ hBpos
    have h2 : cap + 1 ≤ coeff * (n + 1) ^ j * (n + 1) :=
      le_trans (Nat.le_of_not_le hA) (Nat.le_mul_of_pos_right _ (by omega))
    rw [min_eq_left h1, min_eq_left h2]

/-- Pure step function for `cappedPolyBody`. -/
private def cappedPolyStepF : Nat → Word → Word := fun _ s =>
  let p1 := unpairWord s
  let p2 := unpairWord p1.2
  pairWord p1.1 (pairWord p2.1 (natToWord (min (wordToNat p1.1) (wordToNat p2.2 * wordToNat p2.1))))

/-- Step bound for a single iteration of `cappedPolyBody`. -/
private theorem cappedPolyBody_spec (cap base a j K : Nat)
    (hK : 1 ≤ K) (hcap : cap + 1 ≤ K) (hbase : base ≤ cap + 1) (ha : a ≤ cap + 1) (hj : j ≤ K) :
    EvaluatesTo cappedPolyBody
      (pairWord (natToWord j) (pairWord (natToWord (cap + 1)) (pairWord (natToWord base) (natToWord a))))
      (pairWord (natToWord (cap + 1))
        (pairWord (natToWord base) (natToWord (min (cap + 1) (a * base)))))
      (500 * (K * K)) := by
  have hKsq : K ≤ K * K := Nat.le_mul_self K
  have hLcap : (natToWord (cap + 1)).length ≤ K := le_trans (natToWord_length_le_self _) hcap
  have hLb : (natToWord base).length ≤ K := le_trans (natToWord_length_le_self _) (le_trans hbase hcap)
  have hLa : (natToWord a).length ≤ K := le_trans (natToWord_length_le_self _) (le_trans ha hcap)
  have hLj : (natToWord j).length ≤ K := le_trans (natToWord_length_le_self _) hj
  have hLab : (natToWord (a * base)).length ≤ 2 * K := by
    have hlt : a * base < 2 ^ (2 * K) := by
      have hm := Nat.mul_lt_mul_of_lt_of_lt
        (lt_of_le_of_lt (le_trans ha hcap) (lt_two_pow_self K))
        (lt_of_le_of_lt (le_trans hbase hcap) (lt_two_pow_self K))
      rwa [← Nat.pow_add, ← Nat.two_mul] at hm
    exact natToWord_length_le_of_lt_two_pow _ _ hlt
  set stW := pairWord (natToWord (cap + 1)) (pairWord (natToWord base) (natToWord a))
  set inp := pairWord (natToWord j) stW
  have hStCap : EvaluatesTo (.comp .snd wpFst3) inp (natToWord (cap + 1)) (20 * K) :=
    evalTo_weaken (evalTo_comp (evalTo_snd _ _) (evalTo_fst _ _))
      (by simp only [stW, pairWord_length]; omega)
  have hStBase : EvaluatesTo (.comp .snd wpSnd3) inp (natToWord base) (30 * K) :=
    evalTo_weaken (evalTo_comp (evalTo_snd _ _) (evalTo_snd3 _ _ _))
      (by simp only [stW, pairWord_length]; omega)
  have hStAcc : EvaluatesTo (.comp .snd wpThd3) inp (natToWord a) (30 * K) :=
    evalTo_weaken (evalTo_comp (evalTo_snd _ _) (evalTo_thd3 _ _ _))
      (by simp only [stW, pairWord_length]; omega)
  have hProd : EvaluatesTo (wpBinOp .mul (.comp .snd wpThd3) (.comp .snd wpSnd3)) inp
      (natToWord (a * base)) (110 * (K * K)) := by
    apply evalTo_weaken (by simpa [evalNatOp] using evalTo_wpBinOp_le .mul hStAcc hStBase hK hLa hLb)
    omega
  have h2K : 1 ≤ 2 * K := by omega
  have hLe : EvaluatesTo
      (wpBinOp .le (wpBinOp .mul (.comp .snd wpThd3) (.comp .snd wpSnd3)) (.comp .snd wpFst3)) inp
      (natToWord (if a * base ≤ cap + 1 then 1 else 0)) (310 * (K * K)) := by
    have hOp := evalTo_wpBinOp_le .le hProd hStCap h2K hLab (by omega)
    have h4 : (2 * K) * (2 * K) = 4 * (K * K) := by ring
    apply evalTo_weaken (by simpa [evalNatOp] using hOp)
    omega
  have hNext : EvaluatesTo
      (.cond (wpBinOp .le (wpBinOp .mul (.comp .snd wpThd3) (.comp .snd wpSnd3)) (.comp .snd wpFst3))
        (wpBinOp .mul (.comp .snd wpThd3) (.comp .snd wpSnd3)) (.comp .snd wpFst3)) inp
      (natToWord (min (cap + 1) (a * base))) (430 * (K * K)) := by
    by_cases hle : a * base ≤ cap + 1
    · rw [min_eq_right hle]
      exact evalTo_weaken (evalTo_cond_true _ _ hLe (by simp [hle]) hProd) (by omega)
    · rw [min_eq_left (Nat.le_of_not_le hle)]
      exact evalTo_weaken (evalTo_cond_false _ _ hLe (by simp [hle]) hStCap) (by omega)
  have hBody := evalTo_pair hStCap (evalTo_pair hStBase hNext)
  apply evalTo_weaken (by simpa [cappedPolyBody, wpPair3, stW] using hBody)
  have hLmin : (natToWord (min (cap + 1) (a * base))).length ≤ K :=
    le_trans (natToWord_length_le_self _) (le_trans (Nat.min_le_left _ _) hcap)
  omega

/-- Exact evaluation and polynomial step bound for `cappedPolyEvalProg`. -/
theorem cappedPolyEvalProg_spec (cap coeff deg n : Nat) :
    EvaluatesTo cappedPolyEvalProg
      (pairWord (natToWord cap)
        (pairWord (natToWord coeff) (pairWord (natToWord deg) (natToWord n))))
      (natToWord (cappedPolyEval ⟨coeff, deg⟩ n cap))
      (800 * (deg + 1) * (cap + coeff + deg + n + 4) ^ 2) := by
  set base := min (cap + 1) (n + 1)
  set acc0 := min (cap + 1) coeff
  set K := cap + coeff + deg + n + 4
  have hK1 : 1 ≤ K := by omega
  have hKsq : K ≤ K * K := Nat.le_mul_self K
  have hFold : ∀ j,
      foldIdx cappedPolyStepF 0 j
        (pairWord (natToWord (cap + 1)) (pairWord (natToWord base) (natToWord acc0))) =
      pairWord (natToWord (cap + 1))
        (pairWord (natToWord base) (natToWord (min (cap + 1) (coeff * (n + 1) ^ j)))) := by
    intro j
    induction j with
    | zero => simp [foldIdx, acc0]
    | succ j ih =>
        rw [foldIdx_succ_right, ih]
        simp only [cappedPolyStepF, unpairWord_pairWord, wordToNat_natToWord,
          base, cappedMul_step]
  have hBodyStep : ∀ (j : Nat) (s : Word), j < deg →
      s = foldIdx cappedPolyStepF 0 j
        (pairWord (natToWord (cap + 1)) (pairWord (natToWord base) (natToWord acc0))) →
      EvaluatesTo cappedPolyBody (pairWord (natToWord j) s) (cappedPolyStepF j s) (500 * (K * K)) := by
    intro j s hj hs
    rw [hs, hFold j]
    simpa [cappedPolyStepF] using cappedPolyBody_spec cap base (min (cap + 1) (coeff * (n + 1) ^ j)) j K
      hK1 (by omega) (Nat.min_le_left _ _) (Nat.min_le_left _ _) (by omega)
  set x := pairWord (natToWord cap) (pairWord (natToWord coeff) (pairWord (natToWord deg) (natToWord n)))
  let getCap : WordProg := .fst
  let getC : WordProg := .comp .snd .fst
  let getD : WordProg := .comp (.comp .snd .snd) .fst
  let getN : WordProg := .comp (.comp .snd .snd) .snd
  let capP1 : WordProg := wpBinOp .add getCap (.constNat 1)
  let baseRaw : WordProg := wpBinOp .add getN (.constNat 1)
  let baseCap : WordProg := .cond (wpBinOp .le baseRaw capP1) baseRaw capP1
  let accInit : WordProg := .cond (wpBinOp .le getC capP1) getC capP1
  let initSt : WordProg := wpPair3 capP1 baseCap accInit
  have hLc := natToWord_length_le_self cap
  have hLco := natToWord_length_le_self coeff
  have hLd := natToWord_length_le_self deg
  have hLn := natToWord_length_le_self n
  have hLcp1 := natToWord_length_le_self (cap + 1)
  have hLnp1 := natToWord_length_le_self (n + 1)
  have hLb : (natToWord base).length ≤ K :=
    le_trans (natToWord_length_le_self _) (by have := Nat.min_le_left (cap + 1) (n + 1); omega)
  have hLa0 : (natToWord acc0).length ≤ K :=
    le_trans (natToWord_length_le_self _) (by have := Nat.min_le_left (cap + 1) coeff; omega)
  have hGetCap : EvaluatesTo getCap x (natToWord cap) (15 * K) :=
    evalTo_weaken (evalTo_fst _ _) (by simp only [pairWord_length]; omega)
  have hGetC : EvaluatesTo getC x (natToWord coeff) (25 * K) :=
    evalTo_weaken (evalTo_comp (evalTo_snd _ _) (evalTo_fst _ _))
      (by simp only [pairWord_length]; omega)
  have hGetD : EvaluatesTo getD x (natToWord deg) (35 * K) :=
    evalTo_weaken (evalTo_comp (evalTo_comp (evalTo_snd _ _) (evalTo_snd _ _)) (evalTo_fst _ _))
      (by simp only [pairWord_length]; omega)
  have hGetN : EvaluatesTo getN x (natToWord n) (35 * K) :=
    evalTo_weaken (evalTo_comp (evalTo_comp (evalTo_snd _ _) (evalTo_snd _ _)) (evalTo_snd _ _))
      (by simp only [pairWord_length]; omega)
  have hCapP1 : EvaluatesTo capP1 x (natToWord (cap + 1)) (60 * (K * K)) := by
    have hOp := evalTo_wpBinOp_le .add hGetCap (evalTo_constNat 1 x) hK1 (by omega)
      (by simp only [natToWord_one, List.length_singleton]; omega)
    apply evalTo_weaken (by simpa [evalNatOp] using hOp)
    omega
  have hBaseRaw : EvaluatesTo baseRaw x (natToWord (n + 1)) (80 * (K * K)) := by
    have hOp := evalTo_wpBinOp_le .add hGetN (evalTo_constNat 1 x) hK1 (by omega)
      (by simp only [natToWord_one, List.length_singleton]; omega)
    apply evalTo_weaken (by simpa [evalNatOp] using hOp)
    omega
  have hBaseCap : EvaluatesTo baseCap x (natToWord base) (290 * (K * K)) := by
    have hLe : EvaluatesTo (wpBinOp .le baseRaw capP1) x
        (natToWord (if n + 1 ≤ cap + 1 then 1 else 0)) (200 * (K * K)) := by
      have hOp := evalTo_wpBinOp_le .le hBaseRaw hCapP1 hK1 (by omega) (by omega)
      apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
    by_cases hle : n + 1 ≤ cap + 1
    · have hbe : base = n + 1 := min_eq_right hle
      rw [hbe]; exact evalTo_weaken (evalTo_cond_true _ _ hLe (by simp [hle]) hBaseRaw) (by omega)
    · have hbe : base = cap + 1 := min_eq_left (Nat.le_of_not_le hle)
      rw [hbe]; exact evalTo_weaken (evalTo_cond_false _ _ hLe (by simp [hle]) hCapP1) (by omega)
  have hAccInit : EvaluatesTo accInit x (natToWord acc0) (210 * (K * K)) := by
    have hLe : EvaluatesTo (wpBinOp .le getC capP1) x
        (natToWord (if coeff ≤ cap + 1 then 1 else 0)) (140 * (K * K)) := by
      have hOp := evalTo_wpBinOp_le .le hGetC hCapP1 hK1 (by omega) (by omega)
      apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
    by_cases hle : coeff ≤ cap + 1
    · have hae : acc0 = coeff := min_eq_right hle
      rw [hae]; exact evalTo_weaken (evalTo_cond_true _ _ hLe (by simp [hle]) hGetC) (by omega)
    · have hae : acc0 = cap + 1 := min_eq_left (Nat.le_of_not_le hle)
      rw [hae]; exact evalTo_weaken (evalTo_cond_false _ _ hLe (by simp [hle]) hCapP1) (by omega)
  have hInitSt : EvaluatesTo initSt x
      (pairWord (natToWord (cap + 1)) (pairWord (natToWord base) (natToWord acc0))) (580 * (K * K)) :=
    evalTo_weaken (evalTo_pair hCapP1 (evalTo_pair hBaseCap hAccInit))
      (by simp only [pairWord_length]; omega)
  have hPairIn := evalTo_pair hGetD hInitSt
  have hLoop := evalTo_loop_foldIdx cappedPolyBody cappedPolyStepF deg (500 * (K * K))
    (pairWord (natToWord (cap + 1)) (pairWord (natToWord base) (natToWord acc0))) hBodyStep
  rw [hFold deg] at hLoop
  have hFin := evalTo_comp (evalTo_comp hPairIn hLoop) (evalTo_thd3 _ _ _)
  apply evalTo_weaken (by simpa [cappedPolyEvalProg, cappedPolyEval, PolyBound.eval,
    initSt, accInit, baseCap, baseRaw, capP1, getN, getD, getC, getCap] using hFin)
  have hLmin : (natToWord (min (cap + 1) (coeff * (n + 1) ^ deg))).length ≤ K :=
    le_trans (natToWord_length_le_self _)
      (by have := Nat.min_le_left (cap + 1) (coeff * (n + 1) ^ deg); omega)
  have hSqEq : K ^ 2 = K * K := by ring
  rw [hSqEq]
  have hDegMul : deg * (500 * (K * K) + 1) ≤ deg * (501 * (K * K)) :=
    Nat.mul_le_mul_left deg (by omega)
  have hDegEq : deg * (501 * (K * K)) = 501 * deg * (K * K) := by ring
  have hSplit : 800 * (deg + 1) * (K * K) = 800 * deg * (K * K) + 800 * (K * K) := by ring
  have hDeg501 : 501 * deg * (K * K) ≤ 800 * deg * (K * K) :=
    Nat.mul_le_mul_right (K * K) (Nat.mul_le_mul_right deg (by omega))
  omega

/-! ## Section 2: Flagship Theorem 1 — Unconditional `≤_T^p`-Minimal Pairs in `E \ P` -/

/-- Super-polynomial tower band sequence: `band 0 = 2`, `band (r + 1) = 2 ^ (band r * band r)`. -/
def band : Nat → Nat
  | 0 => 2
  | r + 1 => 2 ^ (band r * band r)

/-- Every tower band is at least `2`. -/
theorem band_ge_two (r : Nat) : 2 ≤ band r := by
  induction r with
  | zero => decide
  | succ r ih =>
      simp only [band]
      have h1 : 1 ≤ band r * band r := by nlinarith
      exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) h1)

/-- Each tower band strictly dominates the previous one. -/
theorem band_lt_succ (r : Nat) : band r < band (r + 1) := by
  simp only [band]
  have h2 := band_ge_two r
  have hsq : band r < band r * band r := by nlinarith
  exact lt_trans hsq (lt_two_pow_self (band r * band r))

/-- `band` is strictly monotone. -/
theorem band_strict_mono {r₁ r₂ : Nat} (h : r₁ < r₂) : band r₁ < band r₂ := by
  induction r₂ with
  | zero => omega
  | succ r₂ ih =>
      by_cases heq : r₁ = r₂
      · subst heq; exact band_lt_succ r₁
      · exact lt_trans (ih (by omega)) (band_lt_succ r₂)

/-- Linear lower bound `r + 2 ≤ band r`. -/
theorem band_ge_add_two (r : Nat) : r + 2 ≤ band r := by
  induction r with
  | zero => decide
  | succ r ih => have := band_lt_succ r; omega

/-- Exact super-polynomial gap between any two distinct tower bands. -/
theorem band_gap {r₁ r₂ : Nat} (h : r₁ < r₂) : 2 ^ (band r₁ * band r₁) ≤ band r₂ := by
  by_cases heq : r₁ + 1 = r₂
  · rw [← heq, band]
  · exact Nat.le_of_lt (band_strict_mono (by omega : r₁ + 1 < r₂))

/-- Helper searching `band r = m` over `r = start .. start + fuel - 1`. -/
def bandIndexAux (m : Nat) : Nat → Nat → Option Nat
  | _, 0 => none
  | r, fuel + 1 =>
      let b := band r
      if b = m then some r
      else if b < m then bandIndexAux m (r + 1) fuel
      else none

/-- Total band index lookup: returns `some r` iff `band r = m`. -/
def bandIndex (m : Nat) : Option Nat :=
  bandIndexAux m 0 (m + 1)

/-- Exact characterization of `bandIndex`: `bandIndex m = some r ↔ band r = m`. -/
theorem bandIndex_eq_some_iff (m r : Nat) : bandIndex m = some r ↔ band r = m := by
  have hAux : ∀ (fuel start : Nat), m < start + fuel →
      (bandIndexAux m start fuel = some r ↔ start ≤ r ∧ band r = m) := by
    intro fuel
    induction fuel with
    | zero =>
        intro start h
        simp only [bandIndexAux, reduceCtorEq, false_iff]
        rintro ⟨hle, hbr⟩
        have := band_ge_add_two r; omega
    | succ fuel ih =>
        intro start h
        simp only [bandIndexAux]
        by_cases heq : band start = m
        · simp only [heq, ↓reduceIte, Option.some.injEq]
          constructor
          · intro hsr; subst hsr; exact ⟨le_refl _, heq⟩
          · rintro ⟨hle, hbr⟩
            by_contra hne
            have := band_strict_mono (by omega : start < r); omega
        · simp only [heq, ↓reduceIte]
          by_cases hlt : band start < m
          · simp only [hlt, ↓reduceIte]
            rw [ih (start + 1) (by omega)]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
            · rintro ⟨h1, h2⟩
              have hne : start ≠ r := by intro hsr; subst hsr; exact heq h2
              exact ⟨by omega, h2⟩
          · simp only [hlt, ↓reduceIte]
            constructor
            · intro hnone; cases hnone
            · rintro ⟨hle, hbr⟩
              have hleB : band start ≤ band r := by
                by_cases hsr : start = r
                · subst hsr; exact le_refl _
                · exact Nat.le_of_lt (band_strict_mono (by omega))
              omega
  simpa [bandIndex] using hAux (m + 1) 0 (by omega)

/-- `bandIndex m = none` iff no `r` satisfies `band r = m`. -/
theorem bandIndex_eq_none_iff (m : Nat) : bandIndex m = none ↔ ∀ r : Nat, band r ≠ m := by
  cases h : bandIndex m with
  | none =>
      simp only [true_iff]; intro r hbr
      have := (bandIndex_eq_some_iff m r).mpr hbr; rw [h] at this; cases this
  | some r =>
      simp only [reduceCtorEq, false_iff, not_forall, not_not]
      exact ⟨r, (bandIndex_eq_some_iff m r).mp h⟩

/-- Loop body of `bandIndexProg`. -/
private def bandIndexBody : WordProg :=
  let getI : WordProg := .fst
  let stM : WordProg := .comp .snd .fst
  let stRest : WordProg := .comp .snd .snd
  let stB : WordProg := .comp stRest wpFst3
  let stFound : WordProg := .comp stRest wpSnd3
  let stR : WordProg := .comp stRest wpThd3
  let eqBM : WordProg := wpBinOp .eq stB stM
  let mP1 : WordProg := wpBinOp .add stM (.constNat 1)
  let bSq : WordProg := wpBinOp .mul stB stB
  let logM : WordProg := wpUnOp .log2 stM
  let canStep : WordProg := wpBinOp .le bSq logM
  let nextB : WordProg :=
    .cond (wpBinOp .le stB stM) (.cond canStep (.comp bSq pow2Prog) mP1) mP1
  let nextFound : WordProg := .cond eqBM (.constNat 1) stFound
  let nextR : WordProg := .cond eqBM getI stR
  .pair stM (wpPair3 nextB nextFound nextR)

/-- Concrete `WordProg` computing `pairWord (natToWord found) (natToWord r)` from `natToWord m`
in `poly(m)` time, deciding `bandIndex m`. -/
def bandIndexProg : WordProg :=
  let initSt : WordProg := .pair .id (wpPair3 (.constNat 2) (.constNat 0) (.constNat 0))
  let loopInput : WordProg := .pair (wpBinOp .add .id (.constNat 1)) initSt
  .comp (.comp loopInput (.loop bandIndexBody)) (.comp .snd .snd)

/-- Pure step function matching `bandIndexBody`. -/
private def bandIndexStepF : Nat → Word → Word := fun i s =>
  let p := unpairWord s
  let mv := wordToNat p.1
  let p2 := unpairWord p.2
  let bv := wordToNat p2.1
  let p3 := unpairWord p2.2
  let fv := wordToNat p3.1
  let rv := wordToNat p3.2
  let nb :=
    if bv ≤ mv then (if bv * bv ≤ Nat.log2 mv then 2 ^ (bv * bv) else mv + 1) else mv + 1
  let nf := if bv = mv then 1 else fv
  let nr := if bv = mv then i else rv
  pairWord (natToWord mv) (pairWord (natToWord nb) (pairWord (natToWord nf) (natToWord nr)))

/-- Single-step polynomial bound (`O(M^3)`) for `bandIndexBody`. -/
private theorem bandIndexBody_spec (m bv fv rv j : Nat)
    (hbv : bv ≤ m + 3) (hfv : fv ≤ 1) (hrv : rv ≤ m) (hj : j < m + 1) :
    let M := m + 3
    let stW := pairWord (natToWord m) (pairWord (natToWord bv)
      (pairWord (natToWord fv) (natToWord rv)))
    EvaluatesTo bandIndexBody (pairWord (natToWord j) stW) (bandIndexStepF j stW)
      (1600 * (M * (M * M))) := by
  intro M stW
  have hM1 : 1 ≤ M := by omega
  have hMsq : M ≤ M * M := Nat.le_mul_self M
  have hMcube : M * M ≤ M * (M * M) := Nat.le_mul_of_pos_left _ (by omega)
  have hLm : (natToWord m).length ≤ M := le_trans (natToWord_length_le_self _) (by omega)
  have hLb : (natToWord bv).length ≤ M := le_trans (natToWord_length_le_self _) hbv
  have hLf : (natToWord fv).length ≤ 1 := le_trans (natToWord_length_le_self _) hfv
  have hLr : (natToWord rv).length ≤ M := le_trans (natToWord_length_le_self _) (by omega)
  have hLj : (natToWord j).length ≤ M := le_trans (natToWord_length_le_self _) (by omega)
  have hLbSq : (natToWord (bv * bv)).length ≤ 2 * M := by
    have hlt : bv * bv < 2 ^ (2 * M) := by
      have h1 : bv < 2 ^ M := lt_of_le_of_lt hbv (lt_two_pow_self M)
      have hm := Nat.mul_lt_mul_of_lt_of_lt h1 h1
      rwa [← Nat.pow_add, ← Nat.two_mul] at hm
    exact natToWord_length_le_of_lt_two_pow _ _ hlt
  have hLlog : (natToWord (Nat.log2 m)).length ≤ M :=
    le_trans (natToWord_length_le_self _) (le_trans (Nat.log2_le_self m) (by omega))
  set restW := pairWord (natToWord bv) (pairWord (natToWord fv) (natToWord rv))
  set inp := pairWord (natToWord j) stW
  let getI : WordProg := .fst
  let stM : WordProg := .comp .snd .fst
  let stRest : WordProg := .comp .snd .snd
  let stB : WordProg := .comp stRest wpFst3
  let stFound : WordProg := .comp stRest wpSnd3
  let stR : WordProg := .comp stRest wpThd3
  let eqBM : WordProg := wpBinOp .eq stB stM
  let mP1 : WordProg := wpBinOp .add stM (.constNat 1)
  let bSq : WordProg := wpBinOp .mul stB stB
  let logM : WordProg := wpUnOp .log2 stM
  let canStep : WordProg := wpBinOp .le bSq logM
  let innerB : WordProg := .cond canStep (.comp bSq pow2Prog) mP1
  let nextB : WordProg := .cond (wpBinOp .le stB stM) innerB mP1
  let nextFound : WordProg := .cond eqBM (.constNat 1) stFound
  let nextR : WordProg := .cond eqBM getI stR
  have hGetI : EvaluatesTo getI inp (natToWord j) (15 * M) :=
    evalTo_weaken (evalTo_fst _ _) (by simp only [stW, pairWord_length]; omega)
  have hStM : EvaluatesTo stM inp (natToWord m) (30 * M) :=
    evalTo_weaken (evalTo_comp (evalTo_snd _ _) (evalTo_fst _ _))
      (by simp only [stW, pairWord_length]; omega)
  have hStRest : EvaluatesTo stRest inp restW (30 * M) :=
    evalTo_weaken (evalTo_comp (evalTo_snd _ _) (evalTo_snd _ _))
      (by simp only [stW, pairWord_length]; omega)
  have hStB : EvaluatesTo stB inp (natToWord bv) (45 * M) :=
    evalTo_weaken (evalTo_comp hStRest (evalTo_fst _ _))
      (by simp only [pairWord_length]; omega)
  have hStF : EvaluatesTo stFound inp (natToWord fv) (55 * M) :=
    evalTo_weaken (evalTo_comp hStRest (evalTo_snd3 _ _ _))
      (by simp only [pairWord_length]; omega)
  have hStR : EvaluatesTo stR inp (natToWord rv) (55 * M) :=
    evalTo_weaken (evalTo_comp hStRest (evalTo_thd3 _ _ _))
      (by simp only [pairWord_length]; omega)
  have hEqBM : EvaluatesTo eqBM inp (natToWord (if bv = m then 1 else 0)) (120 * (M * M)) := by
    have hOp := evalTo_wpBinOp_le .eq hStB hStM hM1 hLb hLm
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have hMP1 : EvaluatesTo mP1 inp (natToWord (m + 1)) (80 * (M * M)) := by
    have hOp := evalTo_wpBinOp_le .add hStM (evalTo_constNat 1 inp) hM1 hLm
      (by simp only [natToWord_one, List.length_singleton]; omega)
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have hLeBM : EvaluatesTo (wpBinOp .le stB stM) inp
      (natToWord (if bv ≤ m then 1 else 0)) (120 * (M * M)) := by
    have hOp := evalTo_wpBinOp_le .le hStB hStM hM1 hLb hLm
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have hBSq : EvaluatesTo bSq inp (natToWord (bv * bv)) (140 * (M * M)) := by
    have hOp := evalTo_wpBinOp_le .mul hStB hStB hM1 hLb hLb
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have hLogM : EvaluatesTo logM inp (natToWord (Nat.log2 m)) (70 * (M * M)) := by
    have hOp := evalTo_wpUnOp_le .log2 hStM hM1 hLm
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have h2M : 1 ≤ 2 * M := by omega
  have h4M : (2 * M) * (2 * M) = 4 * (M * M) := by ring
  have hCan : EvaluatesTo canStep inp
      (natToWord (if bv * bv ≤ Nat.log2 m then 1 else 0)) (400 * (M * M)) := by
    have hOp := evalTo_wpBinOp_le .le hBSq hLogM h2M hLbSq (by omega)
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  set nb :=
    if bv ≤ m then (if bv * bv ≤ Nat.log2 m then 2 ^ (bv * bv) else m + 1) else m + 1
  have hNextB : EvaluatesTo nextB inp (natToWord nb) (800 * (M * (M * M))) := by
    by_cases hbm : bv ≤ m
    · have hInner : EvaluatesTo innerB inp
          (natToWord (if bv * bv ≤ Nat.log2 m then 2 ^ (bv * bv) else m + 1))
          (600 * (M * (M * M))) := by
        by_cases hsq : bv * bv ≤ Nat.log2 m
        · have hSmall : bv * bv ≤ m := le_trans hsq (Nat.log2_le_self m)
          have hPow := evalTo_comp hBSq (pow2Prog_spec (bv * bv))
          have hPowB : 40 * (bv * bv + 2) ^ 3 ≤ 40 * (M * (M * M)) := by
            have h1 : bv * bv + 2 ≤ M := by omega
            have h2 : (bv * bv + 2) ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left h1 3
            have h3 : M ^ 3 = M * (M * M) := by ring
            omega
          simp only [hsq, ↓reduceIte]
          exact evalTo_weaken (evalTo_cond_true _ _ hCan (by simp [hsq]) hPow) (by omega)
        · simp only [hsq, ↓reduceIte]
          exact evalTo_weaken (evalTo_cond_false _ _ hCan (by simp [hsq]) hMP1) (by omega)
      simp only [nb, hbm, ↓reduceIte]
      exact evalTo_weaken (evalTo_cond_true _ _ hLeBM (by simp [hbm]) hInner) (by omega)
    · simp only [nb, hbm, ↓reduceIte]
      exact evalTo_weaken (evalTo_cond_false _ _ hLeBM (by simp [hbm]) hMP1) (by omega)
  have hNextF : EvaluatesTo nextFound inp (natToWord (if bv = m then 1 else fv)) (200 * (M * M)) := by
    by_cases heq : bv = m
    · simp only [heq, ↓reduceIte]
      exact evalTo_weaken (evalTo_cond_true _ _ hEqBM (by simp [heq]) (evalTo_constNat 1 inp))
        (by simp only [natToWord_one, List.length_singleton]; omega)
    · simp only [heq, ↓reduceIte]
      exact evalTo_weaken (evalTo_cond_false _ _ hEqBM (by simp [heq]) hStF) (by omega)
  have hNextR : EvaluatesTo nextR inp (natToWord (if bv = m then j else rv)) (200 * (M * M)) := by
    by_cases heq : bv = m
    · simp only [heq, ↓reduceIte]
      exact evalTo_weaken (evalTo_cond_true _ _ hEqBM (by simp [heq]) hGetI) (by omega)
    · simp only [heq, ↓reduceIte]
      exact evalTo_weaken (evalTo_cond_false _ _ hEqBM (by simp [heq]) hStR) (by omega)
  have hBody := evalTo_pair hStM (evalTo_pair hNextB (evalTo_pair hNextF hNextR))
  apply evalTo_weaken (by simpa [bandIndexBody, wpPair3, bandIndexStepF, stW, restW,
    nextR, nextFound, nextB, innerB, canStep, logM, bSq, mP1, eqBM, stR, stFound, stB,
    stRest, stM, getI] using hBody)
  have hnbLe : nb ≤ m + 1 := by
    simp only [nb]
    split_ifs with h1 h2
    · cases hm0 : m with
      | zero =>
          have h20 : bv * bv = 0 := by
            rw [hm0] at h2
            have hlog0 : Nat.log2 0 = 0 := by decide
            omega
          simp [h20]
      | succ _ =>
          have := two_pow_le_of_le_log2 (by omega : 1 ≤ m) h2; omega
    · omega
    · omega
  have hLnb : (natToWord nb).length ≤ M := le_trans (natToWord_length_le_self _) (by omega)
  have hLnf : (natToWord (if bv = m then 1 else fv)).length ≤ 1 := by
    split_ifs <;> simp [natToWord_one, hLf]
  have hLnr : (natToWord (if bv = m then j else rv)).length ≤ M := by
    split_ifs <;> omega
  omega

/-- Exact evaluation and polynomial (`O((m + 3)^4)`) step bound for `bandIndexProg`. -/
theorem bandIndexProg_spec (m : Nat) :
    EvaluatesTo bandIndexProg (natToWord m)
      (match bandIndex m with
        | none => pairWord (natToWord 0) (natToWord 0)
        | some r => pairWord (natToWord 1) (natToWord r))
      (2000 * (m + 3) ^ 4) := by
  let initW :=
    pairWord (natToWord m) (pairWord (natToWord 2) (pairWord (natToWord 0) (natToWord 0)))
  let curB : Nat → Nat := fun j => if j = 0 then 2 else if band j ≤ m then band j else m + 1
  let curF : Nat → Nat := fun j =>
    match bandIndex m with | some r => if r < j then 1 else 0 | none => 0
  let curR : Nat → Nat := fun j =>
    match bandIndex m with | some r => if r < j then r else 0 | none => 0
  have hInv : ∀ j : Nat,
      foldIdx bandIndexStepF 0 j initW =
        pairWord (natToWord m) (pairWord (natToWord (curB j))
          (pairWord (natToWord (curF j)) (natToWord (curR j)))) := by
    intro j
    induction j with
    | zero =>
        simp only [foldIdx, initW, curB, curF, curR, ↓reduceIte]
        cases bandIndex m <;> simp
    | succ j ih =>
        rw [foldIdx_succ_right, ih]
        simp only [Nat.zero_add, bandIndexStepF, unpairWord_pairWord, wordToNat_natToWord]
        have hBStep : (if curB j ≤ m then
            (if curB j * curB j ≤ Nat.log2 m then 2 ^ (curB j * curB j) else m + 1) else m + 1) =
            curB (j + 1) := by
          simp only [curB, Nat.succ_ne_zero, ↓reduceIte]
          by_cases hj0 : j = 0
          · subst hj0; simp only [↓reduceIte, band]
            by_cases hm2 : 2 ≤ m
            · simp only [hm2, ↓reduceIte]
              by_cases h4 : 2 * 2 ≤ Nat.log2 m
              · have h16 : 16 ≤ m := by
                  simpa using two_pow_le_of_le_log2 (by omega : 1 ≤ m) h4
                simp [h4, h16]
              · have h16 : ¬(16 ≤ m) := fun h => h4 (le_log2_of_two_pow_le (by simpa using h))
                simp [h4, h16]
            · have h16 : ¬(16 ≤ m) := by omega
              simp [hm2, h16]
          · simp only [hj0, ↓reduceIte]
            by_cases hbj : band j ≤ m
            · simp only [hbj, ↓reduceIte]
              have hm1 : 1 ≤ m := le_trans (by have := band_ge_two j; omega) hbj
              by_cases hsq : band j * band j ≤ Nat.log2 m
              · have h2p : 2 ^ (band j * band j) ≤ m := two_pow_le_of_le_log2 hm1 hsq
                simp [band, hsq, h2p]
              · have h2p : ¬(2 ^ (band j * band j) ≤ m) := fun h => hsq (le_log2_of_two_pow_le h)
                simp [band, hsq, h2p]
            · have hgt : ¬(2 ^ (band j * band j) ≤ m) := by
                have := band_lt_succ j; simp only [band] at this; omega
              have hne : ¬(m + 1 ≤ m) := by omega
              simp [band, hbj, hne, hgt]
        have hEqIff : curB j = m ↔ band j = m := by
          simp only [curB]
          by_cases hj0 : j = 0
          · subst hj0; simp [band]
          · simp only [hj0, ↓reduceIte]
            by_cases hbj : band j ≤ m
            · simp [hbj]
            · simp only [hbj, ↓reduceIte]; omega
        have hFStep : (if curB j = m then 1 else curF j) = curF (j + 1) := by
          simp only [curF]
          cases hbi : bandIndex m with
          | none =>
              have hne : curB j ≠ m := by
                rw [ne_eq, hEqIff]; exact (bandIndex_eq_none_iff m).mp hbi j
              simp [hne]
          | some r =>
              have hbr : band r = m := (bandIndex_eq_some_iff m r).mp hbi
              by_cases hEq : curB j = m
              · have hbj : band j = m := hEqIff.mp hEq
                have hrj : r = j := by
                  by_contra hne
                  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                  · have := band_strict_mono hlt; omega
                  · have := band_strict_mono hgt; omega
                subst hrj; simp [hEq]
              · have hrne : r ≠ j := by intro he; subst he; exact hEq (hEqIff.mpr hbr)
                have hltIff : (r < j + 1) ↔ (r < j) := by omega
                simp [hEq, hltIff]
        have hRStep : (if curB j = m then j else curR j) = curR (j + 1) := by
          simp only [curR]
          cases hbi : bandIndex m with
          | none =>
              have hne : curB j ≠ m := by
                rw [ne_eq, hEqIff]; exact (bandIndex_eq_none_iff m).mp hbi j
              simp [hne]
          | some r =>
              have hbr : band r = m := (bandIndex_eq_some_iff m r).mp hbi
              by_cases hEq : curB j = m
              · have hbj : band j = m := hEqIff.mp hEq
                have hrj : r = j := by
                  by_contra hne
                  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                  · have := band_strict_mono hlt; omega
                  · have := band_strict_mono hgt; omega
                subst hrj; simp [hEq]
              · have hrne : r ≠ j := by intro he; subst he; exact hEq (hEqIff.mpr hbr)
                have hltIff : (r < j + 1) ↔ (r < j) := by omega
                simp [hEq, hltIff]
        rw [hBStep, hFStep, hRStep]
  set M := m + 3
  have hM1 : 1 ≤ M := by omega
  have hMsq : M ≤ M * M := Nat.le_mul_self M
  have hMcube : M * M ≤ M * (M * M) := Nat.le_mul_of_pos_left _ (by omega)
  have hMquad : M * (M * M) ≤ M * (M * (M * M)) := Nat.le_mul_of_pos_left _ (by omega)
  have hBodyStep : ∀ (j : Nat) (s : Word), j < m + 1 → s = foldIdx bandIndexStepF 0 j initW →
      EvaluatesTo bandIndexBody (pairWord (natToWord j) s) (bandIndexStepF j s)
        (1600 * (M * (M * M))) := by
    intro j s hj hs
    rw [hs, hInv j]
    have hbv : curB j ≤ m + 3 := by simp only [curB]; split_ifs <;> omega
    have hfv : curF j ≤ 1 := by
      simp only [curF]
      cases bandIndex m with
      | none => simp
      | some r => dsimp; split_ifs <;> omega
    have hrv : curR j ≤ m := by
      simp only [curR]
      cases hbi : bandIndex m with
      | none => simp
      | some r =>
          have hbr := (bandIndex_eq_some_iff m r).mp hbi
          have hge := band_ge_add_two r
          dsimp; split_ifs <;> omega
    exact bandIndexBody_spec m (curB j) (curF j) (curR j) j hbv hfv hrv hj
  have hInitSt : EvaluatesTo (.pair .id (wpPair3 (.constNat 2) (.constNat 0) (.constNat 0)))
      (natToWord m) initW (20 * M) := by
    have h1 := evalTo_pair (evalTo_id (natToWord m))
      (evalTo_pair (evalTo_constNat 2 (natToWord m))
        (evalTo_pair (evalTo_constNat 0 (natToWord m)) (evalTo_constNat 0 (natToWord m))))
    apply evalTo_weaken h1
    have hLm := natToWord_length_le_self m
    have hL2 : (natToWord 2).length = 2 := by rw [natToWord_pos (by omega)]; simp
    simp only [pairWord_length, natToWord_zero, List.length_nil, hL2]; omega
  have hCnt : EvaluatesTo (wpBinOp .add .id (.constNat 1)) (natToWord m)
      (natToWord (m + 1)) (60 * (M * M)) := by
    have hOp := evalTo_wpBinOp_le .add (evalTo_id (natToWord m)) (evalTo_constNat 1 _) hM1
      (le_trans (natToWord_length_le_self m) (by omega))
      (by simp only [natToWord_one, List.length_singleton]; omega)
    apply evalTo_weaken (by simpa [evalNatOp] using hOp)
    have hLm := natToWord_length_le_self m
    omega
  have hLoop := evalTo_loop_foldIdx bandIndexBody bandIndexStepF (m + 1)
    (1600 * (M * (M * M))) initW hBodyStep
  rw [hInv (m + 1)] at hLoop
  have hFinalOut : pairWord (natToWord (curF (m + 1))) (natToWord (curR (m + 1))) =
      match bandIndex m with
      | none => pairWord (natToWord 0) (natToWord 0)
      | some r => pairWord (natToWord 1) (natToWord r) := by
    simp only [curF, curR]
    cases hbi : bandIndex m with
    | none => rfl
    | some r =>
        have hbr := (bandIndex_eq_some_iff m r).mp hbi
        have hlt : r < m + 1 := by have := band_ge_add_two r; omega
        simp [hlt]
  have hAll := evalTo_comp (evalTo_comp (evalTo_pair hCnt hInitSt) hLoop)
    (evalTo_comp (evalTo_snd _ _) (evalTo_snd _ _))
  rw [hFinalOut] at hAll
  apply evalTo_weaken hAll
  have hLm := natToWord_length_le_self m
  have hLmp1 := natToWord_length_le_self (m + 1)
  have hL2 : (natToWord 2).length = 2 := by rw [natToWord_pos (by omega)]; simp
  have hInitL : initW.length ≤ 3 * M := by
    simp only [initW, pairWord_length, natToWord_zero, List.length_nil, hL2]; omega
  have hCurBL : (natToWord (curB (m + 1))).length ≤ M := by
    apply le_trans (natToWord_length_le_self _)
    simp only [curB, Nat.succ_ne_zero, ↓reduceIte]; split_ifs <;> omega
  have hResL : (match bandIndex m with
      | none => pairWord (natToWord 0) (natToWord 0)
      | some r => pairWord (natToWord 1) (natToWord r)).length ≤ 2 * M := by
    cases hbi : bandIndex m with
    | none => simp only [pairWord_length, natToWord_zero, List.length_nil]; omega
    | some r =>
        have hbr := (bandIndex_eq_some_iff m r).mp hbi
        have hLr : (natToWord r).length ≤ M :=
          le_trans (natToWord_length_le_self r) (by have := band_ge_add_two r; omega)
        simp only [pairWord_length, natToWord_one, List.length_singleton]; omega
  simp only [pairWord_length]
  have hM4 : M ^ 4 = M * (M * (M * M)) := by ring
  rw [hM4]
  have hLoopLe : (m + 1) * (1600 * (M * (M * M)) + 1) ≤ 1601 * (M * (M * (M * M))) := by
    calc (m + 1) * (1600 * (M * (M * M)) + 1)
        ≤ M * (1601 * (M * (M * M))) := Nat.mul_le_mul (by omega) (by omega)
      _ = 1601 * (M * (M * (M * M))) := by ring
  omega

/-- Alternating diagonal language at parity `p ∈ {0, 1}`: active only on unary strings
`1^{band r}` with `r % 2 = p`, where it diagonalizes `decodeWordProg (Nat.unpair (r / 2)).1`
at fuel `2 ^ |x|`. -/
def diagLang (parity : Nat) (x : Word) : Bool :=
  if x.all (· == true) then
    match bandIndex x.length with
    | none => false
    | some r =>
        if r % 2 = parity then
          let e := (Nat.unpair (r / 2)).1
          match (decodeWordProg e).runBool x (2 ^ x.length) with
          | some true => false
          | some false => true
          | none => false
        else false
  else false

/-- Even-band `E \ P` diagonal language (`r % 2 = 0`). -/
def diagA : Lang := diagLang 0

/-- Odd-band `E \ P` diagonal language (`r % 2 = 1`). -/
def diagB : Lang := diagLang 1

/-- Explicit `WordProg` computing `[diagLang parity x]` in `2 ^ (24 * (|x| + 1))` steps. -/
def diagProg (parity : Nat) : WordProg :=
  let getBI : WordProg := .comp .lenBin bandIndexProg
  let getFound : WordProg := .comp getBI .fst
  let getR : WordProg := .comp getBI .snd
  let okBand : WordProg :=
    .comp (.pair .allTrue
      (.comp (.pair getFound
        (wpBinOp .eq (wpBinOp .mod getR (.constNat 2)) (.constNat parity))) .boolAnd))
      .boolAnd
  let getE : WordProg := wpUnOp .natUnpair1 (wpBinOp .div getR (.constNat 2))
  let getT : WordProg := .comp .lenBin pow2Prog
  let runSim : WordProg := .comp (wpPair3 getE getT .id) .sim
  let getAns : WordProg := .comp (.pair runSim (.constNat 1)) .getBit
  let extractAns : WordProg := .cond runSim (.comp getAns .boolNot) .constFalse
  .cond okBand extractAns .constFalse

/-- Exact evaluation and `2 ^ (24 * (|x| + 1))` exponential step bound for `diagProg parity`. -/
theorem diagProg_spec (parity : Nat) (hpar : parity ≤ 1) (x : Word) :
    EvaluatesTo (diagProg parity) x [diagLang parity x] (2 ^ (24 * (x.length + 1))) := by
  set n := x.length
  set M := n + 3
  have hM1 : 1 ≤ M := by omega
  have hMsq : M ≤ M * M := Nat.le_mul_self M
  have hM3 : M * M ≤ M ^ 3 := by
    have : M ^ 3 = M * (M * M) := by ring
    have := Nat.le_mul_of_pos_left (M * M) (by omega : 0 < M)
    omega
  have hM4 : M ^ 3 ≤ M ^ 4 := by
    have : M ^ 4 = M * M ^ 3 := by ring
    have := Nat.le_mul_of_pos_left (M ^ 3) (by omega : 0 < M)
    omega
  set biOut := match bandIndex n with
    | none => pairWord (natToWord 0) (natToWord 0)
    | some r => pairWord (natToWord 1) (natToWord r)
  set fVal := match bandIndex n with | none => 0 | some _ => 1
  set rVal := match bandIndex n with | none => 0 | some r => r
  have hbiEq : biOut = pairWord (natToWord fVal) (natToWord rVal) := by
    simp only [biOut, fVal, rVal]; cases bandIndex n <;> rfl
  have hfValLe : fVal ≤ 1 := by simp only [fVal]; cases bandIndex n <;> simp
  have hrValLe : rVal ≤ n := by
    simp only [rVal]
    cases hbi : bandIndex n with
    | none => simp
    | some r =>
        have hbr := (bandIndex_eq_some_iff n r).mp hbi
        have hge := band_ge_add_two r; simp; omega
  have hLf : (natToWord fVal).length ≤ 1 := le_trans (natToWord_length_le_self _) hfValLe
  have hLr : (natToWord rVal).length ≤ M := le_trans (natToWord_length_le_self _) (by omega)
  have hLbi : biOut.length ≤ 2 * M := by
    rw [hbiEq]; simp only [pairWord_length]; omega
  have hL2 : (natToWord 2).length = 2 := by rw [natToWord_pos (by omega)]; simp
  have hLpar : (natToWord parity).length ≤ 1 := le_trans (natToWord_length_le_self _) hpar
  let getBI : WordProg := .comp .lenBin bandIndexProg
  let getFound : WordProg := .comp getBI .fst
  let getR : WordProg := .comp getBI .snd
  let modR : WordProg := wpBinOp .mod getR (.constNat 2)
  let eqPar : WordProg := wpBinOp .eq modR (.constNat parity)
  let innerAnd : WordProg := .comp (.pair getFound eqPar) .boolAnd
  let okBand : WordProg := .comp (.pair .allTrue innerAnd) .boolAnd
  let divR : WordProg := wpBinOp .div getR (.constNat 2)
  let getE : WordProg := wpUnOp .natUnpair1 divR
  let getT : WordProg := .comp .lenBin pow2Prog
  let pair3P : WordProg := wpPair3 getE getT .id
  let runSim : WordProg := .comp pair3P .sim
  let getAns : WordProg := .comp (.pair runSim (.constNat 1)) .getBit
  let extractAns : WordProg := .cond runSim (.comp getAns .boolNot) .constFalse
  have hGetBI : EvaluatesTo getBI x biOut (2010 * M ^ 4) := by
    have h1 := evalTo_comp (evalTo_lenBin x) (bandIndexProg_spec n)
    have hMeq : (n + 3) ^ 4 = M ^ 4 := rfl
    apply evalTo_weaken h1; rw [hMeq]; omega
  have hGetFound : EvaluatesTo getFound x (natToWord fVal) (2020 * M ^ 4) := by
    have h1 := evalTo_comp (by rwa [hbiEq] at hGetBI) (evalTo_fst (natToWord fVal) (natToWord rVal))
    apply evalTo_weaken h1; simp only [pairWord_length]; omega
  have hGetR : EvaluatesTo getR x (natToWord rVal) (2020 * M ^ 4) := by
    have h1 := evalTo_comp (by rwa [hbiEq] at hGetBI) (evalTo_snd (natToWord fVal) (natToWord rVal))
    apply evalTo_weaken h1; simp only [pairWord_length]; omega
  have hMod : EvaluatesTo modR x (natToWord (rVal % 2)) (2100 * M ^ 4) := by
    have hOp := evalTo_wpBinOp_le .mod hGetR (evalTo_constNat 2 x) hM1 hLr (by omega)
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have hLmod : (natToWord (rVal % 2)).length ≤ 1 :=
    le_trans (natToWord_length_le_self _) (by omega)
  have hEqPar : EvaluatesTo eqPar x
      (natToWord (if rVal % 2 = parity then 1 else 0)) (2200 * M ^ 4) := by
    have hOp := evalTo_wpBinOp_le .eq hMod (evalTo_constNat parity x) hM1 (by omega) (by omega)
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  set condPar := if rVal % 2 = parity then 1 else 0
  have hLcp : (natToWord condPar).length ≤ 1 := by
    simp only [condPar]; split_ifs <;> simp [natToWord_one, natToWord_zero]
  set okBool := x.all (· == true) && ((natToWord fVal).headD false &&
    (natToWord condPar).headD false)
  have hInnerAnd : EvaluatesTo innerAnd x
      [(natToWord fVal).headD false && (natToWord condPar).headD false] (4300 * M ^ 4) := by
    have h1 := evalTo_comp (evalTo_pair hGetFound hEqPar) (evalTo_boolAnd _ _)
    apply evalTo_weaken h1; simp only [pairWord_length]; omega
  have hOkBand : EvaluatesTo okBand x [okBool] (4400 * M ^ 4) := by
    have h1 := evalTo_comp (evalTo_pair (evalTo_allTrue x) hInnerAnd) (evalTo_boolAnd _ _)
    apply evalTo_weaken (by simpa [okBool] using h1)
    omega
  have hPowBig : 14000 * M ^ 4 + 4 * ((n + 2) * (2 ^ n + 1)) ≤ 2 ^ (24 * (n + 1)) := by
    have hM2p : M ≤ 2 ^ (2 * (n + 1)) := by
      have h1 : n + 3 ≤ 2 ^ (n + 2) := by have := lt_two_pow_self (n + 2); omega
      exact le_trans h1 (Nat.pow_le_pow_right (by omega) (by omega))
    have hM4p : M ^ 4 ≤ 2 ^ (8 * (n + 1)) := by
      calc M ^ 4 ≤ (2 ^ (2 * (n + 1))) ^ 4 := Nat.pow_le_pow_left hM2p 4
        _ = 2 ^ (2 * (n + 1) * 4) := (Nat.pow_mul 2 _ 4).symm
        _ = 2 ^ (8 * (n + 1)) := by congr 1; ring
    have h14k : 14000 ≤ 2 ^ 14 := by decide
    have hTerm1 : 14000 * M ^ 4 ≤ 2 ^ (22 * (n + 1)) := by
      calc 14000 * M ^ 4
          ≤ 2 ^ 14 * 2 ^ (8 * (n + 1)) := Nat.mul_le_mul h14k hM4p
        _ = 2 ^ (14 + 8 * (n + 1)) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2 ^ (22 * (n + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4n : 4 * (n + 2) ≤ 2 ^ (n + 4) := by
      have h1 : n + 2 ≤ 2 ^ (n + 2) := Nat.le_of_lt (lt_two_pow_self (n + 2))
      calc 4 * (n + 2) ≤ 2 ^ 2 * 2 ^ (n + 2) := Nat.mul_le_mul_left 4 h1
        _ = 2 ^ (2 + (n + 2)) := (Nat.pow_add 2 2 (n + 2)).symm
        _ = 2 ^ (n + 4) := by congr 1; omega
    have h2np1 : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega
    have hTerm2 : 4 * ((n + 2) * (2 ^ n + 1)) ≤ 2 ^ (22 * (n + 1)) := by
      calc 4 * ((n + 2) * (2 ^ n + 1))
          = 4 * (n + 2) * (2 ^ n + 1) := by ring
        _ ≤ 2 ^ (n + 4) * 2 ^ (n + 1) := Nat.mul_le_mul h4n h2np1
        _ = 2 ^ (n + 4 + (n + 1)) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2 ^ (22 * (n + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    have hSum : 2 ^ (22 * (n + 1)) + 2 ^ (22 * (n + 1)) ≤ 2 ^ (24 * (n + 1)) := by
      have h1 : 2 ^ (22 * (n + 1)) + 2 ^ (22 * (n + 1)) = 2 ^ (22 * (n + 1) + 1) := by
        rw [Nat.pow_succ]; omega
      rw [h1]; exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  by_cases hOk : okBool = true
  · have hAll : x.all (· == true) = true := by
      cases ha : x.all (· == true) with
      | false => dsimp only [okBool] at hOk; rw [ha] at hOk; cases hOk
      | true => rfl
    have hBiSome : ∃ r, bandIndex n = some r ∧ r % 2 = parity := by
      cases hbi : bandIndex n with
      | none => simp [okBool, fVal, hbi, natToWord_zero] at hOk
      | some r =>
          refine ⟨r, rfl, ?_⟩
          by_contra hne
          simp [okBool, fVal, rVal, condPar, hbi, hne, natToWord_zero] at hOk
    obtain ⟨r, hbi, hparEq⟩ := hBiSome
    have hrValEq : rVal = r := by simp [rVal, hbi]
    set e := (Nat.unpair (r / 2)).1
    have heLe : e ≤ n := le_trans (Nat.unpair_left_le _) (by omega)
    have hLeLen : (natToWord e).length ≤ M := le_trans (natToWord_length_le_self _) (by omega)
    have hDiv : EvaluatesTo divR x (natToWord (r / 2)) (2100 * M ^ 4) := by
      have hOp := evalTo_wpBinOp_le .div hGetR (evalTo_constNat 2 x) hM1 hLr (by omega)
      apply evalTo_weaken (by simpa [evalNatOp, hrValEq] using hOp); omega
    have hGetE : EvaluatesTo getE x (natToWord e) (2200 * M ^ 4) := by
      have hLdiv : (natToWord (r / 2)).length ≤ M :=
        le_trans (natToWord_length_le_self _) (by omega)
      have hOp := evalTo_wpUnOp_le .natUnpair1 hDiv hM1 hLdiv
      apply evalTo_weaken (by simpa [evalNatOp, e] using hOp); omega
    have hGetT : EvaluatesTo getT x (natToWord (2 ^ n)) (60 * M ^ 3) := by
      have h1 := evalTo_comp (evalTo_lenBin x) (pow2Prog_spec n)
      have h2 : (n + 2) ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left (by omega) 3
      apply evalTo_weaken h1; omega
    have hLtLen : (natToWord (2 ^ n)).length ≤ M :=
      le_trans (natToWord_length_le_of_lt_two_pow (n + 1) (2 ^ n)
        (Nat.pow_lt_pow_right (by omega) (by omega))) (by omega)
    have hPair3 : EvaluatesTo pair3P x (pairWord (natToWord e) (pairWord (natToWord (2 ^ n)) x))
        (2400 * M ^ 4) := by
      have h1 := evalTo_pair hGetE (evalTo_pair hGetT (evalTo_id x))
      apply evalTo_weaken h1; simp only [pairWord_length]; omega
    set simOut := match (decodeWordProg e).runBool x (2 ^ n) with
      | none => [false] | some b => [true, b]
    have hRunSim : EvaluatesTo runSim x simOut (2400 * M ^ 4 + (n + 2) * (2 ^ n + 1) + 4) := by
      have h1 := evalTo_comp hPair3 (evalTo_sim e (2 ^ n) x)
      apply evalTo_weaken h1
      have hMul : (e + 1) * (2 ^ n + 1) ≤ (n + 1) * (2 ^ n + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hAdd : (n + 1) * (2 ^ n + 1) + n ≤ (n + 2) * (2 ^ n + 1) := by
        have : (n + 2) * (2 ^ n + 1) = (n + 1) * (2 ^ n + 1) + (2 ^ n + 1) := by ring
        have := lt_two_pow_self n; omega
      omega
    have hSimLen : simOut.length ≤ 2 := by
      simp only [simOut]; cases (decodeWordProg e).runBool x (2 ^ n) <;> simp
    have hDiagVal : diagLang parity x = match (decodeWordProg e).runBool x (2 ^ n) with
        | some true => false | some false => true | none => false := by
      conv_lhs => unfold diagLang
      rw [hAll, hbi]
      simp [hparEq, e, n]
    have hExtract : EvaluatesTo extractAns x [diagLang parity x]
        (5000 * M ^ 4 + 3 * ((n + 2) * (2 ^ n + 1))) := by
      rw [hDiagVal]
      cases hRun : (decodeWordProg e).runBool x (2 ^ n) with
      | none =>
          have hhd : simOut.headD false = false := by simp [simOut, hRun]
          exact evalTo_weaken (evalTo_cond_false _ _ hRunSim hhd (evalTo_constFalse x)) (by omega)
      | some b =>
          have hSimEq : simOut = [true, b] := by simp [simOut, hRun]
          have hhd : simOut.headD false = true := by simp [hSimEq]
          have hGetAns := evalTo_comp (evalTo_pair hRunSim (evalTo_constNat 1 x))
            (evalTo_getBit simOut 1)
          have hBit : simOut.getD 1 false = b := by simp [hSimEq]
          rw [hBit] at hGetAns
          have hNot := evalTo_comp hGetAns (evalTo_boolNot [b])
          have hCond := evalTo_cond_true (.comp getAns .boolNot) .constFalse hRunSim hhd hNot
          have hMatch : (match some b with
            | some true => false | some false => true | none => false) = !b := by
            cases b <;> rfl
          rw [hMatch]
          apply evalTo_weaken hCond
          simp only [pairWord_length, natToWord_one, hSimEq, List.length_cons, List.length_nil]
          have hPos : 1 ≤ (n + 2) * (2 ^ n + 1) :=
            Nat.mul_pos (by omega) (Nat.succ_pos _)
          omega
    exact evalTo_weaken (evalTo_cond_true _ _ hOkBand (by simp [hOk]) hExtract) (by omega)
  · have hOkF : okBool = false := Bool.eq_false_iff.mpr hOk
    have hDiagF : diagLang parity x = false := by
      unfold diagLang
      by_cases hAll : x.all (· == true) = true
      · rw [hAll]; simp only [↓reduceIte]
        cases hbi : bandIndex x.length with
        | none => rfl
        | some r =>
            by_cases hpe : r % 2 = parity
            · exfalso
              have h1 : okBool = true := by
                dsimp only [okBool, fVal, rVal, condPar]
                rw [hAll]
                simp [n, hbi, hpe, natToWord_one]
              rw [h1] at hOkF; cases hOkF
            · simp [hpe]
      · have hAllF : x.all (· == true) = false := Bool.eq_false_iff.mpr hAll
        rw [hAllF]; rfl
    rw [hDiagF]
    exact evalTo_weaken (evalTo_cond_false _ _ hOkBand (by simp [hOkF]) (evalTo_constFalse x))
      (by omega)

/-- Both alternating diagonal languages `diagLang parity` (`parity ≤ 1`) lie in `InE`. -/
theorem diagLang_inE (parity : Nat) (hpar : parity ≤ 1) : InE (diagLang parity) :=
  ⟨diagProg parity, 24, fun x => evalTo_runBool (diagProg_spec parity hpar x)⟩

/-- `diagA ∈ E`. -/
theorem diagA_inE : InE diagA := diagLang_inE 0 (by omega)

/-- `diagB ∈ E`. -/
theorem diagB_inE : InE diagB := diagLang_inE 1 (by omega)

/-- Converts any `2 ^ (c * (|q| + 1))` evaluator into a polynomial-time short-query solver
for `|q| < Nat.log2 |x|`. -/
theorem short_solver_of_evalTo_exp {L : Lang} {P : WordProg} {c : Nat}
    (hSpec : ∀ q : Word, EvaluatesTo P q [L q] (2 ^ (c * (q.length + 1)))) :
    ∃ (P' : WordProg) (bS : PolyBound),
      ∀ (x q : Word), q.length < Nat.log2 x.length →
        ∃ s, s ≤ bS.eval x.length ∧ evalWordProg P' q s = some ([L q], s) := by
  refine ⟨P, PolyBound.mk (2 ^ c) c, fun x q hlt => ?_⟩
  obtain ⟨s, hs, hE⟩ := hSpec q
  have hBound := two_pow_linear_log_le_poly c x.length q.length (Nat.le_of_lt hlt)
  exact ⟨s, le_trans hs hBound, hE⟩

/-- Diagonalization: `diagLang parity ∉ P` for `parity ∈ {0, 1}`. -/
theorem diagLang_not_inP (parity : Nat) (hpar : parity ≤ 1) : ¬InP (diagLang parity) := by
  rintro ⟨P, b, hP⟩
  obtain ⟨N, hN⟩ := polyBound_eventually_le_two_pow b
  let e := encodeWordProg P
  let m := Nat.pair e N
  let r := 2 * m + parity
  let x := List.replicate (band r) true
  have hxLen : x.length = band r := List.length_replicate
  have hxAll : x.all (· == true) = true := by
    simp [x]
  have hbi : bandIndex x.length = some r := (bandIndex_eq_some_iff x.length r).mpr hxLen.symm
  have hrMod : r % 2 = parity := by omega
  have hrDiv : r / 2 = m := by omega
  have heRec : (Nat.unpair (r / 2)).1 = e := by
    rw [hrDiv]; exact congrArg Prod.fst (Nat.unpair_pair e N)
  have hNle : N ≤ x.length := by
    have h1 : N ≤ m := Nat.right_le_pair e N
    have h2 : r + 2 ≤ band r := band_ge_add_two r
    omega
  have hFuel : b.eval x.length ≤ 2 ^ x.length := hN x.length hNle
  have hRun : (decodeWordProg e).runBool x (2 ^ x.length) = some (diagLang parity x) := by
    rw [decodeWordProg_encodeWordProg]
    exact WordProg.runBool_mono (hP x) hFuel
  have hDiag : diagLang parity x =
      match (decodeWordProg e).runBool x (2 ^ x.length) with
      | some true => false | some false => true | none => false := by
    conv_lhs => unfold diagLang
    rw [hxAll, hbi]
    simp [hrMod, heRec]
  rw [hRun] at hDiag
  cases hV : diagLang parity x <;> simp [hV] at hDiag

/-- `diagA ∉ P`. -/
theorem diagA_not_inP : ¬InP diagA := diagLang_not_inP 0 (by omega)

/-- `diagB ∉ P`. -/
theorem diagB_not_inP : ¬InP diagB := diagLang_not_inP 1 (by omega)

/-- Universal polynomial-time window scanner: given a length-mask program `PmaskA` (returning
`[maskA m]` from `natToWord m`) and polynomial horizon `p`, scans `j ∈ [Nat.log2 |x|, p(|x|)]`
and returns `[true]` iff some length in the window satisfies `maskA j = true`. -/
def windowSwitcherProg (PmaskA : WordProg) (p : PolyBound) : WordProg :=
  let getLo : WordProg := wpUnOp .log2 .lenBin
  let getHi : WordProg := .comp .lenBin (polyEvalProg p)
  let initSt : WordProg := .pair getLo .constFalse
  let cnt : WordProg := wpBinOp .add getHi (.constNat 1)
  let getI : WordProg := .fst
  let stLo : WordProg := .comp .snd .fst
  let stFound : WordProg := .comp .snd .snd
  let inWin : WordProg := wpBinOp .le stLo getI
  let curHit : WordProg := .cond inWin (.comp getI PmaskA) .constFalse
  let nextFound : WordProg := .comp (.pair stFound curHit) .boolOr
  let body : WordProg := .pair stLo nextFound
  .comp (.comp (.pair cnt initSt) (.loop body)) .snd

/-- Pure step function for `windowSwitcherProg`. -/
private def windowSwitcherStepF (maskA : Nat → Bool) : Nat → Word → Word := fun j s =>
  let p := unpairWord s
  let lo := wordToNat p.1
  let fnd := p.2.headD false
  pairWord p.1 [fnd || (if lo ≤ j then maskA j else false)]

/-- Universal switcher theorem: any `PolyBound`-time length-mask `maskA` that is separated from
`maskB` by `2 ^ (a * a) ≤ b` yields a polynomial-time switcher for `minimalPairT_of_gap_and_short_solvers`. -/
theorem windowSwitcher_of_polyMask {A B : Lang} {maskA maskB : Nat → Bool}
    (PmaskA : WordProg) (bMask : PolyBound)
    (hMaskSpec : ∀ m : Nat, EvaluatesTo PmaskA (natToWord m) [maskA m] (bMask.eval m))
    (hMaskGap : ∀ a b : Nat, maskA a = true → maskB b = true →
      a ≠ b ∧ (a < b → 2 ^ (a * a) ≤ b) ∧ (b < a → 2 ^ (b * b) ≤ a))
    (hSuppA : ∀ q : Word, maskA q.length = false → A q = false)
    (hSuppB : ∀ q : Word, maskB q.length = false → B q = false) :
    ∀ p : PolyBound, ∃ (S : WordProg) (bS : PolyBound) (N₀ : Nat),
      ∀ x : Word, N₀ ≤ x.length →
        ∃ (choice : Bool) (c : Nat),
          c ≤ bS.eval x.length ∧
          evalWordProg S x c = some ([choice], c) ∧
          (choice = false → ∀ q : Word, Nat.log2 x.length ≤ q.length →
            q.length ≤ p.eval x.length → A q = false) ∧
          (choice = true → ∀ q : Word, Nat.log2 x.length ≤ q.length →
            q.length ≤ p.eval x.length → B q = false) := by
  intro p
  obtain ⟨bpEval, hbpEval⟩ := polyEvalProg_spec p
  let U : PolyBound := PolyBound.add (PolyBound.add p (PolyBound.mk 1 1)) (PolyBound.const 4)
  let bStep : PolyBound := PolyBound.add (PolyBound.comp bMask U)
    (PolyBound.mul (PolyBound.const 150) (PolyBound.mul U U))
  let bS : PolyBound := PolyBound.add bpEval
    (PolyBound.add (PolyBound.mul U (PolyBound.add bStep (PolyBound.const 4)))
      (PolyBound.mul (PolyBound.const 200) (PolyBound.mul U U)))
  refine ⟨windowSwitcherProg PmaskA p, bS, 2 ^ (p.coeff + 2 * p.deg + 4), fun x hxN => ?_⟩
  set n := x.length
  set lo := Nat.log2 n
  set hi := p.eval n
  set Uv := U.eval n
  have hUadd1 := PolyBound.eval_add_le p (PolyBound.mk 1 1) n
  have hUadd2 := PolyBound.eval_add_le (PolyBound.add p (PolyBound.mk 1 1)) (PolyBound.const 4) n
  simp only [PolyBound.eval_mk_one, PolyBound.eval_const] at hUadd1 hUadd2
  have hUv : hi + n + 5 ≤ Uv := by simp only [Uv, U, hi]; omega
  have hUv1 : 1 ≤ Uv := by omega
  have hUvSq : Uv ≤ Uv * Uv := Nat.le_mul_self Uv
  have hLoLe : lo ≤ n := Nat.log2_le_self n
  have hLlo : (natToWord lo).length ≤ Uv := le_trans (natToWord_length_le_self _) (by omega)
  have hLhi : (natToWord hi).length ≤ Uv := le_trans (natToWord_length_le_self _) (by omega)
  have hLn : (natToWord n).length ≤ Uv := le_trans (natToWord_length_le_self _) (by omega)
  -- Fold invariant
  let anyHit : Nat → Bool := fun k => (List.range k).any fun j => decide (lo ≤ j) && maskA j
  have hFold : ∀ k : Nat,
      foldIdx (windowSwitcherStepF maskA) 0 k (pairWord (natToWord lo) [false]) =
        pairWord (natToWord lo) [anyHit k] := by
    intro k
    induction k with
    | zero => simp [foldIdx, anyHit]
    | succ k ih =>
        rw [foldIdx_succ_right, ih]
        simp only [Nat.zero_add, windowSwitcherStepF, unpairWord_pairWord, wordToNat_natToWord,
          List.headD_cons, anyHit, List.range_succ, List.any_append, List.any_cons, List.any_nil,
          Bool.or_false]
        by_cases hle : lo ≤ k <;> simp [hle]
  -- Single body step
  let getI : WordProg := .fst
  let stLo : WordProg := .comp .snd .fst
  let stFound : WordProg := .comp .snd .snd
  let inWin : WordProg := wpBinOp .le stLo getI
  let curHit : WordProg := .cond inWin (.comp getI PmaskA) .constFalse
  let nextFound : WordProg := .comp (.pair stFound curHit) .boolOr
  let body : WordProg := .pair stLo nextFound
  have hStepEv : ∀ (j : Nat) (s : Word), j < hi + 1 →
      s = foldIdx (windowSwitcherStepF maskA) 0 j (pairWord (natToWord lo) [false]) →
      EvaluatesTo body (pairWord (natToWord j) s) (windowSwitcherStepF maskA j s)
        (bStep.eval n) := by
    intro j s hj hs
    rw [hs, hFold j]
    set fnd := anyHit j
    set stW := pairWord (natToWord lo) [fnd]
    set inp := pairWord (natToWord j) stW
    have hLj : (natToWord j).length ≤ Uv := le_trans (natToWord_length_le_self _) (by omega)
    have hGetI : EvaluatesTo getI inp (natToWord j) (8 * Uv) :=
      evalTo_weaken (evalTo_fst _ _)
        (by simp only [stW, pairWord_length, List.length_singleton]; omega)
    have hStLo : EvaluatesTo stLo inp (natToWord lo) (15 * Uv) :=
      evalTo_weaken (evalTo_comp (evalTo_snd _ _) (evalTo_fst _ _))
        (by simp only [stW, pairWord_length, List.length_singleton]; omega)
    have hStFnd : EvaluatesTo stFound inp [fnd] (15 * Uv) :=
      evalTo_weaken (evalTo_comp (evalTo_snd _ _) (evalTo_snd _ _))
        (by simp only [stW, pairWord_length, List.length_singleton]; omega)
    have hInWin : EvaluatesTo inWin inp (natToWord (if lo ≤ j then 1 else 0)) (70 * (Uv * Uv)) := by
      have hOp := evalTo_wpBinOp_le .le hStLo hGetI hUv1 hLlo hLj
      apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
    have hBMj : bMask.eval j ≤ (PolyBound.comp bMask U).eval n :=
      le_trans (bMask.eval_mono (by omega : j ≤ Uv)) (PolyBound.eval_comp_le bMask U n)
    have hCur : EvaluatesTo curHit inp [if lo ≤ j then maskA j else false]
        ((PolyBound.comp bMask U).eval n + 85 * (Uv * Uv)) := by
      by_cases hle : lo ≤ j
      · simp only [hle, ↓reduceIte]
        have hPm := evalTo_comp hGetI (hMaskSpec j)
        exact evalTo_weaken (evalTo_cond_true _ _ hInWin (by simp [hle]) hPm) (by omega)
      · simp only [hle, ↓reduceIte]
        exact evalTo_weaken (evalTo_cond_false _ _ hInWin (by simp [hle]) (evalTo_constFalse inp))
          (by omega)
    have hNext : EvaluatesTo nextFound inp [fnd || (if lo ≤ j then maskA j else false)]
        ((PolyBound.comp bMask U).eval n + 115 * (Uv * Uv)) := by
      have h1 := evalTo_comp (evalTo_pair hStFnd hCur) (evalTo_boolOr _ _)
      apply evalTo_weaken h1; simp only [pairWord_length, List.length_singleton]; omega
    have hB := evalTo_pair hStLo hNext
    apply evalTo_weaken (by simpa [body, windowSwitcherStepF, stW] using hB)
    have hbAdd := PolyBound.eval_add_le (PolyBound.comp bMask U)
      (PolyBound.mul (PolyBound.const 150) (PolyBound.mul U U)) n
    have hbMul : (PolyBound.mul (PolyBound.const 150) (PolyBound.mul U U)).eval n =
        150 * (Uv * Uv) := by
      simp [PolyBound.eval_mul, PolyBound.eval_const, Uv]
    simp only [bStep] at hbAdd ⊢
    omega
  -- Outer assembly
  have hGetLo : EvaluatesTo (wpUnOp .log2 .lenBin) x (natToWord lo) (40 * (Uv * Uv)) := by
    have hOp := evalTo_wpUnOp_le .log2 (evalTo_lenBin x) hUv1 hLn
    apply evalTo_weaken (by simpa [evalNatOp, lo, n] using hOp); omega
  have hGetHi : EvaluatesTo (.comp .lenBin (polyEvalProg p)) x (natToWord hi)
      (bpEval.eval n + 2 * Uv) := by
    obtain ⟨cE, hcE, hEE⟩ := hbpEval n
    exact evalTo_weaken (evalTo_comp (evalTo_lenBin x) ⟨cE, hcE, hEE⟩) (by omega)
  have hInitSt : EvaluatesTo (.pair (wpUnOp .log2 .lenBin) .constFalse) x
      (pairWord (natToWord lo) [false]) (50 * (Uv * Uv)) := by
    apply evalTo_weaken (evalTo_pair hGetLo (evalTo_constFalse x))
    simp only [pairWord_length, List.length_singleton]; omega
  have hCnt : EvaluatesTo (wpBinOp .add (.comp .lenBin (polyEvalProg p)) (.constNat 1)) x
      (natToWord (hi + 1)) (bpEval.eval n + 50 * (Uv * Uv)) := by
    have hOp := evalTo_wpBinOp_le .add hGetHi (evalTo_constNat 1 x) hUv1 hLhi
      (by simp only [natToWord_one, List.length_singleton]; omega)
    apply evalTo_weaken (by simpa [evalNatOp] using hOp)
    omega
  have hLoop := evalTo_loop_foldIdx body (windowSwitcherStepF maskA) (hi + 1) (bStep.eval n)
    (pairWord (natToWord lo) [false]) hStepEv
  rw [hFold (hi + 1)] at hLoop
  have hAll := evalTo_comp (evalTo_comp (evalTo_pair hCnt hInitSt) hLoop) (evalTo_snd _ _)
  have hFinalEv : EvaluatesTo (windowSwitcherProg PmaskA p) x [anyHit (hi + 1)] (bS.eval n) := by
    apply evalTo_weaken (by simpa [windowSwitcherProg, body, nextFound, curHit, inWin,
      stFound, stLo, getI] using hAll)
    have h1 := PolyBound.eval_add_le bStep (PolyBound.const 4) n
    have h2 := PolyBound.eval_add_le (PolyBound.mul U (PolyBound.add bStep (PolyBound.const 4)))
      (PolyBound.mul (PolyBound.const 200) (PolyBound.mul U U)) n
    have h3 := PolyBound.eval_add_le bpEval
      (PolyBound.add (PolyBound.mul U (PolyBound.add bStep (PolyBound.const 4)))
        (PolyBound.mul (PolyBound.const 200) (PolyBound.mul U U))) n
    have hMul1 : (PolyBound.mul U (PolyBound.add bStep (PolyBound.const 4))).eval n =
        Uv * (PolyBound.add bStep (PolyBound.const 4)).eval n := by
      simp [PolyBound.eval_mul, Uv]
    have hMul2 : (PolyBound.mul (PolyBound.const 200) (PolyBound.mul U U)).eval n =
        200 * (Uv * Uv) := by
      simp [PolyBound.eval_mul, PolyBound.eval_const, Uv]
    have hLoopLe : (hi + 1) * (bStep.eval n + 1) ≤ Uv * (bStep.eval n + 4) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hStepLe : Uv * (bStep.eval n + 4) ≤ Uv * (PolyBound.add bStep (PolyBound.const 4)).eval n :=
      Nat.mul_le_mul_left Uv (by simp only [PolyBound.eval_const] at h1; omega)
    have hLhip1 : (natToWord (hi + 1)).length ≤ Uv := le_trans (natToWord_length_le_self _) (by omega)
    simp only [bS] at h2 h3 ⊢
    omega
  obtain ⟨c, hc, hEc⟩ := hFinalEv
  refine ⟨anyHit (hi + 1), c, hc, hEc, ?_, ?_⟩
  · intro hF q hq1 hq2
    apply hSuppA q
    cases hMq : maskA q.length with
    | false => rfl
    | true =>
        exfalso
        have hMem : q.length ∈ List.range (hi + 1) := List.mem_range.mpr (by omega)
        have hT : anyHit (hi + 1) = true :=
          List.any_eq_true.mpr ⟨q.length, hMem, by simp [lo, hq1, hMq]⟩
        rw [hT] at hF; cases hF
  · intro hT q hq1 hq2
    apply hSuppB q
    cases hMq : maskB q.length with
    | false => rfl
    | true =>
        exfalso
        obtain ⟨a, haMem, haCond⟩ := List.any_eq_true.mp hT
        have haHi : a ≤ hi := Nat.lt_succ_iff.mp (List.mem_range.mp haMem)
        have haLo : lo ≤ a := by
          by_contra hlt; simp [hlt] at haCond
        have haMask : maskA a = true := by
          simpa [haLo] using haCond
        obtain ⟨hne, hAB, hBA⟩ := hMaskGap a q.length haMask hMq
        have hLog : p.coeff + 2 * p.deg + 4 ≤ lo := le_log2_of_two_pow_le hxN
        have hnLt : n < 2 ^ (lo + 1) := lt_two_pow_log2_succ n
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hPow := hAB hlt
          have hnA : n < 2 ^ (a + 1) :=
            lt_of_lt_of_le hnLt (Nat.pow_le_pow_right (by omega) (by omega))
          have hpLt := polyBound_lt_two_pow_sq p (by omega) hnA
          omega
        · have hPow := hBA hgt
          have hnB : n < 2 ^ (q.length + 1) :=
            lt_of_lt_of_le hnLt (Nat.pow_le_pow_right (by omega) (by omega))
          have hpLt := polyBound_lt_two_pow_sq p (by omega) hnB
          omega

/-- Length mask for `diagA`: `true` iff `bandIndex m = some r` with `r % 2 = 0`. -/
def diagMaskA (m : Nat) : Bool :=
  match bandIndex m with | some r => decide (r % 2 = 0) | none => false

/-- Length mask for `diagB`: `true` iff `bandIndex m = some r` with `r % 2 = 1`. -/
def diagMaskB (m : Nat) : Bool :=
  match bandIndex m with | some r => decide (r % 2 = 1) | none => false

/-- Concrete `WordProg` deciding `diagMaskA` from `natToWord m` in `O((m + 3)^4)` steps. -/
def diagMaskAProg : WordProg :=
  let getF : WordProg := .comp bandIndexProg .fst
  let getR : WordProg := .comp bandIndexProg .snd
  .comp (.pair getF (wpBinOp .eq (wpBinOp .mod getR (.constNat 2)) (.constNat 0))) .boolAnd

/-- Polynomial evaluation bound for `diagMaskAProg`. -/
theorem diagMaskAProg_spec (m : Nat) :
    EvaluatesTo diagMaskAProg (natToWord m) [diagMaskA m] ((PolyBound.mk 400000 4).eval m) := by
  set M := m + 3
  have hM1 : 1 ≤ M := by omega
  have hMsq : M ≤ M * M := Nat.le_mul_self M
  have hM3 : M * M ≤ M ^ 3 := by
    have : M ^ 3 = M * (M * M) := by ring
    have := Nat.le_mul_of_pos_left (M * M) (by omega : 0 < M); omega
  have hM4 : M ^ 3 ≤ M ^ 4 := by
    have : M ^ 4 = M * M ^ 3 := by ring
    have := Nat.le_mul_of_pos_left (M ^ 3) (by omega : 0 < M); omega
  set fVal := match bandIndex m with | none => 0 | some _ => 1
  set rVal := match bandIndex m with | none => 0 | some r => r
  have hbiEq : (match bandIndex m with
      | none => pairWord (natToWord 0) (natToWord 0)
      | some r => pairWord (natToWord 1) (natToWord r)) =
      pairWord (natToWord fVal) (natToWord rVal) := by
    simp only [fVal, rVal]; cases bandIndex m <;> rfl
  have hbi : EvaluatesTo bandIndexProg (natToWord m)
      (pairWord (natToWord fVal) (natToWord rVal)) (2000 * M ^ 4) := by
    rw [← hbiEq]; exact bandIndexProg_spec m
  have hfLe : fVal ≤ 1 := by simp only [fVal]; cases bandIndex m <;> simp
  have hrLe : rVal ≤ m := by
    simp only [rVal]
    cases h : bandIndex m with
    | none => simp
    | some r => have := (bandIndex_eq_some_iff m r).mp h; have := band_ge_add_two r; simp; omega
  have hLf : (natToWord fVal).length ≤ 1 := le_trans (natToWord_length_le_self _) hfLe
  have hLr : (natToWord rVal).length ≤ M := le_trans (natToWord_length_le_self _) (by omega)
  have hL2 : (natToWord 2).length = 2 := by rw [natToWord_pos (by omega)]; simp
  let getF : WordProg := .comp bandIndexProg .fst
  let getR : WordProg := .comp bandIndexProg .snd
  let modR : WordProg := wpBinOp .mod getR (.constNat 2)
  let eq0 : WordProg := wpBinOp .eq modR (.constNat 0)
  have hGetF : EvaluatesTo getF (natToWord m) (natToWord fVal) (2010 * M ^ 4) :=
    evalTo_weaken (evalTo_comp hbi (evalTo_fst _ _)) (by simp only [pairWord_length]; omega)
  have hGetR : EvaluatesTo getR (natToWord m) (natToWord rVal) (2010 * M ^ 4) :=
    evalTo_weaken (evalTo_comp hbi (evalTo_snd _ _)) (by simp only [pairWord_length]; omega)
  have hMod : EvaluatesTo modR (natToWord m) (natToWord (rVal % 2)) (2100 * M ^ 4) := by
    have hOp := evalTo_wpBinOp_le .mod hGetR (evalTo_constNat 2 _) hM1 hLr (by omega)
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have hLmod : (natToWord (rVal % 2)).length ≤ 1 :=
    le_trans (natToWord_length_le_self _) (by omega)
  have hEq0 : EvaluatesTo eq0 (natToWord m)
      (natToWord (if rVal % 2 = 0 then 1 else 0)) (2200 * M ^ 4) := by
    have hOp := evalTo_wpBinOp_le .eq hMod (evalTo_constNat 0 _) hM1 (by omega)
      (by simp only [natToWord_zero, List.length_nil]; omega)
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have hAnd := evalTo_comp (evalTo_pair hGetF hEq0) (evalTo_boolAnd _ _)
  have hOutEq : [(natToWord fVal).headD false &&
      (natToWord (if rVal % 2 = 0 then 1 else 0)).headD false] = [diagMaskA m] := by
    cases hbi : bandIndex m with
    | none => simp [diagMaskA, fVal, rVal, hbi, natToWord_zero]
    | some r =>
        by_cases h0 : r % 2 = 0 <;>
          simp [diagMaskA, fVal, rVal, hbi, h0, natToWord_one, natToWord_zero]
  rw [hOutEq] at hAnd
  apply evalTo_weaken hAnd
  have hLeq : (natToWord (if rVal % 2 = 0 then 1 else 0)).length ≤ 1 := by
    split_ifs <;> simp [natToWord_one, natToWord_zero]
  have hM3le : M ≤ 3 * (m + 1) := by omega
  have hM4le : M ^ 4 ≤ 81 * (m + 1) ^ 4 := by
    calc M ^ 4 ≤ (3 * (m + 1)) ^ 4 := Nat.pow_le_pow_left hM3le 4
      _ = 3 ^ 4 * (m + 1) ^ 4 := Nat.mul_pow 3 (m + 1) 4
      _ = 81 * (m + 1) ^ 4 := by norm_num
  simp only [PolyBound.eval, pairWord_length]
  omega

/-- `diagMaskA` and `diagMaskB` satisfy the tower gap separation `2 ^ (a * a) ≤ b`. -/
theorem diagMask_gap (a b : Nat) (ha : diagMaskA a = true) (hb : diagMaskB b = true) :
    a ≠ b ∧ (a < b → 2 ^ (a * a) ≤ b) ∧ (b < a → 2 ^ (b * b) ≤ a) := by
  simp only [diagMaskA, diagMaskB] at ha hb
  cases hia : bandIndex a with
  | none => simp [hia] at ha
  | some ra =>
      cases hib : bandIndex b with
      | none => simp [hib] at hb
      | some rb =>
          simp only [hia, decide_eq_true_eq] at ha
          simp only [hib, decide_eq_true_eq] at hb
          have hba := (bandIndex_eq_some_iff a ra).mp hia
          have hbb := (bandIndex_eq_some_iff b rb).mp hib
          have hrne : ra ≠ rb := by omega
          refine ⟨?_, ?_, ?_⟩
          · intro hab
            rcases Nat.lt_or_gt_of_ne hrne with hlt | hgt
            · have := band_strict_mono hlt; omega
            · have := band_strict_mono hgt; omega
          · intro hlt
            have hrl : ra < rb := by
              by_contra hge
              have hrb : rb < ra := by omega
              have := band_strict_mono hrb; omega
            rw [← hba, ← hbb]; exact band_gap hrl
          · intro hgt
            have hrl : rb < ra := by
              by_contra hge
              have hra : ra < rb := by omega
              have := band_strict_mono hra; omega
            rw [← hba, ← hbb]; exact band_gap hrl

/-- `(diagA, diagB)` satisfies `PolyTimeGap`. -/
theorem diagA_diagB_polyTimeGap : PolyTimeGap diagA diagB := by
  intro a b ⟨x, hxL, hxA⟩ ⟨y, hyL, hyB⟩
  have hma : diagMaskA a = true := by
    rw [← hxL]; unfold diagMaskA; unfold diagA diagLang at hxA
    split_ifs at hxA with hAll
    cases hbi : bandIndex x.length with
    | none => simp [hbi] at hxA
    | some r =>
        simp only [hbi] at hxA ⊢
        split_ifs at hxA with hp
        simp [hp]
  have hmb : diagMaskB b = true := by
    rw [← hyL]; unfold diagMaskB; unfold diagB diagLang at hyB
    split_ifs at hyB with hAll
    cases hbi : bandIndex y.length with
    | none => simp [hbi] at hyB
    | some r =>
        simp only [hbi] at hyB ⊢
        split_ifs at hyB with hp
        simp [hp]
  exact diagMask_gap a b hma hmb

/-- `(diagA, diagB)` is an explicit `≤_T^p`-minimal pair inside `E \ P`. -/
theorem diagA_diagB_isMinimalPairT : IsMinimalPairT diagA diagB := by
  apply minimalPairT_of_gap_and_short_solvers diagA_not_inP diagB_not_inP
    (short_solver_of_evalTo_exp (diagProg_spec 0 (by omega)))
    (short_solver_of_evalTo_exp (diagProg_spec 1 (by omega)))
  exact windowSwitcher_of_polyMask diagMaskAProg (PolyBound.mk 400000 4)
    diagMaskAProg_spec diagMask_gap
    (fun q hq => by
      unfold diagA diagLang; unfold diagMaskA at hq
      split_ifs with hAll
      · cases hbi : bandIndex q.length with
        | none => rfl
        | some r =>
            simp only [hbi, decide_eq_false_iff_not] at hq
            simp [hq]
      · rfl)
    (fun q hq => by
      unfold diagB diagLang; unfold diagMaskB at hq
      split_ifs with hAll
      · cases hbi : bandIndex q.length with
        | none => rfl
        | some r =>
            simp only [hbi, decide_eq_false_iff_not] at hq
            simp [hq]
      · rfl)

/-- **Flagship Theorem 1 (Ambos-Spies 1987 — Unconditional `≤_T^p`-Minimal Pairs in `E \ P`):**
There exist two languages `A, B ∈ E` (`⊆ EXP`) forming a `≤_T^p`-minimal pair (hence also a
`≤_m^p`-minimal pair and `≤_T^p`-incomparable). -/
theorem as87_exists_turing_minimal_pair_in_e :
    ∃ A B : Lang, InE A ∧ InE B ∧ InEXP A ∧ InEXP B ∧
      IsMinimalPairT A B ∧ IsMinimalPairM A B ∧ ¬PolyTuringRed A B ∧ ¬PolyTuringRed B A :=
  ⟨diagA, diagB, diagA_inE, diagB_inE, inE_subset_inEXP diagA_inE, inE_subset_inEXP diagB_inE,
    diagA_diagB_isMinimalPairT, isMinimalPairT_implies_isMinimalPairM diagA_diagB_isMinimalPairT,
    (incomparable_of_minimalPairT diagA_diagB_isMinimalPairT).1,
    (incomparable_of_minimalPairT diagA_diagB_isMinimalPairT).2⟩

/-! ## Section 3: Flagship Theorem 2 — Conditional `≤_T^p`-Minimal Pairs in `NP \ P` -/

/-! ### Part 3A: Concrete Bit-Stream CNF Satisfiability (`satLang ∈ InNP`) -/

/-- Evaluates clause `c` of a `v`-variable CNF incidence bit-matrix `bits` under assignment `w`:
literal `+x_j` sits at bit `c * (2 * v) + 2 * j` and `¬x_j` at `c * (2 * v) + 2 * j + 1`. -/
def cnfClauseSat (bits w : Word) (v c : Nat) : Bool :=
  (List.range v).any fun j =>
    (bits.getD (c * (2 * v) + 2 * j) false && w.getD j false) ||
    (bits.getD (c * (2 * v) + 2 * j + 1) false && !(w.getD j false))

/-- Evaluates a bit-stream CNF formula `x = pairWord (natToWord v) bits` under assignment `w`. -/
def cnfEval (x w : Word) : Bool :=
  let p := unpairWord x
  let v := wordToNat p.1
  let bits := p.2
  if v = 0 ∨ x.length < v then false
  else
    let m := bits.length / (2 * v)
    (List.range m).all fun c => cnfClauseSat bits w v c

/-- Concrete bit-stream CNF satisfiability language (`SAT`): true iff some assignment `w` of
length `≤ |x|` satisfies every clause encoded in `x`. -/
def satLang (x : Word) : Bool :=
  (wordsLtLength (x.length + 1)).any fun w => cnfEval x w

/-- Exact existential characterization of `satLang`. -/
theorem satLang_eq_true_iff (x : Word) :
    satLang x = true ↔ ∃ w : Word, w.length ≤ x.length ∧ cnfEval x w = true := by
  unfold satLang
  rw [List.any_eq_true]
  constructor
  · rintro ⟨w, hwMem, hSat⟩
    -- Extract `w.length ≤ x.length` from membership in `wordsLtLength (x.length + 1)`
    have hLen : ∀ (N : Nat) (u : Word), u ∈ wordsLtLength N → u.length < N := by
      intro N
      induction N with
      | zero => intro u hu; simp [wordsLtLength] at hu
      | succ N ih =>
          intro u hu
          simp only [wordsLtLength, List.mem_append] at hu
          rcases hu with h1 | h2
          · have hEq : ∀ (k : Nat) (z : Word), z ∈ wordsOfLength k → z.length = k := by
              intro k
              induction k with
              | zero => intro z hz; simp [wordsOfLength] at hz; subst hz; rfl
              | succ k ihk =>
                  intro z hz
                  simp only [wordsOfLength, List.mem_append, List.mem_map] at hz
                  rcases hz with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ <;> simp [ihk y hy]
            have := hEq N u h1; omega
          · exact Nat.lt_succ_of_lt (ih u h2)
    exact ⟨w, Nat.lt_succ_iff.mp (hLen _ w hwMem), hSat⟩
  · rintro ⟨w, hwLen, hSat⟩
    exact ⟨w, mem_wordsLtLength (by omega), hSat⟩

/-- Single-step CNF verification loop body scanning `i = c * v + j` across all `(c, j)`. -/
private def satLoopBody : WordProg :=
  let getI : WordProg := .fst
  let stCfg : WordProg := .comp .snd .fst
  let stAcc : WordProg := .comp .snd .snd
  let stBits : WordProg := .comp stCfg wpFst3
  let stW : WordProg := .comp stCfg wpSnd3
  let stV : WordProg := .comp stCfg wpThd3
  let stAll : WordProg := .comp stAcc .fst
  let stCur : WordProg := .comp stAcc .snd
  let curC : WordProg := wpBinOp .div getI stV
  let curJ : WordProg := wpBinOp .mod getI stV
  let twoV : WordProg := wpUnOp .shl1 stV
  let basePos : WordProg := wpBinOp .add (wpBinOp .mul curC twoV) (wpUnOp .shl1 curJ)
  let negPos : WordProg := wpBinOp .add basePos (.constNat 1)
  let pBit : WordProg := .comp (.pair stBits basePos) .getBit
  let nBit : WordProg := .comp (.pair stBits negPos) .getBit
  let wBit : WordProg := .comp (.pair stW curJ) .getBit
  let litSat : WordProg :=
    .comp (.pair (.comp (.pair pBit wBit) .boolAnd)
      (.comp (.pair nBit (.comp wBit .boolNot)) .boolAnd)) .boolOr
  let isJ0 : WordProg := wpBinOp .eq curJ (.constNat 0)
  let isC0 : WordProg := wpBinOp .eq curC (.constNat 0)
  let nextAll : WordProg :=
    .cond isJ0 (.cond isC0 .constTrue (.comp (.pair stAll stCur) .boolAnd)) stAll
  let nextCur : WordProg := .cond isJ0 litSat (.comp (.pair stCur litSat) .boolOr)
  .pair stCfg (.pair nextAll nextCur)

/-- Concrete `WordProg` verifier for `satLang` on `pairWord x w`. -/
def satVerifierProg : WordProg :=
  let getX : WordProg := .fst
  let getW : WordProg := .snd
  let getV : WordProg := wpBinOp .add (.comp getX .fst) (.constNat 0)
  let getBits : WordProg := .comp getX .snd
  let getXLen : WordProg := .comp getX .lenBin
  let vPos : WordProg := wpBinOp .le (.constNat 1) getV
  let vLeX : WordProg := wpBinOp .le getV getXLen
  let vOk : WordProg := .comp (.pair vPos vLeX) .boolAnd
  let twoV : WordProg := wpUnOp .shl1 getV
  let numC : WordProg := wpBinOp .div (.comp getBits .lenBin) twoV
  let totalI : WordProg := wpBinOp .mul numC getV
  let initCfg : WordProg := wpPair3 getBits getW getV
  let initAcc : WordProg := .pair .constTrue .constTrue
  let runLoop : WordProg := .comp (.pair totalI (.pair initCfg initAcc)) (.loop satLoopBody)
  let finAcc : WordProg := .comp runLoop .snd
  let finOk : WordProg := .comp finAcc .boolAnd
  .cond vOk finOk .constFalse

/-- Pure step function for `satLoopBody`. -/
private def satStepF : Nat → Word → Word := fun i s =>
  let p := unpairWord s
  let cfg := p.1
  let acc := p.2
  let c1 := unpairWord cfg
  let bits := c1.1
  let c2 := unpairWord c1.2
  let w := c2.1
  let v := wordToNat c2.2
  let a1 := unpairWord acc
  let allS := a1.1.headD false
  let curS := a1.2.headD false
  let c := i / v
  let j := i % v
  let base := c * (2 * v) + 2 * j
  let lit := (bits.getD base false && w.getD j false) ||
    (bits.getD (base + 1) false && !(w.getD j false))
  let nAll := if j = 0 then (if c = 0 then true else allS && curS) else allS
  let nCur := if j = 0 then lit else curS || lit
  pairWord cfg (pairWord [nAll] [nCur])

/-- Single-step polynomial bound for `satLoopBody`. -/
private theorem satLoopBody_spec (bits w : Word) (v i K : Nat) (allS curS : Bool)
    (hv : 1 ≤ v) (hvK : v ≤ K) (hbK : bits.length ≤ K) (hwK : w.length ≤ K) (hiK : i ≤ K) :
    let cfg := pairWord bits (pairWord w (natToWord v))
    let st := pairWord cfg (pairWord [allS] [curS])
    EvaluatesTo satLoopBody (pairWord (natToWord i) st) (satStepF i st) (5500 * (K * K)) := by
  intro cfg st
  have hK1 : 1 ≤ K := by omega
  have hKsq : K ≤ K * K := Nat.le_mul_self K
  have hLv : (natToWord v).length ≤ K := le_trans (natToWord_length_le_self _) hvK
  have hLi : (natToWord i).length ≤ K := le_trans (natToWord_length_le_self _) hiK
  have hC : i / v ≤ K := le_trans (Nat.div_le_self i v) hiK
  have hJ : i % v ≤ K := le_trans (Nat.mod_le i v) hiK
  have hLc : (natToWord (i / v)).length ≤ K := le_trans (natToWord_length_le_self _) hC
  have hLj : (natToWord (i % v)).length ≤ K := le_trans (natToWord_length_le_self _) hJ
  have hL2v : (natToWord (2 * v)).length ≤ 2 * K := le_trans (natToWord_length_le_self _) (by omega)
  have hL2j : (natToWord (2 * (i % v))).length ≤ 2 * K :=
    le_trans (natToWord_length_le_self _) (by omega)
  have hLmul : (natToWord (i / v * (2 * v))).length ≤ 3 * K := by
    have hlt : i / v * (2 * v) < 2 ^ (3 * K) := by
      have h1 : i / v < 2 ^ K := lt_of_le_of_lt hC (lt_two_pow_self K)
      have h2 : 2 * v < 2 ^ (2 * K) := lt_of_le_of_lt (by omega) (lt_two_pow_self (2 * K))
      have hm := Nat.mul_lt_mul_of_lt_of_lt h1 h2
      rwa [← Nat.pow_add, show K + 2 * K = 3 * K by ring] at hm
    exact natToWord_length_le_of_lt_two_pow _ _ hlt
  set base := i / v * (2 * v) + 2 * (i % v)
  have hLbase : (natToWord base).length ≤ 3 * K + 1 := by
    have hlt : base < 2 ^ (3 * K + 1) := by
      have h1 : i / v * (2 * v) < 2 ^ (3 * K) := by
        have ha : i / v < 2 ^ K := lt_of_le_of_lt hC (lt_two_pow_self K)
        have hb : 2 * v < 2 ^ (2 * K) := lt_of_le_of_lt (by omega) (lt_two_pow_self (2 * K))
        have hm := Nat.mul_lt_mul_of_lt_of_lt ha hb
        rwa [← Nat.pow_add, show K + 2 * K = 3 * K by ring] at hm
      have h2 : 2 * (i % v) < 2 ^ (3 * K) :=
        lt_of_le_of_lt (by omega) (lt_two_pow_self (3 * K))
      rw [Nat.pow_succ]; omega
    exact natToWord_length_le_of_lt_two_pow _ _ hlt
  have hLneg : (natToWord (base + 1)).length ≤ 3 * K + 2 := by
    have hlt : base + 1 < 2 ^ (3 * K + 2) := by
      have h1 : base < 2 ^ (3 * K + 1) := by
        have ha : i / v < 2 ^ K := lt_of_le_of_lt hC (lt_two_pow_self K)
        have hb : 2 * v < 2 ^ (2 * K) := lt_of_le_of_lt (by omega) (lt_two_pow_self (2 * K))
        have hm := Nat.mul_lt_mul_of_lt_of_lt ha hb
        rw [← Nat.pow_add, show K + 2 * K = 3 * K by ring] at hm
        have hc : 2 * (i % v) < 2 ^ (3 * K) := lt_of_le_of_lt (by omega) (lt_two_pow_self (3 * K))
        rw [Nat.pow_succ]; omega
      have h2 : 1 < 2 ^ (3 * K + 1) := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ 3 * K + 1); omega
      rw [Nat.pow_succ]; omega
    exact natToWord_length_le_of_lt_two_pow _ _ hlt
  set inp := pairWord (natToWord i) st
  let getI : WordProg := .fst
  let stCfg : WordProg := .comp .snd .fst
  let stAcc : WordProg := .comp .snd .snd
  let stBits : WordProg := .comp stCfg wpFst3
  let stW : WordProg := .comp stCfg wpSnd3
  let stV : WordProg := .comp stCfg wpThd3
  let stAll : WordProg := .comp stAcc .fst
  let stCur : WordProg := .comp stAcc .snd
  let curC : WordProg := wpBinOp .div getI stV
  let curJ : WordProg := wpBinOp .mod getI stV
  let twoV : WordProg := wpUnOp .shl1 stV
  let mulCV : WordProg := wpBinOp .mul curC twoV
  let twoJ : WordProg := wpUnOp .shl1 curJ
  let basePos : WordProg := wpBinOp .add mulCV twoJ
  let negPos : WordProg := wpBinOp .add basePos (.constNat 1)
  let pBit : WordProg := .comp (.pair stBits basePos) .getBit
  let nBit : WordProg := .comp (.pair stBits negPos) .getBit
  let wBit : WordProg := .comp (.pair stW curJ) .getBit
  let lit1 : WordProg := .comp (.pair pBit wBit) .boolAnd
  let lit2 : WordProg := .comp (.pair nBit (.comp wBit .boolNot)) .boolAnd
  let litSat : WordProg := .comp (.pair lit1 lit2) .boolOr
  let isJ0 : WordProg := wpBinOp .eq curJ (.constNat 0)
  let isC0 : WordProg := wpBinOp .eq curC (.constNat 0)
  let nextAll : WordProg :=
    .cond isJ0 (.cond isC0 .constTrue (.comp (.pair stAll stCur) .boolAnd)) stAll
  let nextCur : WordProg := .cond isJ0 litSat (.comp (.pair stCur litSat) .boolOr)
  have hGetI : EvaluatesTo getI inp (natToWord i) (25 * K) :=
    evalTo_weaken (evalTo_fst _ _) (by simp only [st, cfg, pairWord_length, List.length_singleton]; omega)
  have hStCfg : EvaluatesTo stCfg inp cfg (50 * K) :=
    evalTo_weaken (evalTo_comp (evalTo_snd _ _) (evalTo_fst _ _))
      (by simp only [st, cfg, pairWord_length, List.length_singleton]; omega)
  have hStAcc : EvaluatesTo stAcc inp (pairWord [allS] [curS]) (50 * K) :=
    evalTo_weaken (evalTo_comp (evalTo_snd _ _) (evalTo_snd _ _))
      (by simp only [st, cfg, pairWord_length, List.length_singleton]; omega)
  have hStBits : EvaluatesTo stBits inp bits (65 * K) :=
    evalTo_weaken (evalTo_comp hStCfg (evalTo_fst _ _))
      (by simp only [pairWord_length]; omega)
  have hStW : EvaluatesTo stW inp w (75 * K) :=
    evalTo_weaken (evalTo_comp hStCfg (evalTo_snd3 _ _ _))
      (by simp only [pairWord_length]; omega)
  have hStV : EvaluatesTo stV inp (natToWord v) (75 * K) :=
    evalTo_weaken (evalTo_comp hStCfg (evalTo_thd3 _ _ _))
      (by simp only [pairWord_length]; omega)
  have hStAll : EvaluatesTo stAll inp [allS] (65 * K) :=
    evalTo_weaken (evalTo_comp hStAcc (evalTo_fst _ _))
      (by simp only [pairWord_length, List.length_singleton]; omega)
  have hStCur : EvaluatesTo stCur inp [curS] (65 * K) :=
    evalTo_weaken (evalTo_comp hStAcc (evalTo_snd _ _))
      (by simp only [pairWord_length, List.length_singleton]; omega)
  have hCurC : EvaluatesTo curC inp (natToWord (i / v)) (180 * (K * K)) := by
    have hOp := evalTo_wpBinOp_le .div hGetI hStV hK1 hLi hLv
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have hCurJ : EvaluatesTo curJ inp (natToWord (i % v)) (180 * (K * K)) := by
    have hOp := evalTo_wpBinOp_le .mod hGetI hStV hK1 hLi hLv
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have hTwoV : EvaluatesTo twoV inp (natToWord (2 * v)) (120 * (K * K)) := by
    have hOp := evalTo_wpUnOp_le .shl1 hStV hK1 hLv
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have h2K : 1 ≤ 2 * K := by omega
  have h4K : (2 * K) * (2 * K) = 4 * (K * K) := by ring
  have hMulCV : EvaluatesTo mulCV inp (natToWord (i / v * (2 * v))) (480 * (K * K)) := by
    have hOp := evalTo_wpBinOp_le .mul hCurC hTwoV h2K (by omega) hL2v
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have hTwoJ : EvaluatesTo twoJ inp (natToWord (2 * (i % v))) (220 * (K * K)) := by
    have hOp := evalTo_wpUnOp_le .shl1 hCurJ hK1 hLj
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have h3K : 1 ≤ 3 * K := by omega
  have h9K : (3 * K) * (3 * K) = 9 * (K * K) := by ring
  have hBase : EvaluatesTo basePos inp (natToWord base) (1100 * (K * K)) := by
    have hOp := evalTo_wpBinOp_le .add hMulCV hTwoJ h3K hLmul (by omega)
    apply evalTo_weaken (by simpa [evalNatOp, base] using hOp); omega
  have h4K1 : 1 ≤ 4 * K := by omega
  have h16K : (4 * K) * (4 * K) = 16 * (K * K) := by ring
  have hNeg : EvaluatesTo negPos inp (natToWord (base + 1)) (1850 * (K * K)) := by
    have hOp := evalTo_wpBinOp_le .add hBase (evalTo_constNat 1 inp) h4K1 (by omega)
      (by simp only [natToWord_one, List.length_singleton]; omega)
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have hPBit : EvaluatesTo pBit inp [bits.getD base false] (1200 * (K * K)) :=
    evalTo_weaken (evalTo_comp (evalTo_pair hStBits hBase) (evalTo_getBit bits base))
      (by simp only [pairWord_length]; omega)
  have hNBit : EvaluatesTo nBit inp [bits.getD (base + 1) false] (1950 * (K * K)) :=
    evalTo_weaken (evalTo_comp (evalTo_pair hStBits hNeg) (evalTo_getBit bits (base + 1)))
      (by simp only [pairWord_length]; omega)
  have hWBit : EvaluatesTo wBit inp [w.getD (i % v) false] (300 * (K * K)) :=
    evalTo_weaken (evalTo_comp (evalTo_pair hStW hCurJ) (evalTo_getBit w (i % v)))
      (by simp only [pairWord_length]; omega)
  set litB := (bits.getD base false && w.getD (i % v) false) ||
    (bits.getD (base + 1) false && !(w.getD (i % v) false))
  have hLit1 : EvaluatesTo lit1 inp [bits.getD base false && w.getD (i % v) false]
      (1600 * (K * K)) :=
    evalTo_weaken (evalTo_comp (evalTo_pair hPBit hWBit) (evalTo_boolAnd _ _))
      (by simp only [pairWord_length, List.length_singleton]; omega)
  have hLit2 : EvaluatesTo lit2 inp [bits.getD (base + 1) false && !(w.getD (i % v) false)]
      (2400 * (K * K)) :=
    evalTo_weaken (evalTo_comp (evalTo_pair hNBit (evalTo_comp hWBit (evalTo_boolNot _)))
      (evalTo_boolAnd _ _))
      (by simp only [pairWord_length, List.length_singleton]; omega)
  have hLit : EvaluatesTo litSat inp [litB] (4100 * (K * K)) :=
    evalTo_weaken (evalTo_comp (evalTo_pair hLit1 hLit2) (evalTo_boolOr _ _))
      (by simp only [pairWord_length, List.length_singleton]; omega)
  have hIsJ0 : EvaluatesTo isJ0 inp (natToWord (if i % v = 0 then 1 else 0)) (250 * (K * K)) := by
    have hOp := evalTo_wpBinOp_le .eq hCurJ (evalTo_constNat 0 inp) hK1 hLj
      (by simp only [natToWord_zero, List.length_nil]; omega)
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have hIsC0 : EvaluatesTo isC0 inp (natToWord (if i / v = 0 then 1 else 0)) (250 * (K * K)) := by
    have hOp := evalTo_wpBinOp_le .eq hCurC (evalTo_constNat 0 inp) hK1 hLc
      (by simp only [natToWord_zero, List.length_nil]; omega)
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  set nAll := if i % v = 0 then (if i / v = 0 then true else allS && curS) else allS
  set nCur := if i % v = 0 then litB else curS || litB
  have hNextAll : EvaluatesTo nextAll inp [nAll] (700 * (K * K)) := by
    by_cases hj0 : i % v = 0
    · have hInner : EvaluatesTo (.cond isC0 .constTrue (.comp (.pair stAll stCur) .boolAnd)) inp
          [if i / v = 0 then true else allS && curS] (400 * (K * K)) := by
        by_cases hc0 : i / v = 0
        · simp only [hc0, ↓reduceIte]
          exact evalTo_weaken (evalTo_cond_true _ _ hIsC0 (by simp [hc0]) (evalTo_constTrue inp))
            (by omega)
        · simp only [hc0, ↓reduceIte]
          have hAnd := evalTo_comp (evalTo_pair hStAll hStCur) (evalTo_boolAnd _ _)
          exact evalTo_weaken (evalTo_cond_false _ _ hIsC0 (by simp [hc0]) hAnd)
            (by simp only [pairWord_length, List.length_singleton]; omega)
      simp only [nAll, hj0, ↓reduceIte]
      exact evalTo_weaken (evalTo_cond_true _ _ hIsJ0 (by simp [hj0]) hInner) (by omega)
    · simp only [nAll, hj0, ↓reduceIte]
      exact evalTo_weaken (evalTo_cond_false _ _ hIsJ0 (by simp [hj0]) hStAll) (by omega)
  have hNextCur : EvaluatesTo nextCur inp [nCur] (4500 * (K * K)) := by
    by_cases hj0 : i % v = 0
    · simp only [nCur, hj0, ↓reduceIte]
      exact evalTo_weaken (evalTo_cond_true _ _ hIsJ0 (by simp [hj0]) hLit) (by omega)
    · simp only [nCur, hj0, ↓reduceIte]
      have hOr := evalTo_comp (evalTo_pair hStCur hLit) (evalTo_boolOr _ _)
      exact evalTo_weaken (evalTo_cond_false _ _ hIsJ0 (by simp [hj0]) hOr)
        (by simp only [pairWord_length, List.length_singleton]; omega)
  have hAll := evalTo_pair hStCfg (evalTo_pair hNextAll hNextCur)
  apply evalTo_weaken (by simpa [satLoopBody, satStepF, st, cfg, nextCur, nextAll, isC0, isJ0,
    litSat, lit2, lit1, wBit, nBit, pBit, negPos, basePos, twoJ, mulCV, twoV, curJ, curC, stCur,
    stAll, stV, stW, stBits, stAcc, stCfg, getI, base, litB, nAll, nCur] using hAll)
  omega

/-- Fold invariant for `satStepF`: after `k = c * v + j` steps (`0 < v`, `j < v`),
`allS` records satisfaction of clauses `0 .. c - 1` and `curS` records satisfaction of
clause `c` over variables `0 .. j - 1` (or `true` when `k = 0`). -/
private theorem satStepF_fold_spec (bits w : Word) (v : Nat) (hv : 0 < v) :
    ∀ k : Nat,
      let cfg := pairWord bits (pairWord w (natToWord v))
      let allPref := (List.range (k / v)).all fun c => cnfClauseSat bits w v c
      let curPref := if k = 0 then true
        else if k % v = 0 then cnfClauseSat bits w v (k / v - 1)
        else (List.range (k % v)).any fun j =>
          (bits.getD ((k / v) * (2 * v) + 2 * j) false && w.getD j false) ||
          (bits.getD ((k / v) * (2 * v) + 2 * j + 1) false && !(w.getD j false))
      let allOut := if k % v = 0 ∧ k > 0 then
          (List.range (k / v - 1)).all fun c => cnfClauseSat bits w v c
        else allPref
      foldIdx satStepF 0 k (pairWord cfg (pairWord [true] [true])) =
        pairWord cfg (pairWord [allOut] [curPref]) := by
  intro k
  induction k with
  | zero => simp [foldIdx]
  | succ k ih =>
      dsimp only at ih ⊢
      rw [foldIdx_succ_right, ih]
      simp only [Nat.zero_add, satStepF, unpairWord_pairWord, wordToNat_natToWord, List.headD_cons]
      by_cases hmod : k % v = 0
      · have hdiv : (k + 1) / v = if v = 1 then k / v + 1 else k / v := by
          by_cases hv1 : v = 1
          · subst hv1; simp
          · have hlt : 1 < v := by omega
            have h1 := Nat.div_add_mod k v
            have hEq : k + 1 = v * (k / v) + 1 := by omega
            rw [hEq, Nat.mul_add_div hv, Nat.div_eq_of_lt hlt, Nat.add_zero]; simp [hv1]
        have hrem : (k + 1) % v = if v = 1 then 0 else 1 := by
          by_cases hv1 : v = 1
          · subst hv1; simp [Nat.mod_one]
          · have hlt : 1 < v := by omega
            have h1 := Nat.div_add_mod k v
            have hEq : k + 1 = v * (k / v) + 1 := by omega
            rw [hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]; simp [hv1]
        by_cases hk0 : k = 0
        · subst hk0
          by_cases hv1 : v = 1
          · subst hv1; simp [cnfClauseSat, List.range_succ]
          · simp [hv1, hdiv, hrem, List.range_succ]
        · have hkPos : k > 0 := Nat.pos_of_ne_zero hk0
          have hcPos : 0 < k / v := by
            have h1 := Nat.div_add_mod k v
            cases hd : k / v with
            | zero => rw [hd, hmod] at h1; simp at h1; exact absurd h1.symm hk0
            | succ _ => exact Nat.succ_pos _
          have hcNe : k / v ≠ 0 := Nat.pos_iff_ne_zero.mp hcPos
          have hAllPrev : ((List.range (k / v - 1)).all (fun c => cnfClauseSat bits w v c) &&
              cnfClauseSat bits w v (k / v - 1)) =
              (List.range (k / v)).all (fun c => cnfClauseSat bits w v c) := by
            have hEq : k / v = (k / v - 1) + 1 := by omega
            conv_rhs => rw [hEq, List.range_succ, List.all_append]
            simp
          by_cases hv1 : v = 1
          · subst hv1
            have hAll1 : ((List.range (k - 1)).all (fun c => cnfClauseSat bits w 1 c) &&
                cnfClauseSat bits w 1 (k - 1)) =
                (List.range k).all (fun c => cnfClauseSat bits w 1 c) := by
              simpa [Nat.div_one] using hAllPrev
            have hC1 : cnfClauseSat bits w 1 k =
                ((bits.getD (k * (2 * 1) + 2 * 0) false && w.getD 0 false) ||
                (bits.getD (k * (2 * 1) + 2 * 0 + 1) false && !(w.getD 0 false))) := by
              simp [cnfClauseSat, List.range_succ]
            simp only [Nat.mod_one, Nat.div_one, ↓reduceIte, hk0, hkPos, Nat.add_sub_cancel,
              Nat.succ_pos, and_self, Nat.succ_ne_zero]
            rw [hAll1, ← hC1]
          · simp only [hmod, hcNe, hk0, hkPos, hdiv, hrem, hv1, ↓reduceIte,
              false_and, and_self, Nat.succ_ne_zero, List.range_succ, List.range_zero,
              List.nil_append, List.any_cons, List.any_nil, Bool.or_false, Nat.mul_zero,
              Nat.add_zero]
            rw [hAllPrev]
      · have hkPos : 0 < k := by
          by_contra h0; have : k = 0 := by omega
          subst this; simp at hmod
        by_cases hlast : k % v + 1 = v
        · have hdiv : (k + 1) / v = k / v + 1 := by
            have h1 := Nat.div_add_mod k v
            have : k + 1 = v * (k / v + 1) := by nlinarith
            rw [this, Nat.mul_div_right _ hv]
          have hrem : (k + 1) % v = 0 := by
            have h1 := Nat.div_add_mod k v
            have : k + 1 = v * (k / v + 1) := by nlinarith
            rw [this, Nat.mul_mod_right]
          have hClause : ((List.range (k % v)).any (fun j =>
              (bits.getD ((k / v) * (2 * v) + 2 * j) false && w.getD j false) ||
              (bits.getD ((k / v) * (2 * v) + 2 * j + 1) false && !(w.getD j false))) ||
              ((bits.getD ((k / v) * (2 * v) + 2 * (k % v)) false && w.getD (k % v) false) ||
              (bits.getD ((k / v) * (2 * v) + 2 * (k % v) + 1) false && !(w.getD (k % v) false)))) =
              cnfClauseSat bits w v (k / v) := by
            have hEq : v = k % v + 1 := hlast.symm
            conv_rhs => unfold cnfClauseSat; rw [hEq, List.range_succ, List.any_append]
            rw [← hEq]
            simp
          simp only [hmod, hkPos.ne', hdiv, hrem, Nat.add_sub_cancel, Nat.succ_pos, and_self,
            ↓reduceIte, Nat.succ_ne_zero, false_and]
          rw [hClause]
        · have hlt : k % v + 1 < v := by have := Nat.mod_lt k hv; omega
          have hdiv : (k + 1) / v = k / v := by
            have h1 := Nat.div_add_mod k v
            have : k + 1 = v * (k / v) + (k % v + 1) := by omega
            rw [this, Nat.mul_add_div hv, Nat.div_eq_of_lt hlt, Nat.add_zero]
          have hrem : (k + 1) % v = k % v + 1 := by
            have h1 := Nat.div_add_mod k v
            have : k + 1 = v * (k / v) + (k % v + 1) := by omega
            rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
          have hStepAny : ((List.range (k % v)).any (fun j =>
              (bits.getD ((k / v) * (2 * v) + 2 * j) false && w.getD j false) ||
              (bits.getD ((k / v) * (2 * v) + 2 * j + 1) false && !(w.getD j false))) ||
              ((bits.getD ((k / v) * (2 * v) + 2 * (k % v)) false && w.getD (k % v) false) ||
              (bits.getD ((k / v) * (2 * v) + 2 * (k % v) + 1) false && !(w.getD (k % v) false)))) =
              (List.range (k % v + 1)).any (fun j =>
              (bits.getD ((k / v) * (2 * v) + 2 * j) false && w.getD j false) ||
              (bits.getD ((k / v) * (2 * v) + 2 * j + 1) false && !(w.getD j false))) := by
            rw [List.range_succ, List.any_append]; simp
          have hremNe : k % v + 1 ≠ 0 := Nat.succ_ne_zero _
          simp only [hmod, hkPos.ne', hdiv, hrem, hremNe, false_and, ↓reduceIte, Nat.succ_ne_zero]
          congr 2; exact congrArg (fun b => [b]) hStepAny

/-- Exact polynomial-time evaluation of `satVerifierProg` on `pairWord x w` (`|w| ≤ |x| + 1`). -/
theorem satVerifierProg_spec (x w : Word) (hw : w.length ≤ x.length + 1) :
    EvaluatesTo satVerifierProg (pairWord x w) [cnfEval x w]
      ((PolyBound.mk 550000 3).eval x.length) := by
  set n := x.length
  set K := n + 4
  have hK1 : 1 ≤ K := by omega
  have hKsq : K ≤ K * K := Nat.le_mul_self K
  have hK3 : K * K ≤ K * (K * K) := Nat.le_mul_of_pos_left _ (by omega)
  set inp := pairWord x w
  set vW := (unpairWord x).1
  set v := wordToNat vW
  set bits := (unpairWord x).2
  obtain ⟨hUnp1, hUnp2⟩ := unpairWord_length_le x
  have hLvW : vW.length ≤ K := by dsimp only [vW]; omega
  have hLb : bits.length ≤ K := by dsimp only [bits]; omega
  have hLn : (natToWord n).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
  have hInpL : inp.length ≤ 3 * K := by simp only [inp, pairWord_length]; omega
  let getX : WordProg := .fst
  let getW : WordProg := .snd
  let getV : WordProg := wpBinOp .add (.comp getX .fst) (.constNat 0)
  let getBits : WordProg := .comp getX .snd
  let getXLen : WordProg := .comp getX .lenBin
  let vPos : WordProg := wpBinOp .le (.constNat 1) getV
  let vLeX : WordProg := wpBinOp .le getV getXLen
  let vOk : WordProg := .comp (.pair vPos vLeX) .boolAnd
  let twoV : WordProg := wpUnOp .shl1 getV
  let numC : WordProg := wpBinOp .div (.comp getBits .lenBin) twoV
  let totalI : WordProg := wpBinOp .mul numC getV
  let initCfg : WordProg := wpPair3 getBits getW getV
  let initAcc : WordProg := .pair .constTrue .constTrue
  let runLoop : WordProg := .comp (.pair totalI (.pair initCfg initAcc)) (.loop satLoopBody)
  let finAcc : WordProg := .comp runLoop .snd
  let finOk : WordProg := .comp finAcc .boolAnd
  have hGetX : EvaluatesTo getX inp x (4 * K) :=
    evalTo_weaken (evalTo_fst _ _) (by simp only [pairWord_length]; omega)
  have hGetW : EvaluatesTo getW inp w (4 * K) :=
    evalTo_weaken (evalTo_snd _ _) (by simp only [pairWord_length]; omega)
  have hGetVRaw : EvaluatesTo (.comp getX .fst) inp vW (6 * K) :=
    evalTo_weaken
      (evalTo_comp hGetX ⟨x.length + 1, le_refl _, by simp [evalWordProg, chargeOut, vW]⟩)
      (by omega)
  have hGetV : EvaluatesTo getV inp (natToWord v) (30 * (K * K)) := by
    have h1 := evalTo_comp (evalTo_pair hGetVRaw (evalTo_constNat 0 inp))
      ⟨_, le_refl _, evalWordProg_natOp .add (pairWord vW (natToWord 0))⟩
    apply evalTo_weaken (by simpa [evalNatOp, v, wordToNat, getV, wpBinOp] using h1)
    have hpw : (pairWord vW (natToWord 0)).length + 2 ≤ 3 * K := by
      simp only [pairWord_length, natToWord_zero, List.length_nil]; omega
    have hsq : ((pairWord vW (natToWord 0)).length + 2) *
        ((pairWord vW (natToWord 0)).length + 2) ≤ 9 * (K * K) := by
      calc _ ≤ (3 * K) * (3 * K) := Nat.mul_le_mul hpw hpw
        _ = 9 * (K * K) := by ring
    simp only [pairWord_length, natToWord_zero, List.length_nil, Nat.add_zero] at hsq ⊢; omega
  have hLvNat : (natToWord v).length ≤ K :=
    le_trans (natToWord_length_le_of_lt_two_pow vW.length v (wordToNat_lt_two_pow vW)) hLvW
  have hGetBits : EvaluatesTo getBits inp bits (6 * K) :=
    evalTo_weaken
      (evalTo_comp hGetX ⟨x.length + 1, le_refl _, by simp [evalWordProg, chargeOut, bits]⟩)
      (by omega)
  have hGetXLen : EvaluatesTo getXLen inp (natToWord n) (6 * K) :=
    evalTo_weaken (evalTo_comp hGetX (evalTo_lenBin x)) (by omega)
  have hVPos : EvaluatesTo vPos inp (natToWord (if 1 ≤ v then 1 else 0)) (80 * (K * K)) := by
    have hOp := evalTo_wpBinOp_le .le (evalTo_constNat 1 inp) hGetV hK1
      (by simp only [natToWord_one, List.length_singleton]; omega) hLvNat
    apply evalTo_weaken (by simpa [evalNatOp] using hOp)
    omega
  have hVLeX : EvaluatesTo vLeX inp (natToWord (if v ≤ n then 1 else 0)) (90 * (K * K)) := by
    have hOp := evalTo_wpBinOp_le .le hGetV hGetXLen hK1 hLvNat hLn
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  set okB := (natToWord (if 1 ≤ v then 1 else 0)).headD false &&
    (natToWord (if v ≤ n then 1 else 0)).headD false
  have hVOk : EvaluatesTo vOk inp [okB] (200 * (K * K)) := by
    have h1 := evalTo_comp (evalTo_pair hVPos hVLeX) (evalTo_boolAnd _ _)
    apply evalTo_weaken (by simpa [okB] using h1)
    have hL1 : (natToWord (if 1 ≤ v then 1 else 0)).length ≤ 1 := by
      split_ifs <;> simp [natToWord_one, natToWord_zero]
    have hL2 : (natToWord (if v ≤ n then 1 else 0)).length ≤ 1 := by
      split_ifs <;> simp [natToWord_one, natToWord_zero]
    omega
  have hBound550k : 7000 * (K * (K * K)) ≤ (PolyBound.mk 550000 3).eval n := by
    have hK2 : K ≤ 4 * (n + 1) := by omega
    have hK3le : K ^ 3 ≤ 64 * (n + 1) ^ 3 := by
      calc K ^ 3 ≤ (4 * (n + 1)) ^ 3 := Nat.pow_le_pow_left hK2 3
        _ = 4 ^ 3 * (n + 1) ^ 3 := Nat.mul_pow 4 (n + 1) 3
        _ = 64 * (n + 1) ^ 3 := by norm_num
    have hEq : K ^ 3 = K * (K * K) := by ring
    simp only [PolyBound.eval]; omega
  by_cases hCond : 1 ≤ v ∧ v ≤ n
  · rcases hCond with ⟨hv1, hvn⟩
    have hOkT : okB = true := by simp [okB, hv1, hvn, natToWord_one]
    have hTwoV : EvaluatesTo twoV inp (natToWord (2 * v)) (70 * (K * K)) := by
      have hOp := evalTo_wpUnOp_le .shl1 hGetV hK1 hLvNat
      apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
    have hBitsLen : EvaluatesTo (.comp getBits .lenBin) inp (natToWord bits.length) (10 * K) :=
      evalTo_weaken (evalTo_comp hGetBits (evalTo_lenBin bits)) (by omega)
    obtain ⟨m, hmEq⟩ : ∃ m : Nat, bits.length / (2 * v) = m := ⟨_, rfl⟩
    have hL2v : (natToWord (2 * v)).length ≤ 2 * K :=
      le_trans (natToWord_length_le_self _) (by omega)
    have hLbitsL : (natToWord bits.length).length ≤ K := le_trans (natToWord_length_le_self _) hLb
    have h2K : 1 ≤ 2 * K := by omega
    have h4K : (2 * K) * (2 * K) = 4 * (K * K) := by ring
    have hNumC : EvaluatesTo numC inp (natToWord m) (260 * (K * K)) := by
      have hOp := evalTo_wpBinOp_le .div hBitsLen hTwoV h2K (by omega) hL2v
      apply evalTo_weaken (by simpa [evalNatOp, hmEq] using hOp); linarith
    have hmLe : m ≤ bits.length := by rw [← hmEq]; exact Nat.div_le_self _ _
    have hLm : (natToWord m).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
    have hTotalI : EvaluatesTo totalI inp (natToWord (m * v)) (340 * (K * K)) := by
      have hOp := evalTo_wpBinOp_le .mul hNumC hGetV hK1 hLm hLvNat
      apply evalTo_weaken (by simpa [evalNatOp] using hOp); linarith
    have hmvLe : m * v ≤ bits.length := by
      have h1 : m * (2 * v) ≤ bits.length := by rw [← hmEq]; exact Nat.div_mul_le_self _ _
      have h2 : m * v ≤ m * (2 * v) := Nat.mul_le_mul_left m (by omega)
      omega
    set cfg := pairWord bits (pairWord w (natToWord v))
    have hCfgL : cfg.length ≤ 7 * K := by simp only [cfg, pairWord_length]; omega
    have hInitCfg : EvaluatesTo initCfg inp cfg (55 * (K * K)) :=
      evalTo_weaken (evalTo_pair hGetBits (evalTo_pair hGetW hGetV))
        (by simp only [pairWord_length]; omega)
    have hInitAcc : EvaluatesTo initAcc inp (pairWord [true] [true]) 12 :=
      evalTo_weaken (evalTo_pair (evalTo_constTrue inp) (evalTo_constTrue inp))
        (by simp only [pairWord_length, List.length_singleton]; omega)
    have hInitPair : EvaluatesTo (.pair initCfg initAcc) inp
        (pairWord cfg (pairWord [true] [true])) (80 * (K * K)) :=
      evalTo_weaken (evalTo_pair hInitCfg hInitAcc)
        (by simp only [pairWord_length, List.length_singleton]; omega)
    have hLoopIn : EvaluatesTo (.pair totalI (.pair initCfg initAcc)) inp
        (pairWord (natToWord (m * v)) (pairWord cfg (pairWord [true] [true]))) (460 * (K * K)) := by
      have hLmv : (natToWord (m * v)).length ≤ K :=
        le_trans (natToWord_length_le_self _) (by omega)
      have hP := evalTo_pair hTotalI hInitPair
      apply evalTo_weaken hP
      simp only [pairWord_length, List.length_singleton]; linarith
    have hStep : ∀ (i : Nat) (s : Word), i < m * v →
        s = foldIdx satStepF 0 i (pairWord cfg (pairWord [true] [true])) →
        EvaluatesTo satLoopBody (pairWord (natToWord i) s) (satStepF i s) (5500 * (K * K)) := by
      intro i s hi hs
      rw [hs, satStepF_fold_spec bits w v hv1 i]
      exact satLoopBody_spec bits w v i K _ _ hv1 (by omega) hLb (by omega) (by omega)
    have hLoop := evalTo_loop_foldIdx satLoopBody satStepF (m * v) (5500 * (K * K))
      (pairWord cfg (pairWord [true] [true])) hStep
    rw [satStepF_fold_spec bits w v hv1 (m * v)] at hLoop
    set allOut := if m * v % v = 0 ∧ m * v > 0 then
        (List.range (m * v / v - 1)).all fun c => cnfClauseSat bits w v c
      else (List.range (m * v / v)).all fun c => cnfClauseSat bits w v c
    set curPref := if m * v = 0 then true
      else if m * v % v = 0 then cnfClauseSat bits w v (m * v / v - 1)
      else (List.range (m * v % v)).any fun j =>
        (bits.getD ((m * v / v) * (2 * v) + 2 * j) false && w.getD j false) ||
        (bits.getD ((m * v / v) * (2 * v) + 2 * j + 1) false && !(w.getD j false))
    have hFinAcc := evalTo_comp (evalTo_comp hLoopIn hLoop)
      (evalTo_snd cfg (pairWord [allOut] [curPref]))
    have hFinOk := evalTo_comp hFinAcc (evalTo_boolAnd [allOut] [curPref])
    have hAnsEq : (allOut && curPref) = cnfEval x w := by
      have hCnfEq : cnfEval x w = (List.range m).all fun c => cnfClauseSat bits w v c := by
        unfold cnfEval; dsimp only
        have hNotOr : ¬(v = 0 ∨ x.length < v) := by omega
        simp only [v, vW, bits] at hNotOr hmEq ⊢
        simp [hNotOr, hmEq]
      rw [hCnfEq]
      by_cases hm0 : m = 0
      · simp [allOut, curPref, hm0]
      · have hPos : m * v > 0 := Nat.mul_pos (Nat.pos_of_ne_zero hm0) hv1
        have hMod0 : m * v % v = 0 := Nat.mul_mod_left m v
        have hDivM : m * v / v = m := Nat.mul_div_cancel m hv1
        have hMsucc : m = (m - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)).symm
        simp only [allOut, curPref, hMod0, hPos, and_self, ↓reduceIte, hPos.ne', hDivM]
        conv_rhs => rw [hMsucc, List.range_succ, List.all_append]
        simp
    rw [show [([allOut].headD false && [curPref].headD false)] = [cnfEval x w] by
      simp [hAnsEq]] at hFinOk
    have hCondT := evalTo_cond_true finOk .constFalse hVOk (by simp [hOkT]) hFinOk
    apply evalTo_weaken hCondT
    have hLoopLe : m * v * (5500 * (K * K) + 1) ≤ 5501 * (K * (K * K)) := by
      calc m * v * (5500 * (K * K) + 1)
          ≤ K * (5501 * (K * K)) := Nat.mul_le_mul (by omega) (by omega)
        _ = 5501 * (K * (K * K)) := by ring
    simp only [pairWord_length, List.length_singleton]
    omega
  · have hOkF : okB = false := by
      have hNot : ¬(1 ≤ v) ∨ ¬(v ≤ n) := not_and_or.mp hCond
      rcases hNot with h1 | h2
      · simp [okB, h1, natToWord_zero]
      · simp [okB, h2, natToWord_zero]
    have hCnfF : cnfEval x w = false := by
      unfold cnfEval; dsimp only
      have hOr : v = 0 ∨ x.length < v := by omega
      simp [v, vW, hOr]
    rw [hCnfF]
    exact evalTo_weaken (evalTo_cond_false _ _ hVOk (by simp [hOkF]) (evalTo_constFalse inp))
      (by omega)

/-- `getD` on `w.take n` agrees with `w` at every index `j < n`. -/
private theorem getD_take_of_lt : ∀ (n j : Nat) (w : Word),
    j < n → (w.take n).getD j false = w.getD j false
  | 0, _, _, hj => by omega
  | _ + 1, _, [], _ => by simp
  | _ + 1, 0, _ :: _, _ => rfl
  | n + 1, j + 1, _ :: ws, hj => by
      simpa [List.take_succ_cons, List.getD] using getD_take_of_lt n j ws (by omega)

/-- `cnfEval x w` only depends on the first `|x|` bits of `w`. -/
private theorem cnfEval_take_length (x w : Word) : cnfEval x (w.take x.length) = cnfEval x w := by
  unfold cnfEval; dsimp only
  split_ifs with h
  · rfl
  · have hle : wordToNat (unpairWord x).1 ≤ x.length := by omega
    have hClause : ∀ c,
        cnfClauseSat (unpairWord x).2 (w.take x.length) (wordToNat (unpairWord x).1) c =
        cnfClauseSat (unpairWord x).2 w (wordToNat (unpairWord x).1) c := by
      intro c
      apply Bool.eq_iff_iff.mpr
      simp only [cnfClauseSat, List.any_eq_true]
      apply exists_congr; intro j
      apply and_congr_right; intro hj
      have hjl : j < x.length := lt_of_lt_of_le (List.mem_range.mp hj) hle
      rw [getD_take_of_lt x.length j w hjl]
    simp only [hClause]

/-- Concrete bit-stream CNF satisfiability `satLang` belongs to `NP`. -/
theorem satLang_inNP : InNP satLang := by
  refine ⟨satVerifierProg, PolyBound.mk 550000 3, PolyBound.lin, ?_, ?_⟩
  · intro x w hw
    have hw' : w.length ≤ x.length + 1 := by simpa [PolyBound.lin, PolyBound.eval] using hw
    exact ⟨cnfEval x w, evalTo_runBool (satVerifierProg_spec x w hw')⟩
  · intro x
    rw [satLang_eq_true_iff]
    constructor
    · rintro ⟨w, hw, hSat⟩
      refine ⟨w, by simp [PolyBound.lin, PolyBound.eval]; omega, ?_⟩
      rw [evalTo_runBool (satVerifierProg_spec x w (by omega)), hSat]
    · rintro ⟨w, hw, hRun⟩
      have hw' : w.length ≤ x.length + 1 := by simpa [PolyBound.lin, PolyBound.eval] using hw
      rw [evalTo_runBool (satVerifierProg_spec x w hw')] at hRun
      injection hRun with hSat
      refine ⟨w.take x.length, by simp [List.length_take], ?_⟩
      rw [cnfEval_take_length, hSat]

/-! ### Part 3B: Linear-Witness `NP` Padding (`padLang L p ∈ InNP ∩ InE`) -/

/-- Pads a word `x` with `p.eval |x|` unary `true` bits via `pairWord`. -/
def padWord (p : PolyBound) (x : Word) : Word :=
  pairWord x (List.replicate (p.eval x.length) true)

/-- Recognizer for well-formed `padWord p x` strings. -/
def isValidPad (p : PolyBound) (y : Word) : Bool :=
  let u := unpairWord y
  decide (y = pairWord u.1 u.2) && u.2.all (· == true) && decide (u.2.length = p.eval u.1.length)

/-- Padded version of language `L` at polynomial padding `p`. -/
def padLang (L : Lang) (p : PolyBound) (y : Word) : Bool :=
  if isValidPad p y then L (unpairWord y).1 else false

/-- Every `padWord p x` is recognized as valid padding. -/
theorem isValidPad_padWord (p : PolyBound) (x : Word) : isValidPad p (padWord p x) = true := by
  simp [isValidPad, padWord]

/-- `padLang L p` agrees with `L` on `padWord p x`. -/
theorem padLang_padWord (L : Lang) (p : PolyBound) (x : Word) :
    padLang L p (padWord p x) = L x := by
  rw [padLang, isValidPad_padWord]; simp [padWord]

/-- Any language `L` polynomial-time many-one reduces to its padded version `padLang L p`. -/
theorem polyManyOneRed_padLang (L : Lang) (p : PolyBound) : PolyManyOneRed L (padLang L p) := by
  obtain ⟨bp, hbp⟩ := polyEvalProg_spec p
  let f : WordProg := .pair .id (.comp (.comp .lenBin (polyEvalProg p)) replicateTrueProg)
  let bTot : PolyBound := PolyBound.add bp
    (PolyBound.add (PolyBound.mul (PolyBound.const 60)
      (PolyBound.mul (PolyBound.add p (PolyBound.const 4)) (PolyBound.add p (PolyBound.const 4))))
      (PolyBound.mk 10 1))
  refine ⟨f, bTot, fun x => ?_⟩
  obtain ⟨cp, hcp, hEp⟩ := hbp x.length
  have h1 := evalTo_comp (evalTo_lenBin x) ⟨cp, hcp, hEp⟩
  have h2 := evalTo_comp h1 (replicateTrueProg_spec (p.eval x.length))
  have h3 := evalTo_pair (evalTo_id x) h2
  obtain ⟨c, hc, hEc⟩ := h3
  have hP := PolyBound.eval_add_le p (PolyBound.const 4) x.length
  simp only [PolyBound.eval_const] at hP
  set P := (PolyBound.add p (PolyBound.const 4)).eval x.length
  have hPsq : P ≤ P * P := Nat.le_mul_self P
  have h25 : 25 * (p.eval x.length + 2) * (p.eval x.length + 2) ≤ 25 * (P * P) := by
    have hle : p.eval x.length + 2 ≤ P := by omega
    calc 25 * (p.eval x.length + 2) * (p.eval x.length + 2)
        = 25 * ((p.eval x.length + 2) * (p.eval x.length + 2)) := by ring
      _ ≤ 25 * (P * P) := Nat.mul_le_mul_left 25 (Nat.mul_le_mul hle hle)
  have hA1 := PolyBound.eval_add_le
    (PolyBound.mul (PolyBound.const 60)
      (PolyBound.mul (PolyBound.add p (PolyBound.const 4)) (PolyBound.add p (PolyBound.const 4))))
    (PolyBound.mk 10 1) x.length
  have hA2 := PolyBound.eval_add_le bp
    (PolyBound.add (PolyBound.mul (PolyBound.const 60)
      (PolyBound.mul (PolyBound.add p (PolyBound.const 4)) (PolyBound.add p (PolyBound.const 4))))
      (PolyBound.mk 10 1)) x.length
  have hMul : (PolyBound.mul (PolyBound.const 60)
      (PolyBound.mul (PolyBound.add p (PolyBound.const 4))
        (PolyBound.add p (PolyBound.const 4)))).eval x.length = 60 * (P * P) := by
    simp [PolyBound.eval_mul, PolyBound.eval_const, P]
  simp only [PolyBound.eval_mk_one, bTot, pairWord_length, List.length_replicate] at hA1 hA2 hc ⊢
  exact ⟨padWord p x, c, evalWordProg_mono hEc (by omega), (padLang_padWord L p x).symm⟩

/-- Concrete `WordProg` deciding `isValidPad p y` in polynomial time. -/
def isValidPadProg (p : PolyBound) : WordProg :=
  let eqPair : WordProg := .comp (.pair .id (.pair .fst .snd)) .wordEq
  let allT : WordProg := .comp .snd .allTrue
  let eqLen : WordProg := wpBinOp .eq (.comp .snd .lenBin) (.comp (.comp .fst .lenBin) (polyEvalProg p))
  .comp (.pair eqPair (.comp (.pair allT eqLen) .boolAnd)) .boolAnd

/-- Polynomial-time evaluation specification for `isValidPadProg`. -/
theorem isValidPadProg_spec (p : PolyBound) :
    ∃ b : PolyBound, ∀ y : Word, EvaluatesTo (isValidPadProg p) y [isValidPad p y] (b.eval y.length) := by
  obtain ⟨bp, hbp⟩ := polyEvalProg_spec p
  let U : PolyBound := PolyBound.add (PolyBound.add p (PolyBound.mk 1 1)) (PolyBound.const 4)
  let b : PolyBound := PolyBound.add bp (PolyBound.mul (PolyBound.const 100) (PolyBound.mul U U))
  refine ⟨b, fun y => ?_⟩
  set x := (unpairWord y).1
  set pad := (unpairWord y).2
  obtain ⟨hxL0, hpadL0⟩ := unpairWord_length_le y
  have hxL : x.length ≤ y.length := hxL0
  have hpadL : pad.length ≤ y.length := hpadL0
  set Uv := U.eval y.length
  have hU1 := PolyBound.eval_add_le p (PolyBound.mk 1 1) y.length
  have hU2 := PolyBound.eval_add_le (PolyBound.add p (PolyBound.mk 1 1)) (PolyBound.const 4) y.length
  simp only [PolyBound.eval_mk_one, PolyBound.eval_const] at hU1 hU2
  have hUv : p.eval y.length + y.length + 5 ≤ Uv := by simp only [Uv, U]; omega
  have hUv1 : 1 ≤ Uv := by omega
  have hUvSq : Uv ≤ Uv * Uv := Nat.le_mul_self Uv
  let eqPair : WordProg := .comp (.pair .id (.pair .fst .snd)) .wordEq
  let allT : WordProg := .comp .snd .allTrue
  let eqLen : WordProg :=
    wpBinOp .eq (.comp .snd .lenBin) (.comp (.comp .fst .lenBin) (polyEvalProg p))
  have hFst : EvaluatesTo .fst y x (y.length + 1) :=
    ⟨y.length + 1, le_refl _, by simp [evalWordProg, chargeOut, x]⟩
  have hSnd : EvaluatesTo .snd y pad (y.length + 1) :=
    ⟨y.length + 1, le_refl _, by simp [evalWordProg, chargeOut, pad]⟩
  have hEqPair : EvaluatesTo eqPair y [decide (y = pairWord x pad)] (25 * Uv) :=
    evalTo_weaken (evalTo_comp (evalTo_pair (evalTo_id y) (evalTo_pair hFst hSnd))
      (evalTo_wordEq y (pairWord x pad))) (by simp only [pairWord_length]; omega)
  have hAllT : EvaluatesTo allT y [pad.all (· == true)] (4 * Uv) :=
    evalTo_weaken (evalTo_comp hSnd (evalTo_allTrue pad)) (by omega)
  have hPadLen : EvaluatesTo (.comp .snd .lenBin) y (natToWord pad.length) (4 * Uv) :=
    evalTo_weaken (evalTo_comp hSnd (evalTo_lenBin pad)) (by omega)
  obtain ⟨cp, hcp, hEp⟩ := hbp x.length
  have hcpY : cp ≤ bp.eval y.length := le_trans hcp (bp.eval_mono hxL)
  have hPx : p.eval x.length ≤ p.eval y.length := p.eval_mono hxL
  have hEvalP : EvaluatesTo (.comp (.comp .fst .lenBin) (polyEvalProg p)) y
      (natToWord (p.eval x.length)) (bp.eval y.length + 4 * Uv) :=
    evalTo_weaken (evalTo_comp (evalTo_comp hFst (evalTo_lenBin x)) ⟨cp, hcpY, hEp⟩) (by omega)
  have hL1 : (natToWord pad.length).length ≤ Uv := le_trans (natToWord_length_le_self _) (by omega)
  have hL2 : (natToWord (p.eval x.length)).length ≤ Uv :=
    le_trans (natToWord_length_le_self _) (by omega)
  have hEqLen : EvaluatesTo eqLen y (natToWord (if pad.length = p.eval x.length then 1 else 0))
      (bp.eval y.length + 60 * (Uv * Uv)) := by
    have hOp := evalTo_wpBinOp_le .eq hPadLen hEvalP hUv1 hL1 hL2
    apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
  have hInner := evalTo_comp (evalTo_pair hAllT hEqLen) (evalTo_boolAnd _ _)
  have hOuter := evalTo_comp (evalTo_pair hEqPair hInner) (evalTo_boolAnd _ _)
  simp only [List.headD_cons] at hOuter
  have hOutEq : [decide (y = pairWord x pad) && (pad.all (· == true) &&
      (natToWord (if pad.length = p.eval x.length then 1 else 0)).headD false)] =
      [isValidPad p y] := by
    unfold isValidPad; dsimp only
    by_cases hEq : pad.length = p.eval x.length <;>
      simp [x, pad, hEq, natToWord_one, natToWord_zero]
  rw [hOutEq] at hOuter
  apply evalTo_weaken (by simpa [isValidPadProg, eqPair, allT, eqLen] using hOuter)
  have hLeq : (natToWord (if pad.length = p.eval x.length then 1 else 0)).length ≤ 1 := by
    split_ifs <;> simp [natToWord_one, natToWord_zero]
  have hbAdd := PolyBound.eval_add_le bp (PolyBound.mul (PolyBound.const 100) (PolyBound.mul U U)) y.length
  have hbMul : (PolyBound.mul (PolyBound.const 100) (PolyBound.mul U U)).eval y.length =
      100 * (Uv * Uv) := by simp [PolyBound.eval_mul, PolyBound.eval_const, Uv]
  simp only [b] at hbAdd ⊢; omega

/-- `padLang L p` lies in `NP` whenever `L` lies in `NP`. -/
theorem padLang_inNP {L : Lang} (hL : InNP L) (p : PolyBound) :
    InNP (padLang L p) := by
  rcases hL with ⟨V, bV, wLen, hVtot, hViff⟩
  obtain ⟨bpV, hbpV⟩ := isValidPadProg_spec p
  obtain ⟨bwE, hbwE⟩ := polyEvalProg_spec wLen
  let getY : WordProg := .fst
  let getW : WordProg := .snd
  let getX : WordProg := .comp getY .fst
  let wOk : WordProg := wpBinOp .le (.comp getW .lenBin) (.comp (.comp getX .lenBin) (polyEvalProg wLen))
  let okBoth : WordProg := .comp (.pair (.comp getY (isValidPadProg p)) wOk) .boolAnd
  let Vpad : WordProg := .cond okBoth (.comp (.pair getX getW) V) .constFalse
  let U : PolyBound := PolyBound.add (PolyBound.add wLen (PolyBound.mk 1 1)) (PolyBound.const 6)
  let bPad : PolyBound := PolyBound.add (PolyBound.add bV (PolyBound.add bpV bwE))
    (PolyBound.mul (PolyBound.const 120) (PolyBound.mul U U))
  have hEval : ∀ y w : Word, w.length ≤ wLen.eval y.length →
      ∃ ans : Bool,
        Vpad.runBool (pairWord y w) (bPad.eval y.length) = some ans ∧
        (ans = true ↔ isValidPad p y = true ∧ w.length ≤ wLen.eval (unpairWord y).1.length ∧
          V.runBool (pairWord (unpairWord y).1 w) (bV.eval (unpairWord y).1.length) = some true) := by
    intro y w hw
    set x := (unpairWord y).1
    obtain ⟨hxL0, _⟩ := unpairWord_length_le y
    have hxL : x.length ≤ y.length := hxL0
    set Uv := U.eval y.length
    have hU1 := PolyBound.eval_add_le wLen (PolyBound.mk 1 1) y.length
    have hU2 := PolyBound.eval_add_le (PolyBound.add wLen (PolyBound.mk 1 1)) (PolyBound.const 6) y.length
    simp only [PolyBound.eval_mk_one, PolyBound.eval_const] at hU1 hU2
    have hUv : wLen.eval y.length + y.length + 7 ≤ Uv := by simp only [Uv, U]; omega
    have hUv1 : 1 ≤ Uv := by omega
    have hUvSq : Uv ≤ Uv * Uv := Nat.le_mul_self Uv
    set inp := pairWord y w
    have hGetY : EvaluatesTo getY inp y (4 * Uv) :=
      evalTo_weaken (evalTo_fst y w) (by simp only [pairWord_length]; omega)
    have hGetW : EvaluatesTo getW inp w (4 * Uv) :=
      evalTo_weaken (evalTo_snd y w) (by simp only [pairWord_length]; omega)
    have hGetX : EvaluatesTo getX inp x (6 * Uv) :=
      evalTo_weaken (evalTo_comp hGetY ⟨y.length + 1, le_refl _, by simp [evalWordProg, chargeOut, x]⟩)
        (by omega)
    have hPadEv : EvaluatesTo (.comp getY (isValidPadProg p)) inp [isValidPad p y]
        (bpV.eval y.length + 5 * Uv) :=
      evalTo_weaken (evalTo_comp hGetY (hbpV y)) (by omega)
    obtain ⟨cw, hcw, hEw⟩ := hbwE x.length
    have hcwY : cw ≤ bwE.eval y.length := le_trans hcw (bwE.eval_mono hxL)
    have hwX : wLen.eval x.length ≤ wLen.eval y.length := wLen.eval_mono hxL
    have hWLenEv : EvaluatesTo (.comp (.comp getX .lenBin) (polyEvalProg wLen)) inp
        (natToWord (wLen.eval x.length)) (bwE.eval y.length + 8 * Uv) :=
      evalTo_weaken (evalTo_comp (evalTo_comp hGetX (evalTo_lenBin x)) ⟨cw, hcwY, hEw⟩) (by omega)
    have hWCurLen : EvaluatesTo (.comp getW .lenBin) inp (natToWord w.length) (6 * Uv) :=
      evalTo_weaken (evalTo_comp hGetW (evalTo_lenBin w)) (by omega)
    have hL1 : (natToWord w.length).length ≤ Uv := le_trans (natToWord_length_le_self _) (by omega)
    have hL2 : (natToWord (wLen.eval x.length)).length ≤ Uv :=
      le_trans (natToWord_length_le_self _) (by omega)
    have hWOk : EvaluatesTo wOk inp (natToWord (if w.length ≤ wLen.eval x.length then 1 else 0))
        (bwE.eval y.length + 60 * (Uv * Uv)) := by
      have hOp := evalTo_wpBinOp_le .le hWCurLen hWLenEv hUv1 hL1 hL2
      apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
    set bothB := isValidPad p y && (natToWord (if w.length ≤ wLen.eval x.length then 1 else 0)).headD false
    have hOkBoth : EvaluatesTo okBoth inp [bothB]
        (bpV.eval y.length + bwE.eval y.length + 75 * (Uv * Uv)) := by
      have h1 := evalTo_comp (evalTo_pair hPadEv hWOk) (evalTo_boolAnd _ _)
      apply evalTo_weaken (by simpa [bothB] using h1)
      have hLw : (natToWord (if w.length ≤ wLen.eval x.length then 1 else 0)).length ≤ 1 := by
        by_cases hle : w.length ≤ wLen.eval x.length
        · simp [hle, natToWord_one]
        · simp [hle, natToWord_zero]
      omega
    have hbA1 := PolyBound.eval_add_le bpV bwE y.length
    have hbA2 := PolyBound.eval_add_le bV (PolyBound.add bpV bwE) y.length
    have hbA3 := PolyBound.eval_add_le (PolyBound.add bV (PolyBound.add bpV bwE))
      (PolyBound.mul (PolyBound.const 120) (PolyBound.mul U U)) y.length
    have hbMul : (PolyBound.mul (PolyBound.const 120) (PolyBound.mul U U)).eval y.length =
        120 * (Uv * Uv) := by simp [PolyBound.eval_mul, PolyBound.eval_const, Uv]
    by_cases hC : isValidPad p y = true ∧ w.length ≤ wLen.eval x.length
    · rcases hC with ⟨hVp, hwx⟩
      have hBT : bothB = true := by simp [bothB, hVp, hwx, natToWord_one]
      obtain ⟨ansV, hVx⟩ := hVtot x w hwx
      unfold WordProg.runBool at hVx
      cases hEV : evalWordProg V (pairWord x w) (bV.eval x.length) with
      | none => rw [hEV] at hVx; cases hVx
      | some rV =>
          rcases rV with ⟨outV, cV⟩; rw [hEV] at hVx; injection hVx with hOV; dsimp only at hOV
          have hcV : cV ≤ bV.eval y.length :=
            le_trans (evalWordProg_steps_le hEV) (bV.eval_mono hxL)
          have hBr := evalTo_comp (evalTo_pair hGetX hGetW) ⟨cV, hcV, evalWordProg_tight hEV⟩
          have hTot := evalTo_cond_true (.comp (.pair getX getW) V) .constFalse
            hOkBoth (by simp [hBT]) hBr
          have hBndT : bpV.eval y.length + bwE.eval y.length + 75 * (Uv * Uv) +
              (6 * Uv + 4 * Uv + (pairWord x w).length + 1 + bV.eval y.length + 1) + 1 ≤
              bPad.eval y.length := by
            simp only [bPad, pairWord_length] at hbA3 ⊢; omega
          obtain ⟨ct, hct, hEt⟩ := evalTo_weaken (B₂ := bPad.eval y.length) hTot hBndT
          refine ⟨ansV, ?_, ?_⟩
          · unfold WordProg.runBool; rw [evalWordProg_mono hEt hct]; exact congrArg some hOV
          · constructor
            · intro hT; refine ⟨hVp, hwx, ?_⟩
              unfold WordProg.runBool; rw [hEV]; exact congrArg some (hOV.trans hT)
            · rintro ⟨_, _, hVr⟩
              unfold WordProg.runBool at hVr; rw [hEV] at hVr
              injection hVr with hEq; dsimp only at hEq; exact hOV.symm.trans hEq
    · have hBF : bothB = false := by
        have hOr := not_and_or.mp hC
        rcases hOr with h1 | h2
        · have : isValidPad p y = false := Bool.eq_false_iff.mpr h1
          simp [bothB, this]
        · simp [bothB, h2, natToWord_zero]
      have hTot := evalTo_cond_false (.comp (.pair getX getW) V) .constFalse
        hOkBoth (by simp [hBF]) (evalTo_constFalse inp)
      have hBndF : bpV.eval y.length + bwE.eval y.length + 75 * (Uv * Uv) + 2 + 1 ≤
          bPad.eval y.length := by
        simp only [bPad] at hbA3 ⊢; omega
      refine ⟨false, evalTo_runBool (evalTo_weaken hTot hBndF), ?_⟩
      constructor
      · intro hF; cases hF
      · rintro ⟨h1, h2, _⟩; exact False.elim (hC ⟨h1, h2⟩)
  refine ⟨Vpad, bPad, wLen, fun y w hw => ?_, fun y => ?_⟩
  · obtain ⟨ans, hRun, _⟩ := hEval y w hw; exact ⟨ans, hRun⟩
  · constructor
    · intro hP
      unfold padLang at hP
      by_cases hVp : isValidPad p y = true
      · simp only [hVp, ↓reduceIte] at hP
        obtain ⟨w, hwx, hVw⟩ := (hViff (unpairWord y).1).mp hP
        have hwy : w.length ≤ wLen.eval y.length :=
          le_trans hwx (wLen.eval_mono (unpairWord_length_le y).1)
        obtain ⟨ans, hRun, hIff⟩ := hEval y w hwy
        exact ⟨w, hwy, by rw [hRun, hIff.mpr ⟨hVp, hwx, hVw⟩]⟩
      · simp only [hVp] at hP; cases hP
    · rintro ⟨w, hwy, hRun⟩
      obtain ⟨ans, hRun2, hIff⟩ := hEval y w hwy
      rw [hRun] at hRun2; injection hRun2 with hAns
      obtain ⟨hVp, hwx, hVw⟩ := hIff.mp hAns.symm
      unfold padLang; simp only [hVp, ↓reduceIte]
      exact (hViff (unpairWord y).1).mpr ⟨w, hwx, hVw⟩

/-- Single-step brute-force witness-checking loop body for `padLang L (PolyBound.add wLen bV)`. -/
private def padExpLoopBody (eV : Nat) : WordProg :=
  let getJ : WordProg := .fst
  let stCfg : WordProg := .comp .snd .fst
  let stFnd : WordProg := .comp .snd .snd
  let stX : WordProg := .comp stCfg wpFst3
  let stW : WordProg := .comp stCfg wpSnd3
  let stT : WordProg := .comp stCfg wpThd3
  let decW : WordProg := .comp getJ .wordDecNat
  let wOk : WordProg := wpBinOp .le (.comp decW .lenBin) stW
  let simRes : WordProg := .comp (wpPair3 (.constNat eV) stT (.pair stX decW)) .sim
  let simBit : WordProg := .comp (.pair simRes (.constNat 1)) .getBit
  let simAcc : WordProg := .cond simRes simBit .constFalse
  let hit : WordProg := .cond wOk simAcc .constFalse
  let nextFnd : WordProg := .comp (.pair stFnd hit) .boolOr
  .pair stCfg nextFnd

/-- Pure step function for `padExpLoopBody`. -/
private def padExpStepF (V : WordProg) : Nat → Word → Word := fun j s =>
  let p := unpairWord s
  let cfg := p.1
  let fnd := p.2.headD false
  let c1 := unpairWord cfg
  let x := c1.1
  let c2 := unpairWord c1.2
  let W := wordToNat c2.1
  let T := wordToNat c2.2
  let w := decodeWordNat j
  let hit := if w.length ≤ W then (V.runBool (pairWord x w) T == some true) else false
  pairWord cfg [fnd || hit]

/-- Every `NP` language padded by `PolyBound.add wLen bV` admits a `2 ^ (c * (|y| + 1))`
exponential-time `WordProg` evaluator (hence lies in `InE`). -/
theorem padLang_evalTo_exp {L : Lang} (V : WordProg) (bV wLen : PolyBound)
    (hViff : ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ wLen.eval x.length ∧
        V.runBool (pairWord x w) (bV.eval x.length) = some true) :
    ∃ (DP : WordProg) (c : Nat), ∀ y : Word,
      EvaluatesTo DP y [padLang L (PolyBound.add wLen bV) y] (2 ^ (c * (y.length + 1))) := by
  let pPad : PolyBound := PolyBound.add wLen bV
  let eV : Nat := encodeWordProg V
  let getX : WordProg := .fst
  let getW : WordProg := .comp (.comp getX .lenBin) (polyEvalProg wLen)
  let getT : WordProg := .comp (.comp getX .lenBin) (polyEvalProg bV)
  let initCfg : WordProg := wpPair3 getX getW getT
  let limP : WordProg := .comp .lenBin pow2Prog
  let loopRun : WordProg :=
    .comp (.comp (.pair limP (.pair initCfg .constFalse)) (.loop (padExpLoopBody eV))) .snd
  let DP : WordProg := .cond (isValidPadProg pPad) loopRun .constFalse
  obtain ⟨bpPad, hbpPad⟩ := isValidPadProg_spec pPad
  obtain ⟨bwE, hbwE⟩ := polyEvalProg_spec wLen
  obtain ⟨bbE, hbbE⟩ := polyEvalProg_spec bV
  let bPre : PolyBound := PolyBound.add bpPad (PolyBound.add bwE bbE)
  let c : Nat := bPre.coeff + bPre.deg + eV + 40
  refine ⟨DP, c, fun y => ?_⟩
  set n := y.length
  set K := n + 4
  have hK1 : 1 ≤ K := by omega
  have hKsq : K ≤ K * K := Nat.le_mul_self K
  have hPreLe : bPre.eval n ≤ 2 ^ ((bPre.coeff + bPre.deg + 1) * (n + 1)) := by
    simp only [PolyBound.eval]
    have h1 : bPre.coeff ≤ 2 ^ (bPre.coeff * (n + 1)) :=
      le_trans (Nat.le_of_lt (lt_two_pow_self bPre.coeff))
        (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega)))
    have h2 : (n + 1) ^ bPre.deg ≤ 2 ^ (bPre.deg * (n + 1)) := by
      calc (n + 1) ^ bPre.deg
          ≤ (2 ^ (n + 1)) ^ bPre.deg :=
            Nat.pow_le_pow_left (Nat.le_of_lt (lt_two_pow_self (n + 1))) _
        _ = 2 ^ ((n + 1) * bPre.deg) := (Nat.pow_mul 2 _ _).symm
        _ = 2 ^ (bPre.deg * (n + 1)) := by rw [Nat.mul_comm]
    calc bPre.coeff * (n + 1) ^ bPre.deg
        ≤ 2 ^ (bPre.coeff * (n + 1)) * 2 ^ (bPre.deg * (n + 1)) := Nat.mul_le_mul h1 h2
      _ = 2 ^ (bPre.coeff * (n + 1) + bPre.deg * (n + 1)) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ ((bPre.coeff + bPre.deg + 1) * (n + 1)) :=
          Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hB1 := PolyBound.eval_add_le bwE bbE n
  have hB2 := PolyBound.eval_add_le bpPad (PolyBound.add bwE bbE) n
  have hVpEv : EvaluatesTo (isValidPadProg pPad) y [isValidPad pPad y] (bpPad.eval n) := hbpPad y
  by_cases hVp : isValidPad pPad y = true
  · set x := (unpairWord y).1
    set pad := (unpairWord y).2
    have hValid : y = pairWord x pad ∧ pad.all (· == true) = true ∧
        pad.length = pPad.eval x.length := by
      unfold isValidPad at hVp; dsimp only at hVp
      have h1 : (decide (y = pairWord x pad) && pad.all (· == true)) = true ∧
          decide (pad.length = pPad.eval x.length) = true := Bool.and_eq_true_iff.mp hVp
      have h2 := Bool.and_eq_true_iff.mp h1.1
      exact ⟨of_decide_eq_true h2.1, h2.2, of_decide_eq_true h1.2⟩
    set W := wLen.eval x.length
    set T := bV.eval x.length
    have hPadAdd := PolyBound.eval_add_le wLen bV x.length
    have hyLen : n = 2 * x.length + 1 + pad.length := by
      conv_lhs => simp only [n]; rw [hValid.1, pairWord_length]
    have hxLe : x.length < n := by omega
    have hWlt : W < n := by simp only [pPad] at hPadAdd hValid; omega
    have hTlt : T < n := by simp only [pPad] at hPadAdd hValid; omega
    set cfg := pairWord x (pairWord (natToWord W) (natToWord T))
    have hLW : (natToWord W).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
    have hLT : (natToWord T).length ≤ K := le_trans (natToWord_length_le_self _) (by omega)
    have hLeV : (natToWord eV).length ≤ eV + 1 :=
      le_trans (natToWord_length_le_self _) (by omega)
    have hCfgL : cfg.length ≤ 7 * K := by simp only [cfg, pairWord_length]; omega
    -- Fold invariant for `padExpStepF V`
    let anyW : Nat → Bool := fun k => (List.range k).any fun j =>
      if (decodeWordNat j).length ≤ W then (V.runBool (pairWord x (decodeWordNat j)) T == some true)
      else false
    have hFold : ∀ k : Nat,
        foldIdx (padExpStepF V) 0 k (pairWord cfg [false]) = pairWord cfg [anyW k] := by
      intro k
      induction k with
      | zero => simp [foldIdx, anyW]
      | succ k ih =>
          rw [foldIdx_succ_right, ih]
          simp only [Nat.zero_add, padExpStepF, cfg, unpairWord_pairWord, wordToNat_natToWord,
            List.headD_cons, anyW, List.range_succ, List.any_append, List.any_cons, List.any_nil,
            Bool.or_false]
    -- Single loop-body step bound: `600 * (eV + 1) * (K * K)`
    have hBodyStep : ∀ (j : Nat) (s : Word), j < 2 ^ n →
        s = foldIdx (padExpStepF V) 0 j (pairWord cfg [false]) →
        EvaluatesTo (padExpLoopBody eV) (pairWord (natToWord j) s) (padExpStepF V j s)
          (600 * (eV + 1) * (K * K)) := by
      intro j s hj hs
      rw [hs, hFold j]
      set fnd := anyW j
      set stW := pairWord cfg [fnd]
      set inp := pairWord (natToWord j) stW
      set w := decodeWordNat j
      have hLj : (natToWord j).length ≤ K :=
        le_trans (natToWord_length_le_of_lt_two_pow n j hj) (by omega)
      have hwL : w.length ≤ n := decodeWordNat_length_le_of_lt_two_pow n j hj
      have hLwLen : (natToWord w.length).length ≤ K :=
        le_trans (natToWord_length_le_self _) (by omega)
      let getJ : WordProg := .fst
      let stCfg : WordProg := .comp .snd .fst
      let stFnd : WordProg := .comp .snd .snd
      let stX : WordProg := .comp stCfg wpFst3
      let stW' : WordProg := .comp stCfg wpSnd3
      let stT : WordProg := .comp stCfg wpThd3
      let decW : WordProg := .comp getJ .wordDecNat
      let wOk : WordProg := wpBinOp .le (.comp decW .lenBin) stW'
      let simRes : WordProg := .comp (wpPair3 (.constNat eV) stT (.pair stX decW)) .sim
      let simBit : WordProg := .comp (.pair simRes (.constNat 1)) .getBit
      let simAcc : WordProg := .cond simRes simBit .constFalse
      let hit : WordProg := .cond wOk simAcc .constFalse
      let nextFnd : WordProg := .comp (.pair stFnd hit) .boolOr
      have hGetJ : EvaluatesTo getJ inp (natToWord j) (20 * K) :=
        evalTo_weaken (evalTo_fst _ _) (by simp only [stW, cfg, pairWord_length, List.length_singleton]; omega)
      have hStCfg : EvaluatesTo stCfg inp cfg (35 * K) :=
        evalTo_weaken (evalTo_comp (evalTo_snd _ _) (evalTo_fst _ _))
          (by simp only [stW, cfg, pairWord_length, List.length_singleton]; omega)
      have hStFnd : EvaluatesTo stFnd inp [fnd] (35 * K) :=
        evalTo_weaken (evalTo_comp (evalTo_snd _ _) (evalTo_snd _ _))
          (by simp only [stW, cfg, pairWord_length, List.length_singleton]; omega)
      have hStX : EvaluatesTo stX inp x (45 * K) :=
        evalTo_weaken (evalTo_comp hStCfg (evalTo_fst _ _))
          (by simp only [pairWord_length]; omega)
      have hStW : EvaluatesTo stW' inp (natToWord W) (55 * K) :=
        evalTo_weaken (evalTo_comp hStCfg (evalTo_snd3 _ _ _))
          (by simp only [pairWord_length]; omega)
      have hStT : EvaluatesTo stT inp (natToWord T) (55 * K) :=
        evalTo_weaken (evalTo_comp hStCfg (evalTo_thd3 _ _ _))
          (by simp only [pairWord_length]; omega)
      have hDecW : EvaluatesTo decW inp w (25 * K) :=
        evalTo_weaken (evalTo_comp hGetJ (evalTo_wordDecNat j)) (by omega)
      have hWLen : EvaluatesTo (.comp decW .lenBin) inp (natToWord w.length) (30 * K) :=
        evalTo_weaken (evalTo_comp hDecW (evalTo_lenBin w)) (by omega)
      have hWOk : EvaluatesTo wOk inp (natToWord (if w.length ≤ W then 1 else 0))
          (140 * (K * K)) := by
        have hOp := evalTo_wpBinOp_le .le hWLen hStW hK1 hLwLen hLW
        apply evalTo_weaken (by simpa [evalNatOp] using hOp); omega
      have hPairXW : EvaluatesTo (.pair stX decW) inp (pairWord x w) (80 * K) :=
        evalTo_weaken (evalTo_pair hStX hDecW) (by simp only [pairWord_length]; omega)
      have hP3 : EvaluatesTo (wpPair3 (.constNat eV) stT (.pair stX decW)) inp
          (pairWord (natToWord eV) (pairWord (natToWord T) (pairWord x w)))
          (4 * eV + 160 * K) :=
        evalTo_weaken (evalTo_pair (evalTo_constNat eV inp) (evalTo_pair hStT hPairXW))
          (by simp only [pairWord_length]; omega)
      set simOut := match V.runBool (pairWord x w) T with
        | none => [false] | some b => [true, b]
      have hSimRes : EvaluatesTo simRes inp simOut (180 * ((eV + 1) * K)) := by
        have h1 := evalTo_comp hP3 (by
          simpa [eV, decodeWordProg_encodeWordProg] using evalTo_sim eV T (pairWord x w))
        apply evalTo_weaken h1
        have hMul1 : (eV + 1) * (T + 1) ≤ (eV + 1) * K := Nat.mul_le_mul_left _ (by omega)
        have hMul2 : 160 * K ≤ 160 * ((eV + 1) * K) := by
          have := Nat.mul_le_mul_left 160 (Nat.le_mul_of_pos_left K (by omega : 0 < eV + 1))
          omega
        have hMul3 : 4 * eV ≤ 4 * ((eV + 1) * K) := by
          have : eV + 1 ≤ (eV + 1) * K := Nat.le_mul_of_pos_right _ (by omega)
          omega
        have hMul4 : 10 * K ≤ 10 * ((eV + 1) * K) := by
          have := Nat.mul_le_mul_left 10 (Nat.le_mul_of_pos_left K (by omega : 0 < eV + 1))
          omega
        have hxw : 2 * x.length + 1 + w.length + 4 ≤ 4 * K := by omega
        dsimp only [eV] at hMul1 hMul2 hMul3 hMul4 hxw ⊢; linarith
      have hSimAcc : EvaluatesTo simAcc inp [V.runBool (pairWord x w) T == some true]
          (370 * ((eV + 1) * K)) := by
        cases hRun : V.runBool (pairWord x w) T with
        | none =>
            have hhd : simOut.headD false = false := by simp [simOut, hRun]
            have hC := evalTo_cond_false simBit .constFalse hSimRes hhd (evalTo_constFalse inp)
            apply evalTo_weaken hC
            have h1 : 4 ≤ (eV + 1) * K := by
              have := Nat.mul_le_mul (by omega : 1 ≤ eV + 1) (by omega : 4 ≤ K); omega
            omega
        | some b =>
            have hSimEq : simOut = [true, b] := by simp [simOut, hRun]
            have hhd : simOut.headD false = true := by simp [hSimEq]
            have hBit := evalTo_comp (evalTo_pair hSimRes (evalTo_constNat 1 inp))
              (evalTo_getBit simOut 1)
            have hGet1 : simOut.getD 1 false = b := by simp [hSimEq]
            rw [hGet1] at hBit
            have hEqB : [b] = [some b == some true] := by cases b <;> rfl
            rw [hEqB] at hBit
            apply evalTo_weaken (evalTo_cond_true simBit .constFalse hSimRes hhd hBit)
            simp only [pairWord_length, natToWord_one, hSimEq, List.length_cons, List.length_nil]
            have h1 : 4 ≤ (eV + 1) * K := by
              have := Nat.mul_le_mul (by omega : 1 ≤ eV + 1) (by omega : 4 ≤ K); omega
            omega
      have hHit : EvaluatesTo hit inp
          [if w.length ≤ W then (V.runBool (pairWord x w) T == some true) else false]
          (140 * (K * K) + 370 * ((eV + 1) * K) + 4) := by
        by_cases hle : w.length ≤ W
        · simp only [hle, ↓reduceIte]
          exact evalTo_weaken (evalTo_cond_true _ _ hWOk (by simp [hle]) hSimAcc) (by omega)
        · simp only [hle, ↓reduceIte]
          exact evalTo_weaken (evalTo_cond_false _ _ hWOk (by simp [hle]) (evalTo_constFalse inp))
            (by omega)
      have hNextFnd := evalTo_comp (evalTo_pair hStFnd hHit) (evalTo_boolOr _ _)
      have hAll := evalTo_pair hStCfg hNextFnd
      apply evalTo_weaken (by simpa [padExpLoopBody, padExpStepF, stW, cfg, nextFnd, hit, simAcc,
        simBit, simRes, wOk, decW, stT, stW', stX, stFnd, stCfg, getJ, w] using hAll)
      have hKK : (eV + 1) * K ≤ (eV + 1) * (K * K) := Nat.mul_le_mul_left _ hKsq
      have hE1 : K * K ≤ (eV + 1) * (K * K) := Nat.le_mul_of_pos_left _ (by omega)
      have hMul600 : 600 * (eV + 1) * (K * K) = 600 * ((eV + 1) * (K * K)) := by ring
      omega
    -- Assemble `loopRun` on valid padded input `y`
    have hGetX : EvaluatesTo getX y x (n + 1) :=
      ⟨n + 1, le_refl _, by simp [getX, evalWordProg, chargeOut, x, n]⟩
    obtain ⟨cw, hcw, hEw⟩ := hbwE x.length
    obtain ⟨cb, hcb, hEb⟩ := hbbE x.length
    have hGetW : EvaluatesTo getW y (natToWord W) (bwE.eval n + 3 * K) :=
      evalTo_weaken (evalTo_comp (evalTo_comp hGetX (evalTo_lenBin x))
        ⟨cw, le_trans hcw (bwE.eval_mono (Nat.le_of_lt hxLe)), hEw⟩) (by omega)
    have hGetT : EvaluatesTo getT y (natToWord T) (bbE.eval n + 3 * K) :=
      evalTo_weaken (evalTo_comp (evalTo_comp hGetX (evalTo_lenBin x))
        ⟨cb, le_trans hcb (bbE.eval_mono (Nat.le_of_lt hxLe)), hEb⟩) (by omega)
    have hInitCfg : EvaluatesTo initCfg y cfg (bwE.eval n + bbE.eval n + 20 * K) :=
      evalTo_weaken (evalTo_pair hGetX (evalTo_pair hGetW hGetT))
        (by simp only [pairWord_length]; omega)
    have hLim : EvaluatesTo limP y (natToWord (2 ^ n)) (45 * (K * (K * K))) := by
      have h1 := evalTo_comp (evalTo_lenBin y) (pow2Prog_spec n)
      have h2 : (n + 2) ^ 3 ≤ K * (K * K) := by
        have : K ^ 3 = K * (K * K) := by ring
        rw [← this]; exact Nat.pow_le_pow_left (by omega) 3
      have hK3 : K ≤ K * (K * K) :=
        le_trans hKsq (Nat.le_mul_of_pos_left _ (by omega))
      apply evalTo_weaken h1; omega
    have hLoop := evalTo_loop_foldIdx (padExpLoopBody eV) (padExpStepF V) (2 ^ n)
      (600 * (eV + 1) * (K * K)) (pairWord cfg [false]) hBodyStep
    rw [hFold (2 ^ n)] at hLoop
    have hL2n : (natToWord (2 ^ n)).length ≤ K :=
      le_trans (natToWord_length_le_of_lt_two_pow (n + 1) (2 ^ n)
        (Nat.pow_lt_pow_right (by omega) (by omega))) (by omega)
    have hLoopRun := evalTo_comp
      (evalTo_comp (evalTo_pair hLim (evalTo_pair hInitCfg (evalTo_constFalse y))) hLoop)
      (evalTo_snd cfg [anyW (2 ^ n)])
    have hAnsEq : anyW (2 ^ n) = padLang L pPad y := by
      unfold padLang; simp only [hVp, ↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [hViff x]
      simp only [anyW, List.any_eq_true, List.mem_range]
      constructor
      · rintro ⟨j, _, hHit⟩
        split_ifs at hHit with hle
        exact ⟨decodeWordNat j, hle, beq_iff_eq.mp hHit⟩
      · rintro ⟨w, hwW, hVw⟩
        refine ⟨encodeWordNat w, ?_, ?_⟩
        · exact lt_of_lt_of_le (encodeWordNat_lt_two_pow w)
            (Nat.pow_le_pow_right (by omega) (by omega))
        · simp [W, T, hwW, hVw]
    rw [hAnsEq] at hLoopRun
    have hAll := evalTo_cond_true loopRun .constFalse hVpEv (by simp [hVp]) hLoopRun
    apply evalTo_weaken hAll
    have hK3le : K * (K * K) ≤ 2 ^ (9 * (n + 1)) := by
      have hK2 : K ≤ 2 ^ (3 * (n + 1)) := by
        have h1 : n + 4 ≤ 2 ^ (n + 3) := by have := lt_two_pow_self (n + 3); omega
        exact le_trans h1 (Nat.pow_le_pow_right (by omega) (by omega))
      calc K * (K * K) = K ^ 3 := by ring
        _ ≤ (2 ^ (3 * (n + 1))) ^ 3 := Nat.pow_le_pow_left hK2 3
        _ = 2 ^ (3 * (n + 1) * 3) := (Nat.pow_mul 2 _ 3).symm
        _ = 2 ^ (9 * (n + 1)) := by congr 1; ring
    have hKKle : K * K ≤ 2 ^ (9 * (n + 1)) :=
      le_trans (Nat.le_mul_of_pos_left _ (by omega)) hK3le
    have hEvPow : 601 * (eV + 1) ≤ 2 ^ ((eV + 12) * (n + 1)) := by
      have h601 : 601 ≤ 2 ^ 10 := by decide
      have he1 : eV + 1 ≤ 2 ^ (eV + 1) := Nat.le_of_lt (lt_two_pow_self (eV + 1))
      have hExp : 10 + (eV + 1) ≤ (eV + 12) * (n + 1) :=
        le_trans (by omega : 10 + (eV + 1) ≤ eV + 12) (Nat.le_mul_of_pos_right _ (by omega))
      calc 601 * (eV + 1) ≤ 2 ^ 10 * 2 ^ (eV + 1) := Nat.mul_le_mul h601 he1
        _ = 2 ^ (10 + (eV + 1)) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2 ^ ((eV + 12) * (n + 1)) := Nat.pow_le_pow_right (by omega) hExp
    have hLoopPow : 2 ^ n * (600 * (eV + 1) * (K * K) + 1) ≤ 2 ^ ((eV + 25) * (n + 1)) := by
      have h1 : 600 * (eV + 1) * (K * K) + 1 ≤ 601 * (eV + 1) * (K * K) := by
        have hpos : 1 ≤ (eV + 1) * (K * K) := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
        have hEq : 601 * (eV + 1) * (K * K) = 600 * (eV + 1) * (K * K) + (eV + 1) * (K * K) := by ring
        linarith
      have hExp : (n + 1) + ((eV + 12) * (n + 1) + 9 * (n + 1)) ≤ (eV + 25) * (n + 1) := by
        have : (n + 1) + ((eV + 12) * (n + 1) + 9 * (n + 1)) = (eV + 22) * (n + 1) := by ring
        rw [this]; exact Nat.mul_le_mul_right (n + 1) (by omega)
      calc 2 ^ n * (600 * (eV + 1) * (K * K) + 1)
          ≤ 2 ^ (n + 1) * (601 * (eV + 1) * (K * K)) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) h1
        _ ≤ 2 ^ (n + 1) * (2 ^ ((eV + 12) * (n + 1)) * 2 ^ (9 * (n + 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hEvPow hKKle)
        _ = 2 ^ ((n + 1) + ((eV + 12) * (n + 1) + 9 * (n + 1))) := by
            rw [← Nat.pow_add, ← Nat.pow_add]
        _ ≤ 2 ^ ((eV + 25) * (n + 1)) := Nat.pow_le_pow_right (by omega) hExp
    have hPrePow : bpPad.eval n + (bwE.eval n + bbE.eval n) + 45 * (K * (K * K)) + 100 * K ≤
        2 ^ ((bPre.coeff + bPre.deg + 25) * (n + 1)) := by
      have h45 : 45 * (K * (K * K)) + 100 * K ≤ 2 ^ (18 * (n + 1)) := by
        have h150 : 150 ≤ 2 ^ 8 := by decide
        have hK3a : K ≤ K * (K * K) := le_trans hKsq (Nat.le_mul_of_pos_left _ (by omega))
        calc 45 * (K * (K * K)) + 100 * K ≤ 150 * (K * (K * K)) := by linarith
          _ ≤ 2 ^ 8 * 2 ^ (9 * (n + 1)) := Nat.mul_le_mul h150 hK3le
          _ = 2 ^ (8 + 9 * (n + 1)) := (Nat.pow_add 2 _ _).symm
          _ ≤ 2 ^ (18 * (n + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
      have hS1 : bPre.eval n ≤ 2 ^ ((bPre.coeff + bPre.deg + 20) * (n + 1)) :=
        le_trans hPreLe (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right (n + 1) (by omega)))
      have hS2 : 2 ^ (18 * (n + 1)) ≤ 2 ^ ((bPre.coeff + bPre.deg + 20) * (n + 1)) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right (n + 1) (by omega))
      have hDoub : 2 ^ ((bPre.coeff + bPre.deg + 20) * (n + 1)) +
          2 ^ ((bPre.coeff + bPre.deg + 20) * (n + 1)) ≤
          2 ^ ((bPre.coeff + bPre.deg + 25) * (n + 1)) := by
        have hEq : 2 ^ ((bPre.coeff + bPre.deg + 20) * (n + 1)) +
            2 ^ ((bPre.coeff + bPre.deg + 20) * (n + 1)) =
            2 ^ ((bPre.coeff + bPre.deg + 20) * (n + 1) + 1) := by rw [Nat.pow_succ]; omega
        have hExp : (bPre.coeff + bPre.deg + 20) * (n + 1) + 1 ≤
            (bPre.coeff + bPre.deg + 25) * (n + 1) := by
          have : (bPre.coeff + bPre.deg + 25) * (n + 1) =
              (bPre.coeff + bPre.deg + 20) * (n + 1) + 5 * (n + 1) := by ring
          omega
        rw [hEq]; exact Nat.pow_le_pow_right (by omega) hExp
      have hPreSum : bpPad.eval n + (bwE.eval n + bbE.eval n) ≤ bPre.eval n := by
        dsimp only [bPre]; linarith
      linarith
    have hFin1 : 2 ^ ((bPre.coeff + bPre.deg + 25) * (n + 1)) ≤ 2 ^ ((c - 2) * (n + 1)) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right (n + 1) (by simp only [c]; omega))
    have hFin2 : 2 ^ ((eV + 25) * (n + 1)) ≤ 2 ^ ((c - 2) * (n + 1)) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right (n + 1) (by simp only [c]; omega))
    have hFinSum : 2 ^ ((c - 2) * (n + 1)) + 2 ^ ((c - 2) * (n + 1)) ≤ 2 ^ (c * (n + 1)) := by
      have hEq : 2 ^ ((c - 2) * (n + 1)) + 2 ^ ((c - 2) * (n + 1)) =
          2 ^ ((c - 2) * (n + 1) + 1) := by rw [Nat.pow_succ]; omega
      have hExp : (c - 2) * (n + 1) + 1 ≤ c * (n + 1) := by
        have hc2 : c = (c - 2) + 2 := by simp only [c]; omega
        have : c * (n + 1) = (c - 2) * (n + 1) + 2 * (n + 1) := by
          conv_lhs => rw [hc2, Nat.add_mul]
        omega
      rw [hEq]; exact Nat.pow_le_pow_right (by omega) hExp
    simp only [pairWord_length, List.length_singleton]; linarith
  · have hVpF : isValidPad pPad y = false := Bool.eq_false_iff.mpr hVp
    have hPadF : padLang L pPad y = false := by simp [padLang, hVpF]
    rw [hPadF]
    have hTot := evalTo_cond_false loopRun .constFalse hVpEv (by simp [hVpF]) (evalTo_constFalse y)
    apply evalTo_weaken hTot
    have h4 : 4 ≤ 2 ^ (3 * (n + 1)) := by
      have : (4 : Nat) ≤ 2 ^ 3 := by decide
      exact le_trans this (Nat.pow_le_pow_right (by omega) (by omega))
    have h1 : bPre.eval n ≤ 2 ^ ((c - 2) * (n + 1)) :=
      le_trans hPreLe (Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_right (n + 1) (by simp only [c]; omega)))
    have h2 : 2 ^ (3 * (n + 1)) ≤ 2 ^ ((c - 2) * (n + 1)) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right (n + 1) (by simp only [c]; omega))
    have hSum : 2 ^ ((c - 2) * (n + 1)) + 2 ^ ((c - 2) * (n + 1)) ≤ 2 ^ (c * (n + 1)) := by
      have hEq : 2 ^ ((c - 2) * (n + 1)) + 2 ^ ((c - 2) * (n + 1)) =
          2 ^ ((c - 2) * (n + 1) + 1) := by rw [Nat.pow_succ]; omega
      have hExp : (c - 2) * (n + 1) + 1 ≤ c * (n + 1) := by
        have hc2 : c = (c - 2) + 2 := by simp only [c]; omega
        have : c * (n + 1) = (c - 2) * (n + 1) + 2 * (n + 1) := by
          conv_lhs => rw [hc2, Nat.add_mul]
        omega
      rw [hEq]; exact Nat.pow_le_pow_right (by omega) hExp
    have hBpLe : bpPad.eval n ≤ bPre.eval n := by dsimp only [bPre]; linarith
    linarith

end PNP.AS87
