/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Algebraic Normal Forms, Non-Monotone `{AND, XOR, NOT}` DAGs, and Schnorr's Lower Bound

This module develops the zero-dependency Boolean algebraic normal form (ANF) machinery,
general non-monotone `{∧, ⊕, ¬}` DAG circuit model with arbitrary fan-out, and a
self-contained proof of Schnorr's 1988 multiplicative complexity lower bound
`c_∧(f) ≥ deg(f) - 1`, serving as the foundation for formalizing Thomas Häner and
Mathias Soeken, *The multiplicative complexity of interval checking*
(`arXiv:2201.10200v1`, 2022).

## Main Contents

1. **Bitmask Utilities & GF(2) Range Sums (`Section 1`):**
   - `xorRange`, `maxRange`, submask inclusion `isSubmaskB`, mask popcount `popcount`,
     and bijective conversions `maskOfAssign` / `assignOfMask` between assignments
     `Fin n → Bool` and bitmasks `m < 2^n`.
2. **GF(2) Möbius Transform, ANF Uniqueness & Degree (`Section 2`, Defs. 1–2):**
   - Bitmask Möbius inversion `anfCoeff` / `evalANF`, interval cancellation
     `xorRange_submask_interval`, involutivity (`evalANF_anfCoeff`, `anfCoeff_evalANF`),
     uniqueness (`anf_unique`), algebraic degree `anfDeg`, and closure laws under
     `const`, `var`, `¬`, `⊕`, and `∧`.
3. **General Non-Monotone `{∧, ⊕, ¬}` DAG Circuits (`Section 3`, Def. 3):**
   - Structurally acyclic straight-line programs `XorAndSLP n k` and arbitrary-fanout
     circuits `XorAndDAG n`, exact `andCount`, composable DAG combinators (`const`, `var`,
     `not`, `xor`, `and`), constructive completeness via ANF (`exists_dag_of_boolFn`),
     and exact multiplicative complexity `multComp f`.
4. **Self-Contained Schnorr DAG Lower Bound (`Section 4`, Lemma 1):**
   - Direct topological subset-product induction `deg_prodWires_le` proving
     `anfDeg n (prodWires slp L) ≤ slp.andCount + L.length` for arbitrary fan-out DAGs,
     yielding `anfDeg_sub_one_le_andCount` and `anfDeg_sub_one_le_multComp`, plus an
     explicit shared-fanout DAG witness demonstrating GF(2) idempotence `g_1^2 = g_1`.
-/

namespace PNP.HanerS22ANFAndSchnorrLBCore

/-! ## Section 1: GF(2) Range XOR, Range Max, and Bitmask Arithmetic -/

/-- GF(2) XOR sum of `g 0, g 1, ..., g (k - 1)`. -/
def xorRange : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | k + 1, g => Bool.xor (xorRange k g) (g k)

/-- `xorRange 0 g = false`. -/
@[simp] theorem xorRange_zero (g : Nat → Bool) : xorRange 0 g = false := rfl
/-- `xorRange (k + 1) g = Bool.xor (xorRange k g) (g k)`. -/
@[simp] theorem xorRange_succ (k : Nat) (g : Nat → Bool) :
    xorRange (k + 1) g = Bool.xor (xorRange k g) (g k) := rfl
/-- Pointwise congruence for `xorRange`. -/
theorem xorRange_congr {k : Nat} {g h : Nat → Bool}
    (hgh : ∀ i, i < k → g i = h i) : xorRange k g = xorRange k h := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [xorRange_succ, xorRange_succ, ih (fun i hi => hgh i (Nat.lt_succ_of_lt hi)),
        hgh k (Nat.lt_succ_self k)]
/-- `xorRange` of the constant `false` function is `false`. -/
@[simp] theorem xorRange_false (k : Nat) : xorRange k (fun _ => false) = false := by
  induction k with | zero => rfl | succ k ih => simp [ih]
/-- `xorRange` distributes over pointwise `Bool.xor`. -/
theorem xorRange_xor (k : Nat) (g h : Nat → Bool) :
    xorRange k (fun i => Bool.xor (g i) (h i)) = Bool.xor (xorRange k g) (xorRange k h) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [xorRange_succ, ih]
    cases xorRange k g <;> cases xorRange k h <;> cases g k <;> cases h k <;> rfl
/-- `xorRange` commutes with right conjunction by a constant `Bool`. -/
theorem xorRange_and_right (k : Nat) (g : Nat → Bool) (b : Bool) :
    xorRange k (fun i => g i && b) = (xorRange k g && b) := by cases b <;> simp
/-- `xorRange` commutes with left conjunction by a constant `Bool`. -/
theorem xorRange_and_left (k : Nat) (b : Bool) (g : Nat → Bool) :
    xorRange k (fun i => b && g i) = (b && xorRange k g) := by cases b <;> simp
/-- Splitting `xorRange` across `a + b`. -/
theorem xorRange_add (a b : Nat) (g : Nat → Bool) :
    xorRange (a + b) g = Bool.xor (xorRange a g) (xorRange b (fun i => g (a + i))) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.add_succ, xorRange_succ, ih, xorRange_succ, Bool.xor_assoc]
/-- Splitting `xorRange (2 ^ (n + 1))` into low (`< 2 ^ n`) and high (`+ 2 ^ n`) halves. -/
theorem xorRange_pow2_succ (n : Nat) (g : Nat → Bool) :
    xorRange (2 ^ (n + 1)) g =
      Bool.xor (xorRange (2 ^ n) g) (xorRange (2 ^ n) (fun i => g (i + 2 ^ n))) := by
  rw [show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by rw [Nat.pow_succ, Nat.mul_two], xorRange_add]
  exact congrArg (Bool.xor _) (xorRange_congr fun i _ => by rw [Nat.add_comm])
/-- Fubini swap for nested `xorRange` sums. -/
theorem xorRange_swap (a b : Nat) (g : Nat → Nat → Bool) :
    xorRange a (fun i => xorRange b (fun j => g i j)) =
      xorRange b (fun j => xorRange a (fun i => g i j)) := by
  induction a with | zero => simp | succ a ih => simp only [xorRange_succ, ih, ← xorRange_xor]

/-- Indicator extraction: summing `decide (i = target) && g i` over `i < N` extracts `g target`. -/
theorem xorRange_indicator {N target : Nat} (ht : target < N) (g : Nat → Bool) :
    xorRange N (fun i => decide (i = target) && g i) = g target := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [xorRange_succ]
    by_cases h : N = target
    · subst h
      rw [xorRange_congr (h := fun _ => false) (fun i hi => by simp [Nat.ne_of_lt hi]),
          xorRange_false]; simp
    · rw [ih (by omega)]; simp [h]

/-- If `xorRange k g = true`, then some index `i < k` satisfies `g i = true`. -/
theorem exists_of_xorRange_eq_true {k : Nat} {g : Nat → Bool}
    (h : xorRange k g = true) : ∃ i, i < k ∧ g i = true := by
  induction k with
  | zero => simp at h
  | succ k ih =>
    simp only [xorRange_succ] at h
    cases hg : g k with
    | true => exact ⟨k, Nat.lt_succ_self k, hg⟩
    | false =>
      rw [hg, Bool.xor_false] at h
      rcases ih h with ⟨i, hi, hgi⟩
      exact ⟨i, Nat.lt_succ_of_lt hi, hgi⟩

/-- Maximum of `g 0, ..., g (k - 1)` (defaulting to `0` for `k = 0`). -/
def maxRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, g => max (maxRange k g) (g k)

/-- `maxRange k g ≤ bound` iff every `i < k` satisfies `g i ≤ bound`. -/
theorem maxRange_le_iff {k bound : Nat} {g : Nat → Nat} :
    maxRange k g ≤ bound ↔ ∀ i, i < k → g i ≤ bound := by
  induction k with
  | zero => simp [maxRange]
  | succ k ih =>
    simp only [maxRange, Nat.max_le, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases heq : i = k
      · subst heq; exact h2
      · exact h1 i (by omega)
    · intro hall
      exact ⟨fun i hi => hall i (Nat.lt_succ_of_lt hi), hall k (Nat.lt_succ_self k)⟩

/-- Pointwise congruence for `maxRange`. -/
theorem maxRange_congr {k : Nat} {g h : Nat → Nat}
    (hgh : ∀ i, i < k → g i = h i) : maxRange k g = maxRange k h := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [maxRange, ih (fun i hi => hgh i (Nat.lt_succ_of_lt hi)), hgh k (Nat.lt_succ_self k)]

/-- Decidable bitmask inclusion `u ⊆ m` (`(u &&& m) == u`). -/
def isSubmaskB (u m : Nat) : Bool := (u &&& m) == u

/-- `isSubmaskB u m = true` iff every bit set in `u` is also set in `m`. -/
theorem isSubmaskB_iff_testBit (u m : Nat) :
    isSubmaskB u m = true ↔ ∀ i, u.testBit i = true → m.testBit i = true := by
  simp only [isSubmaskB, beq_iff_eq]
  constructor
  · intro h i hu
    have htb : (u &&& m).testBit i = u.testBit i := congrArg (fun z => z.testBit i) h
    rw [Nat.testBit_and, hu] at htb; simpa using htb
  · intro hall
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
    cases hu : u.testBit i with
    | false => rfl
    | true => simp [hall i hu]

/-- Reflexivity of `isSubmaskB`. -/
@[simp] theorem isSubmaskB_refl (m : Nat) : isSubmaskB m m = true :=
  (isSubmaskB_iff_testBit m m).mpr (fun _ h => h)

/-- `0` is a submask of every mask. -/
@[simp] theorem isSubmaskB_zero_left (m : Nat) : isSubmaskB 0 m = true :=
  (isSubmaskB_iff_testBit 0 m).mpr (fun i h => by simp at h)

/-- Bitwise OR of two masks is a submask of `w` iff both masks are submasks of `w`. -/
theorem isSubmaskB_or_left (a b w : Nat) :
    isSubmaskB (a ||| b) w = (isSubmaskB a w && isSubmaskB b w) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, isSubmaskB_iff_testBit]
  constructor
  · intro h
    refine ⟨fun i ha => h i (by rw [Nat.testBit_or, ha]; rfl),
            fun i hb => h i (by rw [Nat.testBit_or, hb]; simp)⟩
  · rintro ⟨ha, hb⟩ i hab
    rw [Nat.testBit_or] at hab
    cases h1 : a.testBit i with
    | true => exact ha i h1
    | false => rw [h1, Bool.false_or] at hab; exact hb i hab

/-- For `u < 2 ^ n`, bit `i ≥ n` of `u` is `false`. -/
theorem testBit_eq_false_of_lt_two_pow {u n i : Nat} (hu : u < 2 ^ n) (hi : n ≤ i) :
    u.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega) hi))

/-- For `u < 2 ^ n`, `(u + 2 ^ n).testBit i` sets bit `n` and preserves all other bits. -/
theorem testBit_add_two_pow_of_lt {u n i : Nat} (hu : u < 2 ^ n) :
    (u + 2 ^ n).testBit i = if i = n then true else u.testBit i := by
  by_cases h1 : i = n
  · subst h1; simp only [ite_true, Nat.testBit_eq_decide_div_mod_eq]
    have := Nat.add_div_right u (Nat.two_pow_pos i); have := Nat.div_eq_of_lt hu
    rw [show (u + 2 ^ i) / 2 ^ i = 1 by omega]; rfl
  · simp only [h1, ite_false, Nat.testBit_eq_decide_div_mod_eq]
    by_cases hlt : i < n
    · have hpow : 2 ^ n = 2 ^ i * 2 ^ (n - i) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
      have hdiv : (u + 2 ^ n) / 2 ^ i = u / 2 ^ i + 2 ^ (n - i) := by
        rw [hpow]; exact Nat.add_mul_div_left u (2 ^ (n - i)) (Nat.two_pow_pos i)
      obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
      have heven : 2 ^ (n - i) % 2 = 0 := by rw [hk, Nat.pow_succ]; omega
      rw [hdiv, show (u / 2 ^ i + 2 ^ (n - i)) % 2 = (u / 2 ^ i) % 2 by omega]
    · have hpow2 : 2 ^ (n + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
      rw [Nat.div_eq_of_lt (by omega : u + 2 ^ n < 2 ^ i), Nat.div_eq_of_lt (by omega : u < 2 ^ i)]

/-- Bit `i` of `u % 2 ^ n` agrees with `u.testBit i` for `i < n` and is `false` otherwise. -/
theorem testBit_mod_two_pow_eq (u n i : Nat) :
    (u % 2 ^ n).testBit i = if i < n then u.testBit i else false := by
  rw [Nat.testBit_mod_two_pow]; by_cases h : i < n <;> simp [h]

private theorem eq_of_mod_and_testBit {n u w : Nat} (hu : u < 2 ^ (n + 1)) (hw : w < 2 ^ (n + 1))
    (hmod : u % 2 ^ n = w % 2 ^ n) (hbit : u.testBit n = w.testBit n) : u = w := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hlt : i < n
  · have h1 := congrArg (fun z => z.testBit i) hmod
    simpa [testBit_mod_two_pow_eq, hlt] using h1
  · by_cases heq : i = n
    · subst heq; exact hbit
    · rw [testBit_eq_false_of_lt_two_pow (n := n + 1) hu (by omega),
          testBit_eq_false_of_lt_two_pow (n := n + 1) hw (by omega)]

/-- Number of set bits among positions `0, ..., n - 1` of bitmask `m`. -/
def popcount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => popcount n m + if m.testBit n then 1 else 0

/-- `popcount n 0 = 0`. -/
@[simp] theorem popcount_zero (n : Nat) : popcount n 0 = 0 := by
  induction n with | zero => rfl | succ n ih => simp [popcount, ih]

/-- Congruence of `popcount` when two masks agree on all bits `< n`. -/
theorem popcount_congr {n m1 m2 : Nat} (h : ∀ i, i < n → m1.testBit i = m2.testBit i) :
    popcount n m1 = popcount n m2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [popcount, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

/-- Subadditivity of `popcount` under bitwise OR. -/
theorem popcount_or_le (n a b : Nat) : popcount n (a ||| b) ≤ popcount n a + popcount n b := by
  induction n with
  | zero => simp [popcount]
  | succ n ih => simp only [popcount, Nat.testBit_or]; cases a.testBit n <;> cases b.testBit n <;> simp <;> omega

/-- Monotonicity of `popcount` under `isSubmaskB`. -/
theorem popcount_le_of_submask {n u m : Nat} (h : isSubmaskB u m = true) :
    popcount n u ≤ popcount n m := by
  induction n with
  | zero => simp [popcount]
  | succ n ih =>
    simp only [popcount]
    cases hu : u.testBit n with
    | false => cases m.testBit n <;> simp <;> omega
    | true => simp [(isSubmaskB_iff_testBit u m).mp h n hu]; omega

/-- Popcount of a single bit `2 ^ s` (`s < n`) is `1`. -/
theorem popcount_two_pow {n s : Nat} (hs : s < n) : popcount n (2 ^ s) = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [popcount, Nat.testBit_two_pow]
    by_cases hsn : s = n
    · subst hsn
      rw [popcount_congr (m2 := 0) (fun i hi => by simp [Nat.ne_of_gt hi]), popcount_zero]; simp
    · simp only [hsn, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero]
      exact ih (by omega)

private def maskOfAssignAux {n : Nat} (x : Fin n → Bool) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk => maskOfAssignAux x k (Nat.le_of_succ_le hk) ||| if x ⟨k, hk⟩ then 2 ^ k else 0

/-- Bitmask representation `< 2 ^ n` of an assignment `x : Fin n → Bool`. -/
def maskOfAssign {n : Nat} (x : Fin n → Bool) : Nat :=
  maskOfAssignAux x n (Nat.le_refl n)

private theorem maskOfAssignAux_lt {n : Nat} (x : Fin n → Bool) (k : Nat) (hk : k ≤ n) :
    maskOfAssignAux x k hk < 2 ^ k := by
  induction k with
  | zero => simp [maskOfAssignAux]
  | succ k ih =>
    simp only [maskOfAssignAux]
    have hlt : maskOfAssignAux x k (Nat.le_of_succ_le hk) < 2 ^ (k + 1) :=
      Nat.lt_of_lt_of_le (ih (Nat.le_of_succ_le hk)) (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))
    have hbit : (if x ⟨k, hk⟩ then 2 ^ k else 0) < 2 ^ (k + 1) := by
      have hpow : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)
      cases x ⟨k, hk⟩ <;> simp <;> omega
    exact Nat.or_lt_two_pow hlt hbit

/-- `maskOfAssign x < 2 ^ n`. -/
theorem maskOfAssign_lt {n : Nat} (x : Fin n → Bool) : maskOfAssign x < 2 ^ n :=
  maskOfAssignAux_lt x n (Nat.le_refl n)

private theorem testBit_maskOfAssignAux {n : Nat} (x : Fin n → Bool) (k : Nat) (hk : k ≤ n)
    (i : Nat) :
    (maskOfAssignAux x k hk).testBit i =
      if h : i < k then x ⟨i, Nat.lt_of_lt_of_le h hk⟩ else false := by
  induction k with
  | zero => simp [maskOfAssignAux]
  | succ k ih =>
    simp only [maskOfAssignAux, Nat.testBit_or, ih (Nat.le_of_succ_le hk)]
    by_cases hlt : i < k
    · cases x ⟨k, hk⟩ <;> simp [hlt, Nat.lt_succ_of_lt hlt, Nat.ne_of_gt hlt]
    · by_cases heq : i = k
      · subst heq; cases hx : x ⟨i, hk⟩ <;> simp [hx]
      · cases x ⟨k, hk⟩ <;> simp [hlt, show ¬ (i < k + 1) by omega, Ne.symm heq]

/-- Bit `i` of `maskOfAssign x` equals `x i` for `i < n` and `false` otherwise. -/
theorem testBit_maskOfAssign {n : Nat} (x : Fin n → Bool) (i : Nat) :
    (maskOfAssign x).testBit i = if h : i < n then x ⟨i, h⟩ else false :=
  testBit_maskOfAssignAux x n (Nat.le_refl n) i

/-- Convert a bitmask `m` into an assignment `Fin n → Bool`. -/
def assignOfMask (n m : Nat) : Fin n → Bool := fun i => m.testBit i.val

/-- `assignOfMask n (maskOfAssign x) = x`. -/
@[simp] theorem assignOfMask_maskOfAssign {n : Nat} (x : Fin n → Bool) :
    assignOfMask n (maskOfAssign x) = x := by
  funext i; simp [assignOfMask, testBit_maskOfAssign, i.isLt]

/-- `maskOfAssign (assignOfMask n m) = m` for `m < 2 ^ n`. -/
theorem maskOfAssign_assignOfMask {n m : Nat} (hm : m < 2 ^ n) :
    maskOfAssign (assignOfMask n m) = m := by
  apply Nat.eq_of_testBit_eq; intro i; rw [testBit_maskOfAssign]
  by_cases hi : i < n
  · simp [hi, assignOfMask]
  · simp [hi, testBit_eq_false_of_lt_two_pow hm (Nat.le_of_not_lt hi)]

/-! ## Section 2: GF(2) Möbius Transform, ANF Uniqueness (Def. 1), and Degree (Def. 2) -/

private theorem isSubmaskB_split {n a b : Nat} (ha : a < 2 ^ (n + 1)) :
    isSubmaskB a b = ((!a.testBit n || b.testBit n) && isSubmaskB (a % 2 ^ n) (b % 2 ^ n)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', isSubmaskB_iff_testBit]
  constructor
  · intro h
    refine ⟨by cases h1 : a.testBit n with | false => left; rfl | true => right; exact h n h1,
      fun i hi => ?_⟩
    rw [testBit_mod_two_pow_eq] at hi
    by_cases hin : i < n
    · rw [testBit_mod_two_pow_eq]; simp [hin, h i (by simpa [hin] using hi)]
    · simp [hin] at hi
  · rintro ⟨htop, hlo⟩ i hi
    by_cases hin : i < n
    · have h1 := hlo i (by rw [testBit_mod_two_pow_eq]; simp [hin, hi])
      rw [testBit_mod_two_pow_eq] at h1; simpa [hin] using h1
    · by_cases heq : i = n
      · subst heq; rcases htop with h0 | h1
        · rw [h0] at hi; cases hi
        · exact h1
      · have hge : n + 1 ≤ i := by omega
        have := testBit_eq_false_of_lt_two_pow ha hge; rw [this] at hi; cases hi

/-- GF(2) interval cancellation: summing `[u ⊆ m ⊆ w]` over `m < 2 ^ n` equals `[u = w]`. -/
theorem xorRange_submask_interval :
    ∀ (n u w : Nat), u < 2 ^ n → w < 2 ^ n →
      xorRange (2 ^ n) (fun m => isSubmaskB u m && isSubmaskB m w) = decide (u = w)
  | 0, u, w, hu, hw => by
    have hu0 : u = 0 := by omega
    have hw0 : w = 0 := by omega
    subst hu0; subst hw0; rfl
  | n + 1, u, w, hu, hw => by
    rw [xorRange_pow2_succ]
    have hu0 : u % 2 ^ n < 2 ^ n := Nat.mod_lt u (Nat.two_pow_pos n)
    have hw0 : w % 2 ^ n < 2 ^ n := Nat.mod_lt w (Nat.two_pow_pos n)
    have hpow2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
    have hlow : xorRange (2 ^ n) (fun m => isSubmaskB u m && isSubmaskB m w) =
        (!u.testBit n &&
          xorRange (2 ^ n) (fun m => isSubmaskB (u % 2 ^ n) m && isSubmaskB m (w % 2 ^ n))) := by
      rw [← xorRange_and_left]
      exact xorRange_congr fun m hm => by
        rw [isSubmaskB_split hu, isSubmaskB_split (by omega : m < 2 ^ (n + 1)),
            Nat.mod_eq_of_lt hm, testBit_eq_false_of_lt_two_pow hm (Nat.le_refl n)]
        simp [Bool.and_assoc]
    have hhi : xorRange (2 ^ n) (fun m => isSubmaskB u (m + 2 ^ n) && isSubmaskB (m + 2 ^ n) w) =
        (w.testBit n &&
          xorRange (2 ^ n) (fun m => isSubmaskB (u % 2 ^ n) m && isSubmaskB m (w % 2 ^ n))) := by
      rw [← xorRange_and_left]
      exact xorRange_congr fun m hm => by
        have hmmod : (m + 2 ^ n) % 2 ^ n = m := by
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hm]
        rw [isSubmaskB_split hu, isSubmaskB_split (by omega : m + 2 ^ n < 2 ^ (n + 1)),
            hmmod, testBit_add_two_pow_of_lt hm]
        simp only [ite_true, Bool.or_true, Bool.true_and, Bool.not_true, Bool.false_or]
        cases w.testBit n <;> cases isSubmaskB (u % 2 ^ n) m <;>
          cases isSubmaskB m (w % 2 ^ n) <;> rfl
    rw [hlow, hhi, xorRange_submask_interval n (u % 2 ^ n) (w % 2 ^ n) hu0 hw0]
    cases hub : u.testBit n <;> cases hwb : w.testBit n
    · simp only [Bool.not_false, Bool.true_and, Bool.false_and, Bool.xor_false]
      by_cases heq : u % 2 ^ n = w % 2 ^ n
      · simp [eq_of_mod_and_testBit hu hw heq (by rw [hub, hwb])]
      · have hne : u ≠ w := fun h => heq (congrArg (· % 2 ^ n) h)
        simp [heq, hne]
    · have hne : u ≠ w := fun h => by rw [h, hwb] at hub; cases hub
      simp [hne]
    · have hne : u ≠ w := fun h => by rw [h, hwb] at hub; cases hub
      simp [hne]
    · simp only [Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_xor]
      by_cases heq : u % 2 ^ n = w % 2 ^ n
      · simp [eq_of_mod_and_testBit hu hw heq (by rw [hub, hwb])]
      · have hne : u ≠ w := fun h => heq (congrArg (· % 2 ^ n) h)
        simp [heq, hne]

/-- Evaluate the monomial `⋀_{i ∈ m} x_i` on assignment `x`. -/
def monomialEval {n : Nat} (m : Nat) (x : Fin n → Bool) : Bool :=
  isSubmaskB m (maskOfAssign x)

/-- Product of two monomials is the monomial of their bitwise OR. -/
theorem monomialEval_and {n : Nat} (m1 m2 : Nat) (x : Fin n → Bool) :
    (monomialEval m1 x && monomialEval m2 x) = monomialEval (m1 ||| m2) x := by
  simp [monomialEval, isSubmaskB_or_left]

/-- Evaluate an Algebraic Normal Form (ANF) given by coefficient table `c : Nat → Bool` (Def. 1). -/
def evalANF (n : Nat) (c : Nat → Bool) (x : Fin n → Bool) : Bool :=
  xorRange (2 ^ n) (fun m => c m && monomialEval m x)

/-- GF(2) Möbius transform extracting the ANF coefficient `a_m` of `f` (Def. 1). -/
def anfCoeff (n : Nat) (f : (Fin n → Bool) → Bool) (m : Nat) : Bool :=
  xorRange (2 ^ n) (fun u => isSubmaskB u m && f (assignOfMask n u))

/-- Every Boolean function `f : (Fin n → Bool) → Bool` equals its ANF (`evalANF n (anfCoeff n f)`). -/
theorem evalANF_anfCoeff (n : Nat) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    evalANF n (anfCoeff n f) x = f x := by
  unfold evalANF anfCoeff monomialEval
  rw [xorRange_congr (h := fun m => xorRange (2 ^ n) (fun u =>
        (isSubmaskB u m && isSubmaskB m (maskOfAssign x)) && f (assignOfMask n u)))
      (fun m _ => by
        rw [← xorRange_and_right]
        exact xorRange_congr fun u _ => by
          cases isSubmaskB u m <;> cases f (assignOfMask n u) <;>
            cases isSubmaskB m (maskOfAssign x) <;> rfl),
      xorRange_swap,
      xorRange_congr (h := fun u => decide (u = maskOfAssign x) && f (assignOfMask n u))
      (fun u hu => by
        rw [xorRange_and_right, xorRange_submask_interval n u (maskOfAssign x) hu (maskOfAssign_lt x)]),
      xorRange_indicator (maskOfAssign_lt x) (fun u => f (assignOfMask n u)),
      assignOfMask_maskOfAssign]

/-- Möbius left-inverse: `anfCoeff` recovers the exact coefficient table of `evalANF` on `m < 2^n`. -/
theorem anfCoeff_evalANF (n : Nat) (c : Nat → Bool) {m : Nat} (hm : m < 2 ^ n) :
    anfCoeff n (evalANF n c) m = c m := by
  unfold anfCoeff evalANF monomialEval
  rw [xorRange_congr (h := fun u => xorRange (2 ^ n) (fun k =>
        c k && (isSubmaskB k u && isSubmaskB u m)))
      (fun u hu => by
        rw [← xorRange_and_left]
        exact xorRange_congr fun k _ => by
          rw [maskOfAssign_assignOfMask hu]
          cases isSubmaskB u m <;> cases c k <;> cases isSubmaskB k u <;> rfl),
      xorRange_swap,
      xorRange_congr (h := fun k => decide (k = m) && c k)
      (fun k hk => by
        rw [xorRange_and_left, xorRange_submask_interval n k m hk hm, Bool.and_comm]),
      xorRange_indicator hm c]

/-- Uniqueness of ANF coefficients (Def. 1): equal evaluations imply identical ANF coefficients. -/
theorem anf_unique {n : Nat} {c1 c2 : Nat → Bool}
    (h : ∀ x, evalANF n c1 x = evalANF n c2 x) {m : Nat} (hm : m < 2 ^ n) :
    c1 m = c2 m := by
  have heq : evalANF n c1 = evalANF n c2 := funext h
  rw [← anfCoeff_evalANF n c1 hm, heq, anfCoeff_evalANF n c2 hm]

/-- `anfCoeff` of the constant function `const b`. -/
theorem anfCoeff_const (n : Nat) (b : Bool) {m : Nat} (hm : m < 2 ^ n) :
    anfCoeff n (fun _ => b) m = (decide (m = 0) && b) := by
  let c : Nat → Bool := fun k => decide (k = 0) && b
  have heval : evalANF n c = fun _ => b := by
    funext x; unfold evalANF monomialEval
    have hcongr : xorRange (2 ^ n) (fun k => c k && isSubmaskB k (maskOfAssign x)) =
        xorRange (2 ^ n) (fun k => decide (k = 0) && (b && isSubmaskB k (maskOfAssign x))) :=
      xorRange_congr fun k _ => by simp [c, Bool.and_assoc]
    rw [hcongr, xorRange_indicator (Nat.two_pow_pos n)]; simp
  rw [← heval, anfCoeff_evalANF n c hm]

/-- Single-variable monomial `2 ^ s` evaluates to `x s`. -/
theorem monomialEval_two_pow {n : Nat} (s : Fin n) (x : Fin n → Bool) :
    monomialEval (2 ^ s.val) x = x s := by
  unfold monomialEval; apply Bool.eq_iff_iff.mpr; rw [isSubmaskB_iff_testBit]
  constructor
  · intro h; have h1 := h s.val (by simp); rw [testBit_maskOfAssign] at h1
    simp only [s.isLt, dite_true] at h1; exact h1
  · intro hx i hi; rw [Nat.testBit_two_pow] at hi
    have hsi : s.val = i := by simpa using hi
    subst hsi; rw [testBit_maskOfAssign]; simp [s.isLt, hx]

/-- `anfCoeff` of a single variable `x_s`. -/
theorem anfCoeff_var {n : Nat} (s : Fin n) {m : Nat} (hm : m < 2 ^ n) :
    anfCoeff n (fun x => x s) m = decide (m = 2 ^ s.val) := by
  let c : Nat → Bool := fun k => decide (k = 2 ^ s.val)
  have hpow : 2 ^ s.val < 2 ^ n := Nat.pow_lt_pow_right (by omega) s.isLt
  have heval : evalANF n c = fun x => x s := by
    funext x; unfold evalANF
    rw [xorRange_indicator hpow (fun k => monomialEval k x), monomialEval_two_pow]
  rw [← heval, anfCoeff_evalANF n c hm]

/-- `anfCoeff` is GF(2)-linear under `Bool.xor`. -/
theorem anfCoeff_xor (n : Nat) (f g : (Fin n → Bool) → Bool) (m : Nat) :
    anfCoeff n (fun x => Bool.xor (f x) (g x)) m =
      Bool.xor (anfCoeff n f m) (anfCoeff n g m) := by
  unfold anfCoeff; rw [← xorRange_xor]
  apply xorRange_congr; intro u _; dsimp only
  cases isSubmaskB u m <;> cases f (assignOfMask n u) <;> cases g (assignOfMask n u) <;> rfl

/-- `anfCoeff` under negation flips only the constant term `m = 0`. -/
theorem anfCoeff_not (n : Nat) (f : (Fin n → Bool) → Bool) {m : Nat} (hm : m < 2 ^ n) :
    anfCoeff n (fun x => !(f x)) m = Bool.xor (decide (m = 0)) (anfCoeff n f m) := by
  have heq : (fun x => !(f x)) = (fun x => Bool.xor true (f x)) := by
    funext x; cases f x <;> rfl
  rw [heq, anfCoeff_xor, anfCoeff_const n true hm, Bool.and_true]

/-- Convolution formula for `anfCoeff` of a pointwise conjunction `f ∧ g`. -/
theorem anfCoeff_and (n : Nat) (f g : (Fin n → Bool) → Bool) {m : Nat} (hm : m < 2 ^ n) :
    anfCoeff n (fun x => f x && g x) m =
      xorRange (2 ^ n) (fun m1 => xorRange (2 ^ n) (fun m2 =>
        decide (m = (m1 ||| m2)) && anfCoeff n f m1 && anfCoeff n g m2)) := by
  let c : Nat → Bool := fun k => xorRange (2 ^ n) (fun m1 => xorRange (2 ^ n) (fun m2 =>
    decide (k = (m1 ||| m2)) && anfCoeff n f m1 && anfCoeff n g m2))
  have heval : evalANF n c = fun x => f x && g x := by
    funext x; rw [← evalANF_anfCoeff n f x, ← evalANF_anfCoeff n g x]; unfold evalANF
    rw [xorRange_congr (h := fun k => xorRange (2 ^ n) (fun m1 => xorRange (2 ^ n) (fun m2 =>
          (decide (k = (m1 ||| m2)) && anfCoeff n f m1 && anfCoeff n g m2) && monomialEval k x)))
        (fun k _ => by simp only [c, ← xorRange_and_right]),
        xorRange_swap,
        xorRange_congr (h := fun m1 => xorRange (2 ^ n) (fun m2 =>
          (anfCoeff n f m1 && anfCoeff n g m2) && monomialEval (m1 ||| m2) x))
        (fun m1 hm1 => by
          rw [xorRange_swap]
          exact xorRange_congr fun m2 hm2 => by
            rw [xorRange_congr (h := fun k => decide (k = (m1 ||| m2)) &&
                  ((anfCoeff n f m1 && anfCoeff n g m2) && monomialEval k x))
                (fun k _ => by
                  cases decide (k = (m1 ||| m2)) <;> cases anfCoeff n f m1 <;>
                    cases anfCoeff n g m2 <;> cases monomialEval k x <;> rfl),
                xorRange_indicator (Nat.or_lt_two_pow hm1 hm2)])]
    symm; rw [← xorRange_and_right]
    exact xorRange_congr fun m1 _ => by
      rw [← xorRange_and_left]
      exact xorRange_congr fun m2 _ => by
        rw [← monomialEval_and]
        cases anfCoeff n f m1 <;> cases anfCoeff n g m2 <;>
          cases monomialEval m1 x <;> cases monomialEval m2 x <;> rfl
  rw [← heval, anfCoeff_evalANF n c hm]

/-- Algebraic degree `deg(f) = max { popcount n m | m < 2^n, anfCoeff n f m = true }` (Def. 2). -/
def anfDeg (n : Nat) (f : (Fin n → Bool) → Bool) : Nat :=
  maxRange (2 ^ n) (fun m => if anfCoeff n f m then popcount n m else 0)

/-- `anfDeg n f ≤ d` iff every active monomial of `f` has popcount `≤ d`. -/
theorem anfDeg_le_iff {n d : Nat} {f : (Fin n → Bool) → Bool} :
    anfDeg n f ≤ d ↔ ∀ m, m < 2 ^ n → anfCoeff n f m = true → popcount n m ≤ d := by
  unfold anfDeg; rw [maxRange_le_iff]
  constructor
  · intro h m hm hcoeff; simpa [hcoeff] using h m hm
  · intro h m hm; cases hcoeff : anfCoeff n f m with
    | false => simp
    | true => simp [h m hm hcoeff]

/-- Every active monomial `m < 2^n` of `f` satisfies `popcount n m ≤ anfDeg n f`. -/
theorem popcount_le_anfDeg {n m : Nat} {f : (Fin n → Bool) → Bool}
    (hm : m < 2 ^ n) (hcoeff : anfCoeff n f m = true) :
    popcount n m ≤ anfDeg n f :=
  anfDeg_le_iff.mp (Nat.le_refl _) m hm hcoeff

/-- `anfDeg` of any constant function is `0`. -/
theorem anfDeg_const (n : Nat) (b : Bool) : anfDeg n (fun _ => b) = 0 := by
  apply Nat.eq_zero_of_le_zero; rw [anfDeg_le_iff]
  intro m hm hcoeff; rw [anfCoeff_const n b hm] at hcoeff
  have hm0 : m = 0 := by
    cases b with | false => simp at hcoeff | true => simpa using hcoeff
  subst hm0; simp

/-- `anfDeg` of a single variable `x_s` is `1`. -/
theorem anfDeg_var {n : Nat} (s : Fin n) : anfDeg n (fun x => x s) = 1 := by
  apply Nat.le_antisymm
  · rw [anfDeg_le_iff]; intro m hm hcoeff; rw [anfCoeff_var s hm] at hcoeff
    have heq : m = 2 ^ s.val := by simpa using hcoeff
    subst heq; rw [popcount_two_pow s.isLt]; exact Nat.le_refl 1
  · have hpow : 2 ^ s.val < 2 ^ n := Nat.pow_lt_pow_right (by omega) s.isLt
    have hle := popcount_le_anfDeg (f := fun x => x s) hpow (by rw [anfCoeff_var s hpow]; simp)
    rw [popcount_two_pow s.isLt] at hle; exact hle

/-- Negation preserves algebraic degree identically (`anfDeg (!f) = anfDeg f`). -/
theorem anfDeg_not (n : Nat) (f : (Fin n → Bool) → Bool) :
    anfDeg n (fun x => !(f x)) = anfDeg n f := by
  unfold anfDeg; apply maxRange_congr; intro m hm; rw [anfCoeff_not n f hm]
  by_cases hm0 : m = 0
  · subst hm0; simp
  · simp [hm0]

/-- Algebraic degree of `f ⊕ g` is at most `max (anfDeg f) (anfDeg g)`. -/
theorem anfDeg_xor_le (n : Nat) (f g : (Fin n → Bool) → Bool) :
    anfDeg n (fun x => Bool.xor (f x) (g x)) ≤ max (anfDeg n f) (anfDeg n g) := by
  rw [anfDeg_le_iff]; intro m hm hcoeff; rw [anfCoeff_xor] at hcoeff
  cases hf : anfCoeff n f m with
  | true => exact Nat.le_trans (popcount_le_anfDeg hm hf) (Nat.le_max_left _ _)
  | false =>
    rw [hf, Bool.false_xor] at hcoeff
    exact Nat.le_trans (popcount_le_anfDeg hm hcoeff) (Nat.le_max_right _ _)

/-- Algebraic degree of `f ∧ g` is at most `anfDeg f + anfDeg g`. -/
theorem anfDeg_and_le (n : Nat) (f g : (Fin n → Bool) → Bool) :
    anfDeg n (fun x => f x && g x) ≤ anfDeg n f + anfDeg n g := by
  rw [anfDeg_le_iff]; intro m hm hcoeff; rw [anfCoeff_and n f g hm] at hcoeff
  rcases exists_of_xorRange_eq_true hcoeff with ⟨m1, hm1, h1⟩
  rcases exists_of_xorRange_eq_true h1 with ⟨m2, hm2, h2⟩
  have hord : m = (m1 ||| m2) := by
    cases h : decide (m = (m1 ||| m2)) with
    | false => simp [h] at h2 | true => simpa using h
  have hf1 : anfCoeff n f m1 = true := by cases h : anfCoeff n f m1 <;> simp_all
  have hg2 : anfCoeff n g m2 = true := by cases h : anfCoeff n g m2 <;> simp_all
  rw [hord]
  exact Nat.le_trans (popcount_or_le n m1 m2)
    (Nat.add_le_add (popcount_le_anfDeg hm1 hf1) (popcount_le_anfDeg hm2 hg2))

/-! ## Section 3: Non-Monotone `{AND, XOR, NOT}` DAG Circuits (Def. 3) -/

/-- A single gate over `{const, ¬, ⊕, ∧}` referencing any of `w` previously available wires. -/
inductive GateOp (w : Nat) : Type
  | const (b : Bool) : GateOp w
  | not (a : Fin w) : GateOp w
  | xor (a b : Fin w) : GateOp w
  | and (a b : Fin w) : GateOp w
  deriving DecidableEq, Repr

namespace GateOp

/-- Evaluate a single gate given wire values `env : Fin w → Bool`. -/
def eval {w : Nat} (env : Fin w → Bool) : GateOp w → Bool
  | .const b => b
  | .not a => !(env a)
  | .xor a b => Bool.xor (env a) (env b)
  | .and a b => env a && env b

/-- Indicator `1` for an `AND` gate and `0` for free `{const, ¬, ⊕}` gates. -/
def isAnd {w : Nat} : GateOp w → Nat
  | .and _ _ => 1
  | _ => 0

/-- Remap wire references of a gate using `f : Fin w → Fin w'`. -/
def mapWires {w w' : Nat} (f : Fin w → Fin w') : GateOp w → GateOp w'
  | .const b => .const b
  | .not a => .not (f a)
  | .xor a b => .xor (f a) (f b)
  | .and a b => .and (f a) (f b)

/-- `mapWires` preserves `isAnd`. -/
@[simp] theorem isAnd_mapWires {w w' : Nat} (f : Fin w → Fin w') (g : GateOp w) :
    (g.mapWires f).isAnd = g.isAnd := by cases g <;> rfl

/-- Evaluating a remapped gate composes with `f`. -/
theorem eval_mapWires {w w' : Nat} (f : Fin w → Fin w') (env : Fin w' → Bool) (g : GateOp w) :
    (g.mapWires f).eval env = g.eval (fun i => env (f i)) := by cases g <;> rfl

end GateOp

/-- Structurally acyclic `{∧, ⊕, ¬}` straight-line program with `n` inputs and `k` gates. -/
inductive XorAndSLP (n : Nat) : Nat → Type
  | empty : XorAndSLP n 0
  | step {k : Nat} (prev : XorAndSLP n k) (g : GateOp (n + k)) : XorAndSLP n (k + 1)
  deriving DecidableEq, Repr

namespace XorAndSLP

/-- Number of `AND` gates in a straight-line program. -/
def andCount {n : Nat} : {k : Nat} → XorAndSLP n k → Nat
  | _, .empty => 0
  | _, .step prev g => prev.andCount + g.isAnd

/-- Evaluate all `n + k` wires (inputs `0..n-1` and gates `n..n+k-1`) on assignment `x`. -/
def evalAll {n : Nat} : {k : Nat} → XorAndSLP n k → (Fin n → Bool) → Fin (n + k) → Bool
  | 0, .empty, x, w => x ⟨w.val, w.isLt⟩
  | k + 1, .step prev g, x, w =>
    if h : w.val < n + k then prev.evalAll x ⟨w.val, h⟩ else g.eval (prev.evalAll x)

/-- Evaluating an input wire `i < n` always returns `x i`. -/
theorem evalAll_input {n : Nat} : {k : Nat} → (slp : XorAndSLP n k) →
    (x : Fin n → Bool) → (i : Fin n) →
    slp.evalAll x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n k)⟩ = x i
  | 0, .empty, _, _ => rfl
  | k + 1, .step prev _, x, i => by
    have hlt : i.val < n + k := Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n k)
    simp only [evalAll, hlt, dite_true]
    exact evalAll_input prev x i

/-- Evaluating an earlier wire `w < n + k` in `.step prev g` equals `prev.evalAll`. -/
theorem evalAll_step_old {n k : Nat} (prev : XorAndSLP n k) (g : GateOp (n + k))
    (x : Fin n → Bool) (w : Fin (n + (k + 1))) (hw : w.val < n + k) :
    (XorAndSLP.step prev g).evalAll x w = prev.evalAll x ⟨w.val, hw⟩ := by
  simp only [evalAll, hw, dite_true]

/-- Evaluating the newly appended gate wire `n + k` in `.step prev g`. -/
theorem evalAll_step_last {n k : Nat} (prev : XorAndSLP n k) (g : GateOp (n + k))
    (x : Fin n → Bool) (w : Fin (n + (k + 1))) (hw : ¬ w.val < n + k) :
    (XorAndSLP.step prev g).evalAll x w = g.eval (prev.evalAll x) := by
  simp only [evalAll, hw, dite_false]

/-- Shift wire references of a second SLP past `k1` existing gates (preserving inputs `< n`). -/
def shiftWire {n k1 j : Nat} (w : Fin (n + j)) : Fin (n + (k1 + j)) :=
  if h : w.val < n then ⟨w.val, by omega⟩ else ⟨w.val + k1, by omega⟩

/-- Append `s2` after `s1` on shared inputs `0..n-1`. -/
def append {n k1 : Nat} (s1 : XorAndSLP n k1) :
    {k2 : Nat} → XorAndSLP n k2 → XorAndSLP n (k1 + k2)
  | 0, .empty => s1
  | _ + 1, .step prev g => XorAndSLP.step (s1.append prev) (g.mapWires (shiftWire (k1 := k1)))

/-- `andCount` of `s1.append s2` is `s1.andCount + s2.andCount`. -/
theorem andCount_append {n k1 : Nat} (s1 : XorAndSLP n k1) :
    {k2 : Nat} → (s2 : XorAndSLP n k2) → (s1.append s2).andCount = s1.andCount + s2.andCount
  | 0, .empty => rfl
  | _ + 1, .step prev g => by
    simp only [append, andCount, GateOp.isAnd_mapWires, andCount_append s1 prev, Nat.add_assoc]

/-- Left wires of `s1.append s2` preserve `s1.evalAll`. -/
theorem evalAll_append_left {n k1 : Nat} (s1 : XorAndSLP n k1) :
    {k2 : Nat} → (s2 : XorAndSLP n k2) → (x : Fin n → Bool) → (w : Fin (n + k1)) →
      (s1.append s2).evalAll x ⟨w.val, by omega⟩ = s1.evalAll x w
  | 0, .empty, _, _ => rfl
  | k2 + 1, .step prev g, x, w => by
    have hlt : w.val < n + (k1 + k2) := by omega
    simp only [append]
    rw [evalAll_step_old _ _ _ _ hlt]
    exact evalAll_append_left s1 prev x w

/-- Shifted wires of `s2` inside `s1.append s2` preserve `s2.evalAll`. -/
theorem evalAll_append_right {n k1 : Nat} (s1 : XorAndSLP n k1) :
    {k2 : Nat} → (s2 : XorAndSLP n k2) → (x : Fin n → Bool) → (w : Fin (n + k2)) →
      (s1.append s2).evalAll x (shiftWire (k1 := k1) w) = s2.evalAll x w
  | 0, .empty, x, w => by
    have hlt : w.val < n := by omega
    have hsh : shiftWire (k1 := k1) w = ⟨w.val, by omega⟩ := by
      apply Fin.ext; unfold shiftWire; simp [hlt]
    rw [hsh]; exact evalAll_input s1 x ⟨w.val, hlt⟩
  | k2 + 1, .step prev g, x, w => by
    simp only [append]
    by_cases hw : w.val < n + k2
    · have hsh_lt : (shiftWire (k1 := k1) w).val < n + (k1 + k2) := by
        unfold shiftWire; by_cases hwn : w.val < n <;> simp [hwn] <;> omega
      rw [evalAll_step_old _ _ _ _ hsh_lt, evalAll_step_old _ _ _ _ hw]
      have hfin : (⟨(shiftWire (k1 := k1) w).val, hsh_lt⟩ : Fin (n + (k1 + k2))) =
          shiftWire (k1 := k1) ⟨w.val, hw⟩ := by
        apply Fin.ext; unfold shiftWire; by_cases hwn : w.val < n <;> simp [hwn]
      rw [hfin]
      exact evalAll_append_right s1 prev x ⟨w.val, hw⟩
    · have hsh_not : ¬ (shiftWire (k1 := k1) w).val < n + (k1 + k2) := by
        unfold shiftWire; by_cases hwn : w.val < n <;> simp [hwn] <;> omega
      rw [evalAll_step_last _ _ _ _ hsh_not, evalAll_step_last _ _ _ _ hw, GateOp.eval_mapWires]
      congr 1; funext i; exact evalAll_append_right s1 prev x i

end XorAndSLP

/-- A general non-monotone `{∧, ⊕, ¬}` DAG circuit with `n` inputs and arbitrary fan-out (Def. 3). -/
structure XorAndDAG (n : Nat) : Type where
  -- Number of internal gates in the topological straight-line program.
  numGates : Nat
  -- Acyclic sequence of `{const, ¬, ⊕, ∧}` gates.
  slp : XorAndSLP n numGates
  -- Designated output wire index.
  out : Fin (n + numGates)
  deriving DecidableEq, Repr

namespace XorAndDAG

/-- Evaluate a `XorAndDAG n` on an assignment `x : Fin n → Bool`. -/
def eval {n : Nat} (d : XorAndDAG n) (x : Fin n → Bool) : Bool := d.slp.evalAll x d.out
/-- Total number of `AND` gates in `d`. -/
def andCount {n : Nat} (d : XorAndDAG n) : Nat := d.slp.andCount
/-- Constant Boolean DAG with `0` AND gates. -/
def const (n : Nat) (b : Bool) : XorAndDAG n := ⟨1, .step .empty (.const b), ⟨n, by omega⟩⟩
/-- Evaluation of `XorAndDAG.const`. -/
@[simp] theorem eval_const (n : Nat) (b : Bool) (x : Fin n → Bool) : (const n b).eval x = b :=
  XorAndSLP.evalAll_step_last .empty (.const b) x ⟨n, by omega⟩ (Nat.lt_irrefl _)
/-- `andCount` of `XorAndDAG.const` is `0`. -/
@[simp] theorem andCount_const (n : Nat) (b : Bool) : (const n b).andCount = 0 := rfl
/-- Single-variable DAG with `0` AND gates. -/
def var {n : Nat} (i : Fin n) : XorAndDAG n := ⟨0, .empty, ⟨i.val, i.isLt⟩⟩
/-- Evaluation of `XorAndDAG.var`. -/
@[simp] theorem eval_var {n : Nat} (i : Fin n) (x : Fin n → Bool) : (var i).eval x = x i := rfl
/-- `andCount` of `XorAndDAG.var` is `0`. -/
@[simp] theorem andCount_var {n : Nat} (i : Fin n) : (var i).andCount = 0 := rfl
/-- Negate the output of a DAG using `0` additional AND gates. -/
def not {n : Nat} (d : XorAndDAG n) : XorAndDAG n :=
  ⟨d.numGates + 1, .step d.slp (.not d.out), ⟨n + d.numGates, Nat.lt_succ_self _⟩⟩
/-- Evaluation of `XorAndDAG.not`. -/
@[simp] theorem eval_not {n : Nat} (d : XorAndDAG n) (x : Fin n → Bool) : d.not.eval x = !(d.eval x) :=
  XorAndSLP.evalAll_step_last d.slp (.not d.out) x ⟨n + d.numGates, Nat.lt_succ_self _⟩ (Nat.lt_irrefl _)
/-- `andCount` of `XorAndDAG.not` equals `d.andCount`. -/
@[simp] theorem andCount_not {n : Nat} (d : XorAndDAG n) : d.not.andCount = d.andCount := Nat.add_zero _
/-- Combine two DAGs with a free `XOR` gate (`0` additional AND gates). -/
def xor {n : Nat} (d1 d2 : XorAndDAG n) : XorAndDAG n :=
  ⟨d1.numGates + d2.numGates + 1,
   .step (d1.slp.append d2.slp) (.xor ⟨d1.out.val, by omega⟩
     (XorAndSLP.shiftWire (k1 := d1.numGates) d2.out)),
   ⟨n + (d1.numGates + d2.numGates), Nat.lt_succ_self _⟩⟩
/-- Evaluation of `XorAndDAG.xor`. -/
@[simp] theorem eval_xor {n : Nat} (d1 d2 : XorAndDAG n) (x : Fin n → Bool) :
    (d1.xor d2).eval x = Bool.xor (d1.eval x) (d2.eval x) := by
  unfold xor eval
  rw [XorAndSLP.evalAll_step_last _ _ _ _ (Nat.lt_irrefl _), GateOp.eval,
      XorAndSLP.evalAll_append_left, XorAndSLP.evalAll_append_right]
/-- `andCount` of `XorAndDAG.xor` is `d1.andCount + d2.andCount`. -/
@[simp] theorem andCount_xor {n : Nat} (d1 d2 : XorAndDAG n) :
    (d1.xor d2).andCount = d1.andCount + d2.andCount := by
  simp [xor, andCount, XorAndSLP.andCount, XorAndSLP.andCount_append, GateOp.isAnd]

/-- Combine two DAGs with an `AND` gate (`+ 1` AND gate). -/
def and {n : Nat} (d1 d2 : XorAndDAG n) : XorAndDAG n :=
  ⟨d1.numGates + d2.numGates + 1,
   .step (d1.slp.append d2.slp) (.and ⟨d1.out.val, by omega⟩
     (XorAndSLP.shiftWire (k1 := d1.numGates) d2.out)),
   ⟨n + (d1.numGates + d2.numGates), Nat.lt_succ_self _⟩⟩

/-- Evaluation of `XorAndDAG.and`. -/
@[simp] theorem eval_and {n : Nat} (d1 d2 : XorAndDAG n) (x : Fin n → Bool) :
    (d1.and d2).eval x = (d1.eval x && d2.eval x) := by
  unfold and eval
  rw [XorAndSLP.evalAll_step_last _ _ _ _ (Nat.lt_irrefl _), GateOp.eval,
      XorAndSLP.evalAll_append_left, XorAndSLP.evalAll_append_right]

/-- `andCount` of `XorAndDAG.and` is `d1.andCount + d2.andCount + 1`. -/
@[simp] theorem andCount_and {n : Nat} (d1 d2 : XorAndDAG n) :
    (d1.and d2).andCount = d1.andCount + d2.andCount + 1 := by
  simp [and, andCount, XorAndSLP.andCount, XorAndSLP.andCount_append, GateOp.isAnd]

private def monomialDAGAux {n : Nat} (m : Nat) : (k : Nat) → k ≤ n → XorAndDAG n
  | 0, _ => const n true
  | k + 1, hk =>
    let rest := monomialDAGAux m k (Nat.le_of_succ_le hk)
    if m.testBit k then (var ⟨k, hk⟩).and rest else rest

private theorem eval_monomialDAGAux {n : Nat} (m : Nat) (k : Nat) (hk : k ≤ n) (x : Fin n → Bool) :
    (monomialDAGAux m k hk).eval x = isSubmaskB (m % 2 ^ k) (maskOfAssign x) := by
  induction k with
  | zero => simp [monomialDAGAux, Nat.mod_one]
  | succ k ih =>
    simp only [monomialDAGAux]; have hprev := ih (Nat.le_of_succ_le hk)
    have hsplit : m % 2 ^ (k + 1) = (if m.testBit k then 2 ^ k else 0) ||| (m % 2 ^ k) := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or, testBit_mod_two_pow_eq, testBit_mod_two_pow_eq]
      by_cases hlt : i < k
      · cases m.testBit k <;> simp [hlt, Nat.lt_succ_of_lt hlt, Nat.ne_of_gt hlt]
      · by_cases heq : i = k
        · subst heq; cases m.testBit i <;> simp
        · cases m.testBit k <;> simp [hlt, show ¬ (i < k + 1) by omega, Ne.symm heq]
    rw [hsplit, isSubmaskB_or_left]
    cases hbit : m.testBit k with
    | false => simp [hprev]
    | true =>
      simp only [ite_true, eval_and, eval_var, hprev]
      exact congrArg (· && _) (monomialEval_two_pow ⟨k, Nat.lt_of_succ_le hk⟩ x).symm

private def anfDAGAux (n : Nat) (c : Nat → Bool) : Nat → XorAndDAG n
  | 0 => const n false
  | k + 1 =>
    let rest := anfDAGAux n c k
    if c k then rest.xor (monomialDAGAux k n (Nat.le_refl n)) else rest

private theorem eval_anfDAGAux (n : Nat) (c : Nat → Bool) {k : Nat} (hk : k ≤ 2 ^ n)
    (x : Fin n → Bool) :
    (anfDAGAux n c k).eval x = xorRange k (fun m => c m && monomialEval m x) := by
  induction k with
  | zero => simp [anfDAGAux]
  | succ k ih =>
    simp only [anfDAGAux, xorRange_succ]; have hrec := ih (Nat.le_of_succ_le hk)
    cases hck : c k with
    | false => simp [hrec]
    | true =>
      simp only [ite_true, eval_xor, hrec, eval_monomialDAGAux, Bool.true_and, monomialEval]
      rw [Nat.mod_eq_of_lt (by omega)]

/-- Every Boolean function `f : (Fin n → Bool) → Bool` is computed by a `XorAndDAG n`. -/
theorem exists_dag_of_boolFn {n : Nat} (f : (Fin n → Bool) → Bool) :
    ∃ d : XorAndDAG n, d.eval = f := by
  refine ⟨anfDAGAux n (anfCoeff n f) (2 ^ n), ?_⟩
  funext x; rw [eval_anfDAGAux n (anfCoeff n f) (Nat.le_refl _) x]; exact evalANF_anfCoeff n f x

end XorAndDAG

/-- Predicate asserting that `f` has multiplicative complexity at most `k` (`c_∧(f) ≤ k`). -/
def HasMultCompLe {n : Nat} (f : (Fin n → Bool) → Bool) (k : Nat) : Prop :=
  ∃ d : XorAndDAG n, d.eval = f ∧ d.andCount ≤ k

/-- Every Boolean function has some finite multiplicative complexity upper bound. -/
theorem exists_hasMultCompLe {n : Nat} (f : (Fin n → Bool) → Bool) :
    ∃ k, HasMultCompLe f k := by
  rcases XorAndDAG.exists_dag_of_boolFn f with ⟨d, hd⟩
  exact ⟨d.andCount, d, hd, Nat.le_refl _⟩

private noncomputable def findLeastAux (P : Nat → Prop) : Nat → Nat → Nat
  | 0, cur => cur
  | fuel + 1, cur =>
    letI := Classical.propDecidable (P cur)
    if P cur then cur else findLeastAux P fuel (cur + 1)

private theorem findLeastAux_spec (P : Nat → Prop) :
    ∀ (fuel cur : Nat), P (cur + fuel) →
      P (findLeastAux P fuel cur) ∧ ∀ m, cur ≤ m → P m → findLeastAux P fuel cur ≤ m
  | 0, cur, h => ⟨by simpa [findLeastAux] using h, fun _ hm _ => hm⟩
  | fuel + 1, cur, h => by
    unfold findLeastAux
    split
    · rename_i hp; exact ⟨hp, fun _ hm _ => hm⟩
    · rename_i hp
      have h' : P ((cur + 1) + fuel) := by
        rw [show (cur + 1) + fuel = cur + (fuel + 1) by omega]; exact h
      rcases findLeastAux_spec P fuel (cur + 1) h' with ⟨hP, hmin⟩
      refine ⟨hP, fun m hm hPm => ?_⟩
      by_cases hmeq : m = cur
      · subst hmeq; exact absurd hPm hp
      · exact hmin m (by omega) hPm

/-- Exact multiplicative complexity `c_∧(f)` of a Boolean function `f` (Def. 3). -/
noncomputable def multComp {n : Nat} (f : (Fin n → Bool) → Bool) : Nat :=
  findLeastAux (HasMultCompLe f) (Classical.choose (exists_hasMultCompLe f)) 0

/-- `f` admits a DAG with at most `multComp f` AND gates. -/
theorem hasMultCompLe_multComp {n : Nat} (f : (Fin n → Bool) → Bool) :
    HasMultCompLe f (multComp f) := by
  unfold multComp
  exact (findLeastAux_spec (HasMultCompLe f) _ 0
    (by simpa using Classical.choose_spec (exists_hasMultCompLe f))).1

/-- Any DAG upper bound `HasMultCompLe f k` implies `multComp f ≤ k`. -/
theorem multComp_le_of_hasMultCompLe {n k : Nat} {f : (Fin n → Bool) → Bool}
    (h : HasMultCompLe f k) : multComp f ≤ k := by
  unfold multComp
  exact (findLeastAux_spec (HasMultCompLe f) _ 0
    (by simpa using Classical.choose_spec (exists_hasMultCompLe f))).2 k (Nat.zero_le k) h

/-- Any universal DAG lower bound implies `k ≤ multComp f`. -/
theorem le_multComp_of_forall {n k : Nat} {f : (Fin n → Bool) → Bool}
    (h : ∀ d : XorAndDAG n, d.eval = f → k ≤ d.andCount) : k ≤ multComp f := by
  rcases hasMultCompLe_multComp f with ⟨d, hd, hle⟩
  exact Nat.le_trans (h d hd) hle

/-- Matching upper and lower bounds determine `multComp f` uniquely. -/
theorem multComp_eq_of_bounds {n k : Nat} {f : (Fin n → Bool) → Bool}
    (hup : HasMultCompLe f k)
    (hlo : ∀ d : XorAndDAG n, d.eval = f → k ≤ d.andCount) : multComp f = k :=
  Nat.le_antisymm (multComp_le_of_hasMultCompLe hup) (le_multComp_of_forall hlo)

/-! ## Section 4: Self-Contained Schnorr DAG Lower Bound (Lemma 1) -/

/-- Product (conjunction) of a list of wire evaluations in a straight-line program. -/
def prodWires {n k : Nat} (slp : XorAndSLP n k) (L : List (Fin (n + k)))
    (x : Fin n → Bool) : Bool :=
  L.foldr (fun w acc => slp.evalAll x w && acc) true

/-- `prodWires` over the empty list is the constant `true`. -/
@[simp] theorem prodWires_nil {n k : Nat} (slp : XorAndSLP n k) (x : Fin n → Bool) :
    prodWires slp [] x = true := rfl

/-- `prodWires` over `w :: L` conjoins `slp.evalAll x w` with `prodWires slp L x`. -/
@[simp] theorem prodWires_cons {n k : Nat} (slp : XorAndSLP n k)
    (w : Fin (n + k)) (L : List (Fin (n + k))) (x : Fin n → Bool) :
    prodWires slp (w :: L) x = (slp.evalAll x w && prodWires slp L x) := rfl

private def splitLastWire {n k : Nat} : List (Fin (n + (k + 1))) → Bool × List (Fin (n + k))
  | [] => (false, [])
  | w :: rest =>
    let (hasLast, prevWires) := splitLastWire rest
    if h : w.val < n + k then (hasLast, ⟨w.val, h⟩ :: prevWires) else (true, prevWires)

private theorem splitLastWire_length {n k : Nat} (L : List (Fin (n + (k + 1)))) :
    (splitLastWire L).2.length + (if (splitLastWire L).1 then 1 else 0) ≤ L.length := by
  induction L with
  | nil => simp [splitLastWire]
  | cons w rest ih =>
    simp only [splitLastWire]
    by_cases h : w.val < n + k
    · simp only [h, dite_true, List.length_cons]
      cases h1 : (splitLastWire rest).1 <;> simp_all <;> omega
    · simp only [h, dite_false, List.length_cons]
      cases h1 : (splitLastWire rest).1 <;> simp_all <;> omega

private theorem prodWires_step_split {n k : Nat} (prev : XorAndSLP n k) (g : GateOp (n + k))
    (L : List (Fin (n + (k + 1)))) (x : Fin n → Bool) :
    prodWires (.step prev g) L x =
      if (splitLastWire L).1 then g.eval (prev.evalAll x) && prodWires prev (splitLastWire L).2 x
      else prodWires prev (splitLastWire L).2 x := by
  induction L with
  | nil => simp [splitLastWire]
  | cons w rest ih =>
    simp only [prodWires_cons, splitLastWire]
    by_cases h : w.val < n + k
    · simp only [h, dite_true, prodWires_cons]; rw [XorAndSLP.evalAll_step_old prev g x w h, ih]
      cases (splitLastWire rest).1 <;> simp [Bool.and_left_comm]
    · simp only [h, dite_false, ite_true]; rw [XorAndSLP.evalAll_step_last prev g x w h, ih]
      cases (splitLastWire rest).1 <;> simp

/-- Schnorr's subset-product topological invariant: for any straight-line program `slp` and any
list `L` of wires, `anfDeg n (prodWires slp L) ≤ slp.andCount + L.length`. -/
theorem deg_prodWires_le {n : Nat} : {k : Nat} → (slp : XorAndSLP n k) →
    (L : List (Fin (n + k))) → anfDeg n (prodWires slp L) ≤ slp.andCount + L.length
  | 0, .empty, L => by
    induction L with
    | nil =>
      have h : prodWires (XorAndSLP.empty (n := n)) [] = fun _ => true := rfl
      rw [h, anfDeg_const]; exact Nat.zero_le _
    | cons w rest ih =>
      have hfun : prodWires (XorAndSLP.empty (n := n)) (w :: rest) =
          fun x => x ⟨w.val, w.isLt⟩ && prodWires XorAndSLP.empty rest x := rfl
      rw [hfun]
      have hdeg := anfDeg_and_le n (fun x => x ⟨w.val, w.isLt⟩) (prodWires XorAndSLP.empty rest)
      have hvar := anfDeg_var (n := n) ⟨w.val, w.isLt⟩
      simp only [XorAndSLP.andCount, List.length_cons] at ih ⊢; omega
  | k + 1, .step prev g, L => by
    have hsplit := prodWires_step_split prev g L; have hlen := splitLastWire_length L
    cases hhas : (splitLastWire L).1 with
    | false =>
      rw [show prodWires (.step prev g) L = prodWires prev (splitLastWire L).2 from
        funext fun x => by simpa [hhas] using hsplit x]
      have ih := deg_prodWires_le prev (splitLastWire L).2
      simp only [hhas, Bool.false_eq_true, ite_false, Nat.add_zero] at hlen
      simp only [XorAndSLP.andCount]; omega
    | true =>
      have hlen1 : (splitLastWire L).2.length + 1 ≤ L.length := by simpa [hhas] using hlen
      rw [show prodWires (.step prev g) L =
        fun x => g.eval (prev.evalAll x) && prodWires prev (splitLastWire L).2 x from
        funext fun x => by simpa [hhas] using hsplit x]
      cases g with
      | const b =>
        cases b with
        | false =>
          rw [show (fun x => (GateOp.const false).eval (prev.evalAll x) &&
            prodWires prev (splitLastWire L).2 x) = fun _ => false from funext fun _ => rfl,
            anfDeg_const]; exact Nat.zero_le _
        | true =>
          rw [show (fun x => (GateOp.const true).eval (prev.evalAll x) &&
            prodWires prev (splitLastWire L).2 x) = prodWires prev (splitLastWire L).2 from
            funext fun x => by simp [GateOp.eval]]
          have ih := deg_prodWires_le prev (splitLastWire L).2
          simp only [XorAndSLP.andCount, GateOp.isAnd]; omega
      | not a =>
        rw [show (fun x => (GateOp.not a).eval (prev.evalAll x) &&
            prodWires prev (splitLastWire L).2 x) =
            fun x => Bool.xor (prodWires prev (splitLastWire L).2 x)
              (prodWires prev (a :: (splitLastWire L).2) x) from funext fun x => by
            simp only [GateOp.eval, prodWires_cons]
            cases prev.evalAll x a <;> cases prodWires prev (splitLastWire L).2 x <;> rfl]
        have hxor := anfDeg_xor_le n (prodWires prev (splitLastWire L).2)
          (prodWires prev (a :: (splitLastWire L).2))
        have ih1 := deg_prodWires_le prev (splitLastWire L).2
        have ih2 := deg_prodWires_le prev (a :: (splitLastWire L).2)
        simp only [List.length_cons] at ih2; simp only [XorAndSLP.andCount, GateOp.isAnd]; omega
      | xor a b =>
        rw [show (fun x => (GateOp.xor a b).eval (prev.evalAll x) &&
            prodWires prev (splitLastWire L).2 x) =
            fun x => Bool.xor (prodWires prev (a :: (splitLastWire L).2) x)
              (prodWires prev (b :: (splitLastWire L).2) x) from funext fun x => by
            simp only [GateOp.eval, prodWires_cons]
            cases prev.evalAll x a <;> cases prev.evalAll x b <;>
              cases prodWires prev (splitLastWire L).2 x <;> rfl]
        have hxor := anfDeg_xor_le n (prodWires prev (a :: (splitLastWire L).2))
          (prodWires prev (b :: (splitLastWire L).2))
        have ih1 := deg_prodWires_le prev (a :: (splitLastWire L).2)
        have ih2 := deg_prodWires_le prev (b :: (splitLastWire L).2)
        simp only [List.length_cons] at ih1 ih2; simp only [XorAndSLP.andCount, GateOp.isAnd]; omega
      | and a b =>
        rw [show (fun x => (GateOp.and a b).eval (prev.evalAll x) &&
            prodWires prev (splitLastWire L).2 x) =
            prodWires prev (a :: b :: (splitLastWire L).2) from funext fun x => by
            simp only [GateOp.eval, prodWires_cons, Bool.and_assoc]]
        have ih := deg_prodWires_le prev (a :: b :: (splitLastWire L).2)
        simp only [List.length_cons] at ih; simp only [XorAndSLP.andCount, GateOp.isAnd]; omega

/-- Schnorr's Lemma 1 (DAG form): every `{∧, ⊕, ¬}` DAG satisfies `anfDeg n d.eval ≤ d.andCount + 1`. -/
theorem anfDeg_le_andCount_add_one {n : Nat} (d : XorAndDAG n) :
    anfDeg n d.eval ≤ d.andCount + 1 := by
  rw [show d.eval = prodWires d.slp [d.out] from funext fun x => by simp [XorAndDAG.eval, prodWires]]
  simpa [XorAndDAG.andCount] using deg_prodWires_le d.slp [d.out]
/-- Schnorr's Lemma 1 (subtraction form): `anfDeg n d.eval - 1 ≤ d.andCount`. -/
theorem anfDeg_sub_one_le_andCount {n : Nat} (d : XorAndDAG n) :
    anfDeg n d.eval - 1 ≤ d.andCount := by have h := anfDeg_le_andCount_add_one d; omega
/-- Schnorr's Lemma 1 (Proposition 3.8 of Schnorr 1988): `deg(f) - 1 ≤ c_∧(f)` for every `f`. -/
theorem anfDeg_sub_one_le_multComp {n : Nat} (f : (Fin n → Bool) → Bool) :
    anfDeg n f - 1 ≤ multComp f :=
  le_multComp_of_forall fun d hd => by rw [← hd]; exact anfDeg_sub_one_le_andCount d
/-- Shared-fanout DAG witness `g_1 = x_0 ∧ x_1`, `g_2 = (g_1 ⊕ x_2) ∧ (g_1 ⊕ x_3)` (2 AND gates). -/
def sharedFanoutWitnessDAG : XorAndDAG 4 :=
  let s1 : XorAndSLP 4 1 := .step .empty (.and ⟨0, by omega⟩ ⟨1, by omega⟩)
  let s2 : XorAndSLP 4 2 := .step s1 (.xor ⟨4, by omega⟩ ⟨2, by omega⟩)
  let s3 : XorAndSLP 4 3 := .step s2 (.xor ⟨4, by omega⟩ ⟨3, by omega⟩)
  ⟨4, .step s3 (.and ⟨5, by omega⟩ ⟨6, by omega⟩), ⟨7, by omega⟩⟩
/-- The shared-fanout DAG witness uses `2` AND gates and achieves exact degree `3 = 2 + 1`,
illustrating how GF(2) idempotence `g_1^2 = g_1` enforces Schnorr's bound on fan-out > 1 DAGs. -/
theorem sharedFanoutWitnessDAG_tight :
    sharedFanoutWitnessDAG.andCount = 2 ∧ anfDeg 4 sharedFanoutWitnessDAG.eval = 3 :=
  ⟨rfl, by decide⟩

end PNP.HanerS22ANFAndSchnorrLBCore
