/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# `DLOGTIME`-Uniform Circuit Families, `Bit` Arithmetic, & Connection Languages (`PNP.BIS90DlogtimeUniformityCore`)

This module develops the computational and circuit-uniformity core for the descriptive-complexity
characterization of `DLOGTIME`-uniform circuit classes within `NC¹` by David A. Mix Barrington,
Neil Immerman, and Howard Straubing (*On uniformity within `NC¹`*, *Journal of Computer and System
Sciences* 41(3):274–306, 1990, `doi:10.1016/0022-0000(90)90022-d`; *SCT '88*, pp. 47–59,
`doi:10.1109/sct.1988.5262`):

1. **Binary `Bit(i, j)` Predicate & Carry-Chain Arithmetic (`Section 1`):**
   - Defines `bitPred i j := ((i >>> j) &&& 1) == 1`, proves exact equivalence with `Nat.testBit`
     and `(i / 2 ^ j) % 2 = 1`, binary extensionality (`nat_ext_bitPred`), and shift/power-of-two
     identities.
   - Proves the exact carry-chain characterization of binary addition (`add_iff_carry_chain`,
     with carry integer strictly `< n` whenever `x + y = z < n`) and column-sum carry-telescoping
     characterization of binary multiplication (`mul_iff_col_carry_chain`), providing the
     arithmetic foundation for `FO[<, Bit]` definability of `PLUS` and `TIMES`.
   - Defines big-endian polynomial gate-index tuple encoding `encodeTuple` / `decodeTuple` between
     `(Fin k → Fin n)` and `Fin (n ^ k)` with exact round-trip proofs.
2. **Random-Access `DLOGTIME` Verifier Model (`Section 2`):**
   - Defines deterministic multi-tape random-access `O(log n)`-time machines (`DlogtimeMachine k`)
     over bi-infinite binary work/index tapes with `O(log n)` step budget
     `timeCoeff * (Nat.log2 n + 1) + timeConst`.
   - Proves that `bitPred`, equality, `<`, and constant comparisons lie in `InDlogtimePred`,
     together with structural closure under constants, Boolean connectives, coordinate reindexing,
     and finite conjunctions/disjunctions.
3. **Unbounded-Fan-In & Bounded-Fan-In Circuit Families, `L_DC`, and `L_EC` (`Section 3`):**
   - Formalizes `BISCircuit n` over `{const, input, neg, andG, orG, majG, modG m}`, acyclicity
     (`WellFormed`), exact evaluation (`eval`), and gate depth (`depth`).
   - Defines the Direct Connection Language (`DirectConnectionLang`, `L_DC`) and the Extended
     Connection Language (`ExtendedConnectionLang`, `L_EC`) for bounded-fan-in `NC¹` circuits,
     plus `DLOGTIME`-uniform classes `InDlogtimeAC0`, `InDlogtimeAC0Mod`, `InDlogtimeTC0`, and
     `InDlogtimeNC1`.
4. **`DLOGTIME`-Uniform `AC⁰` Structural Closure Properties (`Section 4`):**
   - Proves closure of `InDlogtimeAC0` under negation (`dlogtimeAC0_closed_neg`), conjunction
     (`dlogtimeAC0_closed_and`), disjunction (`dlogtimeAC0_closed_or`), constant-depth composition
     (`dlogtimeAC0_closed_compose`), and `DLOGTIME`-computable input projections
     (`dlogtimeAC0_closed_proj`), plus inclusions `AC⁰ ⊆ AC⁰[m]` and `AC⁰ ⊆ TC⁰`.
-/

namespace PNP.BIS90DlogtimeUniformityCore

/-! ## Section 1: Binary `Bit(i, j)` Predicate, Carry-Chain Arithmetic, & Tuple Encoding -/

/-- The binary bit predicate `Bit(i, j)`: `true` iff bit `j` (0-indexed from LSB) of `i` is `1`. -/
def bitPred (i j : Nat) : Bool :=
  ((i >>> j) &&& 1) == 1

/-- Bit length `⌊log₂ n⌋ + 1` sufficient to represent every index `< n` in binary. -/
def bitLen (n : Nat) : Nat :=
  Nat.log2 n + 1

/-- Every natural number satisfies `n < 2 ^ n`. -/
theorem nat_lt_two_pow_self : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := nat_lt_two_pow_self n
      rw [Nat.pow_succ, Nat.mul_two]
      omega

/-- For every `n ≥ 1`, `n ≤ 2 ^ (n - 1)`. -/
theorem nat_le_two_pow_pred {n : Nat} (hn : 1 ≤ n) : n ≤ 2 ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ m =>
      simp only [Nat.add_sub_cancel]
      exact nat_lt_two_pow_self m

/-- Every natural number `n` is strictly less than `2 ^ bitLen n`. -/
theorem lt_two_pow_bitLen (n : Nat) : n < 2 ^ bitLen n :=
  Nat.lt_log2_self

/-- Exact equivalence between `bitPred i j` and Lean's `Nat.testBit i j`. -/
theorem bitPred_eq_testBit (i j : Nat) : bitPred i j = Nat.testBit i j := by
  unfold bitPred Nat.testBit
  simp only [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  have hlt : (i / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h : (i / 2 ^ j) % 2 = 1
  · simp [h]
  · have h0 : (i / 2 ^ j) % 2 = 0 := by omega
    simp [h0]

/-- Exact division-and-modulo characterization of `bitPred i j`. -/
theorem bitPred_eq_div_mod (i j : Nat) : bitPred i j = decide ((i / 2 ^ j) % 2 = 1) := by
  rw [bitPred_eq_testBit, Nat.testBit_eq_decide_div_mod_eq]

/-- Bit `j` of `i` is `false` whenever `i < 2 ^ b` and `b ≤ j`. -/
theorem bitPred_eq_false_of_lt_pow {i b j : Nat} (hi : i < 2 ^ b) (hbj : b ≤ j) :
    bitPred i j = false := by
  rw [bitPred_eq_div_mod]
  have hpow : 2 ^ b ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hbj
  have hdiv : i / 2 ^ j = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hi hpow)
  simp [hdiv]

/-- Bit `j` of `2 ^ k` is `true` iff `j = k`. -/
theorem bitPred_two_pow (k j : Nat) : bitPred (2 ^ k) j = decide (j = k) := by
  rw [bitPred_eq_testBit, Nat.testBit_two_pow]
  by_cases h : j = k
  · subst h; simp
  · have hne : k ≠ j := fun hc => h hc.symm
    simp [h, hne]

/-- Bit `j` of `x * 2 ^ q` equals `q ≤ j && bitPred x (j - q)`. -/
theorem bitPred_mul_two_pow (x q j : Nat) :
    bitPred (x * 2 ^ q) j = (decide (q ≤ j) && bitPred x (j - q)) := by
  rw [bitPred_eq_div_mod, bitPred_eq_div_mod]
  by_cases hqj : q ≤ j
  · have hsplit : 2 ^ j = 2 ^ q * 2 ^ (j - q) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hqj]
    rw [hsplit, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos q)]
    simp [hqj]
  · have hjq : j < q := Nat.lt_of_not_ge hqj
    have hsplit : 2 ^ q = 2 ^ j * 2 ^ (q - j) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hjq)]
    have hpos : 0 < q - j := Nat.sub_pos_of_lt hjq
    have heven : 2 ∣ 2 ^ (q - j) := by
      cases hsub : q - j with
      | zero => omega
      | succ d => rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    rw [hsplit, Nat.mul_left_comm x (2 ^ j), Nat.mul_div_cancel_left _ (Nat.two_pow_pos j)]
    have hdvd : 2 ∣ x * 2 ^ (q - j) := Nat.dvd_mul_left_of_dvd heven x
    have hmod : (x * 2 ^ (q - j)) % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    simp [hqj, hmod]

/-- Binary extensionality on `b`-bit natural numbers. -/
theorem nat_ext_bitPred {b x y : Nat} (hx : x < 2 ^ b) (hy : y < 2 ^ b)
    (hbits : ∀ j < b, bitPred x j = bitPred y j) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [← bitPred_eq_testBit, ← bitPred_eq_testBit]
  by_cases hjb : j < b
  · exact hbits j hjb
  · rw [bitPred_eq_false_of_lt_pow hx (Nat.le_of_not_lt hjb),
        bitPred_eq_false_of_lt_pow hy (Nat.le_of_not_lt hjb)]

/-- Boolean majority of three bits. -/
def maj3 (a b c : Bool) : Bool :=
  (a && b) || (a && c) || (b && c)

/-- Bitwise integer contribution (`0` or `1`) of a Boolean. -/
def boolNat (b : Bool) : Nat :=
  if b then 1 else 0

/-- Exact bit-level addition equation relating XOR, `maj3`, and `boolNat`. -/
theorem boolNat_add_three (a b c : Bool) :
    boolNat a + boolNat b + boolNat c =
      boolNat (xor (xor a b) c) + 2 * boolNat (maj3 a b c) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Integer formed by the carry-out bits of `x + y` across bit positions `0 .. b - 1`. -/
def carryWord (x y : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 =>
      carryWord x y b +
        (if 2 ^ (b + 1) ≤ x % 2 ^ (b + 1) + y % 2 ^ (b + 1) then 2 ^ b else 0)

/-- `carryWord x y b` is strictly less than `2 ^ b`. -/
theorem carryWord_lt_two_pow (x y : Nat) : ∀ b : Nat, carryWord x y b < 2 ^ b
  | 0 => by simp [carryWord]
  | b + 1 => by
      have ih := carryWord_lt_two_pow x y b
      unfold carryWord
      rw [Nat.pow_succ, Nat.mul_two]
      split <;> omega

/-- Bit `j` of `carryWord x y b` for `j < b` indicates whether `(x % 2^(j+1)) + (y % 2^(j+1)) ≥ 2^(j+1)`. -/
theorem bitPred_carryWord {x y b j : Nat} (hjb : j < b) :
    bitPred (carryWord x y b) j = decide (2 ^ (j + 1) ≤ x % 2 ^ (j + 1) + y % 2 ^ (j + 1)) := by
  induction b with
  | zero => omega
  | succ b ih =>
      unfold carryWord
      by_cases hlt : j < b
      · rw [bitPred_eq_div_mod]
        have hlt_pow : carryWord x y b < 2 ^ b := carryWord_lt_two_pow x y b
        split
        · have hdiv : (carryWord x y b + 2 ^ b) / 2 ^ j =
              carryWord x y b / 2 ^ j + 2 ^ (b - j) := by
            have hpow : 2 ^ b = 2 ^ (b - j) * 2 ^ j := by
              rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
            rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
          have heven : 2 ^ (b - j) % 2 = 0 := by
            cases hsub : b - j with
            | zero => omega
            | succ d => rw [Nat.pow_succ]; exact Nat.mul_mod_left _ 2
          rw [hdiv, Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod, ← bitPred_eq_div_mod]
          exact ih hlt
        · rw [Nat.add_zero, ← bitPred_eq_div_mod]
          exact ih hlt
      · have heq : j = b := by omega
        subst heq
        rw [bitPred_eq_div_mod]
        have hlt_pow : carryWord x y j < 2 ^ j := carryWord_lt_two_pow x y j
        split
        · next hcond =>
          have hdiv : (carryWord x y j + 2 ^ j) / 2 ^ j = 1 := by
            rw [Nat.add_div_right _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hlt_pow]
          simp [hdiv, hcond]
        · next hcond =>
          have hdiv : carryWord x y j / 2 ^ j = 0 := Nat.div_eq_of_lt hlt_pow
          simp [hdiv, hcond]

/-- `carryWord x y b` is bounded by `x + y`. -/
theorem carryWord_le_sum (x y : Nat) : ∀ b : Nat, carryWord x y b ≤ x + y := by
  intro b
  induction b with
  | zero => simp [carryWord]
  | succ b ih =>
      unfold carryWord
      split
      · next hcond =>
        have hlt := carryWord_lt_two_pow x y b
        have h1 : x % 2 ^ (b + 1) ≤ x := Nat.mod_le _ _
        have h2 : y % 2 ^ (b + 1) ≤ y := Nat.mod_le _ _
        have hle : 2 ^ (b + 1) ≤ x + y := by omega
        rw [Nat.pow_succ, Nat.mul_two] at hle
        omega
      · omega

/-- Helper: decomposition of `a % 2 ^ (j + 1)` into `a % 2 ^ j + 2 ^ j * bit(a, j)`. -/
theorem mod_two_pow_succ_bitPred (a j : Nat) :
    a % 2 ^ (j + 1) = a % 2 ^ j + 2 ^ j * boolNat (bitPred a j) := by
  have h1 : a = 2 ^ j * (a / 2 ^ j) + a % 2 ^ j := (Nat.div_add_mod a (2 ^ j)).symm
  have h2 : a / 2 ^ j = 2 * (a / 2 ^ j / 2) + (a / 2 ^ j) % 2 := (Nat.div_add_mod _ 2).symm
  have hlt : a % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
  have hmod2 : (a / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hbit : (a / 2 ^ j) % 2 = boolNat (bitPred a j) := by
    rw [bitPred_eq_div_mod]
    by_cases h : (a / 2 ^ j) % 2 = 1
    · simp [h, boolNat]
    · have : (a / 2 ^ j) % 2 = 0 := by omega
      simp [this, boolNat]
  have hdecomp : a = (a % 2 ^ j + 2 ^ j * ((a / 2 ^ j) % 2)) + (a / 2 ^ j / 2) * 2 ^ (j + 1) := by
    have ha : 2 ^ j * (2 * (a / 2 ^ j / 2)) = (a / 2 ^ j / 2) * 2 ^ (j + 1) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (2 ^ j * 2)]
    have h12 : a = 2 ^ j * (2 * (a / 2 ^ j / 2) + (a / 2 ^ j) % 2) + a % 2 ^ j :=
      h1.trans (congrArg (fun t => 2 ^ j * t + a % 2 ^ j) h2)
    rw [Nat.mul_add, ha] at h12
    omega
  have hsmall : a % 2 ^ j + 2 ^ j * ((a / 2 ^ j) % 2) < 2 ^ (j + 1) := by
    rw [Nat.pow_succ, Nat.mul_two]
    have : 2 ^ j * ((a / 2 ^ j) % 2) ≤ 2 ^ j * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  rw [← hbit]
  calc a % 2 ^ (j + 1)
      = ((a % 2 ^ j + 2 ^ j * ((a / 2 ^ j) % 2)) + (a / 2 ^ j / 2) * 2 ^ (j + 1)) % 2 ^ (j + 1) :=
          congrArg (· % 2 ^ (j + 1)) hdecomp
    _ = (a % 2 ^ j + 2 ^ j * ((a / 2 ^ j) % 2)) % 2 ^ (j + 1) := Nat.add_mul_mod_self_right _ _ _
    _ = a % 2 ^ j + 2 ^ j * ((a / 2 ^ j) % 2) := Nat.mod_eq_of_lt hsmall

/-- Exact carry-out recurrence at bit `j`: `(x + y)` carry-out is `maj3` of inputs and prior carry. -/
theorem carry_step_eq (x y j : Nat) :
    let cin := if j = 0 then false else decide (2 ^ j ≤ x % 2 ^ j + y % 2 ^ j)
    let cout := decide (2 ^ (j + 1) ≤ x % 2 ^ (j + 1) + y % 2 ^ (j + 1))
    bitPred (x + y) j = xor (xor (bitPred x j) (bitPred y j)) cin ∧
    cout = maj3 (bitPred x j) (bitPred y j) cin := by
  dsimp only
  have hx := mod_two_pow_succ_bitPred x j
  have hy := mod_two_pow_succ_bitPred y j
  have hxmod : x % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
  have hymod : y % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
  have hcin_val :
      (x % 2 ^ j + y % 2 ^ j) / 2 ^ j =
        boolNat (if j = 0 then false else decide (2 ^ j ≤ x % 2 ^ j + y % 2 ^ j)) := by
    by_cases hj : j = 0
    · subst hj; simp [boolNat, Nat.mod_one]
    · simp only [hj, ↓reduceIte]
      by_cases hge : 2 ^ j ≤ x % 2 ^ j + y % 2 ^ j
      · have hq : (x % 2 ^ j + y % 2 ^ j) / 2 ^ j = 1 := by
          have hsub : x % 2 ^ j + y % 2 ^ j = (x % 2 ^ j + y % 2 ^ j - 2 ^ j) + 1 * 2 ^ j := by omega
          rw [hsub, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j), Nat.div_eq_of_lt (by omega)]
        simp [hge, boolNat, hq]
      · have hq : (x % 2 ^ j + y % 2 ^ j) / 2 ^ j = 0 :=
          Nat.div_eq_of_lt (Nat.lt_of_not_ge hge)
        simp [hge, boolNat, hq]
  have hxy_div : (x + y) / 2 ^ j = x / 2 ^ j + y / 2 ^ j + (x % 2 ^ j + y % 2 ^ j) / 2 ^ j := by
    have hxd : x = 2 ^ j * (x / 2 ^ j) + x % 2 ^ j := (Nat.div_add_mod x (2 ^ j)).symm
    have hyd : y = 2 ^ j * (y / 2 ^ j) + y % 2 ^ j := (Nat.div_add_mod y (2 ^ j)).symm
    have hsum : x + y = (x % 2 ^ j + y % 2 ^ j) + (x / 2 ^ j + y / 2 ^ j) * 2 ^ j := by
      have : 2 ^ j * (x / 2 ^ j) + 2 ^ j * (y / 2 ^ j) = (x / 2 ^ j + y / 2 ^ j) * 2 ^ j := by
        rw [← Nat.mul_add, Nat.mul_comm]
      omega
    rw [hsum, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
    omega
  have hbit_sum :
      bitPred (x + y) j =
        xor (xor (bitPred x j) (bitPred y j))
          (if j = 0 then false else decide (2 ^ j ≤ x % 2 ^ j + y % 2 ^ j)) := by
    rw [bitPred_eq_div_mod, hxy_div, hcin_val]
    have hbx := bitPred_eq_div_mod x j
    have hby := bitPred_eq_div_mod y j
    have hlt_x : (x / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hlt_y : (y / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
    let cin := if j = 0 then false else decide (2 ^ j ≤ x % 2 ^ j + y % 2 ^ j)
    have hmod_add : (x / 2 ^ j + y / 2 ^ j + boolNat cin) % 2 =
        ((x / 2 ^ j) % 2 + (y / 2 ^ j) % 2 + boolNat cin) % 2 := by
      omega
    change decide ((x / 2 ^ j + y / 2 ^ j + boolNat cin) % 2 = 1) =
      xor (xor (bitPred x j) (bitPred y j)) cin
    rw [hmod_add]
    have hbx' : (x / 2 ^ j) % 2 = boolNat (bitPred x j) := by
      rw [hbx]
      by_cases h1 : (x / 2 ^ j) % 2 = 1
      · simp [h1, boolNat]
      · have h0 : (x / 2 ^ j) % 2 = 0 := by omega
        simp [h0, boolNat]
    have hby' : (y / 2 ^ j) % 2 = boolNat (bitPred y j) := by
      rw [hby]
      by_cases h1 : (y / 2 ^ j) % 2 = 1
      · simp [h1, boolNat]
      · have h0 : (y / 2 ^ j) % 2 = 0 := by omega
        simp [h0, boolNat]
    rw [hbx', hby']
    cases bitPred x j <;> cases bitPred y j <;> cases cin <;> rfl
  refine ⟨hbit_sum, ?_⟩
  let cin := if j = 0 then false else decide (2 ^ j ≤ x % 2 ^ j + y % 2 ^ j)
  change decide (2 ^ (j + 1) ≤ x % 2 ^ (j + 1) + y % 2 ^ (j + 1)) =
    maj3 (bitPred x j) (bitPred y j) cin
  have hrem : x % 2 ^ (j + 1) + y % 2 ^ (j + 1) =
      (x % 2 ^ j + y % 2 ^ j) % 2 ^ j +
        2 ^ j * (boolNat (bitPred x j) + boolNat (bitPred y j) + boolNat cin) := by
    have hmod_cin : x % 2 ^ j + y % 2 ^ j =
        2 ^ j * boolNat cin + (x % 2 ^ j + y % 2 ^ j) % 2 ^ j := by
      rw [← hcin_val]; exact (Nat.div_add_mod _ _).symm
    have hmul : 2 ^ j * (boolNat (bitPred x j) + boolNat (bitPred y j) + boolNat cin) =
        2 ^ j * boolNat (bitPred x j) + 2 ^ j * boolNat (bitPred y j) + 2 ^ j * boolNat cin := by
      rw [Nat.mul_add, Nat.mul_add]
    omega
  rw [hrem, Nat.pow_succ, Nat.mul_two]
  have hrm : (x % 2 ^ j + y % 2 ^ j) % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
  cases hbx : bitPred x j <;> cases hby : bitPred y j <;> cases hbc : cin <;>
    simp [boolNat, maj3] <;> omega

/-- Exact carry-chain characterization of binary addition `x + y = z` on `Fin n` (`n ≥ 1`):
`x + y = z` holds iff there exists a carry-out word `c < n` satisfying the local bit equations
at every `j < n`. -/
theorem add_iff_carry_chain {n x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n) :
    x + y = z ↔
      ∃ c < n, ∀ j < n,
        let cin := if j = 0 then false else bitPred c (j - 1)
        bitPred z j = xor (xor (bitPred x j) (bitPred y j)) cin ∧
        bitPred c j = maj3 (bitPred x j) (bitPred y j) cin := by
  have hn : 1 ≤ n := by omega
  have hpow_pred : n ≤ 2 ^ (n - 1) := nat_le_two_pow_pred hn
  have hpow_n : 2 * n ≤ 2 ^ n := by
    cases n with
    | zero => omega
    | succ m =>
        rw [Nat.pow_succ, Nat.mul_two]
        simp only [Nat.add_sub_cancel] at hpow_pred
        omega
  constructor
  · intro hsum
    refine ⟨carryWord x y n, ?_, ?_⟩
    · have hle := carryWord_le_sum x y n
      by_cases h0 : x + y = 0
      · have hc0 : carryWord x y n = 0 := by omega
        omega
      · have hlt : carryWord x y n ≤ z := by omega
        -- Wait: we already have `carryWord x y n ≤ x + y = z < n`!
        omega
    · intro j hj
      have hstep := carry_step_eq x y j
      dsimp only at hstep ⊢
      have hcin : (if j = 0 then false else bitPred (carryWord x y n) (j - 1)) =
          (if j = 0 then false else decide (2 ^ j ≤ x % 2 ^ j + y % 2 ^ j)) := by
        by_cases hj0 : j = 0
        · simp [hj0]
        · simp only [hj0, ↓reduceIte]
          rw [bitPred_carryWord (by omega)]
          have hsub : j - 1 + 1 = j := by omega
          rw [hsub]
      rw [hcin, bitPred_carryWord hj, ← hsum]
      exact hstep
  · rintro ⟨c, hc, hbits⟩
    have hc_eq : ∀ j < n,
        bitPred c j = decide (2 ^ (j + 1) ≤ x % 2 ^ (j + 1) + y % 2 ^ (j + 1)) ∧
        bitPred z j = bitPred (x + y) j := by
      intro j hj
      induction j with
      | zero =>
          have hb := hbits 0 hj
          have hs := carry_step_eq x y 0
          simp only [↓reduceIte] at hb hs
          exact ⟨by rw [hb.2, ← hs.2], by rw [hb.1, ← hs.1]⟩
      | succ j ih =>
          have ih' := ih (by omega)
          have hb := hbits (j + 1) hj
          have hs := carry_step_eq x y (j + 1)
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hb hs
          rw [ih'.1] at hb
          exact ⟨by rw [hb.2, ← hs.2], by rw [hb.1, ← hs.1]⟩
    have hxy_lt : x + y < 2 ^ n := by omega
    have hz_lt : z < 2 ^ n := by omega
    exact (nat_ext_bitPred hxy_lt hz_lt (fun j hj => (hc_eq j hj).2.symm))

/-- Exact Hamming weight (popcount) of the lowest `b` bits of `u`. -/
def popcountAux (u : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => popcountAux u b + boolNat (bitPred u b)

/-- Hamming weight (popcount) of a natural number `u`. -/
def popcountNat (u : Nat) : Nat :=
  popcountAux u (bitLen u)

/-- `popcountAux u b` is invariant once `u < 2 ^ b`. -/
theorem popcountAux_eq_of_ge {u b₁ b₂ : Nat} (hu : u < 2 ^ b₁) (hle : b₁ ≤ b₂) :
    popcountAux u b₂ = popcountAux u b₁ := by
  induction b₂ with
  | zero =>
      have : b₁ = 0 := by omega
      subst this; rfl
  | succ b₂ ih =>
      by_cases h : b₁ ≤ b₂
      · rw [popcountAux, ih h, bitPred_eq_false_of_lt_pow hu h]; rfl
      · have : b₁ = b₂ + 1 := by omega
        subst this; rfl

/-- `popcountAux u b` equals `popcountNat u` whenever `u < 2 ^ b`. -/
theorem popcountAux_eq_popcountNat {u b : Nat} (hu : u < 2 ^ b) :
    popcountAux u b = popcountNat u := by
  unfold popcountNat
  by_cases h : bitLen u ≤ b
  · exact popcountAux_eq_of_ge (lt_two_pow_bitLen u) h
  · exact (popcountAux_eq_of_ge hu (Nat.le_of_not_le h)).symm

/-- `popcountAux u b` is bounded by `b`. -/
theorem popcountAux_le (u : Nat) : ∀ b : Nat, popcountAux u b ≤ b
  | 0 => Nat.le_refl 0
  | b + 1 => by
      have ih := popcountAux_le u b
      unfold popcountAux boolNat
      split <;> omega

/-- Weighted sum of a bit-function `f : Nat → Bool` over positions `0 .. b - 1`. -/
def bitsVal (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | b + 1 => bitsVal f b + boolNat (f b) * 2 ^ b

/-- `bitsVal (bitPred u) b` recovers `u % 2 ^ b`. -/
theorem bitsVal_bitPred (u : Nat) : ∀ b : Nat, bitsVal (bitPred u) b = u % 2 ^ b
  | 0 => by simp [bitsVal, Nat.mod_one]
  | b + 1 => by
      rw [bitsVal, bitsVal_bitPred u b, mod_two_pow_succ_bitPred, Nat.mul_comm]

/-- `bitsVal (bitPred u) b = u` whenever `u < 2 ^ b`. -/
theorem bitsVal_bitPred_eq {u b : Nat} (hu : u < 2 ^ b) : bitsVal (bitPred u) b = u := by
  rw [bitsVal_bitPred, Nat.mod_eq_of_lt hu]

/-- Column sum `C_k(x, y) = ∑_{i ≤ k} bit(x, i) * bit(y, k - i)` for binary multiplication. -/
def mulColSum (x y k : Nat) : Nat :=
  popcountAux (bitsVal (fun i => bitPred x i && bitPred y (k - i)) (k + 1)) (k + 1)

/-- Helper: `bitPred` of `bitsVal f b` at `j < b` recovers `f j`. -/
theorem bitPred_bitsVal {f : Nat → Bool} : ∀ {b j : Nat}, j < b → bitPred (bitsVal f b) j = f j
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | b + 1, j, hj => by
      have hlt : bitsVal f b < 2 ^ b := by
        clear hj
        induction b with
        | zero => simp [bitsVal]
        | succ m ih =>
            unfold bitsVal boolNat
            rw [Nat.pow_succ, Nat.mul_two]
            split <;> omega
      unfold bitsVal
      by_cases hjb : j < b
      · rw [bitPred_eq_div_mod]
        have hpow : 2 ^ b = 2 ^ (b - j) * 2 ^ j := by
          rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hjb)]
        have hdiv : (bitsVal f b + boolNat (f b) * 2 ^ b) / 2 ^ j =
            bitsVal f b / 2 ^ j + boolNat (f b) * 2 ^ (b - j) := by
          rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
        have heven : 2 ∣ 2 ^ (b - j) := by
          cases hsub : b - j with
          | zero => omega
          | succ d => rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
        have hmod0 : (boolNat (f b) * 2 ^ (b - j)) % 2 = 0 :=
          Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd heven _)
        rw [hdiv, Nat.add_mod, hmod0, Nat.add_zero, Nat.mod_mod, ← bitPred_eq_div_mod]
        exact bitPred_bitsVal hjb
      · have heq : j = b := by omega
        subst heq
        rw [bitPred_eq_div_mod, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j),
            Nat.div_eq_of_lt hlt, Nat.zero_add]
        cases f j <;> decide

/-- Explicit sum formula for `mulColSum`: counts `i ≤ k` with `bit(x, i) ∧ bit(y, k - i)`. -/
def mulColSumNat (x y k : Nat) : Nat :=
  (List.range (k + 1)).foldl
    (fun acc i => acc + boolNat (bitPred x i && bitPred y (k - i))) 0

private theorem popcountAux_bitsVal (f : Nat → Bool) :
    ∀ b : Nat, popcountAux (bitsVal f b) b =
      (List.range b).foldl (fun acc i => acc + boolNat (f i)) 0
  | 0 => rfl
  | b + 1 => by
      rw [popcountAux, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hbit : bitPred (bitsVal f (b + 1)) b = f b := bitPred_bitsVal (Nat.lt_succ_self b)
      rw [hbit]
      have hprefix : popcountAux (bitsVal f (b + 1)) b = popcountAux (bitsVal f b) b := by
        suffices ∀ m ≤ b, popcountAux (bitsVal f (b + 1)) m = popcountAux (bitsVal f b) m from
          this b (Nat.le_refl b)
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
            rw [popcountAux, popcountAux, ihm (by omega),
                bitPred_bitsVal (by omega), bitPred_bitsVal (by omega)]
      rw [hprefix, popcountAux_bitsVal f b]

/-- `mulColSum x y k` equals `mulColSumNat x y k`. -/
theorem mulColSum_eq_nat (x y k : Nat) : mulColSum x y k = mulColSumNat x y k :=
  popcountAux_bitsVal (fun i => bitPred x i && bitPred y (k - i)) (k + 1)

/-- `mulColSum x y k ≤ k + 1`. -/
theorem mulColSum_le (x y k : Nat) : mulColSum x y k ≤ k + 1 :=
  popcountAux_le _ (k + 1)

/-- Helper: weighted sum of `mulColSum x y k * 2 ^ k` over `k < b`. -/
def mulColWeightedSum (x y : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => mulColWeightedSum x y b + mulColSum x y b * 2 ^ b

/-- Running carry sequence `K_0 = 0`, `K_{k+1} = (C_k + K_k) / 2` for multiplication column sums. -/
def mulCarry (x y : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (mulColSum x y k + mulCarry x y k) / 2

/-- Upper bound `mulCarry x y k ≤ k` (and hence `≤ L + 1` for `k ≤ L + 1`). -/
theorem mulCarry_le (x y : Nat) : ∀ k : Nat, mulCarry x y k ≤ k
  | 0 => Nat.le_refl 0
  | k + 1 => by
      have ih := mulCarry_le x y k
      have hc := mulColSum_le x y k
      unfold mulCarry
      omega

/-- Exact telescoping identity for column sums and carries:
if `K_0 = 0` and `C_k + K_k = bit(z, k) + 2 * K_{k+1}` for all `k < b`, then
`∑_{k < b} C_k * 2^k = (z % 2^b) + K_b * 2^b`. -/
theorem mulColWeightedSum_telescope {x y z : Nat} {K : Nat → Nat} (hK0 : K 0 = 0) :
    ∀ b : Nat,
      (∀ k < b, mulColSum x y k + K k = boolNat (bitPred z k) + 2 * K (k + 1)) →
      mulColWeightedSum x y b = z % 2 ^ b + K b * 2 ^ b
  | 0, _ => by simp [mulColWeightedSum, hK0, Nat.mod_one]
  | b + 1, hstep => by
      have ih := mulColWeightedSum_telescope hK0 b (fun k hk => hstep k (by omega))
      have hb := hstep b (Nat.lt_succ_self b)
      unfold mulColWeightedSum
      rw [ih, mod_two_pow_succ_bitPred z b, Nat.pow_succ]
      have hmul : (mulColSum x y b + K b) * 2 ^ b =
          (boolNat (bitPred z b) + 2 * K (b + 1)) * 2 ^ b := congrArg (· * 2 ^ b) hb
      rw [Nat.add_mul, Nat.add_mul] at hmul
      have h2 : 2 * K (b + 1) * 2 ^ b = K (b + 1) * (2 ^ b * 2) := by
        rw [Nat.mul_comm 2 (K (b + 1)), Nat.mul_assoc, Nat.mul_comm 2 (2 ^ b)]
      have h3 : boolNat (bitPred z b) * 2 ^ b = 2 ^ b * boolNat (bitPred z b) := Nat.mul_comm _ _
      omega

private theorem foldl_add_mul_const {α : Type} (l : List α) (f : α → Nat) (c : Nat) (init : Nat) :
    l.foldl (fun acc a => acc + f a * c) (init * c) =
      (l.foldl (fun acc a => acc + f a) init) * c := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
      simp only [List.foldl_cons]
      rw [← Nat.add_mul, ih]

private theorem foldl_add_init_nat {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc a => acc + f a) init = init + l.foldl (fun acc a => acc + f a) 0 := by
  induction l generalizing init with
  | nil => exact (Nat.add_zero init).symm
  | cons a l ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + f a), ih (f a), Nat.add_assoc]

private theorem foldl_add_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ a ∈ l, f a = g a) :
    l.foldl (fun acc a => acc + f a) 0 = l.foldl (fun acc a => acc + g a) 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_init_nat l f (f a), foldl_add_init_nat l g (g a),
          h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

private theorem foldl_add_add {α : Type} (l : List α) (f g : α → Nat) :
    l.foldl (fun acc a => acc + (f a + g a)) 0 =
      l.foldl (fun acc a => acc + f a) 0 + l.foldl (fun acc a => acc + g a) 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_init_nat l (fun a => f a + g a) (f a + g a),
          foldl_add_init_nat l f (f a), foldl_add_init_nat l g (g a), ih]
      omega

private theorem foldl_range_zero_of_all_zero (m : Nat) (f : Nat → Nat)
    (h : ∀ i < m, f i = 0) :
    (List.range m).foldl (fun acc i => acc + f i) 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (fun i hi => h i (by omega)), h m (Nat.lt_succ_self m)]

private theorem mulColWeightedSum_split (x y : Nat) :
    ∀ {b m : Nat}, m ≤ b →
      ∃ q, mulColWeightedSum x y b = mulColWeightedSum x y m + q * 2 ^ m
  | 0, m, hm => by
      have : m = 0 := by omega
      subst this; exact ⟨0, by simp⟩
  | b + 1, m, hm => by
      by_cases hmb : m ≤ b
      · obtain ⟨q, hq⟩ := mulColWeightedSum_split x y hmb
        refine ⟨q + mulColSum x y b * 2 ^ (b - m), ?_⟩
        change mulColWeightedSum x y b + mulColSum x y b * 2 ^ b = _
        rw [hq, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hmb, Nat.add_assoc]
      · have : m = b + 1 := by omega
        subst this; exact ⟨0, by simp⟩

/-- Exact Cauchy product identity: whenever no `(i, j)` with `i + j ≥ b` has `bit(x, i) ∧ bit(y, j)`
and `x, y < 2 ^ b`, the weighted column sum `mulColWeightedSum x y b` equals `x * y`. -/
theorem mulColWeightedSum_eq_mul {x y b : Nat} (hx : x < 2 ^ b) (hy : y < 2 ^ b)
    (hno : ∀ i j, b ≤ i + j → ¬ (bitPred x i = true ∧ bitPred y j = true)) :
    mulColWeightedSum x y b = x * y := by
  suffices hgen : ∀ m : Nat,
      mulColWeightedSum x y m =
        (List.range m).foldl (fun acc i =>
          acc + (List.range (m - i)).foldl (fun acc2 j =>
            acc2 + boolNat (bitPred x i && bitPred y j) * 2 ^ (i + j)) 0) 0 by
    rw [hgen b]
    have hinner : ∀ i < b,
        (List.range (b - i)).foldl (fun acc2 j =>
          acc2 + boolNat (bitPred x i && bitPred y j) * 2 ^ (i + j)) 0 =
        boolNat (bitPred x i) * 2 ^ i * y := by
      intro i hi
      have hext :
          (List.range (b - i)).foldl (fun acc2 j =>
            acc2 + boolNat (bitPred x i && bitPred y j) * 2 ^ (i + j)) 0 =
          (List.range b).foldl (fun acc2 j =>
            acc2 + boolNat (bitPred x i && bitPred y j) * 2 ^ (i + j)) 0 := by
        have hsplit : List.range b = List.range (b - i) ++ (List.range i).map (fun t => (b - i) + t) := by
          have hb_eq : b = (b - i) + i := (Nat.sub_add_cancel (Nat.le_of_lt hi)).symm
          calc List.range b = List.range ((b - i) + i) := congrArg List.range hb_eq
            _ = List.range (b - i) ++ (List.range i).map (fun t => (b - i) + t) := List.range_add
        rw [hsplit, List.foldl_append, foldl_add_init_nat ((List.range i).map (fun t => (b - i) + t))]
        suffices ((List.range i).map (fun t => b - i + t)).foldl
            (fun acc2 j => acc2 + boolNat (bitPred x i && bitPred y j) * 2 ^ (i + j)) 0 = 0 by
          rw [this, Nat.add_zero]
        have hzero_list : ∀ l : List Nat, (∀ j ∈ l, b ≤ i + j) →
            l.foldl (fun acc2 j => acc2 + boolNat (bitPred x i && bitPred y j) * 2 ^ (i + j)) 0 = 0 := by
          intro l hl
          induction l with
          | nil => rfl
          | cons a l ihl =>
              simp only [List.foldl_cons, Nat.zero_add]
              have ha := hno i a (hl a List.mem_cons_self)
              have hza : boolNat (bitPred x i && bitPred y a) = 0 := by
                cases h1 : bitPred x i <;> cases h2 : bitPred y a <;> simp [boolNat]
                exact absurd ⟨h1, h2⟩ ha
              rw [hza, Nat.zero_mul, ihl (fun u hu => hl u (List.mem_cons_of_mem a hu))]
        exact hzero_list _ (fun j hj => by
          rw [List.mem_map] at hj; obtain ⟨u, _, rfl⟩ := hj; omega)
      rw [hext]
      have hfactor : ∀ m : Nat,
          (List.range m).foldl (fun acc2 j =>
            acc2 + boolNat (bitPred x i && bitPred y j) * 2 ^ (i + j)) 0 =
          boolNat (bitPred x i) * 2 ^ i * bitsVal (bitPred y) m := by
        intro m
        induction m with
        | zero => simp [bitsVal]
        | succ m ihm =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ihm, bitsVal,
                Nat.mul_add, Nat.pow_add]
            cases bitPred x i <;> cases bitPred y m <;> simp [boolNat]
      rw [hfactor b, bitsVal_bitPred_eq hy]
    have houter : ∀ m ≤ b,
        (List.range m).foldl (fun acc i =>
          acc + (List.range (b - i)).foldl (fun acc2 j =>
            acc2 + boolNat (bitPred x i && bitPred y j) * 2 ^ (i + j)) 0) 0 =
        bitsVal (bitPred x) m * y := by
      intro m hm
      induction m with
      | zero => simp [bitsVal]
      | succ m ihm =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
              ihm (by omega), hinner m (by omega), bitsVal, Nat.add_mul]
    rw [houter b (Nat.le_refl b), bitsVal_bitPred_eq hx]
  -- Proof of `hgen`:
  intro m
  induction m with
  | zero => rfl
  | succ m ihm =>
      change mulColWeightedSum x y m + mulColSum x y m * 2 ^ m = _
      rw [ihm, mulColSum_eq_nat, mulColSumNat]
      have hrhs :
          (List.range (m + 1)).foldl (fun acc i =>
            acc + (List.range (m + 1 - i)).foldl (fun acc2 j =>
              acc2 + boolNat (bitPred x i && bitPred y j) * 2 ^ (i + j)) 0) 0 =
          (List.range m).foldl (fun acc i =>
            acc + (List.range (m + 1 - i)).foldl (fun acc2 j =>
              acc2 + boolNat (bitPred x i && bitPred y j) * 2 ^ (i + j)) 0) 0 +
          boolNat (bitPred x m && bitPred y 0) * 2 ^ m := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        congr 1
        have h1 : m + 1 - m = 1 := by omega
        rw [h1]; simp [List.range_succ]
      rw [hrhs]
      have hmul_sum :
          (List.range (m + 1)).foldl
            (fun acc i => acc + boolNat (bitPred x i && bitPred y (m - i))) 0 * 2 ^ m =
          (List.range m).foldl
            (fun acc i => acc + boolNat (bitPred x i && bitPred y (m - i)) * 2 ^ m) 0 +
          boolNat (bitPred x m && bitPred y 0) * 2 ^ m := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.sub_self,
            Nat.add_mul]
        congr 1
        have := foldl_add_mul_const (List.range m)
          (fun i => boolNat (bitPred x i && bitPred y (m - i))) (2 ^ m) 0
        simpa using this.symm
      rw [hmul_sum, ← Nat.add_assoc]
      congr 1
      rw [← foldl_add_add]
      apply foldl_add_congr
      intro i hi
      have him : i < m := List.mem_range.mp hi
      have hsub : m + 1 - i = (m - i) + 1 := by omega
      rw [hsub, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Nat.add_sub_cancel' (Nat.le_of_lt him)]

private theorem mulColWeightedSum_mod_carry (x y : Nat) : ∀ m : Nat,
    mulColWeightedSum x y m =
      (mulColWeightedSum x y m) % 2 ^ m + mulCarry x y m * 2 ^ m
  | 0 => by simp [mulColWeightedSum, mulCarry]
  | m + 1 => by
      have ihm := mulColWeightedSum_mod_carry x y m
      change mulColWeightedSum x y m + mulColSum x y m * 2 ^ m =
        (mulColWeightedSum x y m + mulColSum x y m * 2 ^ m) % 2 ^ (m + 1) +
          ((mulColSum x y m + mulCarry x y m) / 2) * 2 ^ (m + 1)
      have hstep : mulColSum x y m + mulCarry x y m =
          (mulColSum x y m + mulCarry x y m) % 2 +
            2 * ((mulColSum x y m + mulCarry x y m) / 2) := by omega
      have hrem_lt : mulColWeightedSum x y m % 2 ^ m < 2 ^ m :=
        Nat.mod_lt _ (Nat.two_pow_pos m)
      have htot : mulColWeightedSum x y m + mulColSum x y m * 2 ^ m =
          mulColWeightedSum x y m % 2 ^ m +
            ((mulColSum x y m + mulCarry x y m) % 2) * 2 ^ m +
            ((mulColSum x y m + mulCarry x y m) / 2) * 2 ^ (m + 1) := by
        rw [Nat.pow_succ]
        have h1 : (mulColSum x y m + mulCarry x y m) * 2 ^ m =
            ((mulColSum x y m + mulCarry x y m) % 2) * 2 ^ m +
              2 * ((mulColSum x y m + mulCarry x y m) / 2) * 2 ^ m := by
          rw [← Nat.add_mul, ← hstep]
        have h2 : 2 * ((mulColSum x y m + mulCarry x y m) / 2) * 2 ^ m =
            ((mulColSum x y m + mulCarry x y m) / 2) * (2 ^ m * 2) := by
          rw [Nat.mul_comm 2 _, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ m)]
        rw [Nat.add_mul] at h1
        omega
      have hlt_small : mulColWeightedSum x y m % 2 ^ m +
          ((mulColSum x y m + mulCarry x y m) % 2) * 2 ^ m < 2 ^ (m + 1) := by
        rw [Nat.pow_succ, Nat.mul_two]
        have hmod1 : (mulColSum x y m + mulCarry x y m) % 2 ≤ 1 := by omega
        have : ((mulColSum x y m + mulCarry x y m) % 2) * 2 ^ m ≤ 1 * 2 ^ m :=
          Nat.mul_le_mul_right _ hmod1
        omega
      have hmod_eq : (mulColWeightedSum x y m + mulColSum x y m * 2 ^ m) % 2 ^ (m + 1) =
          mulColWeightedSum x y m % 2 ^ m +
            ((mulColSum x y m + mulCarry x y m) % 2) * 2 ^ m := by
        rw [htot, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_small]
      rw [hmod_eq, ← htot]

/-- Exact column-sum & carry-telescoping characterization of binary multiplication `x * y = z`
for `x, y, z < 2 ^ b`: `x * y = z` holds iff (1) no bit pair `(i, j)` with `i + j ≥ b` has
`bit(x, i) ∧ bit(y, j)`, and (2) there exists a carry sequence `K` with `K 0 = 0`, `K b = 0`,
`∀ k ≤ b, K k ≤ b`, and `C_k + K k = bit(z, k) + 2 * K (k + 1)` for all `k < b`. -/
theorem mul_iff_col_carry_chain {b x y z : Nat} (hx : x < 2 ^ b) (hy : y < 2 ^ b) (hz : z < 2 ^ b) :
    x * y = z ↔
      (∀ i j, b ≤ i + j → ¬ (bitPred x i = true ∧ bitPred y j = true)) ∧
      ∃ K : Nat → Nat, K 0 = 0 ∧ K b = 0 ∧ (∀ k ≤ b, K k ≤ b) ∧
        (∀ k < b, mulColSum x y k + K k = boolNat (bitPred z k) + 2 * K (k + 1)) := by
  constructor
  · intro hmul
    have hno : ∀ i j, b ≤ i + j → ¬ (bitPred x i = true ∧ bitPred y j = true) := by
      intro i j hge ⟨hxi, hyj⟩
      have hpx : 2 ^ i ≤ x := by
        rw [bitPred_eq_div_mod] at hxi
        have hmod1 : (x / 2 ^ i) % 2 = 1 := of_decide_eq_true hxi
        have hdiv : 1 ≤ x / 2 ^ i := by
          cases hq : x / 2 ^ i with
          | zero => rw [hq] at hmod1; simp at hmod1
          | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
        have hmul_le : 2 ^ i * 1 ≤ 2 ^ i * (x / 2 ^ i) := Nat.mul_le_mul_left _ hdiv
        have hda := Nat.div_add_mod x (2 ^ i)
        omega
      have hpy : 2 ^ j ≤ y := by
        rw [bitPred_eq_div_mod] at hyj
        have hmod1 : (y / 2 ^ j) % 2 = 1 := of_decide_eq_true hyj
        have hdiv : 1 ≤ y / 2 ^ j := by
          cases hq : y / 2 ^ j with
          | zero => rw [hq] at hmod1; simp at hmod1
          | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
        have hmul_le : 2 ^ j * 1 ≤ 2 ^ j * (y / 2 ^ j) := Nat.mul_le_mul_left _ hdiv
        have hda := Nat.div_add_mod y (2 ^ j)
        omega
      have hprod : 2 ^ b ≤ x * y := calc
        2 ^ b ≤ 2 ^ (i + j) := Nat.pow_le_pow_right (by decide) hge
        _ = 2 ^ i * 2 ^ j := Nat.pow_add 2 i j
        _ ≤ x * y := Nat.mul_le_mul hpx hpy
      omega
    refine ⟨hno, mulCarry x y, rfl, ?_, fun k hk => Nat.le_trans (mulCarry_le x y k) hk, ?_⟩
    · have hsum := mulColWeightedSum_eq_mul hx hy hno
      have hb := mulColWeightedSum_mod_carry x y b
      rw [hsum, hmul, Nat.mod_eq_of_lt hz] at hb
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      have hmul0 : mulCarry x y b * 2 ^ b = 0 := by omega
      exact (Nat.mul_eq_zero.mp hmul0).resolve_right (Nat.ne_of_gt hpos)
    · intro k hk
      have hsum := mulColWeightedSum_eq_mul hx hy hno
      have hm_eq : mulColWeightedSum x y k % 2 ^ k = z % 2 ^ k := by
        obtain ⟨q, hq⟩ := mulColWeightedSum_split x y (Nat.le_of_lt hk)
        rw [← hmul, ← hsum, hq, Nat.add_mul_mod_self_right]
      have hm1_eq : mulColWeightedSum x y (k + 1) % 2 ^ (k + 1) = z % 2 ^ (k + 1) := by
        obtain ⟨q, hq⟩ := mulColWeightedSum_split x y hk
        rw [← hmul, ← hsum, hq, Nat.add_mul_mod_self_right]
      have hstep_m := mulColWeightedSum_mod_carry x y k
      have hstep_m1 := mulColWeightedSum_mod_carry x y (k + 1)
      change mulColWeightedSum x y k + mulColSum x y k * 2 ^ k =
        mulColWeightedSum x y (k + 1) % 2 ^ (k + 1) + mulCarry x y (k + 1) * 2 ^ (k + 1) at hstep_m1
      rw [hm1_eq, mod_two_pow_succ_bitPred z k, ← hm_eq] at hstep_m1
      have hmul_eq : (mulColSum x y k + mulCarry x y k) * 2 ^ k =
          (boolNat (bitPred z k) + 2 * mulCarry x y (k + 1)) * 2 ^ k := by
        rw [Nat.add_mul, Nat.add_mul, Nat.pow_succ] at *
        have h2 : 2 * mulCarry x y (k + 1) * 2 ^ k = mulCarry x y (k + 1) * (2 ^ k * 2) := by
          rw [Nat.mul_comm 2 _, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k)]
        have h3 : boolNat (bitPred z k) * 2 ^ k = 2 ^ k * boolNat (bitPred z k) := Nat.mul_comm _ _
        omega
      exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos k) hmul_eq
  · rintro ⟨hno, K, hK0, hKb, _, hstep⟩
    have h1 := mulColWeightedSum_eq_mul hx hy hno
    have h2 := mulColWeightedSum_telescope hK0 b hstep
    rw [hKb, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hz] at h2
    exact h1.symm.trans h2

/-! ### Big-Endian Polynomial Gate-Index Tuple Encoding `Fin (n ^ k)` -/

/-- Big-endian base-`n` encoding of a `k`-tuple `t : Fin k → Fin n` into a natural number `< n ^ k`. -/
def encodeTupleVal (n : Nat) : {k : Nat} → (Fin k → Fin n) → Nat
  | 0, _ => 0
  | k + 1, t => (t 0).val * n ^ k + encodeTupleVal n (fun i => t i.succ)

/-- `encodeTupleVal n t` is strictly less than `n ^ k` whenever `n ≥ 1` (or `k = 0`). -/
theorem encodeTupleVal_lt {n : Nat} : ∀ {k : Nat} (t : Fin k → Fin n), encodeTupleVal n t < n ^ k
  | 0, _ => by simp [encodeTupleVal]
  | k + 1, t => by
      have ih := encodeTupleVal_lt (fun i : Fin k => t i.succ)
      have h0 : (t 0).val < n := (t 0).isLt
      have hpos : 0 < n ^ k := Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) h0)
      unfold encodeTupleVal
      rw [Nat.pow_succ, Nat.mul_comm (n ^ k) n]
      have hle : ((t 0).val + 1) * n ^ k ≤ n * n ^ k := Nat.mul_le_mul_right _ h0
      rw [Nat.add_mul, Nat.one_mul] at hle
      omega

/-- Big-endian polynomial gate-index encoding `(Fin k → Fin n) → Fin (n ^ k)`. -/
def encodeTuple {n k : Nat} (t : Fin k → Fin n) : Fin (n ^ k) :=
  ⟨encodeTupleVal n t, encodeTupleVal_lt t⟩

/-- Big-endian base-`n` decoding of a natural number `g < n ^ k` into a `k`-tuple `Fin k → Fin n`. -/
def decodeTupleVal (n : Nat) : (k : Nat) → (g : Nat) → (hg : g < n ^ k) → Fin k → Fin n
  | 0, _, _, i => Fin.elim0 i
  | k + 1, g, hg, i =>
      let hn : 0 < n := match n, hg with
        | 0, hg => absurd hg (by rw [Nat.zero_pow (Nat.succ_pos k)]; exact Nat.not_lt_zero _)
        | _ + 1, _ => Nat.succ_pos _
      let hpow : 0 < n ^ k := Nat.pow_pos hn
      Fin.cases
        ⟨g / n ^ k, by
          rw [Nat.div_lt_iff_lt_mul hpow, Nat.mul_comm, ← Nat.pow_succ]
          exact hg⟩
        (fun j => decodeTupleVal n k (g % n ^ k) (Nat.mod_lt g hpow) j)
        i

/-- Big-endian polynomial gate-index decoding `Fin (n ^ k) → (Fin k → Fin n)`. -/
def decodeTuple {n k : Nat} (g : Fin (n ^ k)) : Fin k → Fin n :=
  decodeTupleVal n k g.val g.isLt

/-- Left inverse: `decodeTuple (encodeTuple t) = t`. -/
theorem decodeTuple_encodeTuple {n k : Nat} (t : Fin k → Fin n) :
    decodeTuple (encodeTuple t) = t := by
  induction k with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
      funext i
      unfold decodeTuple encodeTuple decodeTupleVal
      have h0 : (t 0).val < n := (t 0).isLt
      have hpow : 0 < n ^ k := Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) h0)
      have hrest := encodeTupleVal_lt (fun j : Fin k => t j.succ)
      refine Fin.cases ?_ ?_ i
      · apply Fin.ext
        change ((t 0).val * n ^ k + encodeTupleVal n (fun j => t j.succ)) / n ^ k = (t 0).val
        rw [Nat.mul_comm, Nat.mul_add_div hpow, Nat.div_eq_of_lt hrest, Nat.add_zero]
      · intro j
        have hmod : ((t 0).val * n ^ k + encodeTupleVal n (fun r => t r.succ)) % n ^ k =
            encodeTupleVal n (fun r => t r.succ) := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrest]
        have heq := congrFun (ih (fun r => t r.succ)) j
        simpa [decodeTuple, encodeTuple, encodeTupleVal, hmod] using heq

/-- Right inverse: `encodeTuple (decodeTuple g) = g`. -/
theorem encodeTuple_decodeTuple {n k : Nat} (g : Fin (n ^ k)) :
    encodeTuple (decodeTuple g) = g := by
  apply Fin.ext
  cases g with
  | mk gv hgv =>
    induction k generalizing gv with
    | zero =>
        simp only [Nat.pow_zero] at hgv
        simp [encodeTuple, encodeTupleVal]; omega
    | succ k ih =>
        have hn : 0 < n := match n, hgv with
          | 0, h => absurd h (by rw [Nat.zero_pow (Nat.succ_pos k)]; exact Nat.not_lt_zero _)
          | _ + 1, _ => Nat.succ_pos _
        have hpow : 0 < n ^ k := Nat.pow_pos hn
        change (gv / n ^ k) * n ^ k + encodeTupleVal n (decodeTupleVal n k (gv % n ^ k) (Nat.mod_lt gv hpow)) = gv
        have hih := ih (gv % n ^ k) (Nat.mod_lt gv hpow)
        change encodeTupleVal n (decodeTupleVal n k (gv % n ^ k) (Nat.mod_lt gv hpow)) = gv % n ^ k at hih
        rw [hih, Nat.mul_comm (gv / n ^ k) (n ^ k), Nat.div_add_mod]

/-- Monotonicity of big-endian `encodeTupleVal` in the leading coordinate `t 0`. -/
theorem encodeTupleVal_lt_of_head_lt {n k : Nat} {t₁ t₂ : Fin (k + 1) → Fin n}
    (hlt : (t₁ 0).val < (t₂ 0).val) :
    encodeTupleVal n t₁ < encodeTupleVal n t₂ := by
  unfold encodeTupleVal
  have h1 := encodeTupleVal_lt (fun i : Fin k => t₁ i.succ)
  have hle : ((t₁ 0).val + 1) * n ^ k ≤ (t₂ 0).val * n ^ k := Nat.mul_le_mul_right _ hlt
  rw [Nat.add_mul, Nat.one_mul] at hle
  omega


/-! ## Section 2: Random-Access `DLOGTIME` Verifier Model -/

/-- Head movement direction on a bi-infinite binary work/index tape. -/
inductive Dir where
  | left
  | stay
  | right
  deriving DecidableEq, Repr

/-- Random-access query action attached to a control state of a `DlogtimeMachine`. -/
inductive QueryKind (k : Nat) where
  | none
  | argAtTape (t : Nat) (a : Fin k)
  | argAtHead (t : Nat) (a : Fin k)
  | lenAtHead (t : Nat)
  | headLtBitLen (t : Nat)
  deriving DecidableEq, Repr

/-- Tape index referenced by a `QueryKind` (`0` for `.none`). -/
def QueryKind.tapeIdx {k : Nat} : QueryKind k → Nat
  | .none => 0
  | .argAtTape t _ | .argAtHead t _ | .lenAtHead t | .headLtBitLen t => t

/-- Deterministic multi-tape random-access `O(log n)`-time machine taking `1^n` and `k` binary
indices `args : Fin k → Fin n`. Control states `< numStates` and tapes `< numTapes` form a
strictly finite bank, halting within `timeCoeff * bitLen n + timeConst` steps. -/
structure DlogtimeMachine (k : Nat) where
  numStates : Nat
  numTapes : Nat
  hStates : 0 < numStates
  hTapes : 0 < numTapes
  initState : Nat
  hInit : initState < numStates
  accept : Nat → Bool
  halt : Nat → Bool
  queryOf : Nat → QueryKind k
  step : Nat → (Nat → Bool) → Bool → Nat × (Nat → Bool) × (Nat → Dir)
  hStepState : ∀ q s qb, q < numStates → (step q s qb).1 < numStates
  hQueryTape : ∀ q, q < numStates → (queryOf q).tapeIdx < numTapes
  hStepLocal : ∀ q s₁ s₂ qb, q < numStates → (∀ t < numTapes, s₁ t = s₂ t) →
    (step q s₁ qb).1 = (step q s₂ qb).1 ∧
    (∀ t < numTapes, (step q s₁ qb).2.1 t = (step q s₂ qb).2.1 t ∧
      (step q s₁ qb).2.2 t = (step q s₂ qb).2.2 t)
  timeCoeff : Nat
  timeConst : Nat

/-- Step budget `timeCoeff * (Nat.log2 n + 1) + timeConst` of a `DlogtimeMachine` on length `n`. -/
def DlogtimeMachine.timeBound {k : Nat} (M : DlogtimeMachine k) (n : Nat) : Nat :=
  M.timeCoeff * bitLen n + M.timeConst

/-- Runtime configuration of a `DlogtimeMachine`: control state, bi-infinite binary tapes, and
integer head positions. -/
structure DlogtimeConfig where
  state : Nat
  tape : Nat → Int → Bool
  head : Nat → Int

/-- Initial configuration: `M.initState`, all tape cells `false`, all heads at position `0`. -/
def DlogtimeMachine.initConfig {k : Nat} (M : DlogtimeMachine k) : DlogtimeConfig :=
  { state := M.initState, tape := fun _ _ => false, head := fun _ => 0 }

/-- Unsigned integer read from cells `0 .. bitLen n - 1` of tape `t`. -/
def readTapeUnsigned (tape : Int → Bool) (n : Nat) : Nat :=
  bitsVal (fun p => tape (p : Int)) (bitLen n)

/-- Evaluates a `QueryKind` against input length `n`, argument tuple `args`, and current config. -/
def evalQuery {k : Nat} (n : Nat) (args : Fin k → Fin n) (cfg : DlogtimeConfig) :
    QueryKind k → Bool
  | .none => false
  | .argAtTape t a => bitPred (args a).val (readTapeUnsigned (cfg.tape t) n)
  | .argAtHead t a =>
      if 0 ≤ cfg.head t then bitPred (args a).val (cfg.head t).toNat else false
  | .lenAtHead t =>
      if 0 ≤ cfg.head t then bitPred n (cfg.head t).toNat else false
  | .headLtBitLen t =>
      decide (0 ≤ cfg.head t ∧ (cfg.head t).toNat < bitLen n)

/-- Applies a head movement `Dir` to an integer head position. -/
def moveHead (p : Int) : Dir → Int
  | .left => p - 1
  | .stay => p
  | .right => p + 1

/-- Single deterministic transition step of a `DlogtimeMachine`. Halted states remain frozen. -/
def DlogtimeMachine.stepConfig {k : Nat} (M : DlogtimeMachine k) (n : Nat)
    (args : Fin k → Fin n) (cfg : DlogtimeConfig) : DlogtimeConfig :=
  if M.halt cfg.state then cfg
  else
    let scanned : Nat → Bool := fun t => cfg.tape t (cfg.head t)
    let qbit := evalQuery n args cfg (M.queryOf cfg.state)
    let res := M.step cfg.state scanned qbit
    { state := res.1
      tape := fun t p => if p = cfg.head t then res.2.1 t else cfg.tape t p
      head := fun t => moveHead (cfg.head t) (res.2.2 t) }

/-- Iterates `stepConfig` for `steps` transitions. -/
def DlogtimeMachine.runSteps {k : Nat} (M : DlogtimeMachine k) (n : Nat)
    (args : Fin k → Fin n) : Nat → DlogtimeConfig → DlogtimeConfig
  | 0, cfg => cfg
  | s + 1, cfg => M.runSteps n args s (M.stepConfig n args cfg)

/-- Final Boolean output of `M` on `(n, args)` after `M.timeBound n` steps. -/
def DlogtimeMachine.eval {k : Nat} (M : DlogtimeMachine k) (n : Nat)
    (args : Fin k → Fin n) : Bool :=
  M.accept (M.runSteps n args (M.timeBound n) M.initConfig).state

/-- A halted configuration stays invariant under any further number of steps. -/
theorem DlogtimeMachine.runSteps_of_halt {k : Nat} (M : DlogtimeMachine k) (n : Nat)
    (args : Fin k → Fin n) (cfg : DlogtimeConfig) (hh : M.halt cfg.state = true) :
    ∀ s : Nat, M.runSteps n args s cfg = cfg
  | 0 => rfl
  | s + 1 => by
      simp only [DlogtimeMachine.runSteps, DlogtimeMachine.stepConfig, hh, ↓reduceIte]
      exact M.runSteps_of_halt n args cfg hh s

/-- Additive step composition for `runSteps`. -/
theorem DlogtimeMachine.runSteps_add {k : Nat} (M : DlogtimeMachine k) (n : Nat)
    (args : Fin k → Fin n) (s₁ s₂ : Nat) (cfg : DlogtimeConfig) :
    M.runSteps n args (s₁ + s₂) cfg = M.runSteps n args s₂ (M.runSteps n args s₁ cfg) := by
  induction s₁ generalizing cfg with
  | zero => simp [DlogtimeMachine.runSteps]
  | succ s₁ ih =>
      rw [Nat.succ_add, DlogtimeMachine.runSteps, DlogtimeMachine.runSteps, ih]

/-- State bound invariant: reachable configurations always satisfy `state < M.numStates`. -/
theorem DlogtimeMachine.runSteps_state_lt {k : Nat} (M : DlogtimeMachine k) (n : Nat)
    (args : Fin k → Fin n) : ∀ s cfg, cfg.state < M.numStates →
      (M.runSteps n args s cfg).state < M.numStates
  | 0, _, h => h
  | s + 1, cfg, h => by
      apply M.runSteps_state_lt n args s
      unfold DlogtimeMachine.stepConfig
      split
      · exact h
      · exact M.hStepState _ _ _ h

/-- If `M` is halted at step `t₁`, then for every `t₂ ≥ t₁`, `runSteps t₂ = runSteps t₁`. -/
theorem DlogtimeMachine.runSteps_ge_of_halt {k : Nat} (M : DlogtimeMachine k) (n : Nat)
    (args : Fin k → Fin n) {t₁ t₂ : Nat} (hle : t₁ ≤ t₂)
    (hh : M.halt (M.runSteps n args t₁ M.initConfig).state = true) :
    M.runSteps n args t₂ M.initConfig = M.runSteps n args t₁ M.initConfig := by
  have hsplit : t₂ = t₁ + (t₂ - t₁) := (Nat.add_sub_cancel' hle).symm
  rw [hsplit, M.runSteps_add, M.runSteps_of_halt n args _ hh]

/-- A predicate family `P n (args : Fin k → Fin n)` is in `DLOGTIME` (`InDlogtimePred`) if some
`DlogtimeMachine k` halts by `M.timeBound n` and decides `P` for every `n` and `args`. -/
def InDlogtimePred {k : Nat} (P : (n : Nat) → (Fin k → Fin n) → Bool) : Prop :=
  ∃ M : DlogtimeMachine k,
    (∀ n args, M.halt (M.runSteps n args (M.timeBound n) M.initConfig).state = true) ∧
    (∀ n args, M.eval n args = P n args)

/-- `DLOGTIME` decidability on all asymptotic lengths `n ≥ 2` (`InDlogtimePredGe2`). -/
def InDlogtimePredGe2 {k : Nat} (P : (n : Nat) → (Fin k → Fin n) → Bool) : Prop :=
  ∃ M : DlogtimeMachine k,
    (∀ n args, M.halt (M.runSteps n args (M.timeBound n) M.initConfig).state = true) ∧
    (∀ n ≥ 2, ∀ args, M.eval n args = P n args)

/-- Every global `InDlogtimePred` is in `InDlogtimePredGe2`. -/
theorem InDlogtimePred.toGe2 {k : Nat} {P : (n : Nat) → (Fin k → Fin n) → Bool}
    (hP : InDlogtimePred P) : InDlogtimePredGe2 P :=
  let ⟨M, hh, he⟩ := hP; ⟨M, hh, fun n _ args => he n args⟩

/-- Extensionality for `InDlogtimePred`. -/
theorem InDlogtimePred.ofEq {k : Nat} {P Q : (n : Nat) → (Fin k → Fin n) → Bool}
    (hP : InDlogtimePred P) (heq : ∀ n args, P n args = Q n args) :
    InDlogtimePred Q :=
  let ⟨M, hh, he⟩ := hP; ⟨M, hh, fun n args => (he n args).trans (heq n args)⟩

/-- Extensionality on `n ≥ 2` for `InDlogtimePredGe2`. -/
theorem InDlogtimePredGe2.ofEq {k : Nat} {P Q : (n : Nat) → (Fin k → Fin n) → Bool}
    (hP : InDlogtimePredGe2 P) (heq : ∀ n ≥ 2, ∀ args, P n args = Q n args) :
    InDlogtimePredGe2 Q :=
  let ⟨M, hh, he⟩ := hP; ⟨M, hh, fun n hn args => (he n hn args).trans (heq n hn args)⟩

private def constMachine (k : Nat) (b : Bool) : DlogtimeMachine k :=
  { numStates := 1, numTapes := 1, hStates := Nat.zero_lt_one, hTapes := Nat.zero_lt_one
    initState := 0, hInit := Nat.zero_lt_one, accept := fun _ => b, halt := fun _ => true
    queryOf := fun _ => .none, step := fun q s _ => (q, s, fun _ => .stay)
    hStepState := fun _ _ _ h => h, hQueryTape := fun _ _ => Nat.zero_lt_one
    hStepLocal := fun _ _ _ _ _ hs => ⟨rfl, fun t ht => ⟨hs t ht, rfl⟩⟩
    timeCoeff := 0, timeConst := 0 }

/-- Every constant Boolean predicate is in `DLOGTIME`. -/
theorem InDlogtimePred.const {k : Nat} (b : Bool) :
    InDlogtimePred (k := k) (fun _ _ => b) :=
  ⟨constMachine k b, fun _ _ => rfl, fun _ _ => rfl⟩

private def mapQuery {k k' : Nat} (ρ : Fin k' → Fin k) : QueryKind k' → QueryKind k
  | .none => .none
  | .argAtTape t a => .argAtTape t (ρ a)
  | .argAtHead t a => .argAtHead t (ρ a)
  | .lenAtHead t => .lenAtHead t
  | .headLtBitLen t => .headLtBitLen t

private def compMachine {k k' : Nat} (M : DlogtimeMachine k') (ρ : Fin k' → Fin k) :
    DlogtimeMachine k :=
  { numStates := M.numStates, numTapes := M.numTapes
    hStates := M.hStates, hTapes := M.hTapes
    initState := M.initState, hInit := M.hInit
    accept := M.accept, halt := M.halt, queryOf := fun q => mapQuery ρ (M.queryOf q)
    step := M.step, hStepState := M.hStepState
    hQueryTape := fun q hq => by
      have h := M.hQueryTape q hq
      cases hq' : M.queryOf q <;> simp only [hq', mapQuery, QueryKind.tapeIdx] at h ⊢ <;> exact h
    hStepLocal := M.hStepLocal, timeCoeff := M.timeCoeff, timeConst := M.timeConst }

private theorem compMachine_runSteps {k k' : Nat} (M : DlogtimeMachine k') (ρ : Fin k' → Fin k)
    (n : Nat) (args : Fin k → Fin n) : ∀ s cfg,
    (compMachine M ρ).runSteps n args s cfg = M.runSteps n (fun i => args (ρ i)) s cfg
  | 0, _ => rfl
  | s + 1, cfg => by
      simp only [DlogtimeMachine.runSteps]
      have hstep : (compMachine M ρ).stepConfig n args cfg =
          M.stepConfig n (fun i => args (ρ i)) cfg := by
        unfold DlogtimeMachine.stepConfig
        have hq : evalQuery n args cfg ((compMachine M ρ).queryOf cfg.state) =
            evalQuery n (fun i => args (ρ i)) cfg (M.queryOf cfg.state) := by
          change evalQuery n args cfg (mapQuery ρ (M.queryOf cfg.state)) = _
          cases M.queryOf cfg.state <;> rfl
        rw [hq]; rfl
      rw [hstep, compMachine_runSteps M ρ n args s]

/-- `DLOGTIME` predicates are closed under coordinate reindexing `ρ : Fin k' → Fin k`. -/
theorem InDlogtimePred.comp {k k' : Nat} {P : (n : Nat) → (Fin k' → Fin n) → Bool}
    (hP : InDlogtimePred P) (ρ : Fin k' → Fin k) :
    InDlogtimePred (fun n args => P n (fun i => args (ρ i))) :=
  let ⟨M, hh, he⟩ := hP
  ⟨compMachine M ρ, fun n args => by rw [compMachine_runSteps]; exact hh n _,
   fun n args => by unfold DlogtimeMachine.eval; rw [compMachine_runSteps]; exact he n _⟩

/-- `InDlogtimePredGe2` is closed under coordinate reindexing. -/
theorem InDlogtimePredGe2.comp {k k' : Nat} {P : (n : Nat) → (Fin k' → Fin n) → Bool}
    (hP : InDlogtimePredGe2 P) (ρ : Fin k' → Fin k) :
    InDlogtimePredGe2 (fun n args => P n (fun i => args (ρ i))) :=
  let ⟨M, hh, he⟩ := hP
  ⟨compMachine M ρ, fun n args => by rw [compMachine_runSteps]; exact hh n _,
   fun n hn args => by unfold DlogtimeMachine.eval; rw [compMachine_runSteps]; exact he n hn _⟩

private def notMachine {k : Nat} (M : DlogtimeMachine k) : DlogtimeMachine k :=
  { M with accept := fun q => !(M.accept q) }

private theorem notMachine_runSteps {k : Nat} (M : DlogtimeMachine k) (n : Nat)
    (args : Fin k → Fin n) : ∀ s cfg,
    (notMachine M).runSteps n args s cfg = M.runSteps n args s cfg
  | 0, _ => rfl
  | s + 1, cfg => by
      simp only [DlogtimeMachine.runSteps]
      have hstep : (notMachine M).stepConfig n args cfg = M.stepConfig n args cfg := rfl
      rw [hstep, notMachine_runSteps M n args s]

/-- `DLOGTIME` predicates are closed under negation. -/
theorem InDlogtimePred.not {k : Nat} {P : (n : Nat) → (Fin k → Fin n) → Bool}
    (hP : InDlogtimePred P) :
    InDlogtimePred (fun n args => !(P n args)) :=
  let ⟨M, hh, he⟩ := hP
  ⟨notMachine M, fun n args => by rw [notMachine_runSteps]; exact hh n args,
   fun n args => by
     unfold DlogtimeMachine.eval; rw [notMachine_runSteps]
     exact congrArg (! ·) (he n args)⟩

/-- `InDlogtimePredGe2` is closed under negation. -/
theorem InDlogtimePredGe2.not {k : Nat} {P : (n : Nat) → (Fin k → Fin n) → Bool}
    (hP : InDlogtimePredGe2 P) :
    InDlogtimePredGe2 (fun n args => !(P n args)) :=
  let ⟨M, hh, he⟩ := hP
  ⟨notMachine M, fun n args => by rw [notMachine_runSteps]; exact hh n args,
   fun n hn args => by
     unfold DlogtimeMachine.eval; rw [notMachine_runSteps]
     exact congrArg (! ·) (he n hn args)⟩

private def shiftQuery {k : Nat} (off : Nat) : QueryKind k → QueryKind k
  | .none => .none
  | .argAtTape t a => .argAtTape (off + t) a
  | .argAtHead t a => .argAtHead (off + t) a
  | .lenAtHead t => .lenAtHead (off + t)
  | .headLtBitLen t => .headLtBitLen (off + t)

/-- Alternating 2-step parallel product machine computing `op (M1.eval) (M2.eval)`:
state `q = 2 * (q1 * M2.numStates + q2) + turn` advances `M1` on even turns (`turn = 0`) and
`M2` on odd turns (`turn = 1`) over disjoint tape banks `[0, M1.numTapes)` and
`[M1.numTapes, M1.numTapes + M2.numTapes)`. -/
private def binOpMachine {k : Nat} (op : Bool → Bool → Bool)
    (M1 M2 : DlogtimeMachine k) : DlogtimeMachine k :=
  let nS2 := M2.numStates
  let nT1 := M1.numTapes
  let q1Of (q : Nat) : Nat := (q / 2) / nS2
  let q2Of (q : Nat) : Nat := (q / 2) % nS2
  let enc (q1 q2 turn : Nat) : Nat := 2 * (q1 * nS2 + q2) + turn
  { numStates := 2 * (M1.numStates * nS2)
    numTapes := nT1 + M2.numTapes
    hStates := Nat.mul_pos (by decide) (Nat.mul_pos M1.hStates M2.hStates)
    hTapes := Nat.add_pos_left M1.hTapes M2.numTapes
    initState := enc M1.initState M2.initState 0
    hInit := by
      have h1 := M1.hInit; have h2 := M2.hInit
      have hle : (M1.initState + 1) * nS2 ≤ M1.numStates * nS2 := Nat.mul_le_mul_right _ h1
      rw [Nat.add_mul, Nat.one_mul] at hle; dsimp only [enc]; omega
    accept := fun q => op (M1.accept (q1Of q)) (M2.accept (q2Of q))
    halt := fun q => decide (q % 2 = 0) && M1.halt (q1Of q) && M2.halt (q2Of q)
    queryOf := fun q =>
      if q % 2 = 0 then M1.queryOf (q1Of q) else shiftQuery nT1 (M2.queryOf (q2Of q))
    step := fun q s qb =>
      let q1 := q1Of q; let q2 := q2Of q
      if q % 2 = 0 then
        if M1.halt q1 then (enc q1 q2 1, s, fun _ => .stay)
        else
          let r := M1.step q1 s qb
          (enc r.1 q2 1, fun t => if t < nT1 then r.2.1 t else s t,
            fun t => if t < nT1 then r.2.2 t else .stay)
      else
        if M2.halt q2 then (enc q1 q2 0, s, fun _ => .stay)
        else
          let r := M2.step q2 (fun t => s (nT1 + t)) qb
          (enc q1 r.1 0, fun t => if t < nT1 then s t else r.2.1 (t - nT1),
            fun t => if t < nT1 then .stay else r.2.2 (t - nT1))
    hStepState := fun q s qb hq => by
      have hdiv : q / 2 < M1.numStates * nS2 := by omega
      have hq1 : q1Of q < M1.numStates := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hdiv)
      have hq2 : q2Of q < nS2 := Nat.mod_lt _ M2.hStates
      have henc : ∀ a b t, a < M1.numStates → b < nS2 → t < 2 → enc a b t < 2 * (M1.numStates * nS2) := by
        intro a b t ha hb ht
        have hle : (a + 1) * nS2 ≤ M1.numStates * nS2 := Nat.mul_le_mul_right _ ha
        rw [Nat.add_mul, Nat.one_mul] at hle; dsimp only [enc]; omega
      by_cases hp : q % 2 = 0
      · simp only [hp, ↓reduceIte]
        cases hh1 : M1.halt (q1Of q)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact henc _ _ 1 (M1.hStepState _ _ _ hq1) hq2 (by decide)
        · simp only [↓reduceIte]; exact henc _ _ 1 hq1 hq2 (by decide)
      · simp only [hp, ↓reduceIte]
        cases hh2 : M2.halt (q2Of q)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact henc _ _ 0 hq1 (M2.hStepState _ _ _ hq2) (by decide)
        · simp only [↓reduceIte]; exact henc _ _ 0 hq1 hq2 (by decide)
    hQueryTape := fun q hq => by
      have hdiv : q / 2 < M1.numStates * nS2 := by omega
      have hq1 : q1Of q < M1.numStates := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hdiv)
      have hq2 : q2Of q < nS2 := Nat.mod_lt _ M2.hStates
      split
      · exact Nat.lt_trans (M1.hQueryTape _ hq1) (Nat.lt_add_of_pos_right M2.hTapes)
      · have h := M2.hQueryTape _ hq2
        cases hq' : M2.queryOf (q2Of q) <;> simp only [hq', shiftQuery, QueryKind.tapeIdx] at h ⊢ <;> omega
    hStepLocal := fun q s₁ s₂ qb hq hs => by
      have hdiv : q / 2 < M1.numStates * nS2 := by omega
      have hq1 : q1Of q < M1.numStates := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hdiv)
      have hq2 : q2Of q < nS2 := Nat.mod_lt _ M2.hStates
      by_cases hp : q % 2 = 0
      · simp only [hp, ↓reduceIte]
        cases hh1 : M1.halt (q1Of q)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hl := M1.hStepLocal (q1Of q) s₁ s₂ qb hq1 (fun t ht => hs t (by omega))
          refine ⟨congrArg (fun a => enc a (q2Of q) 1) hl.1, fun t ht => ?_⟩
          by_cases ht1 : t < nT1
          · simp only [ht1, ↓reduceIte]; exact hl.2 t ht1
          · simp only [ht1, ↓reduceIte]; exact ⟨hs t ht, trivial⟩
        · simp only [↓reduceIte]; exact ⟨trivial, fun t ht => ⟨hs t ht, trivial⟩⟩
      · simp only [hp, ↓reduceIte]
        cases hh2 : M2.halt (q2Of q)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hl := M2.hStepLocal (q2Of q) (fun t => s₁ (nT1 + t)) (fun t => s₂ (nT1 + t)) qb
            hq2 (fun t ht => hs (nT1 + t) (by omega))
          refine ⟨congrArg (fun b => enc (q1Of q) b 0) hl.1, fun t ht => ?_⟩
          by_cases ht1 : t < nT1
          · simp only [ht1, ↓reduceIte]; exact ⟨hs t ht, trivial⟩
          · simp only [ht1, ↓reduceIte]; exact hl.2 (t - nT1) (by omega)
        · simp only [↓reduceIte]; exact ⟨trivial, fun t ht => ⟨hs t ht, trivial⟩⟩
    timeCoeff := 2 * max M1.timeCoeff M2.timeCoeff
    timeConst := 2 * max M1.timeConst M2.timeConst }

private theorem binOpMachine_two_step {k : Nat} (op : Bool → Bool → Bool)
    (M1 M2 : DlogtimeMachine k) (n : Nat) (args : Fin k → Fin n) (cfg c1 c2 : DlogtimeConfig)
    (hq1 : c1.state < M1.numStates) (hq2 : c2.state < M2.numStates)
    (hst : cfg.state = 2 * (c1.state * M2.numStates + c2.state))
    (ht1 : ∀ t < M1.numTapes, cfg.tape t = c1.tape t ∧ cfg.head t = c1.head t)
    (ht2 : ∀ t < M2.numTapes, cfg.tape (M1.numTapes + t) = c2.tape t ∧
      cfg.head (M1.numTapes + t) = c2.head t) :
    let M := binOpMachine op M1 M2
    let cfg' := M.runSteps n args 2 cfg
    let c1' := M1.stepConfig n args c1
    let c2' := M2.stepConfig n args c2
    cfg'.state = 2 * (c1'.state * M2.numStates + c2'.state) ∧
    (∀ t < M1.numTapes, cfg'.tape t = c1'.tape t ∧ cfg'.head t = c1'.head t) ∧
    (∀ t < M2.numTapes, cfg'.tape (M1.numTapes + t) = c2'.tape t ∧
      cfg'.head (M1.numTapes + t) = c2'.head t) := by
  let M := binOpMachine op M1 M2
  have hmod0 : cfg.state % 2 = 0 := by omega
  have hq1_eq : (cfg.state / 2) / M2.numStates = c1.state := by
    have hd : cfg.state / 2 = c1.state * M2.numStates + c2.state := by omega
    rw [hd, Nat.mul_comm, Nat.mul_add_div M2.hStates, Nat.div_eq_of_lt hq2, Nat.add_zero]
  have hq2_eq : (cfg.state / 2) % M2.numStates = c2.state := by
    have hd : cfg.state / 2 = c1.state * M2.numStates + c2.state := by omega
    rw [hd, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hq2]
  by_cases hboth : M1.halt c1.state = true ∧ M2.halt c2.state = true
  · have hhm : M.halt cfg.state = true := by
      simp [M, binOpMachine, hmod0, hq1_eq, hq2_eq, hboth.1, hboth.2]
    have hc1 : M1.stepConfig n args c1 = c1 := by unfold DlogtimeMachine.stepConfig; simp [hboth.1]
    have hc2 : M2.stepConfig n args c2 = c2 := by unfold DlogtimeMachine.stepConfig; simp [hboth.2]
    dsimp only; rw [M.runSteps_of_halt n args cfg hhm 2, hc1, hc2]
    exact ⟨hst, ht1, ht2⟩
  · have hnh0 : M.halt cfg.state = false := by
      simp only [M, binOpMachine, hmod0, decide_true, Bool.true_and, hq1_eq, hq2_eq]
      cases h1 : M1.halt c1.state <;> cases h2 : M2.halt c2.state <;> simp_all
    -- Step 1: advance `M1` to `c1'`, preserve bank 2, set turn = 1.
    let c1' := M1.stepConfig n args c1
    let cfg1 := M.stepConfig n args cfg
    have hq1_step : c1'.state < M1.numStates := by
      dsimp only [c1']; unfold DlogtimeMachine.stepConfig
      cases h : M1.halt c1.state
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact M1.hStepState _ _ _ hq1
      · simp only [↓reduceIte]; exact hq1
    have hstep1 : cfg1.state = 2 * (c1'.state * M2.numStates + c2.state) + 1 ∧
        (∀ t < M1.numTapes, cfg1.tape t = c1'.tape t ∧ cfg1.head t = c1'.head t) ∧
        (∀ t < M2.numTapes, cfg1.tape (M1.numTapes + t) = c2.tape t ∧
          cfg1.head (M1.numTapes + t) = c2.head t) := by
      cases hh1 : M1.halt c1.state
      · have hq : evalQuery n args cfg (M.queryOf cfg.state) =
            evalQuery n args c1 (M1.queryOf c1.state) := by
          have : M.queryOf cfg.state = M1.queryOf c1.state := by
            simp [M, binOpMachine, hmod0, hq1_eq]
          rw [this]
          have hqt := M1.hQueryTape c1.state hq1
          cases hqk : M1.queryOf c1.state with
          | none => rfl
          | argAtTape t a => rw [hqk] at hqt; simp only [evalQuery, (ht1 t hqt).1]
          | argAtHead t a => rw [hqk] at hqt; simp only [evalQuery, (ht1 t hqt).2]
          | lenAtHead t => rw [hqk] at hqt; simp only [evalQuery, (ht1 t hqt).2]
          | headLtBitLen t => rw [hqk] at hqt; simp only [evalQuery, (ht1 t hqt).2]
        have hl1 := M1.hStepLocal c1.state (fun t => cfg.tape t (cfg.head t))
          (fun t => c1.tape t (c1.head t)) (evalQuery n args c1 (M1.queryOf c1.state)) hq1
          (fun t ht => by rw [(ht1 t ht).1, (ht1 t ht).2])
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [cfg1, c1']; unfold DlogtimeMachine.stepConfig
          rw [hnh0, hq, hh1]
          simp only [Bool.false_eq_true, ↓reduceIte, M, binOpMachine, hmod0, hq1_eq, hq2_eq, hh1, hl1.1]
        · intro t ht; constructor
          · funext p; dsimp only [cfg1, c1']; unfold DlogtimeMachine.stepConfig
            rw [hnh0, hq, hh1]
            simp only [Bool.false_eq_true, ↓reduceIte, M, binOpMachine, hmod0, hq1_eq, hq2_eq, hh1,
              ht, (ht1 t ht).1, (ht1 t ht).2, (hl1.2 t ht).1]
          · dsimp only [cfg1, c1']; unfold DlogtimeMachine.stepConfig
            rw [hnh0, hq, hh1]
            simp only [Bool.false_eq_true, ↓reduceIte, M, binOpMachine, hmod0, hq1_eq, hq2_eq, hh1,
              ht, (ht1 t ht).2, (hl1.2 t ht).2]
        · intro t ht
          have hnot : ¬ M1.numTapes + t < M1.numTapes := by omega
          constructor
          · funext p; dsimp only [cfg1]; unfold DlogtimeMachine.stepConfig
            rw [hnh0, hq]; simp only [Bool.false_eq_true, ↓reduceIte, M, binOpMachine, hmod0, hq1_eq,
              hq2_eq, hh1, hnot]
            rw [(ht2 t ht).1, (ht2 t ht).2]; by_cases h : p = c2.head t <;> simp [h]
          · dsimp only [cfg1]; unfold DlogtimeMachine.stepConfig
            rw [hnh0, hq]; simp only [Bool.false_eq_true, ↓reduceIte, M, binOpMachine, hmod0, hq1_eq,
              hq2_eq, hh1, hnot, moveHead]; exact (ht2 t ht).2
      · have hc1_eq : c1' = c1 := by dsimp only [c1']; unfold DlogtimeMachine.stepConfig; simp [hh1]
        rw [hc1_eq]
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [cfg1]; unfold DlogtimeMachine.stepConfig
          rw [hnh0]; simp only [Bool.false_eq_true, ↓reduceIte, M, binOpMachine, hmod0, hq1_eq, hq2_eq, hh1]
        · intro t ht; constructor
          · funext p; dsimp only [cfg1]; unfold DlogtimeMachine.stepConfig
            rw [hnh0]; simp only [Bool.false_eq_true, ↓reduceIte, M, binOpMachine, hmod0, hq1_eq, hq2_eq, hh1]
            rw [(ht1 t ht).1, (ht1 t ht).2]; by_cases h : p = c1.head t <;> simp [h]
          · dsimp only [cfg1]; unfold DlogtimeMachine.stepConfig
            rw [hnh0]; simp only [Bool.false_eq_true, ↓reduceIte, M, binOpMachine, hmod0, hq1_eq, hq2_eq, hh1,
              moveHead]; exact (ht1 t ht).2
        · intro t ht; constructor
          · funext p; dsimp only [cfg1]; unfold DlogtimeMachine.stepConfig
            rw [hnh0]; simp only [Bool.false_eq_true, ↓reduceIte, M, binOpMachine, hmod0, hq1_eq, hq2_eq, hh1]
            rw [(ht2 t ht).1, (ht2 t ht).2]; by_cases h : p = c2.head t <;> simp [h]
          · dsimp only [cfg1]; unfold DlogtimeMachine.stepConfig
            rw [hnh0]; simp only [Bool.false_eq_true, ↓reduceIte, M, binOpMachine, hmod0, hq1_eq, hq2_eq, hh1,
              moveHead]; exact (ht2 t ht).2
    -- Step 2: advance `M2` to `c2'`, preserve bank 1, set turn = 0.
    rcases hstep1 with ⟨hst1, ht1_1, ht2_1⟩
    have hmod1 : ¬ cfg1.state % 2 = 0 := by omega
    have hnh1 : M.halt cfg1.state = false := by simp [M, binOpMachine, hmod1]
    have hq1_eq1 : (cfg1.state / 2) / M2.numStates = c1'.state := by
      have hd : cfg1.state / 2 = c1'.state * M2.numStates + c2.state := by omega
      rw [hd, Nat.mul_comm, Nat.mul_add_div M2.hStates, Nat.div_eq_of_lt hq2, Nat.add_zero]
    have hq2_eq1 : (cfg1.state / 2) % M2.numStates = c2.state := by
      have hd : cfg1.state / 2 = c1'.state * M2.numStates + c2.state := by omega
      rw [hd, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hq2]
    let c2' := M2.stepConfig n args c2
    change (M.stepConfig n args cfg1).state = 2 * (c1'.state * M2.numStates + c2'.state) ∧
      (∀ t < M1.numTapes, (M.stepConfig n args cfg1).tape t = c1'.tape t ∧
        (M.stepConfig n args cfg1).head t = c1'.head t) ∧
      (∀ t < M2.numTapes, (M.stepConfig n args cfg1).tape (M1.numTapes + t) = c2'.tape t ∧
        (M.stepConfig n args cfg1).head (M1.numTapes + t) = c2'.head t)
    cases hh2 : M2.halt c2.state
    · have hq : evalQuery n args cfg1 (M.queryOf cfg1.state) =
          evalQuery n args c2 (M2.queryOf c2.state) := by
        have : M.queryOf cfg1.state = shiftQuery M1.numTapes (M2.queryOf c2.state) := by
          simp [M, binOpMachine, hmod1, hq2_eq1]
        rw [this]
        have hqt := M2.hQueryTape c2.state hq2
        cases hqk : M2.queryOf c2.state with
        | none => rfl
        | argAtTape t a => rw [hqk] at hqt; simp only [shiftQuery, evalQuery, (ht2_1 t hqt).1]
        | argAtHead t a => rw [hqk] at hqt; simp only [shiftQuery, evalQuery, (ht2_1 t hqt).2]
        | lenAtHead t => rw [hqk] at hqt; simp only [shiftQuery, evalQuery, (ht2_1 t hqt).2]
        | headLtBitLen t => rw [hqk] at hqt; simp only [shiftQuery, evalQuery, (ht2_1 t hqt).2]
      have hl2 := M2.hStepLocal c2.state (fun t => cfg1.tape (M1.numTapes + t) (cfg1.head (M1.numTapes + t)))
        (fun t => c2.tape t (c2.head t)) (evalQuery n args c2 (M2.queryOf c2.state)) hq2
        (fun t ht => by rw [(ht2_1 t ht).1, (ht2_1 t ht).2])
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [c2']; unfold DlogtimeMachine.stepConfig
        rw [hnh1, hq, hh2]
        simp only [Bool.false_eq_true, ↓reduceIte, M, binOpMachine, hmod1, hq1_eq1, hq2_eq1, hh2,
          hl2.1, Nat.add_zero]
      · intro t ht; constructor
        · funext p; unfold DlogtimeMachine.stepConfig
          rw [hnh1, hq]; simp only [Bool.false_eq_true, ↓reduceIte, M, binOpMachine, hmod1, hq1_eq1,
            hq2_eq1, hh2, ht]
          rw [(ht1_1 t ht).1, (ht1_1 t ht).2]; by_cases h : p = c1'.head t <;> simp [h]
        · unfold DlogtimeMachine.stepConfig
          rw [hnh1, hq]; simp only [Bool.false_eq_true, ↓reduceIte, M, binOpMachine, hmod1, hq1_eq1,
            hq2_eq1, hh2, ht, moveHead]; exact (ht1_1 t ht).2
      · intro t ht
        have hnot : ¬ M1.numTapes + t < M1.numTapes := by omega
        have hsub : M1.numTapes + t - M1.numTapes = t := Nat.add_sub_cancel_left _ _
        constructor
        · funext p; dsimp only [c2']; unfold DlogtimeMachine.stepConfig
          rw [hnh1, hq, hh2]
          simp only [Bool.false_eq_true, ↓reduceIte, M, binOpMachine, hmod1, hq1_eq1, hq2_eq1, hh2,
            hnot, hsub, (ht2_1 t ht).1, (ht2_1 t ht).2, (hl2.2 t ht).1]
        · dsimp only [c2']; unfold DlogtimeMachine.stepConfig
          rw [hnh1, hq, hh2]
          simp only [Bool.false_eq_true, ↓reduceIte, M, binOpMachine, hmod1, hq1_eq1, hq2_eq1, hh2,
            hnot, hsub, (ht2_1 t ht).2, (hl2.2 t ht).2]
    · have hc2_eq : c2' = c2 := by dsimp only [c2']; unfold DlogtimeMachine.stepConfig; simp [hh2]
      rw [hc2_eq]
      refine ⟨?_, ?_, ?_⟩
      · unfold DlogtimeMachine.stepConfig
        rw [hnh1]; simp only [Bool.false_eq_true, ↓reduceIte, M, binOpMachine, hmod1, hq1_eq1, hq2_eq1,
          hh2, Nat.add_zero]
      · intro t ht; constructor
        · funext p; unfold DlogtimeMachine.stepConfig
          rw [hnh1]; simp only [Bool.false_eq_true, ↓reduceIte, M, binOpMachine, hmod1, hq1_eq1, hq2_eq1, hh2]
          rw [(ht1_1 t ht).1, (ht1_1 t ht).2]; by_cases h : p = c1'.head t <;> simp [h]
        · unfold DlogtimeMachine.stepConfig
          rw [hnh1]; simp only [Bool.false_eq_true, ↓reduceIte, M, binOpMachine, hmod1, hq1_eq1, hq2_eq1, hh2,
            moveHead]; exact (ht1_1 t ht).2
      · intro t ht; constructor
        · funext p; unfold DlogtimeMachine.stepConfig
          rw [hnh1]; simp only [Bool.false_eq_true, ↓reduceIte, M, binOpMachine, hmod1, hq1_eq1, hq2_eq1, hh2]
          rw [(ht2_1 t ht).1, (ht2_1 t ht).2]; by_cases h : p = c2.head t <;> simp [h]
        · unfold DlogtimeMachine.stepConfig
          rw [hnh1]; simp only [Bool.false_eq_true, ↓reduceIte, M, binOpMachine, hmod1, hq1_eq1, hq2_eq1, hh2,
            moveHead]; exact (ht2_1 t ht).2

private theorem binOpMachine_runSteps {k : Nat} (op : Bool → Bool → Bool)
    (M1 M2 : DlogtimeMachine k) (n : Nat) (args : Fin k → Fin n) : ∀ s : Nat,
    let M := binOpMachine op M1 M2
    let cfg := M.runSteps n args (2 * s) M.initConfig
    let c1 := M1.runSteps n args s M1.initConfig
    let c2 := M2.runSteps n args s M2.initConfig
    cfg.state = 2 * (c1.state * M2.numStates + c2.state) ∧
    (∀ t < M1.numTapes, cfg.tape t = c1.tape t ∧ cfg.head t = c1.head t) ∧
    (∀ t < M2.numTapes, cfg.tape (M1.numTapes + t) = c2.tape t ∧
      cfg.head (M1.numTapes + t) = c2.head t)
  | 0 => ⟨by simp [binOpMachine, DlogtimeMachine.runSteps, DlogtimeMachine.initConfig],
          fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
  | s + 1 => by
      have ⟨hst, ht1, ht2⟩ := binOpMachine_runSteps op M1 M2 n args s
      let M := binOpMachine op M1 M2
      have hsplit : 2 * (s + 1) = 2 * s + 2 := by omega
      have hs1 : s + 1 = s + 1 := rfl
      have hstep := binOpMachine_two_step op M1 M2 n args
        (M.runSteps n args (2 * s) M.initConfig)
        (M1.runSteps n args s M1.initConfig)
        (M2.runSteps n args s M2.initConfig)
        (M1.runSteps_state_lt n args s _ M1.hInit)
        (M2.runSteps_state_lt n args s _ M2.hInit) hst ht1 ht2
      dsimp only at hstep ⊢
      rw [hsplit, M.runSteps_add, M1.runSteps_add n args s 1, M2.runSteps_add n args s 1]
      exact hstep

/-- `DLOGTIME` predicates are closed under every binary Boolean connective `op`. -/
theorem InDlogtimePred.binOp {k : Nat} (op : Bool → Bool → Bool)
    {P Q : (n : Nat) → (Fin k → Fin n) → Bool}
    (hP : InDlogtimePred P) (hQ : InDlogtimePred Q) :
    InDlogtimePred (fun n args => op (P n args) (Q n args)) := by
  obtain ⟨M1, hh1, he1⟩ := hP; obtain ⟨M2, hh2, he2⟩ := hQ
  have hfin : ∀ n args,
      ((binOpMachine op M1 M2).runSteps n args ((binOpMachine op M1 M2).timeBound n)
        (binOpMachine op M1 M2).initConfig).state =
      2 * ((M1.runSteps n args (M1.timeBound n) M1.initConfig).state * M2.numStates +
           (M2.runSteps n args (M2.timeBound n) M2.initConfig).state) := fun n args => by
    let T := max M1.timeCoeff M2.timeCoeff * bitLen n + max M1.timeConst M2.timeConst
    have htb : (binOpMachine op M1 M2).timeBound n = 2 * T := by
      simp only [DlogtimeMachine.timeBound, binOpMachine, T, Nat.mul_add, Nat.mul_assoc]
    have h1le : M1.timeBound n ≤ T :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)) (Nat.le_max_left _ _)
    have h2le : M2.timeBound n ≤ T :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
    rw [htb, (binOpMachine_runSteps op M1 M2 n args T).1,
        M1.runSteps_ge_of_halt n args h1le (hh1 n args),
        M2.runSteps_ge_of_halt n args h2le (hh2 n args)]
  have hdec : ∀ n args,
      let q := 2 * ((M1.runSteps n args (M1.timeBound n) M1.initConfig).state * M2.numStates +
                    (M2.runSteps n args (M2.timeBound n) M2.initConfig).state)
      (q / 2) / M2.numStates = (M1.runSteps n args (M1.timeBound n) M1.initConfig).state ∧
      (q / 2) % M2.numStates = (M2.runSteps n args (M2.timeBound n) M2.initConfig).state := fun n args => by
    have hlt2 := M2.runSteps_state_lt n args (M2.timeBound n) M2.initConfig M2.hInit
    exact ⟨by rw [Nat.mul_div_cancel_left _ (by decide), Nat.mul_comm, Nat.mul_add_div M2.hStates,
                  Nat.div_eq_of_lt hlt2, Nat.add_zero],
           by rw [Nat.mul_div_cancel_left _ (by decide), Nat.mul_comm, Nat.mul_add_mod,
                  Nat.mod_eq_of_lt hlt2]⟩
  refine ⟨binOpMachine op M1 M2, fun n args => ?_, fun n args => ?_⟩
  · have ⟨hq1, hq2⟩ := hdec n args; rw [hfin]
    simp only [binOpMachine, hq1, hq2, hh1 n args, hh2 n args, Nat.mul_mod_right, decide_true, Bool.true_and]
  · have ⟨hq1, hq2⟩ := hdec n args; unfold DlogtimeMachine.eval; rw [hfin]
    simp only [binOpMachine, hq1, hq2]
    exact congr (congrArg op (he1 n args)) (he2 n args)

/-- `InDlogtimePredGe2` is closed under every binary Boolean connective `op`. -/
theorem InDlogtimePredGe2.binOp {k : Nat} (op : Bool → Bool → Bool)
    {P Q : (n : Nat) → (Fin k → Fin n) → Bool}
    (hP : InDlogtimePredGe2 P) (hQ : InDlogtimePredGe2 Q) :
    InDlogtimePredGe2 (fun n args => op (P n args) (Q n args)) := by
  obtain ⟨M1, hh1, he1⟩ := hP; obtain ⟨M2, hh2, he2⟩ := hQ
  have hcomb : InDlogtimePred (fun n args => op (M1.eval n args) (M2.eval n args)) :=
    InDlogtimePred.binOp op ⟨M1, hh1, fun _ _ => rfl⟩ ⟨M2, hh2, fun _ _ => rfl⟩
  exact hcomb.toGe2.ofEq (fun n hn args => congr (congrArg op (he1 n hn args)) (he2 n hn args))

/-- Conjunction `P ∧ Q` of `DLOGTIME` predicates. -/
theorem InDlogtimePred.and {k : Nat} {P Q : (n : Nat) → (Fin k → Fin n) → Bool}
    (hP : InDlogtimePred P) (hQ : InDlogtimePred Q) :
    InDlogtimePred (fun n args => P n args && Q n args) := hP.binOp (· && ·) hQ

/-- Disjunction `P ∨ Q` of `DLOGTIME` predicates. -/
theorem InDlogtimePred.or {k : Nat} {P Q : (n : Nat) → (Fin k → Fin n) → Bool}
    (hP : InDlogtimePred P) (hQ : InDlogtimePred Q) :
    InDlogtimePred (fun n args => P n args || Q n args) := hP.binOp (· || ·) hQ

/-- Conjunction on `InDlogtimePredGe2`. -/
theorem InDlogtimePredGe2.and {k : Nat} {P Q : (n : Nat) → (Fin k → Fin n) → Bool}
    (hP : InDlogtimePredGe2 P) (hQ : InDlogtimePredGe2 Q) :
    InDlogtimePredGe2 (fun n args => P n args && Q n args) := hP.binOp (· && ·) hQ

/-- Disjunction on `InDlogtimePredGe2`. -/
theorem InDlogtimePredGe2.or {k : Nat} {P Q : (n : Nat) → (Fin k → Fin n) → Bool}
    (hP : InDlogtimePredGe2 P) (hQ : InDlogtimePredGe2 Q) :
    InDlogtimePredGe2 (fun n args => P n args || Q n args) := hP.binOp (· || ·) hQ

/-- Finite conjunction over `Fin m` of `DLOGTIME` predicates. -/
theorem InDlogtimePred.finAll {k m : Nat} (Ps : Fin m → (n : Nat) → (Fin k → Fin n) → Bool)
    (hPs : ∀ i : Fin m, InDlogtimePred (Ps i)) :
    InDlogtimePred (fun n args => (List.finRange m).all (fun i => Ps i n args)) := by
  induction m with
  | zero => exact (InDlogtimePred.const true).ofEq (fun _ _ => rfl)
  | succ m ih =>
      exact ((hPs 0).and (ih (fun i => Ps i.succ) (fun i => hPs i.succ))).ofEq (fun n args => by
        rw [List.finRange_succ, List.all_cons, List.all_map]; rfl)

/-- Finite disjunction over `Fin m` of `InDlogtimePredGe2` predicates. -/
theorem InDlogtimePredGe2.finAny {k m : Nat} (Ps : Fin m → (n : Nat) → (Fin k → Fin n) → Bool)
    (hPs : ∀ i : Fin m, InDlogtimePredGe2 (Ps i)) :
    InDlogtimePredGe2 (fun n args => (List.finRange m).any (fun i => Ps i n args)) := by
  induction m with
  | zero => exact (InDlogtimePred.const false).toGe2.ofEq (fun _ _ _ => rfl)
  | succ m ih =>
      exact ((hPs 0).or (ih (fun i => Ps i.succ) (fun i => hPs i.succ))).ofEq (fun n _ args => by
        rw [List.finRange_succ, List.any_cons, List.any_map]; rfl)

private def bitMachine {k : Nat} (a b : Fin k) : DlogtimeMachine k :=
  { numStates := 5, numTapes := 1, hStates := by decide, hTapes := Nat.zero_lt_one
    initState := 0, hInit := by decide, accept := fun q => decide (q = 3)
    halt := fun q => decide (q ≥ 3)
    queryOf := fun q => match q with
      | 0 => .headLtBitLen 0 | 1 => .argAtHead 0 b | 2 => .argAtTape 0 a | _ => .none
    step := fun q s qb => match q with
      | 0 => (if qb then 1 else 2, s, fun _ => .stay)
      | 1 => (0, fun _ => qb, fun _ => .right)
      | 2 => (if qb then 3 else 4, s, fun _ => .stay)
      | _ => (q, s, fun _ => .stay)
    hStepState := fun q _ qb hq => by
      match q with
      | 0 => cases qb <;> simp
      | 1 => simp
      | 2 => cases qb <;> simp
      | 3 | 4 => exact hq
      | q + 5 => omega
    hQueryTape := fun q _ => by match q with | 0 | 1 | 2 | _ + 3 => exact Nat.zero_lt_one
    hStepLocal := fun q _ _ _ _ hs => by
      match q with
      | 0 | 2 | _ + 3 => exact ⟨rfl, fun t ht => ⟨hs t ht, rfl⟩⟩
      | 1 => exact ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩
    timeCoeff := 2, timeConst := 2 }

/-- `Bit(args a, args b)` is computable in `DLOGTIME` (`2 * bitLen n + 2` steps). -/
theorem bitPred_inDlogtime {k : Nat} (a b : Fin k) :
    InDlogtimePred (fun (_n : Nat) (args : Fin k → Fin _n) => bitPred (args a).val (args b).val) := by
  let M := bitMachine a b
  have hloop : ∀ n args p, p ≤ bitLen n →
      let cfg := M.runSteps n args (2 * p) M.initConfig
      cfg.state = 0 ∧ cfg.head 0 = (p : Int) ∧
      (∀ i < p, cfg.tape 0 (i : Int) = bitPred (args b).val i) ∧
      (∀ i, p ≤ i → cfg.tape 0 (i : Int) = false) := by
    intro n args p; induction p with
    | zero => intro _; exact ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
    | succ p ih =>
        intro hp
        rw [show 2 * (p + 1) = 2 * p + 2 by omega, M.runSteps_add]
        have hprev := ih (by omega)
        generalize hcfg : M.runSteps n args (2 * p) M.initConfig = cfg at hprev ⊢
        rcases hprev with ⟨hst, hhd, hlt, hge⟩
        have hlt_bl : p < bitLen n := by omega
        have h1 : M.stepConfig n args cfg = { state := 1, tape := cfg.tape, head := cfg.head } := by
          unfold DlogtimeMachine.stepConfig
          have hnh : M.halt cfg.state = false := by rw [hst]; rfl
          have hq : evalQuery n args cfg (M.queryOf cfg.state) = true := by
            rw [hst]; simp [M, bitMachine, evalQuery, hhd, hlt_bl]
          rw [hnh, hq, hst]; simp only [Bool.false_eq_true, ↓reduceIte, M, bitMachine, moveHead]
          congr 1; funext t q; by_cases h : q = cfg.head t <;> simp [h]
        have h2 : M.stepConfig n args (M.stepConfig n args cfg) =
            { state := 0
              tape := fun t q => if q = cfg.head t then bitPred (args b).val p else cfg.tape t q
              head := fun t => cfg.head t + 1 } := by
          rw [h1]; unfold DlogtimeMachine.stepConfig
          have hq1 : evalQuery n args { state := 1, tape := cfg.tape, head := cfg.head } (M.queryOf 1) =
              bitPred (args b).val p := by simp [M, bitMachine, evalQuery, hhd]
          rw [hq1]; simp [M, bitMachine, moveHead]
        dsimp only [DlogtimeMachine.runSteps]
        rw [h2]; dsimp only; refine ⟨rfl, by rw [hhd]; omega, ?_, ?_⟩
        · intro i hi; by_cases hip : i = p
          · subst hip; simp [hhd]
          · have hne : (i : Int) ≠ cfg.head 0 := by omega
            simp [hne, hlt i (by omega)]
        · intro i hi; have hne : (i : Int) ≠ cfg.head 0 := by omega
          simp [hne, hge i (by omega)]
  have hfinal : ∀ n args, (M.runSteps n args (M.timeBound n) M.initConfig).state =
      if bitPred (args a).val (args b).val then 3 else 4 := by
    intro n args
    change (M.runSteps n args (2 * bitLen n + 2) M.initConfig).state = _
    rw [M.runSteps_add]
    have hprev := hloop n args (bitLen n) (Nat.le_refl _)
    generalize hcfg : M.runSteps n args (2 * bitLen n) M.initConfig = cfg at hprev ⊢
    rcases hprev with ⟨hst, hhd, hlt, _⟩
    have h1 : M.stepConfig n args cfg = { state := 2, tape := cfg.tape, head := cfg.head } := by
      unfold DlogtimeMachine.stepConfig
      have hnh : M.halt cfg.state = false := by rw [hst]; rfl
      have hq : evalQuery n args cfg (M.queryOf cfg.state) = false := by
        rw [hst]; simp [M, bitMachine, evalQuery, hhd]
      rw [hnh, hq, hst]; simp only [Bool.false_eq_true, ↓reduceIte, M, bitMachine, moveHead]
      congr 1; funext t q; by_cases h : q = cfg.head t <;> simp [h]
    have hread : readTapeUnsigned (cfg.tape 0) n = (args b).val := by
      unfold readTapeUnsigned
      have hc : ∀ m ≤ bitLen n, bitsVal (fun p => cfg.tape 0 (p : Int)) m = bitsVal (bitPred (args b).val) m := by
        intro m hm; induction m with
        | zero => rfl
        | succ m ihm => unfold bitsVal; rw [ihm (by omega), hlt m (by omega)]
      rw [hc (bitLen n) (Nat.le_refl _)]
      exact bitsVal_bitPred_eq (Nat.lt_trans (args b).isLt (lt_two_pow_bitLen n))
    change (M.stepConfig n args (M.stepConfig n args cfg)).state = _
    rw [h1]; unfold DlogtimeMachine.stepConfig
    have hq1 : evalQuery n args { state := 2, tape := cfg.tape, head := cfg.head } (M.queryOf 2) =
        bitPred (args a).val (args b).val := by simp [M, bitMachine, evalQuery, hread]
    rw [hq1]; simp only [M, bitMachine]
    cases bitPred (args a).val (args b).val <;> rfl
  refine ⟨M, fun n args => by rw [hfinal]; split <;> rfl, fun n args => ?_⟩
  unfold DlogtimeMachine.eval; rw [hfinal]
  cases h : bitPred (args a).val (args b).val <;> simp [h, M, bitMachine]

private def eqMachine {k : Nat} (a b : Fin k) : DlogtimeMachine k :=
  { numStates := 5, numTapes := 1, hStates := by decide, hTapes := Nat.zero_lt_one
    initState := 0, hInit := by decide, accept := fun q => decide (q = 3)
    halt := fun q => decide (q ≥ 3)
    queryOf := fun q => match q with
      | 0 => .headLtBitLen 0 | 1 => .argAtHead 0 a | 2 => .argAtHead 0 b | _ => .none
    step := fun q s qb => match q with
      | 0 => (if qb then 1 else 3, s, fun _ => .stay)
      | 1 => (2, fun _ => qb, fun _ => .stay)
      | 2 => (if s 0 == qb then 0 else 4, s, fun _ => if s 0 == qb then .right else .stay)
      | _ => (q, s, fun _ => .stay)
    hStepState := fun q s qb hq => by
      match q with
      | 0 => cases qb <;> simp
      | 1 => simp
      | 2 => cases (s 0 == qb) <;> simp
      | 3 | 4 => exact hq
      | q + 5 => omega
    hQueryTape := fun q _ => by match q with | 0 | 1 | 2 | _ + 3 => exact Nat.zero_lt_one
    hStepLocal := fun q s₁ s₂ _ _ hs => by
      have h0 : s₁ 0 = s₂ 0 := hs 0 Nat.zero_lt_one
      match q with
      | 0 | _ + 3 => exact ⟨rfl, fun t ht => ⟨hs t ht, rfl⟩⟩
      | 1 => exact ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩
      | 2 => exact ⟨by simp [h0], fun t ht => ⟨hs t ht, by simp [h0]⟩⟩
    timeCoeff := 3, timeConst := 1 }

/-- Equality `args a = args b` is computable in `DLOGTIME` (`3 * bitLen n + 1` steps). -/
theorem eqPred_inDlogtime {k : Nat} (a b : Fin k) :
    InDlogtimePred (fun (_n : Nat) (args : Fin k → Fin _n) => decide (args a = args b)) := by
  let M := eqMachine a b
  have hloop : ∀ n args p, p ≤ bitLen n →
      let cfg := M.runSteps n args (3 * p) M.initConfig
      ((∀ i < p, bitPred (args a).val i = bitPred (args b).val i) →
        cfg.state = 0 ∧ cfg.head 0 = (p : Int)) ∧
      (¬ (∀ i < p, bitPred (args a).val i = bitPred (args b).val i) → cfg.state = 4) := by
    intro n args p; induction p with
    | zero =>
        intro _
        exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd (fun _ hi => absurd hi (Nat.not_lt_zero _)) h⟩
    | succ p ih =>
        intro hp
        rw [show 3 * (p + 1) = 3 * p + 3 by omega, M.runSteps_add]
        have hprev := ih (by omega)
        generalize hcfg : M.runSteps n args (3 * p) M.initConfig = cfg at hprev ⊢
        rcases hprev with ⟨hprevT, hprevF⟩
        constructor
        · intro hall_s
          have ⟨hst, hhd⟩ := hprevT (fun i hi => hall_s i (by omega))
          have hbit_p : bitPred (args a).val p = bitPred (args b).val p := hall_s p (Nat.lt_succ_self p)
          have hlt_bl : p < bitLen n := by omega
          have h1 : M.stepConfig n args cfg = { state := 1, tape := cfg.tape, head := cfg.head } := by
            unfold DlogtimeMachine.stepConfig
            have hnh : M.halt cfg.state = false := by rw [hst]; rfl
            have hq : evalQuery n args cfg (M.queryOf cfg.state) = true := by
              rw [hst]; simp [M, eqMachine, evalQuery, hhd, hlt_bl]
            rw [hnh, hq, hst]; simp only [Bool.false_eq_true, ↓reduceIte, M, eqMachine, moveHead]
            congr 1; funext t q; by_cases h : q = cfg.head t <;> simp [h]
          have h2 : M.stepConfig n args (M.stepConfig n args cfg) =
              { state := 2
                tape := fun t q => if q = cfg.head t then bitPred (args a).val p else cfg.tape t q
                head := cfg.head } := by
            rw [h1]; unfold DlogtimeMachine.stepConfig
            have hq1 : evalQuery n args { state := 1, tape := cfg.tape, head := cfg.head } (M.queryOf 1) =
                bitPred (args a).val p := by simp [M, eqMachine, evalQuery, hhd]
            rw [hq1]; simp [M, eqMachine, moveHead]
          change (M.stepConfig n args (M.stepConfig n args (M.stepConfig n args cfg))).state = 0 ∧
            (M.stepConfig n args (M.stepConfig n args (M.stepConfig n args cfg))).head 0 = ((p + 1 : Nat) : Int)
          rw [h2]; unfold DlogtimeMachine.stepConfig
          simp [M, eqMachine, evalQuery, hhd, hbit_p, moveHead]
        · intro hnot_s
          by_cases hall_p : ∀ i < p, bitPred (args a).val i = bitPred (args b).val i
          · have ⟨hst, hhd⟩ := hprevT hall_p
            have hbit_p : bitPred (args a).val p ≠ bitPred (args b).val p := fun heq =>
              hnot_s (fun i hi => if hip : i = p then hip ▸ heq else hall_p i (by omega))
            have hlt_bl : p < bitLen n := by omega
            have h1 : M.stepConfig n args cfg = { state := 1, tape := cfg.tape, head := cfg.head } := by
              unfold DlogtimeMachine.stepConfig
              have hnh : M.halt cfg.state = false := by rw [hst]; rfl
              have hq : evalQuery n args cfg (M.queryOf cfg.state) = true := by
                rw [hst]; simp [M, eqMachine, evalQuery, hhd, hlt_bl]
              rw [hnh, hq, hst]; simp only [Bool.false_eq_true, ↓reduceIte, M, eqMachine, moveHead]
              congr 1; funext t q; by_cases h : q = cfg.head t <;> simp [h]
            have h2 : M.stepConfig n args (M.stepConfig n args cfg) =
                { state := 2
                  tape := fun t q => if q = cfg.head t then bitPred (args a).val p else cfg.tape t q
                  head := cfg.head } := by
              rw [h1]; unfold DlogtimeMachine.stepConfig
              have hq1 : evalQuery n args { state := 1, tape := cfg.tape, head := cfg.head } (M.queryOf 1) =
                  bitPred (args a).val p := by simp [M, eqMachine, evalQuery, hhd]
              rw [hq1]; simp [M, eqMachine, moveHead]
            change (M.stepConfig n args (M.stepConfig n args (M.stepConfig n args cfg))).state = 4
            rw [h2]; unfold DlogtimeMachine.stepConfig
            simp [M, eqMachine, evalQuery, hhd, hbit_p]
          · have hst4 : cfg.state = 4 := hprevF hall_p
            have hh : M.halt cfg.state = true := by rw [hst4]; rfl
            rw [M.runSteps_of_halt n args cfg hh 3, hst4]
  have hfinal : ∀ n args, (M.runSteps n args (M.timeBound n) M.initConfig).state =
      if args a = args b then 3 else 4 := by
    intro n args
    change (M.runSteps n args (3 * bitLen n + 1) M.initConfig).state = _
    rw [M.runSteps_add]
    have hbl := hloop n args (bitLen n) (Nat.le_refl _)
    generalize hcfg : M.runSteps n args (3 * bitLen n) M.initConfig = cfg at hbl ⊢
    rcases hbl with ⟨hblT, hblF⟩
    by_cases heq : args a = args b
    · have ⟨hst, hhd⟩ := hblT (fun _ _ => by rw [heq])
      simp only [heq, ↓reduceIte]
      change (M.stepConfig n args cfg).state = 3
      unfold DlogtimeMachine.stepConfig
      have hnh : M.halt cfg.state = false := by rw [hst]; rfl
      have hq : evalQuery n args cfg (M.queryOf cfg.state) = false := by
        rw [hst]; simp [M, eqMachine, evalQuery, hhd]
      rw [hnh, hq, hst]; rfl
    · have hnot : ¬ (∀ i < bitLen n, bitPred (args a).val i = bitPred (args b).val i) := fun hall =>
        heq (Fin.ext (nat_ext_bitPred (Nat.lt_trans (args a).isLt (lt_two_pow_bitLen n))
          (Nat.lt_trans (args b).isLt (lt_two_pow_bitLen n)) hall))
      have hst4 : cfg.state = 4 := hblF hnot
      simp only [heq, ↓reduceIte]
      have hh : M.halt cfg.state = true := by rw [hst4]; rfl
      rw [M.runSteps_of_halt n args cfg hh 1, hst4]
  refine ⟨M, fun n args => by rw [hfinal]; split <;> rfl, fun n args => ?_⟩
  unfold DlogtimeMachine.eval; rw [hfinal]
  by_cases heq : args a = args b <;> simp [heq, M, eqMachine]

/-- Helper: LSB-to-MSB lexicographic bit comparison computing `x % 2 ^ p < y % 2 ^ p`. -/
def ltBitsUpTo (x y : Nat) : Nat → Bool
  | 0 => false
  | p + 1 => if bitPred x p == bitPred y p then ltBitsUpTo x y p else bitPred y p

/-- Exact characterization: `ltBitsUpTo x y p = decide (x % 2 ^ p < y % 2 ^ p)`. -/
theorem ltBitsUpTo_eq (x y : Nat) : ∀ p : Nat, ltBitsUpTo x y p = decide (x % 2 ^ p < y % 2 ^ p)
  | 0 => by simp [ltBitsUpTo, Nat.mod_one]
  | p + 1 => by
      unfold ltBitsUpTo
      rw [ltBitsUpTo_eq x y p, mod_two_pow_succ_bitPred x p, mod_two_pow_succ_bitPred y p]
      have hxm : x % 2 ^ p < 2 ^ p := Nat.mod_lt _ (Nat.two_pow_pos p)
      have hym : y % 2 ^ p < 2 ^ p := Nat.mod_lt _ (Nat.two_pow_pos p)
      cases bitPred x p <;> cases bitPred y p <;> simp [boolNat] <;> omega

private def ltMachine {k : Nat} (a b : Fin k) : DlogtimeMachine k :=
  { numStates := 8, numTapes := 1, hStates := by decide, hTapes := Nat.zero_lt_one
    initState := 0, hInit := by decide, accept := fun q => decide (q = 6)
    halt := fun q => decide (q ≥ 6)
    queryOf := fun q => match q with
      | 0 | 1 => .headLtBitLen 0 | 2 | 3 => .argAtHead 0 a | 4 | 5 => .argAtHead 0 b | _ => .none
    step := fun q s qb => match q with
      | 0 => (if qb then 2 else 7, s, fun _ => .stay)
      | 1 => (if qb then 3 else 6, s, fun _ => .stay)
      | 2 => (4, fun _ => qb, fun _ => .stay)
      | 3 => (5, fun _ => qb, fun _ => .stay)
      | 4 => (if (if s 0 == qb then false else qb) then 1 else 0, s, fun _ => .right)
      | 5 => (if (if s 0 == qb then true else qb) then 1 else 0, s, fun _ => .right)
      | _ => (q, s, fun _ => .stay)
    hStepState := fun q s qb hq => by
      match q with
      | 0 | 1 => cases qb <;> simp
      | 2 | 3 => simp
      | 4 | 5 => cases s 0 <;> cases qb <;> simp
      | 6 | 7 => exact hq
      | q + 8 => omega
    hQueryTape := fun q _ => by match q with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => exact Nat.zero_lt_one
    hStepLocal := fun q s₁ s₂ _ _ hs => by
      have h0 : s₁ 0 = s₂ 0 := hs 0 Nat.zero_lt_one
      match q with
      | 0 | 1 | _ + 6 => exact ⟨rfl, fun t ht => ⟨hs t ht, rfl⟩⟩
      | 2 | 3 => exact ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩
      | 4 | 5 => exact ⟨by simp [h0], fun t ht => ⟨hs t ht, rfl⟩⟩
    timeCoeff := 3, timeConst := 1 }

/-- Strict inequality `args a < args b` is computable in `DLOGTIME` (`3 * bitLen n + 1` steps). -/
theorem ltPred_inDlogtime {k : Nat} (a b : Fin k) :
    InDlogtimePred (fun (_n : Nat) (args : Fin k → Fin _n) => decide ((args a).val < (args b).val)) := by
  let M := ltMachine a b
  have hloop : ∀ n args p, p ≤ bitLen n →
      let cfg := M.runSteps n args (3 * p) M.initConfig
      cfg.state = (if ltBitsUpTo (args a).val (args b).val p then 1 else 0) ∧
      cfg.head 0 = (p : Int) := by
    intro n args p; induction p with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ p ih =>
        intro hp
        rw [show 3 * (p + 1) = 3 * p + 3 by omega, M.runSteps_add]
        have hprev := ih (by omega)
        generalize hcfg : M.runSteps n args (3 * p) M.initConfig = cfg at hprev ⊢
        rcases hprev with ⟨hst, hhd⟩
        have hlt_bl : p < bitLen n := by omega
        have h1 : M.stepConfig n args cfg =
            { state := if ltBitsUpTo (args a).val (args b).val p then 3 else 2
              tape := cfg.tape, head := cfg.head } := by
          unfold DlogtimeMachine.stepConfig
          cases hst_v : ltBitsUpTo (args a).val (args b).val p <;> rw [hst_v] at hst <;>
            simp only [Bool.false_eq_true, ↓reduceIte] at hst ⊢
          · have hnh : M.halt cfg.state = false := by rw [hst]; rfl
            have hq : evalQuery n args cfg (M.queryOf cfg.state) = true := by
              rw [hst]; simp [M, ltMachine, evalQuery, hhd, hlt_bl]
            rw [hnh, hq, hst]; simp only [Bool.false_eq_true, ↓reduceIte, M, ltMachine, moveHead]
            congr 1; funext t q; by_cases h : q = cfg.head t <;> simp [h]
          · have hnh : M.halt cfg.state = false := by rw [hst]; rfl
            have hq : evalQuery n args cfg (M.queryOf cfg.state) = true := by
              rw [hst]; simp [M, ltMachine, evalQuery, hhd, hlt_bl]
            rw [hnh, hq, hst]; simp only [Bool.false_eq_true, ↓reduceIte, M, ltMachine, moveHead]
            congr 1; funext t q; by_cases h : q = cfg.head t <;> simp [h]
        have h2 : M.stepConfig n args (M.stepConfig n args cfg) =
            { state := if ltBitsUpTo (args a).val (args b).val p then 5 else 4
              tape := fun t q => if q = cfg.head t then bitPred (args a).val p else cfg.tape t q
              head := cfg.head } := by
          rw [h1]; unfold DlogtimeMachine.stepConfig
          cases ltBitsUpTo (args a).val (args b).val p <;> simp [M, ltMachine, evalQuery, hhd, moveHead]
        change (M.stepConfig n args (M.stepConfig n args (M.stepConfig n args cfg))).state =
            (if ltBitsUpTo (args a).val (args b).val (p + 1) then 1 else 0) ∧
          (M.stepConfig n args (M.stepConfig n args (M.stepConfig n args cfg))).head 0 = ((p + 1 : Nat) : Int)
        rw [h2, show ltBitsUpTo (args a).val (args b).val (p + 1) =
          if bitPred (args a).val p == bitPred (args b).val p then ltBitsUpTo (args a).val (args b).val p
          else bitPred (args b).val p from rfl]
        cases hst_v : ltBitsUpTo (args a).val (args b).val p
        · simp only [Bool.false_eq_true, ↓reduceIte]; unfold DlogtimeMachine.stepConfig; dsimp only
          have hq2 : evalQuery n args
              { state := 4, tape := fun t q => if q = cfg.head t then bitPred (args a).val p else cfg.tape t q
                head := cfg.head } (M.queryOf 4) = bitPred (args b).val p := by
            simp [M, ltMachine, evalQuery, hhd]
          rw [hq2]; simp only [M, ltMachine, moveHead, hhd]
          cases bitPred (args a).val p <;> cases bitPred (args b).val p <;> simp [hhd]
        · simp only [↓reduceIte]; unfold DlogtimeMachine.stepConfig; dsimp only
          have hq2 : evalQuery n args
              { state := 5, tape := fun t q => if q = cfg.head t then bitPred (args a).val p else cfg.tape t q
                head := cfg.head } (M.queryOf 5) = bitPred (args b).val p := by
            simp [M, ltMachine, evalQuery, hhd]
          rw [hq2]; simp only [M, ltMachine, moveHead, hhd]
          cases bitPred (args a).val p <;> cases bitPred (args b).val p <;> simp [hhd]
  have hfinal : ∀ n args, (M.runSteps n args (M.timeBound n) M.initConfig).state =
      if (args a).val < (args b).val then 6 else 7 := by
    intro n args
    change (M.runSteps n args (3 * bitLen n + 1) M.initConfig).state = _
    rw [M.runSteps_add]
    have hprev := hloop n args (bitLen n) (Nat.le_refl _)
    generalize hcfg : M.runSteps n args (3 * bitLen n) M.initConfig = cfg at hprev ⊢
    rcases hprev with ⟨hst, hhd⟩
    have hlt_eq : ltBitsUpTo (args a).val (args b).val (bitLen n) =
        decide ((args a).val < (args b).val) := by
      rw [ltBitsUpTo_eq,
          Nat.mod_eq_of_lt (Nat.lt_trans (args a).isLt (lt_two_pow_bitLen n)),
          Nat.mod_eq_of_lt (Nat.lt_trans (args b).isLt (lt_two_pow_bitLen n))]
    rw [hlt_eq] at hst
    change (M.stepConfig n args cfg).state = _
    unfold DlogtimeMachine.stepConfig
    by_cases hlt : (args a).val < (args b).val <;> simp [hlt, hst, M, ltMachine, evalQuery, hhd]
  refine ⟨M, fun n args => by rw [hfinal]; split <;> rfl, fun n args => ?_⟩
  unfold DlogtimeMachine.eval; rw [hfinal]
  by_cases hlt : (args a).val < (args b).val <;> simp [hlt, M, ltMachine]

private def constEqMachine {k : Nat} (a : Fin k) (c : Nat) : DlogtimeMachine k :=
  let B := bitLen c
  { numStates := 2 * B + 4, numTapes := 1, hStates := by omega, hTapes := Nat.zero_lt_one
    initState := 0, hInit := by omega, accept := fun q => decide (q = 2 * B + 2)
    halt := fun q => decide (q ≥ 2 * B + 2)
    queryOf := fun q =>
      if q ≤ B then .headLtBitLen 0 else if q ≤ 2 * B + 1 then .argAtHead 0 a else .none
    step := fun q s qb =>
      if q ≤ B then
        (if qb then B + 1 + q else if decide (c < 2 ^ q) then 2 * B + 2 else 2 * B + 3,
         s, fun _ => .stay)
      else if q ≤ 2 * B + 1 then
        let idx := q - (B + 1)
        let exp := if idx < B then bitPred c idx else false
        let nextIdx := if idx < B then idx + 1 else B
        (if qb == exp then nextIdx else 2 * B + 3, s, fun _ => if qb == exp then .right else .stay)
      else (q, s, fun _ => .stay)
    hStepState := fun q _ qb hq => by
      by_cases h1 : q ≤ B
      · simp only [h1, ↓reduceIte]; cases qb
        · simp only [Bool.false_eq_true, ↓reduceIte]; split <;> omega
        · simp only [↓reduceIte]; omega
      · by_cases h2 : q ≤ 2 * B + 1
        · simp only [h1, h2, ↓reduceIte]
          by_cases hidx : q - (B + 1) < B <;> simp only [hidx, ↓reduceIte] <;> split <;> omega
        · simp only [h1, h2, ↓reduceIte]; exact hq
    hQueryTape := fun q _ => by
      by_cases h1 : q ≤ B
      · simp [h1, QueryKind.tapeIdx]
      · by_cases h2 : q ≤ 2 * B + 1 <;> simp [h1, h2, QueryKind.tapeIdx]
    hStepLocal := fun q _ _ _ _ hs => by
      by_cases h1 : q ≤ B
      · simp [h1]; exact hs 0 Nat.zero_lt_one
      · by_cases h2 : q ≤ 2 * B + 1 <;> simp [h1, h2] <;> exact hs 0 Nat.zero_lt_one
    timeCoeff := 2, timeConst := 1 }

/-- Comparing `args a` against any fixed constant `c : Nat` is in `DLOGTIME`. -/
theorem constEq_inDlogtime {k : Nat} (a : Fin k) (c : Nat) :
    InDlogtimePred (fun (_n : Nat) (args : Fin k → Fin _n) => decide ((args a).val = c)) := by
  let M := constEqMachine a c
  have hloop : ∀ n args p, p ≤ bitLen n →
      let cfg := M.runSteps n args (2 * p) M.initConfig
      ((∀ i < p, bitPred (args a).val i = bitPred c i) →
        cfg.state = min p (bitLen c) ∧ cfg.head 0 = (p : Int)) ∧
      (¬ (∀ i < p, bitPred (args a).val i = bitPred c i) → cfg.state = 2 * bitLen c + 3) := by
    intro n args p; induction p with
    | zero =>
        intro _
        exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd (fun _ hi => absurd hi (Nat.not_lt_zero _)) h⟩
    | succ p ih =>
        intro hp
        rw [show 2 * (p + 1) = 2 * p + 2 by omega, M.runSteps_add]
        have hprev := ih (by omega)
        generalize hcfg : M.runSteps n args (2 * p) M.initConfig = cfg at hprev ⊢
        rcases hprev with ⟨hprevT, hprevF⟩
        have hstep12 : ∀ (hst : cfg.state = min p (bitLen c)) (hhd : cfg.head 0 = (p : Int)),
            M.stepConfig n args cfg = { state := bitLen c + 1 + min p (bitLen c), tape := cfg.tape, head := cfg.head } ∧
            evalQuery n args { state := bitLen c + 1 + min p (bitLen c), tape := cfg.tape, head := cfg.head }
              (M.queryOf (bitLen c + 1 + min p (bitLen c))) = bitPred (args a).val p := by
          intro hst hhd
          have hlt_bl : p < bitLen n := by omega
          have hleB : cfg.state ≤ bitLen c := by rw [hst]; exact Nat.min_le_right _ _
          have hnh : M.halt cfg.state = false := by simp only [M, constEqMachine]; exact decide_eq_false (by omega)
          have hq : evalQuery n args cfg (M.queryOf cfg.state) = true := by
            have : M.queryOf cfg.state = .headLtBitLen 0 := by simp [M, constEqMachine, hleB]
            rw [this]; simp [evalQuery, hhd, hlt_bl]
          have h1 : M.stepConfig n args cfg =
              { state := bitLen c + 1 + min p (bitLen c), tape := cfg.tape, head := cfg.head } := by
            unfold DlogtimeMachine.stepConfig
            have hmin_le : min p (bitLen c) ≤ bitLen c := Nat.min_le_right _ _
            rw [hnh, hq]; simp only [Bool.false_eq_true, ↓reduceIte, M, constEqMachine, hst, hmin_le, moveHead]
            congr 1; funext t q; by_cases h : q = cfg.head t <;> simp [h]
          have hnotB : ¬ bitLen c + 1 + min p (bitLen c) ≤ bitLen c := by omega
          have hle2B : bitLen c + 1 + min p (bitLen c) ≤ 2 * bitLen c + 1 := by
            have := Nat.min_le_right p (bitLen c); omega
          have hq1 : evalQuery n args
              { state := bitLen c + 1 + min p (bitLen c), tape := cfg.tape, head := cfg.head }
              (M.queryOf (bitLen c + 1 + min p (bitLen c))) = bitPred (args a).val p := by
            have : M.queryOf (bitLen c + 1 + min p (bitLen c)) = .argAtHead 0 a := by
              simp [M, constEqMachine, hnotB, hle2B]
            rw [this]; simp [evalQuery, hhd]
          exact ⟨h1, hq1⟩
        have hexp : (if min p (bitLen c) < bitLen c then bitPred c (min p (bitLen c)) else false) =
            bitPred c p := by
          by_cases hpb : p < bitLen c
          · simp [Nat.min_eq_left (Nat.le_of_lt hpb), hpb]
          · simp only [Nat.min_eq_right (Nat.le_of_not_lt hpb), Nat.lt_irrefl, ↓reduceIte]
            exact (bitPred_eq_false_of_lt_pow (lt_two_pow_bitLen c) (Nat.le_of_not_lt hpb)).symm
        have hnh1 : M.halt (bitLen c + 1 + min p (bitLen c)) = false := by
          simp only [M, constEqMachine]; have := Nat.min_le_right p (bitLen c); exact decide_eq_false (by omega)
        have hnotB : ¬ bitLen c + 1 + min p (bitLen c) ≤ bitLen c := by omega
        have hle2B : bitLen c + 1 + min p (bitLen c) ≤ 2 * bitLen c + 1 := by
          have := Nat.min_le_right p (bitLen c); omega
        have hsub : bitLen c + 1 + min p (bitLen c) - (bitLen c + 1) = min p (bitLen c) := by omega
        constructor
        · intro hall_s
          have ⟨hst, hhd⟩ := hprevT (fun i hi => hall_s i (by omega))
          have ⟨h1, hq1⟩ := hstep12 hst hhd
          have hbit_p : bitPred (args a).val p = bitPred c p := hall_s p (Nat.lt_succ_self p)
          change (M.stepConfig n args (M.stepConfig n args cfg)).state = min (p + 1) (bitLen c) ∧
            (M.stepConfig n args (M.stepConfig n args cfg)).head 0 = ((p + 1 : Nat) : Int)
          rw [h1]; unfold DlogtimeMachine.stepConfig
          rw [hnh1, hq1]; simp only [Bool.false_eq_true, ↓reduceIte, M, constEqMachine, hnotB, hle2B,
            hsub, hexp, hbit_p, beq_self_eq_true, moveHead, hhd]
          exact ⟨by split <;> omega, by omega⟩
        · intro hnot_s
          by_cases hall_p : ∀ i < p, bitPred (args a).val i = bitPred c i
          · have ⟨hst, hhd⟩ := hprevT hall_p
            have ⟨h1, hq1⟩ := hstep12 hst hhd
            have hbit_p : bitPred (args a).val p ≠ bitPred c p := fun heq =>
              hnot_s (fun i hi => if hip : i = p then hip ▸ heq else hall_p i (by omega))
            change (M.stepConfig n args (M.stepConfig n args cfg)).state = 2 * bitLen c + 3
            rw [h1]; unfold DlogtimeMachine.stepConfig
            have hneq : (bitPred (args a).val p == bitPred c p) = false := beq_false_of_ne hbit_p
            rw [hnh1, hq1]; simp only [Bool.false_eq_true, ↓reduceIte, M, constEqMachine, hnotB, hle2B,
              hsub, hexp, hneq]
          · have hst3 : cfg.state = 2 * bitLen c + 3 := hprevF hall_p
            have hh : M.halt cfg.state = true := by rw [hst3]; simp [M, constEqMachine]
            rw [M.runSteps_of_halt n args cfg hh 2, hst3]
  have hfinal : ∀ n args, (M.runSteps n args (M.timeBound n) M.initConfig).state =
      if (args a).val = c then 2 * bitLen c + 2 else 2 * bitLen c + 3 := by
    intro n args
    change (M.runSteps n args (2 * bitLen n + 1) M.initConfig).state = _
    rw [M.runSteps_add]
    have hbl := hloop n args (bitLen n) (Nat.le_refl _)
    generalize hcfg : M.runSteps n args (2 * bitLen n) M.initConfig = cfg at hbl ⊢
    rcases hbl with ⟨hblT, hblF⟩
    by_cases hall : ∀ i < bitLen n, bitPred (args a).val i = bitPred c i
    · have ⟨hst, hhd⟩ := hblT hall
      have hnh : M.halt cfg.state = false := by
        simp only [M, constEqMachine]
        have := Nat.min_le_right (bitLen n) (bitLen c); exact decide_eq_false (by omega)
      have hleB : cfg.state ≤ bitLen c := by rw [hst]; exact Nat.min_le_right _ _
      have hq : evalQuery n args cfg (M.queryOf cfg.state) = false := by
        have : M.queryOf cfg.state = .headLtBitLen 0 := by simp [M, constEqMachine, hleB]
        rw [this]; simp [evalQuery, hhd]
      have hiff : c < 2 ^ min (bitLen n) (bitLen c) ↔ (args a).val = c := by
        constructor
        · intro hlt
          have hlt2 : c < 2 ^ bitLen n :=
            Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _))
          exact nat_ext_bitPred (Nat.lt_trans (args a).isLt (lt_two_pow_bitLen n)) hlt2 hall
        · intro heq; by_cases hmb : bitLen n ≤ bitLen c
          · rw [Nat.min_eq_left hmb, ← heq]; exact Nat.lt_trans (args a).isLt (lt_two_pow_bitLen n)
          · rw [Nat.min_eq_right (Nat.le_of_not_le hmb)]; exact lt_two_pow_bitLen c
      have hmin_le : min (bitLen n) (bitLen c) ≤ bitLen c := Nat.min_le_right _ _
      change (M.stepConfig n args cfg).state = _
      unfold DlogtimeMachine.stepConfig
      rw [hnh, hq]; simp only [Bool.false_eq_true, ↓reduceIte, M, constEqMachine, hst, hmin_le]
      by_cases heq : (args a).val = c
      · simp [heq, hiff.mpr heq]
      · simp [heq, show ¬ c < 2 ^ min (bitLen n) (bitLen c) from fun hc => heq (hiff.mp hc)]
    · have hst3 : cfg.state = 2 * bitLen c + 3 := hblF hall
      have hne : (args a).val ≠ c := fun heq => hall (fun _ _ => by rw [heq])
      have hh : M.halt cfg.state = true := by rw [hst3]; simp [M, constEqMachine]
      rw [M.runSteps_of_halt n args cfg hh 1, hst3]; simp [hne]
  refine ⟨M, fun n args => by rw [hfinal]; split <;> simp [M, constEqMachine], fun n args => ?_⟩
  unfold DlogtimeMachine.eval; rw [hfinal]
  by_cases heq : (args a).val = c <;> simp [heq, M, constEqMachine]



/-! ## Section 3: Layered Circuits, Connection Languages (`L_DC` / `L_EC`), and `DLOGTIME`-Uniform Classes -/

/-- Input word of length `n` represented as a Boolean function on `Fin n`. -/
abbrev BitWord (n : Nat) := Fin n → Bool

/-- Word language parameterized by input length `n`. -/
abbrev WordLang := (n : Nat) → BitWord n → Bool

/-- Finite gate alphabet for constant-depth unbounded-fan-in (`AC⁰`, `AC⁰[m]`, `TC⁰`) circuits. -/
inductive BISGateKind where
  | constF | constT | input | neg | andG | orG | majG | modG (m : Nat)
  deriving DecidableEq, Repr

/-- Counts the number of indices `i : Fin m` satisfying Boolean predicate `p`. -/
def countFin : {m : Nat} → (Fin m → Bool) → Nat
  | 0, _ => 0
  | _ + 1, p => countFin (fun i => p i.castSucc) + boolNat (p (Fin.last _))

/-- `countFin p` is bounded above by the domain size `m`. -/
theorem countFin_le : ∀ {m : Nat} (p : Fin m → Bool), countFin p ≤ m
  | 0, _ => Nat.le_refl 0
  | m + 1, p => by
      unfold countFin; have ih := countFin_le (fun i : Fin m => p i.castSucc)
      cases p (Fin.last m) <;> simp [boolNat] <;> omega

/-- Pointwise extensionality for `countFin`. -/
theorem countFin_congr : ∀ {m : Nat} {p q : Fin m → Bool},
    (∀ i, p i = q i) → countFin p = countFin q
  | 0, _, _, _ => rfl
  | _ + 1, p, q, h => by unfold countFin; rw [countFin_congr (fun i => h i.castSucc), h (Fin.last _)]

/-- Pointwise monotonicity for `countFin`. -/
theorem countFin_mono : ∀ {m : Nat} {p q : Fin m → Bool},
    (∀ i, p i = true → q i = true) → countFin p ≤ countFin q
  | 0, _, _, _ => Nat.le_refl 0
  | m + 1, p, q, h => by
      unfold countFin; have ih := countFin_mono (m := m) (fun i hi => h i.castSucc hi)
      have hlast := h (Fin.last m)
      cases hp : p (Fin.last m) <;> cases hq : q (Fin.last m)
      · simp [boolNat]; exact ih
      · simp [boolNat]; omega
      · exact absurd (hlast hp) (by rw [hq]; decide)
      · simp [boolNat]; exact ih

/-- `countFin (fun _ => true) = m`. -/
theorem countFin_true : ∀ (m : Nat), countFin (fun _ : Fin m => true) = m
  | 0 => rfl
  | m + 1 => by unfold countFin; rw [countFin_true m]; rfl

/-- `countFin (fun _ => false) = 0`. -/
theorem countFin_false : ∀ (m : Nat), countFin (fun _ : Fin m => false) = 0
  | 0 => rfl
  | m + 1 => by unfold countFin; rw [countFin_false m]; rfl

/-- Complement sum identity: `countFin p + countFin (fun i => !p i) = m`. -/
theorem countFin_add_not : ∀ {m : Nat} (p : Fin m → Bool),
    countFin p + countFin (fun i => !p i) = m
  | 0, _ => rfl
  | m + 1, p => by
      unfold countFin; have ih := countFin_add_not (fun i : Fin m => p i.castSucc)
      cases hp : p (Fin.last m) <;> simp [hp, boolNat] <;> omega

/-- `countFin` over a prefix `Fin k` (`k ≤ m`) equals `countFin` over `Fin m` when `p` vanishes
for `i ≥ k`. -/
theorem countFin_prefix : ∀ {m k : Nat} (hk : k ≤ m) (p : Fin m → Bool),
    (∀ i : Fin m, k ≤ i.val → p i = false) →
    countFin p = countFin (fun i : Fin k => p ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) := by
  intro m; induction m with
  | zero =>
      intro k hk p _; have hk0 : k = 0 := by omega
      subst hk0; rfl
  | succ m ih =>
      intro k hk p hzero; by_cases heq : k = m + 1
      · subst heq; exact countFin_congr (fun _ => rfl)
      · change countFin (fun i : Fin m => p i.castSucc) + boolNat (p (Fin.last m)) = _
        rw [hzero (Fin.last m) (by simp; omega), show boolNat false = 0 from rfl, Nat.add_zero]
        exact (ih (by omega) (fun i => p i.castSucc) (fun i hi => hzero i.castSucc hi)).trans
          (countFin_congr (fun _ => rfl))

/-- `countFin` supported on a contiguous window `[base, base + len)` equals `countFin` on `Fin len`. -/
theorem countFin_shift {m' len : Nat} (base : Nat) (hbound : base + len ≤ m')
    (p : Fin m' → Bool) (q : Fin len → Bool)
    (hEq : ∀ u : Fin len, p ⟨base + u.val, by have := u.isLt; omega⟩ = q u)
    (hOut : ∀ h : Fin m', (h.val < base ∨ base + len ≤ h.val) → p h = false) :
    countFin p = countFin q := by
  rw [countFin_prefix hbound p (fun i hi => hOut i (Or.inr hi))]
  have hbelow : ∀ i : Fin base, p ⟨i.val, by have := i.isLt; omega⟩ = false :=
    fun i => hOut ⟨i.val, by have := i.isLt; omega⟩ (Or.inl i.isLt)
  clear hOut
  induction len with
  | zero =>
      have h0 : countFin (fun i : Fin (base + 0) => p ⟨i.val, Nat.lt_of_lt_of_le i.isLt hbound⟩) =
          countFin (fun _ : Fin (base + 0) => false) :=
        countFin_congr (fun i => hbelow ⟨i.val, by have := i.isLt; omega⟩)
      rw [h0, countFin_false]; rfl
  | succ len ih =>
      change countFin (fun i : Fin (base + len) => p ⟨i.val, by have := i.isLt; omega⟩) +
          boolNat (p ⟨base + len, by omega⟩) =
        countFin (fun u : Fin len => q u.castSucc) + boolNat (q (Fin.last len))
      have hlast : p ⟨base + len, by omega⟩ = q (Fin.last len) := hEq (Fin.last len)
      rw [hlast]; congr 1
      exact ih (by omega) (fun u => q u.castSucc) (fun u => hEq u.castSucc) hbelow

/-- Decidable existential quantifier over `Fin m`. -/
def finAnyBool : {m : Nat} → (Fin m → Bool) → Bool
  | 0, _ => false
  | _ + 1, p => finAnyBool (fun i => p i.castSucc) || p (Fin.last _)

/-- Decidable universal quantifier over `Fin m`. -/
def finAllBool : {m : Nat} → (Fin m → Bool) → Bool
  | 0, _ => true
  | _ + 1, p => finAllBool (fun i => p i.castSucc) && p (Fin.last _)

/-- `finAnyBool p = true` iff there exists `i : Fin m` with `p i = true`. -/
theorem finAnyBool_iff : ∀ {m : Nat} (p : Fin m → Bool),
    finAnyBool p = true ↔ ∃ i : Fin m, p i = true
  | 0, _ => ⟨fun h => absurd h (by simp [finAnyBool]), fun ⟨i, _⟩ => Fin.elim0 i⟩
  | m + 1, p => by
      unfold finAnyBool
      rw [Bool.or_eq_true, finAnyBool_iff (fun i : Fin m => p i.castSucc)]
      constructor
      · rintro (⟨i, hi⟩ | hlast)
        · exact ⟨i.castSucc, hi⟩
        · exact ⟨Fin.last m, hlast⟩
      · rintro ⟨i, hi⟩
        by_cases h : i.val < m
        · exact Or.inl ⟨⟨i.val, h⟩, hi⟩
        · have heq : i = Fin.last m := Fin.ext (by simp [Fin.last]; have := i.isLt; omega)
          exact Or.inr (heq ▸ hi)

/-- `finAllBool p = true` iff `p i = true` for every `i : Fin m`. -/
theorem finAllBool_iff : ∀ {m : Nat} (p : Fin m → Bool),
    finAllBool p = true ↔ ∀ i : Fin m, p i = true
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | m + 1, p => by
      unfold finAllBool
      rw [Bool.and_eq_true, finAllBool_iff (fun i : Fin m => p i.castSucc)]
      constructor
      · rintro ⟨hpre, hlast⟩ i
        by_cases h : i.val < m
        · exact hpre ⟨i.val, h⟩
        · have heq : i = Fin.last m := Fin.ext (by simp [Fin.last]; have := i.isLt; omega)
          exact heq ▸ hlast
      · intro hall; exact ⟨fun i => hall i.castSucc, hall (Fin.last m)⟩

/-- `finAnyBool` supported on `[base, base + len)` equals `finAnyBool` on `Fin len`. -/
theorem finAnyBool_shift {m' len : Nat} (base : Nat) (hbound : base + len ≤ m')
    (p : Fin m' → Bool) (q : Fin len → Bool)
    (hEq : ∀ u : Fin len, p ⟨base + u.val, by have := u.isLt; omega⟩ = q u)
    (hOut : ∀ h : Fin m', (h.val < base ∨ base + len ≤ h.val) → p h = false) :
    finAnyBool p = finAnyBool q := by
  cases hq : finAnyBool q
  · apply Bool.eq_false_iff.mpr; intro ht
    rcases (finAnyBool_iff p).mp ht with ⟨h, hh⟩
    by_cases hin : base ≤ h.val ∧ h.val < base + len
    · let u : Fin len := ⟨h.val - base, by omega⟩
      have hfin : (⟨base + u.val, by have := u.isLt; omega⟩ : Fin m') = h := Fin.ext (by simp [u]; omega)
      have hqu : q u = true := by rw [← hEq u, hfin, hh]
      have ht2 := (finAnyBool_iff q).mpr ⟨u, hqu⟩
      rw [hq] at ht2; exact absurd ht2 (by decide)
    · rw [hOut h (by omega)] at hh; exact absurd hh (by decide)
  · rcases (finAnyBool_iff q).mp hq with ⟨u, hu⟩
    exact (finAnyBool_iff p).mpr ⟨⟨base + u.val, by have := u.isLt; omega⟩, (hEq u).trans hu⟩

/-- `finAllBool` equal to `true` outside `[base, base + len)` equals `finAllBool` on `Fin len`. -/
theorem finAllBool_shift {m' len : Nat} (base : Nat) (hbound : base + len ≤ m')
    (p : Fin m' → Bool) (q : Fin len → Bool)
    (hEq : ∀ u : Fin len, p ⟨base + u.val, by have := u.isLt; omega⟩ = q u)
    (hOut : ∀ h : Fin m', (h.val < base ∨ base + len ≤ h.val) → p h = true) :
    finAllBool p = finAllBool q := by
  cases hq : finAllBool q
  · apply Bool.eq_false_iff.mpr; intro ht
    have hall := (finAllBool_iff p).mp ht
    have ht2 := (finAllBool_iff q).mpr (fun u => (hEq u).symm.trans (hall _))
    rw [hq] at ht2; exact absurd ht2 (by decide)
  · have hall := (finAllBool_iff q).mp hq
    apply (finAllBool_iff p).mpr; intro h
    by_cases hin : base ≤ h.val ∧ h.val < base + len
    · let u : Fin len := ⟨h.val - base, by omega⟩
      have hfin : (⟨base + u.val, by have := u.isLt; omega⟩ : Fin m') = h := Fin.ext (by simp [u]; omega)
      rw [← hfin, hEq u]; exact hall u
    · exact hOut h (by omega)

/-- Layered unbounded-fan-in Boolean circuit of depth `≤ d` and size `n ^ k` on inputs `Fin n → Bool`.
Gates are indexed by `Fin (n ^ k)` (equivalently `Fin k → Fin n` via `encodeTuple`/`decodeTuple`).
The `layer` function certifies acyclicity and depth bound `d`: every wire `(g, h)` strictly
decreases layer (`(layer h).val < (layer g).val`). -/
structure BISCircuit (n d k : Nat) where
  -- Gate operation at each gate index.
  kind : Fin (n ^ k) → BISGateKind
  -- Direct wire adjacency: `wire g h = true` iff gate `h` feeds into gate `g`.
  wire : Fin (n ^ k) → Fin (n ^ k) → Bool
  -- Input bit position read by an `.input` gate.
  inputIdx : Fin (n ^ k) → Fin n
  -- Designated output gate.
  output : Fin (n ^ k)
  -- Layer assignment witnessing depth `≤ d`.
  layer : Fin (n ^ k) → Fin (d + 1)
  -- Acyclicity and depth-layer invariant on every wire.
  hLayer : ∀ g h, wire g h = true → (layer h).val < (layer g).val

/-- Evaluates gate `g` of `C` on input `w` with explicit recursion budget `fuel`.
For `.neg`, evaluates `NOR` of wired children (reducing to unary `NOT` for fan-in 1).
For `.majG`, outputs `true` iff strictly more than half of wired children evaluate to `true`.
For `.modG m`, outputs `true` iff the count of `true` wired children is not divisible by `m`. -/
def BISCircuit.evalFuel {n d k : Nat} (C : BISCircuit n d k) (w : BitWord n) :
    Nat → Fin (n ^ k) → Bool
  | 0, g =>
      match C.kind g with
      | .constF => false
      | .constT => true
      | .input => w (C.inputIdx g)
      | .neg => true
      | .andG => true
      | .orG => false
      | .majG => false
      | .modG _ => false
  | fuel + 1, g =>
      match C.kind g with
      | .constF => false
      | .constT => true
      | .input => w (C.inputIdx g)
      | .neg => !(finAnyBool (fun h => C.wire g h && C.evalFuel w fuel h))
      | .andG => finAllBool (fun h => !C.wire g h || C.evalFuel w fuel h)
      | .orG => finAnyBool (fun h => C.wire g h && C.evalFuel w fuel h)
      | .majG =>
          let total := countFin (fun h => C.wire g h)
          let trues := countFin (fun h => C.wire g h && C.evalFuel w fuel h)
          decide (total + 1 ≤ 2 * trues)
      | .modG m =>
          let trues := countFin (fun h => C.wire g h && C.evalFuel w fuel h)
          decide (trues % m ≠ 0)

/-- Full evaluation of gate `g` at budget `d`. -/
def BISCircuit.evalGate {n d k : Nat} (C : BISCircuit n d k) (w : BitWord n)
    (g : Fin (n ^ k)) : Bool :=
  C.evalFuel w d g

/-- Circuit output on input word `w`. -/
def BISCircuit.eval {n d k : Nat} (C : BISCircuit n d k) (w : BitWord n) : Bool :=
  C.evalGate w C.output

/-- Fuel stability: whenever `fuel ≥ (C.layer g).val`, `evalFuel C w fuel g` is invariant. -/
theorem BISCircuit.evalFuel_eq_of_ge_layer {n d k : Nat} (C : BISCircuit n d k) (w : BitWord n) :
    ∀ (f₁ f₂ : Nat) (g : Fin (n ^ k)),
      (C.layer g).val ≤ f₁ → (C.layer g).val ≤ f₂ →
      C.evalFuel w f₁ g = C.evalFuel w f₂ g := by
  have hzero : ∀ (f : Nat) (g : Fin (n ^ k)), (C.layer g).val = 0 →
      C.evalFuel w 0 g = C.evalFuel w (f + 1) g := by
    intro f g hl0
    have hnowire : ∀ h, C.wire g h = false := fun h =>
      Bool.eq_false_iff.mpr (fun hw => by have := C.hLayer g h hw; omega)
    unfold BISCircuit.evalFuel
    cases C.kind g with
    | constF | constT | input => rfl
    | neg =>
        have hf : finAnyBool (fun h => C.wire g h && C.evalFuel w f h) = false :=
          Bool.eq_false_iff.mpr (fun h => by
            rcases (finAnyBool_iff _).mp h with ⟨u, hu⟩; simp [hnowire u] at hu)
        rw [hf]; rfl
    | andG =>
        rw [(finAllBool_iff _).mpr (fun u => by simp [hnowire u])]
    | orG =>
        have hf : finAnyBool (fun h => C.wire g h && C.evalFuel w f h) = false :=
          Bool.eq_false_iff.mpr (fun h => by
            rcases (finAnyBool_iff _).mp h with ⟨u, hu⟩; simp [hnowire u] at hu)
        rw [hf]
    | majG =>
        have hc1 : countFin (fun h => C.wire g h) = 0 :=
          (countFin_congr (q := fun _ => false) hnowire).trans (countFin_false _)
        have hc2 : countFin (fun h => C.wire g h && C.evalFuel w f h) = 0 :=
          (countFin_congr (q := fun _ => false) (fun u => by rw [hnowire u]; rfl)).trans (countFin_false _)
        dsimp only; rw [hc1, hc2]; rfl
    | modG m =>
        have hc2 : countFin (fun h => C.wire g h && C.evalFuel w f h) = 0 :=
          (countFin_congr (q := fun _ => false) (fun u => by rw [hnowire u]; rfl)).trans (countFin_false _)
        dsimp only; rw [hc2]; simp
  intro f₁; induction f₁ with
  | zero =>
      intro f₂ g h1 _
      cases f₂ with
      | zero => rfl
      | succ f₂ => exact hzero f₂ g (by omega)
  | succ f₁ ih =>
      intro f₂ g h1 h2
      cases f₂ with
      | zero => exact (hzero f₁ g (by omega)).symm
      | succ f₂ =>
          have hchild : ∀ h, C.wire g h = true → C.evalFuel w f₁ h = C.evalFuel w f₂ h := fun h hw =>
            ih f₂ h (by have := C.hLayer g h hw; omega) (by have := C.hLayer g h hw; omega)
          have hfnAnd : (fun h => C.wire g h && C.evalFuel w f₁ h) =
              (fun h => C.wire g h && C.evalFuel w f₂ h) := funext fun h => by
            cases hw : C.wire g h with
            | false => rfl
            | true => simp [hchild h hw]
          have hfnOr : (fun h => !C.wire g h || C.evalFuel w f₁ h) =
              (fun h => !C.wire g h || C.evalFuel w f₂ h) := funext fun h => by
            cases hw : C.wire g h with
            | false => rfl
            | true => simp [hchild h hw]
          unfold BISCircuit.evalFuel; cases C.kind g <;> simp only [hfnAnd, hfnOr]

/-- Contiguous subcircuit-shift invariance: embedding `C` at `[base, base + n ^ k)` inside `C'`
preserves `evalFuel` for ALL gate kinds (`AC⁰`, `AC⁰[m]`, `TC⁰`) at every depth budget `f`. -/
theorem BISCircuit.evalFuel_of_shift {n d d' k k' : Nat}
    (C : BISCircuit n d k) (C' : BISCircuit n d' k') (w : BitWord n)
    (base : Nat) (hbound : base + n ^ k ≤ n ^ k')
    (hKind : ∀ u : Fin (n ^ k), C'.kind ⟨base + u.val, by have := u.isLt; omega⟩ = C.kind u)
    (hIdx : ∀ u : Fin (n ^ k), C'.inputIdx ⟨base + u.val, by have := u.isLt; omega⟩ = C.inputIdx u)
    (hWireIn : ∀ u v : Fin (n ^ k),
      C'.wire ⟨base + u.val, by have := u.isLt; omega⟩ ⟨base + v.val, by have := v.isLt; omega⟩ =
        C.wire u v)
    (hWireOut : ∀ (u : Fin (n ^ k)) (h : Fin (n ^ k')),
      (h.val < base ∨ base + n ^ k ≤ h.val) →
      C'.wire ⟨base + u.val, by have := u.isLt; omega⟩ h = false) :
    ∀ f (u : Fin (n ^ k)),
      C'.evalFuel w f ⟨base + u.val, by have := u.isLt; omega⟩ = C.evalFuel w f u := by
  intro f; induction f with
  | zero =>
      intro u; unfold BISCircuit.evalFuel; rw [hKind u]
      cases C.kind u <;> simp [hIdx u]
  | succ f ih =>
      intro u
      have h_any : finAnyBool (fun h => C'.wire ⟨base + u.val, by have := u.isLt; omega⟩ h &&
            C'.evalFuel w f h) =
          finAnyBool (fun v => C.wire u v && C.evalFuel w f v) :=
        finAnyBool_shift base hbound _ _ (fun v => by rw [hWireIn u v, ih v])
          (fun h ho => by rw [hWireOut u h ho]; rfl)
      have h_all : finAllBool (fun h => !C'.wire ⟨base + u.val, by have := u.isLt; omega⟩ h ||
            C'.evalFuel w f h) =
          finAllBool (fun v => !C.wire u v || C.evalFuel w f v) :=
        finAllBool_shift base hbound _ _ (fun v => by rw [hWireIn u v, ih v])
          (fun h ho => by rw [hWireOut u h ho]; rfl)
      have h_cntW : countFin (fun h => C'.wire ⟨base + u.val, by have := u.isLt; omega⟩ h) =
          countFin (fun v => C.wire u v) :=
        countFin_shift base hbound _ _ (fun v => hWireIn u v) (fun h ho => hWireOut u h ho)
      have h_cntT : countFin (fun h => C'.wire ⟨base + u.val, by have := u.isLt; omega⟩ h &&
            C'.evalFuel w f h) =
          countFin (fun v => C.wire u v && C.evalFuel w f v) :=
        countFin_shift base hbound _ _ (fun v => by rw [hWireIn u v, ih v])
          (fun h ho => by rw [hWireOut u h ho]; rfl)
      unfold BISCircuit.evalFuel; rw [hKind u]
      cases C.kind u <;> simp only [hIdx u, h_any, h_all, h_cntW, h_cntT]

/-- An `AC⁰` circuit uses only `{constF, constT, input, neg, andG, orG}` gates. -/
def BISCircuit.IsAC0 {n d k : Nat} (C : BISCircuit n d k) : Prop :=
  ∀ g, match C.kind g with
    | .constF | .constT | .input | .neg | .andG | .orG => True
    | .majG | .modG _ => False

/-- An `AC⁰[m]` circuit uses `{constF, constT, input, neg, andG, orG, modG m}` gates. -/
def BISCircuit.IsAC0Mod {n d k : Nat} (m : Nat) (C : BISCircuit n d k) : Prop :=
  ∀ g, match C.kind g with
    | .constF | .constT | .input | .neg | .andG | .orG => True
    | .modG m' => m' = m
    | .majG => False

/-- A `TC⁰` circuit uses `{constF, constT, input, neg, andG, orG, majG}` gates. -/
def BISCircuit.IsTC0 {n d k : Nat} (C : BISCircuit n d k) : Prop :=
  ∀ g, match C.kind g with
    | .constF | .constT | .input | .neg | .andG | .orG | .majG => True
    | .modG _ => False

/-- Every `AC⁰` circuit is an `AC⁰[m]` circuit. -/
theorem BISCircuit.IsAC0.toAC0Mod {n d k : Nat} {C : BISCircuit n d k} (h : C.IsAC0) (m : Nat) :
    C.IsAC0Mod m := fun g => by
  have hg := h g
  cases hkg : C.kind g <;> simp [hkg] at hg ⊢

/-- Every `AC⁰` circuit is a `TC⁰` circuit. -/
theorem BISCircuit.IsAC0.toTC0 {n d k : Nat} {C : BISCircuit n d k} (h : C.IsAC0) :
    C.IsTC0 := fun g => by
  have hg := h g
  cases hkg : C.kind g <;> simp [hkg] at hg ⊢

/-- Splits a `Fin (k + k) → Fin n` argument tuple into its first `k` and last `k` coordinates. -/
def splitPairArgs {n k : Nat} (args : Fin (k + k) → Fin n) :
    (Fin k → Fin n) × (Fin k → Fin n) :=
  (fun i => args ⟨i.val, by omega⟩, fun i => args ⟨k + i.val, by omega⟩)

/-- Direct Connection Language `L_DC(C)` gate-type predicate (`n ≥ 2`). -/
def directConnType {d k : Nat} (C : (n : Nat) → 2 ≤ n → BISCircuit n d k) (gk : BISGateKind) :
    (n : Nat) → (Fin k → Fin n) → Bool :=
  fun n g => if hn : 2 ≤ n then decide ((C n hn).kind (encodeTuple g) = gk) else false

/-- Direct wire-connection predicate `(g, h) ∈ L_DC(C)` (`n ≥ 2`). -/
def directConnWire {d k : Nat} (C : (n : Nat) → 2 ≤ n → BISCircuit n d k) :
    (n : Nat) → (Fin (k + k) → Fin n) → Bool :=
  fun n args =>
    if hn : 2 ≤ n then
      let (g, h) := splitPairArgs args
      (C n hn).wire (encodeTuple g) (encodeTuple h)
    else false

/-- Input-wire predicate `(g, i) ∈ L_DC(C)` checking `inputIdx g = i` (`n ≥ 2`). -/
def directConnInput {d k : Nat} (C : (n : Nat) → 2 ≤ n → BISCircuit n d k) :
    (n : Nat) → (Fin (k + 1) → Fin n) → Bool :=
  fun n args =>
    if hn : 2 ≤ n then
      let g : Fin k → Fin n := fun j => args ⟨j.val, by omega⟩
      decide ((C n hn).inputIdx (encodeTuple g) = args ⟨k, Nat.lt_succ_self k⟩)
    else false

/-- Combined BIS (1990) Direct Connection Language `L_DC(C)` on `(gk, g, h)`. -/
def directConnectionLang {d k : Nat} (hk : 0 < k)
    (C : (n : Nat) → 2 ≤ n → BISCircuit n d k) (gk : BISGateKind) :
    (n : Nat) → (Fin (k + k) → Fin n) → Bool :=
  fun n args =>
    let (g, h) := splitPairArgs args
    directConnType C gk n g &&
      match gk with
      | .input => directConnInput C n (fun j => if hj : j.val < k then g ⟨j.val, hj⟩ else h ⟨0, hk⟩)
      | _ => directConnWire C n args

/-- `DLOGTIME`-uniformity via the Direct Connection Language `L_DC(C)` (`n ≥ 2`). -/
structure IsDlogtimeUniformFamily {d k : Nat}
    (C : (n : Nat) → 2 ≤ n → BISCircuit n d k) : Prop where
  -- Output gate is canonical gate `0` for all `n ≥ 2`.
  output_zero : ∀ n (hn : 2 ≤ n), (C n hn).output.val = 0
  -- Gate-type recognition is in `DLOGTIME` for every gate kind `gk`.
  type_dlogtime : ∀ gk : BISGateKind, InDlogtimePredGe2 (directConnType C gk)
  -- Wire adjacency `(g, h)` is in `DLOGTIME`.
  wire_dlogtime : InDlogtimePredGe2 (directConnWire C)
  -- Input-bit attachment `(g, i)` is in `DLOGTIME`.
  input_dlogtime : InDlogtimePredGe2 (directConnInput C)

/-- `directConnectionLang` is in `DLOGTIME` for every `DLOGTIME`-uniform family. -/
theorem IsDlogtimeUniformFamily.directConnectionLang_inDlogtime {d k : Nat} (hk : 0 < k)
    {C : (n : Nat) → 2 ≤ n → BISCircuit n d k} (hU : IsDlogtimeUniformFamily C)
    (gk : BISGateKind) :
    InDlogtimePredGe2 (directConnectionLang hk C gk) := by
  have h1 : InDlogtimePredGe2 (fun n (args : Fin (k + k) → Fin n) =>
      directConnType C gk n (splitPairArgs args).1) :=
    (hU.type_dlogtime gk).comp (fun i => ⟨i.val, by omega⟩)
  cases gk with
  | input =>
      have h2 : InDlogtimePredGe2 (fun n (args : Fin (k + k) → Fin n) =>
          directConnInput C n (fun j =>
            if hj : j.val < k then (splitPairArgs args).1 ⟨j.val, hj⟩
            else (splitPairArgs args).2 ⟨0, hk⟩)) := by
        refine (hU.input_dlogtime.comp (fun j : Fin (k + 1) =>
          if hj : j.val < k then ⟨j.val, by omega⟩ else ⟨k + 0, by omega⟩)).ofEq ?_
        intro n _ args; congr 1; funext j; split <;> rfl
      exact h1.and h2
  | constF | constT | neg | andG | orG | majG | modG _ => exact h1.and hU.wire_dlogtime

/-- Language class `DLOGTIME`-uniform `AC⁰`. -/
def InDlogtimeAC0 (L : WordLang) : Prop :=
  ∃ (d k : Nat) (C : (n : Nat) → 2 ≤ n → BISCircuit n d k),
    IsDlogtimeUniformFamily C ∧ (∀ n (hn : 2 ≤ n), (C n hn).IsAC0) ∧
    (∀ n (hn : 2 ≤ n) (w : BitWord n), (C n hn).eval w = L n w)

/-- Language class `DLOGTIME`-uniform `AC⁰[m]`. -/
def InDlogtimeAC0Mod (m : Nat) (L : WordLang) : Prop :=
  ∃ (d k : Nat) (C : (n : Nat) → 2 ≤ n → BISCircuit n d k),
    IsDlogtimeUniformFamily C ∧ (∀ n (hn : 2 ≤ n), (C n hn).IsAC0Mod m) ∧
    (∀ n (hn : 2 ≤ n) (w : BitWord n), (C n hn).eval w = L n w)

/-- Language class `DLOGTIME`-uniform `TC⁰`. -/
def InDlogtimeTC0 (L : WordLang) : Prop :=
  ∃ (d k : Nat) (C : (n : Nat) → 2 ≤ n → BISCircuit n d k),
    IsDlogtimeUniformFamily C ∧ (∀ n (hn : 2 ≤ n), (C n hn).IsTC0) ∧
    (∀ n (hn : 2 ≤ n) (w : BitWord n), (C n hn).eval w = L n w)

/-- Every `DLOGTIME`-uniform `AC⁰` language lies in `DLOGTIME`-uniform `AC⁰[m]`. -/
theorem dlogtimeAC0_subset_dlogtimeAC0Mod {m : Nat} {L : WordLang} (h : InDlogtimeAC0 L) :
    InDlogtimeAC0Mod m L := by
  rcases h with ⟨d, k, C, hU, hA, hE⟩
  exact ⟨d, k, C, hU, fun n hn => (hA n hn).toAC0Mod m, hE⟩

/-- Every `DLOGTIME`-uniform `AC⁰` language lies in `DLOGTIME`-uniform `TC⁰`. -/
theorem dlogtimeAC0_subset_dlogtimeTC0 {L : WordLang} (h : InDlogtimeAC0 L) :
    InDlogtimeTC0 L := by
  rcases h with ⟨d, k, C, hU, hA, hE⟩
  exact ⟨d, k, C, hU, fun n hn => (hA n hn).toTC0, hE⟩

/-- Bounded-fan-in (`≤ 2`) gate alphabet for `NC¹` circuits. -/
inductive NC1GateKind where
  | constF | constT | input | neg | and2 | or2
  deriving DecidableEq, Repr

/-- Bounded-fan-in (`≤ 2`) layered circuit of depth `d` and size `n ^ k` on inputs `Fin n → Bool`. -/
structure NC1Circuit (n d k : Nat) where
  -- Gate operation at each gate index.
  kind : Fin (n ^ k) → NC1GateKind
  -- Left child (used by `neg`, `and2`, `or2`).
  leftChild : Fin (n ^ k) → Fin (n ^ k)
  -- Right child (used by `and2`, `or2`).
  rightChild : Fin (n ^ k) → Fin (n ^ k)
  -- Input index read by an `input` gate.
  inputIdx : Fin (n ^ k) → Fin n
  -- Designated output gate.
  output : Fin (n ^ k)
  -- Layer assignment witnessing depth `≤ d`.
  layer : Fin (n ^ k) → Fin (d + 1)
  -- Left-child strict layer descent.
  hLeft : ∀ g, (kind g = .neg ∨ kind g = .and2 ∨ kind g = .or2) →
      (layer (leftChild g)).val < (layer g).val
  -- Right-child strict layer descent.
  hRight : ∀ g, (kind g = .and2 ∨ kind g = .or2) →
      (layer (rightChild g)).val < (layer g).val

/-- Evaluates gate `g` of an `NC1Circuit` with recursion budget `fuel`. -/
def NC1Circuit.evalFuel {n d k : Nat} (C : NC1Circuit n d k) (w : BitWord n) :
    Nat → Fin (n ^ k) → Bool
  | 0, g =>
      match C.kind g with
      | .constF => false | .constT => true | .input => w (C.inputIdx g)
      | .neg => true | .and2 => true | .or2 => false
  | fuel + 1, g =>
      match C.kind g with
      | .constF => false | .constT => true | .input => w (C.inputIdx g)
      | .neg => !(C.evalFuel w fuel (C.leftChild g))
      | .and2 => C.evalFuel w fuel (C.leftChild g) && C.evalFuel w fuel (C.rightChild g)
      | .or2 => C.evalFuel w fuel (C.leftChild g) || C.evalFuel w fuel (C.rightChild g)

/-- Output of an `NC1Circuit` on input word `w`. -/
def NC1Circuit.eval {n d k : Nat} (C : NC1Circuit n d k) (w : BitWord n) : Bool :=
  C.evalFuel w d C.output

/-- Fuel stability for `NC1Circuit.evalFuel` whenever `fuel ≥ (C.layer g).val`. -/
theorem NC1Circuit.evalFuel_eq_of_ge_layer {n d k : Nat} (C : NC1Circuit n d k) (w : BitWord n) :
    ∀ (f₁ f₂ : Nat) (g : Fin (n ^ k)),
      (C.layer g).val ≤ f₁ → (C.layer g).val ≤ f₂ →
      C.evalFuel w f₁ g = C.evalFuel w f₂ g := by
  have hz : ∀ (f : Nat) (g : Fin (n ^ k)), (C.layer g).val = 0 →
      C.evalFuel w 0 g = C.evalFuel w (f + 1) g := by
    intro f g hl0; unfold NC1Circuit.evalFuel
    cases hkg : C.kind g with
    | constF | constT | input => rfl
    | neg => have := C.hLeft g (Or.inl hkg); omega
    | and2 => have := C.hLeft g (Or.inr (Or.inl hkg)); omega
    | or2 => have := C.hLeft g (Or.inr (Or.inr hkg)); omega
  intro f₁; induction f₁ with
  | zero => intro f₂ g h1 _; cases f₂ with | zero => rfl | succ f₂ => exact hz f₂ g (by omega)
  | succ f₁ ih =>
      intro f₂ g h1 h2; cases f₂ with
      | zero => exact (hz f₁ g (by omega)).symm
      | succ f₂ =>
          unfold NC1Circuit.evalFuel; cases hkg : C.kind g with
          | constF | constT | input => rfl
          | neg => rw [ih f₂ _ (by have := C.hLeft g (Or.inl hkg); omega) (by have := C.hLeft g (Or.inl hkg); omega)]
          | and2 =>
              have hl := C.hLeft g (Or.inr (Or.inl hkg)); have hr := C.hRight g (Or.inl hkg)
              rw [ih f₂ _ (by omega) (by omega), ih f₂ _ (by omega) (by omega)]
          | or2 =>
              have hl := C.hLeft g (Or.inr (Or.inr hkg)); have hr := C.hRight g (Or.inr hkg)
              rw [ih f₂ _ (by omega) (by omega), ih f₂ _ (by omega) (by omega)]

/-- Follows a binary path `dir` of length `p` from gate `g` in an `NC1Circuit`. -/
def NC1Circuit.followPath {n d k : Nat} (C : NC1Circuit n d k)
    (g : Fin (n ^ k)) (dir : Nat → Bool) : Nat → Fin (n ^ k)
  | 0 => g
  | p + 1 => C.followPath (if dir 0 then C.rightChild g else C.leftChild g) (fun i => dir (i + 1)) p

/-- Decodes bit `i` of a binary path packed into `pk` chunks of `Nat.log2 n` bits each. -/
def pathChunkBit {n pk : Nat} (pathT : Fin pk → Fin n) (i : Nat) : Bool :=
  let L := Nat.log2 n
  if h : 0 < L ∧ i / L < pk then bitPred (pathT ⟨i / L, h.2⟩).val (i % L) else false

/-- Extended Connection Language `L_EC(C)` predicate (Ruzzo 1981 / BIS 1990). -/
def extendedConnPath {k pk : Nat} {dFn : Nat → Nat}
    (C : (n : Nat) → 2 ≤ n → NC1Circuit n (dFn n) k) :
    (n : Nat) → (Fin (k + k + 1 + pk) → Fin n) → Bool :=
  fun n args =>
    if hn : 2 ≤ n then
      let g : Fin k → Fin n := fun i => args ⟨i.val, by omega⟩
      let h : Fin k → Fin n := fun i => args ⟨k + i.val, by omega⟩
      let len : Nat := (args ⟨k + k, by omega⟩).val
      let pathT : Fin pk → Fin n := fun i => args ⟨k + k + 1 + i.val, by omega⟩
      decide (len ≤ dFn n ∧
        (C n hn).followPath (encodeTuple g) (pathChunkBit pathT) len = encodeTuple h)
    else false

/-- Gate-type predicate for an `NC1Circuit` family (`n ≥ 2`). -/
def nc1ConnType {k : Nat} {dFn : Nat → Nat}
    (C : (n : Nat) → 2 ≤ n → NC1Circuit n (dFn n) k) (gk : NC1GateKind) :
    (n : Nat) → (Fin k → Fin n) → Bool :=
  fun n g => if hn : 2 ≤ n then decide ((C n hn).kind (encodeTuple g) = gk) else false

/-- Input-wire predicate for an `NC1Circuit` family (`n ≥ 2`). -/
def nc1ConnInput {k : Nat} {dFn : Nat → Nat}
    (C : (n : Nat) → 2 ≤ n → NC1Circuit n (dFn n) k) :
    (n : Nat) → (Fin (k + 1) → Fin n) → Bool :=
  fun n args =>
    if hn : 2 ≤ n then
      decide ((C n hn).inputIdx (encodeTuple (fun i : Fin k => args ⟨i.val, by omega⟩)) =
        args ⟨k, Nat.lt_succ_self k⟩)
    else false

/-- `DLOGTIME`-uniformity (`L_EC`) for an `NC¹` circuit family of depth `O(log n)`. -/
structure IsDlogtimeUniformNC1 {k pk : Nat} {dFn : Nat → Nat}
    (C : (n : Nat) → 2 ≤ n → NC1Circuit n (dFn n) k) : Prop where
  -- Logarithmic depth bound `dFn n ≤ c * bitLen n + c0`.
  depth_log : ∃ c c0, ∀ n, 2 ≤ n → dFn n ≤ c * bitLen n + c0
  -- Every binary path of length `≤ dFn n` fits in `pk` chunks of `Nat.log2 n` bits.
  path_fits : ∀ n, 2 ≤ n → dFn n ≤ pk * Nat.log2 n
  -- Output gate is canonical gate `0`.
  output_zero : ∀ n (hn : 2 ≤ n), (C n hn).output.val = 0
  -- Gate-type recognition is in `DLOGTIME`.
  type_dlogtime : ∀ gk : NC1GateKind, InDlogtimePredGe2 (nc1ConnType C gk)
  -- Input-bit attachment is in `DLOGTIME`.
  input_dlogtime : InDlogtimePredGe2 (nc1ConnInput C)
  -- Extended Connection Language `L_EC(C)` is in `DLOGTIME`.
  extConn_dlogtime : InDlogtimePredGe2 (extendedConnPath (pk := pk) C)

/-- Language class `DLOGTIME`-uniform `NC¹` (Ruzzo 1981 / BIS 1990). -/
def InDlogtimeNC1 (L : WordLang) : Prop :=
  ∃ (k pk : Nat) (dFn : Nat → Nat) (C : (n : Nat) → 2 ≤ n → NC1Circuit n (dFn n) k),
    IsDlogtimeUniformNC1 (pk := pk) C ∧
    (∀ n (hn : 2 ≤ n) (w : BitWord n), (C n hn).eval w = L n w)


/-! ## Section 4: `DLOGTIME`-Uniform `AC⁰` Structural Closure Properties -/

/-- Helper predicate: all `k` tuple coordinates are `0`. -/
def allZeroPred {k : Nat} : (n : Nat) → (Fin k → Fin n) → Bool :=
  fun _ args => finAllBool (fun i => decide ((args i).val = 0))

/-- `allZeroPred` is in `DLOGTIME`. -/
theorem allZeroPred_inDlogtime (k : Nat) : InDlogtimePred (allZeroPred (k := k)) := by
  refine (InDlogtimePred.finAll (fun i : Fin k => fun _n args => decide ((args i).val = 0))
    (fun i => constEq_inDlogtime i 0)).ofEq ?_
  intro n args; unfold allZeroPred
  cases h : finAllBool (fun i => decide ((args i).val = 0))
  · apply Bool.eq_false_iff.mpr; intro ht
    have hall := List.all_eq_true.mp ht
    have ht2 := (finAllBool_iff _).mpr (fun i => hall i (List.mem_finRange i))
    rw [h] at ht2; exact absurd ht2 (by decide)
  · exact List.all_eq_true.mpr (fun i _ => (finAllBool_iff _).mp h i)

/-- `allZeroPred args = true` iff `(encodeTuple args).val = 0`. -/
theorem allZeroPred_iff_encodeTuple_zero {n k : Nat} (hn : 0 < n) (args : Fin k → Fin n) :
    allZeroPred n args = true ↔ (encodeTuple args).val = 0 := by
  unfold allZeroPred; rw [finAllBool_iff]
  constructor
  · intro h
    have heq : args = fun _ => ⟨0, hn⟩ := funext fun i => Fin.ext (of_decide_eq_true (h i))
    rw [heq]; unfold encodeTuple
    have hval : ∀ m : Nat, encodeTupleVal n (fun _ : Fin m => ⟨0, hn⟩) = 0 := by
      intro m; induction m with | zero => rfl | succ m ih => unfold encodeTupleVal; rw [ih]; simp
    exact hval k
  · intro h i
    have hdec := congrArg (fun x => x i) (decodeTuple_encodeTuple args)
    have hzero : ∀ m : Nat, decodeTuple (n := n) (k := m) ⟨0, Nat.pow_pos hn⟩ = fun _ => ⟨0, hn⟩ := by
      intro m; induction m with
      | zero => funext j; exact Fin.elim0 j
      | succ m ih =>
          funext j; unfold decodeTuple decodeTupleVal; simp [Nat.zero_div, Nat.zero_mod]
          cases j using Fin.cases with
          | zero => rfl
          | succ j => exact congrArg (fun f => f j) ih
    rw [show encodeTuple args = ⟨0, Nat.pow_pos hn⟩ from Fin.ext h, hzero k] at hdec
    exact decide_eq_true (congrArg Fin.val hdec.symm)

/-- Constant languages (`false` or `true`) belong to `DLOGTIME`-uniform `AC⁰` (depth `0`). -/
theorem dlogtimeAC0_const (b : Bool) : InDlogtimeAC0 (fun _ _ => b) := by
  let gk0 : BISGateKind := if b then .constT else .constF
  let C : (n : Nat) → 2 ≤ n → BISCircuit n 0 1 := fun n hn =>
    { kind := fun _ => gk0, wire := fun _ _ => false, inputIdx := fun _ => ⟨0, by omega⟩
      output := ⟨0, by simp; omega⟩, layer := fun _ => ⟨0, Nat.zero_lt_one⟩
      hLayer := fun _ _ hw => absurd hw (by decide) }
  refine ⟨0, 1, C, ?_, fun _ _ _ => by cases b <;> simp [C, gk0], fun _ _ _ => by cases b <;> rfl⟩
  refine ⟨fun _ _ => rfl, fun gk => (InDlogtimePred.const (decide (gk0 = gk))).toGe2.ofEq (fun n hn g => by
    simp [directConnType, hn, C]),
    (InDlogtimePred.const false).toGe2.ofEq (fun n hn args => by simp [directConnWire, hn, C]), ?_⟩
  refine (constEq_inDlogtime (k := 2) ⟨1, by decide⟩ 0).toGe2.ofEq (fun n hn args => ?_)
  simp only [directConnInput, hn, ↓reduceDIte, C]
  by_cases h : (args ⟨1, by decide⟩).val = 0
  · rw [decide_eq_true h, decide_eq_true (Fin.ext h.symm)]
  · rw [decide_eq_false h, decide_eq_false (fun e => h (congrArg Fin.val e).symm)]

/-- Lifts a `BISCircuit n d k` to depth `d' ≥ d` without changing gate semantics. -/
def BISCircuit.liftDepth {n d d' k : Nat} (hd : d ≤ d') (C : BISCircuit n d k) :
    BISCircuit n d' k :=
  { kind := C.kind, wire := C.wire, inputIdx := C.inputIdx, output := C.output
    layer := fun g => ⟨(C.layer g).val, by have := (C.layer g).isLt; omega⟩, hLayer := C.hLayer }

/-- Lifting depth preserves circuit evaluation. -/
theorem BISCircuit.liftDepth_eval {n d d' k : Nat} (hd : d ≤ d') (C : BISCircuit n d k)
    (w : BitWord n) : (C.liftDepth hd).eval w = C.eval w := by
  have hf := BISCircuit.evalFuel_of_shift C (C.liftDepth hd) w 0 (by omega)
    (fun u => congrArg C.kind (Fin.ext (Nat.zero_add u.val)))
    (fun u => congrArg C.inputIdx (Fin.ext (Nat.zero_add u.val)))
    (fun u v => congr (congrArg C.wire (Fin.ext (Nat.zero_add u.val))) (Fin.ext (Nat.zero_add v.val)))
    (fun _ h ho => by have := h.isLt; omega) d' C.output
  have hfin : (⟨0 + C.output.val, by omega⟩ : Fin (n ^ k)) = C.output := Fin.ext (Nat.zero_add _)
  rw [hfin] at hf
  exact hf.trans (C.evalFuel_eq_of_ge_layer w d' d C.output
    (Nat.le_trans (Nat.le_of_lt_succ (C.layer C.output).isLt) hd)
    (Nat.le_of_lt_succ (C.layer C.output).isLt))

/-- Leading-zero check for `Fin k' → Fin n`: the first `k' - k` coordinates are `0`. -/
def prefixZeroPred (k k' : Nat) : (n : Nat) → (Fin k' → Fin n) → Bool :=
  fun _ args => finAllBool (fun i : Fin k' => if i.val < k' - k then decide ((args i).val = 0) else true)

/-- `prefixZeroPred k k'` is in `DLOGTIME`. -/
theorem prefixZeroPred_inDlogtime (k k' : Nat) : InDlogtimePred (prefixZeroPred k k') := by
  refine (InDlogtimePred.finAll
    (fun i : Fin k' => fun _n args => if i.val < k' - k then decide ((args i).val = 0) else true)
    (fun i => by
      by_cases hi : i.val < k' - k
      · simp only [hi, ↓reduceIte]; exact constEq_inDlogtime i 0
      · simp only [hi, ↓reduceIte]; exact InDlogtimePred.const true)).ofEq ?_
  intro n args; unfold prefixZeroPred
  cases h : finAllBool (fun i : Fin k' => if i.val < k' - k then decide ((args i).val = 0) else true)
  · apply Bool.eq_false_iff.mpr; intro ht
    have hall := List.all_eq_true.mp ht
    have ht2 := (finAllBool_iff _).mpr (fun i => hall i (List.mem_finRange i))
    rw [h] at ht2; exact absurd ht2 (by decide)
  · exact List.all_eq_true.mpr (fun i _ => (finAllBool_iff _).mp h i)

/-- Value characterization: `encodeTupleVal n args < n ^ k` iff the leading `k' - k` coordinates are `0`. -/
theorem encodeTupleVal_lt_pow_iff {n : Nat} (hn : 0 < n) :
    ∀ (k' k : Nat) (_ : k ≤ k') (args : Fin k' → Fin n),
      encodeTupleVal n args < n ^ k ↔ ∀ i : Fin k', i.val < k' - k → (args i).val = 0 := by
  intro k'; induction k' with
  | zero =>
      intro k hk _
      have hk0 : k = 0 := by omega
      subst hk0; simp [encodeTupleVal]
  | succ k' ih =>
      intro k hk args
      by_cases hkeq : k = k' + 1
      · subst hkeq; exact ⟨fun _ i hi => by omega, fun _ => encodeTupleVal_lt args⟩
      · have hle : k ≤ k' := by omega
        unfold encodeTupleVal
        have hpow_le : n ^ k ≤ n ^ k' := Nat.pow_le_pow_right hn hle
        constructor
        · intro hlt i hi
          have h0 : (args 0).val = 0 := by
            by_cases hp : 0 < (args 0).val
            · have : n ^ k' ≤ (args 0).val * n ^ k' := Nat.le_mul_of_pos_left _ hp; omega
            · omega
          cases i using Fin.cases with
          | zero => exact h0
          | succ j =>
              rw [h0, Nat.zero_mul, Nat.zero_add] at hlt
              exact (ih k hle _).mp hlt j (by simp [Fin.succ] at hi ⊢; omega)
        · intro hall
          have h0 := hall 0 (by simp; omega); rw [h0, Nat.zero_mul, Nat.zero_add]
          exact (ih k hle _).mpr (fun j hj => hall j.succ (by simp [Fin.succ]; omega))

/-- When the leading `k' - k` coordinates are `0`, `encodeTupleVal` equals that of the suffix. -/
theorem encodeTupleVal_eq_suffix {n : Nat} :
    ∀ (k' k : Nat) (_ : k ≤ k') (args : Fin k' → Fin n),
      (∀ i : Fin k', i.val < k' - k → (args i).val = 0) →
      encodeTupleVal n args = encodeTupleVal n (fun j : Fin k => args ⟨k' - k + j.val, by omega⟩) := by
  intro k'; induction k' with
  | zero =>
      intro k hk _ _
      have hk0 : k = 0 := by omega
      subst hk0; rfl
  | succ k' ih =>
      intro k hk args hall
      by_cases hkeq : k = k' + 1
      · subst hkeq
        apply congrArg (encodeTupleVal n); funext j; apply congrArg args; exact Fin.ext (by simp)
      · change (args 0).val * n ^ k' + encodeTupleVal n (fun r => args r.succ) = _
        rw [hall 0 (by simp; omega), Nat.zero_mul, Nat.zero_add,
            ih k (by omega) (fun r => args r.succ) (fun r hr => hall r.succ (by simp [Fin.succ]; omega))]
        apply congrArg (encodeTupleVal n); funext j; apply congrArg args
        exact Fin.ext (by simp [Fin.succ]; omega)

/-- Lifts arity `k ≤ k'` of a `BISCircuit n d k` by placing original gates at `[0, n ^ k)`. -/
def BISCircuit.liftArity {n d k k' : Nat} (hn : 0 < n) (hk : k ≤ k') (C : BISCircuit n d k) :
    BISCircuit n d k' :=
  { kind := fun g => if h : g.val < n ^ k then C.kind ⟨g.val, h⟩ else .constF
    wire := fun g h =>
      if hg : g.val < n ^ k then
        if hh : h.val < n ^ k then C.wire ⟨g.val, hg⟩ ⟨h.val, hh⟩ else false
      else false
    inputIdx := fun g => if h : g.val < n ^ k then C.inputIdx ⟨g.val, h⟩ else ⟨0, hn⟩
    output := ⟨C.output.val, Nat.lt_of_lt_of_le C.output.isLt (Nat.pow_le_pow_right hn hk)⟩
    layer := fun g => if h : g.val < n ^ k then C.layer ⟨g.val, h⟩ else ⟨0, Nat.zero_lt_succ d⟩
    hLayer := fun g h hw => by
      by_cases hg : g.val < n ^ k
      · by_cases hh : h.val < n ^ k
        · simp only [hg, hh, ↓reduceDIte] at hw ⊢; exact C.hLayer _ _ hw
        · simp [hg, hh] at hw
      · simp [hg] at hw }

/-- `liftArity` preserves circuit evaluation (via `evalFuel_of_shift` at `base = 0`). -/
theorem BISCircuit.liftArity_eval {n d k k' : Nat} (hn : 0 < n) (hk : k ≤ k')
    (C : BISCircuit n d k) (w : BitWord n) : (C.liftArity hn hk).eval w = C.eval w := by
  have hf := BISCircuit.evalFuel_of_shift C (C.liftArity hn hk) w 0
    (by rw [Nat.zero_add]; exact Nat.pow_le_pow_right hn hk)
    (fun u => by simp [liftArity, u.isLt]) (fun u => by simp [liftArity, u.isLt])
    (fun u v => by simp [liftArity, u.isLt, v.isLt])
    (fun u h ho => by simp [liftArity, u.isLt]; intro hh; omega) d C.output
  exact (congrArg (fun x => (C.liftArity hn hk).evalFuel w d x) (Fin.ext (Nat.zero_add _))).symm.trans hf

/-- Lifting both depth (`d ≤ d'`) and arity (`k ≤ k'`) preserves `IsDlogtimeUniformFamily`. -/
theorem isDlogtimeUniformFamily_lift {d d' k k' : Nat} (hd : d ≤ d') (hk : k ≤ k')
    {C : (n : Nat) → 2 ≤ n → BISCircuit n d k} (hU : IsDlogtimeUniformFamily C) :
    IsDlogtimeUniformFamily (fun n hn => ((C n hn).liftDepth hd).liftArity (by omega) hk) := by
  let C' : (n : Nat) → 2 ≤ n → BISCircuit n d' k' :=
    fun n hn => ((C n hn).liftDepth hd).liftArity (by omega) hk
  have hpz : InDlogtimePredGe2 (prefixZeroPred k k') := (prefixZeroPred_inDlogtime k k').toGe2
  have hpz_iff : ∀ n (hn : 2 ≤ n) (g : Fin k' → Fin n),
      prefixZeroPred k k' n g = true ↔ encodeTupleVal n g < n ^ k := fun n hn g => by
    rw [encodeTupleVal_lt_pow_iff (by omega) k' k hk g]; unfold prefixZeroPred; rw [finAllBool_iff]
    constructor
    · intro h i hi; have := h i; simp [hi] at this; exact this
    · intro h i; by_cases hi : i.val < k' - k <;> simp [hi]; exact h i hi
  refine ⟨fun n hn => hU.output_zero n hn, ?_, ?_, ?_⟩
  · intro gk
    have hOld : InDlogtimePredGe2 (fun n (g : Fin k' → Fin n) =>
        directConnType C gk n (fun j : Fin k => g ⟨k' - k + j.val, by omega⟩)) :=
      (hU.type_dlogtime gk).comp (fun j : Fin k => ⟨k' - k + j.val, by omega⟩)
    by_cases hcf : gk = .constF
    · subst hcf; refine (hpz.not.or (hpz.and hOld)).ofEq (fun n hn g => ?_)
      unfold directConnType; simp only [hn, ↓reduceDIte, BISCircuit.liftArity, BISCircuit.liftDepth, encodeTuple]
      by_cases hlt : encodeTupleVal n g < n ^ k
      · have heq := encodeTupleVal_eq_suffix k' k hk g ((encodeTupleVal_lt_pow_iff (by omega) k' k hk g).mp hlt)
        rw [(hpz_iff n hn g).mpr hlt]; simp only [Bool.not_true, Bool.false_or, Bool.true_and, hlt, ↓reduceDIte]
        exact congrArg (fun x => decide ((C n hn).kind x = .constF)) (Fin.ext heq.symm)
      · have hpF : prefixZeroPred k k' n g = false := Bool.eq_false_iff.mpr (fun ht => hlt ((hpz_iff n hn g).mp ht))
        rw [hpF]; simp [hlt]
    · refine (hpz.and hOld).ofEq (fun n hn g => ?_)
      unfold directConnType; simp only [hn, ↓reduceDIte, BISCircuit.liftArity, BISCircuit.liftDepth, encodeTuple]
      by_cases hlt : encodeTupleVal n g < n ^ k
      · have heq := encodeTupleVal_eq_suffix k' k hk g ((encodeTupleVal_lt_pow_iff (by omega) k' k hk g).mp hlt)
        rw [(hpz_iff n hn g).mpr hlt]; simp only [Bool.true_and, hlt, ↓reduceDIte]
        exact congrArg (fun x => decide ((C n hn).kind x = gk)) (Fin.ext heq.symm)
      · have hpF : prefixZeroPred k k' n g = false := Bool.eq_false_iff.mpr (fun ht => hlt ((hpz_iff n hn g).mp ht))
        rw [hpF]; simp [hlt, show BISGateKind.constF ≠ gk from fun e => hcf e.symm]
  · have hpz1 := hpz.comp (fun i : Fin k' => (⟨i.val, by omega⟩ : Fin (k' + k')))
    have hpz2 := hpz.comp (fun i : Fin k' => (⟨k' + i.val, by omega⟩ : Fin (k' + k')))
    have hOld := hU.wire_dlogtime.comp (fun i : Fin (k + k) =>
      if hi : i.val < k then (⟨k' - k + i.val, by omega⟩ : Fin (k' + k'))
      else ⟨k' + (k' - k) + (i.val - k), by omega⟩)
    refine ((hpz1.and hpz2).and hOld).ofEq (fun n hn args => ?_)
    let g : Fin k' → Fin n := fun i => args ⟨i.val, by omega⟩
    let h : Fin k' → Fin n := fun i => args ⟨k' + i.val, by omega⟩
    unfold directConnWire; simp only [hn, ↓reduceDIte, splitPairArgs, BISCircuit.liftArity,
      BISCircuit.liftDepth, encodeTuple]
    by_cases hglt : encodeTupleVal n g < n ^ k
    · have hgT : prefixZeroPred k k' n g = true := (hpz_iff n hn g).mpr hglt
      by_cases hhlt : encodeTupleVal n h < n ^ k
      · have hhT : prefixZeroPred k k' n h = true := (hpz_iff n hn h).mpr hhlt
        have hgeq := encodeTupleVal_eq_suffix k' k hk g ((encodeTupleVal_lt_pow_iff (by omega) k' k hk g).mp hglt)
        have hheq := encodeTupleVal_eq_suffix k' k hk h ((encodeTupleVal_lt_pow_iff (by omega) k' k hk h).mp hhlt)
        change ((prefixZeroPred k k' n g && prefixZeroPred k k' n h) && _) =
          if hg : encodeTupleVal n g < n ^ k then
            if hh : encodeTupleVal n h < n ^ k then (C n hn).wire ⟨encodeTupleVal n g, hg⟩ ⟨encodeTupleVal n h, hh⟩
            else false
          else false
        rw [hgT, hhT]; simp only [Bool.true_and, hglt, hhlt, ↓reduceDIte]
        have h1 : encodeTupleVal n (fun j : Fin k => args (if hj : j.val < k then ⟨k' - k + j.val, by omega⟩
            else ⟨k' + (k' - k) + (j.val - k), by omega⟩)) = encodeTupleVal n g := by
          rw [hgeq]; apply congrArg (encodeTupleVal n); funext j; simp [j.isLt, g]
        have h2 : encodeTupleVal n (fun j : Fin k => args (if hj : k + j.val < k then ⟨k' - k + (k + j.val), by omega⟩
            else ⟨k' + (k' - k) + (k + j.val - k), by omega⟩)) = encodeTupleVal n h := by
          rw [hheq]; apply congrArg (encodeTupleVal n); funext j
          have : ¬ k + j.val < k := by omega
          simp only [this, ↓reduceDIte, h]; congr 1; exact Fin.ext (by simp; omega)
        exact congr (congrArg (C n hn).wire (Fin.ext h1)) (Fin.ext h2)
      · have hhF : prefixZeroPred k k' n h = false :=
          Bool.eq_false_iff.mpr (fun ht => hhlt ((hpz_iff n hn h).mp ht))
        change ((prefixZeroPred k k' n g && prefixZeroPred k k' n h) && _) =
          if hg : encodeTupleVal n g < n ^ k then
            if hh : encodeTupleVal n h < n ^ k then _ else false
          else false
        rw [hhF]; simp [hglt, hhlt]
    · have hgF : prefixZeroPred k k' n g = false :=
        Bool.eq_false_iff.mpr (fun ht => hglt ((hpz_iff n hn g).mp ht))
      change ((prefixZeroPred k k' n g && prefixZeroPred k k' n h) && _) =
        if hg : encodeTupleVal n g < n ^ k then _ else false
      rw [hgF]; simp [hglt]
  · have hpzg := hpz.comp (fun i : Fin k' => (⟨i.val, by omega⟩ : Fin (k' + 1)))
    have hOld := hU.input_dlogtime.comp (fun i : Fin (k + 1) =>
      if hi : i.val < k then (⟨k' - k + i.val, by omega⟩ : Fin (k' + 1)) else ⟨k', Nat.lt_succ_self k'⟩)
    have hZ := (constEq_inDlogtime (k := k' + 1) ⟨k', Nat.lt_succ_self k'⟩ 0).toGe2
    refine ((hpzg.and hOld).or (hpzg.not.and hZ)).ofEq (fun n hn args => ?_)
    let g : Fin k' → Fin n := fun i => args ⟨i.val, by omega⟩
    unfold directConnInput; simp only [hn, ↓reduceDIte, BISCircuit.liftArity, BISCircuit.liftDepth, encodeTuple]
    by_cases hglt : encodeTupleVal n g < n ^ k
    · have hgT : prefixZeroPred k k' n g = true := (hpz_iff n hn g).mpr hglt
      have hgeq := encodeTupleVal_eq_suffix k' k hk g ((encodeTupleVal_lt_pow_iff (by omega) k' k hk g).mp hglt)
      change (prefixZeroPred k k' n g && _ || !prefixZeroPred k k' n g && _) =
        decide ((if hg : encodeTupleVal n g < n ^ k then (C n hn).inputIdx ⟨encodeTupleVal n g, hg⟩
          else ⟨0, by omega⟩) = args ⟨k', Nat.lt_succ_self k'⟩)
      rw [hgT]; simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false, hglt, ↓reduceDIte]
      have h1 : encodeTupleVal n (fun j : Fin k => args (if hj : j.val < k then ⟨k' - k + j.val, by omega⟩
          else ⟨k', Nat.lt_succ_self k'⟩)) = encodeTupleVal n g := by
        rw [hgeq]; apply congrArg (encodeTupleVal n); funext j; simp [j.isLt, g]
      have hlast : args (if h : k < k then ⟨k' - k + k, by omega⟩ else ⟨k', Nat.lt_succ_self k'⟩) =
          args ⟨k', Nat.lt_succ_self k'⟩ := by simp
      rw [hlast]
      exact congrArg (fun x => decide ((C n hn).inputIdx x = args ⟨k', Nat.lt_succ_self k'⟩)) (Fin.ext h1)
    · have hgF : prefixZeroPred k k' n g = false :=
        Bool.eq_false_iff.mpr (fun ht => hglt ((hpz_iff n hn g).mp ht))
      change (prefixZeroPred k k' n g && _ || !prefixZeroPred k k' n g && _) =
        decide ((if hg : encodeTupleVal n g < n ^ k then _ else ⟨0, by omega⟩) = args ⟨k', Nat.lt_succ_self k'⟩)
      rw [hgF]; simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or, hglt, ↓reduceDIte]
      by_cases hz : (args ⟨k', Nat.lt_succ_self k'⟩).val = 0
      · rw [decide_eq_true hz, decide_eq_true (Fin.ext hz.symm)]
      · rw [decide_eq_false hz, decide_eq_false (fun e => hz (congrArg Fin.val e).symm)]


/-- Semantic extensionality for `InDlogtimeAC0` on all input lengths `n ≥ 2`. -/
theorem InDlogtimeAC0.ofEq {L₁ L₂ : WordLang}
    (h : InDlogtimeAC0 L₁) (hEq : ∀ n, 2 ≤ n → ∀ w : BitWord n, L₁ n w = L₂ n w) :
    InDlogtimeAC0 L₂ := by
  rcases h with ⟨d, k, C, hU, hAC0, hE⟩
  exact ⟨d, k, C, hU, hAC0, fun n hn w => (hE n hn w).trans (hEq n hn w)⟩

/-- Helper circuit constructor placing two aligned circuits `A₁, A₂` under a `.neg` (`NOR`) root. -/
private def norCombineCircuit {n d k : Nat} (hn : 2 ≤ n)
    (A₁ A₂ : BISCircuit n d k) : BISCircuit n (d + 1) (k + 2) :=
  let hn0 : 0 < n := by omega
  let hpos : 0 < n ^ k := Nat.pow_pos hn0
  let tag (g : Fin (n ^ (k + 2))) : Nat := g.val / n ^ k
  let idx (g : Fin (n ^ (k + 2))) : Fin (n ^ k) := ⟨g.val % n ^ k, Nat.mod_lt _ hpos⟩
  { kind := fun g =>
      if g.val = 0 then .neg else if tag g = 1 then A₁.kind (idx g)
      else if tag g = n then A₂.kind (idx g) else .constF
    wire := fun g h =>
      if g.val = 0 then decide (h.val = n ^ k ∨ h.val = n * n ^ k)
      else if tag g = 1 ∧ tag h = 1 then A₁.wire (idx g) (idx h)
      else if tag g = n ∧ tag h = n then A₂.wire (idx g) (idx h) else false
    inputIdx := fun g =>
      if tag g = 1 then A₁.inputIdx (idx g) else if tag g = n then A₂.inputIdx (idx g) else ⟨0, hn0⟩
    output := ⟨0, Nat.pow_pos hn0⟩
    layer := fun g =>
      if g.val = 0 then ⟨d + 1, Nat.lt_succ_self _⟩
      else if tag g = 1 then ⟨(A₁.layer (idx g)).val, by have := (A₁.layer (idx g)).isLt; omega⟩
      else if tag g = n then ⟨(A₂.layer (idx g)).val, by have := (A₂.layer (idx g)).isLt; omega⟩
      else ⟨0, Nat.zero_lt_succ _⟩
    hLayer := fun g h hw => by
      have hn1 : n ≠ 1 := by omega
      by_cases hg0 : g.val = 0
      · simp only [hg0, ↓reduceIte] at hw ⊢
        rcases of_decide_eq_true hw with hh | hh
        · have hhne : h.val ≠ 0 := by omega
          have ht : tag h = 1 := by simp only [tag, hh, Nat.div_self hpos]
          simp [hhne, ht]
        · have hpos2 : 0 < n * n ^ k := Nat.mul_pos hn0 hpos
          have hhne : h.val ≠ 0 := by omega
          have ht : tag h = n := by simp only [tag, hh, Nat.mul_div_cancel _ hpos]
          simp [hhne, ht, hn1]
      · simp only [hg0, ↓reduceIte] at hw ⊢
        by_cases h1 : tag g = 1 ∧ tag h = 1
        · have hhne : h.val ≠ 0 := fun hz => by
            have : tag h = 0 := by simp [tag, hz]
            omega
          simp only [h1, hhne, ↓reduceIte] at hw ⊢
          exact A₁.hLayer (idx g) (idx h) hw
        · simp only [h1, ↓reduceIte] at hw
          by_cases h2 : tag g = n ∧ tag h = n
          · have hhne : h.val ≠ 0 := fun hz => by
              have : tag h = 0 := by simp [tag, hz]
              omega
            simp only [h2, hhne, hn1, ↓reduceIte] at hw ⊢
            exact A₂.hLayer (idx g) (idx h) hw
          · simp only [h2, ↓reduceIte] at hw; exact absurd hw (by decide) }

/-- `DLOGTIME`-uniform `AC⁰` is closed under binary `NOR` (`!(L₁ || L₂)`), which is
functionally complete for all Boolean connectives. -/
theorem dlogtimeAC0_closed_nor {L₁ L₂ : WordLang}
    (h1 : InDlogtimeAC0 L₁) (h2 : InDlogtimeAC0 L₂) :
    InDlogtimeAC0 (fun n w => !(L₁ n w || L₂ n w)) := by
  rcases h1 with ⟨d₁, k₁, C₁, hU₁, hAC₁, hE₁⟩
  rcases h2 with ⟨d₂, k₂, C₂, hU₂, hAC₂, hE₂⟩
  let d := max d₁ d₂; let k := max k₁ k₂
  let A₁ : (n : Nat) → 2 ≤ n → BISCircuit n d k := fun n hn =>
    ((C₁ n hn).liftDepth (Nat.le_max_left d₁ d₂)).liftArity (by omega) (Nat.le_max_left k₁ k₂)
  let A₂ : (n : Nat) → 2 ≤ n → BISCircuit n d k := fun n hn =>
    ((C₂ n hn).liftDepth (Nat.le_max_right d₁ d₂)).liftArity (by omega) (Nat.le_max_right k₁ k₂)
  have hUA₁ := isDlogtimeUniformFamily_lift (Nat.le_max_left d₁ d₂) (Nat.le_max_left k₁ k₂) hU₁
  have hUA₂ := isDlogtimeUniformFamily_lift (Nat.le_max_right d₁ d₂) (Nat.le_max_right k₁ k₂) hU₂
  have hEA₁ : ∀ n (hn : 2 ≤ n) w, (A₁ n hn).eval w = L₁ n w := fun n hn w => by
    rw [BISCircuit.liftArity_eval, BISCircuit.liftDepth_eval, hE₁ n hn w]
  have hEA₂ : ∀ n (hn : 2 ≤ n) w, (A₂ n hn).eval w = L₂ n w := fun n hn w => by
    rw [BISCircuit.liftArity_eval, BISCircuit.liftDepth_eval, hE₂ n hn w]
  let C' : (n : Nat) → 2 ≤ n → BISCircuit n (d + 1) (k + 2) :=
    fun n hn => norCombineCircuit hn (A₁ n hn) (A₂ n hn)
  have hAC0' : ∀ n (hn : 2 ≤ n), (C' n hn).IsAC0 := fun n hn g => by
    dsimp only [C', norCombineCircuit]
    by_cases h0 : g.val = 0
    · simp [h0]
    · by_cases ht1 : g.val / n ^ k = 1
      · simp only [h0, ht1, ↓reduceIte, A₁, BISCircuit.liftArity, BISCircuit.liftDepth]
        by_cases hlt : g.val % n ^ k < n ^ k₁
        · simp only [hlt, ↓reduceDIte]; exact hAC₁ n hn _
        · simp [hlt]
      · by_cases htn : g.val / n ^ k = n
        · simp only [h0, htn, show n ≠ 1 by omega, ↓reduceIte, A₂, BISCircuit.liftArity, BISCircuit.liftDepth]
          by_cases hlt : g.val % n ^ k < n ^ k₂
          · simp only [hlt, ↓reduceDIte]; exact hAC₂ n hn _
          · simp [hlt]
        · simp [h0, ht1, htn]
  have hEval' : ∀ n (hn : 2 ≤ n) (w : BitWord n), (C' n hn).eval w = !(L₁ n w || L₂ n w) := by
    intro n hn w
    have hpos : 0 < n ^ k := Nat.pow_pos (by omega)
    have hpow2 : n ^ (k + 2) = n * n * n ^ k := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm _ n, Nat.mul_comm _ n, Nat.mul_assoc]
    have hb1 : n ^ k + n ^ k ≤ n ^ (k + 2) := by
      rw [hpow2, ← Nat.two_mul]; exact Nat.mul_le_mul_right _ (by have := Nat.mul_le_mul hn hn; omega)
    have hb2 : n * n ^ k + n ^ k ≤ n ^ (k + 2) := by
      rw [hpow2, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by have := Nat.mul_le_mul_right n hn; omega)
    have hd1 : ∀ u : Fin (n ^ k), (n ^ k + u.val) / n ^ k = 1 := fun u => by
      rw [Nat.add_div_left _ hpos, Nat.div_eq_of_lt u.isLt]
    have hm1 : ∀ u : Fin (n ^ k), (n ^ k + u.val) % n ^ k = u.val := fun u => by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt u.isLt]
    have hpos2 : 0 < n * n ^ k := Nat.mul_pos (by omega) hpos
    have hd2 : ∀ u : Fin (n ^ k), (n * n ^ k + u.val) / n ^ k = n := fun u => by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt u.isLt, Nat.add_zero]
    have hm2 : ∀ u : Fin (n ^ k), (n * n ^ k + u.val) % n ^ k = u.val := fun u => by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
    have hn1 : n ≠ 1 := by omega
    have h1n : (1 : Nat) ≠ n := by omega
    have hsub1 := BISCircuit.evalFuel_of_shift (A₁ n hn) (C' n hn) w (n ^ k) hb1
      (fun u => by
        simp only [C', norCombineCircuit, show n ^ k + u.val ≠ 0 by omega, hd1 u, ↓reduceIte]
        exact congrArg (A₁ n hn).kind (Fin.ext (hm1 u)))
      (fun u => by
        simp only [C', norCombineCircuit, hd1 u, ↓reduceIte]
        exact congrArg (A₁ n hn).inputIdx (Fin.ext (hm1 u)))
      (fun u v => by
        simp only [C', norCombineCircuit, show n ^ k + u.val ≠ 0 by omega, hd1 u, hd1 v, and_self, ↓reduceIte]
        exact congr (congrArg (A₁ n hn).wire (Fin.ext (hm1 u))) (Fin.ext (hm1 v)))
      (fun u h ho => by
        have hdh : h.val / n ^ k ≠ 1 := by
          rcases ho with hlt | hge
          · rw [Nat.div_eq_of_lt hlt]; decide
          · have : 2 ≤ h.val / n ^ k := by rw [Nat.le_div_iff_mul_le hpos]; omega
            omega
        simp only [C', norCombineCircuit, show n ^ k + u.val ≠ 0 by omega, hd1 u, hdh, h1n,
          and_false, false_and, ↓reduceIte]) d ⟨0, hpos⟩
    have hsub2 := BISCircuit.evalFuel_of_shift (A₂ n hn) (C' n hn) w (n * n ^ k) hb2
      (fun u => by
        simp only [C', norCombineCircuit, show n * n ^ k + u.val ≠ 0 by omega, hd2 u, hn1, ↓reduceIte]
        exact congrArg (A₂ n hn).kind (Fin.ext (hm2 u)))
      (fun u => by
        simp only [C', norCombineCircuit, hd2 u, hn1, ↓reduceIte]
        exact congrArg (A₂ n hn).inputIdx (Fin.ext (hm2 u)))
      (fun u v => by
        simp only [C', norCombineCircuit, show n * n ^ k + u.val ≠ 0 by omega, hd2 u, hd2 v,
          hn1, and_self, ↓reduceIte]
        exact congr (congrArg (A₂ n hn).wire (Fin.ext (hm2 u))) (Fin.ext (hm2 v)))
      (fun u h ho => by
        have hdh : h.val / n ^ k ≠ n := by
          rcases ho with hlt | hge
          · have : h.val / n ^ k < n := by rw [Nat.div_lt_iff_lt_mul hpos]; exact hlt
            omega
          · have : n + 1 ≤ h.val / n ^ k := by rw [Nat.le_div_iff_mul_le hpos, Nat.succ_mul]; exact hge
            omega
        simp only [C', norCombineCircuit, show n * n ^ k + u.val ≠ 0 by omega, hd2 u, hdh, hn1,
          false_and, and_false, ↓reduceIte]) d ⟨0, hpos⟩
    let u1 : Fin (n ^ (k + 2)) := ⟨n ^ k, by omega⟩; let u2 : Fin (n ^ (k + 2)) := ⟨n * n ^ k, by omega⟩
    have h01 : (C' n hn).evalFuel w d u1 = L₁ n w := by
      have hf : (⟨n ^ k + 0, by omega⟩ : Fin (n ^ (k + 2))) = u1 := Fin.ext (Nat.add_zero _)
      have ho : (A₁ n hn).output = ⟨0, hpos⟩ := Fin.ext (hUA₁.output_zero n hn)
      rw [← hf, hsub1]; exact (congrArg ((A₁ n hn).evalFuel w d) ho.symm).trans (hEA₁ n hn w)
    have h02 : (C' n hn).evalFuel w d u2 = L₂ n w := by
      have hf : (⟨n * n ^ k + 0, by omega⟩ : Fin (n ^ (k + 2))) = u2 := Fin.ext (Nat.add_zero _)
      have ho : (A₂ n hn).output = ⟨0, hpos⟩ := Fin.ext (hUA₂.output_zero n hn)
      rw [← hf, hsub2]; exact (congrArg ((A₂ n hn).evalFuel w d) ho.symm).trans (hEA₂ n hn w)
    change (!(finAnyBool (fun h : Fin (n ^ (k + 2)) =>
        decide (h.val = n ^ k ∨ h.val = n * n ^ k) && (C' n hn).evalFuel w d h))) = !(L₁ n w || L₂ n w)
    congr 1
    cases hv : (L₁ n w || L₂ n w)
    · apply Bool.eq_false_iff.mpr; intro ht
      rcases (finAnyBool_iff _).mp ht with ⟨h, hh⟩; simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
      rcases hh.1 with e | e
      · rw [show h = u1 from Fin.ext e, h01] at hh; simp [hh.2] at hv
      · rw [show h = u2 from Fin.ext e, h02] at hh; simp [hh.2] at hv
    · rcases (Bool.or_eq_true _ _).mp hv with ha | hb
      · exact (finAnyBool_iff _).mpr ⟨u1, by simp [u1, h01, ha]⟩
      · exact (finAnyBool_iff _).mpr ⟨u2, by simp [u2, h02, hb]⟩
  refine ⟨d + 1, k + 2, C', ?_, hAC0', hEval'⟩
  have hpairTag : ∀ n (hn : 2 ≤ n) (g : Fin (k + 2) → Fin n),
      (encodeTuple g).val / n ^ k = (g 0).val * n + (g 1).val ∧
      (encodeTuple g).val % n ^ k = encodeTupleVal n (fun i : Fin k => g ⟨i.val + 2, by omega⟩) := by
    intro n hn g; have hpos : 0 < n ^ k := Nat.pow_pos (by omega)
    have hlt := encodeTupleVal_lt (fun i : Fin k => g ⟨i.val + 2, by omega⟩)
    have hpow1 : n ^ (k + 1) = n * n ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hv : encodeTupleVal n g = ((g 0).val * n + (g 1).val) * n ^ k +
        encodeTupleVal n (fun i : Fin k => g ⟨i.val + 2, by omega⟩) := by
      change (g 0).val * n ^ (k + 1) + ((g 1).val * n ^ k + encodeTupleVal n (fun i : Fin k => g i.succ.succ)) = _
      have hrest : (fun i : Fin k => g i.succ.succ) = (fun i : Fin k => g ⟨i.val + 2, by omega⟩) := funext fun _ => rfl
      rw [hpow1, hrest, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    simp only [encodeTuple, hv]
    exact ⟨by rw [Nat.mul_comm _ (n ^ k), Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero],
           by rw [Nat.mul_comm _ (n ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]⟩
  have ht1 : ∀ n (hn : 2 ≤ n) (g : Fin (k + 2) → Fin n),
      (g 0).val * n + (g 1).val = 1 ↔ (g 0).val = 0 ∧ (g 1).val = 1 := fun n hn g =>
    ⟨fun h => by
      have h0 : (g 0).val = 0 := by
        by_cases hp : 0 < (g 0).val
        · have := Nat.le_mul_of_pos_left n hp; omega
        · omega
      rw [h0, Nat.zero_mul, Nat.zero_add] at h; exact ⟨h0, h⟩, fun ⟨h0, h1⟩ => by rw [h0, h1]; simp⟩
  have htn : ∀ n (hn : 2 ≤ n) (g : Fin (k + 2) → Fin n),
      (g 0).val * n + (g 1).val = n ↔ (g 0).val = 1 ∧ (g 1).val = 0 := fun n hn g =>
    ⟨fun h => by
      have hlt1 := (g 1).isLt
      have h0 : (g 0).val = 1 := by
        by_cases hz : (g 0).val = 0
        · rw [hz, Nat.zero_mul, Nat.zero_add] at h; omega
        · by_cases h2 : 2 ≤ (g 0).val
          · have := Nat.mul_le_mul_right n h2; omega
          · omega
      rw [h0, Nat.one_mul] at h; exact ⟨h0, by omega⟩, fun ⟨h0, h1⟩ => by rw [h0, h1]; simp⟩
  have hAll0 := (allZeroPred_inDlogtime (k + 2)).toGe2
  have hT1 := (constEq_inDlogtime (k := k + 2) 0 0).toGe2.and (constEq_inDlogtime 1 1).toGe2
  have hTN := (constEq_inDlogtime (k := k + 2) 0 1).toGe2.and (constEq_inDlogtime 1 0).toGe2
  have htagBool : ∀ n (hn : 2 ≤ n) (g : Fin (k + 2) → Fin n),
      (decide ((g 0).val = 0) && decide ((g 1).val = 1)) = decide ((g 0).val * n + (g 1).val = 1) ∧
      (decide ((g 0).val = 1) && decide ((g 1).val = 0)) = decide ((g 0).val * n + (g 1).val = n) := by
    intro n hn g; constructor
    · by_cases h : (g 0).val = 0 ∧ (g 1).val = 1
      · simp [h.1, h.2]
      · have hne : (g 0).val * n + (g 1).val ≠ 1 := fun e => h ((ht1 n hn g).mp e)
        rw [decide_eq_false hne]; by_cases ha : (g 0).val = 0 <;> simp [ha]; exact fun hb => h ⟨ha, hb⟩
    · by_cases h : (g 0).val = 1 ∧ (g 1).val = 0
      · simp [h.1, h.2]
      · have hne : (g 0).val * n + (g 1).val ≠ n := fun e => h ((htn n hn g).mp e)
        rw [decide_eq_false hne]; by_cases ha : (g 0).val = 1 <;> simp [ha]; exact fun hb => h ⟨ha, hb⟩
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro gk
    have hO1 := (hUA₁.type_dlogtime gk).comp (fun i : Fin k => (⟨i.val + 2, by omega⟩ : Fin (k + 2)))
    have hO2 := (hUA₂.type_dlogtime gk).comp (fun i : Fin k => (⟨i.val + 2, by omega⟩ : Fin (k + 2)))
    have hbody : ∀ n (hn : 2 ≤ n) (g : Fin (k + 2) → Fin n) (hg0 : (encodeTuple g).val ≠ 0),
        ((decide ((g 0).val = 0) && decide ((g 1).val = 1)) &&
            directConnType A₁ gk n (fun i => g ⟨i.val + 2, by omega⟩) ||
          (decide ((g 0).val = 1) && decide ((g 1).val = 0)) &&
            directConnType A₂ gk n (fun i => g ⟨i.val + 2, by omega⟩)) =
        (if (g 0).val * n + (g 1).val = 1 ∨ (g 0).val * n + (g 1).val = n then
          directConnType C' gk n g else false) := by
      intro n hn g hg0; have hpt := hpairTag n hn g; have htb := htagBool n hn g
      have hfin : (⟨(encodeTuple g).val % n ^ k, Nat.mod_lt _ (Nat.pow_pos (by omega))⟩ : Fin (n ^ k)) =
          encodeTuple (fun i : Fin k => g ⟨i.val + 2, by omega⟩) := Fin.ext hpt.2
      rw [htb.1, htb.2]; unfold directConnType
      simp only [hn, ↓reduceDIte, C', norCombineCircuit, hg0, ↓reduceIte, hpt.1, hfin]
      by_cases h1 : (g 0).val * n + (g 1).val = 1
      · simp [h1, show (1 : Nat) ≠ n by omega]
      · by_cases h2 : (g 0).val * n + (g 1).val = n <;> simp [h1, h2, show n ≠ 1 by omega]
    by_cases hgt : gk = .neg
    · subst hgt; refine (hAll0.or ((hT1.and hO1).or (hTN.and hO2))).ofEq (fun n hn g => ?_)
      have h0iff := allZeroPred_iff_encodeTuple_zero (by omega) g
      by_cases hg0 : (encodeTuple g).val = 0
      · rw [h0iff.mpr hg0]; simp [directConnType, hn, C', norCombineCircuit, hg0]
      · have hF : allZeroPred n g = false := Bool.eq_false_iff.mpr (fun ht => hg0 (h0iff.mp ht))
        change (allZeroPred n g || _) = _; rw [hF, Bool.false_or, hbody n hn g hg0]
        by_cases h12 : (g 0).val * n + (g 1).val = 1 ∨ (g 0).val * n + (g 1).val = n
        · simp [h12]
        · have hpt := hpairTag n hn g
          simp [directConnType, hn, C', norCombineCircuit, hg0, hpt.1,
            show (g 0).val * n + (g 1).val ≠ 1 from fun e => h12 (Or.inl e),
            show (g 0).val * n + (g 1).val ≠ n from fun e => h12 (Or.inr e)]
    · by_cases hcf : gk = .constF
      · subst hcf
        refine (hAll0.not.and (((hT1.and hO1).or (hTN.and hO2)).or (hT1.not.and hTN.not))).ofEq (fun n hn g => ?_)
        have h0iff := allZeroPred_iff_encodeTuple_zero (by omega) g
        by_cases hg0 : (encodeTuple g).val = 0
        · rw [h0iff.mpr hg0]; simp [directConnType, hn, C', norCombineCircuit, hg0]
        · have hF : allZeroPred n g = false := Bool.eq_false_iff.mpr (fun ht => hg0 (h0iff.mp ht))
          have htb := htagBool n hn g; change (!allZeroPred n g && (_ || _)) = _
          rw [hF, Bool.not_false, Bool.true_and, hbody n hn g hg0, htb.1, htb.2]
          by_cases h1 : (g 0).val * n + (g 1).val = 1
          · simp [h1]
          · by_cases h2 : (g 0).val * n + (g 1).val = n
            · simp [h2]
            · simp [h1, h2, directConnType, hn, C', norCombineCircuit, hg0, (hpairTag n hn g).1]
      · refine (hAll0.not.and ((hT1.and hO1).or (hTN.and hO2))).ofEq (fun n hn g => ?_)
        have h0iff := allZeroPred_iff_encodeTuple_zero (by omega) g
        by_cases hg0 : (encodeTuple g).val = 0
        · rw [h0iff.mpr hg0]
          simp [directConnType, hn, C', norCombineCircuit, hg0, show BISGateKind.neg ≠ gk from fun e => hgt e.symm]
        · have hF : allZeroPred n g = false := Bool.eq_false_iff.mpr (fun ht => hg0 (h0iff.mp ht))
          change (!allZeroPred n g && _) = _; rw [hF, Bool.not_false, Bool.true_and, hbody n hn g hg0]
          by_cases h12 : (g 0).val * n + (g 1).val = 1 ∨ (g 0).val * n + (g 1).val = n
          · simp [h12]
          · simp [directConnType, hn, C', norCombineCircuit, hg0, (hpairTag n hn g).1,
              show (g 0).val * n + (g 1).val ≠ 1 from fun e => h12 (Or.inl e),
              show (g 0).val * n + (g 1).val ≠ n from fun e => h12 (Or.inr e),
              show BISGateKind.constF ≠ gk from fun e => hcf e.symm]
  · have hG0 := hAll0.comp (fun i : Fin (k + 2) => (⟨i.val, by omega⟩ : Fin ((k + 2) + (k + 2))))
    have hGT1 := hT1.comp (fun i : Fin (k + 2) => (⟨i.val, by omega⟩ : Fin ((k + 2) + (k + 2))))
    have hGTN := hTN.comp (fun i : Fin (k + 2) => (⟨i.val, by omega⟩ : Fin ((k + 2) + (k + 2))))
    have hHT1 := hT1.comp (fun i : Fin (k + 2) => (⟨k + 2 + i.val, by omega⟩ : Fin ((k + 2) + (k + 2))))
    have hHTN := hTN.comp (fun i : Fin (k + 2) => (⟨k + 2 + i.val, by omega⟩ : Fin ((k + 2) + (k + 2))))
    have hHT0 := (allZeroPred_inDlogtime k).toGe2.comp
      (fun i : Fin k => (⟨k + 2 + i.val + 2, by omega⟩ : Fin ((k + 2) + (k + 2))))
    have hW1 := hUA₁.wire_dlogtime.comp (fun i : Fin (k + k) =>
      if hi : i.val < k then (⟨i.val + 2, by omega⟩ : Fin ((k + 2) + (k + 2)))
      else ⟨k + 2 + (i.val - k) + 2, by omega⟩)
    have hW2 := hUA₂.wire_dlogtime.comp (fun i : Fin (k + k) =>
      if hi : i.val < k then (⟨i.val + 2, by omega⟩ : Fin ((k + 2) + (k + 2)))
      else ⟨k + 2 + (i.val - k) + 2, by omega⟩)
    refine ((hG0.and ((hHT1.or hHTN).and hHT0)).or
      (hG0.not.and (((hGT1.and hHT1).and hW1).or ((hGTN.and hHTN).and hW2)))).ofEq (fun n hn args => ?_)
    let g : Fin (k + 2) → Fin n := fun i => args ⟨i.val, by omega⟩
    let h : Fin (k + 2) → Fin n := fun i => args ⟨k + 2 + i.val, by omega⟩
    have hgt := hpairTag n hn g; have hht := hpairTag n hn h
    have htbg := htagBool n hn g; have htbh := htagBool n hn h
    have hg0iff := allZeroPred_iff_encodeTuple_zero (by omega) g
    have hht0iff := allZeroPred_iff_encodeTuple_zero (by omega) (fun i : Fin k => h ⟨i.val + 2, by omega⟩)
    have hpos : 0 < n ^ k := Nat.pow_pos (by omega)
    unfold directConnWire; simp only [hn, ↓reduceDIte, splitPairArgs]
    change (allZeroPred n g &&
          (((decide ((h 0).val = 0) && decide ((h 1).val = 1)) ||
            (decide ((h 0).val = 1) && decide ((h 1).val = 0))) &&
            allZeroPred n (fun i : Fin k => h ⟨i.val + 2, by omega⟩)) ||
        !allZeroPred n g &&
          (((decide ((g 0).val = 0) && decide ((g 1).val = 1)) &&
            (decide ((h 0).val = 0) && decide ((h 1).val = 1)) && _) ||
           ((decide ((g 0).val = 1) && decide ((g 1).val = 0)) &&
            (decide ((h 0).val = 1) && decide ((h 1).val = 0)) && _))) =
      (norCombineCircuit hn (A₁ n hn) (A₂ n hn)).wire (encodeTuple g) (encodeTuple h)
    rw [htbg.1, htbg.2, htbh.1, htbh.2]
    by_cases hg0 : (encodeTuple g).val = 0
    · rw [hg0iff.mpr hg0]
      simp only [norCombineCircuit, hg0, ↓reduceIte, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
      have hiff : ((encodeTuple h).val = n ^ k ∨ (encodeTuple h).val = n * n ^ k) ↔
          ((h 0).val * n + (h 1).val = 1 ∨ (h 0).val * n + (h 1).val = n) ∧
          (encodeTuple (fun i : Fin k => h ⟨i.val + 2, by omega⟩)).val = 0 := by
        constructor
        · rintro (e | e)
          · exact ⟨Or.inl (by rw [← hht.1, e, Nat.div_self hpos]),
              by change encodeTupleVal n _ = 0; rw [← hht.2, e, Nat.mod_self]⟩
          · exact ⟨Or.inr (by rw [← hht.1, e, Nat.mul_div_cancel _ hpos]),
              by change encodeTupleVal n _ = 0; rw [← hht.2, e, Nat.mul_mod_left]⟩
        · rintro ⟨hd, hm⟩
          have hdm := Nat.div_add_mod (encodeTuple h).val (n ^ k)
          have hm' : encodeTupleVal n (fun i : Fin k => h ⟨i.val + 2, by omega⟩) = 0 := hm
          rw [hht.1, hht.2, hm', Nat.add_zero] at hdm
          rcases hd with h1 | h2
          · rw [h1, Nat.mul_one] at hdm; exact Or.inl hdm.symm
          · rw [h2, Nat.mul_comm] at hdm; exact Or.inr hdm.symm
      by_cases hw : (encodeTuple h).val = n ^ k ∨ (encodeTuple h).val = n * n ^ k
      · rcases hiff.mp hw with ⟨hd, hm⟩
        rw [decide_eq_true hw, hht0iff.mpr hm, Bool.and_true]
        rcases hd with e | e <;> simp [e]
      · rw [decide_eq_false hw]
        by_cases hm : allZeroPred n (fun i : Fin k => h ⟨i.val + 2, by omega⟩) = true
        · have hnd := fun hd => hw (hiff.mpr ⟨hd, hht0iff.mp hm⟩)
          rw [hm, Bool.and_true]
          simp [show (h 0).val * n + (h 1).val ≠ 1 from fun e => hnd (Or.inl e),
                show (h 0).val * n + (h 1).val ≠ n from fun e => hnd (Or.inr e)]
        · rw [Bool.eq_false_iff.mpr hm, Bool.and_false]
    · have hgF : allZeroPred n g = false := Bool.eq_false_iff.mpr (fun ht => hg0 (hg0iff.mp ht))
      rw [hgF]; simp only [norCombineCircuit, hg0, ↓reduceIte, Bool.false_and, Bool.false_or,
        Bool.not_false, Bool.true_and, hgt.1, hht.1]
      have h1 : encodeTupleVal n (fun i : Fin k => args (if hi : i.val < k then ⟨i.val + 2, by omega⟩
          else ⟨k + 2 + (i.val - k) + 2, by omega⟩)) = (encodeTuple g).val % n ^ k := by
        rw [hgt.2]; apply congrArg (encodeTupleVal n); funext i; simp [i.isLt, g]
      have h2 : encodeTupleVal n (fun i : Fin k => args (if hi : k + i.val < k then ⟨k + i.val + 2, by omega⟩
          else ⟨k + 2 + (k + i.val - k) + 2, by omega⟩)) = (encodeTuple h).val % n ^ k := by
        rw [hht.2]; apply congrArg (encodeTupleVal n); funext i
        have : ¬ k + i.val < k := by omega
        simp only [this, ↓reduceDIte, h]; congr 1; exact Fin.ext (by simp; omega)
      by_cases ha : (g 0).val * n + (g 1).val = 1 ∧ (h 0).val * n + (h 1).val = 1
      · simp only [ha, show (1 : Nat) ≠ n by omega, decide_true, decide_false, Bool.true_and,
          Bool.false_and, Bool.or_false]
        exact congr (congrArg (A₁ n hn).wire (Fin.ext h1)) (Fin.ext h2)
      · have hba : (decide ((g 0).val * n + (g 1).val = 1) && decide ((h 0).val * n + (h 1).val = 1)) = false := by
          by_cases x : (g 0).val * n + (g 1).val = 1 <;> simp [x]; exact fun y => ha ⟨x, y⟩
        simp only [ha, hba, Bool.false_and, Bool.false_or, ↓reduceIte]
        by_cases hb : (g 0).val * n + (g 1).val = n ∧ (h 0).val * n + (h 1).val = n
        · simp only [hb, decide_true, Bool.true_and]
          exact congr (congrArg (A₂ n hn).wire (Fin.ext h1)) (Fin.ext h2)
        · have hbb : (decide ((g 0).val * n + (g 1).val = n) && decide ((h 0).val * n + (h 1).val = n)) = false := by
            by_cases x : (g 0).val * n + (g 1).val = n <;> simp [x]; exact fun y => hb ⟨x, y⟩
          simp [hb, hbb]
  · have hGT1 := (constEq_inDlogtime (k := (k + 2) + 1) 0 0).toGe2.and (constEq_inDlogtime 1 1).toGe2
    have hGTN := (constEq_inDlogtime (k := (k + 2) + 1) 0 1).toGe2.and (constEq_inDlogtime 1 0).toGe2
    have hI1 := hUA₁.input_dlogtime.comp (fun i : Fin (k + 1) => (⟨i.val + 2, by omega⟩ : Fin ((k + 2) + 1)))
    have hI2 := hUA₂.input_dlogtime.comp (fun i : Fin (k + 1) => (⟨i.val + 2, by omega⟩ : Fin ((k + 2) + 1)))
    have hZ := (constEq_inDlogtime (k := (k + 2) + 1) ⟨k + 2, Nat.lt_succ_self _⟩ 0).toGe2
    refine ((hGT1.and hI1).or ((hGTN.and hI2).or ((hGT1.not.and hGTN.not).and hZ))).ofEq (fun n hn args => ?_)
    let g : Fin (k + 2) → Fin n := fun i => args ⟨i.val, by omega⟩
    have hpt := hpairTag n hn g; have htb := htagBool n hn g
    unfold directConnInput; simp only [hn, ↓reduceDIte]
    change ((decide ((g 0).val = 0) && decide ((g 1).val = 1)) && _ ||
        ((decide ((g 0).val = 1) && decide ((g 1).val = 0)) && _ ||
         (!(decide ((g 0).val = 0) && decide ((g 1).val = 1)) &&
          !(decide ((g 0).val = 1) && decide ((g 1).val = 0))) && _)) =
      decide ((norCombineCircuit hn (A₁ n hn) (A₂ n hn)).inputIdx (encodeTuple g) =
        args ⟨k + 2, Nat.lt_succ_self (k + 2)⟩)
    rw [htb.1, htb.2]; simp only [norCombineCircuit, hpt.1]
    have hfg : encodeTuple (fun i : Fin k => args ⟨i.val + 2, by omega⟩) =
        ⟨(encodeTuple g).val % n ^ k, Nat.mod_lt _ (Nat.pow_pos (by omega))⟩ := Fin.ext hpt.2.symm
    by_cases h1 : (g 0).val * n + (g 1).val = 1
    · simp only [h1, show (1 : Nat) ≠ n by omega, decide_true, decide_false, Bool.true_and,
        Bool.false_and, Bool.not_true, Bool.or_false, ↓reduceIte]
      exact congrArg (fun x => decide ((A₁ n hn).inputIdx x = args ⟨k + 2, Nat.lt_succ_self (k + 2)⟩)) hfg
    · by_cases h2 : (g 0).val * n + (g 1).val = n
      · simp only [h2, show n ≠ 1 by omega, decide_true, Bool.false_and, Bool.true_and,
          Bool.not_true, Bool.and_false, Bool.or_false, ↓reduceIte]
        exact congrArg (fun x => decide ((A₂ n hn).inputIdx x = args ⟨k + 2, Nat.lt_succ_self (k + 2)⟩)) hfg
      · simp only [h1, h2, decide_false, Bool.false_and, Bool.false_or, Bool.not_false, Bool.true_and, ↓reduceIte]
        by_cases hz : (args ⟨k + 2, Nat.lt_succ_self (k + 2)⟩).val = 0
        · rw [decide_eq_true hz, decide_eq_true (Fin.ext hz.symm)]
        · rw [decide_eq_false hz, decide_eq_false (fun e => hz (congrArg Fin.val e).symm)]

/-- `DLOGTIME`-uniform `AC⁰` is closed under negation. -/
theorem dlogtimeAC0_closed_neg {L : WordLang} (hL : InDlogtimeAC0 L) :
    InDlogtimeAC0 (fun n w => !L n w) :=
  (dlogtimeAC0_closed_nor hL hL).ofEq (fun n _ w => by cases L n w <;> rfl)

/-- `DLOGTIME`-uniform `AC⁰` is closed under binary disjunction (`∨`). -/
theorem dlogtimeAC0_closed_or {L₁ L₂ : WordLang}
    (h1 : InDlogtimeAC0 L₁) (h2 : InDlogtimeAC0 L₂) :
    InDlogtimeAC0 (fun n w => L₁ n w || L₂ n w) :=
  (dlogtimeAC0_closed_neg (dlogtimeAC0_closed_nor h1 h2)).ofEq (fun n _ w => by
    cases L₁ n w <;> cases L₂ n w <;> rfl)

/-- `DLOGTIME`-uniform `AC⁰` is closed under binary conjunction (`∧`). -/
theorem dlogtimeAC0_closed_and {L₁ L₂ : WordLang} (h1 : InDlogtimeAC0 L₁) (h2 : InDlogtimeAC0 L₂) :
    InDlogtimeAC0 (fun n w => L₁ n w && L₂ n w) :=
  (dlogtimeAC0_closed_nor (dlogtimeAC0_closed_neg h1) (dlogtimeAC0_closed_neg h2)).ofEq
    (fun n _ w => by cases L₁ n w <;> cases L₂ n w <;> rfl)

/-- Finite constant-depth Boolean formula over `m` base languages. -/
inductive AC0BoolExpr (m : Nat) where
  | var (i : Fin m) | const (b : Bool) | neg (e : AC0BoolExpr m)
  | and (e₁ e₂ : AC0BoolExpr m) | or (e₁ e₂ : AC0BoolExpr m)
  deriving DecidableEq, Repr

/-- Evaluates an `AC0BoolExpr m` on an assignment of `m` Boolean values. -/
def AC0BoolExpr.eval {m : Nat} (vals : Fin m → Bool) : AC0BoolExpr m → Bool
  | .var i => vals i | .const b => b | .neg e => !(e.eval vals)
  | .and e₁ e₂ => e₁.eval vals && e₂.eval vals | .or e₁ e₂ => e₁.eval vals || e₂.eval vals

/-- `DLOGTIME`-uniform `AC⁰` is closed under arbitrary constant-depth Boolean composition. -/
theorem dlogtimeAC0_closed_compose {m : Nat} (e : AC0BoolExpr m) (Ls : Fin m → WordLang)
    (hLs : ∀ i, InDlogtimeAC0 (Ls i)) : InDlogtimeAC0 (fun n w => e.eval (fun i => Ls i n w)) := by
  induction e with
  | var i => exact hLs i | const b => exact dlogtimeAC0_const b | neg _ ih => exact dlogtimeAC0_closed_neg ih
  | and _ _ ih1 ih2 => exact dlogtimeAC0_closed_and ih1 ih2 | or _ _ ih1 ih2 => exact dlogtimeAC0_closed_or ih1 ih2

/-- `DLOGTIME`-uniform `AC⁰` is closed under bounded finite projections (existential over `Fin m`). -/
theorem dlogtimeAC0_closed_finProj {m : Nat} (Ls : Fin m → WordLang) (hLs : ∀ i, InDlogtimeAC0 (Ls i)) :
    InDlogtimeAC0 (fun n w => finAnyBool (fun i => Ls i n w)) := by
  induction m with
  | zero => exact dlogtimeAC0_const false
  | succ m ih => exact dlogtimeAC0_closed_or (ih (fun i => Ls i.castSucc) (fun i => hLs i.castSucc)) (hLs (Fin.last m))

/-- `DLOGTIME`-uniform `AC⁰` is closed under `DLOGTIME`-uniform input-coordinate remapping. -/
theorem dlogtimeAC0_closed_inputRemap {L : WordLang} {d k : Nat}
    (C : (n : Nat) → 2 ≤ n → BISCircuit n d k)
    (hU : IsDlogtimeUniformFamily C) (hAC0 : ∀ n (hn : 2 ≤ n), (C n hn).IsAC0)
    (hEval : ∀ n (hn : 2 ≤ n) (w : BitWord n), (C n hn).eval w = L n w)
    (f : (n : Nat) → Fin n → Fin n)
    (hRemap : InDlogtimePredGe2 (fun n (args : Fin (k + 1) → Fin n) =>
      if hn : 2 ≤ n then
        decide (f n ((C n hn).inputIdx (encodeTuple (fun j : Fin k => args ⟨j.val, by omega⟩))) =
          args ⟨k, Nat.lt_succ_self k⟩)
      else false)) :
    InDlogtimeAC0 (fun n w => L n (fun i => w (f n i))) := by
  let C' : (n : Nat) → 2 ≤ n → BISCircuit n d k := fun n hn =>
    { kind := (C n hn).kind, wire := (C n hn).wire, inputIdx := fun g => f n ((C n hn).inputIdx g)
      output := (C n hn).output, layer := (C n hn).layer, hLayer := (C n hn).hLayer }
  have hEval' : ∀ n (hn : 2 ≤ n) (w : BitWord n), (C' n hn).eval w = L n (fun i => w (f n i)) := by
    intro n hn w
    have hf : ∀ fuel g, (C' n hn).evalFuel w fuel g = (C n hn).evalFuel (fun i => w (f n i)) fuel g := by
      intro fuel; induction fuel with
      | zero => intro g; unfold BISCircuit.evalFuel; cases (C n hn).kind g <;> rfl
      | succ fuel ih =>
          intro g; unfold BISCircuit.evalFuel
          have h1 : (fun h => (C' n hn).wire g h && (C' n hn).evalFuel w fuel h) =
              (fun h => (C n hn).wire g h && (C n hn).evalFuel (fun i => w (f n i)) fuel h) :=
            funext fun h => by simp [C', ih h]
          have h2 : (fun h => !(C' n hn).wire g h || (C' n hn).evalFuel w fuel h) =
              (fun h => !(C n hn).wire g h || (C n hn).evalFuel (fun i => w (f n i)) fuel h) :=
            funext fun h => by simp [C', ih h]
          cases (C n hn).kind g <;> simp only [C', h1, h2]
    exact (hf d (C n hn).output).trans (hEval n hn (fun i => w (f n i)))
  exact ⟨d, k, C', ⟨hU.output_zero, hU.type_dlogtime, hU.wire_dlogtime, hRemap⟩, hAC0, hEval'⟩

end PNP.BIS90DlogtimeUniformityCore
