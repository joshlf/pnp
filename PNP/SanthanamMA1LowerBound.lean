import PNP.ObliviousSymmetricKannan
import PNP.SelfReduciblePSPACE

/-!
# Santhanam's `MA / 1 ⊄ SIZE(n^k)` Lower Bound (`F10a`), `MA / 0` Advice Threshold (`F10b`), and `MA / 1 → NP / 1 → NP` Barriers (`F10c`)

## Main Contents
1. **Part 1 (`GF(2^q)` & Constructive Schwartz–Zippel):** Binary polynomial arithmetic
   over `𝔽₂[X]` represented in `Nat`, constructive irreducibility of Serret trinomials
   `X^(2·3^e) + X^(3^e) + 1` over `𝔽₂` (zero `LEM`), and the root-count
   bound `roots ≤ deg` over `GF(2^q)`.
2. **Part 2 (Shamir/Shen `IP = PSPACE` Self-Checker & `InstanceCheckableSlice`):**
   Arithmetization of `FiniteSearch.Formula` and `QBF` with Shen multilinearization,
   padded `tvQBF` queries, and polynomial-time `shamirCheck`.
3. **Part 3 (Variable-Table Kannan Circuit Synthesis `kannanQBF`):**
   Compact `FiniteSearch.Formula` verifying `coveredTables m S` with truth-table
   variables, reducing `kannanHardLang` to `tvQBF`.
4. **Part 4 (`F10a`):** `santhanamPaddedLang`, `santhanam_amSelfCheckSpec`,
   `santhanam_ma_advice1_circuit_lower_bound`, and constructive zero-`LEM`
   `constructive_santhanam_ma_advice1_window_dichotomy`.
5. **Part 5 (`F10b`):** `InPolyMA` and `ma_zero_advice_regime_spoofing_obstruction`.
6. **Part 6 (`F10c = BARRIER`):** `PolyTimePRGDerandomizesMA`,
   `prg_derandomizes_ma_advice1_to_np_advice1`,
   `prg_lifts_santhanam_to_np_advice1_lower_bound`,
   `advice_elimination_iff_regime_decidable`, and `f10_chokepoint2a_santhanam_ma1_synthesis`.
-/

namespace PNP.SanthanamMA1LowerBound

open ConstructiveKarpLipton
open SATCertificate
open KannanTheorem
open SymmetricAlternationKannan
open ObliviousSymmetricKannan
open SelfReduciblePSPACE

abbrev Word := ConstructiveKarpLipton.Word

/-! ## Part 1: Constructive `𝔽₂[X]` Algebra, Serret Trinomials, and `GF(2^q)` Root Bounds -/

section GF2Algebra

/-- Bit length of a natural number (`bitLen 0 = 0`, `bitLen (n + 1) = bitLen ((n + 1)/2) + 1`). -/
def bitLen : Nat → Nat
  | 0 => 0
  | n + 1 => bitLen ((n + 1) / 2) + 1
termination_by n => n
decreasing_by exact Nat.div_lt_self (Nat.succ_pos _) (Nat.le_refl 2)

@[simp] theorem bitLen_zero : bitLen 0 = 0 := by
  unfold bitLen; rfl

theorem bitLen_pos_iff {n : Nat} : 0 < bitLen n ↔ 0 < n := by
  cases n with
  | zero => simp [bitLen_zero]
  | succ m =>
    unfold bitLen
    exact ⟨fun _ => Nat.succ_pos m, fun _ => Nat.succ_pos _⟩

theorem bitLen_div_two {n : Nat} (hn : 0 < n) : bitLen n = bitLen (n / 2) + 1 := by
  cases n with
  | zero => omega
  | succ m =>
    conv_lhs => unfold bitLen

theorem lt_two_pow_bitLen (n : Nat) : n < 2 ^ bitLen n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp only [bitLen_zero, Nat.pow_zero]; decide
    | succ m =>
      have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      have hlt := ih ((m + 1) / 2) hdiv
      rw [bitLen_div_two (Nat.succ_pos m), Nat.pow_succ]
      change (m + 1) < 2 ^ bitLen ((m + 1) / 2) * 2
      omega

theorem two_pow_bitLen_pred_le {n : Nat} (hn : 0 < n) : 2 ^ (bitLen n - 1) ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => omega
    | succ m =>
      rw [bitLen_div_two (Nat.succ_pos m), Nat.add_sub_cancel]
      cases h0 : (m + 1) / 2 with
      | zero => simp only [bitLen_zero, Nat.pow_zero]; exact Nat.succ_pos m
      | succ q =>
        have hdiv : q + 1 < m + 1 := h0 ▸ Nat.div_lt_self (Nat.succ_pos m) (by decide)
        have hpos : 0 < q + 1 := Nat.succ_pos q
        have hle := ih (q + 1) hdiv hpos
        have hb : 1 ≤ bitLen (q + 1) := bitLen_pos_iff.mpr hpos
        calc
          2 ^ bitLen (q + 1) = 2 ^ (bitLen (q + 1) - 1) * 2 := by
            conv_lhs => rw [← Nat.sub_add_cancel hb, Nat.pow_succ]
          _ ≤ (q + 1) * 2 := Nat.mul_le_mul_right 2 hle
          _ ≤ m + 1 := by omega

theorem bitLen_le_of_lt_pow {n k : Nat} (h : n < 2 ^ k) : bitLen n ≤ k := by
  induction k generalizing n with
  | zero =>
    rw [Nat.pow_zero] at h
    have : n = 0 := by omega
    subst this
    simp only [bitLen_zero, Nat.zero_le]
  | succ k ih =>
    cases n with
    | zero => simp only [bitLen_zero, Nat.zero_le]
    | succ m =>
      rw [bitLen_div_two (Nat.succ_pos m)]
      have hdiv : (m + 1) / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at h
        omega
      exact Nat.succ_le_succ (ih hdiv)

theorem pow_le_iff_bitLen {n k : Nat} (hn : 0 < n) : k + 1 ≤ bitLen n ↔ 2 ^ k ≤ n := by
  constructor
  · intro hk
    have hk' : k ≤ bitLen n - 1 := by omega
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hk') (two_pow_bitLen_pred_le hn)
  · intro hk
    if hlt : k + 1 ≤ bitLen n then
      exact hlt
    else
      exfalso
      have hle : bitLen n ≤ k := by omega
      have := lt_two_pow_bitLen n
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle
      omega

theorem testBit_zero_nat (i : Nat) : Nat.testBit 0 i = false := Nat.zero_testBit i

theorem testBit_lt_two_pow {x k i : Nat} (hx : x < 2 ^ k) (hi : k ≤ i) :
    Nat.testBit x i = false := by
  induction i generalizing x k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk
    rw [Nat.pow_zero] at hx
    have hx0 : x = 0 := by omega
    subst hx0
    exact testBit_zero_nat 0
  | succ i ih =>
    cases k with
    | zero =>
      rw [Nat.pow_zero] at hx
      have hx0 : x = 0 := by omega
      subst hx0
      exact testBit_zero_nat (i + 1)
    | succ k =>
      rw [← Nat.testBit_div_two]
      refine ih (k := k) ?_ (by omega)
      rw [Nat.pow_succ] at hx
      omega

theorem lt_two_pow_of_testBit {x k : Nat} (h : ∀ i, k ≤ i → Nat.testBit x i = false) :
    x < 2 ^ k := by
  induction k generalizing x with
  | zero =>
    have hx0 : x = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [testBit_zero_nat]
      exact h i (Nat.zero_le i)
    subst hx0
    rw [Nat.pow_zero]
    decide
  | succ k ih =>
    have hdiv : x / 2 < 2 ^ k := ih fun i hi => by
      rw [Nat.testBit_div_two]
      exact h (i + 1) (Nat.succ_le_succ hi)
    rw [Nat.pow_succ]
    omega

theorem testBit_eq_true_of_range {x k : Nat} (hlo : 2 ^ k ≤ x) (hhi : x < 2 ^ (k + 1)) :
    Nat.testBit x k = true := by
  induction k generalizing x with
  | zero =>
    rw [Nat.pow_zero] at hlo
    rw [Nat.zero_add, Nat.pow_one] at hhi
    have hx1 : x = 1 := by omega
    subst hx1
    decide
  | succ k ih =>
    rw [← Nat.testBit_div_two]
    rw [Nat.pow_succ] at hlo hhi
    exact ih (by omega) (by omega)

theorem bitLen_xor_lt {a b k : Nat} (ha : bitLen a ≤ k) (hb : bitLen b ≤ k) :
    bitLen (a ^^^ b) ≤ k := by
  refine bitLen_le_of_lt_pow ?_
  have ha' : a < 2 ^ k := Nat.lt_of_lt_of_le (lt_two_pow_bitLen a) (Nat.pow_le_pow_right (by decide) ha)
  have hb' : b < 2 ^ k := Nat.lt_of_lt_of_le (lt_two_pow_bitLen b) (Nat.pow_le_pow_right (by decide) hb)
  exact Nat.xor_lt_two_pow ha' hb'

theorem bitLen_shiftLeft {n k : Nat} (hn : 0 < n) : bitLen (n <<< k) = bitLen n + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : n <<< (k + 1) = (n <<< k) * 2 := by
      simp [Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_assoc]
    have hpos : 0 < n <<< k := by
      rw [Nat.shiftLeft_eq]
      exact Nat.mul_pos hn (Nat.pow_pos (by decide))
    rw [hs, bitLen_div_two (Nat.mul_pos hpos (by decide)), Nat.mul_div_cancel _ (by decide), ih]
    omega

theorem bitLen_xor_eq_left {a b : Nat} (h : bitLen b < bitLen a) :
    bitLen (a ^^^ b) = bitLen a := by
  have ha : 0 < a := bitLen_pos_iff.mp (by omega)
  have hba : 1 ≤ bitLen a := bitLen_pos_iff.mpr ha
  set k := bitLen a - 1
  have hka : k + 1 = bitLen a := Nat.sub_add_cancel hba
  have hb_lt : b < 2 ^ k :=
    Nat.lt_of_lt_of_le (lt_two_pow_bitLen b) (Nat.pow_le_pow_right (by decide) (by omega))
  have ha_lo : 2 ^ k ≤ a := two_pow_bitLen_pred_le ha
  have ha_hi : a < 2 ^ (k + 1) := hka ▸ lt_two_pow_bitLen a
  have hbit_a : Nat.testBit a k = true := testBit_eq_true_of_range ha_lo ha_hi
  have hbit_b : Nat.testBit b k = false := testBit_lt_two_pow hb_lt (Nat.le_refl k)
  have hbit_xor : Nat.testBit (a ^^^ b) k = true := by
    rw [Nat.testBit_xor, hbit_a, hbit_b]
    rfl
  have hx_ge : 2 ^ k ≤ a ^^^ b := by
    by_contra hlt
    have hlt' : a ^^^ b < 2 ^ k := Nat.lt_of_not_ge hlt
    have hf := testBit_lt_two_pow hlt' (Nat.le_refl k)
    rw [hbit_xor] at hf
    cases hf
  have hx_pos : 0 < a ^^^ b := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hx_ge
  apply Nat.le_antisymm
  · exact bitLen_xor_lt (Nat.le_refl _) (Nat.le_of_lt h)
  · rw [← hka, pow_le_iff_bitLen hx_pos]
    exact hx_ge

theorem bitLen_xor_cancel {a b : Nat} (ha : 0 < a) (hEq : bitLen a = bitLen b) :
    bitLen (a ^^^ b) < bitLen a := by
  have hba : 1 ≤ bitLen a := bitLen_pos_iff.mpr ha
  have hb : 0 < b := bitLen_pos_iff.mp (by omega)
  set k := bitLen a - 1
  have hka : k + 1 = bitLen a := Nat.sub_add_cancel hba
  have hkb : k + 1 = bitLen b := by omega
  have ha_bit : Nat.testBit a k = true :=
    testBit_eq_true_of_range (two_pow_bitLen_pred_le ha) (hka ▸ lt_two_pow_bitLen a)
  have hb_bit : Nat.testBit b k = true := by
    have hb_lo : 2 ^ k ≤ b := by
      have := two_pow_bitLen_pred_le hb
      rwa [← hEq] at this
    exact testBit_eq_true_of_range hb_lo (hkb ▸ lt_two_pow_bitLen b)
  have ha_hi : a < 2 ^ (k + 1) := hka ▸ lt_two_pow_bitLen a
  have hb_hi : b < 2 ^ (k + 1) := hkb ▸ lt_two_pow_bitLen b
  have hlt : a ^^^ b < 2 ^ k := by
    refine lt_two_pow_of_testBit fun i hi => ?_
    rw [Nat.testBit_xor]
    if hgt : k < i then
      rw [testBit_lt_two_pow ha_hi hgt, testBit_lt_two_pow hb_hi hgt]
      rfl
    else
      have hieq : k = i := by omega
      rw [← hieq, ha_bit, hb_bit]
      rfl
  have := bitLen_le_of_lt_pow hlt
  omega

/-- Carryless polynomial multiplication in `𝔽₂[X]` encoded on `Nat`. -/
def f2Mul (a b : Nat) : Nat :=
  if ha : a = 0 then 0
  else
    have _ : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)
    (if a % 2 = 1 then b else 0) ^^^ ((f2Mul (a / 2) b) <<< 1)
termination_by a

@[simp] theorem f2Mul_zero_left (b : Nat) : f2Mul 0 b = 0 := by
  unfold f2Mul; rfl

theorem f2Mul_succ (a b : Nat) (ha : 0 < a) :
    f2Mul a b = (if a % 2 = 1 then b else 0) ^^^ ((f2Mul (a / 2) b) <<< 1) := by
  conv_lhs => unfold f2Mul
  simp [Nat.ne_of_gt ha]

@[simp] theorem f2Mul_zero_right (a : Nat) : f2Mul a 0 = 0 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    cases a with
    | zero => simp
    | succ m =>
      have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      rw [f2Mul_succ (m + 1) 0 (Nat.succ_pos m), ih ((m + 1) / 2) hdiv]
      simp

@[simp] theorem f2Mul_one_left (b : Nat) : f2Mul 1 b = b := by
  rw [f2Mul_succ 1 b (by decide)]
  simp

theorem f2Mul_shiftLeft_one (a b : Nat) : f2Mul (a <<< 1) b = (f2Mul a b) <<< 1 := by
  cases a with
  | zero => simp
  | succ m =>
    have hpos : 0 < (m + 1) <<< 1 := by simp [Nat.shiftLeft_eq]
    rw [f2Mul_succ _ b hpos]
    have hmod : ((m + 1) <<< 1) % 2 = 0 := by simp [Nat.shiftLeft_eq]
    have hdiv : ((m + 1) <<< 1) / 2 = m + 1 := by simp [Nat.shiftLeft_eq]
    simp [hmod, hdiv]

private theorem testBit_shiftLeft_one (x i : Nat) :
    (x <<< 1).testBit i = match i with | 0 => false | j + 1 => x.testBit j := by
  cases i with
  | zero => simp
  | succ j => simp [Nat.testBit_shiftLeft]

private theorem shiftLeft_one_xor (x y : Nat) :
    (x ^^^ y) <<< 1 = (x <<< 1) ^^^ (y <<< 1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_shiftLeft_one, testBit_shiftLeft_one, testBit_shiftLeft_one]
  cases i with
  | zero => rfl
  | succ j => exact Nat.testBit_xor x y j

private theorem nat_decomp_xor (x : Nat) :
    x = (if x % 2 = 1 then 1 else 0) ^^^ ((x / 2) <<< 1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_shiftLeft_one]
  cases i with
  | zero =>
    have hm : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hm with hm | hm <;> simp [hm, Nat.testBit_zero]
  | succ j =>
    rw [← Nat.testBit_div_two]
    split_ifs
    · have h1 : (1 : Nat).testBit (j + 1) = false := testBit_lt_two_pow (k := 1) (by decide) (by omega)
      simp [h1]
    · simp

private theorem xor_eq_cancel_right {x y z : Nat} (h : x ^^^ z = y ^^^ z) : x = y := by
  have := congrArg (· ^^^ z) h
  simpa [Nat.xor_assoc, Nat.xor_self] using this

theorem f2Mul_shiftLeft_right_one (a b : Nat) : f2Mul a (b <<< 1) = (f2Mul a b) <<< 1 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    cases a with
    | zero => simp
    | succ m =>
      have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      rw [f2Mul_succ (m + 1) (b <<< 1) (Nat.succ_pos m), f2Mul_succ (m + 1) b (Nat.succ_pos m),
        ih ((m + 1) / 2) hdiv]
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_xor, testBit_shiftLeft_one]
      cases i with
      | zero => split_ifs <;> simp
      | succ j => split_ifs <;> simp

private theorem bool_xor4_eq (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by decide +revert

private theorem bool_xor_and_eq (p q r : Bool) :
    (xor p q && r) = xor (p && r) (q && r) := by decide +revert

private theorem ite_eq_one_testBit (n b i : Nat) :
    (if n % 2 = 1 then b else 0).testBit i = (decide (n % 2 = 1) && b.testBit i) := by
  by_cases h : n % 2 = 1 <;> simp [h]

theorem f2Mul_xor_left (a₁ a₂ b : Nat) : f2Mul (a₁ ^^^ a₂) b = f2Mul a₁ b ^^^ f2Mul a₂ b := by
  induction hmax : (max a₁ a₂) using Nat.strong_induction_on generalizing a₁ a₂ with
  | h n ih =>
    rcases eq_or_ne a₁ 0 with rfl | h1
    · simp
    rcases eq_or_ne a₂ 0 with rfl | h2
    · simp
    have h1pos : 0 < a₁ := Nat.pos_of_ne_zero h1
    have h2pos : 0 < a₂ := Nat.pos_of_ne_zero h2
    have hm1 : a₁ / 2 < max a₁ a₂ := by omega
    have hm2 : a₂ / 2 < max a₁ a₂ := by omega
    have hmax_div : max (a₁ / 2) (a₂ / 2) < n := by omega
    have hih := ih (max (a₁ / 2) (a₂ / 2)) hmax_div (a₁ / 2) (a₂ / 2) rfl
    have hdiv_xor : (a₁ ^^^ a₂) / 2 = a₁ / 2 ^^^ a₂ / 2 := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp [Nat.testBit_div_two, Nat.testBit_xor]
    rw [f2Mul_succ a₁ b h1pos, f2Mul_succ a₂ b h2pos]
    rcases eq_or_ne (a₁ ^^^ a₂) 0 with hx0 | hxp
    · have heq : a₁ = a₂ := by
        apply Nat.eq_of_testBit_eq
        intro i
        have := congrArg (fun z => Nat.testBit z i) hx0
        simp [Nat.testBit_xor] at this
        exact this
      subst heq
      simp [Nat.xor_self]
    · rw [f2Mul_succ (a₁ ^^^ a₂) b (Nat.pos_of_ne_zero hxp), hdiv_xor, hih, shiftLeft_one_xor]
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_xor]
      have h0 : decide ((a₁ ^^^ a₂) % 2 = 1) = (decide (a₁ % 2 = 1) ^^ decide (a₂ % 2 = 1)) := by
        simpa only [Nat.testBit_zero] using Nat.testBit_xor a₁ a₂ 0
      rw [ite_eq_one_testBit, ite_eq_one_testBit, ite_eq_one_testBit, h0, bool_xor_and_eq]
      exact bool_xor4_eq _ _ _ _

theorem f2Mul_xor_right (a b₁ b₂ : Nat) : f2Mul a (b₁ ^^^ b₂) = f2Mul a b₁ ^^^ f2Mul a b₂ := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    cases a with
    | zero => simp
    | succ m =>
      have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      rw [f2Mul_succ (m + 1) (b₁ ^^^ b₂) (Nat.succ_pos m),
        f2Mul_succ (m + 1) b₁ (Nat.succ_pos m),
        f2Mul_succ (m + 1) b₂ (Nat.succ_pos m),
        ih ((m + 1) / 2) hdiv, shiftLeft_one_xor]
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_xor]
      split_ifs
      · rw [Nat.testBit_xor]
        cases b₁.testBit i <;> cases b₂.testBit i <;>
          cases (f2Mul ((m + 1) / 2) b₁ <<< 1).testBit i <;>
          cases (f2Mul ((m + 1) / 2) b₂ <<< 1).testBit i <;> rfl
      · simp

@[simp] theorem f2Mul_one_right (a : Nat) : f2Mul a 1 = a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    cases a with
    | zero => simp
    | succ m =>
      have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      rw [f2Mul_succ (m + 1) 1 (Nat.succ_pos m), ih ((m + 1) / 2) hdiv]
      exact (nat_decomp_xor (m + 1)).symm

theorem f2Mul_assoc (a b c : Nat) : f2Mul (f2Mul a b) c = f2Mul a (f2Mul b c) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    cases a with
    | zero => simp
    | succ m =>
      have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      rw [f2Mul_succ (m + 1) b (Nat.succ_pos m),
        f2Mul_succ (m + 1) (f2Mul b c) (Nat.succ_pos m),
        f2Mul_xor_left, f2Mul_shiftLeft_one, ih ((m + 1) / 2) hdiv]
      split_ifs <;> simp

theorem f2Mul_comm (a b : Nat) : f2Mul a b = f2Mul b a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    cases a with
    | zero => simp
    | succ m =>
      have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      rw [f2Mul_succ (m + 1) b (Nat.succ_pos m), ih ((m + 1) / 2) hdiv, ← f2Mul_shiftLeft_right_one]
      conv_rhs => rw [nat_decomp_xor (m + 1), f2Mul_xor_right]
      split_ifs <;> simp

theorem f2Mul_shiftLeft (a b k : Nat) : f2Mul (a <<< k) b = (f2Mul a b) <<< k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : ∀ x : Nat, x <<< (k + 1) = (x <<< k) <<< 1 := fun x => by
      simp [Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_assoc]
    rw [hs a, f2Mul_shiftLeft_one, ih, hs]

theorem bitLen_f2Mul {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    bitLen (f2Mul a b) = bitLen a + bitLen b - 1 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    rcases eq_or_ne (a / 2) 0 with h0 | hpos
    · have ha1 : a = 1 := by omega
      subst ha1
      have hbl1 : bitLen 1 = 1 := by rw [bitLen_div_two (by decide)]; simp
      simp [hbl1]
    · have hdiv_lt : a / 2 < a := Nat.div_lt_self ha (by decide)
      have hdiv_pos : 0 < a / 2 := Nat.pos_of_ne_zero hpos
      have hih := ih (a / 2) hdiv_lt hdiv_pos
      have hprod_pos : 0 < f2Mul (a / 2) b :=
        bitLen_pos_iff.mp (by rw [hih]; have := bitLen_pos_iff.mpr hdiv_pos; have := bitLen_pos_iff.mpr hb; omega)
      have hleft : bitLen ((f2Mul (a / 2) b) <<< 1) = bitLen (a / 2) + bitLen b := by
        rw [bitLen_shiftLeft hprod_pos, hih]
        have := bitLen_pos_iff.mpr hdiv_pos
        have := bitLen_pos_iff.mpr hb
        omega
      rw [f2Mul_succ a b ha]
      have ha_len : bitLen a = bitLen (a / 2) + 1 := bitLen_div_two ha
      split_ifs with hm
      · have hlt : bitLen b < bitLen ((f2Mul (a / 2) b) <<< 1) := by
          have := bitLen_pos_iff.mpr hdiv_pos
          omega
        rw [Nat.xor_comm, bitLen_xor_eq_left hlt, hleft, ha_len]
        have := bitLen_pos_iff.mpr hdiv_pos
        have := bitLen_pos_iff.mpr hb
        omega
      · simp [hleft, ha_len]

theorem f2Mul_ne_zero {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < f2Mul a b := by
  rw [← bitLen_pos_iff, bitLen_f2Mul ha hb]
  have := bitLen_pos_iff.mpr ha
  have := bitLen_pos_iff.mpr hb
  omega

/-- Euclidean division and remainder in `𝔽₂[X]` encoded on `Nat` (`m > 0`). -/
def f2DivMod (a m : Nat) : Nat × Nat :=
  if m = 0 then (0, a)
  else if bitLen a < bitLen m then (0, a)
  else
    let sh := bitLen a - bitLen m
    let a' := a ^^^ (m <<< sh)
    let qr := f2DivMod a' m
    (qr.1 ^^^ (1 <<< sh), qr.2)
termination_by a
decreasing_by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by assumption)
  have ha_pos : 0 < a := bitLen_pos_iff.mp (by have := bitLen_pos_iff.mpr hm0; omega)
  have hsh_eq : bitLen (m <<< (bitLen a - bitLen m)) = bitLen a := by
    rw [bitLen_shiftLeft hm0]
    omega
  have hbl : bitLen (a ^^^ (m <<< (bitLen a - bitLen m))) < bitLen a :=
    bitLen_xor_cancel ha_pos hsh_eq.symm
  have ha'lt : a ^^^ (m <<< (bitLen a - bitLen m)) < 2 ^ (bitLen a - 1) := by
    have := lt_two_pow_bitLen (a ^^^ (m <<< (bitLen a - bitLen m)))
    have hpow : 2 ^ bitLen (a ^^^ (m <<< (bitLen a - bitLen m))) ≤ 2 ^ (bitLen a - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact Nat.lt_of_lt_of_le ha'lt (two_pow_bitLen_pred_le ha_pos)

def f2Div (a m : Nat) : Nat := (f2DivMod a m).1
def f2Mod (a m : Nat) : Nat := (f2DivMod a m).2

theorem f2DivMod_spec {a m : Nat} (hm : 0 < m) :
    a = f2Mul (f2DivMod a m).1 m ^^^ (f2DivMod a m).2 ∧ bitLen (f2DivMod a m).2 < bitLen m := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    rw [f2DivMod]
    split_ifs with hm0 hlt
    · omega
    · simp [hlt]
    · set sh := bitLen a - bitLen m
      set a' := a ^^^ (m <<< sh)
      have ha_pos : 0 < a := bitLen_pos_iff.mp (by have := bitLen_pos_iff.mpr hm; omega)
      have hsh_eq : bitLen (m <<< sh) = bitLen a := by
        rw [bitLen_shiftLeft hm]
        omega
      have hbl : bitLen a' < bitLen a := bitLen_xor_cancel ha_pos hsh_eq.symm
      have ha'lt : a' < a :=
        Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (lt_two_pow_bitLen a')
          (Nat.pow_le_pow_right (by decide) (by omega))) (two_pow_bitLen_pred_le ha_pos)
      obtain ⟨heq', hbl'⟩ := ih a' ha'lt
      refine ⟨?_, hbl'⟩
      have hmul_sh : f2Mul (1 <<< sh) m = m <<< sh := by
        rw [f2Mul_shiftLeft, f2Mul_one_left]
      rw [f2Mul_xor_left, hmul_sh]
      calc
        a = a' ^^^ (m <<< sh) := by
          dsimp only [a']
          rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        _ = (f2Mul (f2DivMod a' m).1 m ^^^ (f2DivMod a' m).2) ^^^ (m <<< sh) := by
          conv_lhs => rw [heq']
        _ = (f2Mul (f2DivMod a' m).1 m ^^^ (m <<< sh)) ^^^ (f2DivMod a' m).2 := by
          ac_rfl

theorem f2DivMod_unique {a m q r : Nat} (hm : 0 < m)
    (heq : a = f2Mul q m ^^^ r) (hr : bitLen r < bitLen m) :
    f2Div a m = q ∧ f2Mod a m = r := by
  obtain ⟨heq', hr'⟩ := f2DivMod_spec (a := a) hm
  change a = f2Mul (f2Div a m) m ^^^ f2Mod a m at heq'
  change bitLen (f2Mod a m) < bitLen m at hr'
  have hxor : f2Mul (f2Div a m ^^^ q) m = f2Mod a m ^^^ r := by
    rw [f2Mul_xor_left]
    have h1 : f2Mul (f2Div a m) m ^^^ f2Mod a m = f2Mul q m ^^^ r := by
      rw [← heq', heq]
    have h2 : (f2Mul (f2Div a m) m ^^^ f2Mul q m) ^^^ f2Mod a m =
        (f2Mod a m ^^^ r) ^^^ f2Mod a m := by
      calc
        (f2Mul (f2Div a m) m ^^^ f2Mul q m) ^^^ f2Mod a m
          = (f2Mul (f2Div a m) m ^^^ f2Mod a m) ^^^ f2Mul q m := by ac_rfl
        _ = (f2Mul q m ^^^ r) ^^^ f2Mul q m := by rw [h1]
        _ = r := by rw [Nat.xor_comm (f2Mul q m) r, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        _ = (f2Mod a m ^^^ r) ^^^ f2Mod a m := by
          rw [Nat.xor_comm (f2Mod a m) r, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    exact xor_eq_cancel_right h2
  have hq : f2Div a m = q := by
    by_contra hne
    have hpos : 0 < f2Div a m ^^^ q := Nat.pos_of_ne_zero fun hz => hne (by
      have := congrArg (fun z => z ^^^ q) hz
      simpa [Nat.xor_assoc, Nat.xor_self] using this)
    have hbl_l : bitLen m ≤ bitLen (f2Mul (f2Div a m ^^^ q) m) := by
      rw [bitLen_f2Mul hpos hm]
      have := bitLen_pos_iff.mpr hpos
      omega
    have hm1 : 1 ≤ bitLen m := bitLen_pos_iff.mpr hm
    have hbl_r : bitLen (f2Mod a m ^^^ r) < bitLen m := by
      have hle := bitLen_xor_lt (a := f2Mod a m) (b := r) (k := bitLen m - 1) (by omega) (by omega)
      omega
    rw [hxor] at hbl_l
    omega
  refine ⟨hq, ?_⟩
  rw [hq, Nat.xor_self, f2Mul_zero_left] at hxor
  have h2 := congrArg (· ^^^ r) hxor
  simpa [Nat.xor_assoc, Nat.xor_self] using h2.symm

theorem f2Mod_lt {a m : Nat} (hm : 0 < m) : bitLen (f2Mod a m) < bitLen m :=
  (f2DivMod_spec (a := a) hm).2

theorem f2Mod_eq_self {a m : Nat} (ha : bitLen a < bitLen m) : f2Mod a m = a := by
  have hm : 0 < m := bitLen_pos_iff.mp (by omega)
  exact (f2DivMod_unique hm (q := 0) (r := a) (by simp) ha).2

theorem f2Mod_xor (a b m : Nat) (hm : 0 < m) :
    f2Mod (a ^^^ b) m = f2Mod a m ^^^ f2Mod b m := by
  obtain ⟨ha, hra⟩ := f2DivMod_spec (a := a) hm
  obtain ⟨hb, hrb⟩ := f2DivMod_spec (a := b) hm
  change bitLen (f2Mod a m) < bitLen m at hra
  change bitLen (f2Mod b m) < bitLen m at hrb
  have hm1 : 1 ≤ bitLen m := bitLen_pos_iff.mpr hm
  have hrlt : bitLen (f2Mod a m ^^^ f2Mod b m) < bitLen m := by
    have hle := bitLen_xor_lt (a := f2Mod a m) (b := f2Mod b m) (k := bitLen m - 1) (by omega) (by omega)
    omega
  refine (f2DivMod_unique hm (q := f2Div a m ^^^ f2Div b m) (r := f2Mod a m ^^^ f2Mod b m)
    ?_ hrlt).2
  rw [f2Mul_xor_left]
  dsimp only [f2Div, f2Mod]
  calc
    a ^^^ b = (f2Mul (f2DivMod a m).1 m ^^^ (f2DivMod a m).2) ^^^
        (f2Mul (f2DivMod b m).1 m ^^^ (f2DivMod b m).2) := by
      conv_lhs => rw [ha, hb]; rfl
    _ = (f2Mul (f2DivMod a m).1 m ^^^ f2Mul (f2DivMod b m).1 m) ^^^
        ((f2DivMod a m).2 ^^^ (f2DivMod b m).2) := by ac_rfl

theorem f2Mod_f2Mod (a m : Nat) (hm : 0 < m) : f2Mod (f2Mod a m) m = f2Mod a m :=
  f2Mod_eq_self (f2Mod_lt hm)

theorem f2Mod_f2Mul_left (a b m : Nat) (hm : 0 < m) :
    f2Mod (f2Mul a b) m = f2Mod (f2Mul (f2Mod a m) b) m := by
  obtain ⟨ha, _⟩ := f2DivMod_spec (a := a) hm
  obtain ⟨hp, hrp⟩ := f2DivMod_spec (a := f2Mul (f2Mod a m) b) hm
  refine (f2DivMod_unique hm
    (q := f2Mul (f2Div a m) b ^^^ f2Div (f2Mul (f2Mod a m) b) m)
    (r := f2Mod (f2Mul (f2Mod a m) b) m) ?_ hrp).2
  rw [f2Mul_xor_left, f2Mul_assoc]
  dsimp only [f2Div, f2Mod] at *
  conv_lhs => rw [ha]
  rw [f2Mul_xor_left]
  calc
    f2Mul (f2Mul (f2DivMod a m).1 m) b ^^^ f2Mul (f2DivMod a m).2 b
      = f2Mul (f2DivMod a m).1 (f2Mul b m) ^^^
          (f2Mul (f2DivMod (f2Mul (f2DivMod a m).2 b) m).1 m ^^^
            (f2DivMod (f2Mul (f2DivMod a m).2 b) m).2) := by
        rw [f2Mul_assoc, f2Mul_comm m b, ← hp]
    _ = (f2Mul (f2DivMod a m).1 (f2Mul b m) ^^^
          f2Mul (f2DivMod (f2Mul (f2DivMod a m).2 b) m).1 m) ^^^
          (f2DivMod (f2Mul (f2DivMod a m).2 b) m).2 := by
        ac_rfl

theorem f2Mod_f2Mul (a b m : Nat) (hm : 0 < m) :
    f2Mod (f2Mul a b) m = f2Mod (f2Mul (f2Mod a m) (f2Mod b m)) m := by
  rw [f2Mod_f2Mul_left a b m hm, f2Mul_comm, f2Mod_f2Mul_left b (f2Mod a m) m hm, f2Mul_comm]

theorem f2Mod_f2Mul_right (a b m : Nat) (hm : 0 < m) :
    f2Mod (f2Mul a (f2Mod b m)) m = f2Mod (f2Mul a b) m := by
  rw [f2Mul_comm, ← f2Mod_f2Mul_left b a m hm, f2Mul_comm]

theorem f2Mod_eq_zero_iff_exists {a m : Nat} (hm : 0 < m) :
    f2Mod a m = 0 ↔ ∃ q, a = f2Mul q m := by
  constructor
  · intro h
    refine ⟨f2Div a m, ?_⟩
    have := (f2DivMod_spec (a := a) hm).1
    change a = f2Mul (f2Div a m) m ^^^ f2Mod a m at this
    rw [h, Nat.xor_zero] at this
    exact this
  · rintro ⟨q, rfl⟩
    exact (f2DivMod_unique hm (q := q) (r := 0) (by simp) (by simp [bitLen_pos_iff.mpr hm])).2

theorem lt_of_bitLen_lt {a b : Nat} (h : bitLen a < bitLen b) : a < b := by
  have hb : 0 < b := bitLen_pos_iff.mp (by omega)
  have h1 : a < 2 ^ bitLen a := lt_two_pow_bitLen a
  have h2 : 2 ^ bitLen a ≤ 2 ^ (bitLen b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2 ^ (bitLen b - 1) ≤ b := two_pow_bitLen_pred_le hb
  omega

/-- Euclidean GCD in `𝔽₂[X]`. -/
def f2Gcd (a b : Nat) : Nat :=
  if hb : b = 0 then a
  else
    have _ : f2Mod a b < b := lt_of_bitLen_lt (f2Mod_lt (Nat.pos_of_ne_zero hb))
    f2Gcd b (f2Mod a b)
termination_by b

theorem f2Gcd_spec (a b : Nat) :
    (0 < a ∨ 0 < b → 0 < f2Gcd a b) ∧
    (0 < f2Gcd a b → f2Mod a (f2Gcd a b) = 0 ∧ f2Mod b (f2Gcd a b) = 0) ∧
    ∃ u v : Nat, f2Gcd a b = f2Mul u a ^^^ f2Mul v b := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    cases b with
    | zero =>
      have hg : f2Gcd a 0 = a := by unfold f2Gcd; rfl
      rw [hg]
      refine ⟨fun h => by omega, fun ha => ⟨?_, ?_⟩, 1, 0, by simp⟩
      · exact (f2Mod_eq_zero_iff_exists ha).mpr ⟨1, by simp⟩
      · exact (f2Mod_eq_zero_iff_exists ha).mpr ⟨0, by simp⟩
    | succ m =>
      set b := m + 1
      have hb : 0 < b := Nat.succ_pos m
      have hmod_lt : f2Mod a b < b := lt_of_bitLen_lt (f2Mod_lt hb)
      have hg : f2Gcd a b = f2Gcd b (f2Mod a b) := by
        conv_lhs => unfold f2Gcd
        simp [Nat.ne_of_gt hb]
      rw [hg]
      obtain ⟨hpos_ih, hdiv_ih, u, v, huv⟩ := ih (f2Mod a b) hmod_lt b
      have hpos : 0 < f2Gcd b (f2Mod a b) := hpos_ih (Or.inl hb)
      refine ⟨fun _ => hpos, fun _ => ?_, ?_⟩
      · obtain ⟨hdiv_b, hdiv_r⟩ := hdiv_ih hpos
        refine ⟨?_, hdiv_b⟩
        have hspec := (f2DivMod_spec (a := a) hb).1
        change a = f2Mul (f2Div a b) b ^^^ f2Mod a b at hspec
        obtain ⟨qb, hqb⟩ := (f2Mod_eq_zero_iff_exists hpos).mp hdiv_b
        obtain ⟨qr, hqr⟩ := (f2Mod_eq_zero_iff_exists hpos).mp hdiv_r
        refine (f2Mod_eq_zero_iff_exists hpos).mpr ⟨f2Mul (f2Div a b) qb ^^^ qr, ?_⟩
        rw [f2Mul_xor_left, f2Mul_assoc, ← hqb, ← hqr]
        exact hspec
      · refine ⟨v, u ^^^ f2Mul v (f2Div a b), ?_⟩
        have hspec := (f2DivMod_spec (a := a) hb).1
        change a = f2Mul (f2Div a b) b ^^^ f2Mod a b at hspec
        have hmod_eq : f2Mod a b = a ^^^ f2Mul (f2Div a b) b :=
          xor_eq_cancel_right (by
            calc
              f2Mod a b ^^^ f2Mul (f2Div a b) b = a := by rw [Nat.xor_comm, ← hspec]
              _ = (a ^^^ f2Mul (f2Div a b) b) ^^^ f2Mul (f2Div a b) b := by
                rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])
        rw [huv, hmod_eq, f2Mul_xor_right, f2Mul_xor_left, ← f2Mul_assoc, f2Mul_comm u b]
        ac_rfl

theorem f2_euclid_of_no_proper_factor {M : Nat} (hM : 2 ≤ M)
    (hno : ∀ d : Nat, 2 ≤ d → bitLen d < bitLen M → f2Mod M d ≠ 0)
    {A B : Nat} (hAB : f2Mod (f2Mul A B) M = 0) :
    f2Mod A M = 0 ∨ f2Mod B M = 0 := by
  have hMpos : 0 < M := by omega
  by_cases hA : f2Mod A M = 0
  · exact Or.inl hA
  · right
    obtain ⟨hpos, hdiv, u, v, huv⟩ := f2Gcd_spec A M
    set g := f2Gcd A M
    have hg_pos : 0 < g := hpos (Or.inr hMpos)
    obtain ⟨hgA, hgM⟩ := hdiv hg_pos
    obtain ⟨qM, hqM⟩ := (f2Mod_eq_zero_iff_exists hg_pos).mp hgM
    have hqM_pos : 0 < qM := by
      cases qM with
      | zero => simp at hqM; omega
      | succ k => exact Nat.succ_pos k
    have hbl_M : bitLen M = bitLen qM + bitLen g - 1 := by
      rw [hqM, bitLen_f2Mul hqM_pos hg_pos]
    have hg_le : bitLen g ≤ bitLen M := by
      have := bitLen_pos_iff.mpr hqM_pos
      omega
    have hg1 : g = 1 := by
      rcases eq_or_lt_of_le hg_le with hEq | hLt
      · have hq1 : bitLen qM = 1 := by
          have := bitLen_pos_iff.mpr hqM_pos
          have := bitLen_pos_iff.mpr hg_pos
          omega
        have hq_eq : qM = 1 := by
          have := lt_two_pow_bitLen qM
          rw [hq1] at this
          omega
        rw [hq_eq, f2Mul_one_left] at hqM
        rw [← hqM] at hgA
        exact absurd hgA hA
      · have : g < 2 := by
          by_contra hge
          have hge2 : 2 ≤ g := by omega
          exact hno g hge2 hLt hgM
        omega
    rw [hg1] at huv
    obtain ⟨qAB, hqAB⟩ := (f2Mod_eq_zero_iff_exists hMpos).mp hAB
    refine (f2Mod_eq_zero_iff_exists hMpos).mpr ⟨f2Mul u qAB ^^^ f2Mul v B, ?_⟩
    rw [f2Mul_xor_left, f2Mul_assoc, ← hqAB, ← f2Mul_assoc u A B, f2Mul_assoc v B M, f2Mul_comm B M,
      ← f2Mul_assoc v M B, ← f2Mul_xor_left, ← huv, f2Mul_one_left]

/-- Order of `2` modulo `3^(e + 1)` is `2 * 3^e`: lifting identity `2^(2 * 3^e) = 1 + 3^(e+1) * c` with `3 ∤ c`. -/
private theorem two_pow_lift_mod3 (e : Nat) :
    ∃ c : Nat, c % 3 ≠ 0 ∧ 2 ^ (2 * 3 ^ e) = 1 + 3 ^ (e + 1) * c := by
  induction e with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ e ih =>
    obtain ⟨c, hc3, heq⟩ := ih
    have hexp : 2 * 3 ^ (e + 1) = (2 * 3 ^ e) * 3 := by
      rw [Nat.pow_succ]; omega
    rw [hexp, Nat.pow_mul, heq]
    set k := 3 ^ (e + 1)
    have hk_eq : k * 3 = 3 ^ (e + 2) := (Nat.pow_succ 3 (e + 1)).symm
    have hk3 : ∃ k', k = 3 * k' := ⟨3 ^ e, by dsimp only [k]; rw [Nat.pow_succ]; omega⟩
    have h3p : ∃ p', 3 ^ (2 * e + 1) = 3 * p' := ⟨3 ^ (2 * e), by rw [Nat.pow_succ]; omega⟩
    refine ⟨c + k * c ^ 2 + 3 ^ (2 * e + 1) * c ^ 3, ?_, ?_⟩
    · obtain ⟨k', hk'⟩ := hk3
      obtain ⟨p', hp'⟩ := h3p
      have hmod : (c + k * c ^ 2 + 3 ^ (2 * e + 1) * c ^ 3) % 3 = c % 3 := by
        rw [hk', hp']
        have : 3 * k' * c ^ 2 + 3 * p' * c ^ 3 = 3 * (k' * c ^ 2 + p' * c ^ 3) := by
          simp only [Nat.mul_add, Nat.mul_assoc]
        omega
      omega
    · have hk_cube : k ^ 3 = (k * 3) * 3 ^ (2 * e + 1) := by
        have : k ^ 3 = 3 ^ (e + 2) * 3 ^ (2 * e + 1) := by
          dsimp only [k]
          calc
            (3 ^ (e + 1)) ^ 3 = 3 ^ ((e + 1) * 3) := (Nat.pow_mul _ _ _).symm
            _ = 3 ^ ((e + 2) + (2 * e + 1)) := by congr 1; omega
            _ = 3 ^ (e + 2) * 3 ^ (2 * e + 1) := Nat.pow_add _ _ _
        rw [hk_eq, this]
      have h1 : (1 + k * c) ^ 3 = 1 + 3 * (k * c) + 3 * (k * c) ^ 2 + (k * c) ^ 3 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul, Nat.mul_one]
        omega
      have h2 : 3 * (k * c) = (k * 3) * c := by ac_rfl
      have h3 : 3 * (k * c) ^ 2 = (k * 3) * (k * c ^ 2) := by
        rw [Nat.mul_pow, Nat.pow_two k]
        ac_rfl
      have h4 : (k * c) ^ 3 = (k * 3) * (3 ^ (2 * e + 1) * c ^ 3) := by
        rw [Nat.mul_pow, hk_cube, Nat.mul_assoc]
      rw [h1, h2, h3, h4]
      simp only [Nat.mul_add]
      have hsum : 1 + k * 3 * c + k * 3 * (k * c ^ 2) + k * 3 * (3 ^ (2 * e + 1) * c ^ 3) =
          1 + (k * 3) * c + (k * 3) * (k * c ^ 2) + (k * 3) * (3 ^ (2 * e + 1) * c ^ 3) := rfl
      rw [hsum, hk_eq]
      ac_rfl

private theorem two_pow_odd_mod3 {n : Nat} (hn : n % 2 = 1) : 2 ^ n % 3 = 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | hgt
    · decide
    · have hexp : n = (n - 2) + 2 := by omega
      have hih := ih (n - 2) (by omega) (by omega)
      rw [hexp, Nat.pow_add]
      omega

private theorem pow_mod_gcd {a m x y : Nat} (hm : 1 < m)
    (hx : a ^ x % m = 1) (hy : a ^ y % m = 1) : a ^ (Nat.gcd x y) % m = 1 := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    cases y with
    | zero => simpa using hx
    | succ k =>
      set y := k + 1
      have hmod_lt : x % y < y := Nat.mod_lt x (Nat.succ_pos k)
      have hrem : a ^ (x % y) % m = 1 := by
        have hdecomp : x = y * (x / y) + (x % y) := (Nat.div_add_mod x y).symm
        have hx' := hx
        conv_lhs at hx' =>
          rw [hdecomp, Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod, hy, Nat.one_pow,
            Nat.mod_eq_of_lt hm, Nat.one_mul, Nat.mod_mod]
        exact hx'
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      exact ih (x % y) hmod_lt hy hrem

private theorem pow3_dvd_eq_one_of_not_dvd {q e : Nat} (hd : q ∣ 3 ^ e) (hq3 : q % 3 ≠ 0) : q = 1 := by
  induction e generalizing q with
  | zero =>
    simp only [Nat.pow_zero, Nat.dvd_one] at hd
    exact hd
  | succ e ih =>
    obtain ⟨m, hm⟩ := hd
    have hmod : (q * m) % 3 = 0 := by
      rw [← hm, Nat.pow_succ]; omega
    have hm3 : m % 3 = 0 := by
      have hmul := Nat.mul_mod q m 3
      rw [hmod] at hmul
      have hq_cases : q % 3 = 1 ∨ q % 3 = 2 := by omega
      have hm_cases : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases hq_cases with hq | hq <;> rcases hm_cases with hm' | hm' | hm' <;> simp [hq, hm'] at hmul ⊢
    obtain ⟨m', rfl⟩ : 3 ∣ m := Nat.dvd_of_mod_eq_zero hm3
    refine ih ⟨m', ?_⟩ hq3
    have hpow : 3 * 3 ^ e = 3 * (q * m') := by
      calc 3 * 3 ^ e = 3 ^ e * 3 := Nat.mul_comm 3 (3 ^ e)
      _ = 3 ^ (e + 1) := (Nat.pow_succ 3 e).symm
      _ = q * (3 * m') := hm
      _ = 3 * (q * m') := by ac_rfl
    exact Nat.eq_of_mul_eq_mul_left (by decide) hpow

private theorem order_two_mod_pow3 {e d : Nat} (hdiv : 3 ^ (e + 1) ∣ 2 ^ d - 1) :
    2 * 3 ^ e ∣ d := by
  cases d with
  | zero => exact Nat.dvd_zero _
  | succ d0 =>
    set d := d0 + 1
    set g := Nat.gcd d (2 * 3 ^ e)
    have h3pos : 1 < 3 ^ (e + 1) := by
      calc 1 < 3 := by decide
      _ = 3 ^ 1 := (Nat.pow_one 3).symm
      _ ≤ 3 ^ (e + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hd_mod : 2 ^ d % 3 ^ (e + 1) = 1 := by
      obtain ⟨k, hk⟩ := hdiv
      have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      have heq : 2 ^ d = 1 + 3 ^ (e + 1) * k := by omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3pos]
    have hl_mod : 2 ^ (2 * 3 ^ e) % 3 ^ (e + 1) = 1 := by
      obtain ⟨c, _, hc⟩ := two_pow_lift_mod3 e
      rw [hc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3pos]
    have hg_mod : 2 ^ g % 3 ^ (e + 1) = 1 := pow_mod_gcd h3pos hd_mod hl_mod
    have hg_dvd_r : g ∣ 2 * 3 ^ e := Nat.gcd_dvd_right d (2 * 3 ^ e)
    have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d (2 * 3 ^ e)
    have hg_even : g % 2 = 0 := by
      by_contra hne
      have hodd : g % 2 = 1 := by omega
      have h3m : 2 ^ g % 3 = 1 := by
        have h3d : 3 ∣ 3 ^ (e + 1) := ⟨3 ^ e, by rw [Nat.pow_succ]; omega⟩
        obtain ⟨k, hk⟩ := h3d
        have heq := Nat.div_add_mod' (2 ^ g) (3 ^ (e + 1))
        rw [hg_mod, hk] at heq
        have heq' : 3 * (k * (2 ^ g / (3 * k))) + 1 = 2 ^ g := by
          calc 3 * (k * (2 ^ g / (3 * k))) + 1 = 2 ^ g / (3 * k) * (3 * k) + 1 := by ac_rfl
          _ = 2 ^ g := heq
        omega
      have h2m := two_pow_odd_mod3 hodd
      omega
    obtain ⟨m, hm_eq⟩ : 2 ∣ g := Nat.dvd_of_mod_eq_zero hg_even
    rw [hm_eq] at hg_mod hg_dvd_r hg_dvd_d
    have hm_dvd : m ∣ 3 ^ e := by
      obtain ⟨k, hk⟩ := hg_dvd_r
      exact ⟨k, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by rw [hk]; ac_rfl)⟩
    have hm_pos : 0 < m := by
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos d0)
      rw [hm_eq] at hg_pos
      omega
    have hm_val : m = 3 ^ e := by
      by_contra hne
      have hm_le : m ≤ 3 ^ e := Nat.le_of_dvd (Nat.pow_pos (by decide)) hm_dvd
      have hm_lt : m < 3 ^ e := lt_of_le_of_ne hm_le hne
      obtain ⟨q, hq⟩ := hm_dvd
      have hq1 : q ≠ 1 := by intro rfl; omega
      have hq3 : q % 3 = 0 := by
        by_contra hqnz
        exact hq1 (pow3_dvd_eq_one_of_not_dvd ⟨m, by rw [hq, Nat.mul_comm]⟩ hqnz)
      obtain ⟨q', hq'⟩ : 3 ∣ q := Nat.dvd_of_mod_eq_zero hq3
      have he_pos : 1 ≤ e := by
        cases e with
        | zero => simp only [Nat.pow_zero] at hm_lt; omega
        | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
      have hm_prev : m ∣ 3 ^ (e - 1) := by
        refine ⟨q', ?_⟩
        have hpow : 3 * 3 ^ (e - 1) = 3 * (m * q') := by
          calc 3 * 3 ^ (e - 1) = 3 ^ ((e - 1) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          _ = 3 ^ e := by rw [Nat.sub_add_cancel he_pos]
          _ = m * (3 * q') := by rw [hq, hq']
          _ = 3 * (m * q') := by ac_rfl
        exact Nat.eq_of_mul_eq_mul_left (by decide) hpow
      obtain ⟨r, hr⟩ := hm_prev
      have hexp : 2 * 3 ^ (e - 1) = (2 * m) * r := by
        calc 2 * 3 ^ (e - 1) = 2 * (m * r) := by rw [hr]
        _ = (2 * m) * r := by ac_rfl
      have hpow_prev : 2 ^ (2 * 3 ^ (e - 1)) % 3 ^ (e + 1) = 1 := by
        rw [hexp, Nat.pow_mul, Nat.pow_mod, hg_mod, Nat.one_pow, Nat.mod_eq_of_lt h3pos]
      obtain ⟨c, hc3, hc_eq⟩ := two_pow_lift_mod3 (e - 1)
      have hsub : (e - 1) + 1 = e := Nat.sub_add_cancel he_pos
      rw [hsub] at hc_eq
      rw [hc_eq] at hpow_prev
      have hc_dvd : 3 ^ (e + 1) ∣ 3 ^ e * c := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have : (1 + 3 ^ e * c) % 3 ^ (e + 1) = 1 := hpow_prev
        have hrem : (1 + 3 ^ e * c) = (1 + 3 ^ e * c) / 3 ^ (e + 1) * 3 ^ (e + 1) + 1 := by
          conv_lhs => rw [← Nat.div_add_mod' (1 + 3 ^ e * c) (3 ^ (e + 1)), this]
        have heq_mul : 3 ^ e * c = ((1 + 3 ^ e * c) / 3 ^ (e + 1)) * 3 ^ (e + 1) := by omega
        rw [heq_mul, Nat.mul_mod_left]
      obtain ⟨t, ht⟩ := hc_dvd
      have h3e_pos : 0 < 3 ^ e := Nat.pow_pos (by decide)
      have hc_3 : c = 3 * t := by
        have hmul : 3 ^ e * c = 3 ^ e * (3 * t) := by
          calc 3 ^ e * c = 3 ^ (e + 1) * t := ht
          _ = (3 ^ e * 3) * t := by rw [Nat.pow_succ]
          _ = 3 ^ e * (3 * t) := by ac_rfl
        exact Nat.eq_of_mul_eq_mul_left h3e_pos hmul
      omega
    rw [hm_val] at hg_dvd_d
    exact hg_dvd_d

/-- Serret irreducible trinomial over `𝔽₂`: `X^(2·3^e) + X^(3^e) + 1`. -/
def serretPoly (e : Nat) : Nat :=
  (1 <<< (2 * 3 ^ e)) ^^^ (1 <<< (3 ^ e)) ^^^ 1

theorem serretPoly_deg (e : Nat) : bitLen (serretPoly e) = 2 * 3 ^ e + 1 := by
  have hk : 0 < 3 ^ e := Nat.pow_pos (by decide)
  have h1 : bitLen (1 : Nat) = 1 := by rw [bitLen_div_two (by decide)]; simp
  have hb1 : bitLen ((1 <<< (3 ^ e)) ^^^ 1) = 3 ^ e + 1 := by
    have hlt : bitLen 1 < bitLen (1 <<< (3 ^ e)) := by
      rw [bitLen_shiftLeft (by decide), h1]; omega
    rw [bitLen_xor_eq_left hlt, bitLen_shiftLeft (by decide), h1]
    omega
  have hb2 : bitLen ((1 <<< (3 ^ e)) ^^^ 1) < bitLen (1 <<< (2 * 3 ^ e)) := by
    rw [hb1, bitLen_shiftLeft (by decide), h1]
    omega
  rw [serretPoly, Nat.xor_assoc, bitLen_xor_eq_left hb2, bitLen_shiftLeft (by decide), h1]
  omega

theorem serretPoly_pos (e : Nat) : 0 < serretPoly e := by
  rw [← bitLen_pos_iff, serretPoly_deg]
  omega

theorem serretPoly_mod_two (e : Nat) : serretPoly e % 2 = 1 := by
  have hk : 1 ≤ 3 ^ e := Nat.one_le_pow e 3 (by decide)
  have ha : (1 <<< (2 * 3 ^ e)).testBit 0 = false := by
    rw [Nat.testBit_shiftLeft]
    have hge : ¬ (0 ≥ 2 * 3 ^ e) := by omega
    simp [hge]
  have hb : (1 <<< (3 ^ e)).testBit 0 = false := by
    rw [Nat.testBit_shiftLeft]
    have hge : ¬ (0 ≥ 3 ^ e) := by omega
    simp [hge]
  have ht : (serretPoly e).testBit 0 = true := by
    dsimp only [serretPoly]
    rw [Nat.testBit_xor, Nat.testBit_xor, ha, hb]
    decide
  simpa [Nat.testBit_zero] using ht

/-- Modular exponentiation `a ^ k mod m` in `𝔽₂[X]`. -/
def f2PowMod (m a : Nat) : Nat → Nat
  | 0 => f2Mod 1 m
  | k + 1 => f2Mod (f2Mul a (f2PowMod m a k)) m

theorem f2PowMod_lt (m a k : Nat) (hm : 0 < m) : bitLen (f2PowMod m a k) < bitLen m := by
  cases k with
  | zero => exact f2Mod_lt hm
  | succ k => exact f2Mod_lt hm

theorem f2Mod_f2PowMod (m a k : Nat) (hm : 0 < m) : f2Mod (f2PowMod m a k) m = f2PowMod m a k :=
  f2Mod_eq_self (f2PowMod_lt m a k hm)

theorem f2PowMod_add (m a x y : Nat) (hm : 0 < m) :
    f2PowMod m a (x + y) = f2Mod (f2Mul (f2PowMod m a x) (f2PowMod m a y)) m := by
  induction x with
  | zero =>
    simp only [Nat.zero_add, f2PowMod]
    rw [← f2Mod_f2Mul_left 1 _ m hm, f2Mul_one_left, f2Mod_f2PowMod m a y hm]
  | succ x ih =>
    rw [Nat.succ_add, f2PowMod, ih, f2Mod_f2Mul_right a _ m hm]
    calc
      f2Mod (f2Mul a (f2Mul (f2PowMod m a x) (f2PowMod m a y))) m
        = f2Mod (f2Mul (f2Mul a (f2PowMod m a x)) (f2PowMod m a y)) m := by
            rw [f2Mul_assoc]
      _ = f2Mod (f2Mul (f2Mod (f2Mul a (f2PowMod m a x)) m) (f2PowMod m a y)) m := by
            rw [← f2Mod_f2Mul_left _ _ m hm]
      _ = f2Mod (f2Mul (f2PowMod m a (x + 1)) (f2PowMod m a y)) m := rfl

theorem f2PowMod_mul (m a x y : Nat) (hm : 0 < m) :
    f2PowMod m a (x * y) = f2PowMod m (f2PowMod m a x) y := by
  induction y with
  | zero => simp [f2PowMod]
  | succ y ih =>
    rw [Nat.mul_succ, f2PowMod_add m a (x * y) x hm, ih, f2PowMod, f2Mul_comm (f2PowMod m a x)]

theorem f2PowMod_gcd (m a x y : Nat) (hm : 2 ≤ m)
    (hx : f2PowMod m a x = 1) (hy : f2PowMod m a y = 1) :
    f2PowMod m a (Nat.gcd x y) = 1 := by
  have hm0 : 0 < m := by omega
  have h1mod : f2Mod 1 m = 1 := by
    refine f2Mod_eq_self ?_
    have h1 : bitLen 1 = 1 := by rw [bitLen_div_two (by decide)]; simp
    have hm1 : 2 ≤ bitLen m := (pow_le_iff_bitLen hm0).mpr hm
    omega
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    cases y with
    | zero => simpa using hx
    | succ k =>
      set y := k + 1
      have hmod_lt : x % y < y := Nat.mod_lt x (Nat.succ_pos k)
      have hrem : f2PowMod m a (x % y) = 1 := by
        have hdecomp : x = (x / y) * y + (x % y) := (Nat.div_add_mod' x y).symm
        have hx' := hx
        conv_lhs at hx' => rw [hdecomp, f2PowMod_add m a ((x / y) * y) (x % y) hm0,
          Nat.mul_comm (x / y) y, f2PowMod_mul m a y (x / y) hm0, hy]
        have hone : ∀ t, f2PowMod m 1 t = 1 := fun t => by
          induction t with
          | zero => exact h1mod
          | succ t ih' => rw [f2PowMod, ih', f2Mul_one_left, h1mod]
        rw [hone, f2Mul_one_left, f2Mod_f2PowMod m a (x % y) hm0] at hx'
        exact hx'
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      exact ih (x % y) hmod_lt (x := y) hy hrem

/-- Modular product over a list in `𝔽₂[X] / (m)`. -/
def listF2Prod (m : Nat) : List Nat → Nat
  | [] => f2Mod 1 m
  | x :: xs => f2Mod (f2Mul x (listF2Prod m xs)) m

theorem listF2Prod_lt (m : Nat) (xs : List Nat) (hm : 0 < m) :
    bitLen (listF2Prod m xs) < bitLen m := by
  cases xs with
  | nil => exact f2Mod_lt hm
  | cons _ _ => exact f2Mod_lt hm

theorem f2Mod_listF2Prod (m : Nat) (xs : List Nat) (hm : 0 < m) :
    f2Mod (listF2Prod m xs) m = listF2Prod m xs :=
  f2Mod_eq_self (listF2Prod_lt m xs hm)

theorem listF2Prod_map_const_mul (m c : Nat) (xs : List Nat) (hm : 0 < m) :
    listF2Prod m (xs.map fun x => f2Mod (f2Mul c x) m) =
      f2Mod (f2Mul (f2PowMod m c xs.length) (listF2Prod m xs)) m := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.length_nil, f2PowMod, listF2Prod]
    rw [← f2Mod_f2Mul_left 1 _ m hm, f2Mul_one_left, f2Mod_f2Mod 1 m hm]
  | cons x xs ih =>
    simp only [List.map_cons, List.length_cons, listF2Prod, f2PowMod]
    rw [ih, f2Mod_f2Mul_right _ _ m hm, ← f2Mod_f2Mul_left (f2Mul c x) _ m hm]
    calc
      f2Mod (f2Mul (f2Mul c x) (f2Mul (f2PowMod m c xs.length) (listF2Prod m xs))) m
        = f2Mod (f2Mul (f2Mul c (f2PowMod m c xs.length)) (f2Mul x (listF2Prod m xs))) m := by
            congr 1
            rw [f2Mul_assoc, f2Mul_comm x _, f2Mul_assoc, ← f2Mul_assoc c _ (f2Mul (listF2Prod m xs) x),
              f2Mul_comm (listF2Prod m xs) x]
      _ = f2Mod (f2Mul (f2Mod (f2Mul c (f2PowMod m c xs.length)) m)
            (f2Mod (f2Mul x (listF2Prod m xs)) m)) m := by
          rw [f2Mod_f2Mul_left _ _ m hm, f2Mod_f2Mul_right _ _ m hm]

theorem listF2Prod_perm (m : Nat) (hm : 0 < m) :
    ∀ {xs ys : List Nat}, xs.Perm ys → listF2Prod m xs = listF2Prod m ys := by
  intro xs ys h
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [listF2Prod, ih]
  | swap x y l =>
    simp only [listF2Prod]
    rw [f2Mod_f2Mul_right _ _ m hm, f2Mod_f2Mul_right _ _ m hm, ← f2Mul_assoc, f2Mul_comm y x,
      f2Mul_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem list_nodup_perm_of_subset {α : Type} [DecidableEq α] {xs ys : List α}
    (hnd_x : xs.Nodup) (hnd_y : ys.Nodup) (hlen : xs.length = ys.length)
    (hsub : ∀ x ∈ xs, x ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact List.Perm.nil
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    have hx_mem : x ∈ ys := hsub x (by simp)
    have hnd_x' : xs.Nodup := (List.nodup_cons.mp hnd_x).2
    have hx_notin : x ∉ xs := (List.nodup_cons.mp hnd_x).1
    have hnd_y' : (ys.erase x).Nodup := hnd_y.erase x
    have hlen' : xs.length = (ys.erase x).length := by
      have hy_len := List.length_erase_of_mem hx_mem
      simp only [List.length_cons] at hlen
      omega
    have hsub' : ∀ z ∈ xs, z ∈ ys.erase x := fun z hz => by
      have hzx : z ≠ x := fun h => hx_notin (h ▸ hz)
      exact List.mem_erase_of_ne hzx |>.mpr (hsub z (by simp [hz]))
    have ihp := ih hnd_x' hnd_y' hlen' hsub'
    exact (List.Perm.cons x ihp).trans (List.perm_cons_erase hx_mem).symm

private theorem serretPoly_cubic_identity (e : Nat) :
    f2Mul (serretPoly e) ((1 <<< (3 ^ e)) ^^^ 1) = (1 <<< (3 * 3 ^ e)) ^^^ 1 := by
  set k := 3 ^ e
  have hsq : f2Mul (1 <<< k) (1 <<< k) = 1 <<< (2 * k) := by
    rw [f2Mul_shiftLeft, f2Mul_comm, f2Mul_shiftLeft, f2Mul_one_left]
    simp only [Nat.shiftLeft_eq, Nat.one_mul, ← Nat.pow_add]
    congr 2; omega
  have hcb : f2Mul (1 <<< (2 * k)) (1 <<< k) = 1 <<< (3 * k) := by
    rw [f2Mul_shiftLeft, f2Mul_comm, f2Mul_shiftLeft, f2Mul_one_left]
    simp only [Nat.shiftLeft_eq, Nat.one_mul, ← Nat.pow_add]
    congr 2; omega
  dsimp only [serretPoly]
  change f2Mul ((1 <<< (2 * k)) ^^^ (1 <<< k) ^^^ 1) ((1 <<< k) ^^^ 1) = (1 <<< (3 * k)) ^^^ 1
  rw [f2Mul_xor_right, f2Mul_xor_left, f2Mul_xor_left, f2Mul_one_right, f2Mul_one_left,
    hsq, hcb]
  calc
    (1 <<< (3 * k) ^^^ 1 <<< (2 * k) ^^^ 1 <<< k) ^^^ (1 <<< (2 * k) ^^^ 1 <<< k ^^^ 1)
      = 1 <<< (3 * k) ^^^ ((1 <<< (2 * k) ^^^ 1 <<< (2 * k)) ^^^ (1 <<< k ^^^ 1 <<< k)) ^^^ 1 := by
        ac_rfl
    _ = 1 <<< (3 * k) ^^^ 1 := by simp [Nat.xor_self]

private theorem f2PowMod_two_eq (m k : Nat) (hm : 0 < m) :
    f2PowMod m 2 k = f2Mod (1 <<< k) m := by
  induction k with
  | zero => simp [f2PowMod]
  | succ k ih =>
    rw [f2PowMod, ih, f2Mul_comm 2 (f2Mod (1 <<< k) m), ← f2Mod_f2Mul_left (1 <<< k) 2 m hm]
    congr 1
    rw [f2Mul_comm, show (2 : Nat) = 1 <<< 1 by rfl, f2Mul_shiftLeft, f2Mul_one_left]
    simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]

private theorem f2Mod_dvd_trans {a b c : Nat} (hb : 0 < b) (hc : 0 < c)
    (hab : f2Mod a b = 0) (hbc : f2Mod b c = 0) : f2Mod a c = 0 := by
  obtain ⟨q₁, hq₁⟩ := (f2Mod_eq_zero_iff_exists hb).mp hab
  obtain ⟨q₂, hq₂⟩ := (f2Mod_eq_zero_iff_exists hc).mp hbc
  exact (f2Mod_eq_zero_iff_exists hc).mpr ⟨f2Mul q₁ q₂, by rw [hq₁, hq₂, f2Mul_assoc]⟩

private theorem bitLen_one_eq : bitLen (1 : Nat) = 1 := by
  rw [bitLen_div_two (by decide)]; simp

theorem serretPoly_no_proper_factor (e : Nat) :
    ∀ d : Nat, 2 ≤ d → bitLen d < bitLen (serretPoly e) → f2Mod (serretPoly e) d ≠ 0 := by
  intro d₀
  induction d₀ using Nat.strong_induction_on with
  | h G ih =>
    intro hG_ge hG_lt hG_dvd
    set M := serretPoly e
    have hG_pos : 0 < G := by omega
    have hM_pos : 0 < M := serretPoly_pos e
    by_cases hcomp :
        (List.range G).any (fun d' => decide (2 ≤ d' ∧ bitLen d' < bitLen G ∧ f2Mod G d' = 0)) = true
    · rw [List.any_eq_true] at hcomp
      obtain ⟨d', hd'_mem, hd'_pred⟩ := hcomp
      simp only [decide_eq_true_eq] at hd'_pred
      have hd'_lt_G : d' < G := List.mem_range.mp hd'_mem
      have hd'_pos : 0 < d' := by omega
      have hG_lt_M : bitLen G < bitLen (serretPoly e) := hG_lt
      exact ih d' hd'_lt_G hd'_pred.1 (Nat.lt_trans hd'_pred.2.1 hG_lt_M)
        (f2Mod_dvd_trans hG_pos hd'_pos hG_dvd hd'_pred.2.2)
    · have hno : ∀ d' : Nat, 2 ≤ d' → bitLen d' < bitLen G → f2Mod G d' ≠ 0 := by
        intro d' hd'_ge hd'_lt hdiv
        have hd'_mem : d' ∈ List.range G := List.mem_range.mpr (lt_of_bitLen_lt hd'_lt)
        have htrue : (List.range G).any
            (fun d'' => decide (2 ≤ d'' ∧ bitLen d'' < bitLen G ∧ f2Mod G d'' = 0)) = true :=
          List.any_eq_true.mpr ⟨d', hd'_mem, by simp [hd'_ge, hd'_lt, hdiv]⟩
        exact hcomp htrue
      have hG_mod2 : G % 2 = 1 := by
        obtain ⟨q, hq⟩ := (f2Mod_eq_zero_iff_exists hG_pos).mp hG_dvd
        have hM2 : M % 2 = 1 := serretPoly_mod_two e
        by_contra hne
        have hGeven : G % 2 = 0 := by omega
        have hqpos : 0 < q := by
          cases q with
          | zero => simp at hq; omega
          | succ k => exact Nat.succ_pos k
        have hqG2 : (f2Mul q G) % 2 = 0 := by
          rw [f2Mul_comm, f2Mul_succ G q hG_pos, hGeven]
          simp [Nat.shiftLeft_eq]
        rw [← hq] at hqG2
        omega
      have hG_not2 : f2Mod 2 G ≠ 0 := by
        have h2lt : bitLen (2 : Nat) < bitLen G ∨ bitLen G ≤ bitLen (2 : Nat) := lt_or_ge _ _
        rcases h2lt with hlt | hle
        · rw [f2Mod_eq_self hlt]; omega
        · have hbl2 : bitLen (2 : Nat) = 2 := by
            rw [bitLen_div_two (by decide), bitLen_div_two (by decide)]; simp
          have hG2 : bitLen G = 2 := by
            have := (pow_le_iff_bitLen (k := 1) hG_pos).mpr (by simpa using hG_ge)
            omega
          have hG_lt4 : G < 4 := by simpa [hG2] using lt_two_pow_bitLen G
          have hG3 : G = 3 := by omega
          subst hG3
          intro hz
          obtain ⟨q, hq⟩ := (f2Mod_eq_zero_iff_exists (by decide : 0 < 3)).mp hz
          have hq0 : q = 0 ∨ 0 < q := Nat.eq_zero_or_pos q
          rcases hq0 with rfl | hqpos
          · simp at hq
          · have hblq := bitLen_f2Mul hqpos (by decide : 0 < 3)
            rw [← hq, hbl2] at hblq
            have hq1 : bitLen q = 1 := by have := bitLen_pos_iff.mpr hqpos; omega
            have hqlt : q < 2 := by simpa [hq1] using lt_two_pow_bitLen q
            have hq_eq : q = 1 := by omega
            subst hq_eq
            simp at hq
      set d := bitLen G - 1
      have hd_pos : 1 ≤ d := by
        have := (pow_le_iff_bitLen (k := 1) hG_pos).mpr (by simpa using hG_ge)
        omega
      have hd_lt : d < 2 * 3 ^ e := by
        have hdeg := serretPoly_deg e
        dsimp only [M] at hG_lt
        omega
      have hG_bl : bitLen G = d + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ bitLen G)).symm
      set R := (List.range (2 ^ d - 1)).map (· + 1)
      have hR_nodup : R.Nodup :=
        List.Nodup.map (fun _ _ h => by omega) List.nodup_range
      have hR_mem : ∀ x, x ∈ R ↔ 1 ≤ x ∧ x < 2 ^ d := fun x => by
        simp only [R, List.mem_map, List.mem_range]
        constructor
        · rintro ⟨a, ha, rfl⟩; omega
        · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
      have hstep_mem : ∀ x ∈ R, f2Mod (f2Mul 2 x) G ∈ R := fun x hx => by
        obtain ⟨hx1, hx2⟩ := (hR_mem x).mp hx
        have hblx : bitLen x < bitLen G := by
          have := bitLen_le_of_lt_pow hx2
          omega
        have hxmod : f2Mod x G = x := f2Mod_eq_self hblx
        have hnz : f2Mod (f2Mul 2 x) G ≠ 0 := by
          intro hz
          rcases f2_euclid_of_no_proper_factor hG_ge hno hz with h2 | hx0
          · exact hG_not2 h2
          · rw [hxmod] at hx0; omega
        have hlt : f2Mod (f2Mul 2 x) G < 2 ^ d := by
          have := f2Mod_lt (a := f2Mul 2 x) hG_pos
          rw [hG_bl] at this
          exact Nat.lt_of_lt_of_le (lt_two_pow_bitLen _) (Nat.pow_le_pow_right (by decide) (by omega))
        exact (hR_mem _).mpr ⟨Nat.pos_of_ne_zero hnz, hlt⟩
      have hstep_inj : ∀ x ∈ R, ∀ y ∈ R,
          f2Mod (f2Mul 2 x) G = f2Mod (f2Mul 2 y) G → x = y := fun x hx y hy heq => by
        obtain ⟨_, hx2⟩ := (hR_mem x).mp hx
        obtain ⟨_, hy2⟩ := (hR_mem y).mp hy
        have hxor_z : f2Mod (f2Mul 2 (x ^^^ y)) G = 0 := by
          rw [f2Mul_xor_right, f2Mod_xor _ _ G hG_pos, heq, Nat.xor_self]
        rcases f2_euclid_of_no_proper_factor hG_ge hno hxor_z with h2 | hxy
        · exact absurd h2 hG_not2
        · have hblxy : bitLen (x ^^^ y) < bitLen G := by
            have := bitLen_le_of_lt_pow (Nat.xor_lt_two_pow hx2 hy2)
            omega
          rw [f2Mod_eq_self hblxy] at hxy
          exact xor_eq_cancel_right (by simpa [Nat.xor_self] using hxy : x ^^^ y = y ^^^ y)
      set R' := R.map fun x => f2Mod (f2Mul 2 x) G
      have hR'_nd : R'.Nodup :=
        List.Nodup.map_on (fun x hx y hy heq => hstep_inj x hx y hy heq) hR_nodup
      have hperm : R'.Perm R :=
        list_nodup_perm_of_subset hR'_nd hR_nodup (by simp [R']) fun z hz => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
          exact hstep_mem x hx
      have hprod_eq : listF2Prod G R =
          f2Mod (f2Mul (f2PowMod G 2 (2 ^ d - 1)) (listF2Prod G R)) G := by
        calc
          listF2Prod G R = listF2Prod G R' := (listF2Prod_perm G hG_pos hperm).symm
          _ = f2Mod (f2Mul (f2PowMod G 2 R.length) (listF2Prod G R)) G :=
            listF2Prod_map_const_mul G 2 R hG_pos
          _ = f2Mod (f2Mul (f2PowMod G 2 (2 ^ d - 1)) (listF2Prod G R)) G := by
            simp [R]
      have hprod_nz : f2Mod (listF2Prod G R) G ≠ 0 := by
        rw [f2Mod_listF2Prod G R hG_pos]
        have hforall : ∀ xs : List Nat, (∀ x ∈ xs, 1 ≤ x ∧ x < 2 ^ d) → listF2Prod G xs ≠ 0 := by
          intro xs hxs
          induction xs with
          | nil =>
            simp only [listF2Prod]
            have h1mod : f2Mod 1 G = 1 := f2Mod_eq_self (by rw [bitLen_one_eq]; omega)
            rw [h1mod]
            decide
          | cons a xs ih =>
            have ha := hxs a (by simp)
            have hxs' := ih fun z hz => hxs z (by simp [hz])
            intro hz
            change f2Mod (f2Mul a (listF2Prod G xs)) G = 0 at hz
            rcases f2_euclid_of_no_proper_factor hG_ge hno hz with ha0 | htail0
            · have hbla : bitLen a < bitLen G := by
                have := bitLen_le_of_lt_pow ha.2; omega
              rw [f2Mod_eq_self hbla] at ha0; omega
            · rw [f2Mod_listF2Prod G xs hG_pos] at htail0
              exact hxs' htail0
        exact hforall R fun x hx => (hR_mem x).mp hx
      have hfermat : f2PowMod G 2 (2 ^ d - 1) = 1 := by
        have h1mod : f2Mod 1 G = 1 := f2Mod_eq_self (by rw [bitLen_one_eq]; omega)
        have hdiff_zero : f2Mod (f2Mul (f2PowMod G 2 (2 ^ d - 1) ^^^ 1) (listF2Prod G R)) G = 0 := by
          rw [f2Mul_xor_left, f2Mod_xor _ _ G hG_pos, ← hprod_eq, f2Mul_one_left,
            f2Mod_listF2Prod G R hG_pos, Nat.xor_self]
        rcases f2_euclid_of_no_proper_factor hG_ge hno hdiff_zero with hp | hpr
        · have hblp : bitLen (f2PowMod G 2 (2 ^ d - 1) ^^^ 1) < bitLen G := by
            have hp_lt := f2PowMod_lt G 2 (2 ^ d - 1) hG_pos
            have h1 := bitLen_one_eq
            have := bitLen_xor_lt (a := f2PowMod G 2 (2 ^ d - 1)) (b := 1) (k := bitLen G - 1)
              (by omega) (by omega)
            omega
          rw [f2Mod_eq_self hblp] at hp
          exact xor_eq_cancel_right (by simpa [Nat.xor_self] using hp :
            f2PowMod G 2 (2 ^ d - 1) ^^^ 1 = 1 ^^^ 1)
        · exact absurd hpr hprod_nz
      have h1mod : f2Mod 1 G = 1 := f2Mod_eq_self (by rw [bitLen_one_eq]; omega)
      have hpow_3 : f2PowMod G 2 (3 ^ (e + 1)) = 1 := by
        have hexp : 3 ^ (e + 1) = 3 * 3 ^ e := by rw [Nat.pow_succ]; omega
        rw [hexp, f2PowMod_two_eq G (3 * 3 ^ e) hG_pos]
        have hid := serretPoly_cubic_identity e
        have hmod_prod : f2Mod ((1 <<< (3 * 3 ^ e)) ^^^ 1) G = 0 := by
          rw [← hid]
          exact (f2Mod_eq_zero_iff_exists hG_pos).mpr (by
            obtain ⟨q, hq⟩ := (f2Mod_eq_zero_iff_exists hG_pos).mp hG_dvd
            exact ⟨f2Mul ((1 <<< (3 ^ e)) ^^^ 1) q, by
              rw [show serretPoly e = f2Mul q G from hq, f2Mul_assoc, f2Mul_comm G _, ← f2Mul_assoc,
                f2Mul_comm q _]⟩)
        rw [f2Mod_xor _ _ G hG_pos, h1mod] at hmod_prod
        exact xor_eq_cancel_right (by simpa [Nat.xor_self] using hmod_prod :
          f2Mod (1 <<< (3 * 3 ^ e)) G ^^^ 1 = 1 ^^^ 1)
      have hpow_not : f2PowMod G 2 (3 ^ e) ≠ 1 := by
        intro heq
        rw [f2PowMod_two_eq G (3 ^ e) hG_pos] at heq
        have hsub0 : f2Mod ((1 <<< (3 ^ e)) ^^^ 1) G = 0 := by
          rw [f2Mod_xor _ _ G hG_pos, heq, h1mod, Nat.xor_self]
        have hid2 : M = f2Mul (1 <<< (3 ^ e)) ((1 <<< (3 ^ e)) ^^^ 1) ^^^ 1 := by
          rw [f2Mul_xor_right, f2Mul_one_right, f2Mul_shiftLeft, f2Mul_one_left]
          have hsh : (1 <<< (3 ^ e)) <<< (3 ^ e) = 1 <<< (2 * 3 ^ e) := by
            simp only [Nat.shiftLeft_eq, Nat.one_mul, ← Nat.pow_add]
            congr 1; omega
          rw [hsh]
          rfl
        have hM1 : f2Mod M G = 1 := by
          have h0mod : f2Mod 0 G = 0 := f2Mod_eq_self (by simp [bitLen_pos_iff.mpr hG_pos])
          rw [hid2, f2Mod_xor _ _ G hG_pos, f2Mod_f2Mul _ _ G hG_pos, hsub0,
            f2Mul_zero_right, h0mod, Nat.zero_xor, h1mod]
        rw [hG_dvd] at hM1
        omega
      have hgcd_pow : f2PowMod G 2 (Nat.gcd (3 ^ (e + 1)) (2 ^ d - 1)) = 1 :=
        f2PowMod_gcd G 2 (3 ^ (e + 1)) (2 ^ d - 1) hG_ge hpow_3 hfermat
      have hgcd_eq : Nat.gcd (3 ^ (e + 1)) (2 ^ d - 1) = 3 ^ (e + 1) := by
        set g := Nat.gcd (3 ^ (e + 1)) (2 ^ d - 1)
        have hg_dvd : g ∣ 3 ^ (e + 1) := Nat.gcd_dvd_left _ _
        by_contra hne
        have hg_le : g ≤ 3 ^ (e + 1) := Nat.le_of_dvd (Nat.pow_pos (by decide)) hg_dvd
        have hg_lt : g < 3 ^ (e + 1) := lt_of_le_of_ne hg_le hne
        obtain ⟨q, hq⟩ := hg_dvd
        have hq1 : q ≠ 1 := by intro rfl; omega
        have hq3 : q % 3 = 0 := by
          by_contra hnz
          exact hq1 (pow3_dvd_eq_one_of_not_dvd ⟨g, by rw [hq, Nat.mul_comm]⟩ hnz)
        obtain ⟨q', rfl⟩ : 3 ∣ q := Nat.dvd_of_mod_eq_zero hq3
        have hg_prev : g ∣ 3 ^ e := ⟨q', by
          have hpow : 3 * 3 ^ e = 3 * (g * q') := by
            calc 3 * 3 ^ e = 3 ^ e * 3 := Nat.mul_comm _ _
            _ = 3 ^ (e + 1) := (Nat.pow_succ 3 e).symm
            _ = g * (3 * q') := hq
            _ = 3 * (g * q') := by ac_rfl
          exact Nat.eq_of_mul_eq_mul_left (by decide) hpow⟩
        obtain ⟨t, ht⟩ := hg_prev
        have hbad : f2PowMod G 2 (3 ^ e) = 1 := by
          rw [ht, f2PowMod_mul G 2 g t hG_pos, hgcd_pow]
          have hone : ∀ k, f2PowMod G 1 k = 1 := fun k => by
            induction k with
            | zero => exact h1mod
            | succ k ihk => rw [f2PowMod, ihk, f2Mul_one_left, h1mod]
          exact hone t
        exact hpow_not hbad
      have h3dvd : 3 ^ (e + 1) ∣ 2 ^ d - 1 := hgcd_eq ▸ Nat.gcd_dvd_right _ _
      have h2dvd : 2 * 3 ^ e ∣ d := order_two_mod_pow3 h3dvd
      have hle : 2 * 3 ^ e ≤ d := Nat.le_of_dvd hd_pos h2dvd
      omega

theorem serretPoly_prime (e : Nat) {A B : Nat}
    (hAB : f2Mod (f2Mul A B) (serretPoly e) = 0) :
    f2Mod A (serretPoly e) = 0 ∨ f2Mod B (serretPoly e) = 0 := by
  have hM_ge : 2 ≤ serretPoly e := by
    have := serretPoly_deg e
    have hpow := two_pow_bitLen_pred_le (serretPoly_pos e)
    have h1 : 1 ≤ 2 * 3 ^ e := by have := Nat.one_le_pow e 3 (by decide); omega
    calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ (bitLen (serretPoly e) - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ serretPoly e := hpow
  exact f2_euclid_of_no_proper_factor hM_ge (serretPoly_no_proper_factor e) hAB

/-- Extension degree `q = 2 * 3^e` of `GF(2^q)`. -/
def serretDeg (e : Nat) : Nat := 2 * 3 ^ e

theorem serretDeg_ge_two (e : Nat) : 2 ≤ serretDeg e := by
  have := Nat.one_le_pow e 3 (by decide)
  dsimp only [serretDeg]; omega

/-- Field multiplication in `GF(2^(2·3^e))`. -/
def gfMul (e a b : Nat) : Nat := f2Mod (f2Mul a b) (serretPoly e)

theorem gfMul_lt (e a b : Nat) : gfMul e a b < 2 ^ serretDeg e := by
  have hbl := f2Mod_lt (a := f2Mul a b) (serretPoly_pos e)
  rw [serretPoly_deg e] at hbl
  dsimp only [gfMul]
  exact Nat.lt_of_lt_of_le (lt_two_pow_bitLen _)
    (Nat.pow_le_pow_right (by decide) (by dsimp only [serretDeg]; omega))

theorem gfMul_comm (e a b : Nat) : gfMul e a b = gfMul e b a := by
  simp only [gfMul, f2Mul_comm]

theorem gfMul_assoc (e a b c : Nat) : gfMul e (gfMul e a b) c = gfMul e a (gfMul e b c) := by
  simp only [gfMul]
  rw [← f2Mod_f2Mul_left (f2Mul a b) c (serretPoly e) (serretPoly_pos e), f2Mul_assoc,
    f2Mod_f2Mul_right a (f2Mul b c) (serretPoly e) (serretPoly_pos e)]

theorem gfMul_xor_left (e a₁ a₂ b : Nat) : gfMul e (a₁ ^^^ a₂) b = gfMul e a₁ b ^^^ gfMul e a₂ b := by
  simp only [gfMul, f2Mul_xor_left, f2Mod_xor _ _ _ (serretPoly_pos e)]

theorem gfMul_xor_right (e a b₁ b₂ : Nat) : gfMul e a (b₁ ^^^ b₂) = gfMul e a b₁ ^^^ gfMul e a b₂ := by
  simp only [gfMul, f2Mul_xor_right, f2Mod_xor _ _ _ (serretPoly_pos e)]

@[simp] theorem gfMul_zero_left (e b : Nat) : gfMul e 0 b = 0 := by
  simp only [gfMul, f2Mul_zero_left]
  exact f2Mod_eq_self (by simp [bitLen_pos_iff.mpr (serretPoly_pos e)])

@[simp] theorem gfMul_zero_right (e a : Nat) : gfMul e a 0 = 0 := by
  simp only [gfMul, f2Mul_zero_right]
  exact f2Mod_eq_self (by simp [bitLen_pos_iff.mpr (serretPoly_pos e)])

theorem gfMul_one_left (e b : Nat) (hb : b < 2 ^ serretDeg e) : gfMul e 1 b = b := by
  simp only [gfMul, f2Mul_one_left]
  refine f2Mod_eq_self ?_
  have := bitLen_le_of_lt_pow hb
  rw [serretPoly_deg e]
  dsimp only [serretDeg] at this
  omega

theorem gfMul_one_right (e a : Nat) (ha : a < 2 ^ serretDeg e) : gfMul e a 1 = a := by
  rw [gfMul_comm, gfMul_one_left e a ha]

theorem gfMul_eq_zero_iff (e : Nat) {a b : Nat}
    (ha : a < 2 ^ serretDeg e) (hb : b < 2 ^ serretDeg e) :
    gfMul e a b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    rcases serretPoly_prime e h with ha0 | hb0
    · have hbla : bitLen a < bitLen (serretPoly e) := by
        have := bitLen_le_of_lt_pow ha; rw [serretPoly_deg e]; dsimp only [serretDeg] at this; omega
      rw [f2Mod_eq_self hbla] at ha0
      exact Or.inl ha0
    · have hblb : bitLen b < bitLen (serretPoly e) := by
        have := bitLen_le_of_lt_pow hb; rw [serretPoly_deg e]; dsimp only [serretDeg] at this; omega
      rw [f2Mod_eq_self hblb] at hb0
      exact Or.inr hb0
  · rintro (rfl | rfl) <;> simp

/-- Reduce an integer into `GF(2^(2·3^e))`. -/
def gfReduce (e a : Nat) : Nat := f2Mod a (serretPoly e)

theorem gfReduce_lt (e a : Nat) : gfReduce e a < 2 ^ serretDeg e := by
  have hbl := f2Mod_lt (a := a) (serretPoly_pos e)
  rw [serretPoly_deg e] at hbl
  dsimp only [gfReduce]
  exact Nat.lt_of_lt_of_le (lt_two_pow_bitLen _)
    (Nat.pow_le_pow_right (by decide) (by dsimp only [serretDeg]; omega))

theorem gfReduce_of_lt (e a : Nat) (ha : a < 2 ^ serretDeg e) : gfReduce e a = a := by
  refine f2Mod_eq_self ?_
  have := bitLen_le_of_lt_pow ha
  rw [serretPoly_deg e]; dsimp only [serretDeg] at this; omega

/-- Evaluate univariate polynomial `cs` (constant term first) over `GF(2^(2·3^e))`. -/
def evalGFPoly (e : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | c :: cs, x => gfReduce e c ^^^ gfMul e x (evalGFPoly e cs x)

theorem evalGFPoly_lt (e : Nat) (cs : List Nat) (x : Nat) :
    evalGFPoly e cs x < 2 ^ serretDeg e := by
  cases cs with
  | nil => simp [evalGFPoly]
  | cons c cs =>
    exact Nat.xor_lt_two_pow (gfReduce_lt e c) (gfMul_lt e x _)

def gfPolyXor : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x ^^^ y) :: gfPolyXor xs ys

theorem gfPolyXor_length (xs ys : List Nat) :
    (gfPolyXor xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [gfPolyXor]
  | cons x xs ih =>
    cases ys with
    | nil => simp [gfPolyXor]
    | cons y ys => simp [gfPolyXor, ih]

private theorem getD_cons_succ (x : Nat) (xs : List Nat) (i : Nat) :
    (x :: xs).getD (i + 1) 0 = xs.getD i 0 := by
  simp [List.getD_eq_getElem?_getD]

theorem gfPolyXor_getD (xs ys : List Nat) (i : Nat) :
    (gfPolyXor xs ys).getD i 0 = xs.getD i 0 ^^^ ys.getD i 0 := by
  induction xs generalizing ys i with
  | nil => cases ys <;> simp [gfPolyXor]
  | cons x xs ih =>
    cases ys with
    | nil => simp [gfPolyXor]
    | cons y ys =>
      cases i with
      | zero => simp [gfPolyXor]
      | succ i =>
        simp only [gfPolyXor, getD_cons_succ]
        exact ih ys i

private theorem gfPolyXor_mem_lt (e : Nat) (u v : List Nat)
    (hu : ∀ a ∈ u, a < 2 ^ serretDeg e) (hv : ∀ b ∈ v, b < 2 ^ serretDeg e) :
    ∀ r ∈ gfPolyXor u v, r < 2 ^ serretDeg e := by
  induction u generalizing v with
  | nil => intro r hr; exact hv r hr
  | cons uu us ihu =>
    intro r hr
    cases v with
    | nil => exact hu r hr
    | cons vv vs =>
      simp only [gfPolyXor, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact Nat.xor_lt_two_pow (hu uu (by simp)) (hv vv (by simp))
      · exact ihu vs (fun z hz => hu z (by simp [hz]))
          (fun z hz => hv z (by simp [hz])) r hr

theorem evalGFPoly_xor (e : Nat) (xs ys : List Nat) (x : Nat) :
    evalGFPoly e (gfPolyXor xs ys) x = evalGFPoly e xs x ^^^ evalGFPoly e ys x := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [gfPolyXor, evalGFPoly]
  | cons a xs ih =>
    cases ys with
    | nil => simp [gfPolyXor, evalGFPoly]
    | cons b ys =>
      simp only [gfPolyXor, evalGFPoly, ih, gfReduce, f2Mod_xor _ _ _ (serretPoly_pos e),
        gfMul_xor_right]
      ac_rfl

def gfPolyScale (e s : Nat) (cs : List Nat) : List Nat :=
  cs.map (gfMul e s)

@[simp] theorem gfPolyScale_length (e s : Nat) (cs : List Nat) :
    (gfPolyScale e s cs).length = cs.length := by
  simp [gfPolyScale]

theorem gfPolyScale_getD (e s : Nat) (cs : List Nat) (i : Nat) :
    (gfPolyScale e s cs).getD i 0 = if i < cs.length then gfMul e s (cs.getD i 0) else 0 := by
  simp only [gfPolyScale, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : cs[i]? with
  | none =>
    have hge : ¬ i < cs.length := by
      intro hlt; simp [List.getElem?_eq_getElem hlt] at h
    simp [hge]
  | some v =>
    have hlt : i < cs.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
      cases h
    simp [hlt]

theorem evalGFPoly_scale (e s : Nat) (cs : List Nat) (x : Nat) :
    evalGFPoly e (gfPolyScale e s cs) x = gfMul e s (evalGFPoly e cs x) := by
  induction cs with
  | nil => simp [gfPolyScale, evalGFPoly]
  | cons c cs ih =>
    change evalGFPoly e (gfMul e s c :: gfPolyScale e s cs) x =
      gfMul e s (gfReduce e c ^^^ gfMul e x (evalGFPoly e cs x))
    simp only [evalGFPoly]
    rw [ih, gfMul_xor_right]
    dsimp only [gfReduce]
    have hred1 : f2Mod (gfMul e s c) (serretPoly e) = gfMul e s c :=
      gfReduce_of_lt e _ (gfMul_lt e s c)
    have hred2 : gfMul e s (f2Mod c (serretPoly e)) = gfMul e s c := by
      simp only [gfMul]; rw [f2Mod_f2Mul_right _ _ _ (serretPoly_pos e)]
    rw [hred1, hred2, ← gfMul_assoc, gfMul_comm e x s, gfMul_assoc]

/-- Synthetic difference quotient `Q` satisfying `P(x) ^^^ P(x₀) = (x ^^^ x₀) * Q(x)`. -/
def gfDiffQuo (e : Nat) (cs : List Nat) (x₀ : Nat) : List Nat :=
  match cs with
  | [] => []
  | _ :: rest => gfPolyXor rest (gfPolyScale e x₀ (gfDiffQuo e rest x₀))

theorem gfDiffQuo_length (e : Nat) (cs : List Nat) (x₀ : Nat) :
    (gfDiffQuo e cs x₀).length = cs.length - 1 := by
  induction cs with
  | nil => simp [gfDiffQuo]
  | cons c rest ih =>
    rw [gfDiffQuo, gfPolyXor_length, gfPolyScale_length, ih]
    cases rest with
    | nil => simp
    | cons a rest' => simp

theorem gfDiffQuo_eval (e : Nat) (cs : List Nat) (x x₀ : Nat) :
    evalGFPoly e cs x ^^^ evalGFPoly e cs x₀ =
      gfMul e (x ^^^ x₀) (evalGFPoly e (gfDiffQuo e cs x₀) x) := by
  induction cs with
  | nil => simp [gfDiffQuo, evalGFPoly]
  | cons c rest ih =>
    simp only [evalGFPoly, gfDiffQuo, evalGFPoly_xor, evalGFPoly_scale]
    rw [gfMul_xor_right, ← gfMul_assoc, gfMul_comm e (x ^^^ x₀) x₀, gfMul_assoc, ← ih]
    have hc : (gfReduce e c ^^^ gfMul e x (evalGFPoly e rest x)) ^^^
        (gfReduce e c ^^^ gfMul e x₀ (evalGFPoly e rest x₀)) =
        gfMul e x (evalGFPoly e rest x) ^^^ gfMul e x₀ (evalGFPoly e rest x₀) := by
      calc
        (gfReduce e c ^^^ gfMul e x (evalGFPoly e rest x)) ^^^
            (gfReduce e c ^^^ gfMul e x₀ (evalGFPoly e rest x₀))
          = (gfReduce e c ^^^ gfReduce e c) ^^^
              (gfMul e x (evalGFPoly e rest x) ^^^ gfMul e x₀ (evalGFPoly e rest x₀)) := by ac_rfl
        _ = gfMul e x (evalGFPoly e rest x) ^^^ gfMul e x₀ (evalGFPoly e rest x₀) := by
          simp [Nat.xor_self]
    rw [hc, gfMul_xor_left]
    have hcalc : (gfMul e x (evalGFPoly e rest x) ^^^ gfMul e x₀ (evalGFPoly e rest x)) ^^^
        (gfMul e x₀ (evalGFPoly e rest x) ^^^ gfMul e x₀ (evalGFPoly e rest x₀)) =
        gfMul e x (evalGFPoly e rest x) ^^^ gfMul e x₀ (evalGFPoly e rest x₀) := by
      calc
        (gfMul e x (evalGFPoly e rest x) ^^^ gfMul e x₀ (evalGFPoly e rest x)) ^^^
            (gfMul e x₀ (evalGFPoly e rest x) ^^^ gfMul e x₀ (evalGFPoly e rest x₀))
          = gfMul e x (evalGFPoly e rest x) ^^^
              (gfMul e x₀ (evalGFPoly e rest x) ^^^ gfMul e x₀ (evalGFPoly e rest x)) ^^^
              gfMul e x₀ (evalGFPoly e rest x₀) := by ac_rfl
        _ = gfMul e x (evalGFPoly e rest x) ^^^ gfMul e x₀ (evalGFPoly e rest x₀) := by
          simp [Nat.xor_self]
    rw [← gfMul_xor_right] at hcalc
    exact hcalc.symm

private theorem gfDiffQuo_top_spec (e : Nat) (cs : List Nat) (x₀ : Nat) :
    ∀ j : Nat, (∀ k, j < k → cs.getD k 0 = 0) →
      (∀ k, j ≤ k → (gfDiffQuo e cs x₀).getD k 0 = 0) ∧
      (1 ≤ j → (gfDiffQuo e cs x₀).getD (j - 1) 0 = cs.getD j 0) := by
  induction cs with
  | nil =>
    intro j _
    simp [gfDiffQuo]
  | cons c rest ih =>
    intro j hzero
    cases j with
    | zero =>
      have hrest : ∀ k, rest.getD k 0 = 0 := fun k => hzero (k + 1) (by omega)
      have ⟨hz_rest, _⟩ := ih 0 (fun k _ => hrest k)
      refine ⟨fun k _ => ?_, fun h1 => by omega⟩
      simp only [gfDiffQuo, gfPolyXor_getD, gfPolyScale_getD]
      rw [hrest k, Nat.zero_xor]
      split_ifs
      · rw [hz_rest k (Nat.zero_le k), gfMul_zero_right]
      · rfl
    | succ j' =>
      have hrest : ∀ k, j' < k → rest.getD k 0 = 0 := fun k hk => hzero (k + 1) (by omega)
      have ⟨hz_rest, _⟩ := ih j' hrest
      refine ⟨fun k hk => ?_, fun _ => ?_⟩
      · simp only [gfDiffQuo, gfPolyXor_getD, gfPolyScale_getD]
        rw [hrest k (by omega), Nat.zero_xor]
        split_ifs
        · rw [hz_rest k (by omega), gfMul_zero_right]
        · rfl
      · simp only [Nat.add_sub_cancel, gfDiffQuo, gfPolyXor_getD, gfPolyScale_getD, getD_cons_succ]
        split_ifs with hlt
        · rw [hz_rest j' (Nat.le_refl j'), gfMul_zero_right, Nat.xor_zero]
        · simp [List.getD_eq_getElem?_getD]

/-- Root-count bound over `GF(2^(2·3^e))`: a polynomial with a nonzero coefficient
in `{1 .. 2^q - 1}` has strictly fewer than `cs.length` roots in `{0 .. 2^q - 1}`. -/
theorem gfPoly_roots_le_deg (e : Nat) :
    ∀ (cs L : List Nat),
      L.Nodup →
      (∀ x ∈ L, x < 2 ^ serretDeg e ∧ evalGFPoly e cs x = 0) →
      (∀ c ∈ cs, c < 2 ^ serretDeg e) →
      (∃ c ∈ cs, c ≠ 0) →
      L.length + 1 ≤ cs.length := by
  intro cs
  induction hlen : cs.length using Nat.strong_induction_on generalizing cs with
  | h m ih =>
    intro L hnd hroots hlt hnz
    cases L with
    | nil =>
      rcases hnz with ⟨c, hc_mem, _⟩
      cases cs with
      | nil => cases hc_mem
      | cons _ _ => rw [← hlen]; simp
    | cons x₀ L' =>
      have hx₀ := hroots x₀ (by simp)
      cases cs with
      | nil => rcases hnz with ⟨_, hc, _⟩; cases hc
      | cons c rest =>
        cases rest with
        | nil =>
          rcases hnz with ⟨c', hc', hne⟩
          have hc_eq : c' = c := by simpa using hc'
          subst hc_eq
          have h0 := hx₀.2
          simp only [evalGFPoly, gfMul_zero_right, Nat.xor_zero] at h0
          rw [gfReduce_of_lt e c' (hlt c' (by simp))] at h0
          exact absurd h0 hne
        | cons a rest' =>
          set P := c :: a :: rest'
          have hP_nz : ∃ i, i < P.length ∧ P.getD i 0 ≠ 0 := by
            rcases hnz with ⟨c', hc', hne⟩
            obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hc'
            refine ⟨i, hi, ?_⟩
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, heq]
          have hex_top : ∃ j, j < P.length ∧ P.getD j 0 ≠ 0 ∧ ∀ k, j < k → P.getD k 0 = 0 := by
            have hspec : ∀ n, (∃ i < n, P.getD i 0 ≠ 0) →
                ∃ j < n, P.getD j 0 ≠ 0 ∧ ∀ k, j < k → k < n → P.getD k 0 = 0 := by
              intro n
              induction n with
              | zero => rintro ⟨i, hi, _⟩; omega
              | succ n ihn =>
                rintro ⟨i, hi, hne⟩
                by_cases htop : P.getD n 0 = 0
                · have hil : i < n := by
                    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
                    · exact hlt
                    · exact absurd htop hne
                  obtain ⟨j, hj, hjne, hjz⟩ := ihn ⟨i, hil, hne⟩
                  refine ⟨j, Nat.lt_succ_of_lt hj, hjne, fun k hkj hkn => ?_⟩
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hkn with hklt | rfl
                  · exact hjz k hkj hklt
                  · exact htop
                · exact ⟨n, Nat.lt_succ_self n, htop, fun k hkn hkn1 => by omega⟩
            obtain ⟨i, hi, hne⟩ := hP_nz
            obtain ⟨j, hj, hjne, hjz⟩ := hspec P.length ⟨i, hi, hne⟩
            refine ⟨j, hj, hjne, fun k hkj => ?_⟩
            by_cases hk : k < P.length
            · exact hjz k hkj hk
            · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk)]
          obtain ⟨j, hj_lt, hj_nz, hj_top⟩ := hex_top
          have hj_pos : 1 ≤ j := by
            by_contra hj0
            have hjeq : j = 0 := by omega
            subst hjeq
            have h0 := hx₀.2
            have hrest_zero : ∀ k, (a :: rest').getD k 0 = 0 := fun k => hj_top (k + 1) (by omega)
            have heval_zero : ∀ r : List Nat, (∀ k, r.getD k 0 = 0) → evalGFPoly e r x₀ = 0 := by
              intro r
              induction r with
              | nil => intro _; simp [evalGFPoly]
              | cons b bs ihb =>
                intro hr
                have hb0 : b = 0 := hr 0
                subst hb0
                simp only [evalGFPoly]
                rw [gfReduce_of_lt e 0 (Nat.pow_pos (by decide)), Nat.zero_xor,
                  ihb (fun k => by rw [← getD_cons_succ]; exact hr (k + 1)), gfMul_zero_right]
            have heval0 := heval_zero (a :: rest') hrest_zero
            change gfReduce e c ^^^ gfMul e x₀ (evalGFPoly e (a :: rest') x₀) = 0 at h0
            rw [heval0, gfMul_zero_right, Nat.xor_zero,
              gfReduce_of_lt e c (hlt c List.mem_cons_self)] at h0
            have hc0 : P.getD 0 0 = c := rfl
            rw [hc0] at hj_nz
            exact hj_nz h0
          set Q := gfDiffQuo e P x₀
          have hQ_len : Q.length = P.length - 1 := gfDiffQuo_length e P x₀
          have hQ_lt : Q.length < m := by
            rw [hQ_len, ← hlen]
            simp [P]
          have hQ_coeff : ∀ b ∈ Q, b < 2 ^ serretDeg e := by
            intro b hb
            have hQ_lt_all : ∀ xs : List Nat, (∀ z ∈ xs, z < 2 ^ serretDeg e) →
                ∀ w ∈ gfDiffQuo e xs x₀, w < 2 ^ serretDeg e := by
              intro xs hxs
              induction xs with
              | nil => intro w hw; cases hw
              | cons z zs ihz =>
                intro w hw
                change w ∈ gfPolyXor zs (gfPolyScale e x₀ (gfDiffQuo e zs x₀)) at hw
                refine gfPolyXor_mem_lt e zs _ (fun t ht => hxs t (by simp [ht])) ?_ w hw
                intro s hs
                simp only [gfPolyScale, List.mem_map] at hs
                obtain ⟨t, ht_in, rfl⟩ := hs
                exact gfMul_lt e x₀ t
            exact hQ_lt_all P hlt b hb
          have hQ_nz : ∃ b ∈ Q, b ≠ 0 := by
            have htop := (gfDiffQuo_top_spec e P x₀ j hj_top).2 hj_pos
            have hj1 : j - 1 < Q.length := by rw [hQ_len]; omega
            refine ⟨Q[j - 1], List.getElem_mem hj1, ?_⟩
            have hget : Q.getD (j - 1) 0 = Q[j - 1] := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1]
            rw [← hget, htop]
            exact hj_nz
          have hnd' : L'.Nodup := (List.nodup_cons.mp hnd).2
          have hx₀_notin : x₀ ∉ L' := (List.nodup_cons.mp hnd).1
          have hQ_roots : ∀ x ∈ L', x < 2 ^ serretDeg e ∧ evalGFPoly e Q x = 0 := by
            intro x hx
            have hx_spec := hroots x (by simp [hx])
            refine ⟨hx_spec.1, ?_⟩
            have hdiff := gfDiffQuo_eval e P x x₀
            change evalGFPoly e P x ^^^ evalGFPoly e P x₀ =
              gfMul e (x ^^^ x₀) (evalGFPoly e Q x) at hdiff
            rw [hx_spec.2, hx₀.2, Nat.xor_self] at hdiff
            have hmul0 : gfMul e (x ^^^ x₀) (evalGFPoly e Q x) = 0 := hdiff.symm
            rcases (gfMul_eq_zero_iff e (Nat.xor_lt_two_pow hx_spec.1 hx₀.1)
              (evalGFPoly_lt e Q x)).mp hmul0 with hxx₀ | hQx
            · have heq : x = x₀ := xor_eq_cancel_right (by simpa [Nat.xor_self] using hxx₀ : x ^^^ x₀ = x₀ ^^^ x₀)
              exact absurd (heq ▸ hx) hx₀_notin
            · exact hQx
          have hih := ih Q.length hQ_lt Q rfl L' hnd' hQ_roots hQ_coeff hQ_nz
          simp only [List.length_cons]
          omega

theorem gfPoly_eq_roots_le_deg (e d : Nat) (cs₁ cs₂ : List Nat)
    (h1 : cs₁.length ≤ d + 1) (h2 : cs₂.length ≤ d + 1)
    (hc1 : ∀ c ∈ cs₁, c < 2 ^ serretDeg e) (hc2 : ∀ c ∈ cs₂, c < 2 ^ serretDeg e)
    (hdiff : ∃ i, cs₁.getD i 0 ≠ cs₂.getD i 0) :
    ((List.range (2 ^ serretDeg e)).filter
      fun x => evalGFPoly e cs₁ x == evalGFPoly e cs₂ x).length ≤ d := by
  set D := gfPolyXor cs₁ cs₂
  have hD_len : D.length ≤ d + 1 := by
    rw [gfPolyXor_length]; omega
  have hD_coeff : ∀ c ∈ D, c < 2 ^ serretDeg e := gfPolyXor_mem_lt e cs₁ cs₂ hc1 hc2
  have hD_nz : ∃ c ∈ D, c ≠ 0 := by
    obtain ⟨i, hi⟩ := hdiff
    have hgi : D.getD i 0 ≠ 0 := by
      rw [gfPolyXor_getD]
      intro hz
      exact hi (xor_eq_cancel_right (by simpa [Nat.xor_self] using hz : cs₁.getD i 0 ^^^ cs₂.getD i 0 = cs₂.getD i 0 ^^^ cs₂.getD i 0))
    have hi_lt : i < D.length := by
      by_contra hge
      have := List.getD_eq_default D 0 (Nat.le_of_not_lt hge)
      exact hgi this
    refine ⟨D[i], List.getElem_mem hi_lt, ?_⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt] using hgi
  set roots := (List.range (2 ^ serretDeg e)).filter
    fun x => evalGFPoly e cs₁ x == evalGFPoly e cs₂ x
  have hnd : roots.Nodup := (List.nodup_range).filter _
  have hroots : ∀ x ∈ roots, x < 2 ^ serretDeg e ∧ evalGFPoly e D x = 0 := by
    intro x hx
    simp only [roots, List.mem_filter, List.mem_range, beq_iff_eq] at hx
    refine ⟨hx.1, ?_⟩
    rw [evalGFPoly_xor, hx.2, Nat.xor_self]
  have hle := gfPoly_roots_le_deg e D roots hnd hroots hD_coeff hD_nz
  omega

/-- Minimal Serret exponent `e` with `B ≤ 2^(2 * 3^e)`. -/
def serretExpAux (B e : Nat) : Nat → Nat
  | 0 => e
  | fuel + 1 => if B ≤ 2 ^ serretDeg e then e else serretExpAux B (e + 1) fuel

def serretExpFor (B : Nat) : Nat := serretExpAux B 0 B

private theorem serretDeg_gt (e : Nat) : e + 1 ≤ serretDeg e := by
  have hexp : e + 1 ≤ 2 * 3 ^ e := by
    induction e with
    | zero => decide
    | succ e ih =>
      rw [Nat.pow_succ]; omega
  exact hexp

theorem serretExpFor_ge (B : Nat) : B ≤ 2 ^ serretDeg (serretExpFor B) := by
  have hgen : ∀ fuel e, B ≤ 2 ^ serretDeg (e + fuel) →
      B ≤ 2 ^ serretDeg (serretExpAux B e fuel) := by
    intro fuel
    induction fuel with
    | zero =>
      intro e h
      simpa [serretExpAux] using h
    | succ fuel ih =>
      intro e h
      rw [serretExpAux]
      split_ifs with hle
      · exact hle
      · exact ih (e + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1] using h)
  refine hgen B 0 ?_
  simp only [Nat.zero_add]
  have h1 : B ≤ B + 1 := Nat.le_succ B
  have h2 : B + 1 ≤ 2 ^ (B + 1) := by
    clear h1 hgen
    induction B with
    | zero => decide
    | succ n ih =>
      have hpow : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by decide)
      calc
        n + 1 + 1 ≤ 2 ^ (n + 1) + 2 ^ (n + 1) := Nat.add_le_add ih hpow
        _ = 2 ^ (n + 1) * 2 := by omega
        _ = 2 ^ (n + 1 + 1) := (Nat.pow_succ 2 (n + 1)).symm
  have h3 : 2 ^ (B + 1) ≤ 2 ^ serretDeg B :=
    Nat.pow_le_pow_right (by decide) (serretDeg_gt B)
  omega

private theorem serretDeg_triple {e : Nat} (he : 1 ≤ e) :
    serretDeg e = 3 * serretDeg (e - 1) := by
  simp only [serretDeg]
  have hpow : 3 ^ e = 3 ^ (e - 1) * 3 := by
    conv_lhs => rw [← Nat.sub_add_cancel he, Nat.pow_succ]
  rw [hpow]
  omega

theorem serretExpFor_ub (B : Nat) : 2 ^ serretDeg (serretExpFor B) ≤ max 4 (B ^ 3) := by
  have hgen : ∀ fuel e, (e = 0 ∨ (1 ≤ e ∧ 2 ^ serretDeg (e - 1) < B)) →
      2 ^ serretDeg (serretExpAux B e fuel) ≤ max 4 (B ^ 3) := by
    intro fuel
    induction fuel with
    | zero =>
      intro e h
      rw [serretExpAux]
      rcases h with rfl | ⟨he1, hlt⟩
      · simp [serretDeg]
      · rw [serretDeg_triple he1, Nat.mul_comm 3, Nat.pow_mul]
        exact le_trans (Nat.pow_le_pow_left (Nat.le_of_lt hlt) 3) (Nat.le_max_right 4 _)
    | succ fuel ih =>
      intro e h
      rw [serretExpAux]
      split_ifs with hle
      · rcases h with rfl | ⟨he1, hlt⟩
        · simp [serretDeg]
        · rw [serretDeg_triple he1, Nat.mul_comm 3, Nat.pow_mul]
          exact le_trans (Nat.pow_le_pow_left (Nat.le_of_lt hlt) 3) (Nat.le_max_right 4 _)
      · exact ih (e + 1) (Or.inr ⟨Nat.succ_le_succ (Nat.zero_le _), by simpa using Nat.lt_of_not_ge hle⟩)
  exact hgen B 0 (Or.inl rfl)

/-- Binary-word / natural-number encoding of fixed length `k`. -/
def wordToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * wordToNat bs

def natToWord : Nat → Nat → Word
  | 0, _ => []
  | k + 1, n => (n % 2 = 1) :: natToWord k (n / 2)

@[simp] theorem natToWord_length (k n : Nat) : (natToWord k n).length = k := by
  induction k generalizing n with
  | zero => simp [natToWord]
  | succ k ih => simp [natToWord, ih]

theorem wordToNat_lt (w : Word) : wordToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [wordToNat]
  | cons b w ih =>
    simp only [wordToNat, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

theorem natToWord_wordToNat (w : Word) : natToWord w.length (wordToNat w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [List.length_cons, natToWord, wordToNat]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hmod : (2 * wordToNat w) % 2 = 0 := by omega
      have hdiv : (2 * wordToNat w) / 2 = wordToNat w := by omega
      simp [hmod, hdiv, ih]
    · simp only [↓reduceIte]
      have hmod : (1 + 2 * wordToNat w) % 2 = 1 := by omega
      have hdiv : (1 + 2 * wordToNat w) / 2 = wordToNat w := by omega
      simp [hmod, hdiv, ih]

theorem wordToNat_natToWord {k n : Nat} (hn : n < 2 ^ k) : wordToNat (natToWord k n) = n := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.pow_zero] at hn
    have : n = 0 := by omega
    subst this
    rfl
  | succ k ih =>
    rw [Nat.pow_succ] at hn
    simp only [natToWord, wordToNat]
    rw [ih (by omega)]
    have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hm with hm | hm <;> simp [hm] <;> omega

theorem wordsOfLen_length (k : Nat) : (wordsOfLen k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [wordsOfLen, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem mem_wordsOfLen_iff (k : Nat) (w : Word) : w ∈ wordsOfLen k ↔ w.length = k := by
  induction k generalizing w with
  | zero =>
    simp only [wordsOfLen, List.mem_singleton]
    constructor
    · rintro rfl; rfl
    · intro h; exact List.eq_nil_of_length_eq_zero h
  | succ k ih =>
    simp only [wordsOfLen, List.mem_append, List.mem_map]
    cases w with
    | nil =>
      simp only [List.length_nil]
      constructor
      · rintro (⟨u, _, heq⟩ | ⟨u, _, heq⟩) <;> cases heq
      · intro h; omega
    | cons b w =>
      cases b
      · constructor
        · rintro (⟨u, hu, heq⟩ | ⟨u, hu, heq⟩)
          · cases heq; simp only [List.length_cons, (ih w).mp hu]
          · cases heq
        · intro h
          left
          refine ⟨w, (ih w).mpr ?_, rfl⟩
          simp only [List.length_cons] at h; omega
      · constructor
        · rintro (⟨u, hu, heq⟩ | ⟨u, hu, heq⟩)
          · cases heq
          · cases heq; simp only [List.length_cons, (ih w).mp hu]
        · intro h
          right
          refine ⟨w, (ih w).mpr ?_, rfl⟩
          simp only [List.length_cons] at h; omega

theorem wordsOfLen_nodup (k : Nat) : (wordsOfLen k).Nodup := by
  induction k with
  | zero => simp [wordsOfLen]
  | succ k ih =>
    simp only [wordsOfLen]
    refine List.Nodup.append (ih.map fun _ _ h => by injection h)
      (ih.map fun _ _ h => by injection h) ?_
    intro w hw1 hw2
    simp only [List.mem_map] at hw1 hw2
    rcases hw1 with ⟨u, _, rfl⟩
    rcases hw2 with ⟨v, _, hv⟩
    cases hv

theorem wordsOfLen_perm_range (k : Nat) :
    (wordsOfLen k).Perm ((List.range (2 ^ k)).map (natToWord k)) := by
  refine list_nodup_perm_of_subset (wordsOfLen_nodup k) ?_ ?_ ?_
  · refine List.Nodup.map_on (fun a ha b hb heq => ?_) List.nodup_range
    have ha' : a < 2 ^ k := List.mem_range.mp ha
    have hb' : b < 2 ^ k := List.mem_range.mp hb
    have := congrArg wordToNat heq
    rwa [wordToNat_natToWord ha', wordToNat_natToWord hb'] at this
  · simp only [wordsOfLen_length]
    simp
  · intro w hw
    have hlen : w.length = k := (mem_wordsOfLen_iff k w).mp hw
    refine List.mem_map.mpr ⟨wordToNat w, List.mem_range.mpr (hlen ▸ wordToNat_lt w), ?_⟩
    rw [← hlen, natToWord_wordToNat]

theorem filter_wordsOfLen_eq_range (k : Nat) (P : Word → Bool) :
    ((wordsOfLen k).filter P).length =
      ((List.range (2 ^ k)).filter fun n => P (natToWord k n)).length := by
  rw [(wordsOfLen_perm_range k).filter P |>.length_eq, List.filter_map, List.length_map]
  rfl

theorem wordsOfLen_add_perm (a b : Nat) :
    (wordsOfLen (a + b)).Perm ((wordsOfLen a).flatMap fun u => (wordsOfLen b).map fun v => u ++ v) := by
  refine list_nodup_perm_of_subset (wordsOfLen_nodup (a + b)) ?_ ?_ ?_
  · have hind : ∀ xs : List Word, xs.Nodup → (∀ u ∈ xs, u.length = a) →
        (xs.flatMap fun u => (wordsOfLen b).map fun v => u ++ v).Nodup := by
      intro xs hxs hlen
      induction xs with
      | nil => simp
      | cons u us ih =>
        simp only [List.flatMap_cons]
        have hnd := List.nodup_cons.mp hxs
        refine List.Nodup.append ((wordsOfLen_nodup b).map fun v₁ v₂ h => List.append_cancel_left h)
          (ih hnd.2 fun w hw => hlen w (by simp [hw])) ?_
        intro z hz1 hz2
        simp only [List.mem_map, List.mem_flatMap] at hz1 hz2
        obtain ⟨v₁, hv₁, rfl⟩ := hz1
        obtain ⟨u₂, hu₂, v₂, hv₂, heq⟩ := hz2
        have hlu : u.length = u₂.length := by
          rw [hlen u (by simp), hlen u₂ (by simp [hu₂])]
        have hu_eq : u₂ = u := by
          have := congrArg (List.take a) heq
          simpa [hlen u (by simp), hlen u₂ (by simp [hu₂])] using this
        exact hnd.1 (hu_eq ▸ hu₂)
    exact hind (wordsOfLen a) (wordsOfLen_nodup a) fun u hu => (mem_wordsOfLen_iff a u).mp hu
  · simp only [wordsOfLen_length]
    have hsum : ∀ xs : List Word,
        (xs.flatMap fun u => (wordsOfLen b).map fun v => u ++ v).length = xs.length * 2 ^ b := by
      intro xs
      induction xs with
      | nil => simp
      | cons u us ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, wordsOfLen_length, ih,
          List.length_cons, Nat.succ_mul]
        omega
    rw [hsum, wordsOfLen_length, Nat.pow_add]
  · intro w hw
    have hlen : w.length = a + b := (mem_wordsOfLen_iff (a + b) w).mp hw
    refine List.mem_flatMap.mpr ⟨w.take a, (mem_wordsOfLen_iff a _).mpr ?_, ?_⟩
    · simp [List.length_take, hlen]
    · refine List.mem_map.mpr ⟨w.drop a, (mem_wordsOfLen_iff b _).mpr ?_, ?_⟩
      · simp [List.length_drop, hlen]
      · exact List.take_append_drop a w

theorem filter_wordsOfLen_add_sum (a b : Nat) (P : Word → Bool) :
    ((wordsOfLen (a + b)).filter P).length =
      ((wordsOfLen a).map fun u => ((wordsOfLen b).filter fun v => P (u ++ v)).length).sum := by
  rw [((wordsOfLen_add_perm a b).filter P).length_eq]
  have hsum : ∀ xs : List Word,
      ((xs.flatMap fun u => (wordsOfLen b).map fun v => u ++ v).filter P).length =
        (xs.map fun u => ((wordsOfLen b).filter fun v => P (u ++ v)).length).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons u us ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
        List.sum_cons, List.filter_map, List.length_map, ih]
      rfl
  exact hsum (wordsOfLen a)

theorem filter_sum_le_mul {α : Type} (xs : List α) (f : α → Nat) (B : Nat)
    (h : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have hx := h x (by simp)
    have hxs := ih fun y hy => h y (by simp [hy])
    omega

end GF2Algebra

/-! ## Part 2: Shamir / Shen `IP = PSPACE` Self-Checker & `InstanceCheckableSlice` -/

section ShamirSelfChecker

/-- Arithmetization of `FiniteSearch.Formula n` over `GF(2^(2·3^e))`. -/
def arithEval (e : Nat) {n : Nat} : FiniteSearch.Formula n → (Fin n → Nat) → Nat
  | .var i, xs => gfReduce e (xs i)
  | .falsum, _ => 0
  | .conj a b, xs => gfMul e (arithEval e a xs) (arithEval e b xs)
  | .neg a, xs => 1 ^^^ arithEval e a xs

theorem one_lt_serretPow (e : Nat) : 1 < 2 ^ serretDeg e := by
  have h2 := serretDeg_ge_two e
  calc 1 < 2 ^ 2 := by decide
  _ ≤ 2 ^ serretDeg e := Nat.pow_le_pow_right (by decide) h2

theorem arithEval_lt (e : Nat) {n : Nat} (f : FiniteSearch.Formula n) (xs : Fin n → Nat) :
    arithEval e f xs < 2 ^ serretDeg e := by
  induction f with
  | var i => exact gfReduce_lt e (xs i)
  | falsum => simp [arithEval]
  | conj a b iha ihb => exact gfMul_lt e _ _
  | neg a iha => exact Nat.xor_lt_two_pow (one_lt_serretPow e) iha

theorem arithEval_bool (e : Nat) {n : Nat} (f : FiniteSearch.Formula n) (σ : Fin n → Bool) :
    arithEval e f (fun i => if σ i then 1 else 0) = if f.eval σ then 1 else 0 := by
  have h0lt : (0 : Nat) < 2 ^ serretDeg e := Nat.pow_pos (by decide)
  have h1lt : (1 : Nat) < 2 ^ serretDeg e := one_lt_serretPow e
  induction f with
  | var i =>
    simp only [arithEval, FiniteSearch.Formula.eval]
    by_cases h : σ i = true
    · simp [h, gfReduce_of_lt e 1 h1lt]
    · simp [h, gfReduce_of_lt e 0 h0lt]
  | falsum => simp [arithEval, FiniteSearch.Formula.eval]
  | conj a b iha ihb =>
    simp only [arithEval, FiniteSearch.Formula.eval, iha, ihb]
    by_cases ha : a.eval σ = true <;> by_cases hb : b.eval σ = true <;>
      simp [ha, hb, gfMul_one_left e 1 h1lt]
  | neg a iha =>
    simp only [arithEval, FiniteSearch.Formula.eval, iha]
    by_cases ha : a.eval σ = true <;> simp [ha]

/-- Polynomial multiplication over `GF(2^(2·3^e))`. -/
def gfPolyMul (e : Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | _, [] => []
  | a :: as, bs => gfPolyXor (gfPolyScale e a bs) (0 :: gfPolyMul e as bs)

theorem gfPolyMul_length_le (e : Nat) (p q : List Nat) :
    (gfPolyMul e p q).length ≤ p.length + q.length - 1 := by
  induction p with
  | nil => simp [gfPolyMul]
  | cons a as ih =>
    cases q with
    | nil => simp [gfPolyMul]
    | cons b bs =>
      simp only [gfPolyMul, gfPolyXor_length, gfPolyScale_length, List.length_cons]
      cases as with
      | nil => simp [gfPolyMul]
      | cons a' as' =>
        have ih' := ih
        simp only [List.length_cons] at ih' ⊢
        omega

theorem gfPolyMul_mem_lt (e : Nat) (p q : List Nat) :
    ∀ c ∈ gfPolyMul e p q, c < 2 ^ serretDeg e := by
  induction p with
  | nil => intro c hc; cases hc
  | cons a as ih =>
    cases q with
    | nil => intro c hc; simp [gfPolyMul] at hc
    | cons b bs =>
      intro c hc
      simp only [gfPolyMul] at hc
      refine gfPolyXor_mem_lt e (gfPolyScale e a (b :: bs)) (0 :: gfPolyMul e as (b :: bs)) ?_ ?_ c hc
      · intro s hs
        simp only [gfPolyScale, List.mem_map] at hs
        obtain ⟨t, _, rfl⟩ := hs
        exact gfMul_lt e a t
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact Nat.pow_pos (by decide)
        · exact ih s hs

theorem evalGFPoly_mul (e : Nat) (p q : List Nat) (x : Nat) :
    evalGFPoly e (gfPolyMul e p q) x = gfMul e (evalGFPoly e p x) (evalGFPoly e q x) := by
  induction p with
  | nil => simp [gfPolyMul, evalGFPoly]
  | cons a as ih =>
    cases q with
    | nil => simp [gfPolyMul, evalGFPoly, gfMul_zero_right]
    | cons b bs =>
      simp only [gfPolyMul]
      rw [evalGFPoly_xor, evalGFPoly_scale]
      conv_lhs => rhs; rw [evalGFPoly]
      rw [gfReduce_of_lt e 0 (Nat.pow_pos (by decide)), Nat.zero_xor, ih]
      conv_rhs => lhs; rw [evalGFPoly]
      rw [gfMul_xor_left]
      congr 1
      · rw [gfReduce, gfMul_comm e a (evalGFPoly e (b :: bs) x)]
        simp only [gfMul]
        rw [f2Mul_comm (f2Mod a (serretPoly e)),
          f2Mod_f2Mul_right (evalGFPoly e (b :: bs) x) a (serretPoly e) (serretPoly_pos e)]
      · rw [← gfMul_assoc]

/-- Shamir/Shen arithmetic operators: quantifier (`true` = `∃`, `false` = `∀`) or multilinearization (`L_v`). -/
inductive ShamirOp where
  | quant (isExists : Bool) (var : Nat)
  | lin (var : Nat)
  deriving DecidableEq, Repr

def ShamirOp.var : ShamirOp → Nat
  | .quant _ v => v
  | .lin v => v

/-- Shen degree-resetting operator sequence for QBF prefix `qs`. -/
def shamirOpsFrom (i : Nat) : List Bool → List ShamirOp
  | [] => []
  | q :: rest =>
    ShamirOp.quant q i :: ((List.range (i + 1)).map ShamirOp.lin ++ shamirOpsFrom (i + 1) rest)

def shamirOps (qs : List Bool) : List ShamirOp := shamirOpsFrom 0 qs

theorem shamirOpsFrom_length (i : Nat) (qs : List Bool) :
    (shamirOpsFrom i qs).length ≤ qs.length * (i + qs.length + 1) := by
  induction qs generalizing i with
  | nil => simp [shamirOpsFrom]
  | cons q rest ih =>
    simp only [shamirOpsFrom, List.length_cons, List.length_append, List.length_map, List.length_range]
    have hih := ih (i + 1)
    have h1 : rest.length * (i + 1 + rest.length + 1) =
        rest.length * (i + rest.length + 1) + rest.length := by
      rw [show i + 1 + rest.length + 1 = (i + rest.length + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
    have h2 : (rest.length + 1) * (i + (rest.length + 1) + 1) =
        rest.length * (i + rest.length + 1) + rest.length + (i + rest.length + 2) := by
      rw [show i + (rest.length + 1) + 1 = (i + rest.length + 1) + 1 by omega]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    omega

theorem shamirOps_length_le (qs : List Bool) :
    (shamirOps qs).length ≤ (qs.length + 1) ^ 2 := by
  have h := shamirOpsFrom_length 0 qs
  have hsq : (qs.length + 1) ^ 2 = qs.length * (0 + qs.length + 1) + qs.length + 1 := by
    rw [Nat.pow_two]; simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  dsimp only [shamirOps]
  omega

/-- Point update on `Fin n → Nat`. -/
def finUpd {n : Nat} (xs : Fin n → Nat) (v val : Nat) : Fin n → Nat :=
  fun i => if i.val = v then val else xs i

/-- Safe coordinate read into `GF(2^(2·3^e))`. -/
def finGet (e : Nat) {n : Nat} (xs : Fin n → Nat) (v : Nat) : Nat :=
  if h : v < n then gfReduce e (xs ⟨v, h⟩) else 0

theorem finGet_lt (e : Nat) {n : Nat} (xs : Fin n → Nat) (v : Nat) :
    finGet e xs v < 2 ^ serretDeg e := by
  dsimp only [finGet]
  split_ifs
  · exact gfReduce_lt e _
  · exact Nat.pow_pos (by decide)

theorem finGet_finUpd_ne (e : Nat) {n : Nat} (xs : Fin n → Nat) {j v : Nat} (hne : j ≠ v) (T : Nat) :
    finGet e (finUpd xs v T) j = finGet e xs j := by
  by_cases hj : j < n
  · simp only [finGet, finUpd, hj, ↓reduceDIte]
    split_ifs with heq
    · exact absurd heq hne
    · rfl
  · simp [finGet, hj]

/-- Evaluate a Shamir/Shen operator stack over `GF(2^(2·3^e))`. -/
def evalOps (e : Nat) {n : Nat} : List ShamirOp → FiniteSearch.Formula n → (Fin n → Nat) → Nat
  | [], f, xs => arithEval e f xs
  | .quant false v :: ops, f, xs =>
    gfMul e (evalOps e ops f (finUpd xs v 0)) (evalOps e ops f (finUpd xs v 1))
  | .quant true v :: ops, f, xs =>
    1 ^^^ gfMul e (1 ^^^ evalOps e ops f (finUpd xs v 0)) (1 ^^^ evalOps e ops f (finUpd xs v 1))
  | .lin v :: ops, f, xs =>
    let xv := finGet e xs v
    gfMul e (1 ^^^ xv) (evalOps e ops f (finUpd xs v 0)) ^^^
      gfMul e xv (evalOps e ops f (finUpd xs v 1))

theorem evalOps_lt (e : Nat) {n : Nat} (ops : List ShamirOp)
    (f : FiniteSearch.Formula n) (xs : Fin n → Nat) :
    evalOps e ops f xs < 2 ^ serretDeg e := by
  induction ops generalizing xs with
  | nil => exact arithEval_lt e f xs
  | cons op ops ih =>
    cases op with
    | quant isExists v =>
      cases isExists
      · exact gfMul_lt e _ _
      · exact Nat.xor_lt_two_pow (one_lt_serretPow e) (gfMul_lt e _ _)
    | lin v => exact Nat.xor_lt_two_pow (gfMul_lt e _ _) (gfMul_lt e _ _)

theorem finUpd_bool_self {n : Nat} (xs : Fin n → Nat) (v : Nat)
    (hv : ∀ i : Fin n, i.val = v → xs i = 0 ∨ xs i = 1) :
    finUpd xs v (if h : v < n then xs ⟨v, h⟩ else 0) = xs := by
  funext i
  simp only [finUpd]
  split_ifs with heq hlt
  · subst heq; rfl
  · omega
  · rfl

theorem evalOps_lin_range_bool (e : Nat) {n : Nat} (k : Nat) (ops : List ShamirOp)
    (f : FiniteSearch.Formula n) (xs : Fin n → Nat)
    (hbool : ∀ i : Fin n, i.val < k → xs i = 0 ∨ xs i = 1) :
    evalOps e ((List.range k).map ShamirOp.lin ++ ops) f xs = evalOps e ops f xs := by
  induction k generalizing ops with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.append_assoc,
      List.singleton_append]
    rw [ih (ShamirOp.lin k :: ops) fun i hi => hbool i (by omega)]
    simp only [evalOps, finGet]
    have hlt0 : (0 : Nat) < 2 ^ serretDeg e := Nat.pow_pos (by decide)
    have hlt1 : (1 : Nat) < 2 ^ serretDeg e := one_lt_serretPow e
    by_cases hkn : k < n
    · simp only [hkn, ↓reduceDIte]
      rcases hbool ⟨k, hkn⟩ (Nat.lt_succ_self k) with hx0 | hx1
      · rw [hx0, gfReduce_of_lt e 0 hlt0, Nat.xor_zero, gfMul_zero_left, Nat.xor_zero,
          gfMul_one_left e _ (evalOps_lt e ops f _)]
        have hself : finUpd xs k 0 = xs := by
          funext i
          simp only [finUpd]
          split_ifs with heq
          · have : i = ⟨k, hkn⟩ := Fin.ext heq; rw [this, hx0]
          · rfl
        rw [hself]
      · rw [hx1, gfReduce_of_lt e 1 hlt1, Nat.xor_self, gfMul_zero_left, Nat.zero_xor,
          gfMul_one_left e _ (evalOps_lt e ops f _)]
        have hself : finUpd xs k 1 = xs := by
          funext i
          simp only [finUpd]
          split_ifs with heq
          · have : i = ⟨k, hkn⟩ := Fin.ext heq; rw [this, hx1]
          · rfl
        rw [hself]
    · simp only [hkn, ↓reduceDIte, Nat.xor_zero, gfMul_zero_left,
        gfMul_one_left e _ (evalOps_lt e ops f _)]
      have hself : finUpd xs k 0 = xs := by
        funext i
        simp only [finUpd]
        split_ifs with heq
        · omega
        · rfl
      rw [hself]

private theorem eval_restrict_prepend {n : Nat} (f : FiniteSearch.Formula (n + 1))
    (b : Bool) (τ : Fin n → Bool) :
    (f.restrict b).eval τ = f.eval (fun j => if hj : j.1 = 0 then b else τ ⟨j.1 - 1, by omega⟩) := by
  induction f with
  | var j =>
    rcases j with ⟨_ | k, hk⟩
    · by_cases hb : b = true <;> simp [hb, FiniteSearch.Formula.restrict, FiniteSearch.Formula.eval]
    · simp [FiniteSearch.Formula.restrict, FiniteSearch.Formula.eval]
  | falsum => simp [FiniteSearch.Formula.restrict, FiniteSearch.Formula.eval]
  | conj a b' iha ihb => simp [FiniteSearch.Formula.restrict, FiniteSearch.Formula.eval, iha, ihb]
  | neg a iha => simp [FiniteSearch.Formula.restrict, FiniteSearch.Formula.eval, iha]

private theorem evalQBF_congr (qs : List Bool) {f₁ f₂ : FiniteSearch.Formula qs.length}
    (h : ∀ τ, f₁.eval τ = f₂.eval τ) : evalQBF qs f₁ = evalQBF qs f₂ := by
  induction qs with
  | nil => simpa [evalQBF] using h Fin.elim0
  | cons q rest ih =>
    have hF : evalQBF rest (f₁.restrict false) = evalQBF rest (f₂.restrict false) :=
      ih fun τ => by rw [eval_restrict_prepend, eval_restrict_prepend, h]
    have hT : evalQBF rest (f₁.restrict true) = evalQBF rest (f₂.restrict true) :=
      ih fun τ => by rw [eval_restrict_prepend, eval_restrict_prepend, h]
    cases q <;> simp only [evalQBF, hF, hT]

/-- Substitute the first `i` variables of `f : Formula n` using `σ : Fin i → Bool`. -/
private def substPrefix {i k n : Nat} (σ : Fin i → Bool) (h : i + k = n) :
    FiniteSearch.Formula n → FiniteSearch.Formula k
  | .var j =>
    if hj : j.1 < i then
      if σ ⟨j.1, hj⟩ then .neg .falsum else .falsum
    else .var ⟨j.1 - i, by omega⟩
  | .falsum => .falsum
  | .conj a b => .conj (substPrefix σ h a) (substPrefix σ h b)
  | .neg a => .neg (substPrefix σ h a)

private theorem eval_substPrefix {i k n : Nat} (σ : Fin i → Bool) (h : i + k = n)
    (f : FiniteSearch.Formula n) (τ : Fin k → Bool) :
    (substPrefix σ h f).eval τ =
      f.eval (fun j => if hj : j.1 < i then σ ⟨j.1, hj⟩ else τ ⟨j.1 - i, by omega⟩) := by
  induction f with
  | var j =>
    simp only [substPrefix]
    split_ifs with hj hσ <;> simp [FiniteSearch.Formula.eval, *]
  | falsum => simp [substPrefix, FiniteSearch.Formula.eval]
  | conj a b iha ihb => simp [substPrefix, FiniteSearch.Formula.eval, iha, ihb]
  | neg a iha => simp [substPrefix, FiniteSearch.Formula.eval, iha]

theorem evalOps_shamirOpsFrom_eq (e : Nat) (qs : List Bool) :
    ∀ (i n : Nat) (h : i + qs.length = n) (σ : Fin i → Bool)
      (f : FiniteSearch.Formula n) (xs : Fin n → Nat),
      (∀ (j : Fin n) (hj : j.1 < i), xs j = if σ ⟨j.1, hj⟩ then 1 else 0) →
      evalOps e (shamirOpsFrom i qs) f xs =
        if evalQBF qs (substPrefix σ h f) then 1 else 0 := by
  induction qs with
  | nil =>
    intro i n h σ f xs hxs
    have hi : i = n := by simpa using h
    subst hi
    simp only [shamirOpsFrom, evalOps]
    have hq0 : evalQBF [] (substPrefix σ h f) = (substPrefix σ h f).eval Fin.elim0 := by
      simp [evalQBF]
    rw [hq0, eval_substPrefix σ h f Fin.elim0]
    have hσ_ext : xs = fun j : Fin i =>
        if (if hj : j.1 < i then σ ⟨j.1, hj⟩ else Fin.elim0 ⟨j.1 - i, by omega⟩) then 1 else 0 := by
      funext j
      simp only [j.isLt, ↓reduceDIte]
      exact hxs j j.isLt
    rw [hσ_ext]
    exact arithEval_bool e f _
  | cons q rest ih =>
    intro i n h σ f xs hxs
    have h1lt : (1 : Nat) < 2 ^ serretDeg e := one_lt_serretPow e
    let σF : Fin (i + 1) → Bool := fun j => if hj : j.1 < i then σ ⟨j.1, hj⟩ else false
    let σT : Fin (i + 1) → Bool := fun j => if hj : j.1 < i then σ ⟨j.1, hj⟩ else true
    have hF_bool : ∀ (j : Fin n), j.1 < i + 1 → finUpd xs i 0 j = 0 ∨ finUpd xs i 0 j = 1 := by
      intro j hj
      simp only [finUpd]
      split_ifs with heq
      · exact Or.inl rfl
      · have hji : j.1 < i := by omega
        rw [hxs j hji]
        cases σ ⟨j.1, hji⟩ <;> simp
    have hT_bool : ∀ (j : Fin n), j.1 < i + 1 → finUpd xs i 1 j = 0 ∨ finUpd xs i 1 j = 1 := by
      intro j hj
      simp only [finUpd]
      split_ifs with heq
      · exact Or.inr rfl
      · have hji : j.1 < i := by omega
        rw [hxs j hji]
        cases σ ⟨j.1, hji⟩ <;> simp
    have hF_lin := evalOps_lin_range_bool e (i + 1) (shamirOpsFrom (i + 1) rest) f (finUpd xs i 0) hF_bool
    have hT_lin := evalOps_lin_range_bool e (i + 1) (shamirOpsFrom (i + 1) rest) f (finUpd xs i 1) hT_bool
    have hF_xs : ∀ (j : Fin n) (hj : j.1 < i + 1), finUpd xs i 0 j = if σF ⟨j.1, hj⟩ then 1 else 0 := by
      intro j hj
      by_cases heq : j.1 = i
      · simp [finUpd, σF, heq]
      · have hji : j.1 < i := by omega
        simp [finUpd, σF, heq, hji, hxs j hji]
    have hT_xs : ∀ (j : Fin n) (hj : j.1 < i + 1), finUpd xs i 1 j = if σT ⟨j.1, hj⟩ then 1 else 0 := by
      intro j hj
      by_cases heq : j.1 = i
      · simp [finUpd, σT, heq]
      · have hji : j.1 < i := by omega
        simp [finUpd, σT, heq, hji, hxs j hji]
    have hF_eq := ih (i + 1) n (by simp at h; omega) σF f (finUpd xs i 0) hF_xs
    have hT_eq := ih (i + 1) n (by simp at h; omega) σT f (finUpd xs i 1) hT_xs
    have hF_qbf : evalQBF rest (substPrefix σF (by simp at h; omega) f) =
        evalQBF rest ((substPrefix σ h f).restrict false) := by
      refine evalQBF_congr rest fun τ => ?_
      rw [eval_substPrefix, eval_restrict_prepend, eval_substPrefix]
      congr 1
      funext j
      by_cases hj_lt : j.1 < i
      · have hj1 : j.1 < i + 1 := by omega
        simp [hj_lt, hj1, σF]
      · by_cases hj_eq : j.1 = i
        · have hj1 : j.1 < i + 1 := by omega
          have hsub : j.1 - i = 0 := by omega
          simp [hj_lt, hj1, hsub, σF]
        · have hj1 : ¬ j.1 < i + 1 := by omega
          have hne : j.1 - i ≠ 0 := by omega
          have hsub : j.1 - i - 1 = j.1 - (i + 1) := by omega
          simp [hj_lt, hj1, hne, hsub]
    have hT_qbf : evalQBF rest (substPrefix σT (by simp at h; omega) f) =
        evalQBF rest ((substPrefix σ h f).restrict true) := by
      refine evalQBF_congr rest fun τ => ?_
      rw [eval_substPrefix, eval_restrict_prepend, eval_substPrefix]
      congr 1
      funext j
      by_cases hj_lt : j.1 < i
      · have hj1 : j.1 < i + 1 := by omega
        simp [hj_lt, hj1, σT]
      · by_cases hj_eq : j.1 = i
        · have hj1 : j.1 < i + 1 := by omega
          have hsub : j.1 - i = 0 := by omega
          simp [hj_lt, hj1, hsub, σT]
        · have hj1 : ¬ j.1 < i + 1 := by omega
          have hne : j.1 - i ≠ 0 := by omega
          have hsub : j.1 - i - 1 = j.1 - (i + 1) := by omega
          simp [hj_lt, hj1, hne, hsub]
    cases q <;> simp only [shamirOpsFrom, evalOps] <;>
      rw [hF_lin, hT_lin, hF_eq, hT_eq, hF_qbf, hT_qbf] <;>
      (cases hF : evalQBF rest ((substPrefix σ h f).restrict false) <;>
        cases hT : evalQBF rest ((substPrefix σ h f).restrict true) <;>
        simp [evalQBF, hF, hT, gfMul_one_left e 1 h1lt, gfMul_zero_left, gfMul_zero_right])

theorem evalOps_shamirOps_eq_evalQBF (e : Nat) (qs : List Bool)
    (f : FiniteSearch.Formula qs.length) (xs : Fin qs.length → Nat) :
    evalOps e (shamirOps qs) f xs = if evalQBF qs f then 1 else 0 := by
  have heq := evalOps_shamirOpsFrom_eq e qs 0 qs.length (by simp) Fin.elim0 f xs
    fun j hj => absurd hj (Nat.not_lt_zero _)
  have hsub : evalQBF qs (substPrefix Fin.elim0 (by simp) f) = evalQBF qs f := by
    refine evalQBF_congr qs fun τ => ?_
    rw [eval_substPrefix]
    simp
  rw [hsub] at heq
  simpa [shamirOps] using heq

/-- Arithmetization univariate polynomial in variable `v` (`T`). -/
def arithPoly (e : Nat) {n : Nat} (f : FiniteSearch.Formula n)
    (xs : Fin n → Nat) (v : Nat) : List Nat :=
  match f with
  | .var i => if i.val = v then [0, 1] else [gfReduce e (xs i)]
  | .falsum => []
  | .conj a b => gfPolyMul e (arithPoly e a xs v) (arithPoly e b xs v)
  | .neg a => gfPolyXor [1] (arithPoly e a xs v)

theorem arithPoly_length_le (e : Nat) {n : Nat} (f : FiniteSearch.Formula n)
    (xs : Fin n → Nat) (v : Nat) :
    (arithPoly e f xs v).length ≤ f.mass + 1 := by
  induction f with
  | var i =>
    simp only [arithPoly, FiniteSearch.Formula.mass]
    split_ifs <;> simp
  | falsum => simp [arithPoly, FiniteSearch.Formula.mass]
  | conj a b iha ihb =>
    simp only [arithPoly, FiniteSearch.Formula.mass]
    have hm := gfPolyMul_length_le e (arithPoly e a xs v) (arithPoly e b xs v)
    omega
  | neg a iha =>
    simp only [arithPoly, FiniteSearch.Formula.mass, gfPolyXor_length, List.length_singleton]
    omega

theorem arithPoly_mem_lt (e : Nat) {n : Nat} (f : FiniteSearch.Formula n)
    (xs : Fin n → Nat) (v : Nat) :
    ∀ c ∈ arithPoly e f xs v, c < 2 ^ serretDeg e := by
  induction f with
  | var i =>
    intro c hc
    simp only [arithPoly] at hc
    split_ifs at hc
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact Nat.pow_pos (by decide)
      · rcases List.mem_singleton.mp hc' with rfl; exact one_lt_serretPow e
    · rcases List.mem_singleton.mp hc with rfl; exact gfReduce_lt e (xs i)
  | falsum => intro c hc; cases hc
  | conj a b => exact gfPolyMul_mem_lt e _ _
  | neg a iha =>
    intro c hc
    refine gfPolyXor_mem_lt e [1] (arithPoly e a xs v) (fun _ h => by
      rcases List.mem_singleton.mp h with rfl; exact one_lt_serretPow e) iha c hc

theorem arithPoly_eval (e : Nat) {n : Nat} (f : FiniteSearch.Formula n)
    (xs : Fin n → Nat) (v T : Nat) (hT : T < 2 ^ serretDeg e) :
    evalGFPoly e (arithPoly e f xs v) T = arithEval e f (finUpd xs v T) := by
  induction f with
  | var i =>
    simp only [arithPoly, arithEval, finUpd]
    split_ifs with heq
    · simp only [evalGFPoly, gfMul_zero_right, Nat.xor_zero]
      rw [gfReduce_of_lt e 0 (Nat.pow_pos (by decide)),
        gfReduce_of_lt e 1 (one_lt_serretPow e),
        gfMul_one_right e T hT, Nat.zero_xor, gfReduce_of_lt e T hT]
    · simp only [evalGFPoly]
      rw [gfMul_zero_right, Nat.xor_zero]
      dsimp only [gfReduce]
      rw [f2Mod_f2Mod _ _ (serretPoly_pos e)]
  | falsum => simp [arithPoly, evalGFPoly, arithEval]
  | conj a b iha ihb =>
    simp only [arithPoly, evalGFPoly_mul, arithEval, iha, ihb]
  | neg a iha =>
    simp only [arithPoly, evalGFPoly_xor, arithEval, iha]
    simp only [evalGFPoly, gfMul_zero_right, Nat.xor_zero,
      gfReduce_of_lt e 1 (one_lt_serretPow e)]

/-- Exact degree bound for `evalOps` as a univariate polynomial in variable `v`. -/
def opDegBound {n : Nat} : List ShamirOp → FiniteSearch.Formula n → Nat → Nat
  | [], f, _ => f.mass
  | .quant _ j :: ops, f, v => if j = v then 0 else 2 * opDegBound ops f v
  | .lin j :: ops, f, v => if j = v then 1 else opDegBound ops f v

/-- Explicit univariate polynomial in `GF(2^(2·3^e))[T]` representing `T ↦ evalOps e ops f (finUpd xs v T)`. -/
def evalOpsGFPoly (e : Nat) {n : Nat} :
    List ShamirOp → FiniteSearch.Formula n → (Fin n → Nat) → Nat → List Nat
  | [], f, xs, v => arithPoly e f xs v
  | .quant false j :: ops, f, xs, v =>
    if j = v then [evalOps e (.quant false j :: ops) f xs]
    else gfPolyMul e
      (evalOpsGFPoly e ops f (finUpd xs j 0) v)
      (evalOpsGFPoly e ops f (finUpd xs j 1) v)
  | .quant true j :: ops, f, xs, v =>
    if j = v then [evalOps e (.quant true j :: ops) f xs]
    else gfPolyXor [1] (gfPolyMul e
      (gfPolyXor [1] (evalOpsGFPoly e ops f (finUpd xs j 0) v))
      (gfPolyXor [1] (evalOpsGFPoly e ops f (finUpd xs j 1) v)))
  | .lin j :: ops, f, xs, v =>
    if j = v then
      let c₀ := evalOps e ops f (finUpd xs j 0)
      let c₁ := evalOps e ops f (finUpd xs j 1)
      [c₀, c₀ ^^^ c₁]
    else
      let xj := finGet e xs j
      gfPolyXor
        (gfPolyScale e (1 ^^^ xj) (evalOpsGFPoly e ops f (finUpd xs j 0) v))
        (gfPolyScale e xj (evalOpsGFPoly e ops f (finUpd xs j 1) v))

theorem evalOpsGFPoly_length_le (e : Nat) {n : Nat} (ops : List ShamirOp)
    (f : FiniteSearch.Formula n) (xs : Fin n → Nat) (v : Nat) :
    (evalOpsGFPoly e ops f xs v).length ≤ opDegBound ops f v + 1 := by
  induction ops generalizing xs with
  | nil => exact arithPoly_length_le e f xs v
  | cons op ops ih =>
    cases op with
    | quant isExists j =>
      cases isExists
      · simp only [evalOpsGFPoly, opDegBound]
        split_ifs with heq
        · simp
        · have hm := gfPolyMul_length_le e
            (evalOpsGFPoly e ops f (finUpd xs j 0) v)
            (evalOpsGFPoly e ops f (finUpd xs j 1) v)
          have h0 := ih (finUpd xs j 0)
          have h1 := ih (finUpd xs j 1)
          omega
      · simp only [evalOpsGFPoly, opDegBound]
        split_ifs with heq
        · simp
        · simp only [gfPolyXor_length, List.length_singleton]
          have hm := gfPolyMul_length_le e
            (gfPolyXor [1] (evalOpsGFPoly e ops f (finUpd xs j 0) v))
            (gfPolyXor [1] (evalOpsGFPoly e ops f (finUpd xs j 1) v))
          have h0 := ih (finUpd xs j 0)
          have h1 := ih (finUpd xs j 1)
          simp only [gfPolyXor_length, List.length_singleton] at hm
          omega
    | lin j =>
      simp only [evalOpsGFPoly, opDegBound]
      split_ifs with heq
      · simp
      · simp only [gfPolyXor_length, gfPolyScale_length]
        have h0 := ih (finUpd xs j 0)
        have h1 := ih (finUpd xs j 1)
        omega

theorem evalOpsGFPoly_mem_lt (e : Nat) {n : Nat} (ops : List ShamirOp)
    (f : FiniteSearch.Formula n) (xs : Fin n → Nat) (v : Nat) :
    ∀ c ∈ evalOpsGFPoly e ops f xs v, c < 2 ^ serretDeg e := by
  induction ops generalizing xs with
  | nil => exact arithPoly_mem_lt e f xs v
  | cons op ops ih =>
    cases op with
    | quant isExists j =>
      cases isExists
      · intro c hc
        simp only [evalOpsGFPoly] at hc
        split_ifs at hc
        · rcases List.mem_singleton.mp hc with rfl; exact evalOps_lt e _ f xs
        · exact gfPolyMul_mem_lt e _ _ c hc
      · intro c hc
        simp only [evalOpsGFPoly] at hc
        split_ifs at hc
        · rcases List.mem_singleton.mp hc with rfl; exact evalOps_lt e _ f xs
        · refine gfPolyXor_mem_lt e [1] _ (fun _ h => by
            rcases List.mem_singleton.mp h with rfl; exact one_lt_serretPow e)
            (gfPolyMul_mem_lt e _ _) c hc
    | lin j =>
      intro c hc
      simp only [evalOpsGFPoly] at hc
      split_ifs at hc
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact evalOps_lt e ops f _
        · rcases List.mem_singleton.mp hc' with rfl
          exact Nat.xor_lt_two_pow (evalOps_lt e ops f _) (evalOps_lt e ops f _)
      · refine gfPolyXor_mem_lt e _ _ ?_ ?_ c hc
        · intro s hs; simp only [gfPolyScale, List.mem_map] at hs
          obtain ⟨t, _, rfl⟩ := hs; exact gfMul_lt e _ _
        · intro s hs; simp only [gfPolyScale, List.mem_map] at hs
          obtain ⟨t, _, rfl⟩ := hs; exact gfMul_lt e _ _

private theorem finUpd_comm {n : Nat} (xs : Fin n → Nat) {j v : Nat} (hne : j ≠ v) (a b : Nat) :
    finUpd (finUpd xs v a) j b = finUpd (finUpd xs j b) v a := by
  funext i
  simp only [finUpd]
  split_ifs with h1 h2 h3
  · omega
  · rfl
  · rfl
  · rfl

private theorem finUpd_idem {n : Nat} (xs : Fin n → Nat) (v a b : Nat) :
    finUpd (finUpd xs v a) v b = finUpd xs v b := by
  funext i
  simp only [finUpd]
  split_ifs <;> rfl

private theorem finUpd_ge {n : Nat} (xs : Fin n → Nat) {j : Nat} (hj : ¬ j < n) (a : Nat) :
    finUpd xs j a = xs := by
  funext i
  simp only [finUpd]
  split_ifs with heq
  · omega
  · rfl

theorem evalOpsGFPoly_eval (e : Nat) {n : Nat} (ops : List ShamirOp)
    (f : FiniteSearch.Formula n) (xs : Fin n → Nat) (v T : Nat) (hT : T < 2 ^ serretDeg e) :
    evalGFPoly e (evalOpsGFPoly e ops f xs v) T = evalOps e ops f (finUpd xs v T) := by
  induction ops generalizing xs with
  | nil => exact arithPoly_eval e f xs v T hT
  | cons op ops ih =>
    cases op with
    | quant isExists j =>
      cases isExists
      · simp only [evalOpsGFPoly]
        split_ifs with heq
        · subst heq
          simp only [evalGFPoly, gfMul_zero_right, Nat.xor_zero]
          rw [gfReduce_of_lt e _ (evalOps_lt e _ f xs)]
          simp only [evalOps, finUpd_idem]
        · simp only [evalGFPoly_mul]
          rw [ih (finUpd xs j 0), ih (finUpd xs j 1)]
          simp only [evalOps, finUpd_comm xs heq]
      · simp only [evalOpsGFPoly]
        split_ifs with heq
        · subst heq
          simp only [evalGFPoly, gfMul_zero_right, Nat.xor_zero]
          rw [gfReduce_of_lt e _ (evalOps_lt e _ f xs)]
          simp only [evalOps, finUpd_idem]
        · simp only [evalGFPoly_xor, evalGFPoly_mul, evalGFPoly, gfMul_zero_right, Nat.xor_zero,
            gfReduce_of_lt e 1 (one_lt_serretPow e)]
          rw [ih (finUpd xs j 0), ih (finUpd xs j 1)]
          simp only [evalOps, finUpd_comm xs heq]
    | lin j =>
      simp only [evalOpsGFPoly]
      split_ifs with heq
      · subst heq
        simp only [evalGFPoly, gfMul_zero_right, Nat.xor_zero]
        have hc₀ : evalOps e ops f (finUpd xs j 0) < 2 ^ serretDeg e := evalOps_lt e ops f _
        have hc₁ : evalOps e ops f (finUpd xs j 1) < 2 ^ serretDeg e := evalOps_lt e ops f _
        rw [gfReduce_of_lt e _ hc₀, gfReduce_of_lt e _ (Nat.xor_lt_two_pow hc₀ hc₁)]
        simp only [evalOps, finUpd_idem]
        by_cases hjn : j < n
        · simp only [finGet, hjn, ↓reduceDIte, finUpd, ↓reduceIte, gfReduce_of_lt e T hT]
          rw [gfMul_xor_right, gfMul_xor_left, gfMul_one_left e _ hc₀]
          ac_rfl
        · simp only [finGet, hjn, ↓reduceDIte, Nat.xor_zero, gfMul_zero_left]
          rw [gfMul_one_left e _ hc₀, finUpd_ge xs hjn 0, finUpd_ge xs hjn 1,
            Nat.xor_self, gfMul_zero_right, Nat.xor_zero]
      · simp only [evalGFPoly_xor, evalGFPoly_scale]
        rw [ih (finUpd xs j 0), ih (finUpd xs j 1)]
        simp only [evalOps, finUpd_comm xs heq, finGet_finUpd_ne e xs heq]

theorem opDegBound_lin_range {n : Nat} (k v : Nat) (ops : List ShamirOp)
    (f : FiniteSearch.Formula n) (hv : v < k) :
    opDegBound ((List.range k).map ShamirOp.lin ++ ops) f v ≤ 1 := by
  induction k generalizing ops with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.append_assoc,
      List.singleton_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
    · exact ih (ShamirOp.lin k :: ops) hlt
    · have hskip : ∀ m ops', m ≤ v →
          opDegBound ((List.range m).map ShamirOp.lin ++ ops') f v = opDegBound ops' f v := by
        intro m
        induction m with
        | zero => intro ops' _; simp
        | succ m ihm =>
          intro ops' hm
          rw [List.range_succ, List.map_append, List.map_singleton, List.append_assoc,
            List.singleton_append, ihm (ShamirOp.lin m :: ops') (by omega)]
          simp only [opDegBound]
          split_ifs with hmv
          · omega
          · rfl
      rw [hskip v (ShamirOp.lin v :: ops) (Nat.le_refl v)]
      simp [opDegBound]

theorem shamirOps_deg_le (qs : List Bool) (f : FiniteSearch.Formula qs.length) :
    ∀ k : Nat, (hk : k < (shamirOps qs).length) →
      let ops := shamirOps qs
      opDegBound (ops.drop (k + 1)) f (ops[k]'hk).var ≤ max 2 f.mass := by
  have hgen : ∀ (rest : List Bool) (i : Nat) (k : Nat) (hk : k < (shamirOpsFrom i rest).length),
      let ops := shamirOpsFrom i rest
      opDegBound (ops.drop (k + 1)) f (ops[k]'hk).var ≤ max 2 f.mass := by
    intro rest
    induction rest with
    | nil => intro i k hk; simp [shamirOpsFrom] at hk
    | cons q rest' ih =>
      intro i k hk
      dsimp only
      simp only [shamirOpsFrom] at hk ⊢
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero, ShamirOp.var]
        exact le_trans (opDegBound_lin_range (i + 1) i (shamirOpsFrom (i + 1) rest') f (Nat.lt_succ_self i))
          (le_trans (by decide : 1 ≤ 2) (le_max_left 2 f.mass))
      | succ k' =>
        simp only [List.getElem_cons_succ, List.drop_succ_cons]
        set L := (List.range (i + 1)).map ShamirOp.lin
        have hkLT : k' < (L ++ shamirOpsFrom (i + 1) rest').length := by
          simp only [List.length_cons] at hk; omega
        set T := shamirOpsFrom (i + 1) rest'
        set R := L ++ T
        have hkR : k' < R.length := hkLT
        by_cases hkL : k' < L.length
        · have hLlen : L.length = i + 1 := by simp [L]
          have hv : L[k'] = ShamirOp.lin k' := by simp [L]
          have hget : R[k'] = ShamirOp.lin k' := by
            dsimp only [R]; rw [List.getElem_append_left hkL, hv]
          rw [hget]
          simp only [ShamirOp.var]
          have hdrop : R.drop (k' + 1) = L.drop (k' + 1) ++ T := by
            dsimp only [R, T]; exact List.drop_append_of_le_length (by omega)
          rw [hdrop]
          have hskip_drop : ∀ (xs : List Nat) (ops : List ShamirOp), (∀ j ∈ xs, j ≠ k') →
              opDegBound (xs.map ShamirOp.lin ++ ops) f k' = opDegBound ops f k' := by
            intro xs ops hxs
            induction xs with
            | nil => simp
            | cons a as iha =>
              simp only [List.map_cons, List.cons_append, opDegBound]
              have hne : a ≠ k' := hxs a (by simp)
              simp only [hne, ↓reduceIte]
              exact iha fun z hz => hxs z (by simp [hz])
          have hLdrop : L.drop (k' + 1) = ((List.range (i + 1)).drop (k' + 1)).map ShamirOp.lin := by
            simp [L, List.map_drop]
          rw [hLdrop, hskip_drop _ _ fun j hj => by
            obtain ⟨idx, hidx, hjeq⟩ := List.getElem_of_mem hj
            simp only [List.getElem_drop, List.getElem_range] at hjeq
            omega]
          cases rest' with
          | nil =>
            simp [T, shamirOpsFrom, opDegBound]
          | cons q₂ rest₂ =>
            simp only [T, shamirOpsFrom, opDegBound]
            have hne : i + 1 ≠ k' := by omega
            simp only [hne, ↓reduceIte]
            have h1 := opDegBound_lin_range (i + 1 + 1) k' (shamirOpsFrom (i + 1 + 1) rest₂) f (by omega)
            omega
        · have hkT : k' - L.length < T.length := by
            dsimp only [R, T] at hkR ⊢; simp only [List.length_append] at hkR; omega
          have hget : R[k'] = T[k' - L.length] := by
            dsimp only [R, T]; exact List.getElem_append_right (Nat.le_of_not_lt hkL)
          have hdrop : R.drop (k' + 1) = T.drop ((k' - L.length) + 1) := by
            dsimp only [R, T]
            rw [List.drop_append]
            have hnil : L.drop (k' + 1) = [] := List.drop_eq_nil_of_le (by omega)
            have heq1 : k' + 1 - L.length = (k' - L.length) + 1 := by omega
            simp [hnil, heq1]
          rw [hget, hdrop]
          exact ih (i + 1) (k' - L.length) hkT
  exact hgen qs 0

/-! ### Framing, Canonical Query Encoding, `tvQBF`, and `shamirSelfCheck` -/

/-- Self-delimiting framing of an arbitrary bitstring (`unary w.length ++ w`). -/
def frameWord (w : Word) : Word := SATCertificate.unary w.length ++ w

theorem frameWord_length (w : Word) : (frameWord w).length = 2 * w.length + 1 := by
  simp only [frameWord, List.length_append, SATCertificate.unary_length]
  omega

/-- Parse one `frameWord` prefix and return the payload plus trailing bits. -/
def unframeWord (xs : Word) : Option (Word × Word) :=
  match SATCertificate.parseUnary xs with
  | none => none
  | some (k, rest) =>
    if k ≤ rest.length then some (rest.take k, rest.drop k) else none

private theorem parseUnary_unary (n : Nat) (rest : Word) :
    SATCertificate.parseUnary (SATCertificate.unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold SATCertificate.unary at ih
    simp only [SATCertificate.unary, List.replicate_succ, List.cons_append,
      SATCertificate.parseUnary]
    rw [ih]
    rfl

theorem unframeWord_frameWord (w tail : Word) :
    unframeWord (frameWord w ++ tail) = some (w, tail) := by
  simp only [frameWord, List.append_assoc, unframeWord, parseUnary_unary]
  simp only [List.length_append, Nat.le_add_right, ↓reduceIte,
    List.take_left, List.drop_left]

theorem unframeWord_sound {xs w tail : Word} (h : unframeWord xs = some (w, tail)) :
    xs = frameWord w ++ tail := by
  unfold unframeWord at h
  rcases hp : SATCertificate.parseUnary xs with _ | ⟨k, rest⟩
  · simp [hp] at h
  · simp only [hp] at h
    split_ifs at h with hle
    · cases h
      have hxs := SATCertificate.parseUnary_sound hp
      have hk : (rest.take k).length = k := List.length_take_of_le hle
      simp only [frameWord, hk, List.append_assoc]
      rw [List.take_append_drop]
      exact hxs

/-- Fixed-width field decoder (`wordToNat` on the next `w` bits). -/
def takeNatField (w : Nat) (xs : Word) : Option (Nat × Word) :=
  if w ≤ xs.length then some (wordToNat (xs.take w), xs.drop w) else none

theorem takeNatField_encode {w x : Nat} (hx : x < 2 ^ w) (tail : Word) :
    takeNatField w (natToWord w x ++ tail) = some (x, tail) := by
  have hlen : (natToWord w x).length = w := natToWord_length w x
  have hle : w ≤ (natToWord w x ++ tail).length := by simp [hlen]
  simp only [takeNatField, hle, ↓reduceIte]
  rw [List.take_left' hlen, List.drop_left' hlen, wordToNat_natToWord hx]

theorem takeNatField_sound {w : Nat} {xs : Word} {x : Nat} {tail : Word}
    (h : takeNatField w xs = some (x, tail)) :
    xs = natToWord w x ++ tail ∧ x < 2 ^ w := by
  unfold takeNatField at h
  split_ifs at h with hle
  · cases h
    have ht : (xs.take w).length = w := List.length_take_of_le hle
    have hlt : wordToNat (xs.take w) < 2 ^ w := by
      calc
        wordToNat (xs.take w) < 2 ^ (xs.take w).length := wordToNat_lt (xs.take w)
        _ = 2 ^ w := by rw [ht]
    have hnat : natToWord w (wordToNat (xs.take w)) = xs.take w := by
      conv_lhs => arg 1; rw [← ht]
      exact natToWord_wordToNat (xs.take w)
    refine ⟨?_, hlt⟩
    rw [hnat, List.take_append_drop]

/-- Fixed-width vector encoding of `List Nat`. -/
def encodeNatVec (w : Nat) (xs : List Nat) : Word :=
  xs.flatMap (natToWord w)

theorem encodeNatVec_length (w : Nat) (xs : List Nat) :
    (encodeNatVec w xs).length = xs.length * w := by
  induction xs with
  | nil => simp [encodeNatVec]
  | cons x xs ih =>
    simp only [encodeNatVec, List.flatMap_cons, List.length_append, natToWord_length,
      List.length_cons, Nat.succ_mul]
    rw [show (List.flatMap (natToWord w) xs).length = xs.length * w from ih]
    omega

/-- Fixed-width vector decoding of `cnt` entries of `w` bits each. -/
def decodeNatVec : Nat → Nat → Word → Option (List Nat × Word)
  | 0, _, xs => some ([], xs)
  | cnt + 1, w, xs =>
    match takeNatField w xs with
    | none => none
    | some (x, rest) =>
      match decodeNatVec cnt w rest with
      | none => none
      | some (xs', tail) => some (x :: xs', tail)

theorem decodeNatVec_encode (w : Nat) (xs : List Nat) (hxs : ∀ x ∈ xs, x < 2 ^ w) (tail : Word) :
    decodeNatVec xs.length w (encodeNatVec w xs ++ tail) = some (xs, tail) := by
  induction xs with
  | nil => simp [encodeNatVec, decodeNatVec]
  | cons x xs ih =>
    simp only [List.length_cons, encodeNatVec, List.flatMap_cons, List.append_assoc, decodeNatVec]
    rw [takeNatField_encode (hxs x (by simp))]
    simp only
    rw [show decodeNatVec xs.length w (List.flatMap (natToWord w) xs ++ tail) = some (xs, tail) from
      ih (fun z hz => hxs z (by simp [hz]))]

theorem decodeNatVec_encode_of_len (cnt w : Nat) (xs : List Nat) (hcnt : xs.length = cnt)
    (hxs : ∀ x ∈ xs, x < 2 ^ w) (tail : Word) :
    decodeNatVec cnt w (encodeNatVec w xs ++ tail) = some (xs, tail) := by
  subst hcnt
  exact decodeNatVec_encode w xs hxs tail

theorem decodeNatVec_sound :
    ∀ (cnt w : Nat) (ys : Word) (xs : List Nat) (tail : Word),
      decodeNatVec cnt w ys = some (xs, tail) →
      ys = encodeNatVec w xs ++ tail ∧ xs.length = cnt ∧ ∀ x ∈ xs, x < 2 ^ w
  | 0, _, ys, xs, tail, h => by
    simp only [decodeNatVec, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [encodeNatVec]
  | cnt + 1, w, ys, xs, tail, h => by
    simp only [decodeNatVec] at h
    rcases ht : takeNatField w ys with _ | ⟨x, rest⟩
    · simp [ht] at h
    · simp only [ht] at h
      rcases hd : decodeNatVec cnt w rest with _ | ⟨xs', tail'⟩
      · simp [hd] at h
      · simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hys, hx⟩ := takeNatField_sound ht
        obtain ⟨hrest, hlen, hmem⟩ := decodeNatVec_sound cnt w rest xs' tail' hd
        refine ⟨?_, ?_, ?_⟩
        · simp [encodeNatVec, hys, hrest, List.append_assoc]
        · simp [hlen]
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hx
          · exact hmem z hz'

/-- Canonical `ShamirQuery` parameters derived purely from `(qs, f)`. -/
def shamirExp {qs : List Bool} (f : FiniteSearch.Formula qs.length) : Nat :=
  serretExpFor (3 * ((shamirOps qs).length * max 2 f.mass + 1))

def shamirWordBits {qs : List Bool} (f : FiniteSearch.Formula qs.length) : Nat :=
  serretDeg (shamirExp f)

def shamirStepBits (qs : List Bool) : Nat := bitLen (shamirOps qs).length

def shamirCoeffBits {qs : List Bool} (f : FiniteSearch.Formula qs.length) : Nat :=
  bitLen (max 2 f.mass)

def shamirBitIdxBits {qs : List Bool} (f : FiniteSearch.Formula qs.length) : Nat :=
  bitLen (shamirWordBits f)

def shamirHdrLen {qs : List Bool} (f : FiniteSearch.Formula qs.length) : Nat :=
  (frameWord (encodeQBF qs f)).length + 1 + shamirStepBits qs +
    qs.length * shamirWordBits f + shamirCoeffBits f + shamirBitIdxBits f

/-- Decoded Shamir self-check query (covering both root QBF instances and polynomial bit queries). -/
structure ShamirQuery where
  qs : List Bool
  f : FiniteSearch.Formula qs.length
  isPoly : Bool
  stepIdx : Nat
  xs : List Nat
  coeffIdx : Nat
  bitIdx : Nat

/-- Validity predicate ensuring canonical bounded encoding and semantic domain invariants. -/
def ShamirQuery.Valid (Q : ShamirQuery) : Prop :=
  Q.xs.length = Q.qs.length ∧
  (∀ x ∈ Q.xs, x < 2 ^ shamirWordBits Q.f) ∧
  if Q.isPoly then
    Q.stepIdx < (shamirOps Q.qs).length ∧
    Q.coeffIdx ≤ max 2 Q.f.mass ∧
    Q.bitIdx < shamirWordBits Q.f
  else
    Q.stepIdx = 0 ∧ Q.xs = List.replicate Q.qs.length 0 ∧ Q.coeffIdx = 0 ∧ Q.bitIdx = 0

def ShamirQuery.validBool (Q : ShamirQuery) : Bool :=
  decide (Q.xs.length = Q.qs.length) &&
  Q.xs.all (fun x => decide (x < 2 ^ shamirWordBits Q.f)) &&
  if Q.isPoly then
    decide (Q.stepIdx < (shamirOps Q.qs).length) &&
    decide (Q.coeffIdx ≤ max 2 Q.f.mass) &&
    decide (Q.bitIdx < shamirWordBits Q.f)
  else
    decide (Q.stepIdx = 0) &&
    decide (Q.xs = List.replicate Q.qs.length 0) &&
    decide (Q.coeffIdx = 0) &&
    decide (Q.bitIdx = 0)

theorem ShamirQuery.validBool_eq_true_iff (Q : ShamirQuery) :
    Q.validBool = true ↔ Q.Valid := by
  cases hp : Q.isPoly <;>
    simp [ShamirQuery.validBool, ShamirQuery.Valid, hp, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq, and_assoc]

/-- Canonical fixed-width `ShamirQuery` encoding padded with trailing `false`s to `padLen`. -/
def encodeShamirHdr (qs : List Bool) (f : FiniteSearch.Formula qs.length)
    (isPoly : Bool) (stepIdx : Nat) (xs : List Nat) (coeffIdx bitIdx : Nat) : Word :=
  frameWord (encodeQBF qs f) ++ [isPoly] ++
    natToWord (shamirStepBits qs) stepIdx ++
    encodeNatVec (shamirWordBits f) xs ++
    natToWord (shamirCoeffBits f) coeffIdx ++
    natToWord (shamirBitIdxBits f) bitIdx

theorem encodeShamirHdr_length (qs : List Bool) (f : FiniteSearch.Formula qs.length)
    (isPoly : Bool) (stepIdx : Nat) (xs : List Nat) (hxs : xs.length = qs.length)
    (coeffIdx bitIdx : Nat) :
    (encodeShamirHdr qs f isPoly stepIdx xs coeffIdx bitIdx).length = shamirHdrLen f := by
  simp only [encodeShamirHdr, shamirHdrLen, List.length_append, List.length_singleton,
    natToWord_length, encodeNatVec_length, hxs]

def encodeShamirQuery (padLen : Nat) (qs : List Bool) (f : FiniteSearch.Formula qs.length)
    (isPoly : Bool) (stepIdx : Nat) (xs : List Nat) (coeffIdx bitIdx : Nat) : Word :=
  let hdr := encodeShamirHdr qs f isPoly stepIdx xs coeffIdx bitIdx
  hdr ++ List.replicate (padLen - hdr.length) false

theorem encodeShamirQuery_length {padLen : Nat} {qs : List Bool}
    {f : FiniteSearch.Formula qs.length} {isPoly : Bool} {stepIdx : Nat} {xs : List Nat}
    (hxs : xs.length = qs.length) {coeffIdx bitIdx : Nat} (hpad : shamirHdrLen f ≤ padLen) :
    (encodeShamirQuery padLen qs f isPoly stepIdx xs coeffIdx bitIdx).length = padLen := by
  simp only [encodeShamirQuery, List.length_append, List.length_replicate,
    encodeShamirHdr_length qs f isPoly stepIdx xs hxs coeffIdx bitIdx]
  omega

/-- Canonical inverse decoder for `encodeShamirQuery`. -/
def decodeShamirQuery (y : Word) : Option ShamirQuery :=
  match unframeWord y with
  | none => none
  | some (qbfBytes, rest0) =>
    match decodeQBF qbfBytes with
    | none => none
    | some ⟨qs, f⟩ =>
      match rest0 with
      | [] => none
      | isPoly :: rest1 =>
        match takeNatField (shamirStepBits qs) rest1 with
        | none => none
        | some (stepIdx, rest2) =>
          match decodeNatVec qs.length (shamirWordBits f) rest2 with
          | none => none
          | some (xs, rest3) =>
            match takeNatField (shamirCoeffBits f) rest3 with
            | none => none
            | some (coeffIdx, rest4) =>
              match takeNatField (shamirBitIdxBits f) rest4 with
              | none => none
              | some (bitIdx, pad) =>
                let Q : ShamirQuery := ⟨qs, f, isPoly, stepIdx, xs, coeffIdx, bitIdx⟩
                if pad.all (· == false) && Q.validBool then some Q else none

private theorem all_eq_false_replicate (n : Nat) :
    (List.replicate n false).all (· == false) = true := by
  induction n with
  | zero => rfl
  | succ n _ => simp [List.replicate_succ]

private theorem eq_replicate_of_all_eq_false :
    ∀ (pad : Word), pad.all (· == false) = true → pad = List.replicate pad.length false
  | [], _ => rfl
  | false :: xs, h => by
    simp only [List.all_cons, beq_self_eq_true, Bool.true_and] at h
    simpa [List.length_cons, List.replicate_succ] using congrArg (false :: ·) (eq_replicate_of_all_eq_false xs h)
  | true :: _, h => by simp at h

theorem decodeShamirQuery_encodeShamirQuery {padLen : Nat} {Q : ShamirQuery}
    (hv : Q.Valid) (hpad : shamirHdrLen Q.f ≤ padLen) :
    decodeShamirQuery (encodeShamirQuery padLen Q.qs Q.f Q.isPoly Q.stepIdx Q.xs Q.coeffIdx Q.bitIdx) =
      some Q := by
  rcases Q with ⟨qs, f, isPoly, stepIdx, xs, coeffIdx, bitIdx⟩
  dsimp only at hv hpad ⊢
  rcases hv with ⟨hxs_len, hxs_lt, hv_rest⟩
  have hstep_lt : stepIdx < 2 ^ shamirStepBits qs := by
    have hlt := lt_two_pow_bitLen (shamirOps qs).length
    cases isPoly <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv_rest
    · rw [hv_rest.1]; exact Nat.pow_pos (by decide)
    · exact Nat.lt_trans hv_rest.1 hlt
  have hcoeff_lt : coeffIdx < 2 ^ shamirCoeffBits f := by
    have hlt := lt_two_pow_bitLen (max 2 f.mass)
    cases isPoly <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv_rest
    · rw [hv_rest.2.2.1]; exact Nat.pow_pos (by decide)
    · exact Nat.lt_of_le_of_lt hv_rest.2.1 hlt
  have hbit_lt : bitIdx < 2 ^ shamirBitIdxBits f := by
    have hlt := lt_two_pow_bitLen (shamirWordBits f)
    cases isPoly <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv_rest
    · rw [hv_rest.2.2.2]; exact Nat.pow_pos (by decide)
    · exact Nat.lt_trans hv_rest.2.2 hlt
  let Q' : ShamirQuery := ShamirQuery.mk qs f isPoly stepIdx xs coeffIdx bitIdx
  have hv_bool : Q'.validBool = true :=
    (ShamirQuery.validBool_eq_true_iff Q').mpr ⟨hxs_len, hxs_lt, hv_rest⟩
  dsimp only [encodeShamirQuery, encodeShamirHdr]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [decodeShamirQuery, unframeWord_frameWord]
  simp only [decodeQBF_encodeQBF]
  rw [takeNatField_encode hstep_lt]
  simp only
  rw [decodeNatVec_encode_of_len qs.length (shamirWordBits f) xs hxs_len hxs_lt]
  simp only
  rw [takeNatField_encode hcoeff_lt]
  simp only
  rw [takeNatField_encode hbit_lt]
  simp only [all_eq_false_replicate, Bool.true_and,
    show (ShamirQuery.mk qs f isPoly stepIdx xs coeffIdx bitIdx).validBool = true from hv_bool, ↓reduceIte]

theorem decodeShamirQuery_sound {y : Word} {Q : ShamirQuery} (h : decodeShamirQuery y = some Q) :
    y = encodeShamirQuery y.length Q.qs Q.f Q.isPoly Q.stepIdx Q.xs Q.coeffIdx Q.bitIdx ∧
      shamirHdrLen Q.f ≤ y.length ∧ Q.Valid := by
  unfold decodeShamirQuery at h
  rcases hu : unframeWord y with _ | ⟨qbfBytes, rest0⟩
  · simp [hu] at h
  · simp only [hu] at h
    rcases hq : decodeQBF qbfBytes with _ | ⟨qs, f⟩
    · simp [hq] at h
    · simp only [hq] at h
      cases rest0 with
      | nil => simp at h
      | cons isPoly rest1 =>
        simp only at h
        rcases hs : takeNatField (shamirStepBits qs) rest1 with _ | ⟨stepIdx, rest2⟩
        · simp [hs] at h
        · simp only [hs] at h
          rcases hv : decodeNatVec qs.length (shamirWordBits f) rest2 with _ | ⟨xs, rest3⟩
          · simp [hv] at h
          · simp only [hv] at h
            rcases hc : takeNatField (shamirCoeffBits f) rest3 with _ | ⟨coeffIdx, rest4⟩
            · simp [hc] at h
            · simp only [hc] at h
              rcases hb : takeNatField (shamirBitIdxBits f) rest4 with _ | ⟨bitIdx, pad⟩
              · simp [hb] at h
              · simp only [hb] at h
                split_ifs at h with hok
                · cases h
                  simp only [Bool.and_eq_true] at hok
                  have hy := unframeWord_sound hu
                  have hqbf := decodeQBF_sound hq
                  have hs' := takeNatField_sound hs
                  have hv' := decodeNatVec_sound qs.length (shamirWordBits f) rest2 xs rest3 hv
                  have hc' := takeNatField_sound hc
                  have hb' := takeNatField_sound hb
                  have hpad_eq := eq_replicate_of_all_eq_false pad hok.1
                  have hvalid := (ShamirQuery.validBool_eq_true_iff _).mp hok.2
                  have hy_eq : y = encodeShamirHdr qs f isPoly stepIdx xs coeffIdx bitIdx ++
                      List.replicate pad.length false := by
                    rw [hy, hqbf, hs'.1, hv'.1, hc'.1, hb'.1, ← hpad_eq]
                    simp [encodeShamirHdr, List.append_assoc]
                  have hhdr : (encodeShamirHdr qs f isPoly stepIdx xs coeffIdx bitIdx).length =
                      shamirHdrLen f :=
                    encodeShamirHdr_length qs f isPoly stepIdx xs hv'.2.1 coeffIdx bitIdx
                  have hlen : y.length = shamirHdrLen f + pad.length := by
                    rw [hy_eq, List.length_append, hhdr, List.length_replicate]
                  have hpad_le : shamirHdrLen f ≤ y.length := by omega
                  refine ⟨?_, hpad_le, hvalid⟩
                  dsimp only [encodeShamirQuery]
                  rw [hhdr, show y.length - shamirHdrLen f = pad.length by omega]
                  exact hy_eq

/-- Convert `xs : List Nat` to `Fin n → Nat`. -/
def listToFinFun {n : Nat} (xs : List Nat) (i : Fin n) : Nat := xs.getD i.1 0

/-- Update the `v`-th entry of `xs : List Nat` to `val`. -/
def listUpd : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: xs, 0, val => val :: xs
  | x :: xs, v + 1, val => x :: listUpd xs v val

theorem listUpd_length (xs : List Nat) (v val : Nat) : (listUpd xs v val).length = xs.length := by
  induction xs generalizing v with
  | nil => simp [listUpd]
  | cons _ _ ih =>
    cases v with
    | zero => simp [listUpd]
    | succ v => simp [listUpd, ih]

theorem listUpd_mem_lt {xs : List Nat} {B : Nat} (hxs : ∀ x ∈ xs, x < B)
    {val : Nat} (hval : val < B) (v : Nat) :
    ∀ y ∈ listUpd xs v val, y < B := by
  induction xs generalizing v with
  | nil => intro y hy; cases hy
  | cons x xs ih =>
    cases v with
    | zero =>
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hval
      · exact hxs y (by simp [hy'])
    | succ v =>
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hxs y (by simp)
      · exact ih (fun z hz => hxs z (by simp [hz])) v y hy'

theorem listToFinFun_listUpd {n : Nat} {xs : List Nat} (hxs : xs.length = n) (v val : Nat) :
    listToFinFun (n := n) (listUpd xs v val) = finUpd (listToFinFun xs) v val := by
  funext i
  simp only [listToFinFun, finUpd]
  have hgetD : ∀ (l : List Nat) (idx k : Nat),
      (listUpd l k val).getD idx 0 = if idx < l.length ∧ idx = k then val else l.getD idx 0 := by
    intro l
    induction l with
    | nil => intro idx k; simp [listUpd]
    | cons a l ih =>
      intro idx k
      cases k with
      | zero =>
        cases idx <;> simp [listUpd]
      | succ k =>
        cases idx with
        | zero => simp [listUpd]
        | succ idx =>
          simp only [listUpd, List.length_cons, Nat.succ_lt_succ_iff, Nat.succ_inj]
          simpa using ih idx k
  have hi : i.1 < xs.length := hxs ▸ i.isLt
  rw [hgetD]
  split_ifs with h1 h2
  · rfl
  · omega
  · omega
  · rfl

/-- Truth-value QBF / Shamir-polynomial bit language `tvQBF` (purely `PSPACE`). -/
def tvQBF (y : Word) : Bool :=
  match decodeShamirQuery y with
  | none => false
  | some Q =>
    if !Q.isPoly then evalQBF Q.qs Q.f
    else
      let e := shamirExp Q.f
      let ops := shamirOps Q.qs
      let v := (ops.getD Q.stepIdx (ShamirOp.lin 0)).var
      let poly := evalOpsGFPoly e (ops.drop (Q.stepIdx + 1)) Q.f (listToFinFun Q.xs) v
      (poly.getD Q.coeffIdx 0).testBit Q.bitIdx

/-- Reconstruct a `w`-bit integer from `w` Boolean bit queries. -/
def bitsToNat : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | w + 1, f => (if f 0 then 1 else 0) + 2 * bitsToNat w (fun j => f (j + 1))

theorem bitsToNat_lt (w : Nat) (f : Nat → Bool) : bitsToNat w f < 2 ^ w := by
  induction w generalizing f with
  | zero => simp [bitsToNat]
  | succ w ih =>
    simp only [bitsToNat, Nat.pow_succ]
    have hih := ih (fun j => f (j + 1))
    cases f 0 <;> simp <;> omega

theorem bitsToNat_testBit_eq {w a : Nat} (ha : a < 2 ^ w) :
    bitsToNat w (fun j => a.testBit j) = a := by
  induction w generalizing a with
  | zero =>
    simp only [Nat.pow_zero] at ha
    have : a = 0 := by omega
    subst this; rfl
  | succ w ih =>
    rw [Nat.pow_succ] at ha
    simp only [bitsToNat]
    have hdiv := ih (a := a / 2) (by omega)
    have htb : (fun j => a.testBit (j + 1)) = (fun j => (a / 2).testBit j) := by
      funext j; exact (Nat.testBit_div_two a j).symm
    rw [htb, hdiv]
    have hm : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases hm with hm | hm
    · have htb0 : a.testBit 0 = false := by simp [Nat.testBit_zero, hm]
      simp [htb0]; omega
    · have htb0 : a.testBit 0 = true := by simp [Nat.testBit_zero, hm]
      simp [htb0]; omega

theorem bitsToNat_congr (w : Nat) {f₁ f₂ : Nat → Bool} (h : ∀ j < w, f₁ j = f₂ j) :
    bitsToNat w f₁ = bitsToNat w f₂ := by
  induction w generalizing f₁ f₂ with
  | zero => rfl
  | succ w ih =>
    simp only [bitsToNat, h 0 (Nat.succ_pos w),
      ih (fun j hj => h (j + 1) (Nat.succ_lt_succ hj))]

theorem evalGFPoly_eq_of_getD_eq (e : Nat) (p q : List Nat)
    (h : ∀ i, p.getD i 0 = q.getD i 0) (x : Nat) :
    evalGFPoly e p x = evalGFPoly e q x := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => rfl
    | cons b bs ihq =>
      have hb0 : b = 0 := by simpa using (h 0).symm
      have hrest : ∀ i, ([] : List Nat).getD i 0 = bs.getD i 0 := fun i => by
        simpa using h (i + 1)
      simp only [evalGFPoly, hb0, gfReduce_of_lt e 0 (Nat.pow_pos (by decide)), Nat.zero_xor,
        ← ihq hrest, gfMul_zero_right]
  | cons a as ihp =>
    cases q with
    | nil =>
      have ha0 : a = 0 := by simpa using h 0
      have hrest : ∀ i, as.getD i 0 = ([] : List Nat).getD i 0 := fun i => by
        simpa using h (i + 1)
      simp only [evalGFPoly, ha0, gfReduce_of_lt e 0 (Nat.pow_pos (by decide)), Nat.zero_xor,
        ihp [] hrest, gfMul_zero_right]
    | cons b bs =>
      have hab : a = b := by simpa using h 0
      have hrest : ∀ i, as.getD i 0 = bs.getD i 0 := fun i => by
        simpa using h (i + 1)
      simp only [evalGFPoly, hab, ihp bs hrest]

/-- Read a degree-`≤ D` polynomial over `GF(2^wLen)` from oracle `O : Word → Bool`. -/
def readPolyFromOracle (padLen : Nat) (qs : List Bool) (f : FiniteSearch.Formula qs.length)
    (stepIdx : Nat) (xs : List Nat) (O : Word → Bool) : List Nat :=
  let D := max 2 f.mass
  let wLen := shamirWordBits f
  (List.range (D + 1)).map fun cIdx =>
    bitsToNat wLen fun bIdx =>
      O (encodeShamirQuery padLen qs f true stepIdx xs cIdx bIdx)

theorem readPolyFromOracle_length (padLen : Nat) (qs : List Bool)
    (f : FiniteSearch.Formula qs.length) (stepIdx : Nat) (xs : List Nat) (O : Word → Bool) :
    (readPolyFromOracle padLen qs f stepIdx xs O).length = max 2 f.mass + 1 := by
  simp [readPolyFromOracle]

theorem readPolyFromOracle_mem_lt (padLen : Nat) (qs : List Bool)
    (f : FiniteSearch.Formula qs.length) (stepIdx : Nat) (xs : List Nat) (O : Word → Bool) :
    ∀ c ∈ readPolyFromOracle padLen qs f stepIdx xs O, c < 2 ^ shamirWordBits f := by
  intro c hc
  simp only [readPolyFromOracle, List.mem_map] at hc
  obtain ⟨_, _, rfl⟩ := hc
  exact bitsToNat_lt _ _

/-- Single-round Shamir identity equation check (`∀`, `∃`, or `L_v`). -/
def shamirOpStepOk (e : Nat) (op : ShamirOp) (xs : List Nat) (claim : Nat) (p : List Nat) : Bool :=
  let p0 := evalGFPoly e p 0
  let p1 := evalGFPoly e p 1
  match op with
  | .quant false _ => decide (gfMul e p0 p1 = claim)
  | .quant true _ => decide ((1 ^^^ gfMul e (1 ^^^ p0) (1 ^^^ p1)) = claim)
  | .lin v =>
    let xv := gfReduce e (xs.getD v 0)
    decide ((gfMul e (1 ^^^ xv) p0 ^^^ gfMul e xv p1) = claim)

/-- Recursive multi-round Shamir sumcheck/self-checker against an oracle `O : Word → Bool`. -/
def shamirLoopCheck (padLen : Nat) (qs : List Bool) (f : FiniteSearch.Formula qs.length)
    (O : Word → Bool) :
    Nat → List ShamirOp → List Nat → Nat → Word → Bool
  | _, [], xs, claim, _ =>
    decide (claim = arithEval (shamirExp f) f (listToFinFun xs))
  | stepIdx, op :: rest, xs, claim, r =>
    let e := shamirExp f
    let wLen := serretDeg e
    let p := readPolyFromOracle padLen qs f stepIdx xs O
    if !shamirOpStepOk e op xs claim p then false
    else
      let rVal := wordToNat (r.take wLen)
      let nextClaim := evalGFPoly e p rVal
      let nextXs := listUpd xs op.var rVal
      shamirLoopCheck padLen qs f O (stepIdx + 1) rest nextXs nextClaim (r.drop wLen)

/-- Polynomial-time oracle-backed Shamir self-checker on word `y` using random coins `r`. -/
def shamirCheckWithOracle (y : Word) (O : Word → Bool) (r : Word) : Bool :=
  match decodeShamirQuery y with
  | none => false
  | some Q =>
    let e := shamirExp Q.f
    let wLen := serretDeg e
    let ops := shamirOps Q.qs
    if !Q.isPoly then
      shamirLoopCheck y.length Q.qs Q.f O 0 ops (List.replicate Q.qs.length 0) 1 r
    else
      let p := readPolyFromOracle y.length Q.qs Q.f Q.stepIdx Q.xs O
      if !(p.getD Q.coeffIdx 0).testBit Q.bitIdx then false
      else
        let rVal := wordToNat (r.take wLen)
        let nextClaim := evalGFPoly e p rVal
        let nextXs := listUpd Q.xs (ops.getD Q.stepIdx (ShamirOp.lin 0)).var rVal
        shamirLoopCheck y.length Q.qs Q.f O (Q.stepIdx + 1) (ops.drop (Q.stepIdx + 1))
          nextXs nextClaim (r.drop wLen)

/-- Polynomial-time circuit-backed Shamir self-checker (`AM` verifier candidate). -/
def shamirSelfCheck (y : Word) (C : OracleCircuit.Circuit) (r : Word) : Bool :=
  decide C.WellFormed && decide (C.varCount = y.length) &&
    shamirCheckWithOracle y (evalPure C) r

/-- General abstraction of an instance-checkable slice with `100%` honest completeness
and `1/3` adversarial soundness over `mr := cr * (|y| + 1) ^ kr` random bits. -/
def InstanceCheckableSlice (L : Word → Bool)
    (Check : Word → OracleCircuit.Circuit → Word → Bool) (cr kr : Nat) : Prop :=
  ∀ y : Word,
    let mr := cr * (y.length + 1) ^ kr
    (L y = true → ∀ C : OracleCircuit.Circuit,
      C.WellFormed → C.varCount = y.length →
      (∀ z : Word, z.length = y.length → evalPure C z = L z) →
      ∀ r ∈ wordsOfLen mr, Check y C r = true) ∧
    (L y = false → ∀ C : OracleCircuit.Circuit,
      3 * ((wordsOfLen mr).filter fun r => Check y C r).length ≤ 2 ^ mr)

private theorem sum_map_le_of_good_bad {α : Type} (xs : List α) (isBad : α → Bool)
    (f : α → Nat) (B₁ B₂ : Nat)
    (hbad : ∀ x ∈ xs, f x ≤ B₁) (hgood : ∀ x ∈ xs, isBad x = false → f x ≤ B₂) :
    (xs.map f).sum ≤ (xs.filter isBad).length * B₁ + xs.length * B₂ := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun z hz => hbad z (by simp [hz])) (fun z hz hnz => hgood z (by simp [hz]) hnz)
    have hfx := hbad x (by simp)
    cases hbx : isBad x
    · have hfg := hgood x (by simp) hbx
      simp only [List.map_cons, List.sum_cons, List.filter_cons, hbx, Bool.false_eq_true,
        ↓reduceIte, List.length_cons, Nat.succ_mul]
      omega
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, hbx, ↓reduceIte,
        List.length_cons, Nat.succ_mul]
      omega

private theorem sum_map_mul_right {α : Type} (xs : List α) (f : α → Nat) (c : Nat) :
    (xs.map fun x => f x * c).sum = (xs.map f).sum * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

private theorem drop_drop_succ_eq {α : Type} :
    ∀ (l : List α) (k : Nat) (x : α) (rest : List α),
      l.drop k = x :: rest → l.drop (k + 1) = rest ∧ ∃ hk : k < l.length, l[k]'hk = x
  | [], _, _, _, h => by simp at h
  | a :: as, 0, x, rest, h => by
    simp only [List.drop_zero, List.cons.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, Nat.succ_pos _, rfl⟩
  | _ :: as, k + 1, x, rest, h => by
    simp only [List.drop_succ_cons] at h ⊢
    obtain ⟨hd, hk, hget⟩ := drop_drop_succ_eq as k x rest h
    exact ⟨hd, Nat.succ_lt_succ hk, hget⟩

private theorem shamirOpStepOk_iff {n : Nat} (e : Nat) (op : ShamirOp) (rest : List ShamirOp)
    (f : FiniteSearch.Formula n) {xs : List Nat} (hxs : xs.length = n) (claim : Nat) (p : List Nat)
    (hp0 : evalGFPoly e p 0 = evalOps e rest f (finUpd (listToFinFun xs) op.var 0))
    (hp1 : evalGFPoly e p 1 = evalOps e rest f (finUpd (listToFinFun xs) op.var 1)) :
    shamirOpStepOk e op xs claim p = true ↔
      evalOps e (op :: rest) f (listToFinFun xs) = claim := by
  cases op with
  | quant isExists v =>
    cases isExists <;> simp only [shamirOpStepOk, ShamirOp.var] at hp0 hp1 ⊢ <;>
      simp only [evalOps, ← hp0, ← hp1, decide_eq_true_eq]
  | lin v =>
    have hxv : gfReduce e (xs.getD v 0) = finGet e (listToFinFun (n := n) xs) v := by
      by_cases hvn : v < n
      · simp only [finGet, hvn, ↓reduceDIte, listToFinFun]
      · have hge : xs.length ≤ v := by omega
        rw [List.getD_eq_default xs 0 hge, gfReduce_of_lt e 0 (Nat.pow_pos (by decide))]
        simp [finGet, hvn]
    simp only [ShamirOp.var] at hp0 hp1
    simp only [shamirOpStepOk, evalOps, decide_eq_true_eq, ← hp0, ← hp1, hxv]

private theorem list_getD_eq_getElem {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length) (d : α) :
    xs.getD i d = xs[i]'hi := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem readPolyFromOracle_eq_truePoly {padLen : Nat} {qs : List Bool}
    {f : FiniteSearch.Formula qs.length} {O : Word → Bool}
    (hO : ∀ z : Word, z.length = padLen → O z = tvQBF z)
    (hpad : shamirHdrLen f ≤ padLen) {stepIdx : Nat} (hstep : stepIdx < (shamirOps qs).length)
    {xs : List Nat} (hxs_len : xs.length = qs.length)
    (hxs_lt : ∀ x ∈ xs, x < 2 ^ shamirWordBits f) :
    let e := shamirExp f
    let ops := shamirOps qs
    let v := (ops[stepIdx]'hstep).var
    let P := evalOpsGFPoly e (ops.drop (stepIdx + 1)) f (listToFinFun xs) v
    ∀ i : Nat, (readPolyFromOracle padLen qs f stepIdx xs O).getD i 0 = P.getD i 0 := by
  intro e ops v P i
  let D := max 2 f.mass
  let wLen := shamirWordBits f
  have hdeg : opDegBound (ops.drop (stepIdx + 1)) f v ≤ D :=
    shamirOps_deg_le qs f stepIdx hstep
  have hPlen : P.length ≤ D + 1 :=
    le_trans (evalOpsGFPoly_length_le e (ops.drop (stepIdx + 1)) f (listToFinFun xs) v) (Nat.succ_le_succ hdeg)
  have hPmem : ∀ c ∈ P, c < 2 ^ wLen :=
    evalOpsGFPoly_mem_lt e (ops.drop (stepIdx + 1)) f (listToFinFun xs) v
  by_cases hi : i < D + 1
  · have hgetR : (readPolyFromOracle padLen qs f stepIdx xs O).getD i 0 =
        bitsToNat wLen fun bIdx =>
          O (encodeShamirQuery padLen qs f true stepIdx xs i bIdx) := by
      simp only [readPolyFromOracle, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by simp only [List.length_map, List.length_range]; exact hi)]
      simp only [List.getElem_map, List.getElem_range, Option.getD_some]
      rfl
    rw [hgetR]
    have hPi_lt : P.getD i 0 < 2 ^ wLen := by
      by_cases hiP : i < P.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiP, Option.getD_some]
        exact hPmem _ (List.getElem_mem hiP)
      · rw [List.getD_eq_default P 0 (Nat.le_of_not_lt hiP)]
        exact Nat.pow_pos (by decide)
    rw [← bitsToNat_testBit_eq hPi_lt]
    refine bitsToNat_congr wLen fun bIdx hbIdx => ?_
    have hQvalid : (ShamirQuery.mk qs f true stepIdx xs i bIdx).Valid := by
      refine ⟨hxs_len, hxs_lt, ?_⟩
      simp only [↓reduceIte]
      exact ⟨hstep, by omega, hbIdx⟩
    have hlenQ := encodeShamirQuery_length hxs_len hpad (isPoly := true) (stepIdx := stepIdx)
      (coeffIdx := i) (bitIdx := bIdx)
    rw [hO _ hlenQ]
    simp only [tvQBF]
    rw [decodeShamirQuery_encodeShamirQuery hQvalid hpad]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [list_getD_eq_getElem (shamirOps qs) hstep (ShamirOp.lin 0)]
  · have hlenR : (readPolyFromOracle padLen qs f stepIdx xs O).length = D + 1 :=
      readPolyFromOracle_length padLen qs f stepIdx xs O
    rw [List.getD_eq_default _ 0 (by omega), List.getD_eq_default P 0 (by omega)]

private theorem shamirLoopCheck_complete {padLen : Nat} {qs : List Bool}
    {f : FiniteSearch.Formula qs.length} {O : Word → Bool}
    (hO : ∀ z : Word, z.length = padLen → O z = tvQBF z)
    (hpad : shamirHdrLen f ≤ padLen) :
    ∀ (rem : List ShamirOp) (stepIdx : Nat) (xs : List Nat) (claim : Nat) (r : Word),
      rem = (shamirOps qs).drop stepIdx →
      xs.length = qs.length →
      (∀ x ∈ xs, x < 2 ^ shamirWordBits f) →
      claim = evalOps (shamirExp f) rem f (listToFinFun xs) →
      shamirLoopCheck padLen qs f O stepIdx rem xs claim r = true
  | [], _, xs, claim, _, _, _, _, hclaim => by
    unfold shamirLoopCheck
    simp only [evalOps] at hclaim ⊢
    exact decide_eq_true hclaim
  | op :: rest, stepIdx, xs, claim, r, hrem, hxs_len, hxs_lt, hclaim => by
    obtain ⟨hdrop, hstep, hget⟩ := drop_drop_succ_eq (shamirOps qs) stepIdx op rest hrem.symm
    let e := shamirExp f
    let wLen := serretDeg e
    let p := readPolyFromOracle padLen qs f stepIdx xs O
    let truePoly := evalOpsGFPoly e rest f (listToFinFun xs) op.var
    have hgetD : ∀ i, p.getD i 0 = truePoly.getD i 0 := by
      have htmp := readPolyFromOracle_eq_truePoly hO hpad hstep hxs_len hxs_lt
      simpa [p, truePoly, hget, ← hdrop] using htmp
    have hpeval : ∀ T < 2 ^ wLen, evalGFPoly e p T = evalOps e rest f (finUpd (listToFinFun xs) op.var T) := by
      intro T hT
      rw [evalGFPoly_eq_of_getD_eq e p truePoly hgetD T]
      exact evalOpsGFPoly_eval e rest f (listToFinFun xs) op.var T hT
    have h01 : shamirOpStepOk e op xs claim p = true :=
      (shamirOpStepOk_iff e op rest f hxs_len claim p
        (hpeval 0 (Nat.pow_pos (by decide)))
        (hpeval 1 (one_lt_serretPow e))).mpr hclaim.symm
    unfold shamirLoopCheck
    dsimp only
    rw [h01]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hrVal_lt : wordToNat (r.take wLen) < 2 ^ wLen := by
      have ht : (r.take wLen).length ≤ wLen := List.length_take_le _ _
      exact lt_of_lt_of_le (wordToNat_lt _) (Nat.pow_le_pow_right (by decide) ht)
    refine shamirLoopCheck_complete hO hpad rest (stepIdx + 1)
      (listUpd xs op.var (wordToNat (r.take wLen))) (evalGFPoly e p (wordToNat (r.take wLen)))
      (r.drop wLen) hdrop.symm (by rw [listUpd_length]; exact hxs_len)
      (listUpd_mem_lt hxs_lt hrVal_lt _) ?_
    rw [listToFinFun_listUpd hxs_len]
    exact hpeval _ hrVal_lt

private theorem shamir_step_rootsW_le (e D : Nat) (p truePoly : List Nat)
    (hPlen : p.length ≤ D + 1) (hTlen : truePoly.length ≤ D + 1)
    (hPmem : ∀ c ∈ p, c < 2 ^ serretDeg e) (hTmem : ∀ c ∈ truePoly, c < 2 ^ serretDeg e)
    (hdiff : ∃ i, p.getD i 0 ≠ truePoly.getD i 0) :
    ((wordsOfLen (serretDeg e)).filter fun r₀ =>
      evalGFPoly e p (wordToNat r₀) == evalGFPoly e truePoly (wordToNat r₀)).length ≤ D := by
  have hroots := gfPoly_eq_roots_le_deg e D p truePoly hPlen hTlen hPmem hTmem hdiff
  rw [filter_wordsOfLen_eq_range]
  have hcong : ((List.range (2 ^ serretDeg e)).filter fun n =>
      evalGFPoly e p (wordToNat (natToWord (serretDeg e) n)) ==
        evalGFPoly e truePoly (wordToNat (natToWord (serretDeg e) n))).length =
      ((List.range (2 ^ serretDeg e)).filter fun x =>
        evalGFPoly e p x == evalGFPoly e truePoly x).length := by
    congr 1
    refine List.filter_congr fun n hn => ?_
    rw [wordToNat_natToWord (List.mem_range.mp hn)]
  rw [hcong]
  exact hroots

private theorem shamir_step_sum_bound (wLen mr restLen D : Nat) (stepP isBad : Word → Bool)
    (hmr_split : wLen + (mr - wLen) = mr)
    (hrootsW : ((wordsOfLen wLen).filter isBad).length ≤ D)
    (hgood : ∀ r₀ ∈ wordsOfLen wLen, isBad r₀ = false →
      ((wordsOfLen (mr - wLen)).filter fun r' => stepP (r₀ ++ r')).length * 2 ^ wLen ≤
        restLen * D * 2 ^ (mr - wLen)) :
    ((wordsOfLen mr).filter stepP).length * 2 ^ wLen ≤ (1 + restLen) * D * 2 ^ mr := by
  have hsum : ((wordsOfLen mr).filter stepP).length =
      ((wordsOfLen wLen).map fun r₀ =>
        ((wordsOfLen (mr - wLen)).filter fun r' => stepP (r₀ ++ r')).length).sum := by
    conv_lhs => rw [← hmr_split]
    exact filter_wordsOfLen_add_sum wLen (mr - wLen) stepP
  rw [hsum, ← sum_map_mul_right]
  have hbad : ∀ r₀ ∈ wordsOfLen wLen,
      ((wordsOfLen (mr - wLen)).filter fun r' => stepP (r₀ ++ r')).length * 2 ^ wLen ≤ 2 ^ mr := by
    intro r₀ _
    have hle1 : ((wordsOfLen (mr - wLen)).filter fun r' => stepP (r₀ ++ r')).length ≤ 2 ^ (mr - wLen) := by
      rw [← wordsOfLen_length (mr - wLen)]
      exact List.length_filter_le _ _
    calc
      _ ≤ 2 ^ (mr - wLen) * 2 ^ wLen := Nat.mul_le_mul_right _ hle1
      _ = 2 ^ ((mr - wLen) + wLen) := (Nat.pow_add 2 (mr - wLen) wLen).symm
      _ = 2 ^ mr := by rw [Nat.add_comm, hmr_split]
  have hbound := sum_map_le_of_good_bad (wordsOfLen wLen) isBad
    (fun r₀ => ((wordsOfLen (mr - wLen)).filter fun r' => stepP (r₀ ++ r')).length * 2 ^ wLen)
    (2 ^ mr) (restLen * D * 2 ^ (mr - wLen)) hbad hgood
  have hpow_mr : 2 ^ wLen * 2 ^ (mr - wLen) = 2 ^ mr := by rw [← Nat.pow_add, hmr_split]
  have hterm : 2 ^ wLen * (restLen * D * 2 ^ (mr - wLen)) = restLen * D * 2 ^ mr := by
    calc
      2 ^ wLen * (restLen * D * 2 ^ (mr - wLen))
        = (restLen * D) * (2 ^ wLen * 2 ^ (mr - wLen)) := by
          rw [Nat.mul_comm (2 ^ wLen), Nat.mul_assoc, Nat.mul_comm (2 ^ (mr - wLen)) (2 ^ wLen)]
      _ = restLen * D * 2 ^ mr := by rw [hpow_mr]
  calc
    ((wordsOfLen wLen).map fun r₀ =>
        ((wordsOfLen (mr - wLen)).filter fun r' => stepP (r₀ ++ r')).length * 2 ^ wLen).sum
      ≤ ((wordsOfLen wLen).filter isBad).length * 2 ^ mr +
          (wordsOfLen wLen).length * (restLen * D * 2 ^ (mr - wLen)) := hbound
    _ ≤ D * 2 ^ mr + 2 ^ wLen * (restLen * D * 2 ^ (mr - wLen)) := by
        rw [wordsOfLen_length]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ hrootsW) (Nat.le_refl _)
    _ = D * 2 ^ mr + restLen * D * 2 ^ mr := by rw [hterm]
    _ = (1 + restLen) * D * 2 ^ mr := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]

private theorem shamirLoopCheck_sound {padLen : Nat} {qs : List Bool}
    {f : FiniteSearch.Formula qs.length} (O : Word → Bool) :
    ∀ (rem : List ShamirOp) (stepIdx : Nat) (xs : List Nat) (claim mr : Nat),
      rem = (shamirOps qs).drop stepIdx →
      xs.length = qs.length →
      (∀ x ∈ xs, x < 2 ^ shamirWordBits f) →
      claim ≠ evalOps (shamirExp f) rem f (listToFinFun xs) →
      rem.length * shamirWordBits f ≤ mr →
      ((wordsOfLen mr).filter fun r =>
        shamirLoopCheck padLen qs f O stepIdx rem xs claim r).length * 2 ^ shamirWordBits f ≤
          rem.length * max 2 f.mass * 2 ^ mr
  | [], stepIdx, xs, claim, _, _, _, _, hne, _ => by
    have hf : ∀ r, shamirLoopCheck padLen qs f O stepIdx [] xs claim r = false := fun r => by
      unfold shamirLoopCheck
      simp only [evalOps] at hne ⊢
      exact decide_eq_false hne
    simp [hf]
  | op :: rest, stepIdx, xs, claim, mr, hrem, hxs_len, hxs_lt, hne, hmr => by
    obtain ⟨hdrop, hstep, hget⟩ := drop_drop_succ_eq (shamirOps qs) stepIdx op rest hrem.symm
    let e := shamirExp f
    let wLen := shamirWordBits f
    let D := max 2 f.mass
    let p := readPolyFromOracle padLen qs f stepIdx xs O
    by_cases hok : shamirOpStepOk e op xs claim p
    · let truePoly := evalOpsGFPoly e rest f (listToFinFun xs) op.var
      have hdeg : opDegBound rest f op.var ≤ D := by
        rw [← hget, ← hdrop]
        exact shamirOps_deg_le qs f stepIdx hstep
      have hTlen : truePoly.length ≤ D + 1 :=
        le_trans (evalOpsGFPoly_length_le e rest f (listToFinFun xs) op.var) (Nat.succ_le_succ hdeg)
      have hPlen : p.length ≤ D + 1 := by
        rw [readPolyFromOracle_length]
      have hPmem : ∀ c ∈ p, c < 2 ^ wLen := readPolyFromOracle_mem_lt _ _ _ _ _ _
      have hTmem : ∀ c ∈ truePoly, c < 2 ^ wLen :=
        evalOpsGFPoly_mem_lt e rest f (listToFinFun xs) op.var
      have hdiff : ∃ i, p.getD i 0 ≠ truePoly.getD i 0 := by
        by_contra hsame
        have hsame' : ∀ i, p.getD i 0 = truePoly.getD i 0 := fun i => by
          by_contra hneq; exact hsame ⟨i, hneq⟩
        have hpeval : ∀ T < 2 ^ wLen, evalGFPoly e p T = evalOps e rest f (finUpd (listToFinFun xs) op.var T) := by
          intro T hT
          rw [evalGFPoly_eq_of_getD_eq e p truePoly hsame' T]
          exact evalOpsGFPoly_eval e rest f (listToFinFun xs) op.var T hT
        have heq := (shamirOpStepOk_iff e op rest f hxs_len claim p
          (hpeval 0 (Nat.pow_pos (by decide)))
          (hpeval 1 (one_lt_serretPow e))).mp hok
        exact hne heq.symm
      have hrootsW := shamir_step_rootsW_le e D p truePoly hPlen hTlen hPmem hTmem hdiff
      have hmr' : rest.length * wLen + wLen ≤ mr := by
        have h' : (op :: rest).length * wLen ≤ mr := hmr
        simp only [List.length_cons, Nat.succ_mul] at h'
        exact h'
      have hmr_split : wLen + (mr - wLen) = mr := by omega
      have hmr_rest : rest.length * wLen ≤ mr - wLen := by omega
      let stepP : Word → Bool := fun r =>
        shamirLoopCheck padLen qs f O stepIdx (op :: rest) xs claim r
      let isBad : Word → Bool := fun r₀ =>
        evalGFPoly e p (wordToNat r₀) == evalGFPoly e truePoly (wordToNat r₀)
      have hgood : ∀ r₀ ∈ wordsOfLen wLen, isBad r₀ = false →
          ((wordsOfLen (mr - wLen)).filter fun r' => stepP (r₀ ++ r')).length * 2 ^ wLen ≤
            rest.length * D * 2 ^ (mr - wLen) := by
        intro r₀ hr₀ hnot
        have hr₀_len : r₀.length = wLen := (mem_wordsOfLen_iff wLen r₀).mp hr₀
        have hr₀_len' : r₀.length = serretDeg (shamirExp f) := hr₀_len
        have hr₀_lt : wordToNat r₀ < 2 ^ wLen := hr₀_len ▸ wordToNat_lt r₀
        have hstep_eq : ∀ r' : Word, stepP (r₀ ++ r') =
            shamirLoopCheck padLen qs f O (stepIdx + 1) rest
              (listUpd xs op.var (wordToNat r₀)) (evalGFPoly e p (wordToNat r₀)) r' := fun r' => by
          change shamirLoopCheck padLen qs f O stepIdx (op :: rest) xs claim (r₀ ++ r') = _
          conv_lhs =>
            unfold shamirLoopCheck
            dsimp only
          rw [hok]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [List.take_left' hr₀_len', List.drop_left' hr₀_len']
        simp_rw [hstep_eq]
        have hneq_next : evalGFPoly e p (wordToNat r₀) ≠
            evalOps (shamirExp f) rest f (listToFinFun (listUpd xs op.var (wordToNat r₀))) := by
          rw [listToFinFun_listUpd hxs_len, ← evalOpsGFPoly_eval e rest f (listToFinFun xs) op.var (wordToNat r₀) hr₀_lt]
          simpa [isBad, beq_iff_eq] using hnot
        exact shamirLoopCheck_sound O rest (stepIdx + 1) (listUpd xs op.var (wordToNat r₀))
          (evalGFPoly e p (wordToNat r₀)) (mr - wLen) hdrop.symm (by rw [listUpd_length]; exact hxs_len)
          (listUpd_mem_lt hxs_lt hr₀_lt _) hneq_next hmr_rest
      simpa only [List.length_cons, Nat.add_comm rest.length 1] using
        shamir_step_sum_bound wLen mr rest.length D stepP isBad hmr_split hrootsW hgood
    · have hf : ∀ r : Word, shamirLoopCheck padLen qs f O stepIdx (op :: rest) xs claim r = false :=
        fun r => by
          unfold shamirLoopCheck
          dsimp only
          rw [Bool.eq_false_iff.mpr hok]
          rfl
      simp [hf]

private theorem formula_mass_le_encodeBody_length :
    ∀ {n : Nat} (f : FiniteSearch.Formula n), f.mass ≤ (SATCertificate.encodeBody f).length
  | _, .falsum => by simp [FiniteSearch.Formula.mass, SATCertificate.encodeBody]
  | _, .var i => by simp [FiniteSearch.Formula.mass, SATCertificate.encodeBody, SATCertificate.unary_length]
  | _, .conj a b => by
    have ha := formula_mass_le_encodeBody_length a
    have hb := formula_mass_le_encodeBody_length b
    simp only [FiniteSearch.Formula.mass, SATCertificate.encodeBody, List.length_append, List.length_cons]
    omega
  | _, .neg a => by
    have ha := formula_mass_le_encodeBody_length a
    simp only [FiniteSearch.Formula.mass, SATCertificate.encodeBody, List.length_append]
    simp only [List.length_cons, List.length_nil]
    omega

private theorem succ_le_two_pow_local (n : Nat) : n + 1 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by decide)
    rw [Nat.pow_succ]
    omega

private theorem shamir_mr_bound {y : Word} {Q : ShamirQuery} (hQ : decodeShamirQuery y = some Q) :
    (shamirOps Q.qs).length * shamirWordBits Q.f ≤ 20 * (y.length + 1) ^ 3 := by
  obtain ⟨hy, _, _⟩ := decodeShamirQuery_sound hQ
  set L := (encodeQBF Q.qs Q.f).length
  have hL_frame : 2 * L + 1 ≤ y.length := by
    have h1 : (frameWord (encodeQBF Q.qs Q.f)).length ≤ y.length := by
      have hhdr : shamirHdrLen Q.f ≤ y.length := (decodeShamirQuery_sound hQ).2.1
      dsimp only [shamirHdrLen] at hhdr
      omega
    rwa [frameWord_length] at h1
  have hL_pos : 3 ≤ L := by
    simp only [L, encodeQBF, List.length_append, SATCertificate.unary_length]
    have hb := SATCertificate.encodeBody_length_ge_two Q.f
    omega
  have hLy : L + 1 ≤ y.length := by omega
  have hqs_lt : Q.qs.length + 1 ≤ L := by
    simp only [L, encodeQBF, List.length_append, SATCertificate.unary_length]
    have hb := SATCertificate.encodeBody_length_ge_two Q.f
    omega
  have hmass_le : Q.f.mass ≤ L := by
    simp only [L, encodeQBF, List.length_append]
    exact le_trans (formula_mass_le_encodeBody_length Q.f) (Nat.le_add_left _ _)
  set T := (shamirOps Q.qs).length
  set D := max 2 Q.f.mass
  have hT_le : T ≤ L ^ 2 := le_trans (shamirOps_length_le Q.qs) (Nat.pow_le_pow_left hqs_lt 2)
  have hD_le : D ≤ L + 1 := by omega
  set B := 3 * (T * D + 1)
  have hB_le : B ≤ 12 * (L + 1) ^ 3 := by
    have h1 : T * D ≤ L ^ 2 * (L + 1) := Nat.mul_le_mul hT_le hD_le
    have h2 : L ^ 2 * (L + 1) ≤ (L + 1) ^ 2 * (L + 1) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ L) 2)
    have h3 : (L + 1) ^ 2 * (L + 1) = (L + 1) ^ 3 := (Nat.pow_succ (L + 1) 2).symm
    have h4 : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have hTD : T * D ≤ (L + 1) ^ 3 := h3 ▸ le_trans h1 h2
    calc
      B = 3 * (T * D + 1) := rfl
      _ ≤ 3 * ((L + 1) ^ 3 + (L + 1) ^ 3) := Nat.mul_le_mul_left 3 (Nat.add_le_add hTD h4)
      _ ≤ 12 * (L + 1) ^ 3 := by omega
  have hw_pow : 2 ^ shamirWordBits Q.f ≤ max 4 (B ^ 3) := serretExpFor_ub B
  have hL2 : L + 1 ≤ 2 ^ (L + 1) := succ_le_two_pow_local L
  have hB3_le : B ^ 3 ≤ 2 ^ (11 + 9 * (L + 1)) := by
    calc
      B ^ 3 ≤ (12 * (L + 1) ^ 3) ^ 3 := Nat.pow_le_pow_left hB_le 3
      _ = 12 ^ 3 * ((L + 1) ^ 3) ^ 3 := by rw [Nat.mul_pow]
      _ = 1728 * (L + 1) ^ 9 := by
        rw [← Nat.pow_mul, show (12 ^ 3 : Nat) = 1728 by decide, show 3 * 3 = 9 by decide]
      _ ≤ 2 ^ 11 * (2 ^ (L + 1)) ^ 9 :=
        Nat.mul_le_mul (by decide : 1728 ≤ 2 ^ 11) (Nat.pow_le_pow_left hL2 9)
      _ = 2 ^ 11 * 2 ^ (9 * (L + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm (L + 1) 9]
      _ = 2 ^ (11 + 9 * (L + 1)) := (Nat.pow_add 2 11 _).symm
  have h4_le : 4 ≤ 2 ^ (11 + 9 * (L + 1)) := by
    calc
      (4 : Nat) = 2 ^ 2 := rfl
      _ ≤ 2 ^ (11 + 9 * (L + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
  have hw_le_pow : 2 ^ shamirWordBits Q.f ≤ 2 ^ (11 + 9 * (L + 1)) :=
    le_trans hw_pow (max_le h4_le hB3_le)
  have hw_le : shamirWordBits Q.f ≤ 11 + 9 * (L + 1) :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hw_le_pow
  have hw_y : shamirWordBits Q.f ≤ 20 * (y.length + 1) := by omega
  calc
    T * shamirWordBits Q.f ≤ L ^ 2 * (20 * (y.length + 1)) := Nat.mul_le_mul hT_le hw_y
    _ ≤ (y.length + 1) ^ 2 * (20 * (y.length + 1)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
    _ = 20 * ((y.length + 1) ^ 2 * (y.length + 1)) := by
      rw [Nat.mul_left_comm ((y.length + 1) ^ 2) 20 (y.length + 1)]
    _ = 20 * (y.length + 1) ^ 3 := by rw [← Nat.pow_succ]

/-- **Constructive `tvQBF` Instance-Checkability Theorem (zero `LEM`):**
`shamirSelfCheck` verifies `tvQBF` using `20 * (|y| + 1)^3` random coins with `100%` completeness
for honest circuits and `< 1/3` adversarial soundness over all well-formed circuits. -/
theorem tvQBF_instanceCheckable :
    InstanceCheckableSlice tvQBF shamirSelfCheck 20 3 := by
  intro y
  let mr := 20 * (y.length + 1) ^ 3
  constructor
  · intro htv C hwf hvc hcomp r hr
    simp only [shamirSelfCheck, decide_eq_true hwf, decide_eq_true hvc, Bool.true_and]
    rcases hQ : decodeShamirQuery y with _ | Q
    · simp [tvQBF, hQ] at htv
    · obtain ⟨_, hpad, hvalid⟩ := decodeShamirQuery_sound hQ
      rcases hvalid with ⟨hxs_len, hxs_lt, hv_rest⟩
      unfold shamirCheckWithOracle
      rw [hQ]
      dsimp only
      have hcomp_pad : ∀ z : Word, z.length = y.length → evalPure C z = tvQBF z := hcomp
      cases hp : Q.isPoly
      · simp only [Bool.not_false, ↓reduceIte] at htv ⊢
        simp only [tvQBF, hQ, hp, Bool.not_false, ↓reduceIte] at htv
        refine shamirLoopCheck_complete hcomp_pad hpad (shamirOps Q.qs) 0
          (List.replicate Q.qs.length 0) 1 r rfl (by simp) (fun _ h => by
            rcases List.mem_replicate.mp h with ⟨_, rfl⟩; exact Nat.pow_pos (by decide)) ?_
        have hfun : ∀ xs : Fin Q.qs.length → Nat,
            evalOps (shamirExp Q.f) (shamirOps Q.qs) Q.f xs = if evalQBF Q.qs Q.f then 1 else 0 :=
          evalOps_shamirOps_eq_evalQBF (shamirExp Q.f) Q.qs Q.f
        rw [hfun, htv]
        rfl
      · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv_rest ⊢
        simp only [tvQBF, hQ, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htv
        rcases hv_rest with ⟨hstep, _, hbIdx⟩
        let e := shamirExp Q.f
        let wLen := shamirWordBits Q.f
        let ops := shamirOps Q.qs
        let v := (ops[Q.stepIdx]'hstep).var
        let truePoly := evalOpsGFPoly e (ops.drop (Q.stepIdx + 1)) Q.f (listToFinFun Q.xs) v
        let p := readPolyFromOracle y.length Q.qs Q.f Q.stepIdx Q.xs (evalPure C)
        have hgetD : ∀ i, p.getD i 0 = truePoly.getD i 0 :=
          readPolyFromOracle_eq_truePoly hcomp_pad hpad hstep hxs_len hxs_lt
        have hget_eq : (shamirOps Q.qs).getD Q.stepIdx (ShamirOp.lin 0) = ops[Q.stepIdx]'hstep :=
          list_getD_eq_getElem (shamirOps Q.qs) hstep (ShamirOp.lin 0)
        have hbit : (p.getD Q.coeffIdx 0).testBit Q.bitIdx = true := by
          rw [hgetD]
          have hvar := congrArg ShamirOp.var hget_eq
          dsimp only [truePoly, v, ops, e]
          rw [← hvar]
          exact htv
        rw [hbit]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hget_eq]
        have hrVal_lt : wordToNat (r.take wLen) < 2 ^ wLen := by
          have ht : (r.take wLen).length ≤ wLen := List.length_take_le _ _
          exact lt_of_lt_of_le (wordToNat_lt _) (Nat.pow_le_pow_right (by decide) ht)
        refine shamirLoopCheck_complete hcomp_pad hpad (ops.drop (Q.stepIdx + 1)) (Q.stepIdx + 1)
          (listUpd Q.xs v (wordToNat (r.take wLen))) (evalGFPoly e p (wordToNat (r.take wLen)))
          (r.drop wLen) rfl (by rw [listUpd_length]; exact hxs_len)
          (listUpd_mem_lt hxs_lt hrVal_lt _) ?_
        rw [listToFinFun_listUpd hxs_len, evalGFPoly_eq_of_getD_eq e p truePoly hgetD]
        exact evalOpsGFPoly_eval e (ops.drop (Q.stepIdx + 1)) Q.f (listToFinFun Q.xs) v _ hrVal_lt
  · intro htv C
    rcases hQ : decodeShamirQuery y with _ | Q
    · have hf : ∀ r : Word, shamirSelfCheck y C r = false := fun r => by
        simp [shamirSelfCheck, shamirCheckWithOracle, hQ]
      simp [hf]
    · obtain ⟨_, _, hvalid⟩ := decodeShamirQuery_sound hQ
      rcases hvalid with ⟨hxs_len, hxs_lt, hv_rest⟩
      have hmr_bound : (shamirOps Q.qs).length * shamirWordBits Q.f ≤ mr :=
        shamir_mr_bound hQ
      let e := shamirExp Q.f
      let wLen := shamirWordBits Q.f
      let D := max 2 Q.f.mass
      let ops := shamirOps Q.qs
      have h3TD : 3 * (ops.length * D) ≤ 2 ^ wLen := by
        have hB := serretExpFor_ge (3 * (ops.length * D + 1))
        change 3 * (ops.length * D + 1) ≤ 2 ^ wLen at hB
        omega
      have hw_pos : 0 < 2 ^ wLen := Nat.pow_pos (by decide)
      have h_core : ((wordsOfLen mr).filter fun r => shamirCheckWithOracle y (evalPure C) r).length * 2 ^ wLen ≤
          ops.length * D * 2 ^ mr := by
        cases hp : Q.isPoly
        · simp only [hp] at hv_rest
          simp only [tvQBF, hQ, hp, Bool.not_false, ↓reduceIte] at htv
          have hcheck_eq : ∀ r, shamirCheckWithOracle y (evalPure C) r =
              shamirLoopCheck y.length Q.qs Q.f (evalPure C) 0 ops (List.replicate Q.qs.length 0) 1 r := fun r => by
            unfold shamirCheckWithOracle
            rw [hQ]
            dsimp only
            simp only [hp, Bool.not_false, ↓reduceIte]
            rfl
          simp_rw [hcheck_eq]
          refine shamirLoopCheck_sound (evalPure C) ops 0 (List.replicate Q.qs.length 0) 1 mr
            rfl (by simp) (fun _ h => by
              rcases List.mem_replicate.mp h with ⟨_, rfl⟩; exact Nat.pow_pos (by decide))
            ?_ hmr_bound
          rw [evalOps_shamirOps_eq_evalQBF, htv]
          decide
        · simp only [hp, ↓reduceIte] at hv_rest
          simp only [tvQBF, hQ, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htv
          rcases hv_rest with ⟨hstep, hcoeff, hbIdx⟩
          let v := (ops[Q.stepIdx]'hstep).var
          have hget_eq : (shamirOps Q.qs).getD Q.stepIdx (ShamirOp.lin 0) = ops[Q.stepIdx]'hstep :=
            list_getD_eq_getElem (shamirOps Q.qs) hstep (ShamirOp.lin 0)
          let p := readPolyFromOracle y.length Q.qs Q.f Q.stepIdx Q.xs (evalPure C)
          by_cases hbit : (p.getD Q.coeffIdx 0).testBit Q.bitIdx = true
          · let truePoly := evalOpsGFPoly e (ops.drop (Q.stepIdx + 1)) Q.f (listToFinFun Q.xs) v
            have hdeg : opDegBound (ops.drop (Q.stepIdx + 1)) Q.f v ≤ D :=
              shamirOps_deg_le Q.qs Q.f Q.stepIdx hstep
            have hTlen : truePoly.length ≤ D + 1 :=
              le_trans (evalOpsGFPoly_length_le e (ops.drop (Q.stepIdx + 1)) Q.f (listToFinFun Q.xs) v)
                (Nat.succ_le_succ hdeg)
            have hPlen : p.length ≤ D + 1 := by rw [readPolyFromOracle_length]
            have hPmem : ∀ c ∈ p, c < 2 ^ wLen := readPolyFromOracle_mem_lt _ _ _ _ _ _
            have hTmem : ∀ c ∈ truePoly, c < 2 ^ wLen :=
              evalOpsGFPoly_mem_lt e (ops.drop (Q.stepIdx + 1)) Q.f (listToFinFun Q.xs) v
            have hdiff : ∃ i, p.getD i 0 ≠ truePoly.getD i 0 := by
              refine ⟨Q.coeffIdx, fun heq => ?_⟩
              have htb := congrArg (fun n => n.testBit Q.bitIdx) heq
              rw [hbit] at htb
              have htv' : (truePoly.getD Q.coeffIdx 0).testBit Q.bitIdx = false := by
                have hvar := congrArg ShamirOp.var hget_eq
                dsimp only [truePoly, v, ops, e]
                rw [← hvar]
                exact htv
              rw [htv'] at htb
              cases htb
            have hrootsW := shamir_step_rootsW_le e D p truePoly hPlen hTlen hPmem hTmem hdiff
            have h1 : 1 ≤ ops.length := Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) hstep
            have hw_ops : wLen ≤ ops.length * wLen := by
              simpa only [Nat.one_mul] using Nat.mul_le_mul_right wLen h1
            have hmr_split : wLen + (mr - wLen) = mr :=
              Nat.add_sub_cancel' (Nat.le_trans hw_ops hmr_bound)
            have hrem_drop : (ops.drop (Q.stepIdx + 1)).length ≤ ops.length - 1 := by
              rw [List.length_drop]
              exact Nat.sub_le_sub_left (Nat.succ_le_succ (Nat.zero_le _)) _
            have hmr_rest : (ops.drop (Q.stepIdx + 1)).length * wLen ≤ mr - wLen := by
              calc
                (ops.drop (Q.stepIdx + 1)).length * wLen ≤ (ops.length - 1) * wLen :=
                  Nat.mul_le_mul_right wLen hrem_drop
                _ = ops.length * wLen - 1 * wLen := Nat.sub_mul ops.length 1 wLen
                _ ≤ mr - wLen := by rw [Nat.one_mul]; exact Nat.sub_le_sub_right hmr_bound wLen
            let stepP : Word → Bool := fun r => shamirCheckWithOracle y (evalPure C) r
            let isBad : Word → Bool := fun r₀ =>
              evalGFPoly e p (wordToNat r₀) == evalGFPoly e truePoly (wordToNat r₀)
            have hgood : ∀ r₀ ∈ wordsOfLen wLen, isBad r₀ = false →
                ((wordsOfLen (mr - wLen)).filter fun r' => stepP (r₀ ++ r')).length * 2 ^ wLen ≤
                  (ops.drop (Q.stepIdx + 1)).length * D * 2 ^ (mr - wLen) := by
              intro r₀ hr₀ hnot
              have hr₀_len : r₀.length = wLen := (mem_wordsOfLen_iff wLen r₀).mp hr₀
              have hr₀_len' : r₀.length = serretDeg (shamirExp Q.f) := hr₀_len
              have hr₀_lt : wordToNat r₀ < 2 ^ wLen := hr₀_len ▸ wordToNat_lt r₀
              have hstep_eq : ∀ r' : Word, stepP (r₀ ++ r') =
                  shamirLoopCheck y.length Q.qs Q.f (evalPure C) (Q.stepIdx + 1) (ops.drop (Q.stepIdx + 1))
                    (listUpd Q.xs v (wordToNat r₀)) (evalGFPoly e p (wordToNat r₀)) r' := fun r' => by
                change shamirCheckWithOracle y (evalPure C) (r₀ ++ r') = _
                unfold shamirCheckWithOracle
                rw [hQ]
                dsimp only
                simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rw [hbit, hget_eq]
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rw [List.take_left' hr₀_len', List.drop_left' hr₀_len']
              simp_rw [hstep_eq]
              have hneq_next : evalGFPoly e p (wordToNat r₀) ≠
                  evalOps (shamirExp Q.f) (ops.drop (Q.stepIdx + 1)) Q.f
                    (listToFinFun (listUpd Q.xs v (wordToNat r₀))) := by
                rw [listToFinFun_listUpd hxs_len, ← evalOpsGFPoly_eval e (ops.drop (Q.stepIdx + 1))
                  Q.f (listToFinFun Q.xs) v (wordToNat r₀) hr₀_lt]
                simpa [isBad, beq_iff_eq] using hnot
              exact shamirLoopCheck_sound (evalPure C) (ops.drop (Q.stepIdx + 1)) (Q.stepIdx + 1)
                (listUpd Q.xs v (wordToNat r₀)) (evalGFPoly e p (wordToNat r₀)) (mr - wLen) rfl
                (by rw [listUpd_length]; exact hxs_len) (listUpd_mem_lt hxs_lt hr₀_lt _) hneq_next hmr_rest
            exact le_trans
              (shamir_step_sum_bound wLen mr (ops.drop (Q.stepIdx + 1)).length D stepP isBad hmr_split hrootsW hgood)
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
          · have hfalse : ∀ r, shamirCheckWithOracle y (evalPure C) r = false := fun r => by
              unfold shamirCheckWithOracle
              rw [hQ]
              dsimp only
              simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [Bool.eq_false_iff.mpr hbit]
              rfl
            simp [hfalse]
      have hsub_len : ((wordsOfLen mr).filter fun r => shamirSelfCheck y C r).length ≤
          ((wordsOfLen mr).filter fun r => shamirCheckWithOracle y (evalPure C) r).length := by
        have hfl : ∀ (l : List Word) (p q : Word → Bool), (∀ x, p x = true → q x = true) →
            (l.filter p).length ≤ (l.filter q).length := by
          intro l p q hpq
          induction l with
          | nil => simp
          | cons a as ih =>
            simp only [List.filter_cons]
            cases hpa : p a
            · cases hqa : q a <;> simp [ih]
              omega
            · rw [hpq a hpa]; simp [ih]
        refine hfl (wordsOfLen mr) _ _ fun r hr => ?_
        exact (by simpa [shamirSelfCheck, Bool.and_eq_true] using hr :
          (C.WellFormed ∧ C.varCount = y.length) ∧ shamirCheckWithOracle y (evalPure C) r = true).2
      have hmul : 3 * ((wordsOfLen mr).filter fun r => shamirSelfCheck y C r).length * 2 ^ wLen ≤
          2 ^ mr * 2 ^ wLen := by
        calc
          3 * ((wordsOfLen mr).filter fun r => shamirSelfCheck y C r).length * 2 ^ wLen
            ≤ 3 * (((wordsOfLen mr).filter fun r => shamirCheckWithOracle y (evalPure C) r).length * 2 ^ wLen) := by
              rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ hsub_len)
          _ ≤ 3 * (ops.length * D * 2 ^ mr) := Nat.mul_le_mul_left 3 h_core
          _ = 3 * (ops.length * D) * 2 ^ mr := by simp only [Nat.mul_assoc]
          _ ≤ 2 ^ wLen * 2 ^ mr := Nat.mul_le_mul_right _ h3TD
          _ = 2 ^ mr * 2 ^ wLen := Nat.mul_comm _ _
      exact Nat.le_of_mul_le_mul_right hmul hw_pos

end ShamirSelfChecker

/-! ## Part 3: Variable-Table Kannan Circuit Synthesis `kannanQBF` (zero `LEM`) -/

section KannanSynthGadgets

/-- Derived formula combinators over `FiniteSearch.Formula V`. -/
def fTrue {V : Nat} : FiniteSearch.Formula V := .neg .falsum
def fDisj {V : Nat} (a b : FiniteSearch.Formula V) : FiniteSearch.Formula V :=
  .neg (.conj (.neg a) (.neg b))
def fImpl {V : Nat} (a b : FiniteSearch.Formula V) : FiniteSearch.Formula V :=
  fDisj (.neg a) b
def fIff {V : Nat} (a b : FiniteSearch.Formula V) : FiniteSearch.Formula V :=
  .conj (fImpl a b) (fImpl b a)
def fXor {V : Nat} (a b : FiniteSearch.Formula V) : FiniteSearch.Formula V :=
  fDisj (.conj a (.neg b)) (.conj (.neg a) b)

def fAndList {V : Nat} : List (FiniteSearch.Formula V) → FiniteSearch.Formula V
  | [] => fTrue
  | f :: fs => .conj f (fAndList fs)

def fOrList {V : Nat} : List (FiniteSearch.Formula V) → FiniteSearch.Formula V
  | [] => .falsum
  | f :: fs => fDisj f (fOrList fs)

@[simp] theorem eval_fTrue {V : Nat} (τ : Fin V → Bool) : (fTrue (V := V)).eval τ = true := rfl
@[simp] theorem eval_fDisj {V : Nat} (a b : FiniteSearch.Formula V) (τ : Fin V → Bool) :
    (fDisj a b).eval τ = (a.eval τ || b.eval τ) := by
  cases ha : a.eval τ <;> cases hb : b.eval τ <;>
    simp [fDisj, FiniteSearch.Formula.eval, ha, hb]
@[simp] theorem eval_fImpl {V : Nat} (a b : FiniteSearch.Formula V) (τ : Fin V → Bool) :
    (fImpl a b).eval τ = (!a.eval τ || b.eval τ) := by
  simp [fImpl, FiniteSearch.Formula.eval]
@[simp] theorem eval_fIff {V : Nat} (a b : FiniteSearch.Formula V) (τ : Fin V → Bool) :
    (fIff a b).eval τ = (a.eval τ == b.eval τ) := by
  cases ha : a.eval τ <;> cases hb : b.eval τ <;>
    simp [fIff, FiniteSearch.Formula.eval, ha, hb]
@[simp] theorem eval_fXor {V : Nat} (a b : FiniteSearch.Formula V) (τ : Fin V → Bool) :
    (fXor a b).eval τ = xor (a.eval τ) (b.eval τ) := by
  cases ha : a.eval τ <;> cases hb : b.eval τ <;>
    simp [fXor, FiniteSearch.Formula.eval, ha, hb]

theorem eval_fAndList {V : Nat} (fs : List (FiniteSearch.Formula V)) (τ : Fin V → Bool) :
    (fAndList fs).eval τ = true ↔ ∀ f ∈ fs, f.eval τ = true := by
  induction fs with
  | nil => simp [fAndList]
  | cons f fs ih =>
    simp only [fAndList, FiniteSearch.Formula.eval, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hf, hfs⟩ g hg
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact hf
      · exact hfs g hg'
    · intro h
      exact ⟨h f (by simp), fun g hg => h g (by simp [hg])⟩

theorem eval_fOrList {V : Nat} (fs : List (FiniteSearch.Formula V)) (τ : Fin V → Bool) :
    (fOrList fs).eval τ = true ↔ ∃ f ∈ fs, f.eval τ = true := by
  induction fs with
  | nil => simp [fOrList, FiniteSearch.Formula.eval]
  | cons f fs ih =>
    simp only [fOrList, eval_fDisj, Bool.or_eq_true, ih]
    constructor
    · rintro (hf | ⟨g, hg, hgt⟩)
      · exact ⟨f, by simp, hf⟩
      · exact ⟨g, by simp [hg], hgt⟩
    · rintro ⟨g, hg, hgt⟩
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact Or.inl hgt
      · exact Or.inr ⟨g, hg', hgt⟩

theorem mass_fDisj {V : Nat} (a b : FiniteSearch.Formula V) :
    (fDisj a b).mass = a.mass + b.mass + 4 := by
  simp only [fDisj, FiniteSearch.Formula.mass]
  omega

theorem mass_fImpl {V : Nat} (a b : FiniteSearch.Formula V) :
    (fImpl a b).mass = a.mass + b.mass + 5 := by
  simp only [fImpl, mass_fDisj, FiniteSearch.Formula.mass]
  omega

theorem mass_fIff {V : Nat} (a b : FiniteSearch.Formula V) :
    (fIff a b).mass = 2 * a.mass + 2 * b.mass + 11 := by
  simp only [fIff, FiniteSearch.Formula.mass, mass_fImpl]
  omega

theorem mass_fXor {V : Nat} (a b : FiniteSearch.Formula V) :
    (fXor a b).mass = 2 * a.mass + 2 * b.mass + 8 := by
  simp only [fXor, mass_fDisj, FiniteSearch.Formula.mass]
  omega

theorem mass_fAndList_le {V : Nat} (fs : List (FiniteSearch.Formula V)) (B : Nat)
    (h : ∀ f ∈ fs, f.mass ≤ B) :
    (fAndList fs).mass ≤ fs.length * (B + 1) + 2 := by
  induction fs with
  | nil => simp [fAndList, fTrue, FiniteSearch.Formula.mass]
  | cons f fs ih =>
    have hf := h f (by simp)
    have hfs := ih fun g hg => h g (by simp [hg])
    simp only [fAndList, FiniteSearch.Formula.mass, List.length_cons, Nat.succ_mul]
    omega

theorem mass_fOrList_le {V : Nat} (fs : List (FiniteSearch.Formula V)) (B : Nat)
    (h : ∀ f ∈ fs, f.mass ≤ B) :
    (fOrList fs).mass ≤ fs.length * (B + 4) + 1 := by
  induction fs with
  | nil => simp [fOrList, FiniteSearch.Formula.mass]
  | cons f fs ih =>
    have hf := h f (by simp)
    have hfs := ih fun g hg => h g (by simp [hg])
    simp only [fOrList, mass_fDisj, List.length_cons, Nat.succ_mul]
    omega

/-- Safe variable reference: `var i` if `i < V`, else `.falsum`. -/
def fVarSafe (V i : Nat) : FiniteSearch.Formula V :=
  if h : i < V then .var ⟨i, h⟩ else .falsum

@[simp] theorem eval_fVarSafe {V i : Nat} (h : i < V) (τ : Fin V → Bool) :
    (fVarSafe V i).eval τ = τ ⟨i, h⟩ := by
  simp [fVarSafe, h, FiniteSearch.Formula.eval]

theorem mass_fVarSafe_le (V i : Nat) : (fVarSafe V i).mass ≤ 2 := by
  dsimp only [fVarSafe]
  split_ifs <;> simp [FiniteSearch.Formula.mass]

/-- Formula asserting that at most one of `[0 .. w-1]` is `true` (`pairwise ¬(x_i ∧ x_j)`). -/
def fAtMostOne {V : Nat} (w : Nat) (x : Nat → FiniteSearch.Formula V) : FiniteSearch.Formula V :=
  fAndList ((List.range w).flatMap fun i =>
    ((List.range i).map fun j => .neg (.conj (x j) (x i))))

/-- Formula asserting that exactly one of `[0 .. w-1]` is `true`. -/
def fExactOne {V : Nat} (w : Nat) (x : Nat → FiniteSearch.Formula V) : FiniteSearch.Formula V :=
  .conj (fOrList ((List.range w).map x)) (fAtMostOne w x)

theorem eval_fAtMostOne {V : Nat} (w : Nat) (x : Nat → FiniteSearch.Formula V) (τ : Fin V → Bool) :
    (fAtMostOne w x).eval τ = true ↔
      ∀ i j, j < i → i < w → (x j).eval τ = true → (x i).eval τ = false := by
  simp only [fAtMostOne, eval_fAndList, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · intro h i j hji hiw hj
    have hmem : ∃ a < w, ∃ b < a, FiniteSearch.Formula.neg (FiniteSearch.Formula.conj (x b) (x a)) =
        FiniteSearch.Formula.neg (FiniteSearch.Formula.conj (x j) (x i)) := ⟨i, hiw, j, hji, rfl⟩
    have hv := h (.neg (.conj (x j) (x i))) hmem
    simp only [FiniteSearch.Formula.eval, hj, Bool.true_and, Bool.not_eq_true'] at hv
    exact hv
  · intro h f ⟨i, hiw, j, hji, hfeq⟩
    subst hfeq
    simp only [FiniteSearch.Formula.eval]
    cases hj : (x j).eval τ
    · simp
    · have hi := h i j hji hiw hj
      simp [hi]

theorem eval_fExactOne {V : Nat} (w : Nat) (x : Nat → FiniteSearch.Formula V) (τ : Fin V → Bool) :
    (fExactOne w x).eval τ = true ↔
      ∃ i, i < w ∧ ∀ j < w, (x j).eval τ = decide (j = i) := by
  simp only [fExactOne, FiniteSearch.Formula.eval, Bool.and_eq_true, eval_fOrList,
    eval_fAtMostOne, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨⟨g, ⟨i, hiw, rfl⟩, hxi⟩, hamo⟩
    refine ⟨i, hiw, fun j hjw => ?_⟩
    rcases Nat.lt_trichotomy j i with hji | rfl | hij
    · simp [Nat.ne_of_lt hji]
      by_contra hjt
      have := hamo i j hji hiw (by simpa using hjt)
      simp [this] at hxi
    · simp [hxi]
    · simp [Nat.ne_of_gt hij]
      exact hamo j i hij hjw hxi
  · rintro ⟨i, hiw, huniq⟩
    refine ⟨⟨x i, ⟨i, hiw, rfl⟩, by simpa using huniq i hiw⟩, fun i' j' hj'i' hi'w hj't => ?_⟩
    have hi'eq := huniq i' hi'w
    have hj'eq := huniq j' (Nat.lt_trans hj'i' hi'w)
    rw [hj'eq, decide_eq_true_eq] at hj't
    subst hj't
    simp [hi'eq, Nat.ne_of_gt hj'i']

theorem mass_fExactOne_le {V : Nat} (w : Nat) (x : Nat → FiniteSearch.Formula V) (B : Nat)
    (hx : ∀ i < w, (x i).mass ≤ B) :
    (fExactOne w x).mass ≤ 2 * ((w + 1) * (w + 1) * (2 * B + 5)) + 4 := by
  have h1 : (fOrList ((List.range w).map x)).mass ≤ w * (B + 4) + 1 := by
    have hm := mass_fOrList_le ((List.range w).map x) B fun g hg => by
      simp only [List.mem_map, List.mem_range] at hg
      obtain ⟨i, hi, rfl⟩ := hg
      exact hx i hi
    simpa only [List.length_map, List.length_range] using hm
  have hlen2 : ((List.range w).flatMap fun i =>
      (List.range i).map fun j => FiniteSearch.Formula.neg (.conj (x j) (x i))).length ≤ w * w := by
    have hgen : ∀ l : List Nat, (∀ i ∈ l, i < w) →
        (l.flatMap fun i => (List.range i).map fun j => FiniteSearch.Formula.neg (.conj (x j) (x i))).length ≤
          l.length * w := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        have ha : a < w := hl a (by simp)
        have has := ih fun b hb => hl b (by simp [hb])
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
          List.length_cons, Nat.succ_mul]
        omega
    have := hgen (List.range w) fun i hi => List.mem_range.mp hi
    simpa only [List.length_range] using this
  have h2 : (fAtMostOne w x).mass ≤ (w * w) * (2 * B + 3) + 2 := by
    have hm := mass_fAndList_le
      ((List.range w).flatMap fun i => (List.range i).map fun j => .neg (.conj (x j) (x i)))
      (2 * B + 2) fun g hg => by
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hg
        obtain ⟨i, hiw, j, hji, rfl⟩ := hg
        have hi := hx i hiw
        have hj := hx j (Nat.lt_trans hji hiw)
        simp only [FiniteSearch.Formula.mass]
        omega
    calc
      (fAtMostOne w x).mass ≤ _ * (2 * B + 2 + 1) + 2 := hm
      _ ≤ (w * w) * (2 * B + 3) + 2 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen2) 2
  simp only [fExactOne, FiniteSearch.Formula.mass]
  have hw1 : w ≤ (w + 1) * (w + 1) := by
    calc w ≤ w + 1 := Nat.le_succ w
      _ ≤ (w + 1) * (w + 1) := Nat.le_mul_self _
  have hww : w * w ≤ (w + 1) * (w + 1) := Nat.mul_le_mul (Nat.le_succ w) (Nat.le_succ w)
  have hpart1 : w * (B + 4) ≤ (w + 1) * (w + 1) * (2 * B + 5) := by
    have : w * (B + 4) ≤ w * (2 * B + 5) := Nat.mul_le_mul_left w (by omega)
    exact le_trans this (Nat.mul_le_mul_right _ hw1)
  have hpart2 : (w * w) * (2 * B + 3) ≤ (w + 1) * (w + 1) * (2 * B + 5) :=
    Nat.mul_le_mul hww (by omega)
  calc
    1 + (fOrList ((List.range w).map x)).mass + (fAtMostOne w x).mass
      ≤ 1 + (w * (B + 4) + 1) + ((w * w) * (2 * B + 3) + 2) :=
        Nat.add_le_add (Nat.add_le_add_left h1 1) h2
    _ ≤ 2 * ((w + 1) * (w + 1) * (2 * B + 5)) + 4 := by omega

/-- Constant `B`-bit equality constraint `x = c`. -/
def fEqConst {V : Nat} (B : Nat) (x : Nat → FiniteSearch.Formula V) (c : Nat) : FiniteSearch.Formula V :=
  fAndList ((List.range B).map fun b => if c.testBit b then x b else .neg (x b))

theorem eval_fEqConst {V : Nat} (B : Nat) (x : Nat → FiniteSearch.Formula V) (c : Nat)
    (τ : Fin V → Bool) :
    (fEqConst B x c).eval τ = true ↔ ∀ b < B, (x b).eval τ = c.testBit b := by
  simp only [fEqConst, eval_fAndList, List.mem_map, List.mem_range]
  constructor
  · intro h b hb
    have hmem : ∃ b' < B, (if c.testBit b' then x b' else .neg (x b')) =
        (if c.testBit b then x b else .neg (x b)) := ⟨b, hb, rfl⟩
    have hv := h _ hmem
    cases hc : c.testBit b <;> simp [hc, FiniteSearch.Formula.eval] at hv ⊢ <;> exact hv
  · intro h f ⟨b, hb, hfeq⟩
    subst hfeq
    have hb_eq := h b hb
    cases hc : c.testBit b <;> simp [hc, hb_eq, FiniteSearch.Formula.eval]

theorem mass_fEqConst_le {V : Nat} (B : Nat) (x : Nat → FiniteSearch.Formula V) (c M : Nat)
    (hx : ∀ b < B, (x b).mass ≤ M) :
    (fEqConst B x c).mass ≤ B * (M + 2) + 2 := by
  have hm := mass_fAndList_le ((List.range B).map fun b => if c.testBit b then x b else .neg (x b)) (M + 1)
    fun g hg => by
      simp only [List.mem_map, List.mem_range] at hg
      obtain ⟨b, hb, rfl⟩ := hg
      have hxb := hx b hb
      cases c.testBit b <;> simp [FiniteSearch.Formula.mass] <;> omega
  dsimp only [fEqConst]
  simpa only [List.length_map, List.length_range] using hm

theorem bitsToNat_succ_right (k : Nat) (f : Nat → Bool) :
    bitsToNat (k + 1) f = bitsToNat k f + (if f k then 2 ^ k else 0) := by
  induction k generalizing f with
  | zero => simp [bitsToNat]
  | succ k ih =>
    conv_lhs => unfold bitsToNat
    rw [ih (fun j => f (j + 1))]
    conv_rhs => lhs; unfold bitsToNat
    rw [Nat.pow_succ]
    cases f 0 <;> cases f (k + 1) <;> simp <;> omega

/-- `B`-bit ripple-carry adder constraint (`a + b = sum` in `Nat` when `¬ cout (B - 1)`). -/
def fRippleAdd {V : Nat} (B : Nat)
    (a b cout sum : Nat → FiniteSearch.Formula V) : FiniteSearch.Formula V :=
  fAndList ((List.range B).map fun k =>
    let cin := if k = 0 then .falsum else cout (k - 1)
    let abXor := fXor (a k) (b k)
    let sumEq := fIff (sum k) (fXor abXor cin)
    let carryEq := fIff (cout k) (fDisj (.conj (a k) (b k)) (.conj abXor cin))
    .conj sumEq carryEq)

private theorem ripple_sound_bit_arith (a b c : Bool) (P : Nat) :
    (if xor (xor a b) c then P else 0) + (if (a && b) || (xor a b && c) then 2 * P else 0) =
      (if a then P else 0) + (if b then P else 0) + (if c then P else 0) := by
  cases a <;> cases b <;> cases c <;> simp <;> omega

private theorem testBit_eq_decide_pow_le (m P : Nat) (b : Bool) (hm : m < P) :
    b = decide (P ≤ m + if b then P else 0) := by
  cases b <;> simp
  omega

private theorem ripple_complete_step (a₁ a₂ P : Nat) (b₁ b₂ c₀ : Bool)
    (ha₁ : a₁ < P) (ha₂ : a₂ < P) (hc₀ : c₀ = decide (P ≤ a₁ + a₂)) :
    (decide (P ≤ ((a₁ + if b₁ then P else 0) + (a₂ + if b₂ then P else 0)) % (2 * P)) =
      xor (xor b₁ b₂) c₀) ∧
    (decide (2 * P ≤ (a₁ + if b₁ then P else 0) + (a₂ + if b₂ then P else 0)) =
      ((b₁ && b₂) || (xor b₁ b₂ && c₀))) := by
  let sum := (a₁ + if b₁ then P else 0) + (a₂ + if b₂ then P else 0)
  have hlt : sum < 2 * (2 * P) := by dsimp only [sum]; cases b₁ <;> cases b₂ <;> simp <;> omega
  have hmod : sum % (2 * P) = if sum < 2 * P then sum else sum - 2 * P := by
    split_ifs with hs
    · exact Nat.mod_eq_of_lt hs
    · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hs), Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  dsimp only [sum]
  subst hc₀
  cases b₁ <;> cases b₂ <;> by_cases hc : P ≤ a₁ + a₂ <;> simp [hc] <;> split_ifs <;> omega

private theorem cmpConst_step_odd (bx0 : Bool) (rest s : Nat) (hs : s % 2 = 1) :
    (decide (rest < s / 2) || (decide (rest ≤ s / 2) && !bx0)) =
      decide ((if bx0 then 1 else 0) + 2 * rest < s) ∧
    decide (rest ≤ s / 2) = decide ((if bx0 then 1 else 0) + 2 * rest ≤ s) := by
  constructor
  · cases bx0 <;> by_cases hb1 : rest < s / 2 <;> by_cases hb2 : rest ≤ s / 2 <;> simp [hb1, hb2] <;> omega
  · cases bx0 <;> by_cases hb2 : rest ≤ s / 2 <;> simp [hb2] <;> omega

private theorem cmpConst_step_even (bx0 : Bool) (rest s : Nat) (hs : s % 2 = 0) :
    decide (rest < s / 2) = decide ((if bx0 then 1 else 0) + 2 * rest < s) ∧
    (decide (rest < s / 2) || (decide (rest ≤ s / 2) && !bx0)) =
      decide ((if bx0 then 1 else 0) + 2 * rest ≤ s) := by
  constructor
  · cases bx0 <;> by_cases hb1 : rest < s / 2 <;> simp [hb1] <;> omega
  · cases bx0 <;> by_cases hb1 : rest < s / 2 <;> by_cases hb2 : rest ≤ s / 2 <;> simp [hb1, hb2] <;> omega

theorem eval_fRippleAdd {V : Nat} (B : Nat) (a b cout sum : Nat → FiniteSearch.Formula V)
    (τ : Fin V → Bool) :
    (fRippleAdd B a b cout sum).eval τ = true →
      ∀ k ≤ B,
        bitsToNat k (fun j => (sum j).eval τ) +
          (if k = 0 then 0 else if (cout (k - 1)).eval τ then 2 ^ k else 0) =
        bitsToNat k (fun j => (a j).eval τ) + bitsToNat k (fun j => (b j).eval τ) := by
  intro h k hk
  simp only [fRippleAdd, eval_fAndList, List.mem_map, List.mem_range] at h
  induction k with
  | zero => simp [bitsToNat]
  | succ k ih =>
    have hstep := h _ ⟨k, hk, rfl⟩
    have ih' := ih (Nat.le_of_succ_le hk)
    simp only [FiniteSearch.Formula.eval, Bool.and_eq_true, eval_fIff, eval_fXor, eval_fDisj,
      beq_iff_eq] at hstep
    rcases hstep with ⟨hsum, hcout⟩
    have hif : (if k = 0 then FiniteSearch.Formula.falsum else cout (k - 1)).eval τ =
        if k = 0 then false else (cout (k - 1)).eval τ := by
      cases k <;> simp [FiniteSearch.Formula.eval]
    have hs_eq : (sum k).eval τ = xor (xor ((a k).eval τ) ((b k).eval τ))
        (if k = 0 then false else (cout (k - 1)).eval τ) := by
      rw [← hif]; exact hsum
    have hc_eq : (cout k).eval τ =
        (((a k).eval τ && (b k).eval τ) ||
          (xor ((a k).eval τ) ((b k).eval τ) && (if k = 0 then false else (cout (k - 1)).eval τ))) := by
      rw [← hif]; exact hcout
    rw [bitsToNat_succ_right k (fun j => (sum j).eval τ),
      bitsToNat_succ_right k (fun j => (a j).eval τ),
      bitsToNat_succ_right k (fun j => (b j).eval τ)]
    simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte]
    have hbit_arith : (if (sum k).eval τ then 2 ^ k else 0) +
        (if (cout k).eval τ then 2 ^ (k + 1) else 0) =
        (if (a k).eval τ then 2 ^ k else 0) + (if (b k).eval τ then 2 ^ k else 0) +
          (if k = 0 then 0 else if (cout (k - 1)).eval τ then 2 ^ k else 0) := by
      have hif2 : (if (if k = 0 then false else (cout (k - 1)).eval τ) then 2 ^ k else 0) =
          (if k = 0 then 0 else if (cout (k - 1)).eval τ then 2 ^ k else 0) := by by_cases hk0 : k = 0 <;> simp [hk0]
      rw [← hif2, hs_eq, hc_eq, Nat.pow_succ 2 k, Nat.mul_comm (2 ^ k) 2]
      exact ripple_sound_bit_arith ((a k).eval τ) ((b k).eval τ)
        (if k = 0 then false else (cout (k - 1)).eval τ) (2 ^ k)
    omega

theorem eval_fRippleAdd_complete {V : Nat} (B : Nat) (a b cout sum : Nat → FiniteSearch.Formula V)
    (τ : Fin V → Bool) (n₁ n₂ : Nat)
    (ha : ∀ k < B, (a k).eval τ = n₁.testBit k)
    (hb : ∀ k < B, (b k).eval τ = n₂.testBit k)
    (hs : ∀ k < B, (sum k).eval τ = (n₁ + n₂).testBit k)
    (hc : ∀ k < B, (cout k).eval τ = decide (2 ^ (k + 1) ≤ n₁ % 2 ^ (k + 1) + n₂ % 2 ^ (k + 1))) :
    (fRippleAdd B a b cout sum).eval τ = true := by
  simp only [fRippleAdd, eval_fAndList, List.mem_map, List.mem_range]
  intro g ⟨k, hk, hg⟩
  subst hg
  have hs_k := hs k hk
  have ha_k := ha k hk
  have hb_k := hb k hk
  have hc_k := hc k hk
  have hcin : (if k = 0 then FiniteSearch.Formula.falsum else cout (k - 1)).eval τ =
      decide (2 ^ k ≤ n₁ % 2 ^ k + n₂ % 2 ^ k) := by
    cases k with
    | zero => simp [FiniteSearch.Formula.eval, Nat.mod_one]
    | succ k' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact hc k' (Nat.lt_of_succ_lt hk)
  have hmod : ∀ x : Nat, x % 2 ^ (k + 1) = x % 2 ^ k + if x.testBit k then 2 ^ k else 0 := by
    intro x
    have hb0 : x.testBit k = decide ((x / 2 ^ k) % 2 = 1) := by
      simp [Nat.testBit_eq_decide_div_mod_eq]
    have h1 : (x % 2 ^ (k + 1)) / 2 ^ k = (x / 2 ^ k) % 2 := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mod_mul_left_div_self]
    have h2 : (x % 2 ^ (k + 1)) % 2 ^ k = x % 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mod_mul_left_mod]
    have hdiv' : 2 ^ k * ((x / 2 ^ k) % 2) + x % 2 ^ k = x % 2 ^ (k + 1) := by
      rw [← h1, ← h2]
      exact Nat.div_add_mod (x % 2 ^ (k + 1)) (2 ^ k)
    have hm : (x / 2 ^ k) % 2 = 0 ∨ (x / 2 ^ k) % 2 = 1 := by omega
    rw [hb0]
    rcases hm with hm | hm
    · rw [hm] at hdiv'; simp [hm]; omega
    · rw [hm] at hdiv'; simp [hm]; omega
  have hadd_bit : ((n₁ + n₂).testBit k =
      xor (xor (n₁.testBit k) (n₂.testBit k)) (decide (2 ^ k ≤ n₁ % 2 ^ k + n₂ % 2 ^ k))) ∧
      (decide (2 ^ (k + 1) ≤ n₁ % 2 ^ (k + 1) + n₂ % 2 ^ (k + 1)) =
      ((n₁.testBit k && n₂.testBit k) ||
        (xor (n₁.testBit k) (n₂.testBit k) && decide (2 ^ k ≤ n₁ % 2 ^ k + n₂ % 2 ^ k)))) := by
    have hsum_mod : (n₁ + n₂) % 2 ^ (k + 1) = (n₁ % 2 ^ (k + 1) + n₂ % 2 ^ (k + 1)) % 2 ^ (k + 1) :=
      Nat.add_mod n₁ n₂ _
    have hsum_bit : (n₁ + n₂).testBit k = decide (2 ^ k ≤ (n₁ % 2 ^ (k + 1) + n₂ % 2 ^ (k + 1)) % 2 ^ (k + 1)) := by
      have htb := hmod (n₁ + n₂)
      have hlt_pow : (n₁ + n₂) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
      rw [← hsum_mod, htb]
      exact testBit_eq_decide_pow_le ((n₁ + n₂) % 2 ^ k) (2 ^ k) ((n₁ + n₂).testBit k) hlt_pow
    have h1 := hmod n₁
    have h2 := hmod n₂
    have hm1 : n₁ % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hm2 : n₂ % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
    rw [hsum_bit, h1, h2, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
    exact ripple_complete_step (n₁ % 2 ^ k) (n₂ % 2 ^ k) (2 ^ k)
      (n₁.testBit k) (n₂.testBit k) (decide (2 ^ k ≤ n₁ % 2 ^ k + n₂ % 2 ^ k)) hm1 hm2 rfl
  simp only [FiniteSearch.Formula.eval, Bool.and_eq_true, eval_fIff, eval_fXor, eval_fDisj,
    beq_iff_eq, hcin, ha_k, hb_k, hs_k, hc_k]
  exact hadd_bit

theorem mass_fRippleAdd_le {V : Nat} (B : Nat) (a b cout sum : Nat → FiniteSearch.Formula V)
    (M : Nat) (ha : ∀ k < B, (a k).mass ≤ M) (hb : ∀ k < B, (b k).mass ≤ M)
    (hc : ∀ k < B, (cout k).mass ≤ M) (hs : ∀ k < B, (sum k).mass ≤ M) :
    (fRippleAdd B a b cout sum).mass ≤ B * (38 * M + 106) + 2 := by
  have hm := mass_fAndList_le ((List.range B).map fun k =>
      let cin := if k = 0 then FiniteSearch.Formula.falsum else cout (k - 1)
      let abXor := fXor (a k) (b k)
      let sumEq := fIff (sum k) (fXor abXor cin)
      let carryEq := fIff (cout k) (fDisj (.conj (a k) (b k)) (.conj abXor cin))
      .conj sumEq carryEq) (38 * M + 105) fun g hg => by
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨k, hk, rfl⟩ := hg
    have hak := ha k hk
    have hbk := hb k hk
    have hck := hc k hk
    have hsk := hs k hk
    cases k with
    | zero =>
      simp only [↓reduceIte, FiniteSearch.Formula.mass, mass_fIff, mass_fXor, mass_fDisj]
      omega
    | succ k' =>
      have hck' := hc k' (Nat.lt_of_succ_lt hk)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        FiniteSearch.Formula.mass, mass_fIff, mass_fXor, mass_fDisj]
      omega
  dsimp only [fRippleAdd]
  simpa only [List.length_map, List.length_range] using hm

/-- Mutually construct `(x < s, x ≤ s)` for `k`-bit vector `x` against constant `s`. -/
def fCmpConst {V : Nat} : Nat → (Nat → FiniteSearch.Formula V) → Nat →
    FiniteSearch.Formula V × FiniteSearch.Formula V
  | 0, _, s => (if 0 < s then fTrue else .falsum, fTrue)
  | k + 1, x, s =>
    let p := fCmpConst k (fun j => x (j + 1)) (s / 2)
    let x0 := x 0
    if s % 2 = 1 then
      (fDisj p.1 (.conj p.2 (.neg x0)), p.2)
    else
      (p.1, fDisj p.1 (.conj p.2 (.neg x0)))

theorem eval_fCmpConst {V : Nat} (k : Nat) (x : Nat → FiniteSearch.Formula V) (s : Nat)
    (τ : Fin V → Bool) :
    ((fCmpConst k x s).1.eval τ = decide (bitsToNat k (fun j => (x j).eval τ) < s)) ∧
      ((fCmpConst k x s).2.eval τ = decide (bitsToNat k (fun j => (x j).eval τ) ≤ s)) := by
  induction k generalizing x s with
  | zero =>
    simp only [fCmpConst, bitsToNat, Nat.zero_le, decide_true]
    by_cases hs : 0 < s <;> simp [hs, fTrue, FiniteSearch.Formula.eval]
  | succ k ih =>
    have ih' := ih (fun j => x (j + 1)) (s / 2)
    simp only [fCmpConst, bitsToNat]
    let bx0 := (x 0).eval τ
    let rest := bitsToNat k (fun j => (x (j + 1)).eval τ)
    change _ = decide ((if bx0 then 1 else 0) + 2 * rest < s) ∧
      _ = decide ((if bx0 then 1 else 0) + 2 * rest ≤ s)
    by_cases hmod : s % 2 = 1
    · simp only [hmod, ↓reduceIte, eval_fDisj, FiniteSearch.Formula.eval, ih'.1, ih'.2]
      exact cmpConst_step_odd bx0 rest s hmod
    · simp only [hmod, ↓reduceIte, eval_fDisj, FiniteSearch.Formula.eval, ih'.1, ih'.2]
      exact cmpConst_step_even bx0 rest s (by omega)

theorem mass_fCmpConst_le {V : Nat} (k : Nat) (x : Nat → FiniteSearch.Formula V) (s M : Nat)
    (hx : ∀ j < k, (x j).mass ≤ M) :
    (fCmpConst k x s).1.mass ≤ 2 ^ k * (2 * M + 10) ∧
      (fCmpConst k x s).2.mass ≤ 2 ^ k * (2 * M + 10) := by
  have hgen : ∀ k' (x' : Nat → FiniteSearch.Formula V) (s' : Nat),
      (∀ j < k', (x' j).mass ≤ M) →
      (fCmpConst k' x' s').1.mass + M + 6 ≤ 2 ^ k' * (2 * M + 10) ∧
        (fCmpConst k' x' s').2.mass + M + 6 ≤ 2 ^ k' * (2 * M + 10) := by
    intro k'
    induction k' with
    | zero =>
      intro x' s' _
      simp only [fCmpConst, Nat.pow_zero, Nat.one_mul]
      split_ifs <;> simp [fTrue, FiniteSearch.Formula.mass] <;> omega
    | succ k' ih =>
      intro x' s' hx'
      have ih' := ih (fun j => x' (j + 1)) (s' / 2) fun j hj => hx' (j + 1) (Nat.succ_lt_succ hj)
      have hx0 := hx' 0 (Nat.succ_pos k')
      have hmul2 : 2 ^ (k' + 1) * (2 * M + 10) = 2 ^ k' * (2 * M + 10) + 2 ^ k' * (2 * M + 10) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k') 2, Nat.mul_assoc, Nat.two_mul]
      simp only [fCmpConst]
      split_ifs <;>
        simp only [mass_fDisj, FiniteSearch.Formula.mass] <;>
        rw [hmul2] <;>
        omega
  have hg := hgen k x s hx
  omega

end KannanSynthGadgets

/-! ### Oracle-Free Circuit Stripping, `evalGates` Semantics, and `varTableSynthFormula` -/

section KannanQBFSection

/-- Replace `.oracle` gates with `.falsum` (preserving `emptyOracle` semantics and never increasing size). -/
def stripOracleGate : OracleCircuit.Gate → OracleCircuit.Gate
  | .oracle _ => .falsum
  | g => g

def stripOracleCircuit (C : OracleCircuit.Circuit) : OracleCircuit.Circuit :=
  ⟨C.varCount, C.gates.map stripOracleGate, C.output⟩

theorem stripOracleCircuit_wellFormed {C : OracleCircuit.Circuit} (hwf : C.WellFormed) :
    (stripOracleCircuit C).WellFormed := by
  refine ⟨by simp [stripOracleCircuit, hwf.1], fun ⟨i, hi⟩ => ?_⟩
  simp only [stripOracleCircuit, List.length_map] at hi
  simp only [stripOracleCircuit, List.getElem_map]
  have hvi := hwf.2 ⟨i, hi⟩
  cases hg : C.gates[i] with
  | falsum => rfl
  | verum => rfl
  | input idx => simp [stripOracleGate, OracleCircuit.Gate.valid]; simp [hg, OracleCircuit.Gate.valid] at hvi; exact hvi
  | neg src => simp [stripOracleGate, OracleCircuit.Gate.valid]; simp [hg, OracleCircuit.Gate.valid] at hvi; exact hvi
  | conj l r => simp [stripOracleGate, OracleCircuit.Gate.valid]; simp [hg, OracleCircuit.Gate.valid] at hvi; exact hvi
  | oracle _ => rfl

theorem encodeGate_stripOracleGate_length_le (g : OracleCircuit.Gate) :
    (OracleCircuit.encodeGate (stripOracleGate g)).length ≤ (OracleCircuit.encodeGate g).length := by
  cases g with
  | falsum | verum | input _ | neg _ | conj _ _ => exact Nat.le_refl _
  | oracle is =>
    simp only [stripOracleGate, OracleCircuit.encodeGate, List.length_append, List.length_cons,
      List.length_nil, OracleCircuit.unary_length]
    omega

theorem encodeGates_length_map_le (f : OracleCircuit.Gate → OracleCircuit.Gate)
    (hf : ∀ g, (OracleCircuit.encodeGate (f g)).length ≤ (OracleCircuit.encodeGate g).length)
    (gs : List OracleCircuit.Gate) :
    (OracleCircuit.encodeGates (gs.map f)).length ≤ (OracleCircuit.encodeGates gs).length := by
  induction gs with
  | nil => simp [OracleCircuit.encodeGates]
  | cons g gs ih =>
    simp only [List.map_cons, OracleCircuit.encodeGates, List.flatMap_cons, List.length_append] at ih ⊢
    exact Nat.add_le_add (hf g) ih

theorem encode_stripOracleCircuit_length_le (C : OracleCircuit.Circuit) :
    (OracleCircuit.encode (stripOracleCircuit C)).length ≤ (OracleCircuit.encode C).length := by
  simp only [OracleCircuit.encode, stripOracleCircuit, List.length_append, List.length_map,
    OracleCircuit.unary_length]
  have h1 := encodeGates_length_map_le stripOracleGate encodeGate_stripOracleGate_length_le C.gates
  omega

private theorem evalGates_map_stripOracle (z : Word) (gs : List OracleCircuit.Gate) (acc : List Bool) :
    OracleCircuit.evalGates emptyOracle z (gs.map stripOracleGate) acc =
      OracleCircuit.evalGates emptyOracle z gs acc := by
  induction gs generalizing acc with
  | nil => simp [OracleCircuit.evalGates]
  | cons g gs ih =>
    simp only [List.map_cons, OracleCircuit.evalGates]
    have hg : (stripOracleGate g).eval emptyOracle z acc = g.eval emptyOracle z acc := by
      cases g <;> rfl
    rw [hg, ih]

theorem evalPure_stripOracleCircuit (C : OracleCircuit.Circuit) (z : Word) :
    evalPure (stripOracleCircuit C) z = evalPure C z := by
  simp only [evalPure, OracleCircuit.evaluate, stripOracleCircuit, evalGates_map_stripOracle]

theorem encodeGate_length_ge_three (g : OracleCircuit.Gate) :
    3 ≤ (OracleCircuit.encodeGate g).length := by
  cases g <;> simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons,
    List.length_nil] <;> omega

theorem encodeGates_length_ge (gs : List OracleCircuit.Gate) :
    3 * gs.length ≤ (OracleCircuit.encodeGates gs).length := by
  induction gs with
  | nil => simp [OracleCircuit.encodeGates]
  | cons g gs ih =>
    have hg := encodeGate_length_ge_three g
    simp only [OracleCircuit.encodeGates, List.flatMap_cons, List.length_append,
      List.length_cons] at ih ⊢
    omega

theorem encode_circuit_length_eq (C : OracleCircuit.Circuit) :
    (OracleCircuit.encode C).length =
      C.varCount + C.gates.length + C.output + 3 + (OracleCircuit.encodeGates C.gates).length := by
  simp only [OracleCircuit.encode, List.length_append, OracleCircuit.unary_length]
  omega

theorem encode_circuit_min_bounds {C : OracleCircuit.Circuit} (hwf : C.WellFormed)
    {m S : Nat} (hvc : C.varCount = m) (hle : (OracleCircuit.encode C).length ≤ S) :
    1 ≤ C.gates.length ∧ C.gates.length ≤ S / 4 ∧ m + 3 ≤ S := by
  have hout := hwf.1
  have hlen := encode_circuit_length_eq C
  have hge := encodeGates_length_ge C.gates
  omega

private theorem evalGates_length (A : Word → Bool) (z : Word) (gs : List OracleCircuit.Gate)
    (acc : List Bool) :
    (OracleCircuit.evalGates A z gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [OracleCircuit.evalGates]
  | cons g gs ih =>
    simp only [OracleCircuit.evalGates, ih, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem evalGates_prefix_eq (A : Word → Bool) (z : Word) (gs : List OracleCircuit.Gate)
    (acc : List Bool) {i : Nat} (hi : i < acc.length) :
    OracleCircuit.lookup (OracleCircuit.evalGates A z gs acc) i = OracleCircuit.lookup acc i := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [OracleCircuit.evalGates]
    set acc' := acc ++ [g.eval A z acc]
    have hi' : i < acc'.length := by simp [acc']; omega
    rw [ih acc' hi']
    simp only [OracleCircuit.lookup]
    have hg1 : acc'[i]? = some acc[i] := by
      dsimp only [acc']
      rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
    have hg2 : acc[i]? = some acc[i] := List.getElem?_eq_getElem hi
    rw [hg1, hg2]

private theorem evalGates_getElem (A : Word → Bool) (z : Word) :
    ∀ (gs : List OracleCircuit.Gate) (acc : List Bool) (t : Nat) (ht : t < gs.length),
      OracleCircuit.lookup (OracleCircuit.evalGates A z gs acc) (acc.length + t) =
        (gs[t]'ht).eval A z ((OracleCircuit.evalGates A z gs acc).take (acc.length + t))
  | [], _, _, ht => absurd ht (Nat.not_lt_zero _)
  | g :: gs, acc, 0, _ => by
    simp only [Nat.add_zero, List.getElem_cons_zero, OracleCircuit.evalGates]
    have hlt : acc.length < (acc ++ [g.eval A z acc]).length := by simp
    rw [evalGates_prefix_eq A z gs _ hlt]
    have hl : OracleCircuit.lookup (acc ++ [g.eval A z acc]) acc.length = g.eval A z acc := by
      simp [OracleCircuit.lookup]
    have htake : (OracleCircuit.evalGates A z gs (acc ++ [g.eval A z acc])).take acc.length = acc := by
      refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
      · simp [evalGates_length]; omega
      · have hilt : i < (acc ++ [g.eval A z acc]).length := by simp; omega
        have heglt : i < (OracleCircuit.evalGates A z gs (acc ++ [g.eval A z acc])).length := by
          rw [evalGates_length]; simp; omega
        have heq := evalGates_prefix_eq A z gs (acc ++ [g.eval A z acc]) hilt
        simp only [OracleCircuit.lookup, List.getElem?_eq_getElem heglt, List.getElem?_eq_getElem hilt,
          Option.getD_some, List.getElem_append_left hi2] at heq
        simpa [List.getElem_take] using heq
    rw [hl, htake]
  | g :: gs, acc, t + 1, ht => by
    simp only [List.getElem_cons_succ, OracleCircuit.evalGates]
    have ih := evalGates_getElem A z gs (acc ++ [g.eval A z acc]) t (Nat.lt_of_succ_lt_succ ht)
    have hlen : (acc ++ [g.eval A z acc]).length = acc.length + 1 := by simp
    rw [hlen, Nat.add_assoc, Nat.add_comm 1 t] at ih
    exact ih

theorem evalGates_gate_agree {C : OracleCircuit.Circuit} (hwf : C.WellFormed)
    (hz_no_oracle : ∀ g ∈ C.gates, match g with | .oracle _ => False | _ => True)
    (z : Word) (val : Nat → Bool)
    (hagree : ∀ (t : Nat) (ht : t < C.gates.length),
      match C.gates[t]'ht with
      | .falsum => val t = false
      | .verum => val t = true
      | .input i => val t = OracleCircuit.lookup z i
      | .neg i => val t = !val i
      | .conj i j => val t = (val i && val j)
      | .oracle _ => True) :
    ∀ t : Nat, t < C.gates.length →
      val t = OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z C.gates []) t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    have hgate := evalGates_getElem emptyOracle z C.gates [] t ht
    simp only [List.length_nil, Nat.zero_add] at hgate
    rw [hgate]
    have hagree_t := hagree t ht
    have hval_t := hwf.2 ⟨t, ht⟩
    have hno := hz_no_oracle (C.gates[t]'ht) (List.getElem_mem ht)
    set res := OracleCircuit.evalGates emptyOracle z C.gates []
    have hres_len : res.length = C.gates.length := by
      simp [res, evalGates_length]
    have hlookup_take : ∀ u < t, OracleCircuit.lookup (res.take t) u = OracleCircuit.lookup res u := by
      intro u hu
      have hut : u < (res.take t).length := by simp [List.length_take, hres_len]; omega
      have hur : u < res.length := by rw [hres_len]; exact Nat.lt_trans hu ht
      simp only [OracleCircuit.lookup, List.getElem?_eq_getElem hut, List.getElem?_eq_getElem hur,
        List.getElem_take, Option.getD_some]
    cases hg : C.gates[t]'ht with
    | falsum => simpa [hg, OracleCircuit.Gate.eval] using hagree_t
    | verum => simpa [hg, OracleCircuit.Gate.eval] using hagree_t
    | input i => simpa [hg, OracleCircuit.Gate.eval] using hagree_t
    | neg i =>
      simp only [hg, OracleCircuit.Gate.valid, decide_eq_true_eq] at hval_t
      simp only [hg] at hagree_t
      simp only [OracleCircuit.Gate.eval, hagree_t, hlookup_take i hval_t]
      rw [ih i hval_t (Nat.lt_trans hval_t ht)]
    | conj i j =>
      simp only [hg, OracleCircuit.Gate.valid, decide_eq_true_eq] at hval_t
      simp only [hg] at hagree_t
      simp only [OracleCircuit.Gate.eval, hagree_t, hlookup_take i hval_t.1, hlookup_take j hval_t.2]
      rw [ih i hval_t.1 (Nat.lt_trans hval_t.1 ht), ih j hval_t.2 (Nat.lt_trans hval_t.2 ht)]
    | oracle is =>
      simp [hg] at hno

/-! ### Parameterization, Layout, and Construction of `varTableSynthFormula` -/

def synthTcnt (m : Nat) : Nat := 2 ^ m
def synthGmax (S : Nat) : Nat := S / 4
def synthW1 (m S : Nat) : Nat := max m (synthGmax S)
def synthW2 (S : Nat) : Nat := synthGmax S
def synthB (S : Nat) : Nat := bitLen (4 * S + 32)
def synthStride (m S : Nat) : Nat :=
  8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 6 * synthB S
def synthWitnessCnt (m S : Nat) : Nat :=
  if 1 ≤ synthGmax S ∧ m + 3 ≤ S then synthGmax S * synthStride m S else 0
def synthVarCount (m S : Nat) : Nat := synthTcnt m + synthWitnessCnt m S

def synthSlotBase (m S t : Nat) : Nat := synthTcnt m + t * synthStride m S

theorem synthSlotBase_add_lt {m S t off : Nat}
    (hok : 1 ≤ synthGmax S ∧ m + 3 ≤ S) (ht : t < synthGmax S) (hoff : off < synthStride m S) :
    synthSlotBase m S t + off < synthVarCount m S := by
  simp only [synthVarCount, synthWitnessCnt, hok, and_self, ↓reduceIte, synthSlotBase]
  have h1 : t * synthStride m S + off < (t + 1) * synthStride m S := by
    rw [Nat.succ_mul]; omega
  have h2 : (t + 1) * synthStride m S ≤ synthGmax S * synthStride m S :=
    Nat.mul_le_mul_right _ ht
  omega

def svTable (m S idx : Nat) : FiniteSearch.Formula (synthVarCount m S) :=
  fVarSafe (synthVarCount m S) idx
def svActive (m S t : Nat) : FiniteSearch.Formula (synthVarCount m S) :=
  fVarSafe (synthVarCount m S) (synthSlotBase m S t)
def svIsOut (m S t : Nat) : FiniteSearch.Formula (synthVarCount m S) :=
  fVarSafe (synthVarCount m S) (synthSlotBase m S t + 1)
def svBeforeOut (m S t : Nat) : FiniteSearch.Formula (synthVarCount m S) :=
  fVarSafe (synthVarCount m S) (synthSlotBase m S t + 2)
def svKind (m S t k : Nat) : FiniteSearch.Formula (synthVarCount m S) :=
  fVarSafe (synthVarCount m S) (synthSlotBase m S t + 3 + k)
def svArg1 (m S t u : Nat) : FiniteSearch.Formula (synthVarCount m S) :=
  fVarSafe (synthVarCount m S) (synthSlotBase m S t + 8 + u)
def svArg2 (m S t v : Nat) : FiniteSearch.Formula (synthVarCount m S) :=
  fVarSafe (synthVarCount m S) (synthSlotBase m S t + 8 + synthW1 m S + v)
def svVal (m S t idx : Nat) : FiniteSearch.Formula (synthVarCount m S) :=
  fVarSafe (synthVarCount m S) (synthSlotBase m S t + 8 + synthW1 m S + synthW2 S + idx)
def svW1 (m S t idx : Nat) : FiniteSearch.Formula (synthVarCount m S) :=
  fVarSafe (synthVarCount m S) (synthSlotBase m S t + 8 + synthW1 m S + synthW2 S + synthTcnt m + idx)
def svW2 (m S t idx : Nat) : FiniteSearch.Formula (synthVarCount m S) :=
  fVarSafe (synthVarCount m S) (synthSlotBase m S t + 8 + synthW1 m S + synthW2 S + 2 * synthTcnt m + idx)
def svDelta1 (m S t b : Nat) : FiniteSearch.Formula (synthVarCount m S) :=
  fVarSafe (synthVarCount m S) (synthSlotBase m S t + 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + b)
def svDelta2 (m S t b : Nat) : FiniteSearch.Formula (synthVarCount m S) :=
  fVarSafe (synthVarCount m S) (synthSlotBase m S t + 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + synthB S + b)
def svMidAcc (m S t b : Nat) : FiniteSearch.Formula (synthVarCount m S) :=
  fVarSafe (synthVarCount m S) (synthSlotBase m S t + 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 2 * synthB S + b)
def svAcc (m S t b : Nat) : FiniteSearch.Formula (synthVarCount m S) :=
  fVarSafe (synthVarCount m S) (synthSlotBase m S t + 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 3 * synthB S + b)
def svCarry1 (m S t b : Nat) : FiniteSearch.Formula (synthVarCount m S) :=
  fVarSafe (synthVarCount m S) (synthSlotBase m S t + 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 4 * synthB S + b)
def svCarry2 (m S t b : Nat) : FiniteSearch.Formula (synthVarCount m S) :=
  fVarSafe (synthVarCount m S) (synthSlotBase m S t + 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 5 * synthB S + b)

def svPrevAcc (m S t b : Nat) : FiniteSearch.Formula (synthVarCount m S) :=
  if t = 0 then (if (m + 3).testBit b then fTrue else .falsum) else svAcc m S (t - 1) b

/-- Slot `t` constraints for `varTableSynthFormula m S`. -/
def varTableSlotFormula (m S t : Nat) : FiniteSearch.Formula (synthVarCount m S) :=
  let Gmax := synthGmax S
  let W1 := synthW1 m S
  let W2 := synthW2 S
  let Tcnt := synthTcnt m
  let B := synthB S
  let ws := wordsOfLen m
  let cActive :=
    if t + 1 < Gmax then fImpl (svActive m S (t + 1)) (svActive m S t) else fTrue
  let cOut := fImpl (svIsOut m S t) (svActive m S t)
  let cBeforeOut :=
    if t = 0 then fIff (svBeforeOut m S 0) (.neg (svIsOut m S 0))
    else fIff (svBeforeOut m S t) (.conj (svBeforeOut m S (t - 1)) (.neg (svIsOut m S t)))
  let cKind := fImpl (svActive m S t) (fExactOne 5 (svKind m S t))
  let cArg1Need :=
    fImpl (.conj (svActive m S t) (fDisj (svKind m S t 2) (fDisj (svKind m S t 3) (svKind m S t 4))))
      (fExactOne W1 (svArg1 m S t))
  let cArg1Inp :=
    fImpl (.conj (svActive m S t) (svKind m S t 2))
      (fAndList ((List.range W1).map fun u => if u < m then fTrue else .neg (svArg1 m S t u)))
  let cArg1Dep :=
    fImpl (.conj (svActive m S t) (fDisj (svKind m S t 3) (svKind m S t 4)))
      (fAndList ((List.range W1).map fun u => if u < t then fTrue else .neg (svArg1 m S t u)))
  let cArg2Need :=
    fImpl (.conj (svActive m S t) (svKind m S t 4)) (fExactOne W2 (svArg2 m S t))
  let cArg2Dep :=
    fImpl (.conj (svActive m S t) (svKind m S t 4))
      (fAndList ((List.range W2).map fun v => if v < t then fTrue else .neg (svArg2 m S t v)))
  let cEval := fAndList ((List.range Tcnt).map fun idx =>
    let z := ws.getD idx []
    fAndList [
      fImpl (svIsOut m S t) (fIff (svVal m S t idx) (svTable m S idx)),
      fImpl (.conj (svActive m S t) (svKind m S t 0)) (.neg (svVal m S t idx)),
      fImpl (.conj (svActive m S t) (svKind m S t 1)) (svVal m S t idx),
      fImpl (.conj (svActive m S t) (svKind m S t 2))
        (fAndList ((List.range m).map fun u =>
          fImpl (svArg1 m S t u)
            (if OracleCircuit.lookup z u then svVal m S t idx else .neg (svVal m S t idx)))),
      fImpl (.conj (svActive m S t) (svKind m S t 3))
        (fAndList ((List.range t).map fun u =>
          fImpl (svArg1 m S t u) (fIff (svVal m S t idx) (.neg (svVal m S u idx))))),
      fAndList ((List.range t).map fun u =>
        fImpl (svArg1 m S t u) (fIff (svW1 m S t idx) (svVal m S u idx))),
      fAndList ((List.range t).map fun v =>
        fImpl (svArg2 m S t v) (fIff (svW2 m S t idx) (svVal m S v idx))),
      fImpl (.conj (svActive m S t) (svKind m S t 4))
        (fIff (svVal m S t idx) (.conj (svW1 m S t idx) (svW2 m S t idx)))
    ])
  let cLen := fAndList [
    fImpl (.neg (svActive m S t)) (fEqConst B (svDelta1 m S t) 0),
    fImpl (.conj (svActive m S t) (fDisj (svKind m S t 0) (svKind m S t 1)))
      (.conj (fImpl (svBeforeOut m S t) (fEqConst B (svDelta1 m S t) 5))
             (fImpl (.neg (svBeforeOut m S t)) (fEqConst B (svDelta1 m S t) 4))),
    fImpl (.conj (svActive m S t) (fDisj (svKind m S t 2) (svKind m S t 3)))
      (fAndList ((List.range W1).map fun u =>
        fImpl (svArg1 m S t u)
          (.conj (fImpl (svBeforeOut m S t) (fEqConst B (svDelta1 m S t) (6 + u)))
                 (fImpl (.neg (svBeforeOut m S t)) (fEqConst B (svDelta1 m S t) (5 + u)))))),
    fImpl (.conj (svActive m S t) (svKind m S t 4))
      (fAndList ((List.range W1).map fun u =>
        fImpl (svArg1 m S t u)
          (.conj (fImpl (svBeforeOut m S t) (fEqConst B (svDelta1 m S t) (7 + u)))
                 (fImpl (.neg (svBeforeOut m S t)) (fEqConst B (svDelta1 m S t) (6 + u)))))),
    fImpl (fDisj (.neg (svActive m S t)) (.neg (svKind m S t 4)))
      (fEqConst B (svDelta2 m S t) 0),
    fImpl (.conj (svActive m S t) (svKind m S t 4))
      (fAndList ((List.range W2).map fun v =>
        fImpl (svArg2 m S t v) (fEqConst B (svDelta2 m S t) v))),
    fRippleAdd B (svPrevAcc m S t) (svDelta1 m S t) (svCarry1 m S t) (svMidAcc m S t),
    .neg (svCarry1 m S t (B - 1)),
    fRippleAdd B (svMidAcc m S t) (svDelta2 m S t) (svCarry2 m S t) (svAcc m S t),
    .neg (svCarry2 m S t (B - 1))
  ]
  fAndList [cActive, cOut, cBeforeOut, cKind, cArg1Need, cArg1Inp, cArg1Dep, cArg2Need, cArg2Dep, cEval, cLen]

/-- Compact polynomial-size `FiniteSearch.Formula` parameterized by variable truth table `T[0 .. 2^m - 1]`:
satisfiable under `T` iff `T ∈ coveredTables m S`. -/
def varTableSynthFormula (m S : Nat) : FiniteSearch.Formula (synthVarCount m S) :=
  let Gmax := synthGmax S
  let B := synthB S
  if _ : 1 ≤ Gmax ∧ m + 3 ≤ S then
    fAndList [
      svActive m S 0,
      fExactOne Gmax (svIsOut m S),
      fAndList ((List.range Gmax).map (varTableSlotFormula m S)),
      (fCmpConst B (svAcc m S (Gmax - 1)) S).2
    ]
  else .falsum

/-! ### Soundness & Completeness of `varTableSynthFormula` -/

private theorem wordPos_lt_length_of_mem :
    ∀ {ws : List Word} {z : Word}, z ∈ ws → wordPos ws z < ws.length
  | [], _, hz => by simp at hz
  | w :: ws, z, hz => by
    simp only [wordPos, List.length_cons]
    by_cases hzw : z = w
    · simp [hzw]
    · simp only [hzw, ↓reduceIte]
      have hz' : z ∈ ws := by
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact absurd rfl hzw
        · exact hmem
      have hlt := wordPos_lt_length_of_mem hz'
      omega

private theorem wordPos_getElem_eq_of_mem :
    ∀ {ws : List Word} {z : Word} (hz : z ∈ ws),
      ws[wordPos ws z]'(wordPos_lt_length_of_mem hz) = z
  | [], _, hz => by simp at hz
  | w :: ws, z, hz => by
    by_cases hzw : z = w
    · subst hzw; simp [wordPos]
    · have hz' : z ∈ ws := by
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact absurd rfl hzw
        · exact hmem
      simp only [wordPos, hzw, ↓reduceIte, List.getElem_cons_succ]
      exact wordPos_getElem_eq_of_mem hz'

private theorem wordIndex_lt {m : Nat} {z : Word} (hz : z.length = m) :
    wordIndex m z < 2 ^ m := by
  have hmem : z ∈ wordsOfLen m := (mem_wordsOfLen_iff m z).mpr hz
  have hlt := wordPos_lt_length_of_mem hmem
  simpa only [wordIndex, wordsOfLen_length] using hlt

private theorem evalTable_eq_getD {m : Nat} {T z : Word} (hT : T.length = 2 ^ m) (hz : z.length = m) :
    evalTable m T z = T.getD (wordIndex m z) false := by
  have hlt : wordIndex m z < T.length := hT ▸ wordIndex_lt hz
  simp only [evalTable, hz, ↓reduceIte, OracleCircuit.lookup, List.getElem?_eq_getElem hlt,
    Option.getD_some, List.getD_eq_getElem?_getD]

/-- Glue a truth-table assignment `T : Fin a → Bool` and witness assignment `w : Fin b → Bool`. -/
def combAssign {a b : Nat} (α : Fin a → Bool) (β : Fin b → Bool) : Fin (a + b) → Bool :=
  fun i => if h : i.1 < a then α ⟨i.1, h⟩ else β ⟨i.1 - a, by omega⟩

@[simp] theorem combAssign_left {a b : Nat} (α : Fin a → Bool) (β : Fin b → Bool)
    {i : Nat} (hi : i < a) :
    combAssign α β ⟨i, by omega⟩ = α ⟨i, hi⟩ := by
  simp [combAssign, hi]

@[simp] theorem combAssign_right {a b : Nat} (α : Fin a → Bool) (β : Fin b → Bool)
    {j : Nat} (hj : j < b) :
    combAssign α β ⟨a + j, by omega⟩ = β ⟨j, hj⟩ := by
  have hnot : ¬ (a + j < a) := by omega
  simp [combAssign, hnot]

def wordToFinFun (m : Nat) (T : Word) : Fin (synthTcnt m) → Bool :=
  fun i => T.getD i.1 false

private def gateDelta1 (g : OracleCircuit.Gate) (bef : Bool) : Nat :=
  match g with
  | .falsum | .verum => if bef then 5 else 4
  | .input u | .neg u => if bef then 6 + u else 5 + u
  | .conj u _ => if bef then 7 + u else 6 + u
  | .oracle _ => 0

private def gateDelta2 : OracleCircuit.Gate → Nat
  | .conj _ v => v
  | _ => 0

private theorem gateDelta_sum_eq (g : OracleCircuit.Gate) (bef : Bool)
    (hno : match g with | .oracle _ => False | _ => True) :
    gateDelta1 g bef + gateDelta2 g =
      (OracleCircuit.encodeGate g).length + 1 + (if bef then 1 else 0) := by
  cases g with
  | falsum => cases bef <;> simp [gateDelta1, gateDelta2, OracleCircuit.encodeGate]
  | verum => cases bef <;> simp [gateDelta1, gateDelta2, OracleCircuit.encodeGate]
  | input u =>
    cases bef <;>
      simp [gateDelta1, gateDelta2, OracleCircuit.encodeGate, OracleCircuit.unary_length] <;> omega
  | neg u =>
    cases bef <;>
      simp [gateDelta1, gateDelta2, OracleCircuit.encodeGate, OracleCircuit.unary_length] <;> omega
  | conj u v =>
    cases bef <;>
      simp [gateDelta1, gateDelta2, OracleCircuit.encodeGate, OracleCircuit.unary_length] <;> omega
  | oracle _ => simp at hno

private def slotPrevLen (C : OracleCircuit.Circuit) : Nat → Nat
  | 0 => C.varCount + 3
  | t + 1 =>
    let p := slotPrevLen C t
    if h : t < C.gates.length then
      p + gateDelta1 (C.gates[t]'h) (decide (t < C.output)) + gateDelta2 (C.gates[t]'h)
    else p

private theorem slotPrevLen_mono (C : OracleCircuit.Circuit) :
    ∀ t₁ t₂ : Nat, t₁ ≤ t₂ → slotPrevLen C t₁ ≤ slotPrevLen C t₂ := by
  intro t₁ t₂ hle
  induction t₂ with
  | zero =>
    have h0 : t₁ = 0 := by omega
    subst h0; exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact Nat.le_refl _
    · have ih' := ih (Nat.le_of_lt_succ hlt)
      dsimp only [slotPrevLen]
      split_ifs <;> omega

private theorem encodeGates_take_eq (gs : List OracleCircuit.Gate) :
    ∀ k ≤ gs.length,
      (OracleCircuit.encodeGates (gs.take k)).length +
        (OracleCircuit.encodeGates (gs.drop k)).length = (OracleCircuit.encodeGates gs).length := by
  intro k hk
  have hsp : gs.take k ++ gs.drop k = gs := List.take_append_drop k gs
  have hmap : OracleCircuit.encodeGates (gs.take k ++ gs.drop k) =
      OracleCircuit.encodeGates (gs.take k) ++ OracleCircuit.encodeGates (gs.drop k) := by
    simp only [OracleCircuit.encodeGates, List.flatMap_append]
  rw [hsp] at hmap
  rw [hmap, List.length_append]

private theorem slotPrevLen_eq_prefix (C : OracleCircuit.Circuit)
    (hno : ∀ g ∈ C.gates, match g with | .oracle _ => False | _ => True) :
    ∀ t ≤ C.gates.length,
      slotPrevLen C t = C.varCount + 3 + t + min t C.output +
        (OracleCircuit.encodeGates (C.gates.take t)).length := by
  intro t ht
  induction t with
  | zero => simp [slotPrevLen, OracleCircuit.encodeGates]
  | succ k ih =>
    have hk : k < C.gates.length := ht
    have ih' := ih (Nat.le_of_lt hk)
    have hgno := hno (C.gates[k]'hk) (List.getElem_mem hk)
    have hsum := gateDelta_sum_eq (C.gates[k]'hk) (decide (k < C.output)) hgno
    have htake : C.gates.take (k + 1) = C.gates.take k ++ [C.gates[k]'hk] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk]
      rfl
    have henc_take : (OracleCircuit.encodeGates (C.gates.take (k + 1))).length =
        (OracleCircuit.encodeGates (C.gates.take k)).length +
          (OracleCircuit.encodeGate (C.gates[k]'hk)).length := by
      rw [htake]
      simp only [OracleCircuit.encodeGates, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_append]
    dsimp only [slotPrevLen]
    simp only [hk, ↓reduceDIte]
    rw [ih', henc_take]
    by_cases hko : k < C.output
    · simp only [hko, decide_true, ↓reduceIte] at hsum ⊢
      rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
      omega
    · simp only [hko, decide_false, Bool.false_eq_true, ↓reduceIte] at hsum ⊢
      rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
      omega

private theorem slotPrevLen_ge_eq (C : OracleCircuit.Circuit) :
    ∀ t : Nat, C.gates.length ≤ t → slotPrevLen C t = slotPrevLen C C.gates.length := by
  intro t ht
  induction t with
  | zero =>
    have h0 : C.gates.length = 0 := by omega
    rw [h0]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le ht with heq | hlt
    · rw [heq]
    · have hk : C.gates.length ≤ k := Nat.le_of_lt_succ hlt
      have hnot : ¬ (k < C.gates.length) := by omega
      dsimp only [slotPrevLen]
      simp only [hnot, ↓reduceDIte]
      exact ih hk

private def slotWitnessFun (m S : Nat) (C : OracleCircuit.Circuit) (t off : Nat) : Bool :=
  let W1 := synthW1 m S
  let W2 := synthW2 S
  let Tcnt := synthTcnt m
  let B := synthB S
  let ws := wordsOfLen m
  let prev := slotPrevLen C t
  let d1 := if h : t < C.gates.length then gateDelta1 (C.gates[t]'h) (decide (t < C.output)) else 0
  let d2 := if h : t < C.gates.length then gateDelta2 (C.gates[t]'h) else 0
  let mid := prev + d1
  let acc := mid + d2
  let valFn (u idx : Nat) : Bool :=
    if u < C.gates.length ∧ idx < Tcnt then
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (ws.getD idx []) C.gates []) u
    else false
  if off = 0 then decide (t < C.gates.length)
  else if off = 1 then decide (t = C.output)
  else if off = 2 then decide (t < C.output)
  else if off < 8 then
    let k := off - 3
    if h : t < C.gates.length then
      match C.gates[t]'h with
      | .falsum => decide (k = 0)
      | .verum => decide (k = 1)
      | .input _ => decide (k = 2)
      | .neg _ => decide (k = 3)
      | .conj _ _ => decide (k = 4)
      | .oracle _ => false
    else false
  else if off < 8 + W1 then
    let u := off - 8
    if h : t < C.gates.length then
      match C.gates[t]'h with
      | .input i => decide (u = i)
      | .neg i => decide (u = i)
      | .conj i _ => decide (u = i)
      | _ => false
    else false
  else if off < 8 + W1 + W2 then
    let v := off - (8 + W1)
    if h : t < C.gates.length then
      match C.gates[t]'h with
      | .conj _ j => decide (v = j)
      | _ => false
    else false
  else if off < 8 + W1 + W2 + Tcnt then
    valFn t (off - (8 + W1 + W2))
  else if off < 8 + W1 + W2 + 2 * Tcnt then
    let idx := off - (8 + W1 + W2 + Tcnt)
    if h : t < C.gates.length then
      match C.gates[t]'h with
      | .input i => valFn i idx
      | .neg i => valFn i idx
      | .conj i _ => valFn i idx
      | _ => false
    else false
  else if off < 8 + W1 + W2 + 3 * Tcnt then
    let idx := off - (8 + W1 + W2 + 2 * Tcnt)
    if h : t < C.gates.length then
      match C.gates[t]'h with
      | .conj _ j => valFn j idx
      | _ => false
    else false
  else if off < 8 + W1 + W2 + 3 * Tcnt + B then
    d1.testBit (off - (8 + W1 + W2 + 3 * Tcnt))
  else if off < 8 + W1 + W2 + 3 * Tcnt + 2 * B then
    d2.testBit (off - (8 + W1 + W2 + 3 * Tcnt + B))
  else if off < 8 + W1 + W2 + 3 * Tcnt + 3 * B then
    mid.testBit (off - (8 + W1 + W2 + 3 * Tcnt + 2 * B))
  else if off < 8 + W1 + W2 + 3 * Tcnt + 4 * B then
    acc.testBit (off - (8 + W1 + W2 + 3 * Tcnt + 3 * B))
  else if off < 8 + W1 + W2 + 3 * Tcnt + 5 * B then
    let b := off - (8 + W1 + W2 + 3 * Tcnt + 4 * B)
    decide (2 ^ (b + 1) ≤ prev % 2 ^ (b + 1) + d1 % 2 ^ (b + 1))
  else
    let b := off - (8 + W1 + W2 + 3 * Tcnt + 5 * B)
    decide (2 ^ (b + 1) ≤ mid % 2 ^ (b + 1) + d2 % 2 ^ (b + 1))

private def synthWitnessForCircuit (m S : Nat) (C : OracleCircuit.Circuit) :
    Fin (synthWitnessCnt m S) → Bool :=
  fun i =>
    let stride := synthStride m S
    slotWitnessFun m S C (i.1 / stride) (i.1 % stride)

private theorem synthStride_pos (m S : Nat) : 0 < synthStride m S := by
  simp only [synthStride]
  omega

private theorem synthWitnessForCircuit_slot (m S : Nat) (C : OracleCircuit.Circuit)
    (hok : 1 ≤ synthGmax S ∧ m + 3 ≤ S) {t off : Nat}
    (ht : t < synthGmax S) (hoff : off < synthStride m S) :
    combAssign (wordToFinFun m (circuitTable m C)) (synthWitnessForCircuit m S C)
      ⟨synthSlotBase m S t + off, synthSlotBase_add_lt hok ht hoff⟩ =
      slotWitnessFun m S C t off := by
  have hge : ¬ (synthSlotBase m S t + off < synthTcnt m) := by
    simp only [synthSlotBase]; omega
  unfold combAssign
  split_ifs with hlt
  · exact absurd hlt hge
  · dsimp only [synthWitnessForCircuit]
    rw [synthSlotBase, Nat.add_assoc, Nat.add_sub_cancel_left]
    have hpos := synthStride_pos m S
    have hdiv : (t * synthStride m S + off) / synthStride m S = t := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hoff, Nat.zero_add]
    have hmod : (t * synthStride m S + off) % synthStride m S = off := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hoff]
    rw [hdiv, hmod]

private theorem svVar_slot_eval (m S : Nat) (C : OracleCircuit.Circuit)
    (hok : 1 ≤ synthGmax S ∧ m + 3 ≤ S) {t : Nat} (ht : t < synthGmax S)
    (off : Nat) (hoff : off < synthStride m S) {idx : Nat}
    (hidx : idx = synthSlotBase m S t + off) :
    (fVarSafe (synthVarCount m S) idx).eval
        (combAssign (wordToFinFun m (circuitTable m C)) (synthWitnessForCircuit m S C)) =
      slotWitnessFun m S C t off := by
  subst hidx
  have hlt := synthSlotBase_add_lt hok ht hoff
  simp only [fVarSafe, hlt, ↓reduceDIte, FiniteSearch.Formula.eval]
  exact synthWitnessForCircuit_slot m S C hok ht hoff

private theorem svField_lt_stride (m S : Nat) :
    0 < synthStride m S ∧ 1 < synthStride m S ∧ 2 < synthStride m S ∧
    (∀ k < 5, 3 + k < synthStride m S) ∧
    (∀ u < synthW1 m S, 8 + u < synthStride m S) ∧
    (∀ v < synthW2 S, 8 + synthW1 m S + v < synthStride m S) ∧
    (∀ idx < synthTcnt m, 8 + synthW1 m S + synthW2 S + idx < synthStride m S) ∧
    (∀ idx < synthTcnt m, 8 + synthW1 m S + synthW2 S + synthTcnt m + idx < synthStride m S) ∧
    (∀ idx < synthTcnt m, 8 + synthW1 m S + synthW2 S + 2 * synthTcnt m + idx < synthStride m S) ∧
    (∀ b < synthB S, 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + b < synthStride m S) ∧
    (∀ b < synthB S, 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + synthB S + b < synthStride m S) ∧
    (∀ b < synthB S, 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 2 * synthB S + b < synthStride m S) ∧
    (∀ b < synthB S, 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 3 * synthB S + b < synthStride m S) ∧
    (∀ b < synthB S, 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 4 * synthB S + b < synthStride m S) ∧
    (∀ b < synthB S, 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 5 * synthB S + b < synthStride m S) := by
  simp only [synthStride]
  refine ⟨by omega, by omega, by omega, fun k hk => by omega, fun u hu => by omega,
    fun v hv => by omega, fun i hi => by omega, fun i hi => by omega, fun i hi => by omega,
    fun b hb => by omega, fun b hb => by omega, fun b hb => by omega, fun b hb => by omega,
    fun b hb => by omega, fun b hb => by omega⟩

private theorem svTable_eval (m S idx : Nat) (hidx : idx < synthTcnt m)
    (T : Word) (w : Fin (synthWitnessCnt m S) → Bool) :
    (svTable m S idx).eval (combAssign (wordToFinFun m T) w) = T.getD idx false := by
  have hlt : idx < synthVarCount m S := by simp only [synthVarCount]; omega
  simp only [svTable, fVarSafe, hlt, ↓reduceDIte, FiniteSearch.Formula.eval]
  unfold combAssign
  simp only [hidx, ↓reduceDIte]
  rfl

private theorem slotWitnessFun_delta1 (m S : Nat) (C : OracleCircuit.Circuit) {t b : Nat}
    (hb : b < synthB S) :
    slotWitnessFun m S C t (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + b) =
      (if h : t < C.gates.length then gateDelta1 (C.gates[t]'h) (decide (t < C.output)) else 0).testBit b := by
  have h0 : 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + b ≠ 0 := by omega
  have h1 : 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + b ≠ 1 := by omega
  have h2 : 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + b ≠ 2 := by omega
  have h3 : ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + b < 8) := by omega
  have h4 : ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + b < 8 + synthW1 m S) := by omega
  have h5 : ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + b < 8 + synthW1 m S + synthW2 S) := by omega
  have h6 : ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + b < 8 + synthW1 m S + synthW2 S + synthTcnt m) := by omega
  have h7 : ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + b < 8 + synthW1 m S + synthW2 S + 2 * synthTcnt m) := by omega
  have h8 : ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + b < 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m) := by omega
  have h9 : 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + b < 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + synthB S := by omega
  unfold slotWitnessFun; dsimp only
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte,
    show 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + b -
      (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m) = b from by omega]

private theorem slotWitnessFun_delta2 (m S : Nat) (C : OracleCircuit.Circuit) {t b : Nat}
    (hb : b < synthB S) :
    slotWitnessFun m S C t (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + synthB S + b) =
      (if h : t < C.gates.length then gateDelta2 (C.gates[t]'h) else 0).testBit b := by
  have hc : 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + synthB S + b ≠ 0 ∧
      8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + synthB S + b ≠ 1 ∧
      8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + synthB S + b ≠ 2 ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + synthB S + b < 8) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + synthB S + b < 8 + synthW1 m S) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + synthB S + b < 8 + synthW1 m S + synthW2 S) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + synthB S + b < 8 + synthW1 m S + synthW2 S + synthTcnt m) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + synthB S + b < 8 + synthW1 m S + synthW2 S + 2 * synthTcnt m) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + synthB S + b < 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + synthB S + b < 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + synthB S) ∧
      8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + synthB S + b < 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 2 * synthB S := by omega
  unfold slotWitnessFun; dsimp only
  simp only [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2,
    ↓reduceIte, show 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + synthB S + b -
      (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + synthB S) = b from by omega]

private theorem slotWitnessFun_mid (m S : Nat) (C : OracleCircuit.Circuit) {t b : Nat}
    (hb : b < synthB S) :
    slotWitnessFun m S C t (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 2 * synthB S + b) =
      (slotPrevLen C t +
        if h : t < C.gates.length then gateDelta1 (C.gates[t]'h) (decide (t < C.output)) else 0).testBit b := by
  have hc : 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 2 * synthB S + b ≠ 0 ∧
      8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 2 * synthB S + b ≠ 1 ∧
      8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 2 * synthB S + b ≠ 2 ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 2 * synthB S + b < 8) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 2 * synthB S + b < 8 + synthW1 m S) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 2 * synthB S + b < 8 + synthW1 m S + synthW2 S) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 2 * synthB S + b < 8 + synthW1 m S + synthW2 S + synthTcnt m) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 2 * synthB S + b < 8 + synthW1 m S + synthW2 S + 2 * synthTcnt m) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 2 * synthB S + b < 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 2 * synthB S + b < 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + synthB S) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 2 * synthB S + b < 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 2 * synthB S) ∧
      8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 2 * synthB S + b < 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 3 * synthB S := by omega
  unfold slotWitnessFun; dsimp only
  simp only [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte,
    show 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 2 * synthB S + b -
      (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 2 * synthB S) = b from by omega]

private theorem slotWitnessFun_acc (m S : Nat) (C : OracleCircuit.Circuit) {t b : Nat}
    (hb : b < synthB S) :
    slotWitnessFun m S C t (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 3 * synthB S + b) =
      (slotPrevLen C t +
        (if h : t < C.gates.length then gateDelta1 (C.gates[t]'h) (decide (t < C.output)) else 0) +
        (if h : t < C.gates.length then gateDelta2 (C.gates[t]'h) else 0)).testBit b := by
  have hc : 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 3 * synthB S + b ≠ 0 ∧
      8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 3 * synthB S + b ≠ 1 ∧
      8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 3 * synthB S + b ≠ 2 ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 3 * synthB S + b < 8) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 3 * synthB S + b < 8 + synthW1 m S) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 3 * synthB S + b < 8 + synthW1 m S + synthW2 S) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 3 * synthB S + b < 8 + synthW1 m S + synthW2 S + synthTcnt m) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 3 * synthB S + b < 8 + synthW1 m S + synthW2 S + 2 * synthTcnt m) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 3 * synthB S + b < 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 3 * synthB S + b < 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + synthB S) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 3 * synthB S + b < 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 2 * synthB S) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 3 * synthB S + b < 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 3 * synthB S) ∧
      8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 3 * synthB S + b < 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 4 * synthB S := by omega
  unfold slotWitnessFun; dsimp only
  simp only [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte,
    show 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 3 * synthB S + b -
      (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 3 * synthB S) = b from by omega]

private theorem slotWitnessFun_carry1 (m S : Nat) (C : OracleCircuit.Circuit) {t b : Nat}
    (hb : b < synthB S) :
    slotWitnessFun m S C t (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 4 * synthB S + b) =
      decide (2 ^ (b + 1) ≤ slotPrevLen C t % 2 ^ (b + 1) +
        (if h : t < C.gates.length then gateDelta1 (C.gates[t]'h) (decide (t < C.output)) else 0) % 2 ^ (b + 1)) := by
  have hc : 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 4 * synthB S + b ≠ 0 ∧
      8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 4 * synthB S + b ≠ 1 ∧
      8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 4 * synthB S + b ≠ 2 ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 4 * synthB S + b < 8) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 4 * synthB S + b < 8 + synthW1 m S) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 4 * synthB S + b < 8 + synthW1 m S + synthW2 S) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 4 * synthB S + b < 8 + synthW1 m S + synthW2 S + synthTcnt m) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 4 * synthB S + b < 8 + synthW1 m S + synthW2 S + 2 * synthTcnt m) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 4 * synthB S + b < 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 4 * synthB S + b < 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + synthB S) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 4 * synthB S + b < 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 2 * synthB S) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 4 * synthB S + b < 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 3 * synthB S) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 4 * synthB S + b < 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 4 * synthB S) ∧
      8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 4 * synthB S + b < 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 5 * synthB S := by omega
  unfold slotWitnessFun; dsimp only
  simp only [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2,
    ↓reduceIte, show 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 4 * synthB S + b -
      (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 4 * synthB S) = b from by omega]

private theorem slotWitnessFun_carry2 (m S : Nat) (C : OracleCircuit.Circuit) {t b : Nat}
    (hb : b < synthB S) :
    slotWitnessFun m S C t (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 5 * synthB S + b) =
      decide (2 ^ (b + 1) ≤ (slotPrevLen C t +
        if h : t < C.gates.length then gateDelta1 (C.gates[t]'h) (decide (t < C.output)) else 0) % 2 ^ (b + 1) +
        (if h : t < C.gates.length then gateDelta2 (C.gates[t]'h) else 0) % 2 ^ (b + 1)) := by
  have hc : 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 5 * synthB S + b ≠ 0 ∧
      8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 5 * synthB S + b ≠ 1 ∧
      8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 5 * synthB S + b ≠ 2 ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 5 * synthB S + b < 8) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 5 * synthB S + b < 8 + synthW1 m S) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 5 * synthB S + b < 8 + synthW1 m S + synthW2 S) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 5 * synthB S + b < 8 + synthW1 m S + synthW2 S + synthTcnt m) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 5 * synthB S + b < 8 + synthW1 m S + synthW2 S + 2 * synthTcnt m) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 5 * synthB S + b < 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 5 * synthB S + b < 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + synthB S) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 5 * synthB S + b < 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 2 * synthB S) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 5 * synthB S + b < 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 3 * synthB S) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 5 * synthB S + b < 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 4 * synthB S) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 5 * synthB S + b < 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 5 * synthB S) := by omega
  unfold slotWitnessFun; dsimp only
  simp only [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2,
    ↓reduceIte, show 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 5 * synthB S + b -
      (8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 5 * synthB S) = b from by omega]

private def slotTau (m S : Nat) (C : OracleCircuit.Circuit) : Fin (synthVarCount m S) → Bool :=
  combAssign (wordToFinFun m (circuitTable m C)) (synthWitnessForCircuit m S C)

private theorem slotTau_active (m S : Nat) (C : OracleCircuit.Circuit)
    (hok : 1 ≤ synthGmax S ∧ m + 3 ≤ S) {t : Nat} (ht : t < synthGmax S) :
    (svActive m S t).eval (slotTau m S C) = decide (t < C.gates.length) := by
  refine (svVar_slot_eval m S C hok ht 0 (svField_lt_stride m S).1 (by omega)).trans ?_
  unfold slotWitnessFun; dsimp only; simp only [↓reduceIte]

private theorem slotTau_isOut (m S : Nat) (C : OracleCircuit.Circuit)
    (hok : 1 ≤ synthGmax S ∧ m + 3 ≤ S) {t : Nat} (ht : t < synthGmax S) :
    (svIsOut m S t).eval (slotTau m S C) = decide (t = C.output) := by
  refine (svVar_slot_eval m S C hok ht 1 (svField_lt_stride m S).2.1 (by omega)).trans ?_
  unfold slotWitnessFun; dsimp only; simp only [show (1 : Nat) ≠ 0 from by decide, ↓reduceIte]

private theorem slotTau_beforeOut (m S : Nat) (C : OracleCircuit.Circuit)
    (hok : 1 ≤ synthGmax S ∧ m + 3 ≤ S) {t : Nat} (ht : t < synthGmax S) :
    (svBeforeOut m S t).eval (slotTau m S C) = decide (t < C.output) := by
  refine (svVar_slot_eval m S C hok ht 2 (svField_lt_stride m S).2.2.1 (by omega)).trans ?_
  unfold slotWitnessFun; dsimp only
  simp only [show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ↓reduceIte]

private theorem slotTau_kind (m S : Nat) (C : OracleCircuit.Circuit)
    (hok : 1 ≤ synthGmax S ∧ m + 3 ≤ S) {t : Nat} (k : Nat) (ht : t < synthGmax S) (hk : k < 5) :
    (svKind m S t k).eval (slotTau m S C) =
      if h : t < C.gates.length then
        match C.gates[t]'h with
        | .falsum => decide (k = 0)
        | .verum => decide (k = 1)
        | .input _ => decide (k = 2)
        | .neg _ => decide (k = 3)
        | .conj _ _ => decide (k = 4)
        | .oracle _ => false
      else false := by
  refine (svVar_slot_eval m S C hok ht (3 + k) ((svField_lt_stride m S).2.2.2.1 k hk) (by omega)).trans ?_
  have hge3 : ¬ (3 + k = 0) ∧ ¬ (3 + k = 1) ∧ ¬ (3 + k = 2) ∧ 3 + k < 8 := by omega
  unfold slotWitnessFun; dsimp only
  simp only [hge3.1, hge3.2.1, hge3.2.2.1, hge3.2.2.2, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem slotTau_arg1 (m S : Nat) (C : OracleCircuit.Circuit)
    (hok : 1 ≤ synthGmax S ∧ m + 3 ≤ S) {t u : Nat} (ht : t < synthGmax S) (hu : u < synthW1 m S) :
    (svArg1 m S t u).eval (slotTau m S C) =
      if h : t < C.gates.length then
        match C.gates[t]'h with
        | .input i => decide (u = i)
        | .neg i => decide (u = i)
        | .conj i _ => decide (u = i)
        | _ => false
      else false := by
  refine (svVar_slot_eval m S C hok ht (8 + u) ((svField_lt_stride m S).2.2.2.2.1 u hu) (by omega)).trans ?_
  have hcnd : ¬ (8 + u = 0) ∧ ¬ (8 + u = 1) ∧ ¬ (8 + u = 2) ∧ ¬ (8 + u < 8) ∧
      8 + u < 8 + synthW1 m S := by omega
  unfold slotWitnessFun; dsimp only
  simp only [hcnd.1, hcnd.2.1, hcnd.2.2.1, hcnd.2.2.2.1, hcnd.2.2.2.2, ↓reduceIte,
    Nat.add_sub_cancel_left]

private theorem slotTau_arg2 (m S : Nat) (C : OracleCircuit.Circuit)
    (hok : 1 ≤ synthGmax S ∧ m + 3 ≤ S) {t v : Nat} (ht : t < synthGmax S) (hv : v < synthW2 S) :
    (svArg2 m S t v).eval (slotTau m S C) =
      if h : t < C.gates.length then
        match C.gates[t]'h with
        | .conj _ j => decide (v = j)
        | _ => false
      else false := by
  refine (svVar_slot_eval m S C hok ht (8 + synthW1 m S + v)
    ((svField_lt_stride m S).2.2.2.2.2.1 v hv) (by omega)).trans ?_
  have hcnd : ¬ (8 + synthW1 m S + v = 0) ∧ ¬ (8 + synthW1 m S + v = 1) ∧
      ¬ (8 + synthW1 m S + v = 2) ∧ ¬ (8 + synthW1 m S + v < 8) ∧
      ¬ (8 + synthW1 m S + v < 8 + synthW1 m S) ∧
      8 + synthW1 m S + v < 8 + synthW1 m S + synthW2 S := by omega
  unfold slotWitnessFun; dsimp only
  simp only [hcnd.1, hcnd.2.1, hcnd.2.2.1, hcnd.2.2.2.1, hcnd.2.2.2.2.1, hcnd.2.2.2.2.2,
    ↓reduceIte, Nat.add_sub_cancel_left]

private theorem slotTau_val (m S : Nat) (C : OracleCircuit.Circuit)
    (hok : 1 ≤ synthGmax S ∧ m + 3 ≤ S) {t idx : Nat}
    (ht : t < synthGmax S) (hidx : idx < synthTcnt m) :
    (svVal m S t idx).eval (slotTau m S C) =
      if t < C.gates.length then
        OracleCircuit.lookup
          (OracleCircuit.evalGates emptyOracle ((wordsOfLen m).getD idx []) C.gates []) t
      else false := by
  refine (svVar_slot_eval m S C hok ht (8 + synthW1 m S + synthW2 S + idx)
    ((svField_lt_stride m S).2.2.2.2.2.2.1 idx hidx) (by omega)).trans ?_
  have hcnd : ¬ (8 + synthW1 m S + synthW2 S + idx = 0) ∧
      ¬ (8 + synthW1 m S + synthW2 S + idx = 1) ∧
      ¬ (8 + synthW1 m S + synthW2 S + idx = 2) ∧
      ¬ (8 + synthW1 m S + synthW2 S + idx < 8) ∧
      ¬ (8 + synthW1 m S + synthW2 S + idx < 8 + synthW1 m S) ∧
      ¬ (8 + synthW1 m S + synthW2 S + idx < 8 + synthW1 m S + synthW2 S) ∧
      8 + synthW1 m S + synthW2 S + idx < 8 + synthW1 m S + synthW2 S + synthTcnt m := by omega
  unfold slotWitnessFun; dsimp only
  simp only [hcnd.1, hcnd.2.1, hcnd.2.2.1, hcnd.2.2.2.1, hcnd.2.2.2.2.1, hcnd.2.2.2.2.2.1,
    hcnd.2.2.2.2.2.2, ↓reduceIte, Nat.add_sub_cancel_left, hidx, and_true]

private theorem slotTau_w1 (m S : Nat) (C : OracleCircuit.Circuit)
    (hok : 1 ≤ synthGmax S ∧ m + 3 ≤ S) {t idx : Nat}
    (ht : t < synthGmax S) (hidx : idx < synthTcnt m) :
    (svW1 m S t idx).eval (slotTau m S C) =
      if h : t < C.gates.length then
        let valFn (u : Nat) :=
          if u < C.gates.length then
            OracleCircuit.lookup
              (OracleCircuit.evalGates emptyOracle ((wordsOfLen m).getD idx []) C.gates []) u
          else false
        match C.gates[t]'h with
        | .input i => valFn i
        | .neg i => valFn i
        | .conj i _ => valFn i
        | _ => false
      else false := by
  refine (svVar_slot_eval m S C hok ht (8 + synthW1 m S + synthW2 S + synthTcnt m + idx)
    ((svField_lt_stride m S).2.2.2.2.2.2.2.1 idx hidx) (by omega)).trans ?_
  have hcnd : ¬ (8 + synthW1 m S + synthW2 S + synthTcnt m + idx = 0) ∧
      ¬ (8 + synthW1 m S + synthW2 S + synthTcnt m + idx = 1) ∧
      ¬ (8 + synthW1 m S + synthW2 S + synthTcnt m + idx = 2) ∧
      ¬ (8 + synthW1 m S + synthW2 S + synthTcnt m + idx < 8) ∧
      ¬ (8 + synthW1 m S + synthW2 S + synthTcnt m + idx < 8 + synthW1 m S) ∧
      ¬ (8 + synthW1 m S + synthW2 S + synthTcnt m + idx < 8 + synthW1 m S + synthW2 S) ∧
      ¬ (8 + synthW1 m S + synthW2 S + synthTcnt m + idx < 8 + synthW1 m S + synthW2 S + synthTcnt m) ∧
      8 + synthW1 m S + synthW2 S + synthTcnt m + idx < 8 + synthW1 m S + synthW2 S + 2 * synthTcnt m := by omega
  unfold slotWitnessFun; dsimp only
  simp only [hcnd.1, hcnd.2.1, hcnd.2.2.1, hcnd.2.2.2.1, hcnd.2.2.2.2.1, hcnd.2.2.2.2.2.1,
    hcnd.2.2.2.2.2.2.1, hcnd.2.2.2.2.2.2.2, ↓reduceIte,
    show 8 + synthW1 m S + synthW2 S + synthTcnt m + idx -
      (8 + synthW1 m S + synthW2 S + synthTcnt m) = idx from by omega, hidx, and_true]

private theorem slotTau_w2 (m S : Nat) (C : OracleCircuit.Circuit)
    (hok : 1 ≤ synthGmax S ∧ m + 3 ≤ S) {t idx : Nat}
    (ht : t < synthGmax S) (hidx : idx < synthTcnt m) :
    (svW2 m S t idx).eval (slotTau m S C) =
      if h : t < C.gates.length then
        match C.gates[t]'h with
        | .conj _ j =>
          if j < C.gates.length then
            OracleCircuit.lookup
              (OracleCircuit.evalGates emptyOracle ((wordsOfLen m).getD idx []) C.gates []) j
          else false
        | _ => false
      else false := by
  refine (svVar_slot_eval m S C hok ht (8 + synthW1 m S + synthW2 S + 2 * synthTcnt m + idx)
    ((svField_lt_stride m S).2.2.2.2.2.2.2.2.1 idx hidx) (by omega)).trans ?_
  have hcnd : ¬ (8 + synthW1 m S + synthW2 S + 2 * synthTcnt m + idx = 0) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 2 * synthTcnt m + idx = 1) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 2 * synthTcnt m + idx = 2) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 2 * synthTcnt m + idx < 8) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 2 * synthTcnt m + idx < 8 + synthW1 m S) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 2 * synthTcnt m + idx < 8 + synthW1 m S + synthW2 S) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 2 * synthTcnt m + idx < 8 + synthW1 m S + synthW2 S + synthTcnt m) ∧
      ¬ (8 + synthW1 m S + synthW2 S + 2 * synthTcnt m + idx < 8 + synthW1 m S + synthW2 S + 2 * synthTcnt m) ∧
      8 + synthW1 m S + synthW2 S + 2 * synthTcnt m + idx < 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m := by omega
  unfold slotWitnessFun; dsimp only
  simp only [hcnd.1, hcnd.2.1, hcnd.2.2.1, hcnd.2.2.2.1, hcnd.2.2.2.2.1, hcnd.2.2.2.2.2.1,
    hcnd.2.2.2.2.2.2.1, hcnd.2.2.2.2.2.2.2.1, hcnd.2.2.2.2.2.2.2.2, ↓reduceIte,
    show 8 + synthW1 m S + synthW2 S + 2 * synthTcnt m + idx -
      (8 + synthW1 m S + synthW2 S + 2 * synthTcnt m) = idx from by omega, hidx, and_true]

private theorem slotTau_num (m S : Nat) (C : OracleCircuit.Circuit)
    (hok : 1 ≤ synthGmax S ∧ m + 3 ≤ S) {t b : Nat}
    (ht : t < synthGmax S) (hb : b < synthB S) :
    let d1 := if h : t < C.gates.length then gateDelta1 (C.gates[t]'h) (decide (t < C.output)) else 0
    let d2 := if h : t < C.gates.length then gateDelta2 (C.gates[t]'h) else 0
    let prev := slotPrevLen C t
    let mid := prev + d1
    let acc := mid + d2
    (svDelta1 m S t b).eval (slotTau m S C) = d1.testBit b ∧
    (svDelta2 m S t b).eval (slotTau m S C) = d2.testBit b ∧
    (svMidAcc m S t b).eval (slotTau m S C) = mid.testBit b ∧
    (svAcc m S t b).eval (slotTau m S C) = acc.testBit b ∧
    (svCarry1 m S t b).eval (slotTau m S C) = decide (2 ^ (b + 1) ≤ prev % 2 ^ (b + 1) + d1 % 2 ^ (b + 1)) ∧
    (svCarry2 m S t b).eval (slotTau m S C) = decide (2 ^ (b + 1) ≤ mid % 2 ^ (b + 1) + d2 % 2 ^ (b + 1)) := by
  have hfld := svField_lt_stride m S
  exact ⟨
    (svVar_slot_eval m S C hok ht _ (hfld.2.2.2.2.2.2.2.2.2.1 b hb) (by omega)).trans
      (slotWitnessFun_delta1 m S C hb),
    (svVar_slot_eval m S C hok ht _ (hfld.2.2.2.2.2.2.2.2.2.2.1 b hb) (by omega)).trans
      (slotWitnessFun_delta2 m S C hb),
    (svVar_slot_eval m S C hok ht _ (hfld.2.2.2.2.2.2.2.2.2.2.2.1 b hb) (by omega)).trans
      (slotWitnessFun_mid m S C hb),
    (svVar_slot_eval m S C hok ht _ (hfld.2.2.2.2.2.2.2.2.2.2.2.2.1 b hb) (by omega)).trans
      (slotWitnessFun_acc m S C hb),
    (svVar_slot_eval m S C hok ht _ (hfld.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b hb) (by omega)).trans
      (slotWitnessFun_carry1 m S C hb),
    (svVar_slot_eval m S C hok ht _ (hfld.2.2.2.2.2.2.2.2.2.2.2.2.2.2 b hb) (by omega)).trans
      (slotWitnessFun_carry2 m S C hb)⟩

private theorem eval_fImpl_false {V : Nat} {a b : FiniteSearch.Formula V} {τ : Fin V → Bool}
    (ha : a.eval τ = false) : (fImpl a b).eval τ = true := by
  simp only [eval_fImpl, ha, Bool.not_false, Bool.true_or]

private theorem eval_fImpl_true {V : Nat} {a b : FiniteSearch.Formula V} {τ : Fin V → Bool}
    (ha : a.eval τ = true) : (fImpl a b).eval τ = b.eval τ := by
  simp only [eval_fImpl, ha, Bool.not_true, Bool.false_or]

private theorem evalGates_getElem_nil (A : Word → Bool) (z : Word)
    (gs : List OracleCircuit.Gate) (t : Nat) (ht : t < gs.length) :
    OracleCircuit.lookup (OracleCircuit.evalGates A z gs []) t =
      (gs[t]'ht).eval A z ((OracleCircuit.evalGates A z gs []).take t) := by
  simpa using evalGates_getElem A z gs [] t ht

private theorem slotCEval_complete (m S : Nat) (C : OracleCircuit.Circuit)
    (hwf : C.WellFormed) (hno : ∀ g ∈ C.gates, match g with | .oracle _ => False | _ => True)
    (hok : 1 ≤ synthGmax S ∧ m + 3 ≤ S) {t : Nat} (ht : t < synthGmax S) :
    (fAndList ((List.range (synthTcnt m)).map fun idx =>
      let z := (wordsOfLen m).getD idx []
      fAndList [
        fImpl (svIsOut m S t) (fIff (svVal m S t idx) (svTable m S idx)),
        fImpl (.conj (svActive m S t) (svKind m S t 0)) (.neg (svVal m S t idx)),
        fImpl (.conj (svActive m S t) (svKind m S t 1)) (svVal m S t idx),
        fImpl (.conj (svActive m S t) (svKind m S t 2))
          (fAndList ((List.range m).map fun u =>
            fImpl (svArg1 m S t u)
              (if OracleCircuit.lookup z u then svVal m S t idx else .neg (svVal m S t idx)))),
        fImpl (.conj (svActive m S t) (svKind m S t 3))
          (fAndList ((List.range t).map fun u =>
            fImpl (svArg1 m S t u) (fIff (svVal m S t idx) (.neg (svVal m S u idx))))),
        fAndList ((List.range t).map fun u =>
          fImpl (svArg1 m S t u) (fIff (svW1 m S t idx) (svVal m S u idx))),
        fAndList ((List.range t).map fun v =>
          fImpl (svArg2 m S t v) (fIff (svW2 m S t idx) (svVal m S v idx))),
        fImpl (.conj (svActive m S t) (svKind m S t 4))
          (fIff (svVal m S t idx) (.conj (svW1 m S t idx) (svW2 m S t idx)))
      ])).eval (slotTau m S C) = true := by
  have hout : C.output < C.gates.length := hwf.1
  simp only [eval_fAndList, List.mem_map, List.mem_range]
  rintro fev ⟨idx, hidx, rfl⟩
  let ws := wordsOfLen m
  have hws_lt : idx < ws.length := by simp only [ws, wordsOfLen_length]; exact hidx
  have hz_eq : (wordsOfLen m).getD idx [] = ws[idx]'hws_lt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hws_lt]; rfl
  have htab_eq : (circuitTable m C).getD idx false =
      evalPure C ((wordsOfLen m).getD idx []) := by
    rw [hz_eq]
    have hct_lt : idx < (circuitTable m C).length := by simp only [circuitTable_length]; exact hidx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hct_lt]
    dsimp only [ws]
    simp only [Option.getD_some, circuitTable, List.getElem_map]
  simp only [eval_fAndList, List.mem_cons, List.not_mem_nil, or_false]
  rintro fc (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · by_cases hto : t = C.output
    · subst hto
      rw [eval_fImpl_true (by rw [slotTau_isOut m S C hok ht]; exact decide_eq_true rfl)]
      rw [eval_fIff, slotTau_val m S C hok ht hidx]
      dsimp only [slotTau]
      rw [svTable_eval m S idx hidx]
      simp only [hout, ↓reduceIte, htab_eq, evalPure, OracleCircuit.evaluate, beq_self_eq_true]
    · exact eval_fImpl_false (by rw [slotTau_isOut m S C hok ht]; exact decide_eq_false hto)
  · by_cases htg : t < C.gates.length
    · cases hg : C.gates[t]'htg with
      | falsum =>
        rw [eval_fImpl_true (by
          simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht,
            slotTau_kind m S C hok 0 ht (by decide), htg, ↓reduceDIte, hg]; rfl)]
        simp only [FiniteSearch.Formula.eval, slotTau_val m S C hok ht hidx, htg, ↓reduceIte,
          Bool.not_eq_true']
        rw [evalGates_getElem_nil emptyOracle ((wordsOfLen m).getD idx []) C.gates t htg]
        simp only [hg, OracleCircuit.Gate.eval]
      | verum | input _ | neg _ | conj _ _ =>
        exact eval_fImpl_false (by
          simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht,
            slotTau_kind m S C hok 0 ht (by decide), htg, ↓reduceDIte, hg]; rfl)
      | oracle _ =>
        have hgno := hno (C.gates[t]'htg) (List.getElem_mem htg)
        rw [hg] at hgno; exact False.elim hgno
    · exact eval_fImpl_false (by
        simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht, htg, decide_false,
          Bool.false_and])
  · by_cases htg : t < C.gates.length
    · cases hg : C.gates[t]'htg with
      | verum =>
        rw [eval_fImpl_true (by
          simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht,
            slotTau_kind m S C hok 1 ht (by decide), htg, ↓reduceDIte, hg]; rfl)]
        simp only [slotTau_val m S C hok ht hidx, htg, ↓reduceIte]
        rw [evalGates_getElem_nil emptyOracle ((wordsOfLen m).getD idx []) C.gates t htg]
        simp only [hg, OracleCircuit.Gate.eval]
      | falsum | input _ | neg _ | conj _ _ =>
        exact eval_fImpl_false (by
          simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht,
            slotTau_kind m S C hok 1 ht (by decide), htg, ↓reduceDIte, hg]; rfl)
      | oracle _ =>
        have hgno := hno (C.gates[t]'htg) (List.getElem_mem htg)
        rw [hg] at hgno; exact False.elim hgno
    · exact eval_fImpl_false (by
        simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht, htg, decide_false,
          Bool.false_and])
  · by_cases htg : t < C.gates.length
    · cases hg : C.gates[t]'htg with
      | input i =>
        rw [eval_fImpl_true (by
          simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht,
            slotTau_kind m S C hok 2 ht (by decide), htg, ↓reduceDIte, hg]; rfl)]
        simp only [eval_fAndList, List.mem_map, List.mem_range]
        rintro fi ⟨u, hu, rfl⟩
        have hu_w1 : u < synthW1 m S := by simp only [synthW1]; omega
        by_cases hui : u = i
        · subst hui
          rw [eval_fImpl_true (by
            rw [slotTau_arg1 m S C hok ht hu_w1]; simp only [htg, ↓reduceDIte, hg, decide_true])]
          have hv_eq : (svVal m S t idx).eval (slotTau m S C) =
              OracleCircuit.lookup ((wordsOfLen m).getD idx []) u := by
            rw [slotTau_val m S C hok ht hidx]
            simp only [htg, ↓reduceIte]
            rw [evalGates_getElem_nil emptyOracle ((wordsOfLen m).getD idx []) C.gates t htg]
            simp only [hg, OracleCircuit.Gate.eval]
          cases hlu : OracleCircuit.lookup ((wordsOfLen m).getD idx []) u
          · simp only [Bool.false_eq_true, ↓reduceIte, FiniteSearch.Formula.eval, hv_eq, hlu,
              Bool.not_false]
          · simp only [↓reduceIte, hv_eq, hlu]
        · exact eval_fImpl_false (by
            rw [slotTau_arg1 m S C hok ht hu_w1]
            simp only [htg, ↓reduceDIte, hg, decide_eq_false hui])
      | falsum | verum | neg _ | conj _ _ =>
        exact eval_fImpl_false (by
          simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht,
            slotTau_kind m S C hok 2 ht (by decide), htg, ↓reduceDIte, hg]; rfl)
      | oracle _ =>
        have hgno := hno (C.gates[t]'htg) (List.getElem_mem htg)
        rw [hg] at hgno; exact False.elim hgno
    · exact eval_fImpl_false (by
        simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht, htg, decide_false,
          Bool.false_and])
  · by_cases htg : t < C.gates.length
    · cases hg : C.gates[t]'htg with
      | neg i =>
        rw [eval_fImpl_true (by
          simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht,
            slotTau_kind m S C hok 3 ht (by decide), htg, ↓reduceDIte, hg]; rfl)]
        simp only [eval_fAndList, List.mem_map, List.mem_range]
        rintro fn ⟨u, hu, rfl⟩
        have hu_w1 : u < synthW1 m S := by simp only [synthW1]; omega
        have hu_g : u < synthGmax S := by omega
        have hu_lt : u < C.gates.length := by omega
        by_cases hui : u = i
        · subst hui
          rw [eval_fImpl_true (by
            rw [slotTau_arg1 m S C hok ht hu_w1]; simp only [htg, ↓reduceDIte, hg, decide_true])]
          simp only [eval_fIff, FiniteSearch.Formula.eval, slotTau_val m S C hok ht hidx,
            slotTau_val m S C hok hu_g hidx, htg, hu_lt, ↓reduceIte, beq_iff_eq]
          rw [evalGates_getElem_nil emptyOracle ((wordsOfLen m).getD idx []) C.gates t htg]
          simp only [hg, OracleCircuit.Gate.eval, OracleCircuit.lookup, List.getElem?_take,
            hu, ↓reduceIte]
        · exact eval_fImpl_false (by
            rw [slotTau_arg1 m S C hok ht hu_w1]
            simp only [htg, ↓reduceDIte, hg, decide_eq_false hui])
      | falsum | verum | input _ | conj _ _ =>
        exact eval_fImpl_false (by
          simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht,
            slotTau_kind m S C hok 3 ht (by decide), htg, ↓reduceDIte, hg]; rfl)
      | oracle _ =>
        have hgno := hno (C.gates[t]'htg) (List.getElem_mem htg)
        rw [hg] at hgno; exact False.elim hgno
    · exact eval_fImpl_false (by
        simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht, htg, decide_false,
          Bool.false_and])
  · simp only [eval_fAndList, List.mem_map, List.mem_range]
    rintro fw1 ⟨u, hu, rfl⟩
    by_cases htg : t < C.gates.length
    · have hu_w1 : u < synthW1 m S := by simp only [synthW1]; omega
      have hu_g : u < synthGmax S := by omega
      have hu_lt : u < C.gates.length := by omega
      cases hg : C.gates[t]'htg with
      | input i | neg i | conj i _ =>
        by_cases hui : u = i
        · subst hui
          rw [eval_fImpl_true (by
            rw [slotTau_arg1 m S C hok ht hu_w1]; simp only [htg, ↓reduceDIte, hg, decide_true])]
          simp only [eval_fIff, slotTau_w1 m S C hok ht hidx, slotTau_val m S C hok hu_g hidx,
            htg, ↓reduceDIte, hg, hu_lt, ↓reduceIte, beq_self_eq_true]
        · exact eval_fImpl_false (by
            rw [slotTau_arg1 m S C hok ht hu_w1]
            simp only [htg, ↓reduceDIte, hg, decide_eq_false hui])
      | falsum | verum | oracle _ =>
        exact eval_fImpl_false (by
          rw [slotTau_arg1 m S C hok ht hu_w1]; simp only [htg, ↓reduceDIte, hg])
    · exact eval_fImpl_false (by
        rw [slotTau_arg1 m S C hok ht (by simp only [synthW1]; omega)]; simp only [htg, ↓reduceDIte])
  · simp only [eval_fAndList, List.mem_map, List.mem_range]
    rintro fw2 ⟨v, hv, rfl⟩
    by_cases htg : t < C.gates.length
    · have hv_w2 : v < synthW2 S := by simp only [synthW2]; omega
      have hv_g : v < synthGmax S := by omega
      have hv_lt : v < C.gates.length := by omega
      cases hg : C.gates[t]'htg with
      | conj _ j =>
        by_cases hvj : v = j
        · subst hvj
          rw [eval_fImpl_true (by
            rw [slotTau_arg2 m S C hok ht hv_w2]; simp only [htg, ↓reduceDIte, hg, decide_true])]
          simp only [eval_fIff, slotTau_w2 m S C hok ht hidx, slotTau_val m S C hok hv_g hidx,
            htg, ↓reduceDIte, hg, hv_lt, ↓reduceIte, beq_self_eq_true]
        · exact eval_fImpl_false (by
            rw [slotTau_arg2 m S C hok ht hv_w2]
            simp only [htg, ↓reduceDIte, hg, decide_eq_false hvj])
      | falsum | verum | input _ | neg _ | oracle _ =>
        exact eval_fImpl_false (by
          rw [slotTau_arg2 m S C hok ht hv_w2]; simp only [htg, ↓reduceDIte, hg])
    · exact eval_fImpl_false (by
        rw [slotTau_arg2 m S C hok ht (by simp only [synthW2]; omega)]; simp only [htg, ↓reduceDIte])
  · by_cases htg : t < C.gates.length
    · have hvalid := hwf.2 ⟨t, htg⟩
      cases hg : C.gates[t]'htg with
      | conj i j =>
        simp only [hg, OracleCircuit.Gate.valid, decide_eq_true_eq] at hvalid
        have hi_lt : i < C.gates.length := by omega
        have hj_lt : j < C.gates.length := by omega
        rw [eval_fImpl_true (by
          simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht,
            slotTau_kind m S C hok 4 ht (by decide), htg, ↓reduceDIte, hg]; rfl)]
        simp only [eval_fIff, FiniteSearch.Formula.eval, slotTau_val m S C hok ht hidx,
          slotTau_w1 m S C hok ht hidx, slotTau_w2 m S C hok ht hidx, htg, ↓reduceDIte, hg,
          hi_lt, hj_lt, ↓reduceIte, beq_iff_eq]
        rw [evalGates_getElem_nil emptyOracle ((wordsOfLen m).getD idx []) C.gates t htg]
        simp only [hg, OracleCircuit.Gate.eval, OracleCircuit.lookup, List.getElem?_take,
          hvalid.1, hvalid.2, ↓reduceIte]
      | falsum | verum | input _ | neg _ =>
        exact eval_fImpl_false (by
          simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht,
            slotTau_kind m S C hok 4 ht (by decide), htg, ↓reduceDIte, hg]; rfl)
      | oracle _ =>
        have hgno := hno (C.gates[t]'htg) (List.getElem_mem htg)
        rw [hg] at hgno; exact False.elim hgno
    · exact eval_fImpl_false (by
        simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht, htg, decide_false,
          Bool.false_and])

private theorem slotCLen_complete (m S : Nat) (C : OracleCircuit.Circuit)
    (hwf : C.WellFormed) (hvc : C.varCount = m)
    (hno : ∀ g ∈ C.gates, match g with | .oracle _ => False | _ => True)
    (hok : 1 ≤ synthGmax S ∧ m + 3 ≤ S) (hprev_le_S : ∀ t, slotPrevLen C t ≤ S)
    {t : Nat} (ht : t < synthGmax S) :
    (fAndList [
      fImpl (.neg (svActive m S t)) (fEqConst (synthB S) (svDelta1 m S t) 0),
      fImpl (.conj (svActive m S t) (fDisj (svKind m S t 0) (svKind m S t 1)))
        (.conj (fImpl (svBeforeOut m S t) (fEqConst (synthB S) (svDelta1 m S t) 5))
               (fImpl (.neg (svBeforeOut m S t)) (fEqConst (synthB S) (svDelta1 m S t) 4))),
      fImpl (.conj (svActive m S t) (fDisj (svKind m S t 2) (svKind m S t 3)))
        (fAndList ((List.range (synthW1 m S)).map fun u =>
          fImpl (svArg1 m S t u)
            (.conj (fImpl (svBeforeOut m S t) (fEqConst (synthB S) (svDelta1 m S t) (6 + u)))
                   (fImpl (.neg (svBeforeOut m S t)) (fEqConst (synthB S) (svDelta1 m S t) (5 + u)))))),
      fImpl (.conj (svActive m S t) (svKind m S t 4))
        (fAndList ((List.range (synthW1 m S)).map fun u =>
          fImpl (svArg1 m S t u)
            (.conj (fImpl (svBeforeOut m S t) (fEqConst (synthB S) (svDelta1 m S t) (7 + u)))
                   (fImpl (.neg (svBeforeOut m S t)) (fEqConst (synthB S) (svDelta1 m S t) (6 + u)))))),
      fImpl (fDisj (.neg (svActive m S t)) (.neg (svKind m S t 4)))
        (fEqConst (synthB S) (svDelta2 m S t) 0),
      fImpl (.conj (svActive m S t) (svKind m S t 4))
        (fAndList ((List.range (synthW2 S)).map fun v =>
          fImpl (svArg2 m S t v) (fEqConst (synthB S) (svDelta2 m S t) v))),
      fRippleAdd (synthB S) (svPrevAcc m S t) (svDelta1 m S t) (svCarry1 m S t) (svMidAcc m S t),
      .neg (svCarry1 m S t (synthB S - 1)),
      fRippleAdd (synthB S) (svMidAcc m S t) (svDelta2 m S t) (svCarry2 m S t) (svAcc m S t),
      .neg (svCarry2 m S t (synthB S - 1))
    ]).eval (slotTau m S C) = true := by
  have hBpos : 0 < synthB S := bitLen_pos_iff.mpr (by omega)
  have hpowB : 4 * S + 32 < 2 ^ synthB S := lt_two_pow_bitLen (4 * S + 32)
  have hprev_lt : slotPrevLen C t < 2 ^ synthB S :=
    lt_of_le_of_lt (hprev_le_S t) (by omega : S < 2 ^ synthB S)
  have htS : t ≤ S := by have ht' := ht; simp only [synthGmax] at ht'; omega
  have hmS : m ≤ S := by omega
  let d1 := if h : t < C.gates.length then gateDelta1 (C.gates[t]'h) (decide (t < C.output)) else 0
  let d2 := if h : t < C.gates.length then gateDelta2 (C.gates[t]'h) else 0
  have hd1_le : d1 ≤ 7 + max m S := by
    dsimp only [d1]
    split_ifs with htg
    · have hgno := hno (C.gates[t]'htg) (List.getElem_mem htg)
      have hvalid := hwf.2 ⟨t, htg⟩
      cases hg : C.gates[t]'htg with
      | falsum | verum => simp only [gateDelta1]; split_ifs <;> omega
      | input i | neg i | conj i _ =>
        simp only [hg, OracleCircuit.Gate.valid, decide_eq_true_eq] at hvalid
        simp only [gateDelta1]; split_ifs <;> omega
      | oracle _ => rw [hg] at hgno; exact False.elim hgno
    · omega
  have hd2_le : d2 ≤ S := by
    dsimp only [d2]
    split_ifs with htg
    · have hvalid := hwf.2 ⟨t, htg⟩
      cases hg : C.gates[t]'htg with
      | conj _ j =>
        simp only [hg, OracleCircuit.Gate.valid, decide_eq_true_eq] at hvalid
        simp only [gateDelta2]; omega
      | falsum | verum | input _ | neg _ | oracle _ => simp only [gateDelta2]; omega
    · omega
  have hpt : slotPrevLen C t ≤ S := hprev_le_S t
  have hmid_lt : slotPrevLen C t + d1 < 2 ^ synthB S := by omega
  have hd1_lt : d1 < 2 ^ synthB S := by omega
  have hd2_lt : d2 < 2 ^ synthB S := by omega
  have hdelta1_ite : ∀ (htg : t < C.gates.length) (c1 c0 : Nat),
      gateDelta1 (C.gates[t]'htg) true = c1 → gateDelta1 (C.gates[t]'htg) false = c0 →
      (fImpl (svBeforeOut m S t) (fEqConst (synthB S) (svDelta1 m S t) c1)).eval (slotTau m S C) = true ∧
      (fImpl (.neg (svBeforeOut m S t)) (fEqConst (synthB S) (svDelta1 m S t) c0)).eval (slotTau m S C) = true := by
    intro htg c1 c0 hc1 hc0
    constructor
    · by_cases hto : t < C.output
      · rw [eval_fImpl_true (by rw [slotTau_beforeOut m S C hok ht]; exact decide_eq_true hto)]
        exact (eval_fEqConst _ _ _ _).mpr (fun b hb => by
          rw [(slotTau_num m S C hok ht hb).1]; simp only [htg, ↓reduceDIte, hto, decide_true, hc1])
      · exact eval_fImpl_false (by rw [slotTau_beforeOut m S C hok ht]; exact decide_eq_false hto)
    · by_cases hto : t < C.output
      · exact eval_fImpl_false (by
          simp only [FiniteSearch.Formula.eval, slotTau_beforeOut m S C hok ht, decide_eq_true hto, Bool.not_true])
      · rw [eval_fImpl_true (by
          simp only [FiniteSearch.Formula.eval, slotTau_beforeOut m S C hok ht, decide_eq_false hto, Bool.not_false])]
        exact (eval_fEqConst _ _ _ _).mpr (fun b hb => by
          rw [(slotTau_num m S C hok ht hb).1]; simp only [htg, ↓reduceDIte, hto, decide_false, hc0])
  simp only [eval_fAndList, List.mem_cons, List.not_mem_nil, or_false]
  rintro fl (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · by_cases htg : t < C.gates.length
    · exact eval_fImpl_false (by
        simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht, htg, decide_true,
          Bool.not_true])
    · rw [eval_fImpl_true (by
        simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht, htg, decide_false,
          Bool.not_false])]
      exact (eval_fEqConst _ _ _ _).mpr (fun b hb => by
        rw [(slotTau_num m S C hok ht hb).1]; simp only [htg, ↓reduceDIte, Nat.zero_testBit])
  · by_cases htg : t < C.gates.length
    · cases hg : C.gates[t]'htg with
      | falsum | verum =>
        rw [eval_fImpl_true (by
          simp only [FiniteSearch.Formula.eval, eval_fDisj, slotTau_active m S C hok ht,
            slotTau_kind m S C hok 0 ht (by decide), slotTau_kind m S C hok 1 ht (by decide),
            htg, ↓reduceDIte, hg]; rfl)]
        simpa only [FiniteSearch.Formula.eval, Bool.and_eq_true] using
          hdelta1_ite htg 5 4 (by rw [hg]; rfl) (by rw [hg]; rfl)
      | input _ | neg _ | conj _ _ =>
        exact eval_fImpl_false (by
          simp only [FiniteSearch.Formula.eval, eval_fDisj, slotTau_active m S C hok ht,
            slotTau_kind m S C hok 0 ht (by decide), slotTau_kind m S C hok 1 ht (by decide),
            htg, ↓reduceDIte, hg]; rfl)
      | oracle _ =>
        have hgno := hno (C.gates[t]'htg) (List.getElem_mem htg)
        rw [hg] at hgno; exact False.elim hgno
    · exact eval_fImpl_false (by
        simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht, htg, decide_false,
          Bool.false_and])
  · by_cases htg : t < C.gates.length
    · cases hg : C.gates[t]'htg with
      | input i | neg i =>
        rw [eval_fImpl_true (by
          simp only [FiniteSearch.Formula.eval, eval_fDisj, slotTau_active m S C hok ht,
            slotTau_kind m S C hok 2 ht (by decide), slotTau_kind m S C hok 3 ht (by decide),
            htg, ↓reduceDIte, hg]; rfl)]
        simp only [eval_fAndList, List.mem_map, List.mem_range]
        rintro fu ⟨u, hu, rfl⟩
        by_cases hui : u = i
        · subst hui
          rw [eval_fImpl_true (by
            rw [slotTau_arg1 m S C hok ht hu]; simp only [htg, ↓reduceDIte, hg, decide_true])]
          simpa only [FiniteSearch.Formula.eval, Bool.and_eq_true] using
            hdelta1_ite htg (6 + u) (5 + u) (by rw [hg]; rfl) (by rw [hg]; rfl)
        · exact eval_fImpl_false (by
            rw [slotTau_arg1 m S C hok ht hu]; simp only [htg, ↓reduceDIte, hg, decide_eq_false hui])
      | falsum | verum | conj _ _ =>
        exact eval_fImpl_false (by
          simp only [FiniteSearch.Formula.eval, eval_fDisj, slotTau_active m S C hok ht,
            slotTau_kind m S C hok 2 ht (by decide), slotTau_kind m S C hok 3 ht (by decide),
            htg, ↓reduceDIte, hg]; rfl)
      | oracle _ =>
        have hgno := hno (C.gates[t]'htg) (List.getElem_mem htg)
        rw [hg] at hgno; exact False.elim hgno
    · exact eval_fImpl_false (by
        simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht, htg, decide_false,
          Bool.false_and])
  · by_cases htg : t < C.gates.length
    · cases hg : C.gates[t]'htg with
      | conj i _ =>
        rw [eval_fImpl_true (by
          simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht,
            slotTau_kind m S C hok 4 ht (by decide), htg, ↓reduceDIte, hg]; rfl)]
        simp only [eval_fAndList, List.mem_map, List.mem_range]
        rintro fu ⟨u, hu, rfl⟩
        by_cases hui : u = i
        · subst hui
          rw [eval_fImpl_true (by
            rw [slotTau_arg1 m S C hok ht hu]; simp only [htg, ↓reduceDIte, hg, decide_true])]
          simpa only [FiniteSearch.Formula.eval, Bool.and_eq_true] using
            hdelta1_ite htg (7 + u) (6 + u) (by rw [hg]; rfl) (by rw [hg]; rfl)
        · exact eval_fImpl_false (by
            rw [slotTau_arg1 m S C hok ht hu]; simp only [htg, ↓reduceDIte, hg, decide_eq_false hui])
      | falsum | verum | input _ | neg _ =>
        exact eval_fImpl_false (by
          simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht,
            slotTau_kind m S C hok 4 ht (by decide), htg, ↓reduceDIte, hg]; rfl)
      | oracle _ =>
        have hgno := hno (C.gates[t]'htg) (List.getElem_mem htg)
        rw [hg] at hgno; exact False.elim hgno
    · exact eval_fImpl_false (by
        simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht, htg, decide_false,
          Bool.false_and])
  · by_cases htg : t < C.gates.length
    · cases hg : C.gates[t]'htg with
      | conj _ _ =>
        exact eval_fImpl_false (by
          simp only [eval_fDisj, FiniteSearch.Formula.eval, slotTau_active m S C hok ht,
            slotTau_kind m S C hok 4 ht (by decide), htg, ↓reduceDIte, hg]; rfl)
      | falsum | verum | input _ | neg _ =>
        rw [eval_fImpl_true (by
          simp only [eval_fDisj, FiniteSearch.Formula.eval, slotTau_active m S C hok ht,
            slotTau_kind m S C hok 4 ht (by decide), htg, ↓reduceDIte, hg]; rfl)]
        exact (eval_fEqConst _ _ _ _).mpr (fun b hb => by
          rw [(slotTau_num m S C hok ht hb).2.1]
          simp only [htg, ↓reduceDIte, hg, gateDelta2, Nat.zero_testBit])
      | oracle _ =>
        have hgno := hno (C.gates[t]'htg) (List.getElem_mem htg)
        rw [hg] at hgno; exact False.elim hgno
    · rw [eval_fImpl_true (by
        simp only [eval_fDisj, FiniteSearch.Formula.eval, slotTau_active m S C hok ht,
          htg, decide_false, Bool.not_false, Bool.true_or])]
      exact (eval_fEqConst _ _ _ _).mpr (fun b hb => by
        rw [(slotTau_num m S C hok ht hb).2.1]; simp only [htg, ↓reduceDIte, Nat.zero_testBit])
  · by_cases htg : t < C.gates.length
    · cases hg : C.gates[t]'htg with
      | conj _ j =>
        rw [eval_fImpl_true (by
          simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht,
            slotTau_kind m S C hok 4 ht (by decide), htg, ↓reduceDIte, hg]; rfl)]
        simp only [eval_fAndList, List.mem_map, List.mem_range]
        rintro fv ⟨v, hv, rfl⟩
        by_cases hvj : v = j
        · subst hvj
          rw [eval_fImpl_true (by
            rw [slotTau_arg2 m S C hok ht hv]; simp only [htg, ↓reduceDIte, hg, decide_true])]
          exact (eval_fEqConst _ _ _ _).mpr (fun b hb => by
            rw [(slotTau_num m S C hok ht hb).2.1]; simp only [htg, ↓reduceDIte, hg, gateDelta2])
        · exact eval_fImpl_false (by
            rw [slotTau_arg2 m S C hok ht hv]; simp only [htg, ↓reduceDIte, hg, decide_eq_false hvj])
      | falsum | verum | input _ | neg _ =>
        exact eval_fImpl_false (by
          simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht,
            slotTau_kind m S C hok 4 ht (by decide), htg, ↓reduceDIte, hg]; rfl)
      | oracle _ =>
        have hgno := hno (C.gates[t]'htg) (List.getElem_mem htg)
        rw [hg] at hgno; exact False.elim hgno
    · exact eval_fImpl_false (by
        simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht, htg, decide_false,
          Bool.false_and])
  · refine eval_fRippleAdd_complete (synthB S) _ _ _ _ (slotTau m S C) (slotPrevLen C t) d1 ?_ ?_ ?_ ?_
    · intro b hb
      cases t with
      | zero =>
        simp only [svPrevAcc, ↓reduceIte, slotPrevLen, hvc]
        by_cases htb : (m + 3).testBit b
        · simp only [htb, ↓reduceIte, fTrue, FiniteSearch.Formula.eval, Bool.not_false]
        · simp only [htb, Bool.false_eq_true, ↓reduceIte, FiniteSearch.Formula.eval]
      | succ k =>
        have hk_g : k < synthGmax S := by omega
        simp only [svPrevAcc, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [(slotTau_num m S C hok hk_g hb).2.2.2.1]
        dsimp only [slotPrevLen]
        by_cases hk : k < C.gates.length <;> simp only [hk, ↓reduceDIte, Nat.add_zero]
    · intro b hb; exact (slotTau_num m S C hok ht hb).1
    · intro b hb; exact (slotTau_num m S C hok ht hb).2.2.1
    · intro b hb; exact (slotTau_num m S C hok ht hb).2.2.2.2.1
  · have hpt := hprev_le_S t
    have hmS : m ≤ S := by omega
    simp only [FiniteSearch.Formula.eval]
    rw [(slotTau_num m S C hok ht (Nat.sub_lt hBpos (by decide))).2.2.2.2.1]
    have hsub : synthB S - 1 + 1 = synthB S := Nat.sub_add_cancel hBpos
    rw [hsub, Nat.mod_eq_of_lt hprev_lt, Nat.mod_eq_of_lt hd1_lt]
    exact congrArg Bool.not (decide_eq_false (by omega))
  · refine eval_fRippleAdd_complete (synthB S) _ _ _ _ (slotTau m S C) (slotPrevLen C t + d1) d2 ?_ ?_ ?_ ?_
    · intro b hb; exact (slotTau_num m S C hok ht hb).2.2.1
    · intro b hb; exact (slotTau_num m S C hok ht hb).2.1
    · intro b hb; exact (slotTau_num m S C hok ht hb).2.2.2.1
    · intro b hb; exact (slotTau_num m S C hok ht hb).2.2.2.2.2
  · have hpt := hprev_le_S t
    have hmS : m ≤ S := by omega
    simp only [FiniteSearch.Formula.eval]
    rw [(slotTau_num m S C hok ht (Nat.sub_lt hBpos (by decide))).2.2.2.2.2]
    have hsub : synthB S - 1 + 1 = synthB S := Nat.sub_add_cancel hBpos
    rw [hsub, Nat.mod_eq_of_lt hmid_lt, Nat.mod_eq_of_lt hd2_lt]
    exact congrArg Bool.not (decide_eq_false (by omega))

private theorem varTableSynthFormula_complete_of_circuit (m S : Nat)
    (C : OracleCircuit.Circuit) (hwf : C.WellFormed) (hvc : C.varCount = m)
    (hle : (OracleCircuit.encode C).length ≤ S)
    (hno : ∀ g ∈ C.gates, match g with | .oracle _ => False | _ => True) :
    (varTableSynthFormula m S).eval (slotTau m S C) = true := by
  have hbounds := encode_circuit_min_bounds hwf hvc hle
  have hGpos : 1 ≤ C.gates.length := hbounds.1
  have hGle : C.gates.length ≤ synthGmax S := hbounds.2.1
  have hmS : m + 3 ≤ S := hbounds.2.2
  have hok : 1 ≤ synthGmax S ∧ m + 3 ≤ S := ⟨le_trans hGpos hGle, hmS⟩
  have hout : C.output < C.gates.length := hwf.1
  have hpowB : 4 * S + 32 < 2 ^ synthB S := lt_two_pow_bitLen (4 * S + 32)
  have hprev_le_S : ∀ t : Nat, slotPrevLen C t ≤ S := by
    intro t
    have henc_full := slotPrevLen_eq_prefix C hno C.gates.length (Nat.le_refl _)
    have henc_len := encode_circuit_length_eq C
    have hmin_out : min C.gates.length C.output = C.output := by omega
    have htake_all : C.gates.take C.gates.length = C.gates := List.take_length
    rw [hmin_out, htake_all, hvc] at henc_full
    have hfull_le : slotPrevLen C C.gates.length ≤ S := by omega
    by_cases ht : t ≤ C.gates.length
    · exact le_trans (slotPrevLen_mono C t C.gates.length ht) hfull_le
    · rw [slotPrevLen_ge_eq C t (by omega)]; exact hfull_le
  unfold varTableSynthFormula
  dsimp only
  split_ifs
  simp only [eval_fAndList, List.mem_cons, List.not_mem_nil, or_false]
  rintro g (rfl | rfl | rfl | rfl)
  · rw [slotTau_active m S C hok hok.1]; exact decide_eq_true hGpos
  · rw [eval_fExactOne]; exact ⟨C.output, by omega, fun j hj => slotTau_isOut m S C hok hj⟩
  · simp only [eval_fAndList, List.mem_map, List.mem_range]
    rintro fslot ⟨t, ht, rfl⟩
    unfold varTableSlotFormula; dsimp only
    simp only [eval_fAndList, List.mem_cons, List.not_mem_nil, or_false]
    rintro fc (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · by_cases hsucc : t + 1 < synthGmax S
      · simp only [hsucc, ↓reduceIte]
        by_cases h1 : t + 1 < C.gates.length
        · rw [eval_fImpl_true (by rw [slotTau_active m S C hok hsucc]; exact decide_eq_true h1)]
          rw [slotTau_active m S C hok ht]
          exact decide_eq_true (by omega)
        · exact eval_fImpl_false (by rw [slotTau_active m S C hok hsucc]; exact decide_eq_false h1)
      · simp only [hsucc, ↓reduceIte, fTrue, FiniteSearch.Formula.eval]; rfl
    · by_cases htout : t = C.output
      · subst htout
        rw [eval_fImpl_true (by rw [slotTau_isOut m S C hok ht]; exact decide_eq_true rfl)]
        rw [slotTau_active m S C hok ht]; exact decide_eq_true hout
      · exact eval_fImpl_false (by rw [slotTau_isOut m S C hok ht]; exact decide_eq_false htout)
    · by_cases ht0 : t = 0
      · subst ht0
        have h0_eq : decide (0 < C.output) = !decide (0 = C.output) := by
          rcases Nat.eq_or_lt_of_le (Nat.zero_le C.output) with h0 | h0
          · simp [← h0]
          · simp [Nat.ne_of_lt h0, h0]
        simp only [↓reduceIte, eval_fIff, FiniteSearch.Formula.eval,
          slotTau_beforeOut m S C hok ht, slotTau_isOut m S C hok ht, h0_eq, beq_self_eq_true]
      · have ht1 : t - 1 < synthGmax S := by omega
        have h_eq : decide (t < C.output) =
            (decide (t - 1 < C.output) && !decide (t = C.output)) := by
          rcases Nat.lt_trichotomy t C.output with hlt | heq | hgt
          · have h1 : t - 1 < C.output := by omega
            have hne : t ≠ C.output := Nat.ne_of_lt hlt
            simp only [hlt, h1, hne, decide_true, decide_false, Bool.not_false, Bool.and_true]
          · rw [heq]
            simp only [lt_irrefl, decide_false, decide_true, Bool.not_true, Bool.and_false]
          · have h1 : ¬ (t - 1 < C.output) := by omega
            have hne : t ≠ C.output := Nat.ne_of_gt hgt
            simp only [Nat.not_lt_of_gt hgt, h1, hne, decide_false, Bool.not_false, Bool.and_true]
        simp only [ht0, ↓reduceIte, eval_fIff, FiniteSearch.Formula.eval,
          slotTau_beforeOut m S C hok ht, slotTau_beforeOut m S C hok ht1,
          slotTau_isOut m S C hok ht, h_eq, beq_self_eq_true]
    · by_cases htg : t < C.gates.length
      · rw [eval_fImpl_true (by rw [slotTau_active m S C hok ht]; exact decide_eq_true htg)]
        rw [eval_fExactOne]
        have hgno := hno (C.gates[t]'htg) (List.getElem_mem htg)
        cases hg : C.gates[t]'htg with
        | falsum => exact ⟨0, by decide, fun k hk => by
            rw [slotTau_kind m S C hok k ht hk]; simp only [htg, ↓reduceDIte, hg]⟩
        | verum => exact ⟨1, by decide, fun k hk => by
            rw [slotTau_kind m S C hok k ht hk]; simp only [htg, ↓reduceDIte, hg]⟩
        | input _ => exact ⟨2, by decide, fun k hk => by
            rw [slotTau_kind m S C hok k ht hk]; simp only [htg, ↓reduceDIte, hg]⟩
        | neg _ => exact ⟨3, by decide, fun k hk => by
            rw [slotTau_kind m S C hok k ht hk]; simp only [htg, ↓reduceDIte, hg]⟩
        | conj _ _ => exact ⟨4, by decide, fun k hk => by
            rw [slotTau_kind m S C hok k ht hk]; simp only [htg, ↓reduceDIte, hg]⟩
        | oracle _ =>
          have hgno := hno (C.gates[t]'htg) (List.getElem_mem htg)
          rw [hg] at hgno; exact False.elim hgno
      · exact eval_fImpl_false (by rw [slotTau_active m S C hok ht]; exact decide_eq_false htg)
    · by_cases htg : t < C.gates.length
      · have hvalid := hwf.2 ⟨t, htg⟩
        cases hg : C.gates[t]'htg with
        | falsum | verum =>
          exact eval_fImpl_false (by
            simp only [FiniteSearch.Formula.eval, eval_fDisj, slotTau_active m S C hok ht,
              slotTau_kind m S C hok 2 ht (by decide), slotTau_kind m S C hok 3 ht (by decide),
              slotTau_kind m S C hok 4 ht (by decide), htg, ↓reduceDIte, hg]; rfl)
        | input i | neg i | conj i _ =>
          simp only [hg, OracleCircuit.Gate.valid, decide_eq_true_eq] at hvalid
          have hi_w1 : i < synthW1 m S := by simp only [synthW1]; omega
          rw [eval_fImpl_true (by
            simp only [FiniteSearch.Formula.eval, eval_fDisj, slotTau_active m S C hok ht,
              slotTau_kind m S C hok 2 ht (by decide), slotTau_kind m S C hok 3 ht (by decide),
              slotTau_kind m S C hok 4 ht (by decide), htg, ↓reduceDIte, hg]; rfl)]
          rw [eval_fExactOne]
          exact ⟨i, hi_w1, fun u hu => by
            rw [slotTau_arg1 m S C hok ht hu]; simp only [htg, ↓reduceDIte, hg]⟩
        | oracle _ =>
          have hgno := hno (C.gates[t]'htg) (List.getElem_mem htg)
          rw [hg] at hgno; exact False.elim hgno
      · exact eval_fImpl_false (by
          simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht, htg, decide_false,
            Bool.false_and])
    · by_cases htg : t < C.gates.length
      · have hvalid := hwf.2 ⟨t, htg⟩
        cases hg : C.gates[t]'htg with
        | input i =>
          simp only [hg, OracleCircuit.Gate.valid, decide_eq_true_eq] at hvalid
          rw [eval_fImpl_true (by
            simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht,
              slotTau_kind m S C hok 2 ht (by decide), htg, ↓reduceDIte, hg]; rfl)]
          simp only [eval_fAndList, List.mem_map, List.mem_range]
          rintro f0 ⟨u, hu, rfl⟩
          by_cases hum : u < m
          · simp only [hum, ↓reduceIte, eval_fTrue]
          · have hne : u ≠ i := by omega
            simp only [hum, ↓reduceIte, FiniteSearch.Formula.eval, slotTau_arg1 m S C hok ht hu,
              htg, ↓reduceDIte, hg, decide_eq_false hne, Bool.not_false]
        | falsum | verum | neg _ | conj _ _ =>
          exact eval_fImpl_false (by
            simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht,
              slotTau_kind m S C hok 2 ht (by decide), htg, ↓reduceDIte, hg]; rfl)
        | oracle _ =>
          have hgno := hno (C.gates[t]'htg) (List.getElem_mem htg)
          rw [hg] at hgno; exact False.elim hgno
      · exact eval_fImpl_false (by
          simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht, htg, decide_false,
            Bool.false_and])
    · by_cases htg : t < C.gates.length
      · have hvalid := hwf.2 ⟨t, htg⟩
        cases hg : C.gates[t]'htg with
        | neg i | conj i _ =>
          simp only [hg, OracleCircuit.Gate.valid, decide_eq_true_eq] at hvalid
          rw [eval_fImpl_true (by
            simp only [FiniteSearch.Formula.eval, eval_fDisj, slotTau_active m S C hok ht,
              slotTau_kind m S C hok 3 ht (by decide), slotTau_kind m S C hok 4 ht (by decide),
              htg, ↓reduceDIte, hg]; rfl)]
          simp only [eval_fAndList, List.mem_map, List.mem_range]
          rintro f0 ⟨u, hu, rfl⟩
          by_cases hut : u < t
          · simp only [hut, ↓reduceIte, eval_fTrue]
          · have hne : u ≠ i := by omega
            simp only [hut, ↓reduceIte, FiniteSearch.Formula.eval, slotTau_arg1 m S C hok ht hu,
              htg, ↓reduceDIte, hg, decide_eq_false hne, Bool.not_false]
        | falsum | verum | input _ =>
          exact eval_fImpl_false (by
            simp only [FiniteSearch.Formula.eval, eval_fDisj, slotTau_active m S C hok ht,
              slotTau_kind m S C hok 3 ht (by decide), slotTau_kind m S C hok 4 ht (by decide),
              htg, ↓reduceDIte, hg]; rfl)
        | oracle _ =>
          have hgno := hno (C.gates[t]'htg) (List.getElem_mem htg)
          rw [hg] at hgno; exact False.elim hgno
      · exact eval_fImpl_false (by
          simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht, htg, decide_false,
          Bool.false_and])
    · by_cases htg : t < C.gates.length
      · have hvalid := hwf.2 ⟨t, htg⟩
        cases hg : C.gates[t]'htg with
        | conj _ j =>
          simp only [hg, OracleCircuit.Gate.valid, decide_eq_true_eq] at hvalid
          have hj_w2 : j < synthW2 S := by simp only [synthW2]; omega
          rw [eval_fImpl_true (by
            simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht,
              slotTau_kind m S C hok 4 ht (by decide), htg, ↓reduceDIte, hg]; rfl)]
          rw [eval_fExactOne]
          exact ⟨j, hj_w2, fun v hv => by
            rw [slotTau_arg2 m S C hok ht hv]; simp only [htg, ↓reduceDIte, hg]⟩
        | falsum | verum | input _ | neg _ =>
          exact eval_fImpl_false (by
            simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht,
              slotTau_kind m S C hok 4 ht (by decide), htg, ↓reduceDIte, hg]; rfl)
        | oracle _ =>
          have hgno := hno (C.gates[t]'htg) (List.getElem_mem htg)
          rw [hg] at hgno; exact False.elim hgno
      · exact eval_fImpl_false (by
          simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht, htg, decide_false,
            Bool.false_and])
    · by_cases htg : t < C.gates.length
      · have hvalid := hwf.2 ⟨t, htg⟩
        cases hg : C.gates[t]'htg with
        | conj _ j =>
          simp only [hg, OracleCircuit.Gate.valid, decide_eq_true_eq] at hvalid
          rw [eval_fImpl_true (by
            simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht,
              slotTau_kind m S C hok 4 ht (by decide), htg, ↓reduceDIte, hg]; rfl)]
          simp only [eval_fAndList, List.mem_map, List.mem_range]
          rintro f0 ⟨v, hv, rfl⟩
          by_cases hvt : v < t
          · simp only [hvt, ↓reduceIte, eval_fTrue]
          · have hne : v ≠ j := by omega
            simp only [hvt, ↓reduceIte, FiniteSearch.Formula.eval, slotTau_arg2 m S C hok ht hv,
              htg, ↓reduceDIte, hg, decide_eq_false hne, Bool.not_false]
        | falsum | verum | input _ | neg _ =>
          exact eval_fImpl_false (by
            simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht,
              slotTau_kind m S C hok 4 ht (by decide), htg, ↓reduceDIte, hg]; rfl)
        | oracle _ =>
          have hgno := hno (C.gates[t]'htg) (List.getElem_mem htg)
          rw [hg] at hgno; exact False.elim hgno
      · exact eval_fImpl_false (by
          simp only [FiniteSearch.Formula.eval, slotTau_active m S C hok ht, htg, decide_false,
            Bool.false_and])
    · exact slotCEval_complete m S C hwf hno hok ht
    · exact slotCLen_complete m S C hwf hvc hno hok hprev_le_S ht
  · have hGm1 : synthGmax S - 1 < synthGmax S := Nat.sub_lt hok.1 (by decide)
    rw [(eval_fCmpConst (synthB S) (svAcc m S (synthGmax S - 1)) S (slotTau m S C)).2]
    have hbits : bitsToNat (synthB S) (fun j => (svAcc m S (synthGmax S - 1) j).eval (slotTau m S C)) =
        slotPrevLen C (synthGmax S) := by
      have hcong := bitsToNat_congr (synthB S) (fun j hj => (slotTau_num m S C hok hGm1 hj).2.2.2.1)
      have hlast : slotPrevLen C (synthGmax S - 1) +
          (if h : synthGmax S - 1 < C.gates.length then
            gateDelta1 (C.gates[synthGmax S - 1]'h) (decide (synthGmax S - 1 < C.output)) else 0) +
          (if h : synthGmax S - 1 < C.gates.length then
            gateDelta2 (C.gates[synthGmax S - 1]'h) else 0) =
          slotPrevLen C (synthGmax S) := by
        have heq : synthGmax S = (synthGmax S - 1) + 1 := (Nat.sub_add_cancel hok.1).symm
        conv_rhs => rw [heq]; dsimp only [slotPrevLen]
        by_cases hlt : synthGmax S - 1 < C.gates.length <;> simp only [hlt, ↓reduceDIte, Nat.add_assoc]
        omega
      rw [hcong, hlast, bitsToNat_testBit_eq (lt_of_le_of_lt (hprev_le_S _) (by omega : S < 2 ^ synthB S))]
    rw [hbits]
    exact decide_eq_true (hprev_le_S (synthGmax S))

theorem varTableSynthFormula_complete {m S : Nat} {T : Word} (hcov : T ∈ coveredTables m S) :
    ∃ w : Fin (synthWitnessCnt m S) → Bool,
      (varTableSynthFormula m S).eval (combAssign (wordToFinFun m T) w) = true := by
  obtain ⟨C, hlen, hwf, hvc, htab⟩ := (mem_coveredTables_iff m S T).mp hcov
  let C' := stripOracleCircuit C
  have hwf' := stripOracleCircuit_wellFormed hwf
  have hvc' : C'.varCount = m := hvc
  have hlen' : (OracleCircuit.encode C').length ≤ S :=
    le_trans (encode_stripOracleCircuit_length_le C) hlen
  have hno' : ∀ g ∈ C'.gates, match g with | .oracle _ => False | _ => True := by
    intro g hg
    obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg
    cases g₀ <;> trivial
  have htab' : circuitTable m C' = T := by
    rw [← htab]
    simp only [circuitTable, List.map_inj_left]
    intro z _
    exact evalPure_stripOracleCircuit C z
  refine ⟨synthWitnessForCircuit m S C', ?_⟩
  rw [← htab']
  exact varTableSynthFormula_complete_of_circuit m S C' hwf' hvc' hlen' hno'

/-! ### Soundness & Mass Bounds for `varTableSynthFormula` -/

private def findFirstFalse (a : Nat → Bool) : Nat → Nat → Nat
  | 0, acc => acc
  | fuel + 1, acc => if a acc then findFirstFalse a fuel (acc + 1) else acc

private theorem findFirstFalse_ge (a : Nat → Bool) :
    ∀ fuel acc, acc ≤ findFirstFalse a fuel acc
  | 0, acc => Nat.le_refl _
  | fuel + 1, acc => by
    dsimp only [findFirstFalse]
    split_ifs
    · exact Nat.le_trans (Nat.le_succ acc) (findFirstFalse_ge a fuel (acc + 1))
    · exact Nat.le_refl _

private theorem findFirstFalse_le (a : Nat → Bool) :
    ∀ fuel acc, findFirstFalse a fuel acc ≤ acc + fuel
  | 0, acc => Nat.le_refl _
  | fuel + 1, acc => by
    dsimp only [findFirstFalse]
    split_ifs
    · have := findFirstFalse_le a fuel (acc + 1); omega
    · omega

private theorem findFirstFalse_true_lt (a : Nat → Bool) :
    ∀ fuel acc, (∀ t < acc, a t = true) → ∀ t < findFirstFalse a fuel acc, a t = true
  | 0, acc, hacc, t, ht => hacc t ht
  | fuel + 1, acc, hacc, t, ht => by
    dsimp only [findFirstFalse] at ht
    split_ifs at ht with ha
    · refine findFirstFalse_true_lt a fuel (acc + 1) ?_ t ht
      intro u hu
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with hlt | rfl
      · exact hacc u hlt
      · exact ha
    · exact hacc t ht

private theorem findFirstFalse_false_at (a : Nat → Bool) :
    ∀ fuel acc, findFirstFalse a fuel acc < acc + fuel → a (findFirstFalse a fuel acc) = false
  | 0, acc, hlt => by simp [findFirstFalse] at hlt
  | fuel + 1, acc, hlt => by
    dsimp only [findFirstFalse] at hlt ⊢
    split_ifs at hlt ⊢ with ha
    · exact findFirstFalse_false_at a fuel (acc + 1) (by omega)
    · exact Bool.eq_false_iff.mpr ha

private theorem downward_closed_false {Gmax : Nat} {a : Nat → Bool}
    (hdown : ∀ t, t + 1 < Gmax → a (t + 1) = true → a t = true)
    {g : Nat} (hg_false : a g = false) :
    ∀ t, g ≤ t → t < Gmax → a t = false := by
  intro t hgt htG
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hgt
  induction d with
  | zero => simpa using hg_false
  | succ k ih =>
    have ih' := ih (by omega) (by omega)
    cases hak : a (g + k + 1) with
    | false => rfl
    | true =>
      have hprev := hdown (g + k) (by omega) hak
      rw [hprev] at ih'
      exact Bool.noConfusion ih'

private theorem findFirstFalse_downward {Gmax : Nat} {a : Nat → Bool}
    (hGpos : 1 ≤ Gmax) (ha0 : a 0 = true)
    (hdown : ∀ t, t + 1 < Gmax → a (t + 1) = true → a t = true) :
    let G := findFirstFalse a Gmax 0
    1 ≤ G ∧ G ≤ Gmax ∧ ∀ t < Gmax, a t = decide (t < G) := by
  dsimp only
  set G := findFirstFalse a Gmax 0
  have hGle : G ≤ Gmax := by simpa only [Nat.zero_add] using findFirstFalse_le a Gmax 0
  have htrue : ∀ t < G, a t = true := findFirstFalse_true_lt a Gmax 0 (fun _ ht => by omega)
  have hGpos' : 1 ≤ G := by
    cases hG : G with
    | zero =>
      have hlt : G < Gmax := by omega
      have hfalse := findFirstFalse_false_at a Gmax 0 (by simpa only [Nat.zero_add] using hlt)
      change a G = false at hfalse
      rw [hG, ha0] at hfalse
      exact Bool.noConfusion hfalse
    | succ _ => omega
  refine ⟨hGpos', hGle, fun t htG => ?_⟩
  by_cases htG' : t < G
  · simp only [htG', decide_true]; exact htrue t htG'
  · have hlt : G < Gmax := by omega
    have hfalse := findFirstFalse_false_at a Gmax 0 (by simpa only [Nat.zero_add] using hlt)
    have haf : a t = false := downward_closed_false hdown hfalse t (by omega) htG
    simp only [htG', decide_false]; exact haf

private def findTrueIdx (w : Nat) (p : Nat → Bool) : Nat :=
  ((List.range w).find? p).getD 0

private theorem findTrueIdx_spec {w : Nat} {p : Nat → Bool}
    (h : ∃ i, i < w ∧ ∀ j < w, p j = decide (j = i)) :
    findTrueIdx w p < w ∧ ∀ j < w, p j = decide (j = findTrueIdx w p) := by
  obtain ⟨i, hiw, hi⟩ := h
  unfold findTrueIdx
  cases hfind : (List.range w).find? p with
  | none =>
    have hnone := List.find?_eq_none.mp hfind i (List.mem_range.mpr hiw)
    rw [hi i hiw] at hnone
    simp at hnone
  | some i' =>
    have hsome := List.find?_some hfind
    have hmem : i' ∈ List.range w := List.mem_of_find?_eq_some hfind
    have hi'w : i' < w := List.mem_range.mp hmem
    have heq := hi i' hi'w
    rw [hsome, eq_comm, decide_eq_true_eq] at heq
    subst heq
    simpa [hiw] using hi

private def extractSynthGate (m S : Nat) (τ : Fin (synthVarCount m S) → Bool) (t : Nat) :
    OracleCircuit.Gate :=
  let k := findTrueIdx 5 (fun j => (svKind m S t j).eval τ)
  if k = 0 then .falsum
  else if k = 1 then .verum
  else if k = 2 then .input (findTrueIdx (synthW1 m S) (fun u => (svArg1 m S t u).eval τ))
  else if k = 3 then .neg (findTrueIdx (synthW1 m S) (fun u => (svArg1 m S t u).eval τ))
  else .conj (findTrueIdx (synthW1 m S) (fun u => (svArg1 m S t u).eval τ))
             (findTrueIdx (synthW2 S) (fun v => (svArg2 m S t v).eval τ))

private def reconstructSynthCircuit (m S : Nat) (τ : Fin (synthVarCount m S) → Bool) :
    OracleCircuit.Circuit :=
  let G := findFirstFalse (fun t => (svActive m S t).eval τ) (synthGmax S) 0
  let out := findTrueIdx (synthGmax S) (fun t => (svIsOut m S t).eval τ)
  ⟨m, (List.range G).map (extractSynthGate m S τ), out⟩

private theorem eval_svPrevAcc (m S t b : Nat) (τ : Fin (synthVarCount m S) → Bool) :
    (svPrevAcc m S t b).eval τ =
      if t = 0 then (m + 3).testBit b else (svAcc m S (t - 1) b).eval τ := by
  dsimp only [svPrevAcc]
  cases t with
  | zero =>
    simp only [↓reduceIte]
    cases (m + 3).testBit b <;> simp [fTrue, FiniteSearch.Formula.eval]
  | succ k => simp

private theorem bitsToNat_svPrevAcc (m S t : Nat) (τ : Fin (synthVarCount m S) → Bool)
    (hmS : m + 3 < 2 ^ synthB S) :
    bitsToNat (synthB S) (fun b => (svPrevAcc m S t b).eval τ) =
      if t = 0 then m + 3
      else bitsToNat (synthB S) (fun b => (svAcc m S (t - 1) b).eval τ) := by
  cases t with
  | zero =>
    simp only [↓reduceIte]
    rw [bitsToNat_congr (synthB S) (f₂ := fun b => (m + 3).testBit b)
      (fun b _ => by simp only [eval_svPrevAcc, ↓reduceIte])]
    exact bitsToNat_testBit_eq hmS
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact bitsToNat_congr (synthB S) (f₂ := fun b => (svAcc m S k b).eval τ)
      (fun b _ => by simp only [eval_svPrevAcc, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel])

private theorem eval_fAndList_cons {V : Nat} {a : FiniteSearch.Formula V}
    {as : List (FiniteSearch.Formula V)} {τ : Fin V → Bool}
    (h : (fAndList (a :: as)).eval τ = true) :
    a.eval τ = true ∧ (fAndList as).eval τ = true := by
  simpa only [fAndList, FiniteSearch.Formula.eval, Bool.and_eq_true] using h

private theorem slot_cActive {m S t : Nat} {τ : Fin (synthVarCount m S) → Bool}
    (h : (varTableSlotFormula m S t).eval τ = true) :
    (if t + 1 < synthGmax S then fImpl (svActive m S (t + 1)) (svActive m S t) else fTrue).eval τ = true := by
  unfold varTableSlotFormula at h; dsimp only at h
  exact (eval_fAndList_cons h).1

private theorem slot_cOut {m S t : Nat} {τ : Fin (synthVarCount m S) → Bool}
    (h : (varTableSlotFormula m S t).eval τ = true) :
    (fImpl (svIsOut m S t) (svActive m S t)).eval τ = true := by
  unfold varTableSlotFormula at h; dsimp only at h
  exact (eval_fAndList_cons (eval_fAndList_cons h).2).1

private theorem slot_cBeforeOut {m S t : Nat} {τ : Fin (synthVarCount m S) → Bool}
    (h : (varTableSlotFormula m S t).eval τ = true) :
    (if t = 0 then fIff (svBeforeOut m S 0) (.neg (svIsOut m S 0))
      else fIff (svBeforeOut m S t) (.conj (svBeforeOut m S (t - 1)) (.neg (svIsOut m S t)))).eval τ = true := by
  unfold varTableSlotFormula at h; dsimp only at h
  exact (eval_fAndList_cons (eval_fAndList_cons (eval_fAndList_cons h).2).2).1

private theorem slot_cKind {m S t : Nat} {τ : Fin (synthVarCount m S) → Bool}
    (h : (varTableSlotFormula m S t).eval τ = true) :
    (fImpl (svActive m S t) (fExactOne 5 (svKind m S t))).eval τ = true := by
  unfold varTableSlotFormula at h; dsimp only at h
  have h1 := (eval_fAndList_cons h).2
  have h2 := (eval_fAndList_cons h1).2
  have h3 := (eval_fAndList_cons h2).2
  exact (eval_fAndList_cons h3).1

private theorem slot_cArg1Need {m S t : Nat} {τ : Fin (synthVarCount m S) → Bool}
    (h : (varTableSlotFormula m S t).eval τ = true) :
    (fImpl (.conj (svActive m S t) (fDisj (svKind m S t 2) (fDisj (svKind m S t 3) (svKind m S t 4))))
      (fExactOne (synthW1 m S) (svArg1 m S t))).eval τ = true := by
  unfold varTableSlotFormula at h; dsimp only at h
  have h1 := (eval_fAndList_cons h).2
  have h2 := (eval_fAndList_cons h1).2
  have h3 := (eval_fAndList_cons h2).2
  have h4 := (eval_fAndList_cons h3).2
  exact (eval_fAndList_cons h4).1

private theorem slot_cArg1Inp {m S t : Nat} {τ : Fin (synthVarCount m S) → Bool}
    (h : (varTableSlotFormula m S t).eval τ = true) :
    (fImpl (.conj (svActive m S t) (svKind m S t 2))
      (fAndList ((List.range (synthW1 m S)).map fun u =>
        if u < m then fTrue else .neg (svArg1 m S t u)))).eval τ = true := by
  unfold varTableSlotFormula at h; dsimp only at h
  have h1 := (eval_fAndList_cons h).2
  have h2 := (eval_fAndList_cons h1).2
  have h3 := (eval_fAndList_cons h2).2
  have h4 := (eval_fAndList_cons h3).2
  have h5 := (eval_fAndList_cons h4).2
  exact (eval_fAndList_cons h5).1

private theorem slot_cArg1Dep {m S t : Nat} {τ : Fin (synthVarCount m S) → Bool}
    (h : (varTableSlotFormula m S t).eval τ = true) :
    (fImpl (.conj (svActive m S t) (fDisj (svKind m S t 3) (svKind m S t 4)))
      (fAndList ((List.range (synthW1 m S)).map fun u =>
        if u < t then fTrue else .neg (svArg1 m S t u)))).eval τ = true := by
  unfold varTableSlotFormula at h; dsimp only at h
  have h1 := (eval_fAndList_cons h).2
  have h2 := (eval_fAndList_cons h1).2
  have h3 := (eval_fAndList_cons h2).2
  have h4 := (eval_fAndList_cons h3).2
  have h5 := (eval_fAndList_cons h4).2
  have h6 := (eval_fAndList_cons h5).2
  exact (eval_fAndList_cons h6).1

private theorem slot_cArg2Need {m S t : Nat} {τ : Fin (synthVarCount m S) → Bool}
    (h : (varTableSlotFormula m S t).eval τ = true) :
    (fImpl (.conj (svActive m S t) (svKind m S t 4))
      (fExactOne (synthW2 S) (svArg2 m S t))).eval τ = true := by
  unfold varTableSlotFormula at h; dsimp only at h
  have h1 := (eval_fAndList_cons h).2
  have h2 := (eval_fAndList_cons h1).2
  have h3 := (eval_fAndList_cons h2).2
  have h4 := (eval_fAndList_cons h3).2
  have h5 := (eval_fAndList_cons h4).2
  have h6 := (eval_fAndList_cons h5).2
  have h7 := (eval_fAndList_cons h6).2
  exact (eval_fAndList_cons h7).1

private theorem slot_cArg2Dep {m S t : Nat} {τ : Fin (synthVarCount m S) → Bool}
    (h : (varTableSlotFormula m S t).eval τ = true) :
    (fImpl (.conj (svActive m S t) (svKind m S t 4))
      (fAndList ((List.range (synthW2 S)).map fun v =>
        if v < t then fTrue else .neg (svArg2 m S t v)))).eval τ = true := by
  unfold varTableSlotFormula at h; dsimp only at h
  have h1 := (eval_fAndList_cons h).2
  have h2 := (eval_fAndList_cons h1).2
  have h3 := (eval_fAndList_cons h2).2
  have h4 := (eval_fAndList_cons h3).2
  have h5 := (eval_fAndList_cons h4).2
  have h6 := (eval_fAndList_cons h5).2
  have h7 := (eval_fAndList_cons h6).2
  have h8 := (eval_fAndList_cons h7).2
  exact (eval_fAndList_cons h8).1

private theorem slot_cEval_item {m S t idx : Nat} {τ : Fin (synthVarCount m S) → Bool}
    (h : (varTableSlotFormula m S t).eval τ = true) (hidx : idx < synthTcnt m) :
    (let z := (wordsOfLen m).getD idx []
    fAndList [
      fImpl (svIsOut m S t) (fIff (svVal m S t idx) (svTable m S idx)),
      fImpl (.conj (svActive m S t) (svKind m S t 0)) (.neg (svVal m S t idx)),
      fImpl (.conj (svActive m S t) (svKind m S t 1)) (svVal m S t idx),
      fImpl (.conj (svActive m S t) (svKind m S t 2))
        (fAndList ((List.range m).map fun u =>
          fImpl (svArg1 m S t u)
            (if OracleCircuit.lookup z u then svVal m S t idx else .neg (svVal m S t idx)))),
      fImpl (.conj (svActive m S t) (svKind m S t 3))
        (fAndList ((List.range t).map fun u =>
          fImpl (svArg1 m S t u) (fIff (svVal m S t idx) (.neg (svVal m S u idx))))),
      fAndList ((List.range t).map fun u =>
        fImpl (svArg1 m S t u) (fIff (svW1 m S t idx) (svVal m S u idx))),
      fAndList ((List.range t).map fun v =>
        fImpl (svArg2 m S t v) (fIff (svW2 m S t idx) (svVal m S v idx))),
      fImpl (.conj (svActive m S t) (svKind m S t 4))
        (fIff (svVal m S t idx) (.conj (svW1 m S t idx) (svW2 m S t idx)))
    ]).eval τ = true := by
  unfold varTableSlotFormula at h; dsimp only at h
  have h1 := (eval_fAndList_cons h).2
  have h2 := (eval_fAndList_cons h1).2
  have h3 := (eval_fAndList_cons h2).2
  have h4 := (eval_fAndList_cons h3).2
  have h5 := (eval_fAndList_cons h4).2
  have h6 := (eval_fAndList_cons h5).2
  have h7 := (eval_fAndList_cons h6).2
  have h8 := (eval_fAndList_cons h7).2
  have h9 := (eval_fAndList_cons h8).2
  have hev := (eval_fAndList_cons h9).1
  rw [eval_fAndList] at hev
  exact hev _ (List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, rfl⟩)

private theorem slot_cLen {m S t : Nat} {τ : Fin (synthVarCount m S) → Bool}
    (h : (varTableSlotFormula m S t).eval τ = true) :
    (fAndList [
      fImpl (.neg (svActive m S t)) (fEqConst (synthB S) (svDelta1 m S t) 0),
      fImpl (.conj (svActive m S t) (fDisj (svKind m S t 0) (svKind m S t 1)))
        (.conj (fImpl (svBeforeOut m S t) (fEqConst (synthB S) (svDelta1 m S t) 5))
               (fImpl (.neg (svBeforeOut m S t)) (fEqConst (synthB S) (svDelta1 m S t) 4))),
      fImpl (.conj (svActive m S t) (fDisj (svKind m S t 2) (svKind m S t 3)))
        (fAndList ((List.range (synthW1 m S)).map fun u =>
          fImpl (svArg1 m S t u)
            (.conj (fImpl (svBeforeOut m S t) (fEqConst (synthB S) (svDelta1 m S t) (6 + u)))
                   (fImpl (.neg (svBeforeOut m S t)) (fEqConst (synthB S) (svDelta1 m S t) (5 + u)))))),
      fImpl (.conj (svActive m S t) (svKind m S t 4))
        (fAndList ((List.range (synthW1 m S)).map fun u =>
          fImpl (svArg1 m S t u)
            (.conj (fImpl (svBeforeOut m S t) (fEqConst (synthB S) (svDelta1 m S t) (7 + u)))
                   (fImpl (.neg (svBeforeOut m S t)) (fEqConst (synthB S) (svDelta1 m S t) (6 + u)))))),
      fImpl (fDisj (.neg (svActive m S t)) (.neg (svKind m S t 4)))
        (fEqConst (synthB S) (svDelta2 m S t) 0),
      fImpl (.conj (svActive m S t) (svKind m S t 4))
        (fAndList ((List.range (synthW2 S)).map fun v =>
          fImpl (svArg2 m S t v) (fEqConst (synthB S) (svDelta2 m S t) v))),
      fRippleAdd (synthB S) (svPrevAcc m S t) (svDelta1 m S t) (svCarry1 m S t) (svMidAcc m S t),
      .neg (svCarry1 m S t (synthB S - 1)),
      fRippleAdd (synthB S) (svMidAcc m S t) (svDelta2 m S t) (svCarry2 m S t) (svAcc m S t),
      .neg (svCarry2 m S t (synthB S - 1))
    ]).eval τ = true := by
  unfold varTableSlotFormula at h; dsimp only at h
  have h1 := (eval_fAndList_cons h).2
  have h2 := (eval_fAndList_cons h1).2
  have h3 := (eval_fAndList_cons h2).2
  have h4 := (eval_fAndList_cons h3).2
  have h5 := (eval_fAndList_cons h4).2
  have h6 := (eval_fAndList_cons h5).2
  have h7 := (eval_fAndList_cons h6).2
  have h8 := (eval_fAndList_cons h7).2
  have h9 := (eval_fAndList_cons h8).2
  have h10 := (eval_fAndList_cons h9).2
  exact (eval_fAndList_cons h10).1

private def SynthGateProp (m S : Nat) (τ : Fin (synthVarCount m S) → Bool)
    (C_rec : OracleCircuit.Circuit) (t : Nat) (ht : t < C_rec.gates.length) : Prop :=
  let k := findTrueIdx 5 (fun j => (svKind m S t j).eval τ)
  k < 5 ∧ (∀ j < 5, (svKind m S t j).eval τ = decide (j = k)) ∧
  ((C_rec.gates[t]'ht).valid m t = true) ∧
  (match C_rec.gates[t]'ht with | .oracle _ => False | _ => True) ∧
  ((k = 0 ∧ C_rec.gates[t]'ht = .falsum) ∨
   (k = 1 ∧ C_rec.gates[t]'ht = .verum) ∨
   (k = 2 ∧ ∃ u < synthW1 m S, u < m ∧
     (∀ u' < synthW1 m S, (svArg1 m S t u').eval τ = decide (u' = u)) ∧
     C_rec.gates[t]'ht = .input u) ∨
   (k = 3 ∧ ∃ u < synthW1 m S, u < t ∧
     (∀ u' < synthW1 m S, (svArg1 m S t u').eval τ = decide (u' = u)) ∧
     C_rec.gates[t]'ht = .neg u) ∨
   (k = 4 ∧ ∃ u < synthW1 m S, u < t ∧
     (∀ u' < synthW1 m S, (svArg1 m S t u').eval τ = decide (u' = u)) ∧
     ∃ v < synthW2 S, v < t ∧
     (∀ v' < synthW2 S, (svArg2 m S t v').eval τ = decide (v' = v)) ∧
     C_rec.gates[t]'ht = .conj u v))

private theorem synth_reconstruct_wf {m S : Nat} (τ : Fin (synthVarCount m S) → Bool)
    (hok : 1 ≤ synthGmax S ∧ m + 3 ≤ S)
    (hact0 : (svActive m S 0).eval τ = true)
    (hout_sat : (fExactOne (synthGmax S) (svIsOut m S)).eval τ = true)
    (hslot : ∀ {t : Nat}, t < synthGmax S → (varTableSlotFormula m S t).eval τ = true) :
    let G := findFirstFalse (fun t => (svActive m S t).eval τ) (synthGmax S) 0
    let out := findTrueIdx (synthGmax S) (fun t => (svIsOut m S t).eval τ)
    let C_rec := reconstructSynthCircuit m S τ
    1 ≤ G ∧ G ≤ synthGmax S ∧
    (∀ t < synthGmax S, (svActive m S t).eval τ = decide (t < G)) ∧
    out < synthGmax S ∧ out < G ∧
    (∀ j < synthGmax S, (svIsOut m S j).eval τ = decide (j = out)) ∧
    C_rec.gates.length = G ∧ C_rec.varCount = m ∧ C_rec.output = out ∧
    C_rec.WellFormed ∧
    (∀ g ∈ C_rec.gates, match g with | .oracle _ => False | _ => True) ∧
    (∀ (t : Nat) (ht : t < C_rec.gates.length), SynthGateProp m S τ C_rec t ht) := by
  dsimp only
  set G := findFirstFalse (fun t => (svActive m S t).eval τ) (synthGmax S) 0
  set out := findTrueIdx (synthGmax S) (fun j => (svIsOut m S j).eval τ)
  set C_rec := reconstructSynthCircuit m S τ
  have hdown : ∀ t, t + 1 < synthGmax S →
      (svActive m S (t + 1)).eval τ = true → (svActive m S t).eval τ = true := by
    intro t hsucc ha1
    have hcA := slot_cActive (hslot (by omega : t < synthGmax S))
    simp only [hsucc, ↓reduceIte, eval_fImpl, ha1, Bool.not_true, Bool.false_or] at hcA
    exact hcA
  obtain ⟨hGpos, hGle, hact_eq⟩ :=
    findFirstFalse_downward (a := fun t => (svActive m S t).eval τ) hok.1 hact0 hdown
  change 1 ≤ G at hGpos
  change G ≤ synthGmax S at hGle
  change ∀ t < synthGmax S, (svActive m S t).eval τ = decide (t < G) at hact_eq
  have hout_ex : ∃ i, i < synthGmax S ∧ ∀ j < synthGmax S, (svIsOut m S j).eval τ = decide (j = i) :=
    (eval_fExactOne (synthGmax S) (svIsOut m S) τ).mp hout_sat
  obtain ⟨hout_lt_Gmax, hout_uniq⟩ := findTrueIdx_spec hout_ex
  change out < synthGmax S at hout_lt_Gmax
  change ∀ j < synthGmax S, (svIsOut m S j).eval τ = decide (j = out) at hout_uniq
  have hout_true : (svIsOut m S out).eval τ = true := by
    rw [hout_uniq out hout_lt_Gmax, decide_eq_true rfl]
  have hout_act : (svActive m S out).eval τ = true := by
    have hcO := slot_cOut (hslot hout_lt_Gmax)
    simp only [eval_fImpl, hout_true, Bool.not_true, Bool.false_or] at hcO
    exact hcO
  have hout_lt_G : out < G := by
    have ha := hact_eq out hout_lt_Gmax
    rw [hout_act, eq_comm, decide_eq_true_eq] at ha
    exact ha
  have hG_len : C_rec.gates.length = G := by
    change (List.map (extractSynthGate m S τ) (List.range G)).length = G
    simp only [List.length_map, List.length_range]
  have hvc_rec : C_rec.varCount = m := rfl
  have hout_rec : C_rec.output = out := rfl
  have hgate_prop : ∀ (t : Nat) (ht : t < C_rec.gates.length), SynthGateProp m S τ C_rec t ht := by
    intro t ht
    have htG : t < G := by rwa [← hG_len]
    have htGmax : t < synthGmax S := lt_of_lt_of_le htG hGle
    have hact_t : (svActive m S t).eval τ = true := (hact_eq t htGmax).trans (decide_eq_true htG)
    have hst := hslot htGmax
    have hk_sat : (fExactOne 5 (svKind m S t)).eval τ = true := by
      have hk_impl := slot_cKind hst
      simpa only [eval_fImpl, hact_t, Bool.not_true, Bool.false_or] using hk_impl
    obtain ⟨hk_lt, hk_uniq⟩ := findTrueIdx_spec ((eval_fExactOne 5 (svKind m S t) τ).mp hk_sat)
    set k := findTrueIdx 5 (fun j => (svKind m S t j).eval τ)
    have hk_true : (svKind m S t k).eval τ = true := by rw [hk_uniq k hk_lt, decide_eq_true rfl]
    have hgate_eq : C_rec.gates[t]'ht = extractSynthGate m S τ t := by
      simp only [C_rec, reconstructSynthCircuit]
      rw [List.getElem_map, List.getElem_range]
    unfold SynthGateProp
    dsimp only
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk_cases with hk0 | hk1 | hk2 | hk3 | hk4
    · have hk0' : findTrueIdx 5 (fun j => (svKind m S t j).eval τ) = 0 := hk0
      refine ⟨hk_lt, hk_uniq, ?_, ?_, Or.inl ⟨hk0, ?_⟩⟩
      · rw [hgate_eq]; dsimp only [extractSynthGate]; simp [hk0', OracleCircuit.Gate.valid]
      · rw [hgate_eq]; dsimp only [extractSynthGate]; simp [hk0']
      · rw [hgate_eq]; dsimp only [extractSynthGate]; simp [hk0']
    · have hk1' : findTrueIdx 5 (fun j => (svKind m S t j).eval τ) = 1 := hk1
      refine ⟨hk_lt, hk_uniq, ?_, ?_, Or.inr (Or.inl ⟨hk1, ?_⟩)⟩
      · rw [hgate_eq]; dsimp only [extractSynthGate]; simp [hk1', OracleCircuit.Gate.valid]
      · rw [hgate_eq]; dsimp only [extractSynthGate]; simp [hk1']
      · rw [hgate_eq]; dsimp only [extractSynthGate]; simp [hk1']
    · have hk2' : findTrueIdx 5 (fun j => (svKind m S t j).eval τ) = 2 := hk2
      have ha1_sat : (fExactOne (synthW1 m S) (svArg1 m S t)).eval τ = true := by
        have ha1 := slot_cArg1Need hst
        rw [hk2] at hk_true
        simp only [eval_fImpl, FiniteSearch.Formula.eval, eval_fDisj, hact_t, hk_true,
          Bool.true_or, Bool.true_and, Bool.not_true, Bool.false_or] at ha1
        exact ha1
      obtain ⟨hu_w1, hu_uniq⟩ := findTrueIdx_spec ((eval_fExactOne (synthW1 m S) (svArg1 m S t) τ).mp ha1_sat)
      set u := findTrueIdx (synthW1 m S) (fun u => (svArg1 m S t u).eval τ)
      have hu_m : u < m := by
        have hinp := slot_cArg1Inp hst
        rw [hk2] at hk_true
        simp only [eval_fImpl, FiniteSearch.Formula.eval, hact_t, hk_true, Bool.true_and,
          Bool.not_true, Bool.false_or, eval_fAndList, List.mem_map, List.mem_range] at hinp
        have hf_u := hinp _ ⟨u, hu_w1, rfl⟩
        by_contra hnot
        simp only [hnot, ↓reduceIte, FiniteSearch.Formula.eval] at hf_u
        have hu_t : (svArg1 m S t u).eval τ = true := by rw [hu_uniq u hu_w1, decide_eq_true rfl]
        rw [hu_t] at hf_u
        simp at hf_u
      refine ⟨hk_lt, hk_uniq, ?_, ?_, Or.inr (Or.inr (Or.inl ⟨hk2, u, hu_w1, hu_m, hu_uniq, ?_⟩))⟩
      · rw [hgate_eq]; dsimp only [extractSynthGate]; simp [hk2', OracleCircuit.Gate.valid]; exact hu_m
      · rw [hgate_eq]; dsimp only [extractSynthGate]; simp [hk2']
      · rw [hgate_eq]; dsimp only [extractSynthGate]; simp [hk2']; rfl
    · have hk3' : findTrueIdx 5 (fun j => (svKind m S t j).eval τ) = 3 := hk3
      have ha1_sat : (fExactOne (synthW1 m S) (svArg1 m S t)).eval τ = true := by
        have ha1 := slot_cArg1Need hst
        rw [hk3] at hk_true
        simp only [eval_fImpl, FiniteSearch.Formula.eval, eval_fDisj, hact_t, hk_true,
          Bool.true_or, Bool.or_true, Bool.true_and, Bool.not_true, Bool.false_or] at ha1
        exact ha1
      obtain ⟨hu_w1, hu_uniq⟩ := findTrueIdx_spec ((eval_fExactOne (synthW1 m S) (svArg1 m S t) τ).mp ha1_sat)
      set u := findTrueIdx (synthW1 m S) (fun u => (svArg1 m S t u).eval τ)
      have hu_t : u < t := by
        have hdep := slot_cArg1Dep hst
        rw [hk3] at hk_true
        simp only [eval_fImpl, FiniteSearch.Formula.eval, eval_fDisj, hact_t, hk_true,
          Bool.true_or, Bool.true_and, Bool.not_true, Bool.false_or,
          eval_fAndList, List.mem_map, List.mem_range] at hdep
        have hf_u := hdep _ ⟨u, hu_w1, rfl⟩
        by_contra hnot
        simp only [hnot, ↓reduceIte, FiniteSearch.Formula.eval] at hf_u
        have hut : (svArg1 m S t u).eval τ = true := by rw [hu_uniq u hu_w1, decide_eq_true rfl]
        rw [hut] at hf_u
        simp at hf_u
      refine ⟨hk_lt, hk_uniq, ?_, ?_, Or.inr (Or.inr (Or.inr (Or.inl ⟨hk3, u, hu_w1, hu_t, hu_uniq, ?_⟩)))⟩
      · rw [hgate_eq]; dsimp only [extractSynthGate]; simp [hk3', OracleCircuit.Gate.valid]; exact hu_t
      · rw [hgate_eq]; dsimp only [extractSynthGate]; simp [hk3']
      · rw [hgate_eq]; dsimp only [extractSynthGate]; simp [hk3']; rfl
    · have hk4' : findTrueIdx 5 (fun j => (svKind m S t j).eval τ) = 4 := hk4
      have ha1_sat : (fExactOne (synthW1 m S) (svArg1 m S t)).eval τ = true := by
        have ha1 := slot_cArg1Need hst
        rw [hk4] at hk_true
        simp only [eval_fImpl, FiniteSearch.Formula.eval, eval_fDisj, hact_t, hk_true,
          Bool.or_true, Bool.true_and, Bool.not_true, Bool.false_or] at ha1
        exact ha1
      have ha2_sat : (fExactOne (synthW2 S) (svArg2 m S t)).eval τ = true := by
        have ha2 := slot_cArg2Need hst
        rw [hk4] at hk_true
        simp only [eval_fImpl, FiniteSearch.Formula.eval, hact_t, hk_true, Bool.true_and,
          Bool.not_true, Bool.false_or] at ha2
        exact ha2
      obtain ⟨hu_w1, hu_uniq⟩ := findTrueIdx_spec ((eval_fExactOne (synthW1 m S) (svArg1 m S t) τ).mp ha1_sat)
      obtain ⟨hv_w2, hv_uniq⟩ := findTrueIdx_spec ((eval_fExactOne (synthW2 S) (svArg2 m S t) τ).mp ha2_sat)
      set u := findTrueIdx (synthW1 m S) (fun u => (svArg1 m S t u).eval τ)
      set v := findTrueIdx (synthW2 S) (fun v => (svArg2 m S t v).eval τ)
      have hu_t : u < t := by
        have hdep := slot_cArg1Dep hst
        rw [hk4] at hk_true
        simp only [eval_fImpl, FiniteSearch.Formula.eval, eval_fDisj, hact_t, hk_true,
          Bool.or_true, Bool.true_and, Bool.not_true, Bool.false_or,
          eval_fAndList, List.mem_map, List.mem_range] at hdep
        have hf_u := hdep _ ⟨u, hu_w1, rfl⟩
        by_contra hnot
        simp only [hnot, ↓reduceIte, FiniteSearch.Formula.eval] at hf_u
        have hut : (svArg1 m S t u).eval τ = true := by rw [hu_uniq u hu_w1, decide_eq_true rfl]
        rw [hut] at hf_u
        simp at hf_u
      have hv_t : v < t := by
        have hdep := slot_cArg2Dep hst
        rw [hk4] at hk_true
        simp only [eval_fImpl, FiniteSearch.Formula.eval, hact_t, hk_true,
          Bool.true_and, Bool.not_true, Bool.false_or,
          eval_fAndList, List.mem_map, List.mem_range] at hdep
        have hf_v := hdep _ ⟨v, hv_w2, rfl⟩
        by_contra hnot
        simp only [hnot, ↓reduceIte, FiniteSearch.Formula.eval] at hf_v
        have hvt : (svArg2 m S t v).eval τ = true := by rw [hv_uniq v hv_w2, decide_eq_true rfl]
        rw [hvt] at hf_v
        simp at hf_v
      refine ⟨hk_lt, hk_uniq, ?_, ?_, Or.inr (Or.inr (Or.inr (Or.inr ⟨hk4, u, hu_w1, hu_t, hu_uniq, v, hv_w2, hv_t, hv_uniq, ?_⟩)))⟩
      · rw [hgate_eq]; dsimp only [extractSynthGate]; simp [hk4', OracleCircuit.Gate.valid]; exact ⟨hu_t, hv_t⟩
      · rw [hgate_eq]; dsimp only [extractSynthGate]; simp [hk4']
      · rw [hgate_eq]; dsimp only [extractSynthGate]; simp [hk4']; exact ⟨rfl, rfl⟩
  have hwf_rec : C_rec.WellFormed := by
    refine ⟨by rw [hG_len, hout_rec]; exact hout_lt_G, fun ⟨t, ht⟩ => ?_⟩
    exact (hgate_prop t ht).2.2.1
  have hno_rec : ∀ g ∈ C_rec.gates, match g with | .oracle _ => False | _ => True := by
    intro g hg
    obtain ⟨t, ht, hgt⟩ := List.mem_iff_getElem.mp hg
    simpa only [hgt] using (hgate_prop t ht).2.2.2.1
  exact ⟨hGpos, hGle, hact_eq, hout_lt_Gmax, hout_lt_G, hout_uniq, hG_len, hvc_rec, hout_rec,
    hwf_rec, hno_rec, hgate_prop⟩

private theorem synth_reconstruct_table {m S : Nat} (τ : Fin (synthVarCount m S) → Bool)
    (hslot : ∀ {t : Nat}, t < synthGmax S → (varTableSlotFormula m S t).eval τ = true)
    (hGle : findFirstFalse (fun t => (svActive m S t).eval τ) (synthGmax S) 0 ≤ synthGmax S)
    (hact_eq : ∀ t < synthGmax S, (svActive m S t).eval τ =
      decide (t < findFirstFalse (fun t => (svActive m S t).eval τ) (synthGmax S) 0))
    (hout_lt_Gmax : findTrueIdx (synthGmax S) (fun t => (svIsOut m S t).eval τ) < synthGmax S)
    (hout_uniq : ∀ j < synthGmax S, (svIsOut m S j).eval τ =
      decide (j = findTrueIdx (synthGmax S) (fun t => (svIsOut m S t).eval τ)))
    (hG_len : (reconstructSynthCircuit m S τ).gates.length =
      findFirstFalse (fun t => (svActive m S t).eval τ) (synthGmax S) 0)
    (hwf_rec : (reconstructSynthCircuit m S τ).WellFormed)
    (hno_rec : ∀ g ∈ (reconstructSynthCircuit m S τ).gates, match g with | .oracle _ => False | _ => True)
    (hgate_prop : ∀ (t : Nat) (ht : t < (reconstructSynthCircuit m S τ).gates.length),
      SynthGateProp m S τ (reconstructSynthCircuit m S τ) t ht) :
    circuitTable m (reconstructSynthCircuit m S τ) =
      (List.range (synthTcnt m)).map (fun idx => (svTable m S idx).eval τ) := by
  set G := findFirstFalse (fun t => (svActive m S t).eval τ) (synthGmax S) 0
  set out := findTrueIdx (synthGmax S) (fun t => (svIsOut m S t).eval τ)
  set C_rec := reconstructSynthCircuit m S τ
  have hout_true : (svIsOut m S out).eval τ = true := by
    rw [hout_uniq out hout_lt_Gmax, decide_eq_true rfl]
  refine List.ext_getElem (by simp [circuitTable_length, synthTcnt]) fun idx h1 h2 => ?_
  have hidx : idx < synthTcnt m := by simpa using h2
  let ws := wordsOfLen m
  have hws_lt : idx < ws.length := by simp only [ws, wordsOfLen_length]; exact hidx
  let z := ws[idx]'hws_lt
  have hz_getD : ws.getD idx [] = z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hws_lt]; rfl
  have hagree : ∀ (t : Nat) (ht : t < C_rec.gates.length),
      match C_rec.gates[t]'ht with
      | .falsum => (svVal m S t idx).eval τ = false
      | .verum => (svVal m S t idx).eval τ = true
      | .input i => (svVal m S t idx).eval τ = OracleCircuit.lookup z i
      | .neg i => (svVal m S t idx).eval τ = !((svVal m S i idx).eval τ)
      | .conj i j => (svVal m S t idx).eval τ = ((svVal m S i idx).eval τ && (svVal m S j idx).eval τ)
      | .oracle _ => True := by
    intro t ht
    have htG : t < G := by rwa [← hG_len]
    have htGmax : t < synthGmax S := lt_of_lt_of_le htG hGle
    have hact_t : (svActive m S t).eval τ = true := (hact_eq t htGmax).trans (decide_eq_true htG)
    have hev_idx := slot_cEval_item (hslot htGmax) hidx
    have hr0 := eval_fAndList_cons hev_idx
    have hr1 := eval_fAndList_cons hr0.2
    have hr2 := eval_fAndList_cons hr1.2
    have hr3 := eval_fAndList_cons hr2.2
    have hr4 := eval_fAndList_cons hr3.2
    have hr5 := eval_fAndList_cons hr4.2
    have hr6 := eval_fAndList_cons hr5.2
    have hr7 := eval_fAndList_cons hr6.2
    have hp_t := hgate_prop t ht
    rcases hp_t.2.2.2.2 with ⟨hk0, hgeq⟩ | ⟨hk1, hgeq⟩ | ⟨hk2, u, hu_w1, hu_m, hu_uniq, hgeq⟩ |
        ⟨hk3, u, hu_w1, hu_t, hu_uniq, hgeq⟩ |
        ⟨hk4, u, hu_w1, hu_t, hu_uniq, v, hv_w2, hv_t, hv_uniq, hgeq⟩
    · rw [hgeq]
      have hk0_t : (svKind m S t 0).eval τ = true := by rw [hp_t.2.1 0 (by decide), hk0, decide_eq_true rfl]
      have h0 := hr1.1
      simp only [eval_fImpl, FiniteSearch.Formula.eval, hact_t, hk0_t, Bool.true_and, Bool.not_true,
        Bool.false_or, Bool.not_eq_true'] at h0
      exact h0
    · rw [hgeq]
      have hk1_t : (svKind m S t 1).eval τ = true := by rw [hp_t.2.1 1 (by decide), hk1, decide_eq_true rfl]
      have h1 := hr2.1
      simp only [eval_fImpl, FiniteSearch.Formula.eval, hact_t, hk1_t, Bool.true_and, Bool.not_true,
        Bool.false_or] at h1
      exact h1
    · rw [hgeq]
      have hk2_t : (svKind m S t 2).eval τ = true := by rw [hp_t.2.1 2 (by decide), hk2, decide_eq_true rfl]
      have hu_t' : (svArg1 m S t u).eval τ = true := by rw [hu_uniq u hu_w1, decide_eq_true rfl]
      have h2 := hr3.1
      simp only [eval_fImpl, FiniteSearch.Formula.eval, hact_t, hk2_t, Bool.true_and, Bool.not_true,
        Bool.false_or, eval_fAndList, List.mem_map, List.mem_range] at h2
      have h2u := h2 _ ⟨u, hu_m, rfl⟩
      simp only [eval_fImpl, hu_t', Bool.not_true, Bool.false_or] at h2u
      change (if OracleCircuit.lookup (ws.getD idx []) u = true then svVal m S t idx else .neg (svVal m S t idx)).eval τ = true at h2u
      rw [hz_getD] at h2u
      cases hlu : OracleCircuit.lookup z u <;> simp only [hlu, Bool.false_eq_true, ↓reduceIte, FiniteSearch.Formula.eval, Bool.not_eq_true'] at h2u <;> dsimp only <;> rw [hlu] <;> exact h2u
    · rw [hgeq]
      have hk3_t : (svKind m S t 3).eval τ = true := by rw [hp_t.2.1 3 (by decide), hk3, decide_eq_true rfl]
      have hu_t' : (svArg1 m S t u).eval τ = true := by rw [hu_uniq u hu_w1, decide_eq_true rfl]
      have h3 := hr4.1
      simp only [eval_fImpl, FiniteSearch.Formula.eval, hact_t, hk3_t, Bool.true_and, Bool.not_true,
        Bool.false_or, eval_fAndList, List.mem_map, List.mem_range] at h3
      have h3u := h3 _ ⟨u, hu_t, rfl⟩
      simp only [eval_fImpl, hu_t', Bool.not_true, Bool.false_or, eval_fIff, FiniteSearch.Formula.eval,
        beq_iff_eq] at h3u
      exact h3u
    · rw [hgeq]
      have hk4_t : (svKind m S t 4).eval τ = true := by rw [hp_t.2.1 4 (by decide), hk4, decide_eq_true rfl]
      have hu_t' : (svArg1 m S t u).eval τ = true := by rw [hu_uniq u hu_w1, decide_eq_true rfl]
      have hv_t' : (svArg2 m S t v).eval τ = true := by rw [hv_uniq v hv_w2, decide_eq_true rfl]
      have hw1 := hr5.1
      have hw2 := hr6.1
      have h4 := hr7.1
      simp only [eval_fAndList, List.mem_map, List.mem_range] at hw1 hw2
      have hw1u := hw1 _ ⟨u, hu_t, rfl⟩
      have hw2v := hw2 _ ⟨v, hv_t, rfl⟩
      simp only [eval_fImpl, hu_t', hv_t', Bool.not_true, Bool.false_or, eval_fIff, beq_iff_eq] at hw1u hw2v
      simp only [eval_fImpl, FiniteSearch.Formula.eval, hact_t, hk4_t, Bool.true_and, Bool.not_true,
        Bool.false_or, eval_fIff, beq_iff_eq] at h4
      rw [h4, hw1u, hw2v]
  have hval_out := evalGates_gate_agree hwf_rec hno_rec z (fun t => (svVal m S t idx).eval τ)
    hagree out hwf_rec.1
  have hev_out_idx := slot_cEval_item (hslot hout_lt_Gmax) hidx
  have hmatch := (eval_fAndList_cons hev_out_idx).1
  simp only [eval_fImpl, hout_true, Bool.not_true, Bool.false_or, eval_fIff, beq_iff_eq] at hmatch
  have hout_rec : C_rec.output = out := rfl
  simp only [circuitTable, List.getElem_map, evalPure, OracleCircuit.evaluate, hout_rec]
  rw [← hval_out, hmatch, List.getElem_range]

private theorem synth_reconstruct_enc_le {m S : Nat} (τ : Fin (synthVarCount m S) → Bool)
    (hok : 1 ≤ synthGmax S ∧ m + 3 ≤ S)
    (hcmp_sat : ((fCmpConst (synthB S) (svAcc m S (synthGmax S - 1)) S).2).eval τ = true)
    (hslot : ∀ {t : Nat}, t < synthGmax S → (varTableSlotFormula m S t).eval τ = true)
    (hGle : findFirstFalse (fun t => (svActive m S t).eval τ) (synthGmax S) 0 ≤ synthGmax S)
    (hact_eq : ∀ t < synthGmax S, (svActive m S t).eval τ =
      decide (t < findFirstFalse (fun t => (svActive m S t).eval τ) (synthGmax S) 0))
    (hout_uniq : ∀ j < synthGmax S, (svIsOut m S j).eval τ =
      decide (j = findTrueIdx (synthGmax S) (fun t => (svIsOut m S t).eval τ)))
    (hG_len : (reconstructSynthCircuit m S τ).gates.length =
      findFirstFalse (fun t => (svActive m S t).eval τ) (synthGmax S) 0)
    (hwf_rec : (reconstructSynthCircuit m S τ).WellFormed)
    (hno_rec : ∀ g ∈ (reconstructSynthCircuit m S τ).gates, match g with | .oracle _ => False | _ => True)
    (hgate_prop : ∀ (t : Nat) (ht : t < (reconstructSynthCircuit m S τ).gates.length),
      SynthGateProp m S τ (reconstructSynthCircuit m S τ) t ht) :
    (OracleCircuit.encode (reconstructSynthCircuit m S τ)).length ≤ S := by
  set G := findFirstFalse (fun t => (svActive m S t).eval τ) (synthGmax S) 0
  set out := findTrueIdx (synthGmax S) (fun t => (svIsOut m S t).eval τ)
  set C_rec := reconstructSynthCircuit m S τ
  have hvc_rec : C_rec.varCount = m := rfl
  have hout_rec : C_rec.output = out := rfl
  have hbefore_out_eq : ∀ t, t < synthGmax S → (svBeforeOut m S t).eval τ = decide (t < out) := by
    intro t
    induction t with
    | zero =>
      intro ht
      have hbo := slot_cBeforeOut (hslot ht)
      simp only [↓reduceIte, eval_fIff, FiniteSearch.Formula.eval, beq_iff_eq] at hbo
      rw [hbo, hout_uniq 0 hok.1]
      rcases Nat.eq_or_lt_of_le (Nat.zero_le out) with h0 | h0
      · simp [← h0]
      · simp [Nat.ne_of_lt h0, h0]
    | succ k ih =>
      intro hk1
      have hk := Nat.lt_of_succ_lt hk1
      have ih' := ih hk
      have hbo := slot_cBeforeOut (hslot hk1)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, eval_fIff,
        FiniteSearch.Formula.eval, beq_iff_eq] at hbo
      rw [hbo, ih', hout_uniq (k + 1) hk1]
      rcases Nat.lt_trichotomy (k + 1) out with hlt | heq | hgt
      · have h1 : k < out := by omega
        have hne : k + 1 ≠ out := Nat.ne_of_lt hlt
        simp [hlt, h1, hne]
      · rw [heq]; simp
      · have h1 : ¬ (k < out) := by omega
        have hne : k + 1 ≠ out := Nat.ne_of_gt hgt
        simp [Nat.not_lt_of_gt hgt, h1, hne]
  have hBpos : 0 < synthB S := bitLen_pos_iff.mpr (by omega)
  have hpowB : 4 * S + 32 < 2 ^ synthB S := lt_two_pow_bitLen (4 * S + 32)
  have hm3_lt : m + 3 < 2 ^ synthB S := by omega
  have hacc_eq : ∀ t ≤ synthGmax S,
      (if t = 0 then m + 3
       else bitsToNat (synthB S) (fun b => (svAcc m S (t - 1) b).eval τ)) =
      slotPrevLen C_rec t := by
    intro t ht
    induction t with
    | zero => simp [slotPrevLen, C_rec, reconstructSynthCircuit]
    | succ k ih =>
      have hk : k < synthGmax S := ht
      have ih' := ih (Nat.le_of_lt hk)
      have hlen_sat := slot_cLen (hslot hk)
      have hl0 := eval_fAndList_cons hlen_sat
      have hl1 := eval_fAndList_cons hl0.2
      have hl2 := eval_fAndList_cons hl1.2
      have hl3 := eval_fAndList_cons hl2.2
      have hl4 := eval_fAndList_cons hl3.2
      have hl5 := eval_fAndList_cons hl4.2
      have hl6 := eval_fAndList_cons hl5.2
      have hl7 := eval_fAndList_cons hl6.2
      have hl8 := eval_fAndList_cons hl7.2
      have hl9 := eval_fAndList_cons hl8.2
      have hadd1 := eval_fRippleAdd (synthB S) _ _ _ _ τ hl6.1 (synthB S) (Nat.le_refl _)
      have hadd2 := eval_fRippleAdd (synthB S) _ _ _ _ τ hl8.1 (synthB S) (Nat.le_refl _)
      have hc1 := hl7.1
      have hc2 := hl9.1
      have hBne : synthB S ≠ 0 := Nat.ne_of_gt hBpos
      simp only [FiniteSearch.Formula.eval, Bool.not_eq_true'] at hc1 hc2
      simp only [hBne, ↓reduceIte, hc1, hc2, Bool.false_eq_true, Nat.add_zero] at hadd1 hadd2
      have hprev_eq : bitsToNat (synthB S) (fun b => (svPrevAcc m S k b).eval τ) = slotPrevLen C_rec k := by
        rw [bitsToNat_svPrevAcc m S k τ hm3_lt]; exact ih'
      have hstep_sum : bitsToNat (synthB S) (fun b => (svAcc m S k b).eval τ) =
          slotPrevLen C_rec k +
            bitsToNat (synthB S) (fun b => (svDelta1 m S k b).eval τ) +
            bitsToNat (synthB S) (fun b => (svDelta2 m S k b).eval τ) := by
        omega
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [hstep_sum]
      dsimp only [slotPrevLen]
      by_cases hkG : k < G
      · have hk_rec : k < C_rec.gates.length := by rw [hG_len]; exact hkG
        simp only [hk_rec, ↓reduceDIte, hout_rec]
        have hact_k : (svActive m S k).eval τ = true := (hact_eq k hk).trans (decide_eq_true hkG)
        have hbef_k : (svBeforeOut m S k).eval τ = decide (k < out) := hbefore_out_eq k hk
        have hp_k := hgate_prop k hk_rec
        have hkS : k ≤ S := by have hk' := hk; simp only [synthGmax] at hk'; omega
        have hd1_of_if : ∀ {c1 c0 : Nat}, c1 < 2 ^ synthB S → c0 < 2 ^ synthB S →
            (!(svBeforeOut m S k).eval τ || (fEqConst (synthB S) (svDelta1 m S k) c1).eval τ) = true ∧
            (!(!(svBeforeOut m S k).eval τ) || (fEqConst (synthB S) (svDelta1 m S k) c0).eval τ) = true →
            bitsToNat (synthB S) (fun b => (svDelta1 m S k b).eval τ) = if decide (k < out) then c1 else c0 := by
          intro c1 c0 hc1 hc0 hpair
          by_cases hko : k < out
          · have heqc := (eval_fEqConst _ _ _ _).mp (by
              simpa only [hbef_k, hko, decide_true, Bool.not_true, Bool.false_or] using hpair.1)
            rw [bitsToNat_congr (synthB S) heqc, bitsToNat_testBit_eq hc1]; simp [hko]
          · have heqc := (eval_fEqConst _ _ _ _).mp (by
              simpa only [hbef_k, hko, decide_false, Bool.not_false, Bool.not_true, Bool.false_or] using hpair.2)
            rw [bitsToNat_congr (synthB S) heqc, bitsToNat_testBit_eq hc0]; simp [hko]
        have hd1_val : bitsToNat (synthB S) (fun b => (svDelta1 m S k b).eval τ) =
            gateDelta1 (C_rec.gates[k]'hk_rec) (decide (k < out)) := by
          rcases hp_k.2.2.2.2 with ⟨hk0, hgeq⟩ | ⟨hk1, hgeq⟩ | ⟨hk2, u, hu_w1, hu_m, hu_uniq, hgeq⟩ |
              ⟨hk3, u, hu_w1, hu_t, hu_uniq, hgeq⟩ |
              ⟨hk4, u, hu_w1, hu_t, hu_uniq, _, _, _, _, hgeq⟩
          · have h01 := hl1.1
            have hk0_t : (svKind m S k 0).eval τ = true := by rw [hp_k.2.1 0 (by decide), hk0, decide_eq_true rfl]
            simp only [eval_fImpl, FiniteSearch.Formula.eval, eval_fDisj, hact_k, hk0_t,
              Bool.true_or, Bool.true_and, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h01
            rw [hgeq, hd1_of_if (by omega) (by omega) h01]; rfl
          · have h01 := hl1.1
            have hk1_t : (svKind m S k 1).eval τ = true := by rw [hp_k.2.1 1 (by decide), hk1, decide_eq_true rfl]
            simp only [eval_fImpl, FiniteSearch.Formula.eval, eval_fDisj, hact_k, hk1_t,
              Bool.or_true, Bool.true_and, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h01
            rw [hgeq, hd1_of_if (by omega) (by omega) h01]; rfl
          · have h23 := hl2.1
            have hk2_t : (svKind m S k 2).eval τ = true := by rw [hp_k.2.1 2 (by decide), hk2, decide_eq_true rfl]
            have hu_t' : (svArg1 m S k u).eval τ = true := by rw [hu_uniq u hu_w1, decide_eq_true rfl]
            simp only [eval_fImpl, FiniteSearch.Formula.eval, eval_fDisj, hact_k, hk2_t,
              Bool.true_or, Bool.true_and, Bool.not_true, Bool.false_or, eval_fAndList,
              List.mem_map, List.mem_range] at h23
            have h23u := h23 _ ⟨u, hu_w1, rfl⟩
            simp only [eval_fImpl, hu_t', Bool.not_true, Bool.false_or, FiniteSearch.Formula.eval,
              Bool.and_eq_true] at h23u
            rw [hgeq, hd1_of_if (by omega) (by omega) h23u]; rfl
          · have h23 := hl2.1
            have hk3_t : (svKind m S k 3).eval τ = true := by rw [hp_k.2.1 3 (by decide), hk3, decide_eq_true rfl]
            have hu_t' : (svArg1 m S k u).eval τ = true := by rw [hu_uniq u hu_w1, decide_eq_true rfl]
            simp only [eval_fImpl, FiniteSearch.Formula.eval, eval_fDisj, hact_k, hk3_t,
              Bool.or_true, Bool.true_and, Bool.not_true, Bool.false_or, eval_fAndList,
              List.mem_map, List.mem_range] at h23
            have h23u := h23 _ ⟨u, hu_w1, rfl⟩
            simp only [eval_fImpl, hu_t', Bool.not_true, Bool.false_or, FiniteSearch.Formula.eval,
              Bool.and_eq_true] at h23u
            rw [hgeq, hd1_of_if (by omega) (by omega) h23u]; rfl
          · have h4 := hl3.1
            have hk4_t : (svKind m S k 4).eval τ = true := by rw [hp_k.2.1 4 (by decide), hk4, decide_eq_true rfl]
            have hu_t' : (svArg1 m S k u).eval τ = true := by rw [hu_uniq u hu_w1, decide_eq_true rfl]
            simp only [eval_fImpl, FiniteSearch.Formula.eval, hact_k, hk4_t,
              Bool.true_and, Bool.not_true, Bool.false_or, eval_fAndList,
              List.mem_map, List.mem_range] at h4
            have h4u := h4 _ ⟨u, hu_w1, rfl⟩
            simp only [eval_fImpl, hu_t', Bool.not_true, Bool.false_or, FiniteSearch.Formula.eval,
              Bool.and_eq_true] at h4u
            rw [hgeq, hd1_of_if (by omega) (by omega) h4u]; rfl
        have hd2_zero : findTrueIdx 5 (fun j => (svKind m S k j).eval τ) ≠ 4 →
            bitsToNat (synthB S) (fun b => (svDelta2 m S k b).eval τ) = 0 := by
          intro hne4
          have hk4_f : (svKind m S k 4).eval τ = false := by
            rw [hp_k.2.1 4 (by decide), decide_eq_false (fun h => hne4 h.symm)]
          have hd2_0 := hl4.1
          simp only [eval_fImpl, eval_fDisj, FiniteSearch.Formula.eval, hk4_f, Bool.not_false,
            Bool.or_true, Bool.not_true, Bool.false_or] at hd2_0
          have heqc := (eval_fEqConst _ _ _ _).mp hd2_0
          rw [bitsToNat_congr (synthB S) heqc, bitsToNat_testBit_eq (Nat.pow_pos (by decide))]
        have hd2_val : bitsToNat (synthB S) (fun b => (svDelta2 m S k b).eval τ) =
            gateDelta2 (C_rec.gates[k]'hk_rec) := by
          rcases hp_k.2.2.2.2 with ⟨hk0, hgeq⟩ | ⟨hk1, hgeq⟩ | ⟨hk2, _, _, _, _, hgeq⟩ |
              ⟨hk3, _, _, _, _, hgeq⟩ |
              ⟨hk4, _, _, _, _, v, hv_w2, hv_t, hv_uniq, hgeq⟩
          · rw [hd2_zero (by omega), hgeq]; rfl
          · rw [hd2_zero (by omega), hgeq]; rfl
          · rw [hd2_zero (by omega), hgeq]; rfl
          · rw [hd2_zero (by omega), hgeq]; rfl
          · have hk4_t : (svKind m S k 4).eval τ = true := by rw [hp_k.2.1 4 (by decide), hk4, decide_eq_true rfl]
            have hv_t' : (svArg2 m S k v).eval τ = true := by rw [hv_uniq v hv_w2, decide_eq_true rfl]
            have hd2_v := hl5.1
            simp only [eval_fImpl, FiniteSearch.Formula.eval, hact_k, hk4_t, Bool.true_and,
              Bool.not_true, Bool.false_or, eval_fAndList, List.mem_map, List.mem_range] at hd2_v
            have hd2_vv := hd2_v _ ⟨v, hv_w2, rfl⟩
            simp only [eval_fImpl, hv_t', Bool.not_true, Bool.false_or] at hd2_vv
            have heqc := (eval_fEqConst _ _ _ _).mp hd2_vv
            rw [bitsToNat_congr (synthB S) heqc, bitsToNat_testBit_eq (by omega), hgeq]
            rfl
        rw [hd1_val, hd2_val]
      · have hk_rec : ¬ (k < C_rec.gates.length) := by rw [hG_len]; exact hkG
        have hact_f : (svActive m S k).eval τ = false := (hact_eq k hk).trans (decide_eq_false hkG)
        have heqc1 := (eval_fEqConst _ _ _ _).mp (by
          have h00 := hl0.1
          simpa only [eval_fImpl, FiniteSearch.Formula.eval, hact_f, Bool.not_false, Bool.not_true,
            Bool.false_or] using h00)
        have heqc2 := (eval_fEqConst _ _ _ _).mp (by
          have h04 := hl4.1
          simpa only [eval_fImpl, eval_fDisj, FiniteSearch.Formula.eval, hact_f, Bool.not_false,
            Bool.true_or, Bool.not_true, Bool.false_or] using h04)
        have hz1 : bitsToNat (synthB S) (fun b => (svDelta1 m S k b).eval τ) = 0 := by
          rw [bitsToNat_congr (synthB S) heqc1, bitsToNat_testBit_eq (Nat.pow_pos (by decide))]
        have hz2 : bitsToNat (synthB S) (fun b => (svDelta2 m S k b).eval τ) = 0 := by
          rw [bitsToNat_congr (synthB S) heqc2, bitsToNat_testBit_eq (Nat.pow_pos (by decide))]
        simp only [hk_rec, ↓reduceDIte, hz1, hz2, Nat.add_zero]
  have hacc_last := hacc_eq (synthGmax S) (Nat.le_refl _)
  have hGne : synthGmax S ≠ 0 := Nat.ne_of_gt hok.1
  simp only [hGne, ↓reduceIte] at hacc_last
  have hle_bits : bitsToNat (synthB S) (fun b => (svAcc m S (synthGmax S - 1) b).eval τ) ≤ S := by
    rw [(eval_fCmpConst (synthB S) (svAcc m S (synthGmax S - 1)) S τ).2, decide_eq_true_eq] at hcmp_sat
    exact hcmp_sat
  have henc_full := slotPrevLen_eq_prefix C_rec hno_rec C_rec.gates.length (Nat.le_refl _)
  have hmin_out : min C_rec.gates.length C_rec.output = C_rec.output := by
    have := hwf_rec.1; omega
  have htake_all : C_rec.gates.take C_rec.gates.length = C_rec.gates := List.take_length
  rw [hmin_out, htake_all, hvc_rec] at henc_full
  have henc_eq := encode_circuit_length_eq C_rec
  rw [hvc_rec] at henc_eq
  have hge_eq := slotPrevLen_ge_eq C_rec (synthGmax S) (by rw [hG_len]; exact hGle)
  omega

theorem varTableSynthFormula_sound {m S : Nat} (τ : Fin (synthVarCount m S) → Bool)
    (hsat : (varTableSynthFormula m S).eval τ = true) :
    ((List.range (synthTcnt m)).map fun idx => (svTable m S idx).eval τ) ∈ coveredTables m S := by
  have hok : 1 ≤ synthGmax S ∧ m + 3 ≤ S := by
    by_contra hnot
    simp only [varTableSynthFormula, hnot, ↓reduceDIte, FiniteSearch.Formula.eval] at hsat
    exact Bool.noConfusion hsat
  have hmain : (fAndList [
      svActive m S 0,
      fExactOne (synthGmax S) (svIsOut m S),
      fAndList ((List.range (synthGmax S)).map (varTableSlotFormula m S)),
      (fCmpConst (synthB S) (svAcc m S (synthGmax S - 1)) S).2
    ]).eval τ = true := by
    simpa only [varTableSynthFormula, hok, and_self, ↓reduceDIte] using hsat
  have hm0 := eval_fAndList_cons hmain
  have hm1 := eval_fAndList_cons hm0.2
  have hm2 := eval_fAndList_cons hm1.2
  have hm3 := eval_fAndList_cons hm2.2
  have hact0 : (svActive m S 0).eval τ = true := hm0.1
  have hout_sat : (fExactOne (synthGmax S) (svIsOut m S)).eval τ = true := hm1.1
  have hslots_sat := hm2.1
  have hcmp_sat := hm3.1
  have hslot : ∀ {t : Nat}, t < synthGmax S → (varTableSlotFormula m S t).eval τ = true := by
    intro t ht
    rw [eval_fAndList] at hslots_sat
    exact hslots_sat _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)
  obtain ⟨_, hGle, hact_eq, hout_lt_Gmax, _, hout_uniq, hG_len, hvc_rec, _, hwf_rec, hno_rec, hgate_prop⟩ :=
    synth_reconstruct_wf τ hok hact0 hout_sat hslot
  have htab_rec := synth_reconstruct_table τ hslot hGle hact_eq hout_lt_Gmax hout_uniq hG_len hwf_rec hno_rec hgate_prop
  have henc_le := synth_reconstruct_enc_le τ hok hcmp_sat hslot hGle hact_eq hout_uniq hG_len hwf_rec hno_rec hgate_prop
  exact (mem_coveredTables_iff m S _).mpr ⟨reconstructSynthCircuit m S τ, henc_le, hwf_rec, hvc_rec, htab_rec⟩

theorem satisfiable_varTableSynthFormula_iff {m S : Nat} {T : Word} (hT : T.length = 2 ^ m) :
    (∃ w : Fin (synthWitnessCnt m S) → Bool,
      (varTableSynthFormula m S).eval (combAssign (wordToFinFun m T) w) = true) ↔
      T ∈ coveredTables m S := by
  constructor
  · rintro ⟨w, hw⟩
    have hmem := varTableSynthFormula_sound (combAssign (wordToFinFun m T) w) hw
    have hTeq : ((List.range (synthTcnt m)).map fun idx =>
        (svTable m S idx).eval (combAssign (wordToFinFun m T) w)) = T := by
      refine List.ext_getElem (by simp [synthTcnt, hT]) fun idx h1 h2 => ?_
      have hidx : idx < synthTcnt m := by simpa using h1
      simp only [List.getElem_map, List.getElem_range]
      rw [svTable_eval m S idx hidx T w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
      rfl
    rwa [hTeq] at hmem
  · exact varTableSynthFormula_complete

private theorem mass_fAndList_4 {V : Nat} (a1 a2 a3 a4 : FiniteSearch.Formula V) :
    (fAndList [a1, a2, a3, a4]).mass = a1.mass + a2.mass + a3.mass + a4.mass + 6 := by
  simp only [fAndList, fTrue, FiniteSearch.Formula.mass]; omega

private theorem mass_fAndList_8 {V : Nat} (a1 a2 a3 a4 a5 a6 a7 a8 : FiniteSearch.Formula V) :
    (fAndList [a1, a2, a3, a4, a5, a6, a7, a8]).mass =
      a1.mass + a2.mass + a3.mass + a4.mass + a5.mass + a6.mass + a7.mass + a8.mass + 10 := by
  simp only [fAndList, fTrue, FiniteSearch.Formula.mass]; omega

private theorem mass_fAndList_10 {V : Nat}
    (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : FiniteSearch.Formula V) :
    (fAndList [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]).mass =
      a1.mass + a2.mass + a3.mass + a4.mass + a5.mass + a6.mass + a7.mass +
        a8.mass + a9.mass + a10.mass + 12 := by
  simp only [fAndList, fTrue, FiniteSearch.Formula.mass]; omega

private theorem mass_fAndList_11 {V : Nat}
    (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : FiniteSearch.Formula V) :
    (fAndList [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]).mass =
      a1.mass + a2.mass + a3.mass + a4.mass + a5.mass + a6.mass + a7.mass +
        a8.mass + a9.mass + a10.mass + a11.mass + 13 := by
  simp only [fAndList, fTrue, FiniteSearch.Formula.mass]; omega

private theorem bitLen_le_self (n : Nat) : bitLen n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [bitLen_zero]
    | succ k =>
      rw [bitLen_div_two (Nat.succ_pos k), Nat.succ_eq_add_one]
      have h1 := ih ((k + 1) / 2) (by omega)
      omega

private theorem two_pow_bitLen_le {n : Nat} (hn : 0 < n) : 2 ^ bitLen n ≤ 2 * n := by
  have hbp : 1 ≤ bitLen n := bitLen_pos_iff.mpr hn
  have h1 : bitLen n = (bitLen n - 1) + 1 := (Nat.sub_add_cancel hbp).symm
  rw [h1, Nat.pow_succ, Nat.mul_comm _ 2]
  exact Nat.mul_le_mul_left 2 (two_pow_bitLen_pred_le hn)

private theorem mass_fAndList_range_le {V : Nat} (n B : Nat) (f : Nat → FiniteSearch.Formula V)
    (hf : ∀ i < n, (f i).mass ≤ B) :
    (fAndList ((List.range n).map f)).mass ≤ n * (B + 1) + 2 := by
  simpa only [List.length_map, List.length_range] using mass_fAndList_le ((List.range n).map f) B
    fun g hg => by simp only [List.mem_map, List.mem_range] at hg; obtain ⟨i, hi, rfl⟩ := hg; exact hf i hi

private theorem mass_fImpl_conj_fAndList_range_le {V : Nat} (a kF : FiniteSearch.Formula V)
    (n B kB : Nat) (f : Nat → FiniteSearch.Formula V)
    (ha : a.mass ≤ 2) (hk : kF.mass ≤ kB) (hf : ∀ i < n, (f i).mass ≤ B) :
    (fImpl (.conj a kF) (fAndList ((List.range n).map f))).mass ≤ n * (B + 1) + kB + 10 := by
  have := mass_fAndList_range_le n B f hf
  simp only [mass_fImpl, FiniteSearch.Formula.mass]; omega

private theorem mass_fExactOne_var_le {V : Nat} (n S : Nat) (f : Nat → FiniteSearch.Formula V)
    (hn : n ≤ S) (hf : ∀ i, (f i).mass ≤ 2) : (fExactOne n f).mass ≤ 18 * (S + 1) ^ 2 + 4 := by
  have hm := mass_fExactOne_le n f 2 (fun i _ => hf i)
  have hm' : (n + 1) * (n + 1) ≤ (S + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have hm2 : 18 * ((n + 1) * (n + 1)) ≤ 18 * (S + 1) ^ 2 := Nat.mul_le_mul_left 18 hm'
  omega

theorem varTableSynthFormula_mass_le (m S : Nat) :
    (varTableSynthFormula m S).mass ≤ 30000 * (2 ^ m + S + 1) * (S + 1) ^ 2 := by
  by_cases hok : 1 ≤ synthGmax S ∧ m + 3 ≤ S
  · have hmS : m ≤ S := by omega
    have hGle : synthGmax S ≤ S := by simp only [synthGmax]; omega
    have hW1_le : synthW1 m S ≤ S := by simp only [synthW1]; omega
    have hW2_le : synthW2 S ≤ S := by simp only [synthW2]; omega
    have hS4 : 4 ≤ S := by simp only [synthGmax] at hok; omega
    have hSp1_pos : 1 ≤ S + 1 := by omega
    have hSp1_sq_ge : 25 ≤ (S + 1) ^ 2 := by
      calc 25 = 5 * 5 := rfl
        _ ≤ (S + 1) * (S + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ = (S + 1) ^ 2 := (Nat.pow_two (S + 1)).symm
    have hSp1_le_sq : S + 1 ≤ (S + 1) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.le_mul_self (S + 1)
    have hB_le : synthB S ≤ 10 * (S + 1) := by
      have := bitLen_le_self (4 * S + 32)
      dsimp only [synthB]; omega
    have hpowB_le : 2 ^ synthB S ≤ 20 * (S + 1) := by
      have := two_pow_bitLen_le (n := 4 * S + 32) (by omega)
      dsimp only [synthB]; omega
    have hprev_mass : ∀ t b : Nat, (svPrevAcc m S t b).mass ≤ 2 := by
      intro t b
      dsimp only [svPrevAcc]
      by_cases ht0 : t = 0
      · simp only [ht0, ↓reduceIte]
        by_cases hb : (m + 3).testBit b
        · simp [hb, fTrue, FiniteSearch.Formula.mass]
        · simp [hb, FiniteSearch.Formula.mass]
      · simp only [ht0, ↓reduceIte]
        exact mass_fVarSafe_le _ _
    have hslot_le : ∀ t < synthGmax S,
        (varTableSlotFormula m S t).mass ≤ 2000 * (2 ^ m + S + 1) * (S + 1) := by
      intro t ht
      have htS : t ≤ S := le_trans (Nat.le_of_lt ht) hGle
      unfold varTableSlotFormula
      dsimp only
      have h1 : (if t + 1 < synthGmax S then fImpl (svActive m S (t + 1)) (svActive m S t) else fTrue).mass ≤ 20 := by
        by_cases htg : t + 1 < synthGmax S
        · have := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S (t + 1))
          have := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t)
          simp only [htg, ↓reduceIte, svActive, mass_fImpl]; omega
        · simp only [htg, ↓reduceIte, fTrue, FiniteSearch.Formula.mass]; omega
      have h2 : (fImpl (svIsOut m S t) (svActive m S t)).mass ≤ 20 := by
        have := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 1)
        have := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t)
        simp only [svIsOut, svActive, mass_fImpl]; omega
      have h3 : (if t = 0 then fIff (svBeforeOut m S 0) (.neg (svIsOut m S 0))
          else fIff (svBeforeOut m S t) (.conj (svBeforeOut m S (t - 1)) (.neg (svIsOut m S t)))).mass ≤ 30 := by
        by_cases ht0 : t = 0
        · have := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S 0 + 2)
          have := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S 0 + 1)
          simp only [ht0, ↓reduceIte, svBeforeOut, svIsOut, mass_fIff, FiniteSearch.Formula.mass]; omega
        · have := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 2)
          have := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S (t - 1) + 2)
          have := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 1)
          simp only [ht0, ↓reduceIte, svBeforeOut, svIsOut, mass_fIff, FiniteSearch.Formula.mass]; omega
      have h4 : (fImpl (svActive m S t) (fExactOne 5 (svKind m S t))).mass ≤ 700 := by
        have hm := mass_fExactOne_le 5 (svKind m S t) 2 (fun k _ => mass_fVarSafe_le _ _)
        have := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t)
        simp only [svActive, mass_fImpl]; omega
      have h5 : (fImpl (.conj (svActive m S t) (fDisj (svKind m S t 2) (fDisj (svKind m S t 3) (svKind m S t 4))))
          (fExactOne (synthW1 m S) (svArg1 m S t))).mass ≤ 20 * (S + 1) ^ 2 := by
        have hm := mass_fExactOne_var_le (synthW1 m S) S (svArg1 m S t) hW1_le (fun _ => mass_fVarSafe_le _ _)
        have ha := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t)
        have hk2 := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 3 + 2)
        have hk3 := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 3 + 3)
        have hk4 := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 3 + 4)
        simp only [svActive, svKind, mass_fImpl, FiniteSearch.Formula.mass, mass_fDisj]
        omega
      have h6 : (fImpl (.conj (svActive m S t) (svKind m S t 2))
          (fAndList ((List.range (synthW1 m S)).map fun u =>
            if u < m then fTrue else .neg (svArg1 m S t u)))).mass ≤ 12 * (S + 1) := by
        refine le_trans (mass_fImpl_conj_fAndList_range_le _ _ _ 3 2 _
          (mass_fVarSafe_le _ _) (mass_fVarSafe_le _ _) fun u _ => ?_) (by omega)
        by_cases hum : u < m
        · simp [hum, fTrue, FiniteSearch.Formula.mass]
        · have := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 8 + u)
          simp only [hum, ↓reduceIte, svArg1, FiniteSearch.Formula.mass]; omega
      have h7 : (fImpl (.conj (svActive m S t) (fDisj (svKind m S t 3) (svKind m S t 4)))
          (fAndList ((List.range (synthW1 m S)).map fun u =>
            if u < t then fTrue else .neg (svArg1 m S t u)))).mass ≤ 18 * (S + 1) := by
        refine le_trans (mass_fImpl_conj_fAndList_range_le _ _ _ 3 8 _ (mass_fVarSafe_le _ _) (by
          have := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 3 + 3)
          have := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 3 + 4)
          simp only [svKind, mass_fDisj]; omega) fun u _ => ?_) (by omega)
        by_cases hut : u < t
        · simp [hut, fTrue, FiniteSearch.Formula.mass]
        · have := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 8 + u)
          simp only [hut, ↓reduceIte, svArg1, FiniteSearch.Formula.mass]; omega
      have h8 : (fImpl (.conj (svActive m S t) (svKind m S t 4))
          (fExactOne (synthW2 S) (svArg2 m S t))).mass ≤ 20 * (S + 1) ^ 2 := by
        have hm := mass_fExactOne_var_le (synthW2 S) S (svArg2 m S t) hW2_le (fun _ => mass_fVarSafe_le _ _)
        have ha := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t)
        have hk4 := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 3 + 4)
        simp only [svActive, svKind, mass_fImpl, FiniteSearch.Formula.mass]; omega
      have h9 : (fImpl (.conj (svActive m S t) (svKind m S t 4))
          (fAndList ((List.range (synthW2 S)).map fun v =>
            if v < t then fTrue else .neg (svArg2 m S t v)))).mass ≤ 12 * (S + 1) := by
        refine le_trans (mass_fImpl_conj_fAndList_range_le _ _ _ 3 2 _
          (mass_fVarSafe_le _ _) (mass_fVarSafe_le _ _) fun v _ => ?_) (by omega)
        by_cases hvt : v < t
        · simp [hvt, fTrue, FiniteSearch.Formula.mass]
        · have := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 8 + synthW1 m S + v)
          simp only [hvt, ↓reduceIte, svArg2, FiniteSearch.Formula.mass]; omega
      let mkEvalItem : Nat → FiniteSearch.Formula (synthVarCount m S) := fun idx =>
        let z := (wordsOfLen m).getD idx []
        fAndList [
          fImpl (svIsOut m S t) (fIff (svVal m S t idx) (svTable m S idx)),
          fImpl (.conj (svActive m S t) (svKind m S t 0)) (.neg (svVal m S t idx)),
          fImpl (.conj (svActive m S t) (svKind m S t 1)) (svVal m S t idx),
          fImpl (.conj (svActive m S t) (svKind m S t 2))
            (fAndList ((List.range m).map fun u =>
              fImpl (svArg1 m S t u)
                (if OracleCircuit.lookup z u then svVal m S t idx else .neg (svVal m S t idx)))),
          fImpl (.conj (svActive m S t) (svKind m S t 3))
            (fAndList ((List.range t).map fun u =>
              fImpl (svArg1 m S t u) (fIff (svVal m S t idx) (.neg (svVal m S u idx))))),
          fAndList ((List.range t).map fun u =>
            fImpl (svArg1 m S t u) (fIff (svW1 m S t idx) (svVal m S u idx))),
          fAndList ((List.range t).map fun v =>
            fImpl (svArg2 m S t v) (fIff (svW2 m S t idx) (svVal m S v idx))),
          fImpl (.conj (svActive m S t) (svKind m S t 4))
            (fIff (svVal m S t idx) (.conj (svW1 m S t idx) (svW2 m S t idx)))
        ]
      have h10_item : ∀ idx : Nat, (mkEvalItem idx).mass ≤ 150 * (S + 1) := by
        intro idx
        dsimp only [mkEvalItem]
        have ha := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t)
        have ho := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 1)
        have hk0 := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 3 + 0)
        have hk1 := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 3 + 1)
        have hk2 := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 3 + 2)
        have hk3 := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 3 + 3)
        have hk4 := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 3 + 4)
        have hvt := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 8 + synthW1 m S + synthW2 S + idx)
        have htb := mass_fVarSafe_le (synthVarCount m S) idx
        have hw1t := mass_fVarSafe_le (synthVarCount m S)
          (synthSlotBase m S t + 8 + synthW1 m S + synthW2 S + synthTcnt m + idx)
        have hw2t := mass_fVarSafe_le (synthVarCount m S)
          (synthSlotBase m S t + 8 + synthW1 m S + synthW2 S + 2 * synthTcnt m + idx)
        have he1 : (fImpl (svIsOut m S t) (fIff (svVal m S t idx) (svTable m S idx))).mass ≤ 26 := by
          simp only [mass_fImpl, mass_fIff, svIsOut, svVal, svTable]; omega
        have he2 : (fImpl (.conj (svActive m S t) (svKind m S t 0)) (.neg (svVal m S t idx))).mass ≤ 13 := by
          simp only [mass_fImpl, FiniteSearch.Formula.mass, svActive, svKind, svVal]; omega
        have he3 : (fImpl (.conj (svActive m S t) (svKind m S t 1)) (svVal m S t idx)).mass ≤ 12 := by
          simp only [mass_fImpl, FiniteSearch.Formula.mass, svActive, svKind, svVal]; omega
        have he4 := mass_fImpl_conj_fAndList_range_le (svActive m S t) (svKind m S t 2) m 10 2
          (fun u => fImpl (svArg1 m S t u)
            (if OracleCircuit.lookup ((wordsOfLen m).getD idx []) u then svVal m S t idx else .neg (svVal m S t idx)))
          (mass_fVarSafe_le _ _) (mass_fVarSafe_le _ _) fun u _ => by
            have := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 8 + u)
            cases OracleCircuit.lookup ((wordsOfLen m).getD idx []) u
            · simp only [Bool.false_eq_true, ↓reduceIte, svArg1, svVal, mass_fImpl, FiniteSearch.Formula.mass]; omega
            · simp only [↓reduceIte, svArg1, svVal, mass_fImpl]; omega
        have he5 := mass_fImpl_conj_fAndList_range_le (svActive m S t) (svKind m S t 3) t 28 2
          (fun u => fImpl (svArg1 m S t u) (fIff (svVal m S t idx) (.neg (svVal m S u idx))))
          (mass_fVarSafe_le _ _) (mass_fVarSafe_le _ _) fun u _ => by
            have := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 8 + u)
            have := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S u + 8 + synthW1 m S + synthW2 S + idx)
            simp only [svArg1, svVal, mass_fImpl, mass_fIff, FiniteSearch.Formula.mass]; omega
        have he6 := mass_fAndList_range_le t 26
          (fun u => fImpl (svArg1 m S t u) (fIff (svW1 m S t idx) (svVal m S u idx))) fun u _ => by
            have := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 8 + u)
            have := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S u + 8 + synthW1 m S + synthW2 S + idx)
            simp only [svArg1, svW1, svVal, mass_fImpl, mass_fIff]; omega
        have he7 := mass_fAndList_range_le t 26
          (fun v => fImpl (svArg2 m S t v) (fIff (svW2 m S t idx) (svVal m S v idx))) fun v _ => by
            have := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 8 + synthW1 m S + v)
            have := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S v + 8 + synthW1 m S + synthW2 S + idx)
            simp only [svArg2, svW2, svVal, mass_fImpl, mass_fIff]; omega
        have he8 : (fImpl (.conj (svActive m S t) (svKind m S t 4))
            (fIff (svVal m S t idx) (.conj (svW1 m S t idx) (svW2 m S t idx)))).mass ≤ 35 := by
          simp only [mass_fImpl, mass_fIff, FiniteSearch.Formula.mass, svActive, svKind, svVal, svW1, svW2]; omega
        rw [mass_fAndList_8]
        have hsum := Nat.add_le_add he1 (Nat.add_le_add he2 (Nat.add_le_add he3
          (Nat.add_le_add he4 (Nat.add_le_add he5 (Nat.add_le_add he6 (Nat.add_le_add he7 he8))))))
        clear ha ho hk0 hk1 hk2 hk3 hk4 hvt htb hw1t hw2t he1 he2 he3 he4 he5 he6 he7 he8 h1 h2 h3 h4 h5 h6 h7 h8 h9 hprev_mass hB_le hpowB_le hSp1_sq_ge hSp1_le_sq mkEvalItem
        omega
      have h10 : (fAndList ((List.range (synthTcnt m)).map mkEvalItem)).mass ≤ 155 * 2 ^ m * (S + 1) := by
        have hm := mass_fAndList_range_le (synthTcnt m) (150 * (S + 1)) mkEvalItem fun idx _ => h10_item idx
        have hTcnt : synthTcnt m = 2 ^ m := rfl
        have h1pow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have hm1 : 2 ^ m * (150 * (S + 1) + 1) ≤ 2 ^ m * (151 * (S + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
        have hm2 : 2 ≤ 4 * (2 ^ m * (S + 1)) := by
          have : 1 ≤ 2 ^ m * (S + 1) := Nat.mul_pos h1pow hSp1_pos
          omega
        calc
          _ ≤ 2 ^ m * (150 * (S + 1) + 1) + 2 := by simpa only [hTcnt] using hm
          _ ≤ 2 ^ m * (151 * (S + 1)) + 4 * (2 ^ m * (S + 1)) := Nat.add_le_add hm1 hm2
          _ = 151 * (2 ^ m * (S + 1)) + 4 * (2 ^ m * (S + 1)) := by
            rw [Nat.mul_left_comm (2 ^ m) 151]
          _ = 155 * (2 ^ m * (S + 1)) := by omega
          _ = 155 * 2 ^ m * (S + 1) := by rw [← Nat.mul_assoc]
      have hEq1 : ∀ c : Nat, (fEqConst (synthB S) (svDelta1 m S t) c).mass ≤ 40 * (S + 1) + 2 := by
        intro c
        have hm := mass_fEqConst_le (synthB S) (svDelta1 m S t) c 2 (fun _ _ => mass_fVarSafe_le _ _)
        have hB4 : synthB S * (2 + 2) ≤ 40 * (S + 1) := by omega
        omega
      have hEq2 : ∀ c : Nat, (fEqConst (synthB S) (svDelta2 m S t) c).mass ≤ 40 * (S + 1) + 2 := by
        intro c
        have hm := mass_fEqConst_le (synthB S) (svDelta2 m S t) c 2 (fun _ _ => mass_fVarSafe_le _ _)
        have hB4 : synthB S * (2 + 2) ≤ 40 * (S + 1) := by omega
        omega
      have hl_d1 : ∀ (kF : FiniteSearch.Formula (synthVarCount m S)), kF.mass ≤ 8 → ∀ a b : Nat,
          (fImpl (.conj (svActive m S t) kF)
            (fAndList ((List.range (synthW1 m S)).map fun u =>
              fImpl (svArg1 m S t u)
                (.conj (fImpl (svBeforeOut m S t) (fEqConst (synthB S) (svDelta1 m S t) (a + u)))
                       (fImpl (.neg (svBeforeOut m S t)) (fEqConst (synthB S) (svDelta1 m S t) (b + u))))))).mass ≤
            110 * (S + 1) ^ 2 := by
        intro kF hkF a b
        refine le_trans (mass_fImpl_conj_fAndList_range_le _ _ _ (80 * (S + 1) + 30) 8 _
          (mass_fVarSafe_le _ _) hkF fun u _ => ?_) ?_
        · have ha1 := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 8 + u)
          have hbo := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 2)
          have heqa := hEq1 (a + u)
          have heqb := hEq1 (b + u)
          simp only [svArg1, svBeforeOut, mass_fImpl, FiniteSearch.Formula.mass]; omega
        · have hmul : synthW1 m S * (80 * (S + 1) + 30 + 1) ≤ (S + 1) * (100 * (S + 1)) :=
            Nat.mul_le_mul (by omega) (by omega)
          have hsq : (S + 1) * (100 * (S + 1)) = 100 * (S + 1) ^ 2 := by
            rw [Nat.pow_two, Nat.mul_left_comm (S + 1) 100 (S + 1)]
          omega
      have hl3 := hl_d1 (fDisj (svKind m S t 2) (svKind m S t 3)) (by
        have := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 3 + 2)
        have := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 3 + 3)
        simp only [svKind, mass_fDisj]; omega) 6 5
      have hl4 := hl_d1 (svKind m S t 4) (by
        have := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 3 + 4)
        simp only [svKind]; omega) 7 6
      have hl6 : (fImpl (.conj (svActive m S t) (svKind m S t 4))
          (fAndList ((List.range (synthW2 S)).map fun v =>
            fImpl (svArg2 m S t v) (fEqConst (synthB S) (svDelta2 m S t) v)))).mass ≤
          60 * (S + 1) ^ 2 := by
        refine le_trans (mass_fImpl_conj_fAndList_range_le _ _ _ (40 * (S + 1) + 12) 2 _
          (mass_fVarSafe_le _ _) (mass_fVarSafe_le _ _) fun v _ => ?_) ?_
        · have ha2 := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 8 + synthW1 m S + v)
          have heqv := hEq2 v
          simp only [svArg2, mass_fImpl]; omega
        · have hmul : synthW2 S * (40 * (S + 1) + 12 + 1) ≤ (S + 1) * (50 * (S + 1)) :=
            Nat.mul_le_mul (by omega) (by omega)
          have hsq : (S + 1) * (50 * (S + 1)) = 50 * (S + 1) ^ 2 := by
            rw [Nat.pow_two, Nat.mul_left_comm (S + 1) 50 (S + 1)]
          omega
      have hl7 : (fRippleAdd (synthB S) (svPrevAcc m S t) (svDelta1 m S t)
          (svCarry1 m S t) (svMidAcc m S t)).mass ≤ 1820 * (S + 1) + 2 := by
        have hm := mass_fRippleAdd_le (synthB S) (svPrevAcc m S t) (svDelta1 m S t)
          (svCarry1 m S t) (svMidAcc m S t) 2
          (fun b _ => hprev_mass t b) (fun _ _ => mass_fVarSafe_le _ _)
          (fun _ _ => mass_fVarSafe_le _ _) (fun _ _ => mass_fVarSafe_le _ _)
        have hmul : synthB S * (38 * 2 + 106) ≤ 10 * (S + 1) * 182 := Nat.mul_le_mul_right 182 hB_le
        omega
      have hl9 : (fRippleAdd (synthB S) (svMidAcc m S t) (svDelta2 m S t)
          (svCarry2 m S t) (svAcc m S t)).mass ≤ 1820 * (S + 1) + 2 := by
        have hm := mass_fRippleAdd_le (synthB S) (svMidAcc m S t) (svDelta2 m S t)
          (svCarry2 m S t) (svAcc m S t) 2
          (fun _ _ => mass_fVarSafe_le _ _) (fun _ _ => mass_fVarSafe_le _ _)
          (fun _ _ => mass_fVarSafe_le _ _) (fun _ _ => mass_fVarSafe_le _ _)
        have hmul : synthB S * (38 * 2 + 106) ≤ 10 * (S + 1) * 182 := Nat.mul_le_mul_right 182 hB_le
        omega
      let cLen : FiniteSearch.Formula (synthVarCount m S) := fAndList [
        fImpl (.neg (svActive m S t)) (fEqConst (synthB S) (svDelta1 m S t) 0),
        fImpl (.conj (svActive m S t) (fDisj (svKind m S t 0) (svKind m S t 1)))
          (.conj (fImpl (svBeforeOut m S t) (fEqConst (synthB S) (svDelta1 m S t) 5))
                 (fImpl (.neg (svBeforeOut m S t)) (fEqConst (synthB S) (svDelta1 m S t) 4))),
        fImpl (.conj (svActive m S t) (fDisj (svKind m S t 2) (svKind m S t 3)))
          (fAndList ((List.range (synthW1 m S)).map fun u =>
            fImpl (svArg1 m S t u)
              (.conj (fImpl (svBeforeOut m S t) (fEqConst (synthB S) (svDelta1 m S t) (6 + u)))
                     (fImpl (.neg (svBeforeOut m S t)) (fEqConst (synthB S) (svDelta1 m S t) (5 + u)))))),
        fImpl (.conj (svActive m S t) (svKind m S t 4))
          (fAndList ((List.range (synthW1 m S)).map fun u =>
            fImpl (svArg1 m S t u)
              (.conj (fImpl (svBeforeOut m S t) (fEqConst (synthB S) (svDelta1 m S t) (7 + u)))
                     (fImpl (.neg (svBeforeOut m S t)) (fEqConst (synthB S) (svDelta1 m S t) (6 + u)))))),
        fImpl (fDisj (.neg (svActive m S t)) (.neg (svKind m S t 4)))
          (fEqConst (synthB S) (svDelta2 m S t) 0),
        fImpl (.conj (svActive m S t) (svKind m S t 4))
          (fAndList ((List.range (synthW2 S)).map fun v =>
            fImpl (svArg2 m S t v) (fEqConst (synthB S) (svDelta2 m S t) v))),
        fRippleAdd (synthB S) (svPrevAcc m S t) (svDelta1 m S t) (svCarry1 m S t) (svMidAcc m S t),
        .neg (svCarry1 m S t (synthB S - 1)),
        fRippleAdd (synthB S) (svMidAcc m S t) (svDelta2 m S t) (svCarry2 m S t) (svAcc m S t),
        .neg (svCarry2 m S t (synthB S - 1))
      ]
      have h11 : cLen.mass ≤ 1200 * (S + 1) ^ 2 := by
        have ha := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t)
        have hbo := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 2)
        have hk0 := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 3 + 0)
        have hk1 := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 3 + 1)
        have hc1 := mass_fVarSafe_le (synthVarCount m S)
          (synthSlotBase m S t + 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 4 * synthB S + (synthB S - 1))
        have hc2 := mass_fVarSafe_le (synthVarCount m S)
          (synthSlotBase m S t + 8 + synthW1 m S + synthW2 S + 3 * synthTcnt m + 5 * synthB S + (synthB S - 1))
        have heq0 := hEq1 0
        have heq4 := hEq1 4
        have heq5 := hEq1 5
        have heq20 := hEq2 0
        have hsp_sq : 5 * (S + 1) ≤ (S + 1) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.mul_le_mul_right (S + 1) (by omega)
        have hl1 : (fImpl (.neg (svActive m S t)) (fEqConst (synthB S) (svDelta1 m S t) 0)).mass ≤
            40 * (S + 1) + 12 := by
          simp only [mass_fImpl, FiniteSearch.Formula.mass, svActive]; omega
        have hl2 : (fImpl (.conj (svActive m S t) (fDisj (svKind m S t 0) (svKind m S t 1)))
            (.conj (fImpl (svBeforeOut m S t) (fEqConst (synthB S) (svDelta1 m S t) 5))
                   (fImpl (.neg (svBeforeOut m S t)) (fEqConst (synthB S) (svDelta1 m S t) 4)))).mass ≤
            80 * (S + 1) + 40 := by
          simp only [mass_fImpl, FiniteSearch.Formula.mass, mass_fDisj, svActive, svKind, svBeforeOut]; omega
        have hk4 := mass_fVarSafe_le (synthVarCount m S) (synthSlotBase m S t + 3 + 4)
        have hl5 : (fImpl (fDisj (.neg (svActive m S t)) (.neg (svKind m S t 4)))
            (fEqConst (synthB S) (svDelta2 m S t) 0)).mass ≤ 40 * (S + 1) + 20 := by
          simp only [mass_fImpl, mass_fDisj, FiniteSearch.Formula.mass, svActive, svKind]; omega
        have hl8 : (FiniteSearch.Formula.neg (svCarry1 m S t (synthB S - 1))).mass ≤ 3 := by
          simp only [FiniteSearch.Formula.mass, svCarry1]; omega
        have hl10 : (FiniteSearch.Formula.neg (svCarry2 m S t (synthB S - 1))).mass ≤ 3 := by
          simp only [FiniteSearch.Formula.mass, svCarry2]; omega
        dsimp only [cLen]
        rw [mass_fAndList_10]
        have hsum := Nat.add_le_add hl1 (Nat.add_le_add hl2 (Nat.add_le_add hl3 (Nat.add_le_add hl4
          (Nat.add_le_add hl5 (Nat.add_le_add hl6 (Nat.add_le_add hl7 (Nat.add_le_add hl8 (Nat.add_le_add hl9 hl10))))))))
        clear ha hbo hk0 hk1 hk4 hc1 hc2 heq0 heq4 heq5 heq20 hEq1 hEq2 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl_d1 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h10_item hprev_mass hB_le hpowB_le mkEvalItem cLen
        omega
      have hrhs : 155 * 2 ^ m * (S + 1) + 1400 * (S + 1) ^ 2 ≤ 2000 * (2 ^ m + S + 1) * (S + 1) := by
        rw [Nat.add_assoc (2 ^ m), Nat.mul_add 2000, Nat.add_mul, Nat.mul_assoc 2000 (S + 1) (S + 1), ← Nat.pow_two]
        have h2m : 155 * 2 ^ m * (S + 1) ≤ 2000 * 2 ^ m * (S + 1) :=
          Nat.mul_le_mul_right (S + 1) (Nat.mul_le_mul_right _ (by decide))
        omega
      refine le_trans (b := 155 * 2 ^ m * (S + 1) + 1400 * (S + 1) ^ 2) ?_ hrhs
      rw [mass_fAndList_11]
      have hcomb := Nat.add_le_add (Nat.add_le_add h1 h2)
        (Nat.add_le_add (Nat.add_le_add h3 h4)
          (Nat.add_le_add (Nat.add_le_add h5 h6)
            (Nat.add_le_add (Nat.add_le_add h7 h8)
              (Nat.add_le_add h9 (Nat.add_le_add h10 h11)))))
      clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10_item h10 h11 hprev_mass
      dsimp only [mkEvalItem, cLen] at hcomb
      omega
    have hact0 : (svActive m S 0).mass ≤ 2 := mass_fVarSafe_le _ _
    have houtExact : (fExactOne (synthGmax S) (svIsOut m S)).mass ≤ 20 * (S + 1) ^ 2 := by
      have hm := mass_fExactOne_var_le (synthGmax S) S (svIsOut m S) hGle (fun _ => mass_fVarSafe_le _ _)
      omega
    have hslots : (fAndList ((List.range (synthGmax S)).map (varTableSlotFormula m S))).mass ≤
        2002 * ((2 ^ m + S + 1) * (S + 1) ^ 2) := by
      have hm := mass_fAndList_range_le (synthGmax S)
        (2000 * (2 ^ m + S + 1) * (S + 1)) (varTableSlotFormula m S) hslot_le
      have h1_le_term : 1 ≤ (2 ^ m + S + 1) * (S + 1) :=
        Nat.mul_pos (Nat.succ_pos (2 ^ m + S)) hSp1_pos
      have hterm_add : 2000 * (2 ^ m + S + 1) * (S + 1) + 1 ≤
          2001 * ((2 ^ m + S + 1) * (S + 1)) := by
        rw [Nat.mul_assoc]; omega
      have hm1 : synthGmax S * (2000 * (2 ^ m + S + 1) * (S + 1) + 1) ≤
          (S + 1) * (2001 * ((2 ^ m + S + 1) * (S + 1))) :=
        Nat.mul_le_mul (by omega) hterm_add
      have hm2 : (S + 1) * (2001 * ((2 ^ m + S + 1) * (S + 1))) =
          2001 * ((2 ^ m + S + 1) * (S + 1) ^ 2) := by
        calc
          (S + 1) * (2001 * ((2 ^ m + S + 1) * (S + 1)))
            = 2001 * ((S + 1) * ((2 ^ m + S + 1) * (S + 1))) := Nat.mul_left_comm _ _ _
          _ = 2001 * ((2 ^ m + S + 1) * ((S + 1) * (S + 1))) := by rw [Nat.mul_left_comm (S + 1)]
          _ = 2001 * ((2 ^ m + S + 1) * (S + 1) ^ 2) := by rw [← Nat.pow_two]
      have h25_le_sq : 25 ≤ (2 ^ m + S + 1) * (S + 1) ^ 2 := by
        calc 25 = 1 * 25 := by omega
          _ ≤ (2 ^ m + S + 1) * (S + 1) ^ 2 := Nat.mul_le_mul (Nat.succ_pos (2 ^ m + S)) hSp1_sq_ge
      omega
    have hcmp : ((fCmpConst (synthB S) (svAcc m S (synthGmax S - 1)) S).2).mass ≤
        280 * (S + 1) ^ 2 := by
      have hm := (mass_fCmpConst_le (synthB S) (svAcc m S (synthGmax S - 1)) S 2
        (fun _ _ => mass_fVarSafe_le _ _)).2
      have h14 : 2 ^ synthB S * (2 * 2 + 10) ≤ 20 * (S + 1) * 14 :=
        Nat.mul_le_mul_right 14 hpowB_le
      have hsq : 280 * (S + 1) ≤ 280 * (S + 1) ^ 2 := Nat.mul_le_mul_left 280 hSp1_le_sq
      omega
    have htot : (varTableSynthFormula m S).mass ≤ 3000 * ((2 ^ m + S + 1) * (S + 1) ^ 2) := by
      simp only [varTableSynthFormula, hok, and_self, ↓reduceDIte]
      rw [mass_fAndList_4]
      have hsq_le : (S + 1) ^ 2 ≤ (2 ^ m + S + 1) * (S + 1) ^ 2 := by
        calc (S + 1) ^ 2 = 1 * (S + 1) ^ 2 := (Nat.one_mul _).symm
          _ ≤ (2 ^ m + S + 1) * (S + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.le_add_left 1 (2 ^ m + S))
      have h1_le_sq : 1 ≤ (2 ^ m + S + 1) * (S + 1) ^ 2 :=
        Nat.mul_pos (Nat.succ_pos (2 ^ m + S)) (Nat.one_le_pow 2 (S + 1) (by omega))
      omega
    have hfin : 3000 * ((2 ^ m + S + 1) * (S + 1) ^ 2) ≤ 30000 * (2 ^ m + S + 1) * (S + 1) ^ 2 := by
      rw [Nat.mul_assoc 30000]
      exact Nat.mul_le_mul_right _ (by omega)
    exact le_trans htot hfin
  · simp only [varTableSynthFormula, hok, ↓reduceDIte, FiniteSearch.Formula.mass]
    have h1 : 1 ≤ (2 ^ m + S + 1) * (S + 1) ^ 2 :=
      Nat.mul_pos (Nat.succ_pos (2 ^ m + S)) (Nat.one_le_pow 2 (S + 1) (by omega))
    rw [Nat.mul_assoc 30000]
    omega

end KannanQBFSection

/-! ### Part 3C: `kannanQBF` Reduction & Shamir Padding Bridge (zero `LEM`) -/

section KannanQBFBridge

/-- Rename formula variables via `g : Fin n → Fin m` (`Classical.choice`-free). -/
def mapFormulaVars {n m : Nat} (g : Fin n → Fin m) :
    FiniteSearch.Formula n → FiniteSearch.Formula m
  | .falsum => .falsum
  | .var i => .var (g i)
  | .neg a => .neg (mapFormulaVars g a)
  | .conj a b => .conj (mapFormulaVars g a) (mapFormulaVars g b)

theorem eval_mapFormulaVars {n m : Nat} (g : Fin n → Fin m)
    (F : FiniteSearch.Formula n) (a : Fin m → Bool) :
    (mapFormulaVars g F).eval a = F.eval (fun i => a (g i)) := by
  induction F with
  | falsum => rfl
  | var i => rfl
  | neg x ih => simp only [mapFormulaVars, FiniteSearch.Formula.eval, ih]
  | conj x y ihx ihy => simp only [mapFormulaVars, FiniteSearch.Formula.eval, ihx, ihy]

theorem mass_mapFormulaVars {n m : Nat} (g : Fin n → Fin m) (F : FiniteSearch.Formula n) :
    (mapFormulaVars g F).mass = F.mass := by
  induction F with
  | falsum => rfl
  | var _ => rfl
  | neg x ih => simp only [mapFormulaVars, FiniteSearch.Formula.mass, ih]
  | conj x y ihx ihy => simp only [mapFormulaVars, FiniteSearch.Formula.mass, ihx, ihy]

theorem encodeBody_length_le_mass_mul :
    ∀ {n : Nat} (f : FiniteSearch.Formula n),
      (SATCertificate.encodeBody f).length ≤ (n + 3) * f.mass
  | _, .falsum => by
      simp only [SATCertificate.encodeBody, List.length_cons, List.length_nil,
        FiniteSearch.Formula.mass, Nat.mul_one]
      omega
  | n, .var i => by
      have hi : i.val < n := i.isLt
      simp only [SATCertificate.encodeBody, List.length_append, List.length_cons, List.length_nil,
        SATCertificate.unary_length, FiniteSearch.Formula.mass]
      omega
  | n, .neg a => by
      have iha := encodeBody_length_le_mass_mul a
      simp only [SATCertificate.encodeBody, List.length_append, List.length_cons, List.length_nil,
        FiniteSearch.Formula.mass]
      rw [Nat.mul_add, Nat.mul_one]
      omega
  | n, .conj a b => by
      have iha := encodeBody_length_le_mass_mul a
      have ihb := encodeBody_length_le_mass_mul b
      simp only [SATCertificate.encodeBody, List.length_append, List.length_cons, List.length_nil,
        FiniteSearch.Formula.mass]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega

/-- Semantics of `evalQBF` lifted to arbitrary Boolean predicates over `Fin qs.length → Bool`. -/
def evalQBFPred : (qs : List Bool) → ((Fin qs.length → Bool) → Bool) → Bool
  | [], P => P Fin.elim0
  | true :: qs, P =>
      evalQBFPred qs (fun α => P (FiniteSearch.extend false α)) ||
        evalQBFPred qs (fun α => P (FiniteSearch.extend true α))
  | false :: qs, P =>
      evalQBFPred qs (fun α => P (FiniteSearch.extend false α)) &&
        evalQBFPred qs (fun α => P (FiniteSearch.extend true α))

theorem evalQBF_eq_evalQBFPred :
    ∀ (qs : List Bool) (f : FiniteSearch.Formula qs.length),
      evalQBF qs f = evalQBFPred qs (fun α => f.eval α)
  | [], f => rfl
  | true :: qs, f => by
      dsimp only [evalQBF, evalQBFPred]
      rw [evalQBF_eq_evalQBFPred qs (f.restrict false), evalQBF_eq_evalQBFPred qs (f.restrict true)]
      simp only [FiniteSearch.Formula.eval_restrict]
  | false :: qs, f => by
      dsimp only [evalQBF, evalQBFPred]
      rw [evalQBF_eq_evalQBFPred qs (f.restrict false), evalQBF_eq_evalQBFPred qs (f.restrict true)]
      simp only [FiniteSearch.Formula.eval_restrict]

theorem evalQBFPred_congr :
    ∀ {qs : List Bool} {P Q : (Fin qs.length → Bool) → Bool},
      (∀ α, P α = Q α) → evalQBFPred qs P = evalQBFPred qs Q
  | [], P, Q, h => h Fin.elim0
  | true :: qs, P, Q, h => by
      dsimp only [evalQBFPred]
      rw [evalQBFPred_congr (qs := qs) (fun α => h (FiniteSearch.extend false α)),
          evalQBFPred_congr (qs := qs) (fun α => h (FiniteSearch.extend true α))]
  | false :: qs, P, Q, h => by
      dsimp only [evalQBFPred]
      rw [evalQBFPred_congr (qs := qs) (fun α => h (FiniteSearch.extend false α)),
          evalQBFPred_congr (qs := qs) (fun α => h (FiniteSearch.extend true α))]

private theorem extend_cast_symm {k : Nat} (b q : Bool)
    (α : Fin (List.replicate k q).length → Bool) :
    (fun i : Fin (k + 1) =>
      (FiniteSearch.extend b α) (i.cast (List.length_replicate (n := k + 1) (a := q)).symm)) =
    FiniteSearch.extend b (fun j : Fin k => α (j.cast (List.length_replicate (n := k) (a := q)).symm)) := by
  funext ⟨iv, hiv⟩
  cases iv with
  | zero => rfl
  | succ m => rfl

private theorem fin_elim0_eq (α f : Fin 0 → Bool) : α = f :=
  funext fun i => Fin.elim0 i

theorem evalQBFPred_replicate_true :
    ∀ (k : Nat) (P : (Fin k → Bool) → Bool),
      evalQBFPred (List.replicate k true)
        (fun α => P (fun i => α (i.cast (List.length_replicate (n := k) (a := true)).symm))) = true ↔
        ∃ α : Fin k → Bool, P α = true
  | 0, P => by
      simp only [List.replicate_zero, evalQBFPred]
      constructor
      · intro h
        refine ⟨Fin.elim0, ?_⟩
        rw [show Fin.elim0 = (fun i : Fin 0 => Fin.elim0 (i.cast (List.length_replicate (n := 0) (a := true)).symm)) from
          fin_elim0_eq _ _]
        exact h
      · rintro ⟨α, hα⟩
        rw [show (fun i : Fin 0 => Fin.elim0 (i.cast (List.length_replicate (n := 0) (a := true)).symm)) = α from
          fin_elim0_eq _ _]
        exact hα
  | k + 1, P => by
      have hs0 : ∀ β : Fin (List.replicate k true).length → Bool,
          (fun i : Fin (k + 1) => (FiniteSearch.extend false β) (i.cast (List.length_replicate (n := k + 1) (a := true)).symm)) =
          FiniteSearch.extend false (fun j : Fin k => β (j.cast (List.length_replicate (n := k) (a := true)).symm)) :=
        fun β => extend_cast_symm false true β
      have hs1 : ∀ β : Fin (List.replicate k true).length → Bool,
          (fun i : Fin (k + 1) => (FiniteSearch.extend true β) (i.cast (List.length_replicate (n := k + 1) (a := true)).symm)) =
          FiniteSearch.extend true (fun j : Fin k => β (j.cast (List.length_replicate (n := k) (a := true)).symm)) :=
        fun β => extend_cast_symm true true β
      simp only [List.replicate_succ, evalQBFPred, hs0, hs1, Bool.or_eq_true,
        evalQBFPred_replicate_true k (fun γ => P (FiniteSearch.extend false γ)),
        evalQBFPred_replicate_true k (fun γ => P (FiniteSearch.extend true γ))]
      constructor
      · rintro (⟨β, hβ⟩ | ⟨β, hβ⟩)
        · exact ⟨FiniteSearch.extend false β, hβ⟩
        · exact ⟨FiniteSearch.extend true β, hβ⟩
      · rintro ⟨α, hα⟩
        let β : Fin k → Bool := fun i => α i.succ
        have hdecomp : α = FiniteSearch.extend (α 0) β := by
          funext j
          rcases j with ⟨jv, hjv⟩
          cases jv with
          | zero => rfl
          | succ m => rfl
        rw [hdecomp] at hα
        cases hb : α 0
        · rw [hb] at hα; exact Or.inl ⟨β, hα⟩
        · rw [hb] at hα; exact Or.inr ⟨β, hα⟩

theorem evalQBFPred_replicate_false :
    ∀ (k : Nat) (P : (Fin k → Bool) → Bool),
      evalQBFPred (List.replicate k false)
        (fun α => P (fun i => α (i.cast (List.length_replicate (n := k) (a := false)).symm))) = true ↔
        ∀ β : Fin k → Bool, P β = true
  | 0, P => by
      simp only [List.replicate_zero, evalQBFPred]
      constructor
      · intro h β
        have h1 : (fun i : Fin 0 => Fin.elim0 (i.cast (List.length_replicate (n := 0) (a := false)).symm)) = Fin.elim0 :=
          fin_elim0_eq _ _
        rw [h1] at h
        rwa [fin_elim0_eq β Fin.elim0]
      · intro h
        have h0 := h Fin.elim0
        have h1 : (fun i : Fin 0 => Fin.elim0 (i.cast (List.length_replicate (n := 0) (a := false)).symm)) = Fin.elim0 :=
          fin_elim0_eq _ _
        rwa [h1]
  | k + 1, P => by
      have hs0 : ∀ β : Fin (List.replicate k false).length → Bool,
          (fun i : Fin (k + 1) => (FiniteSearch.extend false β) (i.cast (List.length_replicate (n := k + 1) (a := false)).symm)) =
          FiniteSearch.extend false (fun j : Fin k => β (j.cast (List.length_replicate (n := k) (a := false)).symm)) :=
        fun β => extend_cast_symm false false β
      have hs1 : ∀ β : Fin (List.replicate k false).length → Bool,
          (fun i : Fin (k + 1) => (FiniteSearch.extend true β) (i.cast (List.length_replicate (n := k + 1) (a := false)).symm)) =
          FiniteSearch.extend true (fun j : Fin k => β (j.cast (List.length_replicate (n := k) (a := false)).symm)) :=
        fun β => extend_cast_symm true false β
      simp only [List.replicate_succ, evalQBFPred, hs0, hs1, Bool.and_eq_true,
        evalQBFPred_replicate_false k (fun γ => P (FiniteSearch.extend false γ)),
        evalQBFPred_replicate_false k (fun γ => P (FiniteSearch.extend true γ))]
      constructor
      · rintro ⟨h0, h1⟩ α
        let β : Fin k → Bool := fun i => α i.succ
        have hdecomp : α = FiniteSearch.extend (α 0) β := by
          funext j
          rcases j with ⟨jv, hjv⟩
          cases jv with
          | zero => rfl
          | succ m => rfl
        rw [hdecomp]
        cases α 0
        · exact h0 β
        · exact h1 β
      · intro h
        exact ⟨fun β => h (FiniteSearch.extend false β), fun β => h (FiniteSearch.extend true β)⟩

private theorem extend_combAssign {a b : Nat} (t : Bool)
    (α : Fin a → Bool) (β : Fin b → Bool) :
    (fun j : Fin ((a + 1) + b) =>
      FiniteSearch.extend t (combAssign α β) (j.cast (Nat.add_right_comm a 1 b))) =
    combAssign (FiniteSearch.extend t α) β := by
  funext ⟨jv, hjv⟩
  cases jv with
  | zero =>
      simp only [FiniteSearch.extend, Fin.cast, combAssign]
      have h0 : 0 < a + 1 := Nat.succ_pos a
      simp only [h0, ↓reduceDIte]
      rfl
  | succ m =>
      simp only [FiniteSearch.extend, Fin.cast, combAssign]
      by_cases hm : m < a
      · have hm1 : m + 1 < a + 1 := Nat.succ_lt_succ hm
        simp only [hm1, ↓reduceDIte]
        have hsub : (⟨m + 1, by omega⟩ : Fin (a + b + 1)) = Fin.succ ⟨m, by omega⟩ := rfl
        have hsub2 : (⟨m + 1, hm1⟩ : Fin (a + 1)) = Fin.succ ⟨m, hm⟩ := rfl
        rw [hsub, hsub2, Fin.cases_succ, Fin.cases_succ]
        simp only [combAssign, hm, ↓reduceDIte]
      · have hm1 : ¬ (m + 1 < a + 1) := by omega
        simp only [hm1, ↓reduceDIte]
        have hsub : (⟨m + 1, by omega⟩ : Fin (a + b + 1)) = Fin.succ ⟨m, by omega⟩ := rfl
        rw [hsub, Fin.cases_succ]
        simp only [combAssign, hm, ↓reduceDIte]
        congr 1
        exact Fin.ext (by dsimp only; omega)

theorem evalQBFPred_append :
    ∀ (qs₁ qs₂ : List Bool) (P : (Fin (qs₁.length + qs₂.length) → Bool) → Bool),
      evalQBFPred (qs₁ ++ qs₂)
        (fun x => P (fun i => x (i.cast (List.length_append (as := qs₁) (bs := qs₂)).symm))) =
        evalQBFPred qs₁ (fun α => evalQBFPred qs₂ (fun β => P (combAssign α β)))
  | [], qs₂, P => by
      simp only [List.nil_append, evalQBFPred]
      refine evalQBFPred_congr (qs := qs₂) fun β => ?_
      have hfun : (fun i : Fin (([] : List Bool).length + qs₂.length) =>
          β (i.cast (List.length_append (as := []) (bs := qs₂)).symm)) = combAssign Fin.elim0 β := by
        funext ⟨iv, hiv⟩
        have hnot : ¬ (iv < 0) := Nat.not_lt_zero iv
        simp only [combAssign, Fin.cast, hnot, ↓reduceDIte, Nat.sub_zero]
      rw [hfun]
  | q :: qs₁, qs₂, P => by
      have hstep : ∀ t : Bool,
          evalQBFPred (qs₁ ++ qs₂)
            (fun γ => P (fun i => (FiniteSearch.extend t γ)
              (i.cast (List.length_append (as := q :: qs₁) (bs := qs₂)).symm))) =
          evalQBFPred qs₁ (fun α =>
            evalQBFPred qs₂ (fun β => P (combAssign (FiniteSearch.extend t α) β))) := by
        intro t
        have hcon : evalQBFPred (qs₁ ++ qs₂)
            (fun γ => P (fun i => (FiniteSearch.extend t γ)
              (i.cast (List.length_append (as := q :: qs₁) (bs := qs₂)).symm))) =
            evalQBFPred (qs₁ ++ qs₂)
              (fun γ => P (fun i =>
                FiniteSearch.extend t (fun j => γ (j.cast (List.length_append (as := qs₁) (bs := qs₂)).symm))
                  (i.cast (Nat.add_right_comm qs₁.length 1 qs₂.length)))) := by
          refine evalQBFPred_congr (qs := qs₁ ++ qs₂) fun γ => ?_
          congr 1
          funext ⟨iv, hiv⟩
          cases iv with
          | zero => rfl
          | succ m => rfl
        rw [hcon, evalQBFPred_append qs₁ qs₂
          (fun δ => P (fun i => FiniteSearch.extend t δ (i.cast (Nat.add_right_comm qs₁.length 1 qs₂.length))))]
        refine evalQBFPred_congr (qs := qs₁) fun α =>
          evalQBFPred_congr (qs := qs₂) fun β => ?_
        congr 1
        exact extend_combAssign t α β
      cases q <;> simp only [List.cons_append, evalQBFPred, hstep false, hstep true]

theorem evalQBF_sigma3_iff (k₁ k₂ k₃ : Nat) (F : FiniteSearch.Formula (k₁ + k₂ + k₃))
    (hql : ((List.replicate k₁ true ++ List.replicate k₂ false) ++ List.replicate k₃ true).length =
      k₁ + k₂ + k₃ := by simp only [List.length_append, List.length_replicate]) :
    evalQBF ((List.replicate k₁ true ++ List.replicate k₂ false) ++ List.replicate k₃ true)
        (mapFormulaVars (Fin.cast hql.symm) F) = true ↔
      ∃ α : Fin k₁ → Bool, ∀ β : Fin k₂ → Bool, ∃ γ : Fin k₃ → Bool,
        F.eval (combAssign (combAssign α β) γ) = true := by
  let qs := (List.replicate k₁ true ++ List.replicate k₂ false) ++ List.replicate k₃ true
  change evalQBF qs (mapFormulaVars (Fin.cast hql.symm) F) = true ↔ _
  rw [evalQBF_eq_evalQBFPred]
  have hmap : evalQBFPred qs (fun x => (mapFormulaVars (Fin.cast hql.symm) F).eval x) =
      evalQBFPred qs (fun x => F.eval (fun i => x (Fin.cast hql.symm i))) := by
    refine evalQBFPred_congr (qs := qs) fun x => ?_
    rw [eval_mapFormulaVars]
  rw [hmap]
  have h12_3 : qs.length = (List.replicate k₁ true ++ List.replicate k₂ false).length +
      (List.replicate k₃ true).length := List.length_append
  let P₁ : (Fin ((List.replicate k₁ true ++ List.replicate k₂ false).length +
      (List.replicate k₃ true).length) → Bool) → Bool :=
    fun u => F.eval (fun i => u (i.cast (by simp only [List.length_append, List.length_replicate])))
  have hcast1 : evalQBFPred qs (fun x => F.eval (fun i => x (Fin.cast hql.symm i))) =
      evalQBFPred ((List.replicate k₁ true ++ List.replicate k₂ false) ++ List.replicate k₃ true)
        (fun x => P₁ (fun j => x (j.cast h12_3.symm))) := by
    refine evalQBFPred_congr (qs := qs) fun x => ?_
    rfl
  rw [hcast1, evalQBFPred_append (List.replicate k₁ true ++ List.replicate k₂ false) (List.replicate k₃ true) P₁]
  dsimp only [P₁]
  have h1_2 : (List.replicate k₁ true ++ List.replicate k₂ false).length =
      (List.replicate k₁ true).length + (List.replicate k₂ false).length := List.length_append
  let P₂ : (Fin ((List.replicate k₁ true).length + (List.replicate k₂ false).length) → Bool) → Bool :=
    fun v => evalQBFPred (List.replicate k₃ true) (fun γ =>
      F.eval (fun i => combAssign v (fun k => γ (k.cast (List.length_replicate (n := k₃) (a := true)).symm))
        (i.cast (by simp only [List.length_replicate]))))
  have hcast2 : evalQBFPred (List.replicate k₁ true ++ List.replicate k₂ false)
      (fun u => evalQBFPred (List.replicate k₃ true) (fun γ =>
        F.eval (fun i => combAssign u γ (i.cast (by simp only [List.length_append, List.length_replicate]))))) =
      evalQBFPred (List.replicate k₁ true ++ List.replicate k₂ false)
        (fun u => P₂ (fun j => u (j.cast h1_2.symm))) := by
    refine evalQBFPred_congr (qs := List.replicate k₁ true ++ List.replicate k₂ false) fun u => ?_
    refine evalQBFPred_congr (qs := List.replicate k₃ true) fun γ => ?_
    congr 1
    funext ⟨iv, hiv⟩
    simp only [combAssign, Fin.cast]
    have hlen_eq : (List.replicate k₁ true ++ List.replicate k₂ false).length =
        (List.replicate k₁ true).length + (List.replicate k₂ false).length := List.length_append
    split_ifs with ha hb
    · rfl
    · omega
    · omega
    · simp only [hlen_eq]
  rw [hcast2, evalQBFPred_append (List.replicate k₁ true) (List.replicate k₂ false) P₂]
  dsimp only [P₂]
  let P₃ : (Fin k₁ → Bool) → Bool := fun α₀ =>
    evalQBFPred (List.replicate k₂ false) (fun β => (fun β₀ : Fin k₂ → Bool =>
      evalQBFPred (List.replicate k₃ true) (fun γ =>
        F.eval (combAssign (combAssign α₀ β₀) (fun k => γ (k.cast (List.length_replicate (n := k₃) (a := true)).symm)))))
      (fun j => β (j.cast (List.length_replicate (n := k₂) (a := false)).symm)))
  have hcast3 : evalQBFPred (List.replicate k₁ true)
      (fun α => evalQBFPred (List.replicate k₂ false) (fun β =>
        evalQBFPred (List.replicate k₃ true) (fun γ =>
          F.eval (fun i => combAssign (combAssign α β) (fun k => γ (k.cast (List.length_replicate (n := k₃) (a := true)).symm))
            (i.cast (by simp only [List.length_replicate])))))) =
      evalQBFPred (List.replicate k₁ true)
        (fun α => P₃ (fun j => α (j.cast (List.length_replicate (n := k₁) (a := true)).symm))) := by
    refine evalQBFPred_congr (qs := List.replicate k₁ true) fun α =>
      evalQBFPred_congr (qs := List.replicate k₂ false) fun β =>
      evalQBFPred_congr (qs := List.replicate k₃ true) fun γ => ?_
    congr 1
    funext ⟨iv, hiv⟩
    simp only [combAssign, Fin.cast, List.length_replicate]
  rw [hcast3, evalQBFPred_replicate_true k₁ P₃]
  dsimp only [P₃]
  refine exists_congr fun α => ?_
  let P₄ : (Fin k₂ → Bool) → Bool := fun β₀ =>
    evalQBFPred (List.replicate k₃ true) (fun γ =>
      F.eval (combAssign (combAssign α β₀) (fun k => γ (k.cast (List.length_replicate (n := k₃) (a := true)).symm))))
  change evalQBFPred (List.replicate k₂ false) (fun β => P₄ (fun j => β (j.cast (List.length_replicate (n := k₂) (a := false)).symm))) = true ↔ _
  rw [evalQBFPred_replicate_false k₂ P₄]
  dsimp only [P₄]
  refine forall_congr' fun β => ?_
  exact evalQBFPred_replicate_true k₃ (fun γ => F.eval (combAssign (combAssign α β) γ))

/-- Formula encoding strict lexicographic comparison `u <lex v` over `k` slots starting at `i`. -/
def fLexLtFrom {N : Nat} (u v : Nat → FiniteSearch.Formula N) :
    Nat → Nat → FiniteSearch.Formula N
  | 0, _ => .falsum
  | k + 1, i =>
      fDisj (.conj (.neg (u i)) (v i))
        (.conj (fIff (u i) (v i)) (fLexLtFrom u v k (i + 1)))

def fLexLt {N : Nat} (u v : Nat → FiniteSearch.Formula N) (len : Nat) :
    FiniteSearch.Formula N :=
  fLexLtFrom u v len 0

theorem mass_fLexLtFrom_le {N : Nat} (u v : Nat → FiniteSearch.Formula N)
    (hu : ∀ i, (u i).mass ≤ 2) (hv : ∀ i, (v i).mass ≤ 2) :
    ∀ k i : Nat, (fLexLtFrom u v k i).mass ≤ 30 * k + 1
  | 0, _ => by simp only [fLexLtFrom, FiniteSearch.Formula.mass]; omega
  | k + 1, i => by
      have ih := mass_fLexLtFrom_le u v hu hv k (i + 1)
      have hui := hu i
      have hvi := hv i
      simp only [fLexLtFrom, mass_fDisj, FiniteSearch.Formula.mass, mass_fIff]
      omega

theorem mass_fLexLt_le {N : Nat} (u v : Nat → FiniteSearch.Formula N)
    (hu : ∀ i, (u i).mass ≤ 2) (hv : ∀ i, (v i).mass ≤ 2) (len : Nat) :
    (fLexLt u v len).mass ≤ 30 * len + 1 :=
  mass_fLexLtFrom_le u v hu hv len 0

private theorem list_getD_eq_getElem_bool (T : Word) {i : Nat} (hi : i < T.length) :
    T.getD i false = T[i] := by
  simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem eval_fLexLtFrom {N : Nat} (u v : Nat → FiniteSearch.Formula N)
    (τ : Fin N → Bool) (T₁ T₂ : Word) :
    ∀ k i : Nat, T₁.length = i + k → T₂.length = i + k →
      (∀ j < k, (u (i + j)).eval τ = T₁.getD (i + j) false) →
      (∀ j < k, (v (i + j)).eval τ = T₂.getD (i + j) false) →
      (fLexLtFrom u v k i).eval τ = wordLexLt (T₁.drop i) (T₂.drop i)
  | 0, i, h1, h2, _, _ => by
      have hd1 : T₁.drop i = [] := List.drop_eq_nil_of_le (by omega)
      have hd2 : T₂.drop i = [] := List.drop_eq_nil_of_le (by omega)
      rw [hd1, hd2]
      rfl
  | k + 1, i, h1, h2, hu, hv => by
      have hi1 : i < T₁.length := by omega
      have hi2 : i < T₂.length := by omega
      have hd1 : T₁.drop i = T₁[i] :: T₁.drop (i + 1) := List.drop_eq_getElem_cons hi1
      have hd2 : T₂.drop i = T₂[i] :: T₂.drop (i + 1) := List.drop_eq_getElem_cons hi2
      have hu0 : (u i).eval τ = T₁[i] := by
        have := hu 0 (Nat.succ_pos k)
        rwa [Nat.add_zero, list_getD_eq_getElem_bool T₁ hi1] at this
      have hv0 : (v i).eval τ = T₂[i] := by
        have := hv 0 (Nat.succ_pos k)
        rwa [Nat.add_zero, list_getD_eq_getElem_bool T₂ hi2] at this
      have ih := eval_fLexLtFrom u v τ T₁ T₂ k (i + 1) (by omega) (by omega)
        (fun j hj => by
          have := hu (j + 1) (Nat.succ_lt_succ hj)
          rwa [← Nat.add_assoc i j 1, Nat.add_right_comm i j 1] at this)
        (fun j hj => by
          have := hv (j + 1) (Nat.succ_lt_succ hj)
          rwa [← Nat.add_assoc i j 1, Nat.add_right_comm i j 1] at this)
      simp only [fLexLtFrom, eval_fDisj, FiniteSearch.Formula.eval, eval_fIff, hu0, hv0, ih]
      rw [hd1, hd2]
      cases T₁[i] <;> cases T₂[i] <;> simp [wordLexLt]

/-- Convert a Boolean function `α : Fin k → Bool` to a length-`k` word. -/
def finFunToWord (k : Nat) (α : Fin k → Bool) : Word :=
  (List.range k).map fun i => if h : i < k then α ⟨i, h⟩ else false

theorem finFunToWord_length (k : Nat) (α : Fin k → Bool) :
    (finFunToWord k α).length = k := by
  simp only [finFunToWord, List.length_map, List.length_range]

theorem finFunToWord_getD (k : Nat) (α : Fin k → Bool) {i : Nat} (hi : i < k) :
    (finFunToWord k α).getD i false = α ⟨i, hi⟩ := by
  have hi_len : i < (finFunToWord k α).length := by rw [finFunToWord_length]; exact hi
  rw [list_getD_eq_getElem_bool _ hi_len]
  simp only [finFunToWord, List.getElem_map, List.getElem_range, hi, ↓reduceDIte]

theorem wordToFinFun_finFunToWord (m : Nat) (α : Fin (synthTcnt m) → Bool) :
    wordToFinFun m (finFunToWord (synthTcnt m) α) = α := by
  funext i
  exact finFunToWord_getD (synthTcnt m) α i.isLt

theorem finFunToWord_wordToFinFun (m : Nat) {T : Word} (hT : T.length = 2 ^ m) :
    finFunToWord (2 ^ m) (wordToFinFun m T) = T := by
  have hlen : (finFunToWord (2 ^ m) (wordToFinFun m T)).length = T.length :=
    (finFunToWord_length _ _).trans hT.symm
  refine List.ext_getElem hlen fun i hi1 hi2 => ?_
  have hi_len : i < 2 ^ m := hT ▸ hi2
  rw [← list_getD_eq_getElem_bool (finFunToWord (2 ^ m) (wordToFinFun m T)) hi1,
      finFunToWord_getD (2 ^ m) (wordToFinFun m T) hi_len,
      ← list_getD_eq_getElem_bool T hi2]
  rfl

private theorem evalTable_eq_wordToFinFun {m : Nat} {T : Word} {z : Word} (hz : z.length = m) :
    evalTable m T z = wordToFinFun m T ⟨wordIndex m z, wordIndex_lt hz⟩ := by
  simp only [evalTable, hz, ↓reduceIte, OracleCircuit.lookup, wordToFinFun, List.getD]

/-- Variable embedding for `¬ (T ∈ coveredTables m S)` inside `kannanMatrix`. -/
def kannanNotTMap (m S : Nat) :
    Fin (synthVarCount m S) → Fin (2 ^ m + synthVarCount m S + synthWitnessCnt m S)
  | ⟨i, hi⟩ =>
      if h : i < 2 ^ m then ⟨i, by omega⟩
      else ⟨2 ^ m + 2 ^ m + (i - 2 ^ m), by
        have hvc : synthVarCount m S = 2 ^ m + synthWitnessCnt m S := rfl
        omega⟩

/-- Variable embedding for `T' ∈ coveredTables m S` inside `kannanMatrix`. -/
def kannanCovT'Map (m S : Nat) :
    Fin (synthVarCount m S) → Fin (2 ^ m + synthVarCount m S + synthWitnessCnt m S)
  | ⟨i, hi⟩ =>
      if h : i < 2 ^ m then ⟨2 ^ m + i, by
        have hvc : synthVarCount m S = 2 ^ m + synthWitnessCnt m S := rfl
        omega⟩
      else ⟨2 ^ m + synthVarCount m S + (i - 2 ^ m), by
        have hvc : synthVarCount m S = 2 ^ m + synthWitnessCnt m S := rfl
        omega⟩

/-- Quantifier-free `Σ_3^p` matrix deciding `(firstHardTable m S)[idx₀] = true`. -/
def kannanMatrix (m S idx₀ : Nat) :
    FiniteSearch.Formula (2 ^ m + synthVarCount m S + synthWitnessCnt m S) :=
  let N := 2 ^ m + synthVarCount m S + synthWitnessCnt m S
  let bitCheck := fVarSafe N idx₀
  let notTCov := .neg (mapFormulaVars (kannanNotTMap m S) (varTableSynthFormula m S))
  let lexPred := fLexLt (fun i => fVarSafe N (2 ^ m + i)) (fun i => fVarSafe N i) (2 ^ m)
  let covT' := mapFormulaVars (kannanCovT'Map m S) (varTableSynthFormula m S)
  fAndList [bitCheck, notTCov, fImpl lexPred covT']

/-- Canonical `QBF` instance encoding `evalTable m (firstHardTable m S) z`. -/
def kannanQBF (m S : Nat) (z : Word) : Σ qs : List Bool, FiniteSearch.Formula qs.length :=
  if hz : z.length = m then
    ⟨(List.replicate (2 ^ m) true ++ List.replicate (synthVarCount m S) false) ++
      List.replicate (synthWitnessCnt m S) true,
      mapFormulaVars (Fin.cast (by simp only [List.length_append, List.length_replicate]))
        (kannanMatrix m S (wordIndex m z))⟩
  else ⟨[], .falsum⟩

private theorem kannanQBF_pos {m S : Nat} {z : Word} (hz : z.length = m) :
    kannanQBF m S z =
      ⟨(List.replicate (2 ^ m) true ++ List.replicate (synthVarCount m S) false) ++
        List.replicate (synthWitnessCnt m S) true,
        mapFormulaVars (Fin.cast (by simp only [List.length_append, List.length_replicate]))
          (kannanMatrix m S (wordIndex m z))⟩ := by
  dsimp only [kannanQBF]
  split_ifs
  rfl

private theorem kannanQBF_neg {m S : Nat} {z : Word} (hz : z.length ≠ m) :
    kannanQBF m S z = ⟨[], .falsum⟩ := by
  dsimp only [kannanQBF]
  split_ifs with h
  · exact absurd h hz
  · rfl

private theorem evalQBF_pair_congr {a b : Σ qs : List Bool, FiniteSearch.Formula qs.length}
    (h : a = b) : evalQBF a.1 a.2 = evalQBF b.1 b.2 := by
  subst h
  rfl

private theorem kannanMatrix_notT_assign (m S : Nat)
    (α : Fin (2 ^ m) → Bool) (β : Fin (synthVarCount m S) → Bool)
    (γ : Fin (synthWitnessCnt m S) → Bool) :
    (fun i : Fin (synthVarCount m S) =>
      combAssign (combAssign α β) γ (kannanNotTMap m S i)) =
    combAssign α (fun j : Fin (synthWitnessCnt m S) =>
      β ⟨2 ^ m + j.1, by have : synthVarCount m S = 2 ^ m + synthWitnessCnt m S := rfl; omega⟩) := by
  funext ⟨i, hi⟩
  dsimp only [kannanNotTMap]
  by_cases hm : i < 2 ^ m
  · simp only [hm, ↓reduceDIte, combAssign]
    have hlt12 : i < 2 ^ m + synthVarCount m S := by omega
    simp only [hlt12, ↓reduceDIte]
  · have hvc : synthVarCount m S = 2 ^ m + synthWitnessCnt m S := rfl
    have hm_tcnt : ¬ (i < synthTcnt m) := hm
    have hlt12 : 2 ^ m + 2 ^ m + (i - 2 ^ m) < 2 ^ m + synthVarCount m S := by omega
    have hnot1 : ¬ (2 ^ m + 2 ^ m + (i - 2 ^ m) < 2 ^ m) := by omega
    simp only [hm, ↓reduceDIte, combAssign, hlt12, hnot1]
    congr 1
    exact Fin.ext (by dsimp only [synthTcnt]; omega)

private theorem kannanMatrix_covT'_assign (m S : Nat)
    (α : Fin (2 ^ m) → Bool) (β : Fin (synthVarCount m S) → Bool)
    (γ : Fin (synthWitnessCnt m S) → Bool) :
    (fun i : Fin (synthVarCount m S) =>
      combAssign (combAssign α β) γ (kannanCovT'Map m S i)) =
    combAssign (fun j : Fin (synthTcnt m) =>
      β ⟨j.1, by have : synthVarCount m S = 2 ^ m + synthWitnessCnt m S := rfl; have : synthTcnt m = 2 ^ m := rfl; omega⟩) γ := by
  funext ⟨i, hi⟩
  dsimp only [kannanCovT'Map]
  by_cases hm : i < 2 ^ m
  · have hvc : synthVarCount m S = 2 ^ m + synthWitnessCnt m S := rfl
    have hm_tcnt : i < synthTcnt m := hm
    have hlt12 : 2 ^ m + i < 2 ^ m + synthVarCount m S := by omega
    have hnot1 : ¬ (2 ^ m + i < 2 ^ m) := by omega
    simp only [hm, hm_tcnt, ↓reduceDIte, combAssign, hlt12, hnot1]
    congr 1
    exact Fin.ext (by dsimp only [synthTcnt]; omega)
  · have hvc : synthVarCount m S = 2 ^ m + synthWitnessCnt m S := rfl
    have hm_tcnt : ¬ (i < synthTcnt m) := hm
    have hnot12 : ¬ (2 ^ m + synthVarCount m S + (i - 2 ^ m) < 2 ^ m + synthVarCount m S) := by omega
    simp only [hm, hm_tcnt, ↓reduceDIte, combAssign, hnot12]
    congr 1
    exact Fin.ext (by dsimp only [synthTcnt]; omega)

private theorem eval_fAndList_3 {V : Nat} (a b c : FiniteSearch.Formula V) (τ : Fin V → Bool) :
    (fAndList [a, b, c]).eval τ = true ↔ a.eval τ = true ∧ b.eval τ = true ∧ c.eval τ = true := by
  rw [eval_fAndList]
  constructor
  · intro h
    exact ⟨h a (by simp), h b (by simp), h c (by simp)⟩
  · rintro ⟨ha, hb, hc⟩ f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> assumption

private theorem mass_fAndList_3 {V : Nat} (a b c : FiniteSearch.Formula V) :
    (fAndList [a, b, c]).mass = a.mass + b.mass + c.mass + 5 := by
  dsimp only [fAndList, fTrue, FiniteSearch.Formula.mass]
  omega

/-- **Exact `kannanQBF` Reduction Correctness (zero `LEM`):**
Whenever `S + 1 ≤ 2 ^ m`, evaluating `kannanQBF m S z` returns `evalTable m (firstHardTable m S) z`. -/
theorem evalQBF_kannanQBF_eq {m S : Nat} (hS : S + 1 ≤ 2 ^ m) (z : Word) :
    evalQBF (kannanQBF m S z).1 (kannanQBF m S z).2 = evalTable m (firstHardTable m S) z := by
  by_cases hz : z.length = m
  · rw [evalQBF_pair_congr (kannanQBF_pos hz)]
    dsimp only
    apply Bool.eq_iff_iff.mpr
    rw [evalQBF_sigma3_iff (2 ^ m) (synthVarCount m S) (synthWitnessCnt m S)
      (kannanMatrix m S (wordIndex m z))]
    have hidx : wordIndex m z < 2 ^ m := wordIndex_lt hz
    have hN : wordIndex m z < 2 ^ m + synthVarCount m S + synthWitnessCnt m S := by omega
    let τFun : (Fin (2 ^ m) → Bool) → (Fin (synthVarCount m S) → Bool) →
        (Fin (synthWitnessCnt m S) → Bool) →
        Fin (2 ^ m + synthVarCount m S + synthWitnessCnt m S) → Bool :=
      fun α β γ => combAssign (combAssign α β) γ
    let T_of : (Fin (2 ^ m) → Bool) → Word := finFunToWord (2 ^ m)
    let T'_fun : (Fin (synthVarCount m S) → Bool) → Fin (synthTcnt m) → Bool := fun β j =>
      β ⟨j.1, by have : synthVarCount m S = 2 ^ m + synthWitnessCnt m S := rfl; have : synthTcnt m = 2 ^ m := rfl; omega⟩
    let T'_of : (Fin (synthVarCount m S) → Bool) → Word := fun β =>
      finFunToWord (2 ^ m) (T'_fun β)
    let W_of : (Fin (synthVarCount m S) → Bool) → Fin (synthWitnessCnt m S) → Bool := fun β j =>
      β ⟨2 ^ m + j.1, by have : synthVarCount m S = 2 ^ m + synthWitnessCnt m S := rfl; omega⟩
    have hcell : ∀ α β γ,
        (kannanMatrix m S (wordIndex m z)).eval (τFun α β γ) = true ↔
          α ⟨wordIndex m z, hidx⟩ = true ∧
          (varTableSynthFormula m S).eval (combAssign α (W_of β)) = false ∧
          (wordLexLt (T'_of β) (T_of α) = true →
            (varTableSynthFormula m S).eval (combAssign (T'_fun β) γ) = true) := by
      intro α β γ
      dsimp only [kannanMatrix]
      rw [eval_fAndList_3]
      have hbit : (fVarSafe (2 ^ m + synthVarCount m S + synthWitnessCnt m S) (wordIndex m z)).eval
          (τFun α β γ) = α ⟨wordIndex m z, hidx⟩ := by
        rw [eval_fVarSafe hN]
        dsimp only [τFun]
        have hlt12 : wordIndex m z < 2 ^ m + synthVarCount m S := by omega
        simp only [combAssign, hlt12, hidx, ↓reduceDIte]
      have hnotT : (FiniteSearch.Formula.neg
            (mapFormulaVars (kannanNotTMap m S) (varTableSynthFormula m S))).eval (τFun α β γ) = true ↔
          (varTableSynthFormula m S).eval (combAssign α (W_of β)) = false := by
        simp only [FiniteSearch.Formula.eval, eval_mapFormulaVars, Bool.not_eq_true']
        rw [kannanMatrix_notT_assign m S α β γ]
        rfl
      have hlex_eval : (fLexLt
            (fun i => fVarSafe (2 ^ m + synthVarCount m S + synthWitnessCnt m S) (2 ^ m + i))
            (fun i => fVarSafe (2 ^ m + synthVarCount m S + synthWitnessCnt m S) i)
            (2 ^ m)).eval (τFun α β γ) = wordLexLt (T'_of β) (T_of α) := by
        have hu : ∀ j < 2 ^ m,
            (fVarSafe (2 ^ m + synthVarCount m S + synthWitnessCnt m S) (2 ^ m + (0 + j))).eval
              (τFun α β γ) = (T'_of β).getD (0 + j) false := by
          intro j hj
          have hjN : 2 ^ m + j < 2 ^ m + synthVarCount m S + synthWitnessCnt m S := by
            have : synthVarCount m S = 2 ^ m + synthWitnessCnt m S := rfl; omega
          rw [Nat.zero_add, eval_fVarSafe hjN, finFunToWord_getD (2 ^ m) (T'_fun β) hj]
          dsimp only [τFun, combAssign, T'_fun]
          have hvc : synthVarCount m S = 2 ^ m + synthWitnessCnt m S := rfl
          have hlt12 : 2 ^ m + j < 2 ^ m + synthVarCount m S := by omega
          have hnot1 : ¬ (2 ^ m + j < 2 ^ m) := by omega
          simp only [hlt12, hnot1, ↓reduceDIte]
          congr 1
          exact Fin.ext (by dsimp only; omega)
        have hv : ∀ j < 2 ^ m,
            (fVarSafe (2 ^ m + synthVarCount m S + synthWitnessCnt m S) (0 + j)).eval
              (τFun α β γ) = (T_of α).getD (0 + j) false := by
          intro j hj
          have hjN : j < 2 ^ m + synthVarCount m S + synthWitnessCnt m S := by omega
          rw [Nat.zero_add, eval_fVarSafe hjN, finFunToWord_getD (2 ^ m) α hj]
          dsimp only [τFun, combAssign]
          have hlt12 : j < 2 ^ m + synthVarCount m S := by omega
          simp only [hlt12, hj, ↓reduceDIte]
        have hlex := eval_fLexLtFrom
          (fun i => fVarSafe (2 ^ m + synthVarCount m S + synthWitnessCnt m S) (2 ^ m + i))
          (fun i => fVarSafe (2 ^ m + synthVarCount m S + synthWitnessCnt m S) i)
          (τFun α β γ) (T'_of β) (T_of α) (2 ^ m) 0
          (by dsimp only [T'_of]; exact (finFunToWord_length (synthTcnt m) (T'_fun β)).trans (Nat.zero_add (2 ^ m)).symm)
          (by dsimp only [T_of]; rw [finFunToWord_length, Nat.zero_add])
          hu hv
        simpa only [fLexLt, List.drop_zero] using hlex
      have hcovT' : (mapFormulaVars (kannanCovT'Map m S) (varTableSynthFormula m S)).eval
            (τFun α β γ) =
          (varTableSynthFormula m S).eval (combAssign (T'_fun β) γ) := by
        rw [eval_mapFormulaVars, kannanMatrix_covT'_assign m S α β γ]
      have himpl : (fImpl (fLexLt
            (fun i => fVarSafe (2 ^ m + synthVarCount m S + synthWitnessCnt m S) (2 ^ m + i))
            (fun i => fVarSafe (2 ^ m + synthVarCount m S + synthWitnessCnt m S) i)
            (2 ^ m))
            (mapFormulaVars (kannanCovT'Map m S) (varTableSynthFormula m S))).eval
            (τFun α β γ) = true ↔
          (wordLexLt (T'_of β) (T_of α) = true →
            (varTableSynthFormula m S).eval (combAssign (T'_fun β) γ) = true) := by
        rw [eval_fImpl, hlex_eval, hcovT']
        cases wordLexLt (T'_of β) (T_of α) <;> simp
      rw [hbit, hnotT, himpl]
    constructor
    · rintro ⟨α, hβ⟩
      let T := T_of α
      have hT_len : T.length = 2 ^ m := finFunToWord_length _ _
      have hwf : wordToFinFun m T = α := wordToFinFun_finFunToWord m α
      have hbit0 : α ⟨wordIndex m z, hidx⟩ = true := by
        obtain ⟨γ₀, h0⟩ := hβ (fun _ => false)
        exact ((hcell α (fun _ => false) γ₀).mp h0).1
      have huncov : ∀ xs : Word, xs.length ≤ S → computesTableBool m xs T = false := by
        intro xs hxs
        refine Bool.eq_false_iff.mpr fun htrue => ?_
        have hmem : T ∈ coveredTables m S := (mem_coveredTables_iff_computesTableBool m S T).mpr ⟨xs, hxs, htrue⟩
        obtain ⟨w, hw⟩ := (satisfiable_varTableSynthFormula_iff hT_len).mpr hmem
        rw [hwf] at hw
        let β₁ : Fin (synthVarCount m S) → Bool := combAssign α w
        have hW1 : W_of β₁ = w := by
          funext j
          exact combAssign_right α w j.isLt
        obtain ⟨γ₁, h1⟩ := hβ β₁
        have hfalse := ((hcell α β₁ γ₁).mp h1).2.1
        rw [hW1, hw] at hfalse
        exact Bool.noConfusion hfalse
      have hmin : ∀ T' : Word, T'.length = 2 ^ m → wordLexLt T' T = true →
          ∃ xs' : Word, xs'.length ≤ S ∧ computesTableBool m xs' T' = true := by
        intro T' hT' hlex
        let β₂ : Fin (synthVarCount m S) → Bool := combAssign (wordToFinFun m T') (fun _ => false)
        have hT'fun : T'_fun β₂ = wordToFinFun m T' := by
          funext j
          exact combAssign_left (wordToFinFun m T') (fun _ => false) j.isLt
        have hT'word : T'_of β₂ = T' := by
          dsimp only [T'_of]
          rw [hT'fun]
          exact finFunToWord_wordToFinFun m hT'
        obtain ⟨γ₂, h2⟩ := hβ β₂
        have himp := ((hcell α β₂ γ₂).mp h2).2.2
        rw [hT'word] at himp
        have hsat := himp hlex
        rw [hT'fun] at hsat
        have hcov := (satisfiable_varTableSynthFormula_iff hT').mp ⟨γ₂, hsat⟩
        exact (mem_coveredTables_iff_computesTableBool m S T').mp hcov
      have hTeq : T = firstHardTable m S :=
        (eq_firstHardTable_iff hS T).mpr ⟨hT_len, huncov, hmin⟩
      rw [← hTeq, evalTable_eq_wordToFinFun hz, hwf]
      exact hbit0
    · intro heval
      obtain ⟨hstar_len, hstar_not, pre, suf, hsplit, hpre_cov⟩ := firstHardTable_spec hS
      let α : Fin (2 ^ m) → Bool := wordToFinFun m (firstHardTable m S)
      have hT_eq : T_of α = firstHardTable m S := finFunToWord_wordToFinFun m hstar_len
      refine ⟨α, fun β => ?_⟩
      have hbit0 : α ⟨wordIndex m z, hidx⟩ = true := by
        dsimp only [α]
        change wordToFinFun m (firstHardTable m S) ⟨wordIndex m z, wordIndex_lt hz⟩ = true
        rw [← evalTable_eq_wordToFinFun hz]
        exact heval
      have hnot_cov : (varTableSynthFormula m S).eval (combAssign α (W_of β)) = false := by
        refine Bool.eq_false_iff.mpr fun htrue => ?_
        have hcov : firstHardTable m S ∈ coveredTables m S :=
          (satisfiable_varTableSynthFormula_iff hstar_len).mp ⟨W_of β, htrue⟩
        exact hstar_not hcov
      by_cases hlex : wordLexLt (T'_of β) (T_of α) = true
      · rw [hT_eq] at hlex
        have hmem_pre : T'_of β ∈ pre :=
          (mem_prefix_wordsOfLen_iff_wordLexLt hsplit (finFunToWord_length _ _)).mpr hlex
        have hcov' : T'_of β ∈ coveredTables m S := hpre_cov _ hmem_pre
        obtain ⟨γ, hγ⟩ := (satisfiable_varTableSynthFormula_iff (finFunToWord_length (synthTcnt m) (T'_fun β))).mpr hcov'
        rw [wordToFinFun_finFunToWord m (T'_fun β)] at hγ
        refine ⟨γ, (hcell α β γ).mpr ⟨hbit0, hnot_cov, fun _ => hγ⟩⟩
      · refine ⟨fun _ => false, (hcell α β (fun _ => false)).mpr ⟨hbit0, hnot_cov, fun h => absurd h hlex⟩⟩
  · rw [evalQBF_pair_congr (kannanQBF_neg hz)]
    simp only [evalQBF, FiniteSearch.Formula.eval, evalTable, hz, ↓reduceIte]

private theorem two_mul_add_one_le_pow (m : Nat) : m ≤ 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
      have hp : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      rw [Nat.pow_succ]
      omega

theorem synthWitnessCnt_prefixVarCount_le (S : Nat) :
    let m := prefixVarCount S
    synthWitnessCnt m S ≤ 210 * (S + 1) ^ 2 := by
  intro m
  have hspec := prefixVarCount_spec S
  have h2m : 2 ^ m ≤ 2 * S + 1 := hspec.2.1
  have hm_le : m ≤ 2 * S + 1 := le_trans (two_mul_add_one_le_pow m) h2m
  have hB_le : synthB S ≤ 4 * S + 32 := bitLen_le_self (4 * S + 32)
  have hstride : synthStride m S ≤ 210 * (S + 1) := by
    simp only [synthStride, synthW1, synthW2, synthTcnt, synthGmax]
    omega
  dsimp only [synthWitnessCnt]
  split_ifs
  · have hG : synthGmax S ≤ S + 1 := by simp only [synthGmax]; omega
    calc
      synthGmax S * synthStride m S ≤ (S + 1) * (210 * (S + 1)) := Nat.mul_le_mul hG hstride
      _ = 210 * ((S + 1) * (S + 1)) := Nat.mul_left_comm _ _ _
      _ = 210 * (S + 1) ^ 2 := by rw [← Nat.pow_two]
  · exact Nat.zero_le _

theorem kannanQBF_length_le (S : Nat) (z : Word) :
    (kannanQBF (prefixVarCount S) S z).1.length ≤ 430 * (S + 1) ^ 2 := by
  by_cases hz : z.length = prefixVarCount S
  · rw [kannanQBF_pos hz]
    simp only [List.length_append, List.length_replicate, synthVarCount, synthTcnt]
    have h2m : 2 ^ prefixVarCount S ≤ 2 * S + 1 := (prefixVarCount_spec S).2.1
    have hw : synthWitnessCnt (prefixVarCount S) S ≤ 210 * (S + 1) ^ 2 :=
      synthWitnessCnt_prefixVarCount_le S
    have h1 : 1 ≤ (S + 1) ^ 2 := Nat.one_le_pow 2 (S + 1) (by omega)
    have hsp : 2 * S + 1 ≤ 2 * (S + 1) ^ 2 := by
      have hsq : S + 1 ≤ (S + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self _
      omega
    omega
  · rw [kannanQBF_neg hz]
    exact Nat.zero_le _

theorem kannanQBF_mass_le (S : Nat) (z : Word) :
    (kannanQBF (prefixVarCount S) S z).2.mass ≤ 200000 * (S + 1) ^ 3 := by
  by_cases hz : z.length = prefixVarCount S
  · rw [kannanQBF_pos hz]
    dsimp only
    rw [mass_mapFormulaVars]
    dsimp only [kannanMatrix]
    rw [mass_fAndList_3]
    simp only [FiniteSearch.Formula.mass, mass_fImpl, mass_mapFormulaVars]
    have h2m : 2 ^ prefixVarCount S ≤ 2 * S + 1 := (prefixVarCount_spec S).2.1
    have hvm : (varTableSynthFormula (prefixVarCount S) S).mass ≤ 90000 * (S + 1) ^ 3 := by
      have hm := varTableSynthFormula_mass_le (prefixVarCount S) S
      have hm1 : 2 ^ prefixVarCount S + S + 1 ≤ 3 * (S + 1) := by omega
      have hm2 : 30000 * (2 ^ prefixVarCount S + S + 1) * (S + 1) ^ 2 ≤
          30000 * (3 * (S + 1)) * (S + 1) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 30000 hm1)
      calc
        (varTableSynthFormula (prefixVarCount S) S).mass
          ≤ 30000 * (3 * (S + 1)) * (S + 1) ^ 2 := le_trans hm hm2
        _ = 90000 * ((S + 1) ^ 2 * (S + 1)) := by
            rw [← Nat.mul_assoc 30000 3 (S + 1), Nat.mul_assoc 90000, Nat.mul_comm (S + 1)]
        _ = 90000 * (S + 1) ^ 3 := by rw [← Nat.pow_succ]
    have hlex : (fLexLt
          (fun i => fVarSafe (2 ^ prefixVarCount S + synthVarCount (prefixVarCount S) S +
              synthWitnessCnt (prefixVarCount S) S) (2 ^ prefixVarCount S + i))
          (fun i => fVarSafe (2 ^ prefixVarCount S + synthVarCount (prefixVarCount S) S +
              synthWitnessCnt (prefixVarCount S) S) i) (2 ^ prefixVarCount S)).mass ≤
        30 * (2 ^ prefixVarCount S) + 1 :=
      mass_fLexLt_le _ _ (fun _ => mass_fVarSafe_le _ _) (fun _ => mass_fVarSafe_le _ _)
        (2 ^ prefixVarCount S)
    have hbit : (fVarSafe (2 ^ prefixVarCount S + synthVarCount (prefixVarCount S) S +
        synthWitnessCnt (prefixVarCount S) S) (wordIndex (prefixVarCount S) z)).mass ≤ 2 :=
      mass_fVarSafe_le _ _
    have hS3 : S + 1 ≤ (S + 1) ^ 3 := by
      calc S + 1 = 1 * (S + 1) := (Nat.one_mul _).symm
        _ ≤ (S + 1) ^ 2 * (S + 1) := Nat.mul_le_mul_right _ (Nat.one_le_pow 2 (S + 1) (by omega))
        _ = (S + 1) ^ 3 := (Nat.pow_succ (S + 1) 2).symm
    omega
  · rw [kannanQBF_neg hz]
    simp only [FiniteSearch.Formula.mass]
    have h1 : 1 ≤ (S + 1) ^ 3 := Nat.one_le_pow 3 (S + 1) (by omega)
    omega

theorem encodeQBF_kannanQBF_length_le (S : Nat) (z : Word) :
    (encodeQBF (kannanQBF (prefixVarCount S) S z).1 (kannanQBF (prefixVarCount S) S z).2).length ≤
      10 ^ 8 * (S + 1) ^ 5 := by
  have hlen : (kannanQBF (prefixVarCount S) S z).1.length ≤ 430 * (S + 1) ^ 2 :=
    kannanQBF_length_le S z
  have hmass : (kannanQBF (prefixVarCount S) S z).2.mass ≤ 200000 * (S + 1) ^ 3 :=
    kannanQBF_mass_le S z
  have hbody : (SATCertificate.encodeBody (kannanQBF (prefixVarCount S) S z).2).length ≤
      ((kannanQBF (prefixVarCount S) S z).1.length + 3) *
        (kannanQBF (prefixVarCount S) S z).2.mass :=
    encodeBody_length_le_mass_mul _
  have h1_2 : 1 ≤ (S + 1) ^ 2 := Nat.one_le_pow 2 (S + 1) (by omega)
  have h2_5 : (S + 1) ^ 2 ≤ (S + 1) ^ 5 :=
    Nat.pow_le_pow_right (Nat.succ_pos S) (by decide)
  have hmul : ((kannanQBF (prefixVarCount S) S z).1.length + 3) *
        (kannanQBF (prefixVarCount S) S z).2.mass ≤
      433 * (S + 1) ^ 2 * (200000 * (S + 1) ^ 3) :=
    Nat.mul_le_mul (by omega) hmass
  have hmul' : 433 * (S + 1) ^ 2 * (200000 * (S + 1) ^ 3) = 86600000 * (S + 1) ^ 5 := by
    calc
      433 * (S + 1) ^ 2 * (200000 * (S + 1) ^ 3)
        = (433 * 200000) * ((S + 1) ^ 2 * (S + 1) ^ 3) := by
            rw [Nat.mul_assoc 433, Nat.mul_left_comm ((S + 1) ^ 2) 200000, ← Nat.mul_assoc]
      _ = 86600000 * (S + 1) ^ 5 := by rw [← Nat.pow_add]
  simp only [encodeQBF, List.length_append, SATCertificate.unary_length]
  have hp : (10 ^ 8 : Nat) = 100000000 := by decide
  omega

theorem shamirWordBits_le_poly (qs : List Bool) (f : FiniteSearch.Formula qs.length) :
    shamirWordBits f ≤ 11 + 9 * ((encodeQBF qs f).length + 1) := by
  let L := (encodeQBF qs f).length
  have hqs_lt : qs.length + 1 ≤ L := by
    simp only [L, encodeQBF, List.length_append, SATCertificate.unary_length]
    have hb := SATCertificate.encodeBody_length_ge_two f
    omega
  have hmass_le : f.mass ≤ L := by
    simp only [L, encodeQBF, List.length_append]
    exact le_trans (formula_mass_le_encodeBody_length f) (Nat.le_add_left _ _)
  let T := (shamirOps qs).length
  let D := max 2 f.mass
  have hT_le : T ≤ L ^ 2 := le_trans (shamirOps_length_le qs) (Nat.pow_le_pow_left hqs_lt 2)
  have hD_le : D ≤ L + 1 := by omega
  let B := 3 * (T * D + 1)
  have hB_le : B ≤ 12 * (L + 1) ^ 3 := by
    have h1 : T * D ≤ L ^ 2 * (L + 1) := Nat.mul_le_mul hT_le hD_le
    have h2 : L ^ 2 * (L + 1) ≤ (L + 1) ^ 2 * (L + 1) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ L) 2)
    have h3 : (L + 1) ^ 2 * (L + 1) = (L + 1) ^ 3 := (Nat.pow_succ (L + 1) 2).symm
    have h4 : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have hTD : T * D ≤ (L + 1) ^ 3 := h3 ▸ le_trans h1 h2
    calc
      B = 3 * (T * D + 1) := rfl
      _ ≤ 3 * ((L + 1) ^ 3 + (L + 1) ^ 3) := Nat.mul_le_mul_left 3 (Nat.add_le_add hTD h4)
      _ ≤ 12 * (L + 1) ^ 3 := by omega
  have hw_pow : 2 ^ shamirWordBits f ≤ max 4 (B ^ 3) := serretExpFor_ub B
  have hL2 : L + 1 ≤ 2 ^ (L + 1) := succ_le_two_pow_local L
  have hB3_le : B ^ 3 ≤ 2 ^ (11 + 9 * (L + 1)) := by
    calc
      B ^ 3 ≤ (12 * (L + 1) ^ 3) ^ 3 := Nat.pow_le_pow_left hB_le 3
      _ = 12 ^ 3 * ((L + 1) ^ 3) ^ 3 := by rw [Nat.mul_pow]
      _ = 1728 * (L + 1) ^ 9 := by
        rw [← Nat.pow_mul, show (12 ^ 3 : Nat) = 1728 by decide, show 3 * 3 = 9 by decide]
      _ ≤ 2 ^ 11 * (2 ^ (L + 1)) ^ 9 :=
        Nat.mul_le_mul (by decide : 1728 ≤ 2 ^ 11) (Nat.pow_le_pow_left hL2 9)
      _ = 2 ^ 11 * 2 ^ (9 * (L + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm (L + 1) 9]
      _ = 2 ^ (11 + 9 * (L + 1)) := (Nat.pow_add 2 11 _).symm
  have h4_le : 4 ≤ 2 ^ (11 + 9 * (L + 1)) := by
    calc (4 : Nat) = 2 ^ 2 := rfl
      _ ≤ 2 ^ (11 + 9 * (L + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
  have hw_le_pow : 2 ^ shamirWordBits f ≤ 2 ^ (11 + 9 * (L + 1)) :=
    le_trans hw_pow (max_le h4_le hB3_le)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hw_le_pow

theorem shamirHdrLen_le {qs : List Bool} (f : FiniteSearch.Formula qs.length) :
    shamirHdrLen f ≤ 30 * ((encodeQBF qs f).length + 1) ^ 2 := by
  let L := (encodeQBF qs f).length
  have hL_pos : 3 ≤ L := by
    simp only [L, encodeQBF, List.length_append, SATCertificate.unary_length]
    have hb := SATCertificate.encodeBody_length_ge_two f
    omega
  have hqs_lt : qs.length + 1 ≤ L := by
    simp only [L, encodeQBF, List.length_append, SATCertificate.unary_length]
    have hb := SATCertificate.encodeBody_length_ge_two f
    omega
  have hmass_le : f.mass ≤ L := by
    simp only [L, encodeQBF, List.length_append]
    exact le_trans (formula_mass_le_encodeBody_length f) (Nat.le_add_left _ _)
  have hstep : shamirStepBits qs ≤ L * L := by
    rw [← Nat.pow_two]
    exact le_trans (bitLen_le_self _) (le_trans (shamirOps_length_le qs) (Nat.pow_le_pow_left hqs_lt 2))
  have hw : shamirWordBits f ≤ 11 + 9 * (L + 1) := shamirWordBits_le_poly qs f
  have hmul : qs.length * shamirWordBits f ≤ 9 * (L * L) + 20 * L := by
    calc
      qs.length * shamirWordBits f ≤ L * (11 + 9 * (L + 1)) := Nat.mul_le_mul (by omega) hw
      _ = L * (9 * L + 20) := by rw [show 11 + 9 * (L + 1) = 9 * L + 20 by omega]
      _ = L * (9 * L) + L * 20 := Nat.mul_add L (9 * L) 20
      _ = 9 * (L * L) + 20 * L := by rw [Nat.mul_left_comm L 9 L, Nat.mul_comm L 20]
  have hcoeff : shamirCoeffBits f ≤ L := by
    have := bitLen_le_self (max 2 f.mass)
    dsimp only [shamirCoeffBits]
    omega
  have hbidx : shamirBitIdxBits f ≤ shamirWordBits f := bitLen_le_self _
  have hframe : (frameWord (encodeQBF qs f)).length = 2 * L + 1 := frameWord_length _
  have hrhs : 30 * (L + 1) ^ 2 = 30 * (L * L) + 60 * L + 30 := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  dsimp only [shamirHdrLen]
  rw [hframe, hrhs]
  omega

/-- Canonical polynomial padded `ShamirQuery` length for `kannanQBF (prefixVarCount S) S z`. -/
def qbfPadLen (S : Nat) : Nat :=
  30 * (10 ^ 8 * (S + 1) ^ 5 + 1) ^ 2

theorem qbfPadLen_ge_hdr (S : Nat) (z : Word) :
    shamirHdrLen (kannanQBF (prefixVarCount S) S z).2 ≤ qbfPadLen S := by
  have h1 := shamirHdrLen_le (kannanQBF (prefixVarCount S) S z).2
  have h2 := encodeQBF_kannanQBF_length_le S z
  exact le_trans h1 (Nat.mul_le_mul_left 30 (Nat.pow_le_pow_left (Nat.succ_le_succ h2) 2))

theorem qbfPadLen_le_poly (S : Nat) : qbfPadLen S ≤ 12 * 10 ^ 17 * (S + 1) ^ 10 := by
  have h1 : 1 ≤ (S + 1) ^ 5 := Nat.one_le_pow 5 (S + 1) (by omega)
  have h2 : 10 ^ 8 * (S + 1) ^ 5 + 1 ≤ 2 * 10 ^ 8 * (S + 1) ^ 5 := by omega
  have h3 : (10 ^ 8 * (S + 1) ^ 5 + 1) ^ 2 ≤ (2 * 10 ^ 8 * (S + 1) ^ 5) ^ 2 :=
    Nat.pow_le_pow_left h2 2
  calc
    qbfPadLen S ≤ 30 * (2 * 10 ^ 8 * (S + 1) ^ 5) ^ 2 := Nat.mul_le_mul_left 30 h3
    _ = 30 * ((2 * 10 ^ 8) ^ 2 * ((S + 1) ^ 5) ^ 2) := by rw [Nat.mul_pow]
    _ = 12 * 10 ^ 17 * (S + 1) ^ 10 := by
        rw [← Nat.pow_mul, ← Nat.mul_assoc,
          show 30 * (2 * 10 ^ 8) ^ 2 = 12 * 10 ^ 17 by decide, show 5 * 2 = 10 by decide]

/-- Construct the padded root `tvQBF` query word for `(qs, f)` at padding length `padLen`. -/
def qbfRootQuery (padLen : Nat) (qs : List Bool) (f : FiniteSearch.Formula qs.length) : Word :=
  encodeShamirQuery padLen qs f false 0 (List.replicate qs.length 0) 0 0

theorem qbfRootQuery_valid (qs : List Bool) (f : FiniteSearch.Formula qs.length) :
    (ShamirQuery.mk qs f false 0 (List.replicate qs.length 0) 0 0).Valid := by
  refine ⟨List.length_replicate, fun x hx => ?_, rfl, rfl, rfl, rfl⟩
  rcases List.mem_replicate.mp hx with ⟨_, rfl⟩
  exact Nat.pow_pos (by decide)

theorem qbfRootQuery_length {padLen : Nat} {qs : List Bool}
    {f : FiniteSearch.Formula qs.length} (hpad : shamirHdrLen f ≤ padLen) :
    (qbfRootQuery padLen qs f).length = padLen :=
  encodeShamirQuery_length List.length_replicate hpad

/-- **Root `ShamirQuery` Padding Correctness (zero `LEM`):**
Any `(qs, f)` padded cleanly to `padLen ≥ shamirHdrLen f` preserves `evalQBF qs f` under `tvQBF`. -/
theorem tvQBF_qbfRootQuery_eq {padLen : Nat} {qs : List Bool}
    {f : FiniteSearch.Formula qs.length} (hpad : shamirHdrLen f ≤ padLen) :
    tvQBF (qbfRootQuery padLen qs f) = evalQBF qs f := by
  have hdec : decodeShamirQuery (qbfRootQuery padLen qs f) =
      some ⟨qs, f, false, 0, List.replicate qs.length 0, 0, 0⟩ := by
    dsimp only [qbfRootQuery]
    exact @decodeShamirQuery_encodeShamirQuery padLen
      ⟨qs, f, false, 0, List.replicate qs.length 0, 0, 0⟩ (qbfRootQuery_valid qs f) hpad
  unfold tvQBF
  rw [hdec]
  rfl

end KannanQBFBridge

/-! ## Part 4: Santhanam (`2007`) `MA / 1 ⊄ SIZE(n^k)` & Constructive Window Dichotomy (`Node F10a`) -/

section SanthanamF10a

/-- Fixed polynomial circuit size class `SIZE(n^k)` (`∃ c, ∀ n, HasCircuitOfBitSize L n (c * (n + 1)^k)`). -/
def InFixedPolySize (L : Word → Bool) (k : Nat) : Prop :=
  ∃ c : Nat, ∀ n : Nat, HasCircuitOfBitSize L n (c * (n + 1) ^ k)

/-- Explicit polynomial-time verifier for `SATCertificate.satWord`. -/
def satWordVerifier (x w : Word) : Bool :=
  match SATCertificate.decodeFormula x with
  | none => false
  | some ⟨_, f⟩ => f.eval (fun i => w.getD i.val false)

/-- **`SATCertificate.satWord ∈ InPolyNP` (`[propext, Quot.sound]`):**
Bridges `SATCertificate` directly to `ObliviousSymmetricKannan.InPolyNP`. -/
theorem satWord_inPolyNP : InPolyNP SATCertificate.satWord := by
  refine ⟨satWordVerifier, 1, 1, fun x => ?_⟩
  dsimp only [SATCertificate.satWord, satWordVerifier]
  rcases hdec : SATCertificate.decodeFormula x with _ | ⟨n, f⟩
  · constructor
    · intro h; exact Bool.noConfusion h
    · rintro ⟨w, _, h⟩; exact Bool.noConfusion h
  · dsimp only
    have hn_le : n ≤ x.length := by
      dsimp only [SATCertificate.decodeFormula] at hdec
      rcases hp : SATCertificate.parseUnary x with _ | ⟨n', tail⟩
      · simp [Bind.bind, Option.bind, hp] at hdec
      · simp only [Bind.bind, Option.bind, hp] at hdec
        rcases hb : SATCertificate.decodeBody n' tail.length tail with _ | ⟨f', rest⟩
        · simp [hb] at hdec
        · simp only [hb] at hdec
          split_ifs at hdec
          simp only [Option.some.injEq, Sigma.mk.injEq] at hdec
          rcases hdec with ⟨rfl, _⟩
          have hx := SATCertificate.parseUnary_sound hp
          rw [hx, List.length_append, SATCertificate.unary_length]
          omega
    rw [FiniteSearch.sat_iff_satisfiable]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨finFunToWord n a, ?_, ?_⟩
      · rw [finFunToWord_length, Nat.one_mul, Nat.pow_one]
        exact Nat.le_trans hn_le (Nat.le_succ _)
      · have heq : (fun i : Fin n => (finFunToWord n a).getD i.val false) = a := by
          funext i
          exact finFunToWord_getD n a i.isLt
        rw [heq]
        exact ha
    · rintro ⟨w, _, hw⟩
      exact ⟨fun i => w.getD i.val false, hw⟩

/-- Santhanam padding removal: strips the leading power-of-two marker `2^(bitLen n - 1)`. -/
def santhanamUnpadLen (n : Nat) : Nat :=
  if n = 0 then 0 else n - 2 ^ (bitLen n - 1)

theorem santhanamUnpadLen_le (n : Nat) : santhanamUnpadLen n ≤ n := by
  dsimp only [santhanamUnpadLen]
  split_ifs
  · exact Nat.zero_le n
  · exact Nat.sub_le _ _

theorem santhanamUnpadLen_pad {m t : Nat} (hm : m < 2 ^ t) :
    santhanamUnpadLen (2 ^ t + m) = m := by
  have ht_pos : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
  have hne : 2 ^ t + m ≠ 0 := by omega
  have hlo : 2 ^ t < 2 ^ bitLen (2 ^ t + m) :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_two_pow_bitLen (2 ^ t + m))
  have hlt_bl : t < bitLen (2 ^ t + m) :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlo
  have hup : 2 ^ (bitLen (2 ^ t + m) - 1) < 2 ^ (t + 1) := by
    have h1 := two_pow_bitLen_pred_le (by omega : 0 < 2 ^ t + m)
    rw [Nat.pow_succ, Nat.mul_two]
    omega
  have hlt_up : bitLen (2 ^ t + m) - 1 < t + 1 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hup
  have hbl_eq : bitLen (2 ^ t + m) - 1 = t := by omega
  dsimp only [santhanamUnpadLen]
  simp only [hne, ↓reduceIte, hbl_eq]
  omega

/-- Constructive minimal witness finder below bound `n` (`[propext, Quot.sound]`). -/
def findMinRec (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if P (findMinRec P n) then findMinRec P n else n + 1

theorem findMinRec_spec (P : Nat → Bool) :
    ∀ n : Nat,
      findMinRec P n ≤ n ∧
      ((∃ j ≤ n, P j = true) → P (findMinRec P n) = true) ∧
      (∀ j ≤ n, P j = true → findMinRec P n ≤ j)
  | 0 => by
      dsimp only [findMinRec]
      refine ⟨Nat.le_refl 0, ?_, fun j hj _ => by omega⟩
      rintro ⟨j, hj, hPj⟩
      obtain rfl : j = 0 := by omega
      exact hPj
  | n + 1 => by
      obtain ⟨hle, hex, hmin⟩ := findMinRec_spec P n
      dsimp only [findMinRec]
      cases hp : P (findMinRec P n)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨Nat.le_refl _, ?_, fun j hj hPj => ?_⟩
        · rintro ⟨j, hj, hPj⟩
          rcases Nat.lt_or_eq_of_le hj with hlt | rfl
          · have htr := hex ⟨j, Nat.lt_succ_iff.mp hlt, hPj⟩
            rw [hp] at htr
            exact absurd htr Bool.noConfusion
          · exact hPj
        · rcases Nat.lt_or_eq_of_le hj with hlt | rfl
          · have htr := hex ⟨j, Nat.lt_succ_iff.mp hlt, hPj⟩
            rw [hp] at htr
            exact absurd htr Bool.noConfusion
          · exact Nat.le_refl _
      · simp only [↓reduceIte]
        refine ⟨Nat.le_succ_of_le hle, fun _ => hp, fun j hj hPj => ?_⟩
        rcases Nat.lt_or_eq_of_le hj with hlt | rfl
        · exact hmin j (Nat.lt_succ_iff.mp hlt) hPj
        · exact Nat.le_succ_of_le hle

/-- Exact constructive minimum circuit size of `L` on slice `m`. -/
def minCircuitSize (L : Word → Bool) (m : Nat) : Nat :=
  findMinRec (hasCircuitBool L m) (OracleCircuit.encode (truthTableCircuit L m)).length

theorem minCircuitSize_has (L : Word → Bool) (m : Nat) :
    HasCircuitOfBitSize L m (minCircuitSize L m) := by
  let C := truthTableCircuit L m
  let B := (OracleCircuit.encode C).length
  have hB_has : HasCircuitOfBitSize L m B :=
    ⟨C, Nat.le_refl B, truthTableCircuit_computesSlice L m⟩
  have hB_bool : hasCircuitBool L m B = true :=
    (hasCircuitBool_eq_true_iff L m B).mpr hB_has
  have hspec := (findMinRec_spec (hasCircuitBool L m) B).2.1 ⟨B, Nat.le_refl B, hB_bool⟩
  exact (hasCircuitBool_eq_true_iff L m (minCircuitSize L m)).mp hspec

theorem minCircuitSize_le_of_has {L : Word → Bool} {m S : Nat}
    (h : HasCircuitOfBitSize L m S) : minCircuitSize L m ≤ S := by
  let B := (OracleCircuit.encode (truthTableCircuit L m)).length
  have hleB : minCircuitSize L m ≤ B := (findMinRec_spec (hasCircuitBool L m) B).1
  by_cases hSB : S ≤ B
  · have hbool : hasCircuitBool L m S = true := (hasCircuitBool_eq_true_iff L m S).mpr h
    exact (findMinRec_spec (hasCircuitBool L m) B).2.2 S hSB hbool
  · omega

theorem lt_minCircuitSize_of_not {L : Word → Bool} {m S : Nat}
    (h : ¬ HasCircuitOfBitSize L m S) : S < minCircuitSize L m := by
  by_cases hle : minCircuitSize L m ≤ S
  · obtain ⟨C, hClen, hCs⟩ := minCircuitSize_has L m
    exact absurd ⟨C, le_trans hClen hle, hCs⟩ h
  · omega

/-- Diagonal Kannan slice using `firstHardTable (prefixVarCount ((|y|+1)^(k+1))) ((|y|+1)^(k+1))`. -/
def kannanSlice (k : Nat) (y : Word) : Bool :=
  let S := (y.length + 1) ^ (k + 1)
  let m := prefixVarCount S
  if m ≤ y.length then evalTable m (firstHardTable m S) (y.take m) else false

/-- Single-slice restriction of `kannanSlice k` to length `n₀` (for constructive finite windows). -/
def kannanWindowSlice (k n₀ : Nat) (y : Word) : Bool :=
  if y.length = n₀ then kannanSlice k y else false

private theorem kannanSlice_eq_evalTable_of_le {k n m S : Nat}
    (hS : S = (n + 1) ^ (k + 1)) (hm : m = prefixVarCount S) (hle : m ≤ n)
    {z : Word} (hz : z.length = m) :
    kannanSlice k (z ++ List.replicate (n - m) false) = evalTable m (firstHardTable m S) z := by
  have hlen : (z ++ List.replicate (n - m) false).length = n := by
    simp only [List.length_append, List.length_replicate, hz]
    omega
  have htake : (z ++ List.replicate (n - m) false).take m = z := by
    rw [List.take_left' hz]
  dsimp only [kannanSlice]
  rw [hlen, ← hS, ← hm]
  simp only [hle, ↓reduceIte, htake]

private theorem hasCircuitOfBitSize_kannanSlice_false {k c n : Nat}
    (hle : prefixVarCount ((n + 1) ^ (k + 1)) ≤ n) (hc : c ≤ n + 1) :
    ¬ HasCircuitOfBitSize (kannanSlice k) n (c * (n + 1) ^ k) := by
  rintro ⟨C, hClen, hCwf, hCvc, hCev⟩
  let S := (n + 1) ^ (k + 1)
  let m := prefixVarCount S
  let tail := List.replicate (n - m) false
  let C' := hardwireTail m tail C
  have hS_pos : S + 1 ≤ 2 ^ m := (prefixVarCount_spec S).1
  have hnot_cov : firstHardTable m S ∉ coveredTables m S := (firstHardTable_spec hS_pos).2.1
  have hC'_len : (OracleCircuit.encode C').length ≤ S := by
    calc
      (OracleCircuit.encode C').length ≤ (OracleCircuit.encode C).length :=
        encode_hardwireTail_length_le tail (hCvc ▸ hle)
      _ ≤ c * (n + 1) ^ k := hClen
      _ ≤ (n + 1) * (n + 1) ^ k := Nat.mul_le_mul_right _ hc
      _ = S := by rw [Nat.mul_comm, ← Nat.pow_succ]
  have hC'_ev : ∀ z : Word, z.length = m → evalPure C' z = evalTable m (firstHardTable m S) z := by
    intro z hz
    rw [evalPure_hardwireTail tail C hz]
    have hzt : (z ++ tail).length = n := by
      rw [List.length_append, List.length_replicate, hz]
      exact Nat.add_sub_of_le (by simpa only [S, m] using hle)
    rw [hCev (z ++ tail) hzt]
    exact kannanSlice_eq_evalTable_of_le rfl rfl hle hz
  have hhas : HasCircuitOfBitSize (evalTable m (firstHardTable m S)) m S :=
    ⟨C', hC'_len, hardwireTail_wellFormed hCwf, rfl, hC'_ev⟩
  have hbool : hasCircuitBool (evalTable m (firstHardTable m S)) m S = true :=
    (hasCircuitBool_eq_true_iff _ m S).mpr hhas
  simp only [hasCircuitBool, decide_eq_true_eq] at hbool
  rw [map_evalTable_eq_of_length (firstHardTable_spec hS_pos).1] at hbool
  exact hnot_cov hbool

/-- Uniform coin-count parameters for `santhanamSwitchVerifier` (`O((n+1)^{30(k+1)})` coins). -/
def santhanamCoinConst : Nat := 20 * (12 * 10 ^ 17 * 1024 + 2) ^ 3
def santhanamCoinExp (k : Nat) : Nat := 30 * (k + 1)
def santhanamCoinLen (k n : Nat) : Nat := santhanamCoinConst * (n + 1) ^ (santhanamCoinExp k)

/-- **Uniform Padded-Switch Arthur Verifier (`100%` poly-time, zero advice-oracle leakage):**
- `b = true`: checks `kannanSlice k y` via `kannanQBF` + `shamirSelfCheck` on padded root `ShamirQuery`.
- `b = false`: checks `tvQBF (y.take (santhanamUnpadLen |y|))` via `shamirSelfCheck`. -/
def santhanamSwitchVerifier (k : Nat) (b : Bool) (y u r : Word) : Bool :=
  match OracleCircuit.parse u with
  | none => false
  | some C =>
      let mr := santhanamCoinLen k y.length
      if b then
        let S := (y.length + 1) ^ (k + 1)
        let m := prefixVarCount S
        if m ≤ y.length then
          let q := kannanQBF m S (y.take m)
          let xq := qbfRootQuery (qbfPadLen S) q.1 q.2
          let mr₀ := 20 * (xq.length + 1) ^ 3
          evalPure C xq && shamirSelfCheck xq C (r.drop (mr - mr₀))
        else false
      else
        let q := y.take (santhanamUnpadLen y.length)
        let mr₀ := 20 * (q.length + 1) ^ 3
        evalPure C q && shamirSelfCheck q C (r.drop (mr - mr₀))

def santhanamEasyCheck (k : Nat) (b : Bool) (y u r : Word) : Bool :=
  if b then santhanamSwitchVerifier k true y u r else false

def santhanamWindowCheck (k n₀ : Nat) (b : Bool) (y u r : Word) : Bool :=
  if b && decide (y.length = n₀) then santhanamSwitchVerifier k true y u r else false

theorem qbfPadLen_poly_n (k n : Nat) :
    let S := (n + 1) ^ (k + 1)
    qbfPadLen S + 1 ≤ (12 * 10 ^ 17 * 1024 + 2) * (n + 1) ^ (10 * (k + 1)) := by
  intro S
  have h1 : 1 ≤ S := Nat.one_le_pow (k + 1) (n + 1) (Nat.succ_pos n)
  have hSp1 : S + 1 ≤ 2 * S := by omega
  have hpow10 : (S + 1) ^ 10 ≤ 1024 * (n + 1) ^ (10 * (k + 1)) := by
    calc
      (S + 1) ^ 10 ≤ (2 * S) ^ 10 := Nat.pow_le_pow_left hSp1 10
      _ = 2 ^ 10 * ((n + 1) ^ (k + 1)) ^ 10 := by rw [Nat.mul_pow]
      _ = 1024 * (n + 1) ^ (10 * (k + 1)) := by
          rw [show (2 ^ 10 : Nat) = 1024 by decide, ← Nat.pow_mul, Nat.mul_comm (k + 1) 10]
  have hq : qbfPadLen S ≤ 12 * 10 ^ 17 * 1024 * (n + 1) ^ (10 * (k + 1)) := by
    calc
      qbfPadLen S ≤ 12 * 10 ^ 17 * (S + 1) ^ 10 := qbfPadLen_le_poly S
      _ ≤ 12 * 10 ^ 17 * (1024 * (n + 1) ^ (10 * (k + 1))) := Nat.mul_le_mul_left _ hpow10
      _ = 12 * 10 ^ 17 * 1024 * (n + 1) ^ (10 * (k + 1)) := by rw [← Nat.mul_assoc]
  have hpow1 : 1 ≤ (n + 1) ^ (10 * (k + 1)) := Nat.one_le_pow _ _ (Nat.succ_pos n)
  calc
    qbfPadLen S + 1 ≤ 12 * 10 ^ 17 * 1024 * (n + 1) ^ (10 * (k + 1)) + (n + 1) ^ (10 * (k + 1)) :=
      Nat.add_le_add hq hpow1
    _ ≤ (12 * 10 ^ 17 * 1024 + 2) * (n + 1) ^ (10 * (k + 1)) := by
      rw [Nat.add_mul]
      omega

private theorem shamirCoins_easy_le (k n : Nat) :
    20 * (qbfPadLen ((n + 1) ^ (k + 1)) + 1) ^ 3 ≤ santhanamCoinLen k n := by
  have hq := qbfPadLen_poly_n k n
  dsimp only [santhanamCoinLen, santhanamCoinConst, santhanamCoinExp]
  have h3 : (qbfPadLen ((n + 1) ^ (k + 1)) + 1) ^ 3 ≤
      (12 * 10 ^ 17 * 1024 + 2) ^ 3 * (n + 1) ^ (30 * (k + 1)) := by
    calc
      (qbfPadLen ((n + 1) ^ (k + 1)) + 1) ^ 3
        ≤ ((12 * 10 ^ 17 * 1024 + 2) * (n + 1) ^ (10 * (k + 1))) ^ 3 := Nat.pow_le_pow_left hq 3
      _ = (12 * 10 ^ 17 * 1024 + 2) ^ 3 * ((n + 1) ^ (10 * (k + 1))) ^ 3 := by rw [Nat.mul_pow]
      _ = (12 * 10 ^ 17 * 1024 + 2) ^ 3 * (n + 1) ^ (30 * (k + 1)) := by
          rw [← Nat.pow_mul, Nat.mul_assoc 10 (k + 1) 3, Nat.mul_comm (k + 1) 3, ← Nat.mul_assoc 10 3 (k + 1)]
  calc
    20 * (qbfPadLen ((n + 1) ^ (k + 1)) + 1) ^ 3
      ≤ 20 * ((12 * 10 ^ 17 * 1024 + 2) ^ 3 * (n + 1) ^ (30 * (k + 1))) :=
        Nat.mul_le_mul_left 20 h3
    _ = (20 * (12 * 10 ^ 17 * 1024 + 2) ^ 3) * (n + 1) ^ (30 * (k + 1)) := (Nat.mul_assoc _ _ _).symm

private theorem shamirCoins_unpad_le (k n : Nat) :
    20 * (santhanamUnpadLen n + 1) ^ 3 ≤ santhanamCoinLen k n := by
  have hun : santhanamUnpadLen n + 1 ≤ n + 1 := Nat.succ_le_succ (santhanamUnpadLen_le n)
  have h3 : (santhanamUnpadLen n + 1) ^ 3 ≤ (n + 1) ^ (30 * (k + 1)) := by
    calc
      (santhanamUnpadLen n + 1) ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left hun 3
      _ ≤ (n + 1) ^ (30 * (k + 1)) := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
  have hc : 1 ≤ (12 * 10 ^ 17 * 1024 + 2) ^ 3 := Nat.one_le_pow 3 _ (by decide)
  dsimp only [santhanamCoinLen, santhanamCoinConst, santhanamCoinExp]
  calc
    20 * (santhanamUnpadLen n + 1) ^ 3 ≤ 20 * (1 * (n + 1) ^ (30 * (k + 1))) := by
      rw [Nat.one_mul]; exact Nat.mul_le_mul_left 20 h3
    _ ≤ 20 * ((12 * 10 ^ 17 * 1024 + 2) ^ 3 * (n + 1) ^ (30 * (k + 1))) :=
      Nat.mul_le_mul_left 20 (Nat.mul_le_mul_right _ hc)
    _ = 20 * (12 * 10 ^ 17 * 1024 + 2) ^ 3 * (n + 1) ^ (30 * (k + 1)) := (Nat.mul_assoc _ _ _).symm

private theorem filter_wordsOfLen_drop_add (P : Word → Bool) (a : Nat) :
    ∀ b : Nat,
      ((wordsOfLen (b + a)).filter fun r => P (r.drop b)).length =
        2 ^ b * ((wordsOfLen a).filter P).length
  | 0 => by simp only [Nat.zero_add, List.drop_zero, Nat.pow_zero, Nat.one_mul]
  | b + 1 => by
      rw [Nat.add_right_comm b 1 a, wordsOfLen, List.filter_append,
        List.length_append, List.filter_map, List.filter_map, List.length_map, List.length_map]
      simp only [Function.comp_def, List.drop_succ_cons]
      rw [filter_wordsOfLen_drop_add P a b, ← Nat.two_mul, ← Nat.mul_assoc, ← Nat.pow_succ']

private theorem filter_eq_nil_of_forall_false {α : Type} {xs : List α} {P : α → Bool}
    (hP : ∀ x, P x = false) : xs.filter P = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, hP x, Bool.false_eq_true, ↓reduceIte]
    exact ih

private theorem filter_false_le {mr m : Nat} {P : Word → Bool} (hP : ∀ r, P r = false) :
    3 * ((wordsOfLen mr).filter P).length ≤ m := by
  rw [filter_eq_nil_of_forall_false hP]
  exact Nat.zero_le _

private theorem santhanamSwitchVerifier_true_eq {k : Nat} {u y r : Word} {C : OracleCircuit.Circuit}
    (hu : OracleCircuit.parse u = some C) (hle : prefixVarCount ((y.length + 1) ^ (k + 1)) ≤ y.length) :
    let S := (y.length + 1) ^ (k + 1)
    let m := prefixVarCount S
    let q := kannanQBF m S (y.take m)
    let xq := qbfRootQuery (qbfPadLen S) q.1 q.2
    santhanamSwitchVerifier k true y u r =
      (evalPure C xq && shamirSelfCheck xq C (r.drop (santhanamCoinLen k y.length - 20 * (xq.length + 1) ^ 3))) := by
  dsimp only [santhanamSwitchVerifier]
  rw [hu]
  dsimp only
  simp only [↓reduceIte, hle]

private theorem santhanamSwitchVerifier_true_neg {k : Nat} {u y r : Word}
    (hnot : ¬ prefixVarCount ((y.length + 1) ^ (k + 1)) ≤ y.length) :
    santhanamSwitchVerifier k true y u r = false := by
  dsimp only [santhanamSwitchVerifier]
  cases OracleCircuit.parse u with
  | none => rfl
  | some C => simp only [↓reduceIte, hnot]

private theorem santhanamSwitchVerifier_false_eq {k : Nat} {u y r : Word} {C : OracleCircuit.Circuit}
    (hu : OracleCircuit.parse u = some C) :
    let q := y.take (santhanamUnpadLen y.length)
    santhanamSwitchVerifier k false y u r =
      (evalPure C q && shamirSelfCheck q C (r.drop (santhanamCoinLen k y.length - 20 * (q.length + 1) ^ 3))) := by
  dsimp only [santhanamSwitchVerifier]
  rw [hu]
  rfl

private theorem filter_drop_complete {P : Word → Bool} {a mr : Nat} (hle : a ≤ mr)
    (hall : ∀ r ∈ wordsOfLen a, P r = true) :
    2 * 2 ^ mr ≤ 3 * ((wordsOfLen mr).filter fun r => P (r.drop (mr - a))).length := by
  have hsplit : mr - a + a = mr := Nat.sub_add_cancel hle
  have heq : ((wordsOfLen mr).filter fun r => P (r.drop (mr - a))).length =
      2 ^ (mr - a) * ((wordsOfLen a).filter P).length := by
    have h1 := filter_wordsOfLen_drop_add P a (mr - a)
    rwa [hsplit] at h1
  have hself : (wordsOfLen a).filter P = wordsOfLen a := List.filter_eq_self.mpr hall
  rw [heq, hself, wordsOfLen_length, ← Nat.pow_add, hsplit]
  exact Nat.mul_le_mul_right _ (Nat.le_succ 2)

private theorem filter_length_le_of_imp {α : Type} (xs : List α) {P Q : α → Bool}
    (h : ∀ x, Q x = true → P x = true) :
    (xs.filter Q).length ≤ (xs.filter P).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.filter_cons]
      cases hqx : Q x <;> cases hpx : P x
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      · exact absurd (h x hqx) (by rw [hpx]; exact Bool.noConfusion)
      · simp only [↓reduceIte, List.length_cons]; exact Nat.succ_le_succ ih

private theorem filter_drop_sound' {P Q : Word → Bool} {a mr : Nat} (hle : a ≤ mr)
    (hsound : 3 * ((wordsOfLen a).filter P).length ≤ 2 ^ a)
    (himp : ∀ r, Q r = true → P (r.drop (mr - a)) = true) :
    3 * ((wordsOfLen mr).filter Q).length ≤ 2 ^ mr := by
  have hsplit : mr - a + a = mr := Nat.sub_add_cancel hle
  have hsub := filter_length_le_of_imp (wordsOfLen mr) himp
  have heq : ((wordsOfLen mr).filter fun r => P (r.drop (mr - a))).length =
      2 ^ (mr - a) * ((wordsOfLen a).filter P).length := by
    have h1 := filter_wordsOfLen_drop_add P a (mr - a)
    rwa [hsplit] at h1
  calc
    3 * ((wordsOfLen mr).filter Q).length
      ≤ 3 * ((wordsOfLen mr).filter fun r => P (r.drop (mr - a))).length := Nat.mul_le_mul_left 3 hsub
    _ = 2 ^ (mr - a) * (3 * ((wordsOfLen a).filter P).length) := by
        rw [heq, Nat.mul_left_comm 3]
    _ ≤ 2 ^ (mr - a) * 2 ^ a := Nat.mul_le_mul_left _ hsound
    _ = 2 ^ mr := by rw [← Nat.pow_add, hsplit]

private theorem amSelfCheck_kannanSlice_of_circuit {k : Nat} (y : Word) (B : Nat)
    (hcirc : prefixVarCount ((y.length + 1) ^ (k + 1)) ≤ y.length →
      HasCircuitOfBitSize tvQBF (qbfPadLen ((y.length + 1) ^ (k + 1))) B) :
    let mr := santhanamCoinLen k y.length
    (kannanSlice k y = true →
      ∃ u : Word, u.length ≤ B ∧
        2 * 2 ^ mr ≤ 3 * ((wordsOfLen mr).filter fun r =>
          santhanamSwitchVerifier k true y u r).length) ∧
    (kannanSlice k y = false →
      ∀ u : Word,
        3 * ((wordsOfLen mr).filter fun r =>
          santhanamSwitchVerifier k true y u r).length ≤ 2 ^ mr) := by
  intro mr
  let S := (y.length + 1) ^ (k + 1)
  let m := prefixVarCount S
  let q := kannanQBF m S (y.take m)
  let xq := qbfRootQuery (qbfPadLen S) q.1 q.2
  let mr₀ := 20 * (xq.length + 1) ^ 3
  have hxlen : xq.length = qbfPadLen S :=
    qbfRootQuery_length (qbfPadLen_ge_hdr S (y.take m))
  have hmr_le : mr₀ ≤ mr := by
    dsimp only [mr₀, mr]
    rw [hxlen]
    exact shamirCoins_easy_le k y.length
  have htv_eq : tvQBF xq = evalTable m (firstHardTable m S) (y.take m) := by
    dsimp only [xq, q]
    rw [tvQBF_qbfRootQuery_eq (qbfPadLen_ge_hdr S (y.take m)),
        evalQBF_kannanQBF_eq (prefixVarCount_spec S).1 (y.take m)]
  constructor
  · intro hky
    have hle : m ≤ y.length := by
      dsimp only [kannanSlice] at hky
      by_cases hm : m ≤ y.length
      · exact hm
      · have hnot : ¬ (prefixVarCount ((y.length + 1) ^ (k + 1)) ≤ y.length) := hm
        simp only [hnot, ↓reduceIte] at hky
        exact absurd hky Bool.noConfusion
    have heval : evalTable m (firstHardTable m S) (y.take m) = true := by
      dsimp only [kannanSlice] at hky
      have hle' : prefixVarCount ((y.length + 1) ^ (k + 1)) ≤ y.length := hle
      simp only [hle', ↓reduceIte] at hky
      exact hky
    obtain ⟨C, hClen, hCwf, hCvc, hCev⟩ := hcirc hle
    refine ⟨OracleCircuit.encode C, hClen, ?_⟩
    have htv_t : tvQBF xq = true := htv_eq.trans heval
    have hC_xq : evalPure C xq = true := (hCev xq hxlen).trans htv_t
    have hcomp := (tvQBF_instanceCheckable xq).1 htv_t C hCwf (hCvc.trans hxlen.symm)
      (fun z hz => hCev z (hz.trans hxlen))
    have hfilt : (wordsOfLen mr).filter (fun r => santhanamSwitchVerifier k true y (OracleCircuit.encode C) r) =
        (wordsOfLen mr).filter (fun r => shamirSelfCheck xq C (r.drop (mr - mr₀))) := by
      refine List.filter_congr fun r _ => ?_
      have hv := santhanamSwitchVerifier_true_eq (r := r) (OracleCircuit.parse_encode C hCwf) hle
      dsimp only [S, m, q, xq, mr₀, mr] at hv hC_xq ⊢
      rw [hv, hC_xq, Bool.true_and]
    rw [hfilt]
    exact filter_drop_complete hmr_le hcomp
  · intro hky u
    by_cases hm : m ≤ y.length
    · have heval : evalTable m (firstHardTable m S) (y.take m) = false := by
        dsimp only [kannanSlice] at hky
        have hm' : prefixVarCount ((y.length + 1) ^ (k + 1)) ≤ y.length := hm
        simp only [hm', ↓reduceIte] at hky
        exact hky
      have htv_f : tvQBF xq = false := htv_eq.trans heval
      rcases hu : OracleCircuit.parse u with _ | C
      · refine filter_false_le fun r => ?_
        simp only [santhanamSwitchVerifier, hu]
      · have hsound := (tvQBF_instanceCheckable xq).2 htv_f C
        have hsub : ((wordsOfLen mr).filter fun r => santhanamSwitchVerifier k true y u r).length ≤
            ((wordsOfLen mr).filter fun r => shamirSelfCheck xq C (r.drop (mr - mr₀))).length := by
          refine filter_length_le_of_imp (wordsOfLen mr) fun r hr => ?_
          rw [santhanamSwitchVerifier_true_eq hu hm] at hr
          exact (Bool.and_eq_true _ _).mp hr |>.2
        exact le_trans (Nat.mul_le_mul_left 3 hsub)
          (filter_drop_sound' hmr_le hsound fun _ hr => hr)
    · refine filter_false_le fun r => santhanamSwitchVerifier_true_neg hm

/-- **Easy-PSPACE Branch (`InPPoly tvQBF` → `AMSelfCheckSpec (kannanSlice k)`):**
Under `InPPoly tvQBF`, `kannanSlice k` satisfies `AMSelfCheckSpec` with constant advice `fun _ => true`. -/
theorem santhanam_easy_amSelfCheckSpec (k : Nat) (hEasy : InPPoly tvQBF) :
    ∃ c₁ k₁ : Nat,
      AMSelfCheckSpec (kannanSlice k) (santhanamEasyCheck k) (fun _ => true)
        c₁ k₁ santhanamCoinConst (santhanamCoinExp k) := by
  obtain ⟨c₀, k₀, hC⟩ := hEasy
  let C_q := 12 * 10 ^ 17 * 1024 + 2
  refine ⟨c₀ * C_q ^ k₀, 10 * (k + 1) * k₀, fun y => ?_⟩
  let S := (y.length + 1) ^ (k + 1)
  let qlen := qbfPadLen S
  have hq : qlen + 1 ≤ C_q * (y.length + 1) ^ (10 * (k + 1)) := qbfPadLen_poly_n k y.length
  have hB : c₀ * (qlen + 1) ^ k₀ ≤ c₀ * C_q ^ k₀ * (y.length + 1) ^ (10 * (k + 1) * k₀) := by
    calc
      c₀ * (qlen + 1) ^ k₀
        ≤ c₀ * (C_q * (y.length + 1) ^ (10 * (k + 1))) ^ k₀ :=
          Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left hq k₀)
      _ = c₀ * (C_q ^ k₀ * ((y.length + 1) ^ (10 * (k + 1))) ^ k₀) := by rw [Nat.mul_pow]
      _ = c₀ * C_q ^ k₀ * (y.length + 1) ^ (10 * (k + 1) * k₀) := by
          rw [← Nat.pow_mul, Nat.mul_assoc c₀]
  have hcirc : HasCircuitOfBitSize tvQBF qlen (c₀ * C_q ^ k₀ * (y.length + 1) ^ (10 * (k + 1) * k₀)) := by
    obtain ⟨C, hClen, hCs⟩ := hC qlen
    exact ⟨C, le_trans hClen hB, hCs⟩
  obtain ⟨hc, hs⟩ := amSelfCheck_kannanSlice_of_circuit (k := k) y _ (fun _ => hcirc)
  refine ⟨fun h => ?_, fun h u _ => ?_⟩
  · obtain ⟨u, hu, hhits⟩ := hc h
    dsimp only [santhanamCoinLen] at hhits
    exact ⟨u, hu, by simpa only [santhanamEasyCheck, ↓reduceIte] using hhits⟩
  · have hsu := hs h u
    dsimp only [santhanamCoinLen] at hsu
    simpa only [santhanamEasyCheck, ↓reduceIte] using hsu

/-- Active padded lengths for the Hard-PSPACE branch (`advice = false` flags active slices!). -/
def santhanamGoodPad (k n : Nat) : Bool :=
  decide (minCircuitSize tvQBF (santhanamUnpadLen n) ≤ (n + 1) ^ (k + 4))

def santhanamHardAdvice (k N : Nat) : Bool :=
  if N = 0 then true else !(santhanamGoodPad k (N - 1))

def santhanamHardSlice (k : Nat) (y : Word) : Bool :=
  if santhanamGoodPad k y.length then tvQBF (y.take (santhanamUnpadLen y.length)) else false

def santhanamHardCheck (k : Nat) (b : Bool) (y u r : Word) : Bool :=
  if !b then santhanamSwitchVerifier k false y u r else false

/-- **Unconditional Hard-PSPACE `AMSelfCheckSpec` (zero `LEM`):**
Without any unproved complexity assumption, `santhanamHardSlice k` satisfies `AMSelfCheckSpec`
via `santhanamHardCheck k` and `1`-bit advice `santhanamHardAdvice k` (`advice = false` on active lengths). -/
theorem santhanam_hard_amSelfCheckSpec (k : Nat) :
    AMSelfCheckSpec (santhanamHardSlice k) (santhanamHardCheck k) (santhanamHardAdvice k)
      1 (k + 4) santhanamCoinConst (santhanamCoinExp k) := by
  intro y
  let mr := santhanamCoinLen k y.length
  have hadv : santhanamHardAdvice k (y.length + 1) = !(santhanamGoodPad k y.length) := by
    simp only [santhanamHardAdvice, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
  by_cases hgood : santhanamGoodPad k y.length = true
  · have hgood_le : minCircuitSize tvQBF (santhanamUnpadLen y.length) ≤ (y.length + 1) ^ (k + 4) := by
      simpa only [santhanamGoodPad, decide_eq_true_eq] using hgood
    have hq_len : (y.take (santhanamUnpadLen y.length)).length = santhanamUnpadLen y.length :=
      List.length_take_of_le (santhanamUnpadLen_le y.length)
    let q := y.take (santhanamUnpadLen y.length)
    let mr₀ := 20 * (q.length + 1) ^ 3
    have hmr_le : mr₀ ≤ mr := by
      dsimp only [mr₀, mr]
      rw [hq_len]
      exact shamirCoins_unpad_le k y.length
    have hcheck_eq : ∀ u r,
        santhanamHardCheck k (santhanamHardAdvice k (y.length + 1)) y u r =
          santhanamSwitchVerifier k false y u r := fun u r => by
      simp only [santhanamHardCheck, hadv, hgood, Bool.not_true, Bool.not_false, ↓reduceIte]
    constructor
    · intro hhy
      have htv : tvQBF q = true := by
        simpa only [santhanamHardSlice, hgood, ↓reduceIte] using hhy
      obtain ⟨C, hClen, hCwf, hCvc, hCev⟩ := minCircuitSize_has tvQBF (santhanamUnpadLen y.length)
      refine ⟨OracleCircuit.encode C, le_trans hClen (by simpa only [Nat.one_mul] using hgood_le), ?_⟩
      have hC_q : evalPure C q = true := (hCev q hq_len).trans htv
      have hcomp := (tvQBF_instanceCheckable q).1 htv C hCwf (hCvc.trans hq_len.symm)
        (fun z hz => hCev z (hz.trans hq_len))
      have hfilt : (wordsOfLen mr).filter (fun r =>
            santhanamHardCheck k (santhanamHardAdvice k (y.length + 1)) y (OracleCircuit.encode C) r) =
          (wordsOfLen mr).filter (fun r => shamirSelfCheck q C (r.drop (mr - mr₀))) := by
        refine List.filter_congr fun r _ => ?_
        rw [hcheck_eq, santhanamSwitchVerifier_false_eq (OracleCircuit.parse_encode C hCwf)]
        dsimp only [q, mr₀, mr] at hC_q ⊢
        rw [hC_q, Bool.true_and]
      change 2 * 2 ^ mr ≤ 3 * ((wordsOfLen mr).filter _).length
      rw [hfilt]
      exact filter_drop_complete hmr_le hcomp
    · intro hhy u _
      have htv : tvQBF q = false := by
        simpa only [santhanamHardSlice, hgood, ↓reduceIte] using hhy
      rcases hu : OracleCircuit.parse u with _ | C
      · refine filter_false_le fun r => ?_
        rw [hcheck_eq]
        simp only [santhanamSwitchVerifier, hu]
      · have hsound := (tvQBF_instanceCheckable q).2 htv C
        have hsub : ((wordsOfLen mr).filter fun r =>
              santhanamHardCheck k (santhanamHardAdvice k (y.length + 1)) y u r).length ≤
            ((wordsOfLen mr).filter fun r => shamirSelfCheck q C (r.drop (mr - mr₀))).length := by
          refine filter_length_le_of_imp (wordsOfLen mr) fun r hr => ?_
          rw [hcheck_eq, santhanamSwitchVerifier_false_eq hu] at hr
          exact (Bool.and_eq_true _ _).mp hr |>.2
        change 3 * ((wordsOfLen mr).filter _).length ≤ 2 ^ mr
        exact le_trans (Nat.mul_le_mul_left 3 hsub)
          (filter_drop_sound' hmr_le hsound fun _ hr => hr)
  · have hgood_f : santhanamGoodPad k y.length = false := Bool.eq_false_iff.mpr hgood
    refine ⟨fun h => ?_, fun _ u _ => filter_false_le fun r => ?_⟩
    · simp only [santhanamHardSlice, hgood_f, Bool.false_eq_true, ↓reduceIte] at h
    · simp only [santhanamHardCheck, hadv, hgood_f, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]

/-- Constructive target padding exponent `t*` for `m` escaping `SIZE((m+1)^(k+5))`. -/
def santhanamPadPred (k m ms t : Nat) : Bool :=
  decide (m < 2 ^ t) && decide (ms ≤ (2 ^ t + m + 1) ^ (k + 4))

def santhanamHardTargetExp (k m : Nat) : Nat :=
  let ms := minCircuitSize tvQBF m
  findMinRec (santhanamPadPred k m ms) (m + ms)

def santhanamHardTargetLen (k m : Nat) : Nat :=
  2 ^ santhanamHardTargetExp k m + m

private theorem nat_lt_two_pow (m : Nat) : m < 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
      have hp : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      rw [Nat.pow_succ]
      omega

private theorem santhanamHardTargetExp_spec {k m : Nat}
    (hm_lo : 3 ^ (k + 4) ≤ m + 1)
    (hm_hard : (m + 1) ^ (k + 5) < minCircuitSize tvQBF m) :
    let t := santhanamHardTargetExp k m
    0 < t ∧ m < 2 ^ (t - 1) ∧
    minCircuitSize tvQBF m ≤ (2 ^ t + m + 1) ^ (k + 4) ∧
    (2 ^ (t - 1) + m + 1) ^ (k + 4) < minCircuitSize tvQBF m := by
  intro t
  let ms := minCircuitSize tvQBF m
  let B := m + ms
  have hB_ok : santhanamPadPred k m ms B = true := by
    have hm_lt : m < 2 ^ B := lt_of_lt_of_le (nat_lt_two_pow m)
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right m ms))
    have hms_le : ms ≤ (2 ^ B + m + 1) ^ (k + 4) := by
      have h1 : ms < 2 ^ ms := nat_lt_two_pow ms
      have h2 : 2 ^ ms ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (Nat.le_add_left ms m)
      have h3 : 2 ^ B + m + 1 ≤ (2 ^ B + m + 1) ^ (k + 4) :=
        Nat.le_self_pow (by omega : k + 4 ≠ 0) _
      omega
    simp only [santhanamPadPred, hm_lt, hms_le, decide_true, Bool.and_self]
  have hspec := findMinRec_spec (santhanamPadPred k m ms) B
  have ht_ok : santhanamPadPred k m ms t = true := hspec.2.1 ⟨B, Nat.le_refl B, hB_ok⟩
  simp only [santhanamPadPred, Bool.and_eq_true, decide_eq_true_eq] at ht_ok
  have hm_lt_t : m < 2 ^ t := ht_ok.1
  have hms_le_t : ms ≤ (2 ^ t + m + 1) ^ (k + 4) := ht_ok.2
  have hm_pos : 1 ≤ m := by
    have h3 : 81 ≤ 3 ^ (k + 4) := by
      calc 81 = 3 ^ 4 := rfl
        _ ≤ 3 ^ (k + 4) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have ht_pos : 0 < t := by
    by_cases ht0 : t = 0
    · rw [ht0] at hm_lt_t
      simp only [Nat.pow_zero] at hm_lt_t
      omega
    · exact Nat.pos_of_ne_zero ht0
  have ht_pred_lt : t - 1 < B := lt_of_lt_of_le (Nat.sub_lt ht_pos Nat.zero_lt_one) hspec.1
  have hm_lt_pred : m < 2 ^ (t - 1) := by
    by_cases hle : 2 ^ (t - 1) ≤ m
    · have hpow_t : 2 ^ t = 2 * 2 ^ (t - 1) := by
        conv_lhs => rw [show t = t - 1 + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have hsum : 2 ^ t + m + 1 ≤ 3 * (m + 1) := by omega
      have hpow_3 : (2 ^ t + m + 1) ^ (k + 4) ≤ (m + 1) ^ (k + 5) := by
        calc
          (2 ^ t + m + 1) ^ (k + 4) ≤ (3 * (m + 1)) ^ (k + 4) := Nat.pow_le_pow_left hsum (k + 4)
          _ = 3 ^ (k + 4) * (m + 1) ^ (k + 4) := by rw [Nat.mul_pow]
          _ ≤ (m + 1) * (m + 1) ^ (k + 4) := Nat.mul_le_mul_right _ hm_lo
          _ = (m + 1) ^ (k + 5) := by rw [Nat.mul_comm, ← Nat.pow_succ]
      exact absurd (le_trans hms_le_t hpow_3) (Nat.not_le_of_lt hm_hard)
    · exact Nat.lt_of_not_le hle
  have hpred_false : santhanamPadPred k m ms (t - 1) = false := by
    cases hb : santhanamPadPred k m ms (t - 1) with
    | false => rfl
    | true =>
        have hle' : t ≤ t - 1 := hspec.2.2 (t - 1) (Nat.le_of_lt ht_pred_lt) hb
        omega
  have hpred_gt : (2 ^ (t - 1) + m + 1) ^ (k + 4) < ms := by
    simp only [santhanamPadPred, hm_lt_pred, decide_true, Bool.true_and, decide_eq_false_iff_not] at hpred_false
    exact Nat.lt_of_not_le hpred_false
  exact ⟨ht_pos, hm_lt_pred, hms_le_t, hpred_gt⟩

theorem santhanamHardSlice_not_size_at_target {c k m : Nat}
    (hm_lo : 3 ^ (k + 4) ≤ m + 1) (hc_lo : c * 3 ^ k ≤ m)
    (hm_hard : ¬ HasCircuitOfBitSize tvQBF m ((m + 1) ^ (k + 5))) :
    let N := santhanamHardTargetLen k m
    santhanamHardAdvice k (N + 1) = false ∧
    ¬ HasCircuitOfBitSize (amKannanMerge SATCertificate.satWord (santhanamHardSlice k))
        (N + 1) (c * (N + 1 + 1) ^ k) := by
  intro N
  have hms_gt : (m + 1) ^ (k + 5) < minCircuitSize tvQBF m := lt_minCircuitSize_of_not hm_hard
  obtain ⟨ht_pos, hm_lt_pred, hms_le, hpred_gt⟩ := santhanamHardTargetExp_spec hm_lo hms_gt
  let t := santhanamHardTargetExp k m
  have hm_lt_t : m < 2 ^ t :=
    lt_trans hm_lt_pred (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.sub_lt ht_pos Nat.zero_lt_one))
  have hunpad : santhanamUnpadLen N = m := santhanamUnpadLen_pad hm_lt_t
  have hgood : santhanamGoodPad k N = true := by
    simp only [santhanamGoodPad, hunpad, decide_eq_true_eq]
    exact hms_le
  have hadv : santhanamHardAdvice k (N + 1) = false := by
    simp only [santhanamHardAdvice, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, hgood, Bool.not_true]
  refine ⟨hadv, ?_⟩
  rintro ⟨C, hClen, hCwf, hCvc, hCev⟩
  let C₁ := hardwireHead true C
  let tail := List.replicate (N - m) false
  let C₂ := hardwireTail m tail C₁
  have hm_le_N : m ≤ N := Nat.le_add_left m (2 ^ t)
  have hC₁_vc : C₁.varCount = N := by simp only [C₁, hardwireHead, hCvc, Nat.add_sub_cancel]
  have hC₂_len : (OracleCircuit.encode C₂).length ≤ c * (N + 1 + 1) ^ k :=
    le_trans (encode_hardwireTail_length_le tail (hC₁_vc ▸ hm_le_N))
      (le_trans (encode_hardwireHead_length_le true C) hClen)
  have hpow_t : 2 ^ t = 2 * 2 ^ (t - 1) := by
    conv_lhs => rw [show t = t - 1 + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hN2 : N + 1 + 1 ≤ 3 * (2 ^ (t - 1) + m + 1) := by
    change 2 ^ t + m + 1 + 1 ≤ 3 * (2 ^ (t - 1) + m + 1)
    omega
  have hsize_lt : c * (N + 1 + 1) ^ k < minCircuitSize tvQBF m := by
    have hq_pos : 1 ≤ 2 ^ (t - 1) := Nat.one_le_pow _ _ (by decide)
    have hc_lt : c * 3 ^ k < 2 ^ (t - 1) + m + 1 := by omega
    calc
      c * (N + 1 + 1) ^ k ≤ c * (3 * (2 ^ (t - 1) + m + 1)) ^ k :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left hN2 k)
      _ = (c * 3 ^ k) * (2 ^ (t - 1) + m + 1) ^ k := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ < (2 ^ (t - 1) + m + 1) * (2 ^ (t - 1) + m + 1) ^ k :=
        Nat.mul_lt_mul_of_pos_right hc_lt (Nat.pow_pos (Nat.succ_pos _))
      _ = (2 ^ (t - 1) + m + 1) ^ (k + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]
      _ ≤ (2 ^ (t - 1) + m + 1) ^ (k + 4) := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      _ < minCircuitSize tvQBF m := hpred_gt
  have hC₂_ev : ∀ z : Word, z.length = m → evalPure C₂ z = tvQBF z := by
    intro z hz
    rw [evalPure_hardwireTail tail C₁ hz, evalPure_hardwireHead true C (z ++ tail)]
    have hzt : (true :: (z ++ tail)).length = N + 1 := by
      simp only [tail, List.length_cons, List.length_append, List.length_replicate, hz]
      omega
    rw [hCev (true :: (z ++ tail)) hzt]
    have hzt0 : (z ++ tail).length = N := by
      rw [List.length_append, List.length_replicate, hz]
      exact Nat.add_sub_of_le hm_le_N
    have htake : (z ++ tail).take m = z := List.take_left' hz
    dsimp only [amKannanMerge, santhanamHardSlice]
    simp only [hzt0, hgood, ↓reduceIte, hunpad, htake]
  have hhas : HasCircuitOfBitSize tvQBF m (OracleCircuit.encode C₂).length :=
    ⟨C₂, Nat.le_refl _, hardwireTail_wellFormed (hardwireHead_wellFormed hCwf), rfl, hC₂_ev⟩
  have hmin := minCircuitSize_le_of_has hhas
  omega

/-- **Exact `F10a` Constructive Finite-Window `MA / 1` Dichotomy (zero `LEM`; via `amSelfCheck_lifts_to_MA_Advice1`):**
Computably decides on a single finite window `q₀` whether `tvQBF` has `(q₀+1)^(k+5)` circuits:
- Easy-PSPACE window: `amKannanMerge satWord (kannanWindowSlice k n₀)` lies in `InPolyMA_Advice1`
  (`advice = true`) and beats `SIZE(c * (n+1)^k)` at `n₀ + 1`.
- Hard-PSPACE window: `amKannanMerge satWord (santhanamHardSlice k)` lies in `InPolyMA_Advice1`
  with active length `N* + 1` (`santhanamHardAdvice k (N* + 1) = false`) beating `SIZE(c * (n+1)^k)`. -/
def santhanamEasyWindowLen (c k : Nat) : Nat :=
  max (max c (2 ^ (k + 7))) (max (3 ^ (k + 4)) (c * 3 ^ k + 1))

theorem constructive_santhanam_ma_advice1_window_dichotomy (c k : Nat) :
    let n₀ := santhanamEasyWindowLen c k
    let q₀ := qbfPadLen ((n₀ + 1) ^ (k + 1))
    (hasCircuitBool tvQBF q₀ ((q₀ + 1) ^ (k + 5)) = true ∧
      InPolyMA_Advice1 (amKannanMerge SATCertificate.satWord (kannanWindowSlice k n₀)) ∧
      ¬ HasCircuitOfBitSize (amKannanMerge SATCertificate.satWord (kannanWindowSlice k n₀))
          (n₀ + 1) (c * (n₀ + 1 + 1) ^ k)) ∨
    (hasCircuitBool tvQBF q₀ ((q₀ + 1) ^ (k + 5)) = false ∧
      InPolyMA_Advice1 (amKannanMerge SATCertificate.satWord (santhanamHardSlice k)) ∧
      let Nstar := santhanamHardTargetLen k q₀
      santhanamHardAdvice k (Nstar + 1) = false ∧
      ¬ HasCircuitOfBitSize (amKannanMerge SATCertificate.satWord (santhanamHardSlice k))
          (Nstar + 1) (c * (Nstar + 1 + 1) ^ k)) := by
  intro n₀ q₀
  have hq0_ge_S : (n₀ + 1) ^ (k + 1) ≤ q₀ := by
    have hL : 1 ≤ (n₀ + 1) ^ (k + 1) := Nat.one_le_pow (k + 1) (n₀ + 1) (Nat.succ_pos n₀)
    have h1 : (n₀ + 1) ^ (k + 1) ≤ ((n₀ + 1) ^ (k + 1) + 1) ^ 5 :=
      Nat.le_trans (Nat.le_succ _) (Nat.le_self_pow (by decide : 5 ≠ 0) _)
    dsimp only [q₀, qbfPadLen]
    have h2 : 10 ^ 8 * ((n₀ + 1) ^ (k + 1) + 1) ^ 5 + 1 ≤
        (10 ^ 8 * ((n₀ + 1) ^ (k + 1) + 1) ^ 5 + 1) ^ 2 :=
      Nat.le_self_pow (by decide : 2 ≠ 0) _
    omega
  have hn0_lo : n₀ + 1 ≥ (n₀ + 1) := Nat.le_refl _
  have hS_ge_n : n₀ + 1 ≤ (n₀ + 1) ^ (k + 1) := Nat.le_self_pow (by omega : k + 1 ≠ 0) _
  have hq0_ge_n : n₀ < q₀ := lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self n₀) hS_ge_n) hq0_ge_S
  cases hb : hasCircuitBool tvQBF q₀ ((q₀ + 1) ^ (k + 5))
  · refine Or.inr ⟨rfl, amSelfCheck_lifts_to_MA_Advice1 satWord_inPolyNP (santhanam_hard_amSelfCheckSpec k), ?_⟩
    have hm_not : ¬ HasCircuitOfBitSize tvQBF q₀ ((q₀ + 1) ^ (k + 5)) := fun h => by
      have ht := (hasCircuitBool_eq_true_iff tvQBF q₀ ((q₀ + 1) ^ (k + 5))).mpr h
      rw [ht] at hb
      exact Bool.noConfusion hb
    have hm_lo : 3 ^ (k + 4) ≤ q₀ + 1 := by
      have h1 : 3 ^ (k + 4) ≤ n₀ :=
        le_trans (Nat.le_max_left _ _) (Nat.le_max_right (max c (2 ^ (k + 7))) _)
      omega
    have hc_lo : c * 3 ^ k ≤ q₀ := by
      have h1 : c * 3 ^ k + 1 ≤ n₀ :=
        le_trans (Nat.le_max_right (3 ^ (k + 4)) _) (Nat.le_max_right (max c (2 ^ (k + 7))) _)
      omega
    exact santhanamHardSlice_not_size_at_target hm_lo hc_lo hm_not
  · refine Or.inl ⟨rfl, ?_, ?_⟩
    · have hq_has : HasCircuitOfBitSize tvQBF q₀ ((q₀ + 1) ^ (k + 5)) :=
        (hasCircuitBool_eq_true_iff tvQBF q₀ ((q₀ + 1) ^ (k + 5))).mp hb
      let C_q := 12 * 10 ^ 17 * 1024 + 2
      have hq_poly : q₀ + 1 ≤ C_q * (n₀ + 1) ^ (10 * (k + 1)) := qbfPadLen_poly_n k n₀
      have hq_pow : (q₀ + 1) ^ (k + 5) ≤
          C_q ^ (k + 5) * (n₀ + 1) ^ (10 * (k + 1) * (k + 5)) := by
        calc
          (q₀ + 1) ^ (k + 5) ≤ (C_q * (n₀ + 1) ^ (10 * (k + 1))) ^ (k + 5) :=
            Nat.pow_le_pow_left hq_poly (k + 5)
          _ = C_q ^ (k + 5) * ((n₀ + 1) ^ (10 * (k + 1))) ^ (k + 5) := by rw [Nat.mul_pow]
          _ = C_q ^ (k + 5) * (n₀ + 1) ^ (10 * (k + 1) * (k + 5)) := by rw [← Nat.pow_mul]
      have hspec : AMSelfCheckSpec (kannanWindowSlice k n₀) (santhanamWindowCheck k n₀)
          (fun _ => true) (C_q ^ (k + 5)) (10 * (k + 1) * (k + 5))
          santhanamCoinConst (santhanamCoinExp k) := by
        intro y
        by_cases hy : y.length = n₀
        · have hcirc_y : prefixVarCount ((y.length + 1) ^ (k + 1)) ≤ y.length →
              HasCircuitOfBitSize tvQBF (qbfPadLen ((y.length + 1) ^ (k + 1)))
                (C_q ^ (k + 5) * (y.length + 1) ^ (10 * (k + 1) * (k + 5))) := fun _ => by
            rw [hy]
            obtain ⟨C, hClen, hCs⟩ := hq_has
            exact ⟨C, le_trans hClen hq_pow, hCs⟩
          obtain ⟨hc, hs⟩ := amSelfCheck_kannanSlice_of_circuit (k := k) y _ hcirc_y
          refine ⟨fun h => ?_, fun h u _ => ?_⟩
          · have h' : kannanSlice k y = true := by simpa only [kannanWindowSlice, hy, ↓reduceIte] using h
            obtain ⟨u, hu, hhits⟩ := hc h'
            dsimp only [santhanamCoinLen] at hhits
            exact ⟨u, hu, by simpa only [santhanamWindowCheck, hy, decide_true, Bool.and_self, ↓reduceIte] using hhits⟩
          · have h' : kannanSlice k y = false := by simpa only [kannanWindowSlice, hy, ↓reduceIte] using h
            have hsu := hs h' u
            dsimp only [santhanamCoinLen] at hsu
            simpa only [santhanamWindowCheck, hy, decide_true, Bool.and_self, ↓reduceIte] using hsu
        · refine ⟨fun h => ?_, fun _ u _ => filter_false_le fun r => ?_⟩
          · simp only [kannanWindowSlice, hy, ↓reduceIte] at h
            exact absurd h Bool.noConfusion
          · simp only [santhanamWindowCheck, hy, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact amSelfCheck_lifts_to_MA_Advice1 satWord_inPolyNP hspec
    · rintro ⟨C, hClen, hCwf, hCvc, hCev⟩
      let C₁ := hardwireHead true C
      have hC₁_len : (OracleCircuit.encode C₁).length ≤ (c * 2 ^ k) * (n₀ + 1) ^ k := by
        have hn2 : n₀ + 1 + 1 ≤ 2 * (n₀ + 1) := by omega
        calc
          (OracleCircuit.encode C₁).length ≤ (OracleCircuit.encode C).length :=
            encode_hardwireHead_length_le true C
          _ ≤ c * (n₀ + 1 + 1) ^ k := hClen
          _ ≤ c * (2 * (n₀ + 1)) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hn2 k)
          _ = (c * 2 ^ k) * (n₀ + 1) ^ k := by rw [Nat.mul_pow, Nat.mul_assoc]
      have hC₁_ev : ∀ y : Word, y.length = n₀ → evalPure C₁ y = kannanSlice k y := by
        intro y hy
        rw [evalPure_hardwireHead true C y,
          hCev (true :: y) (by simp only [List.length_cons, hy])]
        simp only [amKannanMerge, kannanWindowSlice, hy, ↓reduceIte]
      have hhas : HasCircuitOfBitSize (kannanSlice k) n₀ ((c * 2 ^ k) * (n₀ + 1) ^ k) :=
        ⟨C₁, hC₁_len, hardwireHead_wellFormed hCwf,
          by simp only [C₁, hardwireHead, hCvc, Nat.add_sub_cancel], hC₁_ev⟩
      have hge_2 : 2 ^ (k + 7) ≤ n₀ :=
        le_trans (Nat.le_max_right c (2 ^ (k + 7))) (Nat.le_max_left _ _)
      have hpre : prefixVarCount ((n₀ + 1) ^ (k + 1)) ≤ n₀ := by
        simpa only [Nat.one_mul, Nat.add_assoc] using
          KannanTheorem.prefixVarCount_poly_le_of_ge 1 (k + 1)
            (by simpa only [show 1 + (k + 1) + 5 = k + 7 by omega] using hge_2)
      have hc2k : c * 2 ^ k ≤ n₀ + 1 := by
        have hc3 : c * 2 ^ k ≤ c * 3 ^ k :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by decide) k)
        have hc_n : c * 3 ^ k + 1 ≤ n₀ :=
          le_trans (Nat.le_max_right (3 ^ (k + 4)) _) (Nat.le_max_right (max c (2 ^ (k + 7))) _)
        omega
      exact hasCircuitOfBitSize_kannanSlice_false hpre hc2k hhas

private def maxNatList : List Nat → Nat
  | [] => 1
  | x :: xs => max x (maxNatList xs)

private theorem le_maxNatList_of_mem : ∀ {xs : List Nat} {x : Nat}, x ∈ xs → x ≤ maxNatList xs
  | [], _, h => absurd h List.not_mem_nil
  | y :: xs, x, h => by
      rcases List.mem_cons.mp h with rfl | hx
      · exact Nat.le_max_left _ _
      · exact le_trans (le_maxNatList_of_mem hx) (Nat.le_max_right _ _)

private theorem one_le_maxNatList : ∀ xs : List Nat, 1 ≤ maxNatList xs
  | [] => Nat.le_refl 1
  | _ :: xs => le_trans (one_le_maxNatList xs) (Nat.le_max_right _ _)

/-- **Main Node `F10a` (`Santhanam 2007`): `∀ k, MA / 1 ⊄ SIZE(n^k)` (`[propext, Quot.sound, Classical.choice]`):**
Instantiates `ObliviousSymmetricKannan.AMSelfCheckSpec` via `Classical.em (InPPoly tvQBF)` (Easy-PSPACE
branch uses `advice = true` + Kannan diagonalization; Hard-PSPACE branch uses `advice = false` padded
lengths on `santhanamHardSlice k`) and discharges `amSelfCheck_lifts_to_MA_Advice1`. -/
theorem santhanam_ma_advice1_circuit_lower_bound (k : Nat) :
    ∃ L : Word → Bool, InPolyMA_Advice1 L ∧ ¬ InFixedPolySize L k := by
  by_cases hEasy : InPPoly tvQBF
  · obtain ⟨c₁, k₁, hspec⟩ := santhanam_easy_amSelfCheckSpec k hEasy
    refine ⟨amKannanMerge SATCertificate.satWord (kannanSlice k),
      amSelfCheck_lifts_to_MA_Advice1 satWord_inPolyNP hspec, ?_⟩
    rintro ⟨c, hc⟩
    let n₀ := max (c * 2 ^ k) (2 ^ (k + 7))
    have hC := hc (n₀ + 1)
    rcases hC with ⟨C, hClen, hCwf, hCvc, hCev⟩
    let C₁ := hardwireHead true C
    have hn2 : n₀ + 1 + 1 ≤ 2 * (n₀ + 1) := by omega
    have hC₁_len : (OracleCircuit.encode C₁).length ≤ (c * 2 ^ k) * (n₀ + 1) ^ k := by
      calc
        (OracleCircuit.encode C₁).length ≤ (OracleCircuit.encode C).length :=
          encode_hardwireHead_length_le true C
        _ ≤ c * (n₀ + 1 + 1) ^ k := hClen
        _ ≤ c * (2 * (n₀ + 1)) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hn2 k)
        _ = (c * 2 ^ k) * (n₀ + 1) ^ k := by rw [Nat.mul_pow, Nat.mul_assoc]
    have hhas : HasCircuitOfBitSize (kannanSlice k) n₀ ((c * 2 ^ k) * (n₀ + 1) ^ k) :=
      ⟨C₁, hC₁_len, hardwireHead_wellFormed hCwf,
        by simp only [C₁, hardwireHead, hCvc, Nat.add_sub_cancel], fun y hy => by
          rw [evalPure_hardwireHead true C y,
            hCev (true :: y) (by simp only [List.length_cons, hy])]
          rfl⟩
    have hpre : prefixVarCount ((n₀ + 1) ^ (k + 1)) ≤ n₀ := by
      simpa only [Nat.one_mul, Nat.add_assoc] using
        KannanTheorem.prefixVarCount_poly_le_of_ge 1 (k + 1)
          (by simpa only [show 1 + (k + 1) + 5 = k + 7 by omega] using Nat.le_max_right (c * 2 ^ k) (2 ^ (k + 7)))
    exact hasCircuitOfBitSize_kannanSlice_false hpre
      (le_trans (Nat.le_max_left _ _) (Nat.le_succ _)) hhas
  · refine ⟨amKannanMerge SATCertificate.satWord (santhanamHardSlice k),
      amSelfCheck_lifts_to_MA_Advice1 satWord_inPolyNP (santhanam_hard_amSelfCheckSpec k), ?_⟩
    rintro ⟨c, hc⟩
    let M_lo := max (3 ^ (k + 4)) (c * 3 ^ k + 1)
    have hex_m : ∃ m : Nat, M_lo ≤ m ∧ ¬ HasCircuitOfBitSize tvQBF m ((m + 1) ^ (k + 5)) := by
      by_cases h : ∃ m : Nat, M_lo ≤ m ∧ ¬ HasCircuitOfBitSize tvQBF m ((m + 1) ^ (k + 5))
      · exact h
      · refine False.elim (hEasy ?_)
        let C_fin := maxNatList ((List.range M_lo).map (minCircuitSize tvQBF))
        refine ⟨C_fin, k + 5, fun m => ?_⟩
        by_cases hm : M_lo ≤ m
        · have hnot : ¬ ¬ HasCircuitOfBitSize tvQBF m ((m + 1) ^ (k + 5)) := fun hn => h ⟨m, hm, hn⟩
          obtain ⟨C, hClen, hCs⟩ := Classical.not_not.mp hnot
          have h1C : 1 ≤ C_fin := one_le_maxNatList _
          exact ⟨C, le_trans hClen (by
            calc (m + 1) ^ (k + 5) = 1 * (m + 1) ^ (k + 5) := (Nat.one_mul _).symm
              _ ≤ C_fin * (m + 1) ^ (k + 5) := Nat.mul_le_mul_right _ h1C), hCs⟩
        · have hlt : m < M_lo := Nat.lt_of_not_le hm
          obtain ⟨C, hClen, hCs⟩ := minCircuitSize_has tvQBF m
          have hm_le : minCircuitSize tvQBF m ≤ C_fin :=
            le_maxNatList_of_mem (List.mem_map.mpr ⟨m, List.mem_range.mpr hlt, rfl⟩)
          have h1p : 1 ≤ (m + 1) ^ (k + 5) := Nat.one_le_pow (k + 5) (m + 1) (Nat.succ_pos m)
          exact ⟨C, le_trans hClen (by
            calc minCircuitSize tvQBF m ≤ C_fin := hm_le
              _ = C_fin * 1 := (Nat.mul_one C_fin).symm
              _ ≤ C_fin * (m + 1) ^ (k + 5) := Nat.mul_le_mul_left C_fin h1p), hCs⟩
    obtain ⟨m, hm_ge, hm_hard⟩ := hex_m
    have hm_lo : 3 ^ (k + 4) ≤ m + 1 :=
      le_trans (Nat.le_max_left _ _) (le_trans hm_ge (Nat.le_succ m))
    have hc_lo : c * 3 ^ k ≤ m := by
      have h1 : c * 3 ^ k + 1 ≤ M_lo := Nat.le_max_right _ _
      omega
    have hdiag := santhanamHardSlice_not_size_at_target hm_lo hc_lo hm_hard
    exact hdiag.2 (hc (santhanamHardTargetLen k m + 1))

/-- Canonical `1`-bit-padded Santhanam language (`amKannanMerge SATCertificate.satWord`
paired with `kannanSlice k` under Easy-PSPACE and `santhanamHardSlice k` under Hard-PSPACE). -/
def santhanamPaddedLang (isEasy : Bool) (k : Nat) : Word → Bool :=
  amKannanMerge SATCertificate.satWord (if isEasy then kannanSlice k else santhanamHardSlice k)

/-- **Combined `AMSelfCheckSpec` Instantiation:**
Discharges `ObliviousSymmetricKannan.AMSelfCheckSpec` cleanly on both Easy-PSPACE (`kannanSlice k`,
`advice = true`) and Hard-PSPACE (`santhanamHardSlice k`, `advice = false` on active lengths). -/
theorem santhanam_amSelfCheckSpec (k : Nat) :
    (InPPoly tvQBF →
      ∃ c₁ k₁ : Nat, AMSelfCheckSpec (kannanSlice k) (santhanamEasyCheck k) (fun _ => true)
        c₁ k₁ santhanamCoinConst (santhanamCoinExp k)) ∧
    AMSelfCheckSpec (santhanamHardSlice k) (santhanamHardCheck k) (santhanamHardAdvice k)
      1 (k + 4) santhanamCoinConst (santhanamCoinExp k) :=
  ⟨santhanam_easy_amSelfCheckSpec k, santhanam_hard_amSelfCheckSpec k⟩

end SanthanamF10a

/-! ## Part 5: Exact `1`-Bit Advice Threshold & `MA / 0` Regime-Detection Obstruction (`Node F10b`) -/

section SanthanamF10b

/-- Advice-free `MA` (`MA / 0`): Arthur uses `0` advice bits and accepts with probability `≥ 2/3` on
`L x = true` and `≤ 1/3` for all proofs on `L x = false`. -/
def InPolyMA (L : Word → Bool) : Prop :=
  ∃ (V : Word → Word → Word → Bool) (c₁ k₁ c₂ k₂ : Nat),
    ∀ x : Word,
      let mr := c₂ * (x.length + 1) ^ k₂
      (L x = true →
        ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧
          2 * 2 ^ mr ≤ 3 * ((wordsOfLen mr).filter fun r => V x u r).length) ∧
      (L x = false →
        ∀ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ →
          3 * ((wordsOfLen mr).filter fun r => V x u r).length ≤ 2 ^ mr)

theorem inPolyMA_implies_inPolyMA_Advice1 {L : Word → Bool} (h : InPolyMA L) :
    InPolyMA_Advice1 L := by
  rcases h with ⟨V, c₁, k₁, c₂, k₂, hV⟩
  exact ⟨fun _ => V, fun _ => true, c₁, k₁, c₂, k₂, hV⟩

/-- Advice-free (`0`-advice) version of `santhanamSwitchVerifier`: Merlin supplies the switch bit
`b` himself inside the witness `b :: u` instead of receiving it from trusted `1`-bit advice. -/
def santhanamSwitchZeroVerifier (k : Nat) (y u' r : Word) : Bool :=
  match u' with
  | [] => false
  | b :: u => santhanamSwitchVerifier k b y u r

/-- All-`false` truth table of length `2 ^ m`. -/
def allFalseTable (m : Nat) : Word := List.replicate (2 ^ m) false

theorem allFalseTable_length (m : Nat) : (allFalseTable m).length = 2 ^ m :=
  List.length_replicate

theorem allFalseTable_mem_coveredTables {m S : Nat} (hm7 : m + 7 ≤ S) :
    allFalseTable m ∈ coveredTables m S := by
  let C : OracleCircuit.Circuit := ⟨m, [.falsum], 0⟩
  have hwf : C.WellFormed := ⟨Nat.zero_lt_succ 0, fun ⟨i, hi⟩ => by
    simp only [C, List.length_singleton] at hi
    obtain rfl : i = 0 := by omega
    rfl⟩
  have henc : (OracleCircuit.encode C).length ≤ S := by
    simp only [C, OracleCircuit.encode, OracleCircuit.encodeGates, OracleCircuit.encodeGate,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
      List.length_cons, List.length_nil, OracleCircuit.unary_length]
    omega
  have htab : circuitTable m C = allFalseTable m := by
    refine List.ext_getElem (by simp only [circuitTable_length, allFalseTable_length]) fun i hi1 hi2 => ?_
    simp only [circuitTable, List.getElem_map, allFalseTable, List.getElem_replicate]
    rfl
  exact (mem_coveredTables_iff m S (allFalseTable m)).mpr ⟨C, henc, hwf, rfl, htab⟩

private theorem prefixVarCount_add_seven_le {S : Nat} (hS : 16 ≤ S) :
    prefixVarCount S + 7 ≤ S := by
  have hexp : ∀ d : Nat, 17 + d ≤ 2 ^ (9 + d) := by
    intro d
    induction d with
    | zero => decide
    | succ d ih =>
        rw [← Nat.add_assoc 9 d 1, Nat.pow_succ]
        omega
  have hpow : S + 1 ≤ 2 ^ (S - 7) := by
    have h1 := hexp (S - 16)
    have heq1 : 17 + (S - 16) = S + 1 := by omega
    have heq2 : 9 + (S - 16) = S - 7 := by omega
    rwa [heq1, heq2] at h1
  have hle := (prefixVarCount_spec S).2.2 (S - 7) hpow
  omega

private theorem exists_true_on_firstHardTable {m S : Nat} (hS : S + 1 ≤ 2 ^ m) (hm7 : m + 7 ≤ S) :
    ∃ z : Word, z.length = m ∧ evalTable m (firstHardTable m S) z = true := by
  cases hfind : (wordsOfLen m).find? fun z => evalTable m (firstHardTable m S) z with
  | some z =>
      have hmem := List.mem_of_find?_eq_some hfind
      have htrue := List.find?_some hfind
      exact ⟨z, (mem_wordsOfLen_iff m z).mp hmem, htrue⟩
  | none =>
      exfalso
      have hall : ∀ z ∈ wordsOfLen m, evalTable m (firstHardTable m S) z = false := by
        intro z hz
        cases hev : evalTable m (firstHardTable m S) z with
        | false => rfl
        | true => exact absurd (List.find?_eq_none.mp hfind z hz) (by simp [hev])
      have hlen_map : ((wordsOfLen m).map (evalTable m (firstHardTable m S))).length =
          (allFalseTable m).length := by
        rw [List.length_map, wordsOfLen_length, allFalseTable_length]
      have htab : (wordsOfLen m).map (evalTable m (firstHardTable m S)) = allFalseTable m := by
        refine List.ext_getElem hlen_map fun i hi1 hi2 => ?_
        have hiw : i < (wordsOfLen m).length := by simp only [List.length_map] at hi1; exact hi1
        simp only [List.getElem_map, allFalseTable, List.getElem_replicate]
        exact hall _ (List.getElem_mem hiw)
      rw [map_evalTable_eq_of_length (firstHardTable_spec hS).1] at htab
      have hnot := (firstHardTable_spec hS).2.1
      rw [htab] at hnot
      exact hnot (allFalseTable_mem_coveredTables hm7)

private theorem tvQBF_eq_false_of_length_lt_7 {q : Word} (hq : q.length < 7) : tvQBF q = false := by
  dsimp only [tvQBF]
  rcases hdec : decodeShamirQuery q with _ | Q
  · rfl
  · exfalso
    obtain ⟨_, hpad, _⟩ := decodeShamirQuery_sound hdec
    have hL : 3 ≤ (encodeQBF Q.qs Q.f).length := by
      simp only [encodeQBF, List.length_append, SATCertificate.unary_length]
      have hb := SATCertificate.encodeBody_length_ge_two Q.f
      omega
    have hframe : 7 ≤ shamirHdrLen Q.f := by
      dsimp only [shamirHdrLen]
      rw [frameWord_length]
      omega
    omega

/-- **Exact `1`-Bit Advice Threshold & `MA / 0` Regime-Spoofing Obstruction (`F10b`, zero `LEM`):**
1. **Bi-Directional Regime Spoofing:** Without trusted `1`-bit advice, `santhanamSwitchZeroVerifier k`
   is spoofable on **any** input `y` where `kannanSlice k y ≠ tvQBF (y.take (santhanamUnpadLen |y|))`
   (reaching `100% = 2^mr` acceptance on `false` instances, violating `3 * hits ≤ 2^mr`).
2. **Unconditional Explicit Disagreement Witness (zero `LEM`):** For every `k : Nat`,
   there explicitly exists `y₁` of length `2^(k + 7) + 1` where `tvQBF (y₁.take (unpad |y₁|)) = false`
   and `santhanamHardSlice k y₁ = false` while `kannanSlice k y₁ = true`, so any valid `tvQBF`
   circuit at `qbfPadLen ((|y₁|+1)^(k+1))` causes `santhanamSwitchZeroVerifier k` to accept `y₁`
   with probability `1` (`hits = 2^mr > 1/3 * 2^mr`).
3. **Structural Triad (`F8` vs `F10a` vs `F10b`):** Unlike `S_2^p` (`F8`, where Skeptic's `∀ v`
   refutes bad proofs without advice) and `MA / 1` (`F10a`, where `1` bit of advice fixes the regime),
   `MA / 0` over the padded switch cannot eliminate both Skeptic and advice simultaneously. -/
theorem ma_zero_advice_regime_spoofing_obstruction (k : Nat) :
    (∀ (y : Word) (B : Nat),
      kannanSlice k y = false →
      tvQBF (y.take (santhanamUnpadLen y.length)) = true →
      HasCircuitOfBitSize tvQBF (santhanamUnpadLen y.length) B →
      ∃ u' : Word, u'.length ≤ B + 1 ∧
        ((wordsOfLen (santhanamCoinLen k y.length)).filter fun r =>
          santhanamSwitchZeroVerifier k y u' r).length = 2 ^ santhanamCoinLen k y.length) ∧
    (∀ (y : Word) (B : Nat),
      tvQBF (y.take (santhanamUnpadLen y.length)) = false →
      kannanSlice k y = true →
      HasCircuitOfBitSize tvQBF (qbfPadLen ((y.length + 1) ^ (k + 1))) B →
      ∃ u' : Word, u'.length ≤ B + 1 ∧
        ((wordsOfLen (santhanamCoinLen k y.length)).filter fun r =>
          santhanamSwitchZeroVerifier k y u' r).length = 2 ^ santhanamCoinLen k y.length) ∧
    (∃ y₁ : Word,
      y₁.length = 2 ^ (k + 7) + 1 ∧
      tvQBF (y₁.take (santhanamUnpadLen y₁.length)) = false ∧
      santhanamHardSlice k y₁ = false ∧
      kannanSlice k y₁ = true ∧
      ∀ B : Nat, HasCircuitOfBitSize tvQBF (qbfPadLen ((y₁.length + 1) ^ (k + 1))) B →
        ∃ u' : Word, u'.length ≤ B + 1 ∧
          ((wordsOfLen (santhanamCoinLen k y₁.length)).filter fun r =>
            santhanamSwitchZeroVerifier k y₁ u' r).length = 2 ^ santhanamCoinLen k y₁.length) ∧
    (∀ c k' N₀ : Nat, ¬ HasCircuitOfBitSize (fixedTableDuelLang (c * (windowTargetLen c k' N₀ + 1) ^ k'))
        (windowTargetLen c k' N₀) (c * (windowTargetLen c k' N₀ + 1) ^ k')) := by
  refine ⟨?_, ?_, ?_, fun c k' N₀ => fixedTableDuelLang_not_size c k' N₀⟩
  · intro y B _ htv ⟨C, hClen, hCwf, hCvc, hCev⟩
    let q := y.take (santhanamUnpadLen y.length)
    have hq_len : q.length = santhanamUnpadLen y.length :=
      List.length_take_of_le (santhanamUnpadLen_le y.length)
    have hC_q : evalPure C q = true := (hCev q hq_len).trans htv
    have hcomp := (tvQBF_instanceCheckable q).1 htv C hCwf (hCvc.trans hq_len.symm)
      (fun z hz => hCev z (hz.trans hq_len))
    have hmr_le : 20 * (q.length + 1) ^ 3 ≤ santhanamCoinLen k y.length := by
      rw [hq_len]; exact shamirCoins_unpad_le k y.length
    refine ⟨false :: OracleCircuit.encode C, by simp only [List.length_cons]; omega, ?_⟩
    have hself : (wordsOfLen (santhanamCoinLen k y.length)).filter (fun r =>
          santhanamSwitchZeroVerifier k y (false :: OracleCircuit.encode C) r) =
        wordsOfLen (santhanamCoinLen k y.length) := by
      refine List.filter_eq_self.mpr fun r hr => ?_
      dsimp only [santhanamSwitchZeroVerifier]
      rw [santhanamSwitchVerifier_false_eq (OracleCircuit.parse_encode C hCwf)]
      dsimp only [q] at hC_q ⊢
      rw [hC_q, Bool.true_and]
      have hlen_r : (r.drop (santhanamCoinLen k y.length - 20 * (q.length + 1) ^ 3)).length =
          20 * (q.length + 1) ^ 3 := by
        rw [List.length_drop, (mem_wordsOfLen_iff _ r).mp hr]
        omega
      exact hcomp _ ((mem_wordsOfLen_iff _ _).mpr hlen_r)
    rw [hself, wordsOfLen_length]
  · intro y B _ hky ⟨C, hClen, hCwf, hCvc, hCev⟩
    let S := (y.length + 1) ^ (k + 1)
    let m := prefixVarCount S
    have hle : m ≤ y.length := by
      dsimp only [kannanSlice] at hky
      by_cases hm : m ≤ y.length
      · exact hm
      · have hnot : ¬ (prefixVarCount ((y.length + 1) ^ (k + 1)) ≤ y.length) := hm
        simp only [hnot, ↓reduceIte] at hky
        exact absurd hky Bool.noConfusion
    have heval : evalTable m (firstHardTable m S) (y.take m) = true := by
      dsimp only [kannanSlice] at hky
      have hm' : prefixVarCount ((y.length + 1) ^ (k + 1)) ≤ y.length := hle
      simp only [hm', ↓reduceIte] at hky
      exact hky
    let q := kannanQBF m S (y.take m)
    let xq := qbfRootQuery (qbfPadLen S) q.1 q.2
    have hxlen : xq.length = qbfPadLen S := qbfRootQuery_length (qbfPadLen_ge_hdr S (y.take m))
    have htv_t : tvQBF xq = true := by
      dsimp only [xq, q]
      rw [tvQBF_qbfRootQuery_eq (qbfPadLen_ge_hdr S (y.take m)),
          evalQBF_kannanQBF_eq (prefixVarCount_spec S).1 (y.take m)]
      exact heval
    have hC_xq : evalPure C xq = true := (hCev xq hxlen).trans htv_t
    have hcomp := (tvQBF_instanceCheckable xq).1 htv_t C hCwf (hCvc.trans hxlen.symm)
      (fun z hz => hCev z (hz.trans hxlen))
    have hmr_le : 20 * (xq.length + 1) ^ 3 ≤ santhanamCoinLen k y.length := by
      rw [hxlen]; exact shamirCoins_easy_le k y.length
    refine ⟨true :: OracleCircuit.encode C, by simp only [List.length_cons]; omega, ?_⟩
    have hself : (wordsOfLen (santhanamCoinLen k y.length)).filter (fun r =>
          santhanamSwitchZeroVerifier k y (true :: OracleCircuit.encode C) r) =
        wordsOfLen (santhanamCoinLen k y.length) := by
      refine List.filter_eq_self.mpr fun r hr => ?_
      dsimp only [santhanamSwitchZeroVerifier]
      rw [santhanamSwitchVerifier_true_eq (OracleCircuit.parse_encode C hCwf) hle]
      dsimp only [S, m, q, xq] at hC_xq ⊢
      rw [hC_xq, Bool.true_and]
      have hlen_r : (r.drop (santhanamCoinLen k y.length - 20 * (xq.length + 1) ^ 3)).length =
          20 * (xq.length + 1) ^ 3 := by
        rw [List.length_drop, (mem_wordsOfLen_iff _ r).mp hr]
        omega
      exact hcomp _ ((mem_wordsOfLen_iff _ _).mpr hlen_r)
    rw [hself, wordsOfLen_length]
  · let n₀ := 2 ^ (k + 7) + 1
    let S₀ := (n₀ + 1) ^ (k + 1)
    let m₀ := prefixVarCount S₀
    have hge_2 : 2 ^ (k + 7) ≤ n₀ := Nat.le_add_right _ 1
    have hm_le : m₀ ≤ n₀ := by
      simpa only [Nat.one_mul, Nat.add_assoc] using
        KannanTheorem.prefixVarCount_poly_le_of_ge 1 (k + 1)
          (by simpa only [show 1 + (k + 1) + 5 = k + 7 by omega] using hge_2)
    have hS_ge_16 : 16 ≤ S₀ := by
      have h128 : 128 ≤ 2 ^ (k + 7) := by
        calc 128 = 2 ^ 7 := rfl
          _ ≤ 2 ^ (k + 7) := Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : n₀ + 1 ≤ (n₀ + 1) ^ (k + 1) := Nat.le_self_pow (by omega : k + 1 ≠ 0) _
      omega
    have hm7 : m₀ + 7 ≤ S₀ := prefixVarCount_add_seven_le hS_ge_16
    obtain ⟨z₁, hz₁, hev₁⟩ := exists_true_on_firstHardTable (prefixVarCount_spec S₀).1 hm7
    let y₁ := z₁ ++ List.replicate (n₀ - m₀) false
    have hy₁_len : y₁.length = 2 ^ (k + 7) + 1 := by
      simp only [y₁, List.length_append, List.length_replicate, hz₁]
      omega
    have hunpad : santhanamUnpadLen y₁.length = 1 := by
      rw [hy₁_len]
      exact santhanamUnpadLen_pad (by
        calc 1 = 2 ^ 0 := rfl
          _ < 2 ^ (k + 7) := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
    have htv_f : tvQBF (y₁.take (santhanamUnpadLen y₁.length)) = false := by
      apply tvQBF_eq_false_of_length_lt_7
      rw [hunpad, List.length_take]
      omega
    have hhard_f : santhanamHardSlice k y₁ = false := by
      dsimp only [santhanamHardSlice]
      split_ifs
      · exact htv_f
      · rfl
    have hkan_t : kannanSlice k y₁ = true := by
      have heq := kannanSlice_eq_evalTable_of_le (n := n₀) (S := S₀) (m := m₀) rfl rfl hm_le hz₁
      have hyn : y₁.length = n₀ := hy₁_len
      change kannanSlice k (z₁ ++ List.replicate (n₀ - m₀) false) = true at *
      exact heq.trans hev₁
    refine ⟨y₁, hy₁_len, htv_f, hhard_f, hkan_t, fun B hB => ?_⟩
    -- Apply part (2) cleanly on `y₁`:
    obtain ⟨C, hClen, hCwf, hCvc, hCev⟩ := hB
    let q := kannanQBF m₀ S₀ (y₁.take m₀)
    let xq := qbfRootQuery (qbfPadLen S₀) q.1 q.2
    have hyn : y₁.length = n₀ := hy₁_len
    have hxlen : xq.length = qbfPadLen ((y₁.length + 1) ^ (k + 1)) := by
      rw [hyn]; exact qbfRootQuery_length (qbfPadLen_ge_hdr S₀ (y₁.take m₀))
    have hm_y : prefixVarCount ((y₁.length + 1) ^ (k + 1)) ≤ y₁.length := by rw [hyn]; exact hm_le
    have htv_t : tvQBF xq = true := by
      dsimp only [xq, q]
      rw [tvQBF_qbfRootQuery_eq (qbfPadLen_ge_hdr S₀ (y₁.take m₀)),
          evalQBF_kannanQBF_eq (prefixVarCount_spec S₀).1 (y₁.take m₀)]
      simp only [kannanSlice, hm_y, ↓reduceIte] at hkan_t
      simpa only [S₀, m₀, ← hyn] using hkan_t
    have hC_xq : evalPure C xq = true := (hCev xq hxlen).trans htv_t
    have hcomp := (tvQBF_instanceCheckable xq).1 htv_t C hCwf (hCvc.trans hxlen.symm)
      (fun z hz => hCev z (hz.trans hxlen))
    have hmr_le : 20 * (xq.length + 1) ^ 3 ≤ santhanamCoinLen k y₁.length := by
      rw [hxlen]; exact shamirCoins_easy_le k y₁.length
    refine ⟨true :: OracleCircuit.encode C, by simp only [List.length_cons]; omega, ?_⟩
    have hself : (wordsOfLen (santhanamCoinLen k y₁.length)).filter (fun r =>
          santhanamSwitchZeroVerifier k y₁ (true :: OracleCircuit.encode C) r) =
        wordsOfLen (santhanamCoinLen k y₁.length) := by
      refine List.filter_eq_self.mpr fun r hr => ?_
      dsimp only [santhanamSwitchZeroVerifier]
      rw [santhanamSwitchVerifier_true_eq (OracleCircuit.parse_encode C hCwf) hm_y]
      have h_eq : (let S := (y₁.length + 1) ^ (k + 1); let m := prefixVarCount S;
          let q' := kannanQBF m S (y₁.take m); qbfRootQuery (qbfPadLen S) q'.1 q'.2) = xq := by
        rw [hyn]
      dsimp only at h_eq
      rw [h_eq, hC_xq, Bool.true_and]
      have hlen_r : (r.drop (santhanamCoinLen k y₁.length - 20 * (xq.length + 1) ^ 3)).length =
          20 * (xq.length + 1) ^ 3 := by
        rw [List.length_drop, (mem_wordsOfLen_iff _ r).mp hr]
        omega
      exact hcomp _ ((mem_wordsOfLen_iff _ _).mpr hlen_r)
    rw [hself, wordsOfLen_length]

end SanthanamF10b

/-! ## Part 6: `F10c = BARRIER` — Exact Two-Step `MA / 1 → NP / 1 → NP` Gap & Synthesis -/

section SanthanamF10c

/-- **Impagliazzo–Kabanets–Wigderson PRG Hypothesis (`MA → NP` Derandomization Bridge):**
For every coin polynomial `(c₂, k₂)`, there exists a logarithmic-seed (`O(log n)` bits) PRG `G`
approximating every `mr`-bit Arthur acceptance predicate within strict `< 1/6` discrepancy. -/
def PolyTimePRGDerandomizesMA : Prop :=
  ∀ c₂ k₂ : Nat, ∃ (G : Nat → Word → Word) (c_s k_s : Nat),
    ∀ (n : Nat) (P : Word → Bool),
      let mr := c₂ * (n + 1) ^ k₂
      let ms := c_s * bitLen (n + 1) + k_s
      let hits_r := ((wordsOfLen mr).filter P).length
      let hits_s := ((wordsOfLen ms).filter fun s => P (G n s)).length
      6 * hits_s * 2 ^ mr < 6 * hits_r * 2 ^ ms + 2 ^ ms * 2 ^ mr ∧
      6 * hits_r * 2 ^ ms < 6 * hits_s * 2 ^ mr + 2 ^ ms * 2 ^ mr

/-- **Step 1 (`MA / 1 → NP / 1`, `[propext, Quot.sound]`):**
Under `PolyTimePRGDerandomizesMA`, every `InPolyMA_Advice1` language collapses to `InPolyNP_Advice1`
preserving the exact `1`-bit advice function `a`. -/
theorem prg_derandomizes_ma_advice1_to_np_advice1
    (hPRG : PolyTimePRGDerandomizesMA) {L : Word → Bool} (hMA : InPolyMA_Advice1 L) :
    InPolyNP_Advice1 L := by
  rcases hMA with ⟨V, a, c₁, k₁, c₂, k₂, hV⟩
  obtain ⟨G, c_s, k_s, hG⟩ := hPRG c₂ k₂
  let ms : Nat → Nat := fun n => c_s * bitLen (n + 1) + k_s
  let V_np : Bool → Word → Word → Bool := fun b x u =>
    decide (2 ^ ms x.length < 2 * ((wordsOfLen (ms x.length)).filter fun s => V b x u (G x.length s)).length)
  refine ⟨V_np, a, c₁, k₁, fun x => ?_⟩
  let mr := c₂ * (x.length + 1) ^ k₂
  have hmr_pos : 0 < 2 ^ mr := Nat.pow_pos (by decide)
  have hms_pos : 0 < 2 ^ ms x.length := Nat.pow_pos (by decide)
  have hlt_mul : ∀ {a b c : Nat}, a * c < b * c → a < b := fun {a b c} h =>
    if hab : a < b then hab
    else False.elim (Nat.lt_irrefl _ (lt_of_lt_of_le h (Nat.mul_le_mul_right c (Nat.le_of_not_lt hab))))
  constructor
  · intro hLx
    obtain ⟨u, hu, hhits⟩ := (hV x).1 hLx
    obtain ⟨_, hlo⟩ := hG x.length (fun r => V (a x.length) x u r)
    let hits_r := ((wordsOfLen mr).filter fun r => V (a x.length) x u r).length
    let hits_s := ((wordsOfLen (ms x.length)).filter fun s => V (a x.length) x u (G x.length s)).length
    have h4 : 4 * 2 ^ ms x.length * 2 ^ mr ≤ 6 * hits_r * 2 ^ ms x.length := by
      have hmul : 2 * 2 ^ mr * (2 * 2 ^ ms x.length) ≤ 3 * hits_r * (2 * 2 ^ ms x.length) :=
        Nat.mul_le_mul_right _ hhits
      calc
        4 * 2 ^ ms x.length * 2 ^ mr = 2 * 2 ^ mr * (2 * 2 ^ ms x.length) := by
            rw [show (4 : Nat) = 2 * 2 by decide]; ac_rfl
        _ ≤ 3 * hits_r * (2 * 2 ^ ms x.length) := hmul
        _ = 6 * hits_r * 2 ^ ms x.length := by
            rw [show (6 : Nat) = 3 * 2 by decide]; ac_rfl
    have hlt : 3 * 2 ^ ms x.length * 2 ^ mr < 6 * hits_s * 2 ^ mr := by
      have h1 : 4 * 2 ^ ms x.length * 2 ^ mr < 6 * hits_s * 2 ^ mr + 2 ^ ms x.length * 2 ^ mr :=
        lt_of_le_of_lt h4 hlo
      have h31 : 3 * 2 ^ ms x.length * 2 ^ mr + 2 ^ ms x.length * 2 ^ mr =
          4 * 2 ^ ms x.length * 2 ^ mr := by
        rw [show (4 : Nat) = 3 + 1 by decide, Nat.add_mul, Nat.one_mul, Nat.add_mul]
      exact Nat.lt_of_add_lt_add_right (h31 ▸ h1)
    have hcancel : 2 ^ ms x.length < 2 * hits_s := by
      have hmul' : 2 ^ ms x.length * (3 * 2 ^ mr) < 2 * hits_s * (3 * 2 ^ mr) := by
        calc
          2 ^ ms x.length * (3 * 2 ^ mr) = 3 * 2 ^ ms x.length * 2 ^ mr := by ac_rfl
          _ < 6 * hits_s * 2 ^ mr := hlt
          _ = 2 * hits_s * (3 * 2 ^ mr) := by
              rw [show (6 : Nat) = 2 * 3 by decide]; ac_rfl
      exact hlt_mul hmul'
    exact ⟨u, hu, by simp only [V_np, decide_eq_true_eq]; exact hcancel⟩
  · rintro ⟨u, hu, hu_true⟩
    cases hLx : L x with
    | true => rfl
    | false =>
        exfalso
        have hsound := (hV x).2 hLx u hu
        obtain ⟨hhi, _⟩ := hG x.length (fun r => V (a x.length) x u r)
        let hits_r := ((wordsOfLen mr).filter fun r => V (a x.length) x u r).length
        let hits_s := ((wordsOfLen (ms x.length)).filter fun s => V (a x.length) x u (G x.length s)).length
        have h2 : 6 * hits_r * 2 ^ ms x.length ≤ 2 * 2 ^ ms x.length * 2 ^ mr := by
          have hmul : 3 * hits_r * (2 * 2 ^ ms x.length) ≤ 2 ^ mr * (2 * 2 ^ ms x.length) :=
            Nat.mul_le_mul_right _ hsound
          calc
            6 * hits_r * 2 ^ ms x.length = 3 * hits_r * (2 * 2 ^ ms x.length) := by
                rw [show (6 : Nat) = 3 * 2 by decide]; ac_rfl
            _ ≤ 2 ^ mr * (2 * 2 ^ ms x.length) := hmul
            _ = 2 * 2 ^ ms x.length * 2 ^ mr := by ac_rfl
        have hlt : 6 * hits_s * 2 ^ mr < 3 * 2 ^ ms x.length * 2 ^ mr := by
          have h1 : 6 * hits_s * 2 ^ mr < 2 * 2 ^ ms x.length * 2 ^ mr + 2 ^ ms x.length * 2 ^ mr :=
            lt_of_lt_of_le hhi (Nat.add_le_add_right h2 _)
          have h21 : 2 * 2 ^ ms x.length * 2 ^ mr + 2 ^ ms x.length * 2 ^ mr =
              3 * 2 ^ ms x.length * 2 ^ mr := by
            rw [show (3 : Nat) = 2 + 1 by decide, Nat.add_mul, Nat.one_mul, Nat.add_mul]
          exact h21 ▸ h1
        have hcancel : 2 * hits_s < 2 ^ ms x.length := by
          have hmul' : 2 * hits_s * (3 * 2 ^ mr) < 2 ^ ms x.length * (3 * 2 ^ mr) := by
            calc
              2 * hits_s * (3 * 2 ^ mr) = 6 * hits_s * 2 ^ mr := by
                  rw [show (6 : Nat) = 2 * 3 by decide]; ac_rfl
              _ < 3 * 2 ^ ms x.length * 2 ^ mr := hlt
              _ = 2 ^ ms x.length * (3 * 2 ^ mr) := by ac_rfl
          exact hlt_mul hmul'
        have hgt : 2 ^ ms x.length < 2 * hits_s := by
          simpa only [V_np, decide_eq_true_eq] using hu_true
        omega

/-- **Conditional PRG Lift (`MA / 1 → NP / 1` Lower Bound, `[propext, Quot.sound, Classical.choice]`):**
If polynomial-time PRGs derandomize `MA`, then Santhanam's `2007` lower bound immediately
strengthens to `∀ k, NP / 1 ⊄ SIZE(n^k)` (`Impagliazzo–Kabanets–Wigderson`). -/
theorem prg_lifts_santhanam_to_np_advice1_lower_bound
    (hPRG : PolyTimePRGDerandomizesMA) (k : Nat) :
    ∃ L : Word → Bool, InPolyNP_Advice1 L ∧ ¬ InFixedPolySize L k := by
  obtain ⟨L, hMA, hNot⟩ := santhanam_ma_advice1_circuit_lower_bound k
  exact ⟨L, prg_derandomizes_ma_advice1_to_np_advice1 hPRG hMA, hNot⟩

/-- **Constructive Window PRG Lift (zero `LEM`; combines `[propext, Quot.sound]` PRG bridge with `constructive_santhanam_ma_advice1_window_dichotomy`):** -/
theorem prg_lifts_santhanam_window_to_np_advice1
    (hPRG : PolyTimePRGDerandomizesMA) (c k : Nat) :
    let n₀ := santhanamEasyWindowLen c k
    let q₀ := qbfPadLen ((n₀ + 1) ^ (k + 1))
    (hasCircuitBool tvQBF q₀ ((q₀ + 1) ^ (k + 5)) = true ∧
      InPolyNP_Advice1 (amKannanMerge SATCertificate.satWord (kannanWindowSlice k n₀)) ∧
      ¬ HasCircuitOfBitSize (amKannanMerge SATCertificate.satWord (kannanWindowSlice k n₀))
          (n₀ + 1) (c * (n₀ + 1 + 1) ^ k)) ∨
    (hasCircuitBool tvQBF q₀ ((q₀ + 1) ^ (k + 5)) = false ∧
      InPolyNP_Advice1 (amKannanMerge SATCertificate.satWord (santhanamHardSlice k)) ∧
      let Nstar := santhanamHardTargetLen k q₀
      ¬ HasCircuitOfBitSize (amKannanMerge SATCertificate.satWord (santhanamHardSlice k))
          (Nstar + 1) (c * (Nstar + 1 + 1) ^ k)) := by
  rcases constructive_santhanam_ma_advice1_window_dichotomy c k with
    ⟨ht, hMA, hnot⟩ | ⟨hf, hMA, _, hnot⟩
  · exact Or.inl ⟨ht, prg_derandomizes_ma_advice1_to_np_advice1 hPRG hMA, hnot⟩
  · exact Or.inr ⟨hf, prg_derandomizes_ma_advice1_to_np_advice1 hPRG hMA, hnot⟩

/-- Regime-consistency guard for `NP / 1` advice elimination: approves a switch bit `b : Bool`
on input `x` when `b` preserves completeness and prevents wrong-regime cheating. -/
def RegimeGuardSound (V : Bool → Word → Word → Bool) (c k : Nat)
    (L : Word → Bool) (guard : Word → Bool → Bool) : Prop :=
  ∀ x : Word,
    (L x = true → ∃ b : Bool, ∃ w : Word,
      w.length ≤ c * (x.length + 1) ^ k ∧ guard x b = true ∧ V b x w = true) ∧
    (L x = false → ∀ b : Bool, ∀ w : Word,
      w.length ≤ c * (x.length + 1) ^ k → guard x b = true → V b x w = false)

/-- An advice-free `NP` verifier simulating `V` cleanly across regimes `(b, tail)`. -/
def AdviceFreeRegimeVerifier (V : Bool → Word → Word → Bool) (c k : Nat)
    (L : Word → Bool) : Prop :=
  ∃ V₀ : Word → Word → Bool,
    (∀ x b w, V₀ x (b :: w) = true → V b x w = true) ∧
    (∀ x, V₀ x [] = false) ∧
    ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ c * (x.length + 1) ^ k + 1 ∧
        1 ≤ w.length ∧ V₀ x w = true

/-- An advice function `a : Nat → Bool` is witnessable in `NP ∩ coNP` when both `{x | a |x| = true}`
and `{x | a |x| = false}` admit polynomial-time `NP` verifiers. -/
def AdviceWitnessable (a : Nat → Bool) : Prop :=
  InPolyNP (fun x => a x.length) ∧ InPolyNP (fun x => !(a x.length))

theorem eventually_const_adviceWitnessable {a : Nat → Bool}
    (hconst : ∃ N₀ b₀, ∀ n ≥ N₀, a n = b₀) : AdviceWitnessable a := by
  obtain ⟨N₀, b₀, hst⟩ := hconst
  let ft := (wordsUpTo N₀).filter fun x => a x.length
  let ff := (wordsUpTo N₀).filter fun x => !(a x.length)
  let Vt : Word → Word → Bool := fun x _ => if x.length < N₀ then decide (x ∈ ft) else b₀
  let Vf : Word → Word → Bool := fun x _ => if x.length < N₀ then decide (x ∈ ff) else !b₀
  refine ⟨⟨Vt, 0, 0, fun x => ?_⟩, ⟨Vf, 0, 0, fun x => ?_⟩⟩
  · by_cases hx : x.length < N₀
    · have hmem : x ∈ wordsUpTo N₀ := (mem_wordsUpTo_iff N₀ x).mpr (Nat.le_of_lt hx)
      cases ha : a x.length
      · constructor
        · intro h; dsimp only at h; rw [ha] at h; exact Bool.noConfusion h
        · rintro ⟨_, _, h⟩
          simp only [Vt, hx, ↓reduceIte, decide_eq_true_eq, ft, List.mem_filter, ha] at h
          exact Bool.noConfusion h.2
      · constructor
        · intro _
          exact ⟨[], Nat.zero_le _, by simp only [Vt, hx, ↓reduceIte, decide_eq_true_eq, ft,
            List.mem_filter, hmem, ha, and_self]⟩
        · intro _; exact ha
    · have ha : a x.length = b₀ := hst x.length (Nat.le_of_not_lt hx)
      simp only [Vt, hx, ↓reduceIte, ha]
      cases b₀
      · exact ⟨fun h => Bool.noConfusion h, fun ⟨_, _, h⟩ => Bool.noConfusion h⟩
      · exact ⟨fun _ => ⟨[], Nat.zero_le _, rfl⟩, fun _ => rfl⟩
  · by_cases hx : x.length < N₀
    · have hmem : x ∈ wordsUpTo N₀ := (mem_wordsUpTo_iff N₀ x).mpr (Nat.le_of_lt hx)
      cases ha : a x.length
      · constructor
        · intro _
          exact ⟨[], Nat.zero_le _, by simp only [Vf, hx, ↓reduceIte, decide_eq_true_eq, ff,
            List.mem_filter, hmem, ha, Bool.not_false, and_self]⟩
        · intro _; simp only [ha]; rfl
      · constructor
        · intro h; dsimp only at h; rw [ha] at h; exact Bool.noConfusion h
        · rintro ⟨_, _, h⟩
          simp only [Vf, hx, ↓reduceIte, decide_eq_true_eq, ff, List.mem_filter, ha, Bool.not_true] at h
          exact Bool.noConfusion h.2
    · have ha : a x.length = b₀ := hst x.length (Nat.le_of_not_lt hx)
      simp only [Vf, hx, ↓reduceIte, ha]
      cases b₀
      · exact ⟨fun _ => ⟨[], Nat.zero_le _, rfl⟩, fun _ => rfl⟩
      · exact ⟨fun h => Bool.noConfusion h, fun ⟨_, _, h⟩ => Bool.noConfusion h⟩

/-- `NP ∩ coNP` regime witnessability eliminates `1`-bit advice (`NP / 1 → NP`, `[propext, Quot.sound]`). -/
theorem adviceWitnessable_eliminates_advice {V : Bool → Word → Word → Bool}
    {a : Nat → Bool} {c k : Nat} {L : Word → Bool}
    (haw : AdviceWitnessable a)
    (hNP : ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ c * (x.length + 1) ^ k ∧ V (a x.length) x w = true) :
    InPolyNP L := by
  rcases haw with ⟨⟨Vt, ct, kt, hVt⟩, ⟨Vf, cf, kf, hVf⟩⟩
  let C_tot := 1 + 2 * max ct cf + 1 + c
  let K_tot := max (max kt kf) k
  let V_np : Word → Word → Bool := fun x w =>
    match w with
    | [] => false
    | b :: rest =>
        match unframeWord rest with
        | none => false
        | some (π, tail) =>
            decide (tail.length ≤ c * (x.length + 1) ^ k) &&
            if b then decide (π.length ≤ ct * (x.length + 1) ^ kt) && Vt x π && V true x tail
            else decide (π.length ≤ cf * (x.length + 1) ^ kf) && Vf x π && V false x tail
  refine ⟨V_np, C_tot, K_tot, fun x => ?_⟩
  have hx1 : 1 ≤ x.length + 1 := Nat.succ_pos x.length
  constructor
  · intro hLx
    obtain ⟨w, hw, hVw⟩ := (hNP x).mp hLx
    cases ha : a x.length
    · have hna : (!a x.length) = true := by simp only [ha]; rfl
      obtain ⟨π, hπ, hπ_ok⟩ := (hVf x).mp hna
      have hlen : (false :: (frameWord π ++ w)).length ≤ C_tot * (x.length + 1) ^ K_tot := by
        simp only [List.length_cons, List.length_append, frameWord_length]
        have hπ' : π.length ≤ (max ct cf) * (x.length + 1) ^ K_tot :=
          le_trans hπ (Nat.mul_le_mul (Nat.le_max_right ct cf)
            (Nat.pow_le_pow_right hx1 (le_trans (Nat.le_max_right kt kf) (Nat.le_max_left _ k))))
        have hw' : w.length ≤ c * (x.length + 1) ^ K_tot :=
          le_trans hw (Nat.mul_le_mul_left c (Nat.pow_le_pow_right hx1 (Nat.le_max_right _ k)))
        have h1p : 1 ≤ (x.length + 1) ^ K_tot := Nat.one_le_pow K_tot _ hx1
        dsimp only [C_tot]
        simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        omega
      refine ⟨false :: (frameWord π ++ w), hlen, ?_⟩
      simp only [V_np, unframeWord_frameWord, hw, decide_true,
        Bool.false_eq_true, ↓reduceIte, hπ, hπ_ok, ha ▸ hVw, Bool.and_self]
    · obtain ⟨π, hπ, hπ_ok⟩ := (hVt x).mp ha
      have hlen : (true :: (frameWord π ++ w)).length ≤ C_tot * (x.length + 1) ^ K_tot := by
        simp only [List.length_cons, List.length_append, frameWord_length]
        have hπ' : π.length ≤ (max ct cf) * (x.length + 1) ^ K_tot :=
          le_trans hπ (Nat.mul_le_mul (Nat.le_max_left ct cf)
            (Nat.pow_le_pow_right hx1 (le_trans (Nat.le_max_left kt kf) (Nat.le_max_left _ k))))
        have hw' : w.length ≤ c * (x.length + 1) ^ K_tot :=
          le_trans hw (Nat.mul_le_mul_left c (Nat.pow_le_pow_right hx1 (Nat.le_max_right _ k)))
        have h1p : 1 ≤ (x.length + 1) ^ K_tot := Nat.one_le_pow K_tot _ hx1
        dsimp only [C_tot]
        simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        omega
      refine ⟨true :: (frameWord π ++ w), hlen, ?_⟩
      simp only [V_np, unframeWord_frameWord, hw, decide_true,
        ↓reduceIte, hπ, hπ_ok, ha ▸ hVw, Bool.and_self]
  · rintro ⟨w, _, hw_ok⟩
    cases w with
    | nil => exact Bool.noConfusion hw_ok
    | cons b rest =>
        dsimp only [V_np] at hw_ok
        rcases hun : unframeWord rest with _ | ⟨π, tail⟩
        · rw [hun] at hw_ok; exact Bool.noConfusion hw_ok
        · rw [hun] at hw_ok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hw_ok
          rcases hw_ok with ⟨htail, hbranch⟩
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbranch
            rcases hbranch with ⟨⟨hπ, hVf_ok⟩, hV_ok⟩
            have hna : (!a x.length) = true := (hVf x).mpr ⟨π, hπ, hVf_ok⟩
            have ha : a x.length = false := by
              cases hb : a x.length with
              | false => rfl
              | true => rw [hb] at hna; exact Bool.noConfusion hna
            exact (hNP x).mpr ⟨tail, htail, ha ▸ hV_ok⟩
          · simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbranch
            rcases hbranch with ⟨⟨hπ, hVt_ok⟩, hV_ok⟩
            have ha : a x.length = true := (hVt x).mpr ⟨π, hπ, hVt_ok⟩
            exact (hNP x).mpr ⟨tail, htail, ha ▸ hV_ok⟩

/-- **Step 2 (`NP / 1 ↔ NP` Advice-Elimination Equivalence & `F9` Bridge, `[propext, Quot.sound]`):**
1. **Exact Equivalence (`↔`):** An `NP / 1` referee `(V, c, k, L)` compiles into an advice-free
   `NP` protocol (`AdviceFreeRegimeVerifier`) **if and only if** the regime bit admits a sound
   guard `RegimeGuardSound`.
2. **`NP ∩ coNP` & Eventually-Constant Advice Elimination:** Whenever `a` is `AdviceWitnessable`
   or stabilizes (`∃ N₀ b₀`), `NP / 1` collapses to `InPolyNP`, `MA / 1` collapses to `InPolyMA`,
   and (`F9`'s `inPolyO2P_Advice1_eventually_const_eliminates_advice`) `O_2^p / 1` collapses to `InPolyO2P`.
3. **`F9` `tableDuelRel` Connection:** Dropping Skeptic (`∀ v`) from `tableDuelRel` lets `allTrueTable`
   spoof unconditionally (`tableDuelRel_uncontested_spoofed_by_allTrue`), whereas Skeptic catches it. -/
theorem advice_elimination_iff_regime_decidable
    {V : Bool → Word → Word → Bool} {c k : Nat} {L : Word → Bool} :
    (AdviceFreeRegimeVerifier V c k L ↔
      ∃ guard : Word → Bool → Bool, RegimeGuardSound V c k L guard) ∧
    (∀ {a : Nat → Bool}, AdviceWitnessable a →
      (∀ x, L x = true ↔ ∃ w, w.length ≤ c * (x.length + 1) ^ k ∧ V (a x.length) x w = true) →
      InPolyNP L) ∧
    (∀ {a : Nat → Bool}, (∃ N₀ b₀, ∀ n ≥ N₀, a n = b₀) →
      (∀ x, L x = true ↔ ∃ w, w.length ≤ c * (x.length + 1) ^ k ∧ V (a x.length) x w = true) →
      InPolyNP L) ∧
    (∀ {L' : Word → Bool} {V' : Bool → Word → Word → Word → Bool} {a : Nat → Bool} {c₁ k₁ c₂ k₂ : Nat},
      (∀ x : Word,
        let mr := c₂ * (x.length + 1) ^ k₂
        (L' x = true → ∃ u, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧
          2 * 2 ^ mr ≤ 3 * ((wordsOfLen mr).filter fun r => V' (a x.length) x u r).length) ∧
        (L' x = false → ∀ u, u.length ≤ c₁ * (x.length + 1) ^ k₁ →
          3 * ((wordsOfLen mr).filter fun r => V' (a x.length) x u r).length ≤ 2 ^ mr)) →
      (∃ N₀ b₀, ∀ n ≥ N₀, a n = b₀) → InPolyMA L') ∧
    (∀ {L' : Word → Bool} {R : Bool → Word → Word → Word → Bool} {a : Nat → Bool} {c₁ k₁ c₂ k₂ : Nat},
      (∀ n : Nat,
        ∃ u v : Word,
          u.length ≤ c₁ * (n + 1) ^ k₁ ∧
          v.length ≤ c₂ * (n + 1) ^ k₂ ∧
          ∀ x : Word, x.length = n →
            (L' x = true → ∀ v' : Word, v'.length ≤ c₂ * (n + 1) ^ k₂ → R (a n) x u v' = true) ∧
            (L' x = false → ∀ u' : Word, u'.length ≤ c₁ * (n + 1) ^ k₁ → R (a n) x u' v = false)) →
      (∃ N₀ b₀, ∀ n ≥ N₀, a n = b₀) → InPolyO2P L') ∧
    (∀ (S : Nat) (x pkt_P pkt₀ : Word), prefixVarCount S ≤ x.length →
      (∀ T' : Word, T'.length = 2 ^ prefixVarCount S →
        wordLexLt T' (firstHardTable (prefixVarCount S) S) = true →
        (synthFormula (prefixVarCount S) S T').eval
          (ConstructiveKarpLipton.wordAssignment
            (circuitSelfReduce (packetCircuits pkt₀) (synthFormula (prefixVarCount S) S T'))) = true) →
      tableDuelRel S x (encodePair (allTrueTable (prefixVarCount S)) pkt_P) [] = true ∧
      (evalTable (prefixVarCount S) (firstHardTable (prefixVarCount S) S) (x.take (prefixVarCount S)) = false →
        tableDuelRel S x (encodePair (allTrueTable (prefixVarCount S)) pkt_P)
          (encodePair (firstHardTable (prefixVarCount S) S) pkt₀) = false)) := by
  refine ⟨⟨?_, ?_⟩, fun haw hNP => adviceWitnessable_eliminates_advice haw hNP, ?_, ?_,
    fun hR ⟨N₀, b₀, hconst⟩ =>
      inPolyO2P_Advice1_eventually_const_eliminates_advice hR N₀ b₀ hconst,
    fun S x pkt_P pkt₀ hm hC => tableDuelRel_uncontested_spoofed_by_allTrue S x pkt_P pkt₀ hm hC⟩
  · rintro ⟨V₀, hsub, _, hspec⟩
    let guard : Word → Bool → Bool := fun x b =>
      (wordsUpTo (c * (x.length + 1) ^ k)).any fun w => V₀ x (b :: w)
    refine ⟨guard, fun x => ⟨?_, ?_⟩⟩
    · intro hLx
      obtain ⟨w, hw_len, hw_pos, hw_ok⟩ := (hspec x).mp hLx
      cases w with
      | nil => exact False.elim (Nat.not_succ_le_zero 0 hw_pos)
      | cons b tail =>
          have htail : tail.length ≤ c * (x.length + 1) ^ k := Nat.le_of_succ_le_succ hw_len
          have hmem : tail ∈ wordsUpTo (c * (x.length + 1) ^ k) :=
            (mem_wordsUpTo_iff _ tail).mpr htail
          have hgb : guard x b = true := by
            dsimp only [guard]
            exact List.any_eq_true.mpr ⟨tail, hmem, hw_ok⟩
          exact ⟨b, tail, htail, hgb, hsub x b tail hw_ok⟩
    · intro hLx b _ _ hgb
      dsimp only [guard] at hgb
      obtain ⟨w', hw'_mem, hw'_ok⟩ := List.any_eq_true.mp hgb
      have hw'_len : w'.length ≤ c * (x.length + 1) ^ k := (mem_wordsUpTo_iff _ w').mp hw'_mem
      have htrue := (hspec x).mpr ⟨b :: w', Nat.succ_le_succ hw'_len, Nat.succ_pos _, hw'_ok⟩
      rw [htrue] at hLx
      exact Bool.noConfusion hLx
  · rintro ⟨guard, hg⟩
    let V₀ : Word → Word → Bool := fun x w =>
      match w with
      | [] => false
      | b :: tail => guard x b && V b x tail
    refine ⟨V₀, fun x b w hw => ?_, fun _ => rfl, fun x => ?_⟩
    · simp only [V₀, Bool.and_eq_true] at hw
      exact hw.2
    · constructor
      · intro hLx
        obtain ⟨b, w, hw, hgb, hVw⟩ := (hg x).1 hLx
        refine ⟨b :: w, Nat.succ_le_succ hw, Nat.succ_pos _, ?_⟩
        simp only [V₀, hgb, hVw, Bool.and_self]
      · rintro ⟨w, hw_len, hw_pos, hw_true⟩
        cases w with
        | nil => exact False.elim (Nat.not_succ_le_zero 0 hw_pos)
        | cons b tail =>
            simp only [V₀, Bool.and_eq_true] at hw_true
            cases hLx : L x with
            | true => rfl
            | false =>
                have htail : tail.length ≤ c * (x.length + 1) ^ k := Nat.le_of_succ_le_succ hw_len
                have hf := (hg x).2 hLx b tail htail hw_true.1
                rw [hf] at hw_true
                exact Bool.noConfusion hw_true.2
  · rintro a ⟨N₀, b₀, hconst⟩ hNP
    let finTable := (wordsUpTo N₀).filter L
    let V' : Word → Word → Bool := fun x w =>
      if x.length < N₀ then decide (x ∈ finTable) else V b₀ x w
    refine ⟨V', c, k, fun x => ?_⟩
    by_cases hx : x.length < N₀
    · have hmem_u : x ∈ wordsUpTo N₀ := (mem_wordsUpTo_iff N₀ x).mpr (Nat.le_of_lt hx)
      constructor
      · intro hLx
        refine ⟨[], Nat.zero_le _, ?_⟩
        simp only [V', hx, ↓reduceIte, decide_eq_true_eq, finTable, List.mem_filter, hmem_u, hLx, and_self]
      · rintro ⟨w, _, hw⟩
        simp only [V', hx, ↓reduceIte, decide_eq_true_eq, finTable, List.mem_filter] at hw
        exact hw.2
    · have hge : N₀ ≤ x.length := Nat.le_of_not_lt hx
      have ha : a x.length = b₀ := hconst x.length hge
      have hnp := hNP x
      rw [ha] at hnp
      simpa only [V', hx, ↓reduceIte] using hnp
  · rintro L' V' a c₁ k₁ c₂ k₂ hMA ⟨N₀, b₀, hconst⟩
    let finTable := (wordsUpTo N₀).filter L'
    let V₀ : Word → Word → Word → Bool := fun x u r =>
      if x.length < N₀ then decide (x ∈ finTable) else V' b₀ x u r
    refine ⟨V₀, c₁, k₁, c₂, k₂, fun x => ?_⟩
    let mr := c₂ * (x.length + 1) ^ k₂
    by_cases hx : x.length < N₀
    · have hmem_u : x ∈ wordsUpTo N₀ := (mem_wordsUpTo_iff N₀ x).mpr (Nat.le_of_lt hx)
      constructor
      · intro hLx
        refine ⟨[], Nat.zero_le _, ?_⟩
        have hself : (wordsOfLen mr).filter (fun r => V₀ x [] r) = wordsOfLen mr :=
          List.filter_eq_self.mpr fun r _ => by
            simp only [V₀, hx, ↓reduceIte, decide_eq_true_eq, finTable, List.mem_filter, hmem_u, hLx, and_self]
        rw [hself, wordsOfLen_length]
        exact Nat.mul_le_mul_right _ (Nat.le_succ 2)
      · intro hLx u _
        refine filter_false_le fun r => ?_
        simp only [V₀, hx, ↓reduceIte, decide_eq_false_iff_not, finTable, List.mem_filter, not_and]
        intro _; rw [hLx]; exact Bool.noConfusion
    · have hge : N₀ ≤ x.length := Nat.le_of_not_lt hx
      have ha : a x.length = b₀ := hconst x.length hge
      have hcongr : ∀ u, (wordsOfLen mr).filter (fun r => V₀ x u r) =
          (wordsOfLen mr).filter (fun r => V' (a x.length) x u r) := fun u =>
        List.filter_congr fun r _ => by simp only [V₀, hx, ↓reduceIte, ha]
      constructor
      · intro hLx
        obtain ⟨u, hu, hhits⟩ := (hMA x).1 hLx
        exact ⟨u, hu, by rw [hcongr u]; exact hhits⟩
      · intro hLx u hu
        rw [hcongr u]
        exact (hMA x).2 hLx u hu

/-- **Master `Node F10` Synthesis (`Chokepoint 2A`: `MA / 1 ⊄ SIZE(n^k)` & Exact Two-Step Gap):**
Combines `F10a` (Santhanam `2007` + constructive finite-window dichotomy), `F10b` (exact `1`-bit
advice threshold & `MA / 0` regime spoofing), `F10c` (`MA / 1 → NP / 1 → NP` PRG + advice-elimination
gap), and `F9` (`inPolyO2P_Advice1_eventually_const_eliminates_advice` &
`tableDuelRel_uncontested_spoofed_by_allTrue`). -/
theorem f10_chokepoint2a_santhanam_ma1_synthesis :
    (∀ k : Nat, ∃ L : Word → Bool, InPolyMA_Advice1 L ∧ ¬ InFixedPolySize L k) ∧
    (∀ c k : Nat,
      let n₀ := santhanamEasyWindowLen c k
      let q₀ := qbfPadLen ((n₀ + 1) ^ (k + 1))
      (hasCircuitBool tvQBF q₀ ((q₀ + 1) ^ (k + 5)) = true ∧
        InPolyMA_Advice1 (amKannanMerge SATCertificate.satWord (kannanWindowSlice k n₀)) ∧
        ¬ HasCircuitOfBitSize (amKannanMerge SATCertificate.satWord (kannanWindowSlice k n₀))
            (n₀ + 1) (c * (n₀ + 1 + 1) ^ k)) ∨
      (hasCircuitBool tvQBF q₀ ((q₀ + 1) ^ (k + 5)) = false ∧
        InPolyMA_Advice1 (amKannanMerge SATCertificate.satWord (santhanamHardSlice k)) ∧
        let Nstar := santhanamHardTargetLen k q₀
        santhanamHardAdvice k (Nstar + 1) = false ∧
        ¬ HasCircuitOfBitSize (amKannanMerge SATCertificate.satWord (santhanamHardSlice k))
            (Nstar + 1) (c * (Nstar + 1 + 1) ^ k))) ∧
    (∀ k : Nat, ∃ y₁ : Word,
      y₁.length = 2 ^ (k + 7) + 1 ∧
      tvQBF (y₁.take (santhanamUnpadLen y₁.length)) = false ∧
      santhanamHardSlice k y₁ = false ∧
      kannanSlice k y₁ = true) ∧
    (PolyTimePRGDerandomizesMA → ∀ k : Nat,
      ∃ L : Word → Bool, InPolyNP_Advice1 L ∧ ¬ InFixedPolySize L k) ∧
    (∀ {V : Bool → Word → Word → Bool} {c k : Nat} {L : Word → Bool},
      (AdviceFreeRegimeVerifier V c k L ↔
        ∃ guard : Word → Bool → Bool, RegimeGuardSound V c k L guard)) ∧
    (∀ {L' : Word → Bool} {R : Bool → Word → Word → Word → Bool} {a : Nat → Bool} {c₁ k₁ c₂ k₂ : Nat},
      (∀ n : Nat,
        ∃ u v : Word,
          u.length ≤ c₁ * (n + 1) ^ k₁ ∧
          v.length ≤ c₂ * (n + 1) ^ k₂ ∧
          ∀ x : Word, x.length = n →
            (L' x = true → ∀ v' : Word, v'.length ≤ c₂ * (n + 1) ^ k₂ → R (a n) x u v' = true) ∧
            (L' x = false → ∀ u' : Word, u'.length ≤ c₁ * (n + 1) ^ k₁ → R (a n) x u' v = false)) →
      (∃ N₀ b₀, ∀ n ≥ N₀, a n = b₀) → InPolyO2P L') := by
  refine ⟨santhanam_ma_advice1_circuit_lower_bound,
    constructive_santhanam_ma_advice1_window_dichotomy,
    fun k => by
      obtain ⟨y₁, h1, h2, h3, h4, _⟩ := (ma_zero_advice_regime_spoofing_obstruction k).2.2.1
      exact ⟨y₁, h1, h2, h3, h4⟩,
    prg_lifts_santhanam_to_np_advice1_lower_bound,
    fun {V c k L} => (@advice_elimination_iff_regime_decidable V c k L).1,
    fun hR ⟨N₀, b₀, hconst⟩ =>
      inPolyO2P_Advice1_eventually_const_eliminates_advice hR N₀ b₀ hconst⟩

end SanthanamF10c

end PNP.SanthanamMA1LowerBound
