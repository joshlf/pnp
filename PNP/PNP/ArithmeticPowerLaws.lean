import PNP.ArithmeticPower
import Mathlib.Tactic.Ring

/-!
# Exponentiation Laws and Explicit Exponential Domination (`PNP.ArithmeticPowerLaws`)

This module proves algebraic and monotonicity laws for `ArithmeticEvaluator.power`
in any `IΣ₁` model `V`, culminating in an explicit witness showing that `2^n`
eventually dominates every polynomial clock `c * (|testWord e n| + 1)^k` along
every channel `e < p`:

- Exponent and base laws (`power_add`, `power_mul`, `mul_power`,
  `power_base_mono`, `power_exp_mono`, `power_two_strict`), plus the elementary
  bounds `n < 2^n` (`self_lt_two_power`) and `m^2 ≤ 2^m` for `m ≥ 4`
  (`square_le_two_power`).
- Explicit domination witness `dominationWitness c k p = 2^(2(c + k + p + 2))`
  satisfying `p ≤ N` and `c * (N + 1)^k < 2^N` (`explicit_domination`), and its
  channel specialization (`channel_domination`, `explicit_channel_domination`)
  absorbing `|testWord e n| + 1 ≤ 2(n + 1)` via `c' = c * 2^k`.
- Uniform PA internalizations (`pa_power_add`, `pa_power_mul`,
  `pa_square_le_two_power`, `pa_channel_domination`,
  `pa_explicit_channel_domination`) ranging over arbitrary model parameters.
-/
namespace PNP.ArithmeticPowerLaws
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticEvaluator PNP.ArithmeticCoding PNP.WordNormalization
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Additive law of exponents: `a^(m + n) = a^m * a^n` in any `IΣ₁` model. -/
theorem power_add (a m n : V) : power a (m+n)=power a m*power a n := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih => simp [←add_assoc,ih,mul_assoc]

/-- Multiplicative law of exponents: `a^(m * n) = (a^m)^n`. -/
theorem power_mul (a m n : V) : power a (m*n)=power (power a m) n := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih => simp [mul_add,power_add,ih]

/-- Exponentiation distributes over multiplication of bases:
`(a * b)^n = a^n * b^n`. -/
theorem mul_power (a b n : V) : power (a*b) n=power a n*power b n := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih => simp [ih,mul_assoc,mul_left_comm,mul_comm]

/-- Monotonicity of `power` in the base: `a ≤ b` implies `a^n ≤ b^n`. -/
theorem power_base_mono {a b : V} (h : a≤b) (n : V) : power a n≤power b n := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih =>
    simp only [power_succ]
    exact _root_.mul_le_mul ih h (Arithmetic.zero_le _) (Arithmetic.zero_le _)

/-- Any base `a ≥ 1` has `1 ≤ a^n` for all `n`. -/
theorem one_le_power {a : V} (ha : 1≤a) (n : V) : 1≤power a n := by
  simpa using power_base_mono ha n

/-- Any positive base `a > 0` has `0 < a^n` for all `n`. -/
theorem power_pos {a : V} (ha : 0<a) (n : V) : 0<power a n :=
  (by norm_num : (0:V)<1).trans_le (one_le_power (pos_iff_one_le.mp ha) n)

/-- Monotonicity of `power` in the exponent for bases `a ≥ 1`. -/
theorem power_exp_mono {a m n : V} (ha : 1≤a) (h : m≤n) : power a m≤power a n := by
  obtain ⟨u,rfl⟩ := le_iff_exists_add.mp h
  rw [power_add]
  simpa using (Arithmetic.mul_le_mul_left (a := power a m) (one_le_power ha u))

/-- Strict monotonicity of `n ↦ 2^n` in any `IΣ₁` model. -/
theorem power_two_strict {m n : V} (h : m<n) : power 2 m<power 2 n := by
  have hmn : m+1≤n := lt_iff_succ_le.mp h
  have hp : 0<power (2:V) m := power_pos (by norm_num) m
  have hm : power (2:V) m<power 2 (m+1) := by
    rw [power_succ]
    simpa using (mul_lt_mul_of_pos_left (show (1:V)<2 by norm_num) hp)
  exact hm.trans_le (power_exp_mono (by norm_num) hmn)

/-- Strict exponential growth over the identity: `n < 2^n` for all `n` in `V`. -/
theorem self_lt_two_power (n : V) : n<power 2 n := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih =>
    rw [power_succ]
    have hp := power_pos (show (0:V)<2 by norm_num) n
    exact (lt_iff_succ_le.mp ih).trans_lt (by
      simpa using mul_lt_mul_of_pos_left (show (1:V)<2 by norm_num) hp)

/-- Quadratic bound `m^2 ≤ 2^m` for all `m ≥ 4` in `V`, proved by shifted
`IΣ₁` induction on `n = m - 4`. -/
theorem square_le_two_power (m : V) (hm : 4≤m) : m*m≤power 2 m := by
  have h : ∀ n : V, (n+4)*(n+4)≤power 2 (n+4) := by
    intro n
    induction n using ISigma1.sigma1_succ_induction
    · definability
    case zero =>
      have hf : (4:V)=(((0+1)+1)+1)+1 := by norm_num
      simp only [zero_add,hf,power_succ]
      norm_num
    case succ n ih =>
      have hp : power (2:V) (n+1+4)=power 2 (n+4)*2 := by
        rw [show n+1+4=(n+4)+1 by ac_rfl,power_succ]
      rw [hp]
      calc
        (n+1+4)*(n+1+4) ≤ (n+1+4)*(n+1+4)+(n*n+6*n+7) := le_self_add
        _ = ((n+4)*(n+4))*2 := by ring
        _ ≤ power 2 (n+4)*2 := Arithmetic.mul_le_mul_right ih
  obtain ⟨n,rfl⟩ := le_iff_exists_add.mp hm
  simpa [add_comm] using h n

/-- Exponent `m = 2 * (c + k + p + 2)` used to build the explicit domination
witness `dominationWitness c k p = 2^m`. -/
noncomputable def dominationExponent (c k p : V) : V := 2*(c+k+p+2)

/-- Explicit domination witness `N = 2^(2 * (c + k + p + 2))` satisfying
`p ≤ N` and `c * (N + 1)^k < 2^N`. -/
noncomputable def dominationWitness (c k p : V) : V := power 2 (dominationExponent c k p)

/-- Explicit exponential domination in any `IΣ₁` model: for `N = 2^m` with
`m = 2(c + k + p + 2)`, we have `p ≤ N` and `c * (N + 1)^k < 2^N`. The key
estimate bounds the exponent `c + (m + 1)k < m^2 ≤ 2^m = N`. -/
theorem explicit_domination (c k p : V) : p≤dominationWitness c k p ∧
    c*power (dominationWitness c k p+1) k < power 2 (dominationWitness c k p) := by
  let m := dominationExponent c k p
  let w := c+k+p+2
  have hmdef : m=2*w := rfl
  have hcw : c≤w := calc
    c≤c+k := le_self_add
    _≤c+k+p := le_self_add
    _≤w := le_self_add
  have hkw : k≤w := calc
    k≤c+k := le_add_self
    _≤c+k+p := le_self_add
    _≤w := le_self_add
  have hpw : p≤w := calc
    p≤c+k+p := le_add_self
    _≤w := le_self_add
  have hw : 2≤w := le_add_self
  have hm : 4≤m := by
    rw [hmdef]
    calc
      (4:V)=2*2 := by norm_num
      _≤2*w := Arithmetic.mul_le_mul_left hw
  have hp : p≤m := hpw.trans (by
    rw [hmdef]
    calc
      w=1*w := by simp
      _≤2*w := Arithmetic.mul_le_mul_right (show (1:V)≤2 by norm_num))
  have hpoly : c+(m+1)*k<m*m := by
    have hww : 0<w*w := mul_pos ((by norm_num : (0:V)<2).trans_le hw)
      ((by norm_num : (0:V)<2).trans_le hw)
    calc
      c+(m+1)*k ≤ w+(m+1)*w := add_le_add hcw (Arithmetic.mul_le_mul_left hkw)
      _ = (2*w+2)*w := by rw [hmdef]; ring
      _ ≤ (3*w)*w := Arithmetic.mul_le_mul_right (by
        calc
          2*w+2 ≤ 2*w+w := add_le_add (le_refl _) hw
          _ = 3*w := by ring)
      _ < 4*(w*w) := by
        rw [mul_assoc]
        exact mul_lt_mul_of_pos_right (by norm_num) hww
      _ = m*m := by rw [hmdef]; ring
  have hsmall : c+(m+1)*k<power 2 m := hpoly.trans_le (square_le_two_power m hm)
  have hn : power (2:V) m+1≤power 2 (m+1) := by
    rw [power_succ]
    simpa [mul_comm] using succ_le_double_of_pos (power_pos (show (0:V)<2 by norm_num) m)
  change p≤power 2 m ∧ c*power (power 2 m+1) k<power 2 (power 2 m)
  constructor
  · exact hp.trans (self_lt_two_power m).le
  · calc
      c*power (power 2 m+1) k ≤ power 2 c*power (power 2 (m+1)) k :=
        _root_.mul_le_mul (self_lt_two_power c).le (power_base_mono hn k)
          (Arithmetic.zero_le _) (Arithmetic.zero_le _)
      _ = power 2 (c+(m+1)*k) := by rw [←power_mul,←power_add]
      _ < power 2 (power 2 m) := power_two_strict hsmall

/-- Existential channel domination: for every channel `e < p` and polynomial
clock `(c, k)`, there exists `n ≥ p` such that
`c * (length (testWord e n) + 1)^k < 2^n`. The `length + 1` offset is absorbed
via `e ≤ n ⇒ e + n + 2 ≤ 2(n + 1)` and rescaling `c' = c * 2^k`. -/
theorem channel_domination (p e c k : V) (he : e<p) :
    ∃ n, p≤n ∧ c*power (length (testWord e n)+1) k<power 2 n := by
  let n := dominationWitness (c*power 2 k) k p
  obtain ⟨hn,hdom⟩ := explicit_domination (c*power 2 k) k p
  refine ⟨n,hn,lt_of_le_of_lt ?_ hdom⟩
  have hlen : length (testWord e n)+1≤2*(n+1) := by
    rw [length_testWord]
    have hen : e≤n := he.le.trans hn
    calc
      e+n+1+1 ≤ n+n+1+1 := add_le_add (add_le_add (add_le_add hen (le_refl _)) (le_refl _)) (le_refl _)
      _ = 2*(n+1) := by ring
  calc
    c*power (length (testWord e n)+1) k ≤ c*power (2*(n+1)) k :=
      Arithmetic.mul_le_mul_left (power_base_mono hlen k)
    _ = (c*power 2 k)*power (n+1) k := by rw [mul_power,mul_assoc]

/-- Explicit witness form of `channel_domination`: fixes `c' = c * 2^k`,
`m = 2(c' + k + p + 2)`, and `N = 2^m`. -/
theorem explicit_channel_domination (p e c k : V) (he : e<p) :
    p≤dominationWitness (c*power 2 k) k p ∧
    c*power (length (testWord e (dominationWitness (c*power 2 k) k p))+1) k <
      power 2 (dominationWitness (c*power 2 k) k p) := by
  let n := dominationWitness (c*power 2 k) k p
  obtain ⟨hn,hdom⟩ := explicit_domination (c*power 2 k) k p
  refine ⟨hn,lt_of_le_of_lt ?_ hdom⟩
  have hlen : length (testWord e n)+1≤2*(n+1) := by
    rw [length_testWord]
    have hen : e≤n := he.le.trans hn
    calc
      e+n+1+1 ≤ n+n+1+1 := add_le_add (add_le_add (add_le_add hen (le_refl _)) (le_refl _)) (le_refl _)
      _ = 2*(n+1) := by ring
  calc
    c*power (length (testWord e n)+1) k ≤ c*power (2*(n+1)) k :=
      Arithmetic.mul_le_mul_left (power_base_mono hlen k)
    _ = (c*power 2 k)*power (n+1) k := by rw [mul_power,mul_assoc]

/-- Uniform PA theorem exhibiting the exact domination witness
`n = 2^(2(c * 2^k + k + p + 2))` for all `e < p` and arbitrary model parameters
`p, e, c, k`. -/
theorem pa_explicit_channel_domination : Peano ⊢
    (“∀ p e c k z, e<p → !powerDef z k 2 →
      ∃ n, !powerDef n (2*(c*z+k+p+2)) 2 ∧ p≤n ∧ ∃ x l q t,
      !testWordDef x e n ∧ !WordNormalization.lengthDef l x ∧ !powerDef q k (l+1) ∧
      !powerDef t n 2 ∧ c*q<t” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simpa [models_iff,Semiformula.eval_substs,Matrix.fun_eq_vec_two,
    Matrix.fun_eq_vec_three,numeral_eq_natCast,dominationWitness,dominationExponent] using
    (explicit_channel_domination (V:=M))

/-- PA theorem for the additive exponent law `a^(m + n) = a^m * a^n`. -/
theorem pa_power_add : Peano ⊢
    (“∀ a m n u v, !powerDef u m a → !powerDef v n a → !powerDef (u*v) (m+n) a” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff,Semiformula.eval_substs,Matrix.fun_eq_vec_three]
  exact fun a m n => (power_add a m n).symm

/-- PA theorem for the multiplicative exponent law `(a^m)^n = a^(m * n)`. -/
theorem pa_power_mul : Peano ⊢
    (“∀ a m n u v, !powerDef u m a → !powerDef v n u → !powerDef v (m*n) a” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff,Semiformula.eval_substs,Matrix.fun_eq_vec_three]
  exact fun a m n => (power_mul a m n).symm

/-- PA theorem for the elementary quadratic-vs-exponential bound
`4 ≤ m → m^2 ≤ 2^m`. -/
theorem pa_square_le_two_power : Peano ⊢
    (“∀ m z, 4≤m → !powerDef z m 2 → m*m≤z” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simpa [models_iff,Semiformula.eval_substs,Matrix.fun_eq_vec_three,numeral_eq_natCast] using
    (square_le_two_power (V:=M))

/-- PA theorem for existential channel domination over arbitrary model
parameters `p, e, c, k`. -/
theorem pa_channel_domination : Peano ⊢
    (“∀ p e c k, e<p → ∃ n, p≤n ∧ ∃ x l q t,
      !testWordDef x e n ∧ !WordNormalization.lengthDef l x ∧ !powerDef q k (l+1) ∧
      !powerDef t n 2 ∧ c*q<t” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simpa [models_iff,Semiformula.eval_substs,Matrix.fun_eq_vec_two,
    Matrix.fun_eq_vec_three,numeral_eq_natCast] using (channel_domination (V:=M))

end PNP.ArithmeticPowerLaws
