/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Lutz90ResourceCategoryAndBanachCore
import PNP.SATCertificate

/-!
# Lutz (1990) Resource-Bounded Measure, Compositional Cost Engine, and Smallness of `P` and `SPARSE`

This module formalizes the pure-`ℚ` resource-bounded measure theory and complexity-class smallness
theorems for `P` and `SPARSE` of Jack H. Lutz (1990),
*"Category and Measure in Complexity Classes"*, *SIAM Journal on Computing* **19**(6):1100–1131
(`doi:10.1137/0219076`). Circuit-size abundance (`SIZE_B2`) and Category ≠ Measure orthogonality
(`M_zero` / `M_one`) are proved in the companion module `PNP.Lutz90CircuitAndOrthogonalityCore`.

## Contents

1. **Compositional `ResExpr` Cost Engine (`Bounded`):**
   - Structural value-and-cost rules (`Bounded.var`, `Bounded.add`, `Bounded.sub`, `Bounded.mul`,
     `Bounded.div`, `Bounded.mod`, `Bounded.pow`, `Bounded.log2`, `Bounded.ite`, `Bounded.letIn`,
     `Bounded.loop`, `Bounded.tmEval`, `Bounded.ratDivNat`) shared across this module and
     `PNP.Lutz90CircuitAndOrthogonalityCore`.
2. **Pure-`ℚ` Resource-Bounded Martingales & Non-Triviality (Section 1):**
   - Exact pure-`ℚ` martingales `Martingale` (`0 ≤ d w`, `2 * d w = d (w ++ [false]) + d (w ++ [true])`),
     success `Succeeds d A`, `IsMeasureZero Δ X`, `IsMeasureOne Δ X`, finite union closure,
     monotonicity across resource bounds, and exact finite-truncation dyadic/rational combiners
     (`truncSumMart`, `logSumRat` / `mkLogTruncSumMartingale`).
   - Greedy martingale avoidance (`lutz90_measure_nonempty`, `lutz90_e_not_p_measure_zero`,
     `lutz90_exp_not_p2_measure_zero`, `lutz90_espace_not_pspace_measure_zero`) showing that
     `E`, `EXP`, and `ESPACE` do not have `p`-, `p_2`-, or `pspace`-measure zero, respectively.
3. **Flagship Theorem 2A — `P` and `SPARSE` Are `p`-Meager and `p`-Measure Zero (Section 2):**
   - `lutz90_inP_p_meager_and_measure_zero`: `PNP.SATCertificate.InP` (decided by concrete
     `PNP.BinaryMachine.Program`s) is both `p`-meager and `p`-measure zero, proved via
     fuel-capped universal simulation (`ResExpr.tmEval`) and a finite-truncation dyadic martingale.
   - `lutz90_sparse_p_meager_and_measure_zero`: `SPARSE` is both `p`-meager (setting all `2^n`
     strings at length `n` to `true` via `linearSlicePad true` to defeat `(n + 1)^c + c`) and
     `p`-measure zero (via the exact closed-form `(3/2, 1/2)` bias martingale `3^{#false(w)} / 2^{|w|}`).
   - Combined packaging `lutz90_p_and_sparse_meager_and_measure_zero`.
-/

set_option autoImplicit false

namespace PNP.Lutz90CategoryVsMeasureAndCircuitCore

open PNP.Lutz90ResourceCategoryAndBanachCore

private theorem natSize0 : (0 : Nat).size = 0 := rfl
private theorem natSize1 : (1 : Nat).size = 1 := rfl
private theorem natSize2 : (2 : Nat).size = 2 := rfl
private theorem natSize3 : (3 : Nat).size = 2 := rfl
private theorem two_pos_nat : 0 < 2 := Nat.zero_lt_two
private theorem one_lt_two_nat : 1 < 2 := Nat.lt_succ_self 1
private theorem two_pow_2_eq : (2 : Nat) ^ 2 = 4 := rfl
private theorem two_pow_3_eq : (2 : Nat) ^ 3 = 8 := rfl
private theorem two_pow_4_eq : (2 : Nat) ^ 4 = 16 := rfl
private theorem two_pow_5_eq : (2 : Nat) ^ 5 = 32 := rfl
private theorem two_pow_8_eq : (2 : Nat) ^ 8 = 256 := rfl
private theorem rat_two_pos : (0 : Rat) < 2 := by exact_mod_cast two_pos_nat
private theorem rat_two_pow_pos (n : Nat) : (0 : Rat) < (2 : Rat) ^ n := pow_pos rat_two_pos n
private theorem rat_two_pow_ne_zero (n : Nat) : (2 : Rat) ^ n ≠ 0 := ne_of_gt (rat_two_pow_pos n)
private theorem rat_nat_two_pow_pos (n : Nat) : (0 : Rat) < ((2 ^ n : Nat) : Rat) :=
  Nat.cast_pos.mpr (Nat.pow_pos two_pos_nat)
private theorem rat_nat_two_pow_ne_zero (n : Nat) : ((2 ^ n : Nat) : Rat) ≠ 0 :=
  ne_of_gt (rat_nat_two_pow_pos n)
private theorem max_add_le_iff' {a b k c : Nat} : max a b + k ≤ c ↔ a + k ≤ c ∧ b + k ≤ c := by omega
private theorem max_add_add_le_iff' {a b k1 k2 c : Nat} :
    (max a b + k1) + k2 ≤ c ↔ a + (k1 + k2) ≤ c ∧ b + (k1 + k2) ≤ c := by omega
private theorem sq_add_two_eq (a b : Nat) :
    (a + 1 + (b + 1)) * (a + 1 + (b + 1)) = (a + b + 2) ^ 2 := by
  rw [Nat.pow_two, show a + 1 + (b + 1) = a + b + 2 by omega]
private theorem sq_add_one_eq (a : Nat) : (a + 1) * (a + 1) = (a + 1) ^ 2 := (Nat.pow_two _).symm
private theorem cube_eq_mul_mul (k : Nat) : k ^ 3 = k * k * k := by rw [Nat.pow_succ, Nat.pow_two]
private theorem nat_pow2_mul2 (n : Nat) : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
private theorem four_rat_eq : (4 : Rat) = 2 * 2 := by exact_mod_cast (rfl : 4 = 2 * 2)
private theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right two_pos_nat h
local macro "max_omega" : tactic =>
  `(tactic| (simp only [max_add_le_iff', max_add_add_le_iff', Nat.max_le]; (repeat' apply And.intro); all_goals omega))
local macro "bs_omega" : tactic =>
  `(tactic| (simp only [Val.bitSize, natSize0, natSize1, natSize2, natSize3]; omega))
local macro "bs_max" : tactic =>
  `(tactic| (simp only [Val.bitSize, natSize0, natSize1, natSize2, natSize3]; max_omega))

/-- Projection helper for `.ite` value. -/
private theorem evalExpr_ite_fst (c t e : ResExpr) (env : List Val) :
    (evalExpr (.ite c t e) env).1 =
      if (evalExpr c env).1.asBool then (evalExpr t env).1 else (evalExpr e env).1 := by
  simp only [evalExpr]; split_ifs <;> rfl

/-- Projection helper for `.ite` time cost. -/
private theorem evalExpr_ite_time (c t e : ResExpr) (env : List Val) :
    (evalExpr (.ite c t e) env).2.1 =
      (evalExpr c env).2.1 +
      (if (evalExpr c env).1.asBool then (evalExpr t env).2.1 else (evalExpr e env).2.1) + 1 := by
  simp only [evalExpr]; split_ifs <;> rfl

/-- Projection helper for `.ite` space cost. -/
private theorem evalExpr_ite_space (c t e : ResExpr) (env : List Val) :
    (evalExpr (.ite c t e) env).2.2 =
      max (evalExpr c env).2.2
        (if (evalExpr c env).1.asBool then (evalExpr t env).2.2 else (evalExpr e env).2.2) + 1 := by
  simp only [evalExpr]; split_ifs <;> rfl

/-- Projection helper for `.letIn` value. -/
private theorem evalExpr_letIn_fst (e1 e2 : ResExpr) (env : List Val) :
    (evalExpr (.letIn e1 e2) env).1 = (evalExpr e2 ((evalExpr e1 env).1 :: env)).1 := rfl

/-- Projection helper for `.letIn` time cost. -/
private theorem evalExpr_letIn_time (e1 e2 : ResExpr) (env : List Val) :
    (evalExpr (.letIn e1 e2) env).2.1 =
      (evalExpr e1 env).2.1 + (evalExpr e2 ((evalExpr e1 env).1 :: env)).2.1 + 1 := rfl

/-- Projection helper for `.letIn` space cost. -/
private theorem evalExpr_letIn_space (e1 e2 : ResExpr) (env : List Val) :
    (evalExpr (.letIn e1 e2) env).2.2 =
      max (evalExpr e1 env).2.2 (evalExpr e2 ((evalExpr e1 env).1 :: env)).2.2 + 1 := rfl

/-- Compositional value-and-cost judgment for `ResExpr`: `evalExpr e env` returns `v` within time `T`
and peak space `S`. -/
def Bounded (e : ResExpr) (env : List Val) (v : Val) (T S : Nat) : Prop :=
  (evalExpr e env).1 = v ∧ (evalExpr e env).2.1 ≤ T ∧ (evalExpr e env).2.2 ≤ S

/-- Monotonicity of `Bounded` in time and space budgets. -/
theorem Bounded.mono {e : ResExpr} {env : List Val} {v : Val} {T S T' S' : Nat}
    (h : Bounded e env v T S) (hT : T ≤ T') (hS : S ≤ S') : Bounded e env v T' S' :=
  ⟨h.1, Nat.le_trans h.2.1 hT, Nat.le_trans h.2.2 hS⟩

/-- Cost-and-value rule for `.constNat`. -/
theorem Bounded.constNat (n : Nat) (env : List Val) :
    Bounded (.constNat n) env (.nat n) (n.size + 2) (max (Val.envBitSize env) (n.size + 1) + 1) :=
  ⟨rfl, le_refl _, le_refl _⟩

/-- Cost-and-value rule for `.constBool`. -/
theorem Bounded.constBool (b : Bool) (env : List Val) :
    Bounded (.constBool b) env (.bool b) 1 (max (Val.envBitSize env) 1 + 1) :=
  ⟨rfl, le_refl _, le_refl _⟩

/-- Cost-and-value rule for `.constBits`. -/
theorem Bounded.constBits (bs : Prefix) (env : List Val) :
    Bounded (.constBits bs) env (.bits bs) (bs.length + 1)
      (max (Val.envBitSize env) (bs.length + 1) + 1) :=
  ⟨rfl, le_refl _, le_refl _⟩

/-- Cost-and-value rule for `.var`. -/
theorem Bounded.var {k : Nat} {env : List Val} {v : Val}
    (hv : env.getD k (Val.nat 0) = v) :
    Bounded (.var k) env v (v.bitSize + 1) (max (Val.envBitSize env) v.bitSize + 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [evalExpr, hv] <;> exact le_refl _

/-- Cost-and-value rule for `.mkPair`. -/
theorem Bounded.mkPair {a b : ResExpr} {env : List Val} {va vb : Val} {ta sa tb sb : Nat}
    (ha : Bounded a env va ta sa) (hb : Bounded b env vb tb sb) :
    Bounded (.mkPair a b) env (.pair va vb) (ta + tb + 1)
      (max (max sa sb) (max (Val.envBitSize env) (va.bitSize + vb.bitSize + 1)) + 1) := by
  simp only [Bounded, evalExpr, ha.1, hb.1, Val.bitSize] at ha hb ⊢
  exact ⟨trivial, by omega, by omega⟩

/-- Cost-and-value rule for `.fst`. -/
theorem Bounded.fst {e : ResExpr} {env : List Val} {va vb : Val} {t s : Nat}
    (h : Bounded e env (.pair va vb) t s) :
    Bounded (.fst e) env va (t + 1) (max s (max (Val.envBitSize env) va.bitSize) + 1) := by
  simp only [Bounded, evalExpr, h.1, Val.projFst] at h ⊢
  exact ⟨trivial, by omega, by omega⟩

/-- Cost-and-value rule for `.snd`. -/
theorem Bounded.snd {e : ResExpr} {env : List Val} {va vb : Val} {t s : Nat}
    (h : Bounded e env (.pair va vb) t s) :
    Bounded (.snd e) env vb (t + 1) (max s (max (Val.envBitSize env) vb.bitSize) + 1) := by
  simp only [Bounded, evalExpr, h.1, Val.projSnd] at h ⊢
  exact ⟨trivial, by omega, by omega⟩

/-- Cost-and-value rule for `.add`. -/
theorem Bounded.add {a b : ResExpr} {env : List Val} {x y ta sa tb sb : Nat}
    (ha : Bounded a env (.nat x) ta sa) (hb : Bounded b env (.nat y) tb sb) :
    Bounded (.add a b) env (.nat (x + y)) (ta + tb + (x + y).size + 2)
      (max (max sa sb) (max (Val.envBitSize env) ((x + y).size + 1)) + 1) := by
  simp only [Bounded, evalExpr, ha.1, hb.1, Val.asNat, Val.bitSize] at ha hb ⊢
  exact ⟨trivial, by omega, by omega⟩

/-- Cost-and-value rule for `.sub`. -/
theorem Bounded.sub {a b : ResExpr} {env : List Val} {x y ta sa tb sb : Nat}
    (ha : Bounded a env (.nat x) ta sa) (hb : Bounded b env (.nat y) tb sb) :
    Bounded (.sub a b) env (.nat (x - y)) (ta + tb + x.size + y.size + 3)
      (max (max sa sb) (max (Val.envBitSize env) ((x - y).size + 1)) + 1) := by
  simp only [Bounded, evalExpr, ha.1, hb.1, Val.asNat, Val.bitSize] at ha hb ⊢
  exact ⟨trivial, by omega, by omega⟩

/-- Cost-and-value rule for `.mul`. -/
theorem Bounded.mul {a b : ResExpr} {env : List Val} {x y ta sa tb sb : Nat}
    (ha : Bounded a env (.nat x) ta sa) (hb : Bounded b env (.nat y) tb sb) :
    Bounded (.mul a b) env (.nat (x * y)) (ta + tb + (x.size + y.size + 2) ^ 2 + 1)
      (max (max sa sb) (max (Val.envBitSize env) ((x * y).size + 1)) + 1) := by
  simp only [Bounded, evalExpr, ha.1, hb.1, Val.asNat, Val.bitSize] at ha hb ⊢
  refine ⟨trivial, ?_, by omega⟩
  rw [sq_add_two_eq]; omega

/-- Cost-and-value rule for `.div`. -/
theorem Bounded.div {a b : ResExpr} {env : List Val} {x y ta sa tb sb : Nat}
    (ha : Bounded a env (.nat x) ta sa) (hb : Bounded b env (.nat y) tb sb) :
    Bounded (.div a b) env (.nat (x / y)) (ta + tb + (x.size + y.size + 2) ^ 2 + 1)
      (max (max sa sb) (max (Val.envBitSize env) ((x / y).size + 1)) + 1) := by
  simp only [Bounded, evalExpr, ha.1, hb.1, Val.asNat, Val.bitSize] at ha hb ⊢
  refine ⟨trivial, ?_, by omega⟩
  rw [sq_add_two_eq]; omega

/-- Cost-and-value rule for `.mod`. -/
theorem Bounded.mod {a b : ResExpr} {env : List Val} {x y ta sa tb sb : Nat}
    (ha : Bounded a env (.nat x) ta sa) (hb : Bounded b env (.nat y) tb sb) :
    Bounded (.mod a b) env (.nat (x % y)) (ta + tb + (x.size + y.size + 2) ^ 2 + 1)
      (max (max sa sb) (max (Val.envBitSize env) ((x % y).size + 1)) + 1) := by
  simp only [Bounded, evalExpr, ha.1, hb.1, Val.asNat, Val.bitSize] at ha hb ⊢
  refine ⟨trivial, ?_, by omega⟩
  rw [sq_add_two_eq]; omega

/-- Cost-and-value rule for `.log2`. -/
theorem Bounded.log2 {a : ResExpr} {env : List Val} {x ta sa : Nat}
    (ha : Bounded a env (.nat x) ta sa) :
    Bounded (.log2 a) env (.nat (Nat.log 2 x)) (ta + x.size + 2)
      (max sa (max (Val.envBitSize env) ((Nat.log 2 x).size + 1)) + 1) := by
  simp only [Bounded, evalExpr, ha.1, Val.asNat, Val.bitSize] at ha ⊢
  exact ⟨trivial, by omega, by omega⟩

/-- Cost-and-value rule for `.pow`. -/
theorem Bounded.pow {a b : ResExpr} {env : List Val} {x y ta sa tb sb : Nat}
    (ha : Bounded a env (.nat x) ta sa) (hb : Bounded b env (.nat y) tb sb) :
    Bounded (.pow a b) env (.nat (x ^ y)) (ta + tb + (y + 1) * ((x ^ y).size + 2) + 1)
      (max (max sa sb) (max (Val.envBitSize env) ((x ^ y).size + 1)) + 1) := by
  simp only [Bounded, evalExpr, ha.1, hb.1, Val.asNat, Val.bitSize] at ha hb ⊢
  refine ⟨trivial, ?_, by omega⟩
  rw [Nat.add_assoc ((x ^ y).size) 1 1]; omega

/-- Cost-and-value rule for `.eqNat`. -/
theorem Bounded.eqNat {a b : ResExpr} {env : List Val} {x y ta sa tb sb : Nat}
    (ha : Bounded a env (.nat x) ta sa) (hb : Bounded b env (.nat y) tb sb) :
    Bounded (.eqNat a b) env (.bool (x == y)) (ta + tb + x.size + y.size + 3)
      (max (max sa sb) (max (Val.envBitSize env) 1) + 1) := by
  simp only [Bounded, evalExpr, ha.1, hb.1, Val.asNat, Val.bitSize] at ha hb ⊢
  exact ⟨trivial, by omega, by omega⟩

/-- Cost-and-value rule for `.leNat`. -/
theorem Bounded.leNat {a b : ResExpr} {env : List Val} {x y ta sa tb sb : Nat}
    (ha : Bounded a env (.nat x) ta sa) (hb : Bounded b env (.nat y) tb sb) :
    Bounded (.leNat a b) env (.bool (decide (x ≤ y))) (ta + tb + x.size + y.size + 3)
      (max (max sa sb) (max (Val.envBitSize env) 1) + 1) := by
  simp only [Bounded, evalExpr, ha.1, hb.1, Val.asNat, Val.bitSize] at ha hb ⊢
  exact ⟨trivial, by omega, by omega⟩

/-- Cost-and-value rule for `.ltNat`. -/
theorem Bounded.ltNat {a b : ResExpr} {env : List Val} {x y ta sa tb sb : Nat}
    (ha : Bounded a env (.nat x) ta sa) (hb : Bounded b env (.nat y) tb sb) :
    Bounded (.ltNat a b) env (.bool (decide (x < y))) (ta + tb + x.size + y.size + 3)
      (max (max sa sb) (max (Val.envBitSize env) 1) + 1) := by
  simp only [Bounded, evalExpr, ha.1, hb.1, Val.asNat, Val.bitSize] at ha hb ⊢
  exact ⟨trivial, by omega, by omega⟩

/-- Cost-and-value rule for `.unpairFst`. -/
theorem Bounded.unpairFst {a : ResExpr} {env : List Val} {x ta sa : Nat}
    (ha : Bounded a env (.nat x) ta sa) :
    Bounded (.unpairFst a) env (.nat (Nat.unpair x).1) (ta + (x.size + 1) ^ 2 + 1)
      (max sa (max (Val.envBitSize env) ((Nat.unpair x).1.size + 1)) + 1) := by
  simp only [Bounded, evalExpr, ha.1, Val.asNat, Val.bitSize] at ha ⊢
  refine ⟨trivial, ?_, by omega⟩
  rw [sq_add_one_eq]; omega

/-- Cost-and-value rule for `.unpairSnd`. -/
theorem Bounded.unpairSnd {a : ResExpr} {env : List Val} {x ta sa : Nat}
    (ha : Bounded a env (.nat x) ta sa) :
    Bounded (.unpairSnd a) env (.nat (Nat.unpair x).2) (ta + (x.size + 1) ^ 2 + 1)
      (max sa (max (Val.envBitSize env) ((Nat.unpair x).2.size + 1)) + 1) := by
  simp only [Bounded, evalExpr, ha.1, Val.asNat, Val.bitSize] at ha ⊢
  refine ⟨trivial, ?_, by omega⟩
  rw [sq_add_one_eq]; omega

/-- Cost-and-value rule for `.notBool`. -/
theorem Bounded.notBool {a : ResExpr} {env : List Val} {b : Bool} {ta sa : Nat}
    (ha : Bounded a env (.bool b) ta sa) :
    Bounded (.notBool a) env (.bool (!b)) (ta + 1) (max sa (max (Val.envBitSize env) 1) + 1) := by
  simp only [Bounded, evalExpr, ha.1, Val.asBool] at ha ⊢
  exact ⟨trivial, by omega, by omega⟩

/-- Cost-and-value rule for `.orBool`. -/
theorem Bounded.orBool {a b : ResExpr} {env : List Val} {x y : Bool} {ta sa tb sb : Nat}
    (ha : Bounded a env (.bool x) ta sa) (hb : Bounded b env (.bool y) tb sb) :
    Bounded (.orBool a b) env (.bool (x || y)) (ta + tb + 1)
      (max (max sa sb) (max (Val.envBitSize env) 1) + 1) := by
  simp only [Bounded, evalExpr, ha.1, hb.1, Val.asBool] at ha hb ⊢
  exact ⟨trivial, by omega, by omega⟩

/-- Cost-and-value rule for `.eqBool`. -/
theorem Bounded.eqBool {a b : ResExpr} {env : List Val} {x y : Bool} {ta sa tb sb : Nat}
    (ha : Bounded a env (.bool x) ta sa) (hb : Bounded b env (.bool y) tb sb) :
    Bounded (.eqBool a b) env (.bool (x == y)) (ta + tb + 1)
      (max (max sa sb) (max (Val.envBitSize env) 1) + 1) := by
  simp only [Bounded, evalExpr, ha.1, hb.1, Val.asBool] at ha hb ⊢
  exact ⟨trivial, by omega, by omega⟩

/-- Cost-and-value rule for `.bitsLen`. -/
theorem Bounded.bitsLen {a : ResExpr} {env : List Val} {w : Prefix} {ta sa : Nat}
    (ha : Bounded a env (.bits w) ta sa) :
    Bounded (.bitsLen a) env (.nat w.length) (ta + w.length + 1)
      (max sa (max (Val.envBitSize env) (w.length.size + 1)) + 1) := by
  simp only [Bounded, evalExpr, ha.1, Val.asBits, Val.bitSize] at ha ⊢
  exact ⟨trivial, by omega, by omega⟩

/-- Cost-and-value rule for `.bitAt`. -/
theorem Bounded.bitAt {a b : ResExpr} {env : List Val} {w : Prefix} {i ta sa tb sb : Nat}
    (ha : Bounded a env (.bits w) ta sa) (hb : Bounded b env (.nat i) tb sb) :
    Bounded (.bitAt a b) env (.bool (w.getD i false)) (ta + tb + w.length + 1)
      (max (max sa sb) (max (Val.envBitSize env) 1) + 1) := by
  simp only [Bounded, evalExpr, ha.1, hb.1, Val.asBits, Val.asNat] at ha hb ⊢
  exact ⟨trivial, by omega, by omega⟩

/-- Cost-and-value rule for `.appendBit`. -/
theorem Bounded.appendBit {a b : ResExpr} {env : List Val} {w : Prefix} {x : Bool} {ta sa tb sb : Nat}
    (ha : Bounded a env (.bits w) ta sa) (hb : Bounded b env (.bool x) tb sb) :
    Bounded (.appendBit a b) env (.bits (w ++ [x])) (ta + tb + w.length + 2)
      (max (max sa sb) (max (Val.envBitSize env) (w.length + 2)) + 1) := by
  simp only [Bounded, evalExpr, ha.1, hb.1, Val.asBits, Val.asBool, Val.bitSize,
    List.length_append, List.length_singleton] at ha hb ⊢
  exact ⟨trivial, by omega, by omega⟩

/-- Cost-and-value rule for `.appendRep`. -/
theorem Bounded.appendRep {a b c : ResExpr} {env : List Val} {w : Prefix} {n : Nat} {x : Bool}
    {ta sa tb sb tc sc : Nat} (ha : Bounded a env (.bits w) ta sa)
    (hb : Bounded b env (.nat n) tb sb) (hc : Bounded c env (.bool x) tc sc) :
    Bounded (.appendRep a b c) env (.bits (w ++ List.replicate n x)) (ta + tb + tc + w.length + n + 1)
      (max (max sa (max sb sc)) (max (Val.envBitSize env) (w.length + n + 1)) + 1) := by
  simp only [Bounded, evalExpr, ha.1, hb.1, hc.1, Val.asBits, Val.asNat, Val.asBool, Val.bitSize,
    List.length_append, List.length_replicate] at ha hb hc ⊢
  exact ⟨trivial, by omega, by omega⟩

/-- Cost-and-value rule for `.natToWordE`. -/
theorem Bounded.natToWordE {a : ResExpr} {env : List Val} {x ta sa : Nat}
    (ha : Bounded a env (.nat x) ta sa) :
    Bounded (.natToWordE a) env (.bits (natToWord x)) (ta + x.size + 2)
      (max sa (max (Val.envBitSize env) ((natToWord x).length + 1)) + 1) := by
  simp only [Bounded, evalExpr, ha.1, Val.asNat, Val.bitSize] at ha ⊢
  exact ⟨trivial, by omega, by omega⟩

/-- Cost-and-value rule for `.tmEval`. -/
theorem Bounded.tmEval {a b c : ResExpr} {env : List Val} {e fl ta sa tb sb tc sc : Nat}
    {x : Word} (ha : Bounded a env (.nat e) ta sa) (hb : Bounded b env (.bits x) tb sb)
    (hc : Bounded c env (.nat fl) tc sc) :
    let v := match PNP.BinaryMachine.evalCode e x fl with
      | none => Val.pair (Val.bool false) (Val.bool false)
      | some ans => Val.pair (Val.bool true) (Val.bool ans)
    Bounded (.tmEval a b c) env v (ta + tb + tc + (e.size + x.length + fl + 1) * (fl + 1) + 1)
      (max (max sa (max sb sc)) (max (Val.envBitSize env) (max (e.size + x.length + fl + 1) 3)) + 1) := by
  intro v
  have hv_bs : v.bitSize = 3 := by dsimp only [v]; cases PNP.BinaryMachine.evalCode e x fl <;> rfl
  simp only [Bounded, evalExpr, ha.1, hb.1, hc.1, Val.asNat, Val.asBits] at ha hb hc ⊢
  refine ⟨rfl, by omega, ?_⟩
  change max (max _ (max _ _)) (max (Val.envBitSize env) (max _ v.bitSize)) + 1 ≤ _
  rw [hv_bs]; omega

/-- Bit-size bound for dividing two natural numbers in `ℚ`:
for `b > 0`, `(Val.rat ((a : Rat) / (b : Rat))).bitSize ≤ a.size + b.size + 2`. -/
theorem rat_div_nat_bitSize_le (a b : Nat) (hb : 0 < b) :
    (Val.rat ((a : Rat) / (b : Rat))).bitSize ≤ a.size + b.size + 2 := by
  set q : Rat := (a : Rat) / (b : Rat)
  have hEq : (q.num : Int) * (b : Int) = (a : Int) * (q.den : Int) := by
    have hq : (q.num : Rat) / (q.den : Rat) = (a : Rat) / (b : Rat) := by
      rw [Rat.num_div_den]
    have hd0 : (q.den : Rat) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hdb : (b : Rat) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
    have hcross : ((q.num : Int) * (b : Int) : Rat) = ((a : Int) * (q.den : Int) : Rat) := by
      push_cast; exact (div_eq_div_iff hd0 hdb).mp hq
    exact_mod_cast hcross
  have habs := congrArg Int.natAbs hEq
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
  have hden_le : q.den ≤ b := by
    have hdvd : q.den ∣ q.num.natAbs * b := ⟨a, by rw [habs, Nat.mul_comm]⟩
    exact Nat.le_of_dvd hb (q.reduced.symm.dvd_of_dvd_mul_left hdvd)
  have hnum_le : q.num.natAbs ≤ a := by
    have hprod : q.num.natAbs * b ≤ a * b := by
      rw [habs]; exact Nat.mul_le_mul_left a hden_le
    exact Nat.le_of_mul_le_mul_right hprod hb
  have hsz_n : q.num.natAbs.size ≤ a.size := Nat.size_le_size hnum_le
  have hsz_d : q.den.size ≤ b.size := Nat.size_le_size hden_le
  bs_omega

/-- Cost-and-value rule for `.ratDivNat`. -/
theorem Bounded.ratDivNat {a b : ResExpr} {env : List Val} {num den ta sa tb sb : Nat}
    (hden : den ≠ 0) (ha : Bounded a env (.nat num) ta sa) (hb : Bounded b env (.nat den) tb sb) :
    Bounded (.ratDivNat a b) env (.rat ((num : Rat) / (den : Rat)))
      (ta + tb + (num.size + den.size + 2) ^ 2 + 1)
      (max (max sa sb) (max (Val.envBitSize env) (num.size + den.size + 2)) + 1) := by
  simp only [Bounded, evalExpr, ha.1, hb.1, Val.asNat, Val.bitSize, hden, ↓reduceIte] at ha hb ⊢
  have hsq : (num.size + 1 + (den.size + 1)) * (num.size + 1 + (den.size + 1)) =
      (num.size + den.size + 2) ^ 2 := sq_add_two_eq num.size den.size
  have hbs := rat_div_nat_bitSize_le num den (Nat.pos_of_ne_zero hden)
  simp only [Val.bitSize] at hbs
  exact ⟨trivial, by omega, by omega⟩

/-- Cost-and-value rule for `.letIn`. -/
theorem Bounded.letIn {e1 e2 : ResExpr} {env : List Val} {v1 v2 : Val} {t1 s1 t2 s2 : Nat}
    (h1 : Bounded e1 env v1 t1 s1) (h2 : Bounded e2 (v1 :: env) v2 t2 s2) :
    Bounded (.letIn e1 e2) env v2 (t1 + t2 + 1) (max s1 s2 + 1) := by
  have ht1 := h1.2.1; have hs1 := h1.2.2; have ht2 := h2.2.1; have hs2 := h2.2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [evalExpr_letIn_fst, h1.1]; exact h2.1
  · rw [evalExpr_letIn_time, h1.1]; omega
  · rw [evalExpr_letIn_space, h1.1]; omega

/-- Cost-and-value rule for `.ite`. -/
theorem Bounded.ite {c t e : ResExpr} {env : List Val} {b : Bool} {v : Val}
    {tc sc tt st te se : Nat}
    (hc : Bounded c env (.bool b) tc sc)
    (ht : b = true → Bounded t env v tt st)
    (he : b = false → Bounded e env v te se) :
    Bounded (.ite c t e) env v (tc + max tt te + 1) (max sc (max st se) + 1) := by
  have htc := hc.2.1; have hsc := hc.2.2
  cases hb : b
  · have h := he hb
    have hte := h.2.1; have hse := h.2.2
    refine ⟨by rw [evalExpr_ite_fst, hc.1, hb]; exact h.1,
      by rw [evalExpr_ite_time, hc.1, hb]; simp only [Val.asBool, Bool.false_eq_true, ↓reduceIte]; omega,
      by rw [evalExpr_ite_space, hc.1, hb]; simp only [Val.asBool, Bool.false_eq_true, ↓reduceIte]; omega⟩
  · have h := ht hb
    have htt := h.2.1; have hst := h.2.2
    refine ⟨by rw [evalExpr_ite_fst, hc.1, hb]; exact h.1,
      by rw [evalExpr_ite_time, hc.1, hb]; simp only [Val.asBool, ↓reduceIte]; omega,
      by rw [evalExpr_ite_space, hc.1, hb]; simp only [Val.asBool, ↓reduceIte]; omega⟩

/-- Cost-and-value rule for `.loop` over a fold invariant `Inv`. -/
theorem Bounded.loop {α : Type} {nExpr initExpr body : ResExpr} {env : List Val}
    {N tn sn ti si : Nat} {init : α} (encode : α → Val) (step : Nat → α → α)
    (Inv : Nat → α → Prop) (T S : Nat)
    (hn : Bounded nExpr env (.nat N) tn sn)
    (hi : Bounded initExpr env (encode init) ti si)
    (hInv0 : Inv 0 init) (hs0 : max sn si ≤ S) (hinit_bs : (encode init).bitSize ≤ S)
    (hstep : ∀ j a, j < N → Inv j a →
      Inv (j + 1) (step j a) ∧
      Bounded body (Val.nat j :: encode a :: env) (encode (step j a)) T S ∧
      (encode (step j a)).bitSize ≤ S) :
    Bounded (.loop nExpr initExpr body) env
      (encode ((List.range N).foldl (fun a j => step j a) init))
      (tn + ti + 2 + N * (T + 1)) (max S (Val.envBitSize env) + 1) := by
  have hgo : ∀ rem j a tAcc sAcc, j + rem = N → Inv j a → sAcc ≤ S → (encode a).bitSize ≤ S →
      (iterLoopEval (fun k acc => evalExpr body (Val.nat k :: acc :: env))
        rem j (encode a) tAcc sAcc).1 =
        encode ((List.range rem).foldl (fun acc r => step (j + r) acc) a) ∧
      (iterLoopEval (fun k acc => evalExpr body (Val.nat k :: acc :: env))
        rem j (encode a) tAcc sAcc).2.1 ≤ tAcc + rem * (T + 1) + 1 ∧
      (iterLoopEval (fun k acc => evalExpr body (Val.nat k :: acc :: env))
        rem j (encode a) tAcc sAcc).2.2 ≤ S := by
    intro rem
    induction rem with
    | zero =>
      intro j a tAcc sAcc _ _ hs _
      simp only [iterLoopEval, List.range_zero, List.foldl_nil, Nat.zero_mul, Nat.add_zero]
      exact ⟨trivial, le_refl _, by omega⟩
    | succ r ih =>
      intro j a tAcc sAcc hsum hInv hs _
      obtain ⟨hInv', ⟨hv, ht, hsp⟩, hbs'⟩ := hstep j a (by omega) hInv
      simp only [iterLoopEval, hv]
      obtain ⟨h1, h2, h3⟩ := ih (j + 1) (step j a)
        (tAcc + (evalExpr body (Val.nat j :: encode a :: env)).2.1 + 1)
        (max sAcc (max (evalExpr body (Val.nat j :: encode a :: env)).2.2 (encode (step j a)).bitSize))
        (by omega) hInv' (by omega) hbs'
      have hfold : (List.range (r + 1)).foldl (fun acc x => step (j + x) acc) a =
          (List.range r).foldl (fun acc x => step (j + 1 + x) acc) (step j a) := by
        rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
        simp only [Nat.add_zero]
        congr 1; funext acc x; rw [show j + (x + 1) = j + 1 + x by omega]
      refine ⟨h1.trans (congrArg encode hfold.symm), ?_, h3⟩
      have hmul : (r + 1) * (T + 1) = r * (T + 1) + (T + 1) := Nat.succ_mul r (T + 1)
      omega
  have h0 := hgo N 0 init
    ((evalExpr nExpr env).2.1 + (evalExpr initExpr env).2.1 + 1)
    (max (evalExpr nExpr env).2.2 (evalExpr initExpr env).2.2)
    (by omega) hInv0 (by have := hn.2.2; have := hi.2.2; omega) hinit_bs
  have hfold0 : (List.range N).foldl (fun acc r => step (0 + r) acc) init =
      (List.range N).foldl (fun acc r => step r acc) init := by
    congr 1; funext acc r; simp
  simp only [Bounded, evalExpr, hn.1, hi.1, Val.asNat]
  exact ⟨h0.1.trans (congrArg encode hfold0), by have := hn.2.1; have := hi.2.1; omega, by omega⟩

private theorem size_le_pow {x p m : Nat} (hx : x ≤ 2 ^ p) (hp : p < m) : x.size ≤ m :=
  Nat.size_le.mpr (Nat.lt_of_le_of_lt hx (Nat.pow_lt_pow_right one_lt_two_nat hp))

private theorem two_pow_size_le (p : Nat) : (2 ^ p).size ≤ p + 1 :=
  Nat.size_le.mpr (Nat.pow_lt_pow_right one_lt_two_nat (Nat.lt_succ_self p))

private theorem bVarN {k x T S : Nat} {env : List Val}
    (hv : env.getD k (Val.nat 0) = .nat x)
    (hT : x.size + 2 ≤ T := by omega) (hS1 : Val.envBitSize env + 1 ≤ S := by omega)
    (hS2 : x.size + 2 ≤ S := by omega) :
    Bounded (.var k) env (.nat x) T S :=
  (Bounded.var hv).mono (by bs_omega) (by bs_max)

private theorem bVarB {k T S : Nat} {w : Prefix} {env : List Val}
    (hv : env.getD k (Val.nat 0) = .bits w)
    (hT : w.length + 2 ≤ T := by omega) (hS1 : Val.envBitSize env + 1 ≤ S := by omega)
    (hS2 : w.length + 2 ≤ S := by omega) :
    Bounded (.var k) env (.bits w) T S :=
  (Bounded.var hv).mono (by bs_omega) (by bs_max)

private theorem bConstN (n : Nat) (env : List Val) {T S : Nat}
    (hT : n.size + 2 ≤ T := by bs_omega) (hS1 : Val.envBitSize env + 1 ≤ S := by omega)
    (hS2 : n.size + 2 ≤ S := by bs_omega) :
    Bounded (.constNat n) env (.nat n) T S :=
  (Bounded.constNat n env).mono hT (max_add_le_iff'.mpr ⟨hS1, hS2⟩)

private theorem bBitsLenV {k T S : Nat} {w : Prefix} {env : List Val}
    (hv : env.getD k (Val.nat 0) = .bits w)
    (hT : 2 * w.length + 3 ≤ T := by omega) (hS1 : Val.envBitSize env + 2 ≤ S := by omega)
    (hS2 : w.length + 3 ≤ S := by omega) (hS3 : w.length.size + 2 ≤ S := by omega) :
    Bounded (.bitsLen (.var k)) env (.nat w.length) T S :=
  (Bounded.bitsLen (Bounded.var hv)).mono (by bs_omega) (by bs_max)

private theorem bFstBool {k T S : Nat} {b1 b2 : Bool} {env : List Val}
    (hv : env.getD k (Val.nat 0) = .pair (.bool b1) (.bool b2))
    (hT : 5 ≤ T := by omega) (hS1 : Val.envBitSize env + 2 ≤ S := by omega) (hS2 : 5 ≤ S := by omega) :
    Bounded (.fst (.var k)) env (.bool b1) T S :=
  (Bounded.fst (Bounded.var hv)).mono (by bs_omega) (by bs_max)

private theorem bSndBool {k T S : Nat} {b1 b2 : Bool} {env : List Val}
    (hv : env.getD k (Val.nat 0) = .pair (.bool b1) (.bool b2))
    (hT : 5 ≤ T := by omega) (hS1 : Val.envBitSize env + 2 ≤ S := by omega) (hS2 : 5 ≤ S := by omega) :
    Bounded (.snd (.var k)) env (.bool b2) T S :=
  (Bounded.snd (Bounded.var hv)).mono (by bs_omega) (by bs_max)

private theorem bLtVar {k1 k2 x1 x2 T S : Nat} {env : List Val}
    (h1 : env.getD k1 (Val.nat 0) = .nat x1) (h2 : env.getD k2 (Val.nat 0) = .nat x2)
    (hT : 2 * x1.size + 2 * x2.size + 7 ≤ T := by omega) (hS1 : Val.envBitSize env + 3 ≤ S := by omega)
    (hS2 : x1.size + 4 ≤ S := by omega) (hS3 : x2.size + 4 ≤ S := by omega) :
    Bounded (.ltNat (.var k1) (.var k2)) env (.bool (decide (x1 < x2))) T S :=
  (Bounded.ltNat (Bounded.var h1) (Bounded.var h2)).mono (by bs_omega) (by bs_max)

/-- Elementary rational upper bound: every `q : Rat` satisfies `q ≤ q.num.natAbs`. -/
private theorem rat_le_natAbs (q : Rat) : q ≤ (q.num.natAbs : Rat) := by
  have h1 : q.num ≤ (q.num.natAbs : Int) := Int.le_natAbs
  have h2 : (q.num : Rat) ≤ (q.num.natAbs : Rat) := by
    have := (Int.cast_le (R := Rat)).mpr h1
    simpa using this
  have h3 : (1 : Rat) ≤ (q.den : Rat) := by exact_mod_cast q.den_pos
  have h4 : (0 : Rat) < (q.den : Rat) := by exact_mod_cast q.den_pos
  conv_lhs => rw [← Rat.num_div_den q]
  rw [div_le_iff₀ h4]
  have hnn : (0 : Rat) ≤ (q.num.natAbs : Rat) := Nat.cast_nonneg _
  exact le_trans h2 (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h3 hnn)

/-- Elementary strict rational upper bound: `q < (q.num.natAbs + 1 : Nat)`. -/
private theorem rat_lt_natAbs_succ (q : Rat) : q < ((q.num.natAbs + 1 : Nat) : Rat) := by
  have h := rat_le_natAbs q
  push_cast
  exact lt_of_le_of_lt h (lt_add_one _)

/-! ## Section 1: Pure-`ℚ` Resource-Bounded Martingales & Non-Triviality -/

/-- Exact pure-`ℚ` martingale on finite binary prefixes: nonnegative with exact average
conservation `2 * d w = d (w ++ [false]) + d (w ++ [true])`. -/
structure Martingale where
  d : Prefix → Rat
  nonneg : ∀ w : Prefix, 0 ≤ d w
  conservation : ∀ w : Prefix, 2 * d w = d (w ++ [false]) + d (w ++ [true])

/-- A martingale `d : Prefix → Rat` belongs to the resource class `Δ` iff it is computed by a
concrete `ResExpr` receiving `w` at `var 0` within `Δ.Bounds c dExp w.length`. -/
def InMartingaleClass (Δ : ResourceBound) (d : Prefix → Rat) : Prop :=
  ∃ (prog : ResExpr) (c dExp : Nat),
    ∀ w : Prefix,
      evalVal prog [Val.bits w] = Val.rat (d w) ∧
      Δ.Bounds c dExp w.length (evalTime prog [Val.bits w]) (evalSpace prog [Val.bits w])

/-- Monotonicity of `InMartingaleClass` from `p` to `p2`. -/
theorem inMartingaleClass_p_to_p2 {d : Prefix → Rat}
    (hd : InMartingaleClass .p d) : InMartingaleClass .p2 d := by
  rcases hd with ⟨prog, c, dExp, heval⟩
  exact ⟨prog, c + dExp, 1, fun w => ⟨(heval w).1, ResourceBound.bounds_p_to_p2 (heval w).2⟩⟩

/-- Monotonicity of `InMartingaleClass` from `p` to `pspace`. -/
theorem inMartingaleClass_p_to_pspace {d : Prefix → Rat}
    (hd : InMartingaleClass .p d) : InMartingaleClass .pspace d := by
  rcases hd with ⟨prog, c, dExp, heval⟩
  exact ⟨prog, c, dExp, fun w => ⟨(heval w).1, ResourceBound.bounds_p_to_pspace (heval w).2⟩⟩

/-- A martingale `d` succeeds on `A ∈ {0, 1}^ω` iff its capital along prefixes of `A` is unbounded. -/
def Succeeds (d : Prefix → Rat) (A : CantorSeq) : Prop :=
  ∀ M : Nat, ∃ m : Nat, (M : Rat) ≤ d (charPrefix A m)

/-- Equivalent rational-threshold characterization of `Succeeds`. -/
theorem succeeds_iff_rat (d : Prefix → Rat) (A : CantorSeq) :
    Succeeds d A ↔ ∀ M : Rat, ∃ m : Nat, M ≤ d (charPrefix A m) := by
  constructor
  · intro h M
    obtain ⟨m, hm⟩ := h M.num.natAbs
    exact ⟨m, le_trans (rat_le_natAbs M) hm⟩
  · intro h M
    exact h (M : Rat)

/-- `X` has `Δ`-measure zero iff there is a `Δ`-computable martingale succeeding on every `A ∈ X`. -/
def IsMeasureZero (Δ : ResourceBound) (X : Set CantorSeq) : Prop :=
  ∃ d : Martingale, InMartingaleClass Δ d.d ∧ ∀ A ∈ X, Succeeds d.d A

/-- `X` has `Δ`-measure one iff its complement `Xᶜ` has `Δ`-measure zero. -/
def IsMeasureOne (Δ : ResourceBound) (X : Set CantorSeq) : Prop :=
  IsMeasureZero Δ Xᶜ

/-- Downward closure of `IsMeasureZero`. -/
theorem isMeasureZero_subset {Δ : ResourceBound} {X Y : Set CantorSeq}
    (hXY : X ⊆ Y) (hY : IsMeasureZero Δ Y) : IsMeasureZero Δ X := by
  rcases hY with ⟨d, hd, hsuc⟩
  exact ⟨d, hd, fun A hA => hsuc A (hXY hA)⟩

/-- Monotonicity of `IsMeasureZero` from `p` to `p2`. -/
theorem isMeasureZero_p_to_p2 {X : Set CantorSeq} (hX : IsMeasureZero .p X) :
    IsMeasureZero .p2 X := by
  rcases hX with ⟨d, hd, hsuc⟩
  exact ⟨d, inMartingaleClass_p_to_p2 hd, hsuc⟩

/-- Monotonicity of `IsMeasureZero` from `p` to `pspace`. -/
theorem isMeasureZero_p_to_pspace {X : Set CantorSeq} (hX : IsMeasureZero .p X) :
    IsMeasureZero .pspace X := by
  rcases hX with ⟨d, hd, hsuc⟩
  exact ⟨d, inMartingaleClass_p_to_pspace hd, hsuc⟩

/-- Bit-size bound for adding two rationals:
`(Val.rat (q1 + q2)).bitSize ≤ 2 * (Val.rat q1).bitSize + 2 * (Val.rat q2).bitSize + 4`. -/
private theorem rat_add_bitSize_le (q1 q2 : Rat) :
    (Val.rat (q1 + q2)).bitSize ≤
      2 * (Val.rat q1).bitSize + 2 * (Val.rat q2).bitSize + 4 := by
  have hmul_sz : ∀ a b : Nat, (a * b).size ≤ a.size + b.size := by
    intro a b
    apply Nat.size_le.mpr
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)
  have hadd_sz : ∀ a b : Nat, (a + b).size ≤ max a.size b.size + 1 := by
    intro a b
    apply Nat.size_le.mpr
    have ha : a < 2 ^ max a.size b.size :=
      Nat.lt_of_lt_of_le (Nat.lt_size_self a) (pow2_mono (le_max_left _ _))
    have hb : b < 2 ^ max a.size b.size :=
      Nat.lt_of_lt_of_le (Nat.lt_size_self b) (pow2_mono (le_max_right _ _))
    rw [Nat.pow_succ]; omega
  have hEq : ((q1 + q2).num : Int) * ((q1.den * q2.den : Nat) : Int) =
      (q1.num * (q2.den : Int) + q2.num * (q1.den : Int)) * ((q1 + q2).den : Int) := by
    have hq : ((q1 + q2).num : Rat) / ((q1 + q2).den : Rat) =
        ((q1.num * (q2.den : Int) + q2.num * (q1.den : Int) : Int) : Rat) /
        ((q1.den * q2.den : Nat) : Rat) := by
      rw [Rat.num_div_den]
      have hd1 : (q1.den : Rat) ≠ 0 := Nat.cast_ne_zero.mpr q1.den_nz
      have hd2 : (q2.den : Rat) ≠ 0 := Nat.cast_ne_zero.mpr q2.den_nz
      conv_lhs => rw [← Rat.num_div_den q1, ← Rat.num_div_den q2]
      rw [div_add_div _ _ hd1 hd2, mul_comm (q1.den : Rat) (q2.num : Rat)]
      push_cast; rfl
    have hd0 : ((q1 + q2).den : Rat) ≠ 0 := Nat.cast_ne_zero.mpr (q1 + q2).den_nz
    have hd12 : ((q1.den * q2.den : Nat) : Rat) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero q1.den_nz q2.den_nz)
    have hcross : (((q1 + q2).num : Int) * ((q1.den * q2.den : Nat) : Int) : Rat) =
        ((q1.num * (q2.den : Int) + q2.num * (q1.den : Int)) * ((q1 + q2).den : Int) : Rat) := by
      have hcr := (div_eq_div_iff hd0 hd12).mp hq; push_cast at hcr ⊢; exact hcr
    exact_mod_cast hcross
  have habs := congrArg Int.natAbs hEq
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
  have hden_le : (q1 + q2).den ≤ q1.den * q2.den := by
    have hdvd : (q1 + q2).den ∣ (q1 + q2).num.natAbs * (q1.den * q2.den) :=
      ⟨(q1.num * (q2.den : Int) + q2.num * (q1.den : Int)).natAbs, by rw [habs, Nat.mul_comm]⟩
    have hcop : Nat.Coprime (q1 + q2).den (q1 + q2).num.natAbs := (q1 + q2).reduced.symm
    exact Nat.le_of_dvd (Nat.mul_pos q1.den_pos q2.den_pos) (hcop.dvd_of_dvd_mul_left hdvd)
  have hnum_le : (q1 + q2).num.natAbs ≤ q1.num.natAbs * q2.den + q2.num.natAbs * q1.den := by
    have htri : (q1.num * (q2.den : Int) + q2.num * (q1.den : Int)).natAbs ≤
        q1.num.natAbs * q2.den + q2.num.natAbs * q1.den := by
      calc (q1.num * (q2.den : Int) + q2.num * (q1.den : Int)).natAbs
          ≤ (q1.num * (q2.den : Int)).natAbs + (q2.num * (q1.den : Int)).natAbs :=
            Int.natAbs_add_le _ _
        _ = q1.num.natAbs * q2.den + q2.num.natAbs * q1.den := by simp [Int.natAbs_mul]
    have hprod : (q1 + q2).num.natAbs * (q1.den * q2.den) ≤
        (q1.num.natAbs * q2.den + q2.num.natAbs * q1.den) * (q1.den * q2.den) := by
      calc (q1 + q2).num.natAbs * (q1.den * q2.den)
          = (q1.num * (q2.den : Int) + q2.num * (q1.den : Int)).natAbs * (q1 + q2).den := habs
        _ ≤ (q1.num.natAbs * q2.den + q2.num.natAbs * q1.den) * (q1.den * q2.den) :=
            Nat.mul_le_mul htri hden_le
    exact Nat.le_of_mul_le_mul_right hprod (Nat.mul_pos q1.den_pos q2.den_pos)
  have hsz_d : (q1 + q2).den.size ≤ q1.den.size + q2.den.size :=
    Nat.le_trans (Nat.size_le_size hden_le) (hmul_sz _ _)
  have hsz_n : (q1 + q2).num.natAbs.size ≤
      max (q1.num.natAbs.size + q2.den.size) (q2.num.natAbs.size + q1.den.size) + 1 := by
    have h1 := Nat.size_le_size hnum_le
    have h2 := hadd_sz (q1.num.natAbs * q2.den) (q2.num.natAbs * q1.den)
    have h3 := hmul_sz q1.num.natAbs q2.den
    have h4 := hmul_sz q2.num.natAbs q1.den
    omega
  bs_omega

private theorem ratAdd_eval_bounds (p1 p2 : ResExpr) (d1 d2 : Martingale) (w : Prefix)
    (hv1 : evalVal p1 [Val.bits w] = Val.rat (d1.d w))
    (hv2 : evalVal p2 [Val.bits w] = Val.rat (d2.d w))
    {B : Nat} (hwl : w.length + 1 ≤ B)
    (hS1 : evalSpace p1 [Val.bits w] ≤ B) (hS2 : evalSpace p2 [Val.bits w] ≤ B) :
    evalVal (.ratAdd p1 p2) [Val.bits w] = Val.rat (d1.d w + d2.d w) ∧
    evalTime (.ratAdd p1 p2) [Val.bits w] ≤
      evalTime p1 [Val.bits w] + evalTime p2 [Val.bits w] + 4 * (B * B) + 1 ∧
    evalSpace (.ratAdd p1 p2) [Val.bits w] ≤ 4 * B + 5 := by
  have hb1 : (Val.rat (d1.d w)).bitSize ≤ B :=
    Nat.le_trans (by have := evalVal_bitSize_le_evalSpace p1 [Val.bits w]; rw [hv1] at this; exact this) hS1
  have hb2 : (Val.rat (d2.d w)).bitSize ≤ B :=
    Nat.le_trans (by have := evalVal_bitSize_le_evalSpace p2 [Val.bits w]; rw [hv2] at this; exact this) hS2
  have hsum_bs := rat_add_bitSize_le (d1.d w) (d2.d w)
  simp only [evalVal] at hv1 hv2
  refine ⟨?_, ?_, ?_⟩
  · simp only [evalVal, evalExpr, hv1, hv2]; rfl
  · simp only [evalTime, evalExpr, hv1, hv2]
    have hq : ((Val.rat (d1.d w)).bitSize + (Val.rat (d2.d w)).bitSize) *
        ((Val.rat (d1.d w)).bitSize + (Val.rat (d2.d w)).bitSize) ≤ 4 * (B * B) := by
      calc _ ≤ (2 * B) * (2 * B) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * (B * B) := by
            rw [Nat.mul_assoc 2, Nat.mul_left_comm B 2 B, ← Nat.mul_assoc 2 2, show 2 * 2 = 4 from rfl]
    omega
  · simp only [evalSpace, evalExpr, Val.envBitSize, Val.bitSize, Nat.add_zero, hv1, hv2]
    change max (max (evalSpace p1 [Val.bits w]) (evalSpace p2 [Val.bits w]))
      (max (w.length + 1) (Val.rat (d1.d w + d2.d w)).bitSize) + 1 ≤ _
    max_omega

/-- Finite union closure of `IsMeasureZero`: if `X` and `Y` have `Δ`-measure zero, so does `X ∪ Y`,
witnessed by the pointwise sum martingale `d₁ + d₂`. -/
theorem isMeasureZero_union {Δ : ResourceBound} {X Y : Set CantorSeq}
    (hX : IsMeasureZero Δ X) (hY : IsMeasureZero Δ Y) : IsMeasureZero Δ (X ∪ Y) := by
  rcases hX with ⟨d1, ⟨p1, c1, e1, h1⟩, hs1⟩
  rcases hY with ⟨d2, ⟨p2, c2, e2, h2⟩, hs2⟩
  let dSum : Martingale := {
    d := fun w => d1.d w + d2.d w
    nonneg := fun w => add_nonneg (d1.nonneg w) (d2.nonneg w)
    conservation := fun w => by
      calc 2 * (d1.d w + d2.d w) = 2 * d1.d w + 2 * d2.d w := mul_add 2 _ _
        _ = (d1.d (w ++ [false]) + d1.d (w ++ [true])) +
            (d2.d (w ++ [false]) + d2.d (w ++ [true])) := by rw [d1.conservation w, d2.conservation w]
        _ = _ := add_add_add_comm _ _ _ _
  }
  let prog : ResExpr := .ratAdd p1 p2
  refine ⟨dSum, ?_, ?_⟩
  · cases Δ with
    | p =>
      let cM := max c1 c2 + 1
      let eM := max e1 e2 + 1
      refine ⟨prog, 6 * cM * cM + 10, 2 * eM, fun w => ?_⟩
      obtain ⟨hv1, ht1, hs1'⟩ := h1 w
      obtain ⟨hv2, ht2, hs2'⟩ := h2 w
      set M := (w.length + 1) ^ eM
      set B := cM * M
      have hpow1 : (w.length + 1) ^ e1 ≤ M := Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [eM]; omega)
      have hpow2 : (w.length + 1) ^ e2 ≤ M := Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [eM]; omega)
      have hM_pos : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hwl_le : w.length + 1 ≤ B := by
        have h1M : w.length + 1 ≤ M := by
          simpa using Nat.pow_le_pow_right (Nat.succ_pos w.length) (show 1 ≤ eM by dsimp only [eM]; omega)
        exact Nat.le_trans h1M (Nat.le_mul_of_pos_left _ (by dsimp only [cM]; omega))
      have hB1 : evalTime p1 [Val.bits w] ≤ B := Nat.le_trans ht1 (Nat.mul_le_mul (by dsimp only [cM]; omega) hpow1)
      have hB2 : evalTime p2 [Val.bits w] ≤ B := Nat.le_trans ht2 (Nat.mul_le_mul (by dsimp only [cM]; omega) hpow2)
      have hS1 : evalSpace p1 [Val.bits w] ≤ B := Nat.le_trans hs1' (Nat.mul_le_mul (by dsimp only [cM]; omega) hpow1)
      have hS2 : evalSpace p2 [Val.bits w] ≤ B := Nat.le_trans hs2' (Nat.mul_le_mul (by dsimp only [cM]; omega) hpow2)
      obtain ⟨hval, htP, hsP⟩ := ratAdd_eval_bounds p1 p2 d1 d2 w hv1 hv2 hwl_le hS1 hS2
      have hBsq : B * B = cM * cM * (w.length + 1) ^ (2 * eM) := by
        have hsq : M * M = (w.length + 1) ^ (2 * eM) := by rw [← Nat.pow_add, Nat.two_mul]
        dsimp only [B]
        rw [Nat.mul_assoc cM M _, Nat.mul_left_comm M cM M, ← Nat.mul_assoc cM cM _, hsq]
      have hB_le : B ≤ B * B := by
        calc B = 1 * B := (Nat.one_mul B).symm
          _ ≤ B * B := Nat.mul_le_mul_right B (Nat.mul_pos (by dsimp only [cM]; omega) hM_pos)
      have hMM : 1 ≤ (w.length + 1) ^ (2 * eM) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hrhs : (6 * cM * cM + 10) * (w.length + 1) ^ (2 * eM) =
          6 * (B * B) + 10 * (w.length + 1) ^ (2 * eM) := by
        calc (6 * cM * cM + 10) * (w.length + 1) ^ (2 * eM)
            = (6 * (cM * cM) + 10) * (w.length + 1) ^ (2 * eM) := by rw [Nat.mul_assoc 6 cM cM]
          _ = 6 * (B * B) + 10 * (w.length + 1) ^ (2 * eM) := by
              rw [Nat.add_mul, Nat.mul_assoc 6 (cM * cM), hBsq]
      dsimp only [prog, ResourceBound.Bounds]
      exact ⟨hval, by omega, by omega⟩
    | p2 =>
      let cM := max c1 c2 + 1
      let eM := max e1 e2 + 1
      refine ⟨prog, 2 * cM + 10, eM, fun w => ?_⟩
      obtain ⟨hv1, ht1, hs1'⟩ := h1 w
      obtain ⟨hv2, ht2, hs2'⟩ := h2 w
      set L := (Nat.log 2 (w.length + 2) + 1) ^ eM
      set B := 2 ^ (cM * L)
      have hL_pos : 1 ≤ L := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hlog_le_L : Nat.log 2 (w.length + 2) + 1 ≤ L := by
        simpa using Nat.pow_le_pow_right (Nat.succ_pos (Nat.log 2 (w.length + 2)))
          (show 1 ≤ eM by dsimp only [eM]; omega)
      have hwl_le : w.length + 1 ≤ B :=
        Nat.le_trans (add_one_le_two_pow_log_succ w.length)
          (pow2_mono (Nat.le_trans hlog_le_L
            (Nat.le_mul_of_pos_left L (by dsimp only [cM]; omega))))
      have h1L : c1 * (Nat.log 2 (w.length + 2) + 1) ^ e1 ≤ cM * L :=
        Nat.mul_le_mul (by dsimp only [cM]; omega)
          (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [eM]; omega))
      have h2L : c2 * (Nat.log 2 (w.length + 2) + 1) ^ e2 ≤ cM * L :=
        Nat.mul_le_mul (by dsimp only [cM]; omega)
          (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [eM]; omega))
      have hT1 : evalTime p1 [Val.bits w] ≤ B := Nat.le_trans ht1 (pow2_mono h1L)
      have hT2 : evalTime p2 [Val.bits w] ≤ B := Nat.le_trans ht2 (pow2_mono h2L)
      have hS1 : evalSpace p1 [Val.bits w] ≤ B := Nat.le_trans hs1' (pow2_mono h1L)
      have hS2 : evalSpace p2 [Val.bits w] ≤ B := Nat.le_trans hs2' (pow2_mono h2L)
      obtain ⟨hval, htP, hsP⟩ := ratAdd_eval_bounds p1 p2 d1 d2 w hv1 hv2 hwl_le hS1 hS2
      have hBsq : B * B = 2 ^ (2 * cM * L) := by
        dsimp only [B]; rw [← Nat.pow_add, Nat.mul_assoc 2 cM L, ← Nat.two_mul (cM * L)]
      have hpow_pos : 1 ≤ B := Nat.one_le_two_pow
      have hle_2cM : B ≤ 2 ^ (2 * cM * L) := by
        rw [← hBsq]; exact Nat.le_mul_of_pos_right B hpow_pos
      have hbig : 8 * 2 ^ (2 * cM * L) + 8 ≤ 2 ^ ((2 * cM + 10) * L) := by
        have h2p : 2 ^ (2 * cM * L) * 2 ^ 4 ≤ 2 ^ ((2 * cM + 10) * L) := by
          rw [← Nat.pow_add]
          apply pow2_mono
          have h10 : 4 ≤ 10 * L := by omega
          calc 2 * cM * L + 4 ≤ 2 * cM * L + 10 * L := Nat.add_le_add_left h10 _
            _ = (2 * cM + 10) * L := (Nat.add_mul (2 * cM) 10 L).symm
        have h1pos : 1 ≤ 2 ^ (2 * cM * L) := Nat.one_le_two_pow
        rw [two_pow_4_eq] at h2p; omega
      rw [hBsq] at htP
      dsimp only [prog, ResourceBound.Bounds]
      change evalVal (p1.ratAdd p2) [Val.bits w] = Val.rat (dSum.d w) ∧
        evalTime (p1.ratAdd p2) [Val.bits w] ≤ 2 ^ ((2 * cM + 10) * L) ∧
        evalSpace (p1.ratAdd p2) [Val.bits w] ≤ 2 ^ ((2 * cM + 10) * L)
      exact ⟨hval, by omega, by omega⟩
    | pspace =>
      let cM := max c1 c2 + 1
      let eM := max e1 e2 + 1
      refine ⟨prog, 6 * cM + 10, eM, fun w => ?_⟩
      obtain ⟨hv1, hs1'⟩ := h1 w
      obtain ⟨hv2, hs2'⟩ := h2 w
      set M := (w.length + 1) ^ eM
      set B := cM * M
      have hpow1 : (w.length + 1) ^ e1 ≤ M := Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [eM]; omega)
      have hpow2 : (w.length + 1) ^ e2 ≤ M := Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [eM]; omega)
      have hM_pos : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hwl_le : w.length + 1 ≤ B := by
        have h1M : w.length + 1 ≤ M := by
          simpa using Nat.pow_le_pow_right (Nat.succ_pos w.length) (show 1 ≤ eM by dsimp only [eM]; omega)
        exact Nat.le_trans h1M (Nat.le_mul_of_pos_left _ (by dsimp only [cM]; omega))
      have hS1 : evalSpace p1 [Val.bits w] ≤ B := Nat.le_trans hs1' (Nat.mul_le_mul (by dsimp only [cM]; omega) hpow1)
      have hS2 : evalSpace p2 [Val.bits w] ≤ B := Nat.le_trans hs2' (Nat.mul_le_mul (by dsimp only [cM]; omega) hpow2)
      obtain ⟨hval, _, hsP⟩ := ratAdd_eval_bounds p1 p2 d1 d2 w hv1 hv2 hwl_le hS1 hS2
      have hring : (6 * cM + 10) * M = 6 * B + 10 * M := by
        dsimp only [B]; rw [Nat.add_mul, Nat.mul_assoc 6 cM M]
      dsimp only [prog, ResourceBound.Bounds]
      change evalVal (p1.ratAdd p2) [Val.bits w] = Val.rat (dSum.d w) ∧
        evalSpace (p1.ratAdd p2) [Val.bits w] ≤ (6 * cM + 10) * M
      exact ⟨hval, by omega⟩
  · rintro A (hA | hA) M
    · obtain ⟨m, hm⟩ := hs1 A hA M
      exact ⟨m, le_trans hm (le_add_of_nonneg_right (d2.nonneg _))⟩
    · obtain ⟨m, hm⟩ := hs2 A hA M
      exact ⟨m, le_trans hm (le_add_of_nonneg_left (d1.nonneg _))⟩

/-! ### Exact Finite-Truncation Dyadic Martingale Combiner -/

/-- Pure-`Nat` weighted numerator `1 + ∑_{k=0}^{|w|} 2^{|w| - k} * g k w` for an integer-valued
tail-inactive component martingale family `g : Nat → Prefix → Nat`. -/
def truncSumNum (g : Nat → Prefix → Nat) (w : Prefix) : Nat :=
  (List.range (w.length + 1)).foldl (fun acc k => acc + 2 ^ (w.length - k) * g k w) 1

/-- Pure-`ℚ` dyadic martingale `truncSumNum g w / 2^(|w| + 1)`. -/
def truncSumMart (g : Nat → Prefix → Nat) (w : Prefix) : Rat :=
  (truncSumNum g w : Rat) / (2 ^ (w.length + 1) : Rat)

/-- Foldl-addition shift lemma for `List.foldl (fun acc k => acc + f k)`. -/
theorem foldl_add_shift (f : Nat → Nat) :
    ∀ (l : List Nat) (init : Nat),
      l.foldl (fun acc k => acc + f k) init = init + l.foldl (fun acc k => acc + f k) 0
  | [], init => by simp
  | x :: xs, init => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift f xs (init + f x), foldl_add_shift f xs (f x)]
    omega

/-- Pointwise addition distributes over `List.foldl (fun acc k => acc + f k) 0`. -/
theorem foldl_add_distrib (f1 f2 : Nat → Nat) :
    ∀ l : List Nat,
      l.foldl (fun acc k => acc + (f1 k + f2 k)) 0 =
        l.foldl (fun acc k => acc + f1 k) 0 + l.foldl (fun acc k => acc + f2 k) 0
  | [] => by simp
  | x :: xs => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift (fun k => f1 k + f2 k) xs, foldl_add_shift f1 xs, foldl_add_shift f2 xs,
      foldl_add_distrib f1 f2 xs]
    omega

/-- Scalar multiplication distributes over `List.foldl (fun acc k => acc + f k) 0`. -/
theorem foldl_mul_left (c : Nat) (f : Nat → Nat) :
    ∀ l : List Nat,
      l.foldl (fun acc k => acc + c * f k) 0 = c * l.foldl (fun acc k => acc + f k) 0
  | [] => by simp
  | x :: xs => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift (fun k => c * f k) xs, foldl_add_shift f xs, foldl_mul_left c f xs, Nat.mul_add]

/-- Every member term `f k` for `k ∈ l` is bounded above by the foldl sum. -/
theorem le_foldl_add_of_mem (f : Nat → Nat) :
    ∀ {l : List Nat} {k : Nat}, k ∈ l → f k ≤ l.foldl (fun acc j => acc + f j) 0
  | [], _, hk => by cases hk
  | x :: xs, k, hk => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift f xs (f x)]
    rcases List.mem_cons.mp hk with rfl | hmem
    · omega
    · have := le_foldl_add_of_mem f hmem; omega

/-- Exact `Nat` conservation for `truncSumNum` whenever `g` is tail-inactive (`w.length ≤ k → g k w = 1`)
and satisfies `2 * g k w = g k (w ++ [false]) + g k (w ++ [true])`. -/
theorem truncSumNum_conservation (g : Nat → Prefix → Nat)
    (hcons : ∀ k w, 2 * g k w = g k (w ++ [false]) + g k (w ++ [true]))
    (hinact : ∀ k w, w.length ≤ k → g k w = 1) (w : Prefix) :
    truncSumNum g (w ++ [false]) + truncSumNum g (w ++ [true]) = 4 * truncSumNum g w := by
  unfold truncSumNum
  simp only [List.length_append, List.length_singleton]
  rw [List.range_succ, List.foldl_append, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, Nat.sub_self, Nat.pow_zero, Nat.one_mul]
  have hf : g (w.length + 1) (w ++ [false]) = 1 :=
    hinact (w.length + 1) (w ++ [false]) (by simp)
  have ht : g (w.length + 1) (w ++ [true]) = 1 :=
    hinact (w.length + 1) (w ++ [true]) (by simp)
  rw [hf, ht]
  rw [foldl_add_shift (fun k => 2 ^ (w.length + 1 - k) * g k (w ++ [false])) _ 1,
    foldl_add_shift (fun k => 2 ^ (w.length + 1 - k) * g k (w ++ [true])) _ 1,
    foldl_add_shift (fun k => 2 ^ (w.length - k) * g k w) _ 1]
  have hsum : (List.range (w.length + 1)).foldl
        (fun acc k => acc + 2 ^ (w.length + 1 - k) * g k (w ++ [false])) 0 +
      (List.range (w.length + 1)).foldl
        (fun acc k => acc + 2 ^ (w.length + 1 - k) * g k (w ++ [true])) 0 =
      4 * (List.range (w.length + 1)).foldl (fun acc k => acc + 2 ^ (w.length - k) * g k w) 0 := by
    rw [← foldl_add_distrib, ← foldl_mul_left]
    have hcongr : ∀ (l : List Nat) (init : Nat),
        (∀ k ∈ l, k ≤ w.length) →
        l.foldl (fun acc k => acc + (2 ^ (w.length + 1 - k) * g k (w ++ [false]) +
          2 ^ (w.length + 1 - k) * g k (w ++ [true]))) init =
        l.foldl (fun acc k => acc + 4 * (2 ^ (w.length - k) * g k w)) init := by
      intro l
      induction l with
      | nil => intro init _; rfl
      | cons a as ih =>
        intro init hall
        simp only [List.foldl_cons]
        have ha : a ≤ w.length := hall a (List.mem_cons_self ..)
        have hstep : 2 ^ (w.length + 1 - a) * g a (w ++ [false]) +
            2 ^ (w.length + 1 - a) * g a (w ++ [true]) =
            4 * (2 ^ (w.length - a) * g a w) := by
          rw [show w.length + 1 - a = (w.length - a) + 1 by omega, nat_pow2_mul2, Nat.mul_assoc 2,
            Nat.mul_assoc 2, ← Nat.mul_add 2, ← Nat.mul_add (2 ^ (w.length - a)), ← hcons a w,
            Nat.mul_left_comm (2 ^ (w.length - a)) 2 (g a w), ← Nat.mul_assoc 2 2,
            show 2 * 2 = 4 from rfl]
        rw [hstep]
        exact ih _ (fun k hk => hall k (List.mem_cons_of_mem a hk))
    exact hcongr (List.range (w.length + 1)) 0 (fun k hk => by
      have := List.mem_range.mp hk; omega)
  omega

/-- Exact pure-`ℚ` `Martingale` constructed by `truncSumMart g`. -/
def mkTruncSumMartingale (g : Nat → Prefix → Nat)
    (hcons : ∀ k w, 2 * g k w = g k (w ++ [false]) + g k (w ++ [true]))
    (hinact : ∀ k w, w.length ≤ k → g k w = 1) : Martingale where
  d := truncSumMart g
  nonneg := fun w => by
    unfold truncSumMart
    exact div_nonneg (Nat.cast_nonneg _) (le_of_lt (rat_two_pow_pos _))
  conservation := fun w => by
    unfold truncSumMart
    simp only [List.length_append, List.length_singleton]
    have hnum := truncSumNum_conservation g hcons hinact w
    rw [← add_div]
    have hcast : ((truncSumNum g (w ++ [false]) : Rat) + (truncSumNum g (w ++ [true]) : Rat)) =
        4 * (truncSumNum g w : Rat) := by exact_mod_cast hnum
    rw [hcast]
    conv_rhs => rw [pow_succ' _ (w.length + 1), four_rat_eq, mul_assoc 2 2 _,
      mul_div_mul_left _ _ (ne_of_gt rat_two_pos), mul_div_assoc]

/-- Lower bound: for every `k ≤ w.length`, `truncSumMart g w ≥ g k w / 2^(k + 1)`. -/
theorem truncSumMart_ge_component (g : Nat → Prefix → Nat) {k : Nat} {w : Prefix}
    (hk : k ≤ w.length) :
    (g k w : Rat) / (2 ^ (k + 1) : Rat) ≤ truncSumMart g w := by
  unfold truncSumMart
  have hmem : k ∈ List.range (w.length + 1) := List.mem_range.mpr (by omega)
  have hterm : 2 ^ (w.length - k) * g k w ≤ truncSumNum g w := by
    unfold truncSumNum
    rw [foldl_add_shift (fun j => 2 ^ (w.length - j) * g j w) _ 1]
    have hle := le_foldl_add_of_mem (fun j => 2 ^ (w.length - j) * g j w) hmem
    omega
  have hcast : (2 ^ (w.length - k) : Rat) * (g k w : Rat) ≤ (truncSumNum g w : Rat) := by
    exact_mod_cast hterm
  have hpow : (2 : Rat) ^ (w.length + 1) = (2 : Rat) ^ (w.length - k) * (2 : Rat) ^ (k + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]
  have hpos1 : (0 : Rat) < (2 : Rat) ^ (w.length - k) := rat_two_pow_pos _
  have hpos2 : (0 : Rat) < (2 : Rat) ^ (k + 1) := rat_two_pow_pos _
  rw [div_le_div_iff₀ hpos2 (mul_pos hpos1 hpos2)]
  calc (g k w : Rat) * ((2 : Rat) ^ (w.length - k) * (2 : Rat) ^ (k + 1))
      = ((2 : Rat) ^ (w.length - k) * (g k w : Rat)) * (2 : Rat) ^ (k + 1) := by
          rw [← mul_assoc, mul_comm (g k w : Rat)]
    _ ≤ (truncSumNum g w : Rat) * (2 : Rat) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right hcast (le_of_lt hpos2)

/-! ### Greedy Martingale Avoidance: `E`, `EXP`, and `ESPACE` Are Not Measure Zero -/

/-- Greedy prefix minimizing a martingale `d` one bit at a time: appends `true` if `d(w1) ≤ d(w0)`,
else `false`. -/
def greedyPrefix (d : Prefix → Rat) : Nat → Prefix
  | 0 => []
  | k + 1 =>
    let w := greedyPrefix d k
    w ++ [decide (d (w ++ [true]) ≤ d (w ++ [false]))]

/-- Length of `greedyPrefix d k` is `k`. -/
@[simp] theorem greedyPrefix_length (d : Prefix → Rat) : ∀ k, (greedyPrefix d k).length = k
  | 0 => rfl
  | k + 1 => by simp [greedyPrefix, greedyPrefix_length d k]

/-- `greedyPrefix d` never increases capital above `d []`. -/
theorem greedyPrefix_capital_le (d : Martingale) :
    ∀ k : Nat, d.d (greedyPrefix d.d k) ≤ d.d []
  | 0 => le_refl _
  | k + 1 => by
    have ih := greedyPrefix_capital_le d k
    have hc := d.conservation (greedyPrefix d.d k)
    dsimp only [greedyPrefix]
    by_cases hle : d.d (greedyPrefix d.d k ++ [true]) ≤ d.d (greedyPrefix d.d k ++ [false])
    · simp only [hle, decide_true]
      have h2 : 2 * d.d (greedyPrefix d.d k ++ [true]) ≤ 2 * d.d (greedyPrefix d.d k) := by
        rw [hc, two_mul]; exact add_le_add_left hle _
      exact le_trans (le_of_mul_le_mul_left h2 rat_two_pos) ih
    · simp only [hle, decide_false]
      have h2 : 2 * d.d (greedyPrefix d.d k ++ [false]) ≤ 2 * d.d (greedyPrefix d.d k) := by
        rw [hc, two_mul]; exact add_le_add_right (le_of_not_ge hle) _
      exact le_trans (le_of_mul_le_mul_left h2 rat_two_pos) ih

/-- Infinite greedy avoidance sequence `greedySeq d` built from `greedyPrefix d`. -/
def greedySeq (d : Prefix → Rat) : CantorSeq :=
  fun m => (greedyPrefix d (m + 1)).getD m false

/-- `charPrefix (greedySeq d) k = greedyPrefix d k`. -/
theorem charPrefix_greedySeq (d : Prefix → Rat) :
    ∀ k : Nat, charPrefix (greedySeq d) k = greedyPrefix d k
  | 0 => rfl
  | k + 1 => by
    rw [charPrefix_succ, charPrefix_greedySeq d k]
    dsimp only [greedyPrefix, greedySeq]
    congr 1
    have hlen : (greedyPrefix d k).length = k := greedyPrefix_length d k
    have hlt : k < (greedyPrefix d k ++ [decide (d (greedyPrefix d k ++ [true]) ≤
        d (greedyPrefix d k ++ [false]))]).length := by simp [hlen]
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_right (by omega)]
    simp [hlen]

/-- Concrete `ResExpr` program for `greedySeq d` on binary input `x` at `var 0`. -/
def greedyAvoidProg (dProg : ResExpr) : ResExpr :=
  -- env: [Val.bits x]
  -- let m := wordToNat x -> [Val.nat m, Val.bits x]
  -- loop (m + 1) [] body, where inside body env = [Val.nat j, Val.bits w, Val.nat m, Val.bits x]
  --   let wt := w ++ [true]  -> dProg.shift 1 4 evaluates d(wt)
  --   let wf := w ++ [false] -> dProg.shift 1 5 evaluates d(wf)
  --   appendBit w (ratLe d(wt) d(wf))
  .letIn (.wordToNatE (.var 0))
    (.bitAt
      (.loop (.add (.var 0) (.constNat 1)) (.constBits [])
        (.appendBit (.var 1)
          (.ratLe
            (.letIn (.appendBit (.var 1) (.constBool true)) (dProg.shift 1 4))
            (.letIn (.appendBit (.var 1) (.constBool false)) (dProg.shift 1 4)))))
      (.var 0))

/-- Concrete `ResExpr` program for `greedySeq d` directly on sequence index `m` at `var 0`. -/
def greedyAvoidSeqProg (dProg : ResExpr) : ResExpr :=
  .bitAt
    (.loop (.add (.var 0) (.constNat 1)) (.constBits [])
      (.appendBit (.var 1)
        (.ratLe
          (.letIn (.appendBit (.var 1) (.constBool true)) (dProg.shift 1 3))
          (.letIn (.appendBit (.var 1) (.constBool false)) (dProg.shift 1 3)))))
    (.var 0)

/-- Exact loop invariant for `iterLoopEval` running greedy martingale avoidance. -/
private theorem iterLoopEval_greedy_spec (d : Prefix → Rat)
    (step : Nat → Val → Val × Nat × Nat) (m Tmax Smax : Nat)
    (hstep : ∀ j, j ≤ m →
      (step j (Val.bits (greedyPrefix d j))).1 = Val.bits (greedyPrefix d (j + 1)) ∧
      (step j (Val.bits (greedyPrefix d j))).2.1 ≤ Tmax ∧
      (step j (Val.bits (greedyPrefix d j))).2.2 ≤ Smax) :
    ∀ rem j tAcc sAcc, j + rem = m + 1 → sAcc ≤ Smax → m + 2 ≤ Smax →
      (iterLoopEval step rem j (Val.bits (greedyPrefix d j)) tAcc sAcc).1 =
        Val.bits (greedyPrefix d (m + 1)) ∧
      (iterLoopEval step rem j (Val.bits (greedyPrefix d j)) tAcc sAcc).2.1 ≤
        tAcc + rem * (Tmax + 1) + 1 ∧
      (iterLoopEval step rem j (Val.bits (greedyPrefix d j)) tAcc sAcc).2.2 ≤ Smax
  | 0, j, tAcc, sAcc, hsum, hs, hm => by
    have hj : j = m + 1 := by omega
    subst hj
    simp only [iterLoopEval, Val.bitSize, greedyPrefix_length, Nat.zero_mul, Nat.add_zero]
    exact ⟨trivial, le_refl _, by omega⟩
  | rem + 1, j, tAcc, sAcc, hsum, hs, hm => by
    obtain ⟨hv, ht, hsp⟩ := hstep j (by omega)
    simp only [iterLoopEval, hv]
    have hs' : max sAcc (max (step j (Val.bits (greedyPrefix d j))).2.2
        (Val.bits (greedyPrefix d (j + 1))).bitSize) ≤ Smax := by
      simp only [Val.bitSize, greedyPrefix_length]; omega
    obtain ⟨h1, h2, h3⟩ := iterLoopEval_greedy_spec d step m Tmax Smax hstep rem (j + 1)
      (tAcc + (step j (Val.bits (greedyPrefix d j))).2.1 + 1)
      (max sAcc (max (step j (Val.bits (greedyPrefix d j))).2.2
        (Val.bits (greedyPrefix d (j + 1))).bitSize))
      (by omega) hs' hm
    refine ⟨h1, ?_, h3⟩
    have : (rem + 1) * (Tmax + 1) = rem * (Tmax + 1) + (Tmax + 1) := Nat.succ_mul rem (Tmax + 1)
    omega

/-- Shared value-and-space step specification for the greedy martingale-avoidance loop body. -/
private theorem greedyBranch_eval (d : Martingale) (dProg : ResExpr)
    (w : Prefix) (envTail : List Val) (b : Bool)
    (hv : evalVal dProg [Val.bits (w ++ [b])] = Val.rat (d.d (w ++ [b]))) :
    let envB : List Val := Val.nat w.length :: Val.bits w :: envTail
    let eB : ResExpr := .letIn (.appendBit (.var 1) (.constBool b)) (dProg.shift 1 (envTail.length + 2))
    (evalExpr eB envB).1 = Val.rat (d.d (w ++ [b])) ∧
    (evalExpr eB envB).2.1 ≤ evalTime dProg [Val.bits (w ++ [b])] + 2 * w.length + 8 ∧
    (evalExpr eB envB).2.2 ≤
      evalSpace dProg [Val.bits (w ++ [b])] + Val.envBitSize (Val.nat w.length :: Val.bits w :: envTail) +
        w.length + 8 := by
  intro envB eB
  have hlenB : envB.length = envTail.length + 2 := by simp [envB]
  have hsh := evalExpr_shift dProg [Val.bits (w ++ [b])] envB []
  simp only [List.length_singleton, List.cons_append, List.nil_append, List.append_nil, hlenB] at hsh
  refine ⟨hsh.1.trans hv, ?_, ?_⟩
  · change (evalExpr (.appendBit (.var 1) (.constBool b)) envB).2.1 +
        evalTime (dProg.shift 1 (envTail.length + 2)) (Val.bits (w ++ [b]) :: envB) + 1 ≤ _
    rw [hsh.2.1]
    simp only [evalExpr, envB, Val.bitSize, Val.asBits, List.getD_cons_zero, List.getD_cons_succ]; omega
  · change max (evalExpr (.appendBit (.var 1) (.constBool b)) envB).2.2
        (evalSpace (dProg.shift 1 (envTail.length + 2)) (Val.bits (w ++ [b]) :: envB)) + 1 ≤ _
    have hsub : (evalExpr (.appendBit (.var 1) (.constBool b)) envB).2.2 ≤ Val.envBitSize envB + w.length + 6 := by
      change max (max (max (Val.envBitSize envB) (w.length + 1) + 1) (max (Val.envBitSize envB) 1 + 1))
        (max (Val.envBitSize envB) ((w ++ [b]).length + 1)) + 1 ≤ _
      simp only [List.length_append, List.length_singleton]; max_omega
    have hs := hsh.2.2
    dsimp only [envB] at hsub hs ⊢
    max_omega

/-- Shared value-and-space step specification for the greedy martingale-avoidance loop body. -/
private theorem greedyBody_space_spec (d : Martingale) (dProg : ResExpr)
    (w : Prefix) (envTail : List Val) (B : Nat)
    (hvT : evalVal dProg [Val.bits (w ++ [true])] = Val.rat (d.d (w ++ [true])))
    (hvF : evalVal dProg [Val.bits (w ++ [false])] = Val.rat (d.d (w ++ [false])))
    (hsT : evalSpace dProg [Val.bits (w ++ [true])] ≤ B)
    (hsF : evalSpace dProg [Val.bits (w ++ [false])] ≤ B) :
    let body : ResExpr :=
      .appendBit (.var 1)
        (.ratLe
          (.letIn (.appendBit (.var 1) (.constBool true)) (dProg.shift 1 (envTail.length + 2)))
          (.letIn (.appendBit (.var 1) (.constBool false)) (dProg.shift 1 (envTail.length + 2))))
    let envB : List Val := Val.nat w.length :: Val.bits w :: envTail
    (evalExpr body envB).1 =
      Val.bits (w ++ [decide (d.d (w ++ [true]) ≤ d.d (w ++ [false]))]) ∧
    (evalExpr body envB).2.2 ≤ B + 2 * Val.envBitSize envB + 2 * w.length + 20 := by
  intro body envB
  obtain ⟨hltT_v, _, hltT_s0⟩ := greedyBranch_eval d dProg w envTail true hvT
  obtain ⟨hltF_v, _, hltF_s0⟩ := greedyBranch_eval d dProg w envTail false hvF
  let eT : ResExpr := .letIn (.appendBit (.var 1) (.constBool true)) (dProg.shift 1 (envTail.length + 2))
  let eF : ResExpr := .letIn (.appendBit (.var 1) (.constBool false)) (dProg.shift 1 (envTail.length + 2))
  have hltT_s : (evalExpr eT envB).2.2 ≤ B + Val.envBitSize envB + w.length + 8 := by
    dsimp only [envB] at hltT_s0 ⊢; exact Nat.le_trans hltT_s0 (by omega)
  have hltF_s : (evalExpr eF envB).2.2 ≤ B + Val.envBitSize envB + w.length + 8 := by
    dsimp only [envB] at hltF_s0 ⊢; exact Nat.le_trans hltF_s0 (by omega)
  refine ⟨?_, ?_⟩
  · have h1 : (evalExpr body envB).1 =
        Val.bits (w ++ [decide ((evalExpr eT envB).1.asRat ≤ (evalExpr eF envB).1.asRat)]) := rfl
    rw [h1, hltT_v, hltF_v]; rfl
  · have h1 : (evalExpr body envB).2.2 =
        max (max (evalExpr (.var 1) envB).2.2
          (max (max (evalExpr eT envB).2.2 (evalExpr eF envB).2.2) (max (Val.envBitSize envB) 1) + 1))
          (max (Val.envBitSize envB)
            ((w ++ [decide ((evalExpr eT envB).1.asRat ≤
              (evalExpr eF envB).1.asRat)]).length + 1)) + 1 := rfl
    rw [h1]
    have hvar : (evalExpr (.var 1) envB).2.2 = max (Val.envBitSize envB) (w.length + 1) + 1 := rfl
    rw [hvar]
    simp only [List.length_append, List.length_singleton]
    max_omega

/-- Shared one-step specification for the greedy martingale-avoidance loop body. -/
private theorem greedyBody_step_spec (d : Martingale) (dProg : ResExpr)
    (w : Prefix) (envTail : List Val) (B : Nat) (hB_pos : 1 ≤ B)
    (hvT : evalVal dProg [Val.bits (w ++ [true])] = Val.rat (d.d (w ++ [true])))
    (hvF : evalVal dProg [Val.bits (w ++ [false])] = Val.rat (d.d (w ++ [false])))
    (htT : evalTime dProg [Val.bits (w ++ [true])] ≤ B)
    (htF : evalTime dProg [Val.bits (w ++ [false])] ≤ B)
    (hsT : evalSpace dProg [Val.bits (w ++ [true])] ≤ B)
    (hsF : evalSpace dProg [Val.bits (w ++ [false])] ≤ B) :
    let body : ResExpr :=
      .appendBit (.var 1)
        (.ratLe
          (.letIn (.appendBit (.var 1) (.constBool true)) (dProg.shift 1 (envTail.length + 2)))
          (.letIn (.appendBit (.var 1) (.constBool false)) (dProg.shift 1 (envTail.length + 2))))
    let envB : List Val := Val.nat w.length :: Val.bits w :: envTail
    (evalExpr body envB).1 =
      Val.bits (w ++ [decide (d.d (w ++ [true]) ≤ d.d (w ++ [false]))]) ∧
    (evalExpr body envB).2.1 ≤ 6 * B * B + 6 * w.length + 30 ∧
    (evalExpr body envB).2.2 ≤ B + 2 * Val.envBitSize envB + 2 * w.length + 20 := by
  intro body envB
  obtain ⟨hltT_v, hltT_t0, _⟩ := greedyBranch_eval d dProg w envTail true hvT
  obtain ⟨hltF_v, hltF_t0, _⟩ := greedyBranch_eval d dProg w envTail false hvF
  have hbsT : (Val.rat (d.d (w ++ [true]))).bitSize ≤ B := by
    have := evalVal_bitSize_le_evalSpace dProg [Val.bits (w ++ [true])]; rw [hvT] at this; omega
  have hbsF : (Val.rat (d.d (w ++ [false]))).bitSize ≤ B := by
    have := evalVal_bitSize_le_evalSpace dProg [Val.bits (w ++ [false])]; rw [hvF] at this; omega
  let eT : ResExpr := .letIn (.appendBit (.var 1) (.constBool true)) (dProg.shift 1 (envTail.length + 2))
  let eF : ResExpr := .letIn (.appendBit (.var 1) (.constBool false)) (dProg.shift 1 (envTail.length + 2))
  have hltT_t : (evalExpr eT envB).2.1 ≤ B + 2 * w.length + 8 := Nat.le_trans hltT_t0 (by omega)
  have hltF_t : (evalExpr eF envB).2.1 ≤ B + 2 * w.length + 8 := Nat.le_trans hltF_t0 (by omega)

  have hrat_sq : ((Val.rat (d.d (w ++ [true]))).bitSize + (Val.rat (d.d (w ++ [false]))).bitSize) *
      ((Val.rat (d.d (w ++ [true]))).bitSize + (Val.rat (d.d (w ++ [false]))).bitSize) ≤ 4 * B * B := by
    have hs : (Val.rat (d.d (w ++ [true]))).bitSize + (Val.rat (d.d (w ++ [false]))).bitSize ≤ 2 * B := by
      omega
    calc _ ≤ (2 * B) * (2 * B) := Nat.mul_le_mul hs hs
      _ = 4 * B * B := by
        rw [Nat.mul_assoc 2 B (2 * B), Nat.mul_left_comm B 2 B, ← Nat.mul_assoc 2 2 (B * B),
          show 2 * 2 = 4 from rfl, Nat.mul_assoc 4 B B]
  have hsp := greedyBody_space_spec d dProg w envTail B hvT hvF hsT hsF
  refine ⟨hsp.1, ?_, hsp.2⟩
  · have h1 : (evalExpr body envB).2.1 =
        (evalExpr (.var 1) envB).2.1 +
        ((evalExpr eT envB).2.1 + (evalExpr eF envB).2.1 +
          ((evalExpr eT envB).1.bitSize + (evalExpr eF envB).1.bitSize) *
          ((evalExpr eT envB).1.bitSize + (evalExpr eF envB).1.bitSize) + 1) +
        w.length + 2 := rfl
    have hvar : (evalExpr (.var 1) envB).2.1 = w.length + 2 := rfl
    rw [h1, hvar, hltT_v, hltF_v]
    have hB_le_sq : B ≤ B * B := Nat.le_mul_of_pos_right B hB_pos
    have h4B : 4 * B * B = 4 * (B * B) := Nat.mul_assoc 4 B B
    have h6B : 6 * B * B = 6 * (B * B) := Nat.mul_assoc 6 B B
    omega

/-- Shared evaluation and time bound for `greedyAvoidProg dProg` given a uniform bound `B` on `dProg`. -/
private theorem greedyAvoidProg_eval_spec (d : Martingale) (dProg : ResExpr) (x : Word) (B : Nat)
    (hB_pos : 1 ≤ B)
    (hd : ∀ w : Prefix, w.length ≤ wordToNat x + 1 →
      evalVal dProg [Val.bits w] = Val.rat (d.d w) ∧
      evalTime dProg [Val.bits w] ≤ B ∧ evalSpace dProg [Val.bits w] ≤ B) :
    evalVal (greedyAvoidProg dProg) [Val.bits x] = Val.bool (langOfSeq (greedySeq d.d) x) ∧
    evalTime (greedyAvoidProg dProg) [Val.bits x] ≤
      (wordToNat x + 1) * (6 * B * B + 12 * wordToNat x + 41) + 5 * wordToNat x + 4 * x.length + 25 := by
  set m := wordToNat x
  have hsz_m : m.size ≤ m := nat_size_le_self m
  let env1 : List Val := [Val.nat m, Val.bits x]
  let body : ResExpr :=
    .appendBit (.var 1)
      (.ratLe
        (.letIn (.appendBit (.var 1) (.constBool true)) (dProg.shift 1 4))
        (.letIn (.appendBit (.var 1) (.constBool false)) (dProg.shift 1 4)))
  let Tmax := 6 * B * B + 12 * m + 40
  let Smax := 4 * B + 8 * m + 4 * x.length + 40
  have hstep : ∀ j, j ≤ m →
      (evalExpr body [Val.nat j, Val.bits (greedyPrefix d.d j), Val.nat m, Val.bits x]).1 =
        Val.bits (greedyPrefix d.d (j + 1)) ∧
      (evalExpr body [Val.nat j, Val.bits (greedyPrefix d.d j), Val.nat m, Val.bits x]).2.1 ≤ Tmax ∧
      (evalExpr body [Val.nat j, Val.bits (greedyPrefix d.d j), Val.nat m, Val.bits x]).2.2 ≤ Smax := by
    intro j hj
    set w := greedyPrefix d.d j
    have hwlen : w.length = j := greedyPrefix_length d.d j
    have hsz_j : j.size ≤ j := nat_size_le_self j
    obtain ⟨hvT, htT, hsT⟩ := hd (w ++ [true]) (by simp [hwlen]; omega)
    obtain ⟨hvF, htF, hsF⟩ := hd (w ++ [false]) (by simp [hwlen]; omega)
    have hgs := greedyBody_step_spec d dProg w [Val.nat m, Val.bits x] B hB_pos
      hvT hvF htT htF hsT hsF
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, hwlen] at hgs
    refine ⟨hgs.1, Nat.le_trans hgs.2.1 (by dsimp only [Tmax]; omega), ?_⟩
    have henv : Val.envBitSize [Val.nat j, Val.bits w, Val.nat m, Val.bits x] ≤
        3 * m + 2 * x.length + 8 := by
      simp only [Val.envBitSize, Val.bitSize, hwlen, Nat.add_zero]; omega
    exact Nat.le_trans hgs.2.2 (by dsimp only [Smax]; omega)
  let t0 : Nat := (evalExpr (.add (.var 0) (.constNat 1)) env1).2.1 +
    (evalExpr (.constBits []) env1).2.1 + 1
  let s0 : Nat := max (evalExpr (.add (.var 0) (.constNat 1)) env1).2.2
    (evalExpr (.constBits []) env1).2.2
  have hsz_m1 : (m + 1).size ≤ m + 1 := nat_size_le_self (m + 1)
  have hs0_le : s0 ≤ Smax := by
    dsimp only [s0, env1, Smax]
    simp only [evalExpr, Val.envBitSize, Val.bitSize, Val.asNat, List.getD_cons_zero,
      List.length_nil, Nat.add_zero, natSize1]
    max_omega
  have ht0_le : t0 ≤ 2 * m.size + m + 10 := by
    dsimp only [t0, env1]
    simp only [evalExpr, Val.bitSize, Val.asNat, List.getD_cons_zero, List.length_nil, natSize1]
    omega
  obtain ⟨hval_l, htime_l, _⟩ := iterLoopEval_greedy_spec d.d
    (fun j acc => evalExpr body [Val.nat j, acc, Val.nat m, Val.bits x])
    m Tmax Smax hstep (m + 1) 0 t0 s0 (by omega) hs0_le (by dsimp only [Smax]; omega)
  rw [show greedyPrefix d.d 0 = [] from rfl] at hval_l htime_l
  have hloop_eq : evalExpr (.loop (.add (.var 0) (.constNat 1)) (.constBits []) body) env1 =
      let r := iterLoopEval (fun j acc => evalExpr body [Val.nat j, acc, Val.nat m, Val.bits x])
        (m + 1) 0 (Val.bits []) t0 s0
      (r.1, r.2.1, max r.2.2 (Val.envBitSize env1) + 1) := by
    simp only [evalExpr, env1, t0, s0, Val.asNat, List.getD_cons_zero]
  refine ⟨?_, ?_⟩
  · have hstep_v : evalVal (greedyAvoidProg dProg) [Val.bits x] =
        Val.bool ((evalExpr (.loop (.add (.var 0) (.constNat 1))
          (.constBits []) body) env1).1.asBits.getD m false) := rfl
    rw [hstep_v, hloop_eq]; dsimp only; rw [hval_l]; rfl
  · have hstep_t : evalTime (greedyAvoidProg dProg) [Val.bits x] =
        (evalExpr (.wordToNatE (.var 0)) [Val.bits x]).2.1 +
        ((evalExpr (.loop (.add (.var 0) (.constNat 1)) (.constBits []) body) env1).2.1 +
          (evalExpr (.var 0) env1).2.1 +
          (evalExpr (.loop (.add (.var 0) (.constNat 1)) (.constBits []) body) env1).1.asBits.length + 1) + 1 := rfl
    rw [hstep_t, hloop_eq]; dsimp only; rw [hval_l]
    have hlen_l : (greedyPrefix d.d (m + 1)).length = m + 1 := greedyPrefix_length d.d (m + 1)
    simp only [evalExpr, env1, Val.asBits, Val.bitSize, List.getD_cons_zero]
    rw [hlen_l]
    have hTm : (m + 1) * (Tmax + 1) = (m + 1) * (6 * B * B + 12 * m + 41) := rfl
    omega

/-- Helper: `greedySeq d ∈ E` for every `p`-computable martingale `d`. -/
private theorem greedySeq_inE (d : Martingale) (dProg : ResExpr) (c dExp : Nat)
    (hd : ∀ w : Prefix, evalVal dProg [Val.bits w] = Val.rat (d.d w) ∧
      ResourceBound.p.Bounds c dExp w.length
        (evalTime dProg [Val.bits w]) (evalSpace dProg [Val.bits w])) :
    InE (greedySeq d.d) := by
  let c1 := c + 2
  refine ⟨greedyAvoidProg dProg, 26 * c1 * c1 * 4 ^ (2 * dExp) + 128, 2 * dExp + 3, fun x => ?_⟩
  set m := wordToNat x
  have hbw := (wordToNat_bounds x).2
  have hpow_pos : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
  have hm_le : m + 1 ≤ 2 * 2 ^ x.length := by rw [Nat.pow_succ, Nat.mul_comm] at hbw; omega
  have hx_le : x.length ≤ 2 ^ x.length := Nat.le_of_lt Nat.lt_two_pow_self
  let B := c1 * (m + 2) ^ dExp
  let Tmax := 6 * B * B + 12 * m + 40
  have hB_pos : 1 ≤ B := by
    dsimp only [B, c1]; exact Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
  obtain ⟨hval_res, ht_all⟩ := greedyAvoidProg_eval_spec d dProg x B hB_pos (fun w hwl => by
    obtain ⟨hv, ht, hs⟩ := hd w
    have hpow_w : (w.length + 1) ^ dExp ≤ (m + 2) ^ dExp := Nat.pow_le_pow_left (by omega) dExp
    exact ⟨hv, Nat.le_trans ht (Nat.mul_le_mul (by dsimp only [c1]; omega) hpow_w),
      Nat.le_trans hs (Nat.mul_le_mul (by dsimp only [c1]; omega) hpow_w)⟩)
  refine ⟨hval_res, ?_⟩
  have hm2_le : m + 2 ≤ 4 * 2 ^ x.length := by omega
  have hB_le : B ≤ c1 * 4 ^ dExp * 2 ^ (dExp * x.length) := by
    dsimp only [B]
    calc c1 * (m + 2) ^ dExp ≤ c1 * (4 * 2 ^ x.length) ^ dExp :=
          Nat.mul_le_mul_left c1 (Nat.pow_le_pow_left hm2_le dExp)
      _ = c1 * (4 ^ dExp * (2 ^ x.length) ^ dExp) := by rw [Nat.mul_pow]
      _ = c1 * 4 ^ dExp * 2 ^ (dExp * x.length) := by rw [← Nat.pow_mul, Nat.mul_comm x.length dExp, Nat.mul_assoc]
  have hBsq_le : B * B ≤ c1 * c1 * 4 ^ (2 * dExp) * 2 ^ (2 * dExp * x.length) := by
    calc B * B ≤ (c1 * 4 ^ dExp * 2 ^ (dExp * x.length)) * (c1 * 4 ^ dExp * 2 ^ (dExp * x.length)) :=
          Nat.mul_le_mul hB_le hB_le
      _ = c1 * c1 * (4 ^ dExp * 4 ^ dExp) * (2 ^ (dExp * x.length) * 2 ^ (dExp * x.length)) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ = c1 * c1 * 4 ^ (2 * dExp) * 2 ^ (2 * dExp * x.length) := by
          rw [← Nat.pow_add, ← Nat.pow_add, show dExp + dExp = 2 * dExp by omega,
            show dExp * x.length + dExp * x.length = 2 * dExp * x.length by rw [← Nat.two_mul, Nat.mul_assoc]]
  set Q := 2 ^ ((2 * dExp + 3) * x.length)
  have hQ_eq : Q = 2 ^ (2 * dExp * x.length) * 2 ^ x.length * 2 ^ x.length * 2 ^ x.length := by
    dsimp only [Q]; rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1
    rw [Nat.add_mul (2 * dExp) 3, Nat.add_mul 2 1, Nat.one_mul, Nat.two_mul x.length,
      ← Nat.add_assoc (2 * dExp * x.length) (x.length + x.length) x.length,
      ← Nat.add_assoc (2 * dExp * x.length) x.length x.length]
  have h1_2d : 1 ≤ 2 ^ (2 * dExp * x.length) := Nat.one_le_two_pow
  have h1_4d : 1 ≤ 4 ^ (2 * dExp) := Nat.one_le_pow _ _ (by omega)
  have hc1_ge2 : 2 ≤ c1 := by dsimp only [c1]; omega
  have hcc_ge4 : 4 ≤ c1 * c1 := Nat.mul_le_mul hc1_ge2 hc1_ge2
  have h1_Q : 1 ≤ Q := Nat.one_le_two_pow
  have h2x_Q : 2 ^ x.length ≤ Q :=
    pow2_mono (Nat.le_mul_of_pos_left x.length (by omega))
  have h2x2_Q : 2 ^ (2 * dExp * x.length) * 2 ^ x.length ≤ Q := by
    rw [hQ_eq]
    calc 2 ^ (2 * dExp * x.length) * 2 ^ x.length
        ≤ 2 ^ (2 * dExp * x.length) * 2 ^ x.length * 2 ^ x.length := Nat.le_mul_of_pos_right _ hpow_pos
      _ ≤ _ := Nat.le_mul_of_pos_right _ hpow_pos
  have h2x_sq_Q : 2 ^ x.length * 2 ^ x.length ≤ Q := by
    rw [hQ_eq]
    calc 2 ^ x.length * 2 ^ x.length
        ≤ 2 ^ (2 * dExp * x.length) * (2 ^ x.length * 2 ^ x.length) := Nat.le_mul_of_pos_left _ h1_2d
      _ = 2 ^ (2 * dExp * x.length) * 2 ^ x.length * 2 ^ x.length := (Nat.mul_assoc _ _ _).symm
      _ ≤ _ := Nat.le_mul_of_pos_right _ hpow_pos
  set C4 := c1 * c1 * 4 ^ (2 * dExp)
  have hC4_ge4 : 4 ≤ C4 := Nat.le_trans hcc_ge4 (Nat.le_mul_of_pos_right _ h1_4d)
  have hm_Q : (m + 1) * (Tmax + 1) ≤ (14 * C4 + 128) * Q := by
    have hT : Tmax + 1 ≤ 6 * C4 * 2 ^ (2 * dExp * x.length) + 24 * 2 ^ x.length + 41 := by
      have h6 := Nat.mul_le_mul_left 6 hBsq_le
      have h6_eq : 6 * (c1 * c1 * 4 ^ (2 * dExp) * 2 ^ (2 * dExp * x.length)) =
          6 * C4 * 2 ^ (2 * dExp * x.length) := by dsimp only [C4]; simp only [Nat.mul_assoc]
      have h6B_eq : 6 * (B * B) = 6 * B * B := (Nat.mul_assoc 6 B B).symm
      rw [h6B_eq, h6_eq] at h6
      dsimp only [Tmax]; omega
    have hmul := Nat.mul_le_mul hm_le hT
    have hexp : (2 * 2 ^ x.length) *
        (6 * C4 * 2 ^ (2 * dExp * x.length) + 24 * 2 ^ x.length + 41) =
        12 * C4 * (2 ^ (2 * dExp * x.length) * 2 ^ x.length) +
        48 * (2 ^ x.length * 2 ^ x.length) + 82 * 2 ^ x.length := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm (2 * 2 ^ x.length) 41,
        ← Nat.mul_assoc 41 2 _, show 41 * 2 = 82 from rfl, Nat.mul_comm (2 * 2 ^ x.length) (24 * _),
        Nat.mul_assoc 24 _ _, Nat.mul_left_comm (2 ^ x.length) 2 _, ← Nat.mul_assoc 24 2 _,
        show 24 * 2 = 48 from rfl, Nat.mul_comm (2 * 2 ^ x.length) (6 * C4 * _),
        Nat.mul_assoc (6 * C4) _ _, Nat.mul_left_comm (2 ^ (2 * dExp * x.length)) 2 _,
        ← Nat.mul_assoc (6 * C4) 2 _, Nat.mul_comm (6 * C4) 2, ← Nat.mul_assoc 2 6 C4,
        show 2 * 6 = 12 from rfl]
    rw [hexp] at hmul
    have ht1 : 12 * C4 * (2 ^ (2 * dExp * x.length) * 2 ^ x.length) ≤ 12 * C4 * Q :=
      Nat.mul_le_mul_left _ h2x2_Q
    have ht2 : 48 * (2 ^ x.length * 2 ^ x.length) ≤ 48 * Q := Nat.mul_le_mul_left 48 h2x_sq_Q
    have ht3 : 82 * 2 ^ x.length ≤ 82 * Q := Nat.mul_le_mul_left 82 h2x_Q
    have h2c : 2 * Q ≤ C4 * Q := Nat.mul_le_mul_right Q (by omega)
    have hring : (14 * C4 + 128) * Q = 12 * C4 * Q + 2 * (C4 * Q) + 128 * Q := by
      calc (14 * C4 + 128) * Q = (12 + 2) * C4 * Q + 128 * Q := Nat.add_mul _ _ _
        _ = 12 * C4 * Q + 2 * (C4 * Q) + 128 * Q := by rw [Nat.add_mul 12 2, Nat.add_mul _ _ Q, Nat.mul_assoc 2 C4 Q]
    omega
  have htail : 5 * m + 4 * x.length + 25 ≤ 12 * C4 * Q := by
    have h1 : 5 * m ≤ 10 * 2 ^ x.length := by omega
    have h2 : 4 * x.length ≤ 4 * 2 ^ x.length := by omega
    have h3 : 5 * m + 4 * x.length + 25 ≤ 39 * Q := by
      have : 14 * 2 ^ x.length ≤ 14 * Q := Nat.mul_le_mul_left 14 h2x_Q
      have : 25 ≤ 25 * Q := Nat.le_mul_of_pos_right 25 h1_Q
      omega
    exact Nat.le_trans h3 (Nat.mul_le_mul_right Q (by omega))
  calc evalTime (greedyAvoidProg dProg) [Val.bits x]
      ≤ (m + 1) * (Tmax + 1) + (5 * m + 4 * x.length + 25) := by
        change evalTime (greedyAvoidProg dProg) [Val.bits x] ≤
          (m + 1) * (Tmax + 1) + 5 * m + 4 * x.length + 25 at ht_all
        omega
    _ ≤ (14 * C4 + 128) * Q + 12 * C4 * Q := Nat.add_le_add hm_Q htail
    _ = (26 * c1 * c1 * 4 ^ (2 * dExp) + 128) * Q := by
        calc (14 * C4 + 128) * Q + 12 * C4 * Q
            = (14 + 12) * C4 * Q + 128 * Q := by
                rw [Nat.add_mul, Nat.add_right_comm, ← Nat.add_mul (14 * C4) (12 * C4) Q,
                  ← Nat.add_mul 14 12 C4]
          _ = (26 * c1 * c1 * 4 ^ (2 * dExp) + 128) * Q := by
                rw [show 14 + 12 = 26 from rfl, Nat.add_mul]; dsimp only [C4]; simp only [Nat.mul_assoc]

/-- Helper: `greedySeq d ∈ EXP` for every `p_2`-computable martingale `d`. -/
private theorem greedySeq_inEXP (d : Martingale) (dProg : ResExpr) (c dExp : Nat)
    (hd : ∀ w : Prefix, evalVal dProg [Val.bits w] = Val.rat (d.d w) ∧
      ResourceBound.p2.Bounds c dExp w.length
        (evalTime dProg [Val.bits w]) (evalSpace dProg [Val.bits w])) :
    InEXP (greedySeq d.d) := by
  refine ⟨greedyAvoidProg dProg, 2 * c * 4 ^ dExp + 24, dExp + 1, fun x => ?_⟩
  set m := wordToNat x
  have hbw := (wordToNat_bounds x).2
  have hpow_pos : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
  have hm_le : m + 1 ≤ 2 * 2 ^ x.length := by rw [Nat.pow_succ, Nat.mul_comm] at hbw; omega
  have hlog_m : Nat.log 2 (m + 3) + 1 ≤ 4 * (x.length + 1) := by
    have hlt : m + 3 < 2 ^ (x.length + 3) := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; omega
    have hlog : Nat.log 2 (m + 3) < x.length + 3 :=
      (Nat.log_lt_iff_lt_pow one_lt_two_nat (by omega)).mpr hlt
    omega
  let E := c * (Nat.log 2 (m + 3) + 1) ^ dExp
  let B := 2 ^ E
  let Tmax := 6 * B * B + 12 * m + 40
  have hB_pos : 1 ≤ B := Nat.one_le_two_pow
  obtain ⟨hval_res, ht_all⟩ := greedyAvoidProg_eval_spec d dProg x B hB_pos (fun w hwl => by
    obtain ⟨hv, hb⟩ := hd w
    have hb' := ResourceBound.bounds_mono_m (m' := m + 1) hwl hb
    exact ⟨hv, hb'.1, hb'.2⟩)
  refine ⟨hval_res, ?_⟩
  have hE_le : E ≤ c * 4 ^ dExp * (x.length + 1) ^ (dExp + 1) := by
    dsimp only [E]
    have h1 : (Nat.log 2 (m + 3) + 1) ^ dExp ≤ 4 ^ dExp * (x.length + 1) ^ dExp := by
      calc _ ≤ (4 * (x.length + 1)) ^ dExp := Nat.pow_le_pow_left hlog_m dExp
        _ = 4 ^ dExp * (x.length + 1) ^ dExp := Nat.mul_pow 4 _ dExp
    have h2 : (x.length + 1) ^ dExp ≤ (x.length + 1) ^ (dExp + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ dExp)
    calc c * (Nat.log 2 (m + 3) + 1) ^ dExp ≤ c * (4 ^ dExp * (x.length + 1) ^ dExp) :=
          Nat.mul_le_mul_left c h1
      _ = c * 4 ^ dExp * (x.length + 1) ^ dExp := (Nat.mul_assoc _ _ _).symm
      _ ≤ c * 4 ^ dExp * (x.length + 1) ^ (dExp + 1) := Nat.mul_le_mul_left _ h2
  have hxm : x.length + 1 ≤ (x.length + 1) ^ (dExp + 1) := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.succ_pos dExp)
  have hBsq : B * B = 2 ^ (2 * E) := by
    dsimp only [B]; rw [← Nat.pow_add, Nat.two_mul]
  have hT_bound : Tmax + 1 ≤ 2 ^ (2 * E + 3) + 2 ^ (x.length + 5) + 41 := by
    dsimp only [Tmax]
    rw [Nat.mul_assoc 6 B B, hBsq]
    have h1 : 6 * 2 ^ (2 * E) ≤ 2 ^ (2 * E + 3) := by
      rw [Nat.pow_add, two_pow_3_eq]; omega
    have h2 : 12 * m ≤ 2 ^ (x.length + 5) := by
      rw [Nat.pow_add, two_pow_5_eq]; omega
    omega
  set M := (2 * c * 4 ^ dExp + 24) * (x.length + 1) ^ (dExp + 1)
  have hM_eq : M = 2 * (c * 4 ^ dExp * (x.length + 1) ^ (dExp + 1)) +
      24 * (x.length + 1) ^ (dExp + 1) := by
    dsimp only [M]; rw [Nat.add_mul, Nat.mul_assoc 2, Nat.mul_assoc 2]
  have hM1 : 2 * E + x.length + 10 ≤ M := by omega
  have hM2 : 2 * x.length + 14 ≤ M := by omega
  have hstep1 : (m + 1) * (Tmax + 1) + 5 * m + 4 * x.length + 25 ≤
      2 ^ (2 * E + x.length + 6) + 2 ^ (2 * x.length + 10) := by
    have hmul := Nat.mul_le_mul hm_le hT_bound
    have h2x_mul1 : (2 * 2 ^ x.length) * 2 ^ (2 * E + 3) = 2 ^ (2 * E + x.length + 4) := by
      conv_rhs => rw [show 2 * E + x.length + 4 = (x.length + 1) + (2 * E + 3) by omega,
        Nat.pow_add 2 (x.length + 1), nat_pow2_mul2]
    have h2x_mul2 : (2 * 2 ^ x.length) * 2 ^ (x.length + 5) = 2 ^ (2 * x.length + 6) := by
      conv_rhs => rw [show 2 * x.length + 6 = (x.length + 1) + (x.length + 5) by omega,
        Nat.pow_add 2 (x.length + 1), nat_pow2_mul2]
    have h41 : (2 * 2 ^ x.length) * 41 + 5 * m + 4 * x.length + 25 ≤ 2 ^ (2 * x.length + 8) := by
      have hx_le : x.length ≤ 2 ^ x.length := Nat.le_of_lt Nat.lt_two_pow_self
      have h2le : 2 ^ x.length ≤ 2 ^ (2 * x.length) := pow2_mono (by omega)
      have hpos2 : 1 ≤ 2 ^ (2 * x.length) := Nat.one_le_two_pow
      rw [Nat.pow_add, two_pow_8_eq]
      omega
    have h1a : 2 ^ (2 * E + x.length + 4) ≤ 2 ^ (2 * E + x.length + 6) :=
      pow2_mono (by omega)
    have h2a : 2 ^ (2 * x.length + 6) + 2 ^ (2 * x.length + 8) ≤ 2 ^ (2 * x.length + 10) := by
      have ha : 2 ^ (2 * x.length + 6) ≤ 2 ^ (2 * x.length + 9) :=
        pow2_mono (by omega)
      have hb : 2 ^ (2 * x.length + 8) ≤ 2 ^ (2 * x.length + 9) :=
        pow2_mono (by omega)
      have hpow : 2 ^ (2 * x.length + 10) = 2 ^ (2 * x.length + 9) * 2 := by
        rw [show 2 * x.length + 10 = (2 * x.length + 9) + 1 by omega, Nat.pow_succ]
      omega
    have hdist : (2 * 2 ^ x.length) * (2 ^ (2 * E + 3) + 2 ^ (x.length + 5) + 41) =
        (2 * 2 ^ x.length) * 2 ^ (2 * E + 3) + (2 * 2 ^ x.length) * 2 ^ (x.length + 5) +
        (2 * 2 ^ x.length) * 41 := by rw [Nat.mul_add, Nat.mul_add]
    rw [hdist, h2x_mul1, h2x_mul2] at hmul
    omega
  have hfinal : 2 ^ (2 * E + x.length + 6) + 2 ^ (2 * x.length + 10) ≤ 2 ^ M := by
    have h1 : 2 ^ (2 * E + x.length + 6) ≤ 2 ^ (M - 1) :=
      pow2_mono (by omega)
    have h2 : 2 ^ (2 * x.length + 10) ≤ 2 ^ (M - 1) :=
      pow2_mono (by omega)
    have hMpos : 1 ≤ M := by omega
    have hpowM : 2 ^ M = 2 * 2 ^ (M - 1) := by
      conv_lhs => rw [show M = (M - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    omega
  exact Nat.le_trans ht_all (Nat.le_trans hstep1 hfinal)

/-- Helper: `greedySeq d ∈ InPSPACESeq` for every `pspace`-computable martingale `d`. -/
private theorem greedySeq_inPSPACESeq (d : Martingale) (dProg : ResExpr) (c dExp : Nat)
    (hd : ∀ w : Prefix, evalVal dProg [Val.bits w] = Val.rat (d.d w) ∧
      ResourceBound.pspace.Bounds c dExp w.length
        (evalTime dProg [Val.bits w]) (evalSpace dProg [Val.bits w])) :
    InPSPACESeq (greedySeq d.d) := by
  let c1 := c + 2
  refine ⟨greedyAvoidSeqProg dProg, 4 * c1 * 2 ^ dExp + 48, dExp + 1, fun m => ?_⟩
  let envM : List Val := [Val.nat m]
  let body : ResExpr :=
    .appendBit (.var 1)
      (.ratLe
        (.letIn (.appendBit (.var 1) (.constBool true)) (dProg.shift 1 3))
        (.letIn (.appendBit (.var 1) (.constBool false)) (dProg.shift 1 3)))
  let B := c1 * (m + 2) ^ dExp
  let Smax := 4 * B + 8 * m + 40
  have hstep : ∀ j, j ≤ m →
      (evalExpr body [Val.nat j, Val.bits (greedyPrefix d.d j), Val.nat m]).1 =
        Val.bits (greedyPrefix d.d (j + 1)) ∧
      (evalExpr body [Val.nat j, Val.bits (greedyPrefix d.d j), Val.nat m]).2.2 ≤ Smax := by
    intro j hj
    set w := greedyPrefix d.d j
    have hwlen : w.length = j := greedyPrefix_length d.d j
    have hsz_j : j.size ≤ j := nat_size_le_self j
    have hsz_m : m.size ≤ m := nat_size_le_self m
    obtain ⟨hvT, hsT⟩ := hd (w ++ [true])
    obtain ⟨hvF, hsF⟩ := hd (w ++ [false])
    have hpow_j : (j + 1 + 1) ^ dExp ≤ (m + 2) ^ dExp := Nat.pow_le_pow_left (by omega) dExp
    have hlenT : (w ++ [true]).length = j + 1 := by simp [hwlen]
    have hlenF : (w ++ [false]).length = j + 1 := by simp [hwlen]
    rw [hlenT] at hsT
    rw [hlenF] at hsF
    have hsT_le : evalSpace dProg [Val.bits (w ++ [true])] ≤ B :=
      Nat.le_trans hsT (Nat.mul_le_mul (by dsimp only [c1]; omega) hpow_j)
    have hsF_le : evalSpace dProg [Val.bits (w ++ [false])] ≤ B :=
      Nat.le_trans hsF (Nat.mul_le_mul (by dsimp only [c1]; omega) hpow_j)
    have hsp := greedyBody_space_spec d dProg w [Val.nat m] B hvT hvF hsT_le hsF_le
    dsimp only at hsp
    simp only [List.length_singleton, hwlen] at hsp
    have henv : Val.envBitSize (Val.nat j :: Val.bits w :: [Val.nat m]) ≤ 3 * m + 4 := by
      simp only [Val.envBitSize, Val.bitSize, Nat.add_zero]; omega
    exact ⟨hsp.1, Nat.le_trans hsp.2 (by dsimp only [Smax]; omega)⟩
  have hiter_sp : ∀ rem j tAcc sAcc, j + rem = m + 1 → sAcc ≤ Smax → m + 2 ≤ Smax →
      (iterLoopEval (fun j acc => evalExpr body [Val.nat j, acc, Val.nat m])
        rem j (Val.bits (greedyPrefix d.d j)) tAcc sAcc).1 =
        Val.bits (greedyPrefix d.d (m + 1)) ∧
      (iterLoopEval (fun j acc => evalExpr body [Val.nat j, acc, Val.nat m])
        rem j (Val.bits (greedyPrefix d.d j)) tAcc sAcc).2.2 ≤ Smax := by
    intro rem
    induction rem with
    | zero =>
      intro j tAcc sAcc hsum hs hm
      have hj : j = m + 1 := by omega
      subst hj
      simp only [iterLoopEval, Val.bitSize, greedyPrefix_length]
      exact ⟨trivial, by omega⟩
    | succ r ih =>
      intro j tAcc sAcc hsum hs hm
      obtain ⟨hv, hsp⟩ := hstep j (by omega)
      simp only [iterLoopEval, hv]
      have hs' : max sAcc (max (evalExpr body [Val.nat j, Val.bits (greedyPrefix d.d j), Val.nat m]).2.2
          (Val.bits (greedyPrefix d.d (j + 1))).bitSize) ≤ Smax := by
        simp only [Val.bitSize, greedyPrefix_length]; omega
      exact ih (j + 1) _ _ (by omega) hs' hm
  let t0 : Nat := (evalExpr (.add (.var 0) (.constNat 1)) envM).2.1 +
    (evalExpr (.constBits []) envM).2.1 + 1
  let s0 : Nat := max (evalExpr (.add (.var 0) (.constNat 1)) envM).2.2
    (evalExpr (.constBits []) envM).2.2
  have hsz_m : m.size ≤ m := nat_size_le_self m
  have hsz_m1 : (m + 1).size ≤ m.size + 1 := by
    by_cases h0 : m = 0
    · rw [h0]; rfl
    · rw [size_eq_log_add_one (Nat.succ_ne_zero m), size_eq_log_add_one h0, Nat.succ_eq_add_one]
      have h1 : Nat.log 2 (m + 1) ≤ Nat.log 2 (2 * m) := Nat.log_mono_right (by omega)
      have h2 : Nat.log 2 (2 * m) = Nat.log 2 m + 1 := by
        rw [Nat.mul_comm, Nat.log_mul_base one_lt_two_nat h0]
      omega
  have hs0_le : s0 ≤ Smax := by
    dsimp only [s0, envM, Smax]
    simp only [evalExpr, Val.envBitSize, Val.bitSize, Val.asNat, List.getD_cons_zero,
      List.length_nil, Nat.add_zero, natSize1]
    max_omega
  obtain ⟨hval_l, hspace_l⟩ := hiter_sp (m + 1) 0 t0 s0 (by omega) hs0_le (by dsimp only [Smax]; omega)
  dsimp only [greedyPrefix] at hval_l hspace_l
  have hloop_eq : evalExpr (.loop (.add (.var 0) (.constNat 1)) (.constBits []) body) envM =
      let r := iterLoopEval (fun j acc => evalExpr body [Val.nat j, acc, Val.nat m])
        (m + 1) 0 (Val.bits []) t0 s0
      (r.1, r.2.1, max r.2.2 (Val.envBitSize envM) + 1) := by
    simp only [evalExpr, envM, t0, s0, Val.asNat, List.getD_cons_zero]
  have hval_res : evalVal (greedyAvoidSeqProg dProg) [Val.nat m] = Val.bool (greedySeq d.d m) := by
    have hstep_v : evalVal (greedyAvoidSeqProg dProg) [Val.nat m] =
        Val.bool ((evalExpr (.loop (.add (.var 0) (.constNat 1))
          (.constBits []) body) envM).1.asBits.getD m false) := rfl
    rw [hstep_v, hloop_eq]; dsimp only; rw [hval_l]; rfl
  refine ⟨hval_res, ?_⟩
  have hsp_all : evalSpace (greedyAvoidSeqProg dProg) [Val.nat m] ≤ Smax + 4 := by
    have hstep_s : evalSpace (greedyAvoidSeqProg dProg) [Val.nat m] =
        max (max (evalExpr (.loop (.add (.var 0) (.constNat 1)) (.constBits []) body) envM).2.2
            (evalExpr (.var 0) envM).2.2)
          (max (Val.envBitSize envM) 1) + 1 := rfl
    rw [hstep_s, hloop_eq]; dsimp only
    simp only [evalExpr, envM, Val.envBitSize, Val.bitSize, List.getD_cons_zero, Nat.add_zero]
    dsimp only [Smax] at hspace_l ⊢
    max_omega
  have hm2_pow : (m + 2) ^ dExp ≤ 2 ^ dExp * (m + 1) ^ dExp := by
    calc (m + 2) ^ dExp ≤ (2 * (m + 1)) ^ dExp := Nat.pow_le_pow_left (by omega) dExp
      _ = 2 ^ dExp * (m + 1) ^ dExp := Nat.mul_pow 2 _ dExp
  have hp_mono : (m + 1) ^ dExp ≤ (m + 1) ^ (dExp + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_succ dExp)
  have hm_pow : m + 1 ≤ (m + 1) ^ (dExp + 1) := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.succ_pos dExp)
  have h1_pow : 1 ≤ (m + 1) ^ (dExp + 1) := Nat.one_le_pow _ _ (Nat.succ_pos m)
  have hB_le : 4 * B ≤ 4 * c1 * 2 ^ dExp * (m + 1) ^ (dExp + 1) := by
    dsimp only [B]
    calc 4 * (c1 * (m + 2) ^ dExp) ≤ 4 * (c1 * (2 ^ dExp * (m + 1) ^ dExp)) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left c1 hm2_pow)
      _ = 4 * c1 * 2 ^ dExp * (m + 1) ^ dExp := by simp only [Nat.mul_assoc]
      _ ≤ 4 * c1 * 2 ^ dExp * (m + 1) ^ (dExp + 1) := Nat.mul_le_mul_left _ hp_mono
  have hfinal : Smax + 4 ≤ (4 * c1 * 2 ^ dExp + 48) * (m + 1) ^ (dExp + 1) := by
    dsimp only [Smax]
    have h8 : 8 * m + 44 ≤ 48 * (m + 1) ^ (dExp + 1) := by
      have : 8 * (m + 1) ≤ 8 * (m + 1) ^ (dExp + 1) := Nat.mul_le_mul_left 8 hm_pow
      have : 36 ≤ 40 * (m + 1) ^ (dExp + 1) := Nat.le_trans (by omega) (Nat.mul_le_mul_left 40 h1_pow)
      omega
    have hring : (4 * c1 * 2 ^ dExp + 48) * (m + 1) ^ (dExp + 1) =
        4 * c1 * 2 ^ dExp * (m + 1) ^ (dExp + 1) + 48 * (m + 1) ^ (dExp + 1) :=
      Nat.add_mul _ 48 _
    omega
  exact Nat.le_trans hsp_all hfinal

/-- **Resource-Bounded Measure Non-Triviality (`lutz90_measure_nonempty`):**
Every `Δ`-measure-zero set `X` has an explicit complement witness `A ∉ X` lying in `E` (for `Δ = p`),
`EXP` (for `Δ = p2`), or `ESPACE ∩ InPSPACESeq` (for `Δ = pspace`). -/
theorem lutz90_measure_nonempty {Δ : ResourceBound} {X : Set CantorSeq}
    (hX : IsMeasureZero Δ X) :
    ∃ A : CantorSeq, A ∉ X ∧
      (Δ = .p → InE A) ∧
      (Δ = .p2 → InEXP A) ∧
      (Δ = .pspace → InESPACE A ∧ InPSPACESeq A) := by
  rcases hX with ⟨d, ⟨dProg, c, dExp, hd⟩, hsuc⟩
  refine ⟨greedySeq d.d, ?_, ?_, ?_, ?_⟩
  · intro hmem
    obtain ⟨m, hm⟩ := hsuc (greedySeq d.d) hmem ((d.d []).num.natAbs + 1)
    rw [charPrefix_greedySeq] at hm
    have hle := greedyPrefix_capital_le d m
    have hlt := rat_lt_natAbs_succ (d.d [])
    exact not_le.mpr hlt (le_trans hm hle)
  · intro hΔ; subst hΔ; exact greedySeq_inE d dProg c dExp hd
  · intro hΔ; subst hΔ; exact greedySeq_inEXP d dProg c dExp hd
  · intro hΔ; subst hΔ
    have hseq := greedySeq_inPSPACESeq d dProg c dExp hd
    exact ⟨inPSPACESeq_to_inESPACE hseq, hseq⟩

/-- `E` does NOT have `p`-measure zero. -/
theorem lutz90_e_not_p_measure_zero : ¬ IsMeasureZero .p { A : CantorSeq | InE A } := by
  intro hM
  obtain ⟨A, hnot, hE, _, _⟩ := lutz90_measure_nonempty hM
  exact hnot (hE rfl)

/-- `EXP` does NOT have `p_2`-measure zero. -/
theorem lutz90_exp_not_p2_measure_zero : ¬ IsMeasureZero .p2 { A : CantorSeq | InEXP A } := by
  intro hM
  obtain ⟨A, hnot, _, hEXP, _⟩ := lutz90_measure_nonempty hM
  exact hnot (hEXP rfl)

/-- `ESPACE` does NOT have `pspace`-measure zero. -/
theorem lutz90_espace_not_pspace_measure_zero :
    ¬ IsMeasureZero .pspace { A : CantorSeq | InESPACE A } := by
  intro hM
  obtain ⟨A, hnot, _, _, hESP⟩ := lutz90_measure_nonempty hM
  exact hnot (hESP rfl).1

/-- No set can simultaneously have `Δ`-measure zero and `Δ`-measure one. -/
theorem lutz90_not_measure_zero_and_one {Δ : ResourceBound} {X : Set CantorSeq}
    (h0 : IsMeasureZero Δ X) (h1 : IsMeasureOne Δ X) : False := by
  have huniv : IsMeasureZero Δ Set.univ := by
    have : (Set.univ : Set CantorSeq) = X ∪ Xᶜ := (Set.union_compl_self X).symm
    rw [this]
    exact isMeasureZero_union h0 h1
  obtain ⟨A, hnot, _, _, _⟩ := lutz90_measure_nonempty huniv
  exact hnot trivial

/-! ## Section 2: `P` (`SATCertificate.InP`) and `SPARSE` Are `p`-Meager and `p`-Measure Zero -/

/-- Monotonicity of `BinaryMachine.boundedRun`: once `haltOutput p c = some b`, extra fuel leaves
the configuration fixed. -/
theorem binaryMachine_boundedRun_fixed_of_halt (p : PNP.BinaryMachine.Program)
    (c : PNP.BinaryMachine.Config) {b : Bool} (hh : PNP.BinaryMachine.haltOutput p c = some b) :
    ∀ fuel : Nat, (PNP.BinaryMachine.boundedRun p fuel c).1 = c
  | 0 => rfl
  | fuel + 1 => by
    have hstep : PNP.BinaryMachine.step p c = none := PNP.BinaryMachine.haltOutput_halts p c hh
    have hrec : ∀ f : Nat, (PNP.BinaryMachine.boundedRun p f c).1 = c := by
      intro f
      induction f with
      | zero => rfl
      | succ n ih =>
        change (PNP.BinaryMachine.tick p (PNP.BinaryMachine.boundedRun p n c)).1 = c
        unfold PNP.BinaryMachine.tick
        rw [ih, hstep]
        exact ih
    exact hrec (fuel + 1)

/-- Fuel monotonicity of `PNP.BinaryMachine.evaluate`: if `evaluate p x T = some b` and `T ≤ T'`,
then `evaluate p x T' = some b`. -/
theorem binaryMachine_evaluate_mono (p : PNP.BinaryMachine.Program) (x : Word) {T T' : Nat}
    {b : Bool} (hT : T ≤ T') (heval : PNP.BinaryMachine.evaluate p x T = some b) :
    PNP.BinaryMachine.evaluate p x T' = some b := by
  have hrec : ∀ k : Nat, (PNP.BinaryMachine.boundedRun p (T + k) (PNP.BinaryMachine.initial x)).1 =
      (PNP.BinaryMachine.boundedRun p T (PNP.BinaryMachine.initial x)).1 := by
    intro k
    induction k with
    | zero => rfl
    | succ n ih =>
      change (PNP.BinaryMachine.tick p (PNP.BinaryMachine.boundedRun p (T + n)
        (PNP.BinaryMachine.initial x))).1 = _
      unfold PNP.BinaryMachine.tick
      rw [ih]
      have hst : PNP.BinaryMachine.step p
          (PNP.BinaryMachine.boundedRun p T (PNP.BinaryMachine.initial x)).1 = none :=
        PNP.BinaryMachine.haltOutput_halts p _ heval
      rw [hst]
      exact ih
  rw [show T' = T + (T' - T) by omega]
  unfold PNP.BinaryMachine.evaluate at heval ⊢
  rw [hrec (T' - T)]
  exact heval

/-- Elementary exponential-beats-polynomial bound: for every `c k : Nat`, there exists `N₀` such
that for all `n ≥ N₀`, `c * (n + 1) ^ k < 2 ^ n`. -/
theorem exists_poly_lt_two_pow (c k : Nat) :
    ∃ N₀ : Nat, ∀ n ≥ N₀, c * (n + 1) ^ k < 2 ^ n := by
  have hlin : ∀ a : Nat, ∃ M : Nat, ∀ t ≥ M, a * (t + 1) < 2 ^ t := by
    intro a
    refine ⟨a + 5, fun t ht => ?_⟩
    have hquad : ∀ r : Nat, 5 ≤ r → r * r < 2 ^ r := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base => exact Nat.lt_succ_self 30 |> fun _ => by simp [Nat.pow_succ]
      | succ u hu ihu =>
        rw [Nat.pow_succ]
        have hlin2 : 2 * u + 1 < u * u := by
          have : 5 * u ≤ u * u := Nat.mul_le_mul_right u hu
          omega
        have hsucc : (u + 1) * (u + 1) = u * u + (2 * u + 1) := by
          rw [Nat.succ_mul, Nat.mul_succ]; omega
        omega
    have h5 : 5 ≤ t := by omega
    have hq := hquad t h5
    have hat : a + 1 ≤ t := by omega
    have h2 : a * (t + 1) ≤ t * t := by
      calc a * (t + 1) = a * t + a := Nat.mul_succ a t
        _ ≤ (t - 1) * t + t := Nat.add_le_add (Nat.mul_le_mul_right t (by omega)) (by omega)
        _ = t * t := by rw [← Nat.succ_mul (t - 1) t, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    omega
  obtain ⟨M, hM⟩ := hlin (c + 1 + (k + 1))
  refine ⟨(k + 1) * (M + 2), fun n hn => ?_⟩
  set q := n / (k + 1)
  have hqM : M ≤ q := by
    have h1 : (k + 1) * M ≤ n := Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) hn
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr (by rw [Nat.mul_comm]; exact h1)
  have hq2 : 2 ≤ q := by
    have h1 : (k + 1) * 2 ≤ n := Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) hn
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr (by rw [Nat.mul_comm]; exact h1)
  have hbase : (c + 1 + (k + 1)) * (q + 1) < 2 ^ q := hM q hqM
  have hn_le : n + 1 ≤ (k + 1) * (q + 1) := by
    have hdiv : (k + 1) * q + n % (k + 1) = n := Nat.div_add_mod n (k + 1)
    have hmod : n % (k + 1) < k + 1 := Nat.mod_lt n (Nat.succ_pos k)
    have hring : (k + 1) * (q + 1) = (k + 1) * q + (k + 1) := Nat.mul_succ (k + 1) q
    omega
  have h1 : n + 1 < 2 ^ q := by
    have : (k + 1) * (q + 1) ≤ (c + 1 + (k + 1)) * (q + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have h2 : c + 1 < 2 ^ q := by
    have : c + 1 ≤ (c + 1 + (k + 1)) * (q + 1) :=
      Nat.le_trans (by omega) (Nat.mul_le_mul_left _ (Nat.succ_pos q))
    omega
  have hprod : (c + 1) * (n + 1) ^ k < (2 ^ q) * (2 ^ q) ^ k := by
    have hpow : (n + 1) ^ k ≤ (2 ^ q) ^ k := Nat.pow_le_pow_left (Nat.le_of_lt h1) k
    have hpos : 0 < (2 ^ q) ^ k := Nat.pow_pos (Nat.one_le_two_pow)
    calc (c + 1) * (n + 1) ^ k ≤ (c + 1) * (2 ^ q) ^ k := Nat.mul_le_mul_left _ hpow
      _ < (2 ^ q) * (2 ^ q) ^ k := Nat.mul_lt_mul_of_pos_right h2 hpos
  have hpow_eq : (2 ^ q) * (2 ^ q) ^ k = 2 ^ ((k + 1) * q) := by
    rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q k, Nat.add_comm q (k * q)]
  have hkq_le : (k + 1) * q ≤ n := Nat.mul_div_le n (k + 1)
  have hpow_le : 2 ^ ((k + 1) * q) ≤ 2 ^ n := pow2_mono hkq_le
  have hc_le : c * (n + 1) ^ k ≤ (c + 1) * (n + 1) ^ k :=
    Nat.mul_le_mul_right _ (Nat.le_succ c)
  omega

/-- Consequence for `CantorSeq` indices: for every `c k : Nat`, there exists `M₀ : Nat` such that
for all `m ≥ M₀`, `c * ((natToWord m).length + 1) ^ k ≤ m`. -/
theorem exists_poly_log_le_index (c k : Nat) :
    ∃ M₀ : Nat, ∀ m ≥ M₀, c * ((natToWord m).length + 1) ^ k ≤ m := by
  obtain ⟨N₀, hN₀⟩ := exists_poly_lt_two_pow (2 * c + 1) k
  refine ⟨2 ^ (N₀ + 1), fun m hm => ?_⟩
  rw [natToWord_length]
  set n := Nat.log 2 (m + 1)
  have hn_ge : N₀ + 1 ≤ n :=
    (Nat.le_log_iff_pow_le one_lt_two_nat (by omega)).mpr (by omega)
  have hlt := hN₀ n (by omega)
  have h2n : 2 ^ n ≤ m + 1 := Nat.pow_log_le_self 2 (by omega)
  have hpos : 1 ≤ (n + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hle : c * (n + 1) ^ k + 1 ≤ (2 * c + 1) * (n + 1) ^ k := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc 2 c _]
    omega
  omega

/-- Characteristic-sequence lift of `PNP.SATCertificate.InP`. -/
def ClassP : Set CantorSeq := { A : CantorSeq | PNP.SATCertificate.InP (langOfSeq A) }

/-- Part 1 of `ClassP` smallness: `ClassP` is `p`-meager via fuel-capped universal `BinaryMachine.evalCode`. -/
private theorem classP_isMeager_p : IsMeager .p ClassP := by
  let h : Nat → Prefix → Prefix := fun i w =>
    let e := (Nat.unpair i).1
    let M := (Nat.unpair i).2
    let w' := w ++ List.replicate (M - w.length) false
    let b := (PNP.BinaryMachine.evalCode e (natToWord w'.length) w'.length).getD false
    w' ++ [!b]
  let Xseq : Nat → Set CantorSeq := fun i =>
    let e := (Nat.unpair i).1
    let M := (Nat.unpair i).2
    { A ∈ ClassP | ∀ m ≥ M, PNP.BinaryMachine.evalCode e (natToWord m) m = some (A m) }
  let eProg : ResExpr :=
    .letIn (.unpairFst (.var 0))
      (.letIn (.unpairSnd (.var 1))
        (.letIn (.appendRep (.var 3) (.sub (.var 0) (.bitsLen (.var 3))) (.constBool false))
          (.letIn (.tmEval (.var 2) (.natToWordE (.bitsLen (.var 0))) (.bitsLen (.var 0)))
            (.appendBit (.var 1) (.notBool (.ite (.fst (.var 0)) (.snd (.var 0)) (.constBool false)))))))
  refine ⟨h, Xseq, ?_, ⟨eProg, 128, 3, fun i w => ?_⟩, ?_, ?_⟩
  · intro i w
    dsimp only [h]
    exact strictPrefixExtends_of_le_of_lt ⟨List.replicate ((Nat.unpair i).2 - w.length) false, rfl⟩
      (strictPrefixExtends_append_bit _ _)
  · set e := (Nat.unpair i).1
    set M := (Nat.unpair i).2
    set w' := w ++ List.replicate (M - w.length) false
    have he_le : e ≤ i := Nat.unpair_left_le i
    have hM_le : M ≤ i := Nat.unpair_right_le i
    have hw'_len : w'.length ≤ i + w.length := by
      simp only [w', List.length_append, List.length_replicate]; omega
    have hsz_i : i.size ≤ i := nat_size_le_self i
    have hsz_e : e.size ≤ i := Nat.le_trans (nat_size_le_self e) he_le
    have hsz_M : M.size ≤ i := Nat.le_trans (nat_size_le_self M) hM_le
    have hsz_wl : w.length.size ≤ w.length := nat_size_le_self w.length
    have hsz_w'l : w'.length.size ≤ i + w.length :=
      Nat.le_trans (nat_size_le_self w'.length) hw'_len
    have hnw_len : (natToWord w'.length).length ≤ i + w.length :=
      Nat.le_trans (natToWord_length_le _) hw'_len
    let env0 : List Val := [Val.nat i, Val.bits w]
    let env1 : List Val := [Val.nat e, Val.nat i, Val.bits w]
    let env2 : List Val := [Val.nat M, Val.nat e, Val.nat i, Val.bits w]
    let env3 : List Val := [Val.bits w', Val.nat M, Val.nat e, Val.nat i, Val.bits w]
    let tmRes := PNP.BinaryMachine.evalCode e (natToWord w'.length) w'.length
    let tmVal : Val := match tmRes with
      | none => Val.pair (Val.bool false) (Val.bool false)
      | some b => Val.pair (Val.bool true) (Val.bool b)
    let env4 : List Val := tmVal :: env3
    have hval_res : evalVal eProg env0 = Val.bits (h i w) := by
      have h1 : evalVal eProg env0 =
          (evalExpr (.appendBit (.var 1) (.notBool (.ite (.fst (.var 0)) (.snd (.var 0))
            (.constBool false)))) env4).1 := rfl
      rw [h1]
      dsimp only [h, env4, env3, tmVal, tmRes]
      cases PNP.BinaryMachine.evalCode e (natToWord w'.length) w'.length with
      | none => rfl
      | some b => rfl
    refine ⟨hval_res, ?_⟩
    set K := i + w.length + 1
    set Ksq := K * K
    set Kcu := K ^ 3
    have hK_eq : K = i + w.length + 1 := rfl
    have hK_pos : 1 ≤ K := by omega
    have hK_sq : K ≤ Ksq := Nat.le_mul_of_pos_right K hK_pos
    have hK_cu : Ksq ≤ Kcu := by
      dsimp only [Kcu, Ksq]; rw [cube_eq_mul_mul]; exact Nat.le_mul_of_pos_right _ hK_pos
    have hK_le_cu : K ≤ Kcu := Nat.le_trans hK_sq hK_cu
    have h1_cu : 1 ≤ Kcu := Nat.one_le_pow _ _ hK_pos
    have he_sz : (Nat.unpair i).1.size ≤ i := hsz_e
    have hM_sz : (Nat.unpair i).2.size ≤ i := hsz_M
    have h1_t : (evalExpr (.unpairFst (.var 0)) env0).2.1 ≤ Ksq + 8 * K := by
      simp only [evalExpr, env0, Val.bitSize, Val.asNat, List.getD_cons_zero]
      have : (i.size + 1) * (i.size + 1) ≤ Ksq := Nat.mul_le_mul (by omega) (by omega)
      omega
    have h1_s : (evalExpr (.unpairFst (.var 0)) env0).2.2 ≤ 4 * K := by
      simp only [evalExpr, env0, Val.bitSize, Val.envBitSize, Val.asNat, List.getD_cons_zero,
        Nat.add_zero]
      max_omega
    have h2_t : (evalExpr (.unpairSnd (.var 1)) env1).2.1 ≤ Ksq + 8 * K := by
      simp only [evalExpr, env1, Val.bitSize, Val.asNat, List.getD_cons_zero, List.getD_cons_succ]
      have : (i.size + 1) * (i.size + 1) ≤ Ksq := Nat.mul_le_mul (by omega) (by omega)
      omega
    have h2_s : (evalExpr (.unpairSnd (.var 1)) env1).2.2 ≤ 6 * K := by
      simp only [evalExpr, env1, Val.bitSize, Val.envBitSize, Val.asNat, List.getD_cons_zero,
        List.getD_cons_succ, Nat.add_zero]
      max_omega
    have hsub_le : M - w.length ≤ i := by omega
    have hsub_sz : (M - w.length).size ≤ i := Nat.le_trans (nat_size_le_self _) hsub_le
    have henv2 : Val.envBitSize env2 ≤ 6 * K + 4 := by
      simp only [env2, Val.envBitSize, Val.bitSize, Nat.add_zero]; omega
    have h3B : Bounded (.appendRep (.var 3) (.sub (.var 0) (.bitsLen (.var 3))) (.constBool false))
        env2 (.bits w') (12 * K + 12) (16 * K + 12) :=
      (Bounded.appendRep (Bounded.var (v := .bits w) rfl)
        (Bounded.sub (Bounded.var (v := .nat M) rfl) (Bounded.bitsLen (Bounded.var (v := .bits w) rfl)))
        (Bounded.constBool false env2)).mono (by bs_omega) (by bs_max)
    have h3_t := h3B.2.1
    have h3_s := h3B.2.2
    have hsim : (e.size + (natToWord w'.length).length + w'.length + 1) * (w'.length + 1) ≤ 4 * Ksq := by
      calc _ ≤ (4 * K) * K := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * Ksq := by dsimp only [Ksq]; exact Nat.mul_assoc 4 K K
    have henv3 : Val.envBitSize env3 ≤ 10 * K := by
      simp only [env3, Val.envBitSize, Val.bitSize, Nat.add_zero]; omega
    have h4B : Bounded (.tmEval (.var 2) (.natToWordE (.bitsLen (.var 0))) (.bitsLen (.var 0)))
        env3 tmVal (8 * Ksq + 12 * K) (24 * K) :=
      (Bounded.tmEval (Bounded.var (v := .nat e) rfl)
        (Bounded.natToWordE (Bounded.bitsLen (Bounded.var (v := .bits w') rfl)))
        (Bounded.bitsLen (Bounded.var (v := .bits w') rfl))).mono
        (by bs_omega) (by cases PNP.BinaryMachine.evalCode e (natToWord w'.length) w'.length <;> bs_max)
    have h4_t := h4B.2.1
    have h4_s := h4B.2.2
    have h5_t : (evalExpr (.appendBit (.var 1) (.notBool (.ite (.fst (.var 0)) (.snd (.var 0))
        (.constBool false)))) env4).2.1 ≤ 6 * K + 20 := by
      have htm_bs : tmVal.bitSize = 3 := by dsimp only [tmVal]; cases tmRes <;> rfl
      have hite_t : (evalExpr (.ite (.fst (.var 0)) (.snd (.var 0)) (.constBool false)) env4).2.1 ≤ 12 := by
        rw [evalExpr_ite_time]
        have hc_t : (evalExpr (.fst (.var 0)) env4).2.1 = 5 := by
          change tmVal.bitSize + 1 + 1 = 5; rw [htm_bs]
        have ht_t : (evalExpr (.snd (.var 0)) env4).2.1 = 5 := by
          change tmVal.bitSize + 1 + 1 = 5; rw [htm_bs]
        have hf_t : (evalExpr (.constBool false) env4).2.1 = 1 := rfl
        rw [hc_t, ht_t, hf_t]; split_ifs <;> omega
      have h1 : (evalExpr (.appendBit (.var 1) (.notBool (.ite (.fst (.var 0)) (.snd (.var 0))
          (.constBool false)))) env4).2.1 =
          (evalExpr (.var 1) env4).2.1 +
          ((evalExpr (.ite (.fst (.var 0)) (.snd (.var 0)) (.constBool false)) env4).2.1 + 1) +
          w'.length + 2 := rfl
      have hvar1 : (evalExpr (.var 1) env4).2.1 = w'.length + 2 := rfl
      rw [h1, hvar1]; omega
    have h5_s : (evalExpr (.appendBit (.var 1) (.notBool (.ite (.fst (.var 0)) (.snd (.var 0))
        (.constBool false)))) env4).2.2 ≤ 24 * K + 20 := by
      have htm_bs : tmVal.bitSize = 3 := by dsimp only [tmVal]; cases tmRes <;> rfl
      have hfst_bs : tmVal.projFst.bitSize = 1 := by dsimp only [tmVal]; cases tmRes <;> rfl
      have hsnd_bs : tmVal.projSnd.bitSize = 1 := by dsimp only [tmVal]; cases tmRes <;> rfl
      have henv4 : Val.envBitSize env4 ≤ 14 * K := by
        simp only [env4, env3, Val.envBitSize, Val.bitSize, htm_bs, Nat.add_zero]; omega
      have hite_s : (evalExpr (.ite (.fst (.var 0)) (.snd (.var 0)) (.constBool false)) env4).2.2 ≤
          Val.envBitSize env4 + 8 := by
        rw [evalExpr_ite_space]
        have hc_s : (evalExpr (.fst (.var 0)) env4).2.2 ≤ Val.envBitSize env4 + 5 := by
          change max (max (Val.envBitSize env4) tmVal.bitSize + 1)
            (max (Val.envBitSize env4) tmVal.projFst.bitSize) + 1 ≤ _
          rw [htm_bs, hfst_bs]; omega
        have ht_s : (evalExpr (.snd (.var 0)) env4).2.2 ≤ Val.envBitSize env4 + 5 := by
          change max (max (Val.envBitSize env4) tmVal.bitSize + 1)
            (max (Val.envBitSize env4) tmVal.projSnd.bitSize) + 1 ≤ _
          rw [htm_bs, hsnd_bs]; omega
        have hf_s : (evalExpr (.constBool false) env4).2.2 ≤ Val.envBitSize env4 + 2 := by
          change max (Val.envBitSize env4) 1 + 1 ≤ _; omega
        split_ifs <;> omega
      have h1 : (evalExpr (.appendBit (.var 1) (.notBool (.ite (.fst (.var 0)) (.snd (.var 0))
          (.constBool false)))) env4).2.2 =
          max (max (evalExpr (.var 1) env4).2.2
            (max (evalExpr (.ite (.fst (.var 0)) (.snd (.var 0)) (.constBool false)) env4).2.2
              (max (Val.envBitSize env4) 1) + 1))
            (max (Val.envBitSize env4) ((w' ++ [!(evalExpr (.ite (.fst (.var 0)) (.snd (.var 0))
              (.constBool false)) env4).1.asBool]).length + 1)) + 1 := rfl
      rw [h1]
      have hvar1 : (evalExpr (.var 1) env4).2.2 = max (Val.envBitSize env4) (w'.length + 1) + 1 := rfl
      rw [hvar1]
      simp only [List.length_append, List.length_singleton]
      max_omega
    have hv0 : (evalExpr (.unpairFst (.var 0)) env0).1 = Val.nat e := rfl
    have hv1 : (evalExpr (.unpairSnd (.var 1)) env1).1 = Val.nat M := rfl
    have hv2 : (evalExpr (.appendRep (.var 3) (.sub (.var 0) (.bitsLen (.var 3)))
        (.constBool false)) env2).1 = Val.bits w' := rfl
    have hv3 : (evalExpr (.tmEval (.var 2) (.natToWordE (.bitsLen (.var 0)))
        (.bitsLen (.var 0))) env3).1 = tmVal := rfl
    have hdecomp_t : evalTime eProg env0 =
        (evalExpr (.unpairFst (.var 0)) env0).2.1 +
        ((evalExpr (.unpairSnd (.var 1)) env1).2.1 +
        ((evalExpr (.appendRep (.var 3) (.sub (.var 0) (.bitsLen (.var 3))) (.constBool false)) env2).2.1 +
        ((evalExpr (.tmEval (.var 2) (.natToWordE (.bitsLen (.var 0))) (.bitsLen (.var 0))) env3).2.1 +
        (evalExpr (.appendBit (.var 1) (.notBool (.ite (.fst (.var 0)) (.snd (.var 0))
          (.constBool false)))) env4).2.1 + 1) + 1) + 1) + 1 := by
      dsimp only [eProg, evalTime]
      rw [evalExpr_letIn_time, hv0, evalExpr_letIn_time, hv1,
        evalExpr_letIn_time, hv2, evalExpr_letIn_time, hv3]
    have hdecomp_s : evalSpace eProg env0 =
        max (evalExpr (.unpairFst (.var 0)) env0).2.2
        (max (evalExpr (.unpairSnd (.var 1)) env1).2.2
        (max (evalExpr (.appendRep (.var 3) (.sub (.var 0) (.bitsLen (.var 3))) (.constBool false)) env2).2.2
        (max (evalExpr (.tmEval (.var 2) (.natToWordE (.bitsLen (.var 0))) (.bitsLen (.var 0))) env3).2.2
        (evalExpr (.appendBit (.var 1) (.notBool (.ite (.fst (.var 0)) (.snd (.var 0))
          (.constBool false)))) env4).2.2 + 1) + 1) + 1) + 1 := by
      dsimp only [eProg, evalSpace]
      rw [evalExpr_letIn_space, hv0, evalExpr_letIn_space, hv1,
        evalExpr_letIn_space, hv2, evalExpr_letIn_space, hv3]
    constructor
    · change evalTime eProg env0 ≤ 128 * Kcu
      rw [hdecomp_t]; omega
    · change evalSpace eProg env0 ≤ 128 * Kcu
      rw [hdecomp_s]; max_omega
  · intro A hA
    rcases hA with ⟨p, c, k, hp⟩
    obtain ⟨M₀, hM₀⟩ := exists_poly_log_le_index c k
    refine ⟨Nat.pair (Encodable.encode p) M₀, ⟨⟨p, c, k, hp⟩, fun m hm => ?_⟩⟩
    simp only [Nat.unpair_pair] at hm ⊢
    rw [PNP.BinaryMachine.evalCode_encode]
    have hle := hM₀ m hm
    have hrun := hp (natToWord m)
    simp only [langOfSeq, wordToNat_natToWord] at hrun
    exact binaryMachine_evaluate_mono p (natToWord m) hle hrun
  · intro i w A hA hExt
    rcases hA with ⟨_, hsim⟩
    dsimp only [h] at hExt
    set e := (Nat.unpair i).1
    set M := (Nat.unpair i).2
    set w' := w ++ List.replicate (M - w.length) false
    have hw'_ge : M ≤ w'.length := by simp [w']; omega
    have hev := hsim w'.length hw'_ge
    have hlt : w'.length < (w' ++ [!(PNP.BinaryMachine.evalCode e (natToWord w'.length)
        w'.length).getD false]).length := by simp
    have hbit := hExt w'.length hlt
    simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton, hev,
      Option.getD_some] at hbit
    cases hAbit : A w'.length <;> simp [hAbit] at hbit

/-- Single-bit betting transition for the `k`-th component martingale covering `ClassP`. -/
private def pStep (k j : Nat) (b : Bool) (acc : Nat) : Nat :=
  let e := (Nat.unpair k).1
  let M := (Nat.unpair k).2
  if j < k ∨ j < M then acc
  else match PNP.BinaryMachine.evalCode e (natToWord j) j with
    | none => acc
    | some ans => if b == ans then 2 * acc else 0

/-- Integer component martingale `pComp k w` betting on machine `(Nat.unpair k).1` from index `max k M`. -/
private def pComp (k : Nat) (w : Prefix) : Nat :=
  (List.range w.length).foldl (fun acc j => pStep k j (w.getD j false) acc) 1

private theorem foldl_range_snoc_congr {α : Type} (f : α → Nat → Bool → α)
    (w : Prefix) (b : Bool) (init : α) :
    (List.range w.length).foldl (fun a j => f a j ((w ++ [b]).getD j false)) init =
      (List.range w.length).foldl (fun a j => f a j (w.getD j false)) init := by
  have hcongr : ∀ (l : List Nat) (acc : α), (∀ j ∈ l, j < w.length) →
      l.foldl (fun a j => f a j ((w ++ [b]).getD j false)) acc =
      l.foldl (fun a j => f a j (w.getD j false)) acc := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro acc hall
      have hx : x < w.length := hall x (List.mem_cons_self ..)
      have hget : (w ++ [b]).getD x false = w.getD x false := by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hx,
          List.getElem_append_left hx]
      simp only [List.foldl_cons, hget]
      exact ih _ (fun j hj => hall j (List.mem_cons_of_mem x hj))
  exact hcongr (List.range w.length) init (fun j hj => List.mem_range.mp hj)

private theorem prefix_getD_snoc_last (w : Prefix) (b : Bool) :
    (w ++ [b]).getD w.length false = b := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (le_refl _)]; simp

private theorem pComp_snoc (k : Nat) (w : Prefix) (b : Bool) :
    pComp k (w ++ [b]) = pStep k w.length b (pComp k w) := by
  dsimp only [pComp]
  simp only [List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
    List.foldl_cons, List.foldl_nil, prefix_getD_snoc_last]
  congr 1; exact foldl_range_snoc_congr (fun acc j bit => pStep k j bit acc) w b 1

private theorem pComp_cons (k : Nat) (w : Prefix) :
    2 * pComp k w = pComp k (w ++ [false]) + pComp k (w ++ [true]) := by
  rw [pComp_snoc, pComp_snoc]
  dsimp only [pStep]
  split_ifs
  · omega
  · cases PNP.BinaryMachine.evalCode (Nat.unpair k).1 (natToWord w.length) w.length with
    | none => simp; omega
    | some ans => cases ans <;> simp

private theorem pComp_inact (k : Nat) (w : Prefix) (hwk : w.length ≤ k) : pComp k w = 1 := by
  dsimp only [pComp]
  have hfix : ∀ (l : List Nat), (∀ j ∈ l, j < k) →
      l.foldl (fun acc j => pStep k j (w.getD j false) acc) 1 = 1 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a as ih =>
      intro hall
      simp only [List.foldl_cons]
      have ha : a < k := hall a (List.mem_cons_self ..)
      have hst : pStep k a (w.getD a false) 1 = 1 := by
        dsimp only [pStep]; simp only [Or.inl ha, ↓reduceIte]
      rw [hst]
      exact ih (fun j hj => hall j (List.mem_cons_of_mem a hj))
  exact hfix (List.range w.length) (fun j hj => by have := List.mem_range.mp hj; omega)

private theorem pComp_le_pow (k : Nat) (w : Prefix) : pComp k w ≤ 2 ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [pComp]
  | append_singleton ws b ih =>
    rw [pComp_snoc, List.length_append, List.length_singleton, Nat.pow_succ]
    dsimp only [pStep]
    split_ifs
    · omega
    · cases PNP.BinaryMachine.evalCode (Nat.unpair k).1 (natToWord ws.length) ws.length with
      | none => simp; omega
      | some ans => simp only; split_ifs <;> omega

private def pInnerBody : ResExpr :=
  .ite (.orBool (.ltNat (.var 0) (.var 4)) (.ltNat (.var 0) (.var 2)))
    (.var 1)
    (.letIn (.tmEval (.var 3) (.natToWordE (.var 0)) (.var 0))
      (.ite (.fst (.var 0))
        (.ite (.eqBool (.bitAt (.var 7) (.var 1)) (.snd (.var 0)))
          (.mul (.constNat 2) (.var 2))
          (.constNat 0))
        (.var 2)))

private def pOuterBody : ResExpr :=
  .letIn (.unpairFst (.var 0))
    (.letIn (.unpairSnd (.var 1))
      (.add (.var 3)
        (.mul (.pow (.constNat 2) (.sub (.bitsLen (.var 4)) (.var 2)))
          (.loop (.bitsLen (.var 4)) (.constNat 1) pInnerBody))))

private def pMartProg : ResExpr :=
  .ratDivNat
    (.loop (.add (.bitsLen (.var 0)) (.constNat 1)) (.constNat 1) pOuterBody)
    (.pow (.constNat 2) (.add (.bitsLen (.var 0)) (.constNat 1)))

/-- Helper: inner loop `Bounded` specification for `pComp k w`. -/
private theorem pInner_bounded (w : Prefix) (k sumAcc : Nat) (hk : k ≤ w.length)
    (hsum_le : sumAcc ≤ 2 ^ (2 * w.length + 2)) :
    let L := w.length
    let K := L + 1
    let envIn : List Val := [Val.nat (Nat.unpair k).2, Val.nat (Nat.unpair k).1, Val.nat k, Val.nat sumAcc, Val.bits w]
    Bounded (.loop (.bitsLen (.var 4)) (.constNat 1) pInnerBody) envIn (.nat (pComp k w))
      (128 * K ^ 3) (48 * K) := by
  intro L K envIn
  have hK_pos : 1 ≤ K := Nat.succ_pos L
  have hK12 : K ≤ K * K := Nat.le_mul_of_pos_right K hK_pos
  have hK23 : K * K ≤ K ^ 3 := by rw [cube_eq_mul_mul]; exact Nat.le_mul_of_pos_right _ hK_pos
  have hK13 : K ≤ K ^ 3 := Nat.le_trans hK12 hK23
  have h1_2 : 1 ≤ K * K := Nat.mul_pos hK_pos hK_pos
  have h1_3 : 1 ≤ K ^ 3 := Nat.one_le_pow _ _ hK_pos
  have hsz_wl : w.length.size ≤ L := nat_size_le_self L
  set e := (Nat.unpair k).1
  set M := (Nat.unpair k).2
  have he_le : e ≤ L := Nat.le_trans (Nat.unpair_left_le k) hk
  have hM_le : M ≤ L := Nat.le_trans (Nat.unpair_right_le k) hk
  have hsz_e : e.size ≤ L := Nat.le_trans (nat_size_le_self e) he_le
  have hsz_M : M.size ≤ L := Nat.le_trans (nat_size_le_self M) hM_le
  have hsz_e' : (Nat.unpair k).1.size ≤ L := hsz_e
  have hsz_M' : (Nat.unpair k).2.size ≤ L := hsz_M
  have hsz_k : k.size ≤ L := Nat.le_trans (nat_size_le_self k) hk
  have hsz_sum : sumAcc.size ≤ 2 * L + 3 := size_le_pow hsum_le (by omega)
  have henvIn : Val.envBitSize envIn ≤ 6 * K + 3 := by
    simp only [envIn, Val.envBitSize, Val.bitSize, Nat.add_zero]; omega
  have hnB : Bounded (.bitsLen (.var 4)) envIn (.nat w.length) (2 * K + 2) (12 * K) :=
    bBitsLenV rfl
  have hiB : Bounded (.constNat 1) envIn (.nat 1) 4 (12 * K) :=
    bConstN 1 envIn
  have hloop := Bounded.loop (α := Nat) Val.nat (fun j a => pStep k j (w.getD j false) a)
    (fun j a => a ≤ 2 ^ j) (96 * (K * K) - 1) (40 * K) hnB hiB (by simp) (by max_omega)
    (by bs_omega) (fun j a hj ha => by
      have hsz_j : j.size ≤ L := Nat.le_trans (nat_size_le_self j) (by omega)
      have hsz_a : a.size ≤ L + 1 := size_le_pow ha (by omega)
      have hnw_j : (natToWord j).length ≤ L := Nat.le_trans (natToWord_length_le j) (by omega)
      have hnext : pStep k j (w.getD j false) a ≤ 2 ^ (j + 1) := by
        dsimp only [pStep]; rw [Nat.pow_succ, Nat.mul_comm]
        split_ifs
        · omega
        · cases PNP.BinaryMachine.evalCode (Nat.unpair k).1 (natToWord j) j with
          | none => simp; omega
          | some ans => dsimp only; split_ifs <;> omega
      have hsz_next : (pStep k j (w.getD j false) a).size ≤ L + 2 := size_le_pow hnext (by omega)
      let envJ : List Val := [Val.nat j, Val.nat a, Val.nat M, Val.nat e, Val.nat k, Val.nat sumAcc, Val.bits w]
      have henvJ : Val.envBitSize envJ ≤ 9 * K + 5 := by
        simp only [envJ, Val.envBitSize, Val.bitSize, Nat.add_zero]; omega
      have hlt1 : Bounded (.ltNat (.var 0) (.var 4)) envJ (.bool (decide (j < k))) (8 * K) (18 * K) :=
        bLtVar rfl rfl
      have hlt2 : Bounded (.ltNat (.var 0) (.var 2)) envJ (.bool (decide (j < M))) (8 * K) (18 * K) :=
        bLtVar rfl rfl
      have hcondB : Bounded (.orBool (.ltNat (.var 0) (.var 4)) (.ltNat (.var 0) (.var 2))) envJ
          (.bool (decide (j < k) || decide (j < M))) (18 * K) (20 * K) :=
        (Bounded.orBool hlt1 hlt2).mono (by omega) (by max_omega)
      have hbody : Bounded pInnerBody envJ (.nat (pStep k j (w.getD j false) a)) (96 * (K * K) - 1) (40 * K) := by
        refine (Bounded.ite hcondB (v := .nat (pStep k j (w.getD j false) a))
          (tt := 4 * K) (st := 20 * K) (te := 72 * (K * K)) (se := 36 * K)
          (fun hc => ?_) (fun hc => ?_)).mono (by omega) (by max_omega)
        · have hlt : j < k ∨ j < (Nat.unpair k).2 := by simpa [M, Bool.or_eq_true, decide_eq_true_eq] using hc
          have hps : pStep k j (w.getD j false) a = a := by dsimp only [pStep]; simp only [hlt, ↓reduceIte]
          rw [hps]
          exact bVarN rfl
        · have hnot : ¬ (j < k ∨ j < (Nat.unpair k).2) := by
            intro h; rcases h with h1 | h2
            · simp [h1] at hc
            · simp [M, h2] at hc
          have hnwB : Bounded (.natToWordE (.var 0)) envJ (.bits (natToWord j)) (4 * K) (20 * K) :=
            (Bounded.natToWordE (Bounded.var (v := .nat j) rfl)).mono
              (by bs_omega) (by bs_max)
          have htm := Bounded.tmEval (Bounded.var (env := envJ) (k := 3) (v := .nat e) rfl)
            hnwB (Bounded.var (env := envJ) (k := 0) (v := .nat j) rfl)
          have hsim : (e.size + (natToWord j).length + j + 1) * (j + 1) ≤ 4 * (K * K) := by
            calc _ ≤ (4 * K) * K := Nat.mul_le_mul (by omega) (by omega)
              _ = 4 * (K * K) := Nat.mul_assoc 4 K K
          have htm' := htm.mono (by bs_omega : _ ≤ 16 * (K * K))
            (by bs_max : _ ≤ 24 * K)
          refine (Bounded.letIn htm' (t2 := 54 * (K * K)) (s2 := 34 * K) ?_).mono (by omega) (by max_omega)
          dsimp only [pStep]; simp only [hnot, ↓reduceIte]
          cases hres : PNP.BinaryMachine.evalCode e (natToWord j) j with
          | none =>
            let envT := Val.pair (.bool false) (.bool false) :: envJ
            have henvT : Val.envBitSize envT ≤ 9 * K + 9 := by
              simp only [envT, Val.envBitSize, Val.bitSize]; omega
            have hfst : Bounded (.fst (.var 0)) envT (.bool false) 5 (20 * K) :=
              bFstBool rfl
            refine (Bounded.ite hfst (v := .nat a) (tt := 1) (st := 20 * K) (te := 4 * K) (se := 24 * K)
              (fun h => by cases h) (fun _ => bVarN rfl)).mono
              (by omega) (by max_omega)
          | some ans =>
            let envT := Val.pair (.bool true) (.bool ans) :: envJ
            have henvT : Val.envBitSize envT ≤ 9 * K + 9 := by
              simp only [envT, Val.envBitSize, Val.bitSize]; omega
            have hfst : Bounded (.fst (.var 0)) envT (.bool true) 5 (20 * K) :=
              bFstBool rfl
            refine (Bounded.ite hfst (v := .nat (if (w.getD j false == ans) = true then 2 * a else 0))
              (tt := 44 * (K * K)) (st := 30 * K) (te := 1) (se := 20 * K)
              (fun _ => ?_) (fun h => by cases h)).mono (by omega) (by max_omega)
            have hba : Bounded (.bitAt (.var 7) (.var 1)) envT (.bool (w.getD j false)) (5 * K) (20 * K) :=
              (Bounded.bitAt (Bounded.var (v := .bits w) rfl)
                (Bounded.var (v := .nat j) rfl)).mono
                (by bs_omega) (by bs_max)
            have hsnd : Bounded (.snd (.var 0)) envT (.bool ans) 5 (20 * K) :=
              bSndBool rfl
            have heqB : Bounded (.eqBool (.bitAt (.var 7) (.var 1)) (.snd (.var 0))) envT
                (.bool (w.getD j false == ans)) (11 * K) (22 * K) :=
              (Bounded.eqBool hba hsnd).mono (by omega) (by max_omega)
            have hmul2 : (2 + a.size + 2) ^ 2 ≤ 25 * (K * K) := by
              have h1 : 2 + a.size + 2 ≤ 5 * K := by omega
              calc _ ≤ (5 * K) ^ 2 := Nat.pow_le_pow_left h1 2
                _ = 25 * (K * K) := by rw [Nat.mul_pow, Nat.pow_two K]
            have hsz2a : (2 * a).size ≤ L + 2 := size_le_pow (by omega : 2 * a ≤ 2 ^ (j + 1)) (by omega)
            refine (Bounded.ite heqB (v := .nat (if (w.getD j false == ans) = true then 2 * a else 0))
              (tt := 32 * (K * K)) (st := 26 * K) (te := 4) (se := 24 * K)
              (fun hb => ?_) (fun hb => ?_)).mono (by omega) (by max_omega)
            · simp only [hb, ↓reduceIte]
              exact (Bounded.mul (Bounded.constNat 2 envT)
                (Bounded.var (v := .nat a) rfl)).mono
                (by bs_omega) (by bs_max)
            · simp only [hb, Bool.false_eq_true, ↓reduceIte]
              exact bConstN 0 envT
      exact ⟨hnext, hbody, by bs_omega⟩)
  have hLmul : w.length * (96 * (K * K) - 1 + 1) ≤ 96 * K ^ 3 := by
    have h1 : 96 * (K * K) - 1 + 1 = 96 * (K * K) := by omega
    rw [h1]
    calc w.length * (96 * (K * K)) ≤ K * (96 * (K * K)) := Nat.mul_le_mul_right _ (by omega)
      _ = 96 * K ^ 3 := by rw [cube_eq_mul_mul, Nat.mul_left_comm K 96 _, Nat.mul_assoc K K K]
  exact hloop.mono (by omega) (by max_omega)

/-- Helper: `Bounded` specification for `pMartProg` on any prefix `w`, establishing `p`-computability. -/
private theorem pMartProg_bounded (w : Prefix) :
    let dP : Martingale := mkTruncSumMartingale pComp pComp_cons pComp_inact
    Bounded pMartProg [Val.bits w] (.rat (dP.d w))
      (4096 * (w.length + 1) ^ 6) (4096 * (w.length + 1) ^ 6) := by
  intro dP
  set L := w.length
  set K := L + 1
  let envW : List Val := [Val.bits w]
  have hK_pos : 1 ≤ K := Nat.succ_pos L
  have hK_pow : ∀ a b, a ≤ b → K ^ a ≤ K ^ b := fun a b hab => Nat.pow_le_pow_right hK_pos hab
  have hK12 : K ≤ K * K := Nat.le_mul_of_pos_right K hK_pos
  have hK23 : K * K ≤ K ^ 3 := by rw [cube_eq_mul_mul]; exact Nat.le_mul_of_pos_right _ hK_pos
  have hK13 : K ≤ K ^ 3 := Nat.le_trans hK12 hK23
  have h1_2 : 1 ≤ K * K := Nat.mul_pos hK_pos hK_pos
  have h1_3 : 1 ≤ K ^ 3 := Nat.one_le_pow _ _ hK_pos
  have hsz_wl : w.length.size ≤ L := nat_size_le_self L
  have hsz_wl1 : (w.length + 1).size ≤ K := nat_size_le_self K
  have hpow2L : 2 ^ (2 * L + 1) + 1 ≤ 2 ^ (2 * L + 2) := by
    have : 1 ≤ 2 ^ (2 * L + 1) := Nat.one_le_two_pow
    rw [show 2 * L + 2 = (2 * L + 1) + 1 by omega, Nat.pow_succ]; omega
  -- Outer loop `truncSumNum pComp w`
  have henvW : Val.envBitSize envW = L + 1 := by simp [envW, Val.envBitSize, Val.bitSize, L]
  have hlenW : Bounded (.bitsLen (.var 0)) envW (.nat w.length) (2 * K + 2) (4 * K) :=
    bBitsLenV rfl
  have hnO : Bounded (.add (.bitsLen (.var 0)) (.constNat 1)) envW (.nat (w.length + 1)) (4 * K + 6) (12 * K) :=
    (Bounded.add hlenW (Bounded.constNat 1 envW)).mono
      (by bs_omega) (by bs_max)
  have hiO : Bounded (.constNat 1) envW (.nat 1) 4 (12 * K) :=
    bConstN 1 envW
  have hOuter := Bounded.loop (α := Nat) Val.nat (fun k a => a + 2 ^ (L - k) * pComp k w)
    (fun k a => a + 2 ^ (2 * L + 1 - k) ≤ 2 ^ (2 * L + 1) + 1) (256 * K ^ 3 - 1) (128 * K)
    hnO hiO (by rw [Nat.sub_zero, Nat.add_comm]) (by max_omega) (by bs_omega)
    (fun k sumAcc hk hinv => by
      have hk_le : k ≤ L := by omega
      have hsum_le : sumAcc ≤ 2 ^ (2 * L + 2) := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hinv hpow2L)
      have hp_le : pComp k w ≤ 2 ^ L := pComp_le_pow k w
      have hterm_le : 2 ^ (L - k) * pComp k w ≤ 2 ^ (2 * L - k) := by
        calc _ ≤ 2 ^ (L - k) * 2 ^ L := Nat.mul_le_mul_left _ hp_le
          _ = 2 ^ (2 * L - k) := by rw [← Nat.pow_add]; congr 1; omega
      have hnext_inv : sumAcc + 2 ^ (L - k) * pComp k w + 2 ^ (2 * L + 1 - (k + 1)) ≤ 2 ^ (2 * L + 1) + 1 := by
        have hpow : 2 ^ (2 * L + 1 - k) = 2 * 2 ^ (2 * L - k) := by
          rw [show 2 * L + 1 - k = (2 * L - k) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        rw [show 2 * L + 1 - (k + 1) = 2 * L - k by omega]; omega
      have hnext_le : sumAcc + 2 ^ (L - k) * pComp k w ≤ 2 ^ (2 * L + 2) :=
        Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hnext_inv hpow2L)
      have hsz_k : k.size ≤ L := Nat.le_trans (nat_size_le_self k) hk_le
      have hsz_e : (Nat.unpair k).1.size ≤ L :=
        Nat.le_trans (nat_size_le_self _) (Nat.le_trans (Nat.unpair_left_le k) hk_le)
      have hsz_M : (Nat.unpair k).2.size ≤ L :=
        Nat.le_trans (nat_size_le_self _) (Nat.le_trans (Nat.unpair_right_le k) hk_le)
      have hsz_sum : sumAcc.size ≤ 2 * L + 3 := size_le_pow hsum_le (by omega)
      have hsz_p : (pComp k w).size ≤ L + 1 := size_le_pow hp_le (by omega)
      have hsz_pow : (2 ^ (L - k)).size ≤ L + 1 := Nat.le_trans (two_pow_size_le _) (by omega)
      have hsz_sub : (L - k).size ≤ L := Nat.le_trans (nat_size_le_self _) (by omega)
      have hsz_term : (2 ^ (L - k) * pComp k w).size ≤ 2 * L + 1 := size_le_pow hterm_le (by omega)
      have hsz_next : (sumAcc + 2 ^ (L - k) * pComp k w).size ≤ 2 * L + 3 := size_le_pow hnext_le (by omega)
      let envK : List Val := [Val.nat k, Val.nat sumAcc, Val.bits w]
      let envE : List Val := Val.nat (Nat.unpair k).1 :: envK
      let envIn : List Val := Val.nat (Nat.unpair k).2 :: envE
      have henvK : Val.envBitSize envK ≤ 5 * K + 3 := by
        simp only [envK, Val.envBitSize, Val.bitSize, Nat.add_zero]; omega
      have henvE : Val.envBitSize envE ≤ 6 * K + 4 := by simp only [envE, Val.envBitSize, Val.bitSize]; omega
      have henvIn : Val.envBitSize envIn ≤ 7 * K + 5 := by simp only [envIn, Val.envBitSize, Val.bitSize]; omega
      have hu1 := (Bounded.unpairFst (Bounded.var (env := envK) (k := 0) (v := .nat k) rfl)).mono
        (by have : (k.size + 1) ^ 2 ≤ K * K := by rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
            bs_omega : _ ≤ 2 * (K * K) + 4) (by bs_max : _ ≤ 12 * K)
      have hu2 := (Bounded.unpairSnd (Bounded.var (env := envE) (k := 1) (v := .nat k) rfl)).mono
        (by have : (k.size + 1) ^ 2 ≤ K * K := by rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
            bs_omega : _ ≤ 2 * (K * K) + 4) (by bs_max : _ ≤ 12 * K)
      have hsz_L : L.size ≤ L := hsz_wl
      have hlenIn : Bounded (.bitsLen (.var 4)) envIn (.nat L) (2 * K + 2) (16 * K) :=
        bBitsLenV rfl
      have hsubIn : Bounded (.sub (.bitsLen (.var 4)) (.var 2)) envIn (.nat (L - k)) (6 * K + 6) (18 * K) :=
        (Bounded.sub hlenIn (Bounded.var (v := .nat k) rfl)).mono
          (by bs_omega) (by bs_max)
      have hpowB := (Bounded.pow (Bounded.constNat 2 envIn) hsubIn).mono
        (by have hm : (L - k + 1) * ((2 ^ (L - k)).size + 2) ≤ 3 * (K * K) := by
              calc _ ≤ K * (3 * K) := Nat.mul_le_mul (by omega) (by omega)
                _ = 3 * (K * K) := Nat.mul_left_comm K 3 K
            bs_omega : _ ≤ 10 * (K * K) + 12 * K)
        (by bs_max : _ ≤ 24 * K)
      have hIn : Bounded (.loop (.bitsLen (.var 4)) (.constNat 1) pInnerBody) envIn (.nat (pComp k w))
          (128 * K ^ 3) (48 * K) := pInner_bounded w k sumAcc hk_le hsum_le
      have hmulB := (Bounded.mul hpowB hIn).mono
        (by have hsq : ((2 ^ (L - k)).size + (pComp k w).size + 2) ^ 2 ≤ 16 * (K * K) := by
              calc _ ≤ (4 * K) ^ 2 := Nat.pow_le_pow_left (by omega) 2
                _ = 16 * (K * K) := by rw [Nat.mul_pow, Nat.pow_two K]
            omega : _ ≤ 128 * K ^ 3 + 42 * (K * K))
        (by max_omega : _ ≤ 60 * K)
      have haddB := (Bounded.add (Bounded.var (k := 3) (v := .nat sumAcc) rfl) hmulB).mono
        (by bs_omega : _ ≤ 128 * K ^ 3 + 48 * (K * K) + 6 * K)
        (by bs_max : _ ≤ 88 * K)
      have hbody : Bounded pOuterBody envK (.nat (sumAcc + 2 ^ (L - k) * pComp k w))
          (256 * K ^ 3 - 1) (128 * K) :=
        (Bounded.letIn hu1 (Bounded.letIn hu2 haddB)).mono (by omega) (by max_omega)
      exact ⟨hnext_inv, hbody, by bs_omega⟩)
  -- Final ratio `truncSumNum pComp w / 2 ^ (L + 1)`
  have hnum_le : truncSumNum pComp w ≤ 2 ^ (2 * L + 2) := by
    have hfold : ∀ rem k a, k + rem = L + 1 → a + 2 ^ (2 * L + 1 - k) ≤ 2 ^ (2 * L + 1) + 1 →
        (List.range rem).foldl (fun acc r => acc + 2 ^ (L - (k + r)) * pComp (k + r) w) a ≤ 2 ^ (2 * L + 2) := by
      intro rem; induction rem with
      | zero => intro k a _ ha; exact Nat.le_trans (Nat.le_add_right a _) (Nat.le_trans ha hpow2L)
      | succ r ih =>
        intro k a hsum ha
        rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]; simp only [Nat.add_zero]
        have ht : 2 ^ (L - k) * pComp k w ≤ 2 ^ (2 * L - k) := by
          calc _ ≤ 2 ^ (L - k) * 2 ^ L := Nat.mul_le_mul_left _ (pComp_le_pow k w)
            _ = 2 ^ (2 * L - k) := by rw [← Nat.pow_add]; congr 1; omega
        have hp : 2 ^ (2 * L + 1 - k) = 2 * 2 ^ (2 * L - k) := by
          rw [show 2 * L + 1 - k = (2 * L - k) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        have hcongr : (List.range r).foldl (fun acc x => acc + 2 ^ (L - (k + (x + 1))) * pComp (k + (x + 1)) w)
            (a + 2 ^ (L - k) * pComp k w) =
            (List.range r).foldl (fun acc x => acc + 2 ^ (L - (k + 1 + x)) * pComp (k + 1 + x) w)
            (a + 2 ^ (L - k) * pComp k w) := by
          congr 1; funext acc x; rw [show k + (x + 1) = k + 1 + x by omega]
        rw [hcongr]; exact ih (k + 1) _ (by omega) (by rw [show 2 * L + 1 - (k + 1) = 2 * L - k by omega]; omega)
    simpa [truncSumNum, L] using hfold (L + 1) 0 1 (by omega) (by rw [Nat.sub_zero, Nat.add_comm])
  have hsz_num : (truncSumNum pComp w).size ≤ 2 * L + 3 := size_le_pow hnum_le (by omega)
  have hsz_den : (2 ^ (w.length + 1)).size ≤ K + 1 := two_pow_size_le (w.length + 1)
  have hsz_denK : (2 ^ K).size ≤ K + 1 := hsz_den
  have hdenB := (Bounded.pow (Bounded.constNat 2 envW) hnO).mono
    (by have hm : (w.length + 1 + 1) * ((2 ^ (w.length + 1)).size + 2) ≤ 8 * (K * K) := by
          calc _ ≤ (2 * K) * (4 * K) := Nat.mul_le_mul (by omega) (by omega)
            _ = 8 * (K * K) := by rw [Nat.mul_assoc 2, Nat.mul_left_comm K 4 K, ← Nat.mul_assoc 2 4]
        bs_omega : _ ≤ 24 * (K * K) + 6 * K) (by bs_max : _ ≤ 20 * K)
  have hOuter' : Bounded (.loop (.add (.bitsLen (.var 0)) (.constNat 1)) (.constNat 1) pOuterBody) envW
      (.nat (truncSumNum pComp w)) (272 * K ^ 4) (140 * K) := by
    have hK4 : (w.length + 1) * (256 * K ^ 3 - 1 + 1) = 256 * K ^ 4 := by
      have : 256 * K ^ 3 - 1 + 1 = 256 * K ^ 3 := by omega
      rw [this]; dsimp only [K, L]
      rw [Nat.mul_left_comm _ 256 _, Nat.mul_comm (w.length + 1) _, ← Nat.pow_succ]
    have hK14 : K ≤ K ^ 4 := by simpa using hK_pow 1 4 (by omega)
    have h14 : 1 ≤ K ^ 4 := Nat.one_le_pow _ _ hK_pos
    have hval : (List.range (w.length + 1)).foldl (fun a k => a + 2 ^ (L - k) * pComp k w) 1 =
        truncSumNum pComp w := rfl
    rw [hval] at hOuter
    exact hOuter.mono (by omega) (by max_omega)
  have hK16 : K ≤ K ^ 6 := by simpa using hK_pow 1 6 (by omega)
  have hK26 : K * K ≤ K ^ 6 := by rw [← Nat.pow_two]; exact hK_pow 2 6 (by omega)
  have hK46 : K ^ 4 ≤ K ^ 6 := hK_pow 4 6 (by omega)
  have h16 : 1 ≤ K ^ 6 := Nat.one_le_pow _ _ hK_pos
  have hdiv : Bounded pMartProg envW (.rat ((truncSumNum pComp w : Rat) / ((2 ^ K : Nat) : Rat)))
      (4096 * K ^ 6) (4096 * K ^ 6) :=
    (Bounded.ratDivNat (Nat.ne_of_gt Nat.one_le_two_pow : 2 ^ K ≠ 0) hOuter' hdenB).mono
      (by have hsq : ((truncSumNum pComp w).size + (2 ^ K).size + 2) ^ 2 ≤ 64 * (K * K) := by
            calc _ ≤ (8 * K) ^ 2 := Nat.pow_le_pow_left (by omega) 2
              _ = 64 * (K * K) := by rw [Nat.mul_pow, Nat.pow_two K]
          omega) (by max_omega)
  have hdP_eq : dP.d w = (truncSumNum pComp w : Rat) / ((2 ^ K : Nat) : Rat) := by
    simp only [dP, mkTruncSumMartingale, truncSumMart, K, L]; push_cast; rfl
  rw [← hdP_eq] at hdiv
  exact hdiv

/-- Part 2 of `ClassP` smallness: `ClassP` has `p`-measure zero via `mkTruncSumMartingale pComp`. -/
private theorem classP_isMeasureZero_p : IsMeasureZero .p ClassP := by
  let dP : Martingale := mkTruncSumMartingale pComp pComp_cons pComp_inact
  refine ⟨dP, ⟨pMartProg, 4096, 6, fun w => by
    obtain ⟨hv, ht, hs⟩ := pMartProg_bounded w
    exact ⟨hv, ht, hs⟩⟩, ?_⟩
  · intro A hA M
    rcases hA with ⟨p, c, deg, hp⟩
    obtain ⟨M₀, hM₀⟩ := exists_poly_log_le_index c deg
    set k := Nat.pair (Encodable.encode p) M₀
    set start := max k M₀
    have hdouble : ∀ t : Nat, 2 ^ t ≤ pComp k (charPrefix A (start + t)) := by
      intro t
      induction t with
      | zero =>
        have hge1 : ∀ n : Nat, 1 ≤ pComp k (charPrefix A n) := by
          intro n
          induction n with
          | zero => simp [pComp, charPrefix]
          | succ m ih =>
            rw [charPrefix_succ, pComp_snoc]
            simp only [charPrefix_length]
            dsimp only [pStep]
            split_ifs with hc
            · exact ih
            · push Not at hc
              have hm_ge : M₀ ≤ m := by simp only [k, Nat.unpair_pair] at hc; exact hc.2
              have hev : PNP.BinaryMachine.evalCode (Nat.unpair k).1 (natToWord m) m = some (A m) := by
                simp only [k, Nat.unpair_pair, PNP.BinaryMachine.evalCode_encode]
                have hrun := hp (natToWord m)
                simp only [langOfSeq, wordToNat_natToWord] at hrun
                exact binaryMachine_evaluate_mono p (natToWord m) (hM₀ m hm_ge) hrun
              rw [hev]; simp; omega
        exact hge1 start
      | succ t ih =>
        rw [show start + (t + 1) = (start + t) + 1 by omega, charPrefix_succ, pComp_snoc]
        simp only [charPrefix_length]
        dsimp only [pStep]
        have hnot : ¬ (start + t < k ∨ start + t < (Nat.unpair k).2) := by
          simp only [k, Nat.unpair_pair]; dsimp only [start]; omega
        simp only [hnot, ↓reduceIte]
        have hev : PNP.BinaryMachine.evalCode (Nat.unpair k).1 (natToWord (start + t)) (start + t) =
            some (A (start + t)) := by
          simp only [k, Nat.unpair_pair, PNP.BinaryMachine.evalCode_encode]
          have hrun := hp (natToWord (start + t))
          simp only [langOfSeq, wordToNat_natToWord] at hrun
          exact binaryMachine_evaluate_mono p (natToWord (start + t))
            (hM₀ (start + t) (by dsimp only [start]; omega)) hrun
        rw [hev]; simp only [beq_self_eq_true, ↓reduceIte, Nat.pow_succ, Nat.mul_comm]
        omega
    refine ⟨start + (k + 1 + M), ?_⟩
    have hcomp := truncSumMart_ge_component pComp (k := k) (w := charPrefix A (start + (k + 1 + M)))
      (by simp [start]; omega)
    have hd_ge := hdouble (k + 1 + M)
    have hpos : (0 : Rat) < (2 : Rat) ^ (k + 1) := rat_two_pow_pos _
    have hdiv : (2 : Rat) ^ M ≤ (pComp k (charPrefix A (start + (k + 1 + M))) : Rat) / (2 ^ (k + 1) : Rat) := by
      rw [le_div_iff₀ hpos]
      calc (2 : Rat) ^ M * (2 : Rat) ^ (k + 1) = (2 : Rat) ^ (k + 1 + M) := by
            rw [← pow_add]; congr 1; omega
        _ ≤ _ := by exact_mod_cast hd_ge
    have hM_le_pow : (M : Rat) ≤ (2 : Rat) ^ M := by
      exact_mod_cast Nat.le_of_lt (@Nat.lt_two_pow_self M)
    exact le_trans hM_le_pow (le_trans hdiv hcomp)

/-- **Flagship Theorem 2A-1 (`lutz90_inP_p_meager_and_measure_zero`):**
The concrete Turing-machine polynomial-time class `ClassP` (`PNP.SATCertificate.InP`) is both
`p`-meager and `p`-measure zero. -/
theorem lutz90_inP_p_meager_and_measure_zero :
    IsMeager .p ClassP ∧ IsMeasureZero .p ClassP :=
  ⟨classP_isMeager_p, classP_isMeasureZero_p⟩

/-! ### Section 2B: `SPARSE` Is `p`-Meager and `p`-Measure Zero -/

/-- Number of accepted strings of exact binary length `n` in sequence `A`. -/
def sliceCount (A : CantorSeq) (n : Nat) : Nat :=
  ((List.range (2 ^ n)).filter (fun j => A (sliceStart n + j))).length

/-- The class `SPARSE` of polynomially sparse languages (`|A ∩ {0,1}^n| ≤ (n + 1)^c + c`). -/
def SPARSE : Set CantorSeq :=
  { A : CantorSeq | ∃ c : Nat, ∀ n : Nat, sliceCount A n ≤ (n + 1) ^ c + c }

/-- Helper: setting all `2^n` strings of length `n` to `true` yields `sliceCount A n = 2^n`. -/
private theorem sliceCount_eq_pow_of_all_true {A : CantorSeq} {n : Nat}
    (h : ∀ j < 2 ^ n, A (sliceStart n + j) = true) :
    sliceCount A n = 2 ^ n := by
  dsimp only [sliceCount]
  rw [List.filter_eq_self.mpr (fun j hj => h j (List.mem_range.mp hj)), List.length_range]

/-- Linear-length slice index `n = (natToWord (i + len + 1)).length + 1` bounds. -/
theorem linearSliceIndex_spec (i len : Nat) :
    let n := (natToWord (i + len + 1)).length + 1
    len < sliceStart n ∧ Nat.log 2 (i + 1) + 1 ≤ n ∧
      2 ^ n ≤ 2 * (i + len + 2) ∧ n ≤ i + len + 2 := by
  intro n
  have hb := wordToNat_bounds (natToWord (i + len + 1))
  rw [wordToNat_natToWord] at hb
  have hpow_ge : 2 ^ (n - 1) ≤ i + len + 2 := by
    have h1 : 1 ≤ 2 ^ (natToWord (i + len + 1)).length := Nat.one_le_two_pow
    change 2 ^ (natToWord (i + len + 1)).length ≤ i + len + 2; omega
  have hpow_lt : i + len + 2 < 2 ^ n := by
    change i + len + 1 + 1 < 2 ^ ((natToWord (i + len + 1)).length + 1); omega
  have hlog : Nat.log 2 (i + 1) < n :=
    (Nat.log_lt_iff_lt_pow one_lt_two_nat (by omega)).mpr (by omega)
  have hpow2 : 2 ^ n ≤ 2 * (i + len + 2) := by
    have : 2 ^ n = 2 * 2 ^ (n - 1) := by
      change 2 ^ ((natToWord (i + len + 1)).length + 1) = 2 * 2 ^ (natToWord (i + len + 1)).length
      rw [Nat.pow_succ, Nat.mul_comm]
    omega
  have hn_le : n ≤ i + len + 2 := by
    have := Nat.lt_two_pow_self (n := n - 1); omega
  exact ⟨by dsimp only [sliceStart]; omega, by omega, hpow2, hn_le⟩

/-- Linear-length slice padding constructor: pads `w` with `false` to `sliceStart n` and fills
the entire slice `n = (natToWord (i + w.length + 1)).length + 1` with `fillBit`. -/
def linearSlicePad (fillBit : Bool) (i : Nat) (w : Prefix) : Prefix :=
  let n := (natToWord (i + w.length + 1)).length + 1
  (w ++ List.replicate (sliceStart n - w.length) false) ++ List.replicate (2 ^ n) fillBit

/-- Shared `p`-computability and strict-extension proof for `linearSlicePad fillBit`. -/
theorem linearSlicePad_spec (fillBit : Bool) :
    (∀ i w, StrictPrefixExtends w (linearSlicePad fillBit i w)) ∧
    InFamilyClass .p (linearSlicePad fillBit) := by
  let eProg : ResExpr :=
    .letIn (.add (.bitsLen (.natToWordE (.add (.add (.var 0) (.bitsLen (.var 1))) (.constNat 1)))) (.constNat 1))
      (.letIn (.pow (.constNat 2) (.var 0))
        (.appendRep (.appendRep (.var 3) (.sub (.sub (.var 0) (.constNat 1)) (.bitsLen (.var 3))) (.constBool false))
          (.var 0) (.constBool fillBit)))
  refine ⟨fun i w => ?_, ⟨eProg, 1024, 3, fun i w => ?_⟩⟩
  · dsimp only [linearSlicePad]
    have hpos : 1 ≤ 2 ^ ((natToWord (i + w.length + 1)).length + 1) := Nat.one_le_two_pow
    refine ⟨⟨List.replicate (sliceStart ((natToWord (i + w.length + 1)).length + 1) - w.length) false ++
      List.replicate (2 ^ ((natToWord (i + w.length + 1)).length + 1)) fillBit, by simp [List.append_assoc]⟩, ?_⟩
    simp only [List.length_append, List.length_replicate]; omega
  · set n := (natToWord (i + w.length + 1)).length + 1
    set p := 2 ^ n
    set K := i + w.length + 2
    have hK_pos : 1 ≤ K := by omega
    have ⟨hws, _, hp_le, hn_le⟩ := linearSliceIndex_spec i w.length
    have hK_sq : K ≤ K * K := Nat.le_mul_of_pos_right K hK_pos
    have hK_cu : K * K ≤ K ^ 3 := by rw [cube_eq_mul_mul]; exact Nat.le_mul_of_pos_right _ hK_pos
    have hK_13 : K ≤ K ^ 3 := Nat.le_trans hK_sq hK_cu
    have h1_cu : 1 ≤ K ^ 3 := Nat.one_le_pow _ _ hK_pos
    have hsz_i : i.size ≤ K := Nat.le_trans (nat_size_le_self i) (by omega)
    have hsz_wl : w.length.size ≤ K := Nat.le_trans (nat_size_le_self w.length) (by omega)
    have hsz_iw : (i + w.length).size ≤ K := Nat.le_trans (nat_size_le_self _) (by omega)
    have hsz_iw1 : (i + w.length + 1).size ≤ K := Nat.le_trans (nat_size_le_self _) (by omega)
    have hsz_n : n.size ≤ K := Nat.le_trans (nat_size_le_self n) hn_le
    have hsz_n' : ((natToWord (i + w.length + 1)).length + 1).size ≤ K := hsz_n
    have hp_le' : p ≤ 2 * K := hp_le
    have hsz_p : p.size ≤ 2 * K := Nat.le_trans (nat_size_le_self p) hp_le'
    have hsz_p1 : (p - 1).size ≤ 2 * K := Nat.le_trans (nat_size_le_self _) (by omega)
    have hsz_pad : (p - 1 - w.length).size ≤ 2 * K := Nat.le_trans (nat_size_le_self _) (by omega)
    have hnw_len : (natToWord (i + w.length + 1)).length ≤ K := by omega
    have hnw_sz : (natToWord (i + w.length + 1)).length.size ≤ K := Nat.le_trans (nat_size_le_self _) hnw_len
    let env0 : List Val := [Val.nat i, Val.bits w]
    let env1 : List Val := [Val.nat n, Val.nat i, Val.bits w]
    let env2 : List Val := [Val.nat p, Val.nat n, Val.nat i, Val.bits w]
    have henv0 : Val.envBitSize env0 ≤ 2 * K + 2 := by simp [env0, Val.envBitSize, Val.bitSize]; omega
    have henv1 : Val.envBitSize env1 ≤ 4 * K + 3 := by simp [env1, Val.envBitSize, Val.bitSize]; omega
    have henv2 : Val.envBitSize env2 ≤ 6 * K + 4 := by simp [env2, Val.envBitSize, Val.bitSize]; omega
    have h0a : Bounded (.add (.add (.var 0) (.bitsLen (.var 1))) (.constNat 1)) env0
        (.nat (i + w.length + 1)) (12 * K) (8 * K) :=
      (Bounded.add
        (Bounded.add (Bounded.var (v := .nat i) rfl)
          (Bounded.bitsLen (Bounded.var (v := .bits w) rfl)))
        (Bounded.constNat 1 env0)).mono
          (by bs_omega) (by bs_max)
    have h0 : Bounded (.add (.bitsLen (.natToWordE (.add (.add (.var 0) (.bitsLen (.var 1))) (.constNat 1))))
        (.constNat 1)) env0 (.nat n) (24 * K) (14 * K) :=
      (Bounded.add (Bounded.bitsLen (Bounded.natToWordE h0a))
        (Bounded.constNat 1 env0)).mono (by bs_omega) (by bs_max)
    have hsz_2n : (2 ^ n).size ≤ 2 * K := hsz_p
    have h1 : Bounded (.pow (.constNat 2) (.var 0)) env1 (.nat p) (24 * (K * K)) (16 * K) :=
      (Bounded.pow (Bounded.constNat 2 env1) (Bounded.var (v := .nat n) rfl)).mono
        (by have hm : (n + 1) * ((2 ^ n).size + 2) ≤ 8 * (K * K) := by
              calc _ ≤ (2 * K) * (4 * K) := Nat.mul_le_mul (by omega) (by omega)
                _ = 8 * (K * K) := by rw [Nat.mul_assoc 2, Nat.mul_left_comm K 4 K, ← Nat.mul_assoc 2 4]
            bs_omega)
        (by bs_max)
    have hsub0 : Bounded (.sub (.var 0) (.constNat 1)) env2 (.nat (p - 1)) (10 * K) (12 * K) :=
      (Bounded.sub (Bounded.var (v := .nat p) rfl) (Bounded.constNat 1 env2)).mono
        (by bs_omega) (by bs_max)
    have hlen2 : Bounded (.bitsLen (.var 3)) env2 (.nat w.length) (4 * K) (12 * K) :=
      bBitsLenV rfl
    have hsub1 : Bounded (.sub (.sub (.var 0) (.constNat 1)) (.bitsLen (.var 3))) env2
        (.nat (p - 1 - w.length)) (20 * K) (20 * K) :=
      (Bounded.sub hsub0 hlen2).mono (by omega) (by max_omega)
    have hmid : Bounded
        (.appendRep (.var 3) (.sub (.sub (.var 0) (.constNat 1)) (.bitsLen (.var 3))) (.constBool false))
        env2 (.bits (w ++ List.replicate (p - 1 - w.length) false)) (32 * K) (24 * K) :=
      (Bounded.appendRep (Bounded.var (v := .bits w) rfl) hsub1
        (Bounded.constBool false env2)).mono (by bs_omega) (by bs_max)
    have h2 : Bounded (.appendRep (.appendRep (.var 3) (.sub (.sub (.var 0) (.constNat 1)) (.bitsLen (.var 3)))
        (.constBool false)) (.var 0) (.constBool fillBit)) env2
        (.bits ((w ++ List.replicate (p - 1 - w.length) false) ++ List.replicate p fillBit)) (48 * K) (32 * K) :=
      (Bounded.appendRep hmid (Bounded.var (v := .nat p) rfl)
        (Bounded.constBool fillBit env2)).mono
        (by simp only [Val.bitSize, List.length_append, List.length_replicate]; omega)
        (by simp only [Val.bitSize, List.length_append, List.length_replicate]; max_omega)
    have hK_le : K ^ 3 ≤ 8 * (i + w.length + 1) ^ 3 := by
      calc K ^ 3 ≤ (2 * (i + w.length + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        _ = 8 * (i + w.length + 1) ^ 3 := by rw [Nat.mul_pow]
    have hfull := (Bounded.letIn h0 (Bounded.letIn h1 h2)).mono
      (by omega : _ ≤ 1024 * (i + w.length + 1) ^ 3)
      (by max_omega : _ ≤ 1024 * (i + w.length + 1) ^ 3)
    have hpad_eq : (w ++ List.replicate (p - 1 - w.length) false) ++ List.replicate p fillBit =
        linearSlicePad fillBit i w := by
      simp only [linearSlicePad, sliceStart, n, p]
    rw [hpad_eq] at hfull
    exact ⟨hfull.1, hfull.2.1, hfull.2.2⟩

/-- Every bit on slice `n = (natToWord (i + w.length + 1)).length + 1` of a sequence extending
`linearSlicePad fillBit i w` equals `fillBit`. -/
theorem linearSlicePad_slice_bits (fillBit : Bool) (i : Nat) (w : Prefix) {A : CantorSeq}
    (hExt : Extends (linearSlicePad fillBit i w) A) :
    let n := (natToWord (i + w.length + 1)).length + 1
    ∀ j < 2 ^ n, A (sliceStart n + j) = fillBit := by
  intro n j hj
  have ⟨hws, _, _, _⟩ := linearSliceIndex_spec i w.length
  change w.length < sliceStart n at hws
  let u := w ++ List.replicate (sliceStart n - w.length) false
  let v := List.replicate (2 ^ n) fillBit
  have hlen1 : u.length = sliceStart n := by
    simp only [u, List.length_append, List.length_replicate]; omega
  have hpad : linearSlicePad fillBit i w = u ++ v := rfl
  have hidx : sliceStart n + j < (u ++ v).length := by
    simp only [List.length_append, hlen1, v, List.length_replicate]; omega
  have hbit := hExt (sliceStart n + j) hidx
  have hget : (u ++ v).get ⟨sliceStart n + j, hidx⟩ = fillBit := by
    simp only [List.get_eq_getElem, List.getElem_append_right (by omega : u.length ≤ sliceStart n + j),
      hlen1, Nat.add_sub_cancel_left, v, List.getElem_replicate]
  exact hbit.trans hget

/-- Part 1 of `SPARSE` smallness: `SPARSE` is `p`-meager. -/
private theorem sparse_isMeager_p : IsMeager .p SPARSE := by
  let Xseq : Nat → Set CantorSeq := fun i =>
    { A ∈ SPARSE | ∀ n ≥ Nat.log 2 (i + 1) + 1, sliceCount A n < 2 ^ n }
  obtain ⟨hstrict, hfam⟩ := linearSlicePad_spec true
  refine ⟨linearSlicePad true, Xseq, hstrict, hfam, ?_, ?_⟩
  · intro A hA
    rcases hA with ⟨c, hc⟩
    obtain ⟨N₀, hN₀⟩ := exists_poly_lt_two_pow (c + 1) c
    refine ⟨2 ^ N₀, ⟨⟨c, hc⟩, fun n hn => ?_⟩⟩
    have hlog : N₀ ≤ Nat.log 2 (2 ^ N₀ + 1) := Nat.le_log_of_pow_le one_lt_two_nat (by omega)
    have hge : N₀ ≤ n := by omega
    have h1 : 1 ≤ (n + 1) ^ c := Nat.one_le_pow _ _ (by omega)
    have hc_le : (n + 1) ^ c + c ≤ (c + 1) * (n + 1) ^ c := by
      have : c ≤ c * (n + 1) ^ c := Nat.le_mul_of_pos_right c h1
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_le_of_lt (Nat.le_trans (hc n) hc_le) (hN₀ n hge)
  · intro i w A hA hExt
    have ⟨_, hn_ge, _, _⟩ := linearSliceIndex_spec i w.length
    have heq := sliceCount_eq_pow_of_all_true (linearSlicePad_slice_bits true i w hExt)
    have hbad := hA.2 _ hn_ge
    omega

/-- Exact `(3/2, 1/2)` false-biased numerator `3^(# false bits in w)` computed iteratively. -/
private def pow3False (w : Prefix) : Nat :=
  (List.range w.length).foldl (fun a j => if w.getD j false then a else 3 * a) 1

private theorem pow3False_snoc (w : Prefix) (b : Bool) :
    pow3False (w ++ [b]) = if b then pow3False w else 3 * pow3False w := by
  dsimp only [pow3False]
  simp only [List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
    List.foldl_cons, List.foldl_nil, prefix_getD_snoc_last]
  rw [foldl_range_snoc_congr (fun a _ bit => if bit then a else 3 * a) w b 1]

private theorem pow3False_eq_pow (w : Prefix) :
    pow3False w = 3 ^ (w.count false) := by
  induction w using List.reverseRecOn with
  | nil => simp [pow3False]
  | append_singleton ws b ih =>
    rw [pow3False_snoc, ih, List.count_append, List.count_singleton]
    cases b <;> simp [Nat.pow_succ, Nat.mul_comm]

private theorem count_true_charPrefix_sliceStart (A : CantorSeq) (N : Nat) :
    (charPrefix A (sliceStart N)).count true =
      (List.range N).foldl (fun acc n => acc + sliceCount A n) 0 := by
  induction N with
  | zero => simp [sliceStart, charPrefix]
  | succ N ih =>
    have hsplit : sliceStart (N + 1) = sliceStart N + 2 ^ N := by
      dsimp only [sliceStart]; rw [Nat.pow_succ]; have : 1 ≤ 2 ^ N := Nat.one_le_two_pow; omega
    have hcp : charPrefix A (sliceStart (N + 1)) =
        charPrefix A (sliceStart N) ++ (List.range (2 ^ N)).map (fun j => A (sliceStart N + j)) := by
      apply List.ext_getElem
      · simp [charPrefix_length, hsplit]
      · intro i h1 h2
        rw [charPrefix_getElem]
        by_cases hi : i < sliceStart N
        · rw [List.getElem_append_left (by simp [charPrefix_length]; exact hi), charPrefix_getElem]
        · rw [List.getElem_append_right (by simp [charPrefix_length]; omega)]
          simp only [charPrefix_length, List.getElem_map, List.getElem_range]
          congr 1; omega
    rw [hcp, List.count_append, ih, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    congr 1
    dsimp only [sliceCount]
    simp [List.count_eq_length_filter, List.filter_map, Function.comp_def]

/-- Part 2 of `SPARSE` smallness: `SPARSE` has `p`-measure zero via the `(3/2, 1/2)` martingale. -/
private theorem sparse_isMeasureZero_p : IsMeasureZero .p SPARSE := by
  let dS : Martingale :=
    { d := fun w => (pow3False w : Rat) / ((2 ^ w.length : Nat) : Rat)
      nonneg := fun w => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      conservation := fun w => by
        rw [pow3False_snoc, pow3False_snoc]
        simp only [List.length_append, List.length_singleton, Bool.false_eq_true, ↓reduceIte,
          Nat.pow_succ, Nat.cast_mul, Nat.cast_ofNat]
        have hpos : ((2 ^ w.length : Nat) : Rat) ≠ 0 := rat_nat_two_pow_ne_zero _
        have hpos2 : (2 : Rat) ≠ 0 := ne_of_gt rat_two_pos
        rw [← add_div, ← mul_div_assoc 2, div_eq_div_iff (rat_nat_two_pow_ne_zero _) (mul_ne_zero hpos hpos2)]
        have h31 : (3 : Rat) + 1 = 4 := by exact_mod_cast (rfl : 3 + 1 = 4)
        have h4x : (4 : Rat) * (pow3False w : Rat) = 3 * (pow3False w : Rat) + (pow3False w : Rat) := by
          rw [← h31, add_mul, one_mul]
        rw [← mul_assoc (2 * (pow3False w : Rat)),
          mul_right_comm (2 * (pow3False w : Rat)) ((2 ^ w.length : Nat) : Rat) 2,
          mul_comm (2 * (pow3False w : Rat)) 2, ← mul_assoc 2 2 (pow3False w : Rat),
          ← four_rat_eq, h4x] }
  let body : ResExpr := .ite (.bitAt (.var 2) (.var 0)) (.var 1) (.mul (.constNat 3) (.var 1))
  let prog : ResExpr := .ratDivNat (.loop (.bitsLen (.var 0)) (.constNat 1) body)
    (.pow (.constNat 2) (.bitsLen (.var 0)))
  refine ⟨dS, ⟨prog, 512, 4, fun w => ?_⟩, ?_⟩
  · set L := w.length
    set K := L + 1
    let envW : List Val := [Val.bits w]
    have hK_pos : 1 ≤ K := Nat.succ_pos L
    have hK_4 : ∀ a, a ≤ 4 → K ^ a ≤ K ^ 4 := fun a ha => Nat.pow_le_pow_right hK_pos ha
    have hK12 : K ≤ K * K := Nat.le_mul_of_pos_right K hK_pos
    have hK1 : K ≤ K ^ 4 := by simpa using hK_4 1 (by omega)
    have hK2 : K * K ≤ K ^ 4 := by rw [← Nat.pow_two]; exact hK_4 2 (by omega)
    have hK3 : K ^ 3 ≤ K ^ 4 := hK_4 3 (by omega)
    have h1_4 : 1 ≤ K ^ 4 := Nat.one_le_pow _ _ hK_pos
    have hsz_wl : w.length.size ≤ L := nat_size_le_self L
    have henvW : Val.envBitSize envW = K := by simp only [envW, Val.envBitSize, Val.bitSize, K, L, Nat.add_zero]
    have h3_pow : ∀ j, 3 ^ j < 2 ^ (2 * j + 1) := fun j => by
      have : 3 ^ j ≤ 4 ^ j := Nat.pow_le_pow_left (by omega) j
      have h4 : 4 ^ j = 2 ^ (2 * j) := by rw [← two_pow_2_eq, ← Nat.pow_mul]
      have hlt : 2 ^ (2 * j) < 2 ^ (2 * j + 1) := Nat.pow_lt_pow_right one_lt_two_nat (by omega)
      omega
    have hnB : Bounded (.bitsLen (.var 0)) envW (.nat w.length) (2 * K + 2) (6 * K) :=
      bBitsLenV rfl
    have hiB : Bounded (.constNat 1) envW (.nat 1) 4 (6 * K) :=
      bConstN 1 envW
    have hloop := Bounded.loop (α := Nat) Val.nat (fun j a => if w.getD j false then a else 3 * a)
      (fun j a => a ≤ 3 ^ j) (64 * (K * K) - 1) (16 * K) hnB hiB (by simp) (by max_omega)
      (by bs_omega) (fun j a hj ha => by
        have hsz_j : j.size ≤ L := Nat.le_trans (nat_size_le_self j) (by omega)
        have hsz_a : a.size ≤ 2 * L + 1 :=
          Nat.size_le.mpr (Nat.lt_of_le_of_lt ha (Nat.lt_of_lt_of_le (h3_pow j)
            (pow2_mono (by omega))))
        have hnext : (if w.getD j false then a else 3 * a) ≤ 3 ^ (j + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]; split_ifs <;> omega
        have hsz_3a : (3 * a).size ≤ 2 * L + 2 :=
          Nat.size_le.mpr (Nat.lt_of_le_of_lt (by rw [Nat.pow_succ, Nat.mul_comm] at *; omega : 3 * a ≤ 3 ^ (j + 1))
            (Nat.lt_of_lt_of_le (h3_pow (j + 1)) (pow2_mono (by omega))))
        let envJ : List Val := [Val.nat j, Val.nat a, Val.bits w]
        have henvJ : Val.envBitSize envJ ≤ 4 * K + 3 := by
          simp only [envJ, Val.envBitSize, Val.bitSize, Nat.add_zero]; omega
        have hbit := Bounded.bitAt (Bounded.var (env := envJ) (k := 2) (v := .bits w) rfl)
          (Bounded.var (env := envJ) (k := 0) (v := .nat j) rfl)
        have hmul := Bounded.mul (Bounded.constNat 3 envJ) (Bounded.var (k := 1) (v := .nat a) rfl)
        have hsq : (2 + a.size + 2) ^ 2 ≤ 36 * (K * K) := by
          calc _ ≤ (6 * K) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            _ = 36 * (K * K) := by rw [Nat.mul_pow, Nat.pow_two K]
        have h1_2 : 1 ≤ K * K := Nat.mul_pos hK_pos hK_pos
        have hbody : Bounded body envJ (.nat (if w.getD j false then a else 3 * a)) (64 * (K * K) - 1) (16 * K) := by
          refine (Bounded.ite hbit (v := .nat (if w.getD j false then a else 3 * a))
            (tt := 4 * K) (st := 12 * K) (te := 48 * (K * K)) (se := 12 * K) ?_ ?_).mono
            (by bs_omega) (by bs_max)
          · intro hb; simp only [hb, ↓reduceIte]
            exact bVarN rfl
          · intro hb; simp only [hb, Bool.false_eq_true, ↓reduceIte]
            exact hmul.mono (by bs_omega) (by bs_max)
        have hsz_next : (if w.getD j false then a else 3 * a).size ≤ 2 * L + 2 := by split_ifs <;> omega
        exact ⟨hnext, hbody, by bs_omega⟩)
    have hpow3_le : pow3False w ≤ 3 ^ L := by
      rw [pow3False_eq_pow]; exact Nat.pow_le_pow_right (by omega) List.count_le_length
    have hsz_num : (pow3False w).size ≤ 2 * L + 1 :=
      Nat.size_le.mpr (Nat.lt_of_le_of_lt hpow3_le (h3_pow L))
    have hsz_den : (2 ^ w.length).size ≤ L + 1 := two_pow_size_le w.length
    have hdenB := (Bounded.pow (Bounded.constNat 2 envW) hnB).mono
      (by have hm : (w.length + 1) * ((2 ^ w.length).size + 2) ≤ 4 * (K * K) := by
            calc _ ≤ K * (4 * K) := Nat.mul_le_mul (le_refl K) (by omega)
              _ = 4 * (K * K) := Nat.mul_left_comm K 4 K
          bs_omega : _ ≤ 8 * (K * K) + 8 * K)
      (by bs_max : _ ≤ 12 * K)
    have hLmul : w.length * (64 * (K * K) - 1 + 1) ≤ 64 * K ^ 3 := by
      have : 1 ≤ K * K := Nat.mul_pos hK_pos hK_pos
      have : 64 * (K * K) - 1 + 1 = 64 * (K * K) := by omega
      rw [this]; calc w.length * (64 * (K * K)) ≤ K * (64 * (K * K)) := Nat.mul_le_mul_right _ (by omega)
        _ = 64 * K ^ 3 := by rw [cube_eq_mul_mul, Nat.mul_left_comm K 64 _, Nat.mul_assoc K K K]
    have hloop' : Bounded (.loop (.bitsLen (.var 0)) (.constNat 1) body) envW
        (.nat (pow3False w)) (64 * K ^ 3 + 4 * K + 10) (20 * K) :=
      by simpa [pow3False, L] using hloop.mono (by omega) (by max_omega)
    have hsq : ((pow3False w).size + (2 ^ w.length).size + 2) ^ 2 ≤ 36 * (K * K) := by
      calc _ ≤ (6 * K) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 36 * (K * K) := by rw [Nat.mul_pow, Nat.pow_two K]
    have hfull := (Bounded.ratDivNat (Nat.ne_of_gt Nat.one_le_two_pow : 2 ^ w.length ≠ 0) hloop' hdenB).mono
      (by omega : _ ≤ 512 * K ^ 4) (by max_omega : _ ≤ 512 * K ^ 4)
    exact ⟨hfull.1, hfull.2.1, hfull.2.2⟩
  · intro A hA M
    rcases hA with ⟨c, hc⟩
    obtain ⟨N₀, hN₀⟩ := exists_poly_lt_two_pow (4 * (c + 1)) (c + 1)
    set N := max (max N₀ 4) (M + 2)
    have hN4 : 4 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
    have hNN0 : N₀ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
    have hNM : M + 2 ≤ N := le_max_right _ _
    set w := charPrefix A (sliceStart (N + 1))
    set t := 2 ^ (N - 2)
    have ht_pos : 1 ≤ t := Nat.one_le_two_pow
    have ht_ge_M : M ≤ t := by
      have : N - 2 < 2 ^ (N - 2) := Nat.lt_two_pow_self
      omega
    have hw_len : w.length = sliceStart (N + 1) := charPrefix_length A _
    have h8t : 2 ^ (N + 1) = 8 * t := by
      dsimp only [t]
      rw [show N + 1 = (N - 2) + 3 by omega, Nat.pow_add,
        two_pow_3_eq, Nat.mul_comm]
    have h4t : 2 ^ N = 4 * t := by
      dsimp only [t]
      conv_lhs => rw [show N = (N - 2) + 2 by omega]
      rw [Nat.pow_add, two_pow_2_eq, Nat.mul_comm]
    have htrue_le : w.count true ≤ t := by
      rw [count_true_charPrefix_sliceStart]
      have hsum : ∀ k, k ≤ N + 1 →
          (List.range k).foldl (fun acc n => acc + sliceCount A n) 0 ≤ k * ((N + 1) ^ c + c) := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hck : sliceCount A k ≤ (N + 1) ^ c + c :=
            Nat.le_trans (hc k) (Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) c) c)
          have hprev := ih (by omega)
          rw [Nat.add_mul, Nat.one_mul]; omega
      have h1 := hsum (N + 1) (le_refl _)
      have hpoly : 4 * ((N + 1) * ((N + 1) ^ c + c)) ≤ 4 * (c + 1) * (N + 1) ^ (c + 1) := by
        have hp1 : 1 ≤ (N + 1) ^ c := Nat.one_le_pow _ _ (by omega)
        have hc_le : c ≤ c * (N + 1) ^ c := Nat.le_mul_of_pos_right c hp1
        have hstep : (N + 1) ^ c + c ≤ (c + 1) * (N + 1) ^ c := by rw [Nat.add_mul, Nat.one_mul]; omega
        have hmul : (N + 1) * ((N + 1) ^ c + c) ≤ (c + 1) * (N + 1) ^ (c + 1) := by
          calc _ ≤ (N + 1) * ((c + 1) * (N + 1) ^ c) := Nat.mul_le_mul_left _ hstep
            _ = (c + 1) * ((N + 1) ^ c * (N + 1)) := by rw [Nat.mul_left_comm, Nat.mul_comm (N + 1)]
            _ = (c + 1) * (N + 1) ^ (c + 1) := by rw [Nat.pow_succ]
        calc 4 * ((N + 1) * ((N + 1) ^ c + c))
            ≤ 4 * ((c + 1) * (N + 1) ^ (c + 1)) := Nat.mul_le_mul_left 4 hmul
          _ = 4 * (c + 1) * (N + 1) ^ (c + 1) := (Nat.mul_assoc 4 _ _).symm
      have hlt := hN₀ N hNN0
      have h4sum := Nat.mul_le_mul_left 4 h1
      omega
    have hfalse_ge : 6 * t ≤ w.count false := by
      have hpart : w.count false + w.count true = w.length := by
        clear htrue_le
        induction w with
        | nil => simp
        | cons b bs ih => cases b <;> simp <;> omega
      dsimp only [sliceStart] at hw_len
      omega
    have hdom : 2 ^ t * 2 ^ w.length ≤ pow3False w := by
      rw [pow3False_eq_pow]
      have hwl : w.length ≤ 8 * t := by dsimp only [sliceStart] at hw_len; omega
      have h1 : 2 ^ t * 2 ^ w.length ≤ (2 ^ 9) ^ t := by
        calc 2 ^ t * 2 ^ w.length ≤ 2 ^ t * 2 ^ (8 * t) :=
              Nat.mul_le_mul_left _ (pow2_mono hwl)
          _ = 2 ^ (9 * t) := by rw [← Nat.pow_add]; congr 1; omega
          _ = (2 ^ 9) ^ t := by rw [Nat.pow_mul]
      have h2 : (2 ^ 9) ^ t ≤ (3 ^ 6) ^ t := Nat.pow_le_pow_left (by omega) t
      have h3 : (3 ^ 6) ^ t ≤ 3 ^ (w.count false) := by
        rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by omega) hfalse_ge
      exact Nat.le_trans h1 (Nat.le_trans h2 h3)
    refine ⟨sliceStart (N + 1), ?_⟩
    dsimp only [dS]
    have hpos : (0 : Rat) < ((2 ^ w.length : Nat) : Rat) := rat_nat_two_pow_pos _
    have hge : ((2 ^ t : Nat) : Rat) ≤ (pow3False w : Rat) / ((2 ^ w.length : Nat) : Rat) := by
      rw [le_div_iff₀ hpos]; exact_mod_cast hdom
    have hM : (M : Rat) ≤ ((2 ^ t : Nat) : Rat) := by
      exact_mod_cast Nat.le_trans ht_ge_M (Nat.le_of_lt (@Nat.lt_two_pow_self t))
    exact le_trans hM hge

/-- **Flagship Theorem 2A-2 (`lutz90_sparse_p_meager_and_measure_zero`):**
The class `SPARSE` of polynomially sparse languages is both `p`-meager and `p`-measure zero. -/
theorem lutz90_sparse_p_meager_and_measure_zero :
    IsMeager .p SPARSE ∧ IsMeasureZero .p SPARSE :=
  ⟨sparse_isMeager_p, sparse_isMeasureZero_p⟩

/-- **Flagship Theorem 2A (`lutz90_p_and_sparse_meager_and_measure_zero`):**
Both `P` (`ClassP`) and `SPARSE` are simultaneously `p`-meager and `p`-measure zero (and hence
so is their union `ClassP ∪ SPARSE`). -/
theorem lutz90_p_and_sparse_meager_and_measure_zero :
    (IsMeager .p ClassP ∧ IsMeasureZero .p ClassP) ∧
    (IsMeager .p SPARSE ∧ IsMeasureZero .p SPARSE) ∧
    (IsMeager .p (ClassP ∪ SPARSE) ∧ IsMeasureZero .p (ClassP ∪ SPARSE)) :=
  ⟨lutz90_inP_p_meager_and_measure_zero, lutz90_sparse_p_meager_and_measure_zero,
    ⟨isMeager_union classP_isMeager_p sparse_isMeager_p,
      isMeasureZero_union classP_isMeasureZero_p sparse_isMeasureZero_p⟩⟩

/-! ### Log-Indexed Dyadic Martingale Combiner (Shared by `SIZE_B2` and `M_zero`) -/

/-- Pure-`ℚ` log-indexed dyadic martingale combiner over slice components `comp n w` scaled by
`2 ^ (B n)`. Inactive components (`n > Nat.log 2 (w.length + 1)`) have value `2^(B n)` and collapse
into the exact geometric tail `1 / 2 ^ (Nat.log 2 (w.length + 1) + 1)`. -/
def logSumRat (comp : Nat → Prefix → Nat) (B : Nat → Nat) (w : Prefix) : Rat :=
  let L := Nat.log 2 (w.length + 1)
  (1 : Rat) / ((2 ^ (L + 1) : Nat) : Rat) +
    ((List.range (L + 1)).map (fun n => (comp n w : Rat) / ((2 ^ (n + 1 + B n) : Nat) : Rat))).sum

/-- Exact integer-ratio expression for `logSumRat` when `B n ≤ M` for all `n ≤ L`. -/
theorem logSumRat_eq_div (comp : Nat → Prefix → Nat) (B : Nat → Nat) (w : Prefix) (M : Nat)
    (hBM : ∀ n ≤ Nat.log 2 (w.length + 1), B n ≤ M) :
    let L := Nat.log 2 (w.length + 1)
    logSumRat comp B w =
      (((2 ^ M + (List.range (L + 1)).foldl
        (fun a n => a + comp n w * 2 ^ ((L - n) + (M - B n))) 0 : Nat) : Rat) /
        ((2 ^ (L + 1 + M) : Nat) : Rat)) := by
  intro L
  have hsum : ∀ k, k ≤ L + 1 →
      ((List.range k).map (fun n => (comp n w : Rat) / ((2 ^ (n + 1 + B n) : Nat) : Rat))).sum =
      (((List.range k).foldl (fun a n => a + comp n w * 2 ^ ((L - n) + (M - B n))) 0 : Nat) : Rat) /
        ((2 ^ (L + 1 + M) : Nat) : Rat) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hBk : B k ≤ M := hBM k (by omega)
      have hexp : L + 1 + M = (k + 1 + B k) + ((L - k) + (M - B k)) := by omega
      have hden : (2 : Rat) ^ (L + 1 + M) =
          (2 : Rat) ^ (k + 1 + B k) * (2 : Rat) ^ ((L - k) + (M - B k)) := by
        rw [← pow_add, ← hexp]
      have hpos2 : (2 : Rat) ^ ((L - k) + (M - B k)) ≠ 0 := rat_two_pow_ne_zero _
      push_cast; rw [hden, ← mul_div_mul_right (comp k w : Rat) _ hpos2, ← add_div]
  dsimp only [logSumRat]
  rw [hsum (L + 1) (le_refl _)]
  have hden0 : (2 : Rat) ^ (L + 1 + M) = (2 : Rat) ^ (L + 1) * (2 : Rat) ^ M := pow_add 2 (L + 1) M
  have hpos2 : (2 : Rat) ^ M ≠ 0 := rat_two_pow_ne_zero _
  push_cast; rw [hden0, ← mul_div_mul_right (1 : Rat) ((2 : Rat) ^ (L + 1)) hpos2, one_mul, ← add_div]

/-- `logSumRat comp B` forms an exact pure-`ℚ` `Martingale` whenever each component obeys exact
conservation and equals `2^(B n)` while `w.length ≤ sliceStart n`. -/
def mkLogTruncSumMartingale (comp : Nat → Prefix → Nat) (B : Nat → Nat)
    (hcons : ∀ n w, 2 * comp n w = comp n (w ++ [false]) + comp n (w ++ [true]))
    (hinact : ∀ n w, w.length ≤ sliceStart n → comp n w = 2 ^ B n) : Martingale where
  d := logSumRat comp B
  nonneg := fun w => by
    dsimp only [logSumRat]
    apply add_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
    exact List.sum_nonneg (fun x hx => by
      rcases List.mem_map.mp hx with ⟨n, _, rfl⟩
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  conservation := fun w => by
    set L := Nat.log 2 (w.length + 1)
    set L' := Nat.log 2 (w.length + 2)
    let f : Prefix → Nat → Rat := fun u n => (comp n u : Rat) / ((2 ^ (n + 1 + B n) : Nat) : Rat)
    have hsum_cons : ∀ k,
        2 * ((List.range k).map (f w)).sum =
        ((List.range k).map (f (w ++ [false]))).sum +
        ((List.range k).map (f (w ++ [true]))).sum := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have hck : (2 : Rat) * (comp k w : Rat) =
            (comp k (w ++ [false]) : Rat) + (comp k (w ++ [true]) : Rat) := by
          exact_mod_cast hcons k w
        have hterm : 2 * f w k = f (w ++ [false]) k + f (w ++ [true]) k := by
          dsimp only [f]; rw [← add_div, ← hck, mul_div_assoc]
        calc 2 * _ = 2 * ((List.range k).map (f w)).sum + 2 * f w k := mul_add 2 _ _
          _ = _ := by rw [ih, hterm, add_add_add_comm]
    have hL_cases : L' = L ∨ (L' = L + 1 ∧ w.length + 1 = sliceStart (L + 1)) := by
      have hlt : w.length + 1 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self one_lt_two_nat (w.length + 1)
      have hge : 2 ^ L ≤ w.length + 1 := Nat.pow_log_le_self 2 (by omega)
      by_cases hhit : w.length + 2 < 2 ^ (L + 1)
      · left
        exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow one_lt_two_nat (by omega)).mpr hhit))
          (Nat.le_log_of_pow_le one_lt_two_nat (by omega))
      · right
        have heq : w.length + 2 = 2 ^ (L + 1) := by omega
        have hlog : L' = L + 1 := by dsimp only [L']; rw [heq, Nat.log_pow one_lt_two_nat]
        exact ⟨hlog, by dsimp only [sliceStart]; omega⟩
    dsimp only [logSumRat]
    simp only [List.length_append, List.length_singleton]
    rcases hL_cases with hsame | ⟨hstep, hslice⟩
    · have hL' : Nat.log 2 (w.length + 1 + 1) = L := hsame
      rw [hL']
      have hc := hsum_cons (L + 1)
      have htail : (2 : Rat) * ((1 : Rat) / ((2 ^ (L + 1) : Nat) : Rat)) =
          (1 : Rat) / ((2 ^ (L + 1) : Nat) : Rat) + (1 : Rat) / ((2 ^ (L + 1) : Nat) : Rat) := two_mul _
      calc 2 * ((1 : Rat) / ((2 ^ (L + 1) : Nat) : Rat) + _)
          = 2 * ((1 : Rat) / ((2 ^ (L + 1) : Nat) : Rat)) + 2 * _ := mul_add 2 _ _
        _ = _ := by rw [htail, hc, add_add_add_comm]
    · have hL' : Nat.log 2 (w.length + 1 + 1) = L + 1 := hstep
      rw [hL']
      have hsplit : ∀ (u : Prefix),
          ((List.range (L + 1 + 1)).map (f u)).sum =
          ((List.range (L + 1)).map (f u)).sum + f u (L + 1) := by
        intro u; rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      rw [hsplit (w ++ [false]), hsplit (w ++ [true])]
      have h0 : comp (L + 1) (w ++ [false]) = 2 ^ B (L + 1) := hinact (L + 1) _ (by simp; omega)
      have h1 : comp (L + 1) (w ++ [true]) = 2 ^ B (L + 1) := hinact (L + 1) _ (by simp; omega)
      dsimp only [f]
      rw [h0, h1]
      have hfrac : ((2 ^ B (L + 1) : Nat) : Rat) / ((2 ^ (L + 1 + 1 + B (L + 1)) : Nat) : Rat) =
          (1 : Rat) / ((2 ^ (L + 2) : Nat) : Rat) := by
        have hexp : 2 ^ (L + 1 + 1 + B (L + 1)) = 2 ^ (L + 2) * 2 ^ B (L + 1) := by
          rw [← Nat.pow_add]
        rw [hexp]; push_cast
        have hp2 : (2 : Rat) ^ B (L + 1) ≠ 0 := rat_two_pow_ne_zero _
        have h1mul : (2 : Rat) ^ B (L + 1) / ((2 : Rat) ^ (L + 2) * (2 : Rat) ^ B (L + 1)) =
            (1 * (2 : Rat) ^ B (L + 1)) / ((2 : Rat) ^ (L + 2) * (2 : Rat) ^ B (L + 1)) := by rw [one_mul]
        rw [h1mul, mul_div_mul_right _ _ hp2]
      rw [hfrac]
      have hc := hsum_cons (L + 1)
      set t := (1 : Rat) / ((2 ^ (L + 2) : Nat) : Rat)
      have h2t : t + t = (1 : Rat) / ((2 ^ (L + 1) : Nat) : Rat) := by
        have hexp : ((2 ^ (L + 2) : Nat) : Rat) = 2 * ((2 ^ (L + 1) : Nat) : Rat) := by
          rw [Nat.pow_succ, Nat.mul_comm]; push_cast; rfl
        dsimp only [t]
        rw [hexp, ← add_div, show (1 : Rat) + 1 = 2 * 1 by exact_mod_cast (rfl : 2 = 2 * 1),
          mul_div_mul_left 1 _ (ne_of_gt rat_two_pos)]
      set S0 := ((List.range (L + 1)).map (f (w ++ [false]))).sum
      set S1 := ((List.range (L + 1)).map (f (w ++ [true]))).sum
      set S := ((List.range (L + 1)).map (f w)).sum
      calc 2 * ((1 : Rat) / ((2 ^ (L + 1) : Nat) : Rat) + S)
          = 2 * (t + t) + 2 * S := by rw [mul_add, h2t]
        _ = ((t + t) + (t + t)) + (S0 + S1) := by rw [two_mul (t + t), hc]
        _ = ((t + t) + S0) + ((t + t) + S1) := add_add_add_comm (t + t) (t + t) S0 S1
        _ = (t + (S0 + t)) + (t + (S1 + t)) := by
              rw [add_assoc t t S0, add_comm t S0, add_assoc t t S1, add_comm t S1]

/-- Component lower bound for `logSumRat`: every active component `n ≤ Nat.log 2 (w.length + 1)`
is bounded above by `logSumRat comp B w`. -/
theorem logSumRat_ge_component (comp : Nat → Prefix → Nat) (B : Nat → Nat)
    {n : Nat} {w : Prefix} (hn : n ≤ Nat.log 2 (w.length + 1)) :
    (comp n w : Rat) / ((2 ^ (n + 1 + B n) : Nat) : Rat) ≤ logSumRat comp B w := by
  dsimp only [logSumRat]
  have hmem : (comp n w : Rat) / ((2 ^ (n + 1 + B n) : Nat) : Rat) ∈
      (List.range (Nat.log 2 (w.length + 1) + 1)).map
        (fun k => (comp k w : Rat) / ((2 ^ (k + 1 + B k) : Nat) : Rat)) :=
    List.mem_map.mpr ⟨n, List.mem_range.mpr (by omega), rfl⟩
  have hle := List.single_le_sum (fun x hx => by
    rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _ hmem
  have htail : (0 : Rat) ≤ (1 : Rat) / ((2 ^ (Nat.log 2 (w.length + 1) + 1) : Nat) : Rat) :=
    div_nonneg zero_le_one (Nat.cast_nonneg _)
  exact le_add_of_nonneg_of_le htail hle

end PNP.Lutz90CategoryVsMeasureAndCircuitCore
