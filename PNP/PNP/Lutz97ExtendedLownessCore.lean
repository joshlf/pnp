/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.Lutz97RandomnessAndLowCollapseCore

/-!
# Lutz (1997): Contextual Oracle Simulation and Extended Lowness Core

This module builds directly on `PNP.Lutz97Delta2MeasureAndLownessCore` and
`PNP.Lutz97RandomnessAndLowCollapseCore` to formalize the contextual oracle simulation
and extended-lowness hierarchy results of Jack H. Lutz (1997), *"Observations on Measure
and Lowness for `Δ_2^P`"*, Theory of Computing Systems 30(4):429–442
(`doi:10.1007/s002240000060`; STACS '96, LNCS 1046, pp. 87–97,
`doi:10.1007/3-540-60922-9_8`).

## Main Sections

1. **Reusable Combinator & Asymptotic Growth Lemmas:** Concise `LutzProg` primitive
   evaluators, logarithmic bounds, and polynomial-versus-exponential growth lemmas.
2. **Universal Contextual Oracle Simulator (`simWithOracleProg`):** Simulates any
   encoded oracle program `(code, av, bud)` using a contextual oracle subroutine `Q`
   via `.simTable`, establishing exact equivalence with `evalProg (totalOracle A)`.
3. **`Σ_2^P = NP^{SAT}` and the Low / Extended-Low Chain:** Proves
   `InSigmaP emptyOracle 2 L ↔ InNP satOracle L`, derives
   `Low(Δ_2^P) ⊆ Low(Σ_2^P) ∩ EL_2^Δ ⊆ EL_2 ⊆ EL_3`, and proves `EL_2 ∩ NP = L_2`.
4. **Sparsity, Tally Sets, Census-Sparse Sets, and `P/poly` Extended Lowness:** Proves
   `TALLY ⊆ CensusSparse ⊆ EL_2`, `SPARSE ∩ NP ⊆ CensusSparse` and `SPARSE ∩ NP ⊆ L_2`,
   and `SPARSE ⊆ P/poly ⊆ EL_3`.
-/

namespace PNP.Lutz97

section ArithHelpers
private theorem log2_zero : Nat.log2 0 = 0 := by unfold Nat.log2; rfl
private theorem log2_one : Nat.log2 1 = 0 := by unfold Nat.log2; rfl
private theorem log2_two : Nat.log2 2 = 1 := by decide
private theorem two_le_sq_succ_two (k : ℕ) : k ≤ (k + 2) ^ 2 := by
  rw [Nat.pow_two]
  exact Nat.le_trans (Nat.le_add_right k 2) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
private theorem poly_const_eval (c n : ℕ) : (PolyBound.const c).eval n = c := by
  simp only [PolyBound.const, PolyBound.eval, Nat.pow_zero, Nat.mul_one]
private theorem poly_lin_eval (c n : ℕ) : (PolyBound.linear c).eval n = c * (n + 1) := by
  simp only [PolyBound.linear, PolyBound.eval, Nat.pow_one]
private theorem poly_const_mul_lin_eval (A B n : ℕ) :
    ((PolyBound.const A).mul (PolyBound.linear B)).eval n = A * (B * (n + 1)) := by
  rw [← (PolyBound.const A).eval_mul (PolyBound.linear B) n, poly_const_eval, poly_lin_eval]
private theorem poly_mul3_lin2_eval (n : ℕ) :
    ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))).eval n =
      8 * (n + 1) ^ 3 := by
  rw [← (PolyBound.linear 2).eval_mul, ← (PolyBound.linear 2).eval_mul, poly_lin_eval]
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
  have ha : 2 * (n + 1) * (2 * (n + 1)) = 4 * ((n + 1) * (n + 1)) := by
    rw [Nat.mul_assoc 2 (n + 1), Nat.mul_left_comm (n + 1) 2, ← Nat.mul_assoc 2 2, Nat.mul_assoc]
  rw [← Nat.mul_assoc (2 * (n + 1)), ha, Nat.mul_assoc 4,
      Nat.mul_left_comm ((n + 1) * (n + 1)) 2, ← Nat.mul_assoc 4 2, Nat.mul_assoc (n + 1)]
private theorem two_mul_eight_Z3_le {c z : ℕ} (hZ : 1 ≤ (z + 1) ^ 3) :
    2 * (8 * (c + 4)) ≤ 8 * (c + 4) * (8 * (z + 1) ^ 3) := by
  rw [Nat.mul_comm 2 (8 * (c + 4))]
  exact Nat.mul_le_mul_left _ (by omega)
private theorem log2_poly_bud_le {k c qn n Z : ℕ}
    (hqn : qn ≤ n) (hZ1 : n + 12 ≤ 20 * Z) (hZ2 : n + 2 ≤ 20 * Z)
    (hlog : Nat.log2 (c * (qn + 1) ^ k) ≤ k * (qn + 2) + Nat.log2 c + 1) :
    (k + 2) ^ 2 * (qn + 12) + 8 * (Nat.log2 c + 4) +
      Nat.log2 (c * (qn + 1) ^ k) + 1 ≤
      2 * (k + 2) ^ 2 * (20 * Z) + 2 * (8 * (Nat.log2 c + 4)) := by
  have hk1 : k * (qn + 2) ≤ (k + 2) ^ 2 * (20 * Z) :=
    Nat.mul_le_mul (two_le_sq_succ_two k) (Nat.le_trans (Nat.add_le_add_right hqn 2) hZ2)
  have hk2 : (k + 2) ^ 2 * (qn + 12) ≤ (k + 2) ^ 2 * (20 * Z) :=
    Nat.mul_le_mul_left _ (Nat.le_trans (Nat.add_le_add_right hqn 12) hZ1)
  have h2 : (k + 2) ^ 2 * (20 * Z) + (k + 2) ^ 2 * (20 * Z) = 2 * (k + 2) ^ 2 * (20 * Z) := by
    rw [← Nat.two_mul, Nat.mul_assoc]
  omega
private theorem mul_add_dist3 (a b c d : ℕ) :
    (a + b + c) * d = a * d + b * d + c * d := by
  rw [Nat.add_mul, Nat.add_mul]
private theorem iter_mul_succ (j B : ℕ) : (j + 1) * (B + 1) = (B + j * (B + 1)) + 1 := by
  rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (j * (B + 1)) (B + 1)]
  omega
private theorem mul_two_eight (A B : ℕ) : 2 * A * (8 * B) = A * (16 * B) := by
  rw [Nat.mul_assoc 2, Nat.mul_left_comm A 8, ← Nat.mul_assoc 2 8, Nat.mul_left_comm (2 * 8) A]
private theorem mul_two_twenty (A B : ℕ) : 2 * A * (20 * B) = 40 * (A * B) := by
  rw [Nat.mul_assoc 2, Nat.mul_left_comm A 20, ← Nat.mul_assoc 2 20, Nat.mul_assoc]
private theorem mul_five_eight (A B : ℕ) : 5 * A * (8 * B) = 40 * (A * B) := by
  rw [Nat.mul_assoc 5, Nat.mul_left_comm A 8, ← Nat.mul_assoc 5 8, Nat.mul_assoc]
private theorem mul_5_2_1 (X : ℕ) : 2 * (4 * X) = 5 * X + 2 * X + X := by omega
private theorem pos_chk_bud1 {C P S0 B6 B3 : ℕ}
    (hCS : C ≤ S0) (hS : 6 * S0 + 300 ≤ B6) (hP : P ≤ B6) (hdiv : B6 + B6 ≤ B3) :
    C + (P + (5 * S0 + 200) + 1) + 1 ≤ B3 := by omega
private theorem pos_chk_bud2 {C P B6 B3 : ℕ}
    (hC : C + 4 ≤ B6) (hP : P ≤ B6) (hdiv : B6 + B6 ≤ B3) :
    C + (P + 2 + 1) + 1 ≤ B3 := by omega
private theorem pos_chk_bud3 {C B6 B3 : ℕ}
    (hC : C + 4 ≤ B6) (hdiv : B6 + B6 ≤ B3) :
    C + 2 + 1 ≤ B3 := by omega
end ArithHelpers

section EvalHelpers
private theorem evalProg_mkPair_comp_spec {O : Word → Option Bool} {P1 P2 P3 : LutzProg}
    {v a1 a2 out : LutzVal} {b1 b2 b3 r1 r2 r3 : ℕ}
    (h1 : evalProg O b1 P1 v = some (.done a1, r1))
    (h2 : evalProg O b2 P2 v = some (.done a2, r2))
    (h3 : evalProg O b3 P3 (.pair a1 a2) = some (.done out, r3)) :
    ∃ r, evalProg O (b1 + b2 + valSize a1 + valSize a2 + 2 + b3 + 1)
      (.comp (.mkPair P1 P2) P3) v = some (.done out, r) := by
  obtain ⟨rm, hm⟩ := evalProg_mkPair_spec h1 h2
  exact evalProg_comp_spec hm h3
private theorem evalIter_step_chain {O : Word → Option Bool} {S : LutzProg}
    {B m₀ : ℕ} {f : ℕ → LutzVal}
    (hstep : ∀ k < m₀, ∃ r, evalProg O B S (f k) = some (.done (f (k + 1)), r)) :
    ∀ j ≤ m₀, ∀ k, k + j ≤ m₀ →
      ∃ r, evalIter O (j * (B + 1)) j S (f k) = some (.done (f (k + j)), r) := by
  intro j
  induction j with
  | zero => intro _ k _; exact ⟨0, by simp only [Nat.zero_mul, Nat.add_zero, evalIter]⟩
  | succ j ih =>
    intro hj k hkj
    obtain ⟨r1, h1⟩ := hstep k (by omega)
    have h1s := evalProg_shift (j * (B + 1)) h1
    have hlt := evalProg_rem_lt h1
    have hmin : min (r1 + j * (B + 1)) (B + j * (B + 1)) = r1 + j * (B + 1) :=
      Nat.min_eq_left (Nat.add_le_add_right (Nat.le_of_lt hlt) _)
    obtain ⟨r2, h2⟩ := ih (Nat.le_of_succ_le hj) (k + 1) (by omega)
    have h2s := evalIter_shift r1 h2
    rw [Nat.add_comm (j * (B + 1)) r1, show k + 1 + j = k + (j + 1) by omega] at h2s
    refine ⟨r2 + r1, ?_⟩
    rw [iter_mul_succ]; simp only [evalIter, h1s, hmin, h2s]
end EvalHelpers

section EpHelpers
private theorem ep_fst (O : Word → Option Bool) (a b : LutzVal) :
    evalProg O (valSize a + 1) (.prim .fst) (.pair a b) = some (.done a, 0) :=
  evalProg_prim_spec O .fst (.pair a b)
private theorem ep_snd (O : Word → Option Bool) (a b : LutzVal) :
    evalProg O (valSize b + 1) (.prim .snd) (.pair a b) = some (.done b, 0) :=
  evalProg_prim_spec O .snd (.pair a b)
private theorem ep_boolNot (O : Word → Option Bool) (a : Bool) :
    evalProg O 2 (.prim .boolNot) (.bool a) = some (.done (.bool (!a)), 0) :=
  evalProg_prim_spec O .boolNot (.bool a)
private theorem ep_natAdd (O : Word → Option Bool) (a b : ℕ) :
    evalProg O (Nat.log2 (a + b) + 2) (.prim .natAdd) (.pair (.nat a) (.nat b)) =
      some (.done (.nat (a + b)), 0) :=
  evalProg_prim_spec O .natAdd (.pair (.nat a) (.nat b))
private theorem ep_natEq (O : Word → Option Bool) (a b : ℕ) :
    evalProg O 2 (.prim .natEq) (.pair (.nat a) (.nat b)) =
      some (.done (.bool (decide (a = b))), 0) :=
  evalProg_prim_spec O .natEq (.pair (.nat a) (.nat b))
private theorem ep_natLe (O : Word → Option Bool) (a b : ℕ) :
    evalProg O 2 (.prim .natLe) (.pair (.nat a) (.nat b)) =
      some (.done (.bool (decide (a ≤ b))), 0) :=
  evalProg_prim_spec O .natLe (.pair (.nat a) (.nat b))
private theorem ep_wordLen (O : Word → Option Bool) (w : Word) :
    evalProg O (Nat.log2 w.length + 2) (.prim .wordLen) (.word w) =
      some (.done (.nat w.length), 0) :=
  evalProg_prim_spec O .wordLen (.word w)
private theorem ep_wordToNat (O : Word → Option Bool) (w : Word) :
    evalProg O (Nat.log2 (wordToNat w) + 2) (.prim .wordToNat) (.word w) =
      some (.done (.nat (wordToNat w)), 0) :=
  evalProg_prim_spec O .wordToNat (.word w)
private theorem ep_natToWord (O : Word → Option Bool) (n : ℕ) :
    evalProg O ((natToWord n).length + 2) (.prim .natToWord) (.nat n) =
      some (.done (.word (natToWord n)), 0) :=
  evalProg_prim_spec O .natToWord (.nat n)
private theorem ep_wordCons (O : Word → Option Bool) (b : Bool) (w : Word) :
    evalProg O (w.length + 3) (.prim .wordCons) (.pair (.bool b) (.word w)) =
      some (.done (.word (b :: w)), 0) :=
  evalProg_prim_spec O .wordCons (.pair (.bool b) (.word w))
private theorem ep_wordDrop (O : Word → Option Bool) (k : ℕ) (w : Word) :
    evalProg O ((w.drop k).length + 2) (.prim .wordDrop) (.pair (.nat k) (.word w)) =
      some (.done (.word (w.drop k)), 0) :=
  evalProg_prim_spec O .wordDrop (.pair (.nat k) (.word w))
private theorem ep_wordGetBit (O : Word → Option Bool) (w : Word) (i : ℕ) :
    evalProg O 2 (.prim .wordGetBit) (.pair (.word w) (.nat i)) =
      some (.done (.bool (w.getD i false)), 0) :=
  evalProg_prim_spec O .wordGetBit (.pair (.word w) (.nat i))
private theorem ep_wordReplicate (O : Word → Option Bool) (k : ℕ) (b : Bool) :
    evalProg O ((List.replicate k b).length + 2) (.prim .wordReplicate) (.pair (.nat k) (.bool b)) =
      some (.done (.word (List.replicate k b)), 0) :=
  evalProg_prim_spec O .wordReplicate (.pair (.nat k) (.bool b))
private theorem ep_pairWordOp (O : Word → Option Bool) (u v : Word) :
    evalProg O ((pairWord u v).length + 2) (.prim .pairWordOp) (.pair (.word u) (.word v)) =
      some (.done (.word (pairWord u v)), 0) :=
  evalProg_prim_spec O .pairWordOp (.pair (.word u) (.word v))
private theorem ep_fstWordOp (O : Word → Option Bool) (w : Word) :
    evalProg O ((fstWord w).length + 2) (.prim .fstWordOp) (.word w) =
      some (.done (.word (fstWord w)), 0) :=
  evalProg_prim_spec O .fstWordOp (.word w)
private theorem ep_sndWordOp (O : Word → Option Bool) (w : Word) :
    evalProg O ((sndWord w).length + 2) (.prim .sndWordOp) (.word w) =
      some (.done (.word (sndWord w)), 0) :=
  evalProg_prim_spec O .sndWordOp (.word w)
private theorem ep_listCons (O : Word → Option Bool) (x : LutzVal) (xs : List LutzVal) :
    evalProg O (valSize (.list (x :: xs)) + 1) (.prim .listCons) (.pair x (.list xs)) =
      some (.done (.list (x :: xs)), 0) :=
  evalProg_prim_spec O .listCons (.pair x (.list xs))
private theorem ep_listLen (O : Word → Option Bool) (xs : List LutzVal) :
    evalProg O (Nat.log2 xs.length + 2) (.prim .listLen) (.list xs) =
      some (.done (.nat xs.length), 0) :=
  evalProg_prim_spec O .listLen (.list xs)
private theorem ep_listMem (O : Word → Option Bool) (x : LutzVal) (xs : List LutzVal) :
    evalProg O 2 (.prim .listMem) (.pair x (.list xs)) =
      some (.done (.bool (decide (x ∈ xs))), 0) :=
  evalProg_prim_spec O .listMem (.pair x (.list xs))
private theorem ep_listNodup (O : Word → Option Bool) (xs : List LutzVal) :
    evalProg O 2 (.prim .listNodup) (.list xs) =
      some (.done (.bool (decide xs.Nodup)), 0) :=
  evalProg_prim_spec O .listNodup (.list xs)
private theorem ep_constBool (O : Word → Option Bool) (b : Bool) (v : LutzVal) :
    evalProg O 2 (.constVal (.bool b)) v = some (.done (.bool b), 0) :=
  evalProg_constVal_spec O (.bool b) v
private theorem ep_constNat (O : Word → Option Bool) (n : ℕ) (v : LutzVal) :
    evalProg O (Nat.log2 n + 2) (.constVal (.nat n)) v = some (.done (.nat n), 0) :=
  evalProg_constVal_spec O (.nat n) v
private theorem ep_constWord (O : Word → Option Bool) (w : Word) (v : LutzVal) :
    evalProg O (w.length + 2) (.constVal (.word w)) v = some (.done (.word w), 0) :=
  evalProg_constVal_spec O (.word w) v
private theorem ep_constNil (O : Word → Option Bool) (v : LutzVal) :
    evalProg O 2 (.constVal .nil) v = some (.done .nil, 0) :=
  evalProg_constVal_spec O .nil v
end EpHelpers

/-! ## Section 1: Reusable Combinator & Asymptotic Growth Lemmas -/

/-- Unary primitive composition budget lemma for `LutzProg`. -/
theorem evalProg_unPrim_spec {O : Word → Option Bool} {P : LutzProg} {op : LutzPrim}
    {v a : LutzVal} {b1 r1 : ℕ}
    (h1 : evalProg O b1 P v = some (.done a, r1)) :
    ∃ r, evalProg O (b1 + valSize (evalPrim op a) + 2)
      (.comp P (.prim op)) v = some (.done (evalPrim op a), r) := by
  obtain ⟨r, hr⟩ := evalProg_comp_spec h1 (evalProg_prim_spec O op a)
  exact ⟨_, evalProg_mono (g₂ := b1 + valSize (evalPrim op a) + 2) (by omega) hr⟩

/-- Binary primitive composition budget lemma for `LutzProg`. -/
theorem evalProg_binPrim_spec {O : Word → Option Bool} {P₁ P₂ : LutzProg} {op : LutzPrim}
    {v a b : LutzVal} {b1 b2 r1 r2 : ℕ}
    (h1 : evalProg O b1 P₁ v = some (.done a, r1))
    (h2 : evalProg O b2 P₂ v = some (.done b, r2)) :
    ∃ r, evalProg O (b1 + b2 + valSize a + valSize b + valSize (evalPrim op (.pair a b)) + 4)
      (.comp (.mkPair P₁ P₂) (.prim op)) v = some (.done (evalPrim op (.pair a b)), r) := by
  obtain ⟨rm, hm⟩ := evalProg_mkPair_spec h1 h2
  obtain ⟨rf, hf⟩ := evalProg_comp_spec hm (evalProg_prim_spec O op (.pair a b))
  exact ⟨_, evalProg_mono
    (g₂ := b1 + b2 + valSize a + valSize b + valSize (evalPrim op (.pair a b)) + 4) (by omega) hf⟩

/-- Direct budget specification for `.simTable` on well-formed tuple arguments. -/
theorem evalProg_simTable_spec (O : Word → Option Bool) (code : ℕ) (tbl : List LutzVal)
    (av : LutzVal) (bud : ℕ) :
    evalProg O (bud + 5) .simTable
      (.pair (.nat code) (.pair (.list tbl) (.pair av (.nat bud)))) =
    some (.done (match evalProg (lookupTable tbl) bud (decodeProg code) av with
      | none => .pair (.nat 0) .nil
      | some (.done out, _) => .pair (.nat 1) out
      | some (.need q, _) => .pair (.nat 2) (.word q)), 0) := by
  have h5 : bud + 5 = (bud + 4) + 1 := by omega
  rw [h5]
  simp only [evalProg, decodeSimArgs, Nat.le_refl, ↓reduceIte, Nat.sub_self]; rfl

/-- Product bound for `Nat.log2`: `Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1`. -/
theorem log2_mul_le_sum (a b : ℕ) : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have h1 : a < 2 ^ (Nat.log2 a + 1) := Nat.lt_log2_self
      have h2 : b < 2 ^ (Nat.log2 b + 1) := Nat.lt_log2_self
      have hmul : a * b < 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by
        have hp : 2 ^ (Nat.log2 a + Nat.log2 b + 2) =
            2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hp]; exact Nat.mul_lt_mul'' h1 h2
      have hlt : Nat.log2 (a * b) < Nat.log2 a + Nat.log2 b + 2 :=
        (Nat.log2_lt (Nat.mul_ne_zero ha hb)).mpr hmul
      omega

/-- Power bound for `Nat.log2`: `Nat.log2 (a ^ k) ≤ k * (Nat.log2 a + 1)`. -/
theorem log2_pow_le_mul (a : ℕ) : ∀ k : ℕ, Nat.log2 (a ^ k) ≤ k * (Nat.log2 a + 1) := by
  intro k
  induction k with
  | zero => simp only [Nat.pow_zero, Nat.zero_mul, log2_one, Nat.le_refl]
  | succ k ih =>
    rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul]
    exact Nat.le_trans (log2_mul_le_sum (a ^ k) a) (Nat.add_le_add_right (Nat.add_le_add_right ih _) 1)

/-- Logarithmic bound for `p.eval n`. -/
theorem log2_polyEval_le (p : PolyBound) (n : ℕ) :
    Nat.log2 (p.eval n) ≤ p.k * (n + 2) + Nat.log2 p.c + 1 := by
  have h1 := log2_mul_le_sum p.c ((n + 1) ^ p.k)
  have h2 := log2_pow_le_mul (n + 1) p.k
  have h3 : Nat.log2 (n + 1) ≤ n + 1 := Nat.log2_le_self _
  have h4 : p.k * (Nat.log2 (n + 1) + 1) ≤ p.k * (n + 2) := Nat.mul_le_mul_left _ (by omega)
  simp only [PolyBound.eval]; omega

/-- Composing a program producing `.nat k` (`k ≤ n`) with `polyEvalProg p`. -/
theorem evalProg_polyEval_comp {O : Word → Option Bool} {P : LutzProg} {v : LutzVal}
    {b1 r1 k n : ℕ} (p : PolyBound) (hk : k ≤ n)
    (h1 : evalProg O b1 P v = some (.done (.nat k), r1)) :
    ∃ r, evalProg O (b1 + (p.k + 2) ^ 2 * (n + 12) + 8 * (Nat.log2 p.c + 4) + 12)
      (.comp P (polyEvalProg p)) v = some (.done (.nat (p.eval k)), r) := by
  obtain ⟨r2, h2⟩ := eval_polyEvalProg O p k
  obtain ⟨r3, h3⟩ := evalProg_comp_spec h1 h2
  have hlog : Nat.log2 (k + 1) ≤ n + 1 := (Nat.log2_le_self _).trans (by omega)
  have hm : (p.k + 2) ^ 2 * (Nat.log2 (k + 1) + 10) ≤ (p.k + 2) ^ 2 * (n + 12) :=
    Nat.mul_le_mul_left _ (by omega)
  exact ⟨_, evalProg_mono (g₂ := b1 + (p.k + 2) ^ 2 * (n + 12) + 8 * (Nat.log2 p.c + 4) + 12)
    (by omega) h3⟩

/-- Direct elementary bound: for any `c k : ℕ`, `c * (m + 1) ^ k ≤ 2 ^ m` for all large `m`. -/
theorem exists_poly_le_two_pow (p : PolyBound) : ∃ m₀ : ℕ, ∀ m ≥ m₀, p.eval m ≤ 2 ^ m := by
  set C := p.c * (p.k + 2) ^ p.k
  refine ⟨(p.k + 2) * (C + 4), fun m hm => ?_⟩
  set t := m / (p.k + 2)
  have ht_ge : C + 4 ≤ t :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by rw [Nat.mul_comm]; exact hm)
  have hm_le : m + 1 ≤ (p.k + 2) * (t + 1) := by
    have hdiv : (p.k + 2) * t + m % (p.k + 2) = m := Nat.div_add_mod m (p.k + 2)
    have hmod : m % (p.k + 2) + 1 ≤ p.k + 2 := Nat.mod_lt m (Nat.succ_pos _)
    rw [Nat.mul_add, Nat.mul_one, ← hdiv, Nat.add_assoc]
    exact Nat.add_le_add_left hmod _
  have ht_pow : t + 1 ≤ 2 ^ t := by
    induction t with
    | zero => exact Nat.le_refl 1
    | succ u ih =>
      rw [Nat.pow_succ]
      have h1 : 1 ≤ 2 ^ u := Nat.one_le_two_pow
      omega
  have hm_pow : (m + 1) ^ p.k ≤ (p.k + 2) ^ p.k * 2 ^ (p.k * t) := by
    have h1 : (m + 1) ^ p.k ≤ ((p.k + 2) * (t + 1)) ^ p.k := Nat.pow_le_pow_left hm_le p.k
    rw [Nat.mul_pow] at h1
    have h2 : (t + 1) ^ p.k ≤ 2 ^ (p.k * t) := by
      rw [Nat.mul_comm p.k t, Nat.pow_mul]
      exact Nat.pow_le_pow_left ht_pow p.k
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ h2)
  have hexp : C + p.k * t ≤ m := by
    have hdiv : (p.k + 2) * t ≤ m := Nat.mul_div_le m (p.k + 2)
    have ht2 : 2 * (C + 4) ≤ 2 * t := Nat.mul_le_mul_left 2 ht_ge
    rw [Nat.add_mul] at hdiv
    omega
  have hstep1 : p.eval m ≤ C * 2 ^ (p.k * t) := by
    change p.c * (m + 1) ^ p.k ≤ p.c * (p.k + 2) ^ p.k * 2 ^ (p.k * t)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hm_pow
  have hstep2 : C * 2 ^ (p.k * t) ≤ 2 ^ (C + p.k * t) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self)
  exact Nat.le_trans hstep1 (Nat.le_trans hstep2 (Nat.pow_le_pow_right (by omega) hexp))

/-- Every polynomial in `Nat.log2 (i + 1)` is eventually dominated by `i`. -/
theorem exists_poly_log2_le_self (p : PolyBound) :
    ∃ i₀ : ℕ, ∀ i ≥ i₀, p.eval (Nat.log2 (i + 1)) ≤ i := by
  obtain ⟨m₀, hm₀⟩ := exists_poly_le_two_pow (p.add (PolyBound.const 2))
  refine ⟨2 ^ (m₀ + 1), fun i hi => ?_⟩
  have hlog_ge : m₀ + 1 ≤ Nat.log2 (i + 1) :=
    (Nat.le_log2 (by omega)).mpr (by omega)
  have hle := hm₀ (Nat.log2 (i + 1)) (by omega)
  have hadd := p.le_add (PolyBound.const 2) (Nat.log2 (i + 1))
  have hc2 := poly_const_eval 2 (Nat.log2 (i + 1))
  have hpow : 2 ^ Nat.log2 (i + 1) ≤ i + 1 := Nat.log2_self_le (by omega)
  omega

/-- Length-lexicographic index bounds characterizing length-`m` binary words. -/
theorem length_natToWord_eq_iff (i m : ℕ) :
    (natToWord i).length = m ↔ 2 ^ m - 1 ≤ i ∧ i < 2 ^ (m + 1) - 1 := by
  constructor
  · intro h
    have h1 := two_pow_sub_one_le_wordToNat (natToWord i)
    have h2 := wordToNat_succ_lt_two_pow_succ (natToWord i)
    rw [wordToNat_natToWord, h] at h1 h2
    have hp : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    omega
  · rintro ⟨hlo, hhi⟩
    set k := (natToWord i).length
    have h1 : 2 ^ k - 1 ≤ i := by
      have := two_pow_sub_one_le_wordToNat (natToWord i); rwa [wordToNat_natToWord] at this
    have h2 : i + 1 < 2 ^ (k + 1) := by
      have := wordToNat_succ_lt_two_pow_succ (natToWord i); rwa [wordToNat_natToWord] at this
    have hpm : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hpk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hp : 2 ^ (k + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have hp : 2 ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega

/-- Every `Nodup` list whose elements all belong to `l₂` has length at most `l₂.length`. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
  intro l₁
  induction l₁ with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a as ih =>
    intro l₂ hnd hsub
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ as, x ∈ l₂.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun h : x = a => hnd.1 (h ▸ hx))).mpr
        (hsub x (List.mem_cons_of_mem _ hx))
    have ih' := ih hnd.2 hsub'
    have hlen : (l₂.erase a).length + 1 = l₂.length := by
      have := List.length_erase_of_mem ha
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]; omega

/-! ## Section 2: Universal Contextual Oracle Simulator `simWithOracleProg` -/

/-- One step of the contextual table-building simulator: given state
`.pair (.list tbl) (.pair ctx (.pair (.nat code) (.pair av (.nat bud))))`, invokes `.simTable`,
and when paused on `.pair (.nat 2) (.word q)`, evaluates `Q` on `.pair ctx (.word q)` and
prepends `.pair (.word q) ans` to `tbl`. -/
def simWithOracleStep (Q : LutzProg) : LutzProg :=
  let getTbl : LutzProg := .prim .fst
  let getRest : LutzProg := .prim .snd
  let getCtx : LutzProg := .comp getRest (.prim .fst)
  let getTail : LutzProg := .comp getRest (.prim .snd)
  let getCode : LutzProg := .comp getTail (.prim .fst)
  let getAvBud : LutzProg := .comp getTail (.prim .snd)
  let runSim : LutzProg := .comp (.mkPair getCode (.mkPair getTbl getAvBud)) .simTable
  let isNeed : LutzProg := .comp (.mkPair (.comp runSim (.prim .fst)) (.constVal (.nat 2))) (.prim .natEq)
  let getQ : LutzProg := .comp runSim (.prim .snd)
  let getAns : LutzProg := .comp (.mkPair getCtx getQ) Q
  let newTbl : LutzProg := .comp (.mkPair (.mkPair getQ getAns) getTbl) (.prim .listCons)
  .ite isNeed (.mkPair newTbl getRest) .id

/-- Universal contextual oracle simulator: given `Q` computing `.pair ctx (.word q) ↦ .bool (A q)`
and input `.pair ctx (.pair (.nat code) (.pair av (.nat bud)))`, simulates
`evalProg (totalOracle A) bud (decodeProg code) av` via `.simTable` and returns
`.pair (.nat 1) out` on completion or `.pair (.nat 0) .nil` on exhaustion. -/
def simWithOracleProg (Q : LutzProg) : LutzProg :=
  let init : LutzProg := .mkPair (.constVal (.list [])) .id
  let getBud : LutzProg := .comp (.prim .snd) (.comp (.prim .snd) (.comp (.prim .snd) (.prim .snd)))
  let loopCnt : LutzProg := .comp (.mkPair getBud (.constVal (.nat 1))) (.prim .natAdd)
  let loop : LutzProg := .iter loopCnt (simWithOracleStep Q)
  let getTbl : LutzProg := .prim .fst
  let getTail : LutzProg := .comp (.prim .snd) (.prim .snd)
  let getCode : LutzProg := .comp getTail (.prim .fst)
  let getAvBud : LutzProg := .comp getTail (.prim .snd)
  let finalSim : LutzProg := .comp (.mkPair getCode (.mkPair getTbl getAvBud)) .simTable
  .comp init (.comp loop finalSim)

/-- Syntactic oracle-freeness preservation for `simWithOracleStep`. -/
theorem isOracleFree_simWithOracleStep {Q : LutzProg} (hQ : isOracleFree Q = true) :
    isOracleFree (simWithOracleStep Q) = true := by
  simp [simWithOracleStep, isOracleFree, hQ]

/-- Syntactic oracle-freeness preservation for `simWithOracleProg`. -/
theorem isOracleFree_simWithOracleProg {Q : LutzProg} (hQ : isOracleFree Q = true) :
    isOracleFree (simWithOracleProg Q) = true := by
  simp [simWithOracleProg, isOracleFree, isOracleFree_simWithOracleStep hQ]

/-- Pure functional trace of the table built by `k` steps of `simWithOracleStep`. -/
def simBuildTbl (A : Oracle) (P : LutzProg) (av : LutzVal) (bud : ℕ) : ℕ → List LutzVal
  | 0 => []
  | k + 1 =>
    let tbl := simBuildTbl A P av bud k
    match evalProg (lookupTable tbl) bud P av with
    | some (.need q, _) => .pair (.word q) (.bool (A q)) :: tbl
    | _ => tbl

private def simTblQueries : List LutzVal → List Word
  | [] => []
  | .pair (.word q) (.bool _) :: rest => q :: simTblQueries rest
  | _ :: rest => simTblQueries rest

private theorem simBuildTbl_invariants (A : Oracle) (P : LutzProg) (av : LutzVal) (bud : ℕ) :
    ∀ k : ℕ,
      (∀ q b, lookupTable (simBuildTbl A P av bud k) q = some b → A q = b) ∧
      (simTblQueries (simBuildTbl A P av bud k)).Nodup ∧
      (∀ q ∈ simTblQueries (simBuildTbl A P av bud k), q ∈ queriesProg (totalOracle A) bud P av) ∧
      (∀ q, q ∈ simTblQueries (simBuildTbl A P av bud k) ↔
        lookupTable (simBuildTbl A P av bud k) q ≠ none) ∧
      valSize.valSizeList (simBuildTbl A P av bud k) ≤ k * (valSize av + bud + 6) + 1 := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ _ h => by simp [simBuildTbl, lookupTable] at h, List.nodup_nil,
      fun _ h => by simp [simBuildTbl, simTblQueries] at h,
      fun _ => by simp [simBuildTbl, simTblQueries, lookupTable], by simp [simBuildTbl, valSize.valSizeList]⟩
  | succ k ih =>
    rcases ih with ⟨hsound, hnd, hsub, hmem, hsz⟩
    have hmul_le : k * (valSize av + bud + 6) ≤ (k + 1) * (valSize av + bud + 6) :=
      Nat.mul_le_mul_right _ (Nat.le_succ k)
    dsimp only [simBuildTbl]
    cases he : evalProg (lookupTable (simBuildTbl A P av bud k)) bud P av with
    | none => exact ⟨hsound, hnd, hsub, hmem, by dsimp only; omega⟩
    | some p =>
      rcases p with ⟨res, r⟩
      cases res with
      | done _ => exact ⟨hsound, hnd, hsub, hmem, by dsimp only; omega⟩
      | need q =>
        obtain ⟨hnone, hqmem⟩ := evalProg_need_mem_queriesProg hsound bud P av q r he
        have hq_not_in : q ∉ simTblQueries (simBuildTbl A P av bud k) := fun hm => (hmem q).mp hm hnone
        have hq_lt : q.length < valSize av + bud := queriesProg_mem_length_lt _ _ _ _ hqmem
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro q' b' hlk
          simp only [lookupTable] at hlk
          by_cases hqq : q == q'
          · simp only [hqq, ↓reduceIte, Option.some.injEq] at hlk
            have hqe : q = q' := beq_iff_eq.mp hqq
            rw [← hqe, ← hlk]
          · simp only [hqq, Bool.false_eq_true, ↓reduceIte] at hlk
            exact hsound q' b' hlk
        · exact List.nodup_cons.mpr ⟨hq_not_in, hnd⟩
        · intro q' hq'
          rcases List.mem_cons.mp hq' with rfl | hrest
          · exact hqmem
          · exact hsub q' hrest
        · intro q'
          simp only [simTblQueries, List.mem_cons, lookupTable]
          by_cases hqq : q == q'
          · have hqe : q = q' := beq_iff_eq.mp hqq
            simp [hqe]
          · have hqne : q' ≠ q := fun h => hqq (beq_iff_eq.mpr h.symm)
            simp [hqq, hqne, hmem q']
        · simp only [valSize.valSizeList, valSize]
          rw [Nat.add_mul, Nat.one_mul]
          omega

private theorem simBuildTbl_fixed_of_not_need (A : Oracle) (P : LutzProg) (av : LutzVal) (bud : ℕ)
    {k : ℕ} (h : ∀ q r, evalProg (lookupTable (simBuildTbl A P av bud k)) bud P av ≠ some (.need q, r)) :
    ∀ m ≥ k, simBuildTbl A P av bud m = simBuildTbl A P av bud k := by
  intro m hm
  induction m with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; rfl
  | succ m ih =>
    by_cases hkm : k = m + 1
    · rw [hkm]
    · have hle : k ≤ m := by omega
      have heq := ih hle
      dsimp only [simBuildTbl]
      rw [heq]
      cases he : evalProg (lookupTable (simBuildTbl A P av bud k)) bud P av with
      | none => rfl
      | some p =>
        rcases p with ⟨res, r⟩
        cases res with
        | done _ => rfl
        | need q => exact absurd he (h q r)

/-- After `bud + 1` steps, `simBuildTbl` never pauses on `.need`, and its `.simTable` outcome
agrees exactly with `evalProg (totalOracle A) bud P av`. -/
theorem simBuildTbl_terminates (A : Oracle) (P : LutzProg) (av : LutzVal) (bud : ℕ) :
    (match evalProg (lookupTable (simBuildTbl A P av bud (bud + 1))) bud P av with
      | none => LutzVal.pair (.nat 0) .nil
      | some (.done out, _) => .pair (.nat 1) out
      | some (.need q, _) => .pair (.nat 2) (.word q)) =
    (match evalProg (totalOracle A) bud P av with
      | none => LutzVal.pair (.nat 0) .nil
      | some (.done out, _) => .pair (.nat 1) out
      | some (.need q, _) => .pair (.nat 2) (.word q)) := by
  have hno_need : ∀ q r,
      evalProg (lookupTable (simBuildTbl A P av bud (bud + 1))) bud P av ≠ some (.need q, r) := by
    intro q r hneed
    -- Every step `j ≤ bud` must have paused on `.need`, so `simTblQueries` has length `bud + 1`.
    have hlen_step : ∀ j ≤ bud + 1, (simTblQueries (simBuildTbl A P av bud j)).length = j := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        have hprev_need : ∃ q' r',
            evalProg (lookupTable (simBuildTbl A P av bud j)) bud P av = some (.need q', r') := by
          by_contra hnot
          have hforall : ∀ q' r',
              evalProg (lookupTable (simBuildTbl A P av bud j)) bud P av ≠ some (.need q', r') :=
            fun q' r' he => hnot ⟨q', r', he⟩
          have hfix := simBuildTbl_fixed_of_not_need A P av bud hforall (bud + 1) (by omega)
          rw [hfix] at hneed
          exact hforall q r hneed
        rcases hprev_need with ⟨q', r', hq'⟩
        simp only [simBuildTbl, hq', simTblQueries, List.length_cons, ih (by omega)]
    have hinv := simBuildTbl_invariants A P av bud (bud + 1)
    have hnd := hinv.2.1
    have hsub := hinv.2.2.1
    have hle := nodup_length_le_of_subset hnd hsub
    have hqle := queriesProg_length_le (totalOracle A) bud P av
    have hlen := hlen_step (bud + 1) (le_refl _)
    omega
  have hsound := (simBuildTbl_invariants A P av bud (bud + 1)).1
  cases hA : evalProg (totalOracle A) bud P av with
  | none =>
    cases hT : evalProg (lookupTable (simBuildTbl A P av bud (bud + 1))) bud P av with
    | none => rfl
    | some p =>
      rcases p with ⟨res, r⟩
      cases res with
      | need q => exact absurd hT (hno_need q r)
      | done out =>
        have h := evalProg_table_sound hsound hT
        rw [hA] at h; cases h
  | some pA =>
    rcases pA with ⟨resA, rA⟩
    cases resA with
    | need q => exact absurd hA (evalProg_total_no_need A bud P av q rA)
    | done out =>
      have hne := evalProg_partial_ne_none hsound bud P av out rA hA
      cases hT : evalProg (lookupTable (simBuildTbl A P av bud (bud + 1))) bud P av with
      | none => exact absurd hT hne
      | some pT =>
        rcases pT with ⟨resT, rT⟩
        cases resT with
        | need q => exact absurd hT (hno_need q rT)
        | done outT =>
          have h := evalProg_table_sound hsound hT
          rw [hA] at h
          simp only [Option.some.injEq, Prod.mk.injEq, EvalRes.done.injEq] at h
          rw [h.1]

private theorem eval_simWithOracleStep {O_host : Word → Option Bool} {A : Oracle} {Q : LutzProg}
    {ctx av : LutzVal} {code bud BQ j : ℕ} (hj : j ≤ bud)
    (hQ : ∀ q : Word, q.length < valSize av + bud →
      ∃ r, evalProg O_host BQ Q (.pair ctx (.word q)) = some (.done (.bool (A q)), r)) :
    let P := decodeProg code
    let inp := LutzVal.pair ctx (.pair (.nat code) (.pair av (.nat bud)))
    let S := valSize ctx + valSize (.nat code) + valSize av + valSize (.nat bud) +
      (bud + 1) * (valSize av + bud + 6)
    ∃ r, evalProg O_host (BQ + 12 * bud + 100 * S + 200) (simWithOracleStep Q)
      (.pair (.list (simBuildTbl A P av bud j)) inp) =
      some (.done (.pair (.list (simBuildTbl A P av bud (j + 1))) inp), r) := by
  dsimp only
  set P := decodeProg code
  set inp := LutzVal.pair ctx (.pair (.nat code) (.pair av (.nat bud)))
  set S := valSize ctx + valSize (.nat code) + valSize av + valSize (.nat bud) +
    (bud + 1) * (valSize av + bud + 6)
  set stepBud := BQ + 12 * bud + 100 * S + 200
  set tbl := simBuildTbl A P av bud j
  set st := LutzVal.pair (.list tbl) inp
  have hinv := simBuildTbl_invariants A P av bud j
  have hvs_tbl : valSize.valSizeList tbl ≤ S + 1 := by
    have := hinv.2.2.2.2
    have hm : j * (valSize av + bud + 6) ≤ (bud + 1) * (valSize av + bud + 6) :=
      Nat.mul_le_mul_right _ (by omega)
    dsimp only [tbl, S]; omega
  have hvs_inp : valSize inp ≤ S + 3 := by dsimp only [inp, S]; simp only [valSize]; omega
  have hvs_code : Nat.log2 code + 1 ≤ S := by
    have : valSize (.nat code) ≤ S := by dsimp only [S]; omega
    simpa only [valSize] using this
  have hvs_bud : Nat.log2 bud + 1 ≤ S := by
    have : valSize (.nat bud) ≤ S := by dsimp only [S]; omega
    simpa only [valSize] using this
  have hvs_ctx : valSize ctx ≤ S := by dsimp only [S]; omega
  have hvs_av : valSize av ≤ S := by dsimp only [S]; omega
  obtain ⟨rtbl_op, htbl_op⟩ : ∃ r, evalProg O_host (S + 4) (.prim .fst) st = some (.done (.list tbl), r) :=
    ⟨_, evalProg_mono (g₂ := S + 4) (by simp only [valSize]; omega) (ep_fst O_host (.list tbl) inp)⟩
  obtain ⟨rrest_op, hrest_op⟩ : ∃ r, evalProg O_host (S + 4) (.prim .snd) st = some (.done inp, r) :=
    ⟨_, evalProg_mono (g₂ := S + 4) (by omega) (ep_snd O_host (.list tbl) inp)⟩
  obtain ⟨rc, hctx0⟩ := evalProg_comp_spec hrest_op (ep_fst O_host ctx (.pair (.nat code) (.pair av (.nat bud))))
  obtain ⟨rctx, hctx⟩ : ∃ r, evalProg O_host (2 * S + 8) (.comp (.prim .snd) (.prim .fst)) st =
      some (.done ctx, r) :=
    ⟨_, evalProg_mono (g₂ := 2 * S + 8) (by omega) hctx0⟩
  obtain ⟨rt, htail0⟩ := evalProg_comp_spec hrest_op (ep_snd O_host ctx (.pair (.nat code) (.pair av (.nat bud))))
  obtain ⟨rcd, hcode0⟩ := evalProg_comp_spec htail0 (ep_fst O_host (.nat code) (.pair av (.nat bud)))
  obtain ⟨rab, havb0⟩ := evalProg_comp_spec htail0 (ep_snd O_host (.nat code) (.pair av (.nat bud)))
  obtain ⟨rm1, hm1⟩ := evalProg_mkPair_spec htbl_op havb0
  obtain ⟨rm2, hm2⟩ := evalProg_mkPair_spec hcode0 hm1
  obtain ⟨rsim0, hsim1⟩ := evalProg_comp_spec hm2 (evalProg_simTable_spec O_host code tbl av bud)
  set simRes : LutzVal :=
    match evalProg (lookupTable tbl) bud P av with
    | none => .pair (.nat 0) .nil
    | some (.done out, _) => .pair (.nat 1) out
    | some (.need q, _) => .pair (.nat 2) (.word q)
  change evalProg O_host _ _ st = some (.done simRes, rsim0) at hsim1
  obtain ⟨rsim, hsim⟩ : ∃ r, evalProg O_host (bud + 20 * S + 40)
      (.comp (.mkPair (.comp (.comp (.prim .snd) (.prim .snd)) (.prim .fst))
        (.mkPair (.prim .fst) (.comp (.comp (.prim .snd) (.prim .snd)) (.prim .snd)))) .simTable)
      st = some (.done simRes, r) :=
    ⟨_, evalProg_mono (g₂ := bud + 20 * S + 40) (by simp only [valSize]; omega) hsim1⟩
  have h2c := ep_constNat O_host 2 st
  let getTblP : LutzProg := .prim .fst
  let getRestP : LutzProg := .prim .snd
  let getCtxP : LutzProg := .comp getRestP (.prim .fst)
  let getTailP : LutzProg := .comp getRestP (.prim .snd)
  let getCodeP : LutzProg := .comp getTailP (.prim .fst)
  let getAvBudP : LutzProg := .comp getTailP (.prim .snd)
  let runSimP : LutzProg := .comp (.mkPair getCodeP (.mkPair getTblP getAvBudP)) .simTable
  let getQP : LutzProg := .comp runSimP (.prim .snd)
  let getAnsP : LutzProg := .comp (.mkPair getCtxP getQP) Q
  let newTblP : LutzProg := .comp (.mkPair (.mkPair getQP getAnsP) getTblP) (.prim .listCons)
  let thenP : LutzProg := .mkPair newTblP getRestP
  cases he : evalProg (lookupTable tbl) bud P av with
  | none =>
    have hsr : simRes = .pair (.nat 0) .nil := by simp only [simRes, he]
    have hfn : simBuildTbl A P av bud (j + 1) = tbl := by simp only [simBuildTbl, tbl, he]
    have hsim_p := hsim; rw [hsr] at hsim_p
    obtain ⟨rtag, htag⟩ := evalProg_comp_spec hsim_p (ep_fst O_host (.nat 0) .nil)
    obtain ⟨ris, his⟩ := evalProg_mkPair_comp_spec htag h2c (ep_natEq O_host 0 2)
    have h0ne2 : decide (0 = 2) = false := rfl
    rw [h0ne2] at his
    obtain ⟨ri, hi⟩ := evalProg_ite_false_spec (T := thenP) his (evalProg_id_spec O_host st)
    have hi' := evalProg_mono (g₂ := stepBud) (by
      dsimp only [stepBud]; simp only [valSize, log2_two, log2_zero]; omega) hi
    exact ⟨_, by rw [hfn]; exact hi'⟩
  | some p =>
    rcases p with ⟨res, r⟩
    cases res with
    | done out =>
      have hsr : simRes = .pair (.nat 1) out := by simp only [simRes, he]
      have hfn : simBuildTbl A P av bud (j + 1) = tbl := by simp only [simBuildTbl, tbl, he]
      have hsim_p := hsim; rw [hsr] at hsim_p
      obtain ⟨rtag, htag⟩ := evalProg_comp_spec hsim_p (ep_fst O_host (.nat 1) out)
      obtain ⟨ris, his⟩ := evalProg_mkPair_comp_spec htag h2c (ep_natEq O_host 1 2)
      have h1ne2 : decide (1 = 2) = false := rfl
      rw [h1ne2] at his
      obtain ⟨ri, hi⟩ := evalProg_ite_false_spec (T := thenP) his (evalProg_id_spec O_host st)
      have hi' := evalProg_mono (g₂ := stepBud) (by
        dsimp only [stepBud]; simp only [valSize, log2_two, log2_one]; omega) hi
      exact ⟨_, by rw [hfn]; exact hi'⟩
    | need q =>
      have hsr : simRes = .pair (.nat 2) (.word q) := by simp only [simRes, he]
      have hfn : simBuildTbl A P av bud (j + 1) = .pair (.word q) (.bool (A q)) :: tbl := by
        simp only [simBuildTbl, tbl, he]
      have hsim_p := hsim; rw [hsr] at hsim_p
      obtain ⟨rtag, htag⟩ := evalProg_comp_spec hsim_p (ep_fst O_host (.nat 2) (.word q))
      obtain ⟨ris, his⟩ := evalProg_mkPair_comp_spec htag h2c (ep_natEq O_host 2 2)
      have h2eq2 : decide (2 = 2) = true := rfl
      rw [h2eq2] at his
      have hsim_q := hsim; rw [hsr] at hsim_q
      obtain ⟨rq, hq⟩ := evalProg_comp_spec hsim_q (ep_snd O_host (.nat 2) (.word q))
      have hqlt : q.length < valSize av + bud :=
        queriesProg_mem_length_lt _ _ _ _ (evalProg_need_mem_queriesProg hinv.1 bud P av q r he).2
      obtain ⟨rmcq, hmcq⟩ := evalProg_mkPair_spec hctx hq
      obtain ⟨rans0, hans0⟩ := hQ q hqlt
      obtain ⟨rans, hans⟩ := evalProg_comp_spec hmcq hans0
      obtain ⟨rent, hent⟩ := evalProg_mkPair_spec hq hans
      obtain ⟨rnt, hnt⟩ := evalProg_mkPair_comp_spec hent htbl_op
        (ep_listCons O_host (.pair (.word q) (.bool (A q))) tbl)
      obtain ⟨rnew, hnew⟩ := evalProg_mkPair_spec hnt hrest_op
      obtain ⟨ri, hi⟩ := evalProg_ite_true_spec (F := .id) his hnew
      have hi' := evalProg_mono (g₂ := stepBud) (by
        dsimp only [stepBud]; simp only [valSize, valSize.valSizeList, log2_two]; omega) hi
      exact ⟨_, by rw [hfn]; exact hi'⟩

/-- Exact evaluation specification for `simWithOracleProg Q`. -/
theorem eval_simWithOracleProg {O_host : Word → Option Bool} {A : Oracle} {Q : LutzProg}
    {ctx av : LutzVal} {code bud BQ : ℕ}
    (hQ : ∀ q : Word, q.length < valSize av + bud →
      ∃ r, evalProg O_host BQ Q (.pair ctx (.word q)) = some (.done (.bool (A q)), r)) :
    let P := decodeProg code
    let S := valSize ctx + valSize (.nat code) + valSize av + valSize (.nat bud) +
      (bud + 1) * (valSize av + bud + 6)
    ∃ r, evalProg O_host ((bud + 2) * (BQ + 12 * bud + 100 * S + 240) + 80)
      (simWithOracleProg Q) (.pair ctx (.pair (.nat code) (.pair av (.nat bud)))) =
      some (.done (match evalProg (totalOracle A) bud P av with
        | none => .pair (.nat 0) .nil
        | some (.done out, _) => .pair (.nat 1) out
        | some (.need q, _) => .pair (.nat 2) (.word q)), r) := by
  dsimp only
  set P := decodeProg code
  set inp := LutzVal.pair ctx (.pair (.nat code) (.pair av (.nat bud)))
  set S := valSize ctx + valSize (.nat code) + valSize av + valSize (.nat bud) +
    (bud + 1) * (valSize av + bud + 6)
  set stepBud := BQ + 12 * bud + 100 * S + 200
  let f : ℕ → LutzVal := fun j => .pair (.list (simBuildTbl A P av bud j)) inp
  have hiter_aux := evalIter_step_chain (f := f) (B := stepBud) (m₀ := bud + 1)
    (fun k hk => eval_simWithOracleStep (A := A) (Q := Q) (ctx := ctx) (av := av)
      (code := code) (bud := bud) (BQ := BQ) (j := k) (by omega) hQ)
  obtain ⟨rinit, hinit⟩ := evalProg_mkPair_spec
    (evalProg_constVal_spec O_host (.list []) inp) (evalProg_id_spec O_host inp)
  have hf0 : f 0 = .pair (.list []) inp := rfl
  have hs1 := ep_snd O_host (.list []) inp
  have h1c := ep_constNat O_host 1 (f 0)
  have hs_d := ep_snd O_host av (.nat bud)
  have hs_c := ep_snd O_host (.nat code) (.pair av (.nat bud))
  obtain ⟨rcd1, hcd1⟩ := evalProg_comp_spec hs_c hs_d
  obtain ⟨rb1, hb1⟩ := evalProg_comp_spec (ep_snd O_host ctx (.pair (.nat code) (.pair av (.nat bud)))) hcd1
  obtain ⟨ra1, ha1⟩ := evalProg_comp_spec hs1 hb1
  obtain ⟨rcntR, hcntR⟩ := evalProg_mkPair_comp_spec ha1 h1c (ep_natAdd O_host bud 1)
  obtain ⟨rit, hit⟩ := hiter_aux (bud + 1) (le_refl _) 0 (by omega)
  rw [Nat.zero_add] at hit
  obtain ⟨rloop, hloop⟩ := evalProg_iter_spec hcntR hit
  set tblF := simBuildTbl A P av bud (bud + 1)
  have htblF_sz : valSize.valSizeList tblF ≤ S + 1 := by
    have hinv := (simBuildTbl_invariants A P av bud (bud + 1)).2.2.2.2
    dsimp only [tblF, S]; omega
  have hvs_inp : valSize inp ≤ S + 3 := by dsimp only [inp, S]; simp only [valSize]; omega
  have hvs_code : Nat.log2 code + 1 ≤ S := by
    have : valSize (.nat code) ≤ S := by dsimp only [S]; omega
    simpa only [valSize] using this
  have hvs_bud : Nat.log2 bud + 1 ≤ S := by
    have : valSize (.nat bud) ≤ S := by dsimp only [S]; omega
    simpa only [valSize] using this
  have hvs_ctx : valSize ctx ≤ S := by dsimp only [S]; omega
  have hvs_av : valSize av ≤ S := by dsimp only [S]; omega
  obtain ⟨rftbl, hftbl⟩ : ∃ r, evalProg O_host (S + 4) (.prim .fst) (f (bud + 1)) =
      some (.done (.list tblF), r) :=
    ⟨_, evalProg_mono (g₂ := S + 4) (by simp only [valSize]; omega) (ep_fst O_host (.list tblF) inp)⟩
  obtain ⟨rfsnd, hfsnd⟩ : ∃ r, evalProg O_host (S + 4) (.prim .snd) (f (bud + 1)) =
      some (.done inp, r) :=
    ⟨_, evalProg_mono (g₂ := S + 4) (by omega) (ep_snd O_host (.list tblF) inp)⟩
  obtain ⟨rft, hft⟩ := evalProg_comp_spec hfsnd (ep_snd O_host ctx (.pair (.nat code) (.pair av (.nat bud))))
  obtain ⟨rfcd, hfcd⟩ := evalProg_comp_spec hft (ep_fst O_host (.nat code) (.pair av (.nat bud)))
  obtain ⟨rfab, hfab⟩ := evalProg_comp_spec hft (ep_snd O_host (.nat code) (.pair av (.nat bud)))
  obtain ⟨rfm1, hfm1⟩ := evalProg_mkPair_spec hftbl hfab
  obtain ⟨rfm2, hfm2⟩ := evalProg_mkPair_spec hfcd hfm1
  obtain ⟨rfsim, hfsim⟩ := evalProg_comp_spec hfm2 (evalProg_simTable_spec O_host code tblF av bud)
  obtain ⟨rfsim', hfsim'⟩ : ∃ r, evalProg O_host (bud + 20 * S + 40)
      (.comp (.mkPair (.comp (.comp (.prim .snd) (.prim .snd)) (.prim .fst))
        (.mkPair (.prim .fst) (.comp (.comp (.prim .snd) (.prim .snd)) (.prim .snd)))) .simTable)
      (f (bud + 1)) =
      some (.done (match evalProg (lookupTable tblF) bud (decodeProg code) av with
        | none => .pair (.nat 0) .nil
        | some (.done out, _) => .pair (.nat 1) out
        | some (.need q, _) => .pair (.nat 2) (.word q)), r) :=
    ⟨_, evalProg_mono (g₂ := bud + 20 * S + 40) (by simp only [valSize]; omega) hfsim⟩
  obtain ⟨r1, h1⟩ := evalProg_comp_spec hloop hfsim'
  obtain ⟨rf, hf⟩ := evalProg_comp_spec hinit h1
  have hlog_bud : Nat.log2 (bud + 1) ≤ Nat.log2 bud + 1 := by
    by_cases hb0 : bud = 0
    · subst hb0; rw [log2_one, log2_zero]; exact Nat.zero_le _
    · have hlt : bud + 1 < 2 ^ (Nat.log2 bud + 2) := by
        have h1' : bud < 2 ^ (Nat.log2 bud + 1) := Nat.lt_log2_self
        rw [Nat.pow_succ, Nat.mul_comm _ 2]; omega
      have := (Nat.log2_lt (by omega)).mpr hlt; omega
  have hmul_eq : (bud + 2) * (BQ + 12 * bud + 100 * S + 240) =
      (bud + 1) * (stepBud + 1) + (bud + 1) * 39 + (BQ + 12 * bud + 100 * S + 240) := by
    dsimp only [stepBud]
    rw [Nat.add_mul (bud + 1) 1, Nat.one_mul]
    have h39 : (bud + 1) * (BQ + 12 * bud + 100 * S + 240) =
        (bud + 1) * (BQ + 12 * bud + 100 * S + 200 + 1) + (bud + 1) * 39 := by
      rw [← Nat.mul_add]
    rw [h39]
  have hf' := evalProg_mono (g₂ := (bud + 2) * (BQ + 12 * bud + 100 * S + 240) + 80) (by
    simp only [valSize, valSize.valSizeList, log2_one]
    have h40 : 40 * (bud + 1) = (bud + 1) * 39 + (bud + 1) := by
      rw [Nat.mul_comm 40, Nat.mul_succ]
    omega) hf
  rw [simBuildTbl_terminates A P av bud] at hf'
  exact ⟨_, by simpa only [simWithOracleProg, P] using hf'⟩

/-! ## Section 3: `Σ_2^P = NP^{SAT}` and the Low / Extended-Low Hierarchy Chain -/

private def s2EntryPair (e : Word) : LutzVal :=
  .pair (.word ((fstWord e).drop 1)) (.bool ((fstWord e).getD 0 false))

private def s2EntryPairVal : LutzVal → LutzVal
  | .word e => s2EntryPair e
  | _ => .pair (.word []) (.bool false)

private def s2EntryToPairProg : LutzProg :=
  .comp (.prim .snd)
    (.mkPair (.comp (.mkPair (.constVal (.nat 1)) (.prim .fstWordOp)) (.prim .wordDrop))
      (.comp (.mkPair (.prim .fstWordOp) (.constVal (.nat 0))) (.prim .wordGetBit)))

private def s2PosEntryValid (V : LutzProg) (t w : PolyBound) (e : Word) : Bool :=
  let bq := fstWord e
  let wit := sndWord e
  if 1 ≤ bq.length then
    if bq.getD 0 false then
      decide (wit.length ≤ w.eval (bq.drop 1).length) &&
      (runBool emptyOracle (t.eval (pairWord (bq.drop 1) wit).length) V (pairWord (bq.drop 1) wit)).getD false
    else true
  else false

private def s2PosEntryValidVal (V : LutzProg) (t w : PolyBound) : LutzVal → Bool
  | .word e => s2PosEntryValid V t w e
  | _ => false

private def s2PosBranchProg (V : LutzProg) (w : PolyBound) : LutzProg :=
  let e := LutzProg.prim .snd
  let bq := LutzProg.comp e (.prim .fstWordOp)
  let wit := LutzProg.comp e (.prim .sndWordOp)
  let q := LutzProg.comp (.mkPair (.constVal (.nat 1)) bq) (.prim .wordDrop)
  let qw := LutzProg.comp (.mkPair q wit) (.prim .pairWordOp)
  let okLen := LutzProg.comp (.mkPair (.comp wit (.prim .wordLen))
    (.comp (.comp q (.prim .wordLen)) (polyEvalProg w))) (.prim .natLe)
  .ite okLen (.comp qw V) (.constVal (.bool false))

private def s2PosEntryProg (V : LutzProg) (w : PolyBound) : LutzProg :=
  let e := LutzProg.prim .snd
  let bq := LutzProg.comp e (.prim .fstWordOp)
  let b := LutzProg.comp (.mkPair bq (.constVal (.nat 0))) (.prim .wordGetBit)
  .ite (.comp (.mkPair (.constVal (.nat 1)) (.comp bq (.prim .wordLen))) (.prim .natLe))
    (.ite b (s2PosBranchProg V w) (.constVal (.bool true)))
    (.constVal (.bool false))

private def s2TblSimAccepts (P : LutzProg) (tP : PolyBound) (x w : Word) (tbl : List LutzVal) : Bool :=
  let simRes : LutzVal :=
    match evalProg (lookupTable tbl) (tP.eval (pairWord x w).length) P (.word (pairWord x w)) with
    | none => .pair (.nat 0) .nil
    | some (.done out, _) => .pair (.nat 1) out
    | some (.need q, _) => .pair (.nat 2) (.word q)
  decide (simRes = .pair (.nat 1) (.bool true))

private def s2TblSimChkProg (P : LutzProg) (tP : PolyBound) : LutzProg :=
  let getX : LutzProg := .prim .fstWordOp
  let getW : LutzProg := .comp (.prim .sndWordOp) (.prim .fstWordOp)
  let getChain : LutzProg := .comp (.prim .sndWordOp) (.prim .sndWordOp)
  let getXW : LutzProg := .comp (.mkPair getX getW) (.prim .pairWordOp)
  let getList : LutzProg := .comp getChain unpackWordChainProg
  let mkTbl : LutzProg := .comp (.mkPair (.constVal .nil) getList) (listMapProg s2EntryToPairProg)
  let simRun : LutzProg := .comp
    (.mkPair (.constVal (.nat (encodeProg P)))
      (.mkPair mkTbl (.mkPair getXW (.comp (.comp getXW (.prim .wordLen)) (polyEvalProg tP)))))
    .simTable
  .comp (.mkPair simRun (.constVal (.list [.pair (.nat 1) (.bool true)]))) (.prim .listMem)

private def s2NegRefuteProg (V : LutzProg) (wS : PolyBound) : LutzProg :=
  -- Input `.word (pairWord z (pairWord e u))`: checks `e ∈ es(z)`, `1 ≤ |fstWord e|`,
  -- `(fstWord e).getD 0 false = false`, `|u| ≤ wS(|(fstWord e).drop 1|)`, `V ⟨q, u⟩ = true`.
  let getZ : LutzProg := .prim .fstWordOp
  let getU : LutzProg := .prim .sndWordOp
  let getE : LutzProg := .comp getU (.prim .fstWordOp)
  let getWit : LutzProg := .comp getU (.prim .sndWordOp)
  let getEs : LutzProg := .comp (.comp (.comp getZ (.prim .sndWordOp)) (.prim .sndWordOp)) unpackWordChainProg
  let inEs : LutzProg := .comp (.mkPair getE getEs) (.prim .listMem)
  let bq : LutzProg := .comp getE (.prim .fstWordOp)
  let hasBit : LutzProg := .comp (.mkPair (.constVal (.nat 1)) (.comp bq (.prim .wordLen))) (.prim .natLe)
  let isFalse : LutzProg := .comp (.comp (.mkPair bq (.constVal (.nat 0))) (.prim .wordGetBit)) (.prim .boolNot)
  let q : LutzProg := .comp (.mkPair (.constVal (.nat 1)) bq) (.prim .wordDrop)
  let okLen : LutzProg := .comp (.mkPair (.comp getWit (.prim .wordLen))
    (.comp (.comp q (.prim .wordLen)) (polyEvalProg wS))) (.prim .natLe)
  let runV : LutzProg := .comp (.comp (.mkPair q getWit) (.prim .pairWordOp)) V
  .ite inEs (.ite hasBit (.ite isFalse (.ite okLen runV (.constVal (.bool false)))
    (.constVal (.bool false))) (.constVal (.bool false))) (.constVal (.bool false))

private def s2MaxLenB : PolyBound := (PolyBound.linear 4).add (PolyBound.const 2)

private theorem pairWord_length_le_s2MaxLenB {a b : Word} {n : ℕ}
    (ha : a.length ≤ n) (hb : b.length ≤ n) :
    (pairWord a b).length ≤ s2MaxLenB.eval n := by
  have h1 := (PolyBound.linear 4).le_add (PolyBound.const 2) n
  have h2 := poly_lin_eval 4 n
  have h3 := poly_const_eval 2 n
  rw [pairWord_length]; dsimp only [s2MaxLenB]; omega

private def s2EntryBud (tS wS : PolyBound) : PolyBound :=
  (tS.comp s2MaxLenB).add
    ((PolyBound.const (2 * (wS.k + 2) ^ 2 + 8 * (Nat.log2 wS.c + 4) + 200)).mul (PolyBound.linear 20))

private theorem s2EntryBud_ge (tS wS : PolyBound) (n : ℕ) :
    tS.eval (s2MaxLenB.eval n) + 2 * (wS.k + 2) ^ 2 * (20 * (n + 1)) +
      8 * (Nat.log2 wS.c + 4) * (20 * (n + 1)) + 200 * (20 * (n + 1)) ≤
      (s2EntryBud tS wS).eval n := by
  have ha := (tS.comp s2MaxLenB).le_add
    ((PolyBound.const (2 * (wS.k + 2) ^ 2 + 8 * (Nat.log2 wS.c + 4) + 200)).mul (PolyBound.linear 20)) n
  have hc := tS.le_comp s2MaxLenB n
  have hm := poly_const_mul_lin_eval (2 * (wS.k + 2) ^ 2 + 8 * (Nat.log2 wS.c + 4) + 200) 20 n
  rw [mul_add_dist3] at hm
  dsimp only [s2EntryBud]; omega

private def s2SimBud (P : LutzProg) (tP wB : PolyBound) : PolyBound :=
  (tP.comp s2MaxLenB).add
    ((PolyBound.const (4 * (tP.k + 2) ^ 2 + 4 * (wB.k + 2) ^ 2 +
      8 * (Nat.log2 tP.c + 4) + 8 * (Nat.log2 wB.c + 4) +
      4 * valSize (.nat (encodeProg P)) + 600)).mul
      ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))))

private theorem s2SimBud_ge (P : LutzProg) (tP wB : PolyBound) {z n : ℕ}
    (hn : n ≤ s2MaxLenB.eval z) :
    tP.eval n +
      4 * (tP.k + 2) ^ 2 * (8 * (z + 1) ^ 3) + 4 * (wB.k + 2) ^ 2 * (8 * (z + 1) ^ 3) +
      8 * (Nat.log2 tP.c + 4) * (8 * (z + 1) ^ 3) + 8 * (Nat.log2 wB.c + 4) * (8 * (z + 1) ^ 3) +
      4 * valSize (.nat (encodeProg P)) * (8 * (z + 1) ^ 3) + 600 * (8 * (z + 1) ^ 3) ≤
      (s2SimBud P tP wB).eval z := by
  set Z := 8 * (z + 1) ^ 3
  have ha := (tP.comp s2MaxLenB).le_add
    ((PolyBound.const (4 * (tP.k + 2) ^ 2 + 4 * (wB.k + 2) ^ 2 +
      8 * (Nat.log2 tP.c + 4) + 8 * (Nat.log2 wB.c + 4) +
      4 * valSize (.nat (encodeProg P)) + 600)).mul
      ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2)))) z
  have htp := (tP.eval_mono hn).trans (tP.le_comp s2MaxLenB z)
  have hm := (PolyBound.const (4 * (tP.k + 2) ^ 2 + 4 * (wB.k + 2) ^ 2 +
    8 * (Nat.log2 tP.c + 4) + 8 * (Nat.log2 wB.c + 4) +
    4 * valSize (.nat (encodeProg P)) + 600)).eval_mul
    ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))) z
  rw [poly_const_eval, poly_mul3_lin2_eval] at hm
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul] at hm
  dsimp only [s2SimBud]
  rw [← hm] at ha
  dsimp only [Z]
  omega

private theorem unpack_chain_bud_le {cLen zLen : ℕ} (hc : cLen ≤ zLen) :
    2 * zLen + 6 + 80 * (cLen + 1) ^ 2 + 1 ≤ 90 * (zLen + 1) ^ 2 := by
  have hsq : (cLen + 1) ^ 2 ≤ (zLen + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hz1 : zLen + 1 ≤ (zLen + 1) ^ 2 := Nat.le_self_pow (by omega) _
  have hzpos : 1 ≤ (zLen + 1) ^ 2 := Nat.one_le_pow 2 (zLen + 1) (Nat.succ_pos _)
  omega

private theorem eval_s2PosEntryProg {V : LutzProg} {t w : PolyBound}
    (htot : ∀ z : Word, ∃ b : Bool, runBool emptyOracle (t.eval z.length) V z = some b)
    (n : ℕ) (e : Word) (hel : e.length ≤ n) :
    ∃ r, evalProg (totalOracle emptyOracle) ((s2EntryBud t w).eval n)
      (s2PosEntryProg V w) (.pair .nil (.word e)) =
      some (.done (.bool (s2PosEntryValid V t w e)), r) := by
  set bq := fstWord e
  set wit := sndWord e
  set q := bq.drop 1
  have hbql : bq.length ≤ n := (fstWord_length_le e).trans hel
  have hwitl : wit.length ≤ n := (sndWord_length_le e).trans hel
  have hql : q.length ≤ n := by simp only [q, List.length_drop]; omega
  have hlogbq : Nat.log2 bq.length ≤ n := (Nat.log2_le_self _).trans hbql
  have hlogwit : Nat.log2 wit.length ≤ n := (Nat.log2_le_self _).trans hwitl
  have hlogq : Nat.log2 q.length ≤ n := (Nat.log2_le_self _).trans hql
  have hent_ge := s2EntryBud_ge t w n
  let O := totalOracle emptyOracle
  have he_op := ep_snd O .nil (.word e)
  obtain ⟨rbq, hbq⟩ := evalProg_comp_spec he_op (ep_fstWordOp O e)
  obtain ⟨rwit, hwit⟩ := evalProg_comp_spec he_op (ep_sndWordOp O e)
  have h1c := ep_constNat O 1 (.pair .nil (.word e))
  have h0c := ep_constNat O 0 (.pair .nil (.word e))
  obtain ⟨rbl, hbl⟩ := evalProg_comp_spec hbq (ep_wordLen O bq)
  obtain ⟨rc1, hc1⟩ := evalProg_mkPair_comp_spec h1c hbl (ep_natLe O 1 bq.length)
  let eP := LutzProg.prim .snd
  let bqP := LutzProg.comp eP (.prim .fstWordOp)
  let bP := LutzProg.comp (.mkPair bqP (.constVal (.nat 0))) (.prim .wordGetBit)
  by_cases h1le : 1 ≤ bq.length
  · simp only [h1le, decide_true] at hc1
    have h1le' : 1 ≤ (fstWord e).length := h1le
    obtain ⟨rb, hb⟩ := evalProg_mkPair_comp_spec hbq h0c (ep_wordGetBit O bq 0)
    cases hbv : (fstWord e).getD 0 false with
    | false =>
      have hbv' : bq.getD 0 false = false := hbv
      rw [hbv'] at hb
      obtain ⟨ri2, hi2⟩ := evalProg_ite_false_spec (T := s2PosBranchProg V w) hb
        (ep_constBool O true (.pair .nil (.word e)))
      obtain ⟨ri3, hi3⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hc1 hi2
      have hi3' := evalProg_mono (g₂ := (s2EntryBud t w).eval n)
        (by dsimp only [bq] at *; simp only [valSize, log2_one, log2_zero]; omega) hi3
      have hval : s2PosEntryValid V t w e = true := by
        simp only [s2PosEntryValid, h1le', ↓reduceIte, hbv, Bool.false_eq_true]
      rw [hval]; exact ⟨_, hi3'⟩
    | true =>
      have hbv' : bq.getD 0 false = true := hbv
      rw [hbv'] at hb
      obtain ⟨rq, hq⟩ := evalProg_mkPair_comp_spec h1c hbq (ep_wordDrop O 1 bq)
      obtain ⟨rwl, hwl⟩ := evalProg_comp_spec hwit (ep_wordLen O wit)
      obtain ⟨rql, hql'⟩ := evalProg_comp_spec hq (ep_wordLen O q)
      obtain ⟨rpw, hpw⟩ := evalProg_polyEval_comp w hql hql'
      obtain ⟨rok, hok⟩ := evalProg_mkPair_comp_spec hwl hpw
        (ep_natLe O wit.length (w.eval q.length))
      have hlogw_le : Nat.log2 (w.eval q.length) ≤ (w.k + 2) ^ 2 * (20 * (n + 1)) + Nat.log2 w.c + 1 := by
        have hk1 : w.k * (q.length + 2) ≤ (w.k + 2) ^ 2 * (20 * (n + 1)) :=
          Nat.mul_le_mul (two_le_sq_succ_two w.k) (by omega)
        have hl := log2_polyEval_le w q.length
        change Nat.log2 (w.eval q.length) ≤ w.k * (q.length + 2) + Nat.log2 w.c + 1 at hl
        omega
      have hpwl : (pairWord q wit).length ≤ s2MaxLenB.eval n := pairWord_length_le_s2MaxLenB hql hwitl
      have h2w : 2 * (w.k + 2) ^ 2 * (20 * (n + 1)) =
          (w.k + 2) ^ 2 * (20 * (n + 1)) + (w.k + 2) ^ 2 * (20 * (n + 1)) := by
        rw [Nat.mul_assoc 2, ← Nat.two_mul]
      have hwk_n12 : (w.k + 2) ^ 2 * (n + 12) ≤ (w.k + 2) ^ 2 * (20 * (n + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      have hc2 : 2 * (8 * (Nat.log2 w.c + 4)) ≤ 8 * (Nat.log2 w.c + 4) * (20 * (n + 1)) := by
        rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
      by_cases hlen : wit.length ≤ w.eval q.length
      · simp only [hlen, decide_true] at hok
        obtain ⟨rqw, hqw⟩ := evalProg_mkPair_comp_spec hq hwit (ep_pairWordOp O q wit)
        obtain ⟨bv, hbv_run⟩ := htot (pairWord q wit)
        have hrun := hbv_run; unfold runBool runVal at hrun
        cases hev : evalProg O (t.eval (pairWord q wit).length) V (.word (pairWord q wit)) with
        | none => rw [hev] at hrun; cases hrun
        | some pv =>
          rcases pv with ⟨resv, rv'⟩; rw [hev] at hrun
          cases resv with
          | need _ => cases hrun
          | done valv =>
            cases valv with
            | bool bb =>
              simp only [Option.some.injEq] at hrun; subst hrun
              obtain ⟨rv, hv⟩ := evalProg_comp_spec hqw hev
              obtain ⟨ri1, hi1⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hok hv
              obtain ⟨ri2, hi2⟩ := evalProg_ite_true_spec (F := .constVal (.bool true)) hb hi1
              obtain ⟨ri3, hi3⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hc1 hi2
              have ht_le : t.eval (pairWord q wit).length ≤ t.eval (s2MaxLenB.eval n) := t.eval_mono hpwl
              have hi3' := evalProg_mono (g₂ := (s2EntryBud t w).eval n) (by
                dsimp only [q, bq, wit] at *
                rw [h2w] at hent_ge
                simp only [valSize, pairWord_length, List.length_drop, log2_one, log2_zero] at *
                omega) hi3
              have hval : s2PosEntryValid V t w e = bb := by
                simp only [s2PosEntryValid]; dsimp only [bq, wit, q] at hlen hbv_run
                simp only [h1le', ↓reduceIte, hbv, hlen, decide_true, Bool.true_and, hbv_run, Option.getD_some]
              rw [hval]; exact ⟨_, hi3'⟩
            | _ => cases hrun
      · simp only [hlen, decide_false] at hok
        let qwP := LutzProg.comp (.mkPair (.comp (.mkPair (.constVal (.nat 1)) bqP) (.prim .wordDrop))
          (.comp eP (.prim .sndWordOp))) (.prim .pairWordOp)
        obtain ⟨ri1, hi1⟩ := evalProg_ite_false_spec (T := .comp qwP V) hok
          (ep_constBool O false (.pair .nil (.word e)))
        obtain ⟨ri2, hi2⟩ := evalProg_ite_true_spec (F := .constVal (.bool true)) hb hi1
        obtain ⟨ri3, hi3⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hc1 hi2
        have hi3' := evalProg_mono (g₂ := (s2EntryBud t w).eval n) (by
          dsimp only [q, bq, wit] at *
          rw [h2w] at hent_ge
          simp only [valSize, List.length_drop, log2_one, log2_zero] at *
          omega) hi3
        have hval : s2PosEntryValid V t w e = false := by
          simp only [s2PosEntryValid]; dsimp only [bq, wit, q] at hlen
          simp only [h1le', ↓reduceIte, hbv, hlen, decide_false, Bool.false_and]
        rw [hval]; exact ⟨_, hi3'⟩
  · simp only [h1le, decide_false] at hc1
    have h1le' : ¬ 1 ≤ (fstWord e).length := h1le
    obtain ⟨ri3, hi3⟩ := evalProg_ite_false_spec (T := .ite bP (s2PosBranchProg V w) (.constVal (.bool true)))
      hc1 (ep_constBool O false (.pair .nil (.word e)))
    have hi3' := evalProg_mono (g₂ := (s2EntryBud t w).eval n)
      (by dsimp only [bq] at *; simp only [valSize, log2_one]; omega) hi3
    have hval : s2PosEntryValid V t w e = false := by
      simp only [s2PosEntryValid, h1le', ↓reduceIte]
    rw [hval]; exact ⟨_, hi3'⟩

private theorem eval_s2TblSimChkProg (P : LutzProg) (tP wB : PolyBound) (z : Word) :
    let x := fstWord z
    let w := fstWord (sndWord z)
    let es := decodeWordChain (sndWord (sndWord z))
    let tbl := (es.reverse.map s2EntryPair).reverse
    ∃ r, evalProg (totalOracle emptyOracle) (5 * (s2SimBud P tP wB).eval z.length + 200)
      (s2TblSimChkProg P tP) (.word z) = some (.done (.bool (s2TblSimAccepts P tP x w tbl)), r) := by
  dsimp only
  set x := fstWord z
  set w := fstWord (sndWord z)
  set chainW := sndWord (sndWord z)
  set es := decodeWordChain chainW
  set tbl := (es.reverse.map s2EntryPair).reverse
  have hxl : x.length ≤ z.length := fstWord_length_le z
  have hswl : (sndWord z).length ≤ z.length := sndWord_length_le z
  have hwl : w.length ≤ z.length := (fstWord_length_le (sndWord z)).trans hswl
  have hchl : chainW.length ≤ z.length := (sndWord_length_le (sndWord z)).trans hswl
  have hes_len := decodeWordChain_len_bounds chainW
  have hval_list_sz : valSize (.list (es.reverse.map LutzVal.word)) ≤ 2 * z.length + 2 :=
    (decodeWordChain_valSize_le chainW).trans (by omega)
  let O := totalOracle emptyOracle
  obtain ⟨rgetX, hgetX⟩ : ∃ r, evalProg O (z.length + 2) (.prim .fstWordOp) (.word z) =
      some (.done (.word x), r) :=
    ⟨_, evalProg_mono (g₂ := z.length + 2) (by dsimp only [x] at hxl; omega) (ep_fstWordOp O z)⟩
  obtain ⟨rgetSnd, hgetSnd⟩ : ∃ r, evalProg O (z.length + 2) (.prim .sndWordOp) (.word z) =
      some (.done (.word (sndWord z)), r) :=
    ⟨_, evalProg_mono (g₂ := z.length + 2) (by omega) (ep_sndWordOp O z)⟩
  obtain ⟨rw0, hw0⟩ := evalProg_comp_spec hgetSnd (ep_fstWordOp O (sndWord z))
  obtain ⟨rc0, hc0⟩ := evalProg_comp_spec hgetSnd (ep_sndWordOp O (sndWord z))
  obtain ⟨rgetW, hgetW⟩ : ∃ r, evalProg O (2 * z.length + 6)
      (.comp (.prim .sndWordOp) (.prim .fstWordOp)) (.word z) = some (.done (.word w), r) :=
    ⟨_, evalProg_mono (g₂ := 2 * z.length + 6) (by dsimp only [w] at hwl; omega) hw0⟩
  obtain ⟨rgetCh, hgetCh⟩ : ∃ r, evalProg O (2 * z.length + 6)
      (.comp (.prim .sndWordOp) (.prim .sndWordOp)) (.word z) = some (.done (.word chainW), r) :=
    ⟨_, evalProg_mono (g₂ := 2 * z.length + 6) (by dsimp only [chainW] at hchl; omega) hc0⟩
  obtain ⟨rgetList, hgetList⟩ : ∃ r, evalProg O (90 * (z.length + 1) ^ 2)
      (.comp (.comp (.prim .sndWordOp) (.prim .sndWordOp)) unpackWordChainProg) (.word z) =
      some (.done (.list (es.reverse.map .word)), r) := by
    obtain ⟨r2, h2⟩ := eval_unpackWordChainProg O chainW
    obtain ⟨r3, h3⟩ := evalProg_comp_spec hgetCh h2
    exact ⟨_, evalProg_mono (g₂ := 90 * (z.length + 1) ^ 2) (unpack_chain_bud_le hchl) h3⟩
  have hentryPair_spec : ∀ v ∈ es.reverse.map LutzVal.word,
      ∃ r, evalProg O (12 * z.length + 60) s2EntryToPairProg (.pair .nil v) =
        some (.done (s2EntryPairVal v), r) := by
    intro v hv; rcases List.mem_map.mp hv with ⟨e, he_rev, rfl⟩
    have hel : e.length ≤ z.length := (hes_len.2 e (List.mem_reverse.mp he_rev)).trans hchl
    have hbql : (fstWord e).length ≤ z.length := (fstWord_length_le e).trans hel
    have h1c := ep_constNat O 1 (.word e)
    have h0c := ep_constNat O 0 (.word e)
    have hfw := ep_fstWordOp O e
    obtain ⟨rq, hq⟩ := evalProg_mkPair_comp_spec h1c hfw (ep_wordDrop O 1 (fstWord e))
    obtain ⟨rb, hb⟩ := evalProg_mkPair_comp_spec hfw h0c (ep_wordGetBit O (fstWord e) 0)
    obtain ⟨rmp, hmp⟩ := evalProg_mkPair_spec hq hb
    obtain ⟨rf, hf⟩ := evalProg_comp_spec (ep_snd O .nil (.word e)) hmp
    exact ⟨_, evalProg_mono (g₂ := 12 * z.length + 60)
      (by simp only [valSize, List.length_drop, log2_one, log2_zero]; omega) hf⟩
  obtain ⟨rtbl, hmkTbl⟩ : ∃ r, evalProg O (500 * (z.length + 1) ^ 3 + 200)
      (.comp (.mkPair (.constVal .nil)
        (.comp (.comp (.prim .sndWordOp) (.prim .sndWordOp)) unpackWordChainProg))
        (listMapProg s2EntryToPairProg)) (.word z) = some (.done (.list tbl), r) := by
    obtain ⟨rm, hm⟩ := evalProg_mkPair_spec (ep_constNil O (.word z)) hgetList
    have hM : ∀ v ∈ es.reverse.map LutzVal.word, valSize (s2EntryPairVal v) ≤ z.length + 4 := by
      intro v hv; rcases List.mem_map.mp hv with ⟨e, he_rev, rfl⟩
      have hel : e.length ≤ z.length := (hes_len.2 e (List.mem_reverse.mp he_rev)).trans hchl
      have hbql : (fstWord e).length ≤ z.length := (fstWord_length_le e).trans hel
      simp only [s2EntryPairVal, s2EntryPair, valSize, List.length_drop]; omega
    obtain ⟨rmap, hmap⟩ := eval_listMapProg hentryPair_spec hM
    obtain ⟨rf, hf⟩ := evalProg_comp_spec hm hmap
    have htbl_eq : ((es.reverse.map LutzVal.word).map s2EntryPairVal).reverse = tbl := by
      simp only [tbl, List.map_map]; rfl
    rw [htbl_eq] at hf
    have hlen_le : (es.reverse.map LutzVal.word).length ≤ z.length := by
      simp only [List.length_map, List.length_reverse]; dsimp only [es]; have := hes_len.1; omega
    have hmul1 : (es.reverse.map LutzVal.word).length * (z.length + 4 + 1) ≤ (z.length + 1) ^ 2 * 5 := by
      have h := Nat.mul_le_mul (show (es.reverse.map LutzVal.word).length ≤ z.length + 1 by omega)
        (show z.length + 5 ≤ 5 * (z.length + 1) by omega)
      rw [Nat.mul_left_comm, ← Nat.pow_two, Nat.mul_comm 5] at h; exact h
    have hZ2_1 : (z.length + 1) ^ 2 ≤ (z.length + 1) ^ 3 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hZ1_2 : z.length + 1 ≤ (z.length + 1) ^ 2 := Nat.le_self_pow (by omega) _
    have hZpos : 1 ≤ (z.length + 1) ^ 3 := Nat.one_le_pow 3 (z.length + 1) (Nat.succ_pos _)
    have hmul2 : ((es.reverse.map LutzVal.word).length + 1) *
        (12 * z.length + 60 + 20 * (valSize .nil + valSize (.list (es.reverse.map LutzVal.word)) +
          (es.reverse.map LutzVal.word).length * (z.length + 4 + 1) + (z.length + 4)) + 60) ≤
        (z.length + 1) * (200 * (z.length + 1) ^ 2 + 200) :=
      Nat.mul_le_mul (by omega) (by simp only [valSize] at hval_list_sz ⊢; omega)
    have hmul3 : (z.length + 1) * (200 * (z.length + 1) ^ 2 + 200) ≤ 400 * (z.length + 1) ^ 3 := by
      rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm (z.length + 1) ((z.length + 1) ^ 2),
          ← Nat.pow_succ, show Nat.succ 2 = 3 from rfl]
      have h1 : (z.length + 1) * 200 ≤ 200 * (z.length + 1) ^ 3 := by
        rw [Nat.mul_comm (z.length + 1) 200]; exact Nat.mul_le_mul_left 200 (hZ1_2.trans hZ2_1)
      omega
    exact ⟨_, evalProg_mono (g₂ := 500 * (z.length + 1) ^ 3 + 200)
      (by simp only [valSize] at hmul2 hval_list_sz ⊢; omega) hf⟩
  set simRes : LutzVal :=
    match evalProg (lookupTable tbl) (tP.eval (pairWord x w).length) P (.word (pairWord x w)) with
    | none => .pair (.nat 0) .nil
    | some (.done out, _) => .pair (.nat 1) out
    | some (.need q, _) => .pair (.nat 2) (.word q)
  have hmax_ge : (pairWord x w).length ≤ s2MaxLenB.eval z.length := pairWord_length_le_s2MaxLenB hxl hwl
  set Z3 := (z.length + 1) ^ 3
  have hZ3_pos : 1 ≤ Z3 := Nat.one_le_pow 3 (z.length + 1) (Nat.succ_pos _)
  have hZ1_le : z.length + 1 ≤ Z3 := Nat.le_self_pow (by omega) _
  have hZ2_le : (z.length + 1) ^ 2 ≤ Z3 := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have hsimB_expand := s2SimBud_ge P tP wB hmax_ge
  obtain ⟨rxw, hxw⟩ := evalProg_mkPair_comp_spec hgetX hgetW (ep_pairWordOp O x w)
  obtain ⟨rxwl, hxwl⟩ := evalProg_comp_spec hxw (ep_wordLen O (pairWord x w))
  have hpw_le_3z : (pairWord x w).length ≤ 3 * z.length + 1 := by rw [pairWord_length]; omega
  obtain ⟨rtpc, htpc⟩ := evalProg_polyEval_comp tP hpw_le_3z hxwl
  obtain ⟨rm3, hm3⟩ := evalProg_mkPair_spec hxw htpc
  obtain ⟨rm2, hm2⟩ := evalProg_mkPair_spec hmkTbl hm3
  have hcode := ep_constNat O (encodeProg P) (.word z)
  obtain ⟨rm1, hm1⟩ := evalProg_mkPair_spec hcode hm2
  have hsim0 := evalProg_simTable_spec O (encodeProg P) tbl (.word (pairWord x w))
    (tP.eval (pairWord x w).length)
  rw [decodeProg_encodeProg] at hsim0
  obtain ⟨rsim, hsim⟩ := evalProg_comp_spec hm1 hsim0
  change evalProg O _ _ (.word z) = some (.done simRes, rsim) at hsim
  have htbl_sz : valSize (.list tbl) ≤ 6 * (z.length + 1) ^ 2 := by
    have h1 : valSize.valSizeList tbl ≤ tbl.length * (z.length + 5) + 1 := by
      simp only [tbl, valSizeList_reverse, List.length_reverse, List.length_map]
      simpa only [List.length_reverse] using
        valSizeList_map_le es.reverse s2EntryPair (z.length + 4) fun e he => by
          have hel : e.length ≤ z.length := (hes_len.2 e (List.mem_reverse.mp he)).trans hchl
          have hbql : (fstWord e).length ≤ z.length := (fstWord_length_le e).trans hel
          simp only [s2EntryPair, valSize, List.length_drop]; omega
    have htl : tbl.length ≤ z.length := by
      simp only [tbl, List.length_reverse, List.length_map]; dsimp only [es]; have := hes_len.1; omega
    have hmul : tbl.length * (z.length + 5) ≤ (z.length + 1) * (5 * (z.length + 1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsq : (z.length + 1) * (5 * (z.length + 1)) = 5 * (z.length + 1) ^ 2 := by
      rw [Nat.mul_left_comm, ← Nat.pow_two, Nat.mul_comm 5]
    have hpos : 1 ≤ (z.length + 1) ^ 2 := Nat.one_le_pow 2 (z.length + 1) (Nat.succ_pos _)
    simp only [valSize]; omega
  have h2sim := Nat.mul_le_mul_left 2 hsimB_expand
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add] at h2sim
  have hlogpw0 : Nat.log2 (pairWord x w).length ≤ 3 * z.length + 1 := (Nat.log2_le_self _).trans hpw_le_3z
  have hlogtp : Nat.log2 (tP.eval (pairWord x w).length) ≤
      (tP.k + 2) ^ 2 * (8 * Z3) + Nat.log2 tP.c + 1 := by
    have hk1 : tP.k * ((pairWord x w).length + 2) ≤ (tP.k + 2) ^ 2 * (8 * Z3) :=
      Nat.mul_le_mul (two_le_sq_succ_two tP.k) (by omega)
    have hl := log2_polyEval_le tP (pairWord x w).length
    change Nat.log2 (tP.eval (pairWord x w).length) ≤
      tP.k * ((pairWord x w).length + 2) + Nat.log2 tP.c + 1 at hl
    omega
  have htk_le : (tP.k + 2) ^ 2 * (3 * z.length + 1 + 12) ≤ 2 * (tP.k + 2) ^ 2 * (8 * Z3) := by
    rw [mul_two_eight ((tP.k + 2) ^ 2) Z3]; exact Nat.mul_le_mul_left _ (by omega)
  have htk_sum : 2 * (4 * (tP.k + 2) ^ 2 * (8 * Z3)) =
      2 * (tP.k + 2) ^ 2 * (8 * Z3) + (tP.k + 2) ^ 2 * (8 * Z3) + 5 * (tP.k + 2) ^ 2 * (8 * Z3) := by
    have h := mul_5_2_1 ((tP.k + 2) ^ 2 * (8 * Z3))
    simp only [Nat.mul_assoc] at h ⊢
    omega
  have htp_c := two_mul_eight_Z3_le (c := Nat.log2 tP.c) hZ3_pos
  have htp_c2 : 2 * (8 * (Nat.log2 tP.c + 4) * (8 * Z3)) =
      8 * (Nat.log2 tP.c + 4) * (8 * Z3) + 8 * (Nat.log2 tP.c + 4) * (8 * Z3) := by
    rw [Nat.two_mul]
  have htp_c_le : 8 * (Nat.log2 tP.c + 4) ≤ 8 * (Nat.log2 tP.c + 4) * (8 * Z3) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hcode_t : 4 * valSize (.nat (encodeProg P)) ≤ 2 * (4 * valSize (.nat (encodeProg P)) * (8 * Z3)) := by
    have h1 : 4 * valSize (.nat (encodeProg P)) ≤ 4 * valSize (.nat (encodeProg P)) * (8 * Z3) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hsim' := evalProg_mono (g₂ := 2 * (s2SimBud P tP wB).eval z.length + 80) (by
    dsimp only [Z3] at *
    have h600 : 2 * (600 * (8 * (z.length + 1) ^ 3)) = 9600 * (z.length + 1) ^ 3 := by
      rw [← Nat.mul_assoc 600, ← Nat.mul_assoc 2]
    simp only [valSize, pairWord_length, Nat.mul_assoc] at *
    omega) hsim
  have hsim_sz : valSize simRes ≤ 2 * (s2SimBud P tP wB).eval z.length + 80 + z.length + 1 := by
    have := evalProg_done_size_le hsim'; simp only [valSize] at this; omega
  have hlst := evalProg_constVal_spec O (.list [.pair (.nat 1) (.bool true)]) (.word z)
  obtain ⟨rf, hf⟩ := evalProg_mkPair_comp_spec hsim' hlst
    (ep_listMem O simRes [.pair (.nat 1) (.bool true)])
  have hf' := evalProg_mono (g₂ := 5 * (s2SimBud P tP wB).eval z.length + 200)
    (by simp only [valSize, valSize.valSizeList, log2_one] at hsim_sz hsimB_expand ⊢; omega) hf
  have hval : decide (simRes ∈ [.pair (.nat 1) (.bool true)]) = s2TblSimAccepts P tP x w tbl := by
    simp only [s2TblSimAccepts, simRes, List.mem_singleton]
  rw [hval] at hf'
  exact ⟨_, hf'⟩

private def s2PosChkProg (P Vs : LutzProg) (tP wB ws : PolyBound) : LutzProg :=
  let getX : LutzProg := .prim .fstWordOp
  let getW : LutzProg := .comp (.prim .sndWordOp) (.prim .fstWordOp)
  let getCh : LutzProg := .comp (.prim .sndWordOp) (.prim .sndWordOp)
  let getEs : LutzProg := .comp getCh unpackWordChainProg
  let chkWLen : LutzProg := .comp (.mkPair (.comp getW (.prim .wordLen))
    (.comp (.comp getX (.prim .wordLen)) (polyEvalProg wB))) (.prim .natLe)
  let chkPos : LutzProg := .comp (.mkPair (.constVal .nil) getEs) (listAllProg (s2PosEntryProg Vs ws))
  .ite chkWLen (.ite chkPos (s2TblSimChkProg P tP) (.constVal (.bool false))) (.constVal (.bool false))

private def s2TotBud (P : LutzProg) (tP wB ts ws : PolyBound) : PolyBound :=
  let entBud := s2EntryBud ts ws
  let simBud := s2SimBud P tP wB
  (((PolyBound.linear 2).mul (entBud.add (PolyBound.linear 60))).add
    (simBud.add (entBud.add (PolyBound.linear 100)))).mul (PolyBound.const 400)

private theorem s2TotBud_ge (P : LutzProg) (tP wB ts ws : PolyBound) (n : ℕ) :
    400 * (2 * (n + 1) * ((s2EntryBud ts ws).eval n + 60 * (n + 1)) +
      ((s2SimBud P tP wB).eval n + (s2EntryBud ts ws).eval n + 100 * (n + 1))) ≤
      (s2TotBud P tP wB ts ws).eval n := by
  set entBud := s2EntryBud ts ws
  set simBud := s2SimBud P tP wB
  have hm1 := (((PolyBound.linear 2).mul (entBud.add (PolyBound.linear 60))).add
    (simBud.add (entBud.add (PolyBound.linear 100)))).eval_mul (PolyBound.const 400) n
  have ha1 := ((PolyBound.linear 2).mul (entBud.add (PolyBound.linear 60))).le_add
    (simBud.add (entBud.add (PolyBound.linear 100))) n
  have ha2 := simBud.le_add (entBud.add (PolyBound.linear 100)) n
  have ha3 := entBud.le_add (PolyBound.linear 100) n
  have hm2 := (PolyBound.linear 2).eval_mul (entBud.add (PolyBound.linear 60)) n
  have ha4 := entBud.le_add (PolyBound.linear 60) n
  have hc400 := poly_const_eval 400 n
  have hl2 := poly_lin_eval 2 n
  have hl60 := poly_lin_eval 60 n
  have hl100 := poly_lin_eval 100 n
  have hmul_le : 2 * (n + 1) * (entBud.eval n + 60 * (n + 1)) ≤
      ((PolyBound.linear 2).mul (entBud.add (PolyBound.linear 60))).eval n := by
    rw [← hm2, hl2]; exact Nat.mul_le_mul_left _ (by rw [← hl60]; exact ha4)
  have hsum_le : 2 * (n + 1) * (entBud.eval n + 60 * (n + 1)) +
      (simBud.eval n + entBud.eval n + 100 * (n + 1)) ≤
      (((PolyBound.linear 2).mul (entBud.add (PolyBound.linear 60))).add
        (simBud.add (entBud.add (PolyBound.linear 100)))).eval n := by
    have h2 : simBud.eval n + entBud.eval n + 100 * (n + 1) ≤
        (simBud.add (entBud.add (PolyBound.linear 100))).eval n := by
      rw [Nat.add_assoc, ← hl100]
      exact (Nat.add_le_add_left ha3 (simBud.eval n)).trans ha2
    exact (Nat.add_le_add hmul_le h2).trans ha1
  dsimp only [s2TotBud]
  rw [← hm1, hc400, Nat.mul_comm 400]
  exact Nat.mul_le_mul_right 400 hsum_le

private theorem eval_s2PosChkProg {P Vs : LutzProg} {tP wB ts ws : PolyBound}
    (htotS : ∀ z : Word, ∃ b : Bool, runBool emptyOracle (ts.eval z.length) Vs z = some b)
    (z : Word) {N : ℕ} (hzl : z.length ≤ N) :
    let x := fstWord z
    let w := fstWord (sndWord z)
    let es := decodeWordChain (sndWord (sndWord z))
    let tbl := (es.reverse.map s2EntryPair).reverse
    ∃ r, evalProg (totalOracle emptyOracle) ((s2TotBud P tP wB ts ws).eval N / 3)
      (s2PosChkProg P Vs tP wB ws) (.word z) =
      some (.done (.bool (decide (w.length ≤ wB.eval x.length) &&
        es.reverse.all (s2PosEntryValid Vs ts ws) && s2TblSimAccepts P tP x w tbl)), r) := by
  dsimp only
  set x := fstWord z
  set w := fstWord (sndWord z)
  set chainW := sndWord (sndWord z)
  set es := decodeWordChain chainW
  set tbl := (es.reverse.map s2EntryPair).reverse
  set entBud := s2EntryBud ts ws
  set simBud := s2SimBud P tP wB
  set totBud := s2TotBud P tP wB ts ws
  have hxl : x.length ≤ z.length := fstWord_length_le z
  have hswl : (sndWord z).length ≤ z.length := sndWord_length_le z
  have hwl : w.length ≤ z.length := (fstWord_length_le (sndWord z)).trans hswl
  have hchl : chainW.length ≤ z.length := (sndWord_length_le (sndWord z)).trans hswl
  have hes_len := decodeWordChain_len_bounds chainW
  have hval_es : valSize (.list (es.reverse.map LutzVal.word)) ≤ 2 * z.length + 2 :=
    (decodeWordChain_valSize_le chainW).trans (by omega)
  let O := totalOracle emptyOracle
  obtain ⟨rgetX, hgetX⟩ : ∃ r, evalProg O (z.length + 2) (.prim .fstWordOp) (.word z) =
      some (.done (.word x), r) :=
    ⟨_, evalProg_mono (g₂ := z.length + 2) (by dsimp only [x] at hxl; omega) (ep_fstWordOp O z)⟩
  obtain ⟨rgetSnd, hgetSnd⟩ : ∃ r, evalProg O (z.length + 2) (.prim .sndWordOp) (.word z) =
      some (.done (.word (sndWord z)), r) :=
    ⟨_, evalProg_mono (g₂ := z.length + 2) (by omega) (ep_sndWordOp O z)⟩
  obtain ⟨rw0, hw0⟩ := evalProg_comp_spec hgetSnd (ep_fstWordOp O (sndWord z))
  obtain ⟨rc0, hc0⟩ := evalProg_comp_spec hgetSnd (ep_sndWordOp O (sndWord z))
  obtain ⟨rgetW, hgetW⟩ : ∃ r, evalProg O (2 * z.length + 6)
      (.comp (.prim .sndWordOp) (.prim .fstWordOp)) (.word z) = some (.done (.word w), r) :=
    ⟨_, evalProg_mono (g₂ := 2 * z.length + 6) (by dsimp only [w] at hwl; omega) hw0⟩
  obtain ⟨rgetCh, hgetCh⟩ : ∃ r, evalProg O (2 * z.length + 6)
      (.comp (.prim .sndWordOp) (.prim .sndWordOp)) (.word z) = some (.done (.word chainW), r) :=
    ⟨_, evalProg_mono (g₂ := 2 * z.length + 6) (by dsimp only [chainW] at hchl; omega) hc0⟩
  obtain ⟨rwl, hwl'⟩ := evalProg_comp_spec hgetW (ep_wordLen O w)
  obtain ⟨rxl, hxl'⟩ := evalProg_comp_spec hgetX (ep_wordLen O x)
  obtain ⟨rwb, hwb'⟩ := evalProg_polyEval_comp wB hxl hxl'
  obtain ⟨rchkW, hchkW⟩ := evalProg_mkPair_comp_spec hwl' hwb'
    (ep_natLe O w.length (wB.eval x.length))
  have hlogw : Nat.log2 w.length ≤ z.length := (Nat.log2_le_self _).trans hwl
  have hlogx : Nat.log2 x.length ≤ z.length := (Nat.log2_le_self _).trans hxl
  let chkWLen : LutzProg := .comp (.mkPair (.comp (.comp (.prim .sndWordOp) (.prim .fstWordOp)) (.prim .wordLen))
    (.comp (.comp (.prim .fstWordOp) (.prim .wordLen)) (polyEvalProg wB))) (.prim .natLe)
  let chkPos : LutzProg := .comp (.mkPair (.constVal .nil)
    (.comp (.comp (.prim .sndWordOp) (.prim .sndWordOp)) unpackWordChainProg))
    (listAllProg (s2PosEntryProg Vs ws))
  obtain ⟨rchkW', hchkW'⟩ : ∃ r, evalProg O
      (2 * (wB.k + 2) ^ 2 * (z.length + 12) + 16 * (Nat.log2 wB.c + 4) + 12 * z.length + 40)
      chkWLen (.word z) = some (.done (.bool (decide (w.length ≤ wB.eval x.length))), r) := by
    have hk_le : wB.k * (x.length + 2) ≤ (wB.k + 2) ^ 2 * (z.length + 12) :=
      Nat.mul_le_mul (two_le_sq_succ_two wB.k) (by omega)
    have hlogwb := log2_polyEval_le wB x.length
    have h2 : 2 * (wB.k + 2) ^ 2 * (z.length + 12) =
        (wB.k + 2) ^ 2 * (z.length + 12) + (wB.k + 2) ^ 2 * (z.length + 12) := by
      rw [Nat.mul_assoc 2, ← Nat.two_mul]
    exact ⟨_, evalProg_mono (g₂ := 2 * (wB.k + 2) ^ 2 * (z.length + 12) +
        16 * (Nat.log2 wB.c + 4) + 12 * z.length + 40) (by simp only [valSize] at *; omega) hchkW⟩
  obtain ⟨runp, hunp⟩ := eval_unpackWordChainProg O chainW
  obtain ⟨rgl, hgl⟩ := evalProg_comp_spec hgetCh hunp
  obtain ⟨rgl', hgl'⟩ : ∃ r, evalProg O (90 * (z.length + 1) ^ 2)
      (.comp (.comp (.prim .sndWordOp) (.prim .sndWordOp)) unpackWordChainProg) (.word z) =
      some (.done (.list (es.reverse.map .word)), r) :=
    ⟨_, evalProg_mono (g₂ := 90 * (z.length + 1) ^ 2) (unpack_chain_bud_le hchl) hgl⟩
  obtain ⟨rm, hm⟩ := evalProg_mkPair_spec (ep_constNil O (.word z)) hgl'
  have hce : ∀ v ∈ es.reverse.map LutzVal.word,
      ∃ r, evalProg O (entBud.eval z.length) (s2PosEntryProg Vs ws)
        (.pair .nil v) = some (.done (.bool (s2PosEntryValidVal Vs ts ws v)), r) := by
    intro v hv; rcases List.mem_map.mp hv with ⟨ev, hev, rfl⟩
    exact eval_s2PosEntryProg htotS z.length ev ((hes_len.2 ev (List.mem_reverse.mp hev)).trans hchl)
  obtain ⟨rall, hall⟩ := eval_listAllProg hce
  obtain ⟨rpe, hpe⟩ := evalProg_comp_spec hm hall
  have hall_eq : (es.reverse.map LutzVal.word).all (s2PosEntryValidVal Vs ts ws) =
      es.reverse.all (s2PosEntryValid Vs ts ws) := by
    induction es.reverse with
    | nil => rfl
    | cons a as ih => rw [List.map_cons, List.all_cons, List.all_cons, ih]; rfl
  rw [hall_eq] at hpe
  have hlen_es : (es.reverse.map LutzVal.word).length ≤ z.length := by
    simp only [List.length_map, List.length_reverse]; dsimp only [es]; omega
  obtain ⟨rpe', hpe'⟩ : ∃ r, evalProg O
      ((z.length + 1) * (entBud.eval z.length + 40 * z.length + 120) + 200 * (z.length + 1) ^ 2 + 200)
      chkPos (.word z) = some (.done (.bool (es.reverse.all (s2PosEntryValid Vs ts ws))), r) := by
    have hmul : ((es.reverse.map LutzVal.word).length + 1) *
        (entBud.eval z.length + 20 * (valSize .nil + valSize (.list (es.reverse.map LutzVal.word))) + 60) ≤
        (z.length + 1) * (entBud.eval z.length + 40 * z.length + 120) :=
      Nat.mul_le_mul (by omega) (by simp only [valSize] at hval_es ⊢; omega)
    have hzk : z.length + 1 ≤ (z.length + 1) ^ 2 := Nat.le_self_pow (by omega) _
    exact ⟨_, evalProg_mono
      (g₂ := (z.length + 1) * (entBud.eval z.length + 40 * z.length + 120) + 200 * (z.length + 1) ^ 2 + 200)
      (by simp only [valSize] at hval_es hmul ⊢; omega) hpe⟩
  obtain ⟨rsim, hsim⟩ := eval_s2TblSimChkProg P tP wB z
  have htot_ge := s2TotBud_ge P tP wB ts ws N
  set Z3 := (z.length + 1) ^ 3
  have hZ3_pos : 1 ≤ Z3 := Nat.one_le_pow 3 (z.length + 1) (Nat.succ_pos _)
  have hZ1_le : z.length + 1 ≤ Z3 := Nat.le_self_pow (by omega) _
  have hZ2_le : (z.length + 1) ^ 2 ≤ Z3 := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have hsimB_z := s2SimBud_ge P tP wB (z := z.length) (n := 0) (Nat.zero_le _)
  have hwb_le : 2 * (wB.k + 2) ^ 2 * (z.length + 12) + 16 * (Nat.log2 wB.c + 4) + 12 * z.length + 40 ≤
      simBud.eval z.length := by
    have h1 : 2 * (wB.k + 2) ^ 2 * (z.length + 12) ≤ 2 * (wB.k + 2) ^ 2 * (16 * Z3) :=
      Nat.mul_le_mul_left _ (by omega)
    have h16 : 2 * (wB.k + 2) ^ 2 * (16 * Z3) = 4 * (wB.k + 2) ^ 2 * (8 * Z3) := by
      have hA : 2 * (wB.k + 2) ^ 2 * (16 * Z3) = 32 * ((wB.k + 2) ^ 2 * Z3) := by
        rw [Nat.mul_assoc 2, Nat.mul_left_comm ((wB.k + 2) ^ 2) 16, ← Nat.mul_assoc 2 16, Nat.mul_assoc]
      have hB : 4 * (wB.k + 2) ^ 2 * (8 * Z3) = 32 * ((wB.k + 2) ^ 2 * Z3) := by
        rw [Nat.mul_assoc 4, Nat.mul_left_comm ((wB.k + 2) ^ 2) 8, ← Nat.mul_assoc 4 8, Nat.mul_assoc]
      rw [hA, hB]
    have h2 := two_mul_eight_Z3_le (c := Nat.log2 wB.c) hZ3_pos
    dsimp only [Z3, simBud] at *
    omega
  have hsim_mono : simBud.eval z.length ≤ simBud.eval N := simBud.eval_mono hzl
  have hent_mono : entBud.eval z.length ≤ entBud.eval N := entBud.eval_mono hzl
  have htot_div6 : 6 * (2 * (N + 1) * (entBud.eval N + 60 * (N + 1)) +
      (simBud.eval N + entBud.eval N + 100 * (N + 1))) ≤ totBud.eval N / 6 := by
    change 400 * (2 * (N + 1) * (entBud.eval N + 60 * (N + 1)) +
      (simBud.eval N + entBud.eval N + 100 * (N + 1))) ≤ totBud.eval N at htot_ge
    omega
  have hpe_le : (z.length + 1) * (entBud.eval z.length + 40 * z.length + 120) +
      200 * (z.length + 1) ^ 2 + 200 ≤ totBud.eval N / 6 := by
    have h1 : (z.length + 1) * (entBud.eval z.length + 40 * z.length + 120) ≤
        2 * (N + 1) * (entBud.eval N + 60 * (N + 1)) := by
      have h2 : 2 * (N + 1) * (entBud.eval N + 60 * (N + 1)) =
          (N + 1) * (2 * entBud.eval N + 120 * (N + 1)) := by
        rw [Nat.mul_assoc 2, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm 2 (N + 1) (entBud.eval N),
            Nat.mul_left_comm 2 (N + 1) (60 * (N + 1)), ← Nat.mul_assoc 2 60, ← Nat.mul_add]
      rw [h2]; exact Nat.mul_le_mul (by omega) (by omega)
    have h4800 : 600 * (8 * (z.length + 1) ^ 3) = 4800 * (z.length + 1) ^ 3 := by rw [← Nat.mul_assoc]
    dsimp only [Z3] at hsimB_z hZ2_le hZ3_pos
    change tP.eval 0 + 4 * (tP.k + 2) ^ 2 * (8 * (z.length + 1) ^ 3) +
      4 * (wB.k + 2) ^ 2 * (8 * (z.length + 1) ^ 3) +
      8 * (Nat.log2 tP.c + 4) * (8 * (z.length + 1) ^ 3) +
      8 * (Nat.log2 wB.c + 4) * (8 * (z.length + 1) ^ 3) +
      4 * valSize (.nat (encodeProg P)) * (8 * (z.length + 1) ^ 3) +
      600 * (8 * (z.length + 1) ^ 3) ≤ simBud.eval z.length at hsimB_z
    omega
  have hsim_div : 6 * simBud.eval z.length + 300 ≤ totBud.eval N / 6 := by
    have h100 : 300 ≤ 6 * (100 * (N + 1)) := by omega
    omega
  have hchkW_le : 2 * (wB.k + 2) ^ 2 * (z.length + 12) + 16 * (Nat.log2 wB.c + 4) + 12 * z.length + 40 + 4 ≤
      totBud.eval N / 6 := by omega
  have hdiv63 : totBud.eval N / 6 + totBud.eval N / 6 ≤ totBud.eval N / 3 := by omega
  have hfc := ep_constBool O false (.word z)
  by_cases h1 : w.length ≤ wB.eval x.length
  · simp only [h1, decide_true, Bool.true_and] at hchkW' ⊢
    by_cases h2 : es.reverse.all (s2PosEntryValid Vs ts ws) = true
    · rw [h2] at hpe' ⊢; simp only [Bool.true_and]
      obtain ⟨ri, hi⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hpe' hsim
      obtain ⟨ro, ho⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hchkW' hi
      exact ⟨_, evalProg_mono (g₂ := totBud.eval N / 3) (pos_chk_bud1 hwb_le hsim_div hpe_le hdiv63) ho⟩
    · have h2f : es.reverse.all (s2PosEntryValid Vs ts ws) = false := Bool.eq_false_iff.mpr h2
      rw [h2f] at hpe' ⊢; simp only [Bool.false_and]
      obtain ⟨ri, hi⟩ := evalProg_ite_false_spec (T := s2TblSimChkProg P tP) hpe' hfc
      obtain ⟨ro, ho⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hchkW' hi
      exact ⟨_, evalProg_mono (g₂ := totBud.eval N / 3) (pos_chk_bud2 hchkW_le hpe_le hdiv63) ho⟩
  · simp only [h1, decide_false, Bool.false_and] at hchkW' ⊢
    obtain ⟨ro, ho⟩ := evalProg_ite_false_spec
      (T := .ite chkPos (s2TblSimChkProg P tP) (.constVal (.bool false))) hchkW' hfc
    exact ⟨_, evalProg_mono (g₂ := totBud.eval N / 3) (pos_chk_bud3 hchkW_le hdiv63) ho⟩

private theorem eval_s2NegRefuteProg {P Vs : LutzProg} {tP wB ts ws : PolyBound}
    (htotS : ∀ z : Word, ∃ b : Bool, runBool emptyOracle (ts.eval z.length) Vs z = some b)
    (zu : Word) :
    let z := fstWord zu
    let uP := sndWord zu
    let e := fstWord uP
    let u := sndWord uP
    let es := decodeWordChain (sndWord (sndWord z))
    ∃ r, evalProg (totalOracle emptyOracle) ((s2TotBud P tP wB ts ws).eval zu.length / 3)
      (s2NegRefuteProg Vs ws) (.word zu) = some (.done (.bool (
        decide (e ∈ es) && decide (1 ≤ (fstWord e).length) && !((fstWord e).getD 0 false) &&
        decide (u.length ≤ ws.eval ((fstWord e).drop 1).length) &&
        (runBool emptyOracle (ts.eval (pairWord ((fstWord e).drop 1) u).length) Vs
          (pairWord ((fstWord e).drop 1) u)).getD false)), r) := by
  dsimp only
  set z := fstWord zu
  set uP := sndWord zu
  set e := fstWord uP
  set u := sndWord uP
  set chainW := sndWord (sndWord z)
  set es := decodeWordChain chainW
  set entBud := s2EntryBud ts ws
  set simBud := s2SimBud P tP wB
  set totBud := s2TotBud P tP wB ts ws
  have hzl : z.length ≤ zu.length := fstWord_length_le zu
  have huPl : uP.length ≤ zu.length := sndWord_length_le zu
  have hel : e.length ≤ zu.length := (fstWord_length_le uP).trans huPl
  have hul : u.length ≤ zu.length := (sndWord_length_le uP).trans huPl
  have hswl : (sndWord z).length ≤ z.length := sndWord_length_le z
  have hchl : chainW.length ≤ z.length := (sndWord_length_le (sndWord z)).trans hswl
  have hval_es : valSize (.list (es.reverse.map LutzVal.word)) ≤ 2 * z.length + 2 :=
    (decodeWordChain_valSize_le chainW).trans (by omega)
  have htot_ge := s2TotBud_ge P tP wB ts ws zu.length
  have hent_ge := s2EntryBud_ge ts ws zu.length
  let O := totalOracle emptyOracle
  obtain ⟨rgz, hgz⟩ : ∃ r, evalProg O (zu.length + 2) (.prim .fstWordOp) (.word zu) =
      some (.done (.word z), r) :=
    ⟨_, evalProg_mono (g₂ := zu.length + 2) (by dsimp only [z] at hzl; omega) (ep_fstWordOp O zu)⟩
  obtain ⟨rguP, hguP⟩ : ∃ r, evalProg O (zu.length + 2) (.prim .sndWordOp) (.word zu) =
      some (.done (.word uP), r) :=
    ⟨_, evalProg_mono (g₂ := zu.length + 2) (by dsimp only [uP] at huPl; omega) (ep_sndWordOp O zu)⟩
  obtain ⟨re, he⟩ := evalProg_comp_spec hguP (ep_fstWordOp O uP)
  obtain ⟨ru, hu⟩ := evalProg_comp_spec hguP (ep_sndWordOp O uP)
  obtain ⟨rz1, hz1⟩ := evalProg_comp_spec hgz (ep_sndWordOp O z)
  obtain ⟨rz2, hz2⟩ := evalProg_comp_spec hz1 (ep_sndWordOp O (sndWord z))
  obtain ⟨runp, hunp⟩ := eval_unpackWordChainProg O chainW
  obtain ⟨res_r, hes_eval⟩ := evalProg_comp_spec hz2 hunp
  obtain ⟨rin, hin⟩ := evalProg_mkPair_comp_spec he hes_eval
    (ep_listMem O (.word e) (es.reverse.map .word))
  have hmem_dec : decide (LutzVal.word e ∈ es.reverse.map LutzVal.word) = decide (e ∈ es) := by
    rw [decide_eq_decide]
    simp only [List.mem_map, LutzVal.word.injEq, exists_eq_right, List.mem_reverse]
  rw [hmem_dec] at hin
  set bq := fstWord e
  set q := bq.drop 1
  have hbql : bq.length ≤ zu.length := (fstWord_length_le e).trans hel
  have hql : q.length ≤ zu.length := by simp only [q, List.length_drop]; omega
  have h1c := ep_constNat O 1 (.word zu)
  have h0c := ep_constNat O 0 (.word zu)
  have hfc := ep_constBool O false (.word zu)
  have hlogbq : Nat.log2 bq.length ≤ zu.length := (Nat.log2_le_self _).trans hbql
  have hlogu : Nat.log2 u.length ≤ zu.length := (Nat.log2_le_self _).trans hul
  have hlogq : Nat.log2 q.length ≤ zu.length := (Nat.log2_le_self _).trans hql
  have hsq_le : (chainW.length + 1) ^ 2 ≤ (zu.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hsq_tot : 120 * (zu.length + 1) ^ 2 ≤ 2 * (zu.length + 1) * (entBud.eval zu.length + 60 * (zu.length + 1)) := by
    have h1 : 120 * (zu.length + 1) ^ 2 = 2 * (zu.length + 1) * (60 * (zu.length + 1)) := by
      rw [Nat.pow_two, Nat.mul_assoc 2 (zu.length + 1), Nat.mul_left_comm (zu.length + 1) 60,
          ← Nat.mul_assoc 2 60]
    rw [h1]
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have htot_div : entBud.eval zu.length + 120 * (zu.length + 1) ^ 2 + 100 * (zu.length + 1) ≤
      totBud.eval zu.length / 3 := by
    change 400 * (2 * (zu.length + 1) * (entBud.eval zu.length + 60 * (zu.length + 1)) +
      (simBud.eval zu.length + entBud.eval zu.length + 100 * (zu.length + 1))) ≤
      totBud.eval zu.length at htot_ge
    omega
  let getUP : LutzProg := .prim .sndWordOp
  let getEP : LutzProg := .comp getUP (.prim .fstWordOp)
  let getWitP : LutzProg := .comp getUP (.prim .sndWordOp)
  let bqP : LutzProg := .comp getEP (.prim .fstWordOp)
  let hasBitP : LutzProg := .comp (.mkPair (.constVal (.nat 1)) (.comp bqP (.prim .wordLen))) (.prim .natLe)
  let isFalseP : LutzProg :=
    .comp (.comp (.mkPair bqP (.constVal (.nat 0))) (.prim .wordGetBit)) (.prim .boolNot)
  let qP : LutzProg := .comp (.mkPair (.constVal (.nat 1)) bqP) (.prim .wordDrop)
  let okLenP : LutzProg := .comp (.mkPair (.comp getWitP (.prim .wordLen))
    (.comp (.comp qP (.prim .wordLen)) (polyEvalProg ws))) (.prim .natLe)
  let runVP : LutzProg := .comp (.comp (.mkPair qP getWitP) (.prim .pairWordOp)) Vs
  let t4 : LutzProg := .ite okLenP runVP (.constVal (.bool false))
  let t3 : LutzProg := .ite isFalseP t4 (.constVal (.bool false))
  let t2 : LutzProg := .ite hasBitP t3 (.constVal (.bool false))
  by_cases hmem : e ∈ es
  · simp only [hmem, decide_true, Bool.true_and] at hin ⊢
    obtain ⟨rbq, hbq⟩ := evalProg_comp_spec he (ep_fstWordOp O e)
    obtain ⟨rbql, hbql'⟩ := evalProg_comp_spec hbq (ep_wordLen O bq)
    obtain ⟨rhb, hhb⟩ := evalProg_mkPair_comp_spec h1c hbql' (ep_natLe O 1 bq.length)
    by_cases h1le : 1 ≤ bq.length
    · simp only [h1le, decide_true, Bool.true_and] at hhb ⊢
      obtain ⟨rbit, hbit⟩ := evalProg_mkPair_comp_spec hbq h0c (ep_wordGetBit O bq 0)
      obtain ⟨rnot, hnot⟩ := evalProg_comp_spec hbit (ep_boolNot O (bq.getD 0 false))
      cases hbv : bq.getD 0 false with
      | true =>
        rw [hbv] at hnot; simp only [Bool.not_true, Bool.false_and] at hnot ⊢
        obtain ⟨ri3, hi3⟩ := evalProg_ite_false_spec (T := t4) hnot hfc
        obtain ⟨ri2, hi2⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hhb hi3
        obtain ⟨ri1, hi1⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hin hi2
        exact ⟨_, evalProg_mono (g₂ := totBud.eval zu.length / 3)
          (by dsimp only [bq, e, uP, z, chainW, es] at *; simp only [valSize, log2_one, log2_zero] at *; omega) hi1⟩
      | false =>
        rw [hbv] at hnot; simp only [Bool.not_false, Bool.true_and] at hnot ⊢
        obtain ⟨rq, hq⟩ := evalProg_mkPair_comp_spec h1c hbq (ep_wordDrop O 1 bq)
        obtain ⟨rul, hul'⟩ := evalProg_comp_spec hu (ep_wordLen O u)
        obtain ⟨rql, hql'⟩ := evalProg_comp_spec hq (ep_wordLen O q)
        obtain ⟨rpw, hpw⟩ := evalProg_polyEval_comp ws hql hql'
        obtain ⟨rok, hok⟩ := evalProg_mkPair_comp_spec hul' hpw
          (ep_natLe O u.length (ws.eval q.length))
        have hlogws_le : Nat.log2 (ws.eval q.length) ≤ (ws.k + 2) ^ 2 * (20 * (zu.length + 1)) + Nat.log2 ws.c + 1 := by
          have hk1 : ws.k * (q.length + 2) ≤ (ws.k + 2) ^ 2 * (20 * (zu.length + 1)) :=
            Nat.mul_le_mul (two_le_sq_succ_two ws.k) (by omega)
          have hl := log2_polyEval_le ws q.length
          change Nat.log2 (ws.eval q.length) ≤ ws.k * (q.length + 2) + Nat.log2 ws.c + 1 at hl
          omega
        have h2w : 2 * (ws.k + 2) ^ 2 * (20 * (zu.length + 1)) =
            (ws.k + 2) ^ 2 * (20 * (zu.length + 1)) + (ws.k + 2) ^ 2 * (20 * (zu.length + 1)) := by
          rw [Nat.mul_assoc 2, ← Nat.two_mul]
        have hwk_n12 : (ws.k + 2) ^ 2 * (zu.length + 12) ≤ (ws.k + 2) ^ 2 * (20 * (zu.length + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
        have hc2 : 2 * (8 * (Nat.log2 ws.c + 4)) ≤ 8 * (Nat.log2 ws.c + 4) * (20 * (zu.length + 1)) := by
          rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
        have hpwl : (pairWord q u).length ≤ s2MaxLenB.eval zu.length := pairWord_length_le_s2MaxLenB hql hul
        by_cases hlen : u.length ≤ ws.eval q.length
        · simp only [hlen, decide_true, Bool.true_and] at hok ⊢
          obtain ⟨rqu, hqu⟩ := evalProg_mkPair_comp_spec hq hu (ep_pairWordOp O q u)
          obtain ⟨bv, hbv_run⟩ := htotS (pairWord q u)
          have hrun := hbv_run; unfold runBool runVal at hrun
          cases hev : evalProg O (ts.eval (pairWord q u).length) Vs (.word (pairWord q u)) with
          | none => rw [hev] at hrun; cases hrun
          | some pv =>
            rcases pv with ⟨resv, rv'⟩; rw [hev] at hrun
            cases resv with
            | need _ => cases hrun
            | done valv =>
              cases valv with
              | bool bb =>
                simp only [Option.some.injEq] at hrun; subst hrun
                obtain ⟨rv, hv⟩ := evalProg_comp_spec hqu hev
                obtain ⟨ri4, hi4⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hok hv
                obtain ⟨ri3, hi3⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hnot hi4
                obtain ⟨ri2, hi2⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hhb hi3
                obtain ⟨ri1, hi1⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hin hi2
                have hts_le : ts.eval (pairWord q u).length ≤ ts.eval (s2MaxLenB.eval zu.length) :=
                  ts.eval_mono hpwl
                have hbv_eq : (runBool emptyOracle (ts.eval (pairWord q u).length) Vs
                    (pairWord q u)).getD false = bb := by rw [hbv_run]; rfl
                change ∃ r, evalProg O (totBud.eval zu.length / 3) (s2NegRefuteProg Vs ws) (.word zu) =
                    some (.done (.bool ((runBool emptyOracle (ts.eval (pairWord q u).length) Vs
                      (pairWord q u)).getD false)), r)
                rw [hbv_eq]
                exact ⟨_, evalProg_mono (g₂ := totBud.eval zu.length / 3) (by
                  dsimp only [q, bq, e, u, uP, z, chainW, es] at *
                  change ts.eval (s2MaxLenB.eval zu.length) + 2 * (ws.k + 2) ^ 2 * (20 * (zu.length + 1)) +
                    8 * (Nat.log2 ws.c + 4) * (20 * (zu.length + 1)) + 200 * (20 * (zu.length + 1)) ≤
                    entBud.eval zu.length at hent_ge
                  rw [h2w] at hent_ge
                  simp only [valSize, pairWord_length, List.length_drop, log2_one, log2_zero] at *
                  omega) hi1⟩
              | _ => cases hrun
        · simp only [hlen, decide_false, Bool.false_and] at hok ⊢
          obtain ⟨ri4, hi4⟩ := evalProg_ite_false_spec (T := runVP) hok hfc
          obtain ⟨ri3, hi3⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hnot hi4
          obtain ⟨ri2, hi2⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hhb hi3
          obtain ⟨ri1, hi1⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hin hi2
          exact ⟨_, evalProg_mono (g₂ := totBud.eval zu.length / 3) (by
            dsimp only [q, bq, e, u, uP, z, chainW, es] at *
            change ts.eval (s2MaxLenB.eval zu.length) + 2 * (ws.k + 2) ^ 2 * (20 * (zu.length + 1)) +
              8 * (Nat.log2 ws.c + 4) * (20 * (zu.length + 1)) + 200 * (20 * (zu.length + 1)) ≤
              entBud.eval zu.length at hent_ge
            rw [h2w] at hent_ge
            simp only [valSize, List.length_drop, log2_one, log2_zero] at *
            omega) hi1⟩
    · simp only [h1le, decide_false, Bool.false_and] at hhb ⊢
      obtain ⟨ri2, hi2⟩ := evalProg_ite_false_spec (T := t3) hhb hfc
      obtain ⟨ri1, hi1⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hin hi2
      exact ⟨_, evalProg_mono (g₂ := totBud.eval zu.length / 3) (by
        dsimp only [bq, e, uP, z, chainW, es] at *
        simp only [valSize, log2_one] at *
        omega) hi1⟩
  · simp only [hmem, decide_false, Bool.false_and] at hin ⊢
    obtain ⟨ri1, hi1⟩ := evalProg_ite_false_spec (T := t2) hin hfc
    exact ⟨_, evalProg_mono (g₂ := totBud.eval zu.length / 3) (by
      dsimp only [e, uP, z, chainW, es] at *
      simp only [valSize] at *
      omega) hi1⟩

/-- Exact characterization `Σ_2^P = NP^{SAT}` for unrelativized languages. -/
theorem inSigmaP_two_emptyOracle_iff_inNP_satOracle (L : Lang) :
    InSigmaP emptyOracle 2 L ↔ InNP satOracle L := by
  constructor
  · rintro ⟨B, wB, hB, hspec⟩
    have hB_np : InNP emptyOracle (fun z => !B z) := (inSigmaP_one_iff emptyOracle _).mp hB
    have hB_psat : InP satOracle (fun z => !B z) := inNP_reduces_to_satOracle hB_np
    have hB_sat : InP satOracle B := by
      have h := inP_compl hB_psat
      simpa [Bool.not_not] using h
    exact (inSigmaP_one_iff satOracle L).mp ⟨B, wB, (inPiP_zero_iff satOracle B).mpr hB_sat, hspec⟩
  · intro hL
    rcases hL with ⟨P, tP, wB, hPtot, hLspec⟩
    rcases inNP_emptyOracle_exists_oracleFree satOracle_inNP with
      ⟨Vs, ts, ws, hfreeS, htotS, hspecS⟩
    let B_wit : Lang := fun z =>
      let x := fstWord z
      let w := fstWord (sndWord z)
      let es := decodeWordChain (sndWord (sndWord z))
      let tbl := (es.reverse.map s2EntryPair).reverse
      decide (w.length ≤ wB.eval x.length) &&
      es.reverse.all (s2PosEntryValid Vs ts ws) &&
      s2TblSimAccepts P tP x w tbl &&
      es.reverse.all (fun e => (fstWord e).getD 0 false || !satOracle ((fstWord e).drop 1))
    have hB_comp_np : InNP emptyOracle (fun z => !B_wit z) := by
      let V_ref : LutzProg :=
        .ite (.comp (.prim .fstWordOp) (s2PosChkProg P Vs tP wB ws))
          (s2NegRefuteProg Vs ws) (.constVal (.bool true))
      set totBud : PolyBound := s2TotBud P tP wB ts ws
      set wRef : PolyBound := ((PolyBound.linear 4).add ws).add (PolyBound.const 4)
      have hV_spec : ∀ zu : Word, ∃ b : Bool,
          runBool emptyOracle (totBud.eval zu.length) V_ref zu = some b ∧
          (b = true ↔
            let z := fstWord zu; let uP := sndWord zu; let e := fstWord uP; let u := sndWord uP
            let x := fstWord z; let w := fstWord (sndWord z)
            let es := decodeWordChain (sndWord (sndWord z))
            let tbl := (es.reverse.map s2EntryPair).reverse
            ¬ (w.length ≤ wB.eval x.length ∧
               es.reverse.all (s2PosEntryValid Vs ts ws) = true ∧
               s2TblSimAccepts P tP x w tbl = true) ∨
            (e ∈ es ∧ 1 ≤ (fstWord e).length ∧ (fstWord e).getD 0 false = false ∧
             u.length ≤ ws.eval ((fstWord e).drop 1).length ∧
             runBool emptyOracle (ts.eval (pairWord ((fstWord e).drop 1) u).length) Vs
               (pairWord ((fstWord e).drop 1) u) = some true)) := by
        intro zu
        set z := fstWord zu
        set uP := sndWord zu
        set e := fstWord uP
        set u := sndWord uP
        set x := fstWord z
        set w := fstWord (sndWord z)
        set es := decodeWordChain (sndWord (sndWord z))
        set tbl := (es.reverse.map s2EntryPair).reverse
        have hzl : z.length ≤ zu.length := fstWord_length_le zu
        obtain ⟨rgz, hgz⟩ : ∃ r, evalProg (totalOracle emptyOracle) (zu.length + 2)
            (.prim .fstWordOp) (.word zu) = some (.done (.word z), r) :=
          ⟨_, evalProg_mono (g₂ := zu.length + 2) (by dsimp only [z] at hzl; omega)
            (ep_fstWordOp (totalOracle emptyOracle) zu)⟩
        obtain ⟨rpc, hpc⟩ := eval_s2PosChkProg (P := P) (tP := tP) (wB := wB) htotS z hzl
        obtain ⟨rchk, hchk⟩ := evalProg_comp_spec hgz hpc
        have htot_big : zu.length + 20 ≤ totBud.eval zu.length / 4 := by
          have := s2TotBud_ge P tP wB ts ws zu.length
          dsimp only [totBud]; omega
        cases hpval : (decide (w.length ≤ wB.eval x.length) &&
            es.reverse.all (s2PosEntryValid Vs ts ws) && s2TblSimAccepts P tP x w tbl) with
        | false =>
          rw [hpval] at hchk
          have htc := evalProg_constVal_spec (totalOracle emptyOracle) (.bool true) (.word zu)
          obtain ⟨rf, hf⟩ := evalProg_ite_false_spec (T := s2NegRefuteProg Vs ws) hchk htc
          have hf' := evalProg_mono (g₂ := totBud.eval zu.length) (by
            dsimp only [totBud] at htot_big ⊢; simp only [valSize]; omega) hf
          refine ⟨true, by unfold runBool runVal; dsimp only [V_ref]; rw [hf'], ?_⟩
          constructor
          · intro _; left; intro ⟨h1, h2, h3⟩
            dsimp only [x, w, es, tbl] at hpval
            rw [decide_eq_true h1, h2, h3] at hpval; cases hpval
          · intro _; rfl
        | true =>
          rw [hpval] at hchk
          obtain ⟨rnr, hnr⟩ := eval_s2NegRefuteProg (P := P) (tP := tP) (wB := wB) (ws := ws) htotS zu
          obtain ⟨rf, hf⟩ := evalProg_ite_true_spec (F := .constVal (.bool true)) hchk hnr
          have hf' := evalProg_mono (g₂ := totBud.eval zu.length) (by
            dsimp only [totBud] at htot_big ⊢; omega) hf
          set bout := decide (e ∈ es) && decide (1 ≤ (fstWord e).length) && !((fstWord e).getD 0 false) &&
            decide (u.length ≤ ws.eval ((fstWord e).drop 1).length) &&
            (runBool emptyOracle (ts.eval (pairWord ((fstWord e).drop 1) u).length) Vs
              (pairWord ((fstWord e).drop 1) u)).getD false
          refine ⟨bout, by unfold runBool runVal; dsimp only [V_ref]; rw [hf'], ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hpval
          have hneg_false : ¬ ¬ (w.length ≤ wB.eval x.length ∧
              es.reverse.all (s2PosEntryValid Vs ts ws) = true ∧
              s2TblSimAccepts P tP x w tbl = true) := fun hn => hn ⟨hpval.1.1, hpval.1.2, hpval.2⟩
          dsimp only [x, w, es, tbl] at hneg_false
          simp only [hneg_false, false_or, bout, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
          constructor
          · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
            refine ⟨h1, h2, h3, h4, ?_⟩
            obtain ⟨bv, hbv⟩ := htotS (pairWord ((fstWord e).drop 1) u)
            rw [hbv, Option.getD_some] at h5; rw [hbv, h5]
          · rintro ⟨h1, h2, h3, h4, h5⟩
            exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, by rw [h5, Option.getD_some]⟩
      refine ⟨V_ref, totBud, wRef, fun zu => ⟨(hV_spec zu).choose, (hV_spec zu).choose_spec.1⟩, fun z => ?_⟩
      set x := fstWord z
      set w := fstWord (sndWord z)
      set es := decodeWordChain (sndWord (sndWord z))
      set tbl := (es.reverse.map s2EntryPair).reverse
      constructor
      · intro hnb
        simp only [B_wit, Bool.not_eq_true', Bool.and_eq_false_iff] at hnb
        by_cases hp : w.length ≤ wB.eval x.length ∧ es.reverse.all (s2PosEntryValid Vs ts ws) = true ∧
            s2TblSimAccepts P tP x w tbl = true
        · have hall_f : es.reverse.all
              (fun e => (fstWord e).getD 0 false || !satOracle ((fstWord e).drop 1)) = false := by
            rcases hnb with ((h1 | h2) | h3) | h4
            · exact absurd (decide_eq_true hp.1) (by dsimp only [x, w]; rw [h1]; exact Bool.false_ne_true)
            · exact absurd hp.2.1 (by dsimp only [es]; rw [h2]; exact Bool.false_ne_true)
            · exact absurd hp.2.2 (by dsimp only [x, w, tbl, es]; rw [h3]; exact Bool.false_ne_true)
            · exact h4
          have hex : ∃ e ∈ es.reverse, ((fstWord e).getD 0 false || !satOracle ((fstWord e).drop 1)) = false := by
            by_contra hnone
            have : es.reverse.all (fun e => (fstWord e).getD 0 false || !satOracle ((fstWord e).drop 1)) = true :=
              List.all_eq_true.mpr fun e he => by
                by_contra hf; exact hnone ⟨e, he, Bool.eq_false_iff.mpr hf⟩
            rw [this] at hall_f; cases hall_f
          rcases hex with ⟨e, he_rev, hbad⟩
          have he_mem : e ∈ es := List.mem_reverse.mp he_rev
          have hpos_e : s2PosEntryValid Vs ts ws e = true := List.all_eq_true.mp hp.2.1 e he_rev
          have h1le : 1 ≤ (fstWord e).length := by
            simp only [s2PosEntryValid] at hpos_e
            by_cases h1 : 1 ≤ (fstWord e).length
            · exact h1
            · simp only [h1, ↓reduceIte] at hpos_e; cases hpos_e
          simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hbad
          rcases hbad with ⟨hbf, hsat_t⟩
          obtain ⟨u, hul, hu_run⟩ := (hspecS ((fstWord e).drop 1)).mp hsat_t
          have hes_len := decodeWordChain_len_bounds (sndWord (sndWord z))
          have hel : e.length ≤ z.length :=
            (hes_len.2 e he_mem).trans ((sndWord_length_le _).trans (sndWord_length_le z))
          have hql : ((fstWord e).drop 1).length ≤ z.length := by
            have := fstWord_length_le e; simp only [List.length_drop]; omega
          have hul_z : u.length ≤ ws.eval z.length := hul.trans (ws.eval_mono hql)
          have hpw_le : (pairWord e u).length ≤ wRef.eval z.length := by
            have ha1 := ((PolyBound.linear 4).add ws).le_add (PolyBound.const 4) z.length
            have ha2 := (PolyBound.linear 4).le_add ws z.length
            have hl4 : (PolyBound.linear 4).eval z.length = 4 * (z.length + 1) := by
              simp [PolyBound.linear, PolyBound.eval]
            simp only [pairWord_length]; dsimp only [wRef]; omega
          refine ⟨pairWord e u, hpw_le, ?_⟩
          obtain ⟨b, hbrun, hbiff⟩ := hV_spec (pairWord z (pairWord e u))
          simp only [fstWord_pairWord, sndWord_pairWord] at hbiff
          have hbt : b = true := hbiff.mpr (Or.inr ⟨he_mem, h1le, hbf, hul, hu_run⟩)
          rw [hbrun, hbt]
        · refine ⟨[], Nat.zero_le _, ?_⟩
          obtain ⟨b, hbrun, hbiff⟩ := hV_spec (pairWord z [])
          simp only [fstWord_pairWord, sndWord_pairWord] at hbiff
          have hbt : b = true := hbiff.mpr (Or.inl hp)
          rw [hbrun, hbt]
      · rintro ⟨U, _, hacc⟩
        obtain ⟨b, hbrun, hbiff⟩ := hV_spec (pairWord z U)
        rw [hbrun, Option.some.injEq] at hacc
        simp only [fstWord_pairWord, sndWord_pairWord] at hbiff
        have hdisj := hbiff.mp hacc
        simp only [B_wit, Bool.not_eq_true', Bool.and_eq_false_iff]
        rcases hdisj with hnp | ⟨he_mem, _, hbf, hul, hu_run⟩
        · by_cases h1 : w.length ≤ wB.eval x.length
          · by_cases h2 : es.reverse.all (s2PosEntryValid Vs ts ws) = true
            · by_cases h3 : s2TblSimAccepts P tP x w tbl = true
              · exact absurd ⟨h1, h2, h3⟩ hnp
              · left; right; exact Bool.eq_false_iff.mpr h3
            · left; left; right; exact Bool.eq_false_iff.mpr h2
          · left; left; left; exact decide_eq_false h1
        · right
          have hsat : satOracle ((fstWord (fstWord U)).drop 1) = true := (hspecS _).mpr ⟨sndWord U, hul, hu_run⟩
          by_contra hne
          have ht : es.reverse.all (fun e => (fstWord e).getD 0 false || !satOracle ((fstWord e).drop 1)) = true :=
            Bool.eq_true_of_not_eq_false hne
          have hmem_e := List.all_eq_true.mp ht (fstWord U) (List.mem_reverse.mpr he_mem)
          simp only [hbf, hsat, Bool.false_or, Bool.not_true] at hmem_e; cases hmem_e
    -- Witness length bound `wAll` for `B_wit`:
    set lenXW : PolyBound := (PolyBound.linear 2).add wB
    set qMax : PolyBound := (lenXW.add (tP.comp lenXW)).add (PolyBound.const 4)
    set entryMax : PolyBound := ((PolyBound.const 2).mul (qMax.add (PolyBound.const 2))).add (ws.comp qMax)
    set chainMax : PolyBound := (((PolyBound.const 2).mul entryMax).add (PolyBound.const 2)).mul (tP.comp lenXW)
    set wAll : PolyBound := (((PolyBound.const 2).mul wB).add chainMax).add (PolyBound.const 2)
    refine ⟨B_wit, wAll, (inSigmaP_one_iff emptyOracle _).mpr hB_comp_np, fun x => ?_⟩
    rw [hLspec x]
    constructor
    · rintro ⟨w, hwl, hbw⟩
      have hrun := hbw; unfold runBool runVal at hrun
      cases he : evalProg (totalOracle satOracle) (tP.eval (pairWord x w).length) P (.word (pairWord x w)) with
      | none => rw [he] at hrun; cases hrun
      | some p =>
        rcases p with ⟨res, r⟩; rw [he] at hrun
        cases res with
        | need _ => cases hrun
        | done val =>
          cases val with
          | bool b =>
            simp only [Option.some.injEq] at hrun; subst hrun
            set qs := queriesProg (totalOracle satOracle) (tP.eval (pairWord x w).length) P (.word (pairWord x w))
            have hq_len : qs.length ≤ tP.eval (pairWord x w).length := queriesProg_length_le _ _ _ _
            have hq_mem : ∀ q ∈ qs, q.length < valSize (.word (pairWord x w)) + tP.eval (pairWord x w).length :=
              fun _ hq => queriesProg_mem_length_lt _ _ _ _ hq
            have hex_ent : ∀ q : Word, ∃ wit : Word,
                s2PosEntryValid Vs ts ws (pairWord (satOracle q :: q) wit) = true ∧ wit.length ≤ ws.eval q.length := by
              intro q
              cases hs : satOracle q with
              | false =>
                refine ⟨[], ?_, Nat.zero_le _⟩
                simp [s2PosEntryValid]
              | true =>
                obtain ⟨wit, hw, hv⟩ := (hspecS q).mp hs
                refine ⟨wit, ?_, hw⟩
                simp only [s2PosEntryValid, fstWord_pairWord, sndWord_pairWord, List.length_cons,
                  Nat.le_add_left, ↓reduceIte, List.getD_cons_zero, List.drop_succ_cons,
                  List.drop_zero, hw, decide_true, Bool.true_and, hv, Option.getD_some]
            let mkEnt (q : Word) : Word := pairWord (satOracle q :: q) (hex_ent q).choose
            let es : List Word := qs.map mkEnt
            let W : Word := pairWord w (encodeWordChain es)
            have hlen_xw : (pairWord x w).length ≤ lenXW.eval x.length := by
              have ha := (PolyBound.linear 2).le_add wB x.length
              have hlin : (PolyBound.linear 2).eval x.length = 2 * (x.length + 1) := by
                simp [PolyBound.linear, PolyBound.eval]
              simp only [pairWord_length]; dsimp only [lenXW]; omega
            have htp_le : tP.eval (pairWord x w).length ≤ (tP.comp lenXW).eval x.length :=
              (tP.eval_mono hlen_xw).trans (tP.le_comp lenXW x.length)
            have hent_le : ∀ e ∈ es, e.length ≤ entryMax.eval x.length := by
              intro e hem; rcases List.mem_map.mp hem with ⟨q, hq, rfl⟩
              have hql : q.length ≤ qMax.eval x.length := by
                have hlt := hq_mem q hq; simp only [valSize] at hlt
                have ha1 := (lenXW.add (tP.comp lenXW)).le_add (PolyBound.const 4) x.length
                have ha2 := lenXW.le_add (tP.comp lenXW) x.length
                have hc4 : (PolyBound.const 4).eval x.length = 4 := by simp [PolyBound.const, PolyBound.eval]
                dsimp only [qMax]; omega
              have hws_le : (hex_ent q).choose.length ≤ (ws.comp qMax).eval x.length :=
                ((hex_ent q).choose_spec.2).trans ((ws.eval_mono hql).trans (ws.le_comp qMax x.length))
              have ha1 := ((PolyBound.const 2).mul (qMax.add (PolyBound.const 2))).le_add (ws.comp qMax) x.length
              have ha2 := qMax.le_add (PolyBound.const 2) x.length
              have hm := (PolyBound.const 2).eval_mul (qMax.add (PolyBound.const 2)) x.length
              have hc2 : (PolyBound.const 2).eval x.length = 2 := by simp [PolyBound.const, PolyBound.eval]
              simp only [mkEnt, pairWord_length, List.length_cons]
              dsimp only [entryMax] at ha1 ⊢; rw [hc2] at hm; omega
            have hch_le : (encodeWordChain es).length ≤ chainMax.eval x.length := by
              have h1 := encodeWordChain_length_le (entryMax.eval x.length) es hent_le
              have h2 : es.length ≤ (tP.comp lenXW).eval x.length := by simp only [es, List.length_map]; omega
              have h3 := (((PolyBound.const 2).mul entryMax).add (PolyBound.const 2)).eval_mul
                (tP.comp lenXW) x.length
              have ha := ((PolyBound.const 2).mul entryMax).le_add (PolyBound.const 2) x.length
              have hm := (PolyBound.const 2).eval_mul entryMax x.length
              have hc2 : (PolyBound.const 2).eval x.length = 2 := by simp [PolyBound.const, PolyBound.eval]
              have h4 : 2 * entryMax.eval x.length + 1 ≤
                  (((PolyBound.const 2).mul entryMax).add (PolyBound.const 2)).eval x.length := by
                rw [hc2] at hm; omega
              dsimp only [chainMax]; rw [← h3]; exact h1.trans (Nat.mul_le_mul h4 h2)
            have hW_le : W.length ≤ wAll.eval x.length := by
              have ha1 := (((PolyBound.const 2).mul wB).add chainMax).le_add (PolyBound.const 2) x.length
              have ha2 := ((PolyBound.const 2).mul wB).le_add chainMax x.length
              have hm := (PolyBound.const 2).eval_mul wB x.length
              have hc2 : (PolyBound.const 2).eval x.length = 2 := by simp [PolyBound.const, PolyBound.eval]
              simp only [W, pairWord_length]; dsimp only [wAll] at ha1 ⊢; rw [hc2] at hm; omega
            refine ⟨W, hW_le, ?_⟩
            simp only [B_wit, fstWord_pairWord, sndWord_pairWord, W, decodeWordChain_encodeWordChain,
              Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
            refine ⟨⟨⟨hwl, ?_⟩, ?_⟩, ?_⟩
            · intro e hem; rcases List.mem_map.mp (List.mem_reverse.mp hem) with ⟨q, _, rfl⟩
              exact (hex_ent q).choose_spec.1
            · have hcov : ∀ q ∈ qs, lookupTable ((es.reverse.map s2EntryPair).reverse) q = some (satOracle q) := by
                intro q hq
                have hmem_t : .pair (.word q) (.bool (satOracle q)) ∈ (es.reverse.map s2EntryPair).reverse := by
                  rw [List.mem_reverse]
                  refine List.mem_map.mpr ⟨mkEnt q, List.mem_reverse.mpr (List.mem_map.mpr ⟨q, hq, rfl⟩), ?_⟩
                  simp [s2EntryPair, mkEnt]
                refine lookupTable_of_mem_cons hmem_t fun q' b' hm hqq => ?_
                rw [List.mem_reverse] at hm
                rcases List.mem_map.mp hm with ⟨e, he_rev, heq⟩
                rcases List.mem_map.mp (List.mem_reverse.mp he_rev) with ⟨q0, _, rfl⟩
                simp only [s2EntryPair, mkEnt, fstWord_pairWord, List.drop_succ_cons, List.drop_zero,
                  List.getD_cons_zero, LutzVal.pair.injEq, LutzVal.word.injEq, LutzVal.bool.injEq] at heq
                rcases heq with ⟨rfl, rfl⟩; subst hqq; rfl
              simp only [s2TblSimAccepts, evalProg_table_complete hcov, he, decide_true]
            · intro e hem; rcases List.mem_map.mp (List.mem_reverse.mp hem) with ⟨q, _, rfl⟩
              simp [mkEnt]
          | _ => cases hrun
    · rintro ⟨W, _, hbw⟩
      simp only [B_wit, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true] at hbw
      rcases hbw with ⟨⟨⟨hwl, hpos⟩, hsim⟩, hneg⟩
      set w := fstWord W
      set es := decodeWordChain (sndWord W)
      set tbl := (es.reverse.map s2EntryPair).reverse
      have hsound : ∀ q b, lookupTable tbl q = some b → satOracle q = b := by
        intro q b hlk
        have hm := lookupTable_mem_of_some hlk
        rw [List.mem_reverse] at hm
        rcases List.mem_map.mp hm with ⟨e, he_rev, heq⟩
        have hp := hpos e he_rev
        have hn := hneg e he_rev
        simp only [s2EntryPair, LutzVal.pair.injEq, LutzVal.word.injEq, LutzVal.bool.injEq] at heq
        rcases heq with ⟨hq_eq, hb_eq⟩
        cases hbit : (fstWord e).getD 0 false with
        | true =>
          simp only [s2PosEntryValid, hbit] at hp
          by_cases h1le : 1 ≤ (fstWord e).length
          · simp only [h1le, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hp
            obtain ⟨hw1, hv1⟩ := hp
            rw [hq_eq] at hw1 hv1
            obtain ⟨bs, hbs⟩ := htotS (pairWord q (sndWord e))
            rw [hbs, Option.getD_some] at hv1
            have hs : satOracle q = true := (hspecS q).mpr ⟨sndWord e, hw1, by rw [hbs, hv1]⟩
            rw [← hb_eq, hbit, hs]
          · simp only [h1le, ↓reduceIte] at hp; cases hp
        | false =>
          rw [hbit, Bool.false_or, Bool.not_eq_true', hq_eq] at hn
          rw [← hb_eq, hbit, hn]
      simp only [s2TblSimAccepts, decide_eq_true_eq] at hsim
      cases ht : evalProg (lookupTable tbl) (tP.eval (pairWord x w).length) P (.word (pairWord x w)) with
      | none => rw [ht] at hsim; cases hsim
      | some p =>
        rcases p with ⟨res, r⟩; rw [ht] at hsim
        cases res with
        | need _ => cases hsim
        | done val =>
          simp only [LutzVal.pair.injEq, true_and] at hsim; subst hsim
          have hA := evalProg_table_sound hsound ht
          exact ⟨w, hwl, by unfold runBool runVal; rw [hA]⟩

/-- `Low(Δ_2^P) ⊆ Low(Σ_2^P)`: if `Δ_2^{P, A} = Δ_2^P` then `Σ_2^{P, A} = Σ_2^P`. -/
theorem lowDelta2P_subset_lowSigma2P {A : Oracle} (h : LowDelta2P A) : LowSigmaP 2 A := by
  intro L
  constructor
  · rintro ⟨B, wB, hB, hspec⟩
    have hB_conp : InCoNP A B := (inSigmaP_one_iff A _).mp hB
    have hB_d2A : InDelta2P A B := inCoNP_subset_inDelta2P hB_conp
    have hB_d2 : InDelta2P emptyOracle B := (h B).mp hB_d2A
    have hB_psat : InP satOracle B := (inDelta2P_emptyOracle_iff_inP_satOracle B).mp hB_d2
    have hL_npsat : InNP satOracle L :=
      (inSigmaP_one_iff satOracle L).mp ⟨B, wB, (inPiP_zero_iff satOracle B).mpr hB_psat, hspec⟩
    exact (inSigmaP_two_emptyOracle_iff_inNP_satOracle L).mpr hL_npsat
  · exact inSigmaP_emptyOracle_subset A 2

/-- `Low(Δ_2^P) ⊆ EL_2^Δ`: if `Δ_2^{P, A} = Δ_2^P` then `Δ_2^{P, A} ⊆ P^{A ⊕ SAT}`. -/
theorem lowDelta2P_subset_el2Delta {A : Oracle} (h : LowDelta2P A) : InEL2Delta A := by
  intro L hL
  have h1 : InP satOracle L := (inDelta2P_emptyOracle_iff_inP_satOracle L).mp ((h L).mp hL)
  exact inP_joinOracle_right h1

/-- `EL_2^Δ ⊆ EL_2`: delta-level extended lowness implies `Σ_2^{P, A} ⊆ NP^{A ⊕ SAT}`. -/
theorem el2Delta_subset_el2 {A : Oracle} (h : InEL2Delta A) : InEL 2 A := by
  intro L hL
  rcases hL with ⟨B, wB, hB, hspec⟩
  have hB_d2 : InDelta2P A B := inCoNP_subset_inDelta2P ((inSigmaP_one_iff A _).mp hB)
  have hB_p : InP (joinOracle A satOracle) B := h B hB_d2
  exact ⟨B, wB, (inPiP_zero_iff (joinOracle A satOracle) B).mpr hB_p, hspec⟩

/-- Complete Lutz (1997) lowness and extended-lowness inclusion chain:
`NP ∩ co-NP = Low(NP) ⊆ Low(Δ_2^P) ⊆ Low(Σ_2^P) ∩ EL_2^Δ ⊆ EL_2 ⊆ EL_3`. -/
theorem lutz97_low_chain (A : Oracle) :
    (LowNP A ↔ InNP emptyOracle A ∧ InCoNP emptyOracle A) ∧
    (LowNP A → LowDelta2P A) ∧
    (LowDelta2P A → LowSigmaP 2 A ∧ InEL2Delta A) ∧
    (InEL2Delta A → InEL 2 A) ∧
    (InEL 2 A → InEL 3 A) :=
  ⟨inNP_inter_inCoNP_iff_lowNP A,
   lowNP_subset_lowDelta2P,
   fun h => ⟨lowDelta2P_subset_lowSigma2P h, lowDelta2P_subset_el2Delta h⟩,
   el2Delta_subset_el2,
   inEL_mono (Nat.le_refl 2)⟩

/-- Exact intersection law `EL_2 ∩ NP = L_2` (Balcázar–Book–Schöning 1986 / Lutz 1997). -/
theorem inEL2_inter_inNP_iff_L2 (A : Oracle) :
    (InEL 2 A ∧ InNP emptyOracle A) ↔ InLowHier 2 A := by
  constructor
  · rintro ⟨hEL, hNP⟩
    refine ⟨hNP, fun L => ⟨fun hL => ?_, inSigmaP_emptyOracle_subset A 2⟩⟩
    have h1 : InNP (joinOracle A satOracle) L := (inSigmaP_one_iff _ L).mp (hEL L hL)
    have hA_psat : InP satOracle A := inNP_reduces_to_satOracle hNP
    have hjoin_psat : InP satOracle (joinOracle A satOracle) := by
      -- Dispatch on first bit: `false :: w ↦ A w`, `true :: w ↦ satOracle w`.
      rcases hA_psat with ⟨PA, tA, hPA⟩
      let Q : LutzProg :=
        .ite (.comp (.mkPair (.constVal (.nat 1)) (.prim .wordLen)) (.prim .natLe))
          (.ite (.comp (.mkPair .id (.constVal (.nat 0))) (.prim .wordGetBit))
            (.comp (.comp (.mkPair (.constVal (.nat 1)) .id) (.prim .wordDrop)) .query)
            (.comp (.comp (.mkPair (.constVal (.nat 1)) .id) (.prim .wordDrop)) PA))
          (.constVal (.bool false))
      refine ⟨Q, tA.add (PolyBound.linear 20), fun x => ?_⟩
      let O := totalOracle satOracle
      cases x with
      | nil =>
        have h1c := ep_constNat O 1 (.word [])
        have hwl := ep_wordLen O []
        obtain ⟨rle, hle⟩ := evalProg_mkPair_comp_spec h1c hwl (ep_natLe O 1 0)
        obtain ⟨rf, hf⟩ := evalProg_ite_false_spec
          (T := .ite (.comp (.mkPair .id (.constVal (.nat 0))) (.prim .wordGetBit))
            (.comp (.comp (.mkPair (.constVal (.nat 1)) .id) (.prim .wordDrop)) .query)
            (.comp (.comp (.mkPair (.constVal (.nat 1)) .id) (.prim .wordDrop)) PA))
          hle (ep_constBool O false (.word []))
        have hadd := tA.le_add (PolyBound.linear 20) 0
        have hlin := poly_lin_eval 20 0
        have hf' := evalProg_mono (g₂ := (tA.add (PolyBound.linear 20)).eval 0)
          (by simp only [valSize, log2_one, List.length_nil, log2_zero] at hadd hlin ⊢; omega) hf
        unfold runBool runVal; dsimp only [Q, List.length_nil]; rw [hf']; rfl
      | cons b rest =>
        have h1c := ep_constNat O 1 (.word (b :: rest))
        have h0c := ep_constNat O 0 (.word (b :: rest))
        have hid := evalProg_id_spec O (.word (b :: rest))
        have hwl := ep_wordLen O (b :: rest)
        obtain ⟨rle, hle⟩ := evalProg_mkPair_comp_spec h1c hwl
          (ep_natLe O 1 (b :: rest).length)
        simp only [List.length_cons, Nat.le_add_left, decide_true] at hle
        have hlogx : Nat.log2 (rest.length + 1) ≤ rest.length + 1 := Nat.log2_le_self _
        have hadd := tA.le_add (PolyBound.linear 20) (rest.length + 1)
        have hlin := poly_lin_eval 20 (rest.length + 1)
        obtain ⟨rb, hb⟩ := evalProg_mkPair_comp_spec hid h0c
          (ep_wordGetBit O (b :: rest) 0)
        obtain ⟨rd, hd⟩ := evalProg_mkPair_comp_spec h1c hid
          (ep_wordDrop O 1 (b :: rest))
        simp only [List.getD_cons_zero, List.drop_succ_cons, List.drop_zero] at hb hd
        cases b with
        | true =>
          have hq := evalProg_query_spec satOracle rest
          obtain ⟨rq, hq'⟩ := evalProg_comp_spec hd hq
          obtain ⟨ri, hi⟩ := evalProg_ite_true_spec
            (F := .comp (.comp (.mkPair (.constVal (.nat 1)) .id) (.prim .wordDrop)) PA) hb hq'
          obtain ⟨ro, ho⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hle hi
          have ho' := evalProg_mono (g₂ := (tA.add (PolyBound.linear 20)).eval (rest.length + 1)) (by
            simp only [valSize, log2_one, log2_zero, List.length_cons] at hadd hlin ⊢; omega) ho
          unfold runBool runVal; dsimp only [Q, List.length_cons]; rw [ho']; rfl
        | false =>
          have hpa := hPA rest; unfold runBool runVal at hpa
          cases he : evalProg O (tA.eval rest.length) PA (.word rest) with
          | none => rw [he] at hpa; cases hpa
          | some p =>
            rcases p with ⟨res, r⟩; rw [he] at hpa
            cases res with
            | need _ => cases hpa
            | done val =>
              cases val with
              | bool bb =>
                simp only [Option.some.injEq] at hpa; subst hpa
                obtain ⟨rp, hp⟩ := evalProg_comp_spec hd he
                obtain ⟨ri, hi⟩ := evalProg_ite_false_spec
                  (T := .comp (.comp (.mkPair (.constVal (.nat 1)) .id) (.prim .wordDrop)) .query) hb hp
                obtain ⟨ro, ho⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hle hi
                have htm : tA.eval rest.length ≤ tA.eval (rest.length + 1) := tA.eval_mono (Nat.le_succ _)
                have ho' := evalProg_mono (g₂ := (tA.add (PolyBound.linear 20)).eval (rest.length + 1)) (by
                  simp only [valSize, log2_one, log2_zero, List.length_cons] at hadd hlin ⊢; omega) ho
                unfold runBool runVal; dsimp only [Q, List.length_cons]; rw [ho']; rfl
              | _ => cases hpa
    have h2 : InNP satOracle L := inNP_of_inP_subset (fun _ => inP_of_inP_oracle hjoin_psat) h1
    exact (inSigmaP_two_emptyOracle_iff_inNP_satOracle L).mpr h2
  · rintro ⟨hNP, hLow2⟩
    refine ⟨fun L hL => ?_, hNP⟩
    have hL2 : InSigmaP emptyOracle 2 L := (hLow2 L).mp hL
    have hLs : InSigmaP satOracle 1 L :=
      (inSigmaP_one_iff satOracle L).mpr ((inSigmaP_two_emptyOracle_iff_inNP_satOracle L).mp hL2)
    exact inSigmaP_joinOracle_right A satOracle 1 hLs

/-!
## 4. Census Sparseness, `TALLY ⊆ EL_2`, `SPARSE ∩ NP ⊆ L_2`, and `SPARSE ⊆ P/poly ⊆ EL_3`

We establish the unconditional extended-lowness inclusions for sparse, tally, and
polynomial-advice languages:
- `tally_subset_censusSparse` (`TALLY ⊆ CensusSparse`),
- `sparse_inter_inNP_subset_censusSparse` (`SPARSE ∩ NP ⊆ CensusSparse`),
- `lutz97_census_sparse_subset_el2` (`CensusSparse ⊆ EL_2`),
- `lutz97_tally_subset_el2` (`TALLY ⊆ EL_2`),
- `lutz97_sparse_inter_inNP_subset_L2` (`SPARSE ∩ NP ⊆ L_2`),
- `lutz97_sparse_subset_ppoly` (`SPARSE ⊆ P/poly`),
- `lutz97_ppoly_subset_el3` (`P/poly ⊆ EL_3`),
- `lutz97_sparse_subset_el3` (`SPARSE ⊆ EL_3`).
-/

/-- Cumulative list of all binary words of length at most `m`. -/
def allWordsUpTo (m : ℕ) : List Word :=
  (List.range (m + 1)).flatMap wordsOfLen

/-- Membership characterization for `allWordsUpTo`. -/
theorem mem_allWordsUpTo_iff (m : ℕ) (w : Word) :
    w ∈ allWordsUpTo m ↔ w.length ≤ m := by
  simp only [allWordsUpTo, List.mem_flatMap, List.mem_range, mem_wordsOfLen_iff]
  constructor
  · rintro ⟨k, hk, hlen⟩; omega
  · intro hle; exact ⟨w.length, by omega, rfl⟩

/-- `allWordsUpTo m` contains no duplicate words. -/
theorem allWordsUpTo_nodup : ∀ m : ℕ, (allWordsUpTo m).Nodup := by
  intro m
  simp only [allWordsUpTo]
  induction m with
  | zero => simp [wordsOfLen_nodup]
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine List.nodup_append.mpr ⟨ih, wordsOfLen_nodup (m + 1), fun a ha b hb hab => ?_⟩
    subst hab
    have h1 : a.length ≤ m := (mem_allWordsUpTo_iff m a).mp ha
    have h2 : a.length = m + 1 := (mem_wordsOfLen_iff (m + 1) a).mp hb
    omega

private theorem census_foldl_shift (A : Lang) (xs : List ℕ) (init : ℕ) :
    xs.foldl (fun acc k => acc + ((wordsOfLen k).filter A).length) init =
      init + xs.foldl (fun acc k => acc + ((wordsOfLen k).filter A).length) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + ((wordsOfLen x).filter A).length), ih ((wordsOfLen x).filter A).length]
    omega

private theorem census_zero (A : Lang) : census A 0 = ((wordsOfLen 0).filter A).length := by
  simp [census]

private theorem census_succ (A : Lang) (m : ℕ) :
    census A (m + 1) = census A m + ((wordsOfLen (m + 1)).filter A).length := by
  simp only [census, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Filtering `allWordsUpTo m` by `A` has cardinality exactly `census A m`. -/
theorem length_filter_allWordsUpTo (A : Lang) :
    ∀ m : ℕ, ((allWordsUpTo m).filter A).length = census A m := by
  intro m
  induction m with
  | zero => simp [allWordsUpTo, census]
  | succ m ih =>
    rw [allWordsUpTo, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.filter_append, List.length_append]
    change ((allWordsUpTo m).filter A).length + ((wordsOfLen (m + 1)).filter A).length = _
    rw [ih, census_succ]

/-- Cumulative census of a sparse language with density bound `p` is bounded by `(m + 1) * p(m)`. -/
theorem census_le_of_sparse {A : Lang} {p : PolyBound}
    (hp : ∀ n : ℕ, ((wordsOfLen n).filter A).length ≤ p.eval n) :
    ∀ m : ℕ, census A m ≤ (m + 1) * p.eval m := by
  intro m
  induction m with
  | zero => simp only [census_zero, Nat.zero_add, Nat.one_mul]; exact hp 0
  | succ m ih =>
    rw [census_succ]
    have hm1 : p.eval m ≤ p.eval (m + 1) := p.eval_mono (Nat.le_succ m)
    have hmul : (m + 1) * p.eval m ≤ (m + 1) * p.eval (m + 1) := Nat.mul_le_mul_left _ hm1
    have hcur := hp (m + 1)
    rw [Nat.add_mul (m + 1) 1, Nat.one_mul]
    omega

/-- Any duplicate-free list `S` of `census A m` strings in `A ∩ {0,1}^{≤ m}` captures `A`
exactly on all strings of length at most `m`. -/
theorem census_eq_of_nodup_subset {A : Lang} {m : ℕ} {S : List Word}
    (hnd : S.Nodup) (hsub : ∀ s ∈ S, s.length ≤ m ∧ A s = true) (hlen : S.length = census A m) :
    ∀ q : Word, q.length ≤ m → (A q = true ↔ q ∈ S) := by
  intro q hql
  constructor
  · intro hAq
    by_contra hnot
    have hnd' : (q :: S).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
    have hsub' : ∀ s ∈ q :: S, s ∈ (allWordsUpTo m).filter A := by
      intro s hs
      simp only [List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact List.mem_filter.mpr ⟨(mem_allWordsUpTo_iff m s).mpr hql, hAq⟩
      · exact List.mem_filter.mpr ⟨(mem_allWordsUpTo_iff m s).mpr (hsub s hs).1, (hsub s hs).2⟩
    have hle := nodup_length_le_of_subset hnd' hsub'
    rw [List.length_cons, length_filter_allWordsUpTo] at hle
    omega
  · intro hmem; exact (hsub q hmem).2

private theorem tally_filter_wordsOfLen_le {A : Lang} (hT : IsTally A) (k : ℕ) :
    ((wordsOfLen k).filter A).length = if A (List.replicate k true) then 1 else 0 := by
  have hnd : ((wordsOfLen k).filter A).Nodup := (wordsOfLen_nodup k).filter A
  cases hA : A (List.replicate k true) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hnil : (wordsOfLen k).filter A = [] := by
      rw [List.filter_eq_nil_iff]
      intro w hw hAw
      have hlen : w.length = k := (mem_wordsOfLen_iff k w).mp hw
      have hrep := hT w hAw
      rw [hlen] at hrep; rw [hrep, hA] at hAw; cases hAw
    simp [hnil]
  | true =>
    simp only [↓reduceIte]
    have hsub1 : ∀ w ∈ (wordsOfLen k).filter A, w ∈ [List.replicate k true] := by
      intro w hw
      have ⟨hwm, hAw⟩ := List.mem_filter.mp hw
      have hlen : w.length = k := (mem_wordsOfLen_iff k w).mp hwm
      have hrep := hT w hAw
      rw [hlen] at hrep; simp [hrep]
    have hle1 : ((wordsOfLen k).filter A).length ≤ 1 := by
      simpa using nodup_length_le_of_subset hnd hsub1
    have hmem : List.replicate k true ∈ (wordsOfLen k).filter A :=
      List.mem_filter.mpr ⟨(mem_wordsOfLen_iff k _).mpr (List.length_replicate), hA⟩
    have hge1 : 1 ≤ ((wordsOfLen k).filter A).length := List.length_pos_of_mem hmem
    omega

/-- Every tally language is sparse (at most `1` string of each length). -/
theorem tally_isSparse {A : Lang} (hT : IsTally A) : IsSparse A := by
  refine ⟨PolyBound.const 1, fun n => ?_⟩
  rw [tally_filter_wordsOfLen_le hT n]
  simp only [PolyBound.const, PolyBound.eval, Nat.pow_zero, Nat.mul_one]; split_ifs <;> omega

/-- Reusable program building a well-formed `satOracle` query
`pairWord (natToWord code) (pairWord arg (pairWord (List.replicate bud true) (List.replicate wit true)))`. -/
def satQueryBuildProg (code : ℕ) (argP budP witP : LutzProg) : LutzProg :=
  let budW : LutzProg := .comp (.mkPair budP (.constVal (.bool true))) (.prim .wordReplicate)
  let witW : LutzProg := .comp (.mkPair witP (.constVal (.bool true))) (.prim .wordReplicate)
  .comp (.mkPair (.constVal (.word (natToWord code)))
    (.comp (.mkPair argP (.comp (.mkPair budW witW) (.prim .pairWordOp))) (.prim .pairWordOp)))
    (.prim .pairWordOp)

/-- Exact evaluation specification for `satQueryBuildProg`. -/
theorem eval_satQueryBuildProg {O : Word → Option Bool} {code gA gB gW : ℕ}
    {argP budP witP : LutzProg} {v : LutzVal} {arg : Word} {bud wit rA rB rW : ℕ}
    (hA : evalProg O gA argP v = some (.done (.word arg), rA))
    (hB : evalProg O gB budP v = some (.done (.nat bud), rB))
    (hW : evalProg O gW witP v = some (.done (.nat wit), rW)) :
    ∃ r, evalProg O (gA + gB + gW + 24 * (natToWord code).length + 24 * arg.length +
        24 * bud + 24 * wit + 80) (satQueryBuildProg code argP budP witP) v =
      some (.done (.word (pairWord (natToWord code)
        (pairWord arg (pairWord (List.replicate bud true) (List.replicate wit true))))), r) := by
  have htc := ep_constBool O true v
  obtain ⟨rbw, hbw⟩ := evalProg_mkPair_comp_spec hB htc (ep_wordReplicate O bud true)
  obtain ⟨rww, hww⟩ := evalProg_mkPair_comp_spec hW htc (ep_wordReplicate O wit true)
  obtain ⟨r1, h1⟩ := evalProg_mkPair_comp_spec hbw hww
    (ep_pairWordOp O (List.replicate bud true) (List.replicate wit true))
  obtain ⟨r2, h2⟩ := evalProg_mkPair_comp_spec hA h1
    (ep_pairWordOp O arg (pairWord (List.replicate bud true) (List.replicate wit true)))
  have hcc := ep_constWord O (natToWord code) v
  obtain ⟨r3, h3⟩ := evalProg_mkPair_comp_spec hcc h2
    (ep_pairWordOp O (natToWord code)
      (pairWord arg (pairWord (List.replicate bud true) (List.replicate wit true))))
  have hlb : Nat.log2 bud ≤ bud := Nat.log2_le_self _
  have hlw : Nat.log2 wit ≤ wit := Nat.log2_le_self _
  exact ⟨_, evalProg_mono (g₂ := gA + gB + gW + 24 * (natToWord code).length + 24 * arg.length +
    24 * bud + 24 * wit + 80) (by simp only [valSize, pairWord_length, List.length_replicate]; omega) h3⟩

/-- Step program for `tally_subset_censusSparse`: given state `.pair (.nat k) (.nat acc)`,
queries `joinOracle A satOracle (false :: List.replicate k true)` and increments `k` and `acc`. -/
private def tallyCensusStepProg : LutzProg :=
  let kP : LutzProg := .prim .fst
  let accP : LutzProg := .prim .snd
  let qW : LutzProg := .comp (.mkPair (.constVal (.bool false))
    (.comp (.mkPair kP (.constVal (.bool true))) (.prim .wordReplicate))) (.prim .wordCons)
  let accNext : LutzProg := .ite (.comp qW .query)
    (.comp (.mkPair accP (.constVal (.nat 1))) (.prim .natAdd)) accP
  .mkPair (.comp (.mkPair kP (.constVal (.nat 1))) (.prim .natAdd)) accNext

/-- Every tally language is census-sparse: its cumulative census is computable in `FP^{A ⊕ SAT}`
(in fact in `FP^A`). -/
theorem tally_subset_censusSparse {A : Lang} (hT : IsTally A) : IsCensusSparse A := by
  refine ⟨tally_isSparse hT, ?_⟩
  let stepW : LutzProg :=
    .mkPair (.comp (.prim .fst) tallyCensusStepProg) (.prim .snd)
  let progC : LutzProg :=
    .comp (.comp (.mkPair (.constVal (.pair (.nat 0) (.nat 0)))
      (.comp (.mkPair (.prim .wordLen) (.constVal (.nat 1))) (.prim .natAdd)))
      (.iter (.prim .snd) stepW))
      (.comp (.prim .fst) (.prim .snd))
  refine ⟨progC, (PolyBound.const 80).mul ((PolyBound.linear 2).mul (PolyBound.linear 2)), fun m => ?_⟩
  let O := totalOracle (joinOracle A satOracle)
  let f : ℕ → ℕ := fun j =>
    (List.range j).foldl (fun acc k => acc + ((wordsOfLen k).filter A).length) 0
  have hf_succ : ∀ j, f (j + 1) = f j + if A (List.replicate j true) then 1 else 0 := by
    intro j
    simp only [f, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      tally_filter_wordsOfLen_le hT j]
  have hf_le : ∀ j, f j ≤ j := by
    intro j; induction j with
    | zero => simp only [f, List.range_zero, List.foldl_nil, Nat.le_refl]
    | succ j ih => rw [hf_succ]; split_ifs <;> omega
  have hstep : ∀ k ≤ m, ∃ r, evalProg O (30 * m + 100) stepW
      (.pair (.pair (.nat k) (.nat (f k))) (.nat (m + 1))) =
      some (.done (.pair (.pair (.nat (k + 1)) (.nat (f (k + 1)))) (.nat (m + 1))), r) := by
    intro k hk
    have hfk : f k ≤ m := (hf_le k).trans hk
    have hlogk : Nat.log2 k ≤ m := (Nat.log2_le_self _).trans hk
    have hlogf : Nat.log2 (f k) ≤ m := (Nat.log2_le_self _).trans hfk
    have hlogm1 : Nat.log2 (m + 1) ≤ m + 1 := Nat.log2_le_self _
    have hlogk1 : Nat.log2 (k + 1) ≤ m + 1 := (Nat.log2_le_self _).trans (by omega)
    have hlogf1 : Nat.log2 (f k + 1) ≤ m + 1 := (Nat.log2_le_self _).trans (by omega)
    have hfst := ep_fst O (.pair (.nat k) (.nat (f k))) (.nat (m + 1))
    have hsnd := ep_snd O (.pair (.nat k) (.nat (f k))) (.nat (m + 1))
    have hkP := ep_fst O (.nat k) (.nat (f k))
    have haP := ep_snd O (.nat k) (.nat (f k))
    have hfc := ep_constBool O false (.pair (.nat k) (.nat (f k)))
    have htc := ep_constBool O true (.pair (.nat k) (.nat (f k)))
    have h1c := ep_constNat O 1 (.pair (.nat k) (.nat (f k)))
    obtain ⟨rr, hr⟩ := evalProg_mkPair_comp_spec hkP htc (ep_wordReplicate O k true)
    obtain ⟨rc, hc⟩ := evalProg_mkPair_comp_spec hfc hr
      (ep_wordCons O false (List.replicate k true))
    obtain ⟨rq, hq⟩ := evalProg_comp_spec hc (evalProg_query_spec (joinOracle A satOracle)
      (false :: List.replicate k true))
    simp only [joinOracle] at hq
    obtain ⟨rk1, hk1⟩ := evalProg_mkPair_comp_spec hkP h1c (ep_natAdd O k 1)
    have hbody : ∃ r, evalProg O (20 * m + 60) tallyCensusStepProg (.pair (.nat k) (.nat (f k))) =
        some (.done (.pair (.nat (k + 1)) (.nat (f (k + 1)))), r) := by
      rw [hf_succ k]
      cases hA : A (List.replicate k true) with
      | true =>
        rw [hA] at hq; simp only [↓reduceIte]
        obtain ⟨ra1, ha1⟩ := evalProg_mkPair_comp_spec haP h1c (ep_natAdd O (f k) 1)
        obtain ⟨ri, hi⟩ := evalProg_ite_true_spec (F := .prim .snd) hq ha1
        obtain ⟨rm, hm⟩ := evalProg_mkPair_spec hk1 hi
        exact ⟨_, evalProg_mono (g₂ := 20 * m + 60)
          (by simp only [valSize, List.length_replicate, log2_one]; omega) hm⟩
      | false =>
        rw [hA] at hq; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        obtain ⟨ri, hi⟩ := evalProg_ite_false_spec
          (T := .comp (.mkPair (.prim .snd) (.constVal (.nat 1))) (.prim .natAdd)) hq haP
        obtain ⟨rm, hm⟩ := evalProg_mkPair_spec hk1 hi
        exact ⟨_, evalProg_mono (g₂ := 20 * m + 60)
          (by simp only [valSize, List.length_replicate, log2_one]; omega) hm⟩
    obtain ⟨rb, hb⟩ := hbody
    obtain ⟨rc1, hc1⟩ := evalProg_comp_spec hfst hb
    obtain ⟨rm, hm⟩ := evalProg_mkPair_spec hc1 hsnd
    have hlogf_next : Nat.log2 (f (k + 1)) ≤ m + 1 := (Nat.log2_le_self _).trans (by have := hf_le (k + 1); omega)
    exact ⟨_, evalProg_mono (g₂ := 30 * m + 100) (by simp only [valSize]; omega) hm⟩
  let stF : ℕ → LutzVal := fun j => .pair (.pair (.nat j) (.nat (f j))) (.nat (m + 1))
  have hiter := evalIter_step_chain (f := stF) (B := 30 * m + 100) (m₀ := m + 1)
    (fun k hk => hstep k (by omega))
  obtain ⟨rit, hit⟩ := hiter (m + 1) (le_refl _) 0 (by omega)
  rw [Nat.zero_add] at hit
  have hinit0 := evalProg_constVal_spec O (.pair (.nat 0) (.nat 0)) (.word (List.replicate m true))
  have hwl := ep_wordLen O (List.replicate m true)
  rw [List.length_replicate] at hwl
  have h1c := ep_constNat O 1 (.word (List.replicate m true))
  obtain ⟨rm1, hm1⟩ := evalProg_mkPair_comp_spec hwl h1c (ep_natAdd O m 1)
  obtain ⟨rin, hin⟩ := evalProg_mkPair_spec hinit0 hm1
  have hsnd0 := ep_snd O (.pair (.nat 0) (.nat 0)) (.nat (m + 1))
  obtain ⟨rloop, hloop⟩ := evalProg_iter_spec hsnd0 hit
  have hrf := ep_fst O (.pair (.nat (m + 1)) (.nat (f (m + 1)))) (.nat (m + 1))
  have hrs := ep_snd O (.nat (m + 1)) (.nat (f (m + 1)))
  obtain ⟨rext, hext⟩ := evalProg_comp_spec hrf hrs
  obtain ⟨rc1, hc1⟩ := evalProg_comp_spec hin hloop
  obtain ⟨rfin, hfin⟩ := evalProg_comp_spec hc1 hext
  have hlogm : Nat.log2 m ≤ m := Nat.log2_le_self _
  have hlogm1 : Nat.log2 (m + 1) ≤ m + 1 := Nat.log2_le_self _
  have hlogfm : Nat.log2 (f (m + 1)) ≤ m + 1 := (Nat.log2_le_self _).trans (hf_le (m + 1))
  have hbmul := (PolyBound.const 80).eval_mul ((PolyBound.linear 2).mul (PolyBound.linear 2)) m
  have hlmul := (PolyBound.linear 2).eval_mul (PolyBound.linear 2) m
  have hc80 := poly_const_eval 80 m
  have hl2 := poly_lin_eval 2 m
  have hbud_eq : ((PolyBound.const 80).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))).eval m =
      320 * (m + 1) ^ 2 := by
    have h80 : 80 * (2 * (m + 1) * (2 * (m + 1))) = 320 * (m + 1) ^ 2 := by
      rw [Nat.pow_two, Nat.mul_assoc 2, Nat.mul_left_comm (m + 1) 2,
          ← Nat.mul_assoc 2 2, ← Nat.mul_assoc 80 4]
    rw [← hbmul, ← hlmul, hc80, hl2, h80]
  have hsq1 : m + 1 ≤ (m + 1) ^ 2 := Nat.le_self_pow (by omega) _
  have hmul_it : (m + 1) * (30 * m + 100 + 1) ≤ 101 * (m + 1) ^ 2 := by
    have h1 : 30 * m + 100 + 1 ≤ 101 * (m + 1) := by omega
    have h2 : (m + 1) * (101 * (m + 1)) = 101 * (m + 1) ^ 2 := by
      rw [Nat.mul_left_comm, ← Nat.pow_two]
    exact Nat.le_trans (Nat.mul_le_mul_left _ h1) (Nat.le_of_eq h2)
  have hfin' := evalProg_mono (g₂ := 320 * (m + 1) ^ 2)
    (by simp only [valSize, log2_zero, log2_one]; omega) hfin
  unfold runNat runVal
  rw [hbud_eq]; dsimp only [progC]; rw [hfin']; rfl

/-- Oracle-free verifier entry checker for `sparse_inter_inNP_subset_censusSparse`:
input `.pair (.nat m) (.word e)` checks `|fstWord e| ≤ m`, `|sndWord e| ≤ w(|fstWord e|)`,
and `V ⟨fstWord e, sndWord e⟩ = true`. -/
private def npCenEntProg (V : LutzProg) (w : PolyBound) : LutzProg :=
  let mP : LutzProg := .prim .fst
  let eP : LutzProg := .prim .snd
  let sP : LutzProg := .comp eP (.prim .fstWordOp)
  let uP : LutzProg := .comp eP (.prim .sndWordOp)
  let okS : LutzProg := .comp (.mkPair (.comp sP (.prim .wordLen)) mP) (.prim .natLe)
  let okU : LutzProg := .comp (.mkPair (.comp uP (.prim .wordLen))
    (.comp (.comp sP (.prim .wordLen)) (polyEvalProg w))) (.prim .natLe)
  let suP : LutzProg := .comp (.mkPair sP uP) (.prim .pairWordOp)
  .ite okS (.ite okU (.comp suP V) (.constVal (.bool false))) (.constVal (.bool false))

private def npCenEntValid (V : LutzProg) (t w : PolyBound) (m : ℕ) (e : Word) : Bool :=
  decide ((fstWord e).length ≤ m) &&
  decide ((sndWord e).length ≤ w.eval (fstWord e).length) &&
  (runBool emptyOracle (t.eval (pairWord (fstWord e) (sndWord e)).length) V
    (pairWord (fstWord e) (sndWord e))).getD false

private def npCenEntValidVal (V : LutzProg) (t w : PolyBound) (m : ℕ) : LutzVal → Bool
  | .word e => npCenEntValid V t w m e
  | _ => false

/-- Oracle-free verifier checking that a chain witness encodes `c` distinct strings of length `≤ m`
together with valid `NP` witnesses for `A`. -/
private def npCenVerProg (V : LutzProg) (w : PolyBound) : LutzProg :=
  let mcP : LutzProg := .prim .fstWordOp
  let mP : LutzProg := .comp (.comp mcP (.prim .fstWordOp)) (.prim .wordToNat)
  let cP : LutzProg := .comp (.comp mcP (.prim .sndWordOp)) (.prim .wordToNat)
  let esP : LutzProg := .comp (.prim .sndWordOp) unpackWordChainProg
  let lenOk : LutzProg := .comp (.mkPair (.comp esP (.prim .listLen)) cP) (.prim .natEq)
  let ssP : LutzProg := .comp (.mkPair (.constVal .nil) esP)
    (listMapProg (.comp (.prim .snd) (.prim .fstWordOp)))
  let ndOk : LutzProg := .comp ssP (.prim .listNodup)
  let allOk : LutzProg := .comp (.mkPair mP esP) (listAllProg (npCenEntProg V w))
  .ite lenOk (.ite ndOk allOk (.constVal (.bool false))) (.constVal (.bool false))

private theorem isOracleFree_npCenVerProg {V : LutzProg} (hV : isOracleFree V = true) (w : PolyBound) :
    isOracleFree (npCenVerProg V w) = true := by
  simp only [npCenVerProg, npCenEntProg, isOracleFree, isOracleFree_unpackWordChainProg,
    isOracleFree_listMapProg, isOracleFree_listAllProg, isOracleFree_polyEvalProg, hV, Bool.and_self]

private def npCenEntBud (t w : PolyBound) : PolyBound :=
  (t.comp s2MaxLenB).add
    ((PolyBound.const (2 * (w.k + 2) ^ 2 + 8 * (Nat.log2 w.c + 4) + 160)).mul (PolyBound.linear 20))

private theorem npCenEntBud_ge (t w : PolyBound) (n : ℕ) :
    t.eval (s2MaxLenB.eval n) + 2 * (w.k + 2) ^ 2 * (20 * (n + 1)) +
      8 * (Nat.log2 w.c + 4) * (20 * (n + 1)) + 160 * (20 * (n + 1)) ≤
      (npCenEntBud t w).eval n := by
  have ha := (t.comp s2MaxLenB).le_add
    ((PolyBound.const (2 * (w.k + 2) ^ 2 + 8 * (Nat.log2 w.c + 4) + 160)).mul (PolyBound.linear 20)) n
  have hc := t.le_comp s2MaxLenB n
  have hm := poly_const_mul_lin_eval (2 * (w.k + 2) ^ 2 + 8 * (Nat.log2 w.c + 4) + 160) 20 n
  rw [mul_add_dist3] at hm
  dsimp only [npCenEntBud]; omega

private theorem eval_npCenEntProg {V : LutzProg} {t w : PolyBound}
    (htot : ∀ z : Word, ∃ b : Bool, runBool emptyOracle (t.eval z.length) V z = some b)
    (m n : ℕ) (e : Word) (hlogm : Nat.log2 m ≤ n) (hel : e.length ≤ n) :
    ∃ r, evalProg (totalOracle emptyOracle) ((npCenEntBud t w).eval n)
      (npCenEntProg V w) (.pair (.nat m) (.word e)) =
      some (.done (.bool (npCenEntValid V t w m e)), r) := by
  set s := fstWord e
  set u := sndWord e
  have hsl : s.length ≤ n := (fstWord_length_le e).trans hel
  have hul : u.length ≤ n := (sndWord_length_le e).trans hel
  have hlogs : Nat.log2 s.length ≤ n := (Nat.log2_le_self _).trans hsl
  have hlogu : Nat.log2 u.length ≤ n := (Nat.log2_le_self _).trans hul
  have hent_ge := npCenEntBud_ge t w n
  have hsu_len : (pairWord s u).length ≤ s2MaxLenB.eval n := pairWord_length_le_s2MaxLenB hsl hul
  let O := totalOracle emptyOracle
  have hm_op := ep_fst O (.nat m) (.word e)
  have he_op := ep_snd O (.nat m) (.word e)
  obtain ⟨rs, hs⟩ := evalProg_comp_spec he_op (ep_fstWordOp O e)
  obtain ⟨ru, hu⟩ := evalProg_comp_spec he_op (ep_sndWordOp O e)
  obtain ⟨rsl, hsl'⟩ := evalProg_comp_spec hs (ep_wordLen O s)
  obtain ⟨rokS, hokS⟩ := evalProg_mkPair_comp_spec hsl' hm_op (ep_natLe O s.length m)
  have hfc := ep_constBool O false (.pair (.nat m) (.word e))
  let okU_P : LutzProg := .comp (.mkPair (.comp (.comp (.prim .snd) (.prim .sndWordOp)) (.prim .wordLen))
    (.comp (.comp (.comp (.prim .snd) (.prim .fstWordOp)) (.prim .wordLen)) (polyEvalProg w))) (.prim .natLe)
  let suP : LutzProg := .comp (.mkPair (.comp (.prim .snd) (.prim .fstWordOp))
    (.comp (.prim .snd) (.prim .sndWordOp))) (.prim .pairWordOp)
  by_cases hsok : s.length ≤ m
  · simp only [hsok, decide_true] at hokS
    obtain ⟨rul, hul'⟩ := evalProg_comp_spec hu (ep_wordLen O u)
    obtain ⟨rpw, hpw⟩ := evalProg_polyEval_comp w hsl hsl'
    obtain ⟨rokU, hokU⟩ := evalProg_mkPair_comp_spec hul' hpw
      (ep_natLe O u.length (w.eval s.length))
    have hlogw_le : Nat.log2 (w.eval s.length) ≤ (w.k + 2) ^ 2 * (20 * (n + 1)) + Nat.log2 w.c + 1 := by
      have hk1 : w.k * (s.length + 2) ≤ (w.k + 2) ^ 2 * (20 * (n + 1)) :=
        Nat.mul_le_mul (two_le_sq_succ_two w.k) (by omega)
      have hl := log2_polyEval_le w s.length
      change Nat.log2 (w.eval s.length) ≤ w.k * (s.length + 2) + Nat.log2 w.c + 1 at hl
      omega
    have h2w : 2 * (w.k + 2) ^ 2 * (20 * (n + 1)) =
        (w.k + 2) ^ 2 * (20 * (n + 1)) + (w.k + 2) ^ 2 * (20 * (n + 1)) := by
      rw [Nat.mul_assoc 2, ← Nat.two_mul]
    have hwk_n12 : (w.k + 2) ^ 2 * (n + 12) ≤ (w.k + 2) ^ 2 * (20 * (n + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have hc2 : 2 * (8 * (Nat.log2 w.c + 4)) ≤ 8 * (Nat.log2 w.c + 4) * (20 * (n + 1)) := by
      rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    by_cases huok : u.length ≤ w.eval s.length
    · simp only [huok, decide_true] at hokU
      obtain ⟨rsu, hsu⟩ := evalProg_mkPair_comp_spec hs hu (ep_pairWordOp O s u)
      obtain ⟨bv, hbv⟩ := htot (pairWord s u)
      have hrun := hbv; unfold runBool runVal at hrun
      cases hev : evalProg O (t.eval (pairWord s u).length) V (.word (pairWord s u)) with
      | none => rw [hev] at hrun; cases hrun
      | some pv =>
        rcases pv with ⟨resv, rv'⟩; rw [hev] at hrun
        cases resv with
        | need _ => cases hrun
        | done valv =>
          cases valv with
          | bool bb =>
            simp only [Option.some.injEq] at hrun; subst hrun
            obtain ⟨rv, hv⟩ := evalProg_comp_spec hsu hev
            obtain ⟨ri2, hi2⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hokU hv
            obtain ⟨ri1, hi1⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hokS hi2
            have htm : t.eval (pairWord s u).length ≤ t.eval (s2MaxLenB.eval n) := t.eval_mono hsu_len
            have hval : npCenEntValid V t w m e = bb := by
              dsimp only [s, u] at hbv hsok huok
              simp only [npCenEntValid, hsok, huok, decide_true, Bool.true_and, hbv, Option.getD_some]
            rw [hval]
            exact ⟨_, evalProg_mono (g₂ := (npCenEntBud t w).eval n) (by
              dsimp only [s, u] at *
              rw [h2w] at hent_ge
              simp only [valSize, pairWord_length] at *; omega) hi1⟩
          | _ => cases hrun
    · simp only [huok, decide_false] at hokU
      obtain ⟨ri2, hi2⟩ := evalProg_ite_false_spec (T := .comp suP V) hokU hfc
      obtain ⟨ri1, hi1⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hokS hi2
      have hval : npCenEntValid V t w m e = false := by
        simp only [npCenEntValid]; dsimp only [s, u] at hsok huok
        simp only [hsok, huok, decide_true, decide_false, Bool.true_and, Bool.false_and]
      rw [hval]
      exact ⟨_, evalProg_mono (g₂ := (npCenEntBud t w).eval n) (by
        dsimp only [s, u] at *
        rw [h2w] at hent_ge
        simp only [valSize] at *; omega) hi1⟩
  · simp only [hsok, decide_false] at hokS
    obtain ⟨ri1, hi1⟩ := evalProg_ite_false_spec
      (T := .ite okU_P (.comp suP V) (.constVal (.bool false))) hokS hfc
    have hval : npCenEntValid V t w m e = false := by
      simp only [npCenEntValid]; dsimp only [s] at hsok
      simp only [hsok, decide_false, Bool.false_and]
    rw [hval]
    exact ⟨_, evalProg_mono (g₂ := (npCenEntBud t w).eval n) (by
      dsimp only [s, u] at hsl hul hlogs hlogu ⊢; simp only [valSize]; omega) hi1⟩

private def npCenVerBud (t w : PolyBound) : PolyBound :=
  ((PolyBound.linear 2).mul ((npCenEntBud t w).add (PolyBound.linear 80))).add
    ((PolyBound.const 600).mul ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))))

private theorem eval_npCenVerProg {V : LutzProg} {t w : PolyBound}
    (htot : ∀ z : Word, ∃ b : Bool, runBool emptyOracle (t.eval z.length) V z = some b)
    (m c : ℕ) (chainW : Word) :
    let z := pairWord (pairWord (natToWord m) (natToWord c)) chainW
    let es := decodeWordChain chainW
    ∃ r, evalProg (totalOracle emptyOracle) ((npCenVerBud t w).eval z.length)
      (npCenVerProg V w) (.word z) =
      some (.done (.bool (decide (es.length = c) &&
        decide ((es.map fstWord).Nodup) && es.reverse.all (npCenEntValid V t w m))), r) := by
  dsimp only
  set z := pairWord (pairWord (natToWord m) (natToWord c)) chainW
  set es := decodeWordChain chainW
  have hchl : chainW.length ≤ z.length := by simpa only [z, sndWord_pairWord] using sndWord_length_le z
  have hmcl : (pairWord (natToWord m) (natToWord c)).length ≤ z.length := by
    simpa only [z, fstWord_pairWord] using fstWord_length_le z
  have hes_len := decodeWordChain_len_bounds chainW
  have hval_es : valSize (.list (es.reverse.map LutzVal.word)) ≤ 2 * z.length + 2 :=
    (decodeWordChain_valSize_le chainW).trans (by omega)
  have hml : (natToWord m).length ≤ z.length := by
    have h1 := fstWord_length_le z; have h2 := fstWord_length_le (fstWord z)
    rw [show fstWord z = pairWord (natToWord m) (natToWord c) from fstWord_pairWord _ _, fstWord_pairWord] at h2
    omega
  have hcl : (natToWord c).length ≤ z.length := by
    have h1 := fstWord_length_le z; have h2 := sndWord_length_le (fstWord z)
    rw [show fstWord z = pairWord (natToWord m) (natToWord c) from fstWord_pairWord _ _, sndWord_pairWord] at h2
    omega
  have hlogm : Nat.log2 m ≤ z.length := by
    have hlt := wordToNat_lt_two_pow_succ (natToWord m)
    rw [wordToNat_natToWord] at hlt
    by_cases hm0 : m = 0
    · subst hm0; rw [log2_zero]; exact Nat.zero_le _
    · have := (Nat.log2_lt hm0).mpr hlt; omega
  have hlogc : Nat.log2 c ≤ (natToWord c).length := by
    have hlt := wordToNat_lt_two_pow_succ (natToWord c)
    rw [wordToNat_natToWord] at hlt
    by_cases hc0 : c = 0
    · subst hc0; rw [log2_zero]; exact Nat.zero_le _
    · have := (Nat.log2_lt hc0).mpr hlt; omega
  have hlen_es : es.length ≤ z.length := hes_len.1.trans hchl
  have hloges : Nat.log2 es.length ≤ z.length := (Nat.log2_le_self _).trans hlen_es
  set Z3 := (z.length + 1) ^ 3
  have hZ1 : z.length + 1 ≤ Z3 := Nat.le_self_pow (by omega) _
  have hZ2 : (z.length + 1) ^ 2 ≤ Z3 := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have hZ1_2 : z.length + 1 ≤ (z.length + 1) ^ 2 := Nat.le_self_pow (by omega) _
  have hbud_ge : 2 * (z.length + 1) * ((npCenEntBud t w).eval z.length + 80 * (z.length + 1)) +
      4800 * Z3 ≤ (npCenVerBud t w).eval z.length := by
    have ha := ((PolyBound.linear 2).mul ((npCenEntBud t w).add (PolyBound.linear 80))).le_add
      ((PolyBound.const 600).mul ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2)))) z.length
    have hm1 := (PolyBound.linear 2).eval_mul ((npCenEntBud t w).add (PolyBound.linear 80)) z.length
    have ha1 := (npCenEntBud t w).le_add (PolyBound.linear 80) z.length
    have hm2 := (PolyBound.const 600).eval_mul
      ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))) z.length
    have hl2 := poly_lin_eval 2 z.length
    have hl80 := poly_lin_eval 80 z.length
    have hc600 := poly_const_eval 600 z.length
    have h1 : 2 * (z.length + 1) * ((npCenEntBud t w).eval z.length + 80 * (z.length + 1)) ≤
        ((PolyBound.linear 2).mul ((npCenEntBud t w).add (PolyBound.linear 80))).eval z.length := by
      rw [← hm1, hl2]; exact Nat.mul_le_mul_left _ (by rw [← hl80]; exact ha1)
    have h2 : ((PolyBound.const 600).mul ((PolyBound.linear 2).mul
        ((PolyBound.linear 2).mul (PolyBound.linear 2)))).eval z.length = 4800 * Z3 := by
      rw [← hm2, hc600, poly_mul3_lin2_eval, ← Nat.mul_assoc]
    dsimp only [npCenVerBud]; omega
  let O := totalOracle emptyOracle
  have hmc := ep_fstWordOp O z
  have hch := ep_sndWordOp O z
  rw [show fstWord z = pairWord (natToWord m) (natToWord c) from fstWord_pairWord _ _] at hmc
  rw [show sndWord z = chainW from sndWord_pairWord _ _] at hch
  obtain ⟨rmw, hmw⟩ := evalProg_comp_spec hmc (ep_fstWordOp O (pairWord (natToWord m) (natToWord c)))
  rw [fstWord_pairWord] at hmw
  obtain ⟨rmn, hmn⟩ := evalProg_comp_spec hmw (ep_wordToNat O (natToWord m))
  rw [wordToNat_natToWord] at hmn
  obtain ⟨rcw, hcw⟩ := evalProg_comp_spec hmc (ep_sndWordOp O (pairWord (natToWord m) (natToWord c)))
  rw [sndWord_pairWord] at hcw
  obtain ⟨rcn, hcn⟩ := evalProg_comp_spec hcw (ep_wordToNat O (natToWord c))
  rw [wordToNat_natToWord] at hcn
  obtain ⟨runp, hunp⟩ := eval_unpackWordChainProg O chainW
  obtain ⟨res_r, hes_ev⟩ := evalProg_comp_spec hch hunp
  have hes_ev' : evalProg O (90 * (z.length + 1) ^ 2)
      (.comp (.prim .sndWordOp) unpackWordChainProg) (.word z) =
      some (.done (.list (es.reverse.map .word)), _) :=
    evalProg_mono (g₂ := 90 * (z.length + 1) ^ 2) (by
      have hsq : (chainW.length + 1) ^ 2 ≤ (z.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hpos : 1 ≤ (z.length + 1) ^ 2 := Nat.one_le_pow 2 (z.length + 1) (Nat.succ_pos _)
      omega) hes_ev
  obtain ⟨rlen, hlen⟩ := evalProg_comp_spec hes_ev' (ep_listLen O (es.reverse.map .word))
  rw [List.length_map, List.length_reverse] at hlen
  obtain ⟨rlok, hlok⟩ := evalProg_mkPair_comp_spec hlen hcn (ep_natEq O es.length c)
  have hfc := ep_constBool O false (.word z)
  let esP : LutzProg := .comp (.prim .sndWordOp) unpackWordChainProg
  let ssP : LutzProg := .comp (.mkPair (.constVal .nil) esP)
    (listMapProg (.comp (.prim .snd) (.prim .fstWordOp)))
  let ndOk : LutzProg := .comp ssP (.prim .listNodup)
  let allOk : LutzProg := .comp (.mkPair (.comp (.comp (.prim .fstWordOp) (.prim .fstWordOp)) (.prim .wordToNat)) esP)
    (listAllProg (npCenEntProg V w))
  by_cases hlen_eq : es.length = c
  · simp only [hlen_eq, decide_true, Bool.true_and] at hlok ⊢
    have hfstMap : ∀ v ∈ es.reverse.map LutzVal.word,
        ∃ r, evalProg O (2 * z.length + 8) (.comp (.prim .snd) (.prim .fstWordOp)) (.pair .nil v) =
          some (.done (match v with | .word e => .word (fstWord e) | _ => .nil), r) := by
      intro v hv; rcases List.mem_map.mp hv with ⟨e, he, rfl⟩
      have hel : e.length ≤ z.length := (hes_len.2 e (List.mem_reverse.mp he)).trans hchl
      have hfl : (fstWord e).length ≤ z.length := (fstWord_length_le e).trans hel
      obtain ⟨rf, hf⟩ := evalProg_comp_spec (ep_snd O .nil (.word e)) (ep_fstWordOp O e)
      exact ⟨_, evalProg_mono (g₂ := 2 * z.length + 8) (by simp only [valSize]; omega) hf⟩
    have hM : ∀ v ∈ es.reverse.map LutzVal.word,
        valSize (match v with | .word e => .word (fstWord e) | _ => .nil) ≤ z.length + 2 := by
      intro v hv; rcases List.mem_map.mp hv with ⟨e, he, rfl⟩
      have hel : e.length ≤ z.length := (hes_len.2 e (List.mem_reverse.mp he)).trans hchl
      have hfl : (fstWord e).length ≤ z.length := (fstWord_length_le e).trans hel
      simp only [valSize]; omega
    obtain ⟨rmap, hmap⟩ := eval_listMapProg hfstMap hM
    obtain ⟨rmp, hmp⟩ := evalProg_mkPair_spec (ep_constNil O (.word z)) hes_ev'
    obtain ⟨rss, hss⟩ := evalProg_comp_spec hmp hmap
    have hss_eq : ((es.reverse.map LutzVal.word).map
        (fun v => match v with | .word e => .word (fstWord e) | _ => .nil)).reverse =
        (es.map fstWord).map LutzVal.word := by
      rw [List.map_map, ← List.map_reverse, List.reverse_reverse, List.map_map]; rfl
    rw [hss_eq] at hss
    obtain ⟨rnd, hnd⟩ := evalProg_comp_spec hss (ep_listNodup O ((es.map fstWord).map .word))
    have hnd_iff : ((es.map fstWord).map LutzVal.word).Nodup ↔ (es.map fstWord).Nodup :=
      List.nodup_map_iff (fun _ _ h => LutzVal.word.inj h)
    rw [decide_eq_decide.mpr hnd_iff] at hnd
    have hss_sz : valSize (.list ((es.map fstWord).map LutzVal.word)) ≤ 3 * (z.length + 1) ^ 2 := by
      have h1 := valSizeList_map_le (es.map fstWord) LutzVal.word (z.length + 1) fun s hs => by
        rcases List.mem_map.mp hs with ⟨e, he, rfl⟩
        have hel : e.length ≤ z.length := (hes_len.2 e he).trans hchl
        have hfl : (fstWord e).length ≤ z.length := (fstWord_length_le e).trans hel
        simp only [valSize]; omega
      have hmul : (es.map fstWord).length * (z.length + 2) ≤ (z.length + 1) * (2 * (z.length + 1)) :=
        Nat.mul_le_mul (by simp only [List.length_map]; omega) (by omega)
      have hsq : (z.length + 1) * (2 * (z.length + 1)) = 2 * (z.length + 1) ^ 2 := by
        rw [Nat.mul_left_comm, ← Nat.pow_two, Nat.mul_comm 2]
      have hpos : 1 ≤ (z.length + 1) ^ 2 := Nat.one_le_pow 2 (z.length + 1) (Nat.succ_pos _)
      have heq : (es.map fstWord).length * (z.length + 1 + 1) = (es.map fstWord).length * (z.length + 2) := rfl
      simp only [valSize]; omega
    obtain ⟨rnd', hnd'⟩ : ∃ r, evalProg O (600 * Z3) ndOk (.word z) =
        some (.done (.bool (decide (es.map fstWord).Nodup)), r) := by
      have hlen_m : (es.reverse.map LutzVal.word).length ≤ z.length := by
        simp only [List.length_map, List.length_reverse]; exact hlen_es
      have hmul1 : (es.reverse.map LutzVal.word).length * (z.length + 2 + 1) ≤ 3 * (z.length + 1) ^ 2 := by
        have h := Nat.mul_le_mul (show (es.reverse.map LutzVal.word).length ≤ z.length + 1 by omega)
          (show z.length + 2 + 1 ≤ 3 * (z.length + 1) by omega)
        rw [Nat.mul_left_comm, ← Nat.pow_two] at h; exact h
      have hmul2 : ((es.reverse.map LutzVal.word).length + 1) *
          (2 * z.length + 8 + 20 * (valSize .nil + valSize (.list (es.reverse.map LutzVal.word)) +
            (es.reverse.map LutzVal.word).length * (z.length + 2 + 1) + (z.length + 2)) + 60) ≤
          (z.length + 1) * (300 * (z.length + 1) ^ 2) :=
        Nat.mul_le_mul (by omega) (by simp only [valSize] at hval_es ⊢; omega)
      have hcube : (z.length + 1) * (300 * (z.length + 1) ^ 2) = 300 * Z3 := by
        dsimp only [Z3]; rw [Nat.mul_left_comm, Nat.mul_comm (z.length + 1) ((z.length + 1) ^ 2),
          ← Nat.pow_succ, show Nat.succ 2 = 3 from rfl]
      exact ⟨_, evalProg_mono (g₂ := 600 * Z3)
        (by simp only [valSize] at hval_es hss_sz hmul2 ⊢; omega) hnd⟩
    by_cases hndok : (es.map fstWord).Nodup
    · simp only [hndok, decide_true, Bool.true_and] at hnd' ⊢
      have hall_body : ∀ v ∈ es.reverse.map LutzVal.word,
          ∃ r, evalProg O ((npCenEntBud t w).eval z.length) (npCenEntProg V w) (.pair (.nat m) v) =
            some (.done (.bool (npCenEntValidVal V t w m v)), r) := by
        intro v hv; rcases List.mem_map.mp hv with ⟨e, he, rfl⟩
        exact eval_npCenEntProg htot m z.length e hlogm ((hes_len.2 e (List.mem_reverse.mp he)).trans hchl)
      obtain ⟨rall, hall⟩ := eval_listAllProg hall_body
      obtain ⟨rm2, hm2⟩ := evalProg_mkPair_spec hmn hes_ev'
      obtain ⟨ra, ha⟩ := evalProg_comp_spec hm2 hall
      have hall_eq : (es.reverse.map LutzVal.word).all (npCenEntValidVal V t w m) =
          es.reverse.all (npCenEntValid V t w m) := by
        induction es.reverse with
        | nil => rfl
        | cons a as ih => rw [List.map_cons, List.all_cons, List.all_cons, ih]; rfl
      rw [hall_eq] at ha
      obtain ⟨ri2, hi2⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hnd' ha
      obtain ⟨ri1, hi1⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hlok hi2
      have hlen_m : (es.reverse.map LutzVal.word).length ≤ z.length := by
        simp only [List.length_map, List.length_reverse]; exact hlen_es
      have hmul_a : ((es.reverse.map LutzVal.word).length + 1) *
          ((npCenEntBud t w).eval z.length +
            20 * (valSize (.nat m) + valSize (.list (es.reverse.map LutzVal.word))) + 60) ≤
          2 * (z.length + 1) * ((npCenEntBud t w).eval z.length + 80 * (z.length + 1)) := by
        have h2 : 2 * (z.length + 1) * ((npCenEntBud t w).eval z.length + 80 * (z.length + 1)) =
            (z.length + 1) * (2 * (npCenEntBud t w).eval z.length + 160 * (z.length + 1)) := by
          rw [Nat.mul_assoc 2, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm 2 (z.length + 1),
              Nat.mul_left_comm 2 (z.length + 1) (80 * _), ← Nat.mul_assoc 2 80, ← Nat.mul_add]
        rw [h2]; exact Nat.mul_le_mul (by omega) (by simp only [valSize] at hval_es ⊢; omega)
      exact ⟨_, evalProg_mono (g₂ := (npCenVerBud t w).eval z.length)
        (by simp only [valSize] at hval_es hss_sz hmul_a ⊢; omega) hi1⟩
    · simp only [hndok, decide_false, Bool.false_and] at hnd' ⊢
      obtain ⟨ri2, hi2⟩ := evalProg_ite_false_spec (T := allOk) hnd' hfc
      obtain ⟨ri1, hi1⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hlok hi2
      exact ⟨_, evalProg_mono (g₂ := (npCenVerBud t w).eval z.length)
        (by simp only [valSize] at hval_es ⊢; omega) hi1⟩
  · simp only [hlen_eq, decide_false, Bool.false_and] at hlok ⊢
    obtain ⟨ri1, hi1⟩ := evalProg_ite_false_spec (T := .ite ndOk allOk (.constVal (.bool false))) hlok hfc
    exact ⟨_, evalProg_mono (g₂ := (npCenVerBud t w).eval z.length)
      (by simp only [valSize] at hval_es ⊢; omega) hi1⟩

/-- Step program for `sparse_inter_inNP_subset_censusSparse`: state is
`.pair (.pair (.nat k) (.nat acc)) (.pair (.nat m) (.pair (.nat bud) (.nat wit)))`.
Queries `joinOracle A satOracle (true :: satQ m (k + 1))` and increments `k` and `acc`. -/
private def npCenLoopStepProg (verCode : ℕ) : LutzProg :=
  let st : LutzProg := .prim .fst
  let cfg : LutzProg := .prim .snd
  let kP : LutzProg := .comp st (.prim .fst)
  let accP : LutzProg := .comp st (.prim .snd)
  let mP : LutzProg := .comp cfg (.prim .fst)
  let budP : LutzProg := .comp (.comp cfg (.prim .snd)) (.prim .fst)
  let witP : LutzProg := .comp (.comp cfg (.prim .snd)) (.prim .snd)
  let k1P : LutzProg := .comp (.mkPair kP (.constVal (.nat 1))) (.prim .natAdd)
  let argP : LutzProg := .comp (.mkPair (.comp mP (.prim .natToWord)) (.comp k1P (.prim .natToWord)))
    (.prim .pairWordOp)
  let qW : LutzProg := .comp (.mkPair (.constVal (.bool true)) (satQueryBuildProg verCode argP budP witP))
    (.prim .wordCons)
  let accNext : LutzProg := .ite (.comp qW .query)
    (.comp (.mkPair accP (.constVal (.nat 1))) (.prim .natAdd)) accP
  .mkPair (.mkPair k1P accNext) cfg

/-- Every sparse `NP` language is census-sparse: its cumulative census is computable in `FP^{SAT}`
(and hence in `FP^{A ⊕ SAT}`). -/
theorem sparse_inter_inNP_subset_censusSparse {A : Lang}
    (hS : IsSparse A) (hNP : InNP emptyOracle A) : IsCensusSparse A := by
  refine ⟨hS, ?_⟩
  rcases hS with ⟨p, hp⟩
  rcases inNP_emptyOracle_exists_oracleFree hNP with ⟨V, t, w, hfreeV, htotV, hspecV⟩
  let verP := npCenVerProg V w
  let verCode := encodeProg verP
  have hfreeVer : isOracleFree verP = true := isOracleFree_npCenVerProg hfreeV w
  let maxC : PolyBound := (PolyBound.linear 1).mul p
  let maxEntLen : PolyBound := ((PolyBound.linear 2).add w).add (PolyBound.const 2)
  let witB : PolyBound := (((PolyBound.const 2).mul maxEntLen).add (PolyBound.const 2)).mul maxC
  let mcMax : PolyBound := ((PolyBound.linear 4).add ((PolyBound.const 2).mul maxC)).add (PolyBound.const 8)
  let zMax : PolyBound := (((PolyBound.const 2).mul mcMax).add witB).add (PolyBound.const 4)
  let budB : PolyBound := (npCenVerBud t w).comp zMax
  let satQ (m c : ℕ) : Word :=
    pairWord (natToWord verCode) (pairWord (pairWord (natToWord m) (natToWord c))
      (pairWord (List.replicate (budB.eval m) true) (List.replicate (witB.eval m) true)))
  have hmaxC_ge : ∀ m, (m + 1) * p.eval m ≤ maxC.eval m := by
    intro m; have hm := (PolyBound.linear 1).eval_mul p m
    have hl1 := poly_lin_eval 1 m
    rw [Nat.one_mul] at hl1; dsimp only [maxC]; rw [← hm, hl1]
  have hnatLen : ∀ k, (natToWord k).length ≤ k + 1 := fun k =>
    (natToWord_length_le k).trans (Nat.le_succ k)
  have hsatQ_iff : ∀ m c, c ≤ maxC.eval m → (satOracle (satQ m c) = true ↔ c ≤ census A m) := by
    intro m c hc
    rw [satOracle_spec]
    simp only [verCode, decodeProg_encodeProg, List.length_replicate]
    have hmc_le : (pairWord (natToWord m) (natToWord c)).length ≤ mcMax.eval m := by
      have h1 := hnatLen m; have h2 := hnatLen c
      have ha1 := ((PolyBound.linear 4).add ((PolyBound.const 2).mul maxC)).le_add (PolyBound.const 8) m
      have ha2 := (PolyBound.linear 4).le_add ((PolyBound.const 2).mul maxC) m
      have hm2 := (PolyBound.const 2).eval_mul maxC m
      have hl4 := poly_lin_eval 4 m
      have hc2 := poly_const_eval 2 m
      have hc8 := poly_const_eval 8 m
      simp only [pairWord_length]; dsimp only [mcMax]; rw [hc2] at hm2; omega
    constructor
    · rintro ⟨chainW, hch_le, r, hev⟩
      have hch_tot : evalProg (totalOracle emptyOracle) (budB.eval m) verP
          (.word (pairWord (pairWord (natToWord m) (natToWord c)) chainW)) =
          some (.done (.bool true), r) := by
        rw [evalProg_oracleFree (lookupTable []) (totalOracle emptyOracle) _ hfreeVer] at hev; exact hev
      set z := pairWord (pairWord (natToWord m) (natToWord c)) chainW
      have hz_le : z.length ≤ zMax.eval m := by
        have ha1 := (((PolyBound.const 2).mul mcMax).add witB).le_add (PolyBound.const 4) m
        have ha2 := ((PolyBound.const 2).mul mcMax).le_add witB m
        have hm2 := (PolyBound.const 2).eval_mul mcMax m
        have hc2 := poly_const_eval 2 m
        have hc4 := poly_const_eval 4 m
        have hz_len : z.length = 2 * (pairWord (natToWord m) (natToWord c)).length +
            chainW.length + 1 := pairWord_length _ _
        dsimp only [zMax]; rw [hc2] at hm2; omega
      have hbud_le : (npCenVerBud t w).eval z.length ≤ budB.eval m :=
        ((npCenVerBud t w).eval_mono hz_le).trans ((npCenVerBud t w).le_comp zMax m)
      obtain ⟨rv, hv⟩ := eval_npCenVerProg htotV m c chainW
      have hv' := evalProg_mono hbud_le hv
      rw [hch_tot] at hv'
      simp only [Option.some.injEq, Prod.mk.injEq, EvalRes.done.injEq, LutzVal.bool.injEq] at hv'
      have hok := hv'.1.symm
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
      rcases hok with ⟨⟨hlen_eq, hnd⟩, hall⟩
      set S := (decodeWordChain chainW).map fstWord
      have hsub : ∀ s ∈ S, s ∈ (allWordsUpTo m).filter A := by
        intro s hs; rcases List.mem_map.mp hs with ⟨e, he, rfl⟩
        have hent := hall e (List.mem_reverse.mpr he)
        simp only [npCenEntValid, Bool.and_eq_true, decide_eq_true_eq] at hent
        rcases hent with ⟨⟨hsl, hul⟩, hvrun⟩
        obtain ⟨bv, hbv⟩ := htotV (pairWord (fstWord e) (sndWord e))
        rw [hbv, Option.getD_some] at hvrun
        have hAs : A (fstWord e) = true := (hspecV (fstWord e)).mpr ⟨sndWord e, hul, by rw [hbv, hvrun]⟩
        exact List.mem_filter.mpr ⟨(mem_allWordsUpTo_iff m _).mpr hsl, hAs⟩
      have hle := nodup_length_le_of_subset hnd hsub
      rw [length_filter_allWordsUpTo] at hle
      simp only [S, List.length_map] at hle; omega
    · intro hcle
      set L0 := ((allWordsUpTo m).filter A).take c
      have hL0_len : L0.length = c := by
        simp only [L0, List.length_take, length_filter_allWordsUpTo]; omega
      have hL0_nd : L0.Nodup := (allWordsUpTo_nodup m |>.filter A).take
      have hex_u : ∀ s ∈ L0, ∃ u : Word, u.length ≤ w.eval s.length ∧
          runBool emptyOracle (t.eval (pairWord s u).length) V (pairWord s u) = some true := fun s hs =>
        (hspecV s).mp (List.mem_filter.mp (List.mem_of_mem_take hs)).2
      let mkE (s : Word) : Word :=
        if hs : s ∈ L0 then pairWord s (hex_u s hs).choose else []
      let es : List Word := L0.map mkE
      have hes_len : es.length = c := by simp only [es, List.length_map, hL0_len]
      have hes_fst : es.map fstWord = L0 := by
        simp only [es, List.map_map]
        have : ∀ s ∈ L0, (fstWord ∘ mkE) s = s := fun s hs => by
          simp only [Function.comp_apply, mkE, hs, ↓reduceDIte, fstWord_pairWord]
        exact (List.map_congr_left fun s hs => this s hs).trans (List.map_id L0)
      have hent_le : ∀ e ∈ es, e.length ≤ maxEntLen.eval m := by
        intro e he; rcases List.mem_map.mp he with ⟨s, hs, rfl⟩
        have hsl : s.length ≤ m := (mem_allWordsUpTo_iff m s).mp (List.mem_filter.mp (List.mem_of_mem_take hs)).1
        have hul : (hex_u s hs).choose.length ≤ w.eval m :=
          (hex_u s hs).choose_spec.1.trans (w.eval_mono hsl)
        have ha1 := ((PolyBound.linear 2).add w).le_add (PolyBound.const 2) m
        have ha2 := (PolyBound.linear 2).le_add w m
        have hl2 := poly_lin_eval 2 m
        have hc2 := poly_const_eval 2 m
        have hmk : mkE s = pairWord s (hex_u s hs).choose := by simp only [mkE, hs, ↓reduceDIte]
        rw [hmk, pairWord_length]; dsimp only [maxEntLen]; omega
      have hch_le : (encodeWordChain es).length ≤ witB.eval m := by
        have h1 := encodeWordChain_length_le (maxEntLen.eval m) es hent_le
        have hm := (((PolyBound.const 2).mul maxEntLen).add (PolyBound.const 2)).eval_mul maxC m
        have ha := ((PolyBound.const 2).mul maxEntLen).le_add (PolyBound.const 2) m
        have hm2 := (PolyBound.const 2).eval_mul maxEntLen m
        have hc2 := poly_const_eval 2 m
        have h2 : 2 * maxEntLen.eval m + 1 ≤
            (((PolyBound.const 2).mul maxEntLen).add (PolyBound.const 2)).eval m := by
          rw [hc2] at hm2; omega
        dsimp only [witB]; rw [← hm]; exact h1.trans (Nat.mul_le_mul h2 (by omega))
      set z := pairWord (pairWord (natToWord m) (natToWord c)) (encodeWordChain es)
      have hz_le : z.length ≤ zMax.eval m := by
        have ha1 := (((PolyBound.const 2).mul mcMax).add witB).le_add (PolyBound.const 4) m
        have ha2 := ((PolyBound.const 2).mul mcMax).le_add witB m
        have hm2 := (PolyBound.const 2).eval_mul mcMax m
        have hc2 := poly_const_eval 2 m
        have hc4 := poly_const_eval 4 m
        have hz_len : z.length = 2 * (pairWord (natToWord m) (natToWord c)).length +
            (encodeWordChain es).length + 1 := pairWord_length _ _
        dsimp only [zMax]; rw [hc2] at hm2; omega
      have hbud_le : (npCenVerBud t w).eval z.length ≤ budB.eval m :=
        ((npCenVerBud t w).eval_mono hz_le).trans ((npCenVerBud t w).le_comp zMax m)
      obtain ⟨rv, hv⟩ := eval_npCenVerProg htotV m c (encodeWordChain es)
      have hall_t : es.reverse.all (npCenEntValid V t w m) = true := by
        rw [List.all_eq_true]
        intro e he; rcases List.mem_map.mp (List.mem_reverse.mp he) with ⟨s, hs, rfl⟩
        have hsl : s.length ≤ m := (mem_allWordsUpTo_iff m s).mp (List.mem_filter.mp (List.mem_of_mem_take hs)).1
        have hu1 := (hex_u s hs).choose_spec.1
        have hu2 := (hex_u s hs).choose_spec.2
        simp only [npCenEntValid, mkE, hs, ↓reduceDIte, fstWord_pairWord, sndWord_pairWord,
          hsl, hu1, decide_true, Bool.true_and, hu2, Option.getD_some]
      rw [decodeWordChain_encodeWordChain, hes_len, hes_fst, hall_t] at hv
      simp only [decide_true, hL0_nd, Bool.true_and] at hv
      have hv' := evalProg_mono hbud_le hv
      rw [evalProg_oracleFree (totalOracle emptyOracle) (lookupTable []) _ hfreeVer] at hv'
      exact ⟨encodeWordChain es, hch_le, _, hv'⟩
  -- Build the `FP^{A ⊕ SAT}` census loop over `k = 0 .. maxC.eval m - 1`:
  let initP : LutzProg :=
    .mkPair (.constVal (.pair (.nat 0) (.nat 0)))
      (.mkPair (.prim .wordLen)
        (.mkPair (.comp (.prim .wordLen) (polyEvalProg budB)) (.comp (.prim .wordLen) (polyEvalProg witB))))
  let progC : LutzProg :=
    .comp (.comp initP (.iter (.comp (.comp (.prim .snd) (.prim .fst)) (polyEvalProg maxC))
      (npCenLoopStepProg verCode)))
      (.comp (.prim .fst) (.prim .snd))
  let stepB : PolyBound :=
    (((PolyBound.const 120).mul budB).add ((PolyBound.const 120).mul witB)).add
      (((PolyBound.const 120).mul maxC).add ((PolyBound.linear 120).add
        (PolyBound.const (120 * (natToWord verCode).length + 1200))))
  let polyCost : PolyBound :=
    ((PolyBound.const (4 * (budB.k + 2) ^ 2 + 4 * (witB.k + 2) ^ 2 + 4 * (maxC.k + 2) ^ 2 +
      16 * (Nat.log2 budB.c + Nat.log2 witB.c + Nat.log2 maxC.c + 12) + 400)).mul (PolyBound.linear 20))
  let totB : PolyBound :=
    (((maxC.add (PolyBound.const 2)).mul (stepB.add (PolyBound.const 20))).add polyCost).mul (PolyBound.const 4)
  refine ⟨progC, totB, fun m => ?_⟩
  let O := totalOracle (joinOracle A satOracle)
  let cfg : LutzVal := .pair (.nat m) (.pair (.nat (budB.eval m)) (.nat (witB.eval m)))
  have hcm_le : census A m ≤ maxC.eval m := (census_le_of_sparse hp m).trans (hmaxC_ge m)
  have hlogm : Nat.log2 m ≤ m := Nat.log2_le_self _
  have hlogbud : Nat.log2 (budB.eval m) ≤ budB.eval m := Nat.log2_le_self _
  have hlogwit : Nat.log2 (witB.eval m) ≤ witB.eval m := Nat.log2_le_self _
  have hlogmax : Nat.log2 (maxC.eval m) ≤ maxC.eval m := Nat.log2_le_self _
  have hcfg_sz : valSize cfg ≤ m + budB.eval m + witB.eval m + 10 := by
    simp only [cfg, valSize]; omega
  have hstep_ge : 120 * budB.eval m + 120 * witB.eval m + 120 * maxC.eval m + 120 * (m + 1) +
      120 * (natToWord verCode).length + 1200 ≤ stepB.eval m := by
    have ha1 := (((PolyBound.const 120).mul budB).add ((PolyBound.const 120).mul witB)).le_add
      (((PolyBound.const 120).mul maxC).add ((PolyBound.linear 120).add
        (PolyBound.const (120 * (natToWord verCode).length + 1200)))) m
    have ha2 := ((PolyBound.const 120).mul budB).le_add ((PolyBound.const 120).mul witB) m
    have ha3 := ((PolyBound.const 120).mul maxC).le_add
      ((PolyBound.linear 120).add (PolyBound.const (120 * (natToWord verCode).length + 1200))) m
    have ha4 := (PolyBound.linear 120).le_add (PolyBound.const (120 * (natToWord verCode).length + 1200)) m
    have hm1 := (PolyBound.const 120).eval_mul budB m
    have hm2 := (PolyBound.const 120).eval_mul witB m
    have hm3 := (PolyBound.const 120).eval_mul maxC m
    have hc120 := poly_const_eval 120 m
    have hl120 := poly_lin_eval 120 m
    have hcc := poly_const_eval (120 * (natToWord verCode).length + 1200) m
    dsimp only [stepB]; rw [hc120] at hm1 hm2 hm3; omega
  have hstep : ∀ k < maxC.eval m,
      ∃ r, evalProg O (stepB.eval m) (npCenLoopStepProg verCode)
        (.pair (.pair (.nat k) (.nat (min k (census A m)))) cfg) =
        some (.done (.pair (.pair (.nat (k + 1)) (.nat (min (k + 1) (census A m)))) cfg), r) := by
    intro k hk
    set stVal := LutzVal.pair (.pair (.nat k) (.nat (min k (census A m)))) cfg
    have hlogk : Nat.log2 k ≤ maxC.eval m := (Nat.log2_le_self _).trans (by omega)
    have hlogk1 : Nat.log2 (k + 1) ≤ maxC.eval m := (Nat.log2_le_self _).trans (by omega)
    have hloga : Nat.log2 (min k (census A m)) ≤ maxC.eval m := (Nat.log2_le_self _).trans (by omega)
    have hloga1 : Nat.log2 (min k (census A m) + 1) ≤ maxC.eval m := (Nat.log2_le_self _).trans (by omega)
    have hfst := ep_fst O (.pair (.nat k) (.nat (min k (census A m)))) cfg
    have hsnd := ep_snd O (.pair (.nat k) (.nat (min k (census A m)))) cfg
    obtain ⟨rk, hkP⟩ := evalProg_comp_spec hfst (ep_fst O (.nat k) (.nat (min k (census A m))))
    obtain ⟨ra, haP⟩ := evalProg_comp_spec hfst (ep_snd O (.nat k) (.nat (min k (census A m))))
    obtain ⟨rm, hmP⟩ := evalProg_comp_spec hsnd (ep_fst O (.nat m) (.pair (.nat (budB.eval m)) (.nat (witB.eval m))))
    obtain ⟨rc2, hc2P⟩ := evalProg_comp_spec hsnd (ep_snd O (.nat m) (.pair (.nat (budB.eval m)) (.nat (witB.eval m))))
    obtain ⟨rbud, hbudP⟩ := evalProg_comp_spec hc2P (ep_fst O (.nat (budB.eval m)) (.nat (witB.eval m)))
    obtain ⟨rwit, hwitP⟩ := evalProg_comp_spec hc2P (ep_snd O (.nat (budB.eval m)) (.nat (witB.eval m)))
    have h1c := ep_constNat O 1 stVal
    have htc := ep_constBool O true stVal
    obtain ⟨rk1, hk1⟩ := evalProg_mkPair_comp_spec hkP h1c (ep_natAdd O k 1)
    obtain ⟨rmw, hmw⟩ := evalProg_comp_spec hmP (ep_natToWord O m)
    obtain ⟨rk1w, hk1w⟩ := evalProg_comp_spec hk1 (ep_natToWord O (k + 1))
    obtain ⟨rarg, harg⟩ := evalProg_mkPair_comp_spec hmw hk1w
      (ep_pairWordOp O (natToWord m) (natToWord (k + 1)))
    obtain ⟨rsq, hsq⟩ := eval_satQueryBuildProg harg hbudP hwitP
    obtain ⟨rqw, hqw⟩ := evalProg_mkPair_comp_spec htc hsq
      (ep_wordCons O true (satQ m (k + 1)))
    have hq0 := evalProg_query_spec (joinOracle A satOracle) (true :: satQ m (k + 1))
    obtain ⟨rq, hq⟩ := evalProg_comp_spec hqw hq0
    simp only [joinOracle] at hq
    have hlen_mw := hnatLen m
    have hlen_k1w := hnatLen (k + 1)
    have hsat_len : (satQ m (k + 1)).length ≤ 2 * (natToWord verCode).length +
        4 * (m + 1) + 2 * (k + 1) + 2 * budB.eval m + witB.eval m + 12 := by
      simp only [satQ, pairWord_length, List.length_replicate]; omega
    by_cases hlt : k + 1 ≤ census A m
    · have hst : satOracle (satQ m (k + 1)) = true := (hsatQ_iff m (k + 1) (by omega)).mpr hlt
      rw [hst] at hq
      have hmin_eq : min (k + 1) (census A m) = min k (census A m) + 1 := by omega
      obtain ⟨ra1, ha1⟩ := evalProg_mkPair_comp_spec haP h1c
        (ep_natAdd O (min k (census A m)) 1)
      obtain ⟨ri, hi⟩ := evalProg_ite_true_spec (F := .comp (.prim .fst) (.prim .snd)) hq ha1
      obtain ⟨rm1, hm1⟩ := evalProg_mkPair_spec hk1 hi
      obtain ⟨rm2, hm2⟩ := evalProg_mkPair_spec hm1 hsnd
      rw [hmin_eq]
      exact ⟨_, evalProg_mono (g₂ := stepB.eval m)
        (by simp only [valSize, pairWord_length, List.length_replicate, log2_one]
              at hcfg_sz hsat_len ⊢; omega) hm2⟩
    · have hsf : satOracle (satQ m (k + 1)) = false :=
        Bool.eq_false_iff.mpr fun ht => hlt ((hsatQ_iff m (k + 1) (by omega)).mp ht)
      rw [hsf] at hq
      have hmin_eq : min (k + 1) (census A m) = min k (census A m) := by omega
      obtain ⟨ri, hi⟩ := evalProg_ite_false_spec
        (T := .comp (.mkPair (.comp (.prim .fst) (.prim .snd)) (.constVal (.nat 1))) (.prim .natAdd)) hq haP
      obtain ⟨rm1, hm1⟩ := evalProg_mkPair_spec hk1 hi
      obtain ⟨rm2, hm2⟩ := evalProg_mkPair_spec hm1 hsnd
      rw [hmin_eq]
      exact ⟨_, evalProg_mono (g₂ := stepB.eval m)
        (by simp only [valSize, pairWord_length, List.length_replicate, log2_one]
              at hcfg_sz hsat_len ⊢; omega) hm2⟩
  let stF : ℕ → LutzVal := fun j => .pair (.pair (.nat j) (.nat (min j (census A m)))) cfg
  have hiter := evalIter_step_chain (f := stF) (B := stepB.eval m) (m₀ := maxC.eval m)
    (fun k hk => hstep k hk)
  obtain ⟨rit, hit⟩ := hiter (maxC.eval m) (le_refl _) 0 (by omega)
  simp only [Nat.zero_add] at hit
  dsimp only [stF] at hit
  rw [Nat.min_eq_right hcm_le] at hit
  have hinit0 := evalProg_constVal_spec O (.pair (.nat 0) (.nat 0)) (.word (List.replicate m true))
  have hwl := ep_wordLen O (List.replicate m true)
  rw [List.length_replicate] at hwl
  obtain ⟨rb_ev, hb_ev⟩ := evalProg_polyEval_comp budB (le_refl m) hwl
  obtain ⟨rw_ev, hw_ev⟩ := evalProg_polyEval_comp witB (le_refl m) hwl
  obtain ⟨rm1, hm1⟩ := evalProg_mkPair_spec hb_ev hw_ev
  obtain ⟨rm2, hm2⟩ := evalProg_mkPair_spec hwl hm1
  obtain ⟨rin, hin⟩ := evalProg_mkPair_spec hinit0 hm2
  set initSt := LutzVal.pair (.pair (.nat 0) (.nat 0)) cfg
  have hsnd0 := ep_snd O (.pair (.nat 0) (.nat 0)) cfg
  obtain ⟨rm0, hm0⟩ := evalProg_comp_spec hsnd0 (ep_fst O (.nat m) (.pair (.nat (budB.eval m)) (.nat (witB.eval m))))
  obtain ⟨rcnt, hcnt⟩ := evalProg_polyEval_comp maxC (le_refl m) hm0
  obtain ⟨rloop, hloop⟩ := evalProg_iter_spec hcnt hit
  have hrf := ep_fst O (.pair (.nat (maxC.eval m)) (.nat (census A m))) cfg
  have hrs := ep_snd O (.nat (maxC.eval m)) (.nat (census A m))
  obtain ⟨rext, hext⟩ := evalProg_comp_spec hrf hrs
  obtain ⟨rc1, hc1⟩ := evalProg_comp_spec hin hloop
  obtain ⟨rfin, hfin⟩ := evalProg_comp_spec hc1 hext
  have htot_ge : 4 * ((maxC.eval m + 2) * (stepB.eval m + 20) + polyCost.eval m) ≤ totB.eval m := by
    have hm1 := (((maxC.add (PolyBound.const 2)).mul (stepB.add (PolyBound.const 20))).add polyCost).eval_mul
      (PolyBound.const 4) m
    have ha1 := ((maxC.add (PolyBound.const 2)).mul (stepB.add (PolyBound.const 20))).le_add polyCost m
    have hm2 := (maxC.add (PolyBound.const 2)).eval_mul (stepB.add (PolyBound.const 20)) m
    have ha2 := maxC.le_add (PolyBound.const 2) m
    have ha3 := stepB.le_add (PolyBound.const 20) m
    have hc4 := poly_const_eval 4 m
    have hc2 := poly_const_eval 2 m
    have hc20 := poly_const_eval 20 m
    have hmul : (maxC.eval m + 2) * (stepB.eval m + 20) ≤
        ((maxC.add (PolyBound.const 2)).mul (stepB.add (PolyBound.const 20))).eval m := by
      rw [← hm2]; exact Nat.mul_le_mul (by rw [← hc2]; exact ha2) (by rw [← hc20]; exact ha3)
    rw [← hm1, hc4, Nat.mul_comm 4]
    exact Nat.mul_le_mul_right 4 ((Nat.add_le_add_right hmul _).trans ha1)
  have hpc_ge : (budB.k + 2) ^ 2 * (m + 12) + (witB.k + 2) ^ 2 * (m + 12) +
      (maxC.k + 2) ^ 2 * (m + 12) + 8 * (Nat.log2 budB.c + 4) + 8 * (Nat.log2 witB.c + 4) +
      8 * (Nat.log2 maxC.c + 4) + 400 * (m + 1) ≤ polyCost.eval m := by
    have hm := poly_const_mul_lin_eval (4 * (budB.k + 2) ^ 2 + 4 * (witB.k + 2) ^ 2 + 4 * (maxC.k + 2) ^ 2 +
      16 * (Nat.log2 budB.c + Nat.log2 witB.c + Nat.log2 maxC.c + 12) + 400) 20 m
    have hpc_eq : polyCost.eval m =
        4 * (budB.k + 2) ^ 2 * (20 * (m + 1)) + 4 * (witB.k + 2) ^ 2 * (20 * (m + 1)) +
        4 * (maxC.k + 2) ^ 2 * (20 * (m + 1)) +
        16 * (Nat.log2 budB.c + Nat.log2 witB.c + Nat.log2 maxC.c + 12) * (20 * (m + 1)) +
        400 * (20 * (m + 1)) := by
      dsimp only [polyCost]
      rw [hm, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    have hmul80 (X : ℕ) : X * (m + 12) ≤ 4 * X * (20 * (m + 1)) := by
      have h := Nat.mul_le_mul_left X (show m + 12 ≤ 80 * (m + 1) by omega)
      have heq : X * (80 * (m + 1)) = 4 * X * (20 * (m + 1)) := by
        rw [show (80 : ℕ) = 4 * 20 from rfl, Nat.mul_assoc 4 20 (m + 1),
            ← Nat.mul_assoc X 4 (20 * (m + 1)), Nat.mul_comm X 4]
      omega
    have h1 := hmul80 ((budB.k + 2) ^ 2)
    have h2 := hmul80 ((witB.k + 2) ^ 2)
    have h3 := hmul80 ((maxC.k + 2) ^ 2)
    have h4 : 8 * (Nat.log2 budB.c + 4) + 8 * (Nat.log2 witB.c + 4) + 8 * (Nat.log2 maxC.c + 4) ≤
        16 * (Nat.log2 budB.c + Nat.log2 witB.c + Nat.log2 maxC.c + 12) * (20 * (m + 1)) := by
      have := Nat.le_mul_of_pos_right (16 * (Nat.log2 budB.c + Nat.log2 witB.c + Nat.log2 maxC.c + 12))
        (show 0 < 20 * (m + 1) by omega)
      omega
    have h5 : 400 * (m + 1) ≤ 400 * (20 * (m + 1)) := Nat.mul_le_mul_left 400 (by omega)
    have h123 : (budB.k + 2) ^ 2 * (m + 12) + (witB.k + 2) ^ 2 * (m + 12) +
        (maxC.k + 2) ^ 2 * (m + 12) ≤
        4 * (budB.k + 2) ^ 2 * (20 * (m + 1)) + 4 * (witB.k + 2) ^ 2 * (20 * (m + 1)) +
        4 * (maxC.k + 2) ^ 2 * (20 * (m + 1)) :=
      Nat.add_le_add (Nat.add_le_add h1 h2) h3
    have h45 : 8 * (Nat.log2 budB.c + 4) + 8 * (Nat.log2 witB.c + 4) + 8 * (Nat.log2 maxC.c + 4) +
        400 * (m + 1) ≤
        16 * (Nat.log2 budB.c + Nat.log2 witB.c + Nat.log2 maxC.c + 12) * (20 * (m + 1)) +
        400 * (20 * (m + 1)) :=
      Nat.add_le_add h4 h5
    rw [hpc_eq]
    have hsum := Nat.add_le_add h123 h45
    simp only [Nat.add_assoc] at hsum ⊢
    exact hsum
  have hlogc_m : Nat.log2 (census A m) ≤ maxC.eval m := (Nat.log2_le_self _).trans hcm_le
  have hstep_pos : stepB.eval m ≤ (maxC.eval m + 2) * (stepB.eval m + 20) := by
    have h1 : 1 * (stepB.eval m + 20) ≤ (maxC.eval m + 2) * (stepB.eval m + 20) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hm_it : maxC.eval m * (stepB.eval m + 1) ≤ (maxC.eval m + 2) * (stepB.eval m + 20) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hfin' := evalProg_mono (g₂ := totB.eval m)
    (by simp only [valSize, log2_zero] at hcfg_sz ⊢; omega) hfin
  unfold runNat runVal; dsimp only [progC]; rw [hfin']

/-- Every sparse language lies in `P/poly` (encoding the polynomial list of accepted strings
at each length `n` directly as the advice string `α_n`). -/
theorem lutz97_sparse_subset_ppoly {A : Lang} (hS : IsSparse A) : InPPoly A := by
  rcases hS with ⟨p, hp⟩
  let V : LutzProg :=
    .comp (.mkPair (.prim .fstWordOp) (.comp (.prim .sndWordOp) unpackWordChainProg)) (.prim .listMem)
  have hfreeV : isOracleFree V = true := by
    simp only [V, isOracleFree, isOracleFree_unpackWordChainProg, Bool.and_self]
  let aB : PolyBound := ((PolyBound.linear 2).add (PolyBound.const 2)).mul p
  let zB : PolyBound := ((PolyBound.linear 2).add aB).add (PolyBound.const 2)
  let tB : PolyBound := (PolyBound.const 120).mul ((zB.add (PolyBound.const 2)).mul (zB.add (PolyBound.const 2)))
  refine ⟨V, tB, aB, hfreeV, fun n => ?_⟩
  let S := (wordsOfLen n).filter A
  let α := encodeWordChain S
  have hα_le : α.length ≤ aB.eval n := by
    have h1 := encodeWordChain_length_le n S fun s hs => by
      have := (mem_wordsOfLen_iff n s).mp (List.mem_filter.mp hs).1; omega
    have hm := ((PolyBound.linear 2).add (PolyBound.const 2)).eval_mul p n
    have ha := (PolyBound.linear 2).le_add (PolyBound.const 2) n
    have hl2 := poly_lin_eval 2 n
    have hc2 := poly_const_eval 2 n
    dsimp only [aB]; rw [← hm]; exact h1.trans (Nat.mul_le_mul (by omega) (hp n))
  refine ⟨α, hα_le, fun x hxl => ?_⟩
  let z := pairWord x α
  have hz_le : z.length ≤ zB.eval n := by
    have ha1 := ((PolyBound.linear 2).add aB).le_add (PolyBound.const 2) n
    have ha2 := (PolyBound.linear 2).le_add aB n
    have hl2 := poly_lin_eval 2 n
    have hc2 := poly_const_eval 2 n
    simp only [z, pairWord_length]; dsimp only [zB]; omega
  let O := totalOracle emptyOracle
  have hx := ep_fstWordOp O z
  have hα := ep_sndWordOp O z
  rw [show fstWord z = x from fstWord_pairWord _ _] at hx
  rw [show sndWord z = α from sndWord_pairWord _ _] at hα
  obtain ⟨ru, hu⟩ := eval_unpackWordChainProg O α
  rw [decodeWordChain_encodeWordChain] at hu
  obtain ⟨rc, hc⟩ := evalProg_comp_spec hα hu
  obtain ⟨rm, hm⟩ := evalProg_mkPair_comp_spec hx hc
    (ep_listMem O (.word x) (S.reverse.map .word))
  have hmem_iff : (LutzVal.word x ∈ S.reverse.map LutzVal.word) ↔ A x = true := by
    simp only [S, List.mem_map, LutzVal.word.injEq, exists_eq_right, List.mem_reverse,
      List.mem_filter, mem_wordsOfLen_iff, hxl, true_and]
  have hval_S : valSize (.list (S.reverse.map LutzVal.word)) ≤ 2 * α.length + 2 := by
    simpa only [α, decodeWordChain_encodeWordChain] using decodeWordChain_valSize_le α
  have htb_ge : 120 * (z.length + 2) ^ 2 ≤ tB.eval n := by
    have hm1 := (PolyBound.const 120).eval_mul ((zB.add (PolyBound.const 2)).mul (zB.add (PolyBound.const 2))) n
    have hm2 := (zB.add (PolyBound.const 2)).eval_mul (zB.add (PolyBound.const 2)) n
    have ha := zB.le_add (PolyBound.const 2) n
    have hc120 := poly_const_eval 120 n
    have hc2 := poly_const_eval 2 n
    have hsq : (z.length + 2) ^ 2 ≤ ((zB.add (PolyBound.const 2)).eval n) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    dsimp only [tB]; rw [← hm1, hc120, ← hm2, ← sq]; exact Nat.mul_le_mul_left 120 hsq
  have hα_z : α.length ≤ z.length := by simp only [z, pairWord_length]; omega
  have hx_z : x.length ≤ z.length := by simp only [z, pairWord_length]; omega
  have hsq1 : (α.length + 1) ^ 2 ≤ (z.length + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hlin1 : z.length + 2 ≤ (z.length + 2) ^ 2 := Nat.le_self_pow (by omega) _
  have hm' := evalProg_mono (g₂ := tB.eval n) (by simp only [valSize] at hval_S ⊢; omega) hm
  have hdec : decide (LutzVal.word x ∈ S.reverse.map LutzVal.word) = A x := by
    cases hAx : A x with
    | true => exact decide_eq_true (hmem_iff.mpr hAx)
    | false => exact decide_eq_false fun h => by rw [hmem_iff.mp h] at hAx; cases hAx
  rw [hdec] at hm'
  unfold runBool runVal; dsimp only [V]; rw [hm']

end PNP.Lutz97
