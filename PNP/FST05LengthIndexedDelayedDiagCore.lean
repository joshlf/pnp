/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.FST05SemanticPromiseModelCore

/-!
# Backwards Length-Indexed Delayed Diagonalization Core

This module builds the unified backwards length-indexed delayed-diagonalization engine underlying
the semantic time hierarchies of Lance Fortnow, Rahul Santhanam, and Luca Trevisan,
*"Hierarchies for Semantic Classes"* (*37th ACM STOC '05*, pp. 348–355,
`doi:10.1145/1060590.1060642`), generalized via `K`-ary length-indexed trees to arbitrary constant
advice widths and polynomial time bounds:

1. **Zero-Padding and Clocked Arithmetic Helpers (`Section 1`):**
   - Proves `bitsOf_bitsVal_add` and `bitsOf_bitsVal_append_add`, allowing `TapeSpec.bitsNat`
     to zero-pad inputs inside `AdvProg` in linear time.
   - Implements clocked `bitsValSliceStmt`, `powConstStmt`, and `powRegStmt` with exact step
     bounds and register-frame preservation.
2. **`K`-ary Length-Indexed Tree Stage Geometry (`Section 2`):**
   - Partitions input lengths into pairwise disjoint stages `i` (`triUnpair i = (pCode, c)`), each
     carrying a depth-`R_i` `K`-ary tree (`K = max 2 (2^k)`, jump exponent `d = 2 * K^a`) whose
     level `r` (`0 ≤ r < R_i`) consists of `K^(R_i - r)` lengths `S(i, r) + K * j + a_code`
     mapping upward to `S(i, r + 1) + j` with `k`-bit advice `bitsOf k a_code`, and whose single
     top length `stageTop k a i = S(i, R_i)` satisfies `bruteBudget pCode n_0 (t_i n_0) ≤ S(i, R_i)`
     for every level-`0` length `n_0`.
3. **Clocked Stage Scanner and Concrete Diagonalizer (`Section 3`):**
   - Implements `triUnpairStmt` and `stageScanStmt` with capped exponent checks (`e < Nat.size N`),
     running in `O((Nat.size N + 1)^3) ⊆ O(N)` steps with zero exponential blowup.
   - Constructs the concrete `AdvProg` `diagProg S k a`, single-bit advice `diagAdvice S k a`,
     and diagonal language `diagLang S k a`.
4. **Unified Semantic Hierarchy Theorem (`Section 4`):**
   - Proves `diagProg_in_semantic_poly_one_bit` (`InSemanticPolyClass S (treeTargetExp k a) 1`)
     and `diagProg_not_in_smaller_k_bit` (`¬ InSemanticPolyClass S a k`) via backwards advice-guided
     tree induction from the root `S(i, R_i)` to a level-`0` leaf `n_0`, yielding
     `fst05_unified_semantic_hierarchy_k_vs_1`: for every `SemanticSpec S`, every `k : Nat`,
     and every `1 ≤ a`, `treeTargetExp k a ≤ b`, `∃ L ∈ 𝒞_S(n^b)/1 \ 𝒞_S(n^a)/k`.
-/

set_option autoImplicit false

namespace PNP.FST05LengthIndexedDelayedDiagCore

open PNP.FST05SemanticPromiseModelCore

/-! ## Section 1: Zero-Padding and Clocked Bit/Exponentiation Helpers -/

section ClockedHelpers

/-- `bitsOf n 0` is the all-`false` word of length `n`. -/
@[simp] theorem bitsOf_zero_eq_replicate : ∀ n : Nat, bitsOf n 0 = List.replicate n false
  | 0 => rfl
  | n + 1 => by
      simp [bitsOf, List.replicate_succ, bitsOf_zero_eq_replicate n]

/-- Encoding `bitsVal x` into `x.length + d` bits yields `x` padded with `d` trailing `false` bits. -/
theorem bitsOf_bitsVal_add : ∀ (x : Word) (d : Nat),
    bitsOf (x.length + d) (bitsVal x) = x ++ List.replicate d false
  | [], d => by simp [bitsVal, bitsOf_zero_eq_replicate]
  | b :: bs, d => by
      have hlen : (b :: bs).length + d = (bs.length + d) + 1 := by simp; omega
      rw [hlen]
      simp only [bitsOf, bitsVal, List.cons_append]
      cases b with
      | false =>
          simp [bitsOf_bitsVal_add bs d]
      | true =>
          have hm : (1 + 2 * bitsVal bs) % 2 = 1 := by omega
          have hd : (1 + 2 * bitsVal bs) / 2 = bitsVal bs := by omega
          simp [hm, hd, bitsOf_bitsVal_add bs d]

/-- Splitting `bitsOf (a + b) (u + v * 2 ^ a)` when `u < 2 ^ a` recovers `bitsOf a u ++ bitsOf b v`. -/
theorem bitsOf_add_mul_pow2 : ∀ (a b u v : Nat), u < 2 ^ a →
    bitsOf (a + b) (u + v * 2 ^ a) = bitsOf a u ++ bitsOf b v
  | 0, b, u, v, hu => by
      have hu0 : u = 0 := by simpa using hu
      subst hu0; simp [bitsOf]
  | a + 1, b, u, v, hu => by
      have hlen : (a + 1) + b = (a + b) + 1 := by omega
      rw [hlen]
      have hpow : 2 ^ (a + 1) = 2 ^ a * 2 := by rw [pow_succ]
      have hmul : v * 2 ^ (a + 1) = (v * 2 ^ a) * 2 := by rw [hpow, Nat.mul_assoc]
      have hmod : (u + v * 2 ^ (a + 1)) % 2 = u % 2 := by
        rw [hmul, Nat.add_mul_mod_self_right]
      have hdiv : (u + v * 2 ^ (a + 1)) / 2 = u / 2 + v * 2 ^ a := by
        rw [hmul, Nat.add_mul_div_right _ _ (by decide)]
      have hu' : u / 2 < 2 ^ a := by rw [hpow] at hu; omega
      simp only [bitsOf, hmod, hdiv, List.cons_append]
      rw [bitsOf_add_mul_pow2 a b (u / 2) v hu']

/-- Encoding `bitsVal x + bitsVal y * 2 ^ x.length` into `x.length + y.length + d` bits yields
`x ++ y ++ 0^d`. -/
theorem bitsOf_bitsVal_append_add (x y : Word) (d : Nat) :
    bitsOf (x.length + y.length + d) (bitsVal x + bitsVal y * 2 ^ x.length) =
      x ++ y ++ List.replicate d false := by
  rw [Nat.add_assoc, bitsOf_add_mul_pow2 x.length (y.length + d) (bitsVal x) (bitsVal y)
      (bitsVal_lt_two_pow x), bitsOf_bitsVal, bitsOf_bitsVal_add, List.append_assoc]

/-- Elementary quadratic-to-linear domination for `Nat.size`: `(Nat.size n + 1) ^ 2 ≤ 16 * (n + 1)`. -/
theorem size_add_one_sq_le (n : Nat) : (Nat.size n + 1) ^ 2 ≤ 16 * (n + 1) := by
  have haux : ∀ s : Nat, (s + 1) ^ 2 ≤ 16 * (2 ^ (s - 1)) := by
    intro s
    induction s with
    | zero => decide
    | succ m ih =>
        cases m with
        | zero => decide
        | succ k =>
            cases k with
            | zero => decide
            | succ j =>
                have hk : (j + 3) ^ 2 ≤ 16 * 2 ^ (j + 1) := ih
                have hstep : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by rw [pow_succ']
                have hlin : (j + 4) ^ 2 ≤ 2 * (j + 3) ^ 2 := by
                  have h1 : (j + 4) ^ 2 = j * j + 8 * j + 16 := by ring
                  have h2 : 2 * (j + 3) ^ 2 = 2 * (j * j) + 12 * j + 18 := by ring
                  omega
                have hsub : j + 1 + 1 + 1 - 1 = j + 2 := by omega
                have hadd : j + 1 + 1 + 1 + 1 = j + 4 := by omega
                rw [hsub, hadd, hstep]
                omega
  cases hn : Nat.size n with
  | zero => simp; omega
  | succ m =>
      have hge : 2 ^ m ≤ n := Nat.lt_size.mp (show m < Nat.size n by omega)
      have hs := haux (m + 1)
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub] at hs
      omega

/-- Clocked statement computing `bitsVal ((x.drop (regs offR)).take (regs lenR))` into `outR`
using loop index `idxR`, when `regs offR + regs lenR ≤ x.length`. -/
def bitsValSliceStmt (offR lenR outR idxR : Nat) : Stmt :=
  .seq (.assign outR (.const 0))
    (.loop (.reg lenR) idxR
      (.assign outR
        (.bin .add
          (.bin .mul (.const 2) (.reg outR))
          (.bitX (.bin .sub (.bin .add (.reg offR) (.reg lenR)) (.bin .add (.reg idxR) (.const 1)))))))

/-- Exact specification and linear step bound `15 * regs lenR + 2` for `bitsValSliceStmt`. -/
theorem bitsValSliceStmt_spec (offR lenR outR idxR : Nat)
    (hdist : offR ≠ outR ∧ offR ≠ idxR ∧ lenR ≠ outR ∧ lenR ≠ idxR ∧ outR ≠ idxR)
    (x α w r : Word) (regs : Nat → Nat) (budget : Nat)
    (hbound : regs offR + regs lenR ≤ x.length)
    (hb : 15 * regs lenR + 2 ≤ budget) :
    ∃ regs' : Nat → Nat,
      RunsTo (bitsValSliceStmt offR lenR outR idxR) x α w r regs budget regs' (15 * regs lenR + 2) ∧
      regs' outR = bitsVal ((x.drop (regs offR)).take (regs lenR)) ∧
      (∀ u, u ≠ outR → u ≠ idxR → regs' u = regs u) := by
  set off := regs offR
  set m := regs lenR
  set sl := (x.drop off).take m
  have hslLen : sl.length = m := by simp [sl]; omega
  rcases runsTo_assign_const outR 0 x α w r regs budget (by omega) with
    ⟨_, rem1, hle1, hex1, hrem1⟩
  set regs0 := Function.update regs outR 0
  have hevLen : evalExpr x α w r regs0 (.reg lenR) = m := by
    simp [evalExpr, regs0, Function.update_of_ne hdist.2.2.1, m]
  let Inv : Nat → (Nat → Nat) → Prop := fun j rg =>
    rg outR = bitsVal (sl.drop (m - j)) ∧ ∀ u, u ≠ outR → u ≠ idxR → rg u = regs u
  rcases runsTo_loop_inv (Inv := Inv) (regs₀ := regs0) (bound := .reg lenR) (idxReg := idxR)
    (body := .assign outR
      (.bin .add
        (.bin .mul (.const 2) (.reg outR))
        (.bitX (.bin .sub (.bin .add (.reg offR) (.reg lenR)) (.bin .add (.reg idxR) (.const 1))))))
    (x := x) (α := α) (w := w) (r := r) (budget := rem1) (stepCost := 12)
    ⟨by simp [regs0, show sl.drop m = [] from List.drop_eq_nil_of_le (by omega), bitsVal],
     fun u hu _ => Function.update_of_ne hu _ _⟩
    (by simp only [Expr.cost, hevLen]; omega)
    (by
      intro idx b' rg hidx ⟨hout, hfr⟩ hb' _
      have hidxm : idx < m := by rwa [hevLen] at hidx
      set rgI := Function.update rg idxR idx
      have ha := runsTo_assign outR
        (.bin .add
          (.bin .mul (.const 2) (.reg outR))
          (.bitX (.bin .sub (.bin .add (.reg offR) (.reg lenR)) (.bin .add (.reg idxR) (.const 1)))))
        x α w r rgI b' (by simp [Expr.cost]; omega)
      refine ⟨_, by simpa [Expr.cost] using ha, ?_, ?_⟩
      · have hfrOff : rgI offR = off := by
          simp [rgI, Function.update_of_ne hdist.2.1, hfr offR hdist.1 hdist.2.1, off]
        have hfrLen : rgI lenR = m := by
          simp [rgI, Function.update_of_ne hdist.2.2.2.1, hfr lenR hdist.2.2.1 hdist.2.2.2.1, m]
        have hfrOut : rgI outR = bitsVal (sl.drop (m - idx)) := by
          simp [rgI, Function.update_of_ne hdist.2.2.2.2, hout]
        have hpos : off + m - (idx + 1) = off + (m - (idx + 1)) := by omega
        have hltX : off + (m - (idx + 1)) < x.length := by omega
        have hltSl : m - (idx + 1) < sl.length := by omega
        have hget : sl[m - (idx + 1)] = x[off + (m - (idx + 1))] := by
          simp [sl, List.getElem_take, List.getElem_drop]
        have hdrop : sl.drop (m - (idx + 1)) = sl[m - (idx + 1)] :: sl.drop (m - idx) := by
          have heq : m - (idx + 1) + 1 = m - idx := by omega
          rw [← heq]
          exact List.drop_eq_getElem_cons hltSl
        simp only [Function.update_self, evalExpr, evalBinOp, rgI, Function.update_self,
                   hfrOff, hfrLen, hfrOut, hpos, List.getElem?_eq_getElem hltX, Option.getD_some,
                   ← hget, hdrop, bitsVal]
        cases sl[m - (idx + 1)] <;> simp; omega
      · intro u huo hui
        simp [rgI, Function.update_of_ne huo, Function.update_of_ne hui, hfr u huo hui]) with
    ⟨regsF, ⟨_, rem2, hle2, hex2, hrem2⟩, houtF, hfrF⟩
  refine ⟨regsF, ⟨hb, rem2, Nat.le_trans hle2 hle1, ?_, ?_⟩, ?_, hfrF⟩
  · unfold bitsValSliceStmt
    rw [execStmt, hex1]; dsimp only; rw [hex2]
  · simp only [Expr.cost, hevLen] at hrem2; omega
  · simpa [hevLen, sl] using houtF

/-- Clocked statement computing `(regs baseR) ^ e` into `outR` using loop counter `idxR`. -/
def powConstStmt (e : Nat) (baseR outR idxR : Nat) : Stmt :=
  .seq (.assign outR (.const 1))
    (.loop (.const e) idxR (.assign outR (.bin .mul (.reg outR) (.reg baseR))))

/-- Exact specification and constant step bound `5 * e + 2` for `powConstStmt`. -/
theorem powConstStmt_spec (e baseR outR idxR : Nat)
    (h1 : baseR ≠ outR) (h2 : baseR ≠ idxR) (h3 : outR ≠ idxR)
    (x α w r : Word) (regs : Nat → Nat) (budget : Nat)
    (hb : 5 * e + 2 ≤ budget) :
    ∃ regs' : Nat → Nat,
      RunsTo (powConstStmt e baseR outR idxR) x α w r regs budget regs' (5 * e + 2) ∧
      regs' outR = (regs baseR) ^ e ∧
      (∀ u, u ≠ outR → u ≠ idxR → regs' u = regs u) := by
  set b := regs baseR
  rcases runsTo_assign_const outR 1 x α w r regs budget (by omega) with
    ⟨_, rem1, hle1, hex1, hrem1⟩
  set regs0 := Function.update regs outR 1
  rcases runsTo_loop_inv
    (Inv := fun j rg => rg outR = b ^ j ∧ ∀ u, u ≠ outR → u ≠ idxR → rg u = regs u)
    (regs₀ := regs0) (bound := .const e) (idxReg := idxR)
    (body := .assign outR (.bin .mul (.reg outR) (.reg baseR)))
    (x := x) (α := α) (w := w) (r := r) (budget := rem1) (stepCost := 3)
    ⟨by simp [regs0], fun u hu _ => Function.update_of_ne hu _ _⟩
    (by simp [Expr.cost, evalExpr]; omega)
    (by
      intro idx b' rg _ ⟨hout, hfr⟩ hb' _
      have ha := runsTo_assign outR (.bin .mul (.reg outR) (.reg baseR))
        x α w r (Function.update rg idxR idx) b' (by simp [Expr.cost]; omega)
      refine ⟨_, by simpa [Expr.cost] using ha, ?_, ?_⟩
      · simp only [Function.update_self, evalExpr, evalBinOp, Function.update_of_ne h3,
                   Function.update_of_ne h2, hout, hfr baseR h1 h2, b, pow_succ]
      · intro u huo hui
        simp [Function.update_of_ne huo, Function.update_of_ne hui, hfr u huo hui]) with
    ⟨regsF, ⟨_, rem2, hle2, hex2, hrem2⟩, houtF, hfrF⟩
  refine ⟨regsF, ⟨hb, rem2, Nat.le_trans hle2 hle1, ?_, ?_⟩, ?_, hfrF⟩
  · unfold powConstStmt; rw [execStmt, hex1]; dsimp only; rw [hex2]
  · simp [Expr.cost, evalExpr] at hrem2; omega
  · simpa [evalExpr, b] using houtF

/-- Clocked statement computing `base ^ (regs expR)` into `outR` using loop counter `idxR`. -/
def powRegStmt (base expR outR idxR : Nat) : Stmt :=
  .seq (.assign outR (.const 1))
    (.loop (.reg expR) idxR (.assign outR (.bin .mul (.const base) (.reg outR))))

/-- Exact specification and step bound `5 * regs expR + 2` for `powRegStmt`. -/
theorem powRegStmt_spec (base expR outR idxR : Nat)
    (h1 : expR ≠ outR) (_h2 : expR ≠ idxR) (h3 : outR ≠ idxR)
    (x α w r : Word) (regs : Nat → Nat) (budget : Nat)
    (hb : 5 * regs expR + 2 ≤ budget) :
    ∃ regs' : Nat → Nat,
      RunsTo (powRegStmt base expR outR idxR) x α w r regs budget regs' (5 * regs expR + 2) ∧
      regs' outR = base ^ (regs expR) ∧
      (∀ u, u ≠ outR → u ≠ idxR → regs' u = regs u) := by
  set e := regs expR
  rcases runsTo_assign_const outR 1 x α w r regs budget (by omega) with
    ⟨_, rem1, hle1, hex1, hrem1⟩
  set regs0 := Function.update regs outR 1
  have hev : evalExpr x α w r regs0 (.reg expR) = e := by
    simp [evalExpr, regs0, Function.update_of_ne h1, e]
  rcases runsTo_loop_inv
    (Inv := fun j rg => rg outR = base ^ j ∧ ∀ u, u ≠ outR → u ≠ idxR → rg u = regs u)
    (regs₀ := regs0) (bound := .reg expR) (idxReg := idxR)
    (body := .assign outR (.bin .mul (.const base) (.reg outR)))
    (x := x) (α := α) (w := w) (r := r) (budget := rem1) (stepCost := 3)
    ⟨by simp [regs0], fun u hu _ => Function.update_of_ne hu _ _⟩
    (by simp only [Expr.cost, hev]; omega)
    (by
      intro idx b' rg _ ⟨hout, hfr⟩ hb' _
      have ha := runsTo_assign outR (.bin .mul (.const base) (.reg outR))
        x α w r (Function.update rg idxR idx) b' (by simp [Expr.cost]; omega)
      refine ⟨_, by simpa [Expr.cost] using ha, ?_, ?_⟩
      · simp only [Function.update_self, evalExpr, evalBinOp, Function.update_of_ne h3, hout,
                   pow_succ']
      · intro u huo hui
        simp [Function.update_of_ne huo, Function.update_of_ne hui, hfr u huo hui]) with
    ⟨regsF, ⟨_, rem2, hle2, hex2, hrem2⟩, houtF, hfrF⟩
  refine ⟨regsF, ⟨hb, rem2, Nat.le_trans hle2 hle1, ?_, ?_⟩, ?_, hfrF⟩
  · unfold powRegStmt; rw [execStmt, hex1]; dsimp only; rw [hex2]
  · simp only [Expr.cost, hev] at hrem2; omega
  · simpa [hev] using houtF

end ClockedHelpers

/-! ## Section 2: `K`-ary Length-Indexed Tree Stage Geometry -/

section TreeStageGeometry

/-- Cubic-to-linear domination for `Nat.size`: `(Nat.size n + 1) ^ 3 ≤ 1024 * (n + 1)`. -/
theorem size_add_one_cube_le (n : Nat) : (Nat.size n + 1) ^ 3 ≤ 1024 * (n + 1) := by
  have haux : ∀ s : Nat, (s + 1) ^ 3 ≤ 1024 * 2 ^ (s - 1) := by
    intro s
    induction s with
    | zero => decide
    | succ m ih =>
        cases m with
        | zero => decide
        | succ m1 =>
            cases m1 with
            | zero => decide
            | succ m2 =>
                cases m2 with
                | zero => decide
                | succ j =>
                    have hk : (j + 4) ^ 3 ≤ 1024 * 2 ^ (j + 2) := ih
                    have hstep : 2 ^ (j + 3) = 2 * 2 ^ (j + 2) := by rw [pow_succ']
                    have hlin : (j + 5) ^ 3 ≤ 2 * (j + 4) ^ 3 := by
                      have h1 : (j + 5) ^ 3 = j ^ 3 + 15 * j ^ 2 + 75 * j + 125 := by ring
                      have h2 : 2 * (j + 4) ^ 3 = 2 * j ^ 3 + 24 * j ^ 2 + 96 * j + 128 := by ring
                      omega
                    have hsub : j + 1 + 1 + 1 + 1 - 1 = j + 3 := by omega
                    have hadd : j + 1 + 1 + 1 + 1 + 1 = j + 5 := by omega
                    rw [hsub, hadd, hstep]
                    omega
  cases hn : Nat.size n with
  | zero => simp; omega
  | succ m =>
      have hge : 2 ^ m ≤ n := Nat.lt_size.mp (show m < Nat.size n by omega)
      have hs := haux (m + 1)
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub] at hs
      omega

/-- Branching base `K = max 2 (2 ^ k)` for `k`-bit advice (always `≥ 2` and `≥ 2 ^ k`). -/
def advBase (k : Nat) : Nat := max 2 (2 ^ k)

/-- Basic lower and upper bounds on `advBase k`. -/
theorem advBase_bounds (k : Nat) :
    2 ≤ advBase k ∧ 2 ^ k ≤ advBase k ∧ k + 1 ≤ advBase k ∧ advBase k ≤ 2 ^ (k + 1) := by
  unfold advBase
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hlt : k < 2 ^ k := Nat.lt_two_pow_self
  refine ⟨Nat.le_max_left _ _, Nat.le_max_right _ _, ?_, ?_⟩
  · cases k with
    | zero => decide
    | succ m => exact Nat.le_trans hlt (Nat.le_max_right _ _)
  · exact Nat.max_le.mpr ⟨by omega, by omega⟩

/-- Level-to-level exponent jump `d = 2 * (advBase k) ^ a` (always `≥ 4` when `1 ≤ a`). -/
def treeJump (k a : Nat) : Nat := 2 * (advBase k) ^ a

/-- `4 ≤ treeJump k a` whenever `1 ≤ a`. -/
theorem four_le_treeJump (k a : Nat) (ha : 1 ≤ a) : 4 ≤ treeJump k a := by
  unfold treeJump
  have hK := (advBase_bounds k).1
  have hpow : 2 ≤ (advBase k) ^ a := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ (advBase k) ^ 1 := Nat.pow_le_pow_left hK 1
      _ ≤ (advBase k) ^ a := Nat.pow_le_pow_right (by omega) ha
  omega

/-- Target polynomial exponent `B = a * treeJump k a + 1` achieved by the direct `K`-ary tree
diagonalizer with `1` bit of advice against `k`-bit advice at exponent `a`. -/
def treeTargetExp (k a : Nat) : Nat := a * treeJump k a + 1

/-- Stage-`i` polynomial time bound `t_i(n) = (c + 1) * (n + 1) ^ a + (c + 1)` where
`(pCode, c) = triUnpair i`. -/
def stageTime (a i n : Nat) : Nat :=
  let c := (triUnpair i).2
  (c + 1) * (n + 1) ^ a + (c + 1)

/-- Stage-`i` target machine code `(triUnpair i).1`. -/
def stageProgCode (i : Nat) : Nat := (triUnpair i).1

/-- Stage-`i` tree depth `R_i`, growing fast enough that stages are disjoint and `stageTop k a i`
dominates `bruteBudget` on every level-`0` length `n_0 < 2 * K ^ R_i`. -/
def stageR (k a : Nat) : Nat → Nat
  | 0 => max (k + 4) (6 * 3 ^ a + 35)
  | i + 1 =>
      let prev := stageR k a i
      max (prev * (treeJump k a) ^ prev + 1) (6 * (i + 2) * 3 ^ a + i + 36)

/-- Lower bound on `stageR k a i`. -/
theorem stageR_lower (k a i : Nat) :
    max (k + 4) (6 * (i + 1) * 3 ^ a + i + 35) ≤ stageR k a i := by
  induction i with
  | zero =>
      simp only [stageR, Nat.zero_add, Nat.mul_one, Nat.add_zero]
      exact Nat.le_refl _
  | succ i ih =>
      simp only [stageR]
      have h1 : k + 4 ≤ stageR k a i := Nat.le_trans (Nat.le_max_left _ _) ih
      have hd : 1 ≤ (treeJump k a) ^ (stageR k a i) := by
        unfold treeJump
        have hK := (advBase_bounds k).1
        have hp : 1 ≤ (advBase k) ^ a := Nat.one_le_pow a _ (by omega)
        exact Nat.one_le_pow _ _ (by omega)
      have hprev : stageR k a i ≤ stageR k a i * (treeJump k a) ^ (stageR k a i) :=
        Nat.le_mul_of_pos_right _ hd
      have hright : 6 * (i + 1 + 1) * 3 ^ a + (i + 1) + 35 =
          6 * (i + 2) * 3 ^ a + i + 36 := by ring
      exact Nat.max_le.mpr
        ⟨Nat.le_trans (by omega) (Nat.le_max_left _ _),
         by rw [hright]; exact Nat.le_max_right _ _⟩

/-- Strict jump between consecutive stage depths: `R_i * d ^ R_i < R_{i+1}`. -/
theorem stageR_strict_step (k a i : Nat) :
    stageR k a i * (treeJump k a) ^ (stageR k a i) < stageR k a (i + 1) := by
  simp only [stageR]
  have h := Nat.le_max_left (stageR k a i * (treeJump k a) ^ (stageR k a i) + 1)
    (6 * (i + 2) * 3 ^ a + i + 36)
  omega

/-- Strict monotonicity of `stageR k a`. -/
theorem stageR_strictMono (k a : Nat) (ha : 1 ≤ a) : StrictMono (stageR k a) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  have hd := four_le_treeJump k a ha
  have h1 : 1 ≤ (treeJump k a) ^ (stageR k a i) := Nat.one_le_pow _ _ (by omega)
  have hle : stageR k a i ≤ stageR k a i * (treeJump k a) ^ (stageR k a i) :=
    Nat.le_mul_of_pos_right _ h1
  exact Nat.lt_of_le_of_lt hle (stageR_strict_step k a i)

/-- Level-`r` exponent `R_i * d ^ r` inside stage `i`. -/
def stageLevelExp (k a i r : Nat) : Nat :=
  stageR k a i * (treeJump k a) ^ r

/-- Base input length `S(i, r) = K ^ (R_i * d ^ r)` at stage `i`, level `r`. -/
def stageLevelBase (k a i r : Nat) : Nat :=
  (advBase k) ^ (stageLevelExp k a i r)

/-- Width `K ^ (R_i - r)` of level `r` inside stage `i`. -/
def stageLevelWidth (k a i r : Nat) : Nat :=
  (advBase k) ^ (stageR k a i - r)

/-- Single top flip length `S(i, R_i)` of stage `i`. -/
def stageTop (k a i : Nat) : Nat :=
  stageLevelBase k a i (stageR k a i)

/-- Exact recurrence `S(i, r + 1) = S(i, r) ^ d`. -/
theorem stageLevelBase_succ (k a i r : Nat) :
    stageLevelBase k a i (r + 1) = (stageLevelBase k a i r) ^ (treeJump k a) := by
  unfold stageLevelBase stageLevelExp
  rw [← pow_mul, pow_succ, Nat.mul_assoc]

/-- `stageLevelExp` is strictly increasing in `r` whenever `1 ≤ a`. -/
theorem stageLevelExp_lt_succ (k a i r : Nat) (ha : 1 ≤ a) :
    stageLevelExp k a i r < stageLevelExp k a i (r + 1) := by
  unfold stageLevelExp
  have hR : 1 ≤ stageR k a i := by
    have := stageR_lower k a i; have := Nat.le_trans (Nat.le_max_left _ _) this; omega
  have hd := four_le_treeJump k a ha
  have hp : 1 ≤ (treeJump k a) ^ r := Nat.one_le_pow r _ (by omega)
  rw [pow_succ]
  have hmul : stageR k a i * ((treeJump k a) ^ r * treeJump k a) =
      (stageR k a i * (treeJump k a) ^ r) * treeJump k a := by ring
  rw [hmul]
  have hpos : 1 ≤ stageR k a i * (treeJump k a) ^ r := Nat.mul_pos hR hp
  nlinarith

/-- Within stage `i`, every level `r < R_i` sits strictly below level `r + 1`:
`S(i, r) + width(i, r) ≤ S(i, r + 1)`. -/
theorem stageLevel_disjoint_within (k a i r : Nat) (ha : 1 ≤ a) :
    stageLevelBase k a i r + stageLevelWidth k a i r ≤ stageLevelBase k a i (r + 1) := by
  have hK := (advBase_bounds k).1
  have hd := four_le_treeJump k a ha
  have hRge : 4 ≤ stageR k a i := by
    have := stageR_lower k a i; have := Nat.le_trans (Nat.le_max_left _ _) this; omega
  have hw_le_base : stageLevelWidth k a i r ≤ stageLevelBase k a i r := by
    unfold stageLevelWidth stageLevelBase stageLevelExp
    have hp : 1 ≤ (treeJump k a) ^ r := Nat.one_le_pow r _ (by omega)
    have hexp : stageR k a i - r ≤ stageR k a i * (treeJump k a) ^ r := by
      have : stageR k a i ≤ stageR k a i * (treeJump k a) ^ r := Nat.le_mul_of_pos_right _ hp
      omega
    exact Nat.pow_le_pow_right (by omega) hexp
  have hbase_ge2 : 2 ≤ stageLevelBase k a i r := by
    unfold stageLevelBase stageLevelExp
    have hp : 1 ≤ (treeJump k a) ^ r := Nat.one_le_pow r _ (by omega)
    have h1 : 1 ≤ stageR k a i * (treeJump k a) ^ r := Nat.mul_pos (by omega) hp
    calc 2 ≤ advBase k := hK
      _ = (advBase k) ^ 1 := by simp
      _ ≤ (advBase k) ^ (stageR k a i * (treeJump k a) ^ r) := Nat.pow_le_pow_right (by omega) h1
  rw [stageLevelBase_succ]
  have hsq : 2 * stageLevelBase k a i r ≤ (stageLevelBase k a i r) ^ 2 := by
    rw [pow_two]; nlinarith
  have hpow : (stageLevelBase k a i r) ^ 2 ≤ (stageLevelBase k a i r) ^ (treeJump k a) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Consecutive stages are strictly disjoint: `stageTop k a i < stageLevelBase k a (i + 1) 0`. -/
theorem stage_disjoint_between (k a i : Nat) :
    stageTop k a i < stageLevelBase k a (i + 1) 0 := by
  unfold stageTop stageLevelBase stageLevelExp
  simp only [pow_zero, Nat.mul_one]
  exact Nat.pow_lt_pow_right (by have := (advBase_bounds k).1; omega) (stageR_strict_step k a i)

/-- Every level `r ≤ R_i` has base `≤ stageTop k a i`. -/
theorem stageLevelBase_le_stageTop (k a i r : Nat) (hr : r ≤ stageR k a i) :
    stageLevelBase k a i r ≤ stageTop k a i := by
  unfold stageTop stageLevelBase stageLevelExp
  have hK := (advBase_bounds k).1
  have hd : 1 ≤ treeJump k a := by
    unfold treeJump; have := Nat.one_le_pow a (advBase k) (by omega); omega
  have hp : (treeJump k a) ^ r ≤ (treeJump k a) ^ (stageR k a i) :=
    Nat.pow_le_pow_right hd hr
  exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hp)

/-- Strict upper bound for any non-top band `r < R_i`: `S(i, r) + width(i, r) ≤ stageTop k a i`. -/
theorem stageLevel_end_le_stageTop (k a i r : Nat) (ha : 1 ≤ a) (hr : r < stageR k a i) :
    stageLevelBase k a i r + stageLevelWidth k a i r ≤ stageTop k a i :=
  Nat.le_trans (stageLevel_disjoint_within k a i r ha)
    (stageLevelBase_le_stageTop k a i (r + 1) (by omega))

/-- Monotonicity of `stageTop k a i < stageLevelBase k a j 0` whenever `i < j`. -/
theorem stageTop_lt_stageStart_of_lt {k a i j : Nat} (ha : 1 ≤ a) (hij : i < j) :
    stageTop k a i < stageLevelBase k a j 0 := by
  have h1 : stageTop k a i < stageLevelBase k a (i + 1) 0 := stage_disjoint_between k a i
  have h2 : stageLevelBase k a (i + 1) 0 ≤ stageLevelBase k a j 0 := by
    unfold stageLevelBase stageLevelExp
    simp only [pow_zero, Nat.mul_one]
    have hK := (advBase_bounds k).1
    have hR : stageR k a (i + 1) ≤ stageR k a j :=
      (stageR_strictMono k a ha).monotone (by omega)
    exact Nat.pow_le_pow_right (by omega) hR
  exact Nat.lt_of_lt_of_le h1 h2

/-- Membership predicate for length `N` in stage `i`, level `r` (`r ≤ R_i`). -/
def InStageBand (k a i r N : Nat) : Prop :=
  r ≤ stageR k a i ∧
  stageLevelBase k a i r ≤ N ∧
  N < stageLevelBase k a i r + stageLevelWidth k a i r

/-- Uniqueness of `(i, r)` for any length `N` lying in some stage band. -/
theorem inStageBand_unique {k a i₁ r₁ i₂ r₂ N : Nat} (ha : 1 ≤ a)
    (h₁ : InStageBand k a i₁ r₁ N) (h₂ : InStageBand k a i₂ r₂ N) :
    i₁ = i₂ ∧ r₁ = r₂ := by
  rcases h₁ with ⟨h₁r, h₁lo, h₁hi⟩
  rcases h₂ with ⟨h₂r, h₂lo, h₂hi⟩
  have hi : i₁ = i₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have htop : N ≤ stageTop k a i₁ := by
        rcases Nat.eq_or_lt_of_le h₁r with rfl | hrlt
        · have hw : stageLevelWidth k a i₁ (stageR k a i₁) = 1 := by
            simp [stageLevelWidth]
          unfold stageTop; rw [hw] at h₁hi; omega
        · have := stageLevel_end_le_stageTop k a i₁ r₁ ha hrlt; omega
      have hstart : stageLevelBase k a i₂ 0 ≤ N := by
        have hle : stageLevelBase k a i₂ 0 ≤ stageLevelBase k a i₂ r₂ := by
          unfold stageLevelBase stageLevelExp
          have hK := (advBase_bounds k).1
          have hd := four_le_treeJump k a ha
          have hp : 1 ≤ (treeJump k a) ^ r₂ := Nat.one_le_pow r₂ _ (by omega)
          exact Nat.pow_le_pow_right (by omega) (by simpa using Nat.le_mul_of_pos_right _ hp)
        exact Nat.le_trans hle h₂lo
      have hdisj := stageTop_lt_stageStart_of_lt (k := k) ha hlt
      omega
    · have htop : N ≤ stageTop k a i₂ := by
        rcases Nat.eq_or_lt_of_le h₂r with rfl | hrlt
        · have hw : stageLevelWidth k a i₂ (stageR k a i₂) = 1 := by
            simp [stageLevelWidth]
          unfold stageTop; rw [hw] at h₂hi; omega
        · have := stageLevel_end_le_stageTop k a i₂ r₂ ha hrlt; omega
      have hstart : stageLevelBase k a i₁ 0 ≤ N := by
        have hle : stageLevelBase k a i₁ 0 ≤ stageLevelBase k a i₁ r₁ := by
          unfold stageLevelBase stageLevelExp
          have hK := (advBase_bounds k).1
          have hd := four_le_treeJump k a ha
          have hp : 1 ≤ (treeJump k a) ^ r₁ := Nat.one_le_pow r₁ _ (by omega)
          exact Nat.pow_le_pow_right (by omega) (by simpa using Nat.le_mul_of_pos_right _ hp)
        exact Nat.le_trans hle h₁lo
      have hdisj := stageTop_lt_stageStart_of_lt (k := k) ha hgt
      omega
  subst hi
  refine ⟨rfl, ?_⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := stageLevel_disjoint_within k a i₁ r₁ ha
    have h2 : stageLevelBase k a i₁ (r₁ + 1) ≤ stageLevelBase k a i₁ r₂ := by
      unfold stageLevelBase stageLevelExp
      have hK := (advBase_bounds k).1
      have hd := four_le_treeJump k a ha
      exact Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
    omega
  · have h1 := stageLevel_disjoint_within k a i₁ r₂ ha
    have h2 : stageLevelBase k a i₁ (r₂ + 1) ≤ stageLevelBase k a i₁ r₁ := by
      unfold stageLevelBase stageLevelExp
      have hK := (advBase_bounds k).1
      have hd := four_le_treeJump k a ha
      exact Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
    omega

/-- Any stage/level base `≤ N` has exponent `stageLevelExp k a i r < Nat.size N`, hence
`i < Nat.size N`, `stageR k a i < Nat.size N`, and `r < Nat.size N`. -/
theorem stage_bounds_of_le {k a i r N : Nat} (ha : 1 ≤ a) (hle : stageLevelBase k a i r ≤ N) :
    stageLevelExp k a i r < Nat.size N ∧
    stageR k a i < Nat.size N ∧
    i < Nat.size N ∧
    r < Nat.size N := by
  have hK := (advBase_bounds k).1
  have h2le : 2 ^ (stageLevelExp k a i r) ≤ N :=
    Nat.le_trans (Nat.pow_le_pow_left hK _) hle
  have hexp : stageLevelExp k a i r < Nat.size N := Nat.lt_size.mpr h2le
  have hd := four_le_treeJump k a ha
  have hp : 1 ≤ (treeJump k a) ^ r := Nat.one_le_pow r _ (by omega)
  have hRle : stageR k a i ≤ stageLevelExp k a i r :=
    Nat.le_mul_of_pos_right _ hp
  have hiLe : i < stageR k a i := by
    have := stageR_lower k a i
    have h2 := Nat.le_trans (Nat.le_max_right _ _) this
    omega
  have hrLe : r ≤ stageLevelExp k a i r := by
    have hR1 : 1 ≤ stageR k a i := by omega
    have hr1 : r ≤ (treeJump k a) ^ r := by
      calc r ≤ 2 ^ r := nat_le_two_pow r
        _ ≤ (treeJump k a) ^ r := Nat.pow_le_pow_left (by omega) r
    exact Nat.le_trans hr1 (Nat.le_mul_of_pos_left _ hR1)
  exact ⟨hexp, by omega, by omega, by omega⟩

/-- Parent-length polynomial domination: at non-top level `r < R_i`, for any
`N = S(i, r) + K * j + a_code` with `j < K ^ (R_i - r - 1)`, the parent length
`N' = S(i, r + 1) + j` satisfies `N' ≤ N ^ (treeJump k a)`. -/
theorem stage_parent_le_pow {k a i r j aCode : Nat} (ha : 1 ≤ a) (hr : r < stageR k a i)
    (hj : j < (advBase k) ^ (stageR k a i - r - 1)) :
    stageLevelBase k a i (r + 1) + j ≤ (stageLevelBase k a i r + advBase k * j + aCode) ^ (treeJump k a) := by
  rw [stageLevelBase_succ]
  set S := stageLevelBase k a i r
  set d := treeJump k a
  have hK := (advBase_bounds k).1
  have hd := four_le_treeJump k a ha
  by_cases hj0 : j = 0
  · subst hj0
    simp only [Nat.add_zero]
    exact Nat.pow_le_pow_left (by omega) d
  · have hSge : j ≤ S := by
      have hp : 1 ≤ d ^ r := Nat.one_le_pow r d (by omega)
      have h1 : stageR k a i - r - 1 ≤ stageR k a i * d ^ r := by
        have := Nat.le_mul_of_pos_right (stageR k a i) hp; omega
      exact Nat.le_of_lt (Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by omega) h1))
    have hS1 : S + 1 ≤ S + advBase k * j + aCode := by
      have hj1 : 1 ≤ advBase k * j := Nat.mul_pos (by omega) (by omega)
      omega
    have hpow : S ^ d + S ≤ (S + 1) ^ d := by
      have hSpos : 1 ≤ S := by omega
      have hstep : ∀ m : Nat, 2 ≤ m → S ^ m + S ≤ (S + 1) ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
            cases m with
            | zero => omega
            | succ m' =>
                cases m' with
                | zero =>
                    change S ^ 2 + S ≤ (S + 1) ^ 2
                    have h2 : (S + 1) ^ 2 = S ^ 2 + 2 * S + 1 := by ring
                    omega
                | succ m'' =>
                    have ih' : S ^ (m'' + 2) + S ≤ (S + 1) ^ (m'' + 2) := ih (by omega)
                    change S ^ (m'' + 2 + 1) + S ≤ (S + 1) ^ (m'' + 2 + 1)
                    have hL : S ^ (m'' + 2 + 1) = S ^ (m'' + 2) * S := pow_succ S (m'' + 2)
                    have hR : (S + 1) ^ (m'' + 2 + 1) = (S + 1) ^ (m'' + 2) * (S + 1) :=
                      pow_succ (S + 1) (m'' + 2)
                    have hmul : (S ^ (m'' + 2) + S) * (S + 1) ≤ (S + 1) ^ (m'' + 2) * (S + 1) :=
                      Nat.mul_le_mul_right (S + 1) ih'
                    have hexp : (S ^ (m'' + 2) + S) * (S + 1) =
                        S ^ (m'' + 2) * S + S ^ (m'' + 2) + S * S + S := by ring
                    omega
      exact hstep d (by omega)
    have hmono : (S + 1) ^ d ≤ (S + advBase k * j + aCode) ^ d := Nat.pow_le_pow_left hS1 d
    omega

/-- Key exponential domination at the top flip length `stageTop k a i`: for EVERY level-`0` length
`n_0 < 2 * stageLevelBase k a i 0`, `bruteBudget (stageProgCode i) n_0 (stageTime a i n_0) ≤ stageTop k a i`. -/
theorem stage_bruteBudget_le_top {k a i n0 : Nat} (ha : 1 ≤ a)
    (hn0 : n0 < 2 * stageLevelBase k a i 0) :
    bruteBudget (stageProgCode i) n0 (stageTime a i n0) ≤ stageTop k a i := by
  set K := advBase k
  set d := treeJump k a
  set R := stageR k a i
  set pCode := stageProgCode i
  set c := (triUnpair i).2
  set t := stageTime a i n0
  have hK := (advBase_bounds k).1
  have hRlow := stageR_lower k a i
  have hR_ge : 6 * (i + 1) * 3 ^ a + i + 35 ≤ R := Nat.le_trans (Nat.le_max_right _ _) hRlow
  have hR_pos : 4 ≤ R := by have := Nat.le_trans (Nat.le_max_left _ _) hRlow; omega
  have hp_le : pCode ≤ i := (triUnpair_le i).1
  have hc_le : c ≤ i := (triUnpair_le i).2
  have hL0 : stageLevelBase k a i 0 = K ^ R := by simp [stageLevelBase, stageLevelExp, K, R]
  have hn0_le : n0 + 1 ≤ 3 * K ^ R := by
    have h1 : 1 ≤ K ^ R := Nat.one_le_pow R K (by omega)
    rw [hL0] at hn0; omega
  have hKa : (K ^ R) ^ a = (K ^ a) ^ R := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have ht_le : t ≤ 2 * (c + 1) * 3 ^ a * (K ^ a) ^ R := by
    have h1 : 1 ≤ (K ^ a) ^ R := Nat.one_le_pow R _ (Nat.one_le_pow a K (by omega))
    have h3 : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by omega)
    have hpow : (n0 + 1) ^ a ≤ 3 ^ a * (K ^ a) ^ R := by
      calc (n0 + 1) ^ a ≤ (3 * K ^ R) ^ a := Nat.pow_le_pow_left hn0_le a
        _ = 3 ^ a * (K ^ R) ^ a := Nat.mul_pow 3 (K ^ R) a
        _ = 3 ^ a * (K ^ a) ^ R := by rw [hKa]
    have hmul : (c + 1) * (n0 + 1) ^ a ≤ (c + 1) * 3 ^ a * (K ^ a) ^ R := by
      calc (c + 1) * (n0 + 1) ^ a ≤ (c + 1) * (3 ^ a * (K ^ a) ^ R) := Nat.mul_le_mul_left _ hpow
        _ = (c + 1) * 3 ^ a * (K ^ a) ^ R := by ring
    have hc2 : c + 1 ≤ (c + 1) * 3 ^ a * (K ^ a) ^ R := by
      have hpos : 1 ≤ 3 ^ a * (K ^ a) ^ R := Nat.mul_pos h3 h1
      have := Nat.le_mul_of_pos_right (c + 1) hpos
      simpa [Nat.mul_assoc] using this
    have hsum : (c + 1) * 3 ^ a * (K ^ a) ^ R + (c + 1) * 3 ^ a * (K ^ a) ^ R =
        2 * (c + 1) * 3 ^ a * (K ^ a) ^ R := by ring
    change (c + 1) * (n0 + 1) ^ a + (c + 1) ≤ 2 * (c + 1) * 3 ^ a * (K ^ a) ^ R
    omega
  have hsim_le : simStepBound pCode t + 1 ≤ 2 ^ (Nat.size pCode + t + 8) := by
    unfold simStepBound
    have hs1 : Nat.size pCode + 1 ≤ 2 ^ (Nat.size pCode + 1) := nat_le_two_pow _
    have ht1 : t + 1 ≤ 2 ^ (t + 1) := nat_le_two_pow _
    have hprod : 4 * (Nat.size pCode + 1) * (t + 1) ≤
        4 * (2 ^ (Nat.size pCode + 1) * 2 ^ (t + 1)) := by
      have h1 := Nat.mul_le_mul hs1 ht1
      calc 4 * (Nat.size pCode + 1) * (t + 1) = 4 * ((Nat.size pCode + 1) * (t + 1)) := by ring
        _ ≤ 4 * (2 ^ (Nat.size pCode + 1) * 2 ^ (t + 1)) := Nat.mul_le_mul_left 4 h1
    have hpow8 : 2 ^ (Nat.size pCode + t + 8) =
        64 * (2 ^ (Nat.size pCode + 1) * 2 ^ (t + 1)) := by
      have : Nat.size pCode + t + 8 = 6 + ((Nat.size pCode + 1) + (t + 1)) := by omega
      rw [this, pow_add, pow_add]; ring
    have hpos : 1 ≤ 2 ^ (Nat.size pCode + 1) * 2 ^ (t + 1) :=
      Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    rw [hpow8]
    omega
  have hbb_le : bruteBudget pCode n0 t ≤ 2 ^ (n0 + 3 * t + Nat.size pCode + 20) := by
    unfold bruteBudget
    have h1024 : (1024 : Nat) = 2 ^ 10 := by decide
    have hmul : 1024 * 2 ^ (n0 + 2 * t) * (simStepBound pCode t + 1) ≤
        2 ^ (n0 + 3 * t + Nat.size pCode + 18) := by
      have hstep : 1024 * 2 ^ (n0 + 2 * t) * (simStepBound pCode t + 1) ≤
          2 ^ 10 * 2 ^ (n0 + 2 * t) * 2 ^ (Nat.size pCode + t + 8) := by
        rw [h1024]; exact Nat.mul_le_mul_left _ hsim_le
      have heq : 2 ^ 10 * 2 ^ (n0 + 2 * t) * 2 ^ (Nat.size pCode + t + 8) =
          2 ^ (n0 + 3 * t + Nat.size pCode + 18) := by
        rw [← pow_add, ← pow_add]
        congr 1; omega
      rwa [heq] at hstep
    have hpow20 : 2 ^ (n0 + 3 * t + Nat.size pCode + 20) =
        4 * 2 ^ (n0 + 3 * t + Nat.size pCode + 18) := by
      have : n0 + 3 * t + Nat.size pCode + 20 = (n0 + 3 * t + Nat.size pCode + 18) + 2 := by omega
      rw [this, pow_add]; ring
    have hge : 1024 ≤ 2 ^ (n0 + 3 * t + Nat.size pCode + 18) := by
      have h10 : 10 ≤ n0 + 3 * t + Nat.size pCode + 18 := by omega
      rw [h1024]
      exact Nat.pow_le_pow_right (by decide) h10
    rw [hpow20]
    omega
  have hsz_le : Nat.size pCode ≤ i :=
    Nat.le_trans (Nat.size_le.mpr Nat.lt_two_pow_self) hp_le
  have hKn_le : K ^ R ≤ (K ^ a) ^ R := by
    have : K ≤ K ^ a := Nat.le_self_pow (by omega) K
    exact Nat.pow_le_pow_left this R
  have hexp_le : n0 + 3 * t + Nat.size pCode + 20 ≤ R * d ^ R := by
    have h1 : 1 ≤ (K ^ a) ^ R := Nat.one_le_pow R _ (Nat.one_le_pow a K (by omega))
    have h3 : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by omega)
    have hcoef : n0 + 3 * t + Nat.size pCode + 20 ≤ R * (K ^ a) ^ R := by
      have hnt : n0 ≤ 2 * (K ^ a) ^ R := by omega
      have h3t : 3 * t ≤ 6 * (i + 1) * 3 ^ a * (K ^ a) ^ R := by
        have hci : c + 1 ≤ i + 1 := by omega
        have hmul1 : 2 * (c + 1) * 3 ^ a ≤ 2 * (i + 1) * 3 ^ a :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hci)
        have hmul2 : 2 * (c + 1) * 3 ^ a * (K ^ a) ^ R ≤ 2 * (i + 1) * 3 ^ a * (K ^ a) ^ R :=
          Nat.mul_le_mul_right _ hmul1
        have h3eq : 3 * (2 * (i + 1) * 3 ^ a * (K ^ a) ^ R) =
            6 * (i + 1) * 3 ^ a * (K ^ a) ^ R := by ring
        omega
      have hrest : Nat.size pCode + 20 ≤ (i + 20) * (K ^ a) ^ R := by
        have := Nat.le_mul_of_pos_right (i + 20) h1; omega
      have hsum : (2 + 6 * (i + 1) * 3 ^ a + (i + 20)) * (K ^ a) ^ R ≤ R * (K ^ a) ^ R :=
        Nat.mul_le_mul_right _ (by omega)
      have hring : 2 * (K ^ a) ^ R + 6 * (i + 1) * 3 ^ a * (K ^ a) ^ R + (i + 20) * (K ^ a) ^ R =
          (2 + 6 * (i + 1) * 3 ^ a + (i + 20)) * (K ^ a) ^ R := by ring
      omega
    have hd_pow : d ^ R = 2 ^ R * (K ^ a) ^ R := by
      unfold d treeJump; rw [Nat.mul_pow]
    have h2R : 1 ≤ 2 ^ R := Nat.one_le_pow R 2 (by omega)
    have hle_d : (K ^ a) ^ R ≤ d ^ R := by
      rw [hd_pow]; exact Nat.le_mul_of_pos_left _ h2R
    exact Nat.le_trans hcoef (Nat.mul_le_mul_left R hle_d)
  calc bruteBudget pCode n0 t ≤ 2 ^ (n0 + 3 * t + Nat.size pCode + 20) := hbb_le
    _ ≤ 2 ^ (R * d ^ R) := Nat.pow_le_pow_right (by omega) hexp_le
    _ ≤ K ^ (R * d ^ R) := Nat.pow_le_pow_left hK _
    _ = stageTop k a i := rfl

end TreeStageGeometry

/-! ## Section 3: Clocked Stage Scanner and Unified Delayed Diagonalization Machine -/

section StageScannerAndDiagMachine

/-- Clocked statement decoding `triUnpair (regs inR)` into `(pR, cR)` using scratch registers
`dR` and `idxR`. -/
def triUnpairStmt (inR pR cR dR idxR : Nat) : Stmt :=
  .seq (.assign dR (.const 0))
    (.seq
      (.loop (.bin .add (.reg inR) (.const 1)) idxR
        (.ite
          (.bin .le
            (.bin .div (.bin .mul (.reg idxR) (.bin .add (.reg idxR) (.const 1))) (.const 2))
            (.reg inR))
          (.assign dR (.reg idxR))
          .skip))
      (.seq
        (.assign cR
          (.bin .sub (.reg inR)
            (.bin .div (.bin .mul (.reg dR) (.bin .add (.reg dR) (.const 1))) (.const 2))))
        (.assign pR (.bin .sub (.reg dR) (.reg cR)))))

/-- Exact specification and linear step bound `15 * (regs inR + 1) + 20` for `triUnpairStmt`. -/
theorem triUnpairStmt_spec (inR pR cR dR idxR : Nat)
    (hdist : inR ≠ pR ∧ inR ≠ cR ∧ inR ≠ dR ∧ inR ≠ idxR ∧
             pR ≠ cR ∧ pR ≠ dR ∧ pR ≠ idxR ∧
             cR ≠ dR ∧ cR ≠ idxR ∧ dR ≠ idxR)
    (x α w r : Word) (regs : Nat → Nat) (budget : Nat)
    (hb : 15 * (regs inR + 1) + 20 ≤ budget) :
    ∃ regs' : Nat → Nat,
      RunsTo (triUnpairStmt inR pR cR dR idxR) x α w r regs budget regs'
        (15 * (regs inR + 1) + 20) ∧
      regs' pR = (triUnpair (regs inR)).1 ∧
      regs' cR = (triUnpair (regs inR)).2 ∧
      (∀ u, u ≠ pR → u ≠ cR → u ≠ dR → u ≠ idxR → regs' u = regs u) := by
  set n := regs inR
  rcases exists_triBand n with ⟨d, hlo, hhi⟩
  have hd_eq : triDiagLoop n (n + 1) 0 0 = d := triDiagLoop_eq_band n d hlo hhi
  have hd_le_n : d ≤ n := Nat.le_trans (le_triNum d) hlo
  rcases runsTo_assign_const dR 0 x α w r regs budget (by omega) with
    ⟨_, rem1, hle1, hex1, hrem1⟩
  set regs0 := Function.update regs dR 0
  have hevBound : evalExpr x α w r regs0 (.bin .add (.reg inR) (.const 1)) = n + 1 := by
    simp [evalExpr, evalBinOp, regs0, Function.update_of_ne hdist.2.2.1, n]
  let Inv : Nat → (Nat → Nat) → Prop := fun j rg =>
    rg dR = (if j ≤ d then (if j = 0 then 0 else j - 1) else d) ∧
    ∀ u, u ≠ dR → u ≠ idxR → rg u = regs u
  rcases runsTo_loop_inv (Inv := Inv) (regs₀ := regs0)
    (bound := .bin .add (.reg inR) (.const 1)) (idxReg := idxR)
    (body := .ite
      (.bin .le
        (.bin .div (.bin .mul (.reg idxR) (.bin .add (.reg idxR) (.const 1))) (.const 2))
        (.reg inR))
      (.assign dR (.reg idxR))
      .skip)
    (x := x) (α := α) (w := w) (r := r) (budget := rem1) (stepCost := 12)
    ⟨by simp [regs0], fun u hu _ => Function.update_of_ne hu _ _⟩
    (by simp only [Expr.cost, hevBound]; omega)
    (by
      intro idx b' rg _ ⟨hdR, hfr⟩ hb' _
      set rgI := Function.update rg idxR idx
      have hiIn : rgI inR = n := by
        simp [rgI, Function.update_of_ne hdist.2.2.2.1,
              hfr inR hdist.2.2.1 hdist.2.2.2.1, n]
      have hiD : rgI dR = rg dR := by
        simp [rgI, Function.update_of_ne hdist.2.2.2.2.2.2.2.2.2]
      have htri : evalExpr x α w r rgI
          (.bin .div (.bin .mul (.reg idxR) (.bin .add (.reg idxR) (.const 1))) (.const 2)) =
          triNum idx := by
        simp [evalExpr, evalBinOp, rgI, triNum]
      by_cases hjd : idx ≤ d
      · have hle : triNum idx ≤ n := Nat.le_trans (triNum_mono hjd) hlo
        have hcnd : evalExpr x α w r rgI
            (.bin .le
              (.bin .div (.bin .mul (.reg idxR) (.bin .add (.reg idxR) (.const 1))) (.const 2))
              (.reg inR)) ≠ 0 := by
          simp only [evalExpr, evalBinOp, rgI, Function.update_self, hiIn]
          have htri' : idx * (idx + 1) / 2 ≤ n := hle
          simp [htri']
        have haT : RunsTo (.assign dR (.reg idxR)) x α w r rgI (b' - 9)
            (Function.update rgI dR (evalExpr x α w r rgI (.reg idxR))) 1 := by
          simpa [Expr.cost] using runsTo_assign dR (.reg idxR) x α w r rgI (b' - 9)
            (by simp [Expr.cost]; omega)
        have hite := (runsTo_ite_true (sE := .skip) (c := 1) hcnd (by simp [Expr.cost]; omega)
          (by simpa [Expr.cost] using haT)).weaken (cost' := 12) (Nat.le_refl b')
            (by simp [Expr.cost]) (by omega)
        refine ⟨Function.update rgI dR (evalExpr x α w r rgI (.reg idxR)), hite, ?_, ?_⟩
        · simp only [Function.update_self, evalExpr, rgI]
          by_cases h1 : idx + 1 ≤ d
          · simp [h1]
          · have hEq : idx = d := by omega
            simp [hEq]
        · intro u hud hui
          simp [rgI, Function.update_of_ne hud, Function.update_of_ne hui, hfr u hud hui]
      · have hnot : ¬ triNum idx ≤ n := by
          have := triNum_mono (show d + 1 ≤ idx by omega); omega
        have hcnd : evalExpr x α w r rgI
            (.bin .le
              (.bin .div (.bin .mul (.reg idxR) (.bin .add (.reg idxR) (.const 1))) (.const 2))
              (.reg inR)) = 0 := by
          simp only [evalExpr, evalBinOp, rgI, Function.update_self, hiIn]
          have hnot' : ¬ idx * (idx + 1) / 2 ≤ n := hnot
          simp [hnot']
        have hite := (runsTo_ite_false (sT := .assign dR (.reg idxR)) hcnd
          (by simp [Expr.cost]; omega)
          (runsTo_skip x α w r rgI (b' - 9))).weaken (cost' := 12) (Nat.le_refl b')
            (by simp [Expr.cost]) (by omega)
        refine ⟨rgI, hite, ?_, ?_⟩
        · rw [hiD, hdR]
          have h1 : ¬ idx + 1 ≤ d := by omega
          simp [hjd, h1]
        · intro u hud hui
          simp [rgI, Function.update_of_ne hui, hfr u hud hui]) with
    ⟨regs1, ⟨_, rem2, hle2, hex2, hrem2⟩, hdF, hfr2⟩
  have hrem2' : rem1 - (3 + (n + 1) * 13) ≤ rem2 := by
    simpa [Expr.cost, hevBound] using hrem2
  have hd1 : regs1 dR = d := by
    rw [hevBound] at hdF
    have hnot : ¬ n + 1 ≤ d := by omega
    simpa [hnot] using hdF
  have hin1 : regs1 inR = n := hfr2 inR hdist.2.2.1 hdist.2.2.2.1
  rcases runsTo_assign cR
    (.bin .sub (.reg inR)
      (.bin .div (.bin .mul (.reg dR) (.bin .add (.reg dR) (.const 1))) (.const 2)))
    x α w r regs1 rem2 (by simp [Expr.cost]; omega) with
    ⟨_, rem3, hle3, hex3, hrem3⟩
  have hrem3' : rem2 - 9 ≤ rem3 := by simpa [Expr.cost] using hrem3
  set regs2 := Function.update regs1 cR (n - triNum d)
  have hevC : evalExpr x α w r regs1
      (.bin .sub (.reg inR)
        (.bin .div (.bin .mul (.reg dR) (.bin .add (.reg dR) (.const 1))) (.const 2))) =
      n - triNum d := by
    simp [evalExpr, evalBinOp, hin1, hd1, triNum]
  have hex3' : execStmt rem2
      (.assign cR (.bin .sub (.reg inR)
        (.bin .div (.bin .mul (.reg dR) (.bin .add (.reg dR) (.const 1))) (.const 2))))
      x α w r regs1 = some (regs2, ⟨rem3, hle3⟩) := by
    simpa [regs2, hevC] using hex3
  rcases runsTo_assign pR (.bin .sub (.reg dR) (.reg cR)) x α w r regs2 rem3
    (by simp [Expr.cost]; omega) with ⟨_, rem4, hle4, hex4, hrem4⟩
  have hrem4' : rem3 - 3 ≤ rem4 := by simpa [Expr.cost] using hrem4
  set regs3 := Function.update regs2 pR (d - (n - triNum d))
  have hevP : evalExpr x α w r regs2 (.bin .sub (.reg dR) (.reg cR)) = d - (n - triNum d) := by
    simp [evalExpr, evalBinOp, regs2, Function.update_of_ne hdist.2.2.2.2.2.2.2.1.symm, hd1]
  have hex4' : execStmt rem3 (.assign pR (.bin .sub (.reg dR) (.reg cR))) x α w r regs2 =
      some (regs3, ⟨rem4, hle4⟩) := by
    simpa [regs3, hevP] using hex4
  refine ⟨regs3, ⟨hb, rem4, Nat.le_trans hle4 (Nat.le_trans hle3 (Nat.le_trans hle2 hle1)), ?_,
    by omega⟩, ?_, ?_, ?_⟩
  · unfold triUnpairStmt
    rw [execStmt, hex1]; dsimp only
    rw [execStmt, hex2]; dsimp only
    rw [execStmt, hex3']; dsimp only
    rw [hex4']
  · unfold triUnpair; rw [hd_eq]; simp [regs3]
  · unfold triUnpair; rw [hd_eq]; simp [regs3, regs2, Function.update_of_ne hdist.2.2.2.2.1.symm]
  · intro u hup huc hud hui
    simp [regs3, regs2, Function.update_of_ne hup, Function.update_of_ne huc, hfr2 u hud hui]

/-- Single inner-loop advance of `stageScanStmt` when `N` is not in `[B, B + W)`. -/
def stageScanAdvance (k a : Nat) : Stmt :=
  .ite (.bin .eq (.reg 23) (.reg 18))
    (.seq
      (.assign 18
        (.bin .max
          (.bin .add (.reg 21) (.const 1))
          (.bin .add
            (.bin .add
              (.bin .mul (.const (6 * 3 ^ a)) (.bin .add (.reg 20) (.const 2)))
              (.reg 20))
            (.const 36))))
      (.assign 22 (.const 1)))
    (.assign 21 (.bin .mul (.reg 21) (.const (treeJump k a))))

/-- Match-recording helper statement for `stageScanInnerBody`. -/
def stageScanMatchStmt : Stmt :=
  .seq (.assign 13 (.reg 20))
    (.seq (.assign 14 (.reg 18))
      (.seq (.assign 15 (.reg 23))
        (.seq (.assign 16 (.reg 24))
          (.seq (.assign 17 (.reg 25))
            (.seq
              (.ite (.bin .eq (.reg 23) (.reg 18))
                (.assign 12 (.const 2))
                (.assign 12 (.const 1)))
              (.seq (.assign 22 (.const 1))
                (.assign 19 (.const 1))))))))

/-- Single inner-loop iteration of `stageScanStmt` scanning level `r = regs 23` inside stage
`i = regs 20`. -/
def stageScanInnerBody (k a : Nat) : Stmt :=
  .ite (.bin .eq (.reg 22) (.const 0))
    (.ite (.bin .lt (.reg 21) (.reg 11))
      (.seq (powRegStmt (advBase k) 21 24 26)
        (.seq (.assign 27 (.bin .sub (.reg 18) (.reg 23)))
          (.seq (powRegStmt (advBase k) 27 25 26)
            (.ite
              (.bin .mul
                (.bin .le (.reg 24) (.reg 10))
                (.bin .lt (.reg 10) (.bin .add (.reg 24) (.reg 25))))
              stageScanMatchStmt
              (stageScanAdvance k a)))))
      (.seq (.assign 22 (.const 1)) (.assign 19 (.const 1))))
    .skip

/-- Uniform polylogarithmic stage/level scanner locating the unique `(i, r)` with
`InStageBand k a i r x.length` (writing `found ∈ {0, 1, 2}` to reg `12` and
`(i, R_i, r, B, W)` to regs `13..17`), using registers `10..27`. -/
def stageScanStmt (k a : Nat) : Stmt :=
  .seq (.assign 10 .lenX)
    (.seq (.assign 11 (.bitLen (.reg 10)))
      (.seq (.assign 12 (.const 0))
        (.seq (.assign 18 (.const (stageR k a 0)))
          (.seq (.assign 19 (.const 0))
            (.loop (.reg 11) 20
              (.ite (.bin .eq (.reg 19) (.const 0))
                (.ite (.bin .lt (.reg 18) (.reg 11))
                  (.seq (.assign 21 (.reg 18))
                    (.seq (.assign 22 (.const 0))
                      (.loop (.bin .add (.reg 18) (.const 1)) 23 (stageScanInnerBody k a))))
                  (.assign 19 (.const 1)))
                .skip))))))

/-- Polylogarithmic step-cost upper bound for `stageScanStmt`. -/
def stageScanCost (N : Nat) : Nat :=
  20 + Nat.size N * (Nat.size N * (12 * Nat.size N + 61) + 21)

/-- `stageScanCost N` is linearly bounded by `102400 * (N + 1)`. -/
theorem stageScanCost_le_linear (N : Nat) : stageScanCost N ≤ 102400 * (N + 1) := by
  unfold stageScanCost
  set s := Nat.size N
  have h1 : 20 + s * (s * (12 * s + 61) + 21) ≤ 100 * (s + 1) ^ 3 := by
    have hcube : (s + 1) ^ 3 = s ^ 3 + 3 * s ^ 2 + 3 * s + 1 := by ring
    have hexp : s * (s * (12 * s + 61) + 21) = 12 * s ^ 3 + 61 * s ^ 2 + 21 * s := by ring
    omega
  have h2 := size_add_one_cube_le N
  have h3 : 100 * (s + 1) ^ 3 ≤ 100 * (1024 * (N + 1)) := Nat.mul_le_mul_left 100 h2
  omega

/-- Auxiliary monotonicity: if `N < stageLevelBase k a i r`, then no `(i', r')` with
`i' > i` or (`i' = i` and `r' ≥ r`) contains `N`. -/
private theorem not_inStageBand_of_lt_base {k a i r N : Nat} (ha : 1 ≤ a) (hr : r ≤ stageR k a i)
    (hlt : N < stageLevelBase k a i r) :
    ∀ i' r', (i' = i ∧ r ≤ r' ∧ r' ≤ stageR k a i) ∨ i < i' → ¬ InStageBand k a i' r' N := by
  intro i' r' hcase ⟨hrr', hlo, _⟩
  have hK := (advBase_bounds k).1
  have hd := four_le_treeJump k a ha
  rcases hcase with ⟨heq, hge, _⟩ | hlti
  · subst heq
    have hmono : stageLevelBase k a i' r ≤ stageLevelBase k a i' r' := by
      unfold stageLevelBase stageLevelExp
      exact Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hge))
    omega
  · have htop : stageLevelBase k a i r ≤ stageTop k a i := stageLevelBase_le_stageTop k a i r hr
    have hlt2 : stageTop k a i < stageLevelBase k a i' 0 := stageTop_lt_stageStart_of_lt (k := k) ha hlti
    have hbase : stageLevelBase k a i' 0 ≤ stageLevelBase k a i' r' := by
      unfold stageLevelBase stageLevelExp
      have hp : 1 ≤ (treeJump k a) ^ r' := Nat.one_le_pow r' _ (by omega)
      exact Nat.pow_le_pow_right (by omega) (by simpa using Nat.le_mul_of_pos_right _ hp)
    omega

/-- Invariant predicate maintained by the outer loop of `stageScanStmt` after processing
stages `0, …, i - 1`. -/
private def StageOuterInv (k a N : Nat) (i : Nat) (rg : Nat → Nat) : Prop :=
  rg 10 = N ∧ rg 11 = Nat.size N ∧
  ((rg 12 ≠ 0 ∧ rg 19 = 1 ∧
      ∃ i' < i, ∃ r' ≤ stageR k a i',
        InStageBand k a i' r' N ∧
        rg 13 = i' ∧ rg 14 = stageR k a i' ∧ rg 15 = r' ∧
        rg 16 = stageLevelBase k a i' r' ∧ rg 17 = stageLevelWidth k a i' r' ∧
        rg 12 = (if r' = stageR k a i' then 2 else 1)) ∨
   (rg 12 = 0 ∧ rg 19 = 0 ∧ rg 18 = stageR k a i ∧
      ∀ i' < i, ∀ r', ¬ InStageBand k a i' r' N) ∨
   (rg 12 = 0 ∧ rg 19 = 1 ∧ ∀ i' r', ¬ InStageBand k a i' r' N))

/-- Invariant predicate maintained by the inner loop of `stageScanStmt` during stage `i` after
processing levels `0, …, r - 1`. -/
private def StageInnerInv (k a N i : Nat) (r : Nat) (rg : Nat → Nat) : Prop :=
  rg 10 = N ∧ rg 11 = Nat.size N ∧ rg 20 = i ∧
  ((rg 12 ≠ 0 ∧ rg 19 = 1 ∧ rg 22 = 1 ∧
      ∃ r' < r, r' ≤ stageR k a i ∧
        InStageBand k a i r' N ∧
        rg 13 = i ∧ rg 14 = stageR k a i ∧ rg 15 = r' ∧
        rg 16 = stageLevelBase k a i r' ∧ rg 17 = stageLevelWidth k a i r' ∧
        rg 12 = (if r' = stageR k a i then 2 else 1)) ∨
   (rg 12 = 0 ∧ rg 19 = 0 ∧ rg 22 = 0 ∧ r ≤ stageR k a i ∧
      rg 18 = stageR k a i ∧ rg 21 = stageLevelExp k a i r ∧
      ∀ r' < r, ¬ InStageBand k a i r' N) ∨
   (rg 12 = 0 ∧ rg 19 = 0 ∧ rg 22 = 1 ∧ r = stageR k a i + 1 ∧
      rg 18 = stageR k a (i + 1) ∧
      ∀ r' ≤ stageR k a i, ¬ InStageBand k a i r' N) ∨
   (rg 12 = 0 ∧ rg 19 = 1 ∧ rg 22 = 1 ∧
      ∀ i' r', (i' = i ∧ r' ≤ stageR k a i) ∨ i < i' → ¬ InStageBand k a i' r' N))

/-- Step lemma for `stageScanAdvance k a`. -/
private theorem stageScanAdvance_spec (k a N i r : Nat) (x α w rW : Word) (rg : Nat → Nat)
    (b : Nat) (h10 : rg 10 = N) (h11 : rg 11 = Nat.size N) (h12 : rg 12 = 0)
    (h18 : rg 18 = stageR k a i) (h19 : rg 19 = 0) (h20 : rg 20 = i)
    (h21 : rg 21 = stageLevelExp k a i r) (h22 : rg 22 = 0) (h23 : rg 23 = r)
    (hr : r ≤ stageR k a i) (hnot : ¬ InStageBand k a i r N)
    (hprev : ∀ r' < r, ¬ InStageBand k a i r' N) (hb : 20 ≤ b) :
    ∃ rg', RunsTo (stageScanAdvance k a) x α w rW rg b rg' 20 ∧
      StageInnerInv k a N i (r + 1) rg' := by
  by_cases htop : r = stageR k a i
  · have hcnd : evalExpr x α w rW rg (.bin .eq (.reg 23) (.reg 18)) ≠ 0 := by
      simp [evalExpr, evalBinOp, h23, h18, htop]
    have hnextEq :
        evalExpr x α w rW rg
          (.bin .max
            (.bin .add (.reg 21) (.const 1))
            (.bin .add
              (.bin .add
                (.bin .mul (.const (6 * 3 ^ a)) (.bin .add (.reg 20) (.const 2)))
                (.reg 20))
              (.const 36))) =
        stageR k a (i + 1) := by
      simp only [evalExpr, evalBinOp, h21, h20, stageLevelExp, stageR, htop]
      congr 1
      have hring : 6 * 3 ^ a * (i + 2) + i + 36 = 6 * (i + 2) * 3 ^ a + i + 36 := by ring
      rw [hring]
    have ha1 := runsTo_assign 18
      (.bin .max
        (.bin .add (.reg 21) (.const 1))
        (.bin .add
          (.bin .add
            (.bin .mul (.const (6 * 3 ^ a)) (.bin .add (.reg 20) (.const 2)))
            (.reg 20))
          (.const 36)))
      x α w rW rg (b - 3) (by simp [Expr.cost]; omega)
    have ha1' : RunsTo
        (.assign 18
          (.bin .max
            (.bin .add (.reg 21) (.const 1))
            (.bin .add
              (.bin .add
                (.bin .mul (.const (6 * 3 ^ a)) (.bin .add (.reg 20) (.const 2)))
                (.reg 20))
              (.const 36))))
        x α w rW rg (b - 3) (Function.update rg 18 (stageR k a (i + 1))) 13 := by
      simpa [Expr.cost, hnextEq] using ha1
    have hseq := runsTo_seq ha1'
      (fun b2 hb2 _ => runsTo_assign_const 22 1 x α w rW _ b2 (by omega)) (by omega)
    have hite := (runsTo_ite_true (sE := .assign 21 (.bin .mul (.reg 21) (.const (treeJump k a))))
      hcnd (by simp [Expr.cost]; omega) hseq).weaken (cost' := 20) (Nat.le_refl b)
        (by simp [Expr.cost]) (by omega)
    refine ⟨Function.update (Function.update rg 18 (stageR k a (i + 1))) 22 1, hite,
      by simp [h10], by simp [h11], by simp [h20], Or.inr (Or.inr (Or.inl ?_))⟩
    refine ⟨by simp [h12], by simp [h19], by simp, by omega, by simp, ?_⟩
    intro r' hr'
    rcases Nat.eq_or_lt_of_le hr' with rfl | hlt
    · exact htop ▸ hnot
    · exact hprev r' (by omega)
  · have hcnd : evalExpr x α w rW rg (.bin .eq (.reg 23) (.reg 18)) = 0 := by
      simp [evalExpr, evalBinOp, h23, h18, htop]
    have hmul : evalExpr x α w rW rg (.bin .mul (.reg 21) (.const (treeJump k a))) =
        stageLevelExp k a i (r + 1) := by
      simp only [evalExpr, evalBinOp, h21, stageLevelExp, pow_succ, Nat.mul_assoc]
    have haE := runsTo_assign 21 (.bin .mul (.reg 21) (.const (treeJump k a)))
      x α w rW rg (b - 3) (by simp [Expr.cost]; omega)
    have haE' : RunsTo (.assign 21 (.bin .mul (.reg 21) (.const (treeJump k a))))
        x α w rW rg (b - 3) (Function.update rg 21 (stageLevelExp k a i (r + 1))) 3 := by
      simpa [Expr.cost, hmul] using haE
    have hite := (runsTo_ite_false
      (sT := .seq (.assign 18 (.bin .max (.bin .add (.reg 21) (.const 1))
        (.bin .add (.bin .add (.bin .mul (.const (6 * 3 ^ a)) (.bin .add (.reg 20) (.const 2)))
          (.reg 20)) (.const 36)))) (.assign 22 (.const 1)))
      hcnd (by simp [Expr.cost]; omega) haE').weaken (cost' := 20) (Nat.le_refl b)
        (by simp [Expr.cost]) (by omega)
    refine ⟨Function.update rg 21 (stageLevelExp k a i (r + 1)), hite,
      by simp [h10], by simp [h11], by simp [h20], Or.inr (Or.inl ?_)⟩
    refine ⟨by simp [h12], by simp [h19], by simp [h22], by omega, by simp [h18], by simp, ?_⟩
    intro r' hr'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with hlt | rfl
    · exact hprev r' hlt
    · exact hnot

/-- Standalone specification for `stageScanMatchStmt` (records `(i, R_i, r, B, W, found)` and sets
both stop flags in `12` steps). -/
private theorem stageScanMatchStmt_spec (k a N i r : Nat) (x α w rW : Word) (rg3 : Nat → Nat)
    (b : Nat) (h10 : rg3 10 = N) (h11 : rg3 11 = Nat.size N) (h18 : rg3 18 = stageR k a i)
    (h20 : rg3 20 = i) (h23 : rg3 23 = r) (h24 : rg3 24 = stageLevelBase k a i r)
    (h25 : rg3 25 = stageLevelWidth k a i r) (hrle : r ≤ stageR k a i)
    (hband : InStageBand k a i r N) (hb : 12 ≤ b) :
    ∃ rgF, RunsTo stageScanMatchStmt x α w rW rg3 b rgF 12 ∧
      StageInnerInv k a N i (r + 1) rgF := by
  have h5 : ∀ (rgA : Nat → Nat) (bA : Nat), 6 ≤ bA →
      rgA 10 = N → rgA 11 = Nat.size N → rgA 13 = i → rgA 14 = stageR k a i →
      rgA 15 = r → rgA 16 = stageLevelBase k a i r → rgA 17 = stageLevelWidth k a i r →
      rgA 18 = stageR k a i → rgA 20 = i → rgA 23 = r →
      ∃ rgF, RunsTo (.seq (.ite (.bin .eq (.reg 23) (.reg 18)) (.assign 12 (.const 2)) (.assign 12 (.const 1)))
        (.seq (.assign 22 (.const 1)) (.assign 19 (.const 1)))) x α w rW rgA bA rgF 6 ∧
        StageInnerInv k a N i (r + 1) rgF := by
    intro rgA bA hbA a10 a11 a13 a14 a15 a16 a17 a18 a20 a23
    have hite12 : RunsTo (.ite (.bin .eq (.reg 23) (.reg 18)) (.assign 12 (.const 2)) (.assign 12 (.const 1)))
        x α w rW rgA bA (Function.update rgA 12 (if r = stageR k a i then 2 else 1)) 4 := by
      by_cases htop : r = stageR k a i
      · have hcc : evalExpr x α w rW rgA (.bin .eq (.reg 23) (.reg 18)) ≠ 0 := by
          simp [evalExpr, evalBinOp, a23, a18, htop]
        simpa [htop, Expr.cost] using runsTo_ite_true (sE := .assign 12 (.const 1)) hcc
          (by simp [Expr.cost]; omega) (runsTo_assign_const 12 2 x α w rW rgA (bA - 3) (by omega))
      · have hcc : evalExpr x α w rW rgA (.bin .eq (.reg 23) (.reg 18)) = 0 := by
          simp [evalExpr, evalBinOp, a23, a18, htop]
        simpa [htop, Expr.cost] using runsTo_ite_false (sT := .assign 12 (.const 2)) hcc
          (by simp [Expr.cost]; omega) (runsTo_assign_const 12 1 x α w rW rgA (bA - 3) (by omega))
    set s6 := Function.update rgA 12 (if r = stageR k a i then 2 else 1)
    have htail : ∀ b2, bA - 4 ≤ b2 → b2 ≤ bA →
        RunsTo (.seq (.assign 22 (.const 1)) (.assign 19 (.const 1))) x α w rW s6 b2
          (Function.update (Function.update s6 22 1) 19 1) 2 := fun b2 hb2 _ =>
      runsTo_seq (runsTo_assign_const 22 1 x α w rW s6 b2 (by omega))
        (fun b3 hb3 _ => runsTo_assign_const 19 1 x α w rW _ b3 (by omega)) (by omega)
    refine ⟨Function.update (Function.update s6 22 1) 19 1,
      runsTo_seq hite12 htail (by omega),
      by simp [s6, a10], by simp [s6, a11], by simp [s6, a20], Or.inl ?_⟩
    exact ⟨by simp [s6]; split <;> omega, by simp, by simp, r, by omega, hrle, hband,
      by simp [s6, a13], by simp [s6, a14], by simp [s6, a15], by simp [s6, a16],
      by simp [s6, a17], by simp [s6]⟩
  have step1 := runsTo_assign 13 (.reg 20) x α w rW rg3 b (by simp [Expr.cost]; omega)
  have h1 : RunsTo (.assign 13 (.reg 20)) x α w rW rg3 b (Function.update rg3 13 i) 1 := by
    simpa [Expr.cost, evalExpr, h20] using step1
  refine runsTo_seq_exists (c₂ := 11) h1 (fun b1 hb1 _ => ?_) (by omega)
  set s1 := Function.update rg3 13 i
  have h2 : RunsTo (.assign 14 (.reg 18)) x α w rW s1 b1 (Function.update s1 14 (stageR k a i)) 1 := by
    simpa [Expr.cost, evalExpr, s1, h18] using runsTo_assign 14 (.reg 18) x α w rW s1 b1 (by simp [Expr.cost]; omega)
  refine runsTo_seq_exists (c₂ := 10) h2 (fun b2 hb2 _ => ?_) (by omega)
  set s2 := Function.update s1 14 (stageR k a i)
  have h3 : RunsTo (.assign 15 (.reg 23)) x α w rW s2 b2 (Function.update s2 15 r) 1 := by
    simpa [Expr.cost, evalExpr, s2, s1, h23] using
      runsTo_assign 15 (.reg 23) x α w rW s2 b2 (by simp [Expr.cost]; omega)
  refine runsTo_seq_exists (c₂ := 9) h3 (fun b3 hb3 _ => ?_) (by omega)
  set s3 := Function.update s2 15 r
  have h4 : RunsTo (.assign 16 (.reg 24)) x α w rW s3 b3 (Function.update s3 16 (stageLevelBase k a i r)) 1 := by
    simpa [Expr.cost, evalExpr, s3, s2, s1, h24] using
      runsTo_assign 16 (.reg 24) x α w rW s3 b3 (by simp [Expr.cost]; omega)
  refine runsTo_seq_exists (c₂ := 8) h4 (fun b4 hb4 _ => ?_) (by omega)
  set s4 := Function.update s3 16 (stageLevelBase k a i r)
  have h5s : RunsTo (.assign 17 (.reg 25)) x α w rW s4 b4 (Function.update s4 17 (stageLevelWidth k a i r)) 1 := by
    simpa [Expr.cost, evalExpr, s4, s3, s2, s1, h25] using
      runsTo_assign 17 (.reg 25) x α w rW s4 b4 (by simp [Expr.cost]; omega)
  refine runsTo_seq_exists (c₂ := 7) h5s (fun b5 hb5 _ => ?_) (by omega)
  set s5 := Function.update s4 17 (stageLevelWidth k a i r)
  rcases h5 s5 b5 (by omega)
    (by simp [s5, s4, s3, s2, s1, h10]) (by simp [s5, s4, s3, s2, s1, h11])
    (by simp [s5, s4, s3, s2, s1]) (by simp [s5, s4, s3, s2])
    (by simp [s5, s4, s3]) (by simp [s5, s4]) (by simp [s5])
    (by simp [s5, s4, s3, s2, s1, h18]) (by simp [s5, s4, s3, s2, s1, h20])
    (by simp [s5, s4, s3, s2, s1, h23]) with ⟨rgF, hrun, hinv⟩
  exact ⟨rgF, hrun.weaken (Nat.le_refl b5) (by omega) (by omega), hinv⟩

/-- Step lemma for `stageScanInnerBody k a` preserving `StageInnerInv`. -/
private theorem stageScanInnerBody_spec (k a N i r : Nat) (ha : 1 ≤ a)
    (x α w rW : Word) (rg : Nat → Nat) (b : Nat)
    (hrLt : r < stageR k a i + 1) (hRlt : stageR k a i < Nat.size N)
    (hinv : StageInnerInv k a N i r rg) (hb : 12 * Nat.size N + 60 ≤ b) :
    ∃ rg', RunsTo (stageScanInnerBody k a) x α w rW (Function.update rg 23 r) b rg'
        (12 * Nat.size N + 60) ∧
      StageInnerInv k a N i (r + 1) rg' := by
  set rg0 := Function.update rg 23 r
  rcases hinv with ⟨h10, h11, h20, hcases⟩
  have h0_10 : rg0 10 = N := by simp [rg0, h10]
  have h0_11 : rg0 11 = Nat.size N := by simp [rg0, h11]
  have h0_20 : rg0 20 = i := by simp [rg0, h20]
  have h0_23 : rg0 23 = r := by simp [rg0]
  rcases hcases with ⟨h12, h19, h22, r', hr'lt, hr'le, hband, h13, h14, h15, h16, h17, h12eq⟩ |
      ⟨h12, h19, h22, hrle, h18, h21, hprev⟩ |
      ⟨_, _, _, hreq, _, _⟩ |
      ⟨h12, h19, h22, hnone⟩
  · -- Already found: `lvlStop = 1`, skip.
    have hcnd : evalExpr x α w rW rg0 (.bin .eq (.reg 22) (.const 0)) = 0 := by
      simp [evalExpr, evalBinOp, rg0, h22]
    have hite : RunsTo (stageScanInnerBody k a) x α w rW rg0 b rg0 (12 * Nat.size N + 60) :=
      (runsTo_ite_false hcnd (by simp [Expr.cost]; omega)
        (runsTo_skip x α w rW rg0 (b - 3))).weaken (cost' := 12 * Nat.size N + 60)
          (Nat.le_refl b) (by simp [Expr.cost]) (by omega)
    refine ⟨rg0, hite, h0_10, h0_11, h0_20, Or.inl ?_⟩
    exact ⟨by simp [rg0, h12], by simp [rg0, h19], by simp [rg0, h22],
      r', by omega, hr'le, hband, by simp [rg0, h13], by simp [rg0, h14], by simp [rg0, h15],
      by simp [rg0, h16], by simp [rg0, h17], by simp [rg0, h12eq]⟩
  · -- Active (`lvlStop = 0`).
    have hcnd0 : evalExpr x α w rW rg0 (.bin .eq (.reg 22) (.const 0)) ≠ 0 := by
      simp [evalExpr, evalBinOp, rg0, h22]
    have h0_12 : rg0 12 = 0 := by simp [rg0, h12]
    have h0_18 : rg0 18 = stageR k a i := by simp [rg0, h18]
    have h0_19 : rg0 19 = 0 := by simp [rg0, h19]
    have h0_21 : rg0 21 = stageLevelExp k a i r := by simp [rg0, h21]
    have h0_22 : rg0 22 = 0 := by simp [rg0, h22]
    by_cases hexp : stageLevelExp k a i r < Nat.size N
    · have hcnd1 : evalExpr x α w rW rg0 (.bin .lt (.reg 21) (.reg 11)) ≠ 0 := by
        simp [evalExpr, evalBinOp, h0_21, h0_11, hexp]
      rcases powRegStmt_spec (advBase k) 21 24 26 (by decide) (by decide) (by decide)
        x α w rW rg0 (b - 6) (by rw [h0_21]; omega) with
        ⟨rg1, hpow1, h1_24, hfr1⟩
      have h1_24' : rg1 24 = stageLevelBase k a i r := by rw [h1_24, h0_21]; rfl
      have h1_18 : rg1 18 = stageR k a i := by rw [hfr1 18 (by decide) (by decide), h0_18]
      have h1_23 : rg1 23 = r := by rw [hfr1 23 (by decide) (by decide), h0_23]
      rcases hpow1 with ⟨_, b1, hle1, hex1, hrem1⟩
      have hrem1' : b - 6 - (5 * Nat.size N + 2) ≤ b1 := by rw [h0_21] at hrem1; omega
      rcases runsTo_assign 27 (.bin .sub (.reg 18) (.reg 23)) x α w rW rg1 b1
        (by simp [Expr.cost]; omega) with ⟨_, b2, hle2, hex2, hrem2⟩
      have hrem2' : b1 - 3 ≤ b2 := by simpa [Expr.cost] using hrem2
      set rg2 := Function.update rg1 27 (stageR k a i - r)
      have hev27 : evalExpr x α w rW rg1 (.bin .sub (.reg 18) (.reg 23)) = stageR k a i - r := by
        simp [evalExpr, evalBinOp, h1_18, h1_23]
      have hex2' : execStmt b1 (.assign 27 (.bin .sub (.reg 18) (.reg 23))) x α w rW rg1 =
          some (rg2, ⟨b2, hle2⟩) := by simpa [rg2, hev27] using hex2
      rcases powRegStmt_spec (advBase k) 27 25 26 (by decide) (by decide) (by decide)
        x α w rW rg2 b2 (by simp [rg2]; omega) with
        ⟨rg3, ⟨_, b3, hle3, hex3, hrem3⟩, h3_25, hfr3⟩
      have hrem3' : b2 - (5 * Nat.size N + 2) ≤ b3 := by simp [rg2] at hrem3; omega
      have h3_25' : rg3 25 = stageLevelWidth k a i r := by
        rw [h3_25]; simp [rg2, stageLevelWidth]
      have h3_eq : ∀ u, u ≠ 24 → u ≠ 25 → u ≠ 26 → u ≠ 27 → rg3 u = rg0 u := by
        intro u h24 h25 h26 h27
        rw [hfr3 u h25 h26]; simp [rg2, Function.update_of_ne h27, hfr1 u h24 h26]
      have h3_24 : rg3 24 = stageLevelBase k a i r := by
        rw [hfr3 24 (by decide) (by decide)]; simp [rg2, h1_24']
      have h3_10 : rg3 10 = N := by rw [h3_eq 10 (by decide) (by decide) (by decide) (by decide), h0_10]
      have h3_11 : rg3 11 = Nat.size N := by rw [h3_eq 11 (by decide) (by decide) (by decide) (by decide), h0_11]
      have h3_12 : rg3 12 = 0 := by rw [h3_eq 12 (by decide) (by decide) (by decide) (by decide), h0_12]
      have h3_18 : rg3 18 = stageR k a i := by rw [h3_eq 18 (by decide) (by decide) (by decide) (by decide), h0_18]
      have h3_19 : rg3 19 = 0 := by rw [h3_eq 19 (by decide) (by decide) (by decide) (by decide), h0_19]
      have h3_20 : rg3 20 = i := by rw [h3_eq 20 (by decide) (by decide) (by decide) (by decide), h0_20]
      have h3_21 : rg3 21 = stageLevelExp k a i r := by
        rw [h3_eq 21 (by decide) (by decide) (by decide) (by decide), h0_21]
      have h3_22 : rg3 22 = 0 := by rw [h3_eq 22 (by decide) (by decide) (by decide) (by decide), h0_22]
      have h3_23 : rg3 23 = r := by rw [h3_eq 23 (by decide) (by decide) (by decide) (by decide), h0_23]
      by_cases hmatch : stageLevelBase k a i r ≤ N ∧ N < stageLevelBase k a i r + stageLevelWidth k a i r
      · have hband : InStageBand k a i r N := ⟨hrle, hmatch.1, hmatch.2⟩
        have hcndM : evalExpr x α w rW rg3
            (.bin .mul (.bin .le (.reg 24) (.reg 10))
              (.bin .lt (.reg 10) (.bin .add (.reg 24) (.reg 25)))) ≠ 0 := by
          simp [evalExpr, evalBinOp, h3_24, h3_10, h3_25', hmatch.1, hmatch.2]
        rcases stageScanMatchStmt_spec k a N i r x α w rW rg3 (b3 - 9)
          h3_10 h3_11 h3_18 h3_20 h3_23 h3_24 h3_25' hrle hband (by omega) with
          ⟨rgF, hrecRuns, hinvF⟩
        have hiteM := runsTo_ite_true (sE := stageScanAdvance k a) hcndM
          (by simp [Expr.cost]; omega) hrecRuns
        rcases hiteM with ⟨_, b4, hle4, hex4, hrem4⟩
        have hbodyRuns : RunsTo
            (.seq (powRegStmt (advBase k) 21 24 26)
              (.seq (.assign 27 (.bin .sub (.reg 18) (.reg 23)))
                (.seq (powRegStmt (advBase k) 27 25 26)
                  (.ite
                    (.bin .mul
                      (.bin .le (.reg 24) (.reg 10))
                      (.bin .lt (.reg 10) (.bin .add (.reg 24) (.reg 25))))
                    stageScanMatchStmt
                    (stageScanAdvance k a)))))
            x α w rW rg0 (b - 6) rgF (12 * Nat.size N + 54) := by
          refine ⟨by omega, b4, by omega, ?_, by simp [Expr.cost] at hrem4; omega⟩
          rw [execStmt, hex1]; dsimp only
          rw [execStmt, hex2']; dsimp only
          rw [execStmt, hex3]; dsimp only
          rw [hex4]
        have hite1 := runsTo_ite_true (sE := .seq (.assign 22 (.const 1)) (.assign 19 (.const 1)))
          (budget := b - 3) (c := 12 * Nat.size N + 54) hcnd1 (by simp [Expr.cost]; omega)
          (by simpa [Expr.cost, show b - 3 - 3 = b - 6 by omega] using hbodyRuns)
        have hite0 := (runsTo_ite_true (sE := .skip) (budget := b) (c := 12 * Nat.size N + 57) hcnd0
          (by simp [Expr.cost]; omega)
          (by simpa [Expr.cost, show 3 + (12 * Nat.size N + 54) = 12 * Nat.size N + 57 by omega] using hite1)).weaken
          (cost' := 12 * Nat.size N + 60) (Nat.le_refl b) (by simp [Expr.cost]; omega) (by omega)
        exact ⟨rgF, hite0, hinvF⟩
      · have hnot : ¬ InStageBand k a i r N := fun ⟨_, h1, h2⟩ => hmatch ⟨h1, h2⟩
        have hcndM : evalExpr x α w rW rg3
            (.bin .mul (.bin .le (.reg 24) (.reg 10))
              (.bin .lt (.reg 10) (.bin .add (.reg 24) (.reg 25)))) = 0 := by
          simp only [evalExpr, evalBinOp, h3_24, h3_10, h3_25']
          by_cases h1 : stageLevelBase k a i r ≤ N
          · have h2 : ¬ N < stageLevelBase k a i r + stageLevelWidth k a i r := fun h => hmatch ⟨h1, h⟩
            simp [h1, h2]
          · simp [h1]
        rcases stageScanAdvance_spec k a N i r x α w rW rg3 (b3 - 9)
          h3_10 h3_11 h3_12 h3_18 h3_19 h3_20 h3_21 h3_22 h3_23 hrle hnot hprev (by omega) with
          ⟨rgF, hadvRuns, hinvF⟩
        have hiteM := runsTo_ite_false (sT := stageScanMatchStmt) hcndM
          (by simp [Expr.cost]; omega) hadvRuns
        rcases hiteM with ⟨_, b4, hle4, hex4, hrem4⟩
        have hbodyRuns : RunsTo
            (.seq (powRegStmt (advBase k) 21 24 26)
              (.seq (.assign 27 (.bin .sub (.reg 18) (.reg 23)))
                (.seq (powRegStmt (advBase k) 27 25 26)
                  (.ite
                    (.bin .mul
                      (.bin .le (.reg 24) (.reg 10))
                      (.bin .lt (.reg 10) (.bin .add (.reg 24) (.reg 25))))
                    stageScanMatchStmt
                    (stageScanAdvance k a)))))
            x α w rW rg0 (b - 6) rgF (12 * Nat.size N + 54) := by
          refine ⟨by omega, b4, by omega, ?_, by simp [Expr.cost] at hrem4; omega⟩
          rw [execStmt, hex1]; dsimp only
          rw [execStmt, hex2']; dsimp only
          rw [execStmt, hex3]; dsimp only
          rw [hex4]
        have hite1 := runsTo_ite_true (sE := .seq (.assign 22 (.const 1)) (.assign 19 (.const 1)))
          (budget := b - 3) (c := 12 * Nat.size N + 54) hcnd1 (by simp [Expr.cost]; omega)
          (by simpa [Expr.cost, show b - 3 - 3 = b - 6 by omega] using hbodyRuns)
        have hite0 := (runsTo_ite_true (sE := .skip) (budget := b) (c := 12 * Nat.size N + 57) hcnd0
          (by simp [Expr.cost]; omega)
          (by simpa [Expr.cost, show 3 + (12 * Nat.size N + 54) = 12 * Nat.size N + 57 by omega] using hite1)).weaken
          (cost' := 12 * Nat.size N + 60) (Nat.le_refl b) (by simp [Expr.cost]; omega) (by omega)
        exact ⟨rgF, hite0, hinvF⟩
    · -- `Nat.size N ≤ stageLevelExp k a i r`: abort scan (`lvlStop := 1; curStop := 1`).
      have hcnd1 : evalExpr x α w rW rg0 (.bin .lt (.reg 21) (.reg 11)) = 0 := by
        simp [evalExpr, evalBinOp, h0_21, h0_11, hexp]
      have hseq := runsTo_seq (runsTo_assign_const 22 1 x α w rW rg0 (b - 6) (by omega))
        (fun b2 hb2 _ => runsTo_assign_const 19 1 x α w rW _ b2 (by omega)) (by omega)
      have hite1 := runsTo_ite_false
        (sT := .seq (powRegStmt (advBase k) 21 24 26)
          (.seq (.assign 27 (.bin .sub (.reg 18) (.reg 23)))
            (.seq (powRegStmt (advBase k) 27 25 26)
              (.ite
                (.bin .mul
                  (.bin .le (.reg 24) (.reg 10))
                  (.bin .lt (.reg 10) (.bin .add (.reg 24) (.reg 25))))
                stageScanMatchStmt
                (stageScanAdvance k a)))))
        (budget := b - 3) (c := 2) hcnd1 (by simp [Expr.cost]; omega)
        (by simpa [Expr.cost, show b - 3 - 3 = b - 6 by omega] using hseq)
      have hite0 := (runsTo_ite_true (sE := .skip) (budget := b) (c := 5) hcnd0
        (by simp [Expr.cost]; omega) (by simpa [Expr.cost] using hite1)).weaken
        (cost' := 12 * Nat.size N + 60) (Nat.le_refl b) (by simp [Expr.cost]) (by omega)
      have hNlt : N < stageLevelBase k a i r := by
        have hK := (advBase_bounds k).1
        calc N < 2 ^ Nat.size N := Nat.lt_size_self N
          _ ≤ 2 ^ stageLevelExp k a i r := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ stageLevelBase k a i r := Nat.pow_le_pow_left hK _
      refine ⟨Function.update (Function.update rg0 22 1) 19 1, hite0,
        by simp [h0_10], by simp [h0_11], by simp [h0_20], Or.inr (Or.inr (Or.inr ?_))⟩
      refine ⟨by simp [h0_12], by simp, by simp, ?_⟩
      intro i' r' hcase
      rcases hcase with ⟨rfl, hr'le⟩ | hlti
      · by_cases hlt : r' < r
        · exact hprev r' hlt
        · exact not_inStageBand_of_lt_base ha hrle hNlt i' r' (Or.inl ⟨rfl, by omega, hr'le⟩)
      · exact not_inStageBand_of_lt_base ha hrle hNlt i' r' (Or.inr hlti)
  · omega
  · -- Already stopped with `found = 0`, `lvlStop = 1`: skip.
    have hcnd : evalExpr x α w rW rg0 (.bin .eq (.reg 22) (.const 0)) = 0 := by
      simp [evalExpr, evalBinOp, rg0, h22]
    have hite : RunsTo (stageScanInnerBody k a) x α w rW rg0 b rg0 (12 * Nat.size N + 60) :=
      (runsTo_ite_false hcnd (by simp [Expr.cost]; omega)
        (runsTo_skip x α w rW rg0 (b - 3))).weaken (cost' := 12 * Nat.size N + 60)
          (Nat.le_refl b) (by simp [Expr.cost]) (by omega)
    refine ⟨rg0, hite, h0_10, h0_11, h0_20, Or.inr (Or.inr (Or.inr ?_))⟩
    exact ⟨by simp [rg0, h12], by simp [rg0, h19], by simp [rg0, h22], hnone⟩

/-- Full specification of `stageScanStmt k a`: runs in `stageScanCost x.length` steps and
identifies the unique `(i, r)` with `InStageBand k a i r x.length` (or sets `regs' 12 = 0` when
`x.length` lies outside all stage bands). -/
theorem stageScanStmt_spec (k a : Nat) (ha : 1 ≤ a) (x α w rW : Word) (regs : Nat → Nat)
    (budget : Nat) (hb : stageScanCost x.length ≤ budget) :
    ∃ regs' : Nat → Nat,
      RunsTo (stageScanStmt k a) x α w rW regs budget regs' (stageScanCost x.length) ∧
      regs' 10 = x.length ∧ regs' 11 = Nat.size x.length ∧
      (∀ i r, InStageBand k a i r x.length →
        regs' 12 = (if r = stageR k a i then 2 else 1) ∧
        regs' 13 = i ∧ regs' 14 = stageR k a i ∧ regs' 15 = r ∧
        regs' 16 = stageLevelBase k a i r ∧ regs' 17 = stageLevelWidth k a i r) ∧
      ((∀ i r, ¬ InStageBand k a i r x.length) → regs' 12 = 0) := by
  set N := x.length
  set szN := Nat.size N
  have hb' : 20 + szN * (szN * (12 * szN + 61) + 21) ≤ budget := hb
  rcases runsTo_assign 10 .lenX x α w rW regs budget (by simp [Expr.cost]; omega) with
    ⟨_, b1, hle1, hex1, hrem1⟩
  simp only [Expr.cost] at hrem1
  set rg1 := Function.update regs 10 N
  have hex1' : execStmt budget (.assign 10 .lenX) x α w rW regs = some (rg1, ⟨b1, hle1⟩) := by
    simpa [rg1, evalExpr, N] using hex1
  rcases runsTo_assign 11 (.bitLen (.reg 10)) x α w rW rg1 b1 (by simp [Expr.cost]; omega) with
    ⟨_, b2, hle2, hex2, hrem2⟩
  simp only [Expr.cost] at hrem2
  set rg2 := Function.update rg1 11 szN
  have hev11 : evalExpr x α w rW rg1 (.bitLen (.reg 10)) = szN := by simp [evalExpr, rg1, szN]
  have hex2' : execStmt b1 (.assign 11 (.bitLen (.reg 10))) x α w rW rg1 = some (rg2, ⟨b2, hle2⟩) := by
    simpa [rg2, hev11] using hex2
  rcases runsTo_assign_const 12 0 x α w rW rg2 b2 (by omega) with
    ⟨_, b3, hle3, hex3, hrem3⟩
  set rg3 := Function.update rg2 12 0
  rcases runsTo_assign_const 18 (stageR k a 0) x α w rW rg3 b3 (by omega) with
    ⟨_, b4, hle4, hex4, hrem4⟩
  set rg4 := Function.update rg3 18 (stageR k a 0)
  rcases runsTo_assign_const 19 0 x α w rW rg4 b4 (by omega) with
    ⟨_, b5, hle5, hex5, hrem5⟩
  set rg5 := Function.update rg4 19 0
  have hinit : StageOuterInv k a N 0 rg5 := by
    refine ⟨by simp [rg5, rg4, rg3, rg2, rg1], by simp [rg5, rg4, rg3, rg2, szN],
      Or.inr (Or.inl ⟨by simp [rg5, rg4, rg3], by simp [rg5], by simp [rg5, rg4],
        fun _ h => absurd h (Nat.not_lt_zero _)⟩)⟩
  have hbound5 : evalExpr x α w rW rg5 (.reg 11) = szN := by simp [evalExpr, rg5, rg4, rg3, rg2]
  set outerStep := szN * (12 * szN + 61) + 20
  have hmulEq : szN * (outerStep + 1) = szN * (szN * (12 * szN + 61) + 21) := rfl
  rcases runsTo_loop_inv (Inv := StageOuterInv k a N) (regs₀ := rg5) (bound := .reg 11) (idxReg := 20)
    (body := .ite (.bin .eq (.reg 19) (.const 0))
      (.ite (.bin .lt (.reg 18) (.reg 11))
        (.seq (.assign 21 (.reg 18))
          (.seq (.assign 22 (.const 0))
            (.loop (.bin .add (.reg 18) (.const 1)) 23 (stageScanInnerBody k a))))
        (.assign 19 (.const 1)))
      .skip)
    (x := x) (α := α) (w := w) (r := rW) (budget := b5) (stepCost := outerStep)
    hinit
    (by simp only [Expr.cost, hbound5, hmulEq]; omega)
    (by
      intro idx b' rg _ ⟨h10, h11, hcases⟩ hb' _
      set rgI := Function.update rg 20 idx
      have hi10 : rgI 10 = N := by simp [rgI, h10]
      have hi11 : rgI 11 = szN := by simp [rgI, h11, szN]
      rcases hcases with ⟨h12, h19, i', hi'lt, r', hr'le, hband, h13, h14, h15, h16, h17, h12eq⟩ |
          ⟨h12, h19, h18, hprev⟩ | ⟨h12, h19, hnone⟩
      · have hcnd : evalExpr x α w rW rgI (.bin .eq (.reg 19) (.const 0)) = 0 := by
          simp [evalExpr, evalBinOp, rgI, h19]
        have hite := (runsTo_ite_false
          (sT := .ite (.bin .lt (.reg 18) (.reg 11))
            (.seq (.assign 21 (.reg 18))
              (.seq (.assign 22 (.const 0))
                (.loop (.bin .add (.reg 18) (.const 1)) 23 (stageScanInnerBody k a))))
            (.assign 19 (.const 1)))
          hcnd (by simp [Expr.cost]; omega)
          (runsTo_skip x α w rW rgI (b' - 3))).weaken (cost' := outerStep) (Nat.le_refl b')
            (by simp [Expr.cost, outerStep]) (by omega)
        refine ⟨rgI, hite, hi10, hi11, Or.inl ?_⟩
        exact ⟨by simp [rgI, h12], by simp [rgI, h19], i', by omega, r', hr'le, hband,
          by simp [rgI, h13], by simp [rgI, h14], by simp [rgI, h15],
          by simp [rgI, h16], by simp [rgI, h17], by simp [rgI, h12eq]⟩
      · have hcnd0 : evalExpr x α w rW rgI (.bin .eq (.reg 19) (.const 0)) ≠ 0 := by
          simp [evalExpr, evalBinOp, rgI, h19]
        have hi18 : rgI 18 = stageR k a idx := by simp [rgI, h18]
        by_cases hRlt : stageR k a idx < szN
        · have hcnd1 : evalExpr x α w rW rgI (.bin .lt (.reg 18) (.reg 11)) ≠ 0 := by
            simp [evalExpr, evalBinOp, hi18, hi11, hRlt]
          rcases runsTo_assign 21 (.reg 18) x α w rW rgI (b' - 6) (by simp [Expr.cost]; omega) with
            ⟨_, c1, hc1, hx1, hr1⟩
          simp only [Expr.cost] at hr1
          set s1 := Function.update rgI 21 (stageR k a idx)
          have hx1' : execStmt (b' - 6) (.assign 21 (.reg 18)) x α w rW rgI = some (s1, ⟨c1, hc1⟩) := by
            simpa [s1, evalExpr, hi18] using hx1
          rcases runsTo_assign_const 22 0 x α w rW s1 c1 (by omega) with
            ⟨_, c2, hc2, hx2, hr2⟩
          set s2 := Function.update s1 22 0
          have hinitIn : StageInnerInv k a N idx 0 s2 := by
            refine ⟨by simp [s2, s1, hi10], by simp [s2, s1, hi11, szN], by simp [s2, s1, rgI],
              Or.inr (Or.inl ⟨by simp [s2, s1, rgI, h12], by simp [s2, s1, rgI, h19], by simp [s2],
                Nat.zero_le _, by simp [s2, s1, hi18],
                by simp [s2, s1, stageLevelExp], fun _ h => absurd h (Nat.not_lt_zero _)⟩)⟩
          have hbdIn : evalExpr x α w rW s2 (.bin .add (.reg 18) (.const 1)) = stageR k a idx + 1 := by
            simp [evalExpr, evalBinOp, s2, s1, hi18]
          have hmulIn : (stageR k a idx + 1) * (12 * szN + 60 + 1) ≤ szN * (12 * szN + 61) :=
            Nat.mul_le_mul_right _ (by omega)
          rcases runsTo_loop_inv (Inv := StageInnerInv k a N idx) (regs₀ := s2)
            (bound := .bin .add (.reg 18) (.const 1)) (idxReg := 23)
            (body := stageScanInnerBody k a) (x := x) (α := α) (w := w) (r := rW)
            (budget := c2) (stepCost := 12 * szN + 60)
            hinitIn
            (by simp only [Expr.cost, hbdIn]; omega)
            (fun r' b'' rg'' hr' hinv'' hb'' _ =>
              stageScanInnerBody_spec k a N idx r' ha x α w rW rg'' b''
                (by rwa [hbdIn] at hr') hRlt hinv'' hb'') with
            ⟨rgF, ⟨_, c3, hc3, hx3, hr3⟩, hinvF⟩
          rw [hbdIn] at hinvF
          have hseqRuns : RunsTo
              (.seq (.assign 21 (.reg 18))
                (.seq (.assign 22 (.const 0))
                  (.loop (.bin .add (.reg 18) (.const 1)) 23 (stageScanInnerBody k a))))
              x α w rW rgI (b' - 6) rgF (outerStep - 6) := by
            refine ⟨by omega, c3, by omega, ?_, ?_⟩
            · rw [execStmt, hx1']; dsimp only; rw [execStmt, hx2]; dsimp only; rw [hx3]
            · simp only [Expr.cost, hbdIn] at hr3; omega
          have hite1 := runsTo_ite_true (sE := .assign 19 (.const 1)) (budget := b' - 3)
            (c := outerStep - 6) hcnd1 (by simp [Expr.cost, outerStep]; omega)
            (by simpa [Expr.cost, show b' - 3 - 3 = b' - 6 by omega] using hseqRuns)
          have hite0 := (runsTo_ite_true (sE := .skip) (budget := b') (c := outerStep - 3) hcnd0
            (by simp [Expr.cost, outerStep]; omega)
            (by simpa [Expr.cost, show 3 + (outerStep - 6) = outerStep - 3 by omega] using hite1)).weaken
            (cost' := outerStep) (Nat.le_refl b') (by simp [Expr.cost, outerStep]; omega) (by omega)
          rcases hinvF with ⟨f10, f11, _, fcases⟩
          refine ⟨rgF, hite0, f10, f11, ?_⟩
          rcases fcases with ⟨f12, f19, _, r', _, hr'le, hband, f13, f14, f15, f16, f17, f12eq⟩ |
              ⟨_, _, _, hleAbs, _, _, _⟩ | ⟨f12, f19, _, _, f18, fnoneIdx⟩ | ⟨f12, f19, _, fnoneGe⟩
          · exact Or.inl ⟨f12, f19, idx, by omega, r', hr'le, hband, f13, f14, f15, f16, f17, f12eq⟩
          · omega
          · refine Or.inr (Or.inl ⟨f12, f19, f18, fun i' hi' r' hbd => ?_⟩)
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | rfl
            · exact hprev i' hlt r' hbd
            · exact fnoneIdx r' hbd.1 hbd
          · refine Or.inr (Or.inr ⟨f12, f19, fun i' r' hbd => ?_⟩)
            by_cases hlt : i' < idx
            · exact hprev i' hlt r' hbd
            · by_cases heq : i' = idx
              · subst heq; exact fnoneGe i' r' (Or.inl ⟨rfl, hbd.1⟩) hbd
              · exact fnoneGe i' r' (Or.inr (by omega)) hbd
        · have hcnd1 : evalExpr x α w rW rgI (.bin .lt (.reg 18) (.reg 11)) = 0 := by
            simp [evalExpr, evalBinOp, hi18, hi11, hRlt]
          have hite1 := runsTo_ite_false
            (sT := .seq (.assign 21 (.reg 18))
              (.seq (.assign 22 (.const 0))
                (.loop (.bin .add (.reg 18) (.const 1)) 23 (stageScanInnerBody k a))))
            (budget := b' - 3) (c := 1) hcnd1 (by simp [Expr.cost]; omega)
            (by simpa [Expr.cost, show b' - 3 - 3 = b' - 6 by omega] using
              runsTo_assign_const 19 1 x α w rW rgI (b' - 6) (by omega))
          have hite0 := (runsTo_ite_true (sE := .skip) (budget := b') (c := 4) hcnd0
            (by simp [Expr.cost]; omega)
            (by simpa [Expr.cost] using hite1)).weaken
            (cost' := outerStep) (Nat.le_refl b') (by simp [Expr.cost, outerStep]) (by omega)
          have hNlt : N < stageLevelBase k a idx 0 := by
            have hK := (advBase_bounds k).1
            calc N < 2 ^ szN := Nat.lt_size_self N
              _ ≤ 2 ^ stageR k a idx := Nat.pow_le_pow_right (by omega) (by omega)
              _ ≤ (advBase k) ^ stageR k a idx := Nat.pow_le_pow_left hK _
              _ = stageLevelBase k a idx 0 := by simp [stageLevelBase, stageLevelExp]
          refine ⟨Function.update rgI 19 1, hite0, by simp [hi10], by simp [hi11, szN], Or.inr (Or.inr ?_)⟩
          refine ⟨by simp [rgI, h12], by simp, fun i' r' hbd => ?_⟩
          by_cases hlt : i' < idx
          · exact hprev i' hlt r' hbd
          · by_cases heq : i' = idx
            · subst heq
              exact not_inStageBand_of_lt_base ha (Nat.zero_le _) hNlt i' r'
                (Or.inl ⟨rfl, Nat.zero_le _, hbd.1⟩) hbd
            · exact not_inStageBand_of_lt_base ha (Nat.zero_le _) hNlt i' r'
                (Or.inr (by omega)) hbd
      · have hcnd : evalExpr x α w rW rgI (.bin .eq (.reg 19) (.const 0)) = 0 := by
          simp [evalExpr, evalBinOp, rgI, h19]
        have hite := (runsTo_ite_false
          (sT := .ite (.bin .lt (.reg 18) (.reg 11))
            (.seq (.assign 21 (.reg 18))
              (.seq (.assign 22 (.const 0))
                (.loop (.bin .add (.reg 18) (.const 1)) 23 (stageScanInnerBody k a))))
            (.assign 19 (.const 1)))
          hcnd (by simp [Expr.cost]; omega)
          (runsTo_skip x α w rW rgI (b' - 3))).weaken (cost' := outerStep) (Nat.le_refl b')
            (by simp [Expr.cost, outerStep]) (by omega)
        exact ⟨rgI, hite, hi10, hi11, Or.inr (Or.inr ⟨by simp [rgI, h12], by simp [rgI, h19], hnone⟩)⟩) with
    ⟨regsF, ⟨_, bF, hleF, hexF, hremF⟩, hF10, hF11, hFcases⟩
  rw [hbound5] at hFcases
  refine ⟨regsF, ⟨hb, bF, by omega, ?_, ?_⟩, hF10, hF11, ?_, ?_⟩
  · unfold stageScanStmt
    rw [execStmt, hex1']; dsimp only; rw [execStmt, hex2']; dsimp only
    rw [execStmt, hex3]; dsimp only; rw [execStmt, hex4]; dsimp only
    rw [execStmt, hex5]; dsimp only; rw [hexF]
  · clear hFcases hF10 hF11
    simp only [Expr.cost, hbound5, hmulEq] at hremF
    change budget - (20 + szN * (szN * (12 * szN + 61) + 21)) ≤ bF
    omega
  · intro i r hband
    rcases hFcases with ⟨_, _, i', _, r', _, hband', h13, h14, h15, h16, h17, h12eq⟩ |
        ⟨_, _, _, hprev⟩ | ⟨_, _, hnone⟩
    · have ⟨hiEq, hrEq⟩ := inStageBand_unique ha hband hband'
      subst hiEq; subst hrEq
      exact ⟨h12eq, h13, h14, h15, h16, h17⟩
    · have hiLt : i < szN := (stage_bounds_of_le ha hband.2.1).2.2.1
      exact absurd hband (hprev i hiLt r)
    · exact absurd hband (hnone i r)
  · intro hnone
    rcases hFcases with ⟨_, _, i', _, r', _, hband', _⟩ | ⟨h12, _⟩ | ⟨h12, _⟩
    · exact absurd hband' (hnone i' r')
    · exact h12
    · exact h12

/-- First half of `diagSimBranch`: unpacks `(pCode, c)`, computes `L_0 = K^{R_i}`, `j`, `aCode`,
and `S(i, r + 1) = B ^ d`. -/
def diagSimStep1 (k a : Nat) : Stmt :=
  .seq (triUnpairStmt 13 0 1 28 26)
    (.seq (powRegStmt (advBase k) 14 2 26)
      (.seq (.assign 3 (.bin .sub (.reg 10) (.reg 16)))
        (.seq (.assign 28 (.bin .div (.reg 3) (.const (advBase k))))
          (.seq (.assign 29 (.bin .mod (.reg 3) (.const (advBase k))))
            (powConstStmt (treeJump k a) 16 24 26)))))

/-- Second half of `diagSimBranch`: computes `parentLen`, `tParent`, reads `bitsVal (x.take L_0)`,
and universally simulates `decodeProg (stageProgCode i)`. -/
def diagSimStep2 (k a : Nat) : Stmt :=
  .seq (.assign 25 (.bin .add (.reg 24) (.reg 28)))
    (.seq (.assign 24 (.bin .add (.reg 25) (.const 1)))
      (.seq (powConstStmt a 24 27 26)
        (.seq
          (.assign 27
            (.bin .add
              (.bin .mul (.bin .add (.reg 1) (.const 1)) (.reg 27))
              (.bin .add (.reg 1) (.const 1))))
          (.seq (.assign 28 (.const 0))
            (.seq (bitsValSliceStmt 28 2 24 26)
              (.sim (.reg 0)
                (.bitsNat (.reg 25) (.reg 24))
                (.bitsNat (.const k) (.reg 29))
                (.sliceW (.reg 27))
                (.sliceR (.reg 27))
                (.reg 27) 4))))))

/-- Non-top simulation branch of `diagProg S k a` (invoked when `found = 1`). -/
def diagSimBranch (k a : Nat) : Stmt :=
  .ite (.bitA (.const 0)) (.seq (diagSimStep1 k a) (diagSimStep2 k a)) (.assign 4 (.const 1))

/-- First half of `diagFlipBranch`: unpacks `(pCode, c)`, computes `L_0 = K^{R_i}`, and reads
`bitsVal ((x.drop k).take (L_0 - k))`. -/
def diagFlipStep1 (k : Nat) : Stmt :=
  .seq (triUnpairStmt 13 0 27 28 26)
    (.seq (powRegStmt (advBase k) 14 28 26)
      (.seq (.assign 24 (.const k))
        (.seq (.assign 25 (.bin .sub (.reg 28) (.const k)))
          (bitsValSliceStmt 24 25 29 26))))

/-- Second half of `diagFlipBranch`: computes `n_0`, `t_0`, and invokes `S.bruteStmt`. -/
def diagFlipStep2 (S : SemanticSpec) (k a : Nat) : Stmt :=
  .seq (.assign 1 (.bin .add (.reg 28) (.bin .mod (.reg 29) (.reg 28))))
    (.seq (.assign 2 (.const k))
      (.seq (.assign 24 (.bin .add (.reg 1) (.const 1)))
        (.seq (powConstStmt a 24 3 26)
          (.seq
            (.assign 3
              (.bin .add
                (.bin .mul (.bin .add (.reg 27) (.const 1)) (.reg 3))
                (.bin .add (.reg 27) (.const 1))))
            S.bruteStmt))))

/-- Top flip branch of `diagProg S k a` (invoked when `found = 2`, i.e., `N = stageTop k a i`). -/
def diagFlipBranch (S : SemanticSpec) (k a : Nat) : Stmt :=
  .seq (diagFlipStep1 k) (diagFlipStep2 S k a)

/-- Unified `K`-ary length-indexed delayed diagonalization machine `D_{S, k, a}` using `1` bit of
advice and running in `O((n + 1) ^ (treeTargetExp k a))` time. -/
def diagProg (S : SemanticSpec) (k a : Nat) : AdvProg where
  body :=
    .seq (stageScanStmt k a)
      (.ite (.bin .eq (.reg 12) (.const 1))
        (diagSimBranch k a)
        (.ite (.bin .eq (.reg 12) (.const 2))
          (diagFlipBranch S k a)
          (.assign 4 (.const 1))))
  outReg := 4

/-- Polynomial runtime constant `diagConst k a` for `diagProg S k a`. -/
def diagConst (k a : Nat) : Nat :=
  110000 + 10 * treeJump k a + 10 * a

/-- Target polynomial runtime `diagTime k a N` of `diagProg S k a` at length `N`. -/
def diagTime (k a N : Nat) : Nat :=
  diagConst k a * (N + 1) ^ (treeTargetExp k a) + diagConst k a

/-- Arithmetic domination: at any non-top level `(i, r)` (`r < R_i`), the parent time budget
`tParent` and total simulation cost fit comfortably inside `diagTime k a N`. -/
theorem diagSim_budget_le (k a i r N : Nat) (ha : 1 ≤ a) (hband : InStageBand k a i r N)
    (hrLt : r < stageR k a i) :
    let j := (N - stageLevelBase k a i r) / advBase k
    let parentLen := stageLevelBase k a i (r + 1) + j
    let pCode := stageProgCode i
    let tParent := stageTime a i parentLen
    tParent ≤ diagTime k a N ∧
    stageScanCost N + 50 + (15 * (i + 1) + 20) + (5 * stageR k a i + 2) +
      (5 * treeJump k a + 2) + (5 * a + 2) + (15 * stageLevelBase k a i 0 + 2) +
      simStepBound pCode tParent + 100 ≤ diagTime k a N := by
  intro j parentLen pCode tParent
  set K := advBase k
  set d := treeJump k a
  set szN := Nat.size N
  have hK := (advBase_bounds k).1
  have hd := four_le_treeJump k a ha
  rcases hband with ⟨_, hbandLo, hbandHi⟩
  rcases stage_bounds_of_le ha hbandLo with ⟨_, hRlt, hilt, _⟩
  have hszLe : szN ≤ N := Nat.size_le.mpr Nat.lt_two_pow_self
  have hL0le : stageLevelBase k a i 0 ≤ N := by
    have hle : stageLevelBase k a i 0 ≤ stageLevelBase k a i r := by
      unfold stageLevelBase stageLevelExp
      exact Nat.pow_le_pow_right (by omega)
        (by simpa using Nat.le_mul_of_pos_right _ (Nat.one_le_pow r d (by omega)))
    exact Nat.le_trans hle hbandLo
  have hjLt : j < K ^ (stageR k a i - r - 1) := by
    have hsub : N - stageLevelBase k a i r < stageLevelWidth k a i r := by omega
    have hwid : stageLevelWidth k a i r = K * K ^ (stageR k a i - r - 1) := by
      unfold stageLevelWidth
      conv_lhs => rw [show stageR k a i - r = (stageR k a i - r - 1) + 1 by omega]
      rw [pow_succ']
    rw [hwid] at hsub
    exact Nat.div_lt_of_lt_mul hsub
  have hN_eq : N = stageLevelBase k a i r + K * j + (N - stageLevelBase k a i r) % K := by
    have hdm : K * j + (N - stageLevelBase k a i r) % K = N - stageLevelBase k a i r := by
      simpa [j, K] using Nat.div_add_mod (N - stageLevelBase k a i r) K
    omega
  have hparLe : parentLen ≤ N ^ d := by
    have hsp := stage_parent_le_pow (k := k) (a := a) (i := i) (r := r)
      (j := j) (aCode := (N - stageLevelBase k a i r) % K) ha hrLt hjLt
    rwa [← hN_eq] at hsp
  have hpar1 : parentLen + 1 ≤ (N + 1) ^ d := by
    have hNd : N ^ d + 1 ≤ (N + 1) ^ d := by
      have hge1 : 1 ≤ d := by omega
      have hstep : ∀ m, 1 ≤ m → N ^ m + 1 ≤ (N + 1) ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
            cases m with
            | zero => simp
            | succ m' =>
                have ih' : N ^ (m' + 1) + 1 ≤ (N + 1) ^ (m' + 1) := ih (by omega)
                change N ^ (m' + 1 + 1) + 1 ≤ (N + 1) ^ (m' + 1 + 1)
                have hL : N ^ (m' + 1 + 1) = N ^ (m' + 1) * N := pow_succ N (m' + 1)
                have hR : (N + 1) ^ (m' + 1 + 1) = (N + 1) ^ (m' + 1) * (N + 1) :=
                  pow_succ (N + 1) (m' + 1)
                have hmul := Nat.mul_le_mul_right (N + 1) ih'
                have hexp : (N ^ (m' + 1) + 1) * (N + 1) = N ^ (m' + 1) * N + N ^ (m' + 1) + N + 1 := by ring
                omega
      exact hstep d hge1
    omega
  have hparPow : (parentLen + 1) ^ a ≤ (N + 1) ^ (a * d) := by
    calc (parentLen + 1) ^ a ≤ ((N + 1) ^ d) ^ a := Nat.pow_le_pow_left hpar1 a
      _ = (N + 1) ^ (d * a) := by rw [← pow_mul]
      _ = (N + 1) ^ (a * d) := by rw [Nat.mul_comm]
  have hcLe : (triUnpair i).2 ≤ szN := Nat.le_trans (triUnpair_le i).2 (Nat.le_of_lt hilt)
  have hpSz : Nat.size pCode ≤ szN :=
    Nat.le_trans (Nat.size_le.mpr Nat.lt_two_pow_self) (Nat.le_trans (triUnpair_le i).1 (Nat.le_of_lt hilt))
  have hpowPos : 1 ≤ (N + 1) ^ (a * d) := Nat.one_le_pow _ _ (by omega)
  have ht1 : tParent + 1 ≤ 2 * (szN + 1) * (N + 1) ^ (a * d) := by
    have h1 : ((triUnpair i).2 + 1) * (parentLen + 1) ^ a ≤ (szN + 1) * (N + 1) ^ (a * d) :=
      Nat.mul_le_mul (by omega) hparPow
    have h2 : (triUnpair i).2 + 2 ≤ (szN + 1) * (N + 1) ^ (a * d) := by
      have : (szN + 1) ≤ (szN + 1) * (N + 1) ^ (a * d) := Nat.le_mul_of_pos_right _ hpowPos
      have hpos : (triUnpair i).2 + 1 ≤ szN := by
        have := (triUnpair_le i).2; omega
      omega
    have hsum : (szN + 1) * (N + 1) ^ (a * d) + (szN + 1) * (N + 1) ^ (a * d) =
        2 * (szN + 1) * (N + 1) ^ (a * d) := by ring
    change ((triUnpair i).2 + 1) * (parentLen + 1) ^ a + ((triUnpair i).2 + 1) + 1 ≤
      2 * (szN + 1) * (N + 1) ^ (a * d)
    omega
  have hsimLe : simStepBound pCode tParent ≤ 512 * (N + 1) ^ (treeTargetExp k a) + 4 := by
    unfold simStepBound
    have hmul : 4 * (Nat.size pCode + 1) * (tParent + 1) ≤
        8 * (szN + 1) ^ 2 * (N + 1) ^ (a * d) := by
      have h1 : Nat.size pCode + 1 ≤ szN + 1 := by omega
      calc 4 * (Nat.size pCode + 1) * (tParent + 1)
          ≤ 4 * (szN + 1) * (2 * (szN + 1) * (N + 1) ^ (a * d)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 h1) ht1
        _ = 8 * (szN + 1) ^ 2 * (N + 1) ^ (a * d) := by ring
    have hsq : (szN + 1) ^ 2 ≤ 64 * (N + 1) :=
      Nat.le_trans (size_add_one_sq_le N) (Nat.mul_le_mul_right (N + 1) (by decide))
    have h2 : 8 * (szN + 1) ^ 2 * (N + 1) ^ (a * d) ≤ 512 * (N + 1) ^ (treeTargetExp k a) := by
      have hpowT : (N + 1) ^ (treeTargetExp k a) = (N + 1) ^ (a * d) * (N + 1) := by
        unfold treeTargetExp; rw [pow_succ]
      rw [hpowT]
      calc 8 * (szN + 1) ^ 2 * (N + 1) ^ (a * d)
          ≤ 8 * (64 * (N + 1)) * (N + 1) ^ (a * d) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hsq)
        _ = 512 * ((N + 1) ^ (a * d) * (N + 1)) := by ring
    omega
  have hN1_le_pow : N + 1 ≤ (N + 1) ^ (treeTargetExp k a) :=
    Nat.le_self_pow (by unfold treeTargetExp; omega) (N + 1)
  have hpowT_pos : 1 ≤ (N + 1) ^ (treeTargetExp k a) := Nat.one_le_pow _ _ (by omega)
  have hscan := stageScanCost_le_linear N
  have hdiag : 110000 * (N + 1) ^ (treeTargetExp k a) + 10 * d + 10 * a ≤ diagTime k a N := by
    unfold diagTime diagConst
    have h1 : 110000 * (N + 1) ^ (treeTargetExp k a) ≤
        (110000 + 10 * treeJump k a + 10 * a) * (N + 1) ^ (treeTargetExp k a) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have htLe : tParent ≤ 512 * (N + 1) ^ (treeTargetExp k a) + 4 := by
    have : tParent ≤ simStepBound pCode tParent := by
      unfold simStepBound
      have h1 : 1 ≤ Nat.size pCode + 1 := by omega
      have h2 : 4 * 1 * (tParent + 1) ≤ 4 * (Nat.size pCode + 1) * (tParent + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h1)
      omega
    omega
  constructor
  · omega
  · have hlin : stageScanCost N + 50 + (15 * (i + 1) + 20) + (5 * stageR k a i + 2) +
        (15 * stageLevelBase k a i 0 + 2) + 100 ≤ 103000 * (N + 1) := by
      omega
    have hlinPow : 103000 * (N + 1) ≤ 103000 * (N + 1) ^ (treeTargetExp k a) :=
      Nat.mul_le_mul_left 103000 hN1_le_pow
    omega

/-- Exact evaluation of `diagProg S k a` outside all stage bands: returns `some false`. -/
theorem evalProg_diagProg_outside (S : SemanticSpec) (k a : Nat) (ha : 1 ≤ a)
    (x α w rW : Word) (hnone : ∀ i r, ¬ InStageBand k a i r x.length) :
    evalProg (diagProg S k a) x α w rW (diagTime k a x.length) = some false := by
  set N := x.length
  set T := diagTime k a N
  have hscan_le : stageScanCost N + 20 ≤ T := by
    have h1 := stageScanCost_le_linear N
    have h2 : N + 1 ≤ (N + 1) ^ (treeTargetExp k a) :=
      Nat.le_self_pow (by unfold treeTargetExp; omega) (N + 1)
    have h3 : 102400 * (N + 1) ≤ 110000 * (N + 1) ^ (treeTargetExp k a) :=
      Nat.mul_le_mul (by omega) h2
    unfold T diagTime diagConst
    have h4 : 110000 * (N + 1) ^ (treeTargetExp k a) ≤
        (110000 + 10 * treeJump k a + 10 * a) * (N + 1) ^ (treeTargetExp k a) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  rcases stageScanStmt_spec k a ha x α w rW (fun _ => 0) T (by change stageScanCost N ≤ T; omega) with
    ⟨rg1, hscan, _, _, _, hfound0⟩
  have hscan' : RunsTo (stageScanStmt k a) x α w rW (fun _ => 0) T rg1 (stageScanCost N) := hscan
  have hf0 : rg1 12 = 0 := hfound0 hnone
  rcases runsTo_seq_exists (c₂ := 10) (P := fun rg => rg 4 = 1) hscan' (by
    intro b hblo _
    have hc1 : evalExpr x α w rW rg1 (.bin .eq (.reg 12) (.const 1)) = 0 := by
      simp [evalExpr, evalBinOp, hf0]
    have hc2 : evalExpr x α w rW rg1 (.bin .eq (.reg 12) (.const 2)) = 0 := by
      simp [evalExpr, evalBinOp, hf0]
    have hite2 : RunsTo (.ite (.bin .eq (.reg 12) (.const 2)) (diagFlipBranch S k a) (.assign 4 (.const 1)))
        x α w rW rg1 (b - 3) (Function.update rg1 4 1) 4 := by
      simpa [Expr.cost] using runsTo_ite_false (sT := diagFlipBranch S k a) hc2
        (by simp [Expr.cost]; omega) (runsTo_assign_const 4 1 x α w rW rg1 (b - 3 - 3) (by omega))
    have hite1 := (runsTo_ite_false (sT := diagSimBranch k a) (c := 4) hc1
      (by simp [Expr.cost]; omega) (by simpa [Expr.cost] using hite2)).weaken
      (cost' := 10) (Nat.le_refl b) (by simp [Expr.cost]) (by omega)
    exact ⟨Function.update rg1 4 1, hite1, by simp⟩) (by omega) with ⟨rgF, hruns, h4⟩
  rw [evalProg_of_runsTo hruns]; simp [diagProg, h4, decodeTri]

/-- First half of `diagSimBranch`: unpacks `(pCode, c)`, computes `L_0 = K^{R_i}`, `j`, `aCode`,
and `S(i, r + 1) = B ^ d`. -/
private theorem diagSimStep1_spec (k a i r N : Nat) (x α w rW : Word) (rg1 : Nat → Nat) (b0 : Nat)
    (h10 : rg1 10 = N) (h13 : rg1 13 = i) (h14 : rg1 14 = stageR k a i)
    (h16 : rg1 16 = stageLevelBase k a i r)
    (hb : (15 * (i + 1) + 20) + (5 * stageR k a i + 2) + (5 * treeJump k a + 2) + 12 ≤ b0) :
    let off := N - stageLevelBase k a i r
    ∃ s6, RunsTo (diagSimStep1 k a) x α w rW rg1 b0 s6
      ((15 * (i + 1) + 20) + (5 * stageR k a i + 2) + (5 * treeJump k a + 2) + 12) ∧
      s6 0 = stageProgCode i ∧ s6 1 = (triUnpair i).2 ∧ s6 2 = stageLevelBase k a i 0 ∧
      s6 24 = stageLevelBase k a i (r + 1) ∧ s6 28 = off / advBase k ∧ s6 29 = off % advBase k := by
  intro off
  unfold diagSimStep1
  rcases triUnpairStmt_spec 13 0 1 28 26 (by decide) x α w rW rg1 b0 (by rw [h13]; omega) with
    ⟨s1, h1, hs1_0, hs1_1, hfr1⟩
  have h1' : RunsTo (triUnpairStmt 13 0 1 28 26) x α w rW rg1 b0 s1 (15 * (i + 1) + 20) := by
    simpa [h13] using h1
  have hs1_10 : s1 10 = N := by rw [hfr1 10 (by decide) (by decide) (by decide) (by decide), h10]
  have hs1_14 : s1 14 = stageR k a i := by rw [hfr1 14 (by decide) (by decide) (by decide) (by decide), h14]
  have hs1_16 : s1 16 = stageLevelBase k a i r := by
    rw [hfr1 16 (by decide) (by decide) (by decide) (by decide), h16]
  rcases runsTo_seq_exists (c₂ := (5 * stageR k a i + 2) + (5 * treeJump k a + 2) + 12) h1'
    (fun c1 hc1 _ => by
      rcases powRegStmt_spec (advBase k) 14 2 26 (by decide) (by decide) (by decide)
        x α w rW s1 c1 (by rw [hs1_14]; omega) with ⟨s2, h2, hs2_2, hfr2⟩
      have h2' : RunsTo (powRegStmt (advBase k) 14 2 26) x α w rW s1 c1 s2 (5 * stageR k a i + 2) := by
        simpa [hs1_14] using h2
      have hs2_2' : s2 2 = stageLevelBase k a i 0 := by
        rw [hs2_2, hs1_14]; simp [stageLevelBase, stageLevelExp]
      have hs2_0 : s2 0 = stageProgCode i := by rw [hfr2 0 (by decide) (by decide), hs1_0, h13]; rfl
      have hs2_1 : s2 1 = (triUnpair i).2 := by rw [hfr2 1 (by decide) (by decide), hs1_1, h13]
      have hs2_10 : s2 10 = N := by rw [hfr2 10 (by decide) (by decide), hs1_10]
      have hs2_16 : s2 16 = stageLevelBase k a i r := by rw [hfr2 16 (by decide) (by decide), hs1_16]
      rcases runsTo_seq_exists (c₂ := (5 * treeJump k a + 2) + 12) h2' (fun c2 hc2 _ => by
        have h3 : RunsTo (.assign 3 (.bin .sub (.reg 10) (.reg 16))) x α w rW s2 c2
            (Function.update s2 3 off) 3 := by
          simpa [Expr.cost, evalExpr, evalBinOp, hs2_10, hs2_16, off] using
            runsTo_assign 3 (.bin .sub (.reg 10) (.reg 16)) x α w rW s2 c2 (by simp [Expr.cost]; omega)
        set s3 := Function.update s2 3 off
        rcases runsTo_seq_exists (c₂ := (5 * treeJump k a + 2) + 9) h3 (fun c3 hc3 _ => by
          have h4 : RunsTo (.assign 28 (.bin .div (.reg 3) (.const (advBase k)))) x α w rW s3 c3
              (Function.update s3 28 (off / advBase k)) 3 := by
            simpa [Expr.cost, evalExpr, evalBinOp, s3] using
              runsTo_assign 28 (.bin .div (.reg 3) (.const (advBase k))) x α w rW s3 c3 (by simp [Expr.cost]; omega)
          set s4 := Function.update s3 28 (off / advBase k)
          rcases runsTo_seq_exists (c₂ := (5 * treeJump k a + 2) + 6) h4 (fun c4 hc4 _ => by
            have h5 : RunsTo (.assign 29 (.bin .mod (.reg 3) (.const (advBase k)))) x α w rW s4 c4
                (Function.update s4 29 (off % advBase k)) 3 := by
              simpa [Expr.cost, evalExpr, evalBinOp, s4, s3] using
                runsTo_assign 29 (.bin .mod (.reg 3) (.const (advBase k))) x α w rW s4 c4 (by simp [Expr.cost]; omega)
            set s5 := Function.update s4 29 (off % advBase k)
            let P1 : (Nat → Nat) → Prop := fun s6 =>
              s6 0 = stageProgCode i ∧ s6 1 = (triUnpair i).2 ∧ s6 2 = stageLevelBase k a i 0 ∧
              s6 24 = stageLevelBase k a i (r + 1) ∧ s6 28 = off / advBase k ∧ s6 29 = off % advBase k
            rcases runsTo_seq_exists (c₂ := 5 * treeJump k a + 2) (P := P1) h5 (fun c5 hc5 _ => by
              rcases powConstStmt_spec (treeJump k a) 16 24 26 (by decide) (by decide) (by decide)
                x α w rW s5 c5 (by omega) with ⟨s6, h6, hs6_24, hfr6⟩
              exact ⟨s6, h6,
                by rw [hfr6 0 (by decide) (by decide)]; simp [s5, s4, s3, hs2_0],
                by rw [hfr6 1 (by decide) (by decide)]; simp [s5, s4, s3, hs2_1],
                by rw [hfr6 2 (by decide) (by decide)]; simp [s5, s4, s3, hs2_2'],
                by rw [hs6_24]; simp [s5, s4, s3, hs2_16, stageLevelBase_succ],
                by rw [hfr6 28 (by decide) (by decide)]; simp [s5, s4],
                by rw [hfr6 29 (by decide) (by decide)]; simp [s5]⟩) (by omega) with ⟨s6, hrun, hres⟩
            exact ⟨s6, hrun.weaken (Nat.le_refl c4) (by omega) (by omega), hres⟩) (by omega) with ⟨s6, hrun, hres⟩
          exact ⟨s6, hrun.weaken (Nat.le_refl c3) (by omega) (by omega), hres⟩) (by omega) with ⟨s6, hrun, hres⟩
        exact ⟨s6, hrun.weaken (Nat.le_refl c2) (by omega) (by omega), hres⟩) (by omega) with ⟨s6, hrun, hres⟩
      exact ⟨s6, hrun.weaken (Nat.le_refl c1) (by omega) (by omega), hres⟩) (by omega) with ⟨s6, hrun, hres⟩
  exact ⟨s6, hrun.weaken (Nat.le_refl b0) (by omega) (by omega), hres⟩

/-- Second half of `diagSimBranch`: computes `parentLen`, `tParent`, reads `bitsVal (x.take L_0)`,
and universally simulates `decodeProg (stageProgCode i)`. -/
private theorem diagSimStep2_spec (k a i r : Nat) (x α w rW : Word) (s6 : Nat → Nat) (c6 : Nat)
    (hL0 : stageLevelBase k a i 0 ≤ x.length)
    (hs0 : s6 0 = stageProgCode i) (hs1 : s6 1 = (triUnpair i).2)
    (hs2 : s6 2 = stageLevelBase k a i 0) (hs24 : s6 24 = stageLevelBase k a i (r + 1))
    (j aCode : Nat) (hs28 : s6 28 = j) (hs29 : s6 29 = aCode)
    (hb : (5 * a + 2) + (15 * stageLevelBase k a i 0 + 2) +
      simStepBound (stageProgCode i) (stageTime a i (stageLevelBase k a i (r + 1) + j)) + 40 ≤ c6) :
    let parentLen := stageLevelBase k a i (r + 1) + j
    let tParent := stageTime a i parentLen
    ∃ sF, RunsTo (diagSimStep2 k a) x α w rW s6 c6 sF
      ((5 * a + 2) + (15 * stageLevelBase k a i 0 + 2) + simStepBound (stageProgCode i) tParent + 40) ∧
      decodeTri (sF 4) = evalProg (decodeProg (stageProgCode i))
        (bitsOf parentLen (bitsVal (x.take (stageLevelBase k a i 0))))
        (bitsOf k aCode) (w.take tParent) (rW.take tParent) tParent := by
  intro parentLen tParent
  unfold diagSimStep2
  set C := (5 * a + 2) + (15 * stageLevelBase k a i 0 + 2) + simStepBound (stageProgCode i) tParent + 40
  have h7 : RunsTo (.assign 25 (.bin .add (.reg 24) (.reg 28))) x α w rW s6 c6
      (Function.update s6 25 parentLen) 3 := by
    simpa [Expr.cost, evalExpr, evalBinOp, hs24, hs28, parentLen] using
      runsTo_assign 25 (.bin .add (.reg 24) (.reg 28)) x α w rW s6 c6 (by simp [Expr.cost]; omega)
  set s7 := Function.update s6 25 parentLen
  rcases runsTo_seq_exists (c₂ := C - 3) h7 (fun c7 hc7 _ => by
    have h8 : RunsTo (.assign 24 (.bin .add (.reg 25) (.const 1))) x α w rW s7 c7
        (Function.update s7 24 (parentLen + 1)) 3 := by
      simpa [Expr.cost, evalExpr, evalBinOp, s7] using
        runsTo_assign 24 (.bin .add (.reg 25) (.const 1)) x α w rW s7 c7 (by simp [Expr.cost]; omega)
    set s8 := Function.update s7 24 (parentLen + 1)
    rcases runsTo_seq_exists (c₂ := C - 6) h8 (fun c8 hc8 _ => by
      rcases powConstStmt_spec a 24 27 26 (by decide) (by decide) (by decide)
        x α w rW s8 c8 (by omega) with ⟨s9, h9, hs9_27, hfr9⟩
      have hs9_27' : s9 27 = (parentLen + 1) ^ a := by rw [hs9_27]; simp [s8]
      have hs9_1 : s9 1 = (triUnpair i).2 := by rw [hfr9 1 (by decide) (by decide)]; simp [s8, s7, hs1]
      have hs9_0 : s9 0 = stageProgCode i := by rw [hfr9 0 (by decide) (by decide)]; simp [s8, s7, hs0]
      have hs9_2 : s9 2 = stageLevelBase k a i 0 := by rw [hfr9 2 (by decide) (by decide)]; simp [s8, s7, hs2]
      have hs9_25 : s9 25 = parentLen := by rw [hfr9 25 (by decide) (by decide)]; simp [s8, s7]
      have hs9_29 : s9 29 = aCode := by rw [hfr9 29 (by decide) (by decide)]; simp [s8, s7, hs29]
      rcases runsTo_seq_exists (c₂ := C - 6 - (5 * a + 2)) h9 (fun c9 hc9 _ => by
        have h10 : RunsTo (.assign 27 (.bin .add (.bin .mul (.bin .add (.reg 1) (.const 1)) (.reg 27))
            (.bin .add (.reg 1) (.const 1)))) x α w rW s9 c9 (Function.update s9 27 tParent) 9 := by
          simpa [Expr.cost, evalExpr, evalBinOp, hs9_1, hs9_27', tParent, stageTime] using
            runsTo_assign 27 (.bin .add (.bin .mul (.bin .add (.reg 1) (.const 1)) (.reg 27))
              (.bin .add (.reg 1) (.const 1))) x α w rW s9 c9 (by simp [Expr.cost]; omega)
        set s10 := Function.update s9 27 tParent
        rcases runsTo_seq_exists (c₂ := C - 15 - (5 * a + 2)) h10 (fun c10 hc10 _ => by
          have h11 := runsTo_assign_const 28 0 x α w rW s10 c10 (by omega)
          set s11 := Function.update s10 28 0
          have hs11_2 : s11 2 = stageLevelBase k a i 0 := by simp [s11, s10, hs9_2]
          rcases runsTo_seq_exists (c₂ := C - 16 - (5 * a + 2)) h11 (fun c11 hc11 _ => by
            rcases bitsValSliceStmt_spec 28 2 24 26 (by decide) x α w rW s11 c11
              (by rw [hs11_2]; simpa [s11] using hL0) (by rw [hs11_2]; omega) with
              ⟨s12, h12, hs12_24, hfr12⟩
            have h12' : RunsTo (bitsValSliceStmt 28 2 24 26) x α w rW s11 c11 s12
                (15 * stageLevelBase k a i 0 + 2) := by simpa [hs11_2] using h12
            have hs12_24' : s12 24 = bitsVal (x.take (stageLevelBase k a i 0)) := by
              rw [hs12_24, hs11_2]; simp [s11]
            have hs12_0 : s12 0 = stageProgCode i := by rw [hfr12 0 (by decide) (by decide)]; simp [s11, s10, hs9_0]
            have hs12_25 : s12 25 = parentLen := by rw [hfr12 25 (by decide) (by decide)]; simp [s11, s10, hs9_25]
            have hs12_27 : s12 27 = tParent := by rw [hfr12 27 (by decide) (by decide)]; simp [s11, s10]
            have hs12_29 : s12 29 = aCode := by rw [hfr12 29 (by decide) (by decide)]; simp [s11, s10, hs9_29]
            let Pout : (Nat → Nat) → Prop := fun sF =>
              decodeTri (sF 4) = evalProg (decodeProg (stageProgCode i))
                (bitsOf parentLen (bitsVal (x.take (stageLevelBase k a i 0))))
                (bitsOf k aCode) (w.take tParent) (rW.take tParent) tParent
            rcases runsTo_seq_exists (c₂ := simStepBound (stageProgCode i) tParent + 16) (P := Pout) h12'
              (fun c12 hc12 _ => by
                have hsim := (runsTo_sim (.reg 0) (.bitsNat (.reg 25) (.reg 24))
                  (.bitsNat (.const k) (.reg 29)) (.sliceW (.reg 27)) (.sliceR (.reg 27)) (.reg 27) 4
                  x α w rW s12 c12
                  (by simp only [Expr.cost, TapeSpec.cost, evalExpr, hs12_0, hs12_27]; omega)).weaken
                  (cost' := simStepBound (stageProgCode i) tParent + 16) (Nat.le_refl c12)
                  (by simp only [Expr.cost, TapeSpec.cost, evalExpr, hs12_0, hs12_27]; omega) (by omega)
                exact ⟨_, hsim, by simp [Pout, evalExpr, evalTape, hs12_0, hs12_25, hs12_24', hs12_29,
                  hs12_27, runUniv]⟩)
              (by omega) with ⟨sF, hrun, hres⟩
            exact ⟨sF, hrun.weaken (Nat.le_refl c11) (by omega) (by omega), hres⟩) (by omega) with ⟨sF, hrun, hres⟩
          exact ⟨sF, hrun.weaken (Nat.le_refl c10) (by omega) (by omega), hres⟩) (by omega) with ⟨sF, hrun, hres⟩
        exact ⟨sF, hrun.weaken (Nat.le_refl c9) (by omega) (by omega), hres⟩) (by omega) with ⟨sF, hrun, hres⟩
      exact ⟨sF, hrun.weaken (Nat.le_refl c8) (by omega) (by omega), hres⟩) (by omega) with ⟨sF, hrun, hres⟩
    exact ⟨sF, hrun.weaken (Nat.le_refl c7) (by omega) (by omega), hres⟩) (by omega) with ⟨sF, hrun, hres⟩
  exact ⟨sF, hrun.weaken (Nat.le_refl c6) (by omega) (by omega), hres⟩

/-- Exact evaluation of `diagProg S k a` at a non-top simulation level `(i, r)` (`r < stageR k a i`):
returns `some false` when `α[0] = false`, and universally simulates `decodeProg (stageProgCode i)`
on the zero-padded `parentLen`-bit word with advice `bitsOf k aCode` when `α[0] = true`. -/
theorem evalProg_diagProg_sim (S : SemanticSpec) (k a i r : Nat) (ha : 1 ≤ a)
    (x α w rW : Word) (hband : InStageBand k a i r x.length) (hrLt : r < stageR k a i) :
    let N := x.length
    let off := N - stageLevelBase k a i r
    let j := off / advBase k
    let aCode := off % advBase k
    let parentLen := stageLevelBase k a i (r + 1) + j
    let tParent := stageTime a i parentLen
    evalProg (diagProg S k a) x α w rW (diagTime k a N) =
      if (α[0]?).getD false then
        evalProg (decodeProg (stageProgCode i))
          (bitsOf parentLen (bitsVal (x.take (stageLevelBase k a i 0))))
          (bitsOf k aCode) (w.take tParent) (rW.take tParent) tParent
      else
        some false := by
  intro N off j aCode parentLen tParent
  set T := diagTime k a N
  have hbud := (diagSim_budget_le k a i r N ha hband hrLt).2
  change stageScanCost N + 50 + (15 * (i + 1) + 20) + (5 * stageR k a i + 2) +
    (5 * treeJump k a + 2) + (5 * a + 2) + (15 * stageLevelBase k a i 0 + 2) +
    simStepBound (stageProgCode i) tParent + 100 ≤ T at hbud
  rcases stageScanStmt_spec k a ha x α w rW (fun _ => 0) T (by change stageScanCost N ≤ T; omega) with
    ⟨rg1, hscan, h10, _, hfound, _⟩
  have hscan' : RunsTo (stageScanStmt k a) x α w rW (fun _ => 0) T rg1 (stageScanCost N) := hscan
  rcases hfound i r hband with ⟨h12, h13, h14, _, h16, _⟩
  have h12_1 : rg1 12 = 1 := by simp [h12, Nat.ne_of_lt hrLt]
  have hL0_le : stageLevelBase k a i 0 ≤ x.length := by
    have hK := (advBase_bounds k).1
    have hd := four_le_treeJump k a ha
    have hle : stageLevelBase k a i 0 ≤ stageLevelBase k a i r := by
      unfold stageLevelBase stageLevelExp
      exact Nat.pow_le_pow_right (by omega)
        (by simpa using Nat.le_mul_of_pos_right _ (Nat.one_le_pow r _ (by omega)))
    exact Nat.le_trans hle hband.2.1
  by_cases hα0 : (α[0]?).getD false = true
  · simp only [hα0, ↓reduceIte]
    have hrest : ∀ b, T - stageScanCost N ≤ b → b ≤ T →
        ∃ rgF, RunsTo
          (.ite (.bin .eq (.reg 12) (.const 1))
            (diagSimBranch k a)
            (.ite (.bin .eq (.reg 12) (.const 2)) (diagFlipBranch S k a) (.assign 4 (.const 1))))
          x α w rW rg1 b rgF (T - stageScanCost N) ∧
          decodeTri (rgF 4) = evalProg (decodeProg (stageProgCode i))
            (bitsOf parentLen (bitsVal (x.take (stageLevelBase k a i 0))))
            (bitsOf k aCode) (w.take tParent) (rW.take tParent) tParent := by
      intro b hblo _
      have hc1 : evalExpr x α w rW rg1 (.bin .eq (.reg 12) (.const 1)) ≠ 0 := by
        simp [evalExpr, evalBinOp, h12_1]
      have hcA : evalExpr x α w rW rg1 (.bitA (.const 0)) ≠ 0 := by
        simp [evalExpr, hα0]
      set b0 := b - 3 - 2
      rcases diagSimStep1_spec k a i r N x α w rW rg1 b0 h10 h13 h14 h16 (by omega) with
        ⟨s6, hstep1, hs0, hs1, hs2, hs24, hs28, hs29⟩
      set cS2 := (5 * a + 2) + (15 * stageLevelBase k a i 0 + 2) + simStepBound (stageProgCode i) tParent + 40
      rcases runsTo_seq_exists (c₂ := cS2) hstep1 (fun c6 hc6 _ =>
        diagSimStep2_spec k a i r x α w rW s6 c6 hL0_le hs0 hs1 hs2 hs24 j aCode hs28 hs29
          (by change cS2 ≤ c6; omega))
        (by omega) with ⟨sF, hinner0, hdecF⟩
      have hinner : RunsTo (.seq (diagSimStep1 k a) (diagSimStep2 k a)) x α w rW rg1 b0 sF
          (T - stageScanCost N - 5) :=
        hinner0.weaken (Nat.le_refl b0) (by omega) (by omega)
      have hiteA : RunsTo (diagSimBranch k a) x α w rW rg1 (b - 3) sF (T - stageScanCost N - 3) := by
        have h := runsTo_ite_true (sE := .assign 4 (.const 1)) (budget := b - 3)
          (c := T - stageScanCost N - 5) hcA (by simp [Expr.cost]; omega)
          (by simpa [Expr.cost, b0] using hinner)
        exact h.weaken (Nat.le_refl _) (by simp [Expr.cost]; omega) (by omega)
      have hite1 : RunsTo
          (.ite (.bin .eq (.reg 12) (.const 1))
            (diagSimBranch k a)
            (.ite (.bin .eq (.reg 12) (.const 2)) (diagFlipBranch S k a) (.assign 4 (.const 1))))
          x α w rW rg1 b sF (T - stageScanCost N) := by
        have h := runsTo_ite_true
          (sE := .ite (.bin .eq (.reg 12) (.const 2)) (diagFlipBranch S k a) (.assign 4 (.const 1)))
          (budget := b) (c := T - stageScanCost N - 3) hc1 (by simp [Expr.cost]; omega)
          (by simpa [Expr.cost] using hiteA)
        exact h.weaken (Nat.le_refl b) (by simp [Expr.cost]; omega) (by omega)
      exact ⟨sF, hite1, hdecF⟩
    rcases runsTo_seq_exists hscan' hrest (by omega) with ⟨rgF, hruns, hdec⟩
    rw [evalProg_of_runsTo hruns]; exact hdec
  · simp only [hα0]
    have hαF : (α[0]?).getD false = false := by cases h : (α[0]?).getD false <;> simp_all
    have hrest : ∀ b, T - stageScanCost N ≤ b → b ≤ T →
        ∃ rgF, RunsTo
          (.ite (.bin .eq (.reg 12) (.const 1))
            (diagSimBranch k a)
            (.ite (.bin .eq (.reg 12) (.const 2)) (diagFlipBranch S k a) (.assign 4 (.const 1))))
          x α w rW rg1 b rgF (T - stageScanCost N) ∧
          rgF 4 = 1 := by
      intro b hblo _
      have hc1 : evalExpr x α w rW rg1 (.bin .eq (.reg 12) (.const 1)) ≠ 0 := by
        simp [evalExpr, evalBinOp, h12_1]
      have hcA : evalExpr x α w rW rg1 (.bitA (.const 0)) = 0 := by
        simp [evalExpr, hαF]
      have hiteA : RunsTo (diagSimBranch k a) x α w rW rg1 (b - 3) (Function.update rg1 4 1)
          (T - stageScanCost N - 3) :=
        (runsTo_ite_false (sT := .seq (diagSimStep1 k a) (diagSimStep2 k a)) (budget := b - 3)
          (c := 1) hcA (by simp [Expr.cost]; omega)
          (runsTo_assign_const 4 1 x α w rW rg1 (b - 3 - 2) (by omega))).weaken
          (cost' := T - stageScanCost N - 3) (Nat.le_refl _) (by simp [Expr.cost]; omega) (by omega)
      have hite1 := (runsTo_ite_true
        (sE := .ite (.bin .eq (.reg 12) (.const 2)) (diagFlipBranch S k a) (.assign 4 (.const 1)))
        (budget := b) (c := T - stageScanCost N - 3) hc1 (by simp [Expr.cost]; omega)
        (by simpa [Expr.cost] using hiteA)).weaken
        (cost' := T - stageScanCost N) (Nat.le_refl b) (by simp [Expr.cost]; omega) (by omega)
      exact ⟨Function.update rg1 4 1, hite1, by simp⟩
    rcases runsTo_seq_exists hscan' hrest (by omega) with ⟨rgF, hruns, h4⟩
    rw [evalProg_of_runsTo hruns]; simp [diagProg, h4, decodeTri]

section DiagFlipEval
open Classical

/-- First half of `diagFlipBranch`: unpacks `(pCode, c)`, computes `L_0 = K^{R_i}`, and reads
`bitsVal ((x.drop k).take (L_0 - k))`. -/
private theorem diagFlipStep1_spec (k a i : Nat) (x α w rW : Word) (rg1 : Nat → Nat) (b0 : Nat)
    (h13 : rg1 13 = i) (h14 : rg1 14 = stageR k a i)
    (hkL : k < stageLevelBase k a i 0) (hL0x : stageLevelBase k a i 0 ≤ x.length)
    (hb : (15 * (i + 1) + 20) + (5 * stageR k a i + 2) +
      (15 * (stageLevelBase k a i 0 - k) + 2) + 10 ≤ b0) :
    let L0 := stageLevelBase k a i 0
    ∃ s5, RunsTo (diagFlipStep1 k) x α w rW rg1 b0 s5
      ((15 * (i + 1) + 20) + (5 * stageR k a i + 2) + (15 * (L0 - k) + 2) + 10) ∧
      s5 0 = stageProgCode i ∧ s5 27 = (triUnpair i).2 ∧ s5 28 = L0 ∧
      s5 29 = bitsVal ((x.drop k).take (L0 - k)) := by
  intro L0
  unfold diagFlipStep1
  rcases triUnpairStmt_spec 13 0 27 28 26 (by decide) x α w rW rg1 b0 (by rw [h13]; omega) with
    ⟨s1, h1, hs1_0, hs1_27, hfr1⟩
  have h1' : RunsTo (triUnpairStmt 13 0 27 28 26) x α w rW rg1 b0 s1 (15 * (i + 1) + 20) := by
    simpa [h13] using h1
  have hs1_14 : s1 14 = stageR k a i := by rw [hfr1 14 (by decide) (by decide) (by decide) (by decide), h14]
  rcases runsTo_seq_exists (c₂ := (5 * stageR k a i + 2) + (15 * (L0 - k) + 2) + 10) h1'
    (fun c1 hc1 _ => by
      rcases powRegStmt_spec (advBase k) 14 28 26 (by decide) (by decide) (by decide)
        x α w rW s1 c1 (by rw [hs1_14]; omega) with ⟨s2, h2, hs2_28, hfr2⟩
      have h2' : RunsTo (powRegStmt (advBase k) 14 28 26) x α w rW s1 c1 s2 (5 * stageR k a i + 2) := by
        simpa [hs1_14] using h2
      have hs2_28' : s2 28 = L0 := by rw [hs2_28, hs1_14]; simp [L0, stageLevelBase, stageLevelExp]
      have hs2_0 : s2 0 = stageProgCode i := by rw [hfr2 0 (by decide) (by decide), hs1_0, h13]; rfl
      have hs2_27 : s2 27 = (triUnpair i).2 := by rw [hfr2 27 (by decide) (by decide), hs1_27, h13]
      rcases runsTo_seq_exists (c₂ := (15 * (L0 - k) + 2) + 10) h2' (fun c2 hc2 _ => by
        have h3 := runsTo_assign_const 24 k x α w rW s2 c2 (by omega)
        set s3 := Function.update s2 24 k
        rcases runsTo_seq_exists (c₂ := (15 * (L0 - k) + 2) + 9) h3 (fun c3 hc3 _ => by
          have h4 : RunsTo (.assign 25 (.bin .sub (.reg 28) (.const k))) x α w rW s3 c3
              (Function.update s3 25 (L0 - k)) 3 := by
            simpa [Expr.cost, evalExpr, evalBinOp, s3, hs2_28'] using
              runsTo_assign 25 (.bin .sub (.reg 28) (.const k)) x α w rW s3 c3 (by simp [Expr.cost]; omega)
          set s4 := Function.update s3 25 (L0 - k)
          let PF1 : (Nat → Nat) → Prop := fun s5 =>
            s5 0 = stageProgCode i ∧ s5 27 = (triUnpair i).2 ∧ s5 28 = L0 ∧
            s5 29 = bitsVal ((x.drop k).take (L0 - k))
          rcases runsTo_seq_exists (c₂ := 15 * (L0 - k) + 2) (P := PF1) h4 (fun c4 hc4 _ => by
            rcases bitsValSliceStmt_spec 24 25 29 26 (by decide) x α w rW s4 c4
              (by simp [s4, s3]; omega) (by simp [s4]; omega) with ⟨s5, h5, hs5_29, hfr5⟩
            exact ⟨s5, by simpa [s4] using h5,
              by rw [hfr5 0 (by decide) (by decide)]; simp [s4, s3, hs2_0],
              by rw [hfr5 27 (by decide) (by decide)]; simp [s4, s3, hs2_27],
              by rw [hfr5 28 (by decide) (by decide)]; simp [s4, s3, hs2_28'],
              by simpa [s4, s3] using hs5_29⟩) (by omega) with ⟨s5, hrun, hres⟩
          exact ⟨s5, hrun.weaken (Nat.le_refl c3) (by omega) (by omega), hres⟩) (by omega) with ⟨s5, hrun, hres⟩
        exact ⟨s5, hrun.weaken (Nat.le_refl c2) (by omega) (by omega), hres⟩) (by omega) with ⟨s5, hrun, hres⟩
      exact ⟨s5, hrun.weaken (Nat.le_refl c1) (by omega) (by omega), hres⟩) (by omega) with ⟨s5, hrun, hres⟩
  exact ⟨s5, hrun.weaken (Nat.le_refl b0) (by omega) (by omega), hres⟩

/-- Second half of `diagFlipBranch`: computes `n_0`, `t_0`, and invokes `S.bruteStmt`. -/
private theorem diagFlipStep2_spec (S : SemanticSpec) (k a i : Nat) (x α w rW : Word)
    (s5 : Nat → Nat) (c5 : Nat)
    (hs0 : s5 0 = stageProgCode i) (hs27 : s5 27 = (triUnpair i).2)
    (hs28 : s5 28 = stageLevelBase k a i 0)
    (hs29 : s5 29 = bitsVal ((x.drop k).take (stageLevelBase k a i 0 - k)))
    (hn0x : stageLevelBase k a i 0 + bitsVal ((x.drop k).take (stageLevelBase k a i 0 - k)) %
      stageLevelBase k a i 0 + k ≤ x.length)
    (hb : (5 * a + 2) + bruteBudget (stageProgCode i)
      (stageLevelBase k a i 0 + bitsVal ((x.drop k).take (stageLevelBase k a i 0 - k)) %
        stageLevelBase k a i 0)
      (stageTime a i (stageLevelBase k a i 0 +
        bitsVal ((x.drop k).take (stageLevelBase k a i 0 - k)) % stageLevelBase k a i 0)) + 25 ≤ c5) :
    let L0 := stageLevelBase k a i 0
    let n0 := L0 + bitsVal ((x.drop k).take (L0 - k)) % L0
    let t0 := stageTime a i n0
    ∃ s11, RunsTo (diagFlipStep2 S k a) x α w rW s5 c5 s11
      ((5 * a + 2) + bruteBudget (stageProgCode i) n0 t0 + 25) ∧
      decodeTri (s11 bruteOutReg) =
        some (if S.PromiseAt (decodeProg (stageProgCode i)) n0 (x.take k) t0
              then !(S.semanticVal (decodeProg (stageProgCode i)) (x.take n0) (x.take k) t0)
              else false) := by
  intro L0 n0 t0
  unfold diagFlipStep2
  set C := (5 * a + 2) + bruteBudget (stageProgCode i) n0 t0 + 25
  have h6 : RunsTo (.assign 1 (.bin .add (.reg 28) (.bin .mod (.reg 29) (.reg 28)))) x α w rW s5 c5
      (Function.update s5 1 n0) 5 := by
    simpa [Expr.cost, evalExpr, evalBinOp, hs28, hs29, n0, L0] using
      runsTo_assign 1 (.bin .add (.reg 28) (.bin .mod (.reg 29) (.reg 28))) x α w rW s5 c5
        (by simp [Expr.cost]; omega)
  set s6 := Function.update s5 1 n0
  rcases runsTo_seq_exists (c₂ := C - 5) h6 (fun c6 hc6 _ => by
    have h7 := runsTo_assign_const 2 k x α w rW s6 c6 (by omega)
    set s7 := Function.update s6 2 k
    rcases runsTo_seq_exists (c₂ := C - 6) h7 (fun c7 hc7 _ => by
      have h8 : RunsTo (.assign 24 (.bin .add (.reg 1) (.const 1))) x α w rW s7 c7
          (Function.update s7 24 (n0 + 1)) 3 := by
        simpa [Expr.cost, evalExpr, evalBinOp, s7, s6] using
          runsTo_assign 24 (.bin .add (.reg 1) (.const 1)) x α w rW s7 c7 (by simp [Expr.cost]; omega)
      set s8 := Function.update s7 24 (n0 + 1)
      rcases runsTo_seq_exists (c₂ := C - 9) h8 (fun c8 hc8 _ => by
        rcases powConstStmt_spec a 24 3 26 (by decide) (by decide) (by decide)
          x α w rW s8 c8 (by omega) with ⟨s9, h9, hs9_3, hfr9⟩
        have hs9_3' : s9 3 = (n0 + 1) ^ a := by rw [hs9_3]; simp [s8]
        have hs9_0 : s9 0 = stageProgCode i := by rw [hfr9 0 (by decide) (by decide)]; simp [s8, s7, s6, hs0]
        have hs9_1 : s9 1 = n0 := by rw [hfr9 1 (by decide) (by decide)]; simp [s8, s7, s6]
        have hs9_2 : s9 2 = k := by rw [hfr9 2 (by decide) (by decide)]; simp [s8, s7]
        have hs9_27 : s9 27 = (triUnpair i).2 := by rw [hfr9 27 (by decide) (by decide)]; simp [s8, s7, s6, hs27]
        rcases runsTo_seq_exists (c₂ := C - 9 - (5 * a + 2)) h9 (fun c9 hc9 _ => by
          have h10 : RunsTo (.assign 3 (.bin .add (.bin .mul (.bin .add (.reg 27) (.const 1)) (.reg 3))
              (.bin .add (.reg 27) (.const 1)))) x α w rW s9 c9 (Function.update s9 3 t0) 9 := by
            simpa [Expr.cost, evalExpr, evalBinOp, hs9_27, hs9_3', t0, stageTime] using
              runsTo_assign 3 (.bin .add (.bin .mul (.bin .add (.reg 27) (.const 1)) (.reg 3))
                (.bin .add (.reg 27) (.const 1))) x α w rW s9 c9 (by simp [Expr.cost]; omega)
          set s10 := Function.update s9 3 t0
          rcases runsTo_seq_exists (c₂ := bruteBudget (stageProgCode i) n0 t0) h10 (fun c10 hc10 _ =>
            S.bruteStmt_spec (stageProgCode i) n0 k t0 x α w rW s10 c10
              (by simp [s10, hs9_0]) (by simp [s10, hs9_1]) (by simp [s10, hs9_2]) (by simp [s10])
              hn0x (by omega)) (by omega) with ⟨s11, hrun, hres⟩
          exact ⟨s11, hrun.weaken (Nat.le_refl c9) (by omega) (by omega), hres⟩) (by omega) with ⟨s11, hrun, hres⟩
        exact ⟨s11, hrun.weaken (Nat.le_refl c8) (by omega) (by omega), hres⟩) (by omega) with ⟨s11, hrun, hres⟩
      exact ⟨s11, hrun.weaken (Nat.le_refl c7) (by omega) (by omega), hres⟩) (by omega) with ⟨s11, hrun, hres⟩
    exact ⟨s11, hrun.weaken (Nat.le_refl c6) (by omega) (by omega), hres⟩) (by omega) with ⟨s11, hrun, hres⟩
  exact ⟨s11, hrun.weaken (Nat.le_refl c5) (by omega) (by omega), hres⟩

/-- Exact deterministic evaluation of `diagProg S k a` at the top flip length `N = stageTop k a i`:
independent of `(α, w, rW)`, it recovers `n_0 = L_0 + bitsVal((x.drop k).take (L_0 - k)) % L_0`
and returns `some (if PromiseAt M n_0 (x.take k) t_0 then !(semanticVal M (x.take n_0) (x.take k) t_0)
else false)`. -/
theorem evalProg_diagProg_flip (S : SemanticSpec) (k a i : Nat) (ha : 1 ≤ a)
    (x α w rW : Word) (hx : x.length = stageTop k a i) :
    let L0 := stageLevelBase k a i 0
    let u0 := bitsVal ((x.drop k).take (L0 - k)) % L0
    let n0 := L0 + u0
    let t0 := stageTime a i n0
    evalProg (diagProg S k a) x α w rW (diagTime k a x.length) =
      some (if S.PromiseAt (decodeProg (stageProgCode i)) n0 (x.take k) t0
            then !(S.semanticVal (decodeProg (stageProgCode i)) (x.take n0) (x.take k) t0)
            else false) := by
  intro L0 u0 n0 t0
  set N := x.length
  set T := diagTime k a N
  have hband : InStageBand k a i (stageR k a i) N := by
    refine ⟨Nat.le_refl _, by rw [hx]; exact Nat.le_refl _, ?_⟩
    have hw : stageLevelWidth k a i (stageR k a i) = 1 := by simp [stageLevelWidth]
    rw [hx, hw]; unfold stageTop; omega
  have hK := (advBase_bounds k).1
  have hd := four_le_treeJump k a ha
  have hRlow := stageR_lower k a i
  have hk4 : k + 4 ≤ stageR k a i := Nat.le_trans (Nat.le_max_left _ _) hRlow
  have hL0_ge : 2 ^ (k + 4) ≤ L0 := by
    unfold L0 stageLevelBase stageLevelExp
    simpa using Nat.le_trans (Nat.pow_le_pow_right (by omega) hk4)
      (Nat.pow_le_pow_left hK (stageR k a i))
  have hk_lt_L0 : k < L0 := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ^ k ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hu0_lt : u0 < L0 := Nat.mod_lt _ (by omega)
  have hn0_lt : n0 < 2 * L0 := by omega
  have h3L0_le : 3 * L0 ≤ N := by
    rw [hx]
    have hd1 : 4 ≤ (treeJump k a) ^ (stageR k a i) := by
      calc 4 = 4 ^ 1 := by simp
        _ ≤ (treeJump k a) ^ 1 := Nat.pow_le_pow_left hd 1
        _ ≤ (treeJump k a) ^ (stageR k a i) := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul : 2 * stageR k a i ≤ stageR k a i * (treeJump k a) ^ (stageR k a i) := by
      rw [Nat.mul_comm 2 (stageR k a i)]; exact Nat.mul_le_mul_left _ (by omega)
    have hsq : L0 * L0 ≤ stageTop k a i := by
      have h1 : L0 * L0 = (advBase k) ^ (2 * stageR k a i) := by
        unfold L0 stageLevelBase stageLevelExp
        simp only [pow_zero, Nat.mul_one, ← pow_add, Nat.two_mul]
      rw [h1]; exact Nat.pow_le_pow_right (by omega) hmul
    have h16 : 16 ≤ L0 := by
      have : 2 ^ 4 ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact Nat.le_trans (Nat.mul_le_mul_right L0 (by omega)) hsq
  have hbb_le : bruteBudget (stageProgCode i) n0 t0 ≤ N := by
    rw [hx]; exact stage_bruteBudget_le_top ha hn0_lt
  rcases stage_bounds_of_le ha hband.2.1 with ⟨_, hRlt, hilt, _⟩
  have hszLe : Nat.size N ≤ N := Nat.size_le.mpr Nat.lt_two_pow_self
  have hscan := stageScanCost_le_linear N
  have hN1_le_pow : N + 1 ≤ (N + 1) ^ (treeTargetExp k a) :=
    Nat.le_self_pow (by unfold treeTargetExp; omega) (N + 1)
  have htot : stageScanCost N + 20 + (15 * (i + 1) + 20) + (5 * stageR k a i + 2) +
      (15 * (L0 - k) + 2) + (5 * a + 2) + bruteBudget (stageProgCode i) n0 t0 + 80 ≤ T := by
    unfold T diagTime diagConst
    have hlin : stageScanCost N + 20 + (15 * (i + 1) + 20) + (5 * stageR k a i + 2) +
        (15 * (L0 - k) + 2) + bruteBudget (stageProgCode i) n0 t0 + 80 ≤ 103000 * (N + 1) := by
      omega
    have hlinPow : 103000 * (N + 1) ≤ 103000 * (N + 1) ^ (treeTargetExp k a) :=
      Nat.mul_le_mul_left 103000 hN1_le_pow
    have h2 : 103000 * (N + 1) ^ (treeTargetExp k a) ≤
        (110000 + 10 * treeJump k a + 10 * a) * (N + 1) ^ (treeTargetExp k a) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  rcases stageScanStmt_spec k a ha x α w rW (fun _ => 0) T (by change stageScanCost N ≤ T; omega) with
    ⟨rg1, hscanRuns, _, _, hfound, _⟩
  have hscan' : RunsTo (stageScanStmt k a) x α w rW (fun _ => 0) T rg1 (stageScanCost N) := hscanRuns
  rcases hfound i (stageR k a i) hband with ⟨h12, h13, h14, _, _, _⟩
  have h12_2 : rg1 12 = 2 := by simp [h12]
  have hL0x : stageLevelBase k a i 0 ≤ x.length := by change L0 ≤ N; omega
  have hn0x : L0 + bitsVal ((x.drop k).take (L0 - k)) % L0 + k ≤ x.length := by change n0 + k ≤ N; omega
  have hrest : ∀ b, T - stageScanCost N ≤ b → b ≤ T →
      ∃ rgF, RunsTo
        (.ite (.bin .eq (.reg 12) (.const 1))
          (diagSimBranch k a)
          (.ite (.bin .eq (.reg 12) (.const 2)) (diagFlipBranch S k a) (.assign 4 (.const 1))))
        x α w rW rg1 b rgF (T - stageScanCost N) ∧
        decodeTri (rgF 4) =
          some (if S.PromiseAt (decodeProg (stageProgCode i)) n0 (x.take k) t0
                then !(S.semanticVal (decodeProg (stageProgCode i)) (x.take n0) (x.take k) t0)
                else false) := by
    intro b hblo _
    have hc1 : evalExpr x α w rW rg1 (.bin .eq (.reg 12) (.const 1)) = 0 := by
      simp [evalExpr, evalBinOp, h12_2]
    have hc2 : evalExpr x α w rW rg1 (.bin .eq (.reg 12) (.const 2)) ≠ 0 := by
      simp [evalExpr, evalBinOp, h12_2]
    set b0 := b - 3 - 3
    rcases diagFlipStep1_spec k a i x α w rW rg1 b0 h13 h14 hk_lt_L0 hL0x (by omega) with
      ⟨s5, hstep1, hs0, hs27, hs28, hs29⟩
    set cF2 := (5 * a + 2) + bruteBudget (stageProgCode i) n0 t0 + 25
    rcases runsTo_seq_exists (c₂ := cF2) hstep1 (fun c5 hc5 _ =>
      diagFlipStep2_spec S k a i x α w rW s5 c5 hs0 hs27 hs28 hs29 hn0x
        (by change cF2 ≤ c5; omega))
      (by omega) with ⟨s11, hflip0, hdec11⟩
    have hflipRuns : RunsTo (diagFlipBranch S k a) x α w rW rg1 b0 s11 (T - stageScanCost N - 6) :=
      hflip0.weaken (Nat.le_refl b0) (by omega) (by omega)
    have hite2 : RunsTo (.ite (.bin .eq (.reg 12) (.const 2)) (diagFlipBranch S k a) (.assign 4 (.const 1)))
        x α w rW rg1 (b - 3) s11 (T - stageScanCost N - 3) := by
      have h := runsTo_ite_true (sE := .assign 4 (.const 1)) (budget := b - 3)
        (c := T - stageScanCost N - 6) hc2 (by simp [Expr.cost]; omega)
        (by simpa [Expr.cost, b0] using hflipRuns)
      exact h.weaken (Nat.le_refl _) (by simp [Expr.cost]; omega) (by omega)
    have hite1 : RunsTo
        (.ite (.bin .eq (.reg 12) (.const 1))
          (diagSimBranch k a)
          (.ite (.bin .eq (.reg 12) (.const 2)) (diagFlipBranch S k a) (.assign 4 (.const 1))))
        x α w rW rg1 b s11 (T - stageScanCost N) := by
      have h := runsTo_ite_false (sT := diagSimBranch k a) (budget := b)
        (c := T - stageScanCost N - 3) hc1 (by simp [Expr.cost]; omega)
        (by simpa [Expr.cost] using hite2)
      exact h.weaken (Nat.le_refl b) (by simp [Expr.cost]; omega) (by omega)
    exact ⟨s11, hite1, hdec11⟩
  rcases runsTo_seq_exists hscan' hrest (by omega) with ⟨rgF, hruns, hdec⟩
  rw [evalProg_of_runsTo hruns]; exact hdec

end DiagFlipEval

section DiagAdviceAndLang
open Classical

/-- Non-uniform `1`-bit semantic promise guard for `diagProg S k a`: equals `true` at length `N`
iff `N` belongs to some non-top stage band `(i, r)` (`r < R_i`) whose parent simulation target
satisfies `S.PromiseAt`. -/
noncomputable def diagAdviceBit (S : SemanticSpec) (k a N : Nat) : Bool :=
  if h : ∃ i r, InStageBand k a i r N ∧ r < stageR k a i then
    let i := Classical.choose h
    let r := Classical.choose (Classical.choose_spec h)
    let off := N - stageLevelBase k a i r
    let j := off / advBase k
    let aCode := off % advBase k
    let parentLen := stageLevelBase k a i (r + 1) + j
    decide (S.PromiseAt (decodeProg (stageProgCode i)) parentLen (bitsOf k aCode)
      (stageTime a i parentLen))
  else
    false

/-- Exact characterization of `diagAdviceBit` inside any non-top stage band `(i, r)`. -/
theorem diagAdviceBit_at_band (S : SemanticSpec) (k a i r N : Nat) (ha : 1 ≤ a)
    (hband : InStageBand k a i r N) (hrLt : r < stageR k a i) :
    let off := N - stageLevelBase k a i r
    let j := off / advBase k
    let aCode := off % advBase k
    let parentLen := stageLevelBase k a i (r + 1) + j
    diagAdviceBit S k a N =
      decide (S.PromiseAt (decodeProg (stageProgCode i)) parentLen (bitsOf k aCode)
        (stageTime a i parentLen)) := by
  have hex : ∃ i' r', InStageBand k a i' r' N ∧ r' < stageR k a i' := ⟨i, r, hband, hrLt⟩
  unfold diagAdviceBit
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  set i' := Classical.choose hex
  set r' := Classical.choose (Classical.choose_spec hex)
  have hspec : InStageBand k a i' r' N ∧ r' < stageR k a i' :=
    Classical.choose_spec (Classical.choose_spec hex)
  have ⟨hiEq, hrEq⟩ := inStageBand_unique ha hspec.1 hband
  subst hiEq; subst hrEq
  rfl

/-- Single-bit advice word `[diagAdviceBit S k a N]` of exact length `1`. -/
noncomputable def diagAdvice (S : SemanticSpec) (k a N : Nat) : Word :=
  [diagAdviceBit S k a N]

/-- Diagonal language decided by `(diagProg S k a, diagAdvice S k a)` in class `S` at budget
`diagTime k a x.length`. -/
noncomputable def diagLang (S : SemanticSpec) (k a : Nat) (x : Word) : Bool :=
  S.semanticVal (diagProg S k a) x (diagAdvice S k a x.length) (diagTime k a x.length)

/-- Helper: zero-padding `x.take L0` via `bitsOf parentLen (bitsVal (x.take L0))` preserves
`w_0 ++ replicate (n_r - n_0) false` across tree levels. -/
private theorem bitsOf_bitsVal_take_append_zeros {w0 : Word} {L0 n0 n1 n2 : Nat}
    (hL0 : L0 ≤ n0) (hn0 : w0.length = n0) (_hn1 : n0 ≤ n1) (hn2 : n0 ≤ n2)
    (hzeros : w0.drop L0 = List.replicate (n0 - L0) false) :
    bitsOf n2 (bitsVal ((w0 ++ List.replicate (n1 - n0) false).take L0)) =
      w0 ++ List.replicate (n2 - n0) false := by
  have htake : (w0 ++ List.replicate (n1 - n0) false).take L0 = w0.take L0 := by
    rw [List.take_append_of_le_length (by omega)]
  have hw0_split : w0 = w0.take L0 ++ List.replicate (n0 - L0) false := by
    conv_lhs => rw [← List.take_append_drop L0 w0, hzeros]
  have hlenTake : (w0.take L0).length = L0 := by simp [hn0, hL0]
  have hbo : bitsOf n2 (bitsVal (w0.take L0)) = w0.take L0 ++ List.replicate (n2 - L0) false := by
    have h0 := bitsOf_bitsVal_add (w0.take L0) (n2 - L0)
    rwa [hlenTake, show L0 + (n2 - L0) = n2 by omega] at h0
  rw [htake, hbo]
  conv_rhs => rw [hw0_split]
  rw [List.append_assoc, ← List.replicate_add, show n0 - L0 + (n2 - n0) = n2 - L0 by omega]

/-- Elementary exponential bound: `L0 < 2 ^ (L0 - k)` whenever `2 ^ (k + 4) ≤ L0`. -/
private theorem lt_two_pow_sub_of_pow_add_four {k L0 : Nat} (hL0 : 2 ^ (k + 4) ≤ L0) :
    L0 < 2 ^ (L0 - k) := by
  have h2m : ∀ j : Nat, 2 * (j + 4) ≤ 2 ^ (j + 4) := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
        have hstep : 2 ^ (j + 1 + 4) = 2 * 2 ^ (j + 4) := by
          rw [show j + 1 + 4 = (j + 4) + 1 by omega, pow_succ']
        omega
  have hk_le : 2 * k + 16 ≤ L0 := by
    have h1 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ^ (k + 4) = 16 * 2 ^ k := by rw [pow_add]; ring
    omega
  set j := L0 - k - 4
  have hEq : L0 - k = j + 4 := by omega
  rw [hEq]
  exact Nat.lt_of_lt_of_le (by omega) (h2m j)

end DiagAdviceAndLang

end StageScannerAndDiagMachine

/-! ## Section 4: Unified Five-Class Hierarchy and Tight Padding Corollaries -/

section UnifiedHierarchyTheorems
open Classical

/-- Top-down `K`-ary tree descent index from root (`s = 0`, level `R_i`) to level `R_i - s`
guided by an advice oracle `α : Nat → Word`. -/
private def diagPathDown (k a i : Nat) (α : Nat → Word) : Nat → Nat
  | 0 => 0
  | s + 1 =>
      advBase k * diagPathDown k a i α s +
        bitsVal (α (stageLevelBase k a i (stageR k a i - s) + diagPathDown k a i α s))

/-- Upper bound: for every `SemanticSpec S`, advice width `k`, and exponent `a ≥ 1`,
`diagLang S k a` belongs to `InSemanticPolyClass S (treeTargetExp k a) 1`. -/
theorem diagProg_in_semantic_poly_one_bit (S : SemanticSpec) (k a : Nat) (ha : 1 ≤ a) :
    InSemanticPolyClass S (treeTargetExp k a) 1 (diagLang S k a) := by
  refine ⟨diagConst k a, by unfold diagConst; omega, diagProg S k a, diagAdvice S k a,
    fun _ => rfl, fun N => ?_⟩
  refine ⟨?_, fun x hx => by simp [diagLang, hx, diagTime]⟩
  change S.PromiseAt (diagProg S k a) N (diagAdvice S k a N) (diagTime k a N)
  by_cases hex : ∃ i r, InStageBand k a i r N
  · rcases hex with ⟨i, r, hband⟩
    rcases Nat.eq_or_lt_of_le hband.1 with rfl | hrLt
    · -- Top flip level: deterministic via `det_closure`.
      have hN_eq : N = stageTop k a i := by
        have hw : stageLevelWidth k a i (stageR k a i) = 1 := by simp [stageLevelWidth]
        have h1 := hband.2.1; have h2 := hband.2.2; rw [hw] at h2; unfold stageTop; omega
      let L0 := stageLevelBase k a i 0
      let f : Word → Bool := fun x =>
        let u0 := bitsVal ((x.drop k).take (L0 - k)) % L0
        let n0 := L0 + u0
        let t0 := stageTime a i n0
        if S.PromiseAt (decodeProg (stageProgCode i)) n0 (x.take k) t0
        then !(S.semanticVal (decodeProg (stageProgCode i)) (x.take n0) (x.take k) t0)
        else false
      exact (S.det_closure (diagProg S k a) N (diagAdvice S k a N) (diagTime k a N) f
        (fun x hx w rW => by
          have hxTop : x.length = stageTop k a i := hx.trans hN_eq
          have hev := evalProg_diagProg_flip S k a i ha x (diagAdvice S k a N)
            (vecToWord w) (vecToWord rW) hxTop
          simpa [hx, f, L0] using hev)).1
    · -- Non-top simulation level: split on 1-bit promise guard `diagAdviceBit S k a N`.
      have hbit := diagAdviceBit_at_band S k a i r N ha hband hrLt
      dsimp only at hbit
      set off := N - stageLevelBase k a i r
      set j := off / advBase k
      set aCode := off % advBase k
      set parentLen := stageLevelBase k a i (r + 1) + j
      set tParent := stageTime a i parentLen
      by_cases hprom : S.PromiseAt (decodeProg (stageProgCode i)) parentLen (bitsOf k aCode) tParent
      · have hbitT : diagAdviceBit S k a N = true := by rw [hbit]; exact decide_eq_true hprom
        have hgetT : ((diagAdvice S k a N)[0]?).getD false = true := by simp [diagAdvice, hbitT]
        have hbud := (diagSim_budget_le k a i r N ha hband hrLt).1
        let φ : Word → Word := fun x => bitsOf parentLen (bitsVal (x.take (stageLevelBase k a i 0)))
        exact (S.sim_transfer (diagProg S k a) (decodeProg (stageProgCode i)) parentLen N φ
          (bitsOf k aCode) (diagAdvice S k a N) tParent (diagTime k a N) hbud
          (fun _ _ => bitsOf_length _ _) hprom
          (fun x hx w rW => by
            have hev := evalProg_diagProg_sim S k a i r ha x (diagAdvice S k a N)
              (vecToWord w) (vecToWord rW) (hx.symm ▸ hband) hrLt
            simp only [hx, hgetT, ↓reduceIte] at hev
            rw [hev, vecToWord_take_eq_prefixVec hbud w, vecToWord_take_eq_prefixVec hbud rW])).1
      · have hbitF : diagAdviceBit S k a N = false := by rw [hbit]; exact decide_eq_false hprom
        have hgetF : ((diagAdvice S k a N)[0]?).getD false = false := by simp [diagAdvice, hbitF]
        exact (S.det_closure (diagProg S k a) N (diagAdvice S k a N) (diagTime k a N) (fun _ => false)
          (fun x hx w rW => by
            have hev := evalProg_diagProg_sim S k a i r ha x (diagAdvice S k a N)
              (vecToWord w) (vecToWord rW) (hx.symm ▸ hband) hrLt
            simp only [hx, hgetF, Bool.false_eq_true, ↓reduceIte] at hev
            exact hev)).1
  · -- Outside all stage bands: deterministically returns `some false`.
    have hnone : ∀ i r, ¬ InStageBand k a i r N := fun i r h => hex ⟨i, r, h⟩
    exact (S.det_closure (diagProg S k a) N (diagAdvice S k a N) (diagTime k a N) (fun _ => false)
      (fun x hx w rW => by
        have hev := evalProg_diagProg_outside S k a ha x (diagAdvice S k a N)
          (vecToWord w) (vecToWord rW) (hx.symm ▸ hnone)
        simpa [hx] using hev)).1

/-- Lower bound (diagonalization): `diagLang S k a` cannot be decided in `𝒞_S(O(n^a))/k`. -/
theorem diagProg_not_in_smaller_k_bit (S : SemanticSpec) (k a : Nat) (ha : 1 ≤ a) :
    ¬ InSemanticPolyClass S a k (diagLang S k a) := by
  rintro ⟨c, hc, M, α, hαlen, hdec⟩
  dsimp only at hαlen hdec
  set i := triPair (encodeProg M) (c - 1)
  have hpCode : stageProgCode i = encodeProg M := by unfold stageProgCode; simp [i]
  have hdecM : decodeProg (stageProgCode i) = M := by rw [hpCode, decodeProg_encodeProg]
  have htime : ∀ n, stageTime a i n = c * (n + 1) ^ a + c := by
    intro n; unfold stageTime; simp only [i, triUnpair_triPair, show c - 1 + 1 = c by omega]
  set R := stageR k a i
  set K := advBase k
  have hK := (advBase_bounds k).1
  have hK2k : 2 ^ k ≤ K := (advBase_bounds k).2.1
  let uDown : Nat → Nat := diagPathDown k a i α
  have huDown_lt : ∀ s, uDown s < K ^ s := by
    intro s
    induction s with
    | zero => simp [uDown, diagPathDown]
    | succ s ih =>
        simp only [uDown, diagPathDown]
        have hbv : bitsVal (α (stageLevelBase k a i (R - s) + diagPathDown k a i α s)) < K := by
          have h1 := bitsVal_lt_two_pow (α (stageLevelBase k a i (R - s) + diagPathDown k a i α s))
          rw [hαlen] at h1; exact Nat.lt_of_lt_of_le h1 hK2k
        have hstep : K * diagPathDown k a i α s +
            bitsVal (α (stageLevelBase k a i (R - s) + diagPathDown k a i α s)) <
            K * (diagPathDown k a i α s + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        rw [pow_succ']
        exact Nat.lt_of_lt_of_le hstep (Nat.mul_le_mul_left K ih)
  let u : Nat → Nat := fun r => uDown (R - r)
  let nLen : Nat → Nat := fun r => stageLevelBase k a i r + u r
  have hu_lt : ∀ r, r ≤ R → u r < stageLevelWidth k a i r := fun r _ => huDown_lt (R - r)
  have hband : ∀ r, r ≤ R → InStageBand k a i r (nLen r) := fun r hr =>
    ⟨hr, Nat.le_add_right _ _, Nat.add_lt_add_left (hu_lt r hr) _⟩
  have hnR : nLen R = stageTop k a i := by simp [nLen, u, uDown, diagPathDown, stageTop, R]
  have hu_step : ∀ r, r < R → u r = K * u (r + 1) + bitsVal (α (nLen (r + 1))) := by
    intro r hr
    have hsub : R - r = (R - (r + 1)) + 1 := by omega
    have hsub2 : R - (R - (r + 1)) = r + 1 := by omega
    simp only [u, hsub, uDown, diagPathDown, hsub2, nLen, K, R]
  set L0 := stageLevelBase k a i 0
  have hk4 : k + 4 ≤ R := Nat.le_trans (Nat.le_max_left _ _) (stageR_lower k a i)
  have hL0_ge : 2 ^ (k + 4) ≤ L0 := by
    unfold L0 stageLevelBase stageLevelExp
    simpa using Nat.le_trans (Nat.pow_le_pow_right (by omega) hk4) (Nat.pow_le_pow_left hK R)
  have hk_lt_L0 : k < L0 := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ^ k ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hu0_lt_L0 : u 0 < L0 := by
    simpa [L0, stageLevelBase, stageLevelExp, stageLevelWidth] using hu_lt 0 (Nat.zero_le R)
  let w0 : Word := α (nLen 0) ++ bitsOf (L0 - k) (u 0) ++ List.replicate (u 0) false
  have hw0_len : w0.length = nLen 0 := by simp [w0, hαlen, nLen, L0]; omega
  have hw0_zeros : w0.drop L0 = List.replicate (nLen 0 - L0) false := by
    have hpre : (α (nLen 0) ++ bitsOf (L0 - k) (u 0)).length = L0 := by simp [hαlen]; omega
    rw [show w0 = (α (nLen 0) ++ bitsOf (L0 - k) (u 0)) ++ List.replicate (u 0) false from rfl]
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
    simp [nLen, L0]
  have hn0_le : ∀ r, r ≤ R → nLen 0 ≤ nLen r := by
    intro r hr
    cases r with
    | zero => exact Nat.le_refl _
    | succ r' =>
        have hd := four_le_treeJump k a ha
        have h1 : nLen 0 < 2 * L0 := by simp [nLen, L0]; omega
        have hL0_16 : 16 ≤ L0 := by
          have : 2 ^ 4 ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hle1 : 2 * L0 ≤ stageLevelBase k a i 1 := by
          rw [stageLevelBase_succ]
          have h2 : L0 ^ 2 ≤ L0 ^ (treeJump k a) := Nat.pow_le_pow_right (by omega) (by omega)
          have h3 : 2 * L0 ≤ L0 ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right L0 (by omega)
          exact Nat.le_trans h3 h2
        have hle2 : stageLevelBase k a i 1 ≤ stageLevelBase k a i (r' + 1) := by
          unfold stageLevelBase stageLevelExp
          exact Nat.pow_le_pow_right (by omega)
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
        have : stageLevelBase k a i (r' + 1) ≤ nLen (r' + 1) := Nat.le_add_right _ _
        omega
  let wAt : Nat → Word := fun r => w0 ++ List.replicate (nLen r - nLen 0) false
  have hwAt_len : ∀ r, r ≤ R → (wAt r).length = nLen r := by
    intro r hr; simp [wAt, hw0_len]; have := hn0_le r hr; omega
  have hchain : ∀ r, r < R → diagLang S k a (wAt r) = diagLang S k a (wAt (r + 1)) := by
    intro r hr
    have hbr := hband r (Nat.le_of_lt hr)
    have hbv_lt : bitsVal (α (nLen (r + 1))) < K := by
      have h1 := bitsVal_lt_two_pow (α (nLen (r + 1)))
      rw [hαlen] at h1; exact Nat.lt_of_lt_of_le h1 hK2k
    have hoff : nLen r - stageLevelBase k a i r = K * u (r + 1) + bitsVal (α (nLen (r + 1))) := by
      simp only [nLen, Nat.add_sub_cancel_left]; exact hu_step r hr
    have hKpos : 0 < K := by omega
    have hjEq : (nLen r - stageLevelBase k a i r) / K = u (r + 1) := by
      rw [hoff, Nat.mul_add_div hKpos, Nat.div_eq_of_lt hbv_lt, Nat.add_zero]
    have haCodeEq : (nLen r - stageLevelBase k a i r) % K = bitsVal (α (nLen (r + 1))) := by
      rw [hoff, Nat.mul_add_mod, Nat.mod_eq_of_lt hbv_lt]
    have hbitsA : bitsOf k ((nLen r - stageLevelBase k a i r) % K) = α (nLen (r + 1)) := by
      rw [haCodeEq, ← hαlen (nLen (r + 1)), bitsOf_bitsVal]
    have hparEq : stageLevelBase k a i (r + 1) + (nLen r - stageLevelBase k a i r) / K = nLen (r + 1) := by
      rw [hjEq]
    have hdecNext := hdec (nLen (r + 1))
    have hpromNext : S.PromiseAt (decodeProg (stageProgCode i)) (nLen (r + 1))
        (α (nLen (r + 1))) (stageTime a i (nLen (r + 1))) := by
      rw [hdecM, htime]; exact hdecNext.1
    have hbitT : diagAdviceBit S k a (nLen r) = true := by
      have hb := diagAdviceBit_at_band S k a i r (nLen r) ha hbr hr
      dsimp only at hb
      rw [hb, hparEq, hbitsA]
      exact decide_eq_true hpromNext
    have hgetT : ((diagAdvice S k a (nLen r))[0]?).getD false = true := by simp [diagAdvice, hbitT]
    have hbud0 := (diagSim_budget_le k a i r (nLen r) ha hbr hr).1
    have hbud : stageTime a i (nLen (r + 1)) ≤ diagTime k a (nLen r) := by rwa [hparEq] at hbud0
    let φ : Word → Word := fun x => bitsOf (nLen (r + 1)) (bitsVal (x.take L0))
    have htr := S.sim_transfer (diagProg S k a) (decodeProg (stageProgCode i))
      (nLen (r + 1)) (nLen r) φ (α (nLen (r + 1))) (diagAdvice S k a (nLen r))
      (stageTime a i (nLen (r + 1))) (diagTime k a (nLen r)) hbud
      (fun _ _ => bitsOf_length _ _) hpromNext
      (fun x hx w rW => by
        have hev := evalProg_diagProg_sim S k a i r ha x (diagAdvice S k a (nLen r))
          (vecToWord w) (vecToWord rW) (hx.symm ▸ hbr) hr
        simp only [hx, hgetT, ↓reduceIte] at hev
        rw [hev, hparEq, hbitsA, vecToWord_take_eq_prefixVec hbud w,
            vecToWord_take_eq_prefixVec hbud rW])
    have hφ : φ (wAt r) = wAt (r + 1) :=
      bitsOf_bitsVal_take_append_zeros (Nat.le_add_right L0 (u 0)) hw0_len
        (hn0_le r (Nat.le_of_lt hr)) (hn0_le (r + 1) hr) hw0_zeros
    have hval1 : diagLang S k a (wAt r) =
        S.semanticVal M (wAt (r + 1)) (α (nLen (r + 1))) (c * (nLen (r + 1) + 1) ^ a + c) := by
      unfold diagLang
      rw [hwAt_len r (Nat.le_of_lt hr), htr.2 (wAt r) (hwAt_len r (Nat.le_of_lt hr)), hφ, hdecM, htime]
    rw [hval1, hdecNext.2 (wAt (r + 1)) (hwAt_len (r + 1) hr)]
  have hcollapse : ∀ r, r ≤ R → diagLang S k a (wAt 0) = diagLang S k a (wAt r) := by
    intro r; induction r with
    | zero => intro _; rfl
    | succ r ih => intro hr; exact (ih (by omega)).trans (hchain r (by omega))
  have hEqTop : diagLang S k a (wAt 0) = diagLang S k a (wAt R) := hcollapse R (Nat.le_refl R)
  have hwR_len : (wAt R).length = stageTop k a i := (hwAt_len R (Nat.le_refl R)).trans hnR
  have hwR_takeK : (wAt R).take k = α (nLen 0) := by
    have hsplit : wAt R = α (nLen 0) ++ (bitsOf (L0 - k) (u 0) ++ List.replicate (u 0) false ++
        List.replicate (nLen R - nLen 0) false) := by simp [wAt, w0, List.append_assoc]
    rw [hsplit, List.take_append_of_le_length (by rw [hαlen]), List.take_of_length_le (by rw [hαlen])]
  have hwR_slice : ((wAt R).drop k).take (L0 - k) = bitsOf (L0 - k) (u 0) := by
    have hsplit : wAt R = α (nLen 0) ++ (bitsOf (L0 - k) (u 0) ++ (List.replicate (u 0) false ++
        List.replicate (nLen R - nLen 0) false)) := by simp [wAt, w0, List.append_assoc]
    rw [hsplit, List.drop_append_of_le_length (by rw [hαlen]),
        List.drop_of_length_le (by rw [hαlen]), List.nil_append,
        List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have hu0_rec : bitsVal (((wAt R).drop k).take (L0 - k)) % L0 = u 0 := by
    rw [hwR_slice, bitsVal_bitsOf_of_lt (Nat.lt_trans hu0_lt_L0 (lt_two_pow_sub_of_pow_add_four hL0_ge)),
        Nat.mod_eq_of_lt hu0_lt_L0]
  have hwR_takeN0 : (wAt R).take (nLen 0) = w0 := by
    simp only [wAt]; rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hwAt0 : wAt 0 = w0 := by simp [wAt]
  let fTop : Word → Bool := fun x =>
    let u0' := bitsVal ((x.drop k).take (L0 - k)) % L0
    let n0' := L0 + u0'
    let t0' := stageTime a i n0'
    if S.PromiseAt (decodeProg (stageProgCode i)) n0' (x.take k) t0'
    then !(S.semanticVal (decodeProg (stageProgCode i)) (x.take n0') (x.take k) t0')
    else false
  have hdetTop := (S.det_closure (diagProg S k a) (stageTop k a i)
    (diagAdvice S k a (stageTop k a i)) (diagTime k a (stageTop k a i)) fTop
    (fun x hx w rW => by
      have hev := evalProg_diagProg_flip S k a i ha x (diagAdvice S k a (stageTop k a i))
        (vecToWord w) (vecToWord rW) hx
      simpa [hx, fTop, L0] using hev)).2 (wAt R) hwR_len
  have hdec0 := hdec (nLen 0)
  have hprom0 : S.PromiseAt (decodeProg (stageProgCode i)) (nLen 0)
      (α (nLen 0)) (stageTime a i (nLen 0)) := by rw [hdecM, htime]; exact hdec0.1
  have hFlip : diagLang S k a (wAt R) = !(diagLang S k a (wAt 0)) := by
    conv_lhs => unfold diagLang
    rw [hwR_len, hdetTop]
    dsimp only [fTop]
    rw [hu0_rec, hwR_takeK, show L0 + u 0 = nLen 0 from rfl,
        ite_eq_left_iff.mpr (fun h => absurd hprom0 h),
        hwR_takeN0, hdecM, htime, hdec0.2 w0 hw0_len, hwAt0]
  rw [← hEqTop] at hFlip
  cases h : diagLang S k a (wAt 0) <;> simp [h] at hFlip

/-- **Unified FST05 `k`-bit vs. `1`-bit semantic hierarchy theorem:** for every `SemanticSpec S`,
every advice width `k`, and every `1 ≤ a`, `treeTargetExp k a ≤ b`, there exists a language in
`𝒞_S(n^b)/1 \ 𝒞_S(n^a)/k`. -/
theorem fst05_unified_semantic_hierarchy_k_vs_1 (S : SemanticSpec) (k a b : Nat)
    (ha : 1 ≤ a) (hb : treeTargetExp k a ≤ b) :
    ∃ L : Word → Bool, InSemanticPolyClass S b 1 L ∧ ¬ InSemanticPolyClass S a k L :=
  ⟨diagLang S k a,
   inSemanticPolyClass_mono hb (Nat.le_refl 1) (diagProg_in_semantic_poly_one_bit S k a ha),
   diagProg_not_in_smaller_k_bit S k a ha⟩

end UnifiedHierarchyTheorems

end PNP.FST05LengthIndexedDelayedDiagCore
