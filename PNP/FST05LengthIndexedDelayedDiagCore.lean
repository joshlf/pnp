/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Size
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
  | n + 1 => by simp [bitsOf, List.replicate_succ, bitsOf_zero_eq_replicate n]

/-- Encoding `bitsVal x` into `x.length + d` bits yields `x` padded with `d` trailing `false` bits. -/
theorem bitsOf_bitsVal_add : ∀ (x : Word) (d : Nat),
    bitsOf (x.length + d) (bitsVal x) = x ++ List.replicate d false
  | [], d => by simp [bitsVal, bitsOf_zero_eq_replicate]
  | b :: bs, d => by
      rw [show (b :: bs).length + d = (bs.length + d) + 1 by simp [Nat.add_right_comm]]
      simp only [bitsOf, bitsVal, List.cons_append]
      cases b with
      | false => simp [bitsOf_bitsVal_add bs d]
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
      rw [Nat.add_right_comm a 1 b]
      have hpow : 2 ^ (a + 1) = 2 ^ a * 2 := pow_succ 2 a
      have hmul : v * 2 ^ (a + 1) = (v * 2 ^ a) * 2 := by rw [hpow, Nat.mul_assoc]
      have hmod : (u + v * 2 ^ (a + 1)) % 2 = u % 2 := by rw [hmul, Nat.add_mul_mod_self_right]
      have hdiv : (u + v * 2 ^ (a + 1)) / 2 = u / 2 + v * 2 ^ a := by
        rw [hmul, Nat.add_mul_div_right _ _ (by decide)]
      have hu' : u / 2 < 2 ^ a := by rw [hpow] at hu; omega
      simp only [bitsOf, hmod, hdiv, List.cons_append, bitsOf_add_mul_pow2 a b (u / 2) v hu']

/-- Encoding `bitsVal x + bitsVal y * 2 ^ x.length` into `x.length + y.length + d` bits yields
`x ++ y ++ 0^d`. -/
theorem bitsOf_bitsVal_append_add (x y : Word) (d : Nat) :
    bitsOf (x.length + y.length + d) (bitsVal x + bitsVal y * 2 ^ x.length) =
      x ++ y ++ List.replicate d false := by
  rw [Nat.add_assoc, bitsOf_add_mul_pow2 x.length (y.length + d) (bitsVal x) (bitsVal y)
      (bitsVal_lt_two_pow x), bitsOf_bitsVal, bitsOf_bitsVal_add, List.append_assoc]

/-- Elementary quadratic-to-linear domination for `Nat.size`: `(Nat.size n + 1) ^ 2 ≤ 16 * (n + 1)`. -/
theorem size_add_one_sq_le (n : Nat) : (Nat.size n + 1) ^ 2 ≤ 16 * (n + 1) := by
  have haux : ∀ m : Nat, (m + 2) ^ 2 ≤ 16 * 2 ^ m := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
        cases m with
        | zero => decide
        | succ j =>
            have hlin : (j + 4) ^ 2 ≤ 2 * (j + 3) ^ 2 := by
              have h1 : (j + 4) ^ 2 = j * j + 8 * j + 16 := by ring
              have h2 : 2 * (j + 3) ^ 2 = 2 * (j * j) + 12 * j + 18 := by ring
              omega
            have hmul : 2 * (j + 3) ^ 2 ≤ 16 * 2 ^ (j + 2) := by
              rw [show 16 * 2 ^ (j + 2) = 2 * (16 * 2 ^ (j + 1)) by rw [pow_succ']; ring]
              exact Nat.mul_le_mul_left 2 ih
            exact Nat.le_trans hlin hmul
  cases hn : Nat.size n with
  | zero => simp; omega
  | succ m =>
      have hge : 2 ^ m ≤ n := Nat.lt_size.mp (by rw [hn]; exact Nat.lt_succ_self m)
      have hs := haux m
      exact Nat.le_trans hs (Nat.mul_le_mul_left 16 (Nat.le_trans hge (Nat.le_succ n)))

private theorem runsTo_assign_val {dst : Nat} {e : Expr} {x α w r : Word} {regs : Nat → Nat}
    {budget c v : Nat} (hb : c ≤ budget) (hc : e.cost = c) (hv : evalExpr x α w r regs e = v) :
    RunsTo (.assign dst e) x α w r regs budget (Function.update regs dst v) c := by
  subst hc hv; exact runsTo_assign dst e x α w r regs budget hb

private theorem runsTo_seq_le {s₁ s₂ : Stmt} {x α w r : Word} {regs regs₁ regs₂ : Nat → Nat}
    {budget c₁ c₂ : Nat}
    (htot : c₁ + c₂ ≤ budget)
    (h₁ : RunsTo s₁ x α w r regs budget regs₁ c₁)
    (h₂ : ∀ b, c₂ ≤ b → RunsTo s₂ x α w r regs₁ b regs₂ c₂) :
    RunsTo (.seq s₁ s₂) x α w r regs budget regs₂ (c₁ + c₂) :=
  runsTo_seq h₁ (fun b hblo _ => h₂ b (Nat.le_trans (Nat.le_sub_of_add_le' htot) hblo)) htot

private theorem runsTo_seq_ex_le {s₁ s₂ : Stmt} {x α w r : Word} {regs regs₁ : Nat → Nat}
    {budget c₁ c₂ : Nat} {P : (Nat → Nat) → Prop}
    (htot : c₁ + c₂ ≤ budget)
    (h₁ : RunsTo s₁ x α w r regs budget regs₁ c₁)
    (h₂ : ∀ b, c₂ ≤ b → ∃ regs₂, RunsTo s₂ x α w r regs₁ b regs₂ c₂ ∧ P regs₂) :
    ∃ regs₂, RunsTo (.seq s₁ s₂) x α w r regs budget regs₂ (c₁ + c₂) ∧ P regs₂ :=
  runsTo_seq_exists h₁ (fun b hblo _ => h₂ b (Nat.le_trans (Nat.le_sub_of_add_le' htot) hblo)) htot

private theorem runsTo_seq_assign {dst : Nat} {e : Expr} {s₂ : Stmt} {x α w r : Word}
    {regs regs₂ : Nat → Nat} {budget c₁ c₂ : Nat} (v : Nat)
    (htot : c₁ + c₂ ≤ budget) (hc : e.cost = c₁) (hv : evalExpr x α w r regs e = v)
    (h₂ : ∀ b, c₂ ≤ b → RunsTo s₂ x α w r (Function.update regs dst v) b regs₂ c₂) :
    RunsTo (.seq (.assign dst e) s₂) x α w r regs budget regs₂ (c₁ + c₂) := by
  subst hc hv
  exact runsTo_seq_le htot
    (runsTo_assign dst e x α w r regs budget (Nat.le_trans (Nat.le_add_right _ _) htot)) h₂

private theorem runsTo_seq_assign_ex {dst : Nat} {e : Expr} {s₂ : Stmt} {x α w r : Word}
    {regs : Nat → Nat} {budget c₁ c₂ : Nat} (v : Nat) {P : (Nat → Nat) → Prop}
    (htot : c₁ + c₂ ≤ budget) (hc : e.cost = c₁) (hv : evalExpr x α w r regs e = v)
    (h₂ : ∀ b, c₂ ≤ b → ∃ regs₂, RunsTo s₂ x α w r (Function.update regs dst v) b regs₂ c₂ ∧ P regs₂) :
    ∃ regs₂, RunsTo (.seq (.assign dst e) s₂) x α w r regs budget regs₂ (c₁ + c₂) ∧ P regs₂ := by
  subst hc hv
  exact runsTo_seq_ex_le htot
    (runsTo_assign dst e x α w r regs budget (Nat.le_trans (Nat.le_add_right _ _) htot)) h₂

private theorem runsTo_ite_true_le {cond : Expr} {sT sE : Stmt} {x α w r : Word}
    {regs regs' : Nat → Nat} {budget c₁ c₂ : Nat}
    (htot : c₁ + c₂ ≤ budget) (hc : cond.cost = c₁)
    (hcond : evalExpr x α w r regs cond ≠ 0)
    (hT : ∀ b, c₂ ≤ b → RunsTo sT x α w r regs b regs' c₂) :
    RunsTo (.ite cond sT sE) x α w r regs budget regs' (c₁ + c₂) := by
  subst hc; exact runsTo_ite_true hcond htot (hT _ (Nat.le_sub_of_add_le' htot))

private theorem runsTo_ite_false_le {cond : Expr} {sT sE : Stmt} {x α w r : Word}
    {regs regs' : Nat → Nat} {budget c₁ c₂ : Nat}
    (htot : c₁ + c₂ ≤ budget) (hc : cond.cost = c₁)
    (hcond : evalExpr x α w r regs cond = 0)
    (hE : ∀ b, c₂ ≤ b → RunsTo sE x α w r regs b regs' c₂) :
    RunsTo (.ite cond sT sE) x α w r regs budget regs' (c₁ + c₂) := by
  subst hc; exact runsTo_ite_false hcond htot (hE _ (Nat.le_sub_of_add_le' htot))

private theorem runsTo_ite_true_ex_le {cond : Expr} {sT sE : Stmt} {x α w r : Word}
    {regs : Nat → Nat} {budget c₁ c₂ : Nat} {P : (Nat → Nat) → Prop}
    (htot : c₁ + c₂ ≤ budget) (hc : cond.cost = c₁)
    (hcond : evalExpr x α w r regs cond ≠ 0)
    (hT : ∀ b, c₂ ≤ b → ∃ regs', RunsTo sT x α w r regs b regs' c₂ ∧ P regs') :
    ∃ regs', RunsTo (.ite cond sT sE) x α w r regs budget regs' (c₁ + c₂) ∧ P regs' := by
  subst hc
  let ⟨rg, hr, hp⟩ := hT _ (Nat.le_sub_of_add_le' htot)
  exact ⟨rg, runsTo_ite_true hcond htot hr, hp⟩

private theorem runsTo_ite_false_ex_le {cond : Expr} {sT sE : Stmt} {x α w r : Word}
    {regs : Nat → Nat} {budget c₁ c₂ : Nat} {P : (Nat → Nat) → Prop}
    (htot : c₁ + c₂ ≤ budget) (hc : cond.cost = c₁)
    (hcond : evalExpr x α w r regs cond = 0)
    (hE : ∀ b, c₂ ≤ b → ∃ regs', RunsTo sE x α w r regs b regs' c₂ ∧ P regs') :
    ∃ regs', RunsTo (.ite cond sT sE) x α w r regs budget regs' (c₁ + c₂) ∧ P regs' := by
  subst hc
  let ⟨rg, hr, hp⟩ := hE _ (Nat.le_sub_of_add_le' htot)
  exact ⟨rg, runsTo_ite_false hcond htot hr, hp⟩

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
  set regs0 := Function.update regs outR 0
  have hevLen : evalExpr x α w r regs0 (.reg lenR) = m := by
    simp [evalExpr, regs0, Function.update_of_ne hdist.2.2.1, m]
  let Inv : Nat → (Nat → Nat) → Prop := fun j rg =>
    rg outR = bitsVal (sl.drop (m - j)) ∧ ∀ u, u ≠ outR → u ≠ idxR → rg u = regs u
  have htot : 1 + (1 + m * 13) ≤ budget := by omega
  have hmain : ∃ regs' : Nat → Nat,
      RunsTo (bitsValSliceStmt offR lenR outR idxR) x α w r regs budget regs' (1 + (1 + m * 13)) ∧
      regs' outR = bitsVal sl ∧ (∀ u, u ≠ outR → u ≠ idxR → regs' u = regs u) := by
    unfold bitsValSliceStmt
    refine runsTo_seq_assign_ex 0 htot rfl rfl (fun b1 hb1 => ?_)
    rcases runsTo_loop_inv (Inv := Inv) (regs₀ := regs0) (bound := .reg lenR) (idxReg := idxR)
      (body := .assign outR
        (.bin .add
          (.bin .mul (.const 2) (.reg outR))
          (.bitX (.bin .sub (.bin .add (.reg offR) (.reg lenR)) (.bin .add (.reg idxR) (.const 1))))))
      (x := x) (α := α) (w := w) (r := r) (budget := b1) (stepCost := 12)
      ⟨by simp [regs0, List.drop_eq_nil_of_le (by omega : sl.length ≤ m), bitsVal],
       fun u hu _ => Function.update_of_ne hu _ _⟩
      (by simp only [Expr.cost, hevLen]; exact hb1)
      (by
        intro idx b' rg hidx ⟨hout, hfr⟩ hb' _
        have hidxm : idx < m := by rwa [hevLen] at hidx
        set rgI := Function.update rg idxR idx
        have hfrOff : rgI offR = off := by
          simp [rgI, Function.update_of_ne hdist.2.1, hfr offR hdist.1 hdist.2.1, off]
        have hfrLen : rgI lenR = m := by
          simp [rgI, Function.update_of_ne hdist.2.2.2.1, hfr lenR hdist.2.2.1 hdist.2.2.2.1, m]
        have hfrOut : rgI outR = bitsVal (sl.drop (m - idx)) := by
          simp [rgI, Function.update_of_ne hdist.2.2.2.2, hout]
        have hpos : off + m - (idx + 1) = off + (m - (idx + 1)) := Nat.add_sub_assoc hidxm off
        have hltSl : m - (idx + 1) < sl.length := by
          rw [hslLen]; exact Nat.sub_lt (Nat.zero_lt_of_lt hidxm) (Nat.succ_pos idx)
        have hltX : off + (m - (idx + 1)) < x.length :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by rw [hslLen] at hltSl; exact hltSl) off) hbound
        have hget : sl[m - (idx + 1)] = x[off + (m - (idx + 1))] := by
          simp [sl, List.getElem_take, List.getElem_drop]
        have hdrop : sl.drop (m - (idx + 1)) = sl[m - (idx + 1)] :: sl.drop (m - idx) := by
          have hsub : m - (idx + 1) + 1 = m - idx := by
            rw [Nat.sub_succ]; exact Nat.sub_add_cancel (Nat.sub_pos_of_lt hidxm)
          rw [← hsub]
          exact List.drop_eq_getElem_cons hltSl
        have hval : evalExpr x α w r rgI
            (.bin .add (.bin .mul (.const 2) (.reg outR))
              (.bitX (.bin .sub (.bin .add (.reg offR) (.reg lenR)) (.bin .add (.reg idxR) (.const 1))))) =
            bitsVal (sl.drop (m - (idx + 1))) := by
          simp only [evalExpr, evalBinOp, rgI, Function.update_self, hfrOff, hfrLen, hfrOut,
            hpos, List.getElem?_eq_getElem hltX, Option.getD_some, ← hget, hdrop, bitsVal]
          cases sl[m - (idx + 1)] <;> simp [Nat.add_comm]
        exact ⟨_, runsTo_assign_val hb' rfl hval, by simp,
          fun u huo hui => by simp [rgI, Function.update_of_ne huo, Function.update_of_ne hui, hfr u huo hui]⟩) with
      ⟨regsF, hloop, houtF, hfrF⟩
    exact ⟨regsF, by simpa [Expr.cost, hevLen] using hloop, by simpa [hevLen] using houtF, hfrF⟩
  rcases hmain with ⟨regsF, hruns, houtF, hfrF⟩
  exact ⟨regsF, hruns.weaken (Nat.le_refl budget) (by omega) hb, houtF, hfrF⟩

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
  set regs0 := Function.update regs outR 1
  have htot : 1 + (1 + e * 4) ≤ budget := by omega
  have hmain : ∃ regs' : Nat → Nat,
      RunsTo (powConstStmt e baseR outR idxR) x α w r regs budget regs' (1 + (1 + e * 4)) ∧
      regs' outR = b ^ e ∧ (∀ u, u ≠ outR → u ≠ idxR → regs' u = regs u) := by
    unfold powConstStmt
    refine runsTo_seq_assign_ex 1 htot rfl rfl (fun b1 hb1 => ?_)
    rcases runsTo_loop_inv
      (Inv := fun j rg => rg outR = b ^ j ∧ ∀ u, u ≠ outR → u ≠ idxR → rg u = regs u)
      (regs₀ := regs0) (bound := .const e) (idxReg := idxR)
      (body := .assign outR (.bin .mul (.reg outR) (.reg baseR)))
      (x := x) (α := α) (w := w) (r := r) (budget := b1) (stepCost := 3)
      ⟨by simp [regs0], fun u hu _ => Function.update_of_ne hu _ _⟩
      (by simp only [Expr.cost, evalExpr]; exact hb1)
      (by
        intro idx b' rg _ ⟨hout, hfr⟩ hb' _
        have hval : evalExpr x α w r (Function.update rg idxR idx)
            (.bin .mul (.reg outR) (.reg baseR)) = b ^ (idx + 1) := by
          simp only [evalExpr, evalBinOp, Function.update_of_ne h3, Function.update_of_ne h2,
            hout, hfr baseR h1 h2, b, pow_succ]
        exact ⟨_, runsTo_assign_val hb' rfl hval, by simp,
          fun u huo hui => by simp [Function.update_of_ne huo, Function.update_of_ne hui, hfr u huo hui]⟩) with
      ⟨regsF, hloop, houtF, hfrF⟩
    exact ⟨regsF, by simpa [Expr.cost, evalExpr] using hloop, by simpa [evalExpr] using houtF, hfrF⟩
  rcases hmain with ⟨regsF, hruns, houtF, hfrF⟩
  exact ⟨regsF, hruns.weaken (Nat.le_refl budget) (by omega) hb, houtF, hfrF⟩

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
  set regs0 := Function.update regs outR 1
  have hev : evalExpr x α w r regs0 (.reg expR) = e := by
    simp [evalExpr, regs0, Function.update_of_ne h1, e]
  have htot : 1 + (1 + e * 4) ≤ budget := by omega
  have hmain : ∃ regs' : Nat → Nat,
      RunsTo (powRegStmt base expR outR idxR) x α w r regs budget regs' (1 + (1 + e * 4)) ∧
      regs' outR = base ^ e ∧ (∀ u, u ≠ outR → u ≠ idxR → regs' u = regs u) := by
    unfold powRegStmt
    refine runsTo_seq_assign_ex 1 htot rfl rfl (fun b1 hb1 => ?_)
    rcases runsTo_loop_inv
      (Inv := fun j rg => rg outR = base ^ j ∧ ∀ u, u ≠ outR → u ≠ idxR → rg u = regs u)
      (regs₀ := regs0) (bound := .reg expR) (idxReg := idxR)
      (body := .assign outR (.bin .mul (.const base) (.reg outR)))
      (x := x) (α := α) (w := w) (r := r) (budget := b1) (stepCost := 3)
      ⟨by simp [regs0], fun u hu _ => Function.update_of_ne hu _ _⟩
      (by simp only [Expr.cost, hev]; exact hb1)
      (by
        intro idx b' rg _ ⟨hout, hfr⟩ hb' _
        have hval : evalExpr x α w r (Function.update rg idxR idx)
            (.bin .mul (.const base) (.reg outR)) = base ^ (idx + 1) := by
          simp only [evalExpr, evalBinOp, Function.update_of_ne h3, hout, pow_succ']
        exact ⟨_, runsTo_assign_val hb' rfl hval, by simp,
          fun u huo hui => by simp [Function.update_of_ne huo, Function.update_of_ne hui, hfr u huo hui]⟩) with
      ⟨regsF, hloop, houtF, hfrF⟩
    exact ⟨regsF, by simpa [Expr.cost, hev] using hloop, by simpa [hev] using houtF, hfrF⟩
  rcases hmain with ⟨regsF, hruns, houtF, hfrF⟩
  exact ⟨regsF, hruns.weaken (Nat.le_refl budget) (by omega) hb, houtF, hfrF⟩

end ClockedHelpers

/-! ## Section 2: `K`-ary Length-Indexed Tree Stage Geometry -/

section TreeStageGeometry

/-- Cubic-to-linear domination for `Nat.size`: `(Nat.size n + 1) ^ 3 ≤ 1024 * (n + 1)`. -/
theorem size_add_one_cube_le (n : Nat) : (Nat.size n + 1) ^ 3 ≤ 1024 * (n + 1) := by
  have haux : ∀ m : Nat, (m + 2) ^ 3 ≤ 1024 * 2 ^ m := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
        cases m with
        | zero => decide
        | succ m1 =>
            cases m1 with
            | zero => decide
            | succ j =>
                have hlin : (j + 5) ^ 3 ≤ 2 * (j + 4) ^ 3 := by
                  have h1 : (j + 5) ^ 3 = j ^ 3 + 15 * j ^ 2 + 75 * j + 125 := by ring
                  have h2 : 2 * (j + 4) ^ 3 = 2 * j ^ 3 + 24 * j ^ 2 + 96 * j + 128 := by ring
                  omega
                have hmul : 2 * (j + 4) ^ 3 ≤ 1024 * 2 ^ (j + 3) := by
                  rw [show 1024 * 2 ^ (j + 3) = 2 * (1024 * 2 ^ (j + 2)) by rw [pow_succ']; ring]
                  exact Nat.mul_le_mul_left 2 ih
                exact Nat.le_trans hlin hmul
  cases hn : Nat.size n with
  | zero => simp; omega
  | succ m =>
      have hge : 2 ^ m ≤ n := Nat.lt_size.mp (by rw [hn]; exact Nat.lt_succ_self m)
      have hs := haux m
      exact Nat.le_trans hs (Nat.mul_le_mul_left 1024 (Nat.le_trans hge (Nat.le_succ n)))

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
  exact Nat.lt_of_lt_of_le (by omega : stageR k a i * (treeJump k a) ^ r < 4 * (stageR k a i * (treeJump k a) ^ r))
    (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega))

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
    rw [pow_two]; exact Nat.mul_le_mul_right _ hbase_ge2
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
  have hKa_pos : 1 ≤ (K ^ a) ^ R := Nat.one_le_pow R _ (Nat.one_le_pow a K (by omega))
  have h3_pos : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by omega)
  have ht_le : t ≤ 2 * (c + 1) * 3 ^ a * (K ^ a) ^ R := by
    have hpow : (n0 + 1) ^ a ≤ 3 ^ a * (K ^ a) ^ R := by
      calc (n0 + 1) ^ a ≤ (3 * K ^ R) ^ a := Nat.pow_le_pow_left hn0_le a
        _ = 3 ^ a * (K ^ R) ^ a := Nat.mul_pow 3 (K ^ R) a
        _ = 3 ^ a * (K ^ a) ^ R := by rw [hKa]
    have hmul : (c + 1) * (n0 + 1) ^ a ≤ (c + 1) * 3 ^ a * (K ^ a) ^ R := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpow
    have hc2 : c + 1 ≤ (c + 1) * 3 ^ a * (K ^ a) ^ R := by
      simpa [Nat.mul_assoc] using Nat.le_mul_of_pos_right (c + 1) (Nat.mul_pos h3_pos hKa_pos)
    calc t = (c + 1) * (n0 + 1) ^ a + (c + 1) := rfl
      _ ≤ (c + 1) * 3 ^ a * (K ^ a) ^ R + (c + 1) * 3 ^ a * (K ^ a) ^ R := Nat.add_le_add hmul hc2
      _ = 2 * (c + 1) * 3 ^ a * (K ^ a) ^ R := by ring
  have hsim_le : simStepBound pCode t + 1 ≤ 2 ^ (Nat.size pCode + t + 8) := by
    unfold simStepBound
    have hs1 : Nat.size pCode + 1 ≤ 2 ^ (Nat.size pCode + 1) := nat_le_two_pow _
    have ht1 : t + 1 ≤ 2 ^ (t + 1) := nat_le_two_pow _
    have hprod : 4 * (Nat.size pCode + 1) * (t + 1) ≤
        4 * (2 ^ (Nat.size pCode + 1) * 2 ^ (t + 1)) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul hs1 ht1)
    have hpow8 : 2 ^ (Nat.size pCode + t + 8) = 64 * (2 ^ (Nat.size pCode + 1) * 2 ^ (t + 1)) := by
      rw [show Nat.size pCode + t + 8 = 6 + ((Nat.size pCode + 1) + (t + 1)) by omega, pow_add, pow_add]; ring
    have hpos : 1 ≤ 2 ^ (Nat.size pCode + 1) * 2 ^ (t + 1) :=
      Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    rw [hpow8]; omega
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
        rw [← pow_add, ← pow_add]; congr 1; omega
      rwa [heq] at hstep
    have hpow20 : 2 ^ (n0 + 3 * t + Nat.size pCode + 20) =
        4 * 2 ^ (n0 + 3 * t + Nat.size pCode + 18) := by
      rw [show n0 + 3 * t + Nat.size pCode + 20 = (n0 + 3 * t + Nat.size pCode + 18) + 2 by omega, pow_add]; ring
    have hge : 1024 ≤ 2 ^ (n0 + 3 * t + Nat.size pCode + 18) := by
      rw [h1024]; exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [hpow20]; omega
  have hsz_le : Nat.size pCode ≤ i := Nat.le_trans (Nat.size_le.mpr Nat.lt_two_pow_self) hp_le
  have hKn_le : K ^ R ≤ (K ^ a) ^ R :=
    Nat.pow_le_pow_left (Nat.le_self_pow (by omega) K) R
  have hexp_le : n0 + 3 * t + Nat.size pCode + 20 ≤ R * d ^ R := by
    have hnt : n0 ≤ 2 * (K ^ a) ^ R := by clear hRlow hKa hsim_le hbb_le ht_le; omega
    have h3t : 3 * t ≤ 6 * (i + 1) * 3 ^ a * (K ^ a) ^ R := by
      have hmul1 : 2 * (c + 1) * 3 ^ a ≤ 2 * (i + 1) * 3 ^ a :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega))
      have hmul2 : 2 * (c + 1) * 3 ^ a * (K ^ a) ^ R ≤ 2 * (i + 1) * 3 ^ a * (K ^ a) ^ R :=
        Nat.mul_le_mul_right _ hmul1
      calc 3 * t ≤ 3 * (2 * (c + 1) * 3 ^ a * (K ^ a) ^ R) := Nat.mul_le_mul_left 3 ht_le
        _ ≤ 3 * (2 * (i + 1) * 3 ^ a * (K ^ a) ^ R) := Nat.mul_le_mul_left 3 hmul2
        _ = 6 * (i + 1) * 3 ^ a * (K ^ a) ^ R := by ring
    have hrest : Nat.size pCode + 20 ≤ (i + 20) * (K ^ a) ^ R :=
      Nat.le_trans (by omega) (Nat.le_mul_of_pos_right (i + 20) hKa_pos)
    have hcoef : n0 + 3 * t + Nat.size pCode + 20 ≤ R * (K ^ a) ^ R := by
      have hsum : (2 + 6 * (i + 1) * 3 ^ a + (i + 20)) * (K ^ a) ^ R ≤ R * (K ^ a) ^ R :=
        Nat.mul_le_mul_right _ (by clear hnt h3t hrest hsim_le hbb_le ht_le hKa; omega)
      calc n0 + 3 * t + Nat.size pCode + 20
          = (n0 + 3 * t) + (Nat.size pCode + 20) := Nat.add_assoc _ _ _
        _ ≤ 2 * (K ^ a) ^ R + 6 * (i + 1) * 3 ^ a * (K ^ a) ^ R + (i + 20) * (K ^ a) ^ R :=
            Nat.add_le_add (Nat.add_le_add hnt h3t) hrest
        _ = (2 + 6 * (i + 1) * 3 ^ a + (i + 20)) * (K ^ a) ^ R := by ring
        _ ≤ R * (K ^ a) ^ R := hsum
    have hd_pow : d ^ R = 2 ^ R * (K ^ a) ^ R := by unfold d treeJump; rw [Nat.mul_pow]
    have hle_d : (K ^ a) ^ R ≤ d ^ R := by
      rw [hd_pow]; exact Nat.le_mul_of_pos_left _ (Nat.one_le_pow R 2 (by omega))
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
  set regs0 := Function.update regs dR 0
  have hevBound : evalExpr x α w r regs0 (.bin .add (.reg inR) (.const 1)) = n + 1 := by
    simp [evalExpr, evalBinOp, regs0, Function.update_of_ne hdist.2.2.1, n]
  let Inv : Nat → (Nat → Nat) → Prop := fun j rg =>
    rg dR = (if j ≤ d then (if j = 0 then 0 else j - 1) else d) ∧
    ∀ u, u ≠ dR → u ≠ idxR → rg u = regs u
  have htot : 1 + ((3 + (n + 1) * 13) + (9 + 3)) ≤ budget := by omega
  have hmain : ∃ regs' : Nat → Nat,
      RunsTo (triUnpairStmt inR pR cR dR idxR) x α w r regs budget regs'
        (1 + ((3 + (n + 1) * 13) + (9 + 3))) ∧
      regs' pR = (triUnpair n).1 ∧ regs' cR = (triUnpair n).2 ∧
      (∀ u, u ≠ pR → u ≠ cR → u ≠ dR → u ≠ idxR → regs' u = regs u) := by
    unfold triUnpairStmt
    refine runsTo_seq_assign_ex 0 htot rfl rfl (fun b1 hb1 => ?_)
    rcases runsTo_loop_inv (Inv := Inv) (regs₀ := regs0)
      (bound := .bin .add (.reg inR) (.const 1)) (idxReg := idxR)
      (body := .ite
        (.bin .le
          (.bin .div (.bin .mul (.reg idxR) (.bin .add (.reg idxR) (.const 1))) (.const 2))
          (.reg inR))
        (.assign dR (.reg idxR))
        .skip)
      (x := x) (α := α) (w := w) (r := r) (budget := b1) (stepCost := 12)
      ⟨by simp [regs0], fun u hu _ => Function.update_of_ne hu _ _⟩
      (by simp only [Expr.cost, hevBound]; exact Nat.le_trans (Nat.le_add_right _ _) hb1)
      (by
        intro idx b' rg _ ⟨hdR, hfr⟩ hb' _
        set rgI := Function.update rg idxR idx
        have hiIn : rgI inR = n := by
          simp [rgI, Function.update_of_ne hdist.2.2.2.1, hfr inR hdist.2.2.1 hdist.2.2.2.1, n]
        have hiD : rgI dR = rg dR := by
          simp [rgI, Function.update_of_ne hdist.2.2.2.2.2.2.2.2.2]
        by_cases hjd : idx ≤ d
        · have hle : triNum idx ≤ n := Nat.le_trans (triNum_mono hjd) hlo
          have hcnd : evalExpr x α w r rgI
              (.bin .le (.bin .div (.bin .mul (.reg idxR) (.bin .add (.reg idxR) (.const 1))) (.const 2))
                (.reg inR)) ≠ 0 := by
            simp only [evalExpr, evalBinOp, rgI, Function.update_self, hiIn]
            have htri' : idx * (idx + 1) / 2 ≤ n := hle
            simp [htri']
          have hite := (runsTo_ite_true_le (sT := .assign dR (.reg idxR)) (sE := .skip)
            (Nat.le_trans (by decide : 9 + 1 ≤ 12) hb') rfl hcnd
            (fun b2 hb2 => runsTo_assign_val hb2 rfl rfl)).weaken
            (Nat.le_refl b') (by decide : 9 + 1 ≤ 12) hb'
          refine ⟨_, hite, ?_, ?_⟩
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
              (.bin .le (.bin .div (.bin .mul (.reg idxR) (.bin .add (.reg idxR) (.const 1))) (.const 2))
                (.reg inR)) = 0 := by
            simp only [evalExpr, evalBinOp, rgI, Function.update_self, hiIn]
            have hnot' : ¬ idx * (idx + 1) / 2 ≤ n := hnot
            simp [hnot']
          have hite := (runsTo_ite_false_le (sT := .assign dR (.reg idxR))
            (Nat.le_trans (by decide : 9 + 0 ≤ 12) hb') rfl hcnd
            (fun b2 _ => runsTo_skip x α w r rgI b2)).weaken
            (Nat.le_refl b') (by decide : 9 + 0 ≤ 12) hb'
          refine ⟨rgI, hite, ?_, ?_⟩
          · rw [hiD, hdR]
            have h1 : ¬ idx + 1 ≤ d := by omega
            simp [hjd, h1]
          · intro u hud hui
            simp [rgI, Function.update_of_ne hui, hfr u hud hui]) with
      ⟨regs1, hloop, hdF, hfr2⟩
    have hd1 : regs1 dR = d := by
      rw [hevBound] at hdF
      have hnot : ¬ n + 1 ≤ d := by omega
      simpa [hnot] using hdF
    have hin1 : regs1 inR = n := hfr2 inR hdist.2.2.1 hdist.2.2.2.1
    have hevC : evalExpr x α w r regs1
        (.bin .sub (.reg inR) (.bin .div (.bin .mul (.reg dR) (.bin .add (.reg dR) (.const 1))) (.const 2))) =
        n - triNum d := by
      simp [evalExpr, evalBinOp, hin1, hd1, triNum]
    set regs2 := Function.update regs1 cR (n - triNum d)
    have hevP : evalExpr x α w r regs2 (.bin .sub (.reg dR) (.reg cR)) = d - (n - triNum d) := by
      simp [evalExpr, evalBinOp, regs2, Function.update_of_ne hdist.2.2.2.2.2.2.2.1.symm, hd1]
    refine ⟨Function.update regs2 pR (d - (n - triNum d)),
      runsTo_seq_le hb1 (by simpa [Expr.cost, hevBound] using hloop) (fun b2 hb2 =>
        runsTo_seq_assign (n - triNum d) hb2 rfl hevC (fun b3 hb3 => runsTo_assign_val hb3 rfl hevP)), ?_, ?_, ?_⟩
    · unfold triUnpair; rw [hd_eq]; simp [regs2]
    · unfold triUnpair; rw [hd_eq]; simp [regs2, Function.update_of_ne hdist.2.2.2.2.1.symm]
    · intro u hup huc hud hui
      simp [regs2, Function.update_of_ne hup, Function.update_of_ne huc, hfr2 u hud hui]
  rcases hmain with ⟨regsF, hruns, hp, hc, hfr⟩
  exact ⟨regsF, hruns.weaken (Nat.le_refl budget) (by omega) hb, hp, hc, hfr⟩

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
      congr 1; ring
    have hite : RunsTo (stageScanAdvance k a) x α w rW rg b
        (Function.update (Function.update rg 18 (stageR k a (i + 1))) 22 1) 20 := by
      unfold stageScanAdvance
      exact (runsTo_ite_true_le (Nat.le_trans (by decide : 3 + (13 + 1) ≤ 20) hb) rfl hcnd
        (fun b1 hb1 => runsTo_seq_assign (stageR k a (i + 1)) hb1 rfl hnextEq
          (fun b2 hb2 => runsTo_assign_val hb2 rfl rfl))).weaken
        (Nat.le_refl b) (by decide : 3 + (13 + 1) ≤ 20) hb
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
    have hite : RunsTo (stageScanAdvance k a) x α w rW rg b
        (Function.update rg 21 (stageLevelExp k a i (r + 1))) 20 := by
      unfold stageScanAdvance
      exact (runsTo_ite_false_le (Nat.le_trans (by decide : 3 + 3 ≤ 20) hb) rfl hcnd
        (fun b1 hb1 => runsTo_assign_val hb1 rfl hmul)).weaken
        (Nat.le_refl b) (by decide : 3 + 3 ≤ 20) hb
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
  set s1 := Function.update rg3 13 i
  set s2 := Function.update s1 14 (stageR k a i)
  set s3 := Function.update s2 15 r
  set s4 := Function.update s3 16 (stageLevelBase k a i r)
  set s5 := Function.update s4 17 (stageLevelWidth k a i r)
  set s6 := Function.update s5 12 (if r = stageR k a i then 2 else 1)
  set rgF := Function.update (Function.update s6 22 1) 19 1
  have hite12 : ∀ bA, 3 + 1 ≤ bA →
      RunsTo (.ite (.bin .eq (.reg 23) (.reg 18)) (.assign 12 (.const 2)) (.assign 12 (.const 1)))
        x α w rW s5 bA s6 (3 + 1) := by
    intro bA hbA
    by_cases htop : r = stageR k a i
    · have hcc : evalExpr x α w rW s5 (.bin .eq (.reg 23) (.reg 18)) ≠ 0 := by
        simp [evalExpr, evalBinOp, s5, s4, s3, s2, s1, h23, h18, htop]
      simpa [s6, htop, evalExpr] using runsTo_ite_true_le (sT := .assign 12 (.const 2))
        (sE := .assign 12 (.const 1)) hbA rfl hcc (fun b2 hb2 => runsTo_assign_val hb2 rfl rfl)
    · have hcc : evalExpr x α w rW s5 (.bin .eq (.reg 23) (.reg 18)) = 0 := by
        simp [evalExpr, evalBinOp, s5, s4, s3, s2, s1, h23, h18, htop]
      simpa [s6, htop, evalExpr] using runsTo_ite_false_le (sT := .assign 12 (.const 2))
        (sE := .assign 12 (.const 1)) hbA rfl hcc (fun b2 hb2 => runsTo_assign_val hb2 rfl rfl)
  have htot : 1 + (1 + (1 + (1 + (1 + ((3 + 1) + (1 + 1)))))) ≤ b := by omega
  have hrun : RunsTo stageScanMatchStmt x α w rW rg3 b rgF (1 + (1 + (1 + (1 + (1 + ((3 + 1) + (1 + 1))))))) := by
    unfold stageScanMatchStmt
    refine runsTo_seq_assign i htot rfl (by simp [evalExpr, h20]) (fun b1 hb1 =>
      runsTo_seq_assign (stageR k a i) hb1 rfl (by simp [evalExpr, h18]) (fun b2 hb2 =>
        runsTo_seq_assign r hb2 rfl (by simp [evalExpr, h23]) (fun b3 hb3 =>
          runsTo_seq_assign (stageLevelBase k a i r) hb3 rfl (by simp [evalExpr, h24]) (fun b4 hb4 =>
            runsTo_seq_assign (stageLevelWidth k a i r) hb4 rfl (by simp [evalExpr, h25]) (fun b5 hb5 =>
              runsTo_seq_le hb5 (hite12 b5 (Nat.le_trans (Nat.le_add_right _ _) hb5)) (fun b6 hb6 =>
                runsTo_seq_assign 1 hb6 rfl rfl (fun b7 hb7 => runsTo_assign_val hb7 rfl rfl)))))))
  refine ⟨rgF, hrun.weaken (Nat.le_refl b) (by decide : 1 + (1 + (1 + (1 + (1 + ((3 + 1) + (1 + 1)))))) ≤ 12) hb,
    by simp [rgF, s6, s5, s4, s3, s2, s1, h10],
    by simp [rgF, s6, s5, s4, s3, s2, s1, h11],
    by simp [rgF, s6, s5, s4, s3, s2, s1, h20], Or.inl ?_⟩
  exact ⟨by simp [rgF, s6]; split <;> omega, by simp [rgF], by simp [rgF], r, by omega, hrle, hband,
    by simp [rgF, s6, s5, s4, s3, s2, s1], by simp [rgF, s6, s5, s4, s3, s2],
    by simp [rgF, s6, s5, s4, s3], by simp [rgF, s6, s5, s4], by simp [rgF, s6, s5],
    by simp [rgF, s6]⟩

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
  · have hcnd : evalExpr x α w rW rg0 (.bin .eq (.reg 22) (.const 0)) = 0 := by
      simp [evalExpr, evalBinOp, rg0, h22]
    have hite := (runsTo_ite_false_le (sT := .ite (.bin .lt (.reg 21) (.reg 11))
        (.seq (powRegStmt (advBase k) 21 24 26)
          (.seq (.assign 27 (.bin .sub (.reg 18) (.reg 23)))
            (.seq (powRegStmt (advBase k) 27 25 26)
              (.ite (.bin .mul (.bin .le (.reg 24) (.reg 10))
                (.bin .lt (.reg 10) (.bin .add (.reg 24) (.reg 25))))
                stageScanMatchStmt (stageScanAdvance k a)))))
        (.seq (.assign 22 (.const 1)) (.assign 19 (.const 1))))
      (Nat.le_trans (Nat.le_trans (by decide : 3 + 0 ≤ 60) (Nat.le_add_left 60 _)) hb) rfl hcnd
      (fun b1 _ => runsTo_skip x α w rW rg0 b1)).weaken
      (Nat.le_refl b) (Nat.le_trans (by decide : 3 + 0 ≤ 60) (Nat.le_add_left 60 _)) hb
    refine ⟨rg0, hite, h0_10, h0_11, h0_20, Or.inl ?_⟩
    exact ⟨by simp [rg0, h12], by simp [rg0, h19], by simp [rg0, h22],
      r', by omega, hr'le, hband, by simp [rg0, h13], by simp [rg0, h14], by simp [rg0, h15],
      by simp [rg0, h16], by simp [rg0, h17], by simp [rg0, h12eq]⟩
  · have hcnd0 : evalExpr x α w rW rg0 (.bin .eq (.reg 22) (.const 0)) ≠ 0 := by
      simp [evalExpr, evalBinOp, rg0, h22]
    have h0_12 : rg0 12 = 0 := by simp [rg0, h12]
    have h0_18 : rg0 18 = stageR k a i := by simp [rg0, h18]
    have h0_19 : rg0 19 = 0 := by simp [rg0, h19]
    have h0_21 : rg0 21 = stageLevelExp k a i r := by simp [rg0, h21]
    have h0_22 : rg0 22 = 0 := by simp [rg0, h22]
    by_cases hexp : stageLevelExp k a i r < Nat.size N
    · have hcnd1 : evalExpr x α w rW rg0 (.bin .lt (.reg 21) (.reg 11)) ≠ 0 := by
        simp [evalExpr, evalBinOp, h0_21, h0_11, hexp]
      set cP1 := 5 * stageLevelExp k a i r + 2
      set cP2 := 5 * (stageR k a i - r) + 2
      have hcP1 : cP1 ≤ 5 * Nat.size N + 2 := by dsimp [cP1]; omega
      have hcP2 : cP2 ≤ 5 * Nat.size N + 2 := by
        have hdiff : stageR k a i - r ≤ Nat.size N := Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt hRlt)
        dsimp [cP2]; omega
      have htot : 3 + (3 + (cP1 + (3 + (cP2 + (9 + 20))))) ≤ b := by clear hprev hrLt; omega
      have hmain : ∃ rg', RunsTo (stageScanInnerBody k a) x α w rW rg0 b rg'
          (3 + (3 + (cP1 + (3 + (cP2 + (9 + 20)))))) ∧ StageInnerInv k a N i (r + 1) rg' := by
        unfold stageScanInnerBody
        refine runsTo_ite_true_ex_le htot rfl hcnd0 (fun b1 hb1 =>
          runsTo_ite_true_ex_le hb1 rfl hcnd1 (fun b2 hb2 => ?_))
        rcases powRegStmt_spec (advBase k) 21 24 26 (by decide) (by decide) (by decide)
          x α w rW rg0 b2 (Nat.le_trans (Nat.le_add_right _ _) (by simpa [h0_21] using hb2)) with
          ⟨rg1, hpow1, h1_24, hfr1⟩
        have h1_24' : rg1 24 = stageLevelBase k a i r := by rw [h1_24, h0_21]; rfl
        have h1_18 : rg1 18 = stageR k a i := by rw [hfr1 18 (by decide) (by decide), h0_18]
        have h1_23 : rg1 23 = r := by rw [hfr1 23 (by decide) (by decide), h0_23]
        set rg2 := Function.update rg1 27 (stageR k a i - r)
        have hev27 : evalExpr x α w rW rg1 (.bin .sub (.reg 18) (.reg 23)) = stageR k a i - r := by
          simp [evalExpr, evalBinOp, h1_18, h1_23]
        refine runsTo_seq_ex_le hb2 (by simpa [h0_21] using hpow1) (fun b3 hb3 =>
          runsTo_seq_assign_ex (stageR k a i - r) hb3 rfl hev27 (fun b4 hb4 => ?_))
        rcases powRegStmt_spec (advBase k) 27 25 26 (by decide) (by decide) (by decide)
          x α w rW rg2 b4 (Nat.le_trans (Nat.le_add_right _ _) (by simp [rg2]; exact hb4)) with
          ⟨rg3, hpow2, h3_25, hfr3⟩
        have h3_25' : rg3 25 = stageLevelWidth k a i r := by rw [h3_25]; simp [rg2, stageLevelWidth]
        have h3_24 : rg3 24 = stageLevelBase k a i r := by
          rw [hfr3 24 (by decide) (by decide)]; simp [rg2, h1_24']
        have h3_lt : ∀ u, u < 24 → rg3 u = rg0 u := fun u hu => by
          rw [hfr3 u (by omega) (by omega)]
          simp [rg2, Function.update_of_ne (show u ≠ 27 by omega),
            hfr1 u (by omega) (by omega)]
        have h3_10 := (h3_lt 10 (by decide)).trans h0_10
        have h3_11 := (h3_lt 11 (by decide)).trans h0_11
        have h3_12 := (h3_lt 12 (by decide)).trans h0_12
        have h3_18 := (h3_lt 18 (by decide)).trans h0_18
        have h3_19 := (h3_lt 19 (by decide)).trans h0_19
        have h3_20 := (h3_lt 20 (by decide)).trans h0_20
        have h3_21 := (h3_lt 21 (by decide)).trans h0_21
        have h3_22 := (h3_lt 22 (by decide)).trans h0_22
        have h3_23 := (h3_lt 23 (by decide)).trans h0_23
        refine runsTo_seq_ex_le hb4 (by simpa [rg2] using hpow2) (fun b5 hb5 => ?_)
        by_cases hmatch : stageLevelBase k a i r ≤ N ∧
            N < stageLevelBase k a i r + stageLevelWidth k a i r
        · have hcndM : evalExpr x α w rW rg3
              (.bin .mul (.bin .le (.reg 24) (.reg 10))
                (.bin .lt (.reg 10) (.bin .add (.reg 24) (.reg 25)))) ≠ 0 := by
            simp [evalExpr, evalBinOp, h3_24, h3_10, h3_25', hmatch.1, hmatch.2]
          refine runsTo_ite_true_ex_le hb5 rfl hcndM (fun b6 hb6 => ?_)
          rcases stageScanMatchStmt_spec k a N i r x α w rW rg3 b6
            h3_10 h3_11 h3_18 h3_20 h3_23 h3_24 h3_25' hrle ⟨hrle, hmatch.1, hmatch.2⟩
            (Nat.le_trans (by decide : 12 ≤ 20) hb6) with ⟨rgF, hrun, hinvF⟩
          exact ⟨rgF, hrun.weaken (Nat.le_refl b6) (by decide : 12 ≤ 20) hb6, hinvF⟩
        · have hnot : ¬ InStageBand k a i r N := fun ⟨_, h1, h2⟩ => hmatch ⟨h1, h2⟩
          have hcndM : evalExpr x α w rW rg3
              (.bin .mul (.bin .le (.reg 24) (.reg 10))
                (.bin .lt (.reg 10) (.bin .add (.reg 24) (.reg 25)))) = 0 := by
            simp only [evalExpr, evalBinOp, h3_24, h3_10, h3_25']
            by_cases h1 : stageLevelBase k a i r ≤ N
            · simp [h1, show ¬ N < stageLevelBase k a i r + stageLevelWidth k a i r from
                fun h => hmatch ⟨h1, h⟩]
            · simp [h1]
          exact runsTo_ite_false_ex_le hb5 rfl hcndM (fun b6 hb6 =>
            stageScanAdvance_spec k a N i r x α w rW rg3 b6
              h3_10 h3_11 h3_12 h3_18 h3_19 h3_20 h3_21 h3_22 h3_23 hrle hnot hprev hb6)
      rcases hmain with ⟨rgF, hruns, hinvF⟩
      exact ⟨rgF, hruns.weaken (Nat.le_refl b) (by clear hprev hrLt hinvF; omega) hb, hinvF⟩
    · have hcnd1 : evalExpr x α w rW rg0 (.bin .lt (.reg 21) (.reg 11)) = 0 := by
        simp [evalExpr, evalBinOp, h0_21, h0_11, hexp]
      have hite : RunsTo (stageScanInnerBody k a) x α w rW rg0 b
          (Function.update (Function.update rg0 22 1) 19 1) (3 + (3 + (1 + 1))) := by
        unfold stageScanInnerBody
        exact runsTo_ite_true_le (Nat.le_trans (Nat.le_trans (by decide : 8 ≤ 60) (Nat.le_add_left 60 _)) hb)
          rfl hcnd0 (fun b1 hb1 => runsTo_ite_false_le hb1 rfl hcnd1
            (fun b2 hb2 => runsTo_seq_assign 1 hb2 rfl rfl (fun b3 hb3 => runsTo_assign_val hb3 rfl rfl)))
      have hite' := hite.weaken (Nat.le_refl b)
        (Nat.le_trans (by decide : 3 + (3 + (1 + 1)) ≤ 60) (Nat.le_add_left 60 _)) hb
      have hNlt : N < stageLevelBase k a i r := by
        have hK := (advBase_bounds k).1
        calc N < 2 ^ Nat.size N := Nat.lt_size_self N
          _ ≤ 2 ^ stageLevelExp k a i r := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ stageLevelBase k a i r := Nat.pow_le_pow_left hK _
      refine ⟨Function.update (Function.update rg0 22 1) 19 1, hite',
        by simp [h0_10], by simp [h0_11], by simp [h0_20], Or.inr (Or.inr (Or.inr ?_))⟩
      refine ⟨by simp [h0_12], by simp, by simp, ?_⟩
      intro i' r' hcase
      rcases hcase with ⟨rfl, hr'le⟩ | hlti
      · by_cases hlt : r' < r
        · exact hprev r' hlt
        · exact not_inStageBand_of_lt_base ha hrle hNlt i' r' (Or.inl ⟨rfl, by omega, hr'le⟩)
      · exact not_inStageBand_of_lt_base ha hrle hNlt i' r' (Or.inr hlti)
  · omega
  · have hcnd : evalExpr x α w rW rg0 (.bin .eq (.reg 22) (.const 0)) = 0 := by
      simp [evalExpr, evalBinOp, rg0, h22]
    have hite := (runsTo_ite_false_le (sT := .ite (.bin .lt (.reg 21) (.reg 11))
        (.seq (powRegStmt (advBase k) 21 24 26)
          (.seq (.assign 27 (.bin .sub (.reg 18) (.reg 23)))
            (.seq (powRegStmt (advBase k) 27 25 26)
              (.ite (.bin .mul (.bin .le (.reg 24) (.reg 10))
                (.bin .lt (.reg 10) (.bin .add (.reg 24) (.reg 25))))
                stageScanMatchStmt (stageScanAdvance k a)))))
        (.seq (.assign 22 (.const 1)) (.assign 19 (.const 1))))
      (Nat.le_trans (Nat.le_trans (by decide : 3 + 0 ≤ 60) (Nat.le_add_left 60 _)) hb) rfl hcnd
      (fun b1 _ => runsTo_skip x α w rW rg0 b1)).weaken
      (Nat.le_refl b) (Nat.le_trans (by decide : 3 + 0 ≤ 60) (Nat.le_add_left 60 _)) hb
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
  set rg1 := Function.update regs 10 N
  set rg2 := Function.update rg1 11 szN
  set rg3 := Function.update rg2 12 0
  set rg4 := Function.update rg3 18 (stageR k a 0)
  set rg5 := Function.update rg4 19 0
  have hev11 : evalExpr x α w rW rg1 (.bitLen (.reg 10)) = szN := by simp [evalExpr, rg1, szN]
  have hinit : StageOuterInv k a N 0 rg5 := by
    refine ⟨by simp [rg5, rg4, rg3, rg2, rg1], by simp [rg5, rg4, rg3, rg2, szN],
      Or.inr (Or.inl ⟨by simp [rg5, rg4, rg3], by simp [rg5], by simp [rg5, rg4],
        fun _ h => absurd h (Nat.not_lt_zero _)⟩)⟩
  have hbound5 : evalExpr x α w rW rg5 (.reg 11) = szN := by simp [evalExpr, rg5, rg4, rg3, rg2]
  set outerStep := szN * (12 * szN + 61) + 20
  have hmulEq : outerStep + 1 = szN * (12 * szN + 61) + 21 := rfl
  have htot : 1 + (2 + (1 + (1 + (1 + (1 + szN * (outerStep + 1)))))) ≤ budget := by
    have hb0 : 20 + szN * (szN * (12 * szN + 61) + 21) ≤ budget := hb
    rw [← hmulEq] at hb0; clear hinit; omega
  have hmain : ∃ regs' : Nat → Nat,
      RunsTo (stageScanStmt k a) x α w rW regs budget regs'
        (1 + (2 + (1 + (1 + (1 + (1 + szN * (outerStep + 1))))))) ∧
      StageOuterInv k a N szN regs' := by
    unfold stageScanStmt
    refine runsTo_seq_assign_ex N htot rfl (by simp [evalExpr, N]) (fun b1 hb1 =>
      runsTo_seq_assign_ex szN hb1 rfl hev11 (fun b2 hb2 =>
        runsTo_seq_assign_ex 0 hb2 rfl rfl (fun b3 hb3 =>
          runsTo_seq_assign_ex (stageR k a 0) hb3 rfl rfl (fun b4 hb4 =>
            runsTo_seq_assign_ex 0 hb4 rfl rfl (fun b5 hb5 => ?_)))))
    rcases runsTo_loop_inv (Inv := StageOuterInv k a N) (regs₀ := rg5) (bound := .reg 11) (idxReg := 20)
      (body := .ite (.bin .eq (.reg 19) (.const 0))
        (.ite (.bin .lt (.reg 18) (.reg 11))
          (.seq (.assign 21 (.reg 18))
            (.seq (.assign 22 (.const 0))
              (.loop (.bin .add (.reg 18) (.const 1)) 23 (stageScanInnerBody k a))))
          (.assign 19 (.const 1)))
        .skip)
      (x := x) (α := α) (w := w) (r := rW) (budget := b5) (stepCost := outerStep)
      hinit (by simp only [Expr.cost, hbound5]; exact hb5)
      (by
        intro idx b' rg _ ⟨h10, h11, hcases⟩ hb' _
        set rgI := Function.update rg 20 idx
        have hi10 : rgI 10 = N := by simp [rgI, h10]
        have hi11 : rgI 11 = szN := by simp [rgI, h11, szN]
        have h20ge : 20 ≤ outerStep := Nat.le_add_left 20 _
        rcases hcases with ⟨h12, h19, i', hi'lt, r', hr'le, hband, h13, h14, h15, h16, h17, h12eq⟩ |
            ⟨h12, h19, h18, hprev⟩ | ⟨h12, h19, hnone⟩
        · have hcnd : evalExpr x α w rW rgI (.bin .eq (.reg 19) (.const 0)) = 0 := by
            simp [evalExpr, evalBinOp, rgI, h19]
          have hite : RunsTo
              (.ite (.bin .eq (.reg 19) (.const 0))
                (.ite (.bin .lt (.reg 18) (.reg 11))
                  (.seq (.assign 21 (.reg 18))
                    (.seq (.assign 22 (.const 0))
                      (.loop (.bin .add (.reg 18) (.const 1)) 23 (stageScanInnerBody k a))))
                  (.assign 19 (.const 1)))
                .skip)
              x α w rW rgI b' rgI outerStep :=
            (runsTo_ite_false_le
              (Nat.le_trans (Nat.le_trans (by decide : 3 + 0 ≤ 20) h20ge) hb') rfl hcnd
              (fun b6 _ => runsTo_skip x α w rW rgI b6)).weaken
              (Nat.le_refl b') (Nat.le_trans (by decide : 3 + 0 ≤ 20) h20ge) hb'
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
            set s1 := Function.update rgI 21 (stageR k a idx)
            set s2 := Function.update s1 22 0
            have hinitIn : StageInnerInv k a N idx 0 s2 := by
              refine ⟨by simp [s2, s1, hi10], by simp [s2, s1, hi11, szN], by simp [s2, s1, rgI],
                Or.inr (Or.inl ⟨by simp [s2, s1, rgI, h12], by simp [s2, s1, rgI, h19], by simp [s2],
                  Nat.zero_le _, by simp [s2, s1, hi18],
                  by simp [s2, s1, stageLevelExp], fun _ h => absurd h (Nat.not_lt_zero _)⟩)⟩
            have hbdIn : evalExpr x α w rW s2 (.bin .add (.reg 18) (.const 1)) = stageR k a idx + 1 := by
              simp [evalExpr, evalBinOp, s2, s1, hi18]
            have hmulIn : (stageR k a idx + 1) * (12 * szN + 61) ≤ szN * (12 * szN + 61) :=
              Nat.mul_le_mul_right _ hRlt
            have hstepTot : 3 + (3 + (1 + (1 + (3 + (stageR k a idx + 1) * (12 * szN + 61))))) ≤ b' := by
              dsimp [outerStep] at hb'; clear hprev hinit hbound5 hinitIn hbdIn; omega
            have hinner : ∃ rgF, RunsTo
                (.ite (.bin .eq (.reg 19) (.const 0))
                  (.ite (.bin .lt (.reg 18) (.reg 11))
                    (.seq (.assign 21 (.reg 18))
                      (.seq (.assign 22 (.const 0))
                        (.loop (.bin .add (.reg 18) (.const 1)) 23 (stageScanInnerBody k a))))
                    (.assign 19 (.const 1)))
                  .skip)
                x α w rW rgI b' rgF
                (3 + (3 + (1 + (1 + (3 + (stageR k a idx + 1) * (12 * szN + 61)))))) ∧
                StageInnerInv k a N idx (stageR k a idx + 1) rgF := by
              refine runsTo_ite_true_ex_le hstepTot rfl hcnd0 (fun b6 hb6 =>
                runsTo_ite_true_ex_le hb6 rfl hcnd1 (fun b7 hb7 =>
                  runsTo_seq_assign_ex (stageR k a idx) hb7 rfl (by simp [evalExpr, hi18]) (fun b8 hb8 =>
                    runsTo_seq_assign_ex 0 hb8 rfl rfl (fun b9 hb9 => ?_))))
              rcases runsTo_loop_inv (Inv := StageInnerInv k a N idx) (regs₀ := s2)
                (bound := .bin .add (.reg 18) (.const 1)) (idxReg := 23)
                (body := stageScanInnerBody k a) (x := x) (α := α) (w := w) (r := rW)
                (budget := b9) (stepCost := 12 * szN + 60)
                hinitIn (by simp only [Expr.cost, hbdIn]; exact hb9)
                (fun r' b'' rg'' hr' hinv'' hb'' _ =>
                  stageScanInnerBody_spec k a N idx r' ha x α w rW rg'' b''
                    (by rwa [hbdIn] at hr') hRlt hinv'' hb'') with
                ⟨rgF, hloopIn, hinvF⟩
              exact ⟨rgF, by simpa [Expr.cost, hbdIn] using hloopIn, by rwa [hbdIn] at hinvF⟩
            rcases hinner with ⟨rgF, hrunsIn, ⟨f10, f11, _, fcases⟩⟩
            have hite0 := hrunsIn.weaken (Nat.le_refl b')
              (by dsimp [outerStep]; clear hprev hinit hbound5 hinitIn hbdIn hrunsIn fcases; omega) hb'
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
            have hite0 : RunsTo
                (.ite (.bin .eq (.reg 19) (.const 0))
                  (.ite (.bin .lt (.reg 18) (.reg 11))
                    (.seq (.assign 21 (.reg 18))
                      (.seq (.assign 22 (.const 0))
                        (.loop (.bin .add (.reg 18) (.const 1)) 23 (stageScanInnerBody k a))))
                    (.assign 19 (.const 1)))
                  .skip)
                x α w rW rgI b' (Function.update rgI 19 1) outerStep :=
              (runsTo_ite_true_le
                (Nat.le_trans (Nat.le_trans (by decide : 3 + (3 + 1) ≤ 20) h20ge) hb') rfl hcnd0 (fun b6 hb6 =>
                  runsTo_ite_false_le hb6 rfl hcnd1
                    (fun b7 hb7 => runsTo_assign_val hb7 rfl rfl))).weaken
                (Nat.le_refl b') (Nat.le_trans (by decide : 3 + (3 + 1) ≤ 20) h20ge) hb'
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
          have hite : RunsTo
              (.ite (.bin .eq (.reg 19) (.const 0))
                (.ite (.bin .lt (.reg 18) (.reg 11))
                  (.seq (.assign 21 (.reg 18))
                    (.seq (.assign 22 (.const 0))
                      (.loop (.bin .add (.reg 18) (.const 1)) 23 (stageScanInnerBody k a))))
                  (.assign 19 (.const 1)))
                .skip)
              x α w rW rgI b' rgI outerStep :=
            (runsTo_ite_false_le
              (Nat.le_trans (Nat.le_trans (by decide : 3 + 0 ≤ 20) h20ge) hb') rfl hcnd
              (fun b6 _ => runsTo_skip x α w rW rgI b6)).weaken
              (Nat.le_refl b') (Nat.le_trans (by decide : 3 + 0 ≤ 20) h20ge) hb'
          exact ⟨rgI, hite, hi10, hi11, Or.inr (Or.inr ⟨by simp [rgI, h12], by simp [rgI, h19], hnone⟩)⟩) with
      ⟨regsF, hloop, hF10, hF11, hFcases⟩
    exact ⟨regsF, by simpa [Expr.cost, hbound5, rg5, rg4, rg3, rg2, rg1, evalExpr] using hloop,
      hF10, hF11, by rwa [hbound5] at hFcases⟩
  rcases hmain with ⟨regsF, hruns, hF10, hF11, hFcases⟩
  refine ⟨regsF, hruns.weaken (Nat.le_refl budget)
    (by change _ ≤ 20 + szN * (szN * (12 * szN + 61) + 21); rw [← hmulEq]
        clear hFcases hF10 hF11 hinit; omega) hb,
    hF10, hF11, ?_, ?_⟩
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
    have hNd : N ^ d + 1 ≤ (N + 1) ^ d := Nat.pow_lt_pow_left (Nat.lt_succ_self N) (by omega)
    exact Nat.le_trans (Nat.add_le_add_right hparLe 1) hNd
  have hparPow : (parentLen + 1) ^ a ≤ (N + 1) ^ (a * d) := by
    calc (parentLen + 1) ^ a ≤ ((N + 1) ^ d) ^ a := Nat.pow_le_pow_left hpar1 a
      _ = (N + 1) ^ (d * a) := by rw [← pow_mul]
      _ = (N + 1) ^ (a * d) := by rw [Nat.mul_comm]
  have hcLt : (triUnpair i).2 < szN := Nat.lt_of_le_of_lt (triUnpair_le i).2 hilt
  have hcLe : (triUnpair i).2 ≤ szN := Nat.le_of_lt hcLt
  have hpSz : Nat.size pCode ≤ szN :=
    Nat.le_trans (Nat.size_le.mpr Nat.lt_two_pow_self) (Nat.le_trans (triUnpair_le i).1 (Nat.le_of_lt hilt))
  have hpowPos : 1 ≤ (N + 1) ^ (a * d) := Nat.one_le_pow _ _ (by omega)
  have ht1 : tParent + 1 ≤ 2 * (szN + 1) * (N + 1) ^ (a * d) := by
    have h1 : ((triUnpair i).2 + 1) * (parentLen + 1) ^ a ≤ (szN + 1) * (N + 1) ^ (a * d) :=
      Nat.mul_le_mul (Nat.succ_le_succ hcLe) hparPow
    have h2 : (triUnpair i).2 + 2 ≤ (szN + 1) * (N + 1) ^ (a * d) :=
      Nat.le_trans (Nat.succ_le_succ hcLt) (Nat.le_mul_of_pos_right (szN + 1) hpowPos)
    calc tParent + 1 = ((triUnpair i).2 + 1) * (parentLen + 1) ^ a + ((triUnpair i).2 + 2) := by
          unfold tParent stageTime; rw [Nat.add_assoc]
      _ ≤ (szN + 1) * (N + 1) ^ (a * d) + (szN + 1) * (N + 1) ^ (a * d) := Nat.add_le_add h1 h2
      _ = 2 * (szN + 1) * (N + 1) ^ (a * d) := by ring
  have hsimLe : simStepBound pCode tParent ≤ 512 * (N + 1) ^ (treeTargetExp k a) + 4 := by
    unfold simStepBound
    have hmul : 4 * (Nat.size pCode + 1) * (tParent + 1) ≤
        8 * (szN + 1) ^ 2 * (N + 1) ^ (a * d) := by
      calc 4 * (Nat.size pCode + 1) * (tParent + 1)
          ≤ 4 * (szN + 1) * (2 * (szN + 1) * (N + 1) ^ (a * d)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.succ_le_succ hpSz)) ht1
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
    exact Nat.add_le_add_right (Nat.le_trans hmul h2) 4
  have hN1_le_pow : N + 1 ≤ (N + 1) ^ (treeTargetExp k a) :=
    Nat.le_self_pow (by unfold treeTargetExp; omega) (N + 1)
  have hpowT_pos : 1 ≤ (N + 1) ^ (treeTargetExp k a) := Nat.one_le_pow _ _ (by omega)
  have hscan := stageScanCost_le_linear N
  have hdiag : 110000 * (N + 1) ^ (treeTargetExp k a) + 10 * d + 10 * a ≤ diagTime k a N := by
    unfold diagTime diagConst
    have h1 : 110000 * (N + 1) ^ (treeTargetExp k a) ≤
        (110000 + 10 * treeJump k a + 10 * a) * (N + 1) ^ (treeTargetExp k a) :=
      Nat.mul_le_mul_right _ (by omega)
    clear tParent parentLen j hbandLo hbandHi hjLt hN_eq hparLe hpar1 hparPow ht1 hsimLe; omega
  have htLe : tParent ≤ 512 * (N + 1) ^ (treeTargetExp k a) + 4 := by
    have : tParent ≤ simStepBound pCode tParent := by
      unfold simStepBound
      have h2 : 4 * 1 * (tParent + 1) ≤ 4 * (Nat.size pCode + 1) * (tParent + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (by omega))
      have h1 : tParent ≤ 4 * 1 * (tParent + 1) :=
        Nat.le_trans (Nat.le_succ tParent) (Nat.le_mul_of_pos_left (tParent + 1) (by decide))
      exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_add_right _ 4))
    exact Nat.le_trans this hsimLe
  clear hbandLo hbandHi hjLt hN_eq hparLe hpar1 hparPow ht1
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
  have hscan_le : stageScanCost N + (3 + (3 + 1)) ≤ T := by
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
  rcases stageScanStmt_spec k a ha x α w rW (fun _ => 0) T (Nat.le_trans (Nat.le_add_right _ _) hscan_le) with
    ⟨rg1, hscan, _, _, _, hfound0⟩
  have hf0 : rg1 12 = 0 := hfound0 hnone
  have hc1 : evalExpr x α w rW rg1 (.bin .eq (.reg 12) (.const 1)) = 0 := by simp [evalExpr, evalBinOp, hf0]
  have hc2 : evalExpr x α w rW rg1 (.bin .eq (.reg 12) (.const 2)) = 0 := by simp [evalExpr, evalBinOp, hf0]
  have hmain : ∃ rgF, RunsTo (diagProg S k a).body x α w rW (fun _ => 0) T rgF
      (stageScanCost N + (3 + (3 + 1))) ∧ rgF 4 = 1 := by
    unfold diagProg; dsimp only
    exact runsTo_seq_ex_le hscan_le hscan (fun b hb =>
      runsTo_ite_false_ex_le hb rfl hc1 (fun b1 hb1 =>
        runsTo_ite_false_ex_le hb1 rfl hc2 (fun b2 hb2 =>
          ⟨Function.update rg1 4 1, runsTo_assign_val hb2 rfl rfl, by simp⟩)))
  rcases hmain with ⟨rgF, hruns, h4⟩
  rw [evalProg_of_runsTo hruns]; simp [diagProg, h4, decodeTri]

/-- First half of `diagSimBranch`: unpacks `(pCode, c)`, computes `L_0 = K^{R_i}`, `j`, `aCode`,
and `S(i, r + 1) = B ^ d`. -/
private theorem diagSimStep1_spec (k a i r N : Nat) (x α w rW : Word) (rg1 : Nat → Nat) (b0 : Nat)
    (h10 : rg1 10 = N) (h13 : rg1 13 = i) (h14 : rg1 14 = stageR k a i)
    (h16 : rg1 16 = stageLevelBase k a i r)
    (hb : (15 * (i + 1) + 20) + (5 * stageR k a i + 2) + (5 * treeJump k a + 2) + 9 ≤ b0) :
    let off := N - stageLevelBase k a i r
    ∃ s6, RunsTo (diagSimStep1 k a) x α w rW rg1 b0 s6
      ((15 * (i + 1) + 20) + (5 * stageR k a i + 2) + (5 * treeJump k a + 2) + 9) ∧
      s6 0 = stageProgCode i ∧ s6 1 = (triUnpair i).2 ∧ s6 2 = stageLevelBase k a i 0 ∧
      s6 24 = stageLevelBase k a i (r + 1) ∧ s6 28 = off / advBase k ∧ s6 29 = off % advBase k := by
  intro off
  set c1 := 15 * (i + 1) + 20
  set c2 := 5 * stageR k a i + 2
  set c6 := 5 * treeJump k a + 2
  have htot : c1 + (c2 + (3 + (3 + (3 + c6)))) ≤ b0 := by dsimp [c1, c2, c6] at *; omega
  have hmain : ∃ s6, RunsTo (diagSimStep1 k a) x α w rW rg1 b0 s6
      (c1 + (c2 + (3 + (3 + (3 + c6))))) ∧
      s6 0 = stageProgCode i ∧ s6 1 = (triUnpair i).2 ∧ s6 2 = stageLevelBase k a i 0 ∧
      s6 24 = stageLevelBase k a i (r + 1) ∧ s6 28 = off / advBase k ∧ s6 29 = off % advBase k := by
    unfold diagSimStep1
    rcases triUnpairStmt_spec 13 0 1 28 26 (by decide) x α w rW rg1 b0
      (by rw [h13]; exact Nat.le_trans (Nat.le_add_right _ _) htot) with ⟨s1, h1, hs1_0, hs1_1, hfr1⟩
    have hs1_10 : s1 10 = N := by rw [hfr1 10 (by decide) (by decide) (by decide) (by decide), h10]
    have hs1_14 : s1 14 = stageR k a i := by rw [hfr1 14 (by decide) (by decide) (by decide) (by decide), h14]
    have hs1_16 : s1 16 = stageLevelBase k a i r := by
      rw [hfr1 16 (by decide) (by decide) (by decide) (by decide), h16]
    refine runsTo_seq_ex_le htot (by simpa [h13] using h1) (fun b1 hb1 => ?_)
    rcases powRegStmt_spec (advBase k) 14 2 26 (by decide) (by decide) (by decide)
      x α w rW s1 b1 (by rw [hs1_14]; exact Nat.le_trans (Nat.le_add_right _ _) hb1) with
      ⟨s2, h2, hs2_2, hfr2⟩
    have hs2_2' : s2 2 = stageLevelBase k a i 0 := by rw [hs2_2, hs1_14]; simp [stageLevelBase, stageLevelExp]
    have hs2_0 : s2 0 = stageProgCode i := by rw [hfr2 0 (by decide) (by decide), hs1_0, h13]; rfl
    have hs2_1 : s2 1 = (triUnpair i).2 := by rw [hfr2 1 (by decide) (by decide), hs1_1, h13]
    have hs2_10 : s2 10 = N := by rw [hfr2 10 (by decide) (by decide), hs1_10]
    have hs2_16 : s2 16 = stageLevelBase k a i r := by rw [hfr2 16 (by decide) (by decide), hs1_16]
    set s3 := Function.update s2 3 off
    set s4 := Function.update s3 28 (off / advBase k)
    set s5 := Function.update s4 29 (off % advBase k)
    refine runsTo_seq_ex_le hb1 (by simpa [hs1_14] using h2) (fun b2 hb2 =>
      runsTo_seq_assign_ex off hb2 rfl (by simp [evalExpr, evalBinOp, hs2_10, hs2_16, off]) (fun b3 hb3 =>
        runsTo_seq_assign_ex (off / advBase k) hb3 rfl (by simp [evalExpr, evalBinOp]) (fun b4 hb4 =>
          runsTo_seq_assign_ex (off % advBase k) hb4 rfl (by simp [evalExpr, evalBinOp]) (fun b5 hb5 => ?_))))
    rcases powConstStmt_spec (treeJump k a) 16 24 26 (by decide) (by decide) (by decide)
      x α w rW s5 b5 hb5 with ⟨s6, h6, hs6_24, hfr6⟩
    exact ⟨s6, h6,
      by rw [hfr6 0 (by decide) (by decide)]; simp [s5, s4, s3, hs2_0],
      by rw [hfr6 1 (by decide) (by decide)]; simp [s5, s4, s3, hs2_1],
      by rw [hfr6 2 (by decide) (by decide)]; simp [s5, s4, s3, hs2_2'],
      by rw [hs6_24]; simp [s5, s4, s3, hs2_16, stageLevelBase_succ],
      by rw [hfr6 28 (by decide) (by decide)]; simp [s5, s4],
      by rw [hfr6 29 (by decide) (by decide)]; simp [s5]⟩
  rcases hmain with ⟨s6, hruns, hres⟩
  rw [show c1 + (c2 + (3 + (3 + (3 + c6)))) = c1 + c2 + c6 + 9 by omega] at hruns
  exact ⟨s6, hruns, hres⟩

/-- Second half of `diagSimBranch`: computes `parentLen`, `tParent`, reads `bitsVal (x.take L_0)`,
and universally simulates `decodeProg (stageProgCode i)`. -/
private theorem diagSimStep2_spec (k a i r : Nat) (x α w rW : Word) (s6 : Nat → Nat) (c6 : Nat)
    (hL0 : stageLevelBase k a i 0 ≤ x.length)
    (hs0 : s6 0 = stageProgCode i) (hs1 : s6 1 = (triUnpair i).2)
    (hs2 : s6 2 = stageLevelBase k a i 0) (hs24 : s6 24 = stageLevelBase k a i (r + 1))
    (j aCode : Nat) (hs28 : s6 28 = j) (hs29 : s6 29 = aCode)
    (hb : (5 * a + 2) + (15 * stageLevelBase k a i 0 + 2) +
      simStepBound (stageProgCode i) (stageTime a i (stageLevelBase k a i (r + 1) + j)) + 32 ≤ c6) :
    let parentLen := stageLevelBase k a i (r + 1) + j
    let tParent := stageTime a i parentLen
    ∃ sF, RunsTo (diagSimStep2 k a) x α w rW s6 c6 sF
      ((5 * a + 2) + (15 * stageLevelBase k a i 0 + 2) + simStepBound (stageProgCode i) tParent + 32) ∧
      decodeTri (sF 4) = evalProg (decodeProg (stageProgCode i))
        (bitsOf parentLen (bitsVal (x.take (stageLevelBase k a i 0))))
        (bitsOf k aCode) (w.take tParent) (rW.take tParent) tParent := by
  intro parentLen tParent
  set cA := 5 * a + 2
  set cS := 15 * stageLevelBase k a i 0 + 2
  set cSim := simStepBound (stageProgCode i) tParent + 12
  have htot : 3 + (3 + (cA + (9 + (1 + (cS + cSim))))) ≤ c6 := by
    dsimp [cA, cS, cSim, tParent, parentLen] at *; omega
  set s7 := Function.update s6 25 parentLen
  set s8 := Function.update s7 24 (parentLen + 1)
  have hmain : ∃ sF, RunsTo (diagSimStep2 k a) x α w rW s6 c6 sF
      (3 + (3 + (cA + (9 + (1 + (cS + cSim)))))) ∧
      decodeTri (sF 4) = evalProg (decodeProg (stageProgCode i))
        (bitsOf parentLen (bitsVal (x.take (stageLevelBase k a i 0))))
        (bitsOf k aCode) (w.take tParent) (rW.take tParent) tParent := by
    unfold diagSimStep2
    refine runsTo_seq_assign_ex parentLen htot rfl (by simp [evalExpr, evalBinOp, hs24, hs28, parentLen]) (fun b7 hb7 =>
      runsTo_seq_assign_ex (parentLen + 1) hb7 rfl (by simp [evalExpr, evalBinOp]) (fun b8 hb8 => ?_))
    rcases powConstStmt_spec a 24 27 26 (by decide) (by decide) (by decide)
      x α w rW s8 b8 (Nat.le_trans (Nat.le_add_right _ _) hb8) with ⟨s9, h9, hs9_27, hfr9⟩
    have hs9_27' : s9 27 = (parentLen + 1) ^ a := by rw [hs9_27]; simp [s8]
    have hs9_1 : s9 1 = (triUnpair i).2 := by rw [hfr9 1 (by decide) (by decide)]; simp [s8, s7, hs1]
    have hs9_0 : s9 0 = stageProgCode i := by rw [hfr9 0 (by decide) (by decide)]; simp [s8, s7, hs0]
    have hs9_2 : s9 2 = stageLevelBase k a i 0 := by rw [hfr9 2 (by decide) (by decide)]; simp [s8, s7, hs2]
    have hs9_25 : s9 25 = parentLen := by rw [hfr9 25 (by decide) (by decide)]; simp [s8, s7]
    have hs9_29 : s9 29 = aCode := by rw [hfr9 29 (by decide) (by decide)]; simp [s8, s7, hs29]
    set s10 := Function.update s9 27 tParent
    set s11 := Function.update s10 28 0
    have hs11_2 : s11 2 = stageLevelBase k a i 0 := by simp [s11, s10, hs9_2]
    refine runsTo_seq_ex_le hb8 h9 (fun b9 hb9 =>
      runsTo_seq_assign_ex tParent hb9 rfl (by simp [evalExpr, evalBinOp, hs9_27', hs9_1, tParent, stageTime])
        (fun b10 hb10 => runsTo_seq_assign_ex 0 hb10 rfl rfl (fun b11 hb11 => ?_)))
    rcases bitsValSliceStmt_spec 28 2 24 26 (by decide) x α w rW s11 b11
      (by rw [hs11_2]; simpa [s11] using hL0)
      (by rw [hs11_2]; exact Nat.le_trans (Nat.le_add_right _ _) hb11) with
      ⟨s12, h12, hs12_24, hfr12⟩
    have hs12_24' : s12 24 = bitsVal (x.take (stageLevelBase k a i 0)) := by
      rw [hs12_24, hs11_2]; simp [s11]
    have hs12_0 : s12 0 = stageProgCode i := by rw [hfr12 0 (by decide) (by decide)]; simp [s11, s10, hs9_0]
    have hs12_25 : s12 25 = parentLen := by rw [hfr12 25 (by decide) (by decide)]; simp [s11, s10, hs9_25]
    have hs12_27 : s12 27 = tParent := by rw [hfr12 27 (by decide) (by decide)]; simp [s11, s10]
    have hs12_29 : s12 29 = aCode := by rw [hfr12 29 (by decide) (by decide)]; simp [s11, s10, hs9_29]
    refine runsTo_seq_ex_le hb11 (by simpa [hs11_2] using h12) (fun b12 hb12 => ?_)
    have hsim := runsTo_sim (.reg 0) (.bitsNat (.reg 25) (.reg 24))
      (.bitsNat (.const k) (.reg 29)) (.sliceW (.reg 27)) (.sliceR (.reg 27)) (.reg 27) 4
      x α w rW s12 b12
      (by simpa [Expr.cost, TapeSpec.cost, evalExpr, hs12_0, hs12_27, cSim,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hb12)
    exact ⟨_, by simpa [Expr.cost, TapeSpec.cost, evalExpr, hs12_0, hs12_27, cSim,
      Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hsim,
      by simp [evalExpr, evalTape, hs12_25, hs12_24', hs12_29, hs12_27, runUniv]⟩
  rcases hmain with ⟨sF, hruns, hres⟩
  have hleCost : 3 + (3 + (cA + (9 + (1 + (cS + cSim))))) ≤ cA + cS + simStepBound (stageProgCode i) tParent + 32 := by
    dsimp [cSim]; omega
  exact ⟨sF, hruns.weaken (Nat.le_refl c6) hleCost hb, hres⟩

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
  set cS1 := (15 * (i + 1) + 20) + (5 * stageR k a i + 2) + (5 * treeJump k a + 2) + 9
  set cS2 := (5 * a + 2) + (15 * stageLevelBase k a i 0 + 2) + simStepBound (stageProgCode i) tParent + 32
  have htotSim : stageScanCost N + (3 + (2 + (cS1 + cS2))) ≤ T := by
    dsimp [cS1, cS2]; clear hband; omega
  rcases stageScanStmt_spec k a ha x α w rW (fun _ => 0) T (by change stageScanCost N ≤ T; omega) with
    ⟨rg1, hscan, h10, _, hfound, _⟩
  rcases hfound i r hband with ⟨h12, h13, h14, _, h16, _⟩
  have h12_1 : rg1 12 = 1 := by simp [h12, Nat.ne_of_lt hrLt]
  have hc1 : evalExpr x α w rW rg1 (.bin .eq (.reg 12) (.const 1)) ≠ 0 := by simp [evalExpr, evalBinOp, h12_1]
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
    have hcA : evalExpr x α w rW rg1 (.bitA (.const 0)) ≠ 0 := by simp [evalExpr, hα0]
    have hmain : ∃ rgF, RunsTo (diagProg S k a).body x α w rW (fun _ => 0) T rgF
        (stageScanCost N + (3 + (2 + (cS1 + cS2)))) ∧
        decodeTri (rgF 4) = evalProg (decodeProg (stageProgCode i))
          (bitsOf parentLen (bitsVal (x.take (stageLevelBase k a i 0))))
          (bitsOf k aCode) (w.take tParent) (rW.take tParent) tParent := by
      unfold diagProg; dsimp only
      refine runsTo_seq_ex_le htotSim hscan (fun b hb =>
        runsTo_ite_true_ex_le hb rfl hc1 (fun b1 hb1 => ?_))
      unfold diagSimBranch
      refine runsTo_ite_true_ex_le hb1 rfl hcA (fun b2 hb2 => ?_)
      rcases diagSimStep1_spec k a i r N x α w rW rg1 b2 h10 h13 h14 h16
        (Nat.le_trans (Nat.le_add_right _ _) hb2) with ⟨s6, hstep1, hs0, hs1, hs2, hs24, hs28, hs29⟩
      exact runsTo_seq_ex_le hb2 hstep1 (fun b3 hb3 =>
        diagSimStep2_spec k a i r x α w rW s6 b3 hL0_le hs0 hs1 hs2 hs24 j aCode hs28 hs29 hb3)
    rcases hmain with ⟨rgF, hruns, hdec⟩
    rw [evalProg_of_runsTo hruns]; exact hdec
  · simp only [hα0]
    have hαF : (α[0]?).getD false = false := by cases h : (α[0]?).getD false <;> simp_all
    have hcA : evalExpr x α w rW rg1 (.bitA (.const 0)) = 0 := by simp [evalExpr, hαF]
    have htotF : stageScanCost N + (3 + (2 + 1)) ≤ T := by clear hband hL0_le; omega
    have hmain : ∃ rgF, RunsTo (diagProg S k a).body x α w rW (fun _ => 0) T rgF
        (stageScanCost N + (3 + (2 + 1))) ∧ rgF 4 = 1 := by
      unfold diagProg; dsimp only
      refine runsTo_seq_ex_le htotF hscan (fun b hb =>
        runsTo_ite_true_ex_le hb rfl hc1 (fun b1 hb1 => ?_))
      unfold diagSimBranch
      exact runsTo_ite_false_ex_le hb1 rfl hcA (fun b2 hb2 =>
        ⟨Function.update rg1 4 1, runsTo_assign_val hb2 rfl rfl, by simp⟩)
    rcases hmain with ⟨rgF, hruns, h4⟩
    rw [evalProg_of_runsTo hruns]; simp [diagProg, h4, decodeTri]

section DiagFlipEval
open Classical

/-- First half of `diagFlipBranch`: unpacks `(pCode, c)`, computes `L_0 = K^{R_i}`, and reads
`bitsVal ((x.drop k).take (L_0 - k))`. -/
private theorem diagFlipStep1_spec (k a i : Nat) (x α w rW : Word) (rg1 : Nat → Nat) (b0 : Nat)
    (h13 : rg1 13 = i) (h14 : rg1 14 = stageR k a i)
    (hkL : k < stageLevelBase k a i 0) (hL0x : stageLevelBase k a i 0 ≤ x.length)
    (hb : (15 * (i + 1) + 20) + (5 * stageR k a i + 2) +
      (15 * (stageLevelBase k a i 0 - k) + 2) + 4 ≤ b0) :
    let L0 := stageLevelBase k a i 0
    ∃ s5, RunsTo (diagFlipStep1 k) x α w rW rg1 b0 s5
      ((15 * (i + 1) + 20) + (5 * stageR k a i + 2) + (15 * (L0 - k) + 2) + 4) ∧
      s5 0 = stageProgCode i ∧ s5 27 = (triUnpair i).2 ∧ s5 28 = L0 ∧
      s5 29 = bitsVal ((x.drop k).take (L0 - k)) := by
  intro L0
  set c1 := 15 * (i + 1) + 20
  set c2 := 5 * stageR k a i + 2
  set c5 := 15 * (L0 - k) + 2
  have htot : c1 + (c2 + (1 + (3 + c5))) ≤ b0 := by dsimp [c1, c2, c5] at *; omega
  have hmain : ∃ s5, RunsTo (diagFlipStep1 k) x α w rW rg1 b0 s5
      (c1 + (c2 + (1 + (3 + c5)))) ∧
      s5 0 = stageProgCode i ∧ s5 27 = (triUnpair i).2 ∧ s5 28 = L0 ∧
      s5 29 = bitsVal ((x.drop k).take (L0 - k)) := by
    unfold diagFlipStep1
    rcases triUnpairStmt_spec 13 0 27 28 26 (by decide) x α w rW rg1 b0
      (by rw [h13]; exact Nat.le_trans (Nat.le_add_right _ _) htot) with ⟨s1, h1, hs1_0, hs1_27, hfr1⟩
    have hs1_14 : s1 14 = stageR k a i := by rw [hfr1 14 (by decide) (by decide) (by decide) (by decide), h14]
    refine runsTo_seq_ex_le htot (by simpa [h13] using h1) (fun b1 hb1 => ?_)
    rcases powRegStmt_spec (advBase k) 14 28 26 (by decide) (by decide) (by decide)
      x α w rW s1 b1 (by rw [hs1_14]; exact Nat.le_trans (Nat.le_add_right _ _) hb1) with
      ⟨s2, h2, hs2_28, hfr2⟩
    have hs2_28' : s2 28 = L0 := by rw [hs2_28, hs1_14]; simp [L0, stageLevelBase, stageLevelExp]
    have hs2_0 : s2 0 = stageProgCode i := by rw [hfr2 0 (by decide) (by decide), hs1_0, h13]; rfl
    have hs2_27 : s2 27 = (triUnpair i).2 := by rw [hfr2 27 (by decide) (by decide), hs1_27, h13]
    set s3 := Function.update s2 24 k
    set s4 := Function.update s3 25 (L0 - k)
    refine runsTo_seq_ex_le hb1 (by simpa [hs1_14] using h2) (fun b2 hb2 =>
      runsTo_seq_assign_ex k hb2 rfl rfl (fun b3 hb3 =>
        runsTo_seq_assign_ex (L0 - k) hb3 rfl (by simp [evalExpr, evalBinOp, hs2_28']) (fun b4 hb4 => ?_)))
    rcases bitsValSliceStmt_spec 24 25 29 26 (by decide) x α w rW s4 b4
      (by simp [s4, s3]; omega) (by simp [s4]; exact hb4) with ⟨s5, h5, hs5_29, hfr5⟩
    exact ⟨s5, by simpa [s4] using h5,
      by rw [hfr5 0 (by decide) (by decide)]; simp [s4, s3, hs2_0],
      by rw [hfr5 27 (by decide) (by decide)]; simp [s4, s3, hs2_27],
      by rw [hfr5 28 (by decide) (by decide)]; simp [s4, s3, hs2_28'],
      by simpa [s4, s3] using hs5_29⟩
  rcases hmain with ⟨s5, hruns, hres⟩
  rw [show c1 + (c2 + (1 + (3 + c5))) = c1 + c2 + c5 + 4 by omega] at hruns
  exact ⟨s5, hruns, hres⟩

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
        bitsVal ((x.drop k).take (stageLevelBase k a i 0 - k)) % stageLevelBase k a i 0)) + 18 ≤ c5) :
    let L0 := stageLevelBase k a i 0
    let n0 := L0 + bitsVal ((x.drop k).take (L0 - k)) % L0
    let t0 := stageTime a i n0
    ∃ s11, RunsTo (diagFlipStep2 S k a) x α w rW s5 c5 s11
      ((5 * a + 2) + bruteBudget (stageProgCode i) n0 t0 + 18) ∧
      decodeTri (s11 bruteOutReg) =
        some (if S.PromiseAt (decodeProg (stageProgCode i)) n0 (x.take k) t0
              then !(S.semanticVal (decodeProg (stageProgCode i)) (x.take n0) (x.take k) t0)
              else false) := by
  intro L0 n0 t0
  set cA := 5 * a + 2
  set cB := bruteBudget (stageProgCode i) n0 t0
  have htot : 5 + (1 + (3 + (cA + (9 + cB)))) ≤ c5 := by dsimp [cA, cB] at *; omega
  set s6 := Function.update s5 1 n0
  set s7 := Function.update s6 2 k
  set s8 := Function.update s7 24 (n0 + 1)
  have hmain : ∃ s11, RunsTo (diagFlipStep2 S k a) x α w rW s5 c5 s11
      (5 + (1 + (3 + (cA + (9 + cB))))) ∧
      decodeTri (s11 bruteOutReg) =
        some (if S.PromiseAt (decodeProg (stageProgCode i)) n0 (x.take k) t0
              then !(S.semanticVal (decodeProg (stageProgCode i)) (x.take n0) (x.take k) t0)
              else false) := by
    unfold diagFlipStep2
    refine runsTo_seq_assign_ex n0 htot rfl (by simp [evalExpr, evalBinOp, hs28, hs29, n0, L0]) (fun b6 hb6 =>
      runsTo_seq_assign_ex k hb6 rfl rfl (fun b7 hb7 =>
        runsTo_seq_assign_ex (n0 + 1) hb7 rfl (by simp [evalExpr, evalBinOp]) (fun b8 hb8 => ?_)))
    rcases powConstStmt_spec a 24 3 26 (by decide) (by decide) (by decide)
      x α w rW s8 b8 (Nat.le_trans (Nat.le_add_right _ _) hb8) with ⟨s9, h9, hs9_3, hfr9⟩
    have hs9_3' : s9 3 = (n0 + 1) ^ a := by rw [hs9_3]; simp [s8]
    have hs9_0 : s9 0 = stageProgCode i := by rw [hfr9 0 (by decide) (by decide)]; simp [s8, s7, s6, hs0]
    have hs9_1 : s9 1 = n0 := by rw [hfr9 1 (by decide) (by decide)]; simp [s8, s7, s6]
    have hs9_2 : s9 2 = k := by rw [hfr9 2 (by decide) (by decide)]; simp [s8, s7]
    have hs9_27 : s9 27 = (triUnpair i).2 := by rw [hfr9 27 (by decide) (by decide)]; simp [s8, s7, s6, hs27]
    set s10 := Function.update s9 3 t0
    exact runsTo_seq_ex_le hb8 h9 (fun b9 hb9 =>
      runsTo_seq_assign_ex t0 hb9 rfl (by simp [evalExpr, evalBinOp, hs9_27, hs9_3', t0, stageTime])
        (fun b10 hb10 => S.bruteStmt_spec (stageProgCode i) n0 k t0 x α w rW s10 b10
          (by simp [s10, hs9_0]) (by simp [s10, hs9_1]) (by simp [s10, hs9_2]) (by simp [s10])
          hn0x hb10))
  rcases hmain with ⟨s11, hruns, hres⟩
  rw [show 5 + (1 + (3 + (cA + (9 + cB)))) = cA + cB + 18 by omega] at hruns
  exact ⟨s11, hruns, hres⟩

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
  have hL0sub : L0 - k ≤ L0 := Nat.sub_le L0 k
  set cF1 := (15 * (i + 1) + 20) + (5 * stageR k a i + 2) + (15 * (L0 - k) + 2) + 4
  set cF2 := (5 * a + 2) + bruteBudget (stageProgCode i) n0 t0 + 18
  have htotFlip : stageScanCost N + (3 + (3 + (cF1 + cF2))) ≤ T := by
    have hlin : stageScanCost N + (3 + (3 + (cF1 + cF2))) ≤ 103000 * (N + 1) + 5 * a := by
      dsimp [cF1, cF2]; clear hband hRlow hL0_ge hk_lt_L0 hu0_lt hn0_lt; omega
    have hlinPow : 103000 * (N + 1) ≤ 103000 * (N + 1) ^ (treeTargetExp k a) :=
      Nat.mul_le_mul_left 103000 hN1_le_pow
    have h2 : 103000 * (N + 1) ^ (treeTargetExp k a) ≤
        (110000 + 10 * treeJump k a + 10 * a) * (N + 1) ^ (treeTargetExp k a) :=
      Nat.mul_le_mul_right _ (by omega)
    have hpow1 : 1 ≤ (N + 1) ^ (treeTargetExp k a) := Nat.one_le_pow _ _ (by omega)
    unfold T diagTime diagConst; clear hband hRlow hL0_ge hk_lt_L0 hu0_lt hn0_lt hL0sub h3L0_le; omega
  rcases stageScanStmt_spec k a ha x α w rW (fun _ => 0) T (by change stageScanCost N ≤ T; omega) with
    ⟨rg1, hscanRuns, _, _, hfound, _⟩
  rcases hfound i (stageR k a i) hband with ⟨h12, h13, h14, _, _, _⟩
  have h12_2 : rg1 12 = 2 := by simp [h12]
  have hc1 : evalExpr x α w rW rg1 (.bin .eq (.reg 12) (.const 1)) = 0 := by simp [evalExpr, evalBinOp, h12_2]
  have hc2 : evalExpr x α w rW rg1 (.bin .eq (.reg 12) (.const 2)) ≠ 0 := by simp [evalExpr, evalBinOp, h12_2]
  have hL0x : stageLevelBase k a i 0 ≤ x.length := by change L0 ≤ N; omega
  have hn0x : L0 + bitsVal ((x.drop k).take (L0 - k)) % L0 + k ≤ x.length := by change n0 + k ≤ N; omega
  have hmain : ∃ rgF, RunsTo (diagProg S k a).body x α w rW (fun _ => 0) T rgF
      (stageScanCost N + (3 + (3 + (cF1 + cF2)))) ∧
      decodeTri (rgF 4) =
        some (if S.PromiseAt (decodeProg (stageProgCode i)) n0 (x.take k) t0
              then !(S.semanticVal (decodeProg (stageProgCode i)) (x.take n0) (x.take k) t0)
              else false) := by
    unfold diagProg; dsimp only
    refine runsTo_seq_ex_le htotFlip hscanRuns (fun b hb =>
      runsTo_ite_false_ex_le hb rfl hc1 (fun b1 hb1 =>
        runsTo_ite_true_ex_le hb1 rfl hc2 (fun b2 hb2 => ?_)))
    unfold diagFlipBranch
    rcases diagFlipStep1_spec k a i x α w rW rg1 b2 h13 h14 hk_lt_L0 hL0x
      (Nat.le_trans (Nat.le_add_right _ _) hb2) with ⟨s5, hstep1, hs0, hs27, hs28, hs29⟩
    exact runsTo_seq_ex_le hb2 hstep1 (fun b3 hb3 =>
      diagFlipStep2_spec S k a i x α w rW s5 b3 hs0 hs27 hs28 hs29 hn0x hb3)
  rcases hmain with ⟨rgF, hruns, hdec⟩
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
  have htake : (w0 ++ List.replicate (n1 - n0) false).take L0 = w0.take L0 :=
    List.take_append_of_le_length (by omega)
  have hw0_split : w0 = w0.take L0 ++ List.replicate (n0 - L0) false := by
    conv_lhs => rw [← List.take_append_drop L0 w0, hzeros]
  have hlenTake : (w0.take L0).length = L0 := by simp [hn0, hL0]
  have hbo : bitsOf n2 (bitsVal (w0.take L0)) = w0.take L0 ++ List.replicate (n2 - L0) false := by
    have h0 := bitsOf_bitsVal_add (w0.take L0) (n2 - L0)
    rwa [hlenTake, Nat.add_sub_cancel' (Nat.le_trans hL0 hn2)] at h0
  rw [htake, hbo]
  conv_rhs => rw [hw0_split]
  rw [List.append_assoc, ← List.replicate_add, Nat.add_comm (n0 - L0), Nat.sub_add_sub_cancel hn2 hL0]

/-- Elementary exponential bound: `L0 < 2 ^ (L0 - k)` whenever `2 ^ (k + 4) ≤ L0`. -/
private theorem lt_two_pow_sub_of_pow_add_four {k L0 : Nat} (hL0 : 2 ^ (k + 4) ≤ L0) :
    L0 < 2 ^ (L0 - k) := by
  have h2m : ∀ j : Nat, 2 * (j + 4) ≤ 2 ^ (j + 4) := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
        rw [Nat.add_right_comm j 1 4, pow_succ']
        omega
  have hk_le : 2 * k + 16 ≤ L0 := by
    have h1 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ^ (k + 4) = 16 * 2 ^ k := by rw [pow_add]; ring
    omega
  set j := L0 - k - 4
  have hEq : L0 - k = j + 4 := by dsimp [j]; clear h2m hL0; omega
  have hlt : L0 < 2 * (j + 4) := by
    have hsub : L0 - k + k = L0 := Nat.sub_add_cancel (by omega)
    rw [← hEq]; omega
  rw [hEq]
  exact Nat.lt_of_lt_of_le hlt (h2m j)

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
