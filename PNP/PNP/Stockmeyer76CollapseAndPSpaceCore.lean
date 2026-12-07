/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Stockmeyer76ThreeWayPHCore

/-!
# Stockmeyer (1976) Upward Collapse Theorems, Alternating Quantifiers, and `PH ⊆ PSPACE`

This module formalizes the core structural collapse theorems, the alternating bounded-quantifier
characterization, and the `PH ⊆ PSPACE` / `PH = PSPACE → PH` collapse theorems of Larry J.
Stockmeyer, *"The polynomial-time hierarchy"*, *Theoretical Computer Science* **3**(1):1–22
(October 1976), `doi:10.1016/0304-3975(76)90061-x`, Sections 3–4 (Theorems 3.2, 4.1, and
Corollaries 3.3–3.4).

## Architecture

1. **Polynomial-Time Function Combinator Library (Section 1):**
   - Reusable `PolyTimeFn` closure theorems for every primitive operation (`notB`, `andB`, `orB`,
     `isNil`, `head`, `tail`, `escape`, `append`, `eqWord`, `lenLe`, `ite`, `polyUnary`, and
     bounded-width iteration `polyTimeFn_iter_bounded`), plus unary-indexed list access `nthEntry`.
2. **Alternating Bounded-Quantifier Characterization — Stockmeyer Theorem 4.1 (Section 2):**
   - Inductive `k`-alternating polynomial-length bounded quantifier classes `BoundedQuant k ex L`
     over `InP` base predicates.
   - Exact complement duality (`boundedQuant_comp`), closure under `≤_m^p`, `∩`, `∪`, level
     monotonicity, and adjacent quantifier contraction (`boundedQuant_exists_merge`,
     `boundedQuant_forall_merge`).
   - Concrete oracle-free capped transcript-replay interpreter `replayCap` (`replayCap_complete`,
     `replayCap_sound`, `polyTimeFn_replayCap`), proving **Flagship Theorem 3**:
     `InSigmaP k L ↔ BoundedQuant k true L` (`stockmeyer76_theorem_4_1_sigma`) and
     `InPiP k L ↔ BoundedQuant k false L` (`stockmeyer76_theorem_4_1_pi`) for all `k : Nat`.
3. **All Four Stockmeyer Upward Collapse Criteria — Theorem 3.2 (Section 3):**
   - **Flagship Theorem 1 (`stockmeyer76_theorem_3_2_collapses`):**
     1. `k ≥ 1 → (Σ_k^P = Π_k^P) → ∀ j ≥ k, Σ_j^P = Π_j^P = Δ_{j+1}^P = Σ_k^P ∧ PH = Σ_k^P`,
     2. `(Σ_k^P = Σ_{k+1}^P) → ∀ j ≥ k, Σ_j^P = Π_j^P = Δ_{j+1}^P = Σ_k^P ∧ PH = Σ_k^P`,
     3. `(Δ_{k+1}^P = Σ_{k+1}^P) → (Σ_{k+1}^P = Π_{k+1}^P) ∧ PH = Δ_{k+1}^P`,
     4. `(P = NP → PH = P)` and `(NP = co-NP → PH = NP)`.
4. **Polynomial Space (`PH ⊆ PSPACE`) and Finite-Collapse Criterion for `PH = PSPACE` (Section 4):**
   - Concrete explicit-stack recursive oracle simulation (`QuantSpec`, `ph_recursive_stack_space_bound`)
     bounding recursion depth `= k` and peak tape width by `quantPeakTapeBound`.
   - Concrete polynomial-space deterministic model `InPSPACE` (non-vacuous via diagonalization
     `exists_lang_not_inPSPACE`), proving **`PH ⊆ PSPACE`** (`ph_subset_inPSPACE`), Stockmeyer's
     general `PH`-completeness collapse theorem (`ph_complete_implies_collapse`), and the
     **`PH = PSPACE` collapse criterion** (`ph_eq_pspace_of_complete_implies_collapse`).
-/

set_option autoImplicit false

namespace PNP.Stockmeyer76CollapseAndPSpaceCore

open PNP.Stockmeyer76ThreeWayPHCore

/-! ## Section 1: Polynomial-Time Function Combinator Library -/

/-- Extensional transport for `PolyTimeFn`. -/
theorem polyTimeFn_of_eq {f g : Word → Word} (hf : PolyTimeFn f) (heq : ∀ x, f x = g x) :
    PolyTimeFn g := by
  obtain ⟨p, T, hfree, hT, hv⟩ := hf
  exact ⟨p, T, hfree, hT, fun x => (hv x).trans (heq x)⟩

/-- Every `PolyTimeFn` induces an `InP` language via `wordToBool`. -/
theorem inP_of_polyTimeFn {f : Word → Word} (hf : PolyTimeFn f) :
    InP (fun x => wordToBool (f x)) := by
  obtain ⟨p, T, hfree, hT, hv⟩ := hf
  exact ⟨p, T, hfree, hT, fun x => by rw [hv x]⟩

/-- Every singleton-Boolean `PolyTimeFn` `fun x => [L x]` witnesses `InP L`. -/
theorem inP_of_polyTimeFn_bool {L : Lang} (hf : PolyTimeFn (fun x => [L x])) : InP L := by
  obtain ⟨p, T, hfree, hT, hv⟩ := hf
  exact ⟨p, T, hfree, hT, fun x => by simp [hv x]⟩

/-- Every `InP` language has a singleton-word `PolyTimeFn` indicator `fun x => [L x]`. -/
theorem polyTimeFn_of_inP {L : Lang} (hL : InP L) : PolyTimeFn (fun x => [L x]) := by
  obtain ⟨p, T, hfree, hT, hv⟩ := hL
  refine ⟨.notB (.notB p), T.add (PolyBound.const 2), by simp [OracleProg.isOracleFree, hfree],
    fun x => ?_, fun x => ?_⟩
  · simp only [runProg]
    have h1 := hT x
    have h2 := PolyBound.le_add T (PolyBound.const 2) x.length
    simp only [PolyBound.eval_const] at h2
    omega
  · simp [runProg, hv x]

/-- `PolyTimeFn` closure under `isNil`. -/
theorem polyTimeFn_isNil {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => [(f x).isEmpty]) := by
  obtain ⟨p, T, hfree, hT, hv⟩ := hf
  refine ⟨.isNil p, T.add (PolyBound.const 1), hfree, fun x => ?_, fun x => by simp [runProg, hv]⟩
  simp only [runProg]
  have h1 := hT x
  have h2 := PolyBound.le_add T (PolyBound.const 1) x.length
  simp only [PolyBound.eval_const] at h2; omega

/-- `PolyTimeFn` closure under `head`. -/
theorem polyTimeFn_head {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => [(f x).headD false]) := by
  obtain ⟨p, T, hfree, hT, hv⟩ := hf
  refine ⟨.head p, T.add (PolyBound.const 1), hfree, fun x => ?_, fun x => by simp [runProg, hv]⟩
  simp only [runProg]
  have h1 := hT x
  have h2 := PolyBound.le_add T (PolyBound.const 1) x.length
  simp only [PolyBound.eval_const] at h2; omega

/-- `PolyTimeFn` closure under `tail`. -/
theorem polyTimeFn_tail {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => (f x).tail) := by
  obtain ⟨p, T, hfree, hT, hv⟩ := hf
  refine ⟨.tail p, T.add (PolyBound.const 1), hfree, fun x => ?_, fun x => by simp [runProg, hv]⟩
  simp only [runProg]
  have h1 := hT x
  have h2 := PolyBound.le_add T (PolyBound.const 1) x.length
  simp only [PolyBound.eval_const] at h2; omega

/-- `PolyTimeFn` closure under Boolean negation `notB`. -/
theorem polyTimeFn_notB {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => [!(wordToBool (f x))]) := by
  obtain ⟨p, T, hfree, hT, hv⟩ := hf
  refine ⟨.notB p, T.add (PolyBound.const 1), hfree, fun x => ?_, fun x => by simp [runProg, hv]⟩
  simp only [runProg]
  have h1 := hT x
  have h2 := PolyBound.le_add T (PolyBound.const 1) x.length
  simp only [PolyBound.eval_const] at h2; omega

/-- `PolyTimeFn` closure under Boolean conjunction `andB`. -/
theorem polyTimeFn_andB {f g : Word → Word} (hf : PolyTimeFn f) (hg : PolyTimeFn g) :
    PolyTimeFn (fun x => [wordToBool (f x) && wordToBool (g x)]) := by
  obtain ⟨pf, Tf, hff, hTf, hvf⟩ := hf
  obtain ⟨pg, Tg, hgf, hTg, hvg⟩ := hg
  refine ⟨.andB pf pg, (Tf.add Tg).add (PolyBound.const 1),
    by simp [OracleProg.isOracleFree, hff, hgf], fun x => ?_,
    fun x => by simp [runProg, hvf, hvg]⟩
  simp only [runProg]
  have h1 := hTf x; have h2 := hTg x
  have ha1 := PolyBound.le_add (Tf.add Tg) (PolyBound.const 1) x.length
  have ha2 := PolyBound.le_add Tf Tg x.length
  simp only [PolyBound.eval_const] at ha1; omega

/-- `PolyTimeFn` closure under Boolean disjunction `orB`. -/
theorem polyTimeFn_orB {f g : Word → Word} (hf : PolyTimeFn f) (hg : PolyTimeFn g) :
    PolyTimeFn (fun x => [wordToBool (f x) || wordToBool (g x)]) := by
  refine polyTimeFn_of_eq (polyTimeFn_notB (polyTimeFn_andB (polyTimeFn_notB hf) (polyTimeFn_notB hg)))
    fun x => by simp

/-- `PolyTimeFn` closure under `escapeWord`. -/
theorem polyTimeFn_escape {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => escapeWord (f x)) := by
  obtain ⟨pf, Tf, hff, hTf, hvf⟩ := hf
  let Lf := PolyBound.lin.add Tf
  let B := (Tf.add ((PolyBound.const 2).mul Lf)).add (PolyBound.const 1)
  refine ⟨.escape pf, B, hff, fun x => ?_, fun x => by simp [runProg, hvf]⟩
  simp only [runProg]
  have h1 := hTf x
  have hlf : (runProg emptyOracle pf x).val.length ≤ Lf.eval x.length := by
    have hv := runProg_val_length_le emptyOracle pf x
    have ha := PolyBound.le_add PolyBound.lin Tf x.length
    simp only [PolyBound.eval_lin] at ha; dsimp only [Lf]; omega
  have hb1 := PolyBound.le_add (Tf.add ((PolyBound.const 2).mul Lf)) (PolyBound.const 1) x.length
  have hb2 := PolyBound.le_add Tf ((PolyBound.const 2).mul Lf) x.length
  have hb3 := PolyBound.eval_mul (PolyBound.const 2) Lf x.length
  simp only [PolyBound.eval_const] at hb1 hb3
  dsimp only [B]; omega

/-- `PolyTimeFn` closure under `append`. -/
theorem polyTimeFn_append {f g : Word → Word} (hf : PolyTimeFn f) (hg : PolyTimeFn g) :
    PolyTimeFn (fun x => f x ++ g x) := by
  obtain ⟨pf, Tf, hff, hTf, hvf⟩ := hf
  obtain ⟨pg, Tg, hgf, hTg, hvg⟩ := hg
  let B := ((Tf.add Tg).add ((PolyBound.lin.add Tf).add (PolyBound.lin.add Tg))).add (PolyBound.const 1)
  refine ⟨.append pf pg, B, by simp [OracleProg.isOracleFree, hff, hgf], fun x => ?_,
    fun x => by simp [runProg, hvf, hvg]⟩
  simp only [runProg]
  have h1 := hTf x; have h2 := hTg x
  have hlf := runProg_val_length_le emptyOracle pf x
  have hlg := runProg_val_length_le emptyOracle pg x
  have ha1 := PolyBound.le_add ((Tf.add Tg).add ((PolyBound.lin.add Tf).add (PolyBound.lin.add Tg)))
    (PolyBound.const 1) x.length
  have ha2 := PolyBound.le_add (Tf.add Tg) ((PolyBound.lin.add Tf).add (PolyBound.lin.add Tg)) x.length
  have ha3 := PolyBound.le_add Tf Tg x.length
  have ha4 := PolyBound.le_add (PolyBound.lin.add Tf) (PolyBound.lin.add Tg) x.length
  have ha5 := PolyBound.le_add PolyBound.lin Tf x.length
  have ha6 := PolyBound.le_add PolyBound.lin Tg x.length
  simp only [PolyBound.eval_const, PolyBound.eval_lin] at ha1 ha5 ha6
  dsimp only [B]; omega

/-- `PolyTimeFn` closure under `eqWord`. -/
theorem polyTimeFn_eqWord {f g : Word → Word} (hf : PolyTimeFn f) (hg : PolyTimeFn g) :
    PolyTimeFn (fun x => [f x == g x]) := by
  obtain ⟨pf, Tf, hff, hTf, hvf⟩ := hf
  obtain ⟨pg, Tg, hgf, hTg, hvg⟩ := hg
  let B := ((Tf.add Tg).add ((PolyBound.lin.add Tf).add (PolyBound.lin.add Tg))).add (PolyBound.const 1)
  refine ⟨.eqWord pf pg, B, by simp [OracleProg.isOracleFree, hff, hgf], fun x => ?_,
    fun x => by simp [runProg, hvf, hvg]⟩
  simp only [runProg]
  have h1 := hTf x; have h2 := hTg x
  have hlf := runProg_val_length_le emptyOracle pf x
  have hlg := runProg_val_length_le emptyOracle pg x
  have ha1 := PolyBound.le_add ((Tf.add Tg).add ((PolyBound.lin.add Tf).add (PolyBound.lin.add Tg)))
    (PolyBound.const 1) x.length
  have ha2 := PolyBound.le_add (Tf.add Tg) ((PolyBound.lin.add Tf).add (PolyBound.lin.add Tg)) x.length
  have ha3 := PolyBound.le_add Tf Tg x.length
  have ha4 := PolyBound.le_add (PolyBound.lin.add Tf) (PolyBound.lin.add Tg) x.length
  have ha5 := PolyBound.le_add PolyBound.lin Tf x.length
  have ha6 := PolyBound.le_add PolyBound.lin Tg x.length
  simp only [PolyBound.eval_const, PolyBound.eval_lin] at ha1 ha5 ha6
  dsimp only [B]; omega

/-- `PolyTimeFn` closure under `lenLe`. -/
theorem polyTimeFn_lenLe {f g : Word → Word} (hf : PolyTimeFn f) (hg : PolyTimeFn g) :
    PolyTimeFn (fun x => [decide ((f x).length ≤ (g x).length)]) := by
  obtain ⟨pf, Tf, hff, hTf, hvf⟩ := hf
  obtain ⟨pg, Tg, hgf, hTg, hvg⟩ := hg
  let B := ((Tf.add Tg).add ((PolyBound.lin.add Tf).add (PolyBound.lin.add Tg))).add (PolyBound.const 1)
  refine ⟨.lenLe pf pg, B, by simp [OracleProg.isOracleFree, hff, hgf], fun x => ?_,
    fun x => by simp [runProg, hvf, hvg]⟩
  simp only [runProg]
  have h1 := hTf x; have h2 := hTg x
  have hlf := runProg_val_length_le emptyOracle pf x
  have hlg := runProg_val_length_le emptyOracle pg x
  have ha1 := PolyBound.le_add ((Tf.add Tg).add ((PolyBound.lin.add Tf).add (PolyBound.lin.add Tg)))
    (PolyBound.const 1) x.length
  have ha2 := PolyBound.le_add (Tf.add Tg) ((PolyBound.lin.add Tf).add (PolyBound.lin.add Tg)) x.length
  have ha3 := PolyBound.le_add Tf Tg x.length
  have ha4 := PolyBound.le_add (PolyBound.lin.add Tf) (PolyBound.lin.add Tg) x.length
  have ha5 := PolyBound.le_add PolyBound.lin Tf x.length
  have ha6 := PolyBound.le_add PolyBound.lin Tg x.length
  simp only [PolyBound.eval_const, PolyBound.eval_lin] at ha1 ha5 ha6
  dsimp only [B]; omega

/-- `PolyTimeFn` closure under conditional branching `ite`. -/
theorem polyTimeFn_ite {c t e : Word → Word}
    (hc : PolyTimeFn c) (ht : PolyTimeFn t) (he : PolyTimeFn e) :
    PolyTimeFn (fun x => if wordToBool (c x) then t x else e x) := by
  obtain ⟨pc, Tc, hcf, hTc, hvc⟩ := hc
  obtain ⟨pt, Tt, htf, hTt, hvt⟩ := ht
  obtain ⟨pe, Te, hef, hTe, hve⟩ := he
  let B := (Tc.add (Tt.add Te)).add (PolyBound.const 1)
  refine ⟨.ite pc pt pe, B, by simp [OracleProg.isOracleFree, hcf, htf, hef], fun x => ?_, fun x => ?_⟩
  · have h1 := hTc x; have h2 := hTt x; have h3 := hTe x
    have ha1 := PolyBound.le_add (Tc.add (Tt.add Te)) (PolyBound.const 1) x.length
    have ha2 := PolyBound.le_add Tc (Tt.add Te) x.length
    have ha3 := PolyBound.le_add Tt Te x.length
    simp only [PolyBound.eval_const] at ha1
    simp only [runProg]
    dsimp only [B]
    split <;> dsimp only <;> omega
  · simp only [runProg, hvc x]
    split <;> simp [hvt, hve]

/-- Every `PolyBound` unary generator `fun x => List.replicate (P.eval x.length) true` is
`PolyTimeFn`. -/
theorem polyTimeFn_polyUnary (P : PolyBound) :
    PolyTimeFn (fun x => List.replicate (P.eval x.length) true) := by
  obtain ⟨T, hT⟩ := runProg_polyUnaryProg emptyOracle P
  exact ⟨polyUnaryProg P, T, polyUnaryProg_isOracleFree P, fun x => (hT x).2, fun x => (hT x).1⟩

/-- Functional iteration mirroring `runRepeat`: iterates `step (pairWord x ·)` `n` times from `acc`. -/
def iterFn (step : Word → Word) (x : Word) : Nat → Word → Word
  | 0, acc => acc
  | n + 1, acc => iterFn step x n (step (pairWord x acc))

/-- **Bounded-Width Iteration Theorem for `PolyTimeFn`:**
Whenever `bound`, `init`, and `step` are `PolyTimeFn` and the accumulator width stays below a
polynomial `M(|x|)` across every iteration, `iterFn step x (bound x).length (init x)` is
`PolyTimeFn`. -/
theorem polyTimeFn_iter_bounded {bound init step : Word → Word} (M : PolyBound)
    (hb : PolyTimeFn bound) (hi : PolyTimeFn init) (hs : PolyTimeFn step)
    (hinit : ∀ x, (init x).length ≤ M.eval x.length)
    (hstep : ∀ x acc, acc.length ≤ M.eval x.length → (step (pairWord x acc)).length ≤ M.eval x.length) :
    PolyTimeFn (fun x => iterFn step x (bound x).length (init x)) := by
  obtain ⟨pb, Tb, hbf, hTb, hvb⟩ := hb
  obtain ⟨pi, Ti, hif, hTi, hvi⟩ := hi
  obtain ⟨ps, Ts, hsf, hTs, hvs⟩ := hs
  let Lb := PolyBound.lin.add Tb
  let MaxArg := ((PolyBound.const 2).mul PolyBound.lin).add (M.add (PolyBound.const 2))
  let PerStep := (Ts.comp MaxArg).add MaxArg
  let Total := ((Tb.add Ti).add (PolyBound.const 1)).add (Lb.mul PerStep)
  have hloop : ∀ (x : Word) (n : Nat) (acc : ProgResult),
      acc.val.length ≤ M.eval x.length →
      (runRepeat (runProg emptyOracle ps) x n acc).val = iterFn step x n acc.val ∧
      (runRepeat (runProg emptyOracle ps) x n acc).steps ≤
        acc.steps + n * PerStep.eval x.length := by
    intro x n
    induction n with
    | zero => intro acc _; simp [runRepeat, iterFn]
    | succ m ihm =>
        intro acc hacc_le
        simp only [runRepeat, iterFn]
        have harg_len : (pairWord x acc.val).length ≤ MaxArg.eval x.length := by
          rw [pairWord_length]
          have h1 := PolyBound.le_add ((PolyBound.const 2).mul PolyBound.lin)
            (M.add (PolyBound.const 2)) x.length
          have h2 := PolyBound.eval_mul (PolyBound.const 2) PolyBound.lin x.length
          have h3 := PolyBound.le_add M (PolyBound.const 2) x.length
          simp only [PolyBound.eval_const, PolyBound.eval_lin] at h2 h3
          dsimp only [MaxArg]; omega
        have hstep_s : (runProg emptyOracle ps (pairWord x acc.val)).steps ≤
            (Ts.comp MaxArg).eval x.length :=
          Nat.le_trans (hTs _) (Nat.le_trans (Ts.mono harg_len) (Ts.eval_comp_le MaxArg x.length))
        have hper : (runProg emptyOracle ps (pairWord x acc.val)).steps +
            2 * x.length + acc.val.length + 2 ≤ PerStep.eval x.length := by
          have ha := PolyBound.le_add (Ts.comp MaxArg) MaxArg x.length
          rw [pairWord_length] at harg_len
          dsimp only [PerStep]; omega
        let nextAcc : ProgResult :=
          { val := (runProg emptyOracle ps (pairWord x acc.val)).val
            steps := acc.steps + (runProg emptyOracle ps (pairWord x acc.val)).steps +
              2 * x.length + acc.val.length + 2
            maxSpace := max (max acc.maxSpace (pairWord x acc.val).length)
              (runProg emptyOracle ps (pairWord x acc.val)).maxSpace
            queries := acc.queries ++ (runProg emptyOracle ps (pairWord x acc.val)).queries }
        have hnext_v : nextAcc.val = step (pairWord x acc.val) := hvs (pairWord x acc.val)
        have hnext_len : nextAcc.val.length ≤ M.eval x.length := by
          rw [hnext_v]; exact hstep x acc.val hacc_le
        obtain ⟨hlv, hls⟩ := ihm nextAcc hnext_len
        refine ⟨?_, ?_⟩
        · change (runRepeat (runProg emptyOracle ps) x m nextAcc).val = _
          rw [hlv, hnext_v]
        · change (runRepeat (runProg emptyOracle ps) x m nextAcc).steps ≤ _
          have hns : nextAcc.steps ≤ acc.steps + PerStep.eval x.length := by
            dsimp only [nextAcc]; omega
          rw [Nat.add_mul, Nat.one_mul]
          omega
  refine ⟨.iter pb pi ps, Total, by simp [OracleProg.isOracleFree, hbf, hif, hsf],
    fun x => ?_, fun x => ?_⟩
  · unfold runProg
    have hblen : (runProg emptyOracle pb x).val.length ≤ Lb.eval x.length := by
      have hv := runProg_val_length_le emptyOracle pb x
      have ht := hTb x
      have ha := PolyBound.le_add PolyBound.lin Tb x.length
      simp only [PolyBound.eval_lin] at ha; dsimp only [Lb]; omega
    let initAcc : ProgResult :=
      ⟨(runProg emptyOracle pi x).val,
        (runProg emptyOracle pb x).steps + (runProg emptyOracle pi x).steps + 1,
        max (runProg emptyOracle pb x).maxSpace (runProg emptyOracle pi x).maxSpace,
        (runProg emptyOracle pb x).queries ++ (runProg emptyOracle pi x).queries⟩
    have hacc_le : initAcc.val.length ≤ M.eval x.length := by
      dsimp only [initAcc]; rw [hvi x]; exact hinit x
    obtain ⟨_, hls⟩ := hloop x (runProg emptyOracle pb x).val.length initAcc hacc_le
    have h1 := hTb x; have h2 := hTi x
    have ht1 := PolyBound.le_add ((Tb.add Ti).add (PolyBound.const 1)) (Lb.mul PerStep) x.length
    have ht2 := PolyBound.le_add (Tb.add Ti) (PolyBound.const 1) x.length
    have ht3 := PolyBound.le_add Tb Ti x.length
    have hm1 := PolyBound.eval_mul Lb PerStep x.length
    have hmul := Nat.mul_le_mul_right (PerStep.eval x.length) hblen
    simp only [PolyBound.eval_const] at ht2
    change (runRepeat (runProg emptyOracle ps) x (runProg emptyOracle pb x).val.length initAcc).steps ≤ _
    dsimp only [initAcc] at hls ⊢
    dsimp only [Total]
    omega
  · unfold runProg
    let initAcc : ProgResult :=
      ⟨(runProg emptyOracle pi x).val,
        (runProg emptyOracle pb x).steps + (runProg emptyOracle pi x).steps + 1,
        max (runProg emptyOracle pb x).maxSpace (runProg emptyOracle pi x).maxSpace,
        (runProg emptyOracle pb x).queries ++ (runProg emptyOracle pi x).queries⟩
    have hacc_le : initAcc.val.length ≤ M.eval x.length := by
      dsimp only [initAcc]; rw [hvi x]; exact hinit x
    obtain ⟨hlv, _⟩ := hloop x (runProg emptyOracle pb x).val.length initAcc hacc_le
    change (runRepeat (runProg emptyOracle ps) x (runProg emptyOracle pb x).val.length initAcc).val = _
    rw [hlv, hvb x]
    dsimp only [initAcc]
    rw [hvi x]

/-- Drops `n` leading elements from a `pairWord`-linked list `w` by applying `sndWord` `n` times. -/
def dropList (n : Nat) (w : Word) : Word :=
  iterFn (fun z => sndWord (sndWord z)) [] n w

/-- `dropList (n + 1) (pairWord a rest) = dropList n rest`. -/
@[simp] theorem dropList_succ_pairWord (n : Nat) (a rest : Word) :
    dropList (n + 1) (pairWord a rest) = dropList n rest := by
  simp [dropList, iterFn]

/-- `dropList 0 w = w`. -/
@[simp] theorem dropList_zero (w : Word) : dropList 0 w = w := rfl

/-- `dropList (idx.length) w` is `PolyTimeFn` in `pairWord idx w`. -/
theorem polyTimeFn_dropList : PolyTimeFn (fun z => dropList (fstWord z).length (sndWord z)) := by
  have h := polyTimeFn_iter_bounded PolyBound.lin
    polyTimeFn_fst polyTimeFn_snd
    (polyTimeFn_comp polyTimeFn_snd polyTimeFn_snd)
    (fun z => by simp only [PolyBound.eval_lin]; have := sndWord_length_le z; omega)
    (fun _ acc hacc => by
      simp only [sndWord_pairWord]
      exact Nat.le_trans (sndWord_length_le acc) hacc)
  refine polyTimeFn_of_eq h fun z => ?_
  have haux : ∀ (n : Nat) (a b w : Word),
      iterFn (fun u => sndWord (sndWord u)) a n w =
        iterFn (fun u => sndWord (sndWord u)) b n w := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ k ih =>
        intro a b w
        simp only [iterFn, sndWord_pairWord]
        exact ih a b (sndWord w)
  exact haux (fstWord z).length z [] (sndWord z)

/-- Extracts the `n`-th entry of a `pairWord`-linked list (defaulting to `[]`). -/
def nthEntry (n : Nat) (w : Word) : Word := fstWord (dropList n w)

/-- `nthEntry (idx.length) w` is `PolyTimeFn` in `pairWord idx w`. -/
theorem polyTimeFn_nthEntry : PolyTimeFn (fun z => nthEntry (fstWord z).length (sndWord z)) :=
  polyTimeFn_comp polyTimeFn_fst polyTimeFn_dropList

/-! ## Section 2: Alternating Bounded Quantifiers & Stockmeyer Theorem 4.1 -/

/-- Stockmeyer's `k`-alternating polynomial-length bounded-quantifier hierarchy over `InP`:
- `BoundedQuant 0 _ L ↔ InP L`,
- `BoundedQuant (k + 1) true L` prefixes an existential bounded quantifier `∃ y, |y| ≤ p(|x|)` onto
  a `BoundedQuant k false` relation,
- `BoundedQuant (k + 1) false L` prefixes a universal bounded quantifier `∀ y, |y| ≤ p(|x|)` onto
  a `BoundedQuant k true` relation. -/
def BoundedQuant : Nat → Bool → Lang → Prop
  | 0, _, L => InP L
  | k + 1, true, L =>
      ∃ (p : PolyBound) (R : Lang), BoundedQuant k false R ∧
        ∀ x : Word, L x = true ↔ ∃ y : Word, y.length ≤ p.eval x.length ∧ R (pairWord x y) = true
  | k + 1, false, L =>
      ∃ (p : PolyBound) (R : Lang), BoundedQuant k true R ∧
        ∀ x : Word, L x = true ↔ ∀ y : Word, y.length ≤ p.eval x.length → R (pairWord x y) = true

/-- Exact complement duality for `BoundedQuant`: flipping `ex` complements the class. -/
theorem boundedQuant_comp (k : Nat) :
    ∀ (ex : Bool) (L : Lang), BoundedQuant k (!ex) L ↔ BoundedQuant k ex (compLang L) := by
  induction k with
  | zero =>
      intro ex L
      cases ex <;> exact ⟨fun h => inP_comp h, fun h => compLang_compLang L ▸ inP_comp h⟩
  | succ k ih =>
      intro ex L
      cases ex with
      | true =>
          simp only [Bool.not_true, BoundedQuant]
          constructor
          · rintro ⟨p, R, hR, hspec⟩
            refine ⟨p, compLang R, (ih false R).mp (by simpa using hR), fun x => ?_⟩
            simp only [compLang, Bool.not_eq_true']
            constructor
            · intro hLx
              by_contra hno
              have hall : ∀ y : Word, y.length ≤ p.eval x.length → R (pairWord x y) = true := by
                intro y hy
                by_contra hRy
                exact hno ⟨y, hy, Bool.eq_false_iff.mpr hRy⟩
              exact absurd ((hspec x).mpr hall) (by simp [hLx])
            · rintro ⟨y, hy, hRy⟩
              by_contra hLx
              have hLt : L x = true := by
                cases h : L x with
                | false => exact absurd h hLx
                | true => rfl
              have hRt := (hspec x).mp hLt y hy
              rw [hRt] at hRy; cases hRy
          · rintro ⟨p, R, hR, hspec⟩
            have hR' : BoundedQuant k true (compLang R) :=
              (ih false (compLang R)).mpr (by simpa [compLang_compLang] using hR)
            refine ⟨p, compLang R, hR', fun x => ?_⟩
            have hx := hspec x
            simp only [compLang, Bool.not_eq_true'] at hx ⊢
            constructor
            · intro hLx y hy
              by_contra hRy
              have hRt : R (pairWord x y) = true := by
                cases h : R (pairWord x y) with
                | false => exact absurd h hRy
                | true => rfl
              have hfalse : L x = false := hx.mpr ⟨y, hy, hRt⟩
              rw [hLx] at hfalse; cases hfalse
            · intro hall
              by_contra hnot
              have hLf : L x = false := Bool.eq_false_iff.mpr hnot
              obtain ⟨y, hy, hRy⟩ := hx.mp hLf
              have hRf := hall y hy
              rw [hRy] at hRf; cases hRf
      | false =>
          simp only [Bool.not_false, BoundedQuant]
          constructor
          · rintro ⟨p, R, hR, hspec⟩
            refine ⟨p, compLang R, (ih true R).mp (by simpa using hR), fun x => ?_⟩
            simp only [compLang, Bool.not_eq_true']
            constructor
            · intro hLx y hy
              by_contra hRy
              have hRt : R (pairWord x y) = true := by
                cases h : R (pairWord x y) with
                | false => exact absurd h hRy
                | true => rfl
              have hLt := (hspec x).mpr ⟨y, hy, hRt⟩
              rw [hLt] at hLx; cases hLx
            · intro hall
              by_contra hLx
              have hLt : L x = true := by
                cases h : L x with
                | false => exact absurd h hLx
                | true => rfl
              obtain ⟨y, hy, hRy⟩ := (hspec x).mp hLt
              have hRf := hall y hy
              rw [hRy] at hRf; cases hRf
          · rintro ⟨p, R, hR, hspec⟩
            have hR' : BoundedQuant k false (compLang R) :=
              (ih true (compLang R)).mpr (by simpa [compLang_compLang] using hR)
            refine ⟨p, compLang R, hR', fun x => ?_⟩
            have hx := hspec x
            simp only [compLang, Bool.not_eq_true'] at hx ⊢
            constructor
            · intro hLx
              by_contra hno
              have hall : ∀ y : Word, y.length ≤ p.eval x.length → R (pairWord x y) = true := by
                intro y hy
                by_contra hRy
                exact hno ⟨y, hy, Bool.eq_false_iff.mpr hRy⟩
              have hLf := hx.mpr hall
              rw [hLx] at hLf; cases hLf
            · rintro ⟨y, hy, hRy⟩
              by_contra hnot
              have hLf : L x = false := Bool.eq_false_iff.mpr hnot
              have hRt := hx.mp hLf y hy
              rw [hRy] at hRt; cases hRt

/-- Helper proving `≤_m^p`, intersection, and union closure of `BoundedQuant k ex` simultaneously
by induction on `k`. -/
theorem boundedQuant_closures (k : Nat) :
    (∀ ex L₁ L₂, PolyManyOneRed L₁ L₂ → BoundedQuant k ex L₂ → BoundedQuant k ex L₁) ∧
    (∀ ex L₁ L₂, BoundedQuant k ex L₁ → BoundedQuant k ex L₂ → BoundedQuant k ex (interLang L₁ L₂)) ∧
    (∀ ex L₁ L₂, BoundedQuant k ex L₁ → BoundedQuant k ex L₂ → BoundedQuant k ex (unionLang L₁ L₂)) := by
  induction k with
  | zero =>
      refine ⟨fun ex _ _ hred h => ?_, fun ex _ _ h1 h2 => ?_, fun ex _ _ h1 h2 => ?_⟩
      · cases ex <;> exact inP_of_polyManyOne hred h
      · cases ex <;> exact inP_inter h1 h2
      · cases ex <;> exact inP_union h1 h2
  | succ k ih =>
      obtain ⟨ih_red, ih_inter, ih_union⟩ := ih
      have hred_true : ∀ L₁ L₂, PolyManyOneRed L₁ L₂ →
          BoundedQuant (k + 1) true L₂ → BoundedQuant (k + 1) true L₁ := by
        intro L₁ L₂ ⟨f, hf, hfeq⟩ ⟨p, R, hR, hspec⟩
        obtain ⟨Tf, hTf⟩ := polyTimeFn_length_bound hf
        let R1 : Lang := fun z => R (pairWord (f (fstWord z)) (sndWord z))
        let G : Lang := fun z => decide ((sndWord z).length ≤ p.eval (f (fstWord z)).length)
        have hR1 : BoundedQuant k false R1 :=
          ih_red false R1 R ⟨fun z => pairWord (f (fstWord z)) (sndWord z),
            polyTimeFn_pair (polyTimeFn_comp hf polyTimeFn_fst) polyTimeFn_snd, fun _ => rfl⟩ hR
        have hG_inP : InP G := by
          have hfn := polyTimeFn_lenLe polyTimeFn_snd
            (polyTimeFn_comp (polyTimeFn_polyUnary p) (polyTimeFn_comp hf polyTimeFn_fst))
          exact inP_of_polyTimeFn_bool (polyTimeFn_of_eq hfn fun z => by
            simp [G])
        have hG : BoundedQuant k false G := by
          clear * - hG_inP ih_red
          induction k with
          | zero => exact hG_inP
          | succ m _ =>
              -- Lift any `InP` predicate to `BoundedQuant (m + 1) false` via dummy quantifiers.
              have hlift : ∀ (j : Nat) (ex : Bool) (A : Lang), InP A → BoundedQuant j ex A := by
                intro j
                induction j with
                | zero => intro ex A hA; cases ex <;> exact hA
                | succ j ihj =>
                    intro ex A hA
                    have hfst : InP (fun z => A (fstWord z)) :=
                      inP_of_polyManyOne ⟨fstWord, polyTimeFn_fst, fun _ => rfl⟩ hA
                    cases ex with
                    | true =>
                        refine ⟨PolyBound.const 0, fun z => A (fstWord z), ihj false _ hfst,
                          fun x => ⟨fun h => ⟨[], by simp, by simpa using h⟩,
                            fun ⟨_, _, h⟩ => by simpa using h⟩⟩
                    | false =>
                        refine ⟨PolyBound.const 0, fun z => A (fstWord z), ihj true _ hfst,
                          fun x => ⟨fun h _ _ => by simpa using h,
                            fun h => by simpa using h [] (by simp)⟩⟩
              exact hlift (m + 1) false G hG_inP
        refine ⟨p.comp Tf, interLang G R1, ih_inter false G R1 hG hR1, fun x => ?_⟩
        rw [hfeq x, hspec (f x)]
        constructor
        · rintro ⟨y, hy, hRy⟩
          refine ⟨y, Nat.le_trans hy (Nat.le_trans (p.mono (hTf x)) (p.eval_comp_le Tf x.length)), ?_⟩
          simp [interLang, G, R1, hy, hRy]
        · rintro ⟨y, _, hboth⟩
          simp only [interLang, G, R1, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
            decide_eq_true_eq] at hboth
          exact ⟨y, hboth.1, hboth.2⟩
      have hlift_inP : ∀ (j : Nat) (ex : Bool) (A : Lang), InP A → BoundedQuant j ex A := by
        intro j
        induction j with
        | zero => intro ex A hA; cases ex <;> exact hA
        | succ j ihj =>
            intro ex A hA
            have hfst : InP (fun z => A (fstWord z)) :=
              inP_of_polyManyOne ⟨fstWord, polyTimeFn_fst, fun _ => rfl⟩ hA
            cases ex with
            | true =>
                refine ⟨PolyBound.const 0, fun z => A (fstWord z), ihj false _ hfst,
                  fun x => ⟨fun h => ⟨[], by simp, by simpa using h⟩,
                    fun ⟨_, _, h⟩ => by simpa using h⟩⟩
            | false =>
                refine ⟨PolyBound.const 0, fun z => A (fstWord z), ihj true _ hfst,
                  fun x => ⟨fun h _ _ => by simpa using h,
                    fun h => by simpa using h [] (by simp)⟩⟩
      have hinter_true : ∀ L₁ L₂, BoundedQuant (k + 1) true L₁ →
          BoundedQuant (k + 1) true L₂ → BoundedQuant (k + 1) true (interLang L₁ L₂) := by
        intro L₁ L₂ ⟨p1, R1, hR1, hs1⟩ ⟨p2, R2, hR2, hs2⟩
        let G1 : Lang := fun z => decide ((fstWord (sndWord z)).length ≤ p1.eval (fstWord z).length)
        let G2 : Lang := fun z => decide ((sndWord (sndWord z)).length ≤ p2.eval (fstWord z).length)
        let Q1 : Lang := fun z => R1 (pairWord (fstWord z) (fstWord (sndWord z)))
        let Q2 : Lang := fun z => R2 (pairWord (fstWord z) (sndWord (sndWord z)))
        have hG1 : InP G1 := inP_of_polyTimeFn_bool (polyTimeFn_of_eq
          (polyTimeFn_lenLe (polyTimeFn_comp polyTimeFn_fst polyTimeFn_snd)
            (polyTimeFn_comp (polyTimeFn_polyUnary p1) polyTimeFn_fst))
          fun z => by simp [G1])
        have hG2 : InP G2 := inP_of_polyTimeFn_bool (polyTimeFn_of_eq
          (polyTimeFn_lenLe (polyTimeFn_comp polyTimeFn_snd polyTimeFn_snd)
            (polyTimeFn_comp (polyTimeFn_polyUnary p2) polyTimeFn_fst))
          fun z => by simp [G2])
        have hQ1 : BoundedQuant k false Q1 :=
          ih_red false Q1 R1 ⟨fun z => pairWord (fstWord z) (fstWord (sndWord z)),
            polyTimeFn_pair polyTimeFn_fst (polyTimeFn_comp polyTimeFn_fst polyTimeFn_snd),
            fun _ => rfl⟩ hR1
        have hQ2 : BoundedQuant k false Q2 :=
          ih_red false Q2 R2 ⟨fun z => pairWord (fstWord z) (sndWord (sndWord z)),
            polyTimeFn_pair polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd polyTimeFn_snd),
            fun _ => rfl⟩ hR2
        let Pboth : PolyBound := ((PolyBound.const 2).mul p1).add (p2.add (PolyBound.const 2))
        refine ⟨Pboth, interLang (interLang G1 Q1) (interLang G2 Q2),
          ih_inter false _ _ (ih_inter false _ _ (hlift_inP k false G1 hG1) hQ1)
            (ih_inter false _ _ (hlift_inP k false G2 hG2) hQ2), fun x => ?_⟩
        simp only [interLang, Bool.and_eq_true, hs1 x, hs2 x]
        constructor
        · rintro ⟨⟨y1, hy1, h1⟩, ⟨y2, hy2, h2⟩⟩
          refine ⟨pairWord y1 y2, ?_, ?_⟩
          · rw [pairWord_length]
            have ha1 := PolyBound.le_add ((PolyBound.const 2).mul p1) (p2.add (PolyBound.const 2)) x.length
            have hm1 := PolyBound.eval_mul (PolyBound.const 2) p1 x.length
            have ha2 := PolyBound.le_add p2 (PolyBound.const 2) x.length
            simp only [PolyBound.eval_const] at hm1 ha2
            dsimp only [Pboth]; omega
          · simp [G1, G2, Q1, Q2, hy1, hy2, h1, h2]
        · rintro ⟨w, _, h⟩
          simp only [G1, G2, Q1, Q2, fstWord_pairWord, sndWord_pairWord, decide_eq_true_eq] at h
          exact ⟨⟨fstWord w, h.1.1, h.1.2⟩, ⟨sndWord w, h.2.1, h.2.2⟩⟩
      have hunion_true : ∀ L₁ L₂, BoundedQuant (k + 1) true L₁ →
          BoundedQuant (k + 1) true L₂ → BoundedQuant (k + 1) true (unionLang L₁ L₂) := by
        intro L₁ L₂ ⟨p1, R1, hR1, hs1⟩ ⟨p2, R2, hR2, hs2⟩
        let G1 : Lang := fun z =>
          !(sndWord z).isEmpty && !((sndWord z).headD false) &&
            decide ((sndWord z).tail.length ≤ p1.eval (fstWord z).length)
        let G2 : Lang := fun z =>
          !(sndWord z).isEmpty && (sndWord z).headD false &&
            decide ((sndWord z).tail.length ≤ p2.eval (fstWord z).length)
        let Q1 : Lang := fun z => R1 (pairWord (fstWord z) (sndWord z).tail)
        let Q2 : Lang := fun z => R2 (pairWord (fstWord z) (sndWord z).tail)
        have hG1 : InP G1 := inP_of_polyTimeFn_bool (polyTimeFn_of_eq
          (polyTimeFn_andB
            (polyTimeFn_andB (polyTimeFn_notB (polyTimeFn_isNil polyTimeFn_snd))
              (polyTimeFn_notB (polyTimeFn_head polyTimeFn_snd)))
            (polyTimeFn_lenLe (polyTimeFn_tail polyTimeFn_snd)
              (polyTimeFn_comp (polyTimeFn_polyUnary p1) polyTimeFn_fst)))
          fun z => by simp [G1])
        have hG2 : InP G2 := inP_of_polyTimeFn_bool (polyTimeFn_of_eq
          (polyTimeFn_andB
            (polyTimeFn_andB (polyTimeFn_notB (polyTimeFn_isNil polyTimeFn_snd))
              (polyTimeFn_head polyTimeFn_snd))
            (polyTimeFn_lenLe (polyTimeFn_tail polyTimeFn_snd)
              (polyTimeFn_comp (polyTimeFn_polyUnary p2) polyTimeFn_fst)))
          fun z => by simp [G2])
        have hQ1 : BoundedQuant k false Q1 :=
          ih_red false Q1 R1 ⟨fun z => pairWord (fstWord z) (sndWord z).tail,
            polyTimeFn_pair polyTimeFn_fst (polyTimeFn_tail polyTimeFn_snd), fun _ => rfl⟩ hR1
        have hQ2 : BoundedQuant k false Q2 :=
          ih_red false Q2 R2 ⟨fun z => pairWord (fstWord z) (sndWord z).tail,
            polyTimeFn_pair polyTimeFn_fst (polyTimeFn_tail polyTimeFn_snd), fun _ => rfl⟩ hR2
        refine ⟨(p1.add p2).add (PolyBound.const 1),
          unionLang (interLang G1 Q1) (interLang G2 Q2),
          ih_union false _ _ (ih_inter false _ _ (hlift_inP k false G1 hG1) hQ1)
            (ih_inter false _ _ (hlift_inP k false G2 hG2) hQ2), fun x => ?_⟩
        simp only [unionLang, Bool.or_eq_true, hs1 x, hs2 x]
        constructor
        · rintro (⟨y, hy, h1⟩ | ⟨y, hy, h2⟩)
          · refine ⟨false :: y, ?_, Or.inl ?_⟩
            · simp only [List.length_cons]
              have ha1 := PolyBound.le_add (p1.add p2) (PolyBound.const 1) x.length
              have ha2 := PolyBound.le_add_left p1 p2 x.length
              simp only [PolyBound.eval_const] at ha1; omega
            · simp [interLang, G1, Q1, hy, h1]
          · refine ⟨true :: y, ?_, Or.inr ?_⟩
            · simp only [List.length_cons]
              have ha1 := PolyBound.le_add (p1.add p2) (PolyBound.const 1) x.length
              have ha2 := PolyBound.le_add_right p1 p2 x.length
              simp only [PolyBound.eval_const] at ha1; omega
            · simp [interLang, G2, Q2, hy, h2]
        · rintro ⟨w, _, h⟩
          cases w with
          | nil => simp [interLang, G1, G2] at h
          | cons b ws =>
              cases b with
              | false =>
                  simp only [interLang, G1, G2, Q1, fstWord_pairWord, sndWord_pairWord,
                    List.isEmpty_cons, Bool.not_false, List.headD_cons, Bool.true_and,
                    Bool.and_eq_true, decide_eq_true_eq, List.tail_cons, Bool.false_and,
                    Bool.false_eq_true, or_false] at h
                  exact Or.inl ⟨ws, h.1, h.2⟩
              | true =>
                  simp only [interLang, G1, G2, Q2, fstWord_pairWord, sndWord_pairWord,
                    List.isEmpty_cons, Bool.not_false, List.headD_cons, Bool.not_true,
                    Bool.true_and, Bool.false_and, Bool.false_eq_true, false_or,
                    Bool.and_eq_true, decide_eq_true_eq, List.tail_cons] at h
                  exact Or.inr ⟨ws, h.1, h.2⟩
      refine ⟨fun ex L₁ L₂ hred h => ?_, fun ex L₁ L₂ h1 h2 => ?_, fun ex L₁ L₂ h1 h2 => ?_⟩
      · cases ex with
        | true => exact hred_true L₁ L₂ hred h
        | false =>
            obtain ⟨f, hf, hfeq⟩ := hred
            have hcomp : BoundedQuant (k + 1) true (compLang L₂) :=
              (boundedQuant_comp (k + 1) true L₂).mp h
            exact (boundedQuant_comp (k + 1) true L₁).mpr
              (hred_true (compLang L₁) (compLang L₂)
                ⟨f, hf, fun x => by simp [compLang, hfeq x]⟩ hcomp)
      · cases ex with
        | true => exact hinter_true L₁ L₂ h1 h2
        | false =>
            have h1' := (boundedQuant_comp (k + 1) true L₁).mp h1
            have h2' := (boundedQuant_comp (k + 1) true L₂).mp h2
            have hu := hunion_true (compLang L₁) (compLang L₂) h1' h2'
            rw [← compLang_interLang] at hu
            exact (boundedQuant_comp (k + 1) true _).mpr hu
      · cases ex with
        | true => exact hunion_true L₁ L₂ h1 h2
        | false =>
            have h1' := (boundedQuant_comp (k + 1) true L₁).mp h1
            have h2' := (boundedQuant_comp (k + 1) true L₂).mp h2
            have hi := hinter_true (compLang L₁) (compLang L₂) h1' h2'
            rw [← compLang_unionLang] at hi
            exact (boundedQuant_comp (k + 1) true _).mpr hi

/-- `BoundedQuant k ex` is closed downward under `≤_m^p`. -/
theorem boundedQuant_of_polyManyOne {k : Nat} {ex : Bool} {L₁ L₂ : Lang}
    (hred : PolyManyOneRed L₁ L₂) (h : BoundedQuant k ex L₂) : BoundedQuant k ex L₁ :=
  (boundedQuant_closures k).1 ex L₁ L₂ hred h

/-- `BoundedQuant k ex` is closed under intersection. -/
theorem boundedQuant_inter {k : Nat} {ex : Bool} {L₁ L₂ : Lang}
    (h1 : BoundedQuant k ex L₁) (h2 : BoundedQuant k ex L₂) :
    BoundedQuant k ex (interLang L₁ L₂) :=
  (boundedQuant_closures k).2.1 ex L₁ L₂ h1 h2

/-- `BoundedQuant k ex` is closed under union. -/
theorem boundedQuant_union {k : Nat} {ex : Bool} {L₁ L₂ : Lang}
    (h1 : BoundedQuant k ex L₁) (h2 : BoundedQuant k ex L₂) :
    BoundedQuant k ex (unionLang L₁ L₂) :=
  (boundedQuant_closures k).2.2 ex L₁ L₂ h1 h2

/-- Every `InP` language lies in `BoundedQuant k ex` for every `k` and polarity `ex`. -/
theorem boundedQuant_of_inP (k : Nat) (ex : Bool) {L : Lang} (hL : InP L) :
    BoundedQuant k ex L := by
  induction k generalizing ex L with
  | zero => cases ex <;> exact hL
  | succ k ih =>
      have hfst : InP (fun z => L (fstWord z)) :=
        inP_of_polyManyOne ⟨fstWord, polyTimeFn_fst, fun _ => rfl⟩ hL
      cases ex with
      | true =>
          refine ⟨PolyBound.const 0, fun z => L (fstWord z), ih false hfst,
            fun x => ⟨fun h => ⟨[], by simp, by simpa using h⟩,
              fun ⟨_, _, h⟩ => by simpa using h⟩⟩
      | false =>
          refine ⟨PolyBound.const 0, fun z => L (fstWord z), ih true hfst,
            fun x => ⟨fun h _ _ => by simpa using h,
              fun h => by simpa using h [] (by simp)⟩⟩

/-- Prefixing a dummy quantifier lifts `BoundedQuant k ex` into `BoundedQuant (k + 1) (!ex)`. -/
theorem boundedQuant_lift_flip {k : Nat} {ex : Bool} {L : Lang} (hL : BoundedQuant k ex L) :
    BoundedQuant (k + 1) (!ex) L := by
  have hfst : BoundedQuant k ex (fun z => L (fstWord z)) :=
    boundedQuant_of_polyManyOne ⟨fstWord, polyTimeFn_fst, fun _ => rfl⟩ hL
  cases ex with
  | true =>
      exact ⟨PolyBound.const 0, fun z => L (fstWord z), hfst,
        fun x => ⟨fun h _ _ => by simpa using h, fun h => by simpa using h [] (by simp)⟩⟩
  | false =>
      exact ⟨PolyBound.const 0, fun z => L (fstWord z), hfst,
        fun x => ⟨fun h => ⟨[], by simp, by simpa using h⟩, fun ⟨_, _, h⟩ => by simpa using h⟩⟩

/-- Existential quantifier contraction: for `k ≥ 1`, prefixing a bounded `∃` onto a
`BoundedQuant k true` relation remains in `BoundedQuant k true`. -/
theorem boundedQuant_exists_merge {k : Nat} {L R : Lang} {p : PolyBound}
    (hR : BoundedQuant (k + 1) true R)
    (hspec : ∀ x : Word, L x = true ↔ ∃ y : Word, y.length ≤ p.eval x.length ∧ R (pairWord x y) = true) :
    BoundedQuant (k + 1) true L := by
  obtain ⟨q, S, hS, hSspec⟩ := hR
  let Ppair : PolyBound := ((PolyBound.const 2).mul PolyBound.lin).add (p.add (PolyBound.const 2))
  let Ptotal : PolyBound := ((PolyBound.const 2).mul p).add ((q.comp Ppair).add (PolyBound.const 2))
  let G1 : Lang := fun z => decide ((fstWord (sndWord z)).length ≤ p.eval (fstWord z).length)
  let G2 : Lang := fun z =>
    decide ((sndWord (sndWord z)).length ≤ q.eval (pairWord (fstWord z) (fstWord (sndWord z))).length)
  let S' : Lang := fun z => S (pairWord (pairWord (fstWord z) (fstWord (sndWord z))) (sndWord (sndWord z)))
  have hG1 : InP G1 := inP_of_polyTimeFn_bool (polyTimeFn_of_eq
    (polyTimeFn_lenLe (polyTimeFn_comp polyTimeFn_fst polyTimeFn_snd)
      (polyTimeFn_comp (polyTimeFn_polyUnary p) polyTimeFn_fst))
    fun z => by simp [G1])
  have hG2 : InP G2 := inP_of_polyTimeFn_bool (polyTimeFn_of_eq
    (polyTimeFn_lenLe (polyTimeFn_comp polyTimeFn_snd polyTimeFn_snd)
      (polyTimeFn_comp (polyTimeFn_polyUnary q)
        (polyTimeFn_pair polyTimeFn_fst (polyTimeFn_comp polyTimeFn_fst polyTimeFn_snd))))
    fun z => by simp [G2])
  have hS' : BoundedQuant k false S' :=
    boundedQuant_of_polyManyOne
      ⟨fun z => pairWord (pairWord (fstWord z) (fstWord (sndWord z))) (sndWord (sndWord z)),
        polyTimeFn_pair (polyTimeFn_pair polyTimeFn_fst (polyTimeFn_comp polyTimeFn_fst polyTimeFn_snd))
          (polyTimeFn_comp polyTimeFn_snd polyTimeFn_snd), fun _ => rfl⟩ hS
  refine ⟨Ptotal, interLang (interLang G1 G2) S',
    boundedQuant_inter (boundedQuant_of_inP k false (inP_inter hG1 hG2)) hS', fun x => ?_⟩
  rw [hspec x]
  constructor
  · rintro ⟨y, hy, hRy⟩
    obtain ⟨u, hu, hSu⟩ := (hSspec (pairWord x y)).mp hRy
    refine ⟨pairWord y u, ?_, ?_⟩
    · have hpl : (pairWord x y).length ≤ Ppair.eval x.length := by
        rw [pairWord_length]
        have ha1 := PolyBound.le_add ((PolyBound.const 2).mul PolyBound.lin)
          (p.add (PolyBound.const 2)) x.length
        have hm1 := PolyBound.eval_mul (PolyBound.const 2) PolyBound.lin x.length
        have ha2 := PolyBound.le_add p (PolyBound.const 2) x.length
        simp only [PolyBound.eval_const, PolyBound.eval_lin] at hm1 ha2
        dsimp only [Ppair]; omega
      have hu' : u.length ≤ (q.comp Ppair).eval x.length :=
        Nat.le_trans hu (Nat.le_trans (q.mono hpl) (q.eval_comp_le Ppair x.length))
      rw [pairWord_length]
      have ha1 := PolyBound.le_add ((PolyBound.const 2).mul p)
        ((q.comp Ppair).add (PolyBound.const 2)) x.length
      have hm1 := PolyBound.eval_mul (PolyBound.const 2) p x.length
      have ha2 := PolyBound.le_add (q.comp Ppair) (PolyBound.const 2) x.length
      simp only [PolyBound.eval_const] at hm1 ha2
      dsimp only [Ptotal]; omega
    · simp only [interLang, G1, G2, S', fstWord_pairWord, sndWord_pairWord, hy, hu, hSu,
        decide_true, Bool.and_self]
  · rintro ⟨w, _, h⟩
    simp only [interLang, G1, G2, S', fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
      decide_eq_true_eq] at h
    exact ⟨fstWord w, h.1.1, (hSspec (pairWord x (fstWord w))).mpr ⟨sndWord w, h.1.2, h.2⟩⟩

/-- Every `BoundedQuant k ex` language also lies in `BoundedQuant (k + 1) ex`. -/
theorem boundedQuant_mono_step :
    ∀ (k : Nat) (ex : Bool) (L : Lang), BoundedQuant k ex L → BoundedQuant (k + 1) ex L
  | 0, ex, _, h => boundedQuant_of_inP 1 ex (by cases ex <;> exact h)
  | k + 1, true, _, ⟨p, R, hR, hspec⟩ => ⟨p, R, boundedQuant_mono_step k false R hR, hspec⟩
  | k + 1, false, _, ⟨p, R, hR, hspec⟩ => ⟨p, R, boundedQuant_mono_step k true R hR, hspec⟩

/-- Universal quantifier contraction: for `k ≥ 1`, prefixing a bounded `∀` onto a
`BoundedQuant k false` relation remains in `BoundedQuant k false`. -/
theorem boundedQuant_forall_merge {k : Nat} {L R : Lang} {p : PolyBound}
    (hR : BoundedQuant (k + 1) false R)
    (hspec : ∀ x : Word, L x = true ↔ ∀ y : Word, y.length ≤ p.eval x.length → R (pairWord x y) = true) :
    BoundedQuant (k + 1) false L := by
  have hRc : BoundedQuant (k + 1) true (compLang R) := (boundedQuant_comp (k + 1) true R).mp hR
  have hLc : BoundedQuant (k + 1) true (compLang L) :=
    boundedQuant_exists_merge hRc (p := p) fun x => by
      simp only [compLang, Bool.not_eq_true']
      constructor
      · intro hLx
        by_contra hno
        have hall : ∀ y : Word, y.length ≤ p.eval x.length → R (pairWord x y) = true := by
          intro y hy
          by_contra hRy
          exact hno ⟨y, hy, Bool.eq_false_iff.mpr hRy⟩
        have hLt := (hspec x).mpr hall
        rw [hLt] at hLx; cases hLx
      · rintro ⟨y, hy, hRy⟩
        by_contra hLx
        have hLt : L x = true := by
          cases h : L x with
          | false => exact absurd h hLx
          | true => rfl
        have hRt := (hspec x).mp hLt y hy
        rw [hRt] at hRy; cases hRy
  exact (boundedQuant_comp (k + 1) true L).mpr hLc

/-- Packs a list of queries with their true oracle answers into a `pairWord`-linked trace. -/
def mkOracleTrace (A : Oracle) : List Word → Word → Word
  | [], suf => suf
  | q :: qs, suf => pairWord (pairWord q [A q]) (mkOracleTrace A qs suf)

/-- Bit-length upper bound on `mkOracleTrace A qs []`. -/
theorem mkOracleTrace_length_le (A : Oracle) (qs : List Word) (B : Nat)
    (hB : ∀ q ∈ qs, q.length ≤ B) :
    (mkOracleTrace A qs []).length ≤ qs.length * (4 * B + 10) := by
  induction qs with
  | nil => simp [mkOracleTrace]
  | cons q qs ih =>
      simp only [mkOracleTrace, List.length_cons]
      rw [pairWord_length, pairWord_length]
      have hq := hB q List.mem_cons_self
      have hrest := ih (fun u hu => hB u (List.mem_cons_of_mem q hu))
      have hmul : (qs.length + 1) * (4 * B + 10) = qs.length * (4 * B + 10) + (4 * B + 10) := by
        rw [Nat.add_mul, Nat.one_mul]
      simp only [List.length_singleton]
      omega

/-- Predicate stating that every entry in a `pairWord`-linked trace `tr` of length `≤ n`
correctly agrees with oracle `A` (`wordToBool (sndWord entry) = A (fstWord entry)`). -/
def TraceCorrectUpTo (A : Oracle) : Nat → Word → Prop
  | 0, tr => tr = []
  | n + 1, tr =>
      tr = [] ∨
      (¬tr.isEmpty ∧ wordToBool (sndWord (fstWord tr)) = A (fstWord (fstWord tr)) ∧
        TraceCorrectUpTo A n (sndWord tr))

private theorem traceCorrectUpTo_mono {A : Oracle} :
    ∀ {m n : Nat}, m ≤ n → ∀ {tr : Word}, TraceCorrectUpTo A m tr → TraceCorrectUpTo A n tr := by
  intro m
  induction m with
  | zero =>
      intro n _ tr h
      cases n with
      | zero => exact h
      | succ k => exact Or.inl h
  | succ k ih =>
      intro n hkn tr h
      cases n with
      | zero => omega
      | succ j =>
          rcases h with rfl | ⟨hne, hbit, hrest⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hne, hbit, ih (Nat.le_of_succ_le_succ hkn) hrest⟩

/-- `mkOracleTrace A qs []` satisfies `TraceCorrectUpTo A qs.length`. -/
theorem mkOracleTrace_correct (A : Oracle) (qs : List Word) :
    TraceCorrectUpTo A qs.length (mkOracleTrace A qs []) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
      refine Or.inr ⟨?_, ?_, ?_⟩
      · intro h
        have hnil := List.isEmpty_iff.mp h
        have hl := congrArg List.length hnil
        simp [mkOracleTrace] at hl
      · simp [mkOracleTrace]
      · simpa [mkOracleTrace] using ih

private theorem mkOracleTrace_append (A : Oracle) (qs₁ qs₂ : List Word) (suf : Word) :
    mkOracleTrace A (qs₁ ++ qs₂) suf = mkOracleTrace A qs₁ (mkOracleTrace A qs₂ suf) := by
  induction qs₁ with
  | nil => rfl
  | cons q qs ih => simp [mkOracleTrace, ih]

/-- Packs a replay triple `(val, remTr, ok)` into a single self-delimiting word. -/
def packReplay (r : Word × Word × Bool) : Word :=
  pairWord r.1 (pairWord r.2.1 [r.2.2])

/-- Single-step bounded loop driver for `replayCap` on `.iter` programs. -/
def replayCapIter (cap : Nat) (step : Word → Word → Word × Word × Bool) (x : Word) :
    Nat → Word × Word × Bool → Word × Word × Bool
  | 0, st => st
  | n + 1, st =>
      let st' :=
        if st.2.2 then
          let (acc', tr', oks) := step (pairWord x st.1) st.2.1
          if oks && decide (acc'.length ≤ cap) then (acc', tr', true) else ([], [], false)
        else ([], [], false)
      replayCapIter cap step x n st'

/-- Width- and iteration-capped oracle-free transcript replay `replayCap cap p x tr`:
rejects (`([], [], false)`) if any intermediate word or loop bound exceeds `cap`. Guarantees
`|v| ≤ cap` and `|rem| ≤ |tr|` unconditionally so every `p` compiles to a `PolyTimeFn`. -/
def replayCap (cap : Nat) : OracleProg → Word → Word → Word × Word × Bool
  | .const w, _, tr =>
      if w.length ≤ cap then (w, tr, true) else ([], [], false)
  | .id, x, tr =>
      if x.length ≤ cap then (x, tr, true) else ([], [], false)
  | .cons b p, x, tr =>
      let (v, tr1, ok) := replayCap cap p x tr
      if ok && decide (v.length + 1 ≤ cap) then (b :: v, tr1, true) else ([], [], false)
  | .isNil p, x, tr =>
      let (v, tr1, ok) := replayCap cap p x tr
      if ok && decide (1 ≤ cap) then ([v.isEmpty], tr1, true) else ([], [], false)
  | .head p, x, tr =>
      let (v, tr1, ok) := replayCap cap p x tr
      if ok && decide (1 ≤ cap) then ([v.headD false], tr1, true) else ([], [], false)
  | .tail p, x, tr =>
      let (v, tr1, ok) := replayCap cap p x tr
      if ok && decide (v.tail.length ≤ cap) then (v.tail, tr1, true) else ([], [], false)
  | .notB p, x, tr =>
      let (v, tr1, ok) := replayCap cap p x tr
      if ok && decide (1 ≤ cap) then ([!wordToBool v], tr1, true) else ([], [], false)
  | .andB p q, x, tr =>
      let (vp, tr1, ok1) := replayCap cap p x tr
      let (vq, tr2, ok2) := replayCap cap q x tr1
      if ok1 && ok2 && decide (1 ≤ cap) then ([wordToBool vp && wordToBool vq], tr2, true)
      else ([], [], false)
  | .escape p, x, tr =>
      let (v, tr1, ok) := replayCap cap p x tr
      let out := escapeWord v
      if ok && decide (out.length ≤ cap) then (out, tr1, true) else ([], [], false)
  | .append p q, x, tr =>
      let (vp, tr1, ok1) := replayCap cap p x tr
      let (vq, tr2, ok2) := replayCap cap q x tr1
      let out := vp ++ vq
      if ok1 && ok2 && decide (out.length ≤ cap) then (out, tr2, true) else ([], [], false)
  | .fst p, x, tr =>
      let (v, tr1, ok) := replayCap cap p x tr
      let out := fstWord v
      if ok && decide (out.length ≤ cap) then (out, tr1, true) else ([], [], false)
  | .snd p, x, tr =>
      let (v, tr1, ok) := replayCap cap p x tr
      let out := sndWord v
      if ok && decide (out.length ≤ cap) then (out, tr1, true) else ([], [], false)
  | .eqWord p q, x, tr =>
      let (vp, tr1, ok1) := replayCap cap p x tr
      let (vq, tr2, ok2) := replayCap cap q x tr1
      if ok1 && ok2 && decide (1 ≤ cap) then ([vp == vq], tr2, true) else ([], [], false)
  | .lenLe p q, x, tr =>
      let (vp, tr1, ok1) := replayCap cap p x tr
      let (vq, tr2, ok2) := replayCap cap q x tr1
      if ok1 && ok2 && decide (1 ≤ cap) then ([decide (vp.length ≤ vq.length)], tr2, true)
      else ([], [], false)
  | .comp g f, x, tr =>
      let (vf, tr1, ok1) := replayCap cap f x tr
      let (vg, tr2, ok2) := replayCap cap g vf tr1
      if ok1 && ok2 && decide (vg.length ≤ cap) then (vg, tr2, true) else ([], [], false)
  | .ite c t e, x, tr =>
      let (vc, tr1, ok1) := replayCap cap c x tr
      if wordToBool vc then
        let (vt, tr2, ok2) := replayCap cap t x tr1
        if ok1 && ok2 && decide (vt.length ≤ cap) then (vt, tr2, true) else ([], [], false)
      else
        let (ve, tr2, ok2) := replayCap cap e x tr1
        if ok1 && ok2 && decide (ve.length ≤ cap) then (ve, tr2, true) else ([], [], false)
  | .iter b i s, x, tr =>
      let (vb, tr1, ok1) := replayCap cap b x tr
      let (vi, tr2, ok2) := replayCap cap i x tr1
      if ok1 && ok2 && decide (vb.length ≤ cap) && decide (vi.length ≤ cap) then
        replayCapIter cap (replayCap cap s) x vb.length (vi, tr2, true)
      else ([], [], false)
  | .query arg, x, tr =>
      let (va, tr1, ok1) := replayCap cap arg x tr
      let entry := fstWord tr1
      let tr2 := sndWord tr1
      if ok1 && !tr1.isEmpty && (fstWord entry == va) && decide (1 ≤ cap) then
        ([wordToBool (sndWord entry)], tr2, true)
      else ([], [], false)

/-- Output and remaining-trace width invariants for `replayCap`: output length never exceeds `cap`
and remaining trace length never exceeds `tr.length`. -/
theorem replayCap_bounds (cap : Nat) (p : OracleProg) :
    ∀ (x tr : Word),
      (replayCap cap p x tr).1.length ≤ cap ∧
      (replayCap cap p x tr).2.1.length ≤ tr.length := by
  induction p with
  | const w =>
      intro x tr; simp only [replayCap]; split <;> simp_all
  | id =>
      intro x tr; simp only [replayCap]; split <;> simp_all
  | cons b p ih =>
      intro x tr; simp only [replayCap]
      obtain ⟨_, ht⟩ := ih x tr; split <;> simp_all
  | isNil p ih =>
      intro x tr; simp only [replayCap]
      obtain ⟨_, ht⟩ := ih x tr; split <;> simp_all
  | head p ih =>
      intro x tr; simp only [replayCap]
      obtain ⟨_, ht⟩ := ih x tr; split <;> simp_all
  | tail p ih =>
      intro x tr; simp only [replayCap]
      obtain ⟨_, ht⟩ := ih x tr; split <;> simp_all
  | notB p ih =>
      intro x tr; simp only [replayCap]
      obtain ⟨_, ht⟩ := ih x tr; split <;> simp_all
  | andB p q ihp ihq =>
      intro x tr; simp only [replayCap]
      obtain ⟨_, ht1⟩ := ihp x tr
      obtain ⟨_, ht2⟩ := ihq x (replayCap cap p x tr).2.1
      split
      · next hc => simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact ⟨hc.2, Nat.le_trans ht2 ht1⟩
      · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | escape p ih =>
      intro x tr; simp only [replayCap]
      obtain ⟨_, ht⟩ := ih x tr; split <;> simp_all
  | append p q ihp ihq =>
      intro x tr; simp only [replayCap]
      obtain ⟨_, ht1⟩ := ihp x tr
      obtain ⟨_, ht2⟩ := ihq x (replayCap cap p x tr).2.1
      split
      · next hc => simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact ⟨hc.2, Nat.le_trans ht2 ht1⟩
      · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | fst p ih =>
      intro x tr; simp only [replayCap]
      obtain ⟨_, ht⟩ := ih x tr; split <;> simp_all
  | snd p ih =>
      intro x tr; simp only [replayCap]
      obtain ⟨_, ht⟩ := ih x tr; split <;> simp_all
  | eqWord p q ihp ihq =>
      intro x tr; simp only [replayCap]
      obtain ⟨_, ht1⟩ := ihp x tr
      obtain ⟨_, ht2⟩ := ihq x (replayCap cap p x tr).2.1
      split
      · next hc => simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact ⟨hc.2, Nat.le_trans ht2 ht1⟩
      · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | lenLe p q ihp ihq =>
      intro x tr; simp only [replayCap]
      obtain ⟨_, ht1⟩ := ihp x tr
      obtain ⟨_, ht2⟩ := ihq x (replayCap cap p x tr).2.1
      split
      · next hc => simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact ⟨hc.2, Nat.le_trans ht2 ht1⟩
      · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | comp g f ihg ihf =>
      intro x tr; simp only [replayCap]
      obtain ⟨_, ht1⟩ := ihf x tr
      obtain ⟨_, ht2⟩ := ihg (replayCap cap f x tr).1 (replayCap cap f x tr).2.1
      split
      · next hc => simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact ⟨hc.2, Nat.le_trans ht2 ht1⟩
      · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | ite c t e ihc iht ihe =>
      intro x tr; simp only [replayCap]
      obtain ⟨_, ht1⟩ := ihc x tr
      split
      · obtain ⟨_, ht2⟩ := iht x (replayCap cap c x tr).2.1
        split
        · next hc => simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact ⟨hc.2, Nat.le_trans ht2 ht1⟩
        · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      · obtain ⟨_, ht2⟩ := ihe x (replayCap cap c x tr).2.1
        split
        · next hc => simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact ⟨hc.2, Nat.le_trans ht2 ht1⟩
        · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | iter b i s ihb ihi ihs =>
      intro x tr; simp only [replayCap]
      obtain ⟨_, ht1⟩ := ihb x tr
      obtain ⟨_, ht2⟩ := ihi x (replayCap cap b x tr).2.1
      split
      · next hcond =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have haux : ∀ (n : Nat) (st : Word × Word × Bool),
              st.1.length ≤ cap → st.2.1.length ≤ tr.length →
              (replayCapIter cap (replayCap cap s) x n st).1.length ≤ cap ∧
              (replayCapIter cap (replayCap cap s) x n st).2.1.length ≤ tr.length := by
            intro n
            induction n with
            | zero => intro st h1 h2; exact ⟨h1, h2⟩
            | succ m ihm =>
                intro st h1 h2
                simp only [replayCapIter]
                apply ihm
                · split
                  · split
                    · next hc => simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
                    · exact Nat.zero_le _
                  · exact Nat.zero_le _
                · split
                  · obtain ⟨_, hts⟩ := ihs (pairWord x st.1) st.2.1
                    split
                    · exact Nat.le_trans hts h2
                    · exact Nat.zero_le _
                  · exact Nat.zero_le _
          exact haux _ _ hcond.2 (Nat.le_trans ht2 ht1)
      · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | query arg iha =>
      intro x tr; simp only [replayCap]
      obtain ⟨_, ht⟩ := iha x tr
      have hsnd := sndWord_length_le (replayCap cap arg x tr).2.1
      split
      · next hc => simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact ⟨hc.2, Nat.le_trans hsnd ht⟩
      · exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- Direct soundness of `replayCap`: whenever `replayCap cap p x tr = (v, rem, true)` on a trace
satisfying `TraceCorrectUpTo A n tr`, `v = (runProg A p x).val` and `TraceCorrectUpTo A n rem`. -/
theorem replayCap_sound (A : Oracle) (cap : Nat) (p : OracleProg) :
    ∀ (x tr v rem : Word) (n : Nat),
      TraceCorrectUpTo A n tr →
      replayCap cap p x tr = (v, rem, true) →
      v = (runProg A p x).val ∧ TraceCorrectUpTo A n rem := by
  induction p with
  | const _ | id =>
      intro x tr v rem n htr h; simp only [replayCap] at h
      split at h
      · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, _⟩ := h; exact ⟨rfl, htr⟩
      · cases h
  | cons _ p ih | isNil p ih | head p ih | tail p ih | notB p ih | escape p ih | fst p ih | snd p ih =>
      intro x tr v rem n htr h; simp only [replayCap] at h
      rcases h1 : replayCap cap p x tr with ⟨vp, tr1, ok1⟩
      rw [h1] at h; split at h
      · next hc =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, _⟩ := h
          obtain ⟨hvp, htr1⟩ := ih x tr vp tr1 n htr (hc.1 ▸ h1)
          exact ⟨by simp [runProg, hvp], htr1⟩
      · cases h
  | andB p q ihp ihq | append p q ihp ihq | eqWord p q ihp ihq | lenLe p q ihp ihq =>
      intro x tr v rem n htr h; simp only [replayCap] at h
      rcases h1 : replayCap cap p x tr with ⟨vp, tr1, ok1⟩
      rcases h2 : replayCap cap q x tr1 with ⟨vq, tr2, ok2⟩
      rw [h1, h2] at h; split at h
      · next hc =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, _⟩ := h
          obtain ⟨hvp, htr1⟩ := ihp x tr vp tr1 n htr (hc.1.1 ▸ h1)
          obtain ⟨hvq, htr2⟩ := ihq x tr1 vq tr2 n htr1 (hc.1.2 ▸ h2)
          exact ⟨by simp [runProg, hvp, hvq], htr2⟩
      · cases h
  | comp g f ihg ihf =>
      intro x tr v rem n htr h; simp only [replayCap] at h
      rcases h1 : replayCap cap f x tr with ⟨vf, tr1, ok1⟩
      rcases h2 : replayCap cap g vf tr1 with ⟨vg, tr2, ok2⟩
      rw [h1, h2] at h; split at h
      · next hc =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, _⟩ := h
          obtain ⟨hvf, htr1⟩ := ihf x tr vf tr1 n htr (hc.1.1 ▸ h1)
          obtain ⟨hvg, htr2⟩ := ihg vf tr1 vg tr2 n htr1 (hc.1.2 ▸ h2)
          exact ⟨by simp [runProg, hvf, hvg], htr2⟩
      · cases h
  | ite c t e ihc iht ihe =>
      intro x tr v rem n htr h; simp only [replayCap] at h
      rcases h1 : replayCap cap c x tr with ⟨vc, tr1, ok1⟩
      rw [h1] at h
      by_cases hct : wordToBool vc = true
      · simp only [hct, ↓reduceIte] at h
        rcases h2 : replayCap cap t x tr1 with ⟨vt, tr2, ok2⟩
        rw [h2] at h; split at h
        · next hc =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, _⟩ := h
            obtain ⟨hvc, htr1⟩ := ihc x tr vc tr1 n htr (hc.1.1 ▸ h1)
            obtain ⟨hvt, htr2⟩ := iht x tr1 vt tr2 n htr1 (hc.1.2 ▸ h2)
            exact ⟨by simp [runProg, ← hvc, hct, hvt], htr2⟩
        · cases h
      · have hcf : wordToBool vc = false := Bool.eq_false_iff.mpr hct
        simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h
        rcases h2 : replayCap cap e x tr1 with ⟨ve, tr2, ok2⟩
        rw [h2] at h; split at h
        · next hc =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, _⟩ := h
            obtain ⟨hvc, htr1⟩ := ihc x tr vc tr1 n htr (hc.1.1 ▸ h1)
            obtain ⟨hve, htr2⟩ := ihe x tr1 ve tr2 n htr1 (hc.1.2 ▸ h2)
            exact ⟨by simp [runProg, ← hvc, hcf, hve], htr2⟩
        · cases h
  | iter b i s ihb ihi ihs =>
      intro x tr v rem n htr h; simp only [replayCap] at h
      rcases h1 : replayCap cap b x tr with ⟨vb, tr1, ok1⟩
      rcases h2 : replayCap cap i x tr1 with ⟨vi, tr2, ok2⟩
      rw [h1, h2] at h
      split at h
      · next hc =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨⟨⟨rfl, rfl⟩, _⟩, _⟩ := hc
          obtain ⟨hvb, htr1⟩ := ihb x tr vb tr1 n htr h1
          obtain ⟨hvi, htr2⟩ := ihi x tr1 vi tr2 n htr1 h2
          have hfalse : ∀ (k : Nat),
              (replayCapIter cap (replayCap cap s) x k ([], [], false)).2.2 = false := by
            intro k; induction k with
            | zero => rfl
            | succ j ihj => simp only [replayCapIter, Bool.false_eq_true, ↓reduceIte]; exact ihj
          have hloop : ∀ (m : Nat) (acc : ProgResult) (trc : Word),
              TraceCorrectUpTo A n trc →
              replayCapIter cap (replayCap cap s) x m (acc.val, trc, true) = (v, rem, true) →
              v = (runRepeat (runProg A s) x m acc).val ∧ TraceCorrectUpTo A n rem := by
            intro m
            induction m with
            | zero =>
                intro acc trc htc hl
                simp only [replayCapIter, Prod.mk.injEq] at hl
                obtain ⟨rfl, rfl, _⟩ := hl
                exact ⟨rfl, htc⟩
            | succ j ihj =>
                intro acc trc htc hl
                simp only [replayCapIter, ↓reduceIte] at hl
                rcases hs1 : replayCap cap s (pairWord x acc.val) trc with ⟨acc', tr', oks⟩
                rw [hs1] at hl
                split at hl
                · next hcs =>
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcs
                    obtain ⟨hvs, htrs⟩ := ihs (pairWord x acc.val) trc acc' tr' n htc (hcs.1 ▸ hs1)
                    simp only [runRepeat]
                    exact ihj
                      { val := (runProg A s (pairWord x acc.val)).val
                        steps := acc.steps + (runProg A s (pairWord x acc.val)).steps +
                          2 * x.length + acc.val.length + 2
                        maxSpace := max (max acc.maxSpace (pairWord x acc.val).length)
                          (runProg A s (pairWord x acc.val)).maxSpace
                        queries := acc.queries ++ (runProg A s (pairWord x acc.val)).queries }
                      tr' htrs (by simpa [hvs] using hl)
                · have hf := hfalse j; rw [hl] at hf; cases hf
          simp only [runProg, ← hvb]
          exact hloop vb.length
            ⟨(runProg A i x).val, (runProg A b x).steps + (runProg A i x).steps + 1,
              max (runProg A b x).maxSpace (runProg A i x).maxSpace,
              (runProg A b x).queries ++ (runProg A i x).queries⟩ tr2 htr2 (by simpa [hvi] using h)
      · cases h
  | query arg iha =>
      intro x tr v rem n htr h; simp only [replayCap] at h
      rcases h1 : replayCap cap arg x tr with ⟨va, tr1, ok1⟩
      rw [h1] at h; split at h
      · next hc =>
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hc
          simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, _⟩ := h
          obtain ⟨hva, htr1⟩ := iha x tr va tr1 n htr (hc.1.1.1 ▸ h1)
          cases n with
          | zero =>
              simp only [TraceCorrectUpTo] at htr1
              subst htr1; simp at hc
          | succ m =>
              rcases htr1 with rfl | ⟨_, hbit, hrest⟩
              · simp at hc
              · refine ⟨?_, traceCorrectUpTo_mono (Nat.le_succ m) hrest⟩
                simp only [runProg, ← hva, ← hc.1.2, hbit]
      · cases h

private theorem runRepeat_steps_ge_local (f : Word → ProgResult) (x : Word) :
    ∀ (n : Nat) (acc : ProgResult), acc.steps ≤ (runRepeat f x n acc).steps
  | 0, _ => Nat.le_refl _
  | n + 1, acc => by
      simp only [runRepeat]
      exact Nat.le_trans (by dsimp only; omega) (runRepeat_steps_ge_local f x n _)

private theorem runRepeat_queries_prefix (f : Word → ProgResult) (x : Word) :
    ∀ (n : Nat) (acc : ProgResult),
      ∃ rest : List Word, (runRepeat f x n acc).queries = acc.queries ++ rest
  | 0, acc => ⟨[], by simp [runRepeat]⟩
  | n + 1, acc => by
      simp only [runRepeat]
      obtain ⟨rest, hrest⟩ := runRepeat_queries_prefix f x n
        { val := (f (pairWord x acc.val)).val
          steps := acc.steps + (f (pairWord x acc.val)).steps + 2 * x.length + acc.val.length + 2
          maxSpace := max (max acc.maxSpace (pairWord x acc.val).length) (f (pairWord x acc.val)).maxSpace
          queries := acc.queries ++ (f (pairWord x acc.val)).queries }
      exact ⟨(f (pairWord x acc.val)).queries ++ rest, by simpa [List.append_assoc] using hrest⟩

/-- Completeness of `replayCap`: whenever `x.length + (runProg A p x).steps ≤ cap`,
replaying the true oracle trace succeeds identically to `replayEval`. -/
theorem replayCap_complete (A : Oracle) (cap : Nat) (p : OracleProg) :
    ∀ (x suf : Word),
      x.length + (runProg A p x).steps ≤ cap →
      replayCap cap p x (mkOracleTrace A (runProg A p x).queries suf) =
        ((runProg A p x).val, suf, true) := by
  induction p with
  | const w =>
      intro x suf hcap
      simp only [runProg] at hcap
      simp only [replayCap, runProg, mkOracleTrace, show w.length ≤ cap by omega, ↓reduceIte]
  | id =>
      intro x suf hcap
      simp only [runProg] at hcap
      simp only [replayCap, runProg, mkOracleTrace, show x.length ≤ cap by omega, ↓reduceIte]
  | cons b p ih =>
      intro x suf hcap
      have hv := runProg_val_length_le A p x
      simp only [runProg] at hcap ⊢
      simp only [replayCap, ih x suf (by omega), Bool.true_and,
        show (runProg A p x).val.length + 1 ≤ cap by omega, decide_true, ↓reduceIte]
  | isNil p ih =>
      intro x suf hcap
      simp only [runProg] at hcap ⊢
      have h1 : 1 ≤ cap := by omega
      simp [replayCap, ih x suf (by omega), h1]
  | head p ih =>
      intro x suf hcap
      simp only [runProg] at hcap ⊢
      have h1 : 1 ≤ cap := by omega
      simp [replayCap, ih x suf (by omega), h1]
  | tail p ih =>
      intro x suf hcap
      have hv := runProg_val_length_le A p x
      simp only [runProg] at hcap ⊢
      have ht : (runProg A p x).val.tail.length ≤ cap := by
        cases h : (runProg A p x).val with
        | nil => simp
        | cons _ tl =>
            have hl : tl.length + 1 = (runProg A p x).val.length := by simp [h]
            simp; omega
      simp only [replayCap, ih x suf (by omega), ht, Bool.true_and, decide_true, ↓reduceIte]
  | notB p ih =>
      intro x suf hcap
      simp only [runProg] at hcap ⊢
      have h1 : 1 ≤ cap := by omega
      simp only [replayCap, ih x suf (by omega), h1, Bool.true_and, decide_true, ↓reduceIte]
  | andB p q ihp ihq =>
      intro x suf hcap
      simp only [runProg] at hcap ⊢
      have h1 : 1 ≤ cap := by omega
      simp only [replayCap, mkOracleTrace_append, ihp x _ (by omega), ihq x _ (by omega), h1,
        Bool.and_self, decide_true, ↓reduceIte]
  | escape p ih =>
      intro x suf hcap
      have hv := runProg_val_length_le A p x
      simp only [runProg] at hcap ⊢
      have he : (escapeWord (runProg A p x).val).length ≤ cap := by
        rw [escapeWord_length]; omega
      simp only [replayCap, ih x suf (by omega), he, Bool.true_and, decide_true, ↓reduceIte]
  | append p q ihp ihq =>
      intro x suf hcap
      have hvp := runProg_val_length_le A p x
      have hvq := runProg_val_length_le A q x
      simp only [runProg] at hcap ⊢
      have ha : ((runProg A p x).val ++ (runProg A q x).val).length ≤ cap := by
        rw [List.length_append]; omega
      simp only [replayCap, mkOracleTrace_append, ihp x _ (by omega), ihq x _ (by omega), ha,
        Bool.and_self, decide_true, ↓reduceIte]
  | fst p ih =>
      intro x suf hcap
      have hv := runProg_val_length_le A p x
      have hf := fstWord_length_le (runProg A p x).val
      simp only [runProg] at hcap ⊢
      have hle : (fstWord (runProg A p x).val).length ≤ cap := by omega
      simp [replayCap, ih x suf (by omega), hle]
  | snd p ih =>
      intro x suf hcap
      have hv := runProg_val_length_le A p x
      have hs := sndWord_length_le (runProg A p x).val
      simp only [runProg] at hcap ⊢
      have hle : (sndWord (runProg A p x).val).length ≤ cap := by omega
      simp [replayCap, ih x suf (by omega), hle]
  | eqWord p q ihp ihq =>
      intro x suf hcap
      simp only [runProg] at hcap ⊢
      have h1 : 1 ≤ cap := by omega
      simp only [replayCap, mkOracleTrace_append, ihp x _ (by omega), ihq x _ (by omega), h1,
        Bool.and_self, decide_true, ↓reduceIte]
  | lenLe p q ihp ihq =>
      intro x suf hcap
      simp only [runProg] at hcap ⊢
      have h1 : 1 ≤ cap := by omega
      simp only [replayCap, mkOracleTrace_append, ihp x _ (by omega), ihq x _ (by omega), h1,
        Bool.and_self, decide_true, ↓reduceIte]
  | comp g f ihg ihf =>
      intro x suf hcap
      have hvf := runProg_val_length_le A f x
      have hvg := runProg_val_length_le A g (runProg A f x).val
      simp only [runProg] at hcap ⊢
      have hg_cap : (runProg A f x).val.length + (runProg A g (runProg A f x).val).steps ≤ cap := by
        omega
      have hg_v : (runProg A g (runProg A f x).val).val.length ≤ cap := by omega
      simp only [replayCap, mkOracleTrace_append, ihf x _ (by omega), ihg _ _ hg_cap, hg_v,
        Bool.and_self, decide_true, ↓reduceIte]
  | ite c t e ihc iht ihe =>
      intro x suf hcap
      simp only [runProg] at hcap ⊢
      by_cases hct : wordToBool (runProg A c x).val = true
      · simp only [hct, ↓reduceIte] at hcap ⊢
        have hvt := runProg_val_length_le A t x
        simp only [replayCap, mkOracleTrace_append, ihc x _ (by omega), hct, ↓reduceIte,
          iht x _ (by omega), show (runProg A t x).val.length ≤ cap by omega,
          Bool.and_self, decide_true]
      · have hcf : wordToBool (runProg A c x).val = false := Bool.eq_false_iff.mpr hct
        simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hcap ⊢
        have hve := runProg_val_length_le A e x
        simp only [replayCap, mkOracleTrace_append, ihc x _ (by omega), hcf, Bool.false_eq_true,
          ↓reduceIte, ihe x _ (by omega), show (runProg A e x).val.length ≤ cap by omega,
          Bool.and_self, decide_true]
  | iter b i s ihb ihi ihs =>
      intro x suf hcap
      simp only [runProg] at hcap ⊢
      let initAcc : ProgResult :=
        ⟨(runProg A i x).val, (runProg A b x).steps + (runProg A i x).steps + 1,
          max (runProg A b x).maxSpace (runProg A i x).maxSpace,
          (runProg A b x).queries ++ (runProg A i x).queries⟩
      have hinit_ge : initAcc.steps ≤
          (runRepeat (runProg A s) x (runProg A b x).val.length initAcc).steps :=
        runRepeat_steps_ge_local (runProg A s) x _ _
      have hvb := runProg_val_length_le A b x
      have hvi := runProg_val_length_le A i x
      have hb_cap : x.length + (runProg A b x).steps ≤ cap := by dsimp only [initAcc] at hinit_ge; omega
      have hi_cap : x.length + (runProg A i x).steps ≤ cap := by dsimp only [initAcc] at hinit_ge; omega
      have hvb_le : (runProg A b x).val.length ≤ cap := by omega
      have hvi_le : (runProg A i x).val.length ≤ cap := by omega
      obtain ⟨rest0, hrest0⟩ := runRepeat_queries_prefix (runProg A s) x (runProg A b x).val.length initAcc
      have hqeq : (runRepeat (runProg A s) x (runProg A b x).val.length initAcc).queries =
          (runProg A b x).queries ++ ((runProg A i x).queries ++ rest0) := by
        rw [hrest0]; simp [initAcc, List.append_assoc]
      have hloop : ∀ (n : Nat) (acc : ProgResult) (rest : List Word),
          (runRepeat (runProg A s) x n acc).queries = acc.queries ++ rest →
          x.length + (runRepeat (runProg A s) x n acc).steps ≤ cap →
          replayCapIter cap (replayCap cap s) x n (acc.val, mkOracleTrace A rest suf, true) =
            ((runRepeat (runProg A s) x n acc).val, suf, true) := by
        intro n
        induction n with
        | zero =>
            intro acc rest hq _
            have hr : rest = [] := by
              simp only [runRepeat] at hq
              have h := congrArg List.length hq
              simp only [List.length_append] at h
              exact List.eq_nil_of_length_eq_zero (by omega)
            subst hr; rfl
        | succ m ihm =>
            intro acc rest hq hmc
            simp only [runRepeat] at hq hmc ⊢
            let nextAcc : ProgResult :=
              { val := (runProg A s (pairWord x acc.val)).val
                steps := acc.steps + (runProg A s (pairWord x acc.val)).steps +
                  2 * x.length + acc.val.length + 2
                maxSpace := max (max acc.maxSpace (pairWord x acc.val).length)
                  (runProg A s (pairWord x acc.val)).maxSpace
                queries := acc.queries ++ (runProg A s (pairWord x acc.val)).queries }
            obtain ⟨rest', hrest'⟩ := runRepeat_queries_prefix (runProg A s) x m nextAcc
            have hrest_eq : rest = (runProg A s (pairWord x acc.val)).queries ++ rest' := by
              have h1 : acc.queries ++ rest = acc.queries ++ ((runProg A s (pairWord x acc.val)).queries ++ rest') := by
                rw [← hq, hrest']; simp [nextAcc, List.append_assoc]
              exact List.append_cancel_left h1
            have hnext_ge : nextAcc.steps ≤ (runRepeat (runProg A s) x m nextAcc).steps :=
              runRepeat_steps_ge_local (runProg A s) x m nextAcc
            have hsc : (pairWord x acc.val).length + (runProg A s (pairWord x acc.val)).steps ≤ cap := by
              rw [pairWord_length]; dsimp only [nextAcc] at hnext_ge; omega
            have hsv : (runProg A s (pairWord x acc.val)).val.length ≤ cap :=
              Nat.le_trans (runProg_val_length_le A s (pairWord x acc.val)) hsc
            simp only [replayCapIter, ↓reduceIte]
            rw [hrest_eq, mkOracleTrace_append, ihs (pairWord x acc.val) _ hsc]
            simp only [hsv, Bool.true_and, decide_true, ↓reduceIte]
            exact ihm nextAcc rest' hrest' hmc
      rw [hqeq, mkOracleTrace_append]
      unfold replayCap
      rw [ihb x _ hb_cap]
      dsimp only
      rw [mkOracleTrace_append, ihi x _ hi_cap]
      simp only [hvb_le, hvi_le, Bool.and_self, decide_true, ↓reduceIte]
      exact hloop (runProg A b x).val.length initAcc rest0 hrest0 hcap
  | query arg iha =>
      intro x suf hcap
      simp only [runProg] at hcap ⊢
      have h1 : 1 ≤ cap := by omega
      have hne : (pairWord (pairWord (runProg A arg x).val [A (runProg A arg x).val]) suf).isEmpty = false := by
        cases h : pairWord (pairWord (runProg A arg x).val [A (runProg A arg x).val]) suf with
        | nil => have hl := congrArg List.length h; simp at hl
        | cons _ _ => rfl
      simp only [replayCap, mkOracleTrace_append, iha x _ (by omega), mkOracleTrace,
        fstWord_pairWord, sndWord_pairWord, hne, Bool.not_false, beq_self_eq_true, h1,
        decide_true, Bool.and_self, ↓reduceIte, wordToBool_singleton]

/-- **Polynomial-Time Realizability of `replayCap`:**
For every fixed `p : OracleProg`, the capped transcript-replay function taking
`pairWord capWord (pairWord x tr)` to `packReplay (replayCap capWord.length p x tr)` is
`PolyTimeFn`. -/
theorem polyTimeFn_replayCap (p : OracleProg) :
    PolyTimeFn (fun z => packReplay (replayCap (fstWord z).length p
      (fstWord (sndWord z)) (sndWord (sndWord z)))) := by
  have hcap : PolyTimeFn (fun z => fstWord z) := polyTimeFn_fst
  have hx : PolyTimeFn (fun z => fstWord (sndWord z)) := polyTimeFn_comp polyTimeFn_fst polyTimeFn_snd
  have htr : PolyTimeFn (fun z => sndWord (sndWord z)) := polyTimeFn_comp polyTimeFn_snd polyTimeFn_snd
  have hfail : PolyTimeFn (fun _ : Word => packReplay ([], [], false)) :=
    polyTimeFn_const (packReplay ([], [], false))
  have hUn : ∀ {g : Word → Word × Word × Bool} {op : Word → Word},
      PolyTimeFn (fun z => packReplay (g z)) → PolyTimeFn op →
      PolyTimeFn (fun z =>
        let r := g z; let out := op r.1
        packReplay (if r.2.2 && decide (out.length ≤ (fstWord z).length) then (out, r.2.1, true)
          else ([], [], false))) := by
    intro g op hg hop
    have hv := polyTimeFn_comp hop (polyTimeFn_comp polyTimeFn_fst hg)
    have ht := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd hg)
    have ho := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd hg)
    exact polyTimeFn_of_eq
      (polyTimeFn_ite (polyTimeFn_andB ho (polyTimeFn_lenLe hv hcap))
        (polyTimeFn_pair hv (polyTimeFn_pair ht (polyTimeFn_const [true]))) hfail) fun z => by
      simp only [packReplay, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton]; split <;> rfl
  have hBin : ∀ {g₁ : Word → Word × Word × Bool} {g₂ : Word → Word × Word × Bool}
      {op : Word → Word},
      PolyTimeFn (fun z => packReplay (g₁ z)) →
      PolyTimeFn (fun z => packReplay (g₂ z)) → PolyTimeFn op →
      PolyTimeFn (fun z =>
        let r1 := g₁ z
        let r2 := g₂ (pairWord (fstWord z) (pairWord (fstWord (sndWord z)) r1.2.1))
        let out := op (pairWord r1.1 r2.1)
        packReplay (if r1.2.2 && r2.2.2 && decide (out.length ≤ (fstWord z).length) then
          (out, r2.2.1, true) else ([], [], false))) := by
    intro g₁ g₂ op hg₁ hg₂ hop
    have vp := polyTimeFn_comp polyTimeFn_fst hg₁
    have tr1 := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd hg₁)
    have ok1 := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd hg₁)
    have rq := polyTimeFn_comp hg₂ (polyTimeFn_pair hcap (polyTimeFn_pair hx tr1))
    have vq := polyTimeFn_comp polyTimeFn_fst rq
    have tr2 := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd rq)
    have ok2 := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd rq)
    have vo := polyTimeFn_comp hop (polyTimeFn_pair vp vq)
    exact polyTimeFn_of_eq
      (polyTimeFn_ite (polyTimeFn_andB (polyTimeFn_andB ok1 ok2) (polyTimeFn_lenLe vo hcap))
        (polyTimeFn_pair vo (polyTimeFn_pair tr2 (polyTimeFn_const [true]))) hfail) fun z => by
      simp only [packReplay, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton]; split <;> rfl
  induction p with
  | const w =>
      exact polyTimeFn_of_eq (polyTimeFn_ite (polyTimeFn_lenLe (polyTimeFn_const w) hcap)
        (polyTimeFn_pair (polyTimeFn_const w) (polyTimeFn_pair htr (polyTimeFn_const [true]))) hfail)
        fun z => by simp only [replayCap, packReplay, wordToBool_singleton, decide_eq_true_eq]; split <;> rfl
  | id =>
      exact polyTimeFn_of_eq (polyTimeFn_ite (polyTimeFn_lenLe hx hcap)
        (polyTimeFn_pair hx (polyTimeFn_pair htr (polyTimeFn_const [true]))) hfail)
        fun z => by simp only [replayCap, packReplay, wordToBool_singleton, decide_eq_true_eq]; split <;> rfl
  | cons b p ih =>
      exact polyTimeFn_of_eq (hUn ih (polyTimeFn_cons b polyTimeFn_id)) fun z => by
        simp [replayCap]
  | isNil p ih =>
      exact polyTimeFn_of_eq (hUn ih (polyTimeFn_isNil polyTimeFn_id)) fun z => by
        simp [replayCap]
  | head p ih =>
      exact polyTimeFn_of_eq (hUn ih (polyTimeFn_head polyTimeFn_id)) fun z => by
        simp [replayCap]
  | tail p ih =>
      exact polyTimeFn_of_eq (hUn ih (polyTimeFn_tail polyTimeFn_id)) fun z => by simp [replayCap]
  | notB p ih =>
      exact polyTimeFn_of_eq (hUn ih (polyTimeFn_notB polyTimeFn_id)) fun z => by
        simp [replayCap]
  | andB p q ihp ihq =>
      exact polyTimeFn_of_eq (hBin ihp ihq (polyTimeFn_andB polyTimeFn_fst polyTimeFn_snd)) fun z => by
        simp [replayCap]
  | escape p ih =>
      exact polyTimeFn_of_eq (hUn ih (polyTimeFn_escape polyTimeFn_id)) fun z => by simp [replayCap]
  | append p q ihp ihq =>
      exact polyTimeFn_of_eq (hBin ihp ihq (polyTimeFn_append polyTimeFn_fst polyTimeFn_snd)) fun z => by
        simp [replayCap]
  | fst p ih =>
      exact polyTimeFn_of_eq (hUn ih polyTimeFn_fst) fun z => by simp [replayCap]
  | snd p ih =>
      exact polyTimeFn_of_eq (hUn ih polyTimeFn_snd) fun z => by simp [replayCap]
  | eqWord p q ihp ihq =>
      exact polyTimeFn_of_eq (hBin ihp ihq (polyTimeFn_eqWord polyTimeFn_fst polyTimeFn_snd)) fun z => by
        simp [replayCap]
  | lenLe p q ihp ihq =>
      exact polyTimeFn_of_eq (hBin ihp ihq (polyTimeFn_lenLe polyTimeFn_fst polyTimeFn_snd)) fun z => by
        simp [replayCap]
  | comp g f ihg ihf =>
      have vf := polyTimeFn_comp polyTimeFn_fst ihf
      have tr1 := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd ihf)
      have ok1 := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd ihf)
      have rg := polyTimeFn_comp ihg (polyTimeFn_pair hcap (polyTimeFn_pair vf tr1))
      have vg := polyTimeFn_comp polyTimeFn_fst rg
      have tr2 := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd rg)
      have ok2 := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd rg)
      refine polyTimeFn_of_eq
        (polyTimeFn_ite
          (polyTimeFn_andB (polyTimeFn_andB ok1 ok2) (polyTimeFn_lenLe vg hcap))
          (polyTimeFn_pair vg (polyTimeFn_pair tr2 (polyTimeFn_const [true])))
          hfail) fun z => ?_
      simp only [replayCap, packReplay, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton]
      split <;> rfl
  | ite c t e ihc iht ihe =>
      have vc := polyTimeFn_comp polyTimeFn_fst ihc
      have tr1 := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd ihc)
      have ok1 := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd ihc)
      have rt := polyTimeFn_comp iht (polyTimeFn_pair hcap (polyTimeFn_pair hx tr1))
      have vt := polyTimeFn_comp polyTimeFn_fst rt
      have trt := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd rt)
      have okt := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd rt)
      have re := polyTimeFn_comp ihe (polyTimeFn_pair hcap (polyTimeFn_pair hx tr1))
      have ve := polyTimeFn_comp polyTimeFn_fst re
      have tre := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd re)
      have oke := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd re)
      have armT := polyTimeFn_ite
        (polyTimeFn_andB (polyTimeFn_andB ok1 okt) (polyTimeFn_lenLe vt hcap))
        (polyTimeFn_pair vt (polyTimeFn_pair trt (polyTimeFn_const [true]))) hfail
      have armE := polyTimeFn_ite
        (polyTimeFn_andB (polyTimeFn_andB ok1 oke) (polyTimeFn_lenLe ve hcap))
        (polyTimeFn_pair ve (polyTimeFn_pair tre (polyTimeFn_const [true]))) hfail
      refine polyTimeFn_of_eq (polyTimeFn_ite vc armT armE) fun z => ?_
      simp only [replayCap, packReplay, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton]
      split <;> (split <;> rfl)
  | iter b i s ihb ihi ihs =>
      have vb := polyTimeFn_comp polyTimeFn_fst ihb
      have tr1 := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd ihb)
      have ok1 := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd ihb)
      have ri := polyTimeFn_comp ihi (polyTimeFn_pair hcap (polyTimeFn_pair hx tr1))
      have vi := polyTimeFn_comp polyTimeFn_fst ri
      have tr2 := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd ri)
      have ok2 := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd ri)
      -- Step function on `pairWord z acc` where `acc = packReplay (stVal, stTr, stOk)`:
      let stepFn : Word → Word := fun u =>
        let z := fstWord u
        let st := sndWord u
        let capW := fstWord z
        let xW := fstWord (sndWord z)
        let stVal := fstWord st
        let stTr := fstWord (sndWord st)
        let stOk := wordToBool (sndWord (sndWord st))
        if stOk then
          let r := replayCap capW.length s (pairWord xW stVal) stTr
          if r.2.2 && decide (r.1.length ≤ capW.length) then packReplay (r.1, r.2.1, true)
          else packReplay ([], [], false)
        else packReplay ([], [], false)
      have hstepFn : PolyTimeFn stepFn := by
        have uz := polyTimeFn_fst
        have ust := polyTimeFn_snd
        have ucap := polyTimeFn_comp polyTimeFn_fst uz
        have ux := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd uz)
        have uval := polyTimeFn_comp polyTimeFn_fst ust
        have utr := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd ust)
        have uok := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd ust)
        have rcall := polyTimeFn_comp ihs (polyTimeFn_pair ucap (polyTimeFn_pair (polyTimeFn_pair ux uval) utr))
        have rval := polyTimeFn_comp polyTimeFn_fst rcall
        have rtr := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd rcall)
        have rok := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd rcall)
        exact polyTimeFn_of_eq
          (polyTimeFn_ite uok
            (polyTimeFn_ite (polyTimeFn_andB rok (polyTimeFn_lenLe rval ucap))
              (polyTimeFn_pair rval (polyTimeFn_pair rtr (polyTimeFn_const [true])))
              (polyTimeFn_const (packReplay ([], [], false))))
            (polyTimeFn_const (packReplay ([], [], false)))) fun u => by
          simp only [stepFn, packReplay, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton]
      -- Bounded loop: bound is `if ok1 && ok2 && |vb| ≤ |cap| && |vi| ≤ |cap| then vb else []`.
      let condFn : Word → Word := fun z =>
        let r1 := replayCap (fstWord z).length b (fstWord (sndWord z)) (sndWord (sndWord z))
        let r2 := replayCap (fstWord z).length i (fstWord (sndWord z)) r1.2.1
        [r1.2.2 && r2.2.2 && decide (r1.1.length ≤ (fstWord z).length) &&
          decide (r2.1.length ≤ (fstWord z).length)]
      have hcondFn : PolyTimeFn condFn := by
        refine polyTimeFn_of_eq
          (polyTimeFn_andB
            (polyTimeFn_andB (polyTimeFn_andB ok1 ok2) (polyTimeFn_lenLe vb hcap))
            (polyTimeFn_lenLe vi hcap)) fun z => ?_
        simp [condFn, packReplay]
      let boundFn : Word → Word := fun z =>
        if wordToBool (condFn z) then (replayCap (fstWord z).length b (fstWord (sndWord z)) (sndWord (sndWord z))).1
        else []
      let initFn : Word → Word := fun z =>
        if wordToBool (condFn z) then
          let r1 := replayCap (fstWord z).length b (fstWord (sndWord z)) (sndWord (sndWord z))
          let r2 := replayCap (fstWord z).length i (fstWord (sndWord z)) r1.2.1
          packReplay (r2.1, r2.2.1, true)
        else packReplay ([], [], false)
      have hboundFn : PolyTimeFn boundFn :=
        polyTimeFn_of_eq (polyTimeFn_ite hcondFn vb (polyTimeFn_const [])) fun z => by
          simp [boundFn, packReplay]
      have hinitFn : PolyTimeFn initFn :=
        polyTimeFn_of_eq (polyTimeFn_ite hcondFn
          (polyTimeFn_pair vi (polyTimeFn_pair tr2 (polyTimeFn_const [true]))) hfail) fun z => by
          simp [initFn, packReplay]
      -- Width invariant: `packReplay (v, rem, ok)` has length ≤ `2 * |cap| + 2 * |tr| + 10 ≤ 4 * |z| + 10`!
      let Mbound : PolyBound := ((PolyBound.const 4).mul PolyBound.lin).add (PolyBound.const 10)
      have hM_ge : ∀ z : Word, 4 * z.length + 10 ≤ Mbound.eval z.length := by
        intro z
        have ha := PolyBound.le_add ((PolyBound.const 4).mul PolyBound.lin) (PolyBound.const 10) z.length
        have hm := PolyBound.eval_mul (PolyBound.const 4) PolyBound.lin z.length
        simp only [PolyBound.eval_const, PolyBound.eval_lin] at ha hm
        dsimp only [Mbound]; omega
      -- Wait: in `stepFn`, if `|acc| ≤ M`, `|stTr|` could be up to `M`, so `replayCap` only shrinks `|stTr|`!
      -- Thus if `|stTr| ≤ |z|`? Even simpler: check `|stTr| ≤ M` directly — `2*|cap| + 2*|stTr| + 5` might grow by 2x
      -- UNLESS we track `|stVal| ≤ |cap|` and `|stTr| ≤ |tr|` (which is preserved by `stepFn`!)!
      -- In `polyTimeFn_iter_bounded`, `hstep` only gets `acc.length ≤ M`, so clamp `stTr` with `lenLe stTr tr`!
      let stepClamped : Word → Word := fun u =>
        let z := fstWord u
        let st := sndWord u
        if decide ((fstWord (sndWord st)).length ≤ (sndWord (sndWord z)).length) then stepFn u
        else packReplay ([], [], false)
      have hstepClamped : PolyTimeFn stepClamped := by
        have ust := polyTimeFn_snd
        have uz := polyTimeFn_fst
        have utr := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd ust)
        have uztr := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd uz)
        exact polyTimeFn_of_eq
          (polyTimeFn_ite (polyTimeFn_lenLe utr uztr) hstepFn
            (polyTimeFn_const (packReplay ([], [], false)))) fun u => by
          simp only [stepClamped, wordToBool_singleton]
      have hloopPT : PolyTimeFn (fun z => iterFn stepClamped z (boundFn z).length (initFn z)) := by
        refine polyTimeFn_iter_bounded Mbound hboundFn hinitFn hstepClamped ?_ ?_
        · intro z
          have hfl := fstWord_length_le z
          have hsl := sndWord_length_le z
          have htrl := Nat.le_trans (sndWord_length_le (sndWord z)) hsl
          have h1 := (replayCap_bounds (fstWord z).length b (fstWord (sndWord z)) (sndWord (sndWord z))).2
          have h2 := replayCap_bounds (fstWord z).length i (fstWord (sndWord z))
            (replayCap (fstWord z).length b (fstWord (sndWord z)) (sndWord (sndWord z))).2.1
          have hMg := hM_ge z
          simp only [initFn]
          split
          · simp only [packReplay, pairWord_length, List.length_singleton]; omega
          · simp only [packReplay, pairWord_length, List.length_nil, List.length_singleton]; omega
        · intro z acc _
          have hfl := fstWord_length_le z
          have hsl := sndWord_length_le z
          have htrl := Nat.le_trans (sndWord_length_le (sndWord z)) hsl
          have hMg := hM_ge z
          simp only [stepClamped, fstWord_pairWord, sndWord_pairWord]
          split
          · next htle =>
              simp only [decide_eq_true_eq] at htle
              simp only [stepFn, fstWord_pairWord, sndWord_pairWord]
              split
              · have hb := replayCap_bounds (fstWord z).length s
                  (pairWord (fstWord (sndWord z)) (fstWord acc)) (fstWord (sndWord acc))
                split
                · simp only [packReplay, pairWord_length, List.length_singleton]; omega
                · simp only [packReplay, pairWord_length, List.length_nil, List.length_singleton]; omega
              · simp only [packReplay, pairWord_length, List.length_nil, List.length_singleton]; omega
          · simp only [packReplay, pairWord_length, List.length_nil, List.length_singleton]; omega
      refine polyTimeFn_of_eq hloopPT fun z => ?_
      simp only [replayCap]
      let cap := (fstWord z).length
      let x := fstWord (sndWord z)
      let tr := sndWord (sndWord z)
      let r1 := replayCap cap b x tr
      let r2 := replayCap cap i x r1.2.1
      have htr2_le : r2.2.1.length ≤ tr.length :=
        Nat.le_trans (replayCap_bounds cap i x r1.2.1).2 (replayCap_bounds cap b x tr).2
      have hiter_eq : ∀ (n : Nat) (st : Word × Word × Bool),
          st.2.1.length ≤ tr.length →
          iterFn stepClamped z n (packReplay st) =
            packReplay (replayCapIter cap (replayCap cap s) x n st) := by
        intro n
        induction n with
        | zero => intro st _; rfl
        | succ m ihm =>
            intro st hst_le
            simp only [iterFn, replayCapIter]
            let st' : Word × Word × Bool :=
              if st.2.2 then
                let (acc', tr', oks) := replayCap cap s (pairWord x st.1) st.2.1
                if oks && decide (acc'.length ≤ cap) then (acc', tr', true) else ([], [], false)
              else ([], [], false)
            have hsc : stepClamped (pairWord z (packReplay st)) = packReplay st' := by
              have hst_le' : st.2.1.length ≤ (sndWord (sndWord z)).length := hst_le
              simp only [stepClamped, stepFn, st', packReplay, fstWord_pairWord,
                sndWord_pairWord, wordToBool_singleton, hst_le', decide_true, ↓reduceIte]
              dsimp only [cap, x]
              cases st.2.2 with
              | false => rfl
              | true =>
                  simp only [↓reduceIte]
                  split <;> rfl
            have hnext_le : st'.2.1.length ≤ tr.length := by
              dsimp only [st']
              split
              · have hb := (replayCap_bounds cap s (pairWord x st.1) st.2.1).2
                split
                · exact Nat.le_trans hb hst_le
                · exact Nat.zero_le _
              · exact Nat.zero_le _
            rw [hsc]
            exact ihm st' hnext_le
      by_cases hc : (r1.2.2 && r2.2.2 && decide (r1.1.length ≤ cap) && decide (r2.1.length ≤ cap)) = true
      · have hcf : wordToBool (condFn z) = true := by simpa [condFn, cap, x, tr, r1, r2] using hc
        simp only [boundFn, initFn, hcf, ↓reduceIte]
        have hc' : ((replayCap (fstWord z).length b (fstWord (sndWord z)) (sndWord (sndWord z))).2.2 &&
            (replayCap (fstWord z).length i (fstWord (sndWord z))
              (replayCap (fstWord z).length b (fstWord (sndWord z)) (sndWord (sndWord z))).2.1).2.2 &&
            decide ((replayCap (fstWord z).length b (fstWord (sndWord z)) (sndWord (sndWord z))).1.length ≤
              (fstWord z).length) &&
            decide ((replayCap (fstWord z).length i (fstWord (sndWord z))
              (replayCap (fstWord z).length b (fstWord (sndWord z)) (sndWord (sndWord z))).2.1).1.length ≤
              (fstWord z).length)) = true := hc
        simp only [hc', ↓reduceIte]
        exact hiter_eq r1.1.length (r2.1, r2.2.1, true) htr2_le
      · have hcf : wordToBool (condFn z) = false := by
          have : condFn z = [false] := by simp [condFn, cap, x, tr, r1, r2, Bool.eq_false_iff.mpr hc]
          simp [this]
        have hc' : ((replayCap (fstWord z).length b (fstWord (sndWord z)) (sndWord (sndWord z))).2.2 &&
            (replayCap (fstWord z).length i (fstWord (sndWord z))
              (replayCap (fstWord z).length b (fstWord (sndWord z)) (sndWord (sndWord z))).2.1).2.2 &&
            decide ((replayCap (fstWord z).length b (fstWord (sndWord z)) (sndWord (sndWord z))).1.length ≤
              (fstWord z).length) &&
            decide ((replayCap (fstWord z).length i (fstWord (sndWord z))
              (replayCap (fstWord z).length b (fstWord (sndWord z)) (sndWord (sndWord z))).2.1).1.length ≤
              (fstWord z).length)) = false := Bool.eq_false_iff.mpr hc
        simp only [boundFn, initFn, hcf, hc', Bool.false_eq_true, ↓reduceIte, List.length_nil, iterFn]
  | query arg iha =>
      have va := polyTimeFn_comp polyTimeFn_fst iha
      have tr1 := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd iha)
      have ok1 := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd iha)
      have entry := polyTimeFn_comp polyTimeFn_fst tr1
      have tr2 := polyTimeFn_comp polyTimeFn_snd tr1
      have cond := polyTimeFn_andB
        (polyTimeFn_andB
          (polyTimeFn_andB ok1 (polyTimeFn_notB (polyTimeFn_isNil tr1)))
          (polyTimeFn_eqWord (polyTimeFn_comp polyTimeFn_fst entry) va))
        (polyTimeFn_lenLe (polyTimeFn_const [true]) hcap)
      refine polyTimeFn_of_eq
        (polyTimeFn_ite cond
          (polyTimeFn_pair (polyTimeFn_head (polyTimeFn_comp polyTimeFn_snd entry))
            (polyTimeFn_pair tr2 (polyTimeFn_const [true])))
          hfail) fun z => ?_
      simp only [replayCap, packReplay, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton,
        List.length_singleton]
      have hwb : ∀ w : Word, [w.headD false] = [wordToBool w] := by
        intro w; cases w with
        | nil => rfl
        | cons b _ => cases b <;> rfl
      rw [hwb]
      split <;> rfl

/-- Packs a list of witnesses matching the positive queries of a trace into a `pairWord`-linked list. -/
def packWitnessList : List Word → Word
  | [] => []
  | u :: us => pairWord u (packWitnessList us)

/-- **Flagship Theorem 3a (Stockmeyer 1976, Theorem 4.1 — Existential Levels):**
For every `k : Nat` and language `L`, `L ∈ Σ_k^P` if and only if `L` is defined by `k`
alternating polynomial-length bounded quantifiers starting with `∃` over an `InP` predicate. -/
theorem stockmeyer76_theorem_4_1_sigma (k : Nat) :
    ∀ L : Lang, InSigmaP k L ↔ BoundedQuant k true L := by
  induction k with
  | zero => intro L; rfl
  | succ k ih =>
      intro L
      constructor
      · -- Forward: `InSigmaP (k + 1) L → BoundedQuant (k + 1) true L`
        cases k with
        | zero =>
            intro hL
            obtain ⟨p, T, Tw, hfree, hT, hspec⟩ := (inNP_iff_oracleFree L).mp ((inSigmaP_one_iff L).mp hL)
            refine ⟨Tw, fun z => wordToBool (runProg emptyOracle p z).val,
              ⟨p, T, hfree, hT, fun _ => rfl⟩, hspec⟩
        | succ m =>
            rintro ⟨A, hA, pV, TV, Tw, hTV, hLspec⟩
            obtain ⟨pu, RA, hRA, hAspec⟩ := (ih A).mp hA
            -- Define upper bounds on trace length, query count, and witness-list length
            let PairXW : PolyBound :=
              ((PolyBound.const 2).mul PolyBound.lin).add (Tw.add (PolyBound.const 2))
            let CapB : PolyBound := PairXW.add (TV.comp PairXW)
            let TrLenB : PolyBound :=
              (TV.comp PairXW).mul (((PolyBound.const 4).mul CapB).add (PolyBound.const 10))
            let ULenB : PolyBound :=
              (TV.comp PairXW).mul (((PolyBound.const 2).mul (pu.comp CapB)).add (PolyBound.const 2))
            let Y1Bound : PolyBound :=
              ((PolyBound.const 2).mul Tw).add
                (((PolyBound.const 2).mul TrLenB).add (ULenB.add (PolyBound.const 4)))
            -- Extract `x`, `w`, `tr`, `U` from `z = pairWord x (pairWord w (pairWord tr U))`
            let getX (z : Word) := fstWord z
            let getW (z : Word) := fstWord (sndWord z)
            let getTr (z : Word) := fstWord (sndWord (sndWord z))
            let getU (z : Word) := sndWord (sndWord (sndWord z))
            -- InP check: `|w| ≤ Tw(|x|)` and `replayCap (CapB(|x|)) pV (pairWord x w) tr` accepts with empty rem
            let checkReplay : Lang := fun z =>
              let x := getX z
              let w := getW z
              let tr := getTr z
              let r := replayCap (CapB.eval x.length) pV (pairWord x w) tr
              decide (w.length ≤ Tw.eval x.length) && wordToBool r.1 && r.2.1.isEmpty && r.2.2
            have hcheckReplay_inP : InP checkReplay := by
              have hX := polyTimeFn_fst
              have hW := polyTimeFn_comp polyTimeFn_fst polyTimeFn_snd
              have hTr := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd polyTimeFn_snd)
              have hCap := polyTimeFn_comp (polyTimeFn_polyUnary CapB) hX
              have hTw := polyTimeFn_comp (polyTimeFn_polyUnary Tw) hX
              have hRep := polyTimeFn_comp (polyTimeFn_replayCap pV)
                (polyTimeFn_pair hCap (polyTimeFn_pair (polyTimeFn_pair hX hW) hTr))
              have hV := polyTimeFn_comp polyTimeFn_fst hRep
              have hRem := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd hRep)
              have hOk := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd hRep)
              exact inP_of_polyTimeFn_bool (polyTimeFn_of_eq
                (polyTimeFn_andB
                  (polyTimeFn_andB
                    (polyTimeFn_andB (polyTimeFn_lenLe hW hTw) hV)
                    (polyTimeFn_isNil hRem))
                  hOk)
                fun z => by
                  simp [checkReplay, getX, getW, getTr, packReplay])
            -- For each query index `idx` (with `|idx| ≤ TV(PairXW(|x|))`), check:
            --   if `dropList |idx| tr` is non-empty:
            --     let entry := fstWord (dropList |idx| tr)
            --     let q := fstWord entry; let b := wordToBool (sndWord entry)
            --     let u := nthEntry |idx| U
            --     if `b = true` then `|u| ≤ pu(|q|) ∧ RA(pairWord q u) = true`
            --     else `∀ u' (|u'| ≤ pu(|q|)), ¬ RA(pairWord q u')`
            let PosCheck : Lang := fun z_idx =>
              let z := fstWord z_idx
              let idx := sndWord z_idx
              let rem := dropList idx.length (getTr z)
              let entry := fstWord rem
              let q := fstWord entry
              let b := wordToBool (sndWord entry)
              let u := nthEntry idx.length (getU z)
              if rem.isEmpty || !b then true
              else decide (u.length ≤ pu.eval q.length) && RA (pairWord q u)
            let NegInner : Lang := fun z_idx_u =>
              let z_idx := fstWord z_idx_u
              let u' := sndWord z_idx_u
              let z := fstWord z_idx
              let idx := sndWord z_idx
              let rem := dropList idx.length (getTr z)
              let entry := fstWord rem
              let q := fstWord entry
              let b := wordToBool (sndWord entry)
              if rem.isEmpty || b || !decide (u'.length ≤ pu.eval q.length) then true
              else !RA (pairWord q u')
            -- Prove `PosCheck ∈ BoundedQuant (m + 1) false`
            have hPosCheck : BoundedQuant (m + 1) false PosCheck := by
              have hZ := polyTimeFn_fst
              have hIdx := polyTimeFn_snd
              have hTr := polyTimeFn_comp polyTimeFn_fst
                (polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd hZ))
              have hU := polyTimeFn_comp polyTimeFn_snd
                (polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd hZ))
              have hRem : PolyTimeFn (fun z_idx => dropList (sndWord z_idx).length (getTr (fstWord z_idx))) :=
                polyTimeFn_of_eq (polyTimeFn_comp polyTimeFn_dropList (polyTimeFn_pair hIdx hTr))
                  fun z_idx => by simp [getTr]
              have hEntry := polyTimeFn_comp polyTimeFn_fst hRem
              have hQ := polyTimeFn_comp polyTimeFn_fst hEntry
              have hB := polyTimeFn_comp polyTimeFn_snd hEntry
              have hUent : PolyTimeFn (fun z_idx => nthEntry (sndWord z_idx).length (getU (fstWord z_idx))) :=
                polyTimeFn_of_eq (polyTimeFn_comp polyTimeFn_nthEntry (polyTimeFn_pair hIdx hU))
                  fun z_idx => by simp [getU]
              let Skip : Lang := fun z_idx =>
                let rem := dropList (sndWord z_idx).length (getTr (fstWord z_idx))
                rem.isEmpty || !wordToBool (sndWord (fstWord rem))
              let LenOk : Lang := fun z_idx =>
                let rem := dropList (sndWord z_idx).length (getTr (fstWord z_idx))
                let q := fstWord (fstWord rem)
                let u := nthEntry (sndWord z_idx).length (getU (fstWord z_idx))
                decide (u.length ≤ pu.eval q.length)
              let RAmap : Lang := fun z_idx =>
                let rem := dropList (sndWord z_idx).length (getTr (fstWord z_idx))
                let q := fstWord (fstWord rem)
                let u := nthEntry (sndWord z_idx).length (getU (fstWord z_idx))
                RA (pairWord q u)
              have hSkip : InP Skip := inP_of_polyTimeFn_bool (polyTimeFn_of_eq
                (polyTimeFn_orB (polyTimeFn_isNil hRem) (polyTimeFn_notB hB))
                fun z_idx => by simp [Skip])
              have hLenOk : InP LenOk := inP_of_polyTimeFn_bool (polyTimeFn_of_eq
                (polyTimeFn_lenLe hUent (polyTimeFn_comp (polyTimeFn_polyUnary pu) hQ))
                fun z_idx => by simp [LenOk])
              have hRAmap : BoundedQuant m false RAmap :=
                boundedQuant_of_polyManyOne
                  ⟨fun z_idx =>
                    let rem := dropList (sndWord z_idx).length (getTr (fstWord z_idx))
                    pairWord (fstWord (fstWord rem)) (nthEntry (sndWord z_idx).length (getU (fstWord z_idx))),
                    polyTimeFn_pair hQ hUent, fun _ => rfl⟩ hRA
              have hRAmap' : BoundedQuant (m + 1) false RAmap :=
                boundedQuant_mono_step m false RAmap hRAmap
              have heq : PosCheck = unionLang Skip (interLang LenOk RAmap) := by
                funext z_idx
                simp only [PosCheck, unionLang, interLang, Skip, LenOk, RAmap]
                cases (dropList (sndWord z_idx).length (getTr (fstWord z_idx))).isEmpty <;>
                  cases wordToBool (sndWord (fstWord (dropList (sndWord z_idx).length (getTr (fstWord z_idx))))) <;>
                  simp
              rw [heq]
              exact boundedQuant_union (boundedQuant_of_inP (m + 1) false hSkip)
                (boundedQuant_inter (boundedQuant_of_inP (m + 1) false hLenOk) hRAmap')
            -- Prove `NegInner ∈ BoundedQuant m true`
            have hNegInner : BoundedQuant m true NegInner := by
              have hZ := polyTimeFn_comp polyTimeFn_fst polyTimeFn_fst
              have hIdx := polyTimeFn_comp polyTimeFn_snd polyTimeFn_fst
              have hU' := polyTimeFn_snd
              have hTr := polyTimeFn_comp polyTimeFn_fst
                (polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd hZ))
              have hRem : PolyTimeFn (fun u => dropList (sndWord (fstWord u)).length (getTr (fstWord (fstWord u)))) :=
                polyTimeFn_of_eq (polyTimeFn_comp polyTimeFn_dropList (polyTimeFn_pair hIdx hTr))
                  fun u => by simp [getTr]
              have hEntry := polyTimeFn_comp polyTimeFn_fst hRem
              have hQ := polyTimeFn_comp polyTimeFn_fst hEntry
              have hB := polyTimeFn_comp polyTimeFn_snd hEntry
              let SkipN : Lang := fun u =>
                let rem := dropList (sndWord (fstWord u)).length (getTr (fstWord (fstWord u)))
                let q := fstWord (fstWord rem)
                rem.isEmpty || wordToBool (sndWord (fstWord rem)) ||
                  !decide ((sndWord u).length ≤ pu.eval q.length)
              let NotRA : Lang := fun u =>
                let rem := dropList (sndWord (fstWord u)).length (getTr (fstWord (fstWord u)))
                let q := fstWord (fstWord rem)
                compLang RA (pairWord q (sndWord u))
              have hSkipN : InP SkipN := inP_of_polyTimeFn_bool (polyTimeFn_of_eq
                (polyTimeFn_orB (polyTimeFn_orB (polyTimeFn_isNil hRem) hB)
                  (polyTimeFn_notB (polyTimeFn_lenLe hU' (polyTimeFn_comp (polyTimeFn_polyUnary pu) hQ))))
                fun u => by simp [SkipN])
              have hNotRA : BoundedQuant m true NotRA :=
                boundedQuant_of_polyManyOne
                  ⟨fun u =>
                    let rem := dropList (sndWord (fstWord u)).length (getTr (fstWord (fstWord u)))
                    pairWord (fstWord (fstWord rem)) (sndWord u),
                    polyTimeFn_pair hQ hU', fun _ => rfl⟩
                  ((boundedQuant_comp m true RA).mp hRA)
              have heq : NegInner = unionLang SkipN NotRA := by
                funext u
                simp only [NegInner, unionLang, SkipN, NotRA, compLang]
                cases (dropList (sndWord (fstWord u)).length (getTr (fstWord (fstWord u)))).isEmpty <;>
                  cases wordToBool (sndWord (fstWord (dropList (sndWord (fstWord u)).length
                    (getTr (fstWord (fstWord u)))))) <;>
                  cases decide ((sndWord u).length ≤ pu.eval (fstWord (fstWord
                    (dropList (sndWord (fstWord u)).length (getTr (fstWord (fstWord u)))))).length) <;>
                  simp
              rw [heq]
              exact boundedQuant_union (boundedQuant_of_inP m true hSkipN) hNotRA
            -- Quantify `∀ u' ≤ pu(|z_idx|)` over `NegInner` → `NegCheck ∈ BoundedQuant (m + 1) false`
            let NegCheck : Lang := fun z_idx =>
              let rem := dropList (sndWord z_idx).length (getTr (fstWord z_idx))
              let q := fstWord (fstWord rem)
              let b := wordToBool (sndWord (fstWord rem))
              if rem.isEmpty || b then true else !A q
            have hNegCheck : BoundedQuant (m + 1) false NegCheck := by
              refine ⟨pu, NegInner, hNegInner, fun z_idx => ?_⟩
              let rem := dropList (sndWord z_idx).length (getTr (fstWord z_idx))
              let q := fstWord (fstWord rem)
              let b := wordToBool (sndWord (fstWord rem))
              have hqlen : q.length ≤ z_idx.length := by
                have h1 : (dropList (sndWord z_idx).length (getTr (fstWord z_idx))).length ≤
                    (getTr (fstWord z_idx)).length := by
                  clear * -
                  generalize (sndWord z_idx).length = n
                  generalize getTr (fstWord z_idx) = w
                  induction n generalizing w with
                  | zero => exact Nat.le_refl _
                  | succ j ihj =>
                      simp only [dropList, iterFn, sndWord_pairWord]
                      exact Nat.le_trans (ihj _) (sndWord_length_le w)
                have h2 := fstWord_length_le rem
                have h3 := fstWord_length_le (fstWord rem)
                have h4 := fstWord_length_le (sndWord (sndWord (fstWord z_idx)))
                have h5 := sndWord_length_le (sndWord (fstWord z_idx))
                have h6 := sndWord_length_le (fstWord z_idx)
                have h7 := fstWord_length_le z_idx
                dsimp only [q, rem, getTr] at *; omega
              simp only [NegCheck, NegInner, fstWord_pairWord, sndWord_pairWord]
              change (if rem.isEmpty || b then true else !A q) = true ↔
                ∀ u', u'.length ≤ pu.eval z_idx.length →
                  (if rem.isEmpty || b || !decide (u'.length ≤ pu.eval q.length) then true
                    else !RA (pairWord q u')) = true
              cases hrb : (rem.isEmpty || b)
              · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.not_eq_true']
                constructor
                · intro hAf u' _
                  by_cases hu : u'.length ≤ pu.eval q.length
                  · simp only [hu, decide_true, Bool.true_eq_false, ↓reduceIte]
                    by_contra hRa
                    have hRat : RA (pairWord q u') = true := by
                      cases h : RA (pairWord q u') with
                      | false => exact absurd (by simp [h]) hRa
                      | true => rfl
                    have hAt := (hAspec q).mpr ⟨u', hu, hRat⟩
                    rw [hAt] at hAf; cases hAf
                  · simp [hu]
                · intro hall
                  by_contra hAf
                  have hAt : A q = true := by
                    cases h : A q with
                    | false => exact absurd h hAf
                    | true => rfl
                  obtain ⟨u', hu, hRat⟩ := (hAspec q).mp hAt
                  have h := hall u' (Nat.le_trans hu (pu.mono hqlen))
                  simp only [hu, decide_true, Bool.true_eq_false, ↓reduceIte, hRat] at h
                  cases h
              · simp
            -- Combine `PosCheck ∧ NegCheck` and prefix `∀ idx ≤ |z|` via `boundedQuant_forall_merge`
            let EntryCheck : Lang := interLang PosCheck NegCheck
            have hEntryCheck : BoundedQuant (m + 1) false EntryCheck :=
              boundedQuant_inter hPosCheck hNegCheck
            classical
            let AllEntries : Lang := fun z =>
              decide (∀ idx : Word, idx.length ≤ PolyBound.lin.eval z.length →
                EntryCheck (pairWord z idx) = true)
            have hAllEntries : BoundedQuant (m + 1) false AllEntries :=
              boundedQuant_forall_merge hEntryCheck (p := PolyBound.lin) fun z => by
                simp only [AllEntries, decide_eq_true_eq]
            let Inner : Lang := interLang checkReplay AllEntries
            have hInner : BoundedQuant (m + 1) false Inner :=
              boundedQuant_inter (boundedQuant_of_inP (m + 1) false hcheckReplay_inP) hAllEntries
            -- Finally wrap outer `∃ y1 (|y1| ≤ Y1Bound(|x|))`!
            refine ⟨Y1Bound, Inner, hInner, fun x => ?_⟩
            rw [hLspec x]
            constructor
            · rintro ⟨w, hw, hacc⟩
              have hpair_len : (pairWord x w).length ≤ PairXW.eval x.length := by
                rw [pairWord_length]
                have ha1 := PolyBound.le_add ((PolyBound.const 2).mul PolyBound.lin)
                  (Tw.add (PolyBound.const 2)) x.length
                have hm1 := PolyBound.eval_mul (PolyBound.const 2) PolyBound.lin x.length
                have ha2 := PolyBound.le_add Tw (PolyBound.const 2) x.length
                simp only [PolyBound.eval_const, PolyBound.eval_lin] at hm1 ha2
                dsimp only [PairXW]; omega
              have hsteps : (runProg A pV (pairWord x w)).steps ≤ (TV.comp PairXW).eval x.length :=
                Nat.le_trans (hTV _) (Nat.le_trans (TV.mono hpair_len) (TV.eval_comp_le PairXW x.length))
              have hcap : (pairWord x w).length + (runProg A pV (pairWord x w)).steps ≤
                  CapB.eval x.length := by
                have ha := PolyBound.le_add PairXW (TV.comp PairXW) x.length
                dsimp only [CapB]; omega
              let qs := (runProg A pV (pairWord x w)).queries
              let tr := mkOracleTrace A qs []
              have hqcount : qs.length ≤ (TV.comp PairXW).eval x.length :=
                Nat.le_trans (runProg_queryCount_le A pV (pairWord x w)) hsteps
              have hqlen_all : ∀ q ∈ qs, q.length ≤ CapB.eval x.length := fun q hq =>
                Nat.le_trans (runProg_query_length_le A pV (pairWord x w) hq) hcap
              have htr_len : tr.length ≤ TrLenB.eval x.length := by
                have h1 := mkOracleTrace_length_le A qs (CapB.eval x.length) hqlen_all
                have hm1 := PolyBound.eval_mul (TV.comp PairXW)
                  (((PolyBound.const 4).mul CapB).add (PolyBound.const 10)) x.length
                have ha1 := PolyBound.le_add ((PolyBound.const 4).mul CapB) (PolyBound.const 10) x.length
                have hm2 := PolyBound.eval_mul (PolyBound.const 4) CapB x.length
                simp only [PolyBound.eval_const] at ha1 hm2
                dsimp only [TrLenB]
                have hmul := Nat.mul_le_mul hqcount (show 4 * CapB.eval x.length + 10 ≤
                  (((PolyBound.const 4).mul CapB).add (PolyBound.const 10)).eval x.length by omega)
                exact Nat.le_trans h1 (hm1 ▸ hmul)
              -- Choose witness `u_i` for each query `q_i ∈ qs` with `A q_i = true` (else `[]`).
              let pickU (q : Word) : Word :=
                if h : A q = true then Classical.choose ((hAspec q).mp h) else []
              have hpick_spec : ∀ q, q.length ≤ CapB.eval x.length →
                  (pickU q).length ≤ (pu.comp CapB).eval x.length ∧
                  (A q = true → (pickU q).length ≤ pu.eval q.length ∧ RA (pairWord q (pickU q)) = true) := by
                intro q hql
                dsimp only [pickU]
                split
                · next hAq =>
                    have hs := Classical.choose_spec ((hAspec q).mp hAq)
                    exact ⟨Nat.le_trans hs.1 (Nat.le_trans (pu.mono hql) (pu.eval_comp_le CapB x.length)),
                      fun _ => hs⟩
                · next hnot =>
                    exact ⟨Nat.zero_le _, fun hAq => absurd hAq hnot⟩
              let U := packWitnessList (qs.map pickU)
              have hU_len : U.length ≤ ULenB.eval x.length := by
                have hpack : ∀ (ls : List Word), (∀ q ∈ ls, q.length ≤ CapB.eval x.length) →
                    (packWitnessList (ls.map pickU)).length ≤
                      ls.length * (2 * (pu.comp CapB).eval x.length + 2) := by
                  intro ls
                  induction ls with
                  | nil => intro _; simp [packWitnessList]
                  | cons q rs ihr =>
                      intro hall
                      simp only [List.map_cons, packWitnessList, pairWord_length, List.length_cons]
                      have h1 := (hpick_spec q (hall q List.mem_cons_self)).1
                      have h2 := ihr (fun u hu => hall u (List.mem_cons_of_mem q hu))
                      rw [Nat.add_mul, Nat.one_mul]; omega
                have h1 := hpack qs hqlen_all
                have hm1 := PolyBound.eval_mul (TV.comp PairXW)
                  (((PolyBound.const 2).mul (pu.comp CapB)).add (PolyBound.const 2)) x.length
                have ha1 := PolyBound.le_add ((PolyBound.const 2).mul (pu.comp CapB))
                  (PolyBound.const 2) x.length
                have hm2 := PolyBound.eval_mul (PolyBound.const 2) (pu.comp CapB) x.length
                simp only [PolyBound.eval_const] at ha1 hm2
                dsimp only [ULenB]
                have hmul := Nat.mul_le_mul hqcount (show 2 * (pu.comp CapB).eval x.length + 2 ≤
                  (((PolyBound.const 2).mul (pu.comp CapB)).add (PolyBound.const 2)).eval x.length by omega)
                exact Nat.le_trans h1 (hm1 ▸ hmul)
              let y1 := pairWord w (pairWord tr U)
              refine ⟨y1, ?_, ?_⟩
              · dsimp only [y1]; rw [pairWord_length, pairWord_length]
                have ha1 := PolyBound.le_add ((PolyBound.const 2).mul Tw)
                  (((PolyBound.const 2).mul TrLenB).add (ULenB.add (PolyBound.const 4))) x.length
                have hm1 := PolyBound.eval_mul (PolyBound.const 2) Tw x.length
                have ha2 := PolyBound.le_add ((PolyBound.const 2).mul TrLenB)
                  (ULenB.add (PolyBound.const 4)) x.length
                have hm2 := PolyBound.eval_mul (PolyBound.const 2) TrLenB x.length
                have ha3 := PolyBound.le_add ULenB (PolyBound.const 4) x.length
                simp only [PolyBound.eval_const] at hm1 hm2 ha3
                dsimp only [Y1Bound]; omega
              · simp only [Inner, interLang, Bool.and_eq_true]
                refine ⟨?_, ?_⟩
                · have hrc := replayCap_complete A (CapB.eval x.length) pV (pairWord x w) [] hcap
                  simp only [checkReplay, getX, getW, getTr, y1, fstWord_pairWord, sndWord_pairWord,
                    tr, qs, hrc, hw, decide_true, hacc, List.isEmpty_nil, Bool.and_self]
                · simp only [AllEntries, decide_eq_true_eq]
                  intro idx _
                  simp only [EntryCheck, interLang, Bool.and_eq_true, PosCheck, NegCheck,
                    fstWord_pairWord, sndWord_pairWord, getTr, getU, y1, tr, U]
                  have hnth_pair : ∀ (ls : List Word) (j : Nat),
                      (∀ q ∈ ls, q.length ≤ CapB.eval x.length) →
                      (let rem := dropList j (mkOracleTrace A ls [])
                       let entry := fstWord rem
                       let q := fstWord entry
                       let b := wordToBool (sndWord entry)
                       let u := nthEntry j (packWitnessList (ls.map pickU))
                       (if rem.isEmpty || !b then true
                        else decide (u.length ≤ pu.eval q.length) && RA (pairWord q u)) = true ∧
                       (if rem.isEmpty || b then true else !A q) = true) := by
                    intro ls
                    induction ls with
                    | nil =>
                        intro j _
                        have hdn : dropList j [] = [] := by
                          induction j with
                          | zero => rfl
                          | succ r ihr => simp [dropList, iterFn, sndWord, unpairWord] at ihr ⊢; exact ihr
                        simp [mkOracleTrace, hdn]
                    | cons q rs ihr =>
                        intro j hall
                        cases j with
                        | zero =>
                            simp only [mkOracleTrace, List.map_cons, packWitnessList, dropList_zero,
                              nthEntry, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton]
                            have hne : (pairWord (pairWord q [A q]) (mkOracleTrace A rs [])).isEmpty = false := by
                              cases h : pairWord (pairWord q [A q]) (mkOracleTrace A rs []) with
                              | nil => have hl := congrArg List.length h; simp at hl
                              | cons _ _ => rfl
                            simp only [hne, Bool.false_or]
                            cases hAq : A q with
                            | false => simp
                            | true =>
                                have hp := (hpick_spec q (hall q List.mem_cons_self)).2 hAq
                                simp [hp.1, hp.2]
                        | succ r =>
                            simp only [mkOracleTrace, List.map_cons, packWitnessList,
                              dropList_succ_pairWord, nthEntry]
                            exact ihr r (fun u hu => hall u (List.mem_cons_of_mem q hu))
                  exact hnth_pair qs idx.length hqlen_all
            · -- Reverse: if `∃ y1, Inner (pairWord x y1) = true`, then `∃ w ≤ Tw(|x|), pV accepts`!
              rintro ⟨y1, _, hinner⟩
              simp only [Inner, interLang, Bool.and_eq_true, AllEntries, decide_eq_true_eq] at hinner
              obtain ⟨hrep, hall⟩ := hinner
              let w := fstWord y1
              let tr := fstWord (sndWord y1)
              let U := sndWord (sndWord y1)
              simp only [checkReplay, getX, getW, getTr, fstWord_pairWord, sndWord_pairWord,
                Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hrep
              obtain ⟨⟨⟨hw_le, hv_true⟩, hrem_nil⟩, hok_true⟩ := hrep
              have hrc_eq : replayCap (CapB.eval x.length) pV (pairWord x w) tr =
                  ((replayCap (CapB.eval x.length) pV (pairWord x w) tr).1, [], true) := by
                rcases h : replayCap (CapB.eval x.length) pV (pairWord x w) tr with ⟨v, r, ok⟩
                rw [h] at hrem_nil hok_true; subst hrem_nil; subst hok_true; rfl
              -- Prove `TraceCorrectUpTo A tr.length tr` from `hall`!
              have htr_corr : ∀ (n : Nat) (k : Nat),
                  (∀ j, j < n →
                    EntryCheck (pairWord (pairWord x y1) (List.replicate (k + j) true)) = true) →
                  (dropList (k + n) tr = [] → TraceCorrectUpTo A n (dropList k tr)) := by
                intro n
                induction n with
                | zero => intro k _ h0; exact h0
                | succ r ihr =>
                    intro k hgood hnil
                    by_cases hempty : (dropList k tr).isEmpty = true
                    · exact Or.inl (List.isEmpty_iff.mp hempty)
                    · refine Or.inr ⟨fun h => hempty (by simp [h]), ?_, ?_⟩
                      · have hg0 := hgood 0 (Nat.zero_lt_succ r)
                        simp only [Nat.add_zero, EntryCheck, interLang, Bool.and_eq_true,
                          PosCheck, NegCheck, fstWord_pairWord, sndWord_pairWord, getTr, getU,
                          List.length_replicate] at hg0
                        have hne : (dropList k tr).isEmpty = false := Bool.eq_false_iff.mpr hempty
                        dsimp only [tr] at hne ⊢
                        simp only [hne, Bool.false_or] at hg0
                        cases hb : wordToBool (sndWord (fstWord (dropList k (fstWord (sndWord y1))))) with
                        | false =>
                            have hn := hg0.2
                            simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hn
                            exact hn.symm
                        | true =>
                            have hp := hg0.1
                            simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                              Bool.and_eq_true, decide_eq_true_eq] at hp
                            exact ((hAspec _).mpr ⟨_, hp.1, hp.2⟩).symm
                      · have hstep : ∀ (u : Word), sndWord (dropList k u) = dropList (k + 1) u := by
                          clear * -
                          induction k with
                          | zero => intro u; simp [dropList, iterFn]
                          | succ j ihj =>
                              intro u
                              simp only [dropList, iterFn, sndWord_pairWord] at ihj ⊢
                              exact ihj (sndWord u)
                        rw [hstep tr]
                        apply ihr (k + 1)
                        · intro j hj
                          have h := hgood (j + 1) (Nat.succ_lt_succ hj)
                          rwa [show k + (j + 1) = k + 1 + j by omega] at h
                        · rwa [show k + 1 + r = k + (r + 1) by omega]
              -- Every non-empty `sndWord` strictly decreases length (by ≥ 2), so `dropList tr.length tr = []`!
              have hsnd_lt : ∀ u : Word, u ≠ [] → (sndWord u).length < u.length := by
                intro u hne
                unfold sndWord
                cases hu : unpairWord u with
                | none =>
                    cases u with
                    | nil => exact absurd rfl hne
                    | cons _ _ => simp
                | some p =>
                    rcases p with ⟨a, b⟩
                    have hs := unpairWord_sound hu
                    have hl := congrArg List.length hs
                    simp only [pairWord_length] at hl
                    dsimp only; omega
              have hdrop_nil : ∀ (n : Nat) (u : Word), u.length ≤ n → dropList n u = [] := by
                intro n
                induction n with
                | zero =>
                    intro u hu; exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hu)
                | succ r ihr =>
                    intro u hu
                    by_cases hne : u = []
                    · subst hne
                      clear * -
                      induction r with
                      | zero => simp [dropList, iterFn, sndWord, unpairWord]
                      | succ j ihj =>
                          simp only [dropList, iterFn, sndWord_pairWord] at ihj ⊢
                          exact ihj
                    · have hlt := hsnd_lt u hne
                      simp only [dropList, iterFn, sndWord_pairWord]
                      exact ihr (sndWord u) (by omega)
              have htr_le_z : tr.length ≤ (pairWord x y1).length := by
                have h1 := fstWord_length_le (sndWord y1)
                have h2 := sndWord_length_le y1
                have h3 := sndWord_length_le (pairWord x y1)
                rw [sndWord_pairWord] at h3
                dsimp only [tr]; omega
              have hcorr : TraceCorrectUpTo A tr.length tr := by
                have h0 := htr_corr tr.length 0 (fun j hj => by
                  have hjle : (List.replicate (0 + j) true).length ≤
                      PolyBound.lin.eval (pairWord x y1).length := by
                    simp only [List.length_replicate, PolyBound.eval_lin]; omega
                  exact hall (List.replicate (0 + j) true) hjle)
                  (by simpa using hdrop_nil tr.length tr (Nat.le_refl _))
                simpa using h0
              obtain ⟨hv_eq, _⟩ :=
                replayCap_sound A (CapB.eval x.length) pV (pairWord x w) tr _ [] tr.length hcorr hrc_eq
              exact ⟨w, hw_le, hv_eq ▸ hv_true⟩
      · -- Reverse: `BoundedQuant (k + 1) true L → InSigmaP (k + 1) L`
        rintro ⟨p, R, hR, hspec⟩
        have hR_pi : InPiP k R := (ih (compLang R)).mpr ((boundedQuant_comp k true R).mp hR)
        refine (inSigmaP_succ_iff_npOracle_pi k L).mpr ⟨R, hR_pi, .query .id,
          PolyBound.lin.add (PolyBound.const 2), p, fun z => ?_, fun x => ?_⟩
        · simp only [runProg]
          have h := PolyBound.le_add PolyBound.lin (PolyBound.const 2) z.length
          simp only [PolyBound.eval_lin, PolyBound.eval_const] at h; omega
        · simp only [runProg, wordToBool_singleton]
          exact hspec x

/-- **Flagship Theorem 3b (Stockmeyer 1976, Theorem 4.1 — Universal Levels):**
For every `k : Nat` and language `L`, `L ∈ Π_k^P` iff `L` is defined by `k` alternating
polynomial-length bounded quantifiers starting with `∀` over an `InP` predicate. -/
theorem stockmeyer76_theorem_4_1_pi (k : Nat) (L : Lang) :
    InPiP k L ↔ BoundedQuant k false L := by
  rw [InPiP, stockmeyer76_theorem_4_1_sigma k (compLang L), ← boundedQuant_comp k true L]
  rfl

/-! ## Section 3: Stockmeyer Theorem 3.2 — All Four Upward Collapse Criteria -/

/-- One-step upward absorption: for `k ≥ 1`, if `Σ_k^P = Π_k^P`, then `Σ_{k+1}^P = Σ_k^P`. -/
theorem collapse_one_step_of_sigma_eq_pi {k : Nat} (hk : 1 ≤ k)
    (hEq : ∀ L : Lang, InSigmaP k L ↔ InPiP k L) (L : Lang) :
    InSigmaP (k + 1) L ↔ InSigmaP k L := by
  constructor
  · intro hL
    obtain ⟨p, R, hR_pi, hspec⟩ := (stockmeyer76_theorem_4_1_sigma (k + 1) L).mp hL
    have hR_inPi : InPiP k R := (stockmeyer76_theorem_4_1_pi k R).mpr hR_pi
    have hR_inSig : InSigmaP k R := (hEq R).mpr hR_inPi
    have hR_bq : BoundedQuant k true R := (stockmeyer76_theorem_4_1_sigma k R).mp hR_inSig
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact (stockmeyer76_theorem_4_1_sigma (m + 1) L).mpr (boundedQuant_exists_merge hR_bq hspec)
  · exact inSigmaP_subset_succ

/-- **Collapse Criterion 2 (Stockmeyer Theorem 3.2):**
If `Σ_k^P = Σ_{k+1}^P` (for any `k : Nat`, including `k = 0`), then the entire hierarchy
collapses to `Σ_k^P`: for all `j ≥ k`, `Σ_j^P = Π_j^P = Δ_{j+1}^P = Σ_k^P`, and `PH = Σ_k^P`. -/
theorem collapse_of_sigma_eq_sigma_succ {k : Nat}
    (hEq : ∀ L : Lang, InSigmaP k L ↔ InSigmaP (k + 1) L) :
    (∀ j : Nat, k ≤ j →
      (∀ L, InSigmaP j L ↔ InSigmaP k L) ∧
      (∀ L, InPiP j L ↔ InSigmaP k L) ∧
      (∀ L, InDeltaP (j + 1) L ↔ InSigmaP k L)) ∧
    (∀ L, InPH L ↔ InSigmaP k L) := by
  have hsig_all : ∀ j : Nat, k ≤ j → ∀ L, InSigmaP j L ↔ InSigmaP k L := by
    intro j hkj
    induction hkj with
    | refl => intro L; exact Iff.rfl
    | @step m hkm ih =>
        intro L
        constructor
        · rintro ⟨A, hA, hLA⟩
          have hA' : InSigmaP k A := (ih A).mp hA
          exact (hEq L).mpr ⟨A, hA', hLA⟩
        · intro hL; exact inSigmaP_subset_succ ((ih L).mpr hL)
  have hpi_k : ∀ L, InPiP k L ↔ InSigmaP k L := by
    intro L
    constructor
    · intro hL
      exact (hEq L).mpr (inDeltaP_succ_subset_inSigmaP_succ (inPiP_subset_inDeltaP_succ hL))
    · intro hL
      have hc : InPiP k (compLang L) := (inSigmaP_iff_inPiP_comp k L).mp hL
      have hcs : InSigmaP k (compLang L) :=
        (hEq (compLang L)).mpr (inDeltaP_succ_subset_inSigmaP_succ (inPiP_subset_inDeltaP_succ hc))
      exact hcs
  refine ⟨fun j hkj => ⟨hsig_all j hkj, fun L => ?_, fun L => ?_⟩, fun L => ?_⟩
  · constructor
    · intro hL
      exact (hsig_all (j + 1) (Nat.le_succ_of_le hkj) L).mp
        (inDeltaP_succ_subset_inSigmaP_succ (inPiP_subset_inDeltaP_succ hL))
    · intro hL
      exact inPiP_mono hkj ((hpi_k L).mpr hL)
  · constructor
    · intro hL
      exact (hsig_all (j + 1) (Nat.le_succ_of_le hkj) L).mp (inDeltaP_succ_subset_inSigmaP_succ hL)
    · intro hL
      exact inSigmaP_subset_inDeltaP_succ ((hsig_all j hkj L).mpr hL)
  · constructor
    · rintro ⟨m, hm⟩
      rcases Nat.le_total m k with hmk | hkm
      · exact inSigmaP_mono hmk hm
      · exact (hsig_all m hkm L).mp hm
    · intro hL; exact ⟨k, hL⟩

/-- **Collapse Criterion 1 (Stockmeyer Theorem 3.2):**
For any `k ≥ 1`, if `Σ_k^P = Π_k^P`, then `PH` collapses to `Σ_k^P`:
for all `j ≥ k`, `Σ_j^P = Π_j^P = Δ_{j+1}^P = Σ_k^P` (and for all `j ≥ k + 1`, `Δ_j^P = Σ_k^P`),
and `PH = Σ_k^P`. -/
theorem collapse_of_sigma_eq_pi {k : Nat} (hk : 1 ≤ k)
    (hEq : ∀ L : Lang, InSigmaP k L ↔ InPiP k L) :
    (∀ j : Nat, k ≤ j →
      (∀ L, InSigmaP j L ↔ InSigmaP k L) ∧
      (∀ L, InPiP j L ↔ InSigmaP k L) ∧
      (∀ L, InDeltaP (j + 1) L ↔ InSigmaP k L)) ∧
    (∀ j : Nat, k + 1 ≤ j → ∀ L, InDeltaP j L ↔ InSigmaP k L) ∧
    (∀ L, InPH L ↔ InSigmaP k L) := by
  have hstep : ∀ L, InSigmaP k L ↔ InSigmaP (k + 1) L := fun L =>
    (collapse_one_step_of_sigma_eq_pi hk hEq L).symm
  obtain ⟨hall, hph⟩ := collapse_of_sigma_eq_sigma_succ hstep
  refine ⟨hall, fun j hj L => ?_, hph⟩
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  exact (hall m (by omega)).2.2 L

/-- **Collapse Criterion 3 (Stockmeyer Theorem 3.2):**
For every `k : Nat`, if `Δ_{k+1}^P = Σ_{k+1}^P`, then `Σ_{k+1}^P = Π_{k+1}^P` and
`PH = Δ_{k+1}^P`. -/
theorem collapse_of_delta_succ_eq_sigma_succ {k : Nat}
    (hEq : ∀ L : Lang, InDeltaP (k + 1) L ↔ InSigmaP (k + 1) L) :
    (∀ L : Lang, InSigmaP (k + 1) L ↔ InPiP (k + 1) L) ∧
    (∀ L : Lang, InPH L ↔ InDeltaP (k + 1) L) := by
  have hsp : ∀ L : Lang, InSigmaP (k + 1) L ↔ InPiP (k + 1) L := by
    intro L
    constructor
    · intro hL
      exact inDeltaP_succ_subset_inPiP_succ ((hEq L).mpr hL)
    · intro hL
      have hc : InDeltaP (k + 1) (compLang L) := (hEq (compLang L)).mpr hL
      have hL' : InDeltaP (k + 1) L := compLang_compLang L ▸ inDeltaP_comp hc
      exact (hEq L).mp hL'
  have hph := (collapse_of_sigma_eq_pi (k := k + 1) (Nat.succ_pos k) hsp).2.2
  exact ⟨hsp, fun L => (hph L).trans (hEq L).symm⟩

/-- **Collapse Criterion 4a:** `P = NP → PH = P`. -/
theorem collapse_of_P_eq_NP (hEq : ∀ L : Lang, InP L ↔ InNP L) :
    ∀ L : Lang, InPH L ↔ InP L :=
  (collapse_of_sigma_eq_sigma_succ (k := 0) fun L =>
    (inSigmaP_zero_iff L).trans ((hEq L).trans (inSigmaP_one_iff L).symm)).2

/-- **Collapse Criterion 4b:** `NP = co-NP → PH = NP`. -/
theorem collapse_of_NP_eq_coNP (hEq : ∀ L : Lang, InNP L ↔ InCoNP L) :
    ∀ L : Lang, InPH L ↔ InNP L := by
  have h1 : ∀ L, InSigmaP 1 L ↔ InPiP 1 L := fun L =>
    (inSigmaP_one_iff L).trans ((hEq L).trans (inPiP_one_iff L).symm)
  have hph := (collapse_of_sigma_eq_pi (k := 1) (Nat.le_refl 1) h1).2.2
  exact fun L => (hph L).trans (inSigmaP_one_iff L)

/-- **Flagship Theorem 1 (Stockmeyer 1976, Theorem 3.2 — Full Upward Collapse Suite):**
Bundles all four classical upward-collapse criteria unconditionally. -/
theorem stockmeyer76_theorem_3_2_collapses :
    (∀ k : Nat, 1 ≤ k → (∀ L, InSigmaP k L ↔ InPiP k L) →
      (∀ j ≥ k, (∀ L, InSigmaP j L ↔ InSigmaP k L) ∧ (∀ L, InPiP j L ↔ InSigmaP k L) ∧
        (∀ L, InDeltaP (j + 1) L ↔ InSigmaP k L)) ∧
      (∀ L, InPH L ↔ InSigmaP k L)) ∧
    (∀ k : Nat, (∀ L, InSigmaP k L ↔ InSigmaP (k + 1) L) →
      (∀ j ≥ k, (∀ L, InSigmaP j L ↔ InSigmaP k L) ∧ (∀ L, InPiP j L ↔ InSigmaP k L) ∧
        (∀ L, InDeltaP (j + 1) L ↔ InSigmaP k L)) ∧
      (∀ L, InPH L ↔ InSigmaP k L)) ∧
    (∀ k : Nat, (∀ L, InDeltaP (k + 1) L ↔ InSigmaP (k + 1) L) →
      (∀ L, InSigmaP (k + 1) L ↔ InPiP (k + 1) L) ∧ (∀ L, InPH L ↔ InDeltaP (k + 1) L)) ∧
    ((∀ L, InP L ↔ InNP L) → ∀ L, InPH L ↔ InP L) ∧
    ((∀ L, InNP L ↔ InCoNP L) → ∀ L, InPH L ↔ InNP L) :=
  ⟨fun _ hk h => let r := collapse_of_sigma_eq_pi hk h; ⟨r.1, r.2.2⟩,
   fun _ h => collapse_of_sigma_eq_sigma_succ h,
   fun _ h => collapse_of_delta_succ_eq_sigma_succ h,
   collapse_of_P_eq_NP,
   collapse_of_NP_eq_coNP⟩

/-! ## Section 4: Explicit Stack Space Bound, Concrete `InPSPACE`, `PH ⊆ PSPACE`, and `PH = PSPACE` Collapse -/

/-- Enumerates all binary words of exact length `n`. -/
def allWordsLen : Nat → List Word
  | 0 => [[]]
  | n + 1 => (allWordsLen n).map (false :: ·) ++ (allWordsLen n).map (true :: ·)

/-- Membership characterization for `allWordsLen`. -/
theorem mem_allWordsLen_iff (n : Nat) : ∀ w : Word, w ∈ allWordsLen n ↔ w.length = n := by
  induction n with
  | zero => intro w; cases w <;> simp [allWordsLen]
  | succ k ih =>
      intro w
      cases w with
      | nil => simp [allWordsLen]
      | cons b bs =>
          simp only [allWordsLen, List.mem_append, List.mem_map, List.length_cons]
          cases b with
          | false =>
              constructor
              · rintro (⟨u, hu, heq⟩ | ⟨u, _, heq⟩)
                · injection heq with _ htl; subst htl; exact congrArg Nat.succ ((ih u).mp hu)
                · injection heq with hb; cases hb
              · intro hlen; exact Or.inl ⟨bs, (ih bs).mpr (Nat.succ.inj hlen), rfl⟩
          | true =>
              constructor
              · rintro (⟨u, _, heq⟩ | ⟨u, hu, heq⟩)
                · injection heq with hb; cases hb
                · injection heq with _ htl; subst htl; exact congrArg Nat.succ ((ih u).mp hu)
              · intro hlen; exact Or.inr ⟨bs, (ih bs).mpr (Nat.succ.inj hlen), rfl⟩

/-- Enumerates all binary words of length `≤ n`. -/
def allWordsUpTo : Nat → List Word
  | 0 => [[]]
  | n + 1 => allWordsUpTo n ++ allWordsLen (n + 1)

/-- Membership characterization for `allWordsUpTo`. -/
theorem mem_allWordsUpTo_iff (n : Nat) (w : Word) : w ∈ allWordsUpTo n ↔ w.length ≤ n := by
  induction n with
  | zero => cases w <;> simp [allWordsUpTo]
  | succ k ih =>
      simp only [allWordsUpTo, List.mem_append, ih, mem_allWordsLen_iff]
      omega

/-- Concrete alternating quantifier specification for `BoundedQuant k ex`: pairs `k` explicit
polynomial quantifier bounds with an oracle-free polynomial-time base `OracleProg`. -/
inductive QuantSpec : Nat → Bool → Type
  -- Base `InP` predicate given by an oracle-free `OracleProg` and its polynomial step bound.
  | base (ex : Bool) (p : OracleProg) (T : PolyBound) : QuantSpec 0 ex
  -- Existential bounded quantifier level over an inner `QuantSpec k false`.
  | existsStep {k : Nat} (bound : PolyBound) (inner : QuantSpec k false) : QuantSpec (k + 1) true
  -- Universal bounded quantifier level over an inner `QuantSpec k true`.
  | forallStep {k : Nat} (bound : PolyBound) (inner : QuantSpec k true) : QuantSpec (k + 1) false

/-- Recursion stack depth of a `QuantSpec` DFS simulation (exact count of active quantifier frames). -/
def quantStackDepth {k : Nat} {ex : Bool} : QuantSpec k ex → Nat
  | .base _ _ _ => 0
  | .existsStep _ inner => quantStackDepth inner + 1
  | .forallStep _ inner => quantStackDepth inner + 1

/-- The recursion stack depth of any `QuantSpec k ex` equals `k`. -/
theorem quantStackDepth_eq {k : Nat} {ex : Bool} (q : QuantSpec k ex) : quantStackDepth q = k := by
  induction q with
  | base _ _ _ => rfl
  | existsStep _ _ ih => simp [quantStackDepth, ih]
  | forallStep _ _ ih => simp [quantStackDepth, ih]

/-- Peak total tape width (stack frames plus base program space) of recursive DFS evaluation on
inputs of length `n`. -/
def quantPeakTapeWidth {k : Nat} {ex : Bool} : QuantSpec k ex → Nat → Nat
  | .base _ _ T, n => n + T.eval n
  | .existsStep b inner, n =>
      (n + b.eval n) + quantPeakTapeWidth inner (2 * n + b.eval n + 2)
  | .forallStep b inner, n =>
      (n + b.eval n) + quantPeakTapeWidth inner (2 * n + b.eval n + 2)

/-- Explicit polynomial upper bound on `quantPeakTapeWidth`. -/
def quantPeakTapeBound {k : Nat} {ex : Bool} : QuantSpec k ex → PolyBound
  | .base _ _ T => PolyBound.lin.add T
  | .existsStep b inner =>
      let childArg := ((PolyBound.const 2).mul PolyBound.lin).add (b.add (PolyBound.const 2))
      (PolyBound.lin.add b).add ((quantPeakTapeBound inner).comp childArg)
  | .forallStep b inner =>
      let childArg := ((PolyBound.const 2).mul PolyBound.lin).add (b.add (PolyBound.const 2))
      (PolyBound.lin.add b).add ((quantPeakTapeBound inner).comp childArg)

/-- `quantPeakTapeWidth` is strictly bounded by `quantPeakTapeBound` for every input length `n`. -/
theorem quantPeakTapeWidth_le {k : Nat} {ex : Bool} (q : QuantSpec k ex) :
    ∀ n : Nat, quantPeakTapeWidth q n ≤ (quantPeakTapeBound q).eval n := by
  induction q with
  | base _ _ T =>
      intro n
      have h := PolyBound.le_add PolyBound.lin T n
      simp only [quantPeakTapeWidth, quantPeakTapeBound, PolyBound.eval_lin] at h ⊢; omega
  | existsStep b inner ih =>
      intro n
      let childArg := ((PolyBound.const 2).mul PolyBound.lin).add (b.add (PolyBound.const 2))
      have harg : 2 * n + b.eval n + 2 ≤ childArg.eval n := by
        have h1 := PolyBound.le_add ((PolyBound.const 2).mul PolyBound.lin) (b.add (PolyBound.const 2)) n
        have h2 := PolyBound.eval_mul (PolyBound.const 2) PolyBound.lin n
        have h3 := PolyBound.le_add b (PolyBound.const 2) n
        simp only [PolyBound.eval_const, PolyBound.eval_lin] at h2 h3
        dsimp only [childArg]; omega
      have hinner : quantPeakTapeWidth inner (2 * n + b.eval n + 2) ≤
          ((quantPeakTapeBound inner).comp childArg).eval n :=
        Nat.le_trans (ih _) (Nat.le_trans ((quantPeakTapeBound inner).mono harg)
          ((quantPeakTapeBound inner).eval_comp_le childArg n))
      have h1 := PolyBound.le_add (PolyBound.lin.add b) ((quantPeakTapeBound inner).comp childArg) n
      have h2 := PolyBound.le_add PolyBound.lin b n
      simp only [PolyBound.eval_lin] at h2
      dsimp only [childArg] at h1 hinner
      simp only [quantPeakTapeWidth, quantPeakTapeBound]; omega
  | forallStep b inner ih =>
      intro n
      let childArg := ((PolyBound.const 2).mul PolyBound.lin).add (b.add (PolyBound.const 2))
      have harg : 2 * n + b.eval n + 2 ≤ childArg.eval n := by
        have h1 := PolyBound.le_add ((PolyBound.const 2).mul PolyBound.lin) (b.add (PolyBound.const 2)) n
        have h2 := PolyBound.eval_mul (PolyBound.const 2) PolyBound.lin n
        have h3 := PolyBound.le_add b (PolyBound.const 2) n
        simp only [PolyBound.eval_const, PolyBound.eval_lin] at h2 h3
        dsimp only [childArg]; omega
      have hinner : quantPeakTapeWidth inner (2 * n + b.eval n + 2) ≤
          ((quantPeakTapeBound inner).comp childArg).eval n :=
        Nat.le_trans (ih _) (Nat.le_trans ((quantPeakTapeBound inner).mono harg)
          ((quantPeakTapeBound inner).eval_comp_le childArg n))
      have h1 := PolyBound.le_add (PolyBound.lin.add b) ((quantPeakTapeBound inner).comp childArg) n
      have h2 := PolyBound.le_add PolyBound.lin b n
      simp only [PolyBound.eval_lin] at h2
      dsimp only [childArg] at h1 hinner
      simp only [quantPeakTapeWidth, quantPeakTapeBound]; omega

/-- Recursive depth-first polynomial-space evaluator for `QuantSpec`. -/
def evalQuantSpec {k : Nat} {ex : Bool} : QuantSpec k ex → Word → Bool
  | .base _ p _, x => wordToBool (runProg emptyOracle p x).val
  | .existsStep b inner, x =>
      (allWordsUpTo (b.eval x.length)).any (fun y => evalQuantSpec inner (pairWord x y))
  | .forallStep b inner, x =>
      (allWordsUpTo (b.eval x.length)).all (fun y => evalQuantSpec inner (pairWord x y))

/-- Well-formedness of a `QuantSpec`: its base `OracleProg` is oracle-free and runs within `T`. -/
def QuantSpec.Valid {k : Nat} {ex : Bool} : QuantSpec k ex → Prop
  | .base _ p T => p.isOracleFree = true ∧ PolyTimeProg emptyOracle p T
  | .existsStep _ inner => inner.Valid
  | .forallStep _ inner => inner.Valid

/-- Every `BoundedQuant k ex L` has a valid `QuantSpec k ex` whose recursive DFS evaluator decides
`L` with stack depth `k` and polynomial total tape width. -/
theorem boundedQuant_exists_quantSpec (k : Nat) :
    ∀ (ex : Bool) (L : Lang), BoundedQuant k ex L →
      ∃ q : QuantSpec k ex, q.Valid ∧ ∀ x : Word, evalQuantSpec q x = L x := by
  induction k with
  | zero =>
      intro ex L hL
      have hP : InP L := by cases ex <;> exact hL
      obtain ⟨p, T, hfree, hT, hv⟩ := hP
      exact ⟨.base ex p T, ⟨hfree, hT⟩, hv⟩
  | succ k ih =>
      intro ex L hL
      cases ex with
      | true =>
          obtain ⟨b, R, hR, hspec⟩ := hL
          obtain ⟨qR, hqV, hqEq⟩ := ih false R hR
          refine ⟨.existsStep b qR, hqV, fun x => ?_⟩
          apply Bool.eq_iff_iff.mpr
          simp only [evalQuantSpec, List.any_eq_true, mem_allWordsUpTo_iff, hqEq, hspec x]
      | false =>
          obtain ⟨b, R, hR, hspec⟩ := hL
          obtain ⟨qR, hqV, hqEq⟩ := ih true R hR
          refine ⟨.forallStep b qR, hqV, fun x => ?_⟩
          apply Bool.eq_iff_iff.mpr
          simp only [evalQuantSpec, List.all_eq_true, mem_allWordsUpTo_iff, hqEq, hspec x]

/-- **Explicit Stack-Depth × Polynomial-Width Simulation of `PH`:**
Every `L ∈ PH` is decided by a valid recursive alternating-quantifier simulator `q : QuantSpec k true`
using stack depth `k` and total tape width bounded by a polynomial `S(|x|) = (quantPeakTapeBound q).eval |x|`. -/
theorem ph_recursive_stack_space_bound {L : Lang} (hL : InPH L) :
    ∃ (k : Nat) (q : QuantSpec k true),
      q.Valid ∧
      quantStackDepth q = k ∧
      (∀ x : Word, quantPeakTapeWidth q x.length ≤ (quantPeakTapeBound q).eval x.length) ∧
      (∀ x : Word, evalQuantSpec q x = L x) := by
  obtain ⟨k, hk⟩ := hL
  obtain ⟨q, hV, hEq⟩ := boundedQuant_exists_quantSpec k true L ((stockmeyer76_theorem_4_1_sigma k L).mp hk)
  exact ⟨k, q, hV, quantStackDepth_eq q, fun x => quantPeakTapeWidth_le q x.length, hEq⟩

/-- Bijective base-2 successor `incBits` enumerating all binary words in shortlex order:
`[] → [false] → [true] → [false, false] → [true, false] → [false, true] → [true, true] → ...`. -/
def incBits : Word → Word
  | [] => [false]
  | false :: bs => true :: bs
  | true :: bs => false :: incBits bs

/-- Bijective base-2 index of a word `w` in the `incBits` enumeration. -/
def wordToNat : Word → Nat
  | [] => 0
  | false :: bs => 2 * wordToNat bs + 1
  | true :: bs => 2 * wordToNat bs + 2

/-- `incBits` increments `wordToNat` by exactly `1`. -/
@[simp] theorem wordToNat_incBits (w : Word) : wordToNat (incBits w) = wordToNat w + 1 := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      cases b with
      | false => simp [incBits, wordToNat]
      | true => simp [incBits, wordToNat, ih]; omega

/-- `wordToNat` is injective on `Word`. -/
theorem wordToNat_injective : Function.Injective wordToNat := by
  intro w₁
  induction w₁ with
  | nil =>
      intro w₂ h; cases w₂ with
      | nil => rfl
      | cons b bs => cases b <;> simp [wordToNat] at h
  | cons b₁ bs₁ ih =>
      intro w₂ h; cases w₂ with
      | nil => cases b₁ <;> simp [wordToNat] at h
      | cons b₂ bs₂ =>
          cases b₁ <;> cases b₂ <;> simp only [wordToNat] at h
          · exact congrArg (false :: ·) (ih (by omega))
          · omega
          · omega
          · exact congrArg (true :: ·) (ih (by omega))

/-- Exact `wordToNat` of the all-`true` word of length `n`: `2 ^ (n + 1) - 2`. -/
theorem wordToNat_replicate_true (n : Nat) :
    wordToNat (List.replicate n true) + 2 = 2 ^ (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, wordToNat, Nat.pow_succ]; omega

/-- Sharp length-range bounds for `wordToNat w`: `2^|w| - 1 ≤ wordToNat w` and
`wordToNat w + 2 ≤ 2^(|w| + 1)`. -/
theorem wordToNat_bounds (w : Word) :
    2 ^ w.length ≤ wordToNat w + 1 ∧ wordToNat w + 2 ≤ 2 ^ (w.length + 1) := by
  induction w with
  | nil => simp [wordToNat]
  | cons b bs ih =>
      cases b <;> simp only [wordToNat, List.length_cons, Nat.pow_succ] <;> omega

/-- Length characterization via `wordToNat`: `w.length ≤ B ↔ wordToNat w + 2 ≤ 2 ^ (B + 1)`. -/
theorem length_le_iff_wordToNat (w : Word) (B : Nat) :
    w.length ≤ B ↔ wordToNat w + 2 ≤ 2 ^ (B + 1) := by
  obtain ⟨hlo, hhi⟩ := wordToNat_bounds w
  constructor
  · intro hle
    exact Nat.le_trans hhi (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hle))
  · intro hle
    by_contra hgt
    have h1 : B + 1 ≤ w.length := by omega
    have h2 : 2 ^ (B + 1) ≤ 2 ^ w.length := Nat.pow_le_pow_right (by omega) h1
    omega

/-- `List.reverse` is `PolyTimeFn` via `wordRevProg`. -/
theorem polyTimeFn_reverse : PolyTimeFn List.reverse :=
  ⟨wordRevProg, ⟨60, 2⟩, wordRevProg_isOracleFree,
    fun x => (runProg_wordRevProg emptyOracle x).2,
    fun x => (runProg_wordRevProg emptyOracle x).1⟩

/-- `incBits` is `PolyTimeFn` (linear-scan carry propagation followed by `wordRevProg`). -/
theorem polyTimeFn_incBits : PolyTimeFn incBits := by
  let step : Word → Word := fun u =>
    let st := sndWord u
    let c := wordToBool (fstWord st)
    let rev := fstWord (sndWord st)
    let rem := sndWord (sndWord st)
    let b := rem.headD false
    if c then
      if b then pairWord [true] (pairWord (false :: rev) rem.tail)
      else pairWord [false] (pairWord (true :: rev) rem.tail)
    else pairWord [false] (pairWord (b :: rev) rem.tail)
  have hstep : PolyTimeFn step := by
    have ust := polyTimeFn_snd
    have uc := polyTimeFn_comp polyTimeFn_fst ust
    have urev := polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd ust)
    have urem := polyTimeFn_comp polyTimeFn_snd (polyTimeFn_comp polyTimeFn_snd ust)
    have ub := polyTimeFn_head urem
    have utl := polyTimeFn_tail urem
    refine polyTimeFn_of_eq
      (polyTimeFn_ite uc
        (polyTimeFn_ite ub
          (polyTimeFn_pair (polyTimeFn_const [true]) (polyTimeFn_pair (polyTimeFn_cons false urev) utl))
          (polyTimeFn_pair (polyTimeFn_const [false]) (polyTimeFn_pair (polyTimeFn_cons true urev) utl)))
        (polyTimeFn_pair (polyTimeFn_const [false])
          (polyTimeFn_pair (polyTimeFn_ite ub (polyTimeFn_cons true urev) (polyTimeFn_cons false urev)) utl)))
      fun u => ?_
    simp only [step, wordToBool_singleton]
    split
    · split <;> rfl
    · cases (sndWord (sndWord (sndWord u))).headD false <;> rfl
  let init : Word → Word := fun w => pairWord [true] (pairWord [] w)
  have hinit : PolyTimeFn init :=
    polyTimeFn_pair (polyTimeFn_const [true]) (polyTimeFn_pair (polyTimeFn_const []) polyTimeFn_id)
  let Minc : PolyBound := ((PolyBound.const 4).mul PolyBound.lin).add (PolyBound.const 16)
  have hMinc : ∀ x : Word, 4 * x.length + 16 ≤ Minc.eval x.length := by
    intro x
    have h1 := PolyBound.le_add ((PolyBound.const 4).mul PolyBound.lin) (PolyBound.const 16) x.length
    have h2 := PolyBound.eval_mul (PolyBound.const 4) PolyBound.lin x.length
    simp only [PolyBound.eval_const, PolyBound.eval_lin] at h1 h2; dsimp only [Minc]; omega
  let stepC : Word → Word := fun u =>
    let out := step u
    if decide (out.length ≤ Minc.eval (fstWord u).length) then out else []
  have hstepC : PolyTimeFn stepC :=
    polyTimeFn_of_eq
      (polyTimeFn_ite (polyTimeFn_lenLe hstep (polyTimeFn_comp (polyTimeFn_polyUnary Minc) polyTimeFn_fst))
        hstep (polyTimeFn_const [])) fun u => by simp [stepC]
  have hloop : PolyTimeFn (fun w => iterFn stepC w w.length (init w)) := by
    refine polyTimeFn_iter_bounded Minc polyTimeFn_id hinit hstepC ?_ ?_
    · intro x; have := hMinc x; simp only [init, pairWord_length, List.length_singleton, List.length_nil]; omega
    · intro x _ _; simp only [stepC, fstWord_pairWord]; split
      · next hc => exact of_decide_eq_true hc
      · exact Nat.zero_le _
  have hfin : PolyTimeFn (fun w =>
      let r := iterFn stepC w w.length (init w)
      let rev := fstWord (sndWord r)
      (if wordToBool (fstWord r) then false :: rev else rev).reverse) :=
    polyTimeFn_comp polyTimeFn_reverse
      (polyTimeFn_ite (polyTimeFn_comp polyTimeFn_fst hloop)
        (polyTimeFn_cons false (polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd hloop)))
        (polyTimeFn_comp polyTimeFn_fst (polyTimeFn_comp polyTimeFn_snd hloop)))
  refine polyTimeFn_of_eq hfin fun w => ?_
  have haux : ∀ (x rem rev : Word) (c : Bool),
      rem.length + rev.length ≤ x.length →
      let r := iterFn stepC x rem.length (pairWord [c] (pairWord rev rem))
      (if wordToBool (fstWord r) then false :: fstWord (sndWord r) else fstWord (sndWord r)).reverse =
        rev.reverse ++ (if c then incBits rem else rem) := by
    intro x rem
    induction rem with
    | nil =>
        intro rev c _
        cases c <;> simp [iterFn, incBits]
    | cons b bs ih =>
        intro rev c hsum
        simp only [List.length_cons] at hsum ⊢
        have hM := hMinc x
        have hlen_ok : ∀ (c' b' : Bool),
            (pairWord [c'] (pairWord (b' :: rev) bs)).length ≤ Minc.eval x.length := by
          intro _ _; rw [pairWord_length, pairWord_length]
          simp only [List.length_cons, List.length_nil]; omega
        cases c with
        | false =>
            have hst : stepC (pairWord x (pairWord [false] (pairWord rev (b :: bs)))) =
                pairWord [false] (pairWord (b :: rev) bs) := by
              simp only [stepC, step, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton,
                Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, hlen_ok false b,
                decide_true]
            have hiter : iterFn stepC x (bs.length + 1) (pairWord [false] (pairWord rev (b :: bs))) =
                iterFn stepC x bs.length (pairWord [false] (pairWord (b :: rev) bs)) := by
              simp only [iterFn, hst]
            simpa [hiter, List.reverse_cons, List.append_assoc] using ih (b :: rev) false (by simp; omega)
        | true =>
            cases b with
            | false =>
                have hst : stepC (pairWord x (pairWord [true] (pairWord rev (false :: bs)))) =
                    pairWord [false] (pairWord (true :: rev) bs) := by
                  simp only [stepC, step, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton,
                    Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, hlen_ok false true,
                    decide_true]
                have hiter : iterFn stepC x (bs.length + 1) (pairWord [true] (pairWord rev (false :: bs))) =
                    iterFn stepC x bs.length (pairWord [false] (pairWord (true :: rev) bs)) := by
                  simp only [iterFn, hst]
                simpa [hiter, incBits, List.reverse_cons, List.append_assoc] using
                  ih (true :: rev) false (by simp; omega)
            | true =>
                have hst : stepC (pairWord x (pairWord [true] (pairWord rev (true :: bs)))) =
                    pairWord [true] (pairWord (false :: rev) bs) := by
                  simp only [stepC, step, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton,
                    ↓reduceIte, List.headD_cons, List.tail_cons, hlen_ok true false, decide_true]
                have hiter : iterFn stepC x (bs.length + 1) (pairWord [true] (pairWord rev (true :: bs))) =
                    iterFn stepC x bs.length (pairWord [true] (pairWord (false :: rev) bs)) := by
                  simp only [iterFn, hst]
                simpa [hiter, incBits, List.reverse_cons, List.append_assoc] using
                  ih (false :: rev) true (by simp; omega)
  simpa [init] using haux w w [] true (by simp)

/-- Concrete halting-aware bounded-space transition loop: runs `step` on `pairWord x st` for `n`
steps, freezing immediately as soon as `wordToBool st = true` (halted flag in bit `0`). -/
def runSpaceSteps (step : Word → Word) (x : Word) : Nat → Word → Word
  | 0, st => st
  | n + 1, st =>
      if wordToBool st then st else runSpaceSteps step x n (step (pairWord x st))

/-- Composition law for `runSpaceSteps`. -/
theorem runSpaceSteps_add (step : Word → Word) (x : Word) (a b : Nat) (st : Word) :
    runSpaceSteps step x (a + b) st = runSpaceSteps step x b (runSpaceSteps step x a st) := by
  induction a generalizing st with
  | zero => simp [runSpaceSteps]
  | succ k ih =>
      rw [Nat.succ_add]
      simp only [runSpaceSteps]
      split
      · next h =>
          have hfr : ∀ m, runSpaceSteps step x m st = st := by
            intro m; cases m with
            | zero => rfl
            | succ r => simp [runSpaceSteps, h]
          exact (hfr b).symm
      · exact ih _

/-- Once `runSpaceSteps` halts (`wordToBool = true`) at step `a`, all later budgets `b ≥ a` yield
the identical halted configuration. -/
theorem runSpaceSteps_halted_mono {step : Word → Word} {x st : Word} {a b : Nat}
    (h : wordToBool (runSpaceSteps step x a st) = true) (hab : a ≤ b) :
    runSpaceSteps step x b st = runSpaceSteps step x a st := by
  rw [show b = a + (b - a) by omega, runSpaceSteps_add]
  cases b - a with
  | zero => rfl
  | succ r => simp [runSpaceSteps, h]

/-- If `step` preserves configuration length `≤ B`, so does `runSpaceSteps`. -/
theorem runSpaceSteps_length_le {step : Word → Word} {x st : Word} {B n : Nat}
    (hinit : st.length ≤ B)
    (hstep : ∀ u, u.length ≤ B → (step (pairWord x u)).length ≤ B) :
    (runSpaceSteps step x n st).length ≤ B := by
  induction n generalizing st with
  | zero => exact hinit
  | succ k ih =>
      simp only [runSpaceSteps]
      split
      · exact hinit
      · exact ih (hstep st hinit)

/-- Existence of a first halting step `t ≤ N` whenever a machine halts within `N` steps. -/
theorem exists_first_halt {step : Word → Word} {x st : Word} {N : Nat}
    (h : wordToBool (runSpaceSteps step x N st) = true) :
    ∃ t ≤ N, wordToBool (runSpaceSteps step x t st) = true ∧
      ∀ j < t, wordToBool (runSpaceSteps step x j st) = false := by
  induction N generalizing st with
  | zero => exact ⟨0, Nat.le_refl 0, h, fun j hj => by omega⟩
  | succ m ih =>
      by_cases h0 : wordToBool st = true
      · exact ⟨0, Nat.zero_le _, h0, fun j hj => by omega⟩
      · have h0f : wordToBool st = false := Bool.eq_false_iff.mpr h0
        simp only [runSpaceSteps, h0f, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨t, ht, hhalt, hmin⟩ := ih h
        refine ⟨t + 1, Nat.succ_le_succ ht, ?_, fun j hj => ?_⟩
        · simp only [runSpaceSteps, h0f, Bool.false_eq_true, ↓reduceIte]; exact hhalt
        · cases j with
          | zero => exact h0f
          | succ r =>
              simp only [runSpaceSteps, h0f, Bool.false_eq_true, ↓reduceIte]
              exact hmin r (Nat.lt_of_succ_lt_succ hj)

/-- Concrete deterministic polynomial space (`InPSPACE`): an oracle-free `PolyTimeFn` machine
`(init, step, acc)` whose tape configuration stays within `S(|x|)` bits and halts within `2^S(|x|)`
transitions. -/
def InPSPACE (L : Lang) : Prop :=
  ∃ (init step acc : Word → Word) (S : PolyBound),
    PolyTimeFn init ∧ PolyTimeFn step ∧ PolyTimeFn acc ∧
    (∀ x : Word, (init x).length ≤ S.eval x.length) ∧
    (∀ x st : Word, st.length ≤ S.eval x.length → (step (pairWord x st)).length ≤ S.eval x.length) ∧
    (∀ x : Word, wordToBool (runSpaceSteps step x (2 ^ S.eval x.length) (init x)) = true) ∧
    (∀ x : Word, L x = wordToBool (acc (pairWord x (runSpaceSteps step x (2 ^ S.eval x.length) (init x)))))

/-- Countable Gödel code for a concrete `InPSPACE` machine `(S, pInit, pStep, pAcc)`. -/
def encodeSpaceCode (S : PolyBound) (pi ps pa : OracleProg) : Nat :=
  Nat.pair (Nat.pair S.coeff S.deg)
    (Nat.pair (encodeProgNat pi) (Nat.pair (encodeProgNat ps) (encodeProgNat pa)))

/-- Injectivity of `encodeSpaceCode`. -/
theorem encodeSpaceCode_injective {S₁ S₂ : PolyBound} {pi₁ pi₂ ps₁ ps₂ pa₁ pa₂ : OracleProg}
    (h : encodeSpaceCode S₁ pi₁ ps₁ pa₁ = encodeSpaceCode S₂ pi₂ ps₂ pa₂) :
    S₁ = S₂ ∧ pi₁ = pi₂ ∧ ps₁ = ps₂ ∧ pa₁ = pa₂ := by
  have h1 := congrArg Nat.unpair h
  simp only [encodeSpaceCode, Nat.unpair_pair, Prod.mk.injEq] at h1
  have hS := congrArg Nat.unpair h1.1
  simp only [Nat.unpair_pair, Prod.mk.injEq] at hS
  have hP := congrArg Nat.unpair h1.2
  simp only [Nat.unpair_pair, Prod.mk.injEq] at hP
  have hQ := congrArg Nat.unpair hP.2
  simp only [Nat.unpair_pair, Prod.mk.injEq] at hQ
  cases S₁; cases S₂; simp only at hS
  obtain ⟨hSc, hSd⟩ := hS
  exact ⟨by subst hSc; subst hSd; rfl,
    encodeProgNat_injective hP.1, encodeProgNat_injective hQ.1, encodeProgNat_injective hQ.2⟩

private theorem wordToBool_cons_local (b : Bool) (w : Word) : wordToBool (b :: w) = b := by
  cases b <;> rfl

/-- **Non-Vacuity of `InPSPACE`:** diagonalization over countable `SpaceCode` machines exhibits a
concrete language strictly outside `InPSPACE`. -/
theorem exists_lang_not_inPSPACE : ∃ L : Lang, ¬ InPSPACE L := by
  classical
  let diag : Lang := fun x =>
    if h : ∃ cfg : PolyBound × OracleProg × OracleProg × OracleProg,
        encodeSpaceCode cfg.1 cfg.2.1 cfg.2.2.1 cfg.2.2.2 = x.length then
      let cfg := Classical.choose h
      !(wordToBool (runProg emptyOracle cfg.2.2.2 (pairWord x
        (runSpaceSteps (fun z => (runProg emptyOracle cfg.2.2.1 z).val) x
          (2 ^ cfg.1.eval x.length) (runProg emptyOracle cfg.2.1 x).val))).val)
    else false
  refine ⟨diag, ?_⟩
  rintro ⟨init, step, acc, S, ⟨pi, _, _, _, hpi⟩, ⟨ps, _, _, _, hps⟩, ⟨pa, _, _, _, hpa⟩, _, _, _, hacc⟩
  let x : Word := List.replicate (encodeSpaceCode S pi ps pa) true
  have hex : ∃ cfg : PolyBound × OracleProg × OracleProg × OracleProg,
      encodeSpaceCode cfg.1 cfg.2.1 cfg.2.2.1 cfg.2.2.2 = x.length :=
    ⟨(S, pi, ps, pa), by simp [x]⟩
  have hcfg : Classical.choose hex = (S, pi, ps, pa) := by
    have hsp : encodeSpaceCode (Classical.choose hex).1 (Classical.choose hex).2.1
        (Classical.choose hex).2.2.1 (Classical.choose hex).2.2.2 =
        encodeSpaceCode S pi ps pa :=
      (Classical.choose_spec hex).trans (List.length_replicate)
    obtain ⟨h1, h2, h3, h4⟩ := encodeSpaceCode_injective hsp
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
  have hstep_eq : (fun z => (runProg emptyOracle ps z).val) = step := funext hps
  have hval := hacc x
  simp only [diag, hex, ↓reduceDIte, hcfg, hstep_eq, hpi x, hpa] at hval
  cases h : wordToBool (acc (pairWord x (runSpaceSteps step x (2 ^ S.eval x.length) (init x)))) <;>
    simp [h] at hval

/-- `InP ⊆ InPSPACE` (0-step halted initialization). -/
theorem inP_subset_inPSPACE {L : Lang} (hL : InP L) : InPSPACE L := by
  refine ⟨fun x => [true, L x], fun z => sndWord z, fun z => (sndWord z).tail,
    PolyBound.const 2, polyTimeFn_cons true (polyTimeFn_of_inP hL), polyTimeFn_snd,
    polyTimeFn_tail polyTimeFn_snd,
    fun x => by simp [PolyBound.eval_const],
    fun _ st hst => by simpa using hst,
    fun x => by
      have h2 : 2 ^ (PolyBound.const 2).eval x.length = 4 := by simp [PolyBound.eval_const]
      rw [h2]; simp [runSpaceSteps, wordToBool_cons_local],
    fun x => by
      have h2 : 2 ^ (PolyBound.const 2).eval x.length = 4 := by simp [PolyBound.eval_const]
      rw [h2]; simp [runSpaceSteps, wordToBool_cons_local]⟩

/-- `InPSPACE` is closed under complement. -/
theorem inPSPACE_comp {L : Lang} (hL : InPSPACE L) : InPSPACE (compLang L) := by
  obtain ⟨init, step, acc, S, hi, hs, ha, hilen, hslen, hhalt, hacc⟩ := hL
  refine ⟨init, step, fun z => [!wordToBool (acc z)], S, hi, hs, polyTimeFn_notB ha,
    hilen, hslen, hhalt, fun x => by simp [compLang, hacc x]⟩

/-- `InPSPACE` is closed downward under `≤_m^p`. -/
theorem inPSPACE_of_polyManyOne {L₁ L₂ : Lang} (hred : PolyManyOneRed L₁ L₂) (h₂ : InPSPACE L₂) :
    InPSPACE L₁ := by
  obtain ⟨f, hf, hfeq⟩ := hred
  obtain ⟨Tf, hTf⟩ := polyTimeFn_length_bound hf
  obtain ⟨init, step, acc, S, hi, hs, ha, hilen, hslen, hhalt, hacc⟩ := h₂
  let S' := S.comp Tf
  have hSle : ∀ x : Word, S.eval (f x).length ≤ S'.eval x.length := fun x =>
    Nat.le_trans (S.mono (hTf x)) (S.eval_comp_le Tf x.length)
  let step' : Word → Word := fun z =>
    let out := step (pairWord (f (fstWord z)) (sndWord z))
    if decide (out.length ≤ S'.eval (fstWord z).length) then out else [true]
  have hstep' : PolyTimeFn step' := by
    have hout := polyTimeFn_comp hs (polyTimeFn_pair (polyTimeFn_comp hf polyTimeFn_fst) polyTimeFn_snd)
    have hS' := polyTimeFn_comp (polyTimeFn_polyUnary S') polyTimeFn_fst
    exact polyTimeFn_of_eq (polyTimeFn_ite (polyTimeFn_lenLe hout hS') hout (polyTimeFn_const [true]))
      fun z => by simp [step']
  have hsim : ∀ (x : Word) (n : Nat) (st : Word), st.length ≤ S.eval (f x).length →
      runSpaceSteps step' x n st = runSpaceSteps step (f x) n st := by
    intro x n
    induction n with
    | zero => intro _ _; rfl
    | succ k ih =>
        intro st hst
        simp only [runSpaceSteps]
        split
        · rfl
        · have h1 := hslen (f x) st hst
          have h2 : (step (pairWord (f x) st)).length ≤ S'.eval x.length := Nat.le_trans h1 (hSle x)
          have hse : step' (pairWord x st) = step (pairWord (f x) st) := by
            simp [step', h2]
          rw [hse]
          exact ih _ h1
  refine ⟨fun x => init (f x), step', fun z => acc (pairWord (f (fstWord z)) (sndWord z)), S',
    polyTimeFn_comp hi hf, hstep',
    polyTimeFn_comp ha (polyTimeFn_pair (polyTimeFn_comp hf polyTimeFn_fst) polyTimeFn_snd),
    fun x => Nat.le_trans (hilen (f x)) (hSle x),
    fun x st _ => by
      simp only [step', fstWord_pairWord, sndWord_pairWord]
      split
      · next hc => exact of_decide_eq_true hc
      · have hpos : 1 ≤ S'.eval x.length := by
          have := hhalt (f x)
          have hl := runSpaceSteps_length_le (hilen (f x)) (hslen (f x)) (n := 2 ^ S.eval (f x).length)
          cases hst : runSpaceSteps step (f x) (2 ^ S.eval (f x).length) (init (f x)) with
          | nil => rw [hst] at this; cases this
          | cons _ _ => rw [hst] at hl; have := hSle x; simp at hl; omega
        simpa using hpos,
    fun x => ?_, fun x => ?_⟩
  · rw [hsim x _ _ (hilen (f x)),
      runSpaceSteps_halted_mono (hhalt (f x)) (Nat.pow_le_pow_right (by omega) (hSle x))]
    exact hhalt (f x)
  · rw [hsim x _ _ (hilen (f x)),
      runSpaceSteps_halted_mono (hhalt (f x)) (Nat.pow_le_pow_right (by omega) (hSle x)),
      hfeq x, hacc (f x)]
    simp

/-- `InPSPACE` is closed under polynomial-length bounded existential quantification (enumerating
candidate witnesses in shortlex `incBits` order while reusing polynomial space). -/
theorem inPSPACE_bounded_exists {p : PolyBound} {L R : Lang} (hR : InPSPACE R)
    (hspec : ∀ x : Word, L x = true ↔ ∃ y : Word, y.length ≤ p.eval x.length ∧ R (pairWord x y) = true) :
    InPSPACE L := by
  obtain ⟨initR, stepR, accR, SR, hiR, hsR, haR, hiRlen, hsRlen, hRhalt, hRacc⟩ := hR
  let Ppair : PolyBound := ((PolyBound.const 2).mul PolyBound.lin).add (p.add (PolyBound.const 2))
  let Snew : PolyBound := ((PolyBound.const 2).mul p).add ((SR.comp Ppair).add (PolyBound.const 4))
  have hPpair : ∀ x y : Word, y.length ≤ p.eval x.length → (pairWord x y).length ≤ Ppair.eval x.length := by
    intro x y hy; rw [pairWord_length]
    have h1 := PolyBound.le_add ((PolyBound.const 2).mul PolyBound.lin) (p.add (PolyBound.const 2)) x.length
    have h2 := PolyBound.eval_mul (PolyBound.const 2) PolyBound.lin x.length
    have h3 := PolyBound.le_add p (PolyBound.const 2) x.length
    simp only [PolyBound.eval_const, PolyBound.eval_lin] at h2 h3
    dsimp only [Ppair]; omega
  have hSnew_ge : ∀ x : Word, 2 * p.eval x.length + (SR.comp Ppair).eval x.length + 4 ≤ Snew.eval x.length := by
    intro x
    have h1 := PolyBound.le_add ((PolyBound.const 2).mul p) ((SR.comp Ppair).add (PolyBound.const 4)) x.length
    have h2 := PolyBound.eval_mul (PolyBound.const 2) p x.length
    have h3 := PolyBound.le_add (SR.comp Ppair) (PolyBound.const 4) x.length
    simp only [PolyBound.eval_const] at h2 h3
    dsimp only [Snew]; omega
  let init : Word → Word := fun x => false :: pairWord [] (initR (pairWord x []))
  let rawStep : Word → Word := fun u =>
    let x := fstWord u
    let st := sndWord u
    if wordToBool st then st
    else
      let y := fstWord st.tail
      let sub := sndWord st.tail
      if !wordToBool sub then false :: pairWord y (stepR (pairWord (pairWord x y) sub))
      else if wordToBool (accR (pairWord (pairWord x y) sub)) then [true, true]
      else if y == List.replicate (p.eval x.length) true then [true, false]
      else let y' := incBits y; false :: pairWord y' (initR (pairWord x y'))
  let step : Word → Word := fun u =>
    let out := rawStep u
    if decide (out.length ≤ Snew.eval (fstWord u).length) then out else [true, false]
  have hinitPT : PolyTimeFn init :=
    polyTimeFn_cons false (polyTimeFn_pair (polyTimeFn_const [])
      (polyTimeFn_comp hiR (polyTimeFn_pair polyTimeFn_id (polyTimeFn_const []))))
  have hrawStepPT : PolyTimeFn rawStep := by
    have ux := polyTimeFn_fst
    have ust := polyTimeFn_snd
    have utl := polyTimeFn_tail ust
    have uy := polyTimeFn_comp polyTimeFn_fst utl
    have usub := polyTimeFn_comp polyTimeFn_snd utl
    have uxy := polyTimeFn_pair ux uy
    have ustep := polyTimeFn_comp hsR (polyTimeFn_pair uxy usub)
    have uacc := polyTimeFn_comp haR (polyTimeFn_pair uxy usub)
    have ulast := polyTimeFn_eqWord uy (polyTimeFn_comp (polyTimeFn_polyUnary p) ux)
    have uy' := polyTimeFn_comp polyTimeFn_incBits uy
    have unext := polyTimeFn_cons false (polyTimeFn_pair uy' (polyTimeFn_comp hiR (polyTimeFn_pair ux uy')))
    refine polyTimeFn_of_eq
      (polyTimeFn_ite ust ust
        (polyTimeFn_ite (polyTimeFn_notB usub)
          (polyTimeFn_cons false (polyTimeFn_pair uy ustep))
          (polyTimeFn_ite uacc (polyTimeFn_const [true, true])
            (polyTimeFn_ite ulast (polyTimeFn_const [true, false]) unext)))) fun u => ?_
    simp only [rawStep, wordToBool_singleton]
  have hstepPT : PolyTimeFn step :=
    polyTimeFn_of_eq
      (polyTimeFn_ite (polyTimeFn_lenLe hrawStepPT (polyTimeFn_comp (polyTimeFn_polyUnary Snew) polyTimeFn_fst))
        hrawStepPT (polyTimeFn_const [true, false])) fun u => by simp [step]
  have hmain : ∀ x : Word,
      runSpaceSteps step x (2 ^ Snew.eval x.length) (init x) = [true, L x] := by
    classical
    intro x
    let M := (SR.comp Ppair).eval x.length
    let K := 2 ^ M + 1
    let Nmax := 2 ^ (p.eval x.length + 1) - 2
    have hK_total : (Nmax + 1) * K ≤ 2 ^ Snew.eval x.length := by
      have hp2 : 2 ≤ 2 ^ (p.eval x.length + 1) := by
        have := Nat.one_le_pow (p.eval x.length) 2 (by omega)
        rw [Nat.pow_succ]; omega
      have h1 : Nmax + 1 ≤ 2 ^ (p.eval x.length + 1) := by dsimp only [Nmax]; omega
      have h2 : K ≤ 2 ^ (M + 1) := by dsimp only [K]; rw [Nat.pow_succ]; have := Nat.one_le_pow M 2 (by omega); omega
      have h3 : (Nmax + 1) * K ≤ 2 ^ (p.eval x.length + 1) * 2 ^ (M + 1) := Nat.mul_le_mul h1 h2
      rw [← Nat.pow_add] at h3
      have h4 := hSnew_ge x
      exact Nat.le_trans h3 (Nat.pow_le_pow_right (by omega) (by dsimp only [M]; omega))
    have hrun_inner : ∀ (y : Word) (t : Nat), y.length ≤ p.eval x.length →
        (∀ j < t, wordToBool (runSpaceSteps stepR (pairWord x y) j (initR (pairWord x y))) = false) →
        runSpaceSteps step x t (false :: pairWord y (initR (pairWord x y))) =
          false :: pairWord y (runSpaceSteps stepR (pairWord x y) t (initR (pairWord x y))) := by
      intro y t hy hnot
      have haux : ∀ (m : Nat) (sub : Word), sub.length ≤ SR.eval (pairWord x y).length →
          (∀ j < m, wordToBool (runSpaceSteps stepR (pairWord x y) j sub) = false) →
          runSpaceSteps step x m (false :: pairWord y sub) =
            false :: pairWord y (runSpaceSteps stepR (pairWord x y) m sub) := by
        intro m
        induction m with
        | zero => intro _ _ _; rfl
        | succ r ihr =>
            intro sub hsub hnr
            have h0 := hnr 0 (Nat.zero_lt_succ r)
            simp only [runSpaceSteps] at h0 ⊢
            simp only [wordToBool_cons_local, Bool.false_eq_true, ↓reduceIte, h0]
            have hnext_len : (stepR (pairWord (pairWord x y) sub)).length ≤ SR.eval (pairWord x y).length :=
              hsRlen (pairWord x y) sub hsub
            have hSR_le : SR.eval (pairWord x y).length ≤ M :=
              Nat.le_trans (SR.mono (hPpair x y hy)) (SR.eval_comp_le Ppair x.length)
            have hout_len : (false :: pairWord y (stepR (pairWord (pairWord x y) sub))).length ≤
                Snew.eval x.length := by
              have hS := hSnew_ge x
              simp only [List.length_cons, pairWord_length]; omega
            have hraw_eq : rawStep (pairWord x (false :: pairWord y sub)) =
                false :: pairWord y (stepR (pairWord (pairWord x y) sub)) := by
              simp only [rawStep, fstWord_pairWord, sndWord_pairWord, wordToBool_cons_local,
                Bool.false_eq_true, ↓reduceIte, List.tail_cons, h0, Bool.not_false]
            have hst_eq : step (pairWord x (false :: pairWord y sub)) =
                false :: pairWord y (stepR (pairWord (pairWord x y) sub)) := by
              simp only [step, hraw_eq, fstWord_pairWord, hout_len, decide_true, ↓reduceIte]
            rw [hst_eq]
            exact ihr _ hnext_len fun j hj => by
              have h := hnr (j + 1) (Nat.succ_lt_succ hj)
              simpa [runSpaceSteps, h0] using h
      exact haux t (initR (pairWord x y)) (hiRlen (pairWord x y)) hnot
    have hind : ∀ (rem : Nat) (y : Word), wordToNat y + rem = Nmax →
        runSpaceSteps step x ((rem + 1) * K) (false :: pairWord y (initR (pairWord x y))) =
          [true, decide (∃ u : Word, wordToNat y ≤ wordToNat u ∧ u.length ≤ p.eval x.length ∧
            R (pairWord x u) = true)] := by
      intro rem
      induction rem with
      | zero =>
          intro y hyn
          have hy_eq : y = List.replicate (p.eval x.length) true := by
            apply wordToNat_injective
            have hrep := wordToNat_replicate_true (p.eval x.length)
            have h2 : 2 ≤ 2 ^ (p.eval x.length + 1) := by
              have := Nat.one_le_pow (p.eval x.length) 2 (by omega)
              rw [Nat.pow_succ]; omega
            dsimp only [Nmax] at hyn; omega
          have hy_len : y.length ≤ p.eval x.length := by simp [hy_eq]
          have hSR_le : SR.eval (pairWord x y).length ≤ M :=
            Nat.le_trans (SR.mono (hPpair x y hy_len)) (SR.eval_comp_le Ppair x.length)
          have hhaltM : wordToBool (runSpaceSteps stepR (pairWord x y) (2 ^ M) (initR (pairWord x y))) = true := by
            rw [runSpaceSteps_halted_mono (hRhalt (pairWord x y)) (Nat.pow_le_pow_right (by omega) hSR_le)]
            exact hRhalt (pairWord x y)
          obtain ⟨t, ht_le, ht_halt, ht_min⟩ := exists_first_halt hhaltM
          have h1 : runSpaceSteps step x (t + 1) (false :: pairWord y (initR (pairWord x y))) =
              [true, R (pairWord x y)] := by
            rw [runSpaceSteps_add, hrun_inner y t hy_len ht_min]
            have hacc_eq : wordToBool (accR (pairWord (pairWord x y)
                (runSpaceSteps stepR (pairWord x y) t (initR (pairWord x y))))) = R (pairWord x y) := by
              have hmono := runSpaceSteps_halted_mono ht_halt ht_le
              have hmono2 := runSpaceSteps_halted_mono (hRhalt (pairWord x y))
                (Nat.pow_le_pow_right (by omega) hSR_le)
              rw [hRacc (pairWord x y), ← hmono2, ← hmono]
            have hS2 : 2 ≤ Snew.eval x.length := by have := hSnew_ge x; omega
            have hraw : rawStep (pairWord x (false :: pairWord y
                (runSpaceSteps stepR (pairWord x y) t (initR (pairWord x y))))) = [true, R (pairWord x y)] := by
              simp only [rawStep, fstWord_pairWord, sndWord_pairWord, wordToBool_cons_local,
                Bool.false_eq_true, ↓reduceIte, List.tail_cons]
              rw [ht_halt]
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hacc_eq]
              cases R (pairWord x y) <;> simp [hy_eq]
            simp only [runSpaceSteps, wordToBool_cons_local, Bool.false_eq_true, ↓reduceIte,
              step, hraw, fstWord_pairWord]
            have hlen2 : ([true, R (pairWord x y)] : Word).length ≤ Snew.eval x.length := by simp [hS2]
            simp only [hlen2, decide_true, ↓reduceIte]
          have h1_halt : wordToBool
              (runSpaceSteps step x (t + 1) (false :: pairWord y (initR (pairWord x y)))) = true := by
            rw [h1]; rfl
          rw [runSpaceSteps_halted_mono h1_halt (by dsimp only [K]; omega), h1]
          congr 2; apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          constructor
          · intro hRy; exact ⟨y, Nat.le_refl _, hy_len, hRy⟩
          · rintro ⟨u, hge, hul, hRu⟩
            have hu_le : wordToNat u ≤ Nmax := by
              have hb := (length_le_iff_wordToNat u (p.eval x.length)).mp hul
              have h2 : 2 ≤ 2 ^ (p.eval x.length + 1) := by
                have := Nat.one_le_pow (p.eval x.length) 2 (by omega)
                rw [Nat.pow_succ]; omega
              dsimp only [Nmax]; omega
            have hu_eq : u = y := wordToNat_injective (by omega)
            exact hu_eq ▸ hRu
      | succ r ihr =>
          intro y hyn
          have hy_lt : wordToNat y < Nmax := by omega
          have hy_len : y.length ≤ p.eval x.length := by
            apply (length_le_iff_wordToNat y (p.eval x.length)).mpr
            have h2 : 2 ≤ 2 ^ (p.eval x.length + 1) := by
              have := Nat.one_le_pow (p.eval x.length) 2 (by omega)
              rw [Nat.pow_succ]; omega
            dsimp only [Nmax] at hy_lt; omega
          have hy_ne : (y == List.replicate (p.eval x.length) true) = false := by
            apply beq_false_of_ne; intro heq
            have hrep := wordToNat_replicate_true (p.eval x.length)
            rw [heq] at hy_lt; dsimp only [Nmax] at hy_lt; omega
          have hy'_len : (incBits y).length ≤ p.eval x.length := by
            apply (length_le_iff_wordToNat (incBits y) (p.eval x.length)).mpr
            rw [wordToNat_incBits]
            have h2 : 2 ≤ 2 ^ (p.eval x.length + 1) := by
              have := Nat.one_le_pow (p.eval x.length) 2 (by omega)
              rw [Nat.pow_succ]; omega
            dsimp only [Nmax] at hy_lt; omega
          have hSR_le : SR.eval (pairWord x y).length ≤ M :=
            Nat.le_trans (SR.mono (hPpair x y hy_len)) (SR.eval_comp_le Ppair x.length)
          have hhaltM : wordToBool (runSpaceSteps stepR (pairWord x y) (2 ^ M) (initR (pairWord x y))) = true := by
            rw [runSpaceSteps_halted_mono (hRhalt (pairWord x y)) (Nat.pow_le_pow_right (by omega) hSR_le)]
            exact hRhalt (pairWord x y)
          obtain ⟨t, ht_le, ht_halt, ht_min⟩ := exists_first_halt hhaltM
          have hacc_eq : wordToBool (accR (pairWord (pairWord x y)
              (runSpaceSteps stepR (pairWord x y) t (initR (pairWord x y))))) = R (pairWord x y) := by
            have hmono := runSpaceSteps_halted_mono ht_halt ht_le
            have hmono2 := runSpaceSteps_halted_mono (hRhalt (pairWord x y))
              (Nat.pow_le_pow_right (by omega) hSR_le)
            rw [hRacc (pairWord x y), ← hmono2, ← hmono]
          have hS2 : 2 ≤ Snew.eval x.length := by have := hSnew_ge x; omega
          cases hRy : R (pairWord x y) with
          | true =>
              have h1 : runSpaceSteps step x (t + 1) (false :: pairWord y (initR (pairWord x y))) =
                  [true, true] := by
                rw [runSpaceSteps_add, hrun_inner y t hy_len ht_min]
                have hraw : rawStep (pairWord x (false :: pairWord y
                    (runSpaceSteps stepR (pairWord x y) t (initR (pairWord x y))))) = [true, true] := by
                  simp only [rawStep, fstWord_pairWord, sndWord_pairWord, wordToBool_cons_local,
                    Bool.false_eq_true, ↓reduceIte, List.tail_cons, ht_halt, Bool.not_true,
                    hacc_eq, hRy]
                simp only [runSpaceSteps, wordToBool_cons_local, Bool.false_eq_true, ↓reduceIte,
                  step, hraw, fstWord_pairWord]
                have hlen2 : ([true, true] : Word).length ≤ Snew.eval x.length := by simp [hS2]
                simp only [hlen2, decide_true, ↓reduceIte]
              have h1h : wordToBool
                  (runSpaceSteps step x (t + 1) (false :: pairWord y (initR (pairWord x y)))) = true := by
                rw [h1]; rfl
              rw [runSpaceSteps_halted_mono h1h (by
                have : 1 * K ≤ (r + 1 + 1) * K := Nat.mul_le_mul_right K (by omega)
                dsimp only [K] at *; omega), h1]
              congr 2; symm; rw [decide_eq_true_eq]
              exact ⟨y, Nat.le_refl _, hy_len, hRy⟩
          | false =>
              have hSR'_le : (initR (pairWord x (incBits y))).length ≤ M :=
                Nat.le_trans (hiRlen (pairWord x (incBits y)))
                  (Nat.le_trans (SR.mono (hPpair x (incBits y) hy'_len)) (SR.eval_comp_le Ppair x.length))
              have hout_len : (false :: pairWord (incBits y) (initR (pairWord x (incBits y)))).length ≤
                  Snew.eval x.length := by
                have hS := hSnew_ge x
                simp only [List.length_cons, pairWord_length]; omega
              have h1 : runSpaceSteps step x (t + 1) (false :: pairWord y (initR (pairWord x y))) =
                  false :: pairWord (incBits y) (initR (pairWord x (incBits y))) := by
                rw [runSpaceSteps_add, hrun_inner y t hy_len ht_min]
                have hraw : rawStep (pairWord x (false :: pairWord y
                    (runSpaceSteps stepR (pairWord x y) t (initR (pairWord x y))))) =
                    false :: pairWord (incBits y) (initR (pairWord x (incBits y))) := by
                  simp only [rawStep, fstWord_pairWord, sndWord_pairWord, wordToBool_cons_local,
                    Bool.false_eq_true, ↓reduceIte, List.tail_cons, ht_halt, Bool.not_true,
                    hacc_eq, hRy, hy_ne]
                simp only [runSpaceSteps, wordToBool_cons_local, Bool.false_eq_true, ↓reduceIte,
                  step, hraw, fstWord_pairWord, hout_len, decide_true]
              have hsplit : (r + 1 + 1) * K = (t + 1) + ((r + 1 + 1) * K - (t + 1)) := by
                have h1K : K ≤ (r + 1 + 1) * K := by
                  have := Nat.mul_le_mul_right K (show 1 ≤ r + 1 + 1 by omega)
                  simpa using this
                dsimp only [K] at h1K ⊢; omega
              have hbudget : (r + 1) * K ≤ (r + 1 + 1) * K - (t + 1) := by
                have htl := ht_le
                have hmul : (r + 1 + 1) * K = (r + 1) * K + K := by rw [Nat.add_mul, Nat.one_mul]
                dsimp only [K] at hmul ⊢; omega
              have hsub_ih := ihr (incBits y) (by rw [wordToNat_incBits]; omega)
              have hsub_h : wordToBool (runSpaceSteps step x ((r + 1) * K)
                  (false :: pairWord (incBits y) (initR (pairWord x (incBits y))))) = true := by
                rw [hsub_ih]; rfl
              rw [hsplit, runSpaceSteps_add, h1, runSpaceSteps_halted_mono hsub_h hbudget, hsub_ih]
              congr 2; apply Bool.eq_iff_iff.mpr
              simp only [decide_eq_true_eq, wordToNat_incBits]
              constructor
              · rintro ⟨u, hge, hul, hRu⟩; exact ⟨u, by omega, hul, hRu⟩
              · rintro ⟨u, hge, hul, hRu⟩
                have hne : wordToNat u ≠ wordToNat y := by
                  intro heq; have := wordToNat_injective heq; subst this; rw [hRu] at hRy; cases hRy
                exact ⟨u, by omega, hul, hRu⟩
    have h0 := hind Nmax [] (by simp [wordToNat])
    have h0h : wordToBool (runSpaceSteps step x ((Nmax + 1) * K) (init x)) = true := by
      dsimp only [init]; rw [h0]; rfl
    rw [runSpaceSteps_halted_mono h0h hK_total]
    dsimp only [init]; rw [h0]
    congr 2; apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, wordToNat, Nat.zero_le, true_and, hspec x]
  refine ⟨init, step, fun z => (sndWord z).tail, Snew, hinitPT, hstepPT,
    polyTimeFn_tail polyTimeFn_snd,
    fun x => ?_, fun x st _ => ?_, fun x => ?_, fun x => ?_⟩
  · have hSR0 : (initR (pairWord x [])).length ≤ (SR.comp Ppair).eval x.length :=
      Nat.le_trans (hiRlen (pairWord x []))
        (Nat.le_trans (SR.mono (hPpair x [] (Nat.zero_le _))) (SR.eval_comp_le Ppair x.length))
    have hS := hSnew_ge x
    simp only [init, List.length_cons, pairWord_length, List.length_nil]; omega
  · simp only [step, fstWord_pairWord]
    split
    · next hc => exact of_decide_eq_true hc
    · have hS := hSnew_ge x; simp; omega
  · rw [hmain x]; rfl
  · rw [hmain x]; simp

/-- Every `BoundedQuant k ex L` lies in `InPSPACE`. -/
theorem boundedQuant_subset_inPSPACE (k : Nat) :
    ∀ (ex : Bool) (L : Lang), BoundedQuant k ex L → InPSPACE L := by
  induction k with
  | zero => intro ex L hL; cases ex <;> exact inP_subset_inPSPACE hL
  | succ k ih =>
      intro ex L hL
      cases ex with
      | true =>
          obtain ⟨p, R, hR, hspec⟩ := hL
          exact inPSPACE_bounded_exists (ih false R hR) hspec
      | false =>
          have hcomp : BoundedQuant (k + 1) true (compLang L) :=
            (boundedQuant_comp (k + 1) true L).mp hL
          obtain ⟨p, R, hR, hspec⟩ := hcomp
          exact compLang_compLang L ▸ inPSPACE_comp (inPSPACE_bounded_exists (ih false R hR) hspec)

/-- **Flagship Theorem 2a (Stockmeyer `PH ⊆ PSPACE`):**
Every language in the polynomial-time hierarchy `PH` lies in deterministic polynomial space
`InPSPACE`. -/
theorem ph_subset_inPSPACE {L : Lang} (hL : InPH L) : InPSPACE L := by
  obtain ⟨k, hk⟩ := hL
  exact boundedQuant_subset_inPSPACE k true L ((stockmeyer76_theorem_4_1_sigma k L).mp hk)

/-- **Flagship Theorem 2b (Stockmeyer's General `PH`-Completeness Collapse Criterion):**
If `PH` contains any `≤_m^p`-complete language `C`, then `PH` collapses to some finite level `Σ_k^P`
(and hence all levels `Σ_j^P, Π_j^P, Δ_{j+1}^P` for `j ≥ k` coincide with `Σ_k^P`). -/
theorem ph_complete_implies_collapse {C : Lang} (hCin : InPH C)
    (hChard : ∀ L : Lang, InPH L → PolyManyOneRed L C) :
    ∃ k : Nat,
      (∀ L : Lang, InPH L ↔ InSigmaP k L) ∧
      (∀ j ≥ k, (∀ L, InSigmaP j L ↔ InSigmaP k L) ∧
        (∀ L, InPiP j L ↔ InSigmaP k L) ∧
        (∀ L, InDeltaP (j + 1) L ↔ InSigmaP k L)) := by
  obtain ⟨k, hk⟩ := hCin
  have hEqSucc : ∀ L : Lang, InSigmaP k L ↔ InSigmaP (k + 1) L := by
    intro L
    refine ⟨inSigmaP_subset_succ, fun hL => ?_⟩
    exact inSigmaP_of_polyManyOne (hChard L ⟨k + 1, hL⟩) hk
  obtain ⟨hall, hph⟩ := collapse_of_sigma_eq_sigma_succ hEqSucc
  exact ⟨k, hph, hall⟩

/-- **Flagship Theorem 2c (Stockmeyer's `PH = PSPACE` Collapse Criterion):**
Given any `≤_m^p`-complete language `C` for `InPSPACE`, if `PH = PSPACE` then `PH` collapses to
some finite level `Σ_k^P`; contrapositively, if `PH` is infinite (`∀ k, ∃ L, InPH L ∧ ¬ InSigmaP k L`),
then `PH` is a proper subset of `InPSPACE` (`∃ L, InPSPACE L ∧ ¬ InPH L`). -/
theorem ph_eq_pspace_of_complete_implies_collapse {C : Lang} (hCin : InPSPACE C)
    (hChard : ∀ L : Lang, InPSPACE L → PolyManyOneRed L C) :
    ((∀ L : Lang, InPH L ↔ InPSPACE L) → ∃ k : Nat, ∀ L : Lang, InPH L ↔ InSigmaP k L) ∧
    ((∀ k : Nat, ∃ L : Lang, InPH L ∧ ¬ InSigmaP k L) → ∃ L : Lang, InPSPACE L ∧ ¬ InPH L) := by
  constructor
  · intro hEq
    obtain ⟨k, hph, _⟩ := ph_complete_implies_collapse ((hEq C).mpr hCin)
      (fun L hL => hChard L (ph_subset_inPSPACE hL))
    exact ⟨k, hph⟩
  · intro hinf
    by_contra hno
    have hEq : ∀ L : Lang, InPH L ↔ InPSPACE L := by
      intro L
      refine ⟨ph_subset_inPSPACE, fun hsp => ?_⟩
      by_contra hnph
      exact hno ⟨L, hsp, hnph⟩
    obtain ⟨k, hph, _⟩ := ph_complete_implies_collapse ((hEq C).mpr hCin)
      (fun L hL => hChard L (ph_subset_inPSPACE hL))
    obtain ⟨L, hLph, hLns⟩ := hinf k
    exact hLns ((hph L).mp hLph)

end PNP.Stockmeyer76CollapseAndPSpaceCore


